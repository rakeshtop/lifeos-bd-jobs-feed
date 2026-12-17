#!/usr/bin/env python3
"""
LifeOS 2 — Hardened $0 Zero-Dependency BD Job Circular Collector
- Primary Metadata: Alljobs by Teletalk public paginated JSON API (org-list?page=1..N + public-details)
- Polite Discovery Leads (runtime robots.txt enforced; fails closed on disallow/HTML robots):
  * Prothom Alo public RSS filtered to চাকরি paths/keywords
  * bdgovtjob.net public RSS
  * Live MCQ allowed category page (/blog/category/job-circular)
  * Biddabari allowed list page (/job-circular -> /job-circular-details/... with slug title fallback)
- Zero silent empty wipes, real calendar date validation, atomic write to data/jobs-feed.json.
"""
import hashlib
import html
import json
import re
import time
import unicodedata
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta
from functools import lru_cache
from http.client import IncompleteRead
from pathlib import Path
from urllib import robotparser
from urllib.error import HTTPError, URLError
from urllib.parse import urljoin, urlparse
from urllib.request import Request, urlopen
from zoneinfo import ZoneInfo

ALLJOBS_BASE = "https://alljobs.teletalk.com.bd"
OUT_PATH = Path("data/jobs-feed.json")
BD_TZ = ZoneInfo("Asia/Dhaka")
MAX_ALLJOBS_PAGES = 12
DETAIL_CACHE_TTL = timedelta(hours=12)
USER_AGENT = "LifeOS-Public-Job-Feed/1.0 (+https://github.com)"
HEADERS = {
    "Accept": "application/json, application/xml, text/html;q=0.9, */*;q=0.8",
    "User-Agent": USER_AGENT,
}

# Relevance filter for Alljobs so irrelevant non-CSE/Diploma posts (e.g. medical/peon) don't flood the feed
RELEVANT_TITLE_RE = re.compile(
    r"(?:computer|\bict\b|programmer|sub[-\s]?assistant\s*engineer|computer\s*engineer|software\s*engineer|network\s*engineer|diploma|technician|computer\s*operator|data\s*entry|typist|network|software|\bit\b|instructor|"
    r"কম্পিউটার|উপ-সহকারী\s*প্রকৌশলী|ডিপ্লোমা|কম্পিউটার\s*অপারেটর|আইসিটি|প্রোগ্রামার|ইনস্ট্রাক্টর|টেকনিশিয়ান|ডাটা\s*এন্ট্রি)",
    re.IGNORECASE,
)

BN_DIGITS = str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")
MONTH_MAP = {
    "jan": 1, "january": 1, "জানুয়ারি": 1, "জানু": 1,
    "feb": 2, "february": 2, "ফেব্রুয়ারি": 2, "ফেব্রু": 2,
    "mar": 3, "march": 3, "মার্চ": 3,
    "apr": 4, "april": 4, "এপ্রিল": 4,
    "may": 5, "মে": 5,
    "jun": 6, "june": 6, "জুন": 6,
    "jul": 7, "july": 7, "জুলাই": 7,
    "aug": 8, "august": 8, "আগস্ট": 8,
    "sep": 9, "sept": 9, "september": 9, "সেপ্টেম্বর": 9,
    "oct": 10, "october": 10, "অক্টোবর": 10,
    "nov": 11, "november": 11, "নভেম্বর": 11,
    "dec": 12, "december": 12, "ডিসেম্বর": 12,
}
DEADLINE_LABEL_RE = re.compile(
    r"(?:আবেদনের\s*শেষ\s*(?:তারিখ|সময়সীমা)|আবেদন\s*শেষ|deadline|last\s*date|apply\s*before).{0,80}",
    re.IGNORECASE | re.S,
)


def now_bd():
    return datetime.now(BD_TZ)


def valid_ymd(year, month, day):
    try:
        return date(int(year), int(month), int(day)).isoformat()
    except (ValueError, TypeError):
        return None


def safe_http_url(value, base=None):
    if not value:
        return None
    raw = str(value).strip()
    candidate = urljoin(base.rstrip("/") + "/", raw) if base else raw
    parsed = urlparse(candidate)
    return candidate if parsed.scheme in ("https", "http") and parsed.netloc else None


def raw_http_get(url, timeout=25):
    for attempt in range(3):
        req = Request(url, headers=HEADERS)
        try:
            with urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", errors="replace")
        except IncompleteRead as exc:
            if exc.partial and len(exc.partial) > 2048:
                return exc.partial.decode("utf-8", errors="replace")
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
        except HTTPError as exc:
            if exc.code in (429, 500, 502, 503, 504) and attempt < 2:
                time.sleep(2 ** attempt)
                continue
            raise
        except URLError:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
    raise RuntimeError(f"Retries exhausted: {url}")


@lru_cache(maxsize=64)
def fetch_robots_parser(origin):
    try:
        text = raw_http_get(origin.rstrip("/") + "/robots.txt", timeout=15)
        # Fail closed if an SPA returns HTML instead of a real robots.txt
        if re.match(r"^\s*<!doctype\s+html|^\s*<html", text, flags=re.I):
            return None
        rp = robotparser.RobotFileParser()
        rp.parse(text.splitlines())
        return rp
    except Exception:
        return None


def is_allowed_by_robots(url):
    p = urlparse(url)
    rp = fetch_robots_parser(f"{p.scheme}://{p.netloc}")
    return bool(rp and rp.can_fetch(USER_AGENT, url))


def http_get_text(url, check_robots=True, timeout=25):
    if check_robots and not is_allowed_by_robots(url):
        raise PermissionError(f"Disallowed or unreadable robots.txt for {url}")
    return raw_http_get(url, timeout=timeout)


def parse_api_timestamp(value):
    if not value:
        return None
    s = str(value).strip()
    if len(s) == 10 and re.match(r"^\d{4}-\d{2}-\d{2}$", s):
        return None
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=BD_TZ)
        return dt.astimezone(BD_TZ)
    except ValueError:
        return None


def parse_deadline_from_text(text):
    """Strip HTML, normalize Unicode + Bangla digits, scan all deadline labels, validate calendar date."""
    if not text:
        return None
    plain = html.unescape(re.sub(r"<[^>]+>", " ", str(text)))
    plain = unicodedata.normalize("NFC", plain).translate(BN_DIGITS)
    plain = re.sub(r"\s+", " ", plain)

    for m_ctx in DEADLINE_LABEL_RE.finditer(plain):
        chunk = m_ctx.group(0)

        # 1. ISO YYYY-MM-DD
        m_iso = re.search(r"\b(20\d{2})-(\d{1,2})-(\d{1,2})(?:\b|T)", chunk)
        if m_iso:
            res = valid_ymd(m_iso.group(1), m_iso.group(2), m_iso.group(3))
            if res:
                return res

        # 2. DD-MM-YYYY / DD/MM/YYYY / DD.MM.YYYY
        m_dmy = re.search(r"\b(\d{1,2})[-/.](\d{1,2})[-/.](20\d{2})\b", chunk)
        if m_dmy:
            res = valid_ymd(m_dmy.group(3), m_dmy.group(2), m_dmy.group(1))
            if res:
                return res

        # 3. DD(-|st|nd|rd|th)? Month YYYY (e.g. 20-Dec-2026, 20th December 2026, 31 ডিসেম্বর 2026)
        m_dmony = re.search(r"\b(\d{1,2})(?:st|nd|rd|th)?[\s-]+([A-Za-z\u0980-\u09FF]+)[,\s-]+(20\d{2})\b", chunk)
        if m_dmony:
            mo = MONTH_MAP.get(unicodedata.normalize("NFC", m_dmony.group(2)).lower())
            if mo:
                res = valid_ymd(m_dmony.group(3), mo, m_dmony.group(1))
                if res:
                    return res

        # 4. Month DD, YYYY (e.g. December 20, 2026)
        m_mondy = re.search(r"\b([A-Za-z\u0980-\u09FF]+)\s+(\d{1,2})(?:st|nd|rd|th)?[,\s]+(20\d{2})\b", chunk)
        if m_mondy:
            mo = MONTH_MAP.get(unicodedata.normalize("NFC", m_mondy.group(1)).lower())
            if mo:
                res = valid_ymd(m_mondy.group(3), mo, m_mondy.group(2))
                if res:
                    return res
    return None


def load_previous():
    try:
        payload = json.loads(OUT_PATH.read_text(encoding="utf-8"))
        return {j["id"]: j for j in payload.get("jobs", []) if j.get("id")}
    except (OSError, ValueError, TypeError):
        return {}


def collect_alljobs(now, previous):
    orgs = []
    expected_count = None
    # Note: Alljobs public JSON API is a first-party portal endpoint whose /robots.txt returns SPA HTML;
    # we use polite pacing (0.15s-0.20s) and 12h detail caching.
    for page in range(1, MAX_ALLJOBS_PAGES + 1):
        payload = json.loads(http_get_text(f"{ALLJOBS_BASE}/api/v1/govt-jobs/org-list?page={page}", check_robots=False))
        if expected_count is None and isinstance(payload.get("count"), int):
            expected_count = payload["count"]
        rows = payload.get("govtOrgJobs") or []
        if not rows:
            break
        orgs.extend(rows)
        time.sleep(0.15)

    if expected_count is None:
        raise RuntimeError("Alljobs response missing total count")
    if len(orgs) != expected_count:
        raise RuntimeError(f"Incomplete Alljobs pagination: got {len(orgs)} of {expected_count} orgs")

    jobs = {}
    detail_failures = 0
    for org in orgs:
        org_name = (org.get("name") or "").strip() or "Government Organization"
        for brief in org.get("govt_jobs") or []:
            rec_id = brief.get("id")
            if not rec_id:
                continue
            brief_title = unicodedata.normalize("NFC", (brief.get("job_title_bn") or brief.get("job_title") or "").strip())
            if brief_title and not RELEVANT_TITLE_RE.search(brief_title):
                continue

            stable_id = f"alljobs:{brief.get('job_id') or rec_id}"
            old = previous.get(stable_id)
            last_chk = parse_api_timestamp(old.get("lastCheckedAt")) if old else None
            age = (now - last_chk) if last_chk else None
            has_v2_fields = bool(old and old.get("noticeUrl") and ("memoNo" in old or "vacancy" in old or "titleEn" in old))
            if old and has_v2_fields and age is not None and timedelta(0) <= age < DETAIL_CACHE_TTL:
                jobs[stable_id] = old
                continue

            try:
                detail_payload = json.loads(
                    http_get_text(f"{ALLJOBS_BASE}/api/v1/govt-jobs/public-details?id={rec_id}", check_robots=False)
                )
                detail = detail_payload.get("details")
                if not detail:
                    detail_failures += 1
                    if old:
                        jobs[stable_id] = old
                    continue

                title_bn = unicodedata.normalize("NFC", (detail.get("job_title_bn") or "").strip())
                title_en = unicodedata.normalize("NFC", (detail.get("job_title") or "").strip())
                title = title_bn or title_en or brief_title
                combined_title = f"{title_bn} {title_en}".strip()
                if combined_title and not RELEVANT_TITLE_RE.search(combined_title):
                    continue

                rel = detail.get("job_utilities_govtorganization") or {}
                resolved_org = (rel.get("name") or org_name).strip()
                raw_dl = detail.get("deadline_date")
                dl_dt = parse_api_timestamp(raw_dl)
                dl_date = dl_dt.date().isoformat() if dl_dt else None
                if not dl_date and raw_dl:
                    m_d = re.match(r"^(\d{4})-(\d{2})-(\d{2})", str(raw_dl).strip())
                    if m_d:
                        dl_date = valid_ymd(m_d.group(1), m_d.group(2), m_d.group(3))

                raw_start = detail.get("published_date") or detail.get("advertisement_published_date")
                st_dt = parse_api_timestamp(raw_start)
                start_date = st_dt.date().isoformat() if st_dt else None
                if not start_date and raw_start:
                    m_s = re.match(r"^(\d{4})-(\d{2})-(\d{2})", str(raw_start).strip())
                    if m_s:
                        start_date = valid_ymd(m_s.group(1), m_s.group(2), m_s.group(3))

                apply_url = safe_http_url(detail.get("application_site"))
                raw_adv = str(detail.get("advertisement_file") or "").strip()
                if raw_adv and not re.match(r"^https?://", raw_adv, re.I):
                    adv_path = raw_adv.lstrip("/")
                    if not adv_path.startswith("media/"):
                        adv_path = f"media/{adv_path}"
                    notice_url = safe_http_url(f"{ALLJOBS_BASE}/{adv_path}")
                else:
                    notice_url = safe_http_url(raw_adv, ALLJOBS_BASE)
                source_url = safe_http_url(detail.get("job_source")) or apply_url or f"{ALLJOBS_BASE}/jobs/government"

                raw_vac = str(detail.get("vacancy") or "").strip()
                vacancy = str(int(raw_vac)) if (raw_vac.isdigit() and int(raw_vac) > 0 and not detail.get("vacancy_not_specific")) else ""
                min_age = detail.get("min_age") if isinstance(detail.get("min_age"), int) else None
                max_age = detail.get("max_age") if isinstance(detail.get("max_age"), int) else None
                memo_no = re.sub(r"\s+", " ", str(detail.get("advertisement_no") or "")).strip()
                if memo_no.lower() in ("n/a", "na", "none", "-"):
                    memo_no = ""

                # Standard BD Govt Pay-Scale grade hint from official post title (honest ~ prefix)
                t_low = combined_title.lower()
                grade_group, grade_label, diploma_only = "unknown", None, None
                if re.search(r"(?:sub[- ]?assistant\s+engineer|\bsae\b|junior\s+instructor|উপ-সহকারী\s*প্রকৌশলী|জুনিয়র\s*ইনস্ট্রাক্টর)", t_low):
                    grade_group, grade_label, diploma_only = "g10", "~Grade 10", True
                elif re.search(r"(?:assistant\s+programmer|assistant\s+engineer|system\s+analyst|\bprogrammer\b|ict\s+officer|সহকারী\s*প্রোগ্রামার|সহকারী\s*প্রকৌশলী)", t_low):
                    grade_group, grade_label = "g9", "~Grade 9"
                elif re.search(r"(?:computer\s+operator|data\s*entry|technician|কম্পিউটার\s*অপারেটর|ডাটা\s*এন্ট্রি|টেকনিশিয়ান)", t_low):
                    grade_group, grade_label = "g11-13", "~Grade 11–13"
                elif re.search(r"(?:typist|office\s+assistant|মুদ্রাক্ষরিক|অফিস\s*সহকারী)", t_low):
                    grade_group, grade_label = "g14-16", "~Grade 14–16"

                # Flag single-district offices outside Gaibandha/Rangpur as a quiet hint
                org_low = resolved_org.lower()
                district_hint = ""
                if re.search(r"(?:civil\s+surgeon|deputy\s+commissioner|dc\s+office|district\s+judge|appeal\s+zone|জেলা\s*প্রশাসক|সিভিল\s*সার্জন)", org_low):
                    if not re.search(r"(?:gaibandha|গাইবান্ধা)", org_low):
                        district_hint = "Other District Office — check quota"

                jobs[stable_id] = {
                    "id": stable_id,
                    "org": resolved_org,
                    "title": title,
                    "titleEn": title_en if title_en and title_en != title else "",
                    "vacancy": vacancy,
                    "minAge": min_age,
                    "maxAge": max_age,
                    "startDate": start_date,
                    "memoNo": memo_no,
                    "districtOfficeHint": district_hint,
                    "sector": "govt",
                    "gradeGroup": grade_group,
                    "gradeLabel": grade_label,
                    "deadlineAt": dl_dt.isoformat() if (dl_dt and (dl_dt.hour or dl_dt.minute)) else None,
                    "deadlineDate": dl_date,
                    "applyUrl": apply_url,
                    "noticeUrl": notice_url,
                    "sourceUrl": source_url,
                    "sourceName": "Alljobs by Teletalk",
                    "verificationStatus": "unverified",
                    "districtStatus": "verify",
                    "districtNote": "",
                    "diplomaOnly": diploma_only,
                    "lastCheckedAt": now.isoformat(),
                }
            except Exception as exc:
                detail_failures += 1
                print(f"[WARN] alljobs detail {stable_id}: {exc}")
                if old:
                    jobs[stable_id] = old
            finally:
                time.sleep(0.20)
    return jobs, detail_failures


def make_lead_id(prefix, url):
    digest = hashlib.sha1(url.encode("utf-8")).hexdigest()[:12]
    return f"{prefix}:{digest}"


def collect_rss_leads(prefix, source_name, feed_url, now, filter_fn=None, limit=25):
    xml_text = http_get_text(feed_url, check_robots=True)
    root = ET.fromstring(xml_text)
    leads = {}
    items = root.findall(".//item") or root.findall(".//{http://www.w3.org/2005/Atom}entry")
    for node in items:
        title = (node.findtext("title") or node.findtext("{http://www.w3.org/2005/Atom}title") or "").strip()
        link = (node.findtext("link") or "").strip()
        if not link:
            link_el = node.find("{http://www.w3.org/2005/Atom}link")
            if link_el is not None:
                link = (link_el.attrib.get("href") or "").strip()
        desc = (node.findtext("description") or node.findtext("{http://www.w3.org/2005/Atom}summary") or "").strip()
        clean_url = safe_http_url(link)
        if not title or not clean_url:
            continue
        if filter_fn and not filter_fn(title, clean_url, desc):
            continue
        lid = make_lead_id(prefix, clean_url)
        leads[lid] = {
            "id": lid,
            "org": source_name,
            "title": html.unescape(re.sub(r"<[^>]+>", " ", title)).strip(),
            "sector": "unknown",
            "gradeGroup": "unknown",
            "gradeLabel": None,
            "deadlineAt": None,
            "deadlineDate": parse_deadline_from_text(f"{title} {desc}"),
            "applyUrl": None,
            "noticeUrl": None,
            "sourceUrl": clean_url,
            "sourceName": source_name,
            "verificationStatus": "unverified",
            "districtStatus": "verify",
            "districtNote": f"Lead from {source_name} — open official notice to verify deadline & Gaibandha quota",
            "diplomaOnly": None,
            "lastCheckedAt": now.isoformat(),
        }
        if len(leads) >= limit:
            break
    return leads, 0


def collect_html_links_leads(prefix, source_name, page_url, href_pattern, now, limit=20):
    body = http_get_text(page_url, check_robots=True)
    leads = {}
    for m in re.finditer(r'<a[^>]+href=["\']([^"\']+)["\'][^>]*>(.*?)</a>', body, flags=re.I | re.S):
        raw_href, raw_label = m.group(1), m.group(2)
        full_url = safe_http_url(raw_href, page_url)
        if not full_url or not re.search(href_pattern, full_url, flags=re.I):
            continue
        label = html.unescape(re.sub(r"<[^>]+>", " ", raw_label))
        label = re.sub(r"\s+", " ", label).strip()
        # Fallback to readable URL slug for stretched-link empty anchors (e.g. Biddabari)
        if len(label) < 12:
            slug = urlparse(full_url).path.rstrip("/").rsplit("/", 1)[-1]
            label = re.sub(r"[-_]+", " ", slug).strip().title()
        if len(label) < 12:
            continue
        lid = make_lead_id(prefix, full_url)
        if lid in leads:
            continue
        leads[lid] = {
            "id": lid,
            "org": source_name,
            "title": label[:180],
            "sector": "unknown",
            "gradeGroup": "unknown",
            "gradeLabel": None,
            "deadlineAt": None,
            "deadlineDate": parse_deadline_from_text(label),
            "applyUrl": None,
            "noticeUrl": None,
            "sourceUrl": full_url,
            "sourceName": source_name,
            "verificationStatus": "unverified",
            "districtStatus": "verify",
            "districtNote": f"Lead from {source_name} — verify official portal & Gaibandha quota",
            "diplomaOnly": None,
            "lastCheckedAt": now.isoformat(),
        }
        if len(leads) >= limit:
            break
    return leads, 0


def is_not_expired(job, today_date):
    dl = job.get("deadlineDate")
    if not dl:
        return True
    try:
        return date.fromisoformat(str(dl)) >= today_date
    except ValueError:
        return True


def main():
    now = now_bd()
    today_date = now.date()
    previous = load_previous()
    combined = {}
    source_status = []

    prefix_map = {
        "alljobs": "alljobs:",
        "prothomalo_chakri": "palo:",
        "bdgovtjob_rss": "bdgj:",
        "livemcq_cat": "lmcq:",
        "biddabari_list": "bbari:",
    }

    adapters = [
        ("alljobs", lambda: collect_alljobs(now, previous)),
        ("prothomalo_chakri", lambda: collect_rss_leads(
            "palo", "Prothom Alo Chakri", "https://www.prothomalo.com/feed/", now,
            filter_fn=lambda t, u, d: "/chakri/" in u.lower() or any(k in unicodedata.normalize("NFC", t) for k in ("নিয়োগ", "চাকরি", "সার্কুলার")),
            limit=20,
        )),
        ("bdgovtjob_rss", lambda: collect_rss_leads(
            "bdgj", "BD Govt Job", "https://bdgovtjob.net/feed/", now, limit=20,
        )),
        ("livemcq_cat", lambda: collect_html_links_leads(
            "lmcq", "Live MCQ Circulars", "https://web.livemcq.com/blog/category/job-circular",
            r"livemcq\.com/blog/(?!category/|tag/|page/)", now, limit=20,
        )),
        ("biddabari_list", lambda: collect_html_links_leads(
            "bbari", "Biddabari Circulars", "https://biddabari.com/job-circular",
            r"biddabari\.com/job-circular-details/.+", now, limit=20,
        )),
    ]

    for sid, fn in adapters:
        pfx = prefix_map[sid]
        prev_for_source = {k: v for k, v in previous.items() if k.startswith(pfx)}
        try:
            batch, partial_errs = fn()
            if not batch and prev_for_source:
                raise RuntimeError("Empty extraction on previously non-empty source; preserving prior records")
            combined.update(batch)
            source_status.append({
                "id": sid,
                "checkedAt": now.isoformat(),
                "ok": partial_errs == 0,
                "count": len(batch),
                "detailFailures": partial_errs,
            })
        except Exception as exc:
            print(f"[WARN] adapter {sid} failed: {exc}")
            combined.update(prev_for_source)
            source_status.append({
                "id": sid,
                "checkedAt": now.isoformat(),
                "ok": False,
                "preserved": len(prev_for_source),
            })

    active_jobs = [j for j in combined.values() if j.get("title") and is_not_expired(j, today_date)]
    if not active_jobs and previous:
        raise RuntimeError("Refusing to overwrite non-empty feed with 0 active jobs")

    active_jobs.sort(key=lambda j: (j.get("deadlineDate") or "9999-99-99", j.get("id", "")))

    feed = {
        "schemaVersion": 1,
        "generatedAt": now.isoformat(),
        "sources": source_status,
        "jobs": active_jobs,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    tmp = OUT_PATH.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(feed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(OUT_PATH)
    print(f"Wrote {len(active_jobs)} active job items to {OUT_PATH}")


if __name__ == "__main__":
    main()

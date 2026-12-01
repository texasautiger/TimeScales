#!/usr/bin/env python3
"""Fetch public GitHub repositories tagged with the opt-in topic `timescales-lean`.

Excludes the canonical `timescales-lean/TimeScales` repo and any repository already
registered in `papers.yml`, then writes `data/community_projects.json`.
"""

from __future__ import annotations

import datetime as dt
import json
import os
import pathlib
import sys
import urllib.parse
import urllib.request

import yaml

TOPIC = "timescales-lean"
EXCLUDED_REPOS = {"https://github.com/timescales-lean/timescales"}


def normalize_url(url: str) -> str:
    return url.strip().rstrip("/").lower()


def load_registered_urls(papers_path: pathlib.Path) -> set[str]:
    if not papers_path.exists():
        return set()
    data = yaml.safe_load(papers_path.read_text(encoding="utf-8")) or {}
    return {
        normalize_url(p["repo_url"])
        for p in data.get("papers", [])
        if isinstance(p, dict) and p.get("repo_url")
    }


def query_github_topic(topic: str, token: str | None) -> list[dict]:
    query = urllib.parse.quote(f"topic:{topic} is:public archived:false")
    url = f"https://api.github.com/search/repositories?q={query}&sort=updated&per_page=50"
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "AFTS-Community-Scraper/1.0",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = json.loads(resp.read().decode("utf-8"))
    return payload.get("items", [])


def main() -> int:
    papers_path = pathlib.Path("papers.yml")
    out_path = pathlib.Path("data/community_projects.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)

    registered = load_registered_urls(papers_path) | EXCLUDED_REPOS
    token = os.environ.get("GITHUB_TOKEN")

    items = query_github_topic(TOPIC, token)
    projects = []
    for item in items:
        html_url = item.get("html_url", "")
        if normalize_url(html_url) in registered:
            continue
        projects.append(
            {
                "full_name": item.get("full_name", ""),
                "name": item.get("name", ""),
                "owner": (item.get("owner") or {}).get("login", ""),
                "description": item.get("description") or "No description provided.",
                "html_url": html_url,
                "homepage": item.get("homepage") or "",
                "stars": item.get("stargazers_count", 0),
                "license": ((item.get("license") or {}).get("spdx_id")) or "Unspecified",
                "topics": item.get("topics", []),
                "updated_at": item.get("pushed_at") or item.get("updated_at") or "",
            }
        )

    output = {
        "topic": TOPIC,
        "updated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "projects": projects,
    }
    out_path.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {len(projects)} opt-in community project(s) to {out_path}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

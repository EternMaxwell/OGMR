"""Generate the Markdown changelog for an OGMR release or dry run."""

import argparse
import json
import os
import re
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError


try:
    SHANGHAI = ZoneInfo("Asia/Shanghai")
except ZoneInfoNotFoundError:
    SHANGHAI = timezone(timedelta(hours=8))

VERSION = re.compile(r"^v([0-9]+)\.([0-9]+)\.([0-9]+)(-(?:rc|pre)[A-Za-z0-9._+-]*)?$")
HEADER = re.compile(r"^([a-zA-Z]+)(?:\(([^)]*)\))?(!)?:\s*(.+)$")
GROUPS = {
    "Features": {"feat"},
    "Fixes": {"fix", "perf"},
    "Formal & Specification": {"spec"},
    "Refactoring": {"refactor"},
    "CI & Chore": {"ci", "chore", "build", "docs", "test", "style"},
}


def run(*command):
    return subprocess.check_output(command, encoding="utf-8").rstrip("\n")


def git(*args):
    return run("git", *args)


def previous_tag(tag, target_sha):
    # Version-sort rc10 above rc2, and a final release above its prereleases.
    tags = git(
        "-c", "versionsort.suffix=-pre", "-c", "versionsort.suffix=-rc",
        "for-each-ref", f"--merged={target_sha}", "--sort=-v:refname",
        "--format=%(refname:strip=2)", "refs/tags/v*",
    )
    for name in tags.splitlines():
        match = VERSION.fullmatch(name)
        if not match or name == tag or ("-" not in tag and match[4]):
            continue
        # --merged includes the target itself. Peel annotated tags before comparing.
        if git("rev-parse", f"refs/tags/{name}^{{commit}}") != target_sha:
            return name
    return None


def api_list(endpoint, *args):
    pages = json.loads(run(
        "gh", "api", "--method", "GET", endpoint,
        "--paginate", "--slurp", "-F", "per_page=100", *args,
    ))
    return [item for page in pages for item in page]


def inline(text):
    # Keep PR titles and commit subjects from changing the Markdown structure.
    text = " ".join(text.splitlines())
    return re.sub(r"([\\\x60*_\[\]<>|])", r"\\\1", text)


def pr_covered_commits(repo, history, included_prs):
    merge_points = {pr["merge_commit_sha"] for pr in included_prs}
    positions = {sha: i for i, (sha, *_) in enumerate(history)}
    covered = merge_points.copy()
    for pr in included_prs:
        i = positions.get(pr["merge_commit_sha"])
        if i is None or i + 1 == len(history) or len(history[i][1].split()) != 1:
            continue
        # Squash and rebase both look like single-parent commits. For a rebase,
        # only group the contiguous predecessors GitHub associates with this PR.
        number = pr["number"]
        details = json.loads(run("gh", "api", f"repos/{repo}/pulls/{number}"))
        for sha, parents, _, _ in history[i + 1:i + details["commits"]]:
            if sha in merge_points or len(parents.split()) != 1:
                break
            if not any(other["number"] == number
                       for other in api_list(f"repos/{repo}/commits/{sha}/pulls")):
                break
            covered.add(sha)
    return covered


def category(title):
    match = HEADER.match(title)
    if match:
        if match[3]:
            return "Breaking Changes"
        kind = match[1].lower()
        for name, types in GROUPS.items():
            if kind in types:
                return name
    return "Other Changes"


def grouped_changes(url, history, included_prs, covered):
    groups = {name: [] for name in ("Breaking Changes", *GROUPS, "Other Changes")}

    def add(timestamp, link, title):
        date = datetime.fromisoformat(timestamp.replace("Z", "+00:00"))
        groups[category(title)].append((date, link, inline(title)))

    for pr in included_prs:
        number = pr["number"]
        add(pr["merged_at"], f"PR [#{number}]({url}/pull/{number})", pr["title"])
    for sha, _, date, subject in history:
        if sha not in covered:
            add(date, f"Commit [`{sha[:8]}`]({url}/commit/{sha})", subject)

    for name, entries in groups.items():
        if entries:
            yield f"### {name}"
            # The link breaks ties deterministically for identical timestamps.
            entries.sort(reverse=True)
            yield "\n".join(
                f"- {date.astimezone(SHANGHAI):%Y-%m-%d} — {link}: {title}"
                for date, link, title in entries
            )


def release_notes(tag, target, repo, server, base_branch, no_gh):
    target_sha = git("rev-parse", "--verify", "--end-of-options", f"{target}^{{commit}}")
    prev_tag = previous_tag(tag, target_sha)
    rev_range = f"refs/tags/{prev_tag}..{target_sha}" if prev_tag else target_sha
    incoming = set(git("rev-list", rev_range).splitlines())
    history = [line.split("\0", 3) for line in git(
        "log", "--first-parent", "--format=%H%x00%P%x00%cI%x00%s", rev_range,
    ).split("\n") if line]

    included_prs = []
    if not no_gh:
        prs = api_list(f"repos/{repo}/pulls", "-f", "state=closed", "-f", f"base={base_branch}")
        included_prs = [pr for pr in prs if pr["merged_at"] and pr["merge_commit_sha"] in incoming]
    covered = pr_covered_commits(repo, history, included_prs)

    url = f"{server.rstrip('/')}/{repo}"
    release = f"Release `{tag}` at `{target_sha[:8]}`"
    if prev_tag:
        sections = [
            f"{release}.",
            f"[View the full diff]({url}/compare/{prev_tag}...{tag})"
            f" · {len(incoming)} commits since `{prev_tag}`.",
        ]
    else:
        sections = [f"{release} · {len(incoming)} commits."]
    sections.append("## Changes")
    sections.extend(grouped_changes(url, history, included_prs, covered))
    return "\n\n".join(sections)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True, help="Release tag or dry-run label")
    parser.add_argument("--target", default="HEAD", help="Commit or ref to release (default: HEAD)")
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "EternMaxwell/OGMR"))
    parser.add_argument("--server", default=os.environ.get("GITHUB_SERVER_URL", "https://github.com"))
    parser.add_argument("--base-branch", default="main", help="Base branch for merged pull requests")
    parser.add_argument("--output", type=Path, help="Write UTF-8 Markdown to this file instead of stdout")
    parser.add_argument("--no-gh", action="store_true", help="Skip GitHub pull request lookups")
    args = parser.parse_args()

    notes = release_notes(args.tag, args.target, args.repo, args.server, args.base_branch, args.no_gh)
    if args.output:
        args.output.write_text(notes + "\n", encoding="utf-8")
    else:
        print(notes)


if __name__ == "__main__":
    main()

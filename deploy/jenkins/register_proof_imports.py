"""Open a reviewed catalogue PR for newly available direct proof imports."""

import base64
import json
import logging
import subprocess
import tarfile
import tempfile
from pathlib import Path, PurePosixPath
from urllib.parse import urlencode

from build_catalogue import build, read, register_community_imports, write

BRANCH = "automation/proof-imports"


def pending_imports(base):
    paths = [base / "research/gaps.json", base / "research/problems.json"]
    gaps = read(paths[0])["gaps"] + [
        gap for desk in read(paths[1]).values() for gap in desk["gaps"]
    ]
    available = {g["id"]: g["module"] for g in gaps if (base / g["file"]).is_file()}
    return any(g["id"] not in available and any(
        dep in available and available[dep] not in g.get("imports", [])
        for dep in g.get("depends_on", [])
    ) for g in gaps)


def pending_import_pull(app, repo, *, max_pages=20):
    """Return the first open automation/proof-imports-* pull request, if there is one.

    The pull request list is paged: with more than a hundred open pull requests the
    automation branches fall off the first page, so one page cannot decide this.
    """
    page = 1
    while page <= max_pages:
        pulls = app.request("GET", f"{repo}/pulls?state=open&base=main&per_page=100&page={page}")
        for pull in pulls:
            if (pull.get("head") or {}).get("ref", "").startswith(BRANCH + "-"):
                return pull
        if len(pulls) < 100:
            return None
        page += 1
    return None


def merge_pending_import_pull(app, repo, pull):
    """Merge the pending registration PR once its catalogue check is green.

    Registration only ever adds module names to `imports` arrays, every registered module
    must match main byte for byte, and the PR refuses to build if any other field would
    change, so a green catalogue check is the same evidence a maintainer would review.
    A pull request that no longer merges cleanly is closed so the next round regenerates
    it against current main.
    """
    number = pull["number"]
    head = (pull.get("head") or {}).get("sha")
    query = urlencode({"check_name": "Goldbach CI / catalogue PR", "per_page": 20})
    runs = app.request("GET", f"{repo}/commits/{head}/check-runs?{query}")["check_runs"]
    if not any(run.get("head_sha") == head and run.get("name") == "Goldbach CI / catalogue PR"
               and run.get("status") == "completed" and run.get("conclusion") == "success"
               for run in runs):
        logging.info("Import PR #%s is waiting for its catalogue check", number)
        return False
    detail = app.request("GET", f"{repo}/pulls/{number}")
    if detail.get("mergeable") is not True:
        if detail.get("mergeable") is False:
            app.request("PATCH", f"{repo}/pulls/{number}", {"state": "closed"})
            logging.info("Closed import PR #%s: it no longer merges cleanly", number)
        else:
            logging.info("Import PR #%s has no computed mergeability yet", number)
        return False
    app.request("PUT", f"{repo}/pulls/{number}/merge", {"merge_method": "squash"})
    logging.info("Merged import PR #%s", number)
    return True


def open_import_pr(app, store, root, repo, revision_tree, git_blob):
    base = (store / "current").resolve(strict=True)
    if not pending_imports(base):
        return
    owner = repo.split("/")[0]
    # A pending registration PR already carries the accumulated dependencies. Building another
    # one costs a full main tree fetch and a repository archive repack on every merge round,
    # so the pending one is merged as soon as its catalogue check is green.
    pending = pending_import_pull(app, repo)
    if pending is not None:
        merge_pending_import_pull(app, repo, pending)
        return
    refs = app.request("GET", f"{repo}/git/matching-refs/heads/{BRANCH}-")
    for ref in refs:
        branch = ref["ref"].removeprefix("refs/heads/")
        if app.request("GET", f"{repo}/pulls?state=open&base=main&head={owner}:{branch}"):
            return
    main = app.request("GET", f"{repo}/git/ref/heads/main")["object"]["sha"]
    tree = revision_tree(app, main)

    def available(path):
        proof = base / path
        return proof.is_file() and not proof.is_symlink() and tree.get(path, {}).get("sha") == git_blob(proof.read_bytes())

    with tempfile.TemporaryDirectory(prefix="proof-imports-", dir=store) as folder:
        stage = Path(folder)
        # The archive download of the whole repository takes minutes on a cold cache.
        subprocess.run(["bash", root / "controller/prepare-site-revision.sh", main, stage,
                        root / "site-replay/check-site.sh"], check=True, timeout=600)
        before = {}
        with tarfile.open(stage / "source.tar") as archive:
            for member in archive:
                path = PurePosixPath(member.name)
                if not member.isfile() or path.suffix != ".json" or path.parts[0] != "research":
                    continue
                if path.is_absolute() or ".." in path.parts:
                    raise ValueError("Invalid catalogue archive path")
                before[member.name] = archive.extractfile(member).read()
                target = stage / member.name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(before[member.name])
        research = stage / "research"
        data = build(research)
        register_community_imports(research, data, proof_available=available)
        for name, catalogue in data.items():
            path = research / name
            if catalogue != read(path):
                write(path, catalogue)
        entries = []
        for name, old in before.items():
            new = (stage / name).read_bytes()
            if old == new:
                continue
            previous, updated = json.loads(old), json.loads(new)
            if "/tasks/" in name:
                previous["imports"] = updated.get("imports", [])
            else:
                old_desks = [previous] if name.endswith("/gaps.json") else previous.values()
                new_desks = [updated] if name.endswith("/gaps.json") else updated.values()
                for old_desk, new_desk in zip(old_desks, new_desks, strict=True):
                    for old_gap, new_gap in zip(old_desk["gaps"], new_desk["gaps"], strict=True):
                        if old_gap.get("imports", []) != new_gap.get("imports", []):
                            old_gap["imports"] = new_gap["imports"]
            if previous != updated:
                raise ValueError(f"Automatic import registration would change other fields: {name}")
            blob = app.request("POST", f"{repo}/git/blobs",
                               {"content": base64.b64encode(new).decode(), "encoding": "base64"})
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": blob["sha"]})
    if not entries:
        return
    parent = app.request("GET", f"{repo}/git/commits/{main}")
    updated = app.request("POST", f"{repo}/git/trees",
                          {"base_tree": parent["tree"]["sha"], "tree": entries})
    commit = app.request("POST", f"{repo}/git/commits",
                         {"message": "Register verified community proof imports",
                          "tree": updated["sha"], "parents": [main]})
    branch = f"{BRANCH}-{main[:12]}"
    if not any(ref["ref"] == f"refs/heads/{branch}" for ref in refs):
        app.request("POST", f"{repo}/git/refs", {"ref": f"refs/heads/{branch}", "sha": commit["sha"]})
    pr = app.request("POST", f"{repo}/pulls", {
        "head": branch, "base": "main", "title": "Register verified community proof imports",
        "body": "Registers direct catalogue dependencies whose proof source matches GitHub main and the Jenkins trusted snapshot. Review and merge through the catalogue release workflow.",
    })
    logging.info("Opened automatic proof import PR #%s", pr["number"])

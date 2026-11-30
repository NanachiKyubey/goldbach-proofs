"""Build one-file proof commits in a bare cache and fast-forward main once."""

import base64
import os
import subprocess
from pathlib import Path

from github_revision import REPO, SHA


class MainMoved(ValueError):
    pass


class ProofGit:
    url = "https://github.com/" + REPO.removeprefix("/repos/") + ".git"

    def __init__(self, cache, index, app):
        self.cache = Path(cache)
        self.app = app
        self.env = {**os.environ, "GIT_INDEX_FILE": str(index), "GIT_TERMINAL_PROMPT": "0",
                    "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_COMMITTER_NAME": "Goldbach CI", "GIT_COMMITTER_EMAIL": "goldbach-ci@users.noreply.github.com"}
        self.cache.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.git("init", "--bare", "--quiet")

    def git(self, *args, data=None, env=None, remote=False, check=True):
        variables = self.env | (env or {})
        if remote and self.url.startswith("https://"):
            value = base64.b64encode(("x-access-token:" + self.app.installation_token()).encode()).decode()
            variables.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraHeader",
                             GIT_CONFIG_VALUE_0="Authorization: Basic " + value)
        # A depth-1 fetch of main carries the Migrated snapshot now, which takes minutes.
        return subprocess.run(["git", "-c", "core.hooksPath=" + os.devnull, "-c", "credential.helper=",
                               "--literal-pathspecs", *args], cwd=self.cache, env=variables, input=data,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=check)

    def fetch(self):
        self.git("fetch", "--quiet", "--no-tags", "--depth=1", self.url,
                 "+refs/heads/main:refs/heads/upstream", remote=True)
        revision = self.git("rev-parse", "refs/heads/upstream").stdout.decode().strip()
        self.git("read-tree", revision)
        return revision

    def entries(self, revision, paths):
        wanted = set(paths)
        for path in paths:
            wanted.update(str(parent) for parent in Path(path).parents)
        result = self.git("ls-tree", "-rtz", revision, "--", "lean")
        entries = {}
        for line in result.stdout.split(b"\0"):
            if line:
                info, path = line.split(b"\t", 1)
                name = os.fsdecode(path)
                if name not in wanted:
                    continue
                mode, kind, sha = info.decode().split()
                entries[name] = {"mode": mode, "type": kind, "sha": sha}
        return entries

    def append(self, parent, path, content, expected_blob, message, author, email):
        blob = self.git("hash-object", "-w", "--stdin", data=content).stdout.decode().strip()
        if blob != expected_blob:
            raise OSError("Git did not preserve the verified bytes")
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}")
        tree = self.git("write-tree").stdout.decode().strip()
        sha = self.git("commit-tree", tree, "-p", parent, "-F", "-", data=message.encode(),
                       env={"GIT_AUTHOR_NAME": author, "GIT_AUTHOR_EMAIL": email}).stdout.decode().strip()
        change = self.git("diff-tree", "--no-commit-id", "--name-status", "-r", parent, sha).stdout
        if not SHA.fullmatch(sha) or change != f"A\t{path}\n".encode():
            raise OSError("Proof commit must add exactly its verified file")
        return sha

    def push(self, revision):
        result = self.git("push", "--porcelain", self.url, revision + ":refs/heads/main", remote=True, check=False)
        if result.returncode:
            if b"[rejected]" in result.stdout and (b"fetch first" in result.stdout or b"non-fast-forward" in result.stdout):
                raise MainMoved("main advanced before the proof batch was pushed")
            raise OSError("Git push failed; the next attempt will reconcile against main")

import hashlib
import io
import json
import os
import sqlite3
import sys
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch

import reconcile_proof_prs as backfill


class BackfillTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.base = self.root / "current"
        self.module = "Conjectures.Demo.One"
        self.path = "lean/Conjectures/Demo/One.lean"
        proof = b"verified source\n"
        self.digest = hashlib.sha256(proof).hexdigest()
        self.blob = backfill.git_blob(proof)
        file = self.base / self.path
        file.parent.mkdir(parents=True)
        file.write_bytes(proof)
        (self.base / "research").mkdir()
        task = {"id": "L-one", "module": self.module, "file": self.path}
        (self.base / "research/gaps.json").write_text(json.dumps({"gaps": [task]}))
        (self.base / "research/problems.json").write_text("{}")
        (self.base / "verified-imports.json").write_text(json.dumps({self.module: self.digest}))
        self.db = self.root / "deliveries.db"
        with closing(sqlite3.connect(self.db)) as db, db:
            db.executescript("""
                CREATE TABLE proof_merges (job_id, state);
                CREATE TABLE desk_runs (job_id, run_id);
                CREATE TABLE desk_outbox (run, attempt, delivered, payload);
            """)
        self.tree = {self.path: {"type": "blob", "mode": "100644", "sha": self.blob}}
        self.main_sha = "c" * 40
        self.head = "d" * 40
        self.file_sha = self.blob
        self.pr = {"number": 11, "head": {"sha": self.head}, "state": "open", "draft": False,
                   "base": {"ref": "main", "repo": {"full_name": backfill.REPO[7:]}},
                   "user": {"login": "Alice"}, "changed_files": 1}
        self.app = Mock()
        self.app.request.side_effect = self.github

    def github(self, method, path, *args):
        if path.endswith("/git/ref/heads/main"):
            return {"object": {"sha": self.main_sha}}
        if path.endswith("/git/commits/" + self.main_sha):
            return {"sha": self.main_sha, "tree": {"sha": "f"*40}}
        if "/git/trees/" in path:
            return {"sha": "f"*40, "truncated": False,
                    "tree": [dict(entry, path=path) for path, entry in self.tree.items()]}
        if "/pulls?" in path:
            return [self.pr]
        if "/pulls/11/files?" in path:
            return [{"filename": self.path, "sha": self.file_sha, "status": "added"}]
        if method == "GET" and path.endswith("/pulls/11"):
            return self.pr
        if "/contents/" in path:
            return {"type": "file", "sha": self.tree[self.path]["sha"]}
        if method == "GET" and "/comments?" in path:
            return []
        if method == "POST" and path.endswith("/comments"):
            return {"id": 1}
        if method == "PATCH" and path.endswith("/pulls/11"):
            self.pr["state"] = args[0]["state"]
            return self.pr
        self.fail((method, path, args))

    def run_cli(self, *args, reply=None):
        secret = self.root / "secret"
        secret.write_bytes(b"test")
        argv = ["reconcile", "--store", str(self.root), "--database", str(self.db), "--private-key", "test",
                "--desk-url", "https://desk", "--desk-secret-file", str(secret), *args]
        output = io.StringIO()
        terminal_input = io.StringIO(reply or "")
        terminal_input.isatty = output.isatty = lambda: reply is not None
        with patch.object(sys, "argv", argv), patch.object(backfill, "GitHubApp", return_value=self.app) as auth:
            with patch.object(sys, "stdin", terminal_input), redirect_stdout(output):
                backfill.main()
        if reply is not None:
            return output.getvalue(), [call.kwargs["permissions"]["pull_requests"] for call in auth.call_args_list]
        self.assertEqual(auth.call_args.kwargs["permissions"]["pull_requests"],
                         "write" if "--apply-plan" in args else "read")
        return [json.loads(line) for line in output.getvalue().splitlines()]

    def test_exact_pr_preview_and_cancel(self):
        row, = self.run_cli("--pr", "11")
        self.assertEqual((row["pr"], row["result"]), (11, "would close"))
        output, permissions = self.run_cli("--pr", "11", reply="\n")
        self.assertIn("已取消", output)
        self.assertEqual(permissions, ["read"])
        self.assertTrue(all(c.args[0] == "GET" and "/pulls?" not in c.args[1]
                            for c in self.app.request.call_args_list))

    @unittest.skipUnless(os.name == "posix", "the controller uses a POSIX writer lock")
    def test_terminal_confirmation_revalidates_and_closes(self):
        output, permissions = self.run_cli(reply="y\n")
        self.assertEqual(permissions, ["read", "write"])
        self.assertIn("#11  would close", output)
        self.assertIn("#11  closed", output)
        self.assertEqual(self.pr["state"], "closed")

    def test_no_arguments_on_ci_previews_the_entire_backlog_and_requires_confirmation(self):
        source, output = io.StringIO(""), io.StringIO()
        source.isatty = output.isatty = lambda: True
        with patch.object(sys, "argv", ["reconcile_proof_prs.py"]), patch.object(sys, "stdin", source), redirect_stdout(output):
            with patch.object(backfill, "process", return_value=[{"pr": 8, "result": "would close"}]) as process:
                backfill.main()
        process.assert_called_once()
        args, rows, limit = process.call_args.args
        self.assertIsNone(rows)
        self.assertIsNone(limit)
        self.assertFalse(process.call_args.kwargs["apply"])
        self.assertEqual(args.database, Path("/var/lib/goldbach-ci-webhook/deliveries.db"))

    def test_rate_limit_retries_after_cooldown(self):
        operation = Mock(side_effect=[backfill.RateLimited(105), "ok"])
        with patch.object(backfill.time, "time", return_value=100), patch.object(backfill.time, "sleep") as sleep:
            self.assertEqual(backfill.wait_for_quota(operation), "ok")
        sleep.assert_called_once_with(5)

    def test_preview_requires_both_main_and_verified_snapshot(self):
        row, = self.run_cli()
        self.assertEqual((row["result"], row["evidence"], row["run"]), ("would close", "identical verified file", 0))
        self.assertNotIn("verdict", row)
        self.tree[self.path]["sha"] = "e" * 40
        self.assertIn("no verified publication", self.run_cli()[0]["result"])
        self.tree[self.path]["sha"] = self.blob
        (self.base / self.path).write_bytes(b"changed")
        self.assertIn("no verified publication", self.run_cli()[0]["result"])
        self.assertTrue(all(c.args[0] == "GET" for c in self.app.request.call_args_list))

    @unittest.skipUnless(os.name == "posix", "the controller uses a POSIX writer lock")
    def test_reviewed_apply_rechecks_head_publication_and_rerun(self):
        row, = self.run_cli()
        plan = self.root / "plan.jsonl"
        plan.write_text(json.dumps(row))
        self.pr["head"]["sha"] = "1" * 40
        self.assertEqual(self.run_cli("--apply-plan", str(plan))[0]["result"], "closed or changed")
        self.pr["head"]["sha"] = self.head
        plan.write_text(json.dumps(dict(row, blob="0"*40)))
        self.assertIn("changed since preview", self.run_cli("--apply-plan", str(plan))[0]["result"])
        self.assertTrue(all(c.args[0] == "GET" for c in self.app.request.call_args_list))
        plan.write_text(json.dumps(row))
        self.assertEqual(self.run_cli("--apply-plan", str(plan))[0]["result"], "closed")
        self.assertEqual(self.run_cli("--apply-plan", str(plan))[0]["result"], "closed or changed")
        self.assertEqual([c.args[0] for c in self.app.request.call_args_list if c.args[0] != "GET"], ["POST", "PATCH"])
        body, = [c.args[2]["body"] for c in self.app.request.call_args_list if c.args[0] == "POST"]
        self.assertNotIn("also accepted", body)

    def test_different_bytes_need_published_run_and_desk_match(self):
        self.file_sha = "a" * 40
        self.assertIn("no matching registered", self.run_cli()[0]["result"])
        record = {"kind": "prove", "verdict": "ACCEPTED", "lemma_id": "L-one", "run_id": 31,
                  "manifest": {"rests_on": [{"module": self.module, "sha256": self.digest}]}}
        with closing(sqlite3.connect(self.db)) as db, db:
            db.execute("INSERT INTO proof_merges VALUES (2, 'merged')")
            db.execute("INSERT INTO desk_runs VALUES (2, 31)")
            db.execute("INSERT INTO desk_outbox VALUES (31, 1, 1, ?)", (json.dumps(record),))
        sibling = {"pr": 11, "head": self.head, "handle": "alice", "accepted": 0, "checking": 0, "cursor": 2}
        with patch.object(backfill, "siblings", return_value=[sibling]):
            self.assertEqual(self.run_cli()[0]["evidence"], "registered frozen proposition")
            sibling["accepted"] = 1
            row, = self.run_cli()
            self.assertEqual((row["result"], row["verdict"]), ("would close", "ACCEPTED"))
            sibling["checking"] = 1
            self.assertEqual(self.run_cli()[0]["result"], "checking")
            sibling["handle"] = "other"
            self.assertIn("no matching registered", self.run_cli()[0]["result"])

    def test_pagination_and_resume(self):
        app = Mock()
        app.request.side_effect = [
            [dict(self.pr, number=n) for n in range(1, 101)], [dict(self.pr, number=102)]]
        self.assertEqual([r["pr"] for r in backfill.open_heads(app, 99)], [100, 102])
        self.assertIn("page=2", app.request.call_args.args[1])
        plan = self.root / "plan.jsonl"
        rows = [{"pr": n, "head": self.head, "result": "would close" if n != 12 else "checking"}
                for n in (11, 12, 15)]
        plan.write_text("\n".join(map(json.dumps, rows)))
        self.assertEqual(list(backfill.read_plan(plan, 11)), [rows[-1]])

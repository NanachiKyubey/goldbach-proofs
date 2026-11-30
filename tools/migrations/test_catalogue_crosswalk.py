import importlib.util
import json
import sqlite3
import tempfile
import unittest
from pathlib import Path


MODULE_PATH = Path(__file__).with_name("catalogue-crosswalk.py")
SPEC = importlib.util.spec_from_file_location("catalogue_crosswalk", MODULE_PATH)
CATALOGUE_CROSSWALK = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(CATALOGUE_CROSSWALK)


class RepairCutImportsTests(unittest.TestCase):
    def create_database(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        path = Path(directory) / "desk.sqlite3"
        with sqlite3.connect(path) as connection:
            connection.execute("CREATE TABLE cut_tasks (id TEXT PRIMARY KEY, descriptor TEXT NOT NULL)")
        return path

    def test_repair_is_transactional_and_idempotent(self):
        path = self.create_database()
        legacy = "PEqualNP.Outside.L_goldbach_frontier_skirt_polylog_moduli"
        canonical = "Conjectures.Goldbach.FrontierSkirtPolylogModuli"
        original = {
            "id": "L-goldbach-cut-example",
            "statement": "True",
            "imports": [legacy, canonical, "Conjectures.Goldbach.WideSignedRemainderBridge"],
            "cut_origin": {"run": 17},
        }
        untouched = {"id": "L-goldbach-cut-clean", "imports": [canonical]}
        with sqlite3.connect(path) as connection:
            connection.executemany(
                "INSERT INTO cut_tasks VALUES (?, ?)",
                [(original["id"], json.dumps(original)), (untouched["id"], json.dumps(untouched))],
            )

        aliases = {legacy: canonical}
        self.assertEqual(CATALOGUE_CROSSWALK.repair_cut_imports(path, aliases), 1)
        with sqlite3.connect(path) as connection:
            repaired = json.loads(connection.execute(
                "SELECT descriptor FROM cut_tasks WHERE id=?", (original["id"],)
            ).fetchone()[0])
            kept = json.loads(connection.execute(
                "SELECT descriptor FROM cut_tasks WHERE id=?", (untouched["id"],)
            ).fetchone()[0])
        self.assertEqual(repaired["imports"], [canonical, "Conjectures.Goldbach.WideSignedRemainderBridge"])
        self.assertEqual(repaired["statement"], original["statement"])
        self.assertEqual(repaired["cut_origin"], original["cut_origin"])
        self.assertEqual(kept, untouched)
        self.assertEqual(CATALOGUE_CROSSWALK.repair_cut_imports(path, aliases), 0)

    def test_invalid_descriptor_rolls_back_all_updates(self):
        path = self.create_database()
        legacy = "PEqualNP.Outside.L_goldbach_frontier_skirt_polylog_moduli"
        with sqlite3.connect(path) as connection:
            connection.executemany(
                "INSERT INTO cut_tasks VALUES (?, ?)",
                [
                    ("first", json.dumps({"imports": [legacy]})),
                    ("second", "not-json"),
                ],
            )

        with self.assertRaises(json.JSONDecodeError):
            CATALOGUE_CROSSWALK.repair_cut_imports(
                path, {legacy: "Conjectures.Goldbach.FrontierSkirtPolylogModuli"}
            )
        with sqlite3.connect(path) as connection:
            stored = connection.execute(
                "SELECT descriptor FROM cut_tasks WHERE id='first'"
            ).fetchone()[0]
        self.assertEqual(json.loads(stored)["imports"], [legacy])


if __name__ == "__main__":
    unittest.main()

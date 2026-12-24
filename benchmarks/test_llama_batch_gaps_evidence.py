"""The reader of the gaps accepts its record and refuses a changed one."""

import copy
import json
import unittest

from llama_batch_gaps_evidence import EVIDENCE, check


class Reader(unittest.TestCase):
    def setUp(self):
        self.record, self.grid = (
            json.loads((EVIDENCE / f"llama-batch-{n}.json").read_text())
            for n in ("gaps", "grid")
        )

    def refused(self, change):
        record = copy.deepcopy(self.record)
        change(record)
        with self.assertRaises(SystemExit):
            check(record, self.grid)

    def test_accepts_the_record(self):
        self.assertTrue(check(self.record, self.grid))

    def test_refuses_another_program_or_model(self):
        self.refused(lambda r: r.update({"one-order": "0" * 64}))
        self.refused(lambda r: r.update(source="0" * 64))
        self.refused(lambda r: r["models"].update({"smol-f16": "0" * 64}))

    def test_refuses_a_gap_that_is_closed(self):
        def closed(r):
            for row in r["products"]["on"]:
                row["differ"] = 0

        self.refused(closed)
        self.refused(lambda r: r["grids"]["on"]["sliding window"][3].update(differ=0))

    def test_refuses_a_run_in_which_everything_differs(self):
        def broken(r):
            for row in r["products"]["on"]:
                row["differ"] = row["words"]

        self.refused(broken)

    def test_refuses_missing_rows(self):
        self.refused(lambda r: r["products"]["off"].pop())


if __name__ == "__main__":
    unittest.main()

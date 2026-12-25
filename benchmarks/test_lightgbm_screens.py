"""The tables of the LightGBM study: a wrong number on the page or in the record must not pass."""

import json
import unittest
from unittest import mock

import lightgbm_screens as reader


class Screens(unittest.TestCase):
    def test_wrong_record(self):
        record = json.loads(reader.RECORD.read_text())
        reader.main()
        runs = record["screens"]["last run"]["output"]["runs"]
        [at] = [
            i
            for i, line in enumerate(runs)
            if line.startswith("california 15 319 8 1024 2552 23 again pass 0.97")
        ]
        runs[at] = runs[at].replace(" 0.97", " 0.87")
        with mock.patch.object(reader, "RECORD") as path:
            path.read_text.return_value = json.dumps(record)
            with self.assertRaisesRegex(ValueError, "5 of 12"):
                reader.main()

    def test_lowest_of_four(self):
        speeds = {"again 1024": 1.4, "again 16384": 1.3, "again-alt 1024": 1.2}
        lines = [
            f"covtype 15 320 1 {asked} 960 {seed} {place} pass {speed + near} 9 9"
            for key, speed in (speeds | {"again-alt 16384": 1.5}).items()
            for place, asked in [key.split()]
            for seed, near in ((5, -0.5), (23, 0), (71, 0.5))
        ]
        want = "| 15 | 320 | 1.20 | void | void | void |"
        self.assertEqual(list(reader.last_run(lines)), [want])


if __name__ == "__main__":
    unittest.main()

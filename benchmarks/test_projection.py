"""Make the projection timing checks fail even without the CSV commitment."""

import unittest

import projection


class ProjectionData(unittest.TestCase):
    def test_structure(self):
        data = projection.RAW.read_bytes()
        projection.commitments(data)
        self.assertEqual(len(projection.read_times(data)), 180)
        lines = data.splitlines(keepends=True)
        for mutation in (
            b"".join(lines[:-1]),
            data + lines[-1],
            data.replace(b"dp4a", b"integer", 1),
            data.replace(b",-2,", b",27,", 1),
            b"".join([lines[0], lines[2], lines[1], *lines[3:]]),
            data.replace(b"3.82153606", b"inf", 1),
            data.replace(b"3.82153606", b"-1", 1),
        ):
            with self.assertRaises(ValueError):
                projection.read_times(mutation)

    def test_plausible_corruption(self):
        data = projection.RAW.read_bytes().replace(b"3.82153606", b"3.82153607", 1)
        self.assertEqual(len(projection.read_times(data)), 180)
        with self.assertRaises(ValueError):
            projection.commitments(data)

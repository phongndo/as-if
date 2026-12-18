import ctypes as ct
import unittest

from trial import Buffer, digest


class BufferTests(unittest.TestCase):
    def test_alignment_and_ownership(self):
        for offset in (0, 2, 4, 60):
            buf = Buffer(33, offset)
            self.assertEqual(buf.ptr.value % 64, offset)
            self.assertEqual(bytes(buf.view), bytes(33))
            buf.clear(0xA5)
            self.assertEqual(digest(buf.view), digest(bytes([0xA5]) * 33))
            ct.memset(buf.ptr.value + 32, 0xFF, 1)
            self.assertEqual(buf.view[-1], 0xFF)
            self.assertEqual(bytes(buf.buf).count(b"\0"), 63 + offset)


if __name__ == "__main__":
    unittest.main()

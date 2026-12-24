"""Plant the options of Nix's compilers, and missing ones of a release, and require that release_build.py sees each."""

import unittest

import release_build

PLAIN = "endbr64 / sub $0x8,%rsp / call 10 <g> / add $0x8,%rsp / ret"
SYMBOLS = "                 U __stack_chk_fail@GLIBC_2.4\n                 U __memcpy_chk@GLIBC_2.3.4\n"


def listing(*functions):
    """What objdump prints for these functions, with one instruction between slashes."""
    out = ["", "f.o:     file format elf64-x86-64", "", ""]
    for i, body in enumerate(functions):
        out.append(f"{i:016x} <f{i}>:")
        out += [f"  {i:x}{j:02x}:\t{x}" for j, x in enumerate(body.split(" / "))] + [""]
    return "\n".join(out)


def faults(body, times=1000, symbols=SYMBOLS):
    """The faults of 1,000 plain functions and TIMES functions with this body."""
    text = listing(*[PLAIN] * 1000, *[body] * times)
    return release_build.faults(release_build.traces(text), symbols)


class ReleaseBuildTest(unittest.TestCase):
    def test_a_release_passes(self):
        self.assertEqual(faults(PLAIN), [])

    def test_each_option_of_nix_is_seen(self):
        for body, fault in (
            ("endbr64 / push %rbp / mov %rsp,%rbp / pop %rbp / ret", "frame pointers"),
            ("endbr64 / push %rbp / xor %eax,%eax / mov %rsp,%rbp / pop %rbp / ret", "frame pointers"),
            ("endbr64 / xor %edx,%edx / xor %ecx,%ecx / ret", "registers cleared before returns"),
        ):  # fmt: skip
            self.assertEqual(faults(body), [fault])

    def test_a_few_frame_pointers_are_allowed(self):
        body = "endbr64 / push %rbp / mov %rsp,%rbp / mov %rdi,-0x8(%rbp) / pop %rbp / ret"  # fmt: skip
        self.assertEqual(faults(body, 40), [])  # 3.8% of 1,040
        self.assertEqual(faults(body, 60), ["frame pointers"])  # 5.7% of 1,060

    def test_what_a_release_has_too(self):
        for body in (
            "endbr64 / push %rbp / mov %rsp,%rbp / and $0xffffffffffffffc0,%rsp / leave / ret",
            "endbr64 / push %rbp / mov %rsp,%rbp / sub %rax,%rsp / leave / ret",
            "endbr64 / xor %eax,%eax / ret",
        ):
            self.assertEqual(faults(body), [])

    def test_each_missing_option_is_seen(self):
        self.assertEqual(faults("mov %rdi,%rax / ret", 1001), ["no marked jump targets"])  # fmt: skip
        self.assertEqual(faults(PLAIN, symbols="U __memcpy_chk\n"), ["no check of the stack"])  # fmt: skip
        self.assertEqual(faults(PLAIN, symbols="U __stack_chk_fail\n"), ["no check of memory calls"])  # fmt: skip

    def test_an_empty_listing_is_refused(self):
        self.assertIn("no code", release_build.faults(release_build.traces(""), SYMBOLS))  # fmt: skip


if __name__ == "__main__":
    unittest.main()

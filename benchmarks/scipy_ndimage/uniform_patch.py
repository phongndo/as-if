"""Extract the uniform-filter change without changing the archived GCC patch.

The generated ordinary patch contains no instrumentation. The experiment
also builds a copy with an explicit, separately recorded tracing diff.
"""

import difflib
import hashlib
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PATCH = "a486c60d0d4dc710b160d40885e33d499d84a0cafb9a9ee187a5444aaae0e457"
FILES = ("ni_filters.c", "ni_support.c", "ni_support.h")


def replace(text, anchor, body):
    if text.count(anchor) != 1:
        raise ValueError(f"expected a single patch anchor {anchor!r}")
    return text.replace(anchor, body)


def cut(text, start, stop):
    first = text.index(start)
    return text[first : text.index(stop, first)]


def filters(source, helper):
    marker = "int\nNI_UniformFilter1D("
    begin = source.index(marker)
    end = source.index("\n}", begin)
    body = source[begin:end]
    body = replace(
        body,
        "    lines = -1;",
        """    lines = _uniform_capacity(input, output, axis, filter_size, mode, origin);
    const int grouped = lines > 0;""",
    )
    body = replace(
        body,
        "if (!NI_ArrayToLineBuffer(&iline_buffer, &lines, &more))",
        """if (!(grouped ? NI_ArrayToLineGroups(&iline_buffer, &lines, &more)
                      : NI_ArrayToLineBuffer(&iline_buffer, &lines, &more)))""",
    )
    body = replace(
        body,
        """        /* iterate over the lines in the buffers: */
        for(kk = 0; kk < lines; kk++)""",
        """        kk = 0;
        if (grouped) {
            kk = _uniform_filter_groups(&iline_buffer, &oline_buffer, lines,
                                        length, filter_size);
        }
        /* The remaining lines are contiguous in each buffer. */
        for(; kk < lines; kk++)""",
    )
    body = replace(
        body,
        "if (!NI_LineBufferToArray(&oline_buffer))",
        """if (!(grouped ? NI_LineGroupsToArray(&oline_buffer)
                      : NI_LineBufferToArray(&oline_buffer)))""",
    )
    return (
        source[:begin]
        + (HERE / "capacity.h").read_text()
        + "\n"
        + helper
        + body
        + source[end:]
    )


def instrument(text):
    marker = "int\nNI_UniformFilter1D("
    prefix, body = text.split(marker)
    body = marker + body
    end = body.index("\n}")
    body, suffix = body[:end], body[end:]

    # Keep both of the original allocation capacities, before lines is
    # overwritten with the actual number of lines returned by a copy.
    def before(marker, code):
        nonlocal body
        body = replace(body, marker, code + "\n" + marker)

    before(
        "    if (!NI_AllocateLineBuffer(output",
        "    const npy_intp input_capacity = lines;",
    )
    before(
        "    NPY_BEGIN_THREADS;",
        """    const npy_intp capacity = lines;
    const int inplace = PyArray_DATA(input) == PyArray_DATA(output);""",
    )
    before("    NPY_BEGIN_THREADS_DEF;", "    int invalid = 0;")
    body = replace(
        body,
        "        kk = 0;",
        """        if (input_capacity != capacity ||
                (grouped && !_uniform_ready(&iline_buffer, &oline_buffer, ibuffer,
                                           obuffer, capacity, lines, length, filter_size))) {
            invalid = 1;
            goto exit;
        }
        /* Zero is a legal return on a short visit. A missing call is not. */
        kk = grouped ? -1 : 0;""",
    )
    before(
        "        /* The remaining lines",
        """        const npy_intp completed = kk;
        if (completed != (grouped ? lines - lines % NI_LINE_GROUP : 0)) {
            invalid = 1;
            goto exit;
        }""",
    )
    before(
        "        /* copy lines from buffer to array: */",
        """        _uniform_visit(&iline_buffer, &oline_buffer, axis, length,
                       filter_size, grouped, lines, completed, kk, inplace, more);""",
    )
    before(
        "    free(ibuffer);",
        """    if (invalid) {
        _trace.actual.invalid |= 4;
        PyErr_SetString(PyExc_RuntimeError, "invalid uniform helper call");
    }""",
    )
    return prefix + (HERE / "uniform_trace.h").read_text() + "\n" + body + suffix


def diff(a, b):
    for name in FILES:
        common = f"scipy/ndimage/src/{name}"
        yield from difflib.unified_diff(
            (a / name).read_text().splitlines(True),
            (b / name).read_text().splitlines(True),
            f"a/{common}",
            f"b/{common}",
        )


def prepare(out: Path, source: Path):
    patch = (HERE / "lines.patch").read_bytes()
    if hashlib.sha256(patch).hexdigest() != PATCH:
        raise ValueError("unexpected lines.patch")
    # The earlier study's complete source change, built with the same
    # tools as the new caller. Do not reuse historical timing records.
    previous = out / "previous"
    shutil.copytree(source, previous)
    subprocess.run(
        ["patch", "-p4", "--fuzz=0", "--batch", "--quiet"],
        cwd=previous,
        input=patch,
        check=True,
    )
    ordinary, checked = out / "grouped", out / "checked"
    shutil.copytree(source, ordinary)
    # Reuse precisely the original two helper definitions. The unrelated
    # correlation, interpolation and generic copy changes stay out.
    block = cut(
        patch.decode(),
        "+/* Applies the uniform filter to a group",
        " int\n NI_UniformFilter1D(",
    ).splitlines(True)
    if not block or any(not line.startswith("+") for line in block):
        raise ValueError("expected added uniform helpers only")
    helper = "".join(line[1:] for line in block)
    body = filters((source / "ni_filters.c").read_text(), helper)
    (ordinary / "ni_filters.c").write_text(body)
    header = (source / "ni_support.h").read_text()
    declaration = "int NI_LineBufferToArray(NI_LineBuffer*);"
    addition = """

/* For C-contiguous float32 images, reflect borders and the uniform filter.
 * A group stores element i of line k at i * NI_LINE_GROUP + k. The remaining
 * lines each occupy a contiguous run in the buffer. */
#define NI_LINE_GROUP 16
int NI_ArrayToLineGroups(NI_LineBuffer*, npy_intp*, int*);
int NI_LineGroupsToArray(NI_LineBuffer*);"""
    (ordinary / "ni_support.h").write_text(
        replace(header, declaration, declaration + addition)
    )
    support = (source / "ni_support.c").read_text()
    marker = "NI_CoordinateList* NI_InitCoordinateList("
    copies = (HERE / "contiguous.h").read_text()
    (ordinary / "ni_support.c").write_text(
        replace(support, marker, copies + "\n" + marker)
    )
    shutil.copytree(ordinary, checked)
    (checked / "ni_filters.c").write_text(instrument(body))
    for a, b, name in ((source, ordinary, "uniform"), (ordinary, checked, "trace")):
        raw = "".join(diff(a, b)).encode()
        (out / f"{name}.patch").write_bytes(raw)
        with TemporaryDirectory(dir=out) as stage:
            replay = Path(stage) / "src"
            shutil.copytree(a, replay)
            subprocess.run(
                ["patch", "-p4", "--fuzz=0", "--batch", "--quiet"],
                cwd=replay,
                input=raw,
                check=True,
            )
            for path in b.iterdir():
                if (
                    path.is_file()
                    and path.read_bytes() != (replay / path.name).read_bytes()
                ):
                    raise ValueError(f"patch replay differs for {path.name}")

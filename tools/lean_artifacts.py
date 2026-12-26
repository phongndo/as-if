"""Partition, assemble and check the pinned Lake outputs used by Linux CI.

A shard may build many imports for its checks. Only the owner publishes a
module. No download is allowed to overwrite the output of another shard.
Only a consumer that has finished its suite can have native test outputs.
Hashes link stages of one workflow. They cannot establish a trusted builder.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import stat
from dataclasses import dataclass
from pathlib import Path

if __package__:
    from tools import replay_shards as replay
else:
    import replay_shards as replay

BUILD = Path(".lake/build")
INCOMING = Path("build/lean-shards")
MANIFEST = "replay.json"
SEAL = "assembled.json"
# Lean 4.37.0 legacy modules. Preserve Lake's dependency trace, object and
# interface digests, and the IR needed by the two native oracle programs.
FACETS = {
    "lib/lean": ("olean", "olean.hash", "ilean", "ilean.hash", "trace"),
    "ir": ("c", "c.hash", "setup.json"),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def reject_links(*paths: Path) -> None:
    for path in paths:
        require(not path.is_symlink(), f"unexpected symlink {path}")


def regular(path: Path) -> None:
    mode = path.lstat().st_mode
    require(not stat.S_ISLNK(mode), f"unexpected symlink {path}")
    require(stat.S_ISREG(mode), f"expected regular file {path}")


def digest(path: Path) -> str:
    regular(path)
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def object_name(module: str) -> str:
    return f"lib/lean/{module.replace('.', '/')}.olean"


def objects(folder: Path, modules) -> dict[str, str]:
    result = {}
    for name in modules:
        path = folder / object_name(name)
        # leanchecker also reads .server and .private when present. None
        # of this library's sources use Lean's multi-part module mode.
        for suffix in (".server", ".private"):
            part = Path(str(path) + suffix)
            require(
                not (part.exists() or part.is_symlink()), f"unexpected Lean part {part}"
            )
        result[name] = digest(path)
    return result


def native_files(modules):
    """The oracle executables compile generated C after the handoff."""
    return {
        f"ir/{module.replace('.', '/')}.{suffix}"
        for module in modules
        for suffix in ("c", "c.hash")
    }


def paths(owned):
    return {
        f"{folder}/{name.replace('.', '/')}.{suffix}"
        for name in owned
        for folder, suffixes in FACETS.items()
        for suffix in suffixes
    }


@dataclass(frozen=True)
class Plan:
    sources: str
    modules: list[str]
    closures: dict[str, set[str]]
    built: list[list[str]]
    owned: list[list[str]]
    checked: list[list[str]]
    rest: list[str]


def source_digest(root: Path, modules: list[str]) -> str:
    """Bind every shard to the same ordered inputs, even outside its imports."""
    sources = hashlib.sha256()
    for name in [
        "lean-toolchain",
        "lakefile.toml",
        *(m.replace(".", "/") + ".lean" for m in modules),
    ]:
        sources.update(f"{digest(root / name)}  {name}\n".encode())
    return sources.hexdigest()


def distribution(root: Path, count: int) -> Plan:
    modules = replay.discover_modules(root)
    require(1 <= count <= len(modules), "invalid number of Lean artifacts")
    closures = replay.read_closures(modules, root)
    replay.require_root(closures, "AsIf")
    *groups, rest = replay.split(closures, count)
    # Every numbered replay owns its own objects. A module in rest may
    # already be needed by several builds. Use its first builder only.
    remaining = set(rest)
    built = []
    owned = []
    checked = []
    for group in groups:
        inputs = set().union(*(closures[name] for name in group))
        built.append(sorted(inputs))
        extra = remaining & inputs
        remaining -= extra
        owned.append(sorted(set(group) | extra))
        checked.append(replay.drop_import_lists(group, modules, root))
    deferred = replay.drop_import_lists(rest, modules, root)
    require(
        rest == replay.select_shard(closures, "rest"),
        "deferred modules differ from the replay consumer",
    )
    all_checks = [name for group in [*checked, deferred] for name in group]
    require(
        sorted(all_checks) == replay.drop_import_lists(modules, modules, root),
        "incorrect Lean replay partition",
    )
    return Plan(
        source_digest(root, modules), modules, closures, built, owned, checked, deferred
    )


def unique(items):
    d = dict(items)
    require(len(d) == len(items), "duplicate Lean manifest key")
    return d


def check_imports(
    folder: Path, modules: list[str], closures: dict[str, set[str]], *, local=False
) -> None:
    """Match each module's transitive project imports to Lake's actual inputs.

    No intersection with the discovered sources here. Even a stale AsIf
    import with no corresponding source must invalidate the handoff.
    """
    folder = folder.resolve()
    for name in modules:
        path = folder / "ir" / (name.replace(".", "/") + ".setup.json")
        regular(path)
        setup = json.loads(path.read_bytes(), object_pairs_hook=unique)
        require(
            isinstance(setup, dict)
            and setup.get("name") == name
            and setup.get("isModule") is False
            and isinstance(setup.get("importArts"), dict),
            f"invalid Lake setup for {name}",
        )
        arts = setup["importArts"]
        project = {key for key in arts if key.partition(".")[0] == "AsIf"}
        planned = closures[name] - {name}
        if planned != project:
            raise ValueError(
                f"Lake imports differ for {name}: missing {sorted(planned - project)}, "
                f"extra {sorted(project - planned)}"
            )
        # Lake 4.37 records the producer's absolute paths. Check the exact
        # local .olean before and after replay. On another runner only its
        # project-relative suffix is stable.
        for dep in project:
            obj = object_name(dep)
            match arts[dep]:
                case [[str(source)]]:
                    valid = (
                        source == str(folder / obj)
                        if local
                        else source.startswith("/")
                        and source.endswith(f"/{BUILD}/{obj}")
                    )
                case _:
                    valid = False
            require(valid, f"unexpected Lake artifact for {dep} imported by {name}")


def consumer_output(name: str, expected: set[str]) -> bool:
    """Lake builds tests.oracle.CoreRun and Core64Run from the sealed C."""
    if name.startswith(("bin/", "lib/lean/tests/", "ir/tests/")):
        return True
    stem, marker, suffix = name.partition(".c.o")
    return (
        bool(marker)
        and stem + ".c" in expected
        and (not suffix or suffix.startswith("."))
    )


def check_tree(folder: Path, expected: set[str], *, after_use=False) -> None:
    """Inventory the whole tree before reading any transferred file."""
    reject_links(folder.parent, folder)
    parents = {Path(name).parent for name in expected}
    directories = parents | {d for path in parents for d in path.parents}
    missing = expected.copy()
    pending = [folder]
    while pending:
        for path in pending.pop().iterdir():
            relative = path.relative_to(folder)
            mode = path.lstat().st_mode
            require(not stat.S_ISLNK(mode), f"unexpected symlink {path}")
            if stat.S_ISDIR(mode):
                require(
                    after_use or relative in directories,
                    f"wrong files in {folder}: unexpected directory {relative}",
                )
                pending.append(path)
                continue
            require(stat.S_ISREG(mode), f"expected regular file {path}")
            name = relative.as_posix()
            if name in missing:
                missing.remove(name)
            elif name.endswith((".olean.server", ".olean.private")):
                raise ValueError(f"unexpected Lean part {path}")
            elif not (after_use and consumer_output(name, expected)):
                raise ValueError(
                    f"wrong files in {folder}: unexpected project artifact {name}"
                )
    if missing:
        raise ValueError(
            f"wrong files in {folder}: missing project artifacts {sorted(missing)[:5]}"
        )


def link(source: Path, target: Path) -> None:
    regular(source)
    target.parent.mkdir(exist_ok=True, parents=True)
    # CI stages and assembles on the same filesystem. Linking is exclusive.
    os.link(source, target)


def write(folder: Path, manifest) -> None:
    with (folder / MANIFEST).open("x") as f:
        json.dump(manifest, f, sort_keys=True, indent=1)
        f.write("\n")


def stage(
    root: Path,
    choice: str,
    out: Path,
    verified: list[str],
    before: dict[str, str],
    *,
    before_sources: str,
):
    """Called by replay_shards only after all individual checks succeeded."""
    index, count = map(int, choice.split("/"))
    plan = distribution(root, count)
    require(
        plan.sources == before_sources,
        "Lean sources changed during build or replay",
    )
    require(
        1 <= index <= count and verified == plan.checked[index - 1],
        "wrong replay list",
    )
    build = root / BUILD
    reject_links(build.parent, build, out.parent, out)
    check_imports(build, plan.built[index - 1], plan.closures, local=True)
    require(
        before == objects(build, plan.built[index - 1]),
        "Lean object or dependency changed during replay",
    )
    out.mkdir(exist_ok=False, parents=True)
    files = {}
    for name in sorted(paths(plan.owned[index - 1])):
        link(build / name, out / name)
        files[name] = digest(out / name)
    require(
        all(files[object_name(name)] == before[name] for name in plan.owned[index - 1]),
        "Lean object changed during staging",
    )
    write(
        out,
        {
            "sources": plan.sources,
            "shard": choice,
            "checked": verified,
            "objects": before,
            "files": files,
        },
    )
    check_tree(out, paths(plan.owned[index - 1]) | {MANIFEST})
    print(f"Staged {len(plan.owned[index - 1])} modules for {choice}")


def install(root: Path, count: int):
    plan = distribution(root, count)
    inbox, build = root / INCOMING, root / BUILD
    reject_links(inbox.parent, inbox, build.parent, build)
    require(
        {p.name for p in inbox.iterdir()} == {f"lean-{i + 1}" for i in range(count)},
        "missing or extra Lean artifact",
    )
    require(
        not build.exists() or (build.is_dir() and not any(build.iterdir())),
        "expected an empty Lake build",
    )
    imports = {}
    native = {}
    used = {}
    for i, owned in enumerate(plan.owned):
        folder = inbox / f"lean-{i + 1}"
        require(folder.is_dir() and not folder.is_symlink(), "invalid Lean artifact")
        expected = paths(owned)
        check_tree(folder, expected | {MANIFEST})
        m = json.loads((folder / MANIFEST).read_bytes(), object_pairs_hook=unique)
        require(
            isinstance(m, dict)
            and m.keys() == {"sources", "shard", "checked", "objects", "files"}
            and m["sources"] == plan.sources
            and m["shard"] == f"{i + 1}/{count}"
            and isinstance(m["files"], dict)
            and m["files"].keys() == expected
            and m["checked"] == plan.checked[i]
            and isinstance(m["objects"], dict)
            and m["objects"].keys() == set(plan.built[i])
            and all(m["files"][object_name(n)] == m["objects"][n] for n in owned),
            f"invalid replay manifest {folder}",
        )
        # A proof replayed in shard A may depend on a module owned by B.
        # Do not substitute B's object unless it matches A's import exactly.
        for name, sha in m["objects"].items():
            require(
                used.setdefault(name, sha) == sha,
                f"different copies of Lean module {name}",
            )
        for name, sha in m["files"].items():
            require(digest(folder / name) == sha, f"changed Lake file {name}")
            require(name not in imports, f"two owners of {name}")
            imports[name] = folder / name
        check_imports(folder, owned, plan.closures)
        native.update({name: m["files"][name] for name in native_files(owned)})
    for name, source in imports.items():
        link(source, build / name)
    require(used == objects(build, used), "installed Lean object changed")
    write(
        build,
        {"sources": plan.sources, "parts": count, "objects": used, "native": native},
    )
    print(f"Installed {len(imports)} unique Lake files from {count} shards")


def check(
    root: Path,
    count: int,
    *,
    seal: bool = False,
    after_use: bool = False,
    seal_digest: str | None = None,
):
    """Seal the assembled tree or verify its contents before or after use."""
    require(not (seal and after_use), "cannot seal a used build")
    build = root / BUILD
    if seal_digest is not None:
        # A workflow output from the assembly step travels separately
        # from the download, which includes its own inventory.
        require(not seal, "expected inventory digest only on read")
        require(digest(build / SEAL) == seal_digest, "different assembly inventory")
    plan = distribution(root, count)
    published = paths(plan.modules) | {MANIFEST}
    check_tree(build, published if seal else published | {SEAL}, after_use=after_use)
    m = json.loads((build / MANIFEST).read_bytes(), object_pairs_hook=unique)
    require(
        isinstance(m, dict)
        and m.keys() == {"sources", "parts", "objects", "native"}
        and isinstance(m["objects"], dict)
        and isinstance(m["native"], dict)
        and m["sources"] == plan.sources
        and type(m["parts"]) is int
        and m["parts"] == count,
        "different Lean build inputs",
    )
    expected = {name for group in plan.owned for name in group}
    require(m["objects"].keys() == expected, "incomplete checked modules or imports")
    require(m["native"].keys() == native_files(expected), "incomplete native sources")
    check_imports(build, plan.modules, plan.closures)
    # Hash every facet once, including the assembly-only modules and the
    # imported replay manifest. The seal itself is the only excluded file.
    verified = {name: digest(build / name) for name in sorted(published)}
    for name, sha in m["objects"].items():
        require(verified[object_name(name)] == sha, f"replayed object changed: {name}")
    for name, sha in m["native"].items():
        require(verified[name] == sha, f"generated C changed: {name}")
    inventory = build / SEAL
    if seal:
        with inventory.open("x") as f:
            json.dump(verified, f, sort_keys=True)
    else:
        require(
            json.loads(inventory.read_bytes(), object_pairs_hook=unique) == verified,
            "assembled Lean library changed",
        )
    print(
        f"Verified {sum(map(len, plan.checked))} shard replays and {len(plan.modules)} assembled modules, "
        f"{len(plan.rest)} checks assigned to rest"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("action", choices=("install", "seal", "check"))
    p.add_argument("count", type=int)
    p.add_argument("--seal-digest", help="SHA-256 from the assembly job")
    p.add_argument(
        "--after-use",
        action="store_true",
        help="allow newly built oracle outputs on consumer exit",
    )
    args = p.parse_args()
    if args.after_use and args.action != "check":
        p.error("--after-use is only valid with check")
    if args.seal_digest is not None and args.action != "check":
        p.error("--seal-digest is only valid with check")
    if args.action == "install":
        install(replay.ROOT, args.count)
    else:
        check(
            replay.ROOT,
            args.count,
            seal=args.action == "seal",
            after_use=args.after_use,
            seal_digest=args.seal_digest,
        )


if __name__ == "__main__":
    main()

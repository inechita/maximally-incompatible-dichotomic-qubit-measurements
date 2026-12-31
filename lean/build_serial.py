"""Build the seven-setting project on Linux with one synchronous Lean compiler.

Run from lean/ after 'lake exe cache get'. Extra arguments are Lake options.
This uses the toolchain selected by lean-toolchain and changes no installation.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    project = Path(__file__).resolve().parent
    os.chdir(project)
    if sys.platform != "linux" or not shutil.which("flock"):
        raise SystemExit("Requires Linux and flock from util-linux.")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    version = subprocess.check_output([prefix / "bin/lean", "--version"], text=True)
    pin = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if not version.startswith("Lean (version " + pin + ","):
        raise SystemExit("Select the Lean release in lean-toolchain before building.")
    state = project / ".lake"
    state.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=state) as td:
        root = Path(td)
        for entry in ("lib", "share", "src", "include"):
            (root / entry).symlink_to(prefix / entry, target_is_directory=True)
        tools = root / "bin"
        tools.mkdir()
        for tool in (prefix / "bin").iterdir():
            target = tools / tool.name
            if tool.name not in ("lean", "leanir"):
                target.symlink_to(tool)
                continue
            target.write_text("""#!/bin/sh
set -eu
tool=${0##*/}
if [ "$tool" = lean ] && [ "${1-}" != --githash ]; then
    set -- -j1 -DElab.async=false "$@"
fi
exec flock --no-fork "$LEAN_SERIAL_LOCK" "$LEAN_SERIAL_BIN/$tool" "$@"
""")
            target.chmod(0o700)
        env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ["PATH"],
                   LEAN_SERIAL_BIN=str(prefix / "bin"),
                   LEAN_SERIAL_LOCK=str(state / "compile.lock"),
                   LEAN_SYSROOT=str(root), LAKE_OVERRIDE_LEAN="true",
                   LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
        return subprocess.call([prefix / "bin/lake", *sys.argv[1:], "build"], env=env)


if __name__ == "__main__":
    sys.exit(main())

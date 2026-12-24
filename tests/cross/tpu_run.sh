#!/usr/bin/env bash
# One batch on a Colab TPU: tpu_run.sh KIND OUT LIMIT COMMAND FILE...
#   KIND v5e1 or v6e1, OUT a new directory for the log and results, LIMIT seconds for the program,
#   COMMAND run in the directory that the FILEs are uploaded to. It costs compute units.
# The program runs detached from the connection, which can drop. A start marker keeps it from
# starting twice, and a status file says how it ended. The runtime is released on every exit.
# What COMMAND writes to the directory results comes back, also after the time limit.
set -euo pipefail
umask 077
kind=$1 out=$2 limit=$3 command=$4
shift 4
colab=${COLAB:-.venv/bin/colab}
python=$(dirname "$colab")/python
# A hash of our own names the request, so that a runtime that comes late can be found and released.
hash=${NOTEBOOK:-$(cat /proc/sys/kernel/random/uuid)}
session=vasm-tpu-$(date +%H%M%S)
mkdir "$out"

printf '%s\n' "mkdir -p results" "$command" >"$out/command.sh"
cat >"$out/start.py" <<P
import os, subprocess, tarfile
os.makedirs("/content/vasm", exist_ok=True)
os.chdir("/content/vasm")
if os.path.exists("started"):
    print("VASM already started")
else:
    with tarfile.open("/content/vasm-in.tar.gz") as t:
        t.extractall(".", filter="data")
    open("started", "x").close()
    run = "timeout -k 10 $limit bash command.sh > log 2>&1; s=\$?; tar czf results.tar.gz results log; echo \$s > status"
    subprocess.Popen(["bash", "-c", run], start_new_session=True)
    print("VASM started")
P
cat >"$out/wait.py" <<P
import os, time
os.chdir("/content/vasm")
end = time.monotonic() + $limit + 60
while not os.path.exists("status") and time.monotonic() < end:
    time.sleep(1)
with open("log", errors="replace") as f:
    print(f.read()[-700:])
print("VASM status", open("status").read().strip() if os.path.exists("status") else "none")
P
tar -czf "$out/vasm-in.tar.gz" "$@" -C "$out" command.sh
sha256sum "$@" >"$out/sources.sha256"

"$colab" usage | tee "$out/usage"
late=--late
trap '"$colab" stop -s "$session" || true; "$python" tests/cross/tpu_session.py release "$hash" "$kind" $late || true
    "$colab" sessions; "$colab" usage | tee -a "$out/usage"' EXIT
date -u +"%FT%TZ start $kind" >>"$out/usage"
echo "$hash" >"$out/notebook"
# One request, for ten minutes at most. The trap releases a runtime that comes later.
export COLAB_CLI_REQUEST_TIMEOUT=600
timeout -k 10 600 "$python" tests/cross/tpu_session.py new "$session" "$kind" "$hash"
late=
"$colab" upload -s "$session" "$out/vasm-in.tar.gz" content/vasm-in.tar.gz
for try in 1 2 3; do
    "$colab" exec -s "$session" --timeout 60 -f "$out/start.py" | tee -a "$out/start.txt" || true
    grep -q "VASM" "$out/start.txt" && break
    echo "no start marker after try $try"
done
grep -q "VASM" "$out/start.txt"
deadline=$((SECONDS + limit + 90))
# One silent connection until the program ends. If it drops, there is a new one after a minute.
while ((SECONDS < deadline)); do
    "$colab" exec -s "$session" --timeout $((limit + 120)) -f "$out/wait.py" >"$out/wait.txt" || true
    tail -4 "$out/wait.txt"
    grep -q "VASM status [0-9]" "$out/wait.txt" && break
    sleep 60
done
"$colab" download -s "$session" content/vasm/results.tar.gz "$out/results.tar.gz" ||
    "$colab" download -s "$session" content/vasm/log "$out/log" || true
date -u +"%FT%TZ end" >>"$out/usage"
[ ! -f "$out/results.tar.gz" ] || tar -xzf "$out/results.tar.gz" -C "$out"
grep -q "VASM status 0" "$out/wait.txt"

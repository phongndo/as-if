#!/usr/bin/env bash
# Run each suite in a separate clean checkout inside the pinned Nix shell.
set -euo pipefail
exec python3 -BOu tools/ci.py "$@"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 .github/scripts/check_packet.py
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
# Cache the external imports only. Build every local module from source.
awk '/^import Mathlib/{print $2}' Erdos7/*.lean Upstream/*.lean | sort -u | xargs lake exe cache get
lake build Erdos7.Main Erdos7.Witnesses
lake env leanchecker Erdos7.Basic Erdos7.LowerBound Erdos7.Main Erdos7.UpperBound Erdos7.Witnesses Upstream.CoveringSystem

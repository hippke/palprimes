#!/bin/bash
# Usage: run_capped.sh <unit_suffix> <log_file> <cmd...>   (threads: LEAN_NUM_THREADS, default 8)
set -u
NAME="$1"; UNIT="b2audit-${1}-$$"; LOG="$2"; shift 2
export A=/astro/palindromic-primes/palprimes_audit2/audit
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
systemd-run --user --scope -q --unit="$UNIT" -p MemoryMax=48G -p MemorySwapMax=0 \
  nice -n 10 timeout 14400 taskset -c 8-19 bash -c '
    LOG="$1"; NAME="$2"; shift 2
    res=$(python3 "$A/memrun.py" "$LOG" "$@")
    pk=$(cat "/sys/fs/cgroup$(grep ^0:: /proc/self/cgroup | cut -d: -f3)/memory.peak" 2>/dev/null || echo 0)
    echo "$(date "+%F %T") $NAME threads $LEAN_NUM_THREADS $res cg_peak_MB $((pk/1000000)) :: $*"
  ' _ "$LOG" "$NAME" "$@" | tee -a "$A/logs/summary.txt"

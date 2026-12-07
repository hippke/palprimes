#!/bin/bash
L=$1; T=$2; shift 2; s=$(date +%s); "$@" > "$L" 2>&1; rc=$?
cg=/sys/fs/cgroup$(grep '^0::' /proc/self/cgroup | cut -c4-); [ -e $cg/memory.peak ] || cg=/sys/fs/cgroup/unified$(grep '^0::' /proc/self/cgroup | cut -c4-)
echo "$(date '+%F %T') $T rc=$rc wall=$(( $(date +%s)-s ))s peak_GB=$(awk '{printf "%.1f",$1/1e9}' $cg/memory.peak) :: $*" | tee -a /astro/palindromic-primes/lean/b3block/audit_kappa2/logs/summary.txt; exit $rc

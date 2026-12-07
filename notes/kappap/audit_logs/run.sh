#!/bin/bash
# run.sh <tag> <log> <cmd...> in cwd: 32 GB scope, 8 cores (0-7 by default)
T=$1; L=$2; shift 2
export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6}
exec systemd-run --user --scope -q --unit=ak2-$T-$$ -p MemoryMax=${MEM:-32G} -p MemorySwapMax=0 nice -n 10 timeout 7200 taskset -c ${CPUS:-0-7} /astro/palindromic-primes/lean/b3block/audit_kappa2/inner.sh "$L" "$T" "$@"

#!/bin/bash
# lc.sh <checker> : all modules, 2 at a time
A=/astro/palindromic-primes/lean/b3block/audit_kappa2; mkdir -p $A/logs/$1
xargs -P2 -I{} bash -c 's=$(date +%s); '$1' {} > '$A/logs/$1'/{}.log 2>&1; echo "{} rc=$? $(( $(date +%s)-s ))s $(wc -c < '$A/logs/$1'/{}.log)"' < $A/lc_modules.txt > $A/logs/$1.txt
[ $(grep -c 'rc=0' $A/logs/$1.txt) -eq $(wc -l < $A/lc_modules.txt) ]

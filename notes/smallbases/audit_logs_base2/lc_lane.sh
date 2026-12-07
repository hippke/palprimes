#!/bin/bash
# usage: lc_lane.sh <checker> <outdir>: every new module by explicit name, 2 at a time
set -u
A=/astro/palindromic-primes/palprimes_audit2/audit; export A CK=$1 OUT=$A/logs/$2
mkdir -p $OUT; : > $OUT.txt; cd $A/../lean
one(){ r=$(python3 $A/memrun.py $OUT/$1.log lake env $CK $1); echo "$1 $r bytes $(stat -c %s $OUT/$1.log)" >> $OUT.txt; }
export -f one
xargs -a $A/modules_check.txt -P 2 -I{} bash -c 'one "$1"' _ {}
awk '{n++} / rc 0 bytes 0$/{k++} END{print "ok and silent:",k,"of",n; exit (k!=n)}' $OUT.txt

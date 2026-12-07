#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit2/audit; cd $A/../lean; G=$A/logs
ok(){ tail -1 $G/summary.txt | grep -q 'rc 0 ' || exit 1; }
LEAN_NUM_THREADS=3 $A/run_capped.sh build-palprimes $G/build_palprimes.log lake build Palprimes; ok
$A/run_capped.sh build-default $G/build_default.log lake build; ok
$A/run_capped.sh build-smallbases $G/build_smallbases.log lake build B3Block B3High B3Level B4Block B4Level B2Level B2Cons SmallBases; ok
$A/run_capped.sh lake-build-again $G/build_again.log lake build; ok
echo BUILD_DONE

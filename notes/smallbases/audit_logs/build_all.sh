#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit/audit; cd $A/../lean
LEAN_NUM_THREADS=3 $A/run_capped.sh build-palprimes $A/logs/build_palprimes.log lake build Palprimes
tail -1 $A/logs/summary.txt | grep -q 'rc 0' || exit 1
$A/run_capped.sh build-default $A/logs/build_default.log lake build
tail -1 $A/logs/summary.txt | grep -q 'rc 0' || exit 1
$A/run_capped.sh build-smallbases $A/logs/build_smallbases.log lake build B3Block B3High B3Level B4Block B4Level SmallBases
$A/run_capped.sh build-audit $A/logs/build_audit.log lake build Audit
$A/run_capped.sh build-omega3 $A/logs/build_omega3.log lake build Omega3 Omega3.Audit.Challenge Omega3.Audit.Solution
$A/run_capped.sh build-kappa $A/logs/build_kappa.log lake build KappaOmega2

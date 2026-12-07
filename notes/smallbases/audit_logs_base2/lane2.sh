#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit2/audit; cd $A/../lean
$A/run_capped.sh comp-smallbases $A/logs/comp_smallbases.log lake comparator --config SmallBases/Audit/comparator.json --paranoid

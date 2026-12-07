#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit/audit; cd $A/../lean
$A/run_capped.sh comp-audit $A/logs/comp_audit.log bash -c 'lake build Audit && lake comparator --config Audit/comparator.json --paranoid'

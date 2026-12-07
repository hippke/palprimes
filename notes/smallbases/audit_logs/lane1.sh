#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit/audit; cd $A/../lean; R=$A/run_capped.sh; G=$A/logs
$R axioms-readme $G/axioms_readme.log lake env lean scripts/axioms.lean
$R axioms-all $G/axioms_all.log lake env lean $A/axioms_all.lean
$R nontrivial $G/nontrivial.log lake env lean $A/nontrivial.lean
$R check-sh $G/check_sh.log bash scripts/smallbases/check.sh
$R leanchecker $G/lc_lane.log $A/lc_lane.sh leanchecker lc
$R lc-paranoid $G/lcp_lane.log $A/lc_lane.sh leanchecker-paranoid lcp
$R fresh $G/fresh.log lake env leanchecker --fresh SmallBases.Final

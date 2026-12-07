#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit/audit; cd $A/../lean; R=$A/run_capped.sh; G=$A/logs
$R comp-smallbases $G/comp_smallbases.log lake comparator --config SmallBases/Audit/comparator.json --paranoid
$R comp-omega3 $G/comp_omega3.log bash -c 'lake build Omega3 Omega3.Audit.Challenge Omega3.Audit.Solution && lake comparator --config Omega3/Audit/comparator.json --paranoid'
$R comp-kappa $G/comp_kappa.log bash -c 'lake build KappaOmega2 && lake comparator --config KappaOmega2/Audit/comparator.json --paranoid'

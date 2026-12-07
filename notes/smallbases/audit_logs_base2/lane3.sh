#!/bin/bash
A=/astro/palindromic-primes/palprimes_audit2/audit; cd $A/../lean
$A/run_capped.sh fresh $A/logs/fresh.log lake env leanchecker --fresh SmallBases.Final

#!/bin/bash
# prints the complete item file for a norm-condition item: scripts/smallbases/B3Block/gen_B.sh BW4 > B3Block/Items/BW4.lean
X=$1; H=$(dirname "$0")
case $X in
 BW1) A="W1 1 1"; B="W1 13 12";; BW2) A="W2 13 12"; B="W2 61 45";; BW3) A="W3 61 45"; B="W3 13 8";;
 BW4) A="W4 13 8"; B="W4 113 59";; BW5) A="W5 113 59"; B="W5 2 1";;
 *) exit 2;; esac
nm(){ echo "norm_$1_$2_$3"; }
sed "s/^namespace B3Block/namespace B3Block.$X/" $H/norm_header.lean
python3 -I $H/gen_norm.py $A; python3 -I $H/gen_norm.py $B
printf 'end B3Block.%s\n\ntheorem B3Block.item%s : B3Block.Item%s :=\n  ⟨by simpa using B3Block.%s.%s, by simpa using B3Block.%s.%s⟩\n' $X $X $X $X $(nm $A) $X $(nm $B)

#!/usr/bin/env python3
"""Prints a Lean proof of one NormCond.  Usage: gen_norm.py W4 113 59   (z name, p = a/b).  Family by W/U; for U1 use: W1 a b U."""
import sys,re,os
from fractions import Fraction as F
nm,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); fam=sys.argv[4] if len(sys.argv)>4 else nm[0]
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../B3Block/Data.lean')).read()
z=[F(t.replace(' ','')) for t in re.search(r'def z%s : Fin 9 → ℝ :=\n  !\[(.*)\]'%nm,src).group(1).split(', ')]
D=10**10
def up(x,a,b):      # least r = k/D with x^a <= r^b
    if x==0: return F(0)
    k=int(float(x)**(a/b)*D)-5
    while x**a>F(k,D)**b: k+=1
    return F(k,D)
def down(x,a,b):
    k=int(float(x)**(a/b)*D)+5
    while F(k,D)**b>x**a: k-=1
    return F(k,D)
q=lambda x:"%d"%x.numerator if x.denominator==1 else "%d / %d"%(x.numerator,x.denominator)
c=a-b; e1=F(4,1000) if fam=='W' else F(28,10000)
th=F(475009631643254,10**15)*(1+e1+e1*e1/2)
t=F(c,b)*F(12,5); E1=F(27182818286,10**10); E=up(E1,t.numerator,t.denominator)
rs=[up(abs(x),a,b) for x in z]; R=down(th,c,b)
tot=sum(r*(E if fam=='W' and k>=7 else 1) for k,r in enumerate(rs)); assert tot<=R,(float(tot),float(R))
pn="(%d / %d : ℝ)"%(a,b)
o="theorem norm_%s_%d_%d : NormCond (H := 8) z%s phi%s th%s %s := by\n"%(nm,a,b,nm,fam,fam,pn)
for k,(x,r) in enumerate(zip(z,rs)):
    if x==0: o+="  have h%d : |z%s %d| ^ %s ≤ 0 := by\n    have e : z%s %d = 0 := rfl\n    rw [e, abs_zero, Real.zero_rpow (by norm_num)]\n"%(k,nm,k,pn,nm,k)
    else: o+="  have h%d : |z%s %d| ^ %s ≤ %s := by\n    have e : |z%s %d| = %s := by\n      have : z%s %d = %s := rfl\n      rw [this]; norm_num [abs_of_neg]\n    rw [e]; exact_mod_cast rpow_up (x := %s) (r := %s) %d %d (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"%(k,nm,k,pn,q(r),nm,k,q(abs(x)),nm,k,q(x),q(abs(x)),q(r),a,b)
o+="""  have hR : (%s : ℝ) ≤ th%s ^ (%s - 1) := by
    have h1 : (%s : ℝ) ≤ th%s := by
      have := Real.quadratic_le_exp_of_nonneg (x := %s) (by norm_num)
      unfold th%s q0
      nlinarith
    rw [show (%s - 1) = (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) by norm_num]
    exact (rpow_down %d %d (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
"""%(q(R),fam,pn,q(th),fam,q(e1),fam,pn,c,b,c,b)
if fam=='W': o+="""  have hE : Real.exp ((%s - 1) * (12 / 5)) ≤ %s := by
    rw [show (%s - 1) * (12 / 5) = (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ %s))
      (by norm_num)).trans (rpow_up %d %d (by norm_num) (by norm_num) (by norm_num) (by norm_num))
"""%(pn,q(E),pn,t.numerator,t.denominator,q(E1),t.numerator,t.denominator)
o+="  unfold NormCond\n  rw [sum9]\n"
for k in range(9):
    o+="  have p%d : phi%s %d = %s := rfl\n"%(k,fam,k,"12 / 5" if fam=='W' and k>=7 else "0")
o+="  rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, mul_zero, Real.exp_zero]\n"
if fam=='W':
    for k in(7,8): o+="  have g%d := mul_le_mul h%d hE (Real.exp_pos _).le (by norm_num)\n"%(k,k)
o+="  linarith\n"
if a==b:   # p = 1: sum |z_k| = 1
    o="theorem norm_%s_1_1 : NormCond (H := 8) z%s phi%s th%s 1 := by\n  unfold NormCond\n  rw [sum9]\n  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, Real.rpow_one, Real.rpow_zero]\n"%(nm,nm,fam,fam)
    for k,x in enumerate(z): o+="  have e%d : z%s %d = %s := rfl\n"%(k,nm,k,q(x))
    o+="  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]\n  norm_num\n"
print(o)

#!/usr/bin/env python3
"""Prints the complete item file for AW2..AW5 (Bernstein certificate, method of pilot P3): gen_A.py AW2 > B3Block/Items/AW2.lean"""
import sys,re,os
from fractions import Fraction as F
from math import comb
X=sys.argv[1]; Q='Q'+X[1:]
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../B3Block/Data.lean')).read()
body=re.search(r'def %s \(c : ℝ\) : ℝ :=\n((?:  .*\n)+)'%Q,src).group(1)
co=[F(0)]*9
for m in re.finditer(r'\((-?\d+)(?: / (\d+))? : ℝ\)( \* c(?: \^ (\d+))?)?',body):
    co[0 if not m[3] else int(m[4] or 1)]+=F(int(m[1]),int(m[2] or 1))
def bern(p,u,v):
    h=v-u; n=8; pt=[sum(p[i]*comb(i,j)*u**(i-j)*h**j for i in range(j,n+1)) for j in range(n+1)]
    return [sum(pt[j]*F(comb(k,j),comb(n,j)) for j in range(k+1))*comb(n,k)/h**n for k in range(n+1)]
def cells(p,u,v,d=0):
    b=bern(p,u,v)
    if min(b)>=0: return [(u,v,b)]
    assert d<30; m=(u+v)/2
    return cells(p,u,m,d+1)+cells(p,m,v,d+1)
q=lambda x:"(%d : ℝ)"%x if x.denominator==1 else "(%d / %d : ℝ)"%(x.numerator,x.denominator)
o="import B3Block.Statements\nset_option linter.style.longLine false\nnamespace B3Block.%s\n\n"%X
o+="theorem bern {c u v : ℝ} (hu : u ≤ c) (hv : c ≤ v) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ)\n   "+"".join(" (h%d : 0 ≤ b%d)"%(k,k) for k in range(9))+" :\n    0 ≤ "+" + ".join("b%d * (c - u) ^ %d * (v - c) ^ %d"%(k,k,8-k) for k in range(9))+" := by\n  have h1 : 0 ≤ c - u := sub_nonneg.mpr hu\n  have h2 : 0 ≤ v - c := sub_nonneg.mpr hv\n  positivity\n\n"
main=[]
for nm,sg,lo,hi in(("neg",1,F(-1),F(-2,3)),("pos",-1,F(-2,3),F(1))):
    p=list(co); p[0]+=sg*F(2,5); p[1]+=sg*F(3,5); L=cells(p,lo,hi)
    e="%s c %s (2 / 5 + 3 / 5 * c)"%(Q,"+" if sg>0 else "-")
    for i,(u,v,b) in enumerate(L):
        o+="theorem %s%d (c : ℝ) (hu : %s ≤ c) (hv : c ≤ %s) : 0 ≤ %s := by\n  have h : %s =\n      "%(nm,i,q(u),q(v),e,e)+" +\n      ".join("%s * (c - %s) ^ %d * (%s - c) ^ %d"%(q(x),q(u),k,q(v),8-k) for k,x in enumerate(b))+" := by\n    unfold %s; ring\n  rw [h]\n  exact bern hu hv _ _ _ _ _ _ _ _ _ %s\n\n"%(Q," ".join(["(by norm_num)"]*9))
    r="theorem %s (c : ℝ) (hu : %s ≤ c) (hv : c ≤ %s) : 0 ≤ %s := by\n"%(nm,q(lo),q(hi),e); cur="hu"
    for i,(u,v,b) in enumerate(L[:-1]):
        r+="  rcases le_total c %s with a%d | a%d\n  · exact %s%d c %s a%d\n"%(q(v),i,i,nm,i,cur,i); cur="a%d"%i
    o+=r+"  exact %s%d c %s hv\n\n"%(nm,len(L)-1,cur)
o+="end B3Block.%s\n\ntheorem B3Block.item%s : B3Block.Item%s := by\n  intro c h1 h2\n  rcases le_total c (-2 / 3 : ℝ) with h | h\n  · rw [abs_of_nonpos (by linarith)]\n    linarith [B3Block.%s.neg c h1 h]\n  · rw [abs_of_nonneg (by linarith)]\n    linarith [B3Block.%s.pos c h h2]\n"%(X,X,X,X,X)
print(o,end='')

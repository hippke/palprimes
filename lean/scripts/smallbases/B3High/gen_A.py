#!/usr/bin/env python3
"""gen_A.py data -> prints the Lean data (polynomials Q1..Q7); gen_A.py AP4 -> prints the complete item file (Bernstein certificate)."""
import sys,os,json
from fractions import Fraction as F
from math import comb
C=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert_H14.json')))
def cheb(n):
    a,b=[1],[0,1]
    for _ in range(n):
        t=[0]+[2*x for x in b]
        for i,x in enumerate(a): t[i]-=x
        a,b=b,t
    return a
def Q(j):
    z=[int(F(x)*10**6) for x in C['polys'][j-1]['z']]; q=[0]*15
    for d in range(15):
        r=sum(z[k]*z[k+d] for k in range(15-d) if k+d<len(z))
        for i,x in enumerate(cheb(d)): q[i]+=(r if d==0 else 2*r)*x
    while q[-1]==0: q.pop()
    return [F(x,10**12) for x in q]
def bern(p,u,v):
    h=v-u; n=len(p)-1; pt=[sum(p[i]*comb(i,j)*u**(i-j)*h**j for i in range(j,n+1)) for j in range(n+1)]
    return [sum(pt[j]*F(comb(k,j),comb(n,j)) for j in range(k+1))*comb(n,k)/h**n for k in range(n+1)]
def cells(p,u,v,d=0):
    b=bern(p,u,v)
    if min(b)>=0: return [(u,v,b)]
    assert d<30; m=(u+v)/2
    return cells(p,u,m,d+1)+cells(p,m,v,d+1)
q=lambda x:"(%d : ℝ)"%x if x.denominator==1 else "(%d / %d : ℝ)"%(x.numerator,x.denominator)
def item(X):
    j=int(X[2:]); co=Q(j); n=len(co)-1; N=n+1; QN='QP%d'%j
    o="import B3High.Statements\nset_option linter.style.longLine false\nset_option maxHeartbeats 4000000\nnamespace B3High.%s\n\n"%X
    bs=" ".join("b%d"%k for k in range(N))
    o+="theorem bern {c u v : ℝ} (hu : u ≤ c) (hv : c ≤ v) (%s : ℝ)\n   "%bs+"".join(" (h%d : 0 ≤ b%d)"%(k,k) for k in range(N))+" :\n    0 ≤ "+" + ".join("b%d * (c - u) ^ %d * (v - c) ^ %d"%(k,k,n-k) for k in range(N))+" := by\n  have h1 : 0 ≤ c - u := sub_nonneg.mpr hu\n  have h2 : 0 ≤ v - c := sub_nonneg.mpr hv\n  positivity\n\n"
    for nm,sg,lo,hi in(("neg",1,F(-1),F(-2,3)),("pos",-1,F(-2,3),F(1))):
        p=list(co); p[0]+=sg*F(2,5); p[1]+=sg*F(3,5); L=cells(p,lo,hi)
        e="%s c %s (2 / 5 + 3 / 5 * c)"%(QN,"+" if sg>0 else "-")
        for i,(u,v,b) in enumerate(L):
            o+="theorem %s%d (c : ℝ) (hu : %s ≤ c) (hv : c ≤ %s) : 0 ≤ %s := by\n  have h : %s =\n      "%(nm,i,q(u),q(v),e,e)+" +\n      ".join("%s * (c - %s) ^ %d * (%s - c) ^ %d"%(q(x),q(u),k,q(v),n-k) for k,x in enumerate(b))+" := by\n    unfold %s; ring\n  rw [h]\n  exact bern hu hv %s %s\n\n"%(QN,"_ "*N," ".join(["(by norm_num)"]*N))
        r="theorem %s (c : ℝ) (hu : %s ≤ c) (hv : c ≤ %s) : 0 ≤ %s := by\n"%(nm,q(lo),q(hi),e); cur="hu"
        for i,(u,v,b) in enumerate(L[:-1]):
            r+="  rcases le_total c %s with a%d | a%d\n  · exact %s%d c %s a%d\n"%(q(v),i,i,nm,i,cur,i); cur="a%d"%i
        o+=r+"  exact %s%d c %s hv\n\n"%(nm,len(L)-1,cur)
    return o+"end B3High.%s\n\ntheorem B3High.item%s : B3High.Item%s := by\n  intro c h1 h2\n  rcases le_total c (-2 / 3 : ℝ) with h | h\n  · rw [abs_of_nonpos (by linarith)]\n    linarith [B3High.%s.neg c h1 h]\n  · rw [abs_of_nonneg (by linarith)]\n    linarith [B3High.%s.pos c h h2]\n"%(X,X,X,X,X)
def data():
    o=''
    for j in range(1,8):
        co=Q(j); o+='noncomputable def QP%d (c : ℝ) : ℝ :=\n  '%j+' +\n  '.join(q(x)+('' if i==0 else ' * c' if i==1 else ' * c ^ %d'%i) for i,x in enumerate(co))+'\n\n'
    return o
if __name__=='__main__':
    print(data() if sys.argv[1]=='data' else item(sys.argv[1]),end='')

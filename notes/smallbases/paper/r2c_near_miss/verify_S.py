# NOTE: verifier of cert_S4.json to cert_S6.json, the certificates of Theorem 7 of REPORT.txt (needs python-flint), written 2026-12-07 by an AI agent.
# NOTE: unrefereed working document, unchanged except for this note. Superseded by the Lean proof (lean/B2Cons/, which proves Theorems 6 and 8 by another route and does not use these certificates).
"""Rigorous check of the scaled dichotomy certificates (Theorem 5). Exact rationals for the pointwise inequality, 200-bit Arb for the sieve integrals.
usage: venv python -I verify_S.py cert.json ...   (python-flint needed)"""
import json,sys,os
from fractions import Fraction as Q
from flint import arb,acb,fmpq,ctx
ctx.prec=200
A=lambda q: arb(fmpq(Q(q).numerator,Q(q).denominator))
def Gint(x):   # int_3^x log(y-2)/(y-1) dy, 3<=x<=5 (analytic there)
    if x<=3: return arb(0)
    r=acb.integral(lambda y,an:(y-2).log()/(y-1),acb(3),acb(A(x)))
    return r.real
def check(fn,neg=0):
    d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),fn)))
    s=d['s'];b=Q(d['b']);sig=Q(d['sig']);m=d['m'];nb=d['nb'];g=list(d['g']);h=list(d['h']);UN=10**6
    if neg: g=[max(0,x-neg) for x in g]
    assert len(g)==len(h)==m and all(isinstance(x,int) and x>=0 for x in g+h) and 4<=s<=6
    u=Q(1,s);eta=(b-u)/nb;e=[u+i*eta for i in range(m+1)]
    assert e[m]<1 and e[nb]==b
    G=g+[0]; cnt=0; worst=None
    for i in range(m+1):
        for j in range(i,m+1):
            for k in range(j,m+1):
                kill=(k<m and e[k]<b) or (e[i]+e[j]+e[k]<sig)
                if kill:
                    assert i<m
                    c=G[i]+G[j]+G[k]+h[i]; cnt+=1
                    worst=c if worst is None else min(worst,c)
    ok1= worst>=UN
    # costs
    tot=arb(0); SUB=16
    for i in range(m):
        if g[i]==0 and h[i]==0: continue
        for r in range(SUB):
            x=e[i]+eta*Q(r,SUB); y=e[i]+eta*Q(r+1,SUB)
            base=2*(A(y)*A(1-x)/(A(x)*A(1-y))).log()       # int_x^y 2/(t(1-t)) dt
            if g[i]: tot+=A(Q(g[i],UN))*base*(1+Gint(s*(1-x)))     # argument s(1-t) <= s(1-x), Gint increasing
            if h[i]: tot+=A(Q(h[i],UN))*base*(1+Gint((1-x)/x))
    s1=A(s-1); main=2*s1.log()
    if s>4: main+=2*acb.integral(lambda y,an:(y-2).log()/(y-1)*(acb(s1)/y).log(),acb(3),acb(s1)).real
    mar=main-tot
    print(fn,'s',s,'b',b,'sigma',sig,'| boxes',cnt,'min cost',worst,'/',UN,ok1,'| main',main.str(12),'cost <=',tot.str(12),'margin',mar.str(8),'| theta >',1/(sig+2*b))
    return ok1 and bool(mar>0)
res=[check(f) for f in sys.argv[1:]]
print('ALL PASS' if all(res) else 'FAIL')
print('negative control (g lowered by 1e-3):',[check(f,1000) for f in sys.argv[1:2]])
# Theorem 4 (Kuhn): s=4, closed form: log 3 - (1/3) log(3c/(1-c)) >0 iff c<9/10
print('Kuhn s=4: 27 > 3c/(1-c) iff c < 9/10;  Omega<=4 iff theta > 1/(2/4+3*9/10) =',1/(Q(1,2)+Q(27,10)))

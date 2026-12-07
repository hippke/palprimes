from math import *
def dg(n,b):
    r=[]
    while n: r.append(n%b); n//=b
    return r
def isK(n,b):
    d=dg(n,b);L=len(d); return all(d[i]==d[L-1-i] for i in range(37*L//100))
for b,Lm in((3,9),(10,5)):
    for L in range(1,Lm+1):
        c=sum(isK(n,b) for n in range(b**(L-1),b**L)); m=37*L//100
        print(b,L,c,(b-1)*b**(L-1) if m==0 else (b-1)*b**(m-1)*b**(L-2*m))

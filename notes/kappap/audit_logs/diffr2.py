import difflib
S=[open(p).read().split('\n') for p in ['src/Omega3/Items/S01.lean','src/Omega3/SkelSieve.lean','../level/B3Level/Sieve/AbsCount.lean','src/B3Level/Sieve/S0194.lean','src/B3Level/Sieve/S0232.lean','src/KappaP/R2Sieve.lean']]
pool=set(l.strip() for s in S[:5] for l in s)
r=S[5]; new=[(i,l) for i,l in enumerate(r,1) if l.strip() and l.strip() not in pool]
print(len([l for l in r if l.strip()]),'nonempty;',len(new),'not verbatim in sources')
for i,l in new: print(i,l[:190])

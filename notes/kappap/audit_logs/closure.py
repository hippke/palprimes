import os,re,sys,json
P='/astro/palindromic-primes/'; B=P+'lean/b3block/'
R={'KappaP':B+'kappa2','B3Block':B+'main','B3High':B+'high','B3Level':B+'level','B4Block':B+'base4','Palprimes':P+'palprimes/lean','Omega3':P+'palprimes/lean','KappaOmega2':P+'palprimes/lean'}
d={};ext=set()
def imps(m):
    s=open(R[m.split('.')[0]]+'/'+m.replace('.','/')+'.lean').read()
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    return re.findall(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(\S+)',s,re.M)
order=[]
def v(m):
    r=m.split('.')[0]
    if r not in R: ext.add(m);return
    if m in d:return
    d[m]=None
    d[m]=[i for i in imps(m) if (i.split('.')[0] in R or ext.add(i))]
    for i in d[m]: v(i)
    order.append(m)
for m in ['KappaP.Final','KappaP.TestStatements']: v(m)
from collections import Counter
dep={}
for m in order: dep[m]=1+max([dep[i] for i in d[m]],default=0)
print(Counter(m.split('.')[0] for m in order),len(order),'depth',dep['KappaP.Final']);print('ext roots',Counter(e.split('.')[0] for e in ext))
json.dump({'deps':d,'order':order,'roots':R},open('closure.json','w'))

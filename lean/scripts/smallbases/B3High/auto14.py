def auto(H=14,B=6):
    reach={(0,0)}; st=[(0,0)]
    while st:
        c,r=st.pop()
        for d in range(-H,H+1):
            if (c+d)%3==0:
                n=((c+d)//3,3*r+d)
                if abs(n[0])<=B and abs(n[1])<=B and n not in reach: reach.add(n); st.append(n)
    F=set(reach)
    def E(S): return [(s,d,((s[0]+d)//3,3*s[1]+d)) for s in S for d in range(-H,H+1) if (s[0]+d)%3==0 and ((s[0]+d)//3,3*s[1]+d) in S]
    co={(0,0)}|{s for s in F if s[0]+3*s[1]==0}
    while True:
        n={x for x,d,y in E(F) if y in co}-co
        if not n: break
        co|=n
    return F,F&co,E
if __name__=="__main__":
    F,R,E=auto()
    print(len(F),len(R),len(E(F)),len(E(R)),sorted(F-R), [s for s in F if s[0]+3*s[1]==0])
    for s in sorted(R): print(s,[(d,y) for x,d,y in E(R) if x==s])
    # extra
    for s in sorted(F-R): print('extra',s,[(d,y) for x,d,y in E(F) if x==s],'from',[(x,d) for x,d,y in E(F) if y==s])

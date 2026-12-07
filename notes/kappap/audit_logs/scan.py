import re,json,os
from collections import defaultdict,Counter
o=json.load(open('closure.json'))['order']
extra=[f for f in []]
def strip(s):
    # remove nested block comments, line comments, strings; keep newlines
    out=[];i=0;d=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d:
            if s[i]=='\n': out.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            while i<len(s) and s[i]!='\n': i+=1
            continue
        if s[i]=='"':
            j=i+1
            while j<len(s) and s[j]!='"': j+=2 if s[j]=='\\' else 1
            out.append('"S"'+'\n'*s[i:j].count('\n')); i=j+1;continue
        out.append(s[i]);i+=1
    return ''.join(out)
PAT={k:re.compile(v) for k,v in {'sorry':r'\bsorry\b|sorryAx','admit':r'\badmit\b','axiom':r'\baxiom\b','unsafe':r'\bunsafe\b','native':r'native_decide|ofReduceBool|reduceBool|trustCompiler','impl':r'implemented_by|\bextern\b|\bcsimp\b','opaque':r'\bopaque\b','partial':r'\bpartial\b','meta':r'\b(macro|macro_rules|syntax|elab|elab_rules|notation3?|infixl?r?|prefix|postfix|declare_syntax_cat|simproc|initialize|builtin_initialize|run_cmd|run_elab|run_tac|addDecl)\b|#eval|by_elab','debug':r'debug\.|skipKernelTC|Kernel','include_str':r'include_str|import all|#exit','instance':r'^\s*(?:@\[.*\]\s*)?(?:local |scoped |noncomputable |private )*instance\b','attr':r'^\s*(?:local |scoped )?attribute\b|@\[[^\]]*\]','set_option':r'set_option\s+\S+(\s+\S+)?','dk':r'decide\s*\+kernel|decide\s*\(config|\bkernel\b','decide':r'\bdecide\b','rootdef':r'_root_|^\s*namespace\s+\S+|^\s*export\b','print':r'^\s*#\w+','variable':r'^\s*(variable|universe|include|omit|axiom|constant)\b','localdef':r'^\s*(?:local|scoped)\b','openlocal':r'^\s*abbrev\b'}.items()}
hits=defaultdict(lambda:defaultdict(list))
for m in o:
    L=m.split('.')[0]
    for n,l in enumerate(strip(open('src/'+m.replace('.','/')+'.lean').read()).split('\n'),1):
        for k,p in PAT.items():
            x=p.search(l)
            if x: hits[L][k].append((m,n,l.strip()[:130],x.group(0)))
for L in hits:
    print('=====',L)
    for k,v in hits[L].items():
        if k in('rootdef','set_option','attr','decide') : print(k,Counter(x[3].strip() for x in v).most_common(25))
        else:
            print(k,len(v))
            if k!='print' and (L=='KappaP' or k not in('dk',)): 
                for x in v[:30]: print('    ',x[0],x[1],x[2])
print('items importing:')
for m in o:
    if m.startswith('KappaP'):
        s=strip(open('src/'+m.replace('.','/')+'.lean').read()); im=re.findall(r'^import (\S+)',s,re.M)
        if m.startswith('KappaP.Items'):
            print(m,[i for i in im if i!='KappaP.Statements'], end='; ')
            assert not [i for i in im if i.startswith('KappaP') and i!='KappaP.Statements'],m
            pre=s[:s.find('theorem')]

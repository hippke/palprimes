#!/usr/bin/env python3
import os, re, sys
from collections import defaultdict
L="/astro/palindromic-primes/palprimes_audit2/lean"
NEW=["B3Block","B3High","B3Level","B4Block","B4Level","B2Level","B2Cons","SmallBases"]
OWN=NEW+["Omega3","Palprimes","KappaOmega2","Audit"]
IMP=re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")
def path(m): return os.path.join(L,*m.split("."))+".lean"
depth={}; ext=set()
def dfs(m):
    if m in depth: return depth[m]
    d=1
    for line in open(path(m),encoding="utf8"):
        q=IMP.match(line)
        if q:
            if q.group(1).split(".")[0] in OWN: d=max(d,1+dfs(q.group(1)))
            else: ext.add(q.group(1))
    depth[m]=d
    return d
FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("debug.", re.compile(r"\bdebug\.")),
    ("reduceBool", re.compile(r"\breduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("initialize", re.compile(r"\binitialize\b")),
    ("import all", re.compile(r"\bimport\s+all\b")),
    ("macro/elab", re.compile(r"^\s*(?:scoped\s+|local\s+|private\s+)?(?:macro_rules|macro|elab_rules|elab|syntax|declare_syntax_cat|notation|infix[lr]?|prefix|postfix)\b")),
    ("run_cmd", re.compile(r"\brun_cmd\b")),
    ("#eval", re.compile(r"#eval\b")),
    ("simproc", re.compile(r"\bsimproc\b")),
    ("skipKernelTC/addDecl/env", re.compile(r"skipKernelTC|addDecl|modifyEnv|setEnv|run_elab|run_meta|reduceNat|ofReduce")),
    ("open private", re.compile(r"\bopen\s+private\b")),
    ("import Lean", re.compile(r"^import\s+Lean\b")),
    ("csimp", re.compile(r"\bcsimp\b")),
]

INSTANCE_RE = re.compile(r"^\s*(?:(?:private|protected|scoped|local|noncomputable|unsafe)\s+)*instance\b|\blocal\s+instance\b|\battribute\s*\[[^\]]*\binstance\b")
ATTR_CMD_RE = re.compile(r"^\s*(?:local\s+|scoped\s+)?attribute\s+\[")
ATTR_DECOR_RE = re.compile(r"@\[([^\]]+)\]")
SETOPT_RE = re.compile(r"^\s*set_option\s+(\S+.*)")
DECIDE_KERNEL_RE = re.compile(r"\bdecide\s*\+kernel\b")

def scan_files(label, file_list, base_dir):
    print(f"# {label}")
    print(f"files: {len(file_list)}")
    forb_hits = defaultdict(list)
    inst_hits = []
    attr_cmd_hits = []
    attr_decor_counts = defaultdict(int)
    attr_decor_unusual = []
    setopt_hits = []
    setopt_counts = defaultdict(int)
    dk_hits = []

    KNOWN_BENIGN_ATTRS = {"simp", "ext", "aesop", "measurability", "fun_prop", "norm_cast", "push_cast", "continuity", "gcongr", "positivity", "grind", "reducible", "irreducible", "semireducible", "inline", "always_inline", "specialize", "csimp"}

    for path in sorted(file_list):
        rel = os.path.relpath(path, base_dir)
        with open(path, encoding="utf8") as f:
            for lineno, raw in enumerate(f, 1):
                line = raw.rstrip("\n")
                for name, rx in FORBIDDEN:
                    if rx.search(line):
                        forb_hits[name].append(f"{rel}:{lineno}:{line}")
                if INSTANCE_RE.search(line):
                    inst_hits.append(f"{rel}:{lineno}:{line}")
                if ATTR_CMD_RE.search(line):
                    attr_cmd_hits.append(f"{rel}:{lineno}:{line}")
                for m in ATTR_DECOR_RE.finditer(line):
                    attrs = m.group(1)
                    attr_decor_counts[attrs] += 1
                    # flag anything other than standard simp/ext/aesop/etc.
                    parts = [p.strip().lstrip("-?") for p in attrs.split(",")]
                    for p in parts:
                        head = p.split()[0] if p.split() else p
                        if head not in KNOWN_BENIGN_ATTRS:
                            attr_decor_unusual.append(f"{rel}:{lineno}:@[{attrs}]: {line}")
                sm = SETOPT_RE.match(line)
                if sm:
                    setopt_hits.append(f"{rel}:{lineno}:{line}")
                    key = sm.group(1).split()[0]
                    setopt_counts[key] += 1
                if DECIDE_KERNEL_RE.search(line):
                    dk_hits.append(f"{rel}:{lineno}:{line}")

    print("## forbidden-token scan")
    for name, _ in FORBIDDEN:
        hits = forb_hits[name]
        print(f"### {name}: {len(hits)} hits")
        for h in hits:
            print("  " + h)

    print(f"## set_option counts (total {len(setopt_hits)})")
    for k, v in sorted(setopt_counts.items()):
        print(f"  {v:5d} set_option {k}")
    print("### all set_option lines")
    for h in setopt_hits:
        print("  " + h)

    print(f"## decide +kernel (total {len(dk_hits)})")
    for h in dk_hits:
        print("  " + h)

    print(f"## local/global instances (total {len(inst_hits)})")
    for h in inst_hits:
        print("  " + h)

    print(f"## attribute [...] commands (total {len(attr_cmd_hits)})")
    for h in attr_cmd_hits:
        print("  " + h)

    print(f"## @[...] attribute annotations summary (total {sum(attr_decor_counts.values())})")
    for k, v in sorted(attr_decor_counts.items()):
        print(f"  {v:5d} @[{k}]")
    if attr_decor_unusual:
        print(f"### unusual @[...] annotations ({len(attr_decor_unusual)})")
        for h in attr_decor_unusual:
            print("  " + h)
    print()


if __name__=="__main__":
    newmods=[]
    for p in NEW:
        fs=[]
        for dp,_,fn in os.walk(os.path.join(L,p)):
            fs+=[os.path.join(dp,f) for f in fn if f.endswith(".lean")]
        fs.sort(); newmods+=[os.path.relpath(f,L)[:-5].replace("/",".") for f in fs]
        print(f"## library {p}: {len(fs)} modules, {sum(len(open(f,encoding='utf8').readlines()) for f in fs)} lines")
        scan_files(p,fs,L)
    for m in newmods: dfs(m)
    full=set(depth)
    depth.clear(); ext.clear(); dfs("SmallBases.Final"); cl=set(depth)
    print("closure of SmallBases.Final:",len(cl),"modules; by library:",{p:sum(m.split('.')[0]==p for m in cl) for p in OWN})
    print("external imports in closure:",sorted(ext))
    print("new modules outside that closure:",sorted(set(newmods)-cl))
    print("depth SmallBases.Final:",depth["SmallBases.Final"],"Solution:",dfs("SmallBases.Audit.Solution"), "Omega3.Final", depth["Omega3.Final"])
    print("### old-library modules in closure"); old=sorted(m for m in full if m.split('.')[0] not in NEW)
    for m in old: print("  ",m)
    scan_files("Omega3 + Palprimes closure",[path(m) for m in old],L)
    open("modules_new.txt","w").write("\n".join(sorted(newmods))+"\n")

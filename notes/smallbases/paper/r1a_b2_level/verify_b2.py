#!/usr/bin/env python3
# NOTE: verifier of the finite facts of PROOF.txt (python3 -I verify_b2.py cert_H10.json 0.6281), written 2026-12-07 by an AI agent.
# NOTE: unrefereed working document, unchanged except for this note. Superseded by the Lean proof (lean/B2Level/).
"""Standalone verifier for the base-2 level theorem of REPORT.txt (r1a): certificate for the rate h1/ln 2.

Usage:  python3 -I verify_b2.py CERT.json RATE        (RATE: claimed lower bound for rho = h1/ln 2, a decimal)

Standard library only; no floating point number takes part in any decision (exact rationals, or outward rounded bounds).
Machinery (class I, exp_up, Sturm, level/ladder checks) copied from b3_block_2026-12-06/r10a_block_above_068/verify_h.py;
base-2 parts: the automaton, hypothesis (A) for f = |cos(t/2)|, the p-range [1.05, 2], the final inequalities.
"""
from fractions import Fraction as Fr
from itertools import product
from math import factorial, isqrt
import json, sys, time

# ---------------------------------------------------------------- rational interval arithmetic (as in verify_block_theorem.py)
PREC = 200
ONE = 1 << PREC
def dn(x): return Fr((x.numerator * ONE) // x.denominator, ONE)
def up(x): return Fr(-((-x.numerator * ONE) // x.denominator), ONE)
class I:
    def __init__(s, lo, hi=None):
        lo = Fr(lo); hi = lo if hi is None else Fr(hi); assert lo <= hi; s.lo, s.hi = dn(lo), up(hi)
    def __add__(s, o): o = iv(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-iv(o))
    def __rsub__(s, o): return iv(o) - s
    def __mul__(s, o): o = iv(o); p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = iv(o); assert o.lo > 0 or o.hi < 0
        p = [s.lo/o.lo, s.lo/o.hi, s.hi/o.lo, s.hi/o.hi]; return I(min(p), max(p))
    def __rtruediv__(s, o): return iv(o) / s
    def __float__(s): return float((s.lo + s.hi) / 2)
def iv(x): return x if isinstance(x, I) else I(x)
def _atanh2(t):
    assert abs(t) <= Fr(1, 4)
    J = PREC // 4 + 4; s = I(0); T = I(t); T2 = T * T; pw = T
    for j in range(J): s = s + pw / (2*j + 1); pw = pw * T2
    rem = Fr(1, 4)**(2*J + 1) * 2; return 2 * (s + I(-rem, rem))
_c = {}
def _ln2():
    if 'l2' not in _c: _c['l2'] = _atanh2(Fr(1, 5)) + _atanh2(Fr(1, 7))
    return _c['l2']
def _ln_rat(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length(); m = x / Fr(2)**k
    while m >= Fr(3, 2): m /= 2; k += 1
    while m < Fr(3, 4): m *= 2; k -= 1
    t = (m - 1) / (m + 1); r = I(_atanh2(dn(t)).lo, _atanh2(up(t)).hi)
    return r + k * _ln2() if k else r
def ln(x):
    if isinstance(x, I): return I(_ln_rat(x.lo).lo, _ln_rat(x.hi).hi)
    return _ln_rat(Fr(x))
# ---------------------------------------------------------------- fixed point upper bound for exp
B = 128
SC = 1 << B
def cdiv(a, b): return -((-a) // b)
def exp_up(x):
    """integer e with exp(x) <= e / 2^128, x rational"""
    X = cdiv(x.numerator * SC, x.denominator); r = 0; neg = X < 0; m = abs(X)
    while (m >> r) > SC >> 2: r += 1
    if not neg:
        y = cdiv(m, 1 << r); t = SC; s = SC
        for n in range(1, 26): t = cdiv(cdiv(t * y, SC), n); s += t
        e = s + t                                   # remainder < last term, since y <= 1/4 + tiny
    else:
        y = m >> r; t = SC; s = SC                  # lower bound of exp(y) by a truncated series with positive terms
        for n in range(1, 26): t = ((t * y) >> B) // n; s += t
        e = cdiv(SC * SC, s)
    for _ in range(r): e = cdiv(e * e, SC)
    return e
# ---------------------------------------------------------------- polynomials over Q, Sturm sequences (as in verify_block_theorem.py)
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p
def ev(p, x):
    r = Fr(0)
    for c in reversed(p): r = r * x + c
    return r
def add(p, q, s=1):
    n = max(len(p), len(q)); return trim([(p[i] if i < len(p) else Fr(0)) + s*(q[i] if i < len(q) else Fr(0)) for i in range(n)])
def divmod_poly(a, b):
    a, b = trim(a), trim(b); q = [Fr(0)] * max(1, len(a) - len(b) + 1); a = list(a)
    while len(a) >= len(b) and any(a):
        k = len(a) - len(b); c = a[-1] / b[-1]; q[k] = c
        for i in range(len(b)): a[k + i] -= c * b[i]
        a.pop(); a = a if a else [Fr(0)]
    return trim(q), trim(a)
def sturm_roots(p, lo, hi):
    """number of distinct real roots of p in (lo, hi]; p(lo), p(hi) nonzero"""
    assert ev(p, lo) != 0 and ev(p, hi) != 0
    seq = [trim(p), trim([i * p[i] for i in range(1, len(p))])]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = divmod_poly(seq[-2], seq[-1])[1]
        if len(r) == 1 and r[0] == 0: break
        m = max(abs(c) for c in r); seq.append([-c / m for c in r])
    def V(x):
        s = [v for v in (ev(q, x) for q in seq) if v != 0]
        return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))
    return V(lo) - V(hi)
def positive_on(p, lo=Fr(-1), hi=Fr(1)): return ev(p, lo) > 0 and ev(p, hi) > 0 and sturm_roots(p, lo, hi) == 0
def cheb(n):
    a, b = [Fr(1)], [Fr(0), Fr(1)]
    for _ in range(n): a, b = b, add([Fr(0)] + [2*c for c in b], a, -1)
    return a
def modsq(z):
    q = [Fr(0)]
    for d in range(len(z)):
        r = sum(z[k] * z[k + d] for k in range(len(z) - d)); q = add(q, [(r if d == 0 else 2*r) * x for x in cheb(d)])
    return q
def mul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return trim(r)
def majorises(z):
    """|P|^2 >= |cos(t/2)| for all t: with Q(c) = |P|^2 >= 0 this is Q^2 > (1+c)/2 on [-1,1] (strict; Sturm over Q)"""
    Q = modsq(z); return positive_on(add(mul(Q, Q), [Fr(1, 2), Fr(1, 2)], -1))

# ---------------------------------------------------------------- certificate
results = []; T0 = time.time()
def check(label, text, ok):
    ok = bool(ok); results.append(ok); print("%-5s %-4s %s" % (label, "ok" if ok else "FAIL", text), flush=True); return ok
CERT = json.load(open(sys.argv[1])); RATE = Fr(sys.argv[2]) if len(sys.argv) > 2 else Fr(0)
H = CERT["H"]; h1 = Fr(CERT["h1"])
print("H = %d, h1 = %s, %d polynomials" % (H, CERT["h1"], len(CERT["polys"])))

print("--- carry automaton, recomputed from its definition")
def step(s, d):
    c, r = s
    return ((c + d)//2, 2*r + d) if (c + d) % 2 == 0 else None
BOX = H + 2                        # proved: relevant states have |c|, |r| < H
states = {(c, r) for c in range(-BOX, BOX + 1) for r in range(-BOX, BOX + 1)}
E = [(s, d, step(s, d)) for s in states for d in range(-H, H + 1) if step(s, d) in states]
def closure(start, edges):
    adj = {}
    for x, y in edges: adj.setdefault(x, []).append(y)
    seen = set(start); st = list(start)
    while st:
        for y in adj.get(st.pop(), ()):
            if y not in seen: seen.add(y); st.append(y)
    return seen
acc = [s for s in states if s[0] + 2*s[1] == 0]
rel = closure([(0, 0)], [(x, y) for x, _, y in E]) & closure(acc, [(y, x) for x, _, y in E])
edges = [(x, d, y) for x, d, y in E if x in rel and y in rel]
check("V1a", "%d relevant states, all with |c|, |r| < H; %d transitions" % (len(rel), len(edges)), all(abs(c) < H and abs(r) < H for c, r in rel))
check("V1b", "symmetric under simultaneous sign change", {((-x[0],-x[1]), -d, (-y[0],-y[1])) for x, d, y in edges} == set(edges))
kacc = [s for s in states if s[1] == 0 or (abs(s[1]) == 1 and s[0]*s[1] < 0)]
krel = closure([(0, 0)], [(x, y) for x, _, y in E]) & closure(kacc, [(y, x) for x, _, y in E])
check("V1c", "kappa-palindromes: the acceptance r = 0 or (|r| = 1, c r < 0) gives no new relevant state", krel <= rel)
cnt, wk, vec = [], [], {(0, 0): 1}; relacc = [s for s in acc if s in rel]
for N in range(1, 6):
    c_ = [2**k + 2**(2*N - k) for k in range(N)]
    half = {}
    for v in product(range(-H, H + 1), repeat=N//2): t = sum(x*y for x, y in zip(v, c_)); half[t] = half.get(t, 0) + 1
    cnt.append(sum(half.get(-sum(x*y for x, y in zip(v, c_[N//2:])), 0) for v in product(range(-H, H + 1), repeat=N - N//2)))
    nv = {}
    for x, d, y in edges:
        if x in vec: nv[y] = nv.get(y, 0) + vec[x]
    vec = nv; wk.append(sum(vec.get(s, 0) for s in relacc))
check("V1d", "brute-force relation counts N = 1..5 %s = accepted runs of the automaton" % cnt, cnt == wk)

rep = lambda s: max(s, (-s[0], -s[1]))
EDG = {}
for x, d, y in edges: EDG.setdefault(x, []).append((abs(d), rep(y)))
def exp_lower(g): return sum(g**k / factorial(k) for k in range(21))      # <= e^g for g >= 0
CW = Fr(1); GTOP = Fr(0); NF = 0
def level_ok(L):
    """A(tau) w <= e^g w on all relevant states, w > 0"""
    global CW
    g = Fr(L["g"]); tau = [Fr(1)] + [Fr(x) for x in L["tau"]]; w = {tuple(map(int, k.split(","))): Fr(x) for k, x in L["w"].items()}
    if g < 0 or len(tau) != H + 1 or min(tau) < 0 or min(w.values()) <= 0 or set(w) != {rep(s) for s in rel}: return False
    e = exp_lower(g); CW = max(CW, max(w.values()) / min(w.values()))
    return all(sum(tau[d] * w[y] for d, y in EDG.get(x, ())) <= e * w[rep(x)] for x in rel)
def ells(D, d, om):
    """the linear functional l with rho_beta(d) <= sum beta_k l_k for beta supported on D; om must contain every pair (k, k+d) of D"""
    pairs = [k for k in D if k + d in D]
    if set(om) != {str(k) for k in pairs}: return None
    o = {k: Fr(om[str(k)]) for k in pairs}
    if any(x <= 0 for x in o.values()): return None
    l = {k: Fr(0) for k in D}
    for k in pairs: l[k] += o[k] / 2; l[k + d] += 1 / (2 * o[k])
    return l
def vacuous(D, d, v, tau):
    if v is None: return not any(k + d in D for k in D)
    l = ells(D, d, v[1]); return v[0] == "v" and l is not None and max(l.values()) <= tau
def B_ok(z, lnz, p, phi):
    """sum_k |z_k|^p exp((p-1) phi_k) <= exp(-(p-1) h1), phi a dict on the support"""
    return sum(exp_up(p * lnz[k] + (p - 1) * (phi[k] + h1)) for k in lnz) <= SC

U = CERT["universal"]; full = set(range(H + 1)); GTOP = Fr(U["g"])
check("V2", "universal level: rho_beta(d) <= tau_d for every beta on 0..%d; A(tau) w <= e^g w with g = %s" % (H, U["g"]), level_ok(U) and all(vacuous(full, d, U["viol"][d-1], Fr(U["tau"][d-1])) for d in range(1, H + 1)))
print("--- polynomials (hypotheses (A), (B) and the ladders)")
def poly(P, shift=Fr(0), verbose=True):
    """all checks for one polynomial; shift is added to every g in the functionals (negative controls only)"""
    global NF
    z = [Fr(x) for x in P["z"]]; D = {k for k in range(H + 1) if z[k] != 0}; pm, pp = Fr(P["pm"]), Fr(P["pp"])
    lnz = {k: ln(abs(z[k])).hi for k in D}; Ls = P["levels"]
    A_ = len(z) == H + 1 and 1 < pm < pp <= 2 and majorises(z)
    L_ = all(level_ok(L) for L in Ls) and all(Fr(L["g"]) <= GTOP for L in Ls)
    g0 = Fr(Ls[-1]["g"]) + shift
    B0 = all(B_ok(z, lnz, p, {k: g0 for k in D}) for p in (pm, pp))
    R_ = True; nf = 0
    for j, L in enumerate(Ls):
        for d in range(1, H + 1):
            v = L["viol"][d-1]; tau = Fr(L["tau"][d-1])
            if v is None or v[0] == "v": R_ &= vacuous(D, d, v, tau); continue
            if j == 0: R_ = False; continue
            l = ells(D, d, v[2]); s = Fr(v[1])
            if l is None or s < 0 or pm == 1: R_ = False; continue
            g = Fr(Ls[j-1]["g"]) + shift; phi = {k: g + s * (l[k] - tau) for k in D}
            R_ &= all(B_ok(z, lnz, p, phi) for p in (pm, pp)); nf += 1
    NF += nf
    return A_, B0, L_, R_, nf
for P in CERT["polys"]:
    A_, B0, L_, R_, nf = poly(P); t = "%s on [%s, %s]" % (P["name"], P["pm"], P["pp"])
    check("V3A", "%s: |P|^2 >= |cos(t/2)| (exact, Sturm over Q)" % t, A_)
    check("V3B", "%s: (B) with the constant charge g = %s of the lowest level, both ends" % (t, P["levels"][-1]["g"]), B0)
    check("V3L", "%s: %d levels, A(tau) w <= e^g w, exact" % (t, len(P["levels"])), L_)
    check("V3R", "%s: ladder, %d functionals satisfy (B) at both ends, all other thresholds are never exceeded" % (t, nf), R_)
Ps = CERT["polys"]
P0 = Fr(Ps[0]["pm"]); TAU0 = 2*(1 - 1/P0)
check("V3C", "the p-intervals cover [%s, 2]" % Ps[0]["pm"], Fr(Ps[-1]["pp"]) == 2 and all(Fr(Ps[i+1]["pm"]) <= Fr(Ps[i]["pp"]) for i in range(len(Ps)-1)))
print("--- final inequalities")
gmin = min(Fr(L["g"]) for P in Ps for L in P["levels"])
c = Fr(47, 100) * ln(Fr(4, 3)) / 3
check("V4", "small tau needs no polynomial: (47/100) ln(4/3)/3 = %.6f > tau(p0) (h1 + g_min) = %.6f" % (float(c), float(TAU0*(h1+gmin))), c.lo > TAU0 * (h1 + gmin))
check("V5", "largest type class: ln(H+1) - g_top - h1 = %.4f (not used in the proof, information)" % (float(ln(H+1)) - float(GTOP + h1)), True)
rate = h1 / ln(2)
check("V6", "rho = h1/ln 2 = %.8f > %s, so every theta < %s" % (float(rate), RATE, RATE/2), rate.lo > RATE)
check("V7", "rho < log2(pi/2) < 0.6514964 (consistency with the ceiling)", rate.hi < Fr("0.6514964"))
print("--- negative controls (each statement is false and must be rejected)")
P = Ps[-1]; Q = dict(P); Q["z"] = [str(Fr(x) * Fr("0.9999")) for x in P["z"]]
check("X1", "last polynomial scaled by 0.9999: (A) rejected", not poly(Q)[0])
check("X2", "last polynomial with all charges raised by 0.002: (B) and the ladder rejected", not (poly(P, Fr("0.002"))[1] or poly(P, Fr("0.002"))[3]))
Q = json.loads(json.dumps(P)); Q["levels"][-1]["g"] = str(Fr(Q["levels"][-1]["g"]) * Fr("0.9"))
check("X3", "lowest level with g reduced by 10 %: matrix inequality rejected", not poly(Q)[2])
Q = json.loads(json.dumps(P)); Q["levels"].pop(len(Q["levels"])//2)
check("X4", "ladder with one level removed: rejected", not poly(Q)[3])
Q = json.loads(json.dumps(P)); j = next(d for d in range(H) if Q["levels"][-1]["viol"][d] and Q["levels"][-1]["viol"][d][0] == "f"); Q["levels"][-1]["viol"][j][2].popitem()
check("X5", "a functional that misses one digit pair: rejected", not poly(Q)[3])
check("X6", "sanity: exp_up(1), exp_up(-1), ln 2", Fr(exp_up(Fr(1)), SC) - Fr("2.718281828459045235360287") < Fr(1, 10**23) and exp_up(Fr(1)) > Fr("2.718281828459045235360287") * SC and 0 < Fr(exp_up(Fr(-1)), SC) - Fr("0.367879441171442321595523") < Fr(1, 10**23) and Fr("0.693147180559945309417") < ln(2).lo and ln(2).hi < Fr("0.693147180559945309418"))
print("=" * 60)
print("%d checks, %d failed; %d ladder functionals (controls included); C_w = %.3g; %.0f s" % (len(results), results.count(False), NF, float(CW), time.time() - T0))
print("PASS" if all(results) else "FAIL")
sys.exit(0 if all(results) else 1)

#!/usr/bin/env python3
"""Standalone verifier for BLOCK_THEOREM.md.

Checks every finite numerical hypothesis of the proof.  Standard library only.  No floating point is used in any
decision: all numbers are exact rationals (fractions.Fraction) or rational intervals with outward rounding (class I).
Labels V1, V2, ... are those of section 10 of BLOCK_THEOREM.md.  Run:  python3 -I verify_block_theorem.py
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial, isqrt
import sys

# --------------------------------------------------------------------------------------------------------------
# rational interval arithmetic: endpoints are multiples of 2^-PREC, rounded outward
# --------------------------------------------------------------------------------------------------------------
PREC = 240
ONE = 1 << PREC
def dn(x): return Fr((x.numerator * ONE) // x.denominator, ONE)
def up(x): return Fr(-((-x.numerator * ONE) // x.denominator), ONE)

class I:
    """closed interval [lo, hi] of rationals"""
    def __init__(s, lo, hi=None):
        lo = Fr(lo); hi = lo if hi is None else Fr(hi)
        assert lo <= hi
        s.lo, s.hi = dn(lo), up(hi)
    def __add__(s, o): o = iv(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-iv(o))
    def __rsub__(s, o): return iv(o) - s
    def __mul__(s, o):
        o = iv(o); p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = iv(o); assert o.lo > 0 or o.hi < 0
        p = [s.lo/o.lo, s.lo/o.hi, s.hi/o.lo, s.hi/o.hi]; return I(min(p), max(p))
    def __rtruediv__(s, o): return iv(o) / s
    def str(s, n=9):
        return "%.*g" % (n, float((s.lo + s.hi) / 2))
def iv(x): return x if isinstance(x, I) else I(x)

def _atanh2(t):
    """interval for 2*atanh(t), t rational with |t| <= 1/4"""
    assert abs(t) <= Fr(1, 4)
    J = PREC // 4 + 4; s = I(0); T = I(t); T2 = T * T; pw = T
    for j in range(J):
        s = s + pw / (2*j + 1); pw = pw * T2
    rem = Fr(1, 4)**(2*J + 1) * 2               # sum_{j>=J} |t|^(2j+1)/(2j+1) <= |t|^(2J+1)/(1-t^2)
    return 2 * (s + I(-rem, rem))
def _ln_rat(x):
    """interval for ln x, x a positive rational"""
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / Fr(2)**k                           # 1/2 < m < 2
    while m >= Fr(3, 2): m /= 2; k += 1
    while m < Fr(3, 4): m *= 2; k -= 1
    t = (m - 1) / (m + 1)                      # -1/7 <= t < 1/5
    a, b = _atanh2(dn(t)), _atanh2(up(t))
    r = I(a.lo, b.hi)
    return r + k * _ln2() if k else r
_c = {}
def _ln2():
    if 'l2' not in _c: _c['l2'] = _atanh2(Fr(1, 5)) + _atanh2(Fr(1, 7))   # ln(3/2) + ln(4/3)
    return _c['l2']
def ln(x):
    if isinstance(x, I): return I(_ln_rat(x.lo).lo, _ln_rat(x.hi).hi)
    return _ln_rat(Fr(x))
def _exp_rat(x):
    r = 0; y = x
    while abs(y) > Fr(1, 2): y /= 2; r += 1
    Y = I(y); s = I(1); term = I(1); n = 70
    for j in range(1, n): term = term * Y / j; s = s + term
    rem = Fr(1, 2)**n * 2 / factorial(n); s = s + I(-rem, rem)
    for _ in range(r): s = s * s
    return s
def exp(x):
    x = iv(x); return I(_exp_rat(x.lo).lo, _exp_rat(x.hi).hi)
def sqrt(x):
    x = iv(x); assert x.lo >= 0
    f = lambda q: isqrt((q.numerator * ONE * ONE) // q.denominator)
    return I(Fr(f(x.lo), ONE), Fr(f(x.hi) + 2, ONE))

# --------------------------------------------------------------------------------------------------------------
# polynomials over Q (ascending coefficients) and Sturm sequences
# --------------------------------------------------------------------------------------------------------------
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
        a.pop()
        a = a if a else [Fr(0)]
    return trim(q), trim(a)
def sturm_roots(p, lo, hi):
    """number of distinct real roots of p in (lo, hi]; p(lo), p(hi) nonzero"""
    assert ev(p, lo) != 0 and ev(p, hi) != 0
    d = trim([i * p[i] for i in range(1, len(p))]); seq = [trim(p), d]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = divmod_poly(seq[-2], seq[-1])[1]
        if len(r) == 1 and r[0] == 0: break
        m = max(abs(c) for c in r); seq.append([-c / m for c in r])
    def V(x):
        s = [v for v in (ev(q, x) for q in seq) if v != 0]
        return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))
    return V(lo) - V(hi)
def positive_on(p, lo=Fr(-1), hi=Fr(1)):
    return ev(p, lo) > 0 and ev(p, hi) > 0 and sturm_roots(p, lo, hi) == 0
def cheb(n):
    a, b = [Fr(1)], [Fr(0), Fr(1)]
    for _ in range(n): a, b = b, add([Fr(0)] + [2*c for c in b], a, -1)
    return a
def modsq(z):
    """|sum z_k e^{ikt}|^2 as a polynomial in c = cos t, for real z"""
    q = [Fr(0)]
    for d in range(len(z)):
        r = sum(z[k] * z[k + d] for k in range(len(z) - d)); q = add(q, [(r if d == 0 else 2*r) * x for x in cheb(d)])
    return q
def majorises(z, g):
    """|P|^2 >= |g(cos t)| for all t: both Q - g and Q + g are >= 0 on [-1,1]; an exact zero at c = 1 is divided out"""
    Q = modsq(z); out = []
    for s in (1, -1):
        D = add(Q, g, -s); n = 0
        while ev(D, Fr(1)) == 0: D, r = divmod_poly(D, [Fr(1), Fr(-1)]); assert r == [0]; n += 1
        out.append(positive_on(D))
    return all(out)

# --------------------------------------------------------------------------------------------------------------
results = []
def check(label, text, ok):
    ok = bool(ok); results.append(ok); print("%-5s %-4s %s" % (label, "ok" if ok else "FAIL", text), flush=True); return ok

q0 = Fr(475009631643254, 10**15); h0 = -ln(q0); Phi = Fr(12, 5); g8 = [Fr(2, 5), Fr(3, 5)]
D = lambda s, l: [Fr(s) * Fr(x) for x in l.split()]
WEIGHTED = [   # section 4.2: name, z, p-, p+
 ("W1", D("1",       "0 0 0 0.135 0.73 0.135 0 0 0"), Fr(1), Fr("1.1")),
 ("W2", D("1.00005", "0.008561 0.139344 0.709244 0.137635 0.008288 -0.000078 -0.002472 -0.000503 0"), Fr("1.06"), Fr("1.356")),
 ("W3", D("1.00005", "0.009180 -0.035787 0.018376 0.153606 0.669415 0.160970 0.025331 -0.002114 0.001596"), Fr("1.354"), Fr("1.629")),
 ("W4", D("1.00005", "0.150202 0.638169 0.202236 0.051114 -0.068805 0.037285 -0.010739 -0.000300 0.001287"), Fr("1.62"), Fr("1.9155")),
 ("W5", D("1.00005", "0.578258 0.344159 0.127604 -0.072961 0.027865 -0.001104 -0.007933 0.006307 -0.002166"), Fr("1.915"), Fr(2))]
UNWEIGHTED = [  # section 4.3
 ("U1", D("1",      "0.135 0.73 0.135 0 0 0 0 0 0"), Fr(1), Fr("1.1")),
 ("U2", D("1.0001", "0.0065 0.13845 0.71058 0.13942 0.00661 0 -0.00007 -0.00148 0"), Fr("1.05"), Fr("1.33")),
 ("U3", D("1.0001", "0.00451 -0.01762 0.02137 0.15593 0.67206 0.15593 0.02137 -0.01762 0.00451"), Fr("1.31"), Fr("1.623")),
 ("U4", D("1.0001", "0.00155 -0.00081 -0.01026 0.0371 -0.06921 0.05203 0.20598 0.63764 0.14647"), Fr("1.622"), Fr("1.8955")),
 ("U5", D("1.0001", "0.05522 -0.09553 0.08073 0.2848 0.60718 0.07954 0.00455 0.00758 -0.02407"), Fr("1.8945"), Fr(2))]

def normB(z, p, eps1, phi7, lq=None):
    """interval for (p-1)(ln q0 + eps1) - ln sum_k |z_k|^p e^{(p-1) phi_k}; condition (B) is: this is >= 0"""
    lq = ln(q0) if lq is None else lq
    S = I(0)
    for k, x in enumerate(z):
        x = x if isinstance(x, I) else abs(x)
        if isinstance(x, I) or x != 0:
            S = S + exp(p * ln(x) + ((p - 1) * phi7 if k >= 7 else 0))
    return (p - 1) * (lq + eps1) - ln(S)
def B_ok(z, p, eps1, phi7, lq=None):
    if p == 1: return sum(abs(x) for x in z) <= 1, "exact, sum|z_k| <= 1"
    m = normB(z, p, eps1, phi7, lq); return m.lo > 0, "margin %.3g" % float(m.lo)

def family(tag, fam, eps1, phi7, g, lq=None, start=Fr(1), end=Fr(2)):
    for nm, z, lo, hi in fam:
        check(tag + "A", "%s: |P|^2 - f >= 0 on both sign branches (exact, Sturm over Q)" % nm, majorises(z, g))
        for p in (lo, hi):
            ok, m = B_ok(z, p, eps1, phi7, lq); check(tag + "B", "%s: norm condition at p = %s (%s)" % (nm, float(p), m), ok)
    check(tag + "C", "the p-intervals cover [%s, %s]" % (float(start), float(end)), fam[0][2] == start and fam[-1][3] == end and all(fam[i+1][2] <= fam[i][3] for i in range(len(fam)-1)))

print("q0 = 0.475009631643254 (exact decimal), h0 = -ln q0 =", h0.str(12))
print("--- polynomials with carry weights: eps1 = 0.004, phi_7 = phi_8 = 12/5 (section 4.2)")
family("V1", WEIGHTED, Fr("0.004"), Phi, g8)
print("--- polynomials without weights: eps1 = 0.0028 (section 4.3)")
family("V2", UNWEIGHTED, Fr("0.0028"), Fr(0), g8)

print("--- tile and near-origin constants (section 6)")
N200 = factorial(200) // (factorial(146) * factorial(27)**2)
check("V3a", "N * q0^200 > 1 with N = 200!/(146! 27!^2), exact integers; ln N/200 = %s > h0" % (ln(Fr(N200))/200).str(9), N200 * q0.numerator**200 > q0.denominator**200)
eta0 = q0**200 - Fr(1, N200)
check("V3b", "eta0 = q0^200 - 1/N lies in (0,1); ln eta0 = %s" % ln(eta0).str(8), 0 < eta0 < 1)
u = Fr(27, 100)
check("V4a", "u = 27/100: 3/5 - 2u >= 1/40 and 2u^2 < (3/5)^2 and u < 3/5", Fr(3,5) - 2*u >= Fr(1,40) and 2*u*u < Fr(9,25) and u < Fr(3,5))
check("V4b", "(1-2u)^2 > (1/5) e^{1/20}", iv((1 - 2*u)**2).lo > (Fr(1,5) * exp(Fr(1,20))).hi)
check("V5a", "e^{-6/5} > 1/5 (f <= e^{-0.6 s} beyond the zero of f)", exp(Fr(-6,5)).lo > Fr(1,5))
alpha = Fr(1, 50000)
check("V5b", "gluing, S <= 1/2: (1-alpha)(1/80)(7/10) > 160 alpha, alpha = 1/50000", (1 - alpha) * Fr(1,80) * Fr(7,10) > 160 * alpha)
check("V5c", "gluing, S >= 1/2: (1-alpha) e^{1/160} > 1", ((1 - alpha) * exp(Fr(1,160))).lo > 1)

print("--- carry automaton at H = 8 (section 8), recomputed from its definition")
H = 8
def step(s, d):
    c, r = s
    return ((c + d)//3, 3*r + d) if (c + d) % 3 == 0 else None
BOX = 50          # much larger than the proved box |c|, |r| <= 3
states = [(c, r) for c in range(-4, 5) for r in range(-BOX, BOX + 1)]
E = [(s, d, step(s, d)) for s in states for d in range(-H, H + 1) if step(s, d) and abs(step(s, d)[1]) <= BOX and abs(step(s, d)[0]) <= 4]
def closure(start, edges):
    adj = {}
    for a, b in edges: adj.setdefault(a, []).append(b)
    seen = set(start); st = list(start)
    while st:
        for b in adj.get(st.pop(), ()):
            if b not in seen: seen.add(b); st.append(b)
    return seen
F_ = closure([(0, 0)], [(a, b) for a, _, b in E]); acc = [s for s in states if s[0] + 3*s[1] == 0]
G_ = closure(acc, [(b, a) for a, _, b in E]); rel = F_ & G_
edges = {(a, d, b) for a, d, b in E if a in rel and b in rel}
O, A, C, Dd = (0, 0), (1, 3), (-2, 2), (-3, -1)
neg = lambda s: (-s[0], -s[1])
half = {(O, 0, O), (O, 3, A), (A, -7, C), (C, -4, C), (C, -7, Dd), (Dd, 3, O), (Dd, 0, neg(A)), (Dd, 6, A)}
expect = half | {(neg(a), -d, neg(b)) for a, d, b in half}
check("V6a", "relevant states: %d, edges: %d, equal to the list in section 8.1" % (len(rel), len(edges)), edges == expect and rel == {O, A, C, Dd, neg(A), neg(C), neg(Dd)} and len(edges) == 15)
check("V6b", "the only relevant accepting state is (0,0)", [s for s in acc if s in rel] == [O])
cls = {O: "O", A: "A", neg(A): "A", C: "C", neg(C): "C", Dd: "D", neg(Dd): "D"}
rows = {s: sorted((abs(d), cls[b]) for a, d, b in edges if a == s) for s in rel}
exprow = {"O": [(0, "O"), (3, "A"), (3, "A")], "A": [(7, "C")], "C": [(4, "C"), (7, "D")], "D": [(0, "A"), (3, "O"), (6, "A")]}
check("V6c", "rows of the one-digit matrix are those used for the weight vector (8.4)", all(rows[s] == exprow[cls[s]] for s in rel))
small = [(a, d, b) for a, d, b in edges if abs(d) <= 2]
w2 = {(a, b2) for a, d, b in small for a2, d2, b2 in small if a2 == b}
check("V6d", "walks with digits |d| <= 2 of length 2 start and end at (0,0) and use only 0", w2 == {(O, O)} and all(d == 0 for a, d, b in small))
cnt = []
for N in range(1, 6):
    c_ = [3**k + 3**(2*N - k) for k in range(N)]
    cnt.append(sum(1 for v in product(range(-H, H + 1), repeat=N) if sum(x*y for x, y in zip(v, c_)) == 0))
wk = []; vec = {O: 1}
for N in range(1, 6):
    nv = {}
    for a, d, b in edges:
        if a in vec: nv[b] = nv.get(b, 0) + vec[a]
    vec = nv; wk.append(vec.get(O, 0))
check("V6e", "brute-force relation counts N = 1..5 %s = accepted walks of the automaton" % cnt, cnt == wk)
nopath = {v: [(k, k + v) for k in range(9 - v)] for v in (3, 4, 6, 7)}
def comps(ed):
    par = list(range(9)); deg = [0]*9
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for a, b in ed: par[f(a)] = f(b); deg[a] += 1; deg[b] += 1
    size = {}
    for x in range(9): size[f(x)] = size.get(f(x), 0) + 1
    return max(size.values()), max(deg)
drop = lambda v, bad: [e for e in nopath[v] if e not in bad]
check("V7a", "digit graphs: differences 3 and 4 are disjoint paths with <= 3 vertices, 6 and 7 are matchings", comps(nopath[3])[0] == 3 and comps(nopath[4])[0] == 3 and comps(nopath[6])[1] == 1 and nopath[7] == [(0, 7), (1, 8)] and nopath[4] == [(0,4),(1,5),(2,6),(3,7),(4,8)])
check("V7b", "difference 4: without {4-8, 3-7} and without {0-4, 1-5} the rest is a matching", comps(drop(4, [(4,8),(3,7)]))[1] == 1 and comps(drop(4, [(0,4),(1,5)]))[1] == 1)

print("--- weight-vector inequality (8.4): (L-1)(L^2(L-r4) - 1.5 r7^2) >= r7^2, r7^2 = y(1-y), on 0 < y <= 1/2, L = e^{12y/5}")
y0 = Fr(1, 200)
check("V8a", "analytic part 0 < y <= 1/200: Phi (1/2 - sqrt(y0) - 1.5 y0) > 1", (Phi * (Fr(1,2) - sqrt(y0) - Fr(3,2)*y0)).lo > 1)
def cell(lo, hi):
    """lower bound of LHS - RHS on [lo,hi] in (0,1/2]: L >= e^{Phi lo}, t2 = r7^2 = y(1-y) <= hi(1-hi), r4 <= min(1/sqrt2, 1/2+r7)"""
    t2 = hi * (1 - hi); r4 = min((Fr(1,2) + sqrt(t2)).hi, sqrt(Fr(1,2)).hi); L = exp(Phi * lo).lo
    br = L*L*(L - r4) - Fr(3,2)*t2
    return (L - 1)*br - t2 if br > 0 else Fr(-1)
st = [(y0, Fr(1, 2))]; n = 0; ok = True
while st and ok:
    lo, hi = st.pop()
    if cell(lo, hi) > 0: n += 1; continue
    if hi - lo < Fr(1, 10**6): ok = False
    mid = (lo + hi)/2; st += [(mid, hi), (lo, mid)]
check("V8b", "interval subdivision on [1/200, 1/2], %d cells, every cell strictly positive" % n, ok)
L1 = exp(Fr(6, 5))   # Lambda at y = 1/2
check("V8c", "max weight bound 2 L1 (2(L1-1)) (L1-1/2)/sqrt2 <= 62, L1 = e^{6/5}; and Phi/sqrt2 >= 1", (2*L1*(2*(L1 - 1))*(L1 - Fr(1,2))/sqrt(2)).hi <= 62 and (Phi/sqrt(2)).lo >= 1)
check("V8d", "other weights below 62: 2(L1-1) L1/sqrt2 and (L1-1)/sqrt2", (2*(L1-1)*L1/sqrt(2)).hi <= 62 and ((L1-1)/sqrt(2)).hi <= 62)
check("V8e", "62 e^{12/5} <= 700", (62 * exp(Phi)).hi <= 700)

print("--- size of K (section 7.4) and final arithmetic (section 9)")
check("V9a", "ln 5 - h0 > 1/2 and 1000/2 > 4 ln 1001 (W >= 1)", (ln(5) - h0).lo > Fr(1,2) and (4*ln(1001)).hi < 500)
check("V9b", "ln 9 + 6/5 <= 3.4, ln 50000 <= 10.9, ln 1000 >= 6.9, ln 700 <= 6.56", (ln(9) + Fr(6,5)).hi <= Fr("3.4") and ln(50000).hi <= Fr("10.9") and ln(1000).lo >= Fr("6.9") and ln(700).hi <= Fr("6.56"))
check("V9c", "24*1.002*1.001 + 1 <= 30; 3.4*1001 + 10.9 <= 6.9*1000; 17*1.001*6.9 + 6.56 <= 18*6.9", Fr(24)*Fr("1.002")*Fr("1.001") + 1 <= 30 and Fr("3.4")*1001 + Fr("10.9") <= 6900 and 17*Fr("1.001")*Fr("6.9") + Fr("6.56") <= 18*Fr("6.9"))
lndelta = 2*ln(eta0) - ln(509440)                          # delta = eta0^2/(80*199*32)
check("V9d", "80*199*32 = 509440", 80*199*32 == 509440)
def lnc1(eps, eps1): e = Fr(eps) - Fr(eps1); return ln(Fr(3,5)) + lndelta + ln(e) - ln(h0 + e)
for eps in ("0.0045", "0.0041"):
    l = lnc1(eps, "0.004"); kap = 10**146
    check("V9e", "eps = %s: ln c1 = %s and c1 kappa >= 30 ln kappa at kappa = 10^146 (K = 10^292)" % (eps, l.str(7)), (l + ln(kap)).lo > ln(30*ln(kap)).hi and l.hi < -100*ln(10).lo)
l = lnc1("0.0045", "0.004"); kap = 10**145
check("V9f", "eps = 0.0045: c1 kappa >= 30 ln kappa already at kappa = 10^145 (K = 10^290), and 200 | 10^290", (l + ln(kap)).lo > ln(30*ln(kap)).hi and 10**290 % 200 == 0)
def rate(eps): return (h0 - Fr(eps) - Fr(1, 10**100)) / ln(3)
r = rate("0.0045")
check("V10a", "psi - Delta >= (h0 - 0.0045 - 10^-100)/ln 3 = %s > 0.6735" % r.str(9), r.lo > Fr("0.6735"))
check("V10b", "0.6735 > 0.6732 = 2*0.3366, > 0.67224 = 2*0.33612, > 2*0.332680", Fr("0.6735") > max(2*Fr("0.3366"), 2*Fr("0.33612"), 2*Fr("0.332680")))
check("V10c", "eps = 0.0041: psi - Delta >= %s > 0.6738; limit eps -> 0.004: %s" % (rate("0.0041").str(9), rate("0.004").str(9)), rate("0.0041").lo > Fr("0.6738"))
check("V10d", "without carries, eps -> 0.0028: psi -> %s > 0.6750" % rate("0.0028").str(9), rate("0.0028").lo > Fr("0.6750"))
a = Fr(3, 10)
check("V10e", "a = 3/10: fourth moment 70a^4-80a^3+36a^2-8a+1 = %s < 1/3 (theta_w > 0)" % (70*a**4 - 80*a**3 + 36*a**2 - 8*a + 1), 70*a**4 - 80*a**3 + 36*a**2 - 8*a + 1 < Fr(1,3))

print("--- degree 3 (section 11): a = 0.298755, q0 = 1/2")
a3 = Fr(298755, 10**6); g3 = [1 - 2*a3, 2*a3]; kp = 4*a3 - 1
FAM3 = [("T1", D("1", "0.125 0.75 0.125 0"), Fr(1), Fr("1.1")), ("T2", D("1.0002", "0.1262 0.7107 0.154 0.0111"), Fr("1.1"), Fr("1.5")),
        ("T3", D("1.001", "0.6400 0.3002 0.0808 -0.0208"), Fr("1.5"), Fr("1.6"))]
lhalf = -ln(2)
family("V11", FAM3, Fr(0), Fr(0), g3, lhalf, Fr(1), Fr("1.6"))
q = [Fr(1,2), (3 - 4*a3)/4, kp/2, -kp/4]                    # cosine coefficients of the line Q1
Q1 = [Fr(0)]
for d in range(4): Q1 = add(Q1, [q[d]*x for x in cheb(d)])
check("V11D", "Q1 = g + kappa c^2 (1-c) identically, 0 < kappa < 1/4", Q1 == trim(add(g3, [0, 0, kp, -kp])) and 0 < kp < Fr(1,4))
z = D("1", "0.622446334229 0.318358674765 0.0983590099095 -0.0391640189033")
Fz = [sum(x*x for x in z) - q[0]] + [2*sum(z[k]*z[k+d] for k in range(4-d)) - q[d] for d in (1, 2, 3)]
J = [[2*z[0], 2*z[1], 2*z[2], 2*z[3]], [2*z[1], 2*(z[0]+z[2]), 2*(z[1]+z[3]), 2*z[2]], [2*z[2], 2*z[3], 2*z[0], 2*z[1]], [2*z[3], Fr(0), Fr(0), 2*z[0]]]
def inv(Mx):
    n = len(Mx); Mx = [list(r) + [Fr(i == j) for j in range(n)] for i, r in enumerate(Mx)]
    for i in range(n):
        p = next(k for k in range(i, n) if Mx[k][i] != 0); Mx[i], Mx[p] = Mx[p], Mx[i]; d = Mx[i][i]; Mx[i] = [x/d for x in Mx[i]]
        for k in range(n):
            if k != i: f = Mx[k][i]; Mx[k] = [x - f*y for x, y in zip(Mx[k], Mx[i])]
    return [r[n:] for r in Mx]
Ji = inv(J); nJ = max(sum(abs(x) for x in r) for r in Ji); beta = max(abs(sum(x*y for x, y in zip(r, Fz))) for r in Ji)
check("V11E", "Newton-Kantorovich: beta*|J^-1|*12 <= 1/2, an exact factor of Q1 lies within 2 beta = %.2g" % float(2*beta), beta*nJ*12 <= Fr(1,2) and 2*beta < Fr(1, 10**9))
zi = [I(abs(x) - 2*beta, abs(x) + 2*beta) for x in z]; m = normB(zi, Fr("1.6"), Fr(0), Fr(0), lhalf)
check("V11F", "norm condition for the factor at p = 1.6 (margin %.3g); at p = 2 equality by construction" % float(m.lo), m.lo > 0)
N160 = factorial(160)//(factorial(120)*factorial(20)**2)
check("V11G", "tile 160!/(120! 20!^2) > 2^160; slopes 2a - 1/2 >= 1/20, 4a^2 > 1/8; 1/4 > (4a-1) e^{1/10}; e^{-4a} > 4a-1", N160 > 2**160 and 2*a3 - Fr(1,2) >= Fr(1,20) and 4*a3**2 > Fr(1,8) and Fr(1,4) > (kp*exp(Fr(1,10))).hi and exp(-4*a3).lo > kp)
al = Fr(1, 2000)
check("V11H", "gluing: (1-alpha)(1/40)(7/10) > 22.5 alpha, (1-alpha)e^{1/80} > 1, a <= 0.3, alpha = 1/2000", (1-al)*Fr(1,40)*Fr(7,10) > Fr("22.5")*al and ((1-al)*exp(Fr(1,80))).lo > 1 and a3 <= Fr("0.3"))

print("--- negative controls (each of these statements is false and must be rejected)")
bad = [x*Fr("0.9999") for x in WEIGHTED[4][1]]
check("X1", "W5 scaled by 0.9999 is rejected by the Sturm test", not majorises(bad, g8))
check("X2", "W4 with eps1 = 0.0038 is rejected at one of its ends", not all(B_ok(WEIGHTED[3][1], p, Fr("0.0038"), Phi)[0] for p in WEIGHTED[3][2:]))
check("X3", "unweighted family with eps1 = 0.0026 is rejected", not all(B_ok(z_, p, Fr("0.0026"), Fr(0))[0] for _, z_, lo_, hi_ in UNWEIGHTED for p in (lo_, hi_)))
check("X4", "tile counts (26,148,26) fail the entropy condition", not (factorial(200)//(factorial(148)*factorial(26)**2)) * q0.numerator**200 > q0.denominator**200)
def cellP(P_, y): t2 = y*(1-y); r4 = min((Fr(1,2)+sqrt(t2)).lo, sqrt(Fr(1,2)).lo); L = exp(P_*y).hi; return (L-1)*(L*L*(L-r4)-Fr(3,2)*t2)-t2
check("X5", "Phi = 2 violates the weight-vector inequality at some y", any(cellP(Fr(2), Fr(k, 1000)) < 0 for k in range(1, 500)))
check("X6", "interval sanity: ln 2 in [0.693147180559945309, 0.693147180559945310], e in [2.718281828459045235, ...236]", Fr("0.693147180559945309") < ln(2).lo and ln(2).hi < Fr("0.693147180559945310") and Fr("2.718281828459045235") < exp(1).lo and exp(1).hi < Fr("2.718281828459045236"))

print("=" * 60)
print("%d checks, %d failed" % (len(results), results.count(False)))
print("PASS" if all(results) else "FAIL")
sys.exit(0 if all(results) else 1)

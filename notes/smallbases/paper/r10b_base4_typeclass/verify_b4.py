#!/usr/bin/env python3
"""verify_b4.py -- finite facts behind the base-4 block theorem (REPORT.txt, sections 3 to 5).
Standard library only. Every decision is made in exact integer / rational arithmetic (floats only propose trial values
that are then checked exactly, or are printed). Exit code 0 iff every check passes.

Instance: x (digit weight g = (x,1/2-x,1/2-x,x)), H (degree), rho1 (rate, base-4 logarithm), tile = class counts of the
digits -2..2, polys = list of (lo, hi, z), z = coefficients of P(theta) = sum_k z_k e^{ik theta}.
  f(theta) = |cos(theta/2)| |1-4x(1-cos theta)|,  with c = cos theta: f^2 = (1+c)/2 (1-4x+4xc)^2   (polynomial)
Checks per instance
  E  f^2 is |G_g|^2 (coefficient identity);  psi_4 > 1;  g(0), g(1) > 0
  A  |P|^2 >= f on the circle:  Q = |P|^2 as polynomial in c, Q^2 - f^2 > 0 on [-1,1] (Sturm)
  B  sum |z_k|^p <= 4^{-(p-1) rho1} at p = lo, hi (exact);   C  the intervals cover [1,2]
  D  tile: N0 >= 2*4^{kappa0 rho1};  phi^2 >= f e^{s/40} on 0<=s<=2
  F  f^2 <= e^{-s};   G  gluing constants;   K  size of the block length;   R  relations (box 12, base 4)
"""
import json, sys, math, itertools
from fractions import Fraction as Fr
DATA = { "A": { "x": "1/5", "H": 6, "rho1": "69/100", "tile": [ 3, 18, 78, 18, 3 ], "polys": [ { "lo": "1", "hi": "301/250", "z": [ "1/40", "3/20", "13/20", "3/20", "1/40", "0", "0" ] },
   { "lo": "148/125", "hi": "1591/1000", "z": [ "-1357/100000", "29/100000", "5019/100000", "17623/100000", "11947/20000", "7497/50000", "3967/100000" ] },
   { "lo": "1589/1000", "hi": "983/500", "z": [ "4249/100000", "12943/25000", "29547/100000", "15081/100000", "797/25000", "-1169/20000", "471/20000" ] },
   { "lo": "973/500", "hi": "2", "z": [ "-61/25000", "593/25000", "-3049/50000", "2683/50000", "16869/100000", "32677/100000", "24581/50000" ] } ] },
 "B": { "x": "179/1000", "H": 12, "rho1": "697/1000", "tile": [ 2, 27, 92, 27, 2 ], "polys": [ { "lo": "1", "hi": "1229/1000", "z": [ "1/75", "9/50", "46/75", "9/50", "1/75", "0", "0", "0", "0", "0", "0", "0", "0" ] },
   { "lo": "611/500", "hi": "817/500", "z": [ "-847/100000", "-27/10000", "1737/50000", "19233/100000", "11457/20000", "921/5000", "3169/100000", "-73/25000", "-769/100000", "119/20000", "-1/20000", "129/100000", "-23/20000" ] },
   { "lo": "807/500", "hi": "49/25", "z": [ "-103/50000", "49/10000", "3/12500", "-62/3125", "801/20000", "-2731/100000", "-407/20000", "207/4000", "21137/100000", "3369/6250", "19673/100000", "503/12500", "-729/50000" ] },
   { "lo": "97/50", "hi": "2", "z": [ "247/25000", "-1769/50000", "1557/25000", "-511/100000", "-1967/50000", "3423/100000", "15291/100000", "52221/100000", "1333/5000", "6249/100000", "-111/50000", "-733/100000", "-1053/50000" ] } ] },
 "C": { "x": "39/200", "H": 12, "rho1": "281/400", "tile": [ 3, 25, 94, 25, 3 ], "polys": [ { "lo": "1", "hi": "609/500", "z": [ "1/50", "1/6", "47/75", "1/6", "1/50", "0", "0", "0", "0", "0", "0", "0", "0" ] },
   { "lo": "599/500", "hi": "1463/1000", "z": [ "69/100000", "1/100000", "-119/100000", "-63/100000", "-49/20000", "9/100000", "1761/50000", "16881/100000", "60151/100000", "16631/100000", "3417/100000", "1/12500", "-31/12500" ] },
   { "lo": "1443/1000", "hi": "457/250", "z": [ "1581/100000", "-47/2000", "-631/100000", "4967/100000", "1153/6250", "55771/100000", "3651/20000", "2779/50000", "-11/3125", "-101/5000", "797/50000", "-683/100000", "-123/100000" ] },
   { "lo": "226/125", "hi": "2", "z": [ "1537/12500", "5249/10000", "6247/25000", "6757/50000", "-597/100000", "-6029/100000", "147/3125", "-73/6250", "-103/25000", "-7/50000", "629/100000", "-273/50000", "171/100000" ] } ] },
 "D": { "x": "1/4", "H": 12, "rho1": "673/1000", "tile": [ 7, 16, 104, 16, 7 ], "polys": [ { "lo": "1", "hi": "1177/1000", "z": [ "7/150", "8/75", "52/75", "8/75", "7/150", "0", "0", "0", "0", "0", "0", "0", "0" ] },
   { "lo": "1157/1000", "hi": "1373/1000", "z": [ "983/100000", "4713/100000", "1429/12500", "4147/6250", "459/4000", "4653/100000", "49/5000", "-29/20000", "-27/100000", "-197/100000", "-439/100000", "137/100000", "49/50000" ] },
   { "lo": "1373/1000", "hi": "1779/1000", "z": [ "-3563/100000", "2893/100000", "3251/50000", "6663/50000", "60109/100000", "3281/25000", "6493/100000", "183/6250", "-399/12500", "629/100000", "93/12500", "359/100000", "-69/20000" ] },
   { "lo": "1759/1000", "hi": "1929/1000", "z": [ "5273/100000", "12659/100000", "28571/50000", "3927/25000", "377/4000", "7247/100000", "-10317/100000", "1663/100000", "349/20000", "377/100000", "-1317/100000", "73/25000", "99/50000" ] },
   { "lo": "479/250", "hi": "2", "z": [ "13179/25000", "2457/10000", "17011/100000", "13167/100000", "-8671/100000", "-73/50000", "1149/100000", "1493/100000", "-1549/100000", "-3/25000", "31/12500", "351/100000", "-317/100000" ] } ] } }
bad = []
def check(name, ok, info=''):
    print(('PASS ' if ok else 'FAIL ') + name + ('   ' + info if info else ''), flush=True)
    if not ok: bad.append(name)
# ---------- polynomials over Q, lists of Fractions, index = power
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p
def add(p, q):
    n = max(len(p), len(q)); return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])
def mul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i + j] += a * b
    return trim(r)
def sc(p, a): return trim([a * t for t in p])
def ev(p, t):
    r = Fr(0)
    for a in reversed(p): r = r * t + a
    return r
def ints(p):  # positive multiple with coprime integer coefficients
    L = 1
    for a in p: L = L * a.denominator // math.gcd(L, a.denominator)
    q = [int(a * L) for a in p]; g = 0
    for a in q: g = math.gcd(g, a)
    return [a // g for a in q] if g else q
def negrem(p, q):  # positive multiple of -(p mod q), integer lists
    p = p[:]
    while len(p) >= len(q) and any(p):
        a = p[-1]; l = q[-1]; s = 1 if l > 0 else -1; k = len(p) - len(q)
        p = [abs(l) * t for t in p]
        for i in range(len(q)): p[i + k] -= s * a * q[i]
        p.pop()
        while len(p) > 1 and p[-1] == 0: p.pop()
        if len(p) < len(q): break
    return ints([Fr(-t) for t in p]) if any(p) else [0]
def roots_in(p, a, b):  # number of distinct real roots in (a,b], p(a), p(b) != 0
    s0 = ints(trim(p)); s1 = ints(trim([Fr(i * s0[i]) for i in range(1, len(s0))])); ch = [s0, s1]
    while len(ch[-1]) > 1:
        r = negrem(ch[-2], ch[-1])
        if r == [0]: break
        ch.append(r)
    def var(t):
        v = [ev([Fr(u) for u in q], t) for q in ch]; v = [1 if u > 0 else -1 for u in v if u != 0]
        return sum(1 for i in range(len(v) - 1) if v[i] != v[i + 1])
    return var(a) - var(b)
def positive(p, a, b):  # p > 0 on [a,b]
    return ev(p, a) > 0 and ev(p, b) > 0 and roots_in(p, a, b) == 0
# self-test of the Sturm code
assert roots_in([Fr(-1), Fr(0), Fr(2)], Fr(-1), Fr(1)) == 2 and roots_in([Fr(1), Fr(0), Fr(1)], Fr(-9), Fr(9)) == 0
assert roots_in(mul(mul([Fr(-1, 3), Fr(1)], [Fr(-1, 3), Fr(1)]), [Fr(1, 2), Fr(1)]), Fr(-1), Fr(1)) == 2
def cheb(n):
    a, b = [Fr(1)], [Fr(0), Fr(1)]
    if n == 0: return a
    for _ in range(n - 1): a, b = b, add(mul([Fr(0), Fr(2)], b), sc(a, Fr(-1)))
    return b
def f2(x): return mul([Fr(1, 2), Fr(1, 2)], mul([1 - 4 * x, 4 * x], [1 - 4 * x, 4 * x]))
def Qpoly(z):
    r = [sum(z[k] * z[k + d] for k in range(len(z) - d)) for d in range(len(z))]; q = [Fr(0)]
    for d in range(len(z)): q = add(q, sc(cheb(d), r[d] * (1 if d == 0 else 2)))
    return q
def in_s(p):  # p(c) -> p(1-s)
    q = [Fr(0)]
    for a in reversed(p): q = add(mul(q, [Fr(1), Fr(-1)]), [a])
    return q
# ---------- rational powers, exact
D18 = 10 ** 18
def up(v, P, Qd):  # u >= v^(P/Qd)
    if v == 0: return Fr(0)
    u = Fr(int(float(v) ** (P / Qd) * D18) + 10 ** 7, D18)   # relative 1e-9 headroom or better
    assert u ** Qd >= v ** P; return u
def down(v, P, Qd):  # u <= v^(P/Qd)
    u = Fr(int(float(v) ** (P / Qd) * D18) - 10 ** 7, D18)
    assert 0 < u and u ** Qd <= v ** P; return u
def polyA(z, x):
    Q = Qpoly(z); R = add(mul(Q, Q), sc(f2(x), Fr(-1)))
    if sum(z) == 1:  # simple zero at c = 1 divided out
        assert ev(R, Fr(1)) == 0
        q = []; r = Fr(0)
        for a in reversed(R): r = r + a; q.append(r)
        q.pop(); q = sc(list(reversed(q)), Fr(-1))    # R = (1-c) q
        assert mul([Fr(1), Fr(-1)], q) == trim(R)
        return positive(q, Fr(-1), Fr(1))
    return positive(R, Fr(-1), Fr(1))
def polyB(z, p, w1):  # w1 <= 4^-rho1
    P, Qd = p.numerator, p.denominator
    if p == 1: return sum(abs(t) for t in z) <= 1, 0.0
    l = sum(up(abs(t), P, Qd) for t in z); r = down(w1, P - Qd, Qd)
    return l <= r, math.log(r / l)

def instance(nm, I, quiet=False):
    x, H, rho = Fr(I['x']), I['H'], Fr(I['rho1']); tile = I['tile']; ok = {}
    w1 = down(Fr(1, 4), rho.numerator, rho.denominator)
    g = [x, Fr(1, 2) - x, Fr(1, 2) - x, x]
    r = [sum(g[i] * g[i + d] for i in range(4 - d)) for d in range(4)]; G2 = [Fr(0)]
    for d in range(4): G2 = add(G2, sc(cheb(d), r[d] * (1 if d == 0 else 2)))
    gg = [sum(g[i] * g[s - i] for i in range(4) if 0 <= s - i < 4) for s in range(7)]; m4 = sum(t * t for t in gg)
    ok['E  |G_g|^2 = f^2, g > 0, m_w(4) < 1/4'] = (trim(G2) == trim(f2(x)) and all(t > 0 for t in g) and m4 < Fr(1, 4), 'm4 = %.6f psi_4 = %.6f' % (m4, -math.log(m4, 4)))
    cover = Fr(1); first = True
    for i, P in enumerate(I['polys']):
        lo, hi = Fr(P['lo']), Fr(P['hi']); z = [Fr(t) for t in P['z']]; assert len(z) == H + 1 <= 13
        ok['A%d |P|^2 >= f' % (i + 1)] = (polyA(z, x), '')
        for e, p in (('lo', lo), ('hi', hi)):
            b, m = polyB(z, p, w1); ok['B%d (B) at p = %s' % (i + 1, p)] = (b, 'margin %.2e' % m)
        if lo > cover or (first and lo != 1): ok['C%d gap' % (i + 1)] = (False, '')
        cover = max(cover, hi); first = False
    ok['C  intervals cover [1,2]'] = (cover == 2, '')
    n = sum(tile); N0 = math.factorial(n)
    for t in tile: N0 //= math.factorial(t)
    ok['D1 tile class size N0 >= 2*4^(kappa0 rho1), kappa0 = %d' % n] = (tile == tile[::-1] and len(tile) == 5 and N0 ** rho.denominator >= 2 ** rho.denominator * 4 ** (n * rho.numerator), 'ln N0/kappa0 = %.6f, rate %.6f' % (math.log(N0) / n, math.log(N0) / n / math.log(4)))
    phi = [Fr(0)]
    for d, t in ((0, tile[2]), (1, 2 * tile[1]), (2, 2 * tile[0])): phi = add(phi, sc(cheb(d), Fr(t, n)))
    ph = in_s(phi); p4 = mul(mul(ph, ph), mul(ph, ph)); fs = in_s(f2(x))
    R = add(p4, sc(mul(fs, [Fr(1), Fr(1, 20), Fr(1, 400)]), Fr(-1)))   # e^t <= 1+t+t^2 for 0<=t<=1
    ok['D2 phi^2 >= f e^(s/40) on [0,2]'] = (R[0] == 0 and positive(R[1:], Fr(0), Fr(2)), '')
    e8 = [Fr(1)]
    for _ in range(8): e8 = mul(e8, [Fr(1), Fr(-1, 8)])                # (1-s/8)^8 <= e^-s for 0<=s<=8
    R = add(e8, sc(fs, Fr(-1))); ok['F  f^2 <= e^-s on [0,2]'] = (R[0] == 0 and positive(R[1:], Fr(0), Fr(2)), '')
    # size of K: kappa = 10^200, eta = 10^-5, h1 <= 1.3863 rho1, eta0 >= 4^(-kappa0 rho1)/2
    e0 = w1 ** n / 2; dl = e0 * e0 / (40960 * (n - 1)); c1 = dl * Fr(1, 10 ** 5) / (2 * rho * Fr(13863, 10000))
    ok['K  c1*kappa >= (3H+6) ln kappa at kappa = 10^200'] = (c1 * 10 ** 200 >= (3 * H + 6) * 200 * Fr(23026, 10000), 'log10 c1 = %.1f' % ((c1.numerator.bit_length() - c1.denominator.bit_length()) * math.log10(2)))
    if not quiet:
        print('--- instance %s: x = %s, H = %d, rho1 = %s = %.4f, tile %s, %d polynomials' % (nm, x, H, rho, rho, tile, len(I['polys'])))
        for k in ok: check(nm + '.' + k, *ok[k])
    return all(v[0] for v in ok.values()), [k for k in ok if not ok[k][0]]

if __name__ == '__main__':
    # G: constants common to all instances (H <= 12, x <= 1/4)
    al = Fr(1, 120000)
    check('G1 gluing, case 1: (1-a)/80*1/4 >= 360 a', (1 - al) / 320 >= 360 * al)
    check('G2 gluing, case 2: (1-a)(1+1/160) >= 1', (1 - al) * (1 + Fr(1, 160)) >= 1)
    check('G3 pi^2/4*144 <= 360', Fr(987, 100) * 36 <= 360, 'pi^2 < 9.87')
    check('G4 4x <= 1', all(4 * Fr(I['x']) <= 1 for I in DATA.values()))
    # R: palindromic relations sum u_k c_k = 0, |u_k| <= 12, c_k = 4^k + 4^(2N-k): brute force for small N, box 12 and, as control, box 15
    def rel(N, H):
        c = [4 ** k + 4 ** (2 * N - k) for k in range(N)]; R = range(-H, H + 1); cnt = {0: 1}
        for t in c:
            new = {}
            for s, m in cnt.items():
                for u in R: new[s + u * t] = new.get(s + u * t, 0) + m
            cnt = new
        return cnt[0]
    check('R1 no nonzero relation in the box 12 (N = 1..4, brute force; the proof is in REPORT 2.4)', [rel(N, 12) for N in (1, 2, 3, 4)] == [1, 1, 1, 1])
    print('     control, box 17 and 20 at N = 4:', rel(4, 17), rel(4, 20))
    for nm, I in DATA.items(): instance(nm, I)
    # negative controls: each must FAIL
    def ctl(name, nm, **ch):
        I = json.loads(json.dumps(DATA[nm])); 
        for k, v in ch.items():
            if k == 'zscale': I['polys'][v[0]]['z'] = [str(Fr(t) * Fr(v[1])) for t in I['polys'][v[0]]['z']]
            elif k == 'hi': I['polys'][v[0]]['hi'] = v[1]
            else: I[k] = v
        good, f = instance(nm, I, quiet=True); check('X  control: ' + name, not good, 'fails at ' + ', '.join(f[:4]))
    ctl('rate 0.693 above the line 0.6906 (instance A)', 'A', rho1='693/1000')
    ctl('x = 0.179 with the polynomials of x = 0.2', 'A', x='179/1000')
    ctl('last polynomial shrunk by 0.2 %', 'C', zscale=(3, '998/1000'))
    ctl('gap in the cover', 'C', hi=(1, '7/5'))
    ctl('tile too concentrated', 'A', tile=[1, 12, 74, 12, 1])
    ctl('tile too spread (curvature)', 'A', tile=[4, 20, 52, 20, 4])
    print('ALL CHECKS PASSED' if not bad else 'FAILED: %s' % bad); sys.exit(1 if bad else 0)

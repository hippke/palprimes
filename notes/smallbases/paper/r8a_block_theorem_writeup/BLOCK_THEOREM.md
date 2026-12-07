> Paper proof of the base-3 block theorem at degree 8, written 2026-12-07 by an AI agent. Paths refer to the author's machine and to files not published here.
> Unrefereed working document, unchanged below this note. The Lean proof (`B3Block.main` in `lean/B3Block/`) supersedes it.

# A positive-definite block above the sieve threshold (degree 8, base 3)

Status: proof written 2026-12-07 from the files listed in section 12. Every step was rederived for this document and **no step failed**. No human has checked it. The differences from the sources (changed constants, one replaced argument, an explicit $K$) are listed in section 12. All finite numerical facts are checked by `verify_block_theorem.py` (standard library only, exact or interval arithmetic), log in `verify_block_theorem.log`. Section 10 says which facts those are.

What is proved here: Theorem 1 and Theorem 2 of section 1.5, completely. What is quoted and not proved here: Theorem A of section 9, which turns the block into a level of distribution.

---

## 1. Statement

### 1.1 Notation

- $f(\theta)=\left|\tfrac25+\tfrac35\cos\theta\right|$ and $F_K(x)=\prod_{j=1}^K f(x_j)$ for $x\in\mathbb R^K$ ($2\pi$-periodic in each coordinate). In terms of $s=1-\cos\theta\in[0,2]$, $f=|1-\tfrac35 s|$. It is the modulus of the digit transform $\sum_d g(d)e^{id\theta}$ for the digit weights $g=(\tfrac3{10},\tfrac25,\tfrac3{10})$ in base 3.
- A *law of length $K$* is the law of a random vector $\xi\in\{-8,\dots,8\}^K$. Its transform is $T(x)=\mathbb E\,e^{i\xi\cdot x}=\sum_v\hat T(v)e^{iv\cdot x}$, $\hat T(v)=\mathbb P(\xi=v)$. Its *zero-mass* is $\hat T(0)=\mathbb P(\xi=0)$.
- $q_0:=0.475009631643254$ (this exact decimal), $h_0:=-\ln q_0=0.7444201980\ldots$, $\Phi:=\tfrac{12}5$.

### 1.2 Blocks and the rate $\psi$

A **block** of length $K$ is a law of length $K$ whose transform $T$ is real and satisfies
$$T(x)\ge F_K(x)\qquad\text{for all }x\in\mathbb R^K.$$
Automatically $T(0)=1$ and $\hat T\ge0$. Its **rate** is $\psi=-\tfrac1K\log_3\hat T(0)$.

### 1.3 The carry penalty $\Delta$

For $N\ge1$ put $c_k=3^k+3^{2N-k}$ ($0\le k<N$); these are the coefficients of the digits of a base-3 palindrome of $2N+1$ digits. Let $N=MK$, and split the positions $0,\dots,N-1$ into $M$ consecutive groups of $K$. Put
$$\nu(M)=\int_0^1\prod_{j=1}^{M}T\bigl(2\pi\alpha c_{(j-1)K},\dots,2\pi\alpha c_{jK-1}\bigr)\,d\alpha=\sum_{u:\ \sum_k u_kc_k=0}\ \prod_{j=1}^M\hat T(u^{(j)}),$$
where $u=(u^{(1)},\dots,u^{(M)})\in([-8,8]^K)^M$. The **carry penalty** is
$$\Delta=\limsup_{M\to\infty}\frac1{MK}\log_3\frac{\nu(M)}{\hat T(0)^M}\ \ge0 ,\qquad\text{so}\qquad \psi-\Delta=-\limsup_{M\to\infty}\frac{\log_3\nu(M)}{MK}.\tag{1.1}$$
($\Delta=0$ if $\sum u_kc_k=0$ forces $u=0$ on the support. This fails here, because the laws below use the differences $\pm7$.)

**The automaton.** A state is a pair $(c,r)\in\mathbb Z^2$, the start is $(0,0)$. Reading a digit $d\in[-8,8]$ is allowed if $3\mid c+d$, and then leads to $\bigl(\tfrac{c+d}3,\,3r+d\bigr)$. *Accepting* states are those with $c+3r=0$. A state is *relevant* if it lies on some run from $(0,0)$ to an accepting state. For a law $T$ of length $K$ the **carry operator** is the matrix indexed by relevant states
$$B_T[s,s']=\sum_{v:\,s\xrightarrow{v}s'}\hat T(v),$$
the sum over the $v\in[-8,8]^K$ whose digits, read in the order $v_1,\dots,v_K$, are all allowed and lead from $s$ to $s'$.

**Lemma 0.** $\nu(M)=\sum_{s\ \text{accepting}}B_T^M[(0,0),s]$. Hence $\nu(M)\le\lVert B_T\rVert^M$ and
$$\psi-\Delta\ \ge\ -\frac{\log_3\lVert B_T\rVert}{K},\tag{1.2}$$
where $\lVert\cdot\rVert$ is the maximum row sum norm.

*Proof.* Read $u_0,u_1,\dots,u_{N-1}$. If all steps are allowed and the run ends in $(c,r)$, then by induction $\sum_ku_k3^k=3^Nc$ and $\sum_ku_k3^{N-1-k}=r$, so $\sum_ku_kc_k=3^N(c+3r)$. If the step at position $k$ is the first one not allowed, then $\sum_{j\le k}u_j3^j=3^k(c+u_k)\not\equiv0\pmod{3^{k+1}}$ while all the other terms of $\sum u_jc_j$ are divisible by $3^{k+1}$, so $\sum u_jc_j\ne0$. Hence $\sum u_kc_k=0$ iff the run is allowed and ends in an accepting state. All states on such a run are relevant, and a digit string has at most one run from a given state. Cutting the string after every $K$ digits gives the formula. The row sum norm is submultiplicative, which gives $\nu(M)\le\lVert B_T\rVert^M$, and (1.2) follows from (1.1). $\square$

Two properties used later. $B_T$ depends linearly on the law. If $T$ is the product of a law $T_1$ on the first coordinates and an independent law $T_2$ on the remaining ones, then $B_T=B_{T_1}B_{T_2}$ (a run between relevant states has only relevant states on it).

### 1.4 The role of $q_0$

$q_0$ is close to the optimal value of a one-dimensional linear programme: the smallest mean of a real trigonometric polynomial of degree 8 that is $\ge f$ (no condition on its coefficients). Nothing in the proof uses this. $q_0$ is only a number that occurs in hypothesis (B) of section 4, in one property of the tile (section 6) and in the result. It is the natural scale because (B) at $p=2$ says that the mean of $|P|^2\ge f$ is at most $q_0e^{\varepsilon_1}$, so the method cannot do better than that linear programme.

### 1.5 The theorems

Constants. Let
$$N_0=\frac{200!}{146!\,27!^2},\qquad \eta_0=q_0^{200}-\frac1{N_0}>0,\qquad \delta=\frac{\eta_0^2}{509440},\tag{1.3}$$
($\ln\eta_0=-150.5268$; $\delta<10^{-136}$), and for $\eta>0$
$$c_1(\eta)=\frac{3}{5}\cdot\frac{\delta\,\eta}{h_0+\eta}\ <\ 10^{-136}.\tag{1.4}$$

**Theorem 1 (with the carry penalty).** Let $0.004<\varepsilon\le\tfrac12$ and $c_1=c_1(\varepsilon-0.004)$. Let $K$ be a multiple of 200 and $\kappa=\lfloor\sqrt K\rfloor$, with
$$c_1\,\kappa\ \ge\ 30\ln\kappa .\tag{1.5}$$
Then there is a block $T$ of length $K$ with
$$\psi-\Delta\ \ge\ \frac{h_0-\varepsilon-c_1}{\ln3}.$$
*In particular, for every multiple $K\ge10^{290}$ of 200 there is a block with* $\psi-\Delta\ge0.6735>0.6732>0.67224$.

**Theorem 2 (without the carry penalty).** Let $0.0028<\varepsilon\le\tfrac12$, $c_1=c_1(\varepsilon-0.0028)$, $K$ a multiple of 200 satisfying (1.5). Then there is a block of length $K$ with $\hat T(0)\le(q_0e^{\varepsilon+c_1})^K$, that is $\psi\ge(h_0-\varepsilon-c_1)/\ln3$.

(1.5) holds for all large $K$, because $\kappa/\ln\kappa$ increases for $\kappa\ge3$. The suprema of the bounds are $0.67395\ldots$ in Theorem 1 and $0.67505\ldots$ in Theorem 2. In campaign language: $c_{\rm true}\le0.0028$ is Theorem 2.

The two proofs are the same up to section 7. To treat them together, fix one of
$$\text{(weighted)}\quad \varepsilon_1=0.004,\ \phi_7=\phi_8=\Phi=\tfrac{12}5,\ \phi_0=\dots=\phi_6=0;\qquad \text{(unweighted)}\quad \varepsilon_1=0.0028,\ \phi_k=0\ \text{for all }k,\ \Phi=0,$$
and put $\eta=\varepsilon-\varepsilon_1>0$.

---

## 2. The idea

The product of a one-dimensional law pays its *collision probability* per coordinate as zero-mass. The difference of two uniform vectors from the same *type class* (all digit vectors with prescribed digit counts) has the same one-coordinate marginals in the limit, but its zero-mass is $1/N$ with $N$ the size of the class, that is the *entropy*. Moreover its transform is $|S|^2\ge0$, so there are no signs to control. No single class majorises $F$. The block is a fixed mixture over all choices of classes in $\approx\sqrt K$ sub-blocks, each component weighted by $\min(1,\text{class size}\times(\text{target zero-mass}))$, so that every component contributes at most the target to the zero-mass. For each $x$ one has to find one component that is large enough at $x$. Lemma 1 gives this: expanding $\prod_jP(x_j)$ over types, where $|P|^2\ge f$, and splitting the coefficient of each type by Hölder's identity with exponent $p$ shows that a single type carries the product up to a polynomial factor. The exponent $p\in[1,2]$ is the Lagrange multiplier between "$T$ large at $x$" and "zero-mass small". The gain is exponential in $-\ln F(x)$, so it vanishes near $x=0$, where a different explicit law (section 6) is used.

---

## 3. Type-class laws and the key inequality

### 3.1 Type-class laws

Let $\kappa\ge2$. A *type* is $\mathbf m=(m_0,\dots,m_8)$, $m_k\ge0$ integers, $\sum m_k=\kappa$. The number of types is
$$V_\kappa=\binom{\kappa+8}8=\prod_{j=1}^8\frac{\kappa+j}{j}\le(\kappa+1)^8 .$$
Let $C_{\mathbf m}\subset\{0,\dots,8\}^\kappa$ be the set of vectors with exactly $m_k$ entries equal to $k$, $N_{\mathbf m}=|C_{\mathbf m}|=\kappa!/\prod m_k!$, and
$$S_{\mathbf m}(x)=\frac1{N_{\mathbf m}}\sum_{\zeta\in C_{\mathbf m}}e^{i\zeta\cdot x},\qquad T_{\mathbf m}(x)=|S_{\mathbf m}(x)|^2 .$$
If $\zeta,\zeta'$ are independent and uniform on $C_{\mathbf m}$, then $\mathbb E\,e^{i(\zeta-\zeta')\cdot x}=S_{\mathbf m}\overline{S_{\mathbf m}}=T_{\mathbf m}$. So $T_{\mathbf m}$ is the transform of a law on $\{-8,\dots,8\}^\kappa$, $T_{\mathbf m}\ge0$, $T_{\mathbf m}(0)=1$, and the zero-mass is $\mathbb P(\zeta=\zeta')=1/N_{\mathbf m}$. The type "all digits 4" has $N_{\mathbf m}=1$ and $T_{\mathbf m}\equiv1$.

### 3.2 Key inequality

**Lemma 1.** Let $z\in\mathbb R^9$, $P(\theta)=\sum_{k=0}^8z_ke^{ik\theta}$, $1\le p\le2$, $\lambda=1-\tfrac1p\in[0,\tfrac12]$, $\phi_k\ge0$, and
$$Z=\Bigl(\sum_{k=0}^8|z_k|^pe^{(p-1)\phi_k}\Bigr)^{1/p},\qquad N'_{\mathbf m}=N_{\mathbf m}\,e^{-\sum_k\phi_km_k}.$$
For every $x\in\mathbb R^\kappa$
$$\prod_{j=1}^\kappa|P(x_j)|\ \le\ Z^\kappa\,V_\kappa\,\max_{\mathbf m}\,(N'_{\mathbf m})^{\lambda}\,|S_{\mathbf m}(x)| .$$

*Proof.* Expand the product and collect the digit vectors of each type:
$$\prod_jP(x_j)=\sum_{\zeta\in\{0..8\}^\kappa}\Bigl(\prod_jz_{\zeta_j}\Bigr)e^{i\zeta\cdot x}=\sum_{\mathbf m}z^{\mathbf m}N_{\mathbf m}S_{\mathbf m}(x),\qquad z^{\mathbf m}=\prod_kz_k^{m_k}\quad(0^0=1).$$
Since $\tfrac1p+\lambda=1$ and $\tfrac{p-1}p=\lambda$,
$$|z^{\mathbf m}|N_{\mathbf m}=\Bigl[N_{\mathbf m}\prod_k\bigl(|z_k|^pe^{(p-1)\phi_k}\bigr)^{m_k}\Bigr]^{1/p}\cdot\Bigl[N_{\mathbf m}e^{-\sum\phi_km_k}\Bigr]^{\lambda}.$$
The first bracket is one term of the multinomial expansion of $(Z^p)^\kappa$, all of whose terms are $\ge0$. So it is $\le Z^{p\kappa}$ and $|z^{\mathbf m}|N_{\mathbf m}\le Z^\kappa(N'_{\mathbf m})^\lambda$. Sum over the $V_\kappa$ types. $\square$

### 3.3 Weights

For a type put $\phi(\mathbf m)=\Phi\min(m_0+m_1,\,m_7+m_8)$ and $N^{\rm eff}_{\mathbf m}=N_{\mathbf m}e^{-\phi(\mathbf m)}$. Since $\phi(\mathbf m)\le\Phi(m_7+m_8)=\sum_k\phi_km_k$,
$$N'_{\mathbf m}\ \le\ N^{\rm eff}_{\mathbf m}\ \le\ N_{\mathbf m},\tag{3.1}$$
so Lemma 1 holds with $N^{\rm eff}$ in place of $N'$. The type "all digits 4" has $N^{\rm eff}=1$. As $\min(m_0+m_1,m_7+m_8)\le\kappa/2$,
$$e^{-\Phi\kappa/2}\le N^{\rm eff}_{\mathbf m}\le9^\kappa .\tag{3.2}$$
(In the unweighted case $N'=N^{\rm eff}=N$.)

---

## 4. The polynomial hypothesis

### 4.1 Hypothesis and its use

**Hypothesis.** For every $p\in[1,2]$ there is a real $z=(z_0,\dots,z_8)$ with $P(\theta)=\sum z_ke^{ik\theta}$ such that

- (A) $|P(\theta)|^2\ge f(\theta)$ for all $\theta$;
- (B) $\displaystyle\sum_{k}|z_k|^pe^{(p-1)\phi_k}\le(q_0e^{\varepsilon_1})^{p-1}$.

(B) says $Z\le e^{-\lambda(h_0-\varepsilon_1)}$. Finitely many $z$ suffice:

**Lemma 2.** If $z$ satisfies (B) at $p=p^-$ and at $p=p^+$, then at every $p\in[p^-,p^+]$.

*Proof.* $Z(p)$ is the $L^p$ norm of the function $k\mapsto|z_k|e^{\phi_k}$ for the measure with masses $e^{-\phi_k}$, because $(|z_k|e^{\phi_k})^pe^{-\phi_k}=|z_k|^pe^{(p-1)\phi_k}$. By Hölder's inequality $\ln Z(p)$ is a convex function of $1/p$. (B) says $\ln Z(p)\le(1-\tfrac1p)\ln(q_0e^{\varepsilon_1})$, whose right side is affine in $1/p$. $\square$

(A) for one $z$ is a statement about two polynomials in $c=\cos\theta$: with $r_d=\sum_kz_kz_{k+d}$ and the Chebyshev polynomials $\mathcal T_d$, $|P|^2=Q(c)=r_0+2\sum_{d=1}^8r_d\mathcal T_d(c)$, and (A) holds iff $Q(c)-(\tfrac25+\tfrac35c)\ge0$ and $Q(c)+(\tfrac25+\tfrac35c)\ge0$ on $[-1,1]$.

### 4.2 The five polynomials for Theorem 1

$\varepsilon_1=0.004$, $\phi_7=\phi_8=\tfrac{12}5$. Each vector is the listed decimal vector times the listed scale, all exact rationals.

| | $[p^-,p^+]$ | scale | $(z_0,\dots,z_8)$ |
|---|---|---|---|
| W1 | [1, 1.1] | 1 | (0, 0, 0, 0.135, 0.73, 0.135, 0, 0, 0) |
| W2 | [1.06, 1.356] | 1.00005 | (0.008561, 0.139344, 0.709244, 0.137635, 0.008288, −0.000078, −0.002472, −0.000503, 0) |
| W3 | [1.354, 1.629] | 1.00005 | (0.009180, −0.035787, 0.018376, 0.153606, 0.669415, 0.160970, 0.025331, −0.002114, 0.001596) |
| W4 | [1.62, 1.9155] | 1.00005 | (0.150202, 0.638169, 0.202236, 0.051114, −0.068805, 0.037285, −0.010739, −0.000300, 0.001287) |
| W5 | [1.915, 2] | 1.00005 | (0.578258, 0.344159, 0.127604, −0.072961, 0.027865, −0.001104, −0.007933, 0.006307, −0.002166) |

### 4.3 The five polynomials for Theorem 2

$\varepsilon_1=0.0028$, no weights.

| | $[p^-,p^+]$ | scale | $(z_0,\dots,z_8)$ |
|---|---|---|---|
| U1 | [1, 1.1] | 1 | (0.135, 0.73, 0.135, 0, 0, 0, 0, 0, 0) |
| U2 | [1.05, 1.33] | 1.0001 | (0.0065, 0.13845, 0.71058, 0.13942, 0.00661, 0, −0.00007, −0.00148, 0) |
| U3 | [1.31, 1.623] | 1.0001 | (0.00451, −0.01762, 0.02137, 0.15593, 0.67206, 0.15593, 0.02137, −0.01762, 0.00451) |
| U4 | [1.622, 1.8955] | 1.0001 | (0.00155, −0.00081, −0.01026, 0.0371, −0.06921, 0.05203, 0.20598, 0.63764, 0.14647) |
| U5 | [1.8945, 2] | 1.0001 | (0.05522, −0.09553, 0.08073, 0.2848, 0.60718, 0.07954, 0.00455, 0.00758, −0.02407) |

**Verification.** (A): exact, with Sturm sequences over $\mathbb Q$ [V1A, V2A]. For W1 and U1, $|P|^2=(0.73+0.27c)^2$, the first polynomial has an exact simple zero at $c=1$: it is $(1-c)(0.1329-0.0729c)$. (B) at the two ends: interval arithmetic [V1B, V2B], and at $p=1$ exactly $\sum|z_k|=1$. The smallest margin in (B), right side minus left side in logarithms, is $4.3\cdot10^{-5}$ (W4 at $p=1.9155$). The intervals overlap and cover $[1,2]$ [V1C, V2C].

### 4.4 One sub-block

Fix $x\in\mathbb R^\kappa$ with $F_\kappa(x)>0$. For each type put
$$a_{\mathbf m}=\ln N^{\rm eff}_{\mathbf m}-\kappa(h_0-\varepsilon),\qquad b_{\mathbf m}=\ln T_{\mathbf m}(x)-\ln F_\kappa(x)\in[-\infty,\infty),$$
and for $\tau\in[0,1]$ put $s(\tau)=\max_{\mathbf m}(b_{\mathbf m}+\tau a_{\mathbf m})$. Note that $a_{\mathbf m}$ does not depend on $x$.

**Lemma 3.** For all $\tau\in[0,1]$
$$s(\tau)\ \ge\ \tau\kappa\eta-2\ln V_\kappa,\tag{4.1}$$
$$s(\tau)\ \ge\ -\ln F_\kappa(x)-\tau\kappa h_0 .\tag{4.2}$$

*Proof.* Let $\lambda=\tau/2$, $p=1/(1-\lambda)\in[1,2]$, and take $z$ from the hypothesis for this $p$. By (A), Lemma 1 (squared), (B) and (3.1),
$$F_\kappa(x)\le\prod_j|P(x_j)|^2\le e^{-2\lambda\kappa(h_0-\varepsilon_1)}\,V_\kappa^2\,\max_{\mathbf m}(N^{\rm eff}_{\mathbf m})^{2\lambda}\,T_{\mathbf m}(x).$$
Take logarithms, use $\ln N^{\rm eff}_{\mathbf m}-\kappa(h_0-\varepsilon_1)=a_{\mathbf m}-\kappa\eta$ and $2\lambda=\tau$: $0\le2\ln V_\kappa-\tau\kappa\eta+s(\tau)$. For (4.2) keep only the type "all digits 4", for which $a=-\kappa(h_0-\varepsilon)\ge-\kappa h_0$ and $b=-\ln F_\kappa(x)$. $\square$

(The polynomial depends on $\tau$. This is harmless: (4.1) is a statement about the types alone, for each $\tau$ and $x$ separately.)

---

## 5. The far part: selection over sub-blocks

### 5.1 Definition

Let $K\ge10^6$, $\kappa=\lfloor\sqrt K\rfloor\ge1000$, $R=\lfloor K/\kappa\rfloor$. Then $\kappa\le R\le\kappa+2$ (because $\kappa^2\le K\le\kappa^2+2\kappa$), and $K-R\kappa<\kappa\le R$. So $\{1,\dots,K\}$ can be cut into $R$ consecutive sub-blocks of lengths $\kappa_1,\dots,\kappa_R\in\{\kappa,\kappa+1\}$. Write $x=(x^1,\dots,x^R)$. For a tuple $M=(\mathbf m^1,\dots,\mathbf m^R)$, $\mathbf m^i$ a type of length $\kappa_i$, let
$$T_M(x)=\prod_iT_{\mathbf m^i}(x^i),\qquad a_M=\sum_ia_{\mathbf m^i},\qquad w_M=\min(1,e^{a_M}),\qquad W=\sum_Mw_M,$$
$$T_{\rm far}=\frac1W\sum_Mw_M\,T_M .$$
This is the transform of a mixture of laws, $T_{\rm far}\ge0$. The mixture is fixed once and for all and does not depend on $x$. By definition of $a_{\mathbf m}$, with $N^{\rm eff}_M=\prod_iN^{\rm eff}_{\mathbf m^i}$,
$$e^{a_M}=N^{\rm eff}_M\,(q_0e^\varepsilon)^K .\tag{5.1}$$
Let $V=\prod_iV_{\kappa_i}$ be the number of tuples.

**Lemma 4.** $1\le W\le V$, and $\ln V\le8R\ln(\kappa+2)$.

*Proof.* $w_M\le1$ gives $W\le V$, and $V_{\kappa_i}\le(\kappa+2)^8$. For $W\ge1$ it is enough to find one tuple with $a_M\ge0$, so one type per sub-block with $a_{\mathbf m}\ge0$. The $5^{\kappa_i}$ vectors with digits in $\{2,\dots,6\}$ fall into $\binom{\kappa_i+4}4\le(\kappa_i+1)^4$ types, all with $\phi(\mathbf m)=0$. The largest class has $\ln N^{\rm eff}\ge\kappa_i\ln5-4\ln(\kappa_i+1)\ge\kappa_ih_0$, since $\ln5-h_0>\tfrac12$ and $\tfrac12\kappa_i\ge4\ln(\kappa_i+1)$ for $\kappa_i\ge1000$ [V9a]. $\square$

### 5.2 The claim

**Proposition 5.** Let $d>0$, $c_1=d\eta/(h_0+\eta)$. If $F_K(x)>0$ and $-\ln F_K(x)\ge dK$, then
$$T_{\rm far}(x)\ \ge\ F_K(x)\,\exp\bigl(c_1K-3\ln V-(\ln9+\Phi/2)(\kappa+1)\bigr).$$

*Proof.* Let $s_i(\tau)=\max_{\mathbf m}(b^i_{\mathbf m}+\tau a_{\mathbf m})$ be the function of section 4.4 for sub-block $i$, and $s=\sum_is_i$.

*Lower bound for $s$.* Summing (4.1) and (4.2) over $i$, for every $\tau\in[0,1]$,
$$s(\tau)\ge\tau K\eta-2\ln V,\qquad s(\tau)\ge dK-\tau Kh_0 .$$
If $\tau\ge d/(h_0+\eta)$ the first is $\ge c_1K-2\ln V$. If $\tau\le d/(h_0+\eta)$ the second is $\ge dK\bigl(1-\tfrac{h_0}{h_0+\eta}\bigr)=c_1K$. So
$$s(\tau)\ge c_1K-2\ln V\qquad\text{for all }\tau\in[0,1].\tag{5.2}$$

*Selection.* Types with $b^i_{\mathbf m}=-\infty$ play no part (at least one is finite, "all digits 4"). Each $s_i$ is the maximum of finitely many affine functions of $\tau$ with slopes $a_{\mathbf m}$, so it is convex and piecewise linear, and so is $s$. Call a tuple $M$ *active at $\tau$* if each $\mathbf m^i$ attains the maximum $s_i(\tau)$. For an active tuple
$$\sum_ib^i_{\mathbf m^i}+\tau a_M=s(\tau).\tag{5.3}$$
At a given $\tau$ the one-sided derivatives of $s$ are $s'(\tau^+)=\max a_M$ and $s'(\tau^-)=\min a_M$, over the tuples active at $\tau$. In each of the following three cases, which exhaust all possibilities, we find a tuple with $\ln\bigl(w_MT_M(x)/F_K(x)\bigr)=\ln w_M+\sum_ib^i_{\mathbf m^i}$ large.

1. *$s'(0^+)\ge0$.* Take a tuple active at $\tau=0$ with $a_M=s'(0^+)\ge0$. Then $w_M=1$ and by (5.3) $\sum b=s(0)$.
2. *$s'(1^-)\le0$.* Take a tuple active at $\tau=1$ with $a_M=s'(1^-)\le0$. Then $w_M=e^{a_M}$ and $\sum b+a_M=s(1)$.
3. *$s'(0^+)<0<s'(1^-)$.* The convex function $s$ has a minimum at some $\tau^*\in(0,1)$, with $s'(\tau^{*-})\le0\le s'(\tau^{*+})$. Choose in every sub-block the active type of smallest slope: this tuple has $a_M=s'(\tau^{*-})\le0$. Replace these types, one sub-block after the other, by the active types of largest slope. At the end $a_M=s'(\tau^{*+})\ge0$, all the tuples on the way are active at $\tau^*$, and each replacement increases $a_M$ by at most $\max_{\mathbf m}a_{\mathbf m}-\min_{\mathbf m}a_{\mathbf m}\le(\ln9+\Phi/2)(\kappa+1)$ by (3.2). So the first tuple on the way with $a_M\ge0$ has $0\le a_M\le(\ln9+\Phi/2)(\kappa+1)$. For it $w_M=1$, and $\sum b=s(\tau^*)-\tau^*a_M\ge s(\tau^*)-(\ln9+\Phi/2)(\kappa+1)$.

In all cases, by (5.2), some $M$ has $w_MT_M(x)\ge F_K(x)\exp\bigl(c_1K-2\ln V-(\ln9+\Phi/2)(\kappa+1)\bigr)$. All terms of $T_{\rm far}$ are $\ge0$ and $W\le V$. $\square$

The tuple depends on $x$, the mixture does not. Only $V=e^{O(\sqrt K\ln K)}$ tuples exist, so dividing by $W$ costs nothing on the exponential scale. Cutting into sub-blocks is essential: it allows the combination of two types with $a<0<a'$ in case 3.

---

## 6. The neighbourhood of the origin

Write $s_j=1-\cos x_j\in[0,2]$ and $S=\sum_js_j$. So $f(x_j)=|1-\tfrac35s_j|$.

### 6.1 The tile

Take $\kappa=200$ and the type class with digits $-1,0,1$ in the numbers $27,146,27$ (adding 1 to all digits brings it into $\{0,\dots,8\}$ and does not change differences). Its size is $N_0=200!/(146!\,27!^2)$ and
$$N_0>q_0^{-200}\qquad(\ln N_0/200=0.745495\ldots>h_0)\quad\text{[V3a, exact integers].}\tag{6.1}$$
Let $T_1$ be the transform of the difference $\xi=\zeta-\zeta'$ in this class, with independent random signs put on the 200 coordinates of $\xi$. Equivalently, $T_1(x)$ is the average of $|S(\pm x_1,\dots,\pm x_{200})|^2$ over all signs, with $S$ the transform of the uniform law on the class. Hence:

- $T_1\ge0$, $T_1(0)=1$, the zero-mass is $1/N_0$, and $T_1$ is symmetric under permutations of the coordinates;
- $T_1(x)=\mathbb E\prod_j\cos(\xi_jx_j)$ with $|\xi_j|\le2$. Since $\cos x=1-s$ and $\cos2x=2(1-s)^2-1$, $T_1$ is a polynomial in $(s_1,\dots,s_{200})$;
- if only one coordinate, say $x_1=y$, is nonzero, then $S=\mathbb E\,e^{iy\zeta_1}=1-u+u\cos y$ with $u=\tfrac{54}{200}=0.27$, which is real and even in $y$. So $T_1=(1-us)^2$, $s=1-\cos y$.

Let $\eta_0=q_0^{200}-1/N_0\in(0,1)$ and
$$\tilde T=(1-\eta_0)T_1+\eta_0$$
(mixture with the point mass at 0). Then $\tilde T\ge\eta_0>0$, $\tilde T(0)=1$, and the zero-mass is $(1-\eta_0)/N_0+\eta_0\le1/N_0+\eta_0=q_0^{200}$. On one coordinate $\tilde T=\rho(s):=(1-\eta_0)(1-us)^2+\eta_0\ge(1-us)^2$.

### 6.2 The marginal inequality

$$\rho(s)\ \ge\ (1-us)^2\ \ge\ |1-\tfrac35s|\,e^{s/40}\qquad(0\le s\le2).\tag{6.2}$$

*Proof.* For $0\le s<\tfrac53$ let $g(s)=2\ln(1-us)-\ln(1-\tfrac35s)$. Then $g(0)=0$, $g'(0)=\tfrac35-2u=0.06$, and
$$g''(s)=\frac{0.36}{(1-\frac35s)^2}-\frac{2u^2}{(1-us)^2}>0,$$
because $0.36>2u^2=0.1458$ and $0<1-\tfrac35s\le1-us$. So $g(s)\ge0.06s\ge s/40$. For $\tfrac53\le s\le2$, $(1-us)^2$ is decreasing and $(\tfrac35s-1)e^{s/40}$ is increasing, and at $s=2$: $(1-2u)^2=0.2116>0.2\,e^{1/20}=0.21025\ldots$ [V4b]. $\square$

### 6.3 The smoothness constant

Let $h(s_1,\dots,s_{200})=\ln\tilde T-\sum_i\ln\rho(s_i)$ on the cube $[0,2]^{200}$; it is smooth since $\tilde T,\rho\ge\eta_0$ are polynomials.

**Lemma 6.** $|h|\le C_h\sum_{i<j}s_is_j$ with $C_h=32/\eta_0^2$.

*Proof.* As a function of $s_i$, $\cos(\xi_ix_i)$ is $1$, $1-s_i$ or $2(1-s_i)^2-1$, so it is bounded by 1 and its derivative by 4. Hence $|\partial_i\tilde T|\le4$ and $|\partial_i\partial_j\tilde T|\le16$ for $i\ne j$. In $\partial_i\partial_jh$, $i\ne j$, the sum $\sum\ln\rho$ drops out, so
$$|\partial_i\partial_jh|=\left|\frac{\partial_i\partial_j\tilde T}{\tilde T}-\frac{\partial_i\tilde T\,\partial_j\tilde T}{\tilde T^2}\right|\le\frac{16}{\eta_0}+\frac{16}{\eta_0^2}\le C_h .$$
Moreover $h=0$ whenever at most one $s_i$ is nonzero (then $\tilde T=\rho(s_i)$, and $\rho(0)=1$). In particular $\partial_jh=0$ at all points where only $s_j$ is nonzero. Therefore $|\partial_jh(s_1,\dots,s_{j-1},t,0,\dots,0)|\le C_h\sum_{i<j}s_i$, and
$$|h(s_1,\dots,s_{j},0,\dots)-h(s_1,\dots,s_{j-1},0,\dots)|\le\int_0^{s_j}|\partial_jh|\,dt\le C_h\sum_{i<j}s_is_j .$$
Sum over $j$. $\square$

### 6.4 Random partitions and Jensen

Let $200\mid K$, $K\ge2$. Define
$$T_{\rm near}(x)=\text{average over all partitions }\mathcal P\text{ of }\{1..K\}\text{ into 200-sets of}\ \prod_{B\in\mathcal P}\tilde T(x_B).$$
This is the transform of a law with values in $\{-2,\dots,2\}^K$, $T_{\rm near}\ge0$, $T_{\rm near}(0)=1$, with zero-mass $\le(q_0^{200})^{K/200}=q_0^K$.

**Proposition 7.** Let $\delta=\eta_0^2/509440$, as in (1.3). If $S\le\delta K$, then $T_{\rm near}(x)\ge F_K(x)\,e^{S/80}$.

*Proof.* We may assume $F_K(x)>0$. By concavity of the logarithm ($\tilde T>0$), and because a given block of a uniform random partition is a uniform random 200-set $B$,
$$\ln T_{\rm near}(x)\ge\mathbb E_{\mathcal P}\sum_{B\in\mathcal P}\ln\tilde T(x_B)=\frac K{200}\,\mathbb E_B\ln\tilde T(x_B)=\sum_{j=1}^K\ln\rho(s_j)+\frac K{200}\,\mathbb E_Bh(x_B).$$
By (6.2) the sum is $\ge\ln F_K(x)+S/40$. A given pair lies in $B$ with probability $\frac{200\cdot199}{K(K-1)}$, so by Lemma 6
$$\frac K{200}\,|\mathbb E_Bh(x_B)|\le\frac{199\,C_h}{K-1}\sum_{i<j}s_is_j\le\frac{199\,C_h\,S^2}{2(K-1)}\le199\,C_h\,\delta\,S=\frac S{80},$$
using $S\le\delta K$ and $\frac K{2(K-1)}\le1$, and $199\cdot32\cdot80=509440$. $\square$

---

## 7. Gluing

Let $\alpha=\tfrac1{50000}$ and
$$T=(1-\alpha)\,T_{\rm near}+\alpha\,T_{\rm far}.$$
This is the transform of a law on $\{-8,\dots,8\}^K$, $T\ge0$, $T(0)=1$. Let $K$ be a multiple of 200 satisfying (1.5), that is $c_1\kappa\ge30\ln\kappa$ with $c_1=\tfrac35\delta\eta/(h_0+\eta)$. Since $c_1<10^{-136}$, this forces $\kappa>10^{136}$.

### 7.1 Two auxiliary facts

*(i) $-\ln F_K(x)\ge\tfrac35S$.* For $s\le\tfrac53$: $1-\tfrac35s\le e^{-3s/5}$. For $\tfrac53\le s\le2$: $\tfrac35s-1\le\tfrac15<e^{-6/5}\le e^{-3s/5}$ [V5a].

*(ii) $T_{\rm far}(x)\ge1-160\,S$.* Choose $x_j\in[-\pi,\pi]$. $T_M$ is the real transform of $\xi=\zeta-\zeta'$ with $\zeta,\zeta'$ independent copies, with independent sub-blocks. So
$$1-T_M(x)=\mathbb E(1-\cos\xi\cdot x)\le\tfrac12\mathbb E(\xi\cdot x)^2=\operatorname{Var}(\zeta\cdot x)=\sum_i\operatorname{Var}(\zeta^i\cdot x^i).$$
For a uniformly random arrangement of a fixed multiset of $n=\kappa_i$ digits with variance $\sigma^2$ (which is $\le16$, since the digits lie in $[0,8]$), the covariance of two different entries is $-\sigma^2/(n-1)$, hence $\operatorname{Var}(\zeta^i\cdot x^i)=\sigma^2\tfrac n{n-1}\sum_j(x_j-\bar x)^2\le32\sum_jx_j^2$. Finally $1-\cos x=2\sin^2\tfrac x2\ge\tfrac2{\pi^2}x^2$ on $[-\pi,\pi]$, so $1-T_M(x)\le32\cdot\tfrac{\pi^2}2S=16\pi^2S\le160\,S$. Average over $M$.

### 7.2 $T\ge F_K$

**Case 1: $S\le\tfrac12$.** Here $\delta K\ge\tfrac12$ (section 7.3), so Proposition 7 applies. All $s_j\le\tfrac12$, so $F_K=\prod(1-\tfrac35s_j)\ge1-\tfrac35S\ge0.7$. With $e^y\ge1+y$, fact (ii) and $F_K\le1$,
$$T-F_K\ge(1-\alpha)F_K(1+\tfrac S{80})+\alpha(1-160S)-F_K=(1-\alpha)\tfrac S{80}F_K+\alpha(1-F_K)-160\alpha S\ge S\Bigl[(1-\alpha)\tfrac{0.7}{80}-160\alpha\Bigr]\ge0\quad\text{[V5b].}$$

**Case 2: $\tfrac12\le S\le\delta K$.** $T\ge(1-\alpha)T_{\rm near}\ge(1-\alpha)e^{1/160}F_K\ge F_K$ [V5c].

**Case 3: $S>\delta K$.** If $F_K(x)=0$ there is nothing to prove, since $T\ge0$. Otherwise $-\ln F_K\ge\tfrac35\delta K=dK$ with $d=\tfrac35\delta$ by fact (i). Proposition 5 with this $d$ (its $c_1$ is the $c_1$ of (1.4)) gives
$$T\ge\alpha T_{\rm far}\ge F_K\exp\bigl(c_1K-3\ln V-(\ln9+\Phi/2)(\kappa+1)-\ln50000\bigr),$$
and the exponent is $\ge0$ by section 7.3.

So $T$ is a block.

### 7.3 The size of $K$

Assume $c_1\kappa\ge30\ln\kappa$ (so $\kappa\ge1000$). Then $c_1K\ge c_1\kappa^2\ge30\,\kappa\ln\kappa$. On the other side, by Lemma 4 and $R\le\kappa+2$,
$$3\ln V+(\ln9+\tfrac\Phi2)(\kappa+1)+\ln50000\le24(\kappa+2)\ln(\kappa+2)+3.4(\kappa+1)+10.9\le30\,\kappa\ln\kappa\quad\text{[V9b, V9c],}$$
because for $\kappa\ge1000$: $\kappa+2\le1.002\kappa$, $\ln(\kappa+2)\le\ln\kappa+\tfrac2\kappa\le1.001\ln\kappa$, and $3.4(\kappa+1)+10.9\le6.9\kappa\le\kappa\ln\kappa$. Hence the exponent in Case 3 is $\ge0$. Also $\delta K\ge\tfrac12$: indeed $c_1<\delta$, so $\delta K>c_1\kappa^2\ge30$.

### 7.4 Order in which the constants are chosen

1. The tile $(27,146,27)$, then $\eta_0,C_h,\delta,\alpha$. These are absolute: they depend neither on $\varepsilon$ nor on $K$.
2. $\varepsilon>\varepsilon_1$, which gives $\eta=\varepsilon-\varepsilon_1$ and $c_1=\tfrac35\delta\eta/(h_0+\eta)$.
3. $K$ (a multiple of 200) with (1.5), which gives $\kappa,R$ and the sub-blocks.

There is no circularity. For $\varepsilon=0.0045$ in the weighted case, $\ln c_1=-322.0119$, and (1.5) holds for $\kappa=10^{145}$ [V9f], hence for all $\kappa\ge10^{145}$, hence for all multiples $K\ge10^{290}$ of 200. The size of $K$ comes only from the tiny $\delta$; nothing was optimised.

### 7.5 End of the proof of Theorem 2

Unweighted case, $N^{\rm eff}=N$. By (5.1) the zero-mass of $T_{\rm far}$ is
$$\frac1W\sum_M\frac{w_M}{N_M}\le\sum_M\frac{e^{a_M}}{N_M}=V\,(q_0e^\varepsilon)^K .$$
So $\hat T(0)\le(1-\alpha)q_0^K+\alpha V(q_0e^\varepsilon)^K\le V(q_0e^\varepsilon)^K$, and $\tfrac1K\ln V\le\tfrac{8R\ln(\kappa+2)}K\le\tfrac{8\ln(\kappa+2)}\kappa\le\tfrac{18\ln\kappa}{\kappa}\le\tfrac{18}{30}c_1<c_1$ (using $R\le K/\kappa$). $\square$

---

## 8. The carry penalty

From here on the weighted case: $\Phi=\tfrac{12}5$, $\varepsilon_1=0.004$.

### 8.1 The automaton

**Lemma 8.** The relevant states are $O=(0,0)$, $\pm A=\pm(1,3)$, $\pm C=\pm(-2,2)$, $\pm D=\pm(-3,-1)$. The transitions between relevant states are, up to a simultaneous change of all signs,
$$O\xrightarrow{0}O,\quad O\xrightarrow{3}A,\quad A\xrightarrow{-7}C,\quad C\xrightarrow{-4}C,\quad C\xrightarrow{-7}D,\quad D\xrightarrow{3}O,\quad D\xrightarrow{0}-A,\quad D\xrightarrow{6}A,$$
15 in all. The only relevant accepting state is $O$.

*Proof.* On every run from $(0,0)$, $|c|<4$: $|c'|\le(|c|+8)/3<4$. On a run that ends in an accepting state, $|r|=|c|/3<4$ at the end, and backwards $|r|=|r'-d|/3\le(|r'|+8)/3<4$. So all relevant states lie in $[-3,3]^2$. The rest is a finite search [V6a, V6b]. $\square$

### 8.2 One type class

**Lemma 9.** Let $\beta_k=m_k/\kappa$ and $\varrho(v)=\sum_k\sqrt{\beta_k\beta_{k+v}}$ (sum over $k$ with $0\le k,k+v\le8$; $\varrho(-v)=\varrho(v)$, $\varrho(0)=1$). Then for all $v\in[-8,8]^\kappa$
$$\hat T_{\mathbf m}(v)\le\frac{V_\kappa}{N_{\mathbf m}}\prod_{j=1}^\kappa\varrho(v_j),\qquad\text{hence entrywise}\quad B_{T_{\mathbf m}}\le\frac{V_\kappa}{N_{\mathbf m}}A_\beta^\kappa,\quad A_\beta[s,s']=\sum_{d:\,s\xrightarrow{d}s'}\varrho(d).$$

*Proof.* $\hat T_{\mathbf m}(v)=N_{\mathbf m}^{-2}\,\#\{\zeta\in C_{\mathbf m}:\zeta-v\in C_{\mathbf m}\}$. Let $\beta(\zeta)=\prod_j\beta_{\zeta_j}$ be the product measure on $\{0..8\}^\kappa$. It has the constant value $\beta_*=\prod\beta_k^{m_k}>0$ on $C_{\mathbf m}$. So
$$\beta_*\,\#\{\zeta\in C_{\mathbf m}:\zeta-v\in C_{\mathbf m}\}=\sum_{\zeta,\,\zeta-v\in C_{\mathbf m}}\sqrt{\beta(\zeta)\beta(\zeta-v)}\le\sum_{\zeta,\,\zeta-v\in\{0..8\}^\kappa}\sqrt{\beta(\zeta)\beta(\zeta-v)}=\prod_j\varrho(v_j).$$
Next, $\beta_*N_{\mathbf m}=\beta(C_{\mathbf m})\ge1/V_\kappa$, because $C_{\mathbf m}$ has the largest $\beta$-probability among the $V_\kappa$ classes. Indeed let $\mathbf m'$ be another type; if $m'_k>0=m_k$ for some $k$, then $\beta(C_{\mathbf m'})=0$. Otherwise, with $\tfrac{r!}{t!}\ge t^{\,r-t}$ (all integers $r,t\ge0$, $0^0=1$),
$$\frac{\beta(C_{\mathbf m})}{\beta(C_{\mathbf m'})}=\prod_k\frac{m'_k!}{m_k!}\Bigl(\frac{m_k}\kappa\Bigr)^{m_k-m'_k}\ge\prod_km_k^{m'_k-m_k}\Bigl(\frac{m_k}\kappa\Bigr)^{m_k-m'_k}=\kappa^{\sum_k(m'_k-m_k)}=1,$$
the products over the $k$ with $m_k>0$. This proves the first bound. The second follows by summing over the $v$ that lead from $s$ to $s'$: every such $v$ has exactly one run, all of whose states are relevant, so $\sum_v\prod_j\varrho(v_j)=A_\beta^\kappa[s,s']$. $\square$

### 8.3 Bounds for $\varrho$

Let $y=\min(\beta_0+\beta_1,\beta_7+\beta_8)\in[0,\tfrac12]$ and, for $0\le y\le\tfrac12$,
$$r_7(y)=\sqrt{y(1-y)},\qquad r_4(y)=\min\Bigl(\tfrac1{\sqrt2},\ \tfrac12+r_7(y)\Bigr).$$
Both are nondecreasing on $[0,\tfrac12]$. Then
$$\varrho(3)\le\tfrac1{\sqrt2},\qquad\varrho(6)\le\tfrac12,\qquad\varrho(7)\le r_7(y),\qquad\varrho(4)\le r_4(y).\tag{8.1}$$

*Proof.* $\varrho(v)=\sum_{k}\xi_k\xi_{k+v}$ with the unit vector $\xi_k=\sqrt{\beta_k}$, so $\varrho(v)$ is at most half the largest eigenvalue of the graph on $\{0..8\}$ with edges $k\sim k+v$. For $v=3$ the graph is the three paths 0-3-6, 1-4-7, 2-5-8, for $v=4$ it is the path 0-4-8 and the edges 1-5, 2-6, 3-7, for $v=6$ a matching [V7a]. The path with three vertices has largest eigenvalue $\sqrt2$, an edge has 1. This gives $\tfrac1{\sqrt2},\tfrac1{\sqrt2},\tfrac12$.
$\varrho(7)=\sqrt{\beta_0\beta_7}+\sqrt{\beta_1\beta_8}\le\sqrt{(\beta_0+\beta_1)(\beta_7+\beta_8)}\le\sqrt{y(1-y)}$ by Cauchy–Schwarz: one factor is $y$, the other is $\le1-y$.
For $\varrho(4)\le\tfrac12+r_7$: if $\beta_7+\beta_8=y$, split off $\sqrt{\beta_4\beta_8}+\sqrt{\beta_3\beta_7}\le\sqrt{(\beta_3+\beta_4)(\beta_7+\beta_8)}\le\sqrt{(1-y)y}$. The remaining edges 0-4, 1-5, 2-6 form a matching, which contributes $\le\tfrac12$. If $\beta_0+\beta_1=y$, split off 0-4 and 1-5 in the same way; 2-6, 3-7, 4-8 is a matching [V7b]. $\square$

### 8.4 The weight vector

For $0<y\le\tfrac12$ let $\Lambda=e^{\Phi y}$ and define positive numbers on the relevant states, the same at $s$ and $-s$:
$$w_O=1,\qquad w_A=\frac{\Lambda-1}{\sqrt2},\qquad w_C=\frac{\Lambda w_A}{r_7},\qquad w_D=\frac{(\Lambda-r_4)w_C}{r_7}.$$
($\Lambda\ge1>r_4$, so they are positive.)

**Lemma 10.** If $0<y\le\tfrac12$ and $\min(\beta_0+\beta_1,\beta_7+\beta_8)\le y$, then $A_\beta w\le\Lambda w$ entrywise.

*Proof.* (8.1) holds with $\min(\beta_0+\beta_1,\beta_7+\beta_8)$, and $r_4,r_7$ are nondecreasing, so it also holds with the given $y$. By Lemma 8 the four inequalities are

- row $O$: $w_O+2\varrho(3)w_A\le1+\sqrt2\,w_A=\Lambda=\Lambda w_O$;
- row $A$: $\varrho(7)w_C\le r_7w_C=\Lambda w_A$;
- row $C$: $\varrho(4)w_C+\varrho(7)w_D\le r_4w_C+r_7w_D=\Lambda w_C$;
- row $D$: $\varrho(3)w_O+\varrho(0)w_A+\varrho(6)w_A\le\tfrac1{\sqrt2}+\tfrac32w_A$, which has to be $\le\Lambda w_D=\dfrac{\Lambda^2(\Lambda-r_4)(\Lambda-1)}{\sqrt2\,r_7^2}$.

Multiplying the last inequality by $\sqrt2\,r_7^2$, it reads $r_7^2\bigl(1+\tfrac32(\Lambda-1)\bigr)\le\Lambda^2(\Lambda-r_4)(\Lambda-1)$, that is
$$(\Lambda-1)\Bigl(\Lambda^2(\Lambda-r_4)-\tfrac32r_7^2\Bigr)\ \ge\ r_7^2\qquad(0<y\le\tfrac12).\tag{8.2}$$
*Proof of (8.2).* For $0<y\le\tfrac1{200}$: $\Lambda-1\ge\Phi y$, $\Lambda\ge1$, $r_4\le\tfrac12+\sqrt y$, $r_7^2\le y$, so the left side is $\ge\Phi y(\tfrac12-\sqrt y-\tfrac32y)\ge y\ge r_7^2$, since $\Phi(\tfrac12-\sqrt{y}-\tfrac32y)$ is decreasing in $y$ and equal to $1.012\ldots$ at $y=\tfrac1{200}$ [V8a]. For $\tfrac1{200}\le y\le\tfrac12$: on a cell $[y_1,y_2]$ we have $\Lambda\ge e^{\Phi y_1}$, $r_7\le r_7(y_2)$, $r_4\le r_4(y_2)$, and as long as the bracket is positive the left side is increasing in $\Lambda$ and decreasing in $r_4,r_7$. So (8.2) holds on the cell if it holds with these three values inserted. A subdivision into 68 cells, with interval arithmetic, verifies this [V8b]. $\square$

**Lemma 11.** For $\tfrac1\kappa\le y\le\tfrac12$, $\kappa\ge2$: $\max w\le62$ and $\min w\ge\tfrac1\kappa$.

*Proof.* Let $L_1=e^{\Phi/2}=e^{6/5}$. By convexity $\Lambda-1\le2(L_1-1)y$. So $w_A\le(L_1-1)/\sqrt2$. Next $w_C=\frac{\Lambda(\Lambda-1)}{\sqrt2\,r_7}\le\frac{2L_1(L_1-1)}{\sqrt2}\sqrt{\tfrac y{1-y}}\le\frac{2L_1(L_1-1)}{\sqrt2}$. Finally $w_D=\frac{\Lambda(\Lambda-1)(\Lambda-r_4)}{\sqrt2\,y(1-y)}\le\frac{4L_1(L_1-1)(L_1-\frac12)}{\sqrt2}$, using $r_4\ge\tfrac12$ and $1-y\ge\tfrac12$. All are $\le62$ [V8c, V8d]. From below: $w_A\ge\Phi y/\sqrt2\ge\tfrac1\kappa$, $w_C\ge w_A/r_7\ge2w_A$ and $w_D\ge2(1-\tfrac1{\sqrt2})w_C>w_A$, since $r_7\le\tfrac12$. $\square$

**Proposition 12.** For every type $\mathbf m$ of length $\kappa\ge2$: $\displaystyle\lVert B_{T_{\mathbf m}}\rVert\le\frac{700\,\kappa\,V_\kappa}{N^{\rm eff}_{\mathbf m}}$.

*Proof.* Put $y_0=\min(\beta_0+\beta_1,\beta_7+\beta_8)$ and $y=\max(y_0,\tfrac1\kappa)\in[\tfrac1\kappa,\tfrac12]$. Lemma 10 applied $\kappa$ times gives $A_\beta^\kappa w\le\Lambda^\kappa w$, so every row sum of $A_\beta^\kappa$ is at most $\Lambda^\kappa\max w/\min w\le62\kappa\,\Lambda^\kappa$. Here $\Lambda^\kappa=e^{\Phi\kappa y}\le e^{\Phi\kappa y_0+\Phi}=e^{\Phi}e^{\phi(\mathbf m)}$, since $\kappa y_0=\min(m_0+m_1,m_7+m_8)$. With Lemma 9, $\lVert B_{T_{\mathbf m}}\rVert\le62e^\Phi\kappa V_\kappa\,e^{\phi(\mathbf m)}/N_{\mathbf m}$, and $62e^{\Phi}\le700$ [V8e]. $\square$

The weight vector depends on the type. This is why a fixed norm is used, and why a factor $62\kappa$ is paid in every sub-block.

### 8.5 The mixture

By linearity and the product rule of section 1.3, $B_{T_{\rm far}}=W^{-1}\sum_Mw_M\prod_iB_{T_{\mathbf m^i}}$. The row sum norm is submultiplicative. With $W\ge1$, $w_M\le e^{a_M}=N^{\rm eff}_M(q_0e^\varepsilon)^K$ and Proposition 12,
$$\lVert B_{T_{\rm far}}\rVert\le\sum_MN^{\rm eff}_M(q_0e^\varepsilon)^K\prod_i\frac{700\,\kappa_iV_{\kappa_i}}{N^{\rm eff}_{\mathbf m^i}}=(q_0e^\varepsilon)^K\prod_{i=1}^R\bigl(700\,\kappa_iV_{\kappa_i}^2\bigr).\tag{8.3}$$

### 8.6 The near-origin part

The law of $T_{\rm near}$ lives on $\{-2,\dots,2\}^K$. By Lemma 8 the only transitions between relevant states with a digit $|d|\le2$ are $O\xrightarrow0O$ and $\pm D\xrightarrow0\mp A$, and from $\pm A$ no such transition leads on. So for $K\ge2$ the only path of length $K$ is $O\to O\to\dots\to O$ with $v=0$ [V6d], and
$$\lVert B_{T_{\rm near}}\rVert=\hat T_{\rm near}(0)\le q_0^K .\tag{8.4}$$

### 8.7 End of the proof of Theorem 1

$B_T=(1-\alpha)B_{T_{\rm near}}+\alpha B_{T_{\rm far}}$, so by (8.3) and (8.4) $\lVert B_T\rVert\le(q_0e^\varepsilon)^K\prod_i(700\kappa_iV_{\kappa_i}^2)$. Since $R\le K/\kappa$, $\kappa_i\le\kappa+1$ and $V_{\kappa_i}\le(\kappa+2)^8$,
$$\frac1K\sum_i\ln\bigl(700\kappa_iV_{\kappa_i}^2\bigr)\le\frac{6.56+17\ln(\kappa+2)}\kappa\le\frac{18\ln\kappa}\kappa\le\frac{18}{30}\,c_1<c_1$$
[V9b, V9c] and (1.5). With (1.2), $\psi-\Delta\ge(h_0-\varepsilon-c_1)/\ln3$. $T$ is a block by section 7. $\square$

---

## 9. Final arithmetic, and what is used from the transfer theorem

### 9.1 Arithmetic

Take $\varepsilon=0.0045$ and any multiple $K\ge10^{290}$ of 200 (section 7.4). Since $c_1<10^{-100}$,
$$\psi-\Delta\ \ge\ \frac{0.744420198\ldots-0.0045-10^{-100}}{\ln3}=0.673504\ldots>0.6735\quad\text{[V10a].}$$
The thresholds of the sieves that can follow are $0.67224=2\cdot0.33612$ and $0.6732=2\cdot0.3366$; both are exceeded [V10b]. With $\varepsilon=0.0041$ and $K\ge10^{292}$ one gets $0.673868\ldots$ [V10c].

### 9.2 Theorems A and B (quoted from `b3_o3_night_2026-12-05/it02c_transfer_h7/TRANSFER.txt`)

Setting there: base 3, $x=3^{2N+1}$, digit weights $g=(a,1-2a,a)$, $G(t)=\sum_dg(d)e(dt)$ with $e(t)=e^{2\pi it}$, so $|G(t)|=|1-2a+2a\cos2\pi t|$, $f_g(\alpha)=\prod_{k=0}^NG(c_k\alpha)$ with $c_N=3^N$. The weighted sequence is $a_n=\prod_kg(e_k)$ if $n$ is the palindrome $\sum_{k<N}e_kc_k+e_N3^N$ with $(n,6)=1$, and $a_n=0$ otherwise. $X_w=\sum a_n=(1-a)(1-2a)$. $A^w_d=\sum_{d\mid n}a_n$, $R_w(d)=A^w_d-X_w\gamma(d)/d$ with $\gamma(p)=1$ for $p>3$ and $\gamma(2)=\gamma(3)=0$.

A block there is $T(y)=\sum_{v\in[-H,H]^K}\hat T(v)e(v\cdot y)$ with (B1) $T$ real of degree $\le H$ in each coordinate, (B2) $\hat T(v)\ge0$, (B3) $T(y)\ge\prod_i|G(y_i)|$ on $\mathbb T^K$, (B4) $T(0)=1$. $\psi$ and $\Delta$ are as in sections 1.2 and 1.3 (there $N$ need not be a multiple of $K$, $M=\lfloor N/K\rfloor$, and fewer than $K$ outer positions are unused, which read $u=0$ in state $(0,0)$ and do not change $\nu(M)$).

> **THEOREM A** (quoted). Let $a\in(0.1799914,0.4845031)$ and let $T$ satisfy (B1)–(B4) for some $K\ge1$, $H\ge0$. If $2\theta<\psi-\Delta(T)$ ($0<\theta<\tfrac12$), then for every $\theta_0\in(0,\theta)$ there is $\kappa=\kappa(\theta_0)>0$ such that TL1$_w(\theta,\kappa,\theta_0)$ holds, and consequently
> (W1$_w$) $\sum_{q\le x^\theta,(q,6)=1}3^{\omega(q)}|A^w_q-X_w/q|\le X_w\exp(-c\sqrt{\log x})$,
> (W2$_w$) $\sum_{d\le x^\theta}\mu^2(d)3^{\omega(d)}|R_w(d)|\le X_w\exp(-c\sqrt{\log x})$,
> (W3$_w$) $|\sum_{d\le x^\theta}\mu(d)f(d)R_w(d)|\le X_w\exp(-c\sqrt{\log x})$ for $|f(d)|\le3^{\omega(d)}$.

(TL1$_w(\theta,\kappa,\theta_0)$: for all large $N$, all dyadic $D\in(x^{\theta_0},x^\theta]$ and all real $\beta$, $\sum_{d\in[D,2D),(d,3)=1}\sum^*_{h\bmod d}|f_g(h/d+\beta)|\le Dx^{-\kappa+o(1)}$. The symbols $\kappa$ here and in the rest of this document are unrelated.)

Correction of 2026-12-07 (orchestrator, after the referees `r8b_cleanroom_referee/REFEREE.txt` and `r9a_audit_theoremA/REFEREE.txt`): TRANSFER.txt prints the quantifiers of Theorem A as "some $\kappa>0$ and every $\theta_0$". That is false as printed (the choice $\beta=-h_0/d_0$ gives a term $|f(0)|=1$, which forces $\kappa\le\theta_0$). What the proof there gives, and what is quoted above, is "for every $\theta_0$ there is $\kappa$". The deduction of (W1$_w$)–(W3$_w$) uses one $\theta_0$ only, so they are unaffected.

> **THEOREM B** (quoted, the parts relevant here). (i) $\nu(M)=e_{(0,0)}^{\mathsf T}B^M1_{\rm Acc}$. (ii) $\Delta(T)=\tfrac1K\log_3(\text{growth rate of }e_0^{\mathsf T}\tilde B^M1_{\rm Acc})\le\tfrac1K\log_3\rho(\tilde B)$, $\tilde B=B/\hat T(0)$. (iii) If $w>0$ and $\tilde Bw\le\Lambda w$ entrywise, then $\Delta\le\log_3(\Lambda)/K$.

### 9.3 Which hypotheses are used

- **Theorem B**: only (i) is used, and it is proved here (Lemma 0).
- **Theorem A**: used as a black box, with $H=8$ and one fixed $K$. Its hypotheses: $a=\tfrac3{10}$ lies in the window (the window is the condition $70a^4-80a^3+36a^2-8a+1<\tfrac13$, and the value at $\tfrac3{10}$ is $0.247$ [V10e]). (B1): the laws live on $\{-8..8\}^K$, and $T$ is real as a mixture of $|S|^2$'s, tiles and constants. (B2), (B4): $T$ is the transform of a probability law. (B3): Theorem 1. No symmetry of $T$, no bound on $K$ and no uniformity in $K$ is required.
- **Conclusion.** (W1$_w$)–(W3$_w$) hold for base-3 palindromes with digit weights $(\tfrac3{10},\tfrac25,\tfrac3{10})$ at every level $\theta\le0.33675$, in particular at $\theta=0.3366$.

What then leads from a level of distribution to palindromes with at most three prime factors is not part of this document; see `OPEN_POINTS.md`.

---

## 10. Every numerical fact used

| Fact | Where | How |
|---|---|---|
| (A) for W1–W5, U1–U5, both sign branches | 4.2, 4.3 | checked by the verifier (V1A, V2A), exact, Sturm |
| (B) at all interval ends | 4.2, 4.3 | checked by the verifier (V1B, V2B), intervals; exact at $p=1$ |
| The $p$-intervals cover $[1,2]$ | 4.2, 4.3 | checked by the verifier (V1C, V2C) |
| (B) between the ends | Lemma 2 | elementary, proved in the text |
| $N_0>q_0^{-200}$, $0<\eta_0<1$ | 6.1 | checked by the verifier (V3a, V3b), exact |
| $\tfrac35-2u\ge\tfrac1{40}$, $2u^2<0.36$ | 6.2 | checked by the verifier (V4a); elementary |
| $0.2116>0.2e^{1/20}$ | 6.2 | checked by the verifier (V4b) |
| $C_h=32/\eta_0^2$, $199\cdot32\cdot80=509440$ | 6.3, 6.4 | elementary, proved in the text; product checked (V9d) |
| $e^{-6/5}>\tfrac15$ | 7.1 | checked by the verifier (V5a) |
| $16\pi^2<160$ | 7.1 | elementary ($\pi^2<10$) |
| gluing constants, Cases 1 and 2 | 7.2 | checked by the verifier (V5b, V5c) |
| digit variance $\le16$, $1-\cos x\ge2x^2/\pi^2$ | 7.1 | elementary, proved in the text |
| automaton: 7 states, 15 transitions, one accepting state | 8.1 | checked by the verifier (V6a–V6c), with a brute-force cross-check of relation counts (V6e) |
| no near-origin path except $O\to O$ | 8.6 | checked by the verifier (V6d) |
| the digit graphs for differences 3, 4, 6, 7 | 8.3 | checked by the verifier (V7a, V7b); eigenvalues elementary |
| inequality (8.2) on $0<y\le\tfrac12$ | 8.4 | checked by the verifier (V8a analytic part, V8b subdivision) |
| $\max w\le62$, $\Phi/\sqrt2\ge1$, $62e^{\Phi}\le700$ | 8.4 | checked by the verifier (V8c–V8e) |
| $\ln5-h_0>\tfrac12$, $500>4\ln1001$ | Lemma 4 | checked by the verifier (V9a) |
| constants in the size of $K$ | 7.3, 8.7 | checked by the verifier (V9b, V9c) |
| (1.5) at $\kappa=10^{145}$ ($\varepsilon=0.0045$), $10^{146}$ ($\varepsilon=0.0041$) | 7.4, 9.1 | checked by the verifier (V9e, V9f) |
| final rate and thresholds | 9.1 | checked by the verifier (V10a–V10d) |
| $a=\tfrac3{10}$ in the window of Theorem A | 9.3 | checked by the verifier (V10e), exact |
| degree 3 | 11 | checked by the verifier (V11A–V11H) |

The verifier also runs six negative controls (X1–X6).

---

## 11. The model case: degree 3

Replace $f$ by $f(\theta)=|1-2a+2a\cos\theta|$ with $a=0.298755$, the digits by $\{0,1,2,3\}$ (laws on $\{-3..3\}^K$) and $q_0$ by $\tfrac12$.

**Theorem 3.** For every $\varepsilon>0$ and every sufficiently large multiple $K$ of 160 there is a law on $\{-3,\dots,3\}^K$ with real transform $T\ge F_K$ and $\hat T(0)\le(\tfrac12e^{2\varepsilon})^K$. Conversely every such law has $\hat T(0)\ge2^{-K}$. So the loss rate is exactly 0.

*Converse.* Integrate $T\ge F_K$ over the uniform measure on $\{0,\tfrac\pi2,\pi,\tfrac{3\pi}2\}^K$. This measure kills the modes $\pm1,\pm2,\pm3$ in every coordinate, so the left side is $\hat T(0)$. The right side is the $K$-th power of $\tfrac14\bigl(1+2(1-2a)+(4a-1)\bigr)=\tfrac12$.

*Construction.* Sections 3 to 7 apply with these changes (no weights, $\varepsilon_1=0$, $h_0=\ln2$).

- *Polynomials.* $[1,1.1]$: $(\tfrac18,\tfrac34,\tfrac18,0)$. $[1.1,1.5]$: $1.0002\,(0.1262,0.7107,0.154,0.0111)$. $[1.5,1.6]$: $1.001\,(0.6400,0.3002,0.0808,-0.0208)$ [V11A, V11B, V11C]. $[1.6,2]$: put $c=\cos\theta$, $g=1-2a+2ac$, $k=4a-1=0.19502$ and $Q_1=g+k\,c^2(1-c)$. Then $Q_1\ge g$. With $c=-1+w$, $Q_1+g=w(1-4k+4kw-kw^2)\ge0$, since $k<\tfrac14$ and $w\le2$. So $Q_1\ge f\ge0$, and at the zero of $g$ (where $c=-0.67\ldots$) $Q_1>0$. By Fejér–Riesz $Q_1=|P|^2$ with real $z$, and $\sum z_k^2$ is the mean of $Q_1$, which is $\tfrac12$: (B) holds at $p=2$ with equality. At $p=1.6$ it holds with margin $1.7\cdot10^{-3}$ for the factor near $(0.622446,0.318359,0.098359,-0.039164)$, whose existence near this point follows from the Newton–Kantorovich theorem in exact arithmetic [V11D–V11F].
- *Tile.* Length 160, digits $-1,0,1$ in the numbers $20,120,20$, $u=\tfrac14$; $160!/(120!\,20!^2)>2^{160}$. $(1-\tfrac s4)^2\ge f\,e^{s/20}$: for $s<\tfrac1{2a}$ as in 6.2, since $2a-\tfrac12\ge\tfrac1{20}$ and $4a^2>\tfrac18$; beyond, the worst point is $s=2$, where $\tfrac14>(4a-1)e^{1/10}$ [V11G]. Lemma 6 is unchanged. Proposition 7 gives $T_{\rm near}\ge F_Ke^{S/40}$ for $S\le\delta K$ with a suitable $\delta>0$.
- *Gluing.* $f\le e^{-2as}$ (beyond the zero: $4a-1<e^{-4a}$ [V11G]). Digit variance $\le\tfrac94$, so $T_{\rm far}\ge1-\tfrac94\pi^2S\ge1-22.5\,S$. $F_K\ge1-2aS\ge0.7$ for $S\le\tfrac12$. With $\alpha=\tfrac1{2000}$: $(1-\alpha)\tfrac{0.7}{40}>22.5\alpha$ and $(1-\alpha)e^{1/80}>1$ [V11H].
- The role of "all digits 4" is played by "all digits 0", and in Lemma 4 one uses all four digits ($\ln4>\ln2$).

---

## 12. Sources, and where this document differs from them

Sources: `b3_block_2026-12-06/r6e_type_mixture_true/REPORT.txt` (original), `r7a_referee_thm1/REFEREE.txt`, `r7b_referee_thm2/REFEREE.txt` (referees), `b3_o3_night_2026-12-05/it02c_transfer_h7/TRANSFER.txt` (Theorems A and B), `it03e_referee_transfer/REFEREE.txt`.

1. *Explicit $K$.* The sources say that the smoothness constant $C_h$ is finite and that $K$ is "large". Lemma 6 gives $C_h=32/\eta_0^2$, and $\eta_0$ is chosen explicitly. So there is no $o(1)$ left, and every multiple $K\ge10^{290}$ of 200 works. (The referee used $K=(200n)^2$; sub-blocks of two lengths remove this restriction.)
2. *Selection.* The sources follow the maximising lines from $\tau=0$ to $\tau=1$ and handle simultaneous breakpoints one by one. Section 5.2 uses instead the minimum of the convex function $s$. The cases are the same.
3. *"poly$(\kappa)$"* in the operator bound is $700\,\kappa V_\kappa$ (referee 7b: $805\,\kappa\nu_\kappa$ with a cruder bound for $\max w$).
4. *$W\ge1$* in the weighted case needs classes with $\phi(\mathbf m)=0$; Lemma 4 writes this out (it is in referee 7b, not in the report).
5. *Constants relaxed for safety.* $e^{0.028s}$ became $e^{s/40}$ (the margin of the original at $s=2$ was $8\cdot10^{-5}$), $\alpha=5\cdot10^{-5}$ became $2\cdot10^{-5}$, $158$ became $160$, and the cost of case 3 is $\ln9+\Phi/2$ per coordinate of a sub-block.
6. *Lemma 0* proves the part of Theorem B that is needed, so Theorem B is not used as a black box.

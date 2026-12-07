import B2Cons.Statements
import Palprimes.MainTerm.Decomp

set_option linter.style.longLine false

open Finset

namespace B2Cons.W02

open Palprimes.Greaves

lemma hb6 : Palprimes.bigB 2 = 6 := rfl

lemma gB_eq (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 6) : Palprimes.MT.gB 2 p = 1 / (p : ℝ) := by
  unfold Palprimes.MT.gB
  rw [hb6, ite_eq_left ⟨hp, hc⟩]

lemma gB_zero (p : ℕ) (hc : ¬ Nat.Coprime p 6) : Palprimes.MT.gB 2 p = 0 := by
  unfold Palprimes.MT.gB
  rw [hb6, ite_eq_right (fun h => hc h.2)]

lemma rough_mem (S : Finset ℕ) (w : ℝ) (n : ℕ) :
    n ∈ rough S w ↔ n ∈ S ∧ ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p : ℝ) := by
  classical
  unfold rough
  rw [Finset.mem_filter]

lemma mem_PZ (z u : ℝ) (p : ℕ) : p ∈ primesZU z u ↔ p.Prime ∧ (p : ℝ) < u ∧ z ≤ (p : ℝ) := by
  classical
  unfold primesZU
  simp only [Finset.mem_filter, mem_primesBelow, and_assoc]

/-- The sum of `γ` over the prime factors of `n` below `u` is a sum over the primes of `[z,u)` dividing `n`. -/
lemma rhs_eq (z u : ℝ) (γ : ℕ → ℝ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)) :
    ∑ n ∈ A, (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p) =
      (A.card : ℝ) - ∑ p ∈ primesZU z u, γ p * ((A.filter fun n => p ∣ n).card : ℝ) := by
  classical
  have key : ∀ n ∈ A, ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p =
      ∑ p ∈ primesZU z u, if p ∣ n then γ p else 0 := by
    intro n hn
    obtain ⟨hn0, hzn⟩ := hA n hn
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, mem_PZ]
    constructor
    · rintro ⟨⟨hp, hpn, -⟩, hlt⟩
      exact ⟨⟨hp, hlt, hzn p hp hpn⟩, hpn⟩
    · rintro ⟨⟨hp, hlt, -⟩, hpn⟩
      exact ⟨⟨hp, hpn, hn0⟩, hlt⟩
  have e1 : ∑ n ∈ A, (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p) =
      ∑ n ∈ A, (1 - ∑ p ∈ primesZU z u, if p ∣ n then γ p else 0) :=
    Finset.sum_congr rfl (fun n hn => by rw [key n hn])
  rw [e1, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

/-- The remainder summand of `rr` for the set of multiples of `p`, reindexed by the product `p * q`. -/
noncomputable def FF (S : Finset ℕ) (X : ℝ) (r : ℕ) : ℝ :=
  |((S.filter fun n => r ∣ n).card : ℝ) - X / (r : ℝ)|

-- The `q` of the linear sieve for `S.filter (p ∣ ·)` at level `y/p` and `w = min z (y/p)`.
open Classical in
noncomputable def Qs (z y : ℝ) (p : ℕ) : Finset ℕ :=
  (Icc 1 ⌊y / (p : ℝ)⌋₊).filter (fun q => Nat.Coprime q 6 ∧
    ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < min z (y / (p : ℝ)))

lemma rr_eq_Qs (S : Finset ℕ) (X y z : ℝ) (p : ℕ) :
    rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) =
      ∑ q ∈ Qs z y p, |(((S.filter fun n => p ∣ n).filter fun n => q ∣ n).card : ℝ) -
        X * Palprimes.MT.gB 2 p / q| := by
  unfold rr Qs
  rfl

lemma term_eq (S : Finset ℕ) (X : ℝ) (p q : ℕ) (hp : p.Prime) (hp6 : Nat.Coprime p 6) (hpq : Nat.Coprime p q) :
    |(((S.filter fun n => p ∣ n).filter fun n => q ∣ n).card : ℝ) - X * Palprimes.MT.gB 2 p / q| =
      FF S X (p * q) := by
  have hf : (S.filter fun n => p ∣ n).filter (fun n => q ∣ n) = S.filter fun n => p * q ∣ n := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, hpn⟩, hqn⟩
      exact ⟨hn, hpq.mul_dvd_of_dvd_of_dvd hpn hqn⟩
    · rintro ⟨hn, hpqn⟩
      exact ⟨⟨hn, dvd_trans (dvd_mul_right p q) hpqn⟩, dvd_trans (dvd_mul_left q p) hpqn⟩
  unfold FF
  rw [hf, gB_eq p hp hp6, mul_one_div, div_div, Nat.cast_mul]

lemma mem_Qs (z y : ℝ) (p q : ℕ) : q ∈ Qs z y p ↔ (1 ≤ q ∧ q ≤ ⌊y / (p : ℝ)⌋₊) ∧ Nat.Coprime q 6 ∧
    ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < min z (y / (p : ℝ)) := by
  classical
  unfold Qs
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma lt_of_mem_Qs (z y : ℝ) (p q : ℕ) (hzp : z ≤ (p : ℝ)) (hq : q ∈ Qs z y p) :
    ∀ r : ℕ, r.Prime → r ∣ q → r < p := by
  intro r hr hrq
  have h := ((mem_Qs z y p q).1 hq).2.2 r hr hrq
  have h2 : (r : ℝ) < p := lt_of_lt_of_le h ((min_le_left _ _).trans hzp)
  exact_mod_cast h2

lemma coprime_of_mem_Qs (z y : ℝ) (p q : ℕ) (hp : p.Prime) (hzp : z ≤ (p : ℝ)) (hq : q ∈ Qs z y p) :
    Nat.Coprime p q :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => lt_irrefl p (lt_of_mem_Qs z y p q hzp hq p hp h)

/-- Two products `p q = p' q'` with `q` below `p` and `q'` below `p'` have `p = p'`, `q = q'`. -/
lemma inj_aux (p q p' q' : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hq : ∀ r : ℕ, r.Prime → r ∣ q → r < p)
    (hq' : ∀ r : ℕ, r.Prime → r ∣ q' → r < p') (h : p * q = p' * q') : p = p' ∧ q = q' := by
  have hd : p' ∣ p * q := by rw [h]; exact dvd_mul_right p' q'
  have hd' : p ∣ p' * q' := by rw [← h]; exact dvd_mul_right p q
  rcases (Nat.Prime.dvd_mul hp').1 hd with h1 | h1
  · have hpp : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).1 h1
    refine ⟨hpp.symm, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    rw [hpp] at h
    exact h
  · exfalso
    have hlt1 : p' < p := hq p' hp' h1
    rcases (Nat.Prime.dvd_mul hp).1 hd' with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp hp').1 h2
      omega
    · have := hq' p hp h2
      omega

/-- The upper bound for the number of multiples of a prime `p` among the rough elements. -/
lemma up_term (h01 : B2Cons.ItemW01) (S : Finset ℕ) (X y z u : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6)
    (huy : u ≤ y) (p : ℕ) (hp : p ∈ primesZU z u) :
    (((rough S z).filter fun n => p ∣ n).card : ℝ) ≤
      X * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p)) +
        rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by
  obtain ⟨hpp, hpu, hzp⟩ := (mem_PZ z u p).1 hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hD : 1 ≤ y / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    linarith
  have hS' : ∀ n ∈ S.filter (fun n => p ∣ n), n ≠ 0 ∧ Nat.Coprime n 6 :=
    fun n hn => hS n (Finset.mem_filter.1 hn).1
  have hW := (h01 (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) hS' hD).2
  have hsub : (rough S z).filter (fun n => p ∣ n) ⊆
      rough (S.filter fun n => p ∣ n) (min z (y / p)) := by
    intro n hn
    obtain ⟨hnr, hpn⟩ := Finset.mem_filter.1 hn
    obtain ⟨hnS, hall⟩ := (rough_mem S z n).1 hnr
    exact (rough_mem _ _ n).2 ⟨Finset.mem_filter.2 ⟨hnS, hpn⟩,
      fun r hr hrn => le_trans (min_le_left _ _) (hall r hr hrn)⟩
  have hcard : (((rough S z).filter fun n => p ∣ n).card : ℝ) ≤
      ((rough (S.filter fun n => p ∣ n) (min z (y / p))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- The sum over the primes of the remainders is bounded by the remainder of the sieve for `S` at level `y`. -/
lemma rr_sum (S : Finset ℕ) (X y z u : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) (hzy : z ≤ y) (huy : u ≤ y) :
    ∑ p ∈ primesZU z u, rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) ≤
      ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6), |((S.filter fun n => q ∣ n).card : ℝ) - X / q| := by
  classical
  -- the primes not coprime to 6 contribute nothing
  have hzero : ∀ p ∈ primesZU z u, ¬ Nat.Coprime p 6 →
      rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) = 0 := by
    intro p hp hc
    have hpp : p.Prime := ((mem_PZ z u p).1 hp).1
    have hempty : S.filter (fun n => p ∣ n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hpn
      have h6 : p ∣ 6 := by
        by_contra h
        exact hc ((Nat.Prime.coprime_iff_not_dvd hpp).2 h)
      have h1 : p ∣ Nat.gcd n 6 := Nat.dvd_gcd hpn h6
      rw [Nat.Coprime.gcd_eq_one (hS n hn).2] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    unfold rr
    rw [hempty, gB_zero p hc]
    simp
  have hsum1 : ∑ p ∈ primesZU z u, rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) =
      ∑ p ∈ (primesZU z u).filter (fun p => Nat.Coprime p 6),
        rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by
    symm
    refine Finset.sum_filter_of_ne (fun p hp hne => ?_)
    by_contra hc
    exact hne (hzero p hp hc)
  rw [hsum1]
  -- reindex by the pairs (p, q) and then by the products p * q
  have hA : ∀ p ∈ (primesZU z u).filter (fun p => Nat.Coprime p 6),
      rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) =
        ∑ q ∈ Qs z y p, FF S X (p * q) := by
    intro p hp
    obtain ⟨hpP, hp6⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, -, hzp⟩ := (mem_PZ z u p).1 hpP
    rw [rr_eq_Qs]
    apply Finset.sum_congr rfl
    intro q hq
    exact term_eq S X p q hpp hp6 (coprime_of_mem_Qs z y p q hpp hzp hq)
  have hB : ∑ p ∈ (primesZU z u).filter (fun p => Nat.Coprime p 6), ∑ q ∈ Qs z y p, FF S X (p * q) =
      ∑ x ∈ ((primesZU z u).filter (fun p => Nat.Coprime p 6)).sigma (fun p => Qs z y p),
        FF S X (x.1 * x.2) :=
    Finset.sum_sigma' _ (fun p => Qs z y p) (fun p q => FF S X (p * q))
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => x.1 * x.2)
      ↑(((primesZU z u).filter (fun p => Nat.Coprime p 6)).sigma (fun p => Qs z y p)) := by
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' heq
    obtain ⟨hpP, hqQ⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    obtain ⟨hpP', hqQ'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx')
    obtain ⟨hpp, -, hzp⟩ := (mem_PZ z u p).1 (Finset.mem_filter.1 hpP).1
    obtain ⟨hpp', -, hzp'⟩ := (mem_PZ z u p').1 (Finset.mem_filter.1 hpP').1
    simp only at heq
    obtain ⟨h1, h2⟩ := inj_aux p q p' q' hpp hpp' (lt_of_mem_Qs z y p q hzp hqQ)
      (lt_of_mem_Qs z y p' q' hzp' hqQ') heq
    subst h1
    subst h2
    rfl
  have himg : ((((primesZU z u).filter (fun p => Nat.Coprime p 6)).sigma (fun p => Qs z y p)).image
      (fun x : (Σ _ : ℕ, ℕ) => x.1 * x.2)) ⊆ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6) := by
    intro r hr
    obtain ⟨⟨p, q⟩, hx, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨hpP, hqQ⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hpp, hpu, hzp⟩ := (mem_PZ z u p).1 (Finset.mem_filter.1 hpP).1
    have hp6 : Nat.Coprime p 6 := (Finset.mem_filter.1 hpP).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    obtain ⟨⟨hq1, hqfl⟩, hq6, -⟩ := (mem_Qs z y p q).1 hqQ
    have hqy : (q : ℝ) ≤ y / p := by
      have h1 : (q : ℝ) ≤ (⌊y / p⌋₊ : ℕ) := by exact_mod_cast hqfl
      have h2 : ((⌊y / p⌋₊ : ℕ) : ℝ) ≤ y / p :=
        Nat.floor_le (div_nonneg (by linarith [hzy, hzp]) hp0.le)
      exact h1.trans h2
    have hqp : (q : ℝ) * p ≤ y := (le_div_iff₀ hp0).1 hqy
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos hpp.pos hq1, Nat.le_floor ?_⟩,
      Nat.coprime_mul_iff_left.2 ⟨hp6, hq6⟩⟩
    push_cast
    linarith [mul_comm (p : ℝ) (q : ℝ)]
  calc ∑ p ∈ (primesZU z u).filter (fun p => Nat.Coprime p 6),
        rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p))
      = ∑ p ∈ (primesZU z u).filter (fun p => Nat.Coprime p 6), ∑ q ∈ Qs z y p, FF S X (p * q) :=
        Finset.sum_congr rfl hA
    _ = ∑ x ∈ ((primesZU z u).filter (fun p => Nat.Coprime p 6)).sigma (fun p => Qs z y p),
          FF S X (x.1 * x.2) := hB
    _ = ∑ r ∈ ((((primesZU z u).filter (fun p => Nat.Coprime p 6)).sigma (fun p => Qs z y p)).image
          (fun x : (Σ _ : ℕ, ℕ) => x.1 * x.2)), FF S X r := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6), FF S X q :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => abs_nonneg _)
    _ = _ := rfl

lemma main (h01 : B2Cons.ItemW01) (S : Finset ℕ) (X y z u : ℝ) (γ : ℕ → ℝ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) (hz1 : 1 < z) (hzy : z ≤ y) (huy : u ≤ y)
    (hγ : ∀ p ∈ primesZU z u, 0 ≤ γ p ∧ γ p ≤ 1) :
    X * (ros false y z - ∑ p ∈ primesZU z u, γ p * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p))) -
        2 * ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6), |((S.filter fun n => q ∣ n).card : ℝ) - X / q| ≤
      ∑ n ∈ rough S z, (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p) := by
  classical
  have hA : ∀ n ∈ rough S z, n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ) := by
    intro n hn
    obtain ⟨hnS, h⟩ := (rough_mem S z n).1 hn
    exact ⟨(hS n hnS).1, h⟩
  rw [rhs_eq z u γ (rough S z) hA]
  have hlow := (h01 S X y z hS (by linarith)).1 hzy
  have hrrR : rr S X y z ≤ ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6),
      |((S.filter fun n => q ∣ n).card : ℝ) - X / q| := by
    unfold rr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1⟩
    · intro i _ _
      exact abs_nonneg _
  have hterm : ∀ p ∈ primesZU z u, γ p * (((rough S z).filter fun n => p ∣ n).card : ℝ) ≤
      X * (γ p * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p))) +
        rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by
    intro p hp
    have hc := up_term h01 S X y z u hS huy p hp
    have hr0 : 0 ≤ rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by
      unfold rr
      exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    obtain ⟨h0, h1⟩ := hγ p hp
    have h2 := mul_le_of_le_one_left hr0 h1
    calc γ p * (((rough S z).filter fun n => p ∣ n).card : ℝ)
        ≤ γ p * (X * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p)) +
            rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p))) :=
          mul_le_mul_of_nonneg_left hc h0
      _ = X * (γ p * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p))) +
            γ p * rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by ring
      _ ≤ _ := by linarith
  have hup : ∑ p ∈ primesZU z u, γ p * (((rough S z).filter fun n => p ∣ n).card : ℝ) ≤
      X * ∑ p ∈ primesZU z u, γ p * Palprimes.MT.gB 2 p * ros true (y / p) (min z (y / p)) +
        ∑ p ∈ primesZU z u,
          rr (S.filter fun n => p ∣ n) (X * Palprimes.MT.gB 2 p) (y / p) (min z (y / p)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hrrs := rr_sum S X y z u hS hzy huy
  rw [mul_sub]
  linarith

end B2Cons.W02

theorem B2Cons.itemW02 : B2Cons.ItemW02 := by
  unfold B2Cons.ItemW02
  intro h01 S X y z u γ hS _ hz1 hzy huy hγ
  exact B2Cons.W02.main h01 S X y z u γ hS hz1 hzy huy hγ

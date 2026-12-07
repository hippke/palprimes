import Omega3.Final
/-! # The shape sieve (proved)

Greaves' weighted sieve with the weights of `Omega3` for an abstract weighted finite set coprime to `b³ - b`, with the target
`defect y U n < U - V` (`U = 83/85`, `V = 1/85`) in place of `Ω n ≤ 3`; the size of `n` is not used. `goodDiv_of_isGood2` turns the
target into a lower bound for every divisor of `n`. Origin: adapted from `Omega3/Items/S01`, `Omega3/SkelSieve`,
`B3Level/Sieve/AbsCount`, with this target in place of `Ω n ≤ 3`. -/
set_option linter.style.longLine false
set_option linter.unusedVariables false

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega
namespace B2Cons
open Omega3
open Palprimes Palprimes.Greaves
open Classical in
/-- the sum of `U - log p / log y` over the primes `p | a`, `p < y^U` -/
noncomputable def defect (y U : ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ a.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ U), (U - Real.log p / Real.log y)
open Classical in
noncomputable def ptarget2 (y U V : ℝ) (w : ℕ → ℝ) (a : ℕ) : ℝ := if defect y U a < U - V then w a.minFac else 0
def ItemS01R2 : Prop :=
  ∀ (y U V z : ℝ) (w : ℕ → ℝ) (a : ℕ), 1 < y → 1 / 2 < U → U < 1 → 0 ≤ V → y ^ U ≤ z →
    2 ≤ a →
    (∀ p : ℕ, p.Prime → 0 ≤ w p) → (∀ p : ℕ, p.Prime → w p ≤ U - V) →
    (∀ p : ℕ, p.Prime → y ^ U ≤ (p : ℝ) → w p = U - V) →
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ y ^ V → w p = 0) →
    (∀ p : ℕ, p.Prime → y ^ V < (p : ℝ) → (p : ℝ) < y ^ U → w p ≤ Real.log p / Real.log y - V) →
    SigmaG y z (U - V) w (radLt a z) ≤ ptarget2 y U V w a
end B2Cons

section
namespace B2Cons
open Omega3
namespace Shape
open Finset Palprimes Palprimes.Greaves
set_option linter.style.longLine false

/-! Item S01 (Greaves Lemma 1, radical form).  `P` = primes of `a` below `z`, `Â = ∏ P`. -/

lemma s01_pf (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : (∏ p ∈ P, p).primeFactors = P :=
  Nat.primeFactors_prod hP

lemma s01_radLt_idem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : ∀ p ∈ P, (p : ℝ) < z) :
    radLt (∏ p ∈ P, p) z = ∏ p ∈ P, p := by
  classical
  unfold radLt
  rw [s01_pf P hP, Finset.filter_true_of_mem hz]

lemma s01_div (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (p1 p2 : ℕ) (h1 : p1 ∈ P) (h2 : p2 ∈ P.erase p1) :
    (∏ p ∈ P, p) / (p1 * p2) = ∏ p ∈ (P.erase p1).erase p2, p := by
  have e : (∏ p ∈ P, p) = (p1 * p2) * ∏ p ∈ (P.erase p1).erase p2, p := by
    rw [mul_assoc, Finset.mul_prod_erase (P.erase p1) (fun x => x) h2, Finset.mul_prod_erase P (fun x => x) h1]
  have hpos : 0 < p1 * p2 :=
    Nat.mul_pos (hP p1 h1).pos (hP p2 (Finset.mem_of_mem_erase h2)).pos
  rw [e]
  exact Nat.mul_div_cancel_left _ hpos

lemma s01_Ssv (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (p1 p2 : ℕ) (h1 : p1 ∈ P) (h2 : p2 ∈ P.erase p1) (t : ℝ) :
    Ssv ((∏ p ∈ P, p) / (p1 * p2)) t = if ∀ q ∈ (P.erase p1).erase p2, t ≤ (q : ℝ) then 1 else 0 := by
  classical
  unfold Ssv
  rw [s01_div P hP p1 p2 h1 h2, Nat.primeFactors_prod (fun q hq => hP q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))]

lemma s01_mem_P (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ q ∈ P, q) : p ∈ P := by
  obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hd
  have := (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).1 hpq
  rw [this]; exact hq

lemma s01_Lam2 (y z W1' : ℝ) (w : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hz : ∀ p ∈ P, (p : ℝ) < z)
    (m : ℕ) (hm : m ∈ P) (hmin : ∀ p ∈ P, m ≤ p) :
    Lam2 y z W1' w (∏ p ∈ P, p) =
      ∑ p1 ∈ P.filter (fun p => p ≠ m ∧ y ≤ (m : ℝ) ^ 2 * p),
        ((W1' - w p1) - w m * (if ∀ q ∈ (P.erase p1).erase m, (p1 : ℝ) ≤ q then 1 else 0)) := by
  classical
  unfold Lam2
  have hout : (primesBelow z).filter (· ∣ ∏ q ∈ P, q) = P := by
    ext p
    simp only [Finset.mem_filter, mem_primesBelow]
    constructor
    · rintro ⟨⟨hp, _⟩, hd⟩; exact s01_mem_P P hP p hp hd
    · intro hp; exact ⟨⟨hP p hp, hz p hp⟩, Finset.dvd_prod_of_mem _ hp⟩
  rw [hout, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p1 hp1
  -- inner sum
  have hI : ∀ p2 ∈ (primesBelow (p1 : ℝ)).filter (fun p2 : ℕ => p2 ∣ ∏ q ∈ P, q ∧ y ≤ (p2 : ℝ) ^ 2 * p1),
      p2 ∈ P.erase p1 ∧ (p2 : ℝ) < p1 := by
    intro p2 hp2
    rw [Finset.mem_filter, mem_primesBelow] at hp2
    refine ⟨Finset.mem_erase.2 ⟨?_, s01_mem_P P hP p2 hp2.1.1 hp2.2.1⟩, hp2.1.2⟩
    intro h; rw [h] at hp2; exact lt_irrefl _ hp2.1.2
  have hT : ∀ p2 ∈ (primesBelow (p1 : ℝ)).filter (fun p2 : ℕ => p2 ∣ ∏ q ∈ P, q ∧ y ≤ (p2 : ℝ) ^ 2 * p1), p2 ≠ m →
      ((W1' - w p1) * Ssv ((∏ q ∈ P, q) / (p1 * p2)) p2 - w p2 * Ssv ((∏ q ∈ P, q) / (p1 * p2)) p1) = 0 := by
    intro p2 hp2 hne
    obtain ⟨he, hlt⟩ := hI p2 hp2
    have hp2P := Finset.mem_of_mem_erase he
    have hmp2 : m < p2 := lt_of_le_of_ne (hmin p2 hp2P) (Ne.symm hne)
    have hmem : m ∈ (P.erase p1).erase p2 := by
      refine Finset.mem_erase.2 ⟨ne_of_lt hmp2, Finset.mem_erase.2 ⟨?_, hm⟩⟩
      intro h
      have : (p2 : ℝ) < p2 := by
        have := hlt
        rw [← h] at this
        have h2 : (m : ℝ) < p2 := by exact_mod_cast hmp2
        linarith
      exact lt_irrefl _ this
    rw [s01_Ssv P hP p1 p2 hp1 he, s01_Ssv P hP p1 p2 hp1 he]
    have n1 : ¬ ∀ q ∈ (P.erase p1).erase p2, (p2 : ℝ) ≤ q := by
      intro h
      have := h m hmem
      have h2 : (m : ℝ) < p2 := by exact_mod_cast hmp2
      linarith
    have n2 : ¬ ∀ q ∈ (P.erase p1).erase p2, (p1 : ℝ) ≤ q := by
      intro h
      have := h m hmem
      have h2 : (m : ℝ) < p2 := by exact_mod_cast hmp2
      linarith
    rw [ite_eq_right n1, ite_eq_right n2]; ring
  set I := (primesBelow (p1 : ℝ)).filter (fun p2 : ℕ => p2 ∣ ∏ q ∈ P, q ∧ y ≤ (p2 : ℝ) ^ 2 * p1) with hIdef
  set Tf : ℕ → ℝ := fun p2 => ((W1' - w p1) * Ssv ((∏ q ∈ P, q) / (p1 * p2)) p2 - w p2 * Ssv ((∏ q ∈ P, q) / (p1 * p2)) p1) with hTf
  have h1 : ∑ p2 ∈ I, Tf p2 = ∑ p2 ∈ I, (if p2 = m then Tf m else 0) := by
    apply Finset.sum_congr rfl
    intro p2 hp2
    by_cases h : p2 = m
    · subst h; simp
    · rw [ite_eq_right h]; exact hT p2 hp2 h
  rw [h1, Finset.sum_ite_eq']
  by_cases hc : p1 ≠ m ∧ y ≤ (m : ℝ) ^ 2 * p1
  · have hmI : m ∈ I := by
      rw [hIdef, Finset.mem_filter, mem_primesBelow]
      refine ⟨⟨hP m hm, ?_⟩, Finset.dvd_prod_of_mem _ hm, hc.2⟩
      have : m < p1 := lt_of_le_of_ne (hmin p1 hp1) (Ne.symm hc.1)
      exact_mod_cast this
    rw [ite_eq_left hmI, ite_eq_left hc]
    have hme : m ∈ P.erase p1 := Finset.mem_erase.2 ⟨Ne.symm hc.1, hm⟩
    simp only [hTf]
    rw [s01_Ssv P hP p1 m hp1 hme, s01_Ssv P hP p1 m hp1 hme]
    have : ∀ q ∈ (P.erase p1).erase m, (m : ℝ) ≤ q := by
      intro q hq
      exact_mod_cast hmin q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    rw [ite_eq_left this]; ring
  · have hmI : m ∉ I := by
      intro hmI
      rw [hIdef, Finset.mem_filter, mem_primesBelow] at hmI
      apply hc
      refine ⟨?_, hmI.2.2⟩
      intro h
      have := hmI.1.2
      rw [h] at this
      exact lt_irrefl _ this
    rw [ite_eq_right hmI, ite_eq_right hc]

/-- Core inequality for `|P| ≥ 2`. -/
lemma s01_core (y z c : ℝ) (w : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hz : ∀ p ∈ P, (p : ℝ) < z)
    (m : ℕ) (hm : m ∈ P) (hmin : ∀ p ∈ P, m ≤ p) (hw0 : ∀ p ∈ P, 0 ≤ w p) (hwle : ∀ p ∈ P, w p ≤ c)
    (hν : Prop) [Decidable hν] (hK : ¬ hν → w m ≤ ∑ p ∈ P.erase m, (c - w p)) :
    -(Lam2 y z c w (∏ p ∈ P, p)) ≤ if hν then w m else 0 := by
  classical
  rw [s01_Lam2 y z c w P hP hz m hm hmin]
  set J := P.filter (fun p => p ≠ m ∧ y ≤ (m : ℝ) ^ 2 * p) with hJ
  set S2 : ℕ → Prop := fun p => ∀ q ∈ (P.erase p).erase m, (p : ℝ) ≤ q with hS2
  have hsplit : ∑ p1 ∈ J, ((c - w p1) - w m * (if S2 p1 then 1 else 0)) =
      ∑ p1 ∈ J, (c - w p1) - w m * ∑ p1 ∈ J, (if S2 p1 then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit]
  have hnn : 0 ≤ ∑ p1 ∈ J, (c - w p1) :=
    Finset.sum_nonneg (fun p hp => by
      have := Finset.mem_filter.1 hp
      linarith [hwle p this.1])
  have hwm0 : 0 ≤ w m := hw0 m hm
  have huniq : ∀ p ∈ P.erase m, ∀ p' ∈ P.erase m, S2 p → S2 p' → p = p' := by
    intro p hp p' hp' h h'
    by_contra hne
    have h1 : p' ∈ (P.erase p).erase m := Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp').1, Finset.mem_erase.2 ⟨Ne.symm hne, (Finset.mem_erase.1 hp').2⟩⟩
    have h2 : p ∈ (P.erase p').erase m := Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp).1, Finset.mem_erase.2 ⟨hne, (Finset.mem_erase.1 hp).2⟩⟩
    have a1 := h p' h1
    have a2 := h' p h2
    exact hne (le_antisymm (by exact_mod_cast a1) (by exact_mod_cast a2))
  by_cases hex : ∃ p ∈ J, S2 p
  · obtain ⟨ps, hps, hS2ps⟩ := hex
    have hpsP := Finset.mem_filter.1 hps
    have hJeq : J = P.erase m := by
      ext p
      constructor
      · intro hp
        have := Finset.mem_filter.1 hp
        exact Finset.mem_erase.2 ⟨this.2.1, this.1⟩
      · intro hp
        have hpm := Finset.mem_erase.1 hp
        rw [hJ, Finset.mem_filter]
        refine ⟨hpm.2, hpm.1, ?_⟩
        by_cases hpp : p = ps
        · rw [hpp]; exact hpsP.2.2
        · have hle : (ps : ℝ) ≤ p := hS2ps p (Finset.mem_erase.2 ⟨hpm.1, Finset.mem_erase.2 ⟨hpp, hpm.2⟩⟩)
          calc y ≤ (m : ℝ) ^ 2 * ps := hpsP.2.2
            _ ≤ (m : ℝ) ^ 2 * p := by gcongr
    have hone : ∑ p1 ∈ J, (if S2 p1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ps]
      · rw [ite_eq_left hS2ps]
      · intro p hp hne
        rw [ite_eq_right]
        intro h
        exact hne (huniq p (by rw [← hJeq]; exact hp) ps (by rw [← hJeq]; exact hps) h hS2ps)
      · intro h; exact absurd hps h
    rw [hone, mul_one, hJeq]
    by_cases hv : hν
    · rw [ite_eq_left hv]
      have : 0 ≤ ∑ p1 ∈ P.erase m, (c - w p1) := hJeq ▸ hnn
      linarith
    · rw [ite_eq_right hv]
      linarith [hK hv]
  · have hz0 : ∑ p1 ∈ J, (if S2 p1 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [ite_eq_right]
      intro h; exact hex ⟨p, hp, h⟩
    rw [hz0, mul_zero, sub_zero]
    by_cases hv : hν
    · rw [ite_eq_left hv]; linarith
    · rw [ite_eq_right hv]; linarith

theorem itemS01R2 : ItemS01R2 := by
  classical
  intro y U V z w a hy hU1 hU2 hV hz ha2 hw0 hwle hwbig hwsmall hwmid
  set Y : ℝ := y ^ U with hY
  have hL : 0 < Real.log y := Real.log_pos hy
  have hYy : Y ≤ y := by
    calc Y ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy.le hU2.le
      _ = y := Real.rpow_one y
  have hlogY : Real.log Y = U * Real.log y := by rw [hY, Real.log_rpow (by linarith)]
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  set tt : ℕ → ℝ := fun p => Real.log p / Real.log y with htt
  set P : Finset ℕ := a.primeFactors.filter (fun p => (p : ℝ) < z) with hP
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have hPz : ∀ p ∈ P, (p : ℝ) < z := fun p hp => (Finset.mem_filter.1 hp).2
  have hPa : ∀ p ∈ P, p ∣ a := fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have ha0 : a ≠ 0 := by omega
  have hrad : radLt a z = ∏ p ∈ P, p := by
    unfold radLt; congr
  unfold SigmaG
  rw [hrad, s01_radLt_idem P hPprime z hPz]
  have hptn : 0 ≤ ptarget2 y U V w a := by
    unfold ptarget2
    split_ifs
    · exact hw0 _ (Nat.minFac_prime (by omega))
    · exact le_rfl
  have hmfp : a.minFac.Prime := Nat.minFac_prime (by omega)
  -- the counting step
  have hS0eq : a.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ U) = P.filter (fun p : ℕ => (p : ℝ) < Y) := by
    ext p
    simp only [Finset.mem_filter, hP]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 (hY ▸ hz)⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have hdef : defect y U a = ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < Y), (U - tt p) := by
    unfold defect
    rw [← hS0eq]
  have hnuS : ¬ defect y U a < U - V → U - V ≤ ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < Y), (U - tt p) := by
    intro hn
    rw [← hdef]; exact not_lt.1 hn
  have hm1 : ∀ p : ℕ, p.Prime → (y ^ V < p) → U - tt p ≤ (U - V) - w p := by
    intro p hp hVp
    by_cases hpY : (p : ℝ) < Y
    · have := hwmid p hp hVp hpY
      simp only [htt]; linarith
    · push Not at hpY
      have h1 := hwbig p hp hpY
      have h2 : U ≤ tt p := by
        simp only [htt]
        rw [le_div_iff₀ hL]
        have := Real.log_le_log hYpos hpY
        rw [hlogY] at this; exact this
      rw [h1]; linarith
  have hwc : ∀ p ∈ P, 0 ≤ (U - V) - w p := fun p hp => by linarith [hwle p (hPprime p hp)]
  by_cases hPe : P = ∅
  · -- no prime factor below z
    rw [hPe, Finset.prod_empty]
    have hL2 : Lam2 y z (U - V) w 1 = 0 := by
      unfold Lam2
      apply Finset.sum_eq_zero
      intro p1 hp1
      rw [Finset.mem_filter, mem_primesBelow] at hp1
      exact absurd (Nat.le_of_dvd one_pos hp1.2) (by have := hp1.1.1.two_le; omega)
    have hLA : LamA 1 (U - V) w = U - V := by unfold LamA; rw [ite_eq_left rfl]
    rw [hLA, hL2, sub_zero]
    have hmf : Y ≤ (a.minFac : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hmem : a.minFac ∈ P := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hmfp, Nat.minFac_dvd a, ha0⟩, lt_of_lt_of_le hlt hz⟩
      rw [hPe] at hmem; simp at hmem
    by_cases hUV : U - V ≤ 0
    · linarith
    · push Not at hUV
      have hnu : defect y U a < U - V := by
        by_contra hn
        have := hnuS hn
        rw [hPe] at this; simp at this; linarith
      unfold ptarget2
      rw [ite_eq_left hnu, hwbig a.minFac hmfp hmf]
  · -- P nonempty
    obtain ⟨p0, hp0⟩ := Finset.nonempty_of_ne_empty hPe
    set q1 := a.minFac with hq1
    have hq1P : q1 ∈ P := by
      refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hmfp, Nat.minFac_dvd a, ha0⟩, ?_⟩
      have : q1 ≤ p0 := Nat.minFac_le_of_dvd (hPprime p0 hp0).two_le (hPa p0 hp0)
      have h2 : (q1 : ℝ) ≤ p0 := by exact_mod_cast this
      linarith [hPz p0 hp0]
    have hmin : ∀ p ∈ P, q1 ≤ p := fun p hp => Nat.minFac_le_of_dvd (hPprime p hp).two_le (hPa p hp)
    -- Key lemma K
    have hK : ¬ defect y U a < U - V → w q1 ≤ ∑ p ∈ P.erase q1, ((U - V) - w p) := by
      intro hn
      have hnS := hnuS hn
      have hnn : 0 ≤ ∑ p ∈ P.erase q1, ((U - V) - w p) :=
        Finset.sum_nonneg (fun p hp => hwc p (Finset.mem_of_mem_erase hp))
      by_cases hwq : w q1 = 0
      · rw [hwq]; exact hnn
      · have hwq' : 0 < w q1 := lt_of_le_of_ne (hw0 q1 hmfp) (Ne.symm hwq)
        have hVq : y ^ V < (q1 : ℝ) := by
          by_contra hle
          push Not at hle
          exact hwq (hwsmall q1 hmfp hle)
        by_cases hq : (q1 : ℝ) < Y
        · have hq1S : q1 ∈ P.filter (fun p : ℕ => (p : ℝ) < Y) := Finset.mem_filter.2 ⟨hq1P, hq⟩
          rw [← Finset.add_sum_erase _ _ hq1S] at hnS
          have hwq2 := hwmid q1 hmfp hVq hq
          have hsub : ∑ p ∈ (P.filter (fun p : ℕ => (p : ℝ) < Y)).erase q1, (U - tt p) ≤
              ∑ p ∈ P.erase q1, ((U - V) - w p) := by
            calc _ ≤ ∑ p ∈ (P.filter (fun p : ℕ => (p : ℝ) < Y)).erase q1, ((U - V) - w p) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  have hpP := Finset.mem_filter.1 (Finset.mem_of_mem_erase hp)
                  have hpne := (Finset.mem_erase.1 hp).1
                  have hpq1 : q1 < p := lt_of_le_of_ne (hmin p hpP.1) (Ne.symm hpne)
                  have : (q1 : ℝ) < p := by exact_mod_cast hpq1
                  exact hm1 p (hPprime p hpP.1) (by linarith)
              _ ≤ _ := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro p hp
                    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp).1, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hp)).1⟩
                  · intro p hp _; exact hwc p (Finset.mem_of_mem_erase hp)
          simp only [htt] at hnS hwq2 hsub
          linarith
        · push Not at hq
          have h1 := hwbig q1 hmfp hq
          have : P.filter (fun p : ℕ => (p : ℝ) < Y) = ∅ := by
            apply Finset.filter_eq_empty_iff.2
            intro p hp
            have : (q1 : ℝ) ≤ p := by exact_mod_cast hmin p hp
            linarith
          rw [this] at hnS
          simp at hnS
          linarith
    have hmin' : q1 = a.minFac := rfl
    unfold ptarget2
    rw [← hmin']
    have hL2 := s01_Lam2 y z (U - V) w P hPprime hPz q1 hq1P hmin
    by_cases hc1 : P.card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
      have hxq : q1 = x := by rw [hx] at hq1P; simpa using hq1P
      have hPeq : P = {q1} := by rw [hx, hxq]
      have hprod : ∏ p ∈ P, p = q1 := by rw [hPeq]; simp
      have hLam2 : Lam2 y z (U - V) w (∏ p ∈ P, p) = 0 := by
        rw [hL2]
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_filter, hPeq, Finset.mem_singleton] at hp
        exact absurd hp.1 hp.2.1
      have hLA : LamA (∏ p ∈ P, p) (U - V) w = w q1 := by
        rw [hprod]; unfold LamA
        rw [ite_eq_right hmfp.one_lt.ne', ite_eq_left hmfp]
      rw [hLam2, hLA, sub_zero]
      by_cases hn : defect y U a < U - V
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn]
        have := hK hn
        rw [hPeq] at this
        simpa using this
    · have hc2 : 2 ≤ P.card := by
        have : 0 < P.card := Finset.card_pos.2 ⟨p0, hp0⟩
        omega
      have hLA : LamA (∏ p ∈ P, p) (U - V) w = 0 := by
        unfold LamA
        have hpf := s01_pf P hPprime
        have h1 : ∏ p ∈ P, p ≠ 1 := by
          intro h; rw [h] at hpf; simp at hpf; rw [← hpf] at hPe; exact hPe rfl
        have h2 : ¬ (∏ p ∈ P, p).Prime := by
          intro h
          rw [h.primeFactors] at hpf
          rw [← hpf] at hc2; simp at hc2
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [hLA, zero_sub]
      have := s01_core y z (U - V) w P hPprime hPz q1 hq1P hmin (fun p hp => hw0 p (hPprime p hp))
        (fun p hp => hwle p (hPprime p hp)) (defect y U a < U - V) hK
      exact this


end Shape
end B2Cons
end

namespace B2Cons
open Omega3
namespace Shape
open Finset Real Palprimes Palprimes.Greaves
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega ArithmeticFunction.Moebius
set_option maxHeartbeats 4000000 in
theorem pointwise2 (hS01 : ItemS01R2) (hS02 : ItemS02) (hS03 : ItemS03) (hS04 : ItemS04) (hS05 : ItemS05)
    (hS06 : ItemS06) (hS07 : ItemS07) (hS08 : ItemS08) (hS09 : ItemS09) (hS12 : ItemS12) (hS13 : ItemS13)
    (hS14 : ItemS14) (hS15 : ItemS15)
    (b : ℕ) (hb : 2 ≤ b) (B : BandData) (hB : BandOK B) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hallow : BandAllow B ε₀)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ a : ℕ, 2 ≤ a →
      ∑ n ∈ a.divisors, cSieve b B ε y n ≤ ptarget2 y UU mm (wy y) a := by
  classical
  set etas : List StepFn := [] :: B.etas with hetas_def
  have hetas : ∀ e ∈ etas, StepOK e := by
    intro e he
    rcases List.mem_cons.1 he with h | h
    · rw [h]; exact stepOK_nil
    · exact hB.2.2.2.2.1 e h
  have hmm : (0 : ℝ) < mm := by norm_num [mm]
  obtain ⟨C, x₁, hA1⟩ := hS09 b hb etas hetas
  set ε₈ : ℝ := min ε₀ (mm * ε / 4) with hε₈
  have hε₈0 : 0 < ε₈ := lt_min hε₀ (by positivity)
  obtain ⟨x₂, h8⟩ := hS08 b hb etas hetas mm ε₈ hmm hε₈0
  obtain ⟨cD, hcD⟩ : ∃ c : ℝ, c = (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ 84 := ⟨_, rfl⟩
  have hcD0 : 0 < cD := by rw [hcD]; positivity
  set X : ℝ := max (max x₁ x₂) 1 with hX
  have hX1 : 1 ≤ X := le_max_right _ _
  refine ⟨max 2 (X ^ (1 / cD)), fun y hy a ha => ?_⟩
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hyX : X ≤ y ^ cD := by
    have h1 : X ^ (1 / cD) ≤ y := le_trans (le_max_right _ _) hy
    have h2 : (X ^ (1 / cD)) ^ cD ≤ y ^ cD := Real.rpow_le_rpow (by positivity) h1 hcD0.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hcD0.ne', Real.rpow_one] at h2
  set z : ℝ := y ^ UU with hz
  obtain ⟨hw0, hwle, hwU, hwzero, hwlin, hDφ, hD4⟩ := hS05 y hy1
  set w : ℕ → ℝ := wy y with hw
  have ha1 : 1 ≤ a := by omega
  obtain ⟨hAsq, hAprimes, hAdvdP, hAdvda, hAidem, hdvd_iff⟩ := hS15 a z ha1
  set A : ℕ := radLt a z with hA
  have hA0 : A ≠ 0 := hAsq.ne_zero
  -- facts on `𝒟`
  have hDfacts := hS13 y hy1
  -- the per-δ Lemma 3 inequality
  have hLam : ∀ δ ∈ (Dset y z mm).filter (· ∣ A),
      LamA (radLt (A / δ) (Real.sqrt (y / δ))) (phiW W1 w δ) w ≤
        (1 + ε) * (phiW W1 w δ * (∑ d ∈ (A / δ).divisors, LamD b B y δ d) ^ 2) := by
    intro δ hδ
    rw [Finset.mem_filter] at hδ
    obtain ⟨hδD, hδA⟩ := hδ
    obtain ⟨hδsq, hδprimes, hδmin, hδlev⟩ := hDfacts δ hδD
    rw [← hcD] at hδlev
    have hδ0 : δ ≠ 0 := hδsq.ne_zero
    have hδpos : (0 : ℝ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ0
    have hφ0 : 0 ≤ phiW W1 w δ := (hDφ δ hδD).1
    -- the level `y/δ` is large
    have hyδX : X ≤ y / δ := le_trans hyX hδlev
    have hyδ1 : 1 ≤ y / δ := le_trans hX1 hyδX
    have hyδx₁ : x₁ ≤ y / δ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyδX
    have hyδx₂ : x₂ ≤ y / δ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyδX
    have hyδ_gt : 1 < y / δ := by
      have : (1 : ℝ) < y ^ cD := Real.one_lt_rpow hy1 hcD0
      linarith [hδlev]
    have hmem := etaOf_mem hS14 B hB y hy1 δ
    obtain ⟨hlam1, -, hsupp⟩ := hA1 (y / δ) hyδx₁ (etaOf B y δ) hmem
    have hM1 : 1 ≤ A / δ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hδA) (Nat.pos_of_ne_zero hδ0)
    have hlogyδ : 0 < Real.log (y / δ) := Real.log_pos hyδ_gt
    have hlogδ : Real.log δ = Real.log y - Real.log (y / δ) := by
      rw [Real.log_div hy0.ne' hδpos.ne']; ring
    have hlogyδ_le : Real.log (y / δ) ≤ Real.log y := by
      have : 0 ≤ Real.log δ := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hδ0)
      linarith
    refine le_trans (hS06 (Real.sqrt (y / δ)) (phiW W1 w δ) (1 + ε) w (LamD b B y δ) (A / δ) hφ0
      (by linarith) hlam1 (fun d hd => ⟨(hsupp d hd).1, (hsupp d hd).2.2⟩) ?_ hM1) (le_of_eq (by ring))
    -- the condition on primes `q < √(y/δ)`
    intro q hq hqz
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hq0 : (0 : ℝ) < q := by linarith
    have hlogq : 0 < Real.log q := Real.log_pos hq1
    have hsq : (q : ℝ) ^ 2 * δ < y := by
      have h1 : (q : ℝ) ^ 2 < y / δ := by
        have := Real.sqrt_nonneg (y / δ)
        have h2 : (q : ℝ) ^ 2 < Real.sqrt (y / δ) ^ 2 := by gcongr
        rwa [Real.sq_sqrt (by linarith)] at h2
      rwa [lt_div_iff₀ hδpos] at h1
    have hlq : 2 * Real.log q < Real.log (y / δ) := by
      have h1 : (q : ℝ) ^ 2 < y / δ := by rw [lt_div_iff₀ hδpos]; exact hsq
      have := Real.log_lt_log (by positivity) h1
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hK0 : 0 ≤ (1 + ε) * phiW W1 w δ * (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by positivity
    by_cases hwq : w q = 0
    · rw [hwq]; exact hK0
    have hwq0 : 0 < w q := lt_of_le_of_ne (hw0 q) (Ne.symm hwq)
    -- `t = log q / log y > m`
    set t : ℝ := Real.log q / Real.log y with ht
    have htm : mm < t := by
      by_contra hle
      push Not at hle
      have hqm : (q : ℝ) ≤ y ^ mm := by
        have h1 : Real.log q ≤ mm * Real.log y := by rw [ht, div_le_iff₀ hlogy] at hle; linarith
        rw [Real.rpow_def_of_pos hy0, ← Real.exp_log hq0]
        exact Real.exp_le_exp.2 (by linarith)
      exact hwq (hwzero q hq hqm)
    have hqlow : (y / δ) ^ mm ≤ (q : ℝ) := by
      have h1 : mm * Real.log (y / δ) ≤ Real.log q := by
        have : mm * Real.log y < Real.log q := by rw [ht, lt_div_iff₀ hlogy] at htm; linarith
        nlinarith
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log hq0]
      exact Real.exp_le_exp.2 (by linarith)
    -- `u = log q / log √(y/δ)`
    have hu : Real.log q / Real.log (Real.sqrt (y / δ)) = 2 * Real.log q / Real.log (y / δ) := by
      rw [Real.log_sqrt (by linarith)]; field_simp
    have hS8 : |LamD b B y δ 1 + LamD b B y δ q - gEta (etaOf B y δ) (2 * Real.log q / Real.log (y / δ))| ≤ ε₈ := by
      have := h8 (y / δ) hyδx₂ (etaOf B y δ) hmem q hq hqlow hqz
      rw [hu] at this; exact this
    have hwq' : w q = Wf t := by simp only [hw, wy, ht]
    by_cases hband : ∃ i, inBand B y i δ
    · -- band prime
      obtain ⟨i, hi⟩ := hband
      obtain ⟨heta, -, -, -, hxi, hxi1, hφ⟩ := hS14 B hB y hy1 i δ hi
      set x : ℝ := Real.log δ / Real.log y with hx
      have hi_lt : i < B.etas.length := hi.2.1
      have key : 2 * t - (1 - x) = (2 * Real.log q - Real.log (y / δ)) / Real.log y := by
        rw [ht, hx, hlogδ]; field_simp; ring
      have h2t : 2 * t < 1 - x := by
        have : (2 * Real.log q - Real.log (y / δ)) / Real.log y < 0 := div_neg_of_neg_of_pos (by linarith) hlogy
        linarith
      obtain ⟨hgpos, hWt⟩ := hallow i hi_lt x t hxi hxi1 htm h2t
      have hux : 2 * Real.log q / Real.log (y / δ) = 2 * t / (1 - x) := by
        have h1x : (1 - x) * Real.log y = Real.log (y / δ) := by
          rw [hx, sub_mul, div_mul_cancel₀ _ hlogy.ne', one_mul, hlogδ]; ring
        rw [ht, ← h1x]; field_simp
      rw [hux, heta] at hS8
      set g := gEta (B.etas.getD i []) (2 * t / (1 - x)) with hg
      have hε8 : ε₈ ≤ ε₀ := min_le_left _ _
      have hlow : g - ε₀ ≤ LamD b B y δ 1 + LamD b B y δ q := by
        have := (abs_le.1 hS8).1; linarith
      have hsq2 : (g - ε₀) ^ 2 ≤ (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by
        have h0 : 0 ≤ g - ε₀ := by linarith
        nlinarith
      rw [hwq']
      have hUx : 0 ≤ UU - x := by rw [← hφ]; exact hφ0
      calc Wf t ≤ (1 - ε₀) * (UU - x) * (g - ε₀) ^ 2 := hWt
        _ ≤ (UU - x) * (g - ε₀) ^ 2 := by
            have : 0 ≤ (UU - x) * (g - ε₀) ^ 2 := by positivity
            nlinarith
        _ ≤ (UU - x) * (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by gcongr
        _ ≤ (1 + ε) * phiW W1 w δ * (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by
            rw [hφ]
            have : 0 ≤ (UU - x) * (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by positivity
            nlinarith
    · -- Greaves' weights (outside the bands)
      have h7 := hS07 B hB y δ q hy1 hδD hband hq hsq
      rw [etaOf_nonband B y δ hband, gEta_nil] at hS8
      set u : ℝ := 2 * Real.log q / Real.log (y / δ) with hu_def
      have hu2 : 2 * mm ≤ u := by
        have h1 : mm * Real.log y < Real.log q := by rw [ht, lt_div_iff₀ hlogy] at htm; linarith
        rw [hu_def, le_div_iff₀ hlogyδ]; nlinarith
      have hε8 : ε₈ ≤ mm * ε / 4 := min_le_right _ _
      have hlow : u * (1 - ε / 8) ≤ LamD b B y δ 1 + LamD b B y δ q := by
        have := (abs_le.1 hS8).1
        have : mm * ε / 4 ≤ u * ε / 8 := by nlinarith
        nlinarith
      have hlow0 : 0 ≤ u * (1 - ε / 8) := by
        have : 0 ≤ u := by linarith
        have : 0 ≤ 1 - ε / 8 := by linarith
        positivity
      have hsq2 : (u * (1 - ε / 8)) ^ 2 ≤ (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by nlinarith
      have hfac : 1 ≤ (1 + ε) * (1 - ε / 8) ^ 2 := by
        have e1 : (1 + ε) * (1 - ε / 8) ^ 2 - 1 = ε * (3 / 4 - 15 * ε / 64 + ε ^ 2 / 64) := by ring
        have e2 : 0 < 3 / 4 - 15 * ε / 64 + ε ^ 2 / 64 := by nlinarith [sq_nonneg ε]
        have := mul_pos hε e2
        linarith
      calc w q ≤ phiW W1 w δ * u ^ 2 := h7
        _ ≤ phiW W1 w δ * ((1 + ε) * (1 - ε / 8) ^ 2 * u ^ 2) := by
            have : 0 ≤ u ^ 2 := sq_nonneg u
            have : u ^ 2 ≤ (1 + ε) * (1 - ε / 8) ^ 2 * u ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left this hφ0
        _ = (1 + ε) * phiW W1 w δ * (u * (1 - ε / 8)) ^ 2 := by ring
        _ ≤ (1 + ε) * phiW W1 w δ * (LamD b B y δ 1 + LamD b B y δ q) ^ 2 := by
            have : 0 ≤ (1 + ε) * phiW W1 w δ := by positivity
            exact mul_le_mul_of_nonneg_left hsq2 this
  -- the chain
  have hexp := hS12 b B ε y a hb hy1 ha1
  have hsumLam : ∑ δ ∈ (Dset y z mm).filter (· ∣ A),
      LamA (radLt (A / δ) (Real.sqrt (y / δ))) (phiW W1 w δ) w ≤
        (1 + ε) * ∑ δ ∈ (Dset y z mm).filter (· ∣ A), phiW W1 w δ * (∑ d ∈ (A / δ).divisors, LamD b B y δ d) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hLam
  have hz_le : z ≤ y := by
    rw [hz]; calc y ^ UU ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num [UU])
      _ = y := Real.rpow_one y
  have hprimesA : ∀ p ∈ A.primeFactors, (p : ℝ) < z := fun p hp => (hAprimes p hp).1
  have h4 := hS04 y z mm W1 w A hmm hy1 hAsq hprimesA hw0 (fun δ hδ _ => hDφ δ hδ)
  have h3 := hS03 y z mm W1 w A hmm hy1 hAsq hprimesA hw0 hD4
  have h2 := hS02 y z mm W1 w A hmm (by norm_num [mm]) hy1 hz_le hAsq hprimesA
  have h1 := hS01 y UU mm z w a hy1 (by norm_num [UU]) (by norm_num [UU]) hmm.le le_rfl ha (fun p _ => hw0 p) (fun p hp => by have := hwle p hp; norm_num [W1, UU, mm] at this ⊢; linarith)
    (fun p hp hpU => by rw [hwU p hp hpU]; norm_num [W1, UU, mm]) hwzero hwlin
  have hW1 : UU - mm = W1 := by norm_num [UU, mm, W1]
  rw [hW1] at h1
  -- `SigmaG y z W1 w A` is `SigmaG y z W1 w (radLt a z)`
  calc ∑ n ∈ a.divisors, cSieve b B ε y n
      = Sig1 y z mm W1 w A - (1 + ε) * ∑ δ ∈ (Dset y z mm).filter (· ∣ A),
          phiW W1 w δ * (∑ d ∈ (A / δ).divisors, LamD b B y δ d) ^ 2 := hexp
    _ ≤ Sig1 y z mm W1 w A - ∑ δ ∈ (Dset y z mm).filter (· ∣ A),
          LamA (radLt (A / δ) (Real.sqrt (y / δ))) (phiW W1 w δ) w := by linarith
    _ ≤ Sig1 y z mm W1 w A + Sig2 y z mm W1 w A + Sig3 y z mm W1 w A := by linarith
    _ ≤ Sig1 y z mm W1 w A + Sig2 y z mm W1 w A + Sig3 y z mm W1 w A + Sig4 y z mm W1 w A := by linarith
    _ = SigmaG y z W1 w A := h2.symm
    _ ≤ ptarget2 y UU mm w a := h1

/-- `A_d = Σ_{n ∈ S, d ∣ n} a(n)`: the weighted count of the multiples of `d`. -/
noncomputable def Ad (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S, if d ∣ n then a n else 0

/-- The primes `p` with `y^m < p ≤ y^U` (the square range of the Omega3 sieve, `x^{c₀} < p ≤ x^{c₁}`). -/
noncomputable def Pset (y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y ^ UU⌋₊).filter (fun p : ℕ => p.Prime ∧ y ^ mm < (p : ℝ))

/-- The square sum `Σ_{y^m < p ≤ y^U} A_{p²}`. -/
noncomputable def sqSum (S : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ Pset y, Ad S a (p ^ 2)

/-- The good elements: shape condition, every prime factor above `y^m`, no square of a prime below `y^U`. -/
def IsGood2 (y : ℝ) (n : ℕ) : Prop := defect y UU n < UU - mm ∧ (∀ p ∈ n.primeFactors, y ^ mm < (p : ℝ)) ∧
  ∀ p : ℕ, p.Prime → (p : ℝ) < y ^ UU → ¬ p ^ 2 ∣ n

/-- The weighted count of the good elements. -/
noncomputable def goodSum2 (S : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  open Classical in ∑ n ∈ S, if IsGood2 y n then a n else 0

/-- `R_d = A_d − X·γ(d)/d` with the density `γ(d) = rhoB b d = 1[(d, b³ − b) = 1]`. -/
noncomputable def RdB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  Ad S a d - X * rhoB b d / d

/-- The remainder sum `Σ_{d ≤ D, d squarefree, (d, b³ − b) = 1} 3^{ω(d)} |R_d|`. -/
noncomputable def levelSumB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (bigB b)), (3 : ℝ) ^ ω d * |RdB b S a X d|

def Item_AbsCountR2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ),
    (∀ n ∈ S, 2 ≤ n ∧ Nat.Coprime n (bigB b)) → (∀ n, 0 ≤ a n) → 0 ≤ X →
      c * X / Real.log y - K * levelSumB b S a X ⌊y⌋₊ - sqSum S a y ≤ goodSum2 S a y

/-- **Stage 1, conditional form**: the abstract count in every base from the sequence-free items of Omega3 only. -/
def Item_AbsCountR2_of_items : Prop :=
  ItemS01R2 → ItemS02 → ItemS03 → ItemS04 → ItemS05 → ItemS06 → ItemS07 → ItemS08 → ItemS09 → ItemS10 →
    ItemS11 → ItemS12 → ItemS13 → ItemS14 → ItemS15 →
    ItemM01 → ItemM02 → ItemM03 → ItemM04 → ItemM05 → ItemM06 → ItemM07 → ItemM08 → ItemM09 → ItemM10 →
    ItemM11 → ItemM12 → ItemM13 → Item_AbsCountR2

theorem rhoB_of_not_coprime (b d : ℕ) (hd : ¬ Nat.Coprime d (bigB b)) : rhoB b d = 0 := by
  unfold rhoB
  rw [ite_eq_right hd]

theorem Ad_of_not_coprimeB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (hS : ∀ n ∈ S, Nat.Coprime n (bigB b)) (d : ℕ)
    (hd : ¬ Nat.Coprime d (bigB b)) : Ad S a d = 0 := by
  unfold Ad
  apply Finset.sum_eq_zero
  intro n hn
  rw [ite_eq_right]
  intro hdn
  exact hd (Nat.Coprime.coprime_dvd_left hdn (hS n hn))

theorem RdB_of_not_coprime (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (hS : ∀ n ∈ S, Nat.Coprime n (bigB b))
    (d : ℕ) (hd : ¬ Nat.Coprime d (bigB b)) : RdB b S a X d = 0 := by
  unfold RdB
  rw [Ad_of_not_coprimeB b S a hS d hd, rhoB_of_not_coprime b d hd]
  ring

set_option maxHeartbeats 4000000 in
/-- **Stage 1, conditional form.** The abstract count in every base `b ≥ 2` from the sequence-free items of Omega3. -/
theorem item_AbsCountR2_of_items : Item_AbsCountR2_of_items := by
  intro hS01 hS02 hS03 hS04 hS05 hS06 hS07 hS08 hS09 hS10 hS11 hS12 hS13 hS14 hS15
    hM01 hM02 hM03 hM04 hM05 hM06 hM07 hM08 hM09 hM10 hM11 hM12 hM13 b hb
  classical
  -- the band data
  obtain ⟨B, ε₀, hε₀, hB, hallow, hcEta, hcost⟩ := hS10
  obtain ⟨ε, hε, hε1, cM, hcM, yM, hMT⟩ :=
    mainterm_lower hS05 hS13 hS14 hM01 hM02 hM03 hM04 hM05 hM06 hM07 hM08 hM09 hM10 hM11 hM12 hM13 b hb B hB
      hcEta hcost
  obtain ⟨yP, hP⟩ := pointwise2 hS01 hS02 hS03 hS04 hS05 hS06 hS07 hS08 hS09 hS12 hS13 hS14 hS15 b hb B hB ε₀ hε₀
    hallow ε hε hε1
  have hetas : ∀ e ∈ ([] :: B.etas), StepOK e := by
    intro e he
    rcases List.mem_cons.1 he with h | h
    · rw [h]; exact stepOK_nil
    · exact hB.2.2.2.2.1 e h
  obtain ⟨K, yK, hK⟩ := hS11 b hb B hB (hS09 b hb _ hetas) ε hε.le hε1
  set Kp : ℝ := max K 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hW1 : (0 : ℝ) < W1 := by norm_num [W1]
  refine ⟨cM / W1, div_pos hcM hW1, Kp / W1, div_nonneg hKp0 hW1.le, max (max yM yP) (max yK 2), ?_⟩
  intro y hy S a X hS ha hX
  have hyM : yM ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyP : yP ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyK : yK ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy2 : 2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy1 : 1 < y := by linarith
  have hSB : ∀ n ∈ S, Nat.Coprime n (bigB b) := fun n hn => (hS n hn).2
  obtain ⟨hw0, hwle, hwU, hwzero, hwlin, -, -⟩ := hS05 y hy1
  -- notation
  set c := cSieve b B ε y with hcdef
  set DP := (primorialLt (y ^ UU)).divisors with hDP
  set w := wy y with hw
  set tgt : ℕ → ℝ := ptarget2 y UU mm w with htgt
  -- (P) lower bound of the sieve sum
  have hpt : ∀ n ∈ S, a n * (∑ d ∈ n.divisors, c d) ≤ a n * tgt n := by
    intro n hn
    obtain ⟨hn2, -⟩ := hS n hn
    exact mul_le_mul_of_nonneg_left (hP y hyP n hn2) (ha n)
  have hsupp : ∀ d, c d ≠ 0 → d ∈ DP ∧ Squarefree d ∧ 1 ≤ d ∧ (d : ℝ) ≤ y := by
    intro d hd
    obtain ⟨⟨hsq, h1, hy', hdvd⟩, -⟩ := hK y hyK d hd
    refine ⟨?_, hsq, h1, hy'⟩
    rw [hDP, Nat.mem_divisors]
    refine ⟨hdvd, ?_⟩
    unfold primorialLt; exact Finset.prod_ne_zero_iff.2 (fun p hp => ((mem_primesBelow _ p).1 hp).1.ne_zero)
  have hdiv_eq : ∀ n ∈ S, a n * (∑ d ∈ n.divisors, c d) =
      a n * ∑ d ∈ DP, (if d ∣ n then c d else 0) := by
    intro n hn
    have h0 : n ≠ 0 := by have := (hS n hn).1; omega
    congr 1
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Nat.mem_divisors.2 ⟨hd.2, h0⟩
    · intro d hd
      rw [Finset.mem_sdiff, Finset.mem_filter] at hd
      by_contra hcd
      exact hd.2 ⟨(hsupp d hcd).1, (Nat.mem_divisors.1 hd.1).1⟩
    · intro d _; rfl
  have hexch : ∑ n ∈ S, a n * (∑ d ∈ n.divisors, c d) = ∑ d ∈ DP, c d * Ad S a d := by
    rw [Finset.sum_congr rfl hdiv_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    unfold Ad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have hsplit : ∑ d ∈ DP, c d * Ad S a d = X * MTs b B ε y + ∑ d ∈ DP, c d * RdB b S a X d := by
    unfold MTs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    unfold RdB; ring
  have hrem : -(Kp * levelSumB b S a X ⌊y⌋₊) ≤ ∑ d ∈ DP, c d * RdB b S a X d := by
    have h1 : |∑ d ∈ DP, c d * RdB b S a X d| ≤
        ∑ d ∈ DP.filter (fun d => c d ≠ 0 ∧ Nat.Coprime d (bigB b)), Kp * ((3 : ℝ) ^ ω d * |RdB b S a X d|) := by
      rw [Finset.sum_filter]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d _ => ?_))
      split_ifs with hcd
      · rw [abs_mul]
        have := (hK y hyK d hcd.1).2
        have hK' : |c d| ≤ Kp * 3 ^ ω d := le_trans this (by gcongr; exact le_max_left _ _)
        calc |c d| * |RdB b S a X d| ≤ Kp * 3 ^ ω d * |RdB b S a X d| := by gcongr
          _ = _ := by ring
      · rw [not_and_or] at hcd
        rcases hcd with hcd | hcd
        · push Not at hcd; rw [hcd]; simp
        · rw [RdB_of_not_coprime b S a X hSB d hcd]; simp
    have h2 : ∑ d ∈ DP.filter (fun d => c d ≠ 0 ∧ Nat.Coprime d (bigB b)), Kp * ((3 : ℝ) ^ ω d * |RdB b S a X d|) ≤
        Kp * levelSumB b S a X ⌊y⌋₊ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hKp0
      unfold levelSumB
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Finset.mem_filter] at hd
        obtain ⟨-, hsq, h1, hy'⟩ := hsupp d hd.2.1
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h1, Nat.le_floor hy'⟩, hsq, hd.2.2⟩
      · intro d _ _; positivity
    have := neg_abs_le (∑ d ∈ DP, c d * RdB b S a X d)
    linarith
  -- (U) upper bound of the sieve sum
  have hwminFac : ∀ n : ℕ, 2 ≤ n → 0 < w n.minFac → y ^ mm < (n.minFac : ℝ) := by
    intro n hn hpos
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    by_contra hle
    push Not at hle
    have := hwzero _ hp hle
    rw [hw] at hpos
    linarith
  have hup : ∀ n ∈ S, a n * tgt n ≤
      W1 * ((if IsGood2 y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by
    intro n hn
    have ha0 := ha n
    have hsum0 : 0 ≤ ∑ p ∈ Pset y, (if p ^ 2 ∣ n then a n else 0) :=
      Finset.sum_nonneg (fun p _ => by split_ifs <;> first | exact ha0 | exact le_rfl)
    have hg0 : 0 ≤ (if IsGood2 y n then a n else 0) := by split_ifs <;> first | exact ha0 | exact le_rfl
    have hrhs0 : 0 ≤ W1 * ((if IsGood2 y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) :=
      mul_nonneg hW1.le (add_nonneg hg0 hsum0)
    obtain ⟨hn2, -⟩ := hS n hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have htgt_le : tgt n ≤ W1 := by
      rw [htgt]; unfold ptarget2; split_ifs
      · exact hwle _ hp
      · norm_num [W1]
    by_cases hnu : defect y UU n < UU - mm
    · have htn : tgt n = w n.minFac := by rw [htgt]; unfold ptarget2; rw [ite_eq_left hnu]
      by_cases hwpos : 0 < w n.minFac
      · have hbig := hwminFac n hn2 hwpos
        by_cases hbad : ∃ p ∈ Pset y, p ^ 2 ∣ n
        · obtain ⟨p, hpP, hpn⟩ := hbad
          have hsingle : a n ≤ ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0 := by
            have := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ n then a n else 0)
              (fun q _ => by split_ifs <;> first | exact ha0 | exact le_rfl) hpP
            simpa [hpn] using this
          calc a n * tgt n ≤ a n * W1 := mul_le_mul_of_nonneg_left htgt_le ha0
            _ ≤ W1 * ((if IsGood2 y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by
                nlinarith
        · push Not at hbad
          have hallbig : ∀ p ∈ n.primeFactors, y ^ mm < (p : ℝ) := by
            intro p hp'
            have : n.minFac ≤ p := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp').two_le
              (Nat.dvd_of_mem_primeFactors hp')
            have : (n.minFac : ℝ) ≤ p := by exact_mod_cast this
            linarith
          have hsq : ∀ p : ℕ, p.Prime → y ^ mm < p → (p : ℝ) < y ^ UU → ¬ p ^ 2 ∣ n := by
            intro p hpp h1 h2 hdvd
            apply hbad p _ hdvd
            unfold Pset
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hpp.one_lt.le, Nat.le_floor h2.le⟩, hpp, h1⟩
          have hgoodn : IsGood2 y n := by
            refine ⟨hnu, hallbig, fun p hpp h2 hdvd => ?_⟩
            have hpn : p ∈ n.primeFactors :=
              Nat.mem_primeFactors.2 ⟨hpp, dvd_trans (dvd_pow_self p two_ne_zero) hdvd, by omega⟩
            exact hsq p hpp (hallbig p hpn) h2 hdvd
          rw [ite_eq_left hgoodn]
          calc a n * tgt n ≤ a n * W1 := mul_le_mul_of_nonneg_left htgt_le ha0
            _ ≤ W1 * (a n + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by nlinarith
      · push Not at hwpos
        have : tgt n ≤ 0 := by rw [htn]; exact hwpos
        have : a n * tgt n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 this
        linarith
    · have htn : tgt n = 0 := by rw [htgt]; unfold ptarget2; rw [ite_eq_right hnu]
      rw [htn, mul_zero]; exact hrhs0
  -- summing (U)
  have hUsum : ∑ n ∈ S, a n * tgt n ≤ W1 * (goodSum2 S a y + sqSum S a y) := by
    refine le_trans (Finset.sum_le_sum hup) (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := S)]
    rfl
  -- assembling
  have hlowS : X * MTs b B ε y - Kp * levelSumB b S a X ⌊y⌋₊ ≤ ∑ n ∈ S, a n * tgt n := by
    have := Finset.sum_le_sum hpt
    rw [hexch, hsplit] at this
    linarith
  have hMTy := hMT y hyM
  have hXMT : X * (cM / Real.log y) ≤ X * MTs b B ε y := mul_le_mul_of_nonneg_left hMTy hX
  have key : (X * (cM / Real.log y) - Kp * levelSumB b S a X ⌊y⌋₊) / W1 ≤ goodSum2 S a y + sqSum S a y := by
    rw [div_le_iff₀ hW1]
    linarith
  have e : cM / W1 * X / Real.log y - Kp / W1 * levelSumB b S a X ⌊y⌋₊ =
      (X * (cM / Real.log y) - Kp * levelSumB b S a X ⌊y⌋₊) / W1 := by ring
  linarith


/-- The shape sieve for an abstract weighted set, no hypotheses. -/
theorem item_AbsCountR2 : Item_AbsCountR2 := item_AbsCountR2_of_items itemS01R2 itemS02 itemS03 itemS04 itemS05 itemS06 itemS07 itemS08 itemS09 itemS10 itemS11 itemS12 itemS13 itemS14 itemS15 itemM01 itemM02 itemM03 itemM04 itemM05 itemM06 itemM07 itemM08 itemM09 itemM10 itemM11 itemM12 itemM13
end Shape
end B2Cons

namespace B2Cons
open Omega3
namespace Shape
open Finset Real Palprimes Palprimes.Greaves
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

/-- Every divisor `d > 1` of `n` is larger than `y^((Ω(d) - 1) U + V)`, `U = 83/85`, `V = 1/85`. -/
def GoodDiv (y : ℝ) (n : ℕ) : Prop := ∀ d : ℕ, d ∣ n → 1 < d → y ^ (((Ω d : ℝ) - 1) * UU + mm) < (d : ℝ)

theorem goodDiv_of_isGood2 (y : ℝ) (hy : 1 < y) (n : ℕ) (hn : n ≠ 0) (h : IsGood2 y n) : GoodDiv y n := by
  classical
  obtain ⟨hdef, -, hsq⟩ := h
  intro d hd hd1
  have hL : 0 < Real.log y := Real.log_pos hy
  have hd0 : d ≠ 0 := by omega
  have hlog : Real.log d = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]; rfl
  have hOm : (Ω d : ℝ) = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    unfold Finsupp.sum
    push_cast; rfl
  have key : (Ω d : ℝ) * UU - Real.log d / Real.log y ≤ defect y UU n := by
    rw [hOm, hlog, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hsub : d.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ UU) ⊆ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ UU) :=
      Finset.filter_subset_filter _ (Nat.primeFactors_mono hd hn)
    have hlt : ∀ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ UU), 0 ≤ UU - Real.log p / Real.log y := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp1).pos
      have : Real.log p ≤ UU * Real.log y := by
        rw [← Real.log_rpow (by linarith)]; exact Real.log_le_log hp0 hp2.le
      have : Real.log p / Real.log y ≤ UU := by rw [div_le_iff₀ hL]; exact this
      linarith
    calc ∑ p ∈ d.primeFactors, ((d.factorization p : ℝ) * UU - (d.factorization p : ℝ) * Real.log p / Real.log y)
        ≤ ∑ p ∈ d.primeFactors, (if (p : ℝ) < y ^ UU then UU - Real.log p / Real.log y else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          split_ifs with hpy
          · have hf : d.factorization p = 1 := by
              have h1 : 1 ≤ d.factorization p := (hpp.dvd_iff_one_le_factorization hd0).1 hpd
              have h2 : ¬ 2 ≤ d.factorization p := fun h2 =>
                hsq p hpp hpy (dvd_trans ((hpp.pow_dvd_iff_le_factorization hd0).2 h2) hd)
              omega
            rw [hf]; simp
          · push Not at hpy
            have hlp : UU * Real.log y ≤ Real.log p := by
              rw [← Real.log_rpow (by linarith)]
              exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpy
            have : UU ≤ Real.log p / Real.log y := by rw [le_div_iff₀ hL]; exact hlp
            have hf0 : (0 : ℝ) ≤ d.factorization p := by positivity
            rw [mul_div_assoc]
            nlinarith
      _ = ∑ p ∈ d.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ UU), (UU - Real.log p / Real.log y) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ UU), (UU - Real.log p / Real.log y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hlt p hp)
      _ = defect y UU n := by unfold defect; congr!
  have hfin : ((Ω d : ℝ) - 1) * UU + mm < Real.log d / Real.log y := by
    nlinarith
  rw [lt_div_iff₀ hL, ← Real.log_rpow (by linarith)] at hfin
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) _) (by exact_mod_cast (by omega : 0 < d))).1 hfin

end Shape
end B2Cons

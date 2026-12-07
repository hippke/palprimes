import B2Level.Statements

namespace B2Level.L04
open Finset

/-- The `A`-part of `ellN` at `k`, in real numbers (before dividing by 10¹⁰ is absorbed). -/
noncomputable def cA (z : List ℤ) (f : Fn) (d l : ℕ) : ℝ :=
  ((if inD z l && inD z (l + d) then f.a.getD l 0 else 0 : ℕ) : ℝ) / 10 ^ 10

/-- The `B`-part of `ellN` at `k`, in real numbers. -/
noncomputable def cB (z : List ℤ) (f : Fn) (d k : ℕ) : ℝ :=
  ((if decide (d ≤ k) && inD z k && inD z (k - d) then f.s ^ 2 * 10 ^ 14 / (4 * f.a.getD (k - d) 0) + 1 else 0 : ℕ) : ℝ) / 10 ^ 10

lemma cA_nonneg (z : List ℤ) (f : Fn) (d l : ℕ) : 0 ≤ cA z f d l := by
  unfold cA; positivity

lemma cB_nonneg (z : List ℤ) (f : Fn) (d k : ℕ) : 0 ≤ cB z f d k := by
  unfold cB; positivity

lemma ellN_split (z : List ℤ) (f : Fn) (d k : ℕ) :
    (ellN z f d k : ℝ) / 10 ^ 10 = cA z f d k + cB z f d k := by
  unfold ellN cA cB
  rw [Nat.cast_add, add_div]

/-- AM-GM for one pair, in real numbers. -/
lemma amgm_real (S A B p q : ℝ) (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : S ^ 2 ≤ 4 * A * B) : S * Real.sqrt (p * q) ≤ A * q + B * p := by
  have hr : 0 ≤ S * Real.sqrt (p * q) := mul_nonneg hS (Real.sqrt_nonneg _)
  have hY : 0 ≤ A * q + B * p := by positivity
  have hr2 : (S * Real.sqrt (p * q)) ^ 2 = S ^ 2 * (p * q) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
  have hsq : (S * Real.sqrt (p * q)) ^ 2 ≤ (A * q + B * p) ^ 2 := by
    rw [hr2]
    have h1 : S ^ 2 * (p * q) ≤ 4 * A * B * (p * q) := mul_le_mul_of_nonneg_right h (mul_nonneg hp hq)
    nlinarith [sq_nonneg (A * q - B * p)]
  nlinarith [hsq, hr, hY]

/-- The natural-number part of the AM-GM bound: `(s/1000)² ≤ 4 (a/10¹⁰)(b/10¹⁰)`. -/
lemma amgm_nat (s a b : ℕ) (hb : s ^ 2 * 10 ^ 14 ≤ 4 * a * b) :
    ((s : ℝ) / 1000) ^ 2 ≤ 4 * ((a : ℝ) / 10 ^ 10) * ((b : ℝ) / 10 ^ 10) := by
  have hR : (s : ℝ) ^ 2 * 10 ^ 14 ≤ 4 * (a : ℝ) * (b : ℝ) := by exact_mod_cast hb
  have e : 4 * ((a : ℝ) / 10 ^ 10) * ((b : ℝ) / 10 ^ 10) - ((s : ℝ) / 1000) ^ 2
      = (4 * (a : ℝ) * (b : ℝ) - (s : ℝ) ^ 2 * 10 ^ 14) / 10 ^ 20 := by ring
  have : 0 ≤ (4 * (a : ℝ) * (b : ℝ) - (s : ℝ) ^ 2 * 10 ^ 14) / 10 ^ 20 :=
    div_nonneg (by linarith) (by norm_num)
  linarith

lemma posOK_a (z : List ℤ) (f : Fn) (d l : ℕ) (hpos : posOK z f d = true) (hl : l < 11)
    (h : (inD z l && inD z (l + d)) = true) : 0 < f.a.getD l 0 := by
  unfold posOK at hpos
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hpos
  have := hpos.2 l hl
  simp [h] at this
  exact this

/-- One pair `(l, k = l + d)`: `S √(p q) ≤ A_l q + B_k p`. -/
lemma pair_bound (z : List ℤ) (f : Fn) (d l k : ℕ) (hk : l + d = k) (hl : l < 11)
    (hpos : posOK z f d = true) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hK : inD z k = false → p = 0) (hL : inD z l = false → q = 0) :
    ((f.s : ℝ) / 1000) * Real.sqrt (p * q) ≤ cA z f d l * q + cB z f d k * p := by
  subst hk
  have hS : (0 : ℝ) ≤ (f.s : ℝ) / 1000 := by positivity
  have hA0 := cA_nonneg z f d l
  have hB0 := cB_nonneg z f d (l + d)
  by_cases hboth : inD z l = true ∧ inD z (l + d) = true
  · obtain ⟨h1, h2⟩ := hboth
    have hc : (inD z l && inD z (l + d)) = true := by simp [h1, h2]
    have ha : 0 < f.a.getD l 0 := posOK_a z f d l hpos hl hc
    have hcA : cA z f d l = (f.a.getD l 0 : ℝ) / 10 ^ 10 := by
      unfold cA; rw [ite_eq_left hc]
    have hcond : (decide (d ≤ l + d) && inD z (l + d) && inD z (l + d - d)) = true := by
      simp [h1, h2]
    have hcB : cB z f d (l + d) = ((f.s ^ 2 * 10 ^ 14 / (4 * f.a.getD l 0) + 1 : ℕ) : ℝ) / 10 ^ 10 := by
      unfold cB
      rw [ite_eq_left hcond, Nat.add_sub_cancel]
    have hb : f.s ^ 2 * 10 ^ 14 ≤ 4 * f.a.getD l 0 * (f.s ^ 2 * 10 ^ 14 / (4 * f.a.getD l 0) + 1) :=
      le_of_lt (Nat.lt_mul_div_succ _ (by omega))
    have hS2 := amgm_nat f.s (f.a.getD l 0) (f.s ^ 2 * 10 ^ 14 / (4 * f.a.getD l 0) + 1) hb
    rw [hcA, hcB]
    exact amgm_real _ _ _ p q hS (by positivity) (by positivity) hp hq hS2
  · have hz : p = 0 ∨ q = 0 := by
      cases h1 : inD z l <;> cases h2 : inD z (l + d)
      · exact Or.inr (hL h1)
      · exact Or.inr (hL h1)
      · exact Or.inl (hK h2)
      · exact absurd ⟨h1, h2⟩ hboth
    have hpq : p * q = 0 := by
      rcases hz with h | h <;> simp [h]
    rw [hpq, Real.sqrt_zero, mul_zero]
    exact add_nonneg (mul_nonneg hA0 hq) (mul_nonneg hB0 hp)

/-- Counting: at most one `i : Fin 11` has `m = i`. -/
lemma fin15_ite_eq (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ i : Fin 11, (if m = (i : ℕ) then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin 11 => m = (i : ℕ))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have h1 : ((Finset.univ.filter (fun i : Fin 11 => m = (i : ℕ))).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith

/-- Counting: at most one `i : Fin 11` has `i + e = m`. -/
lemma fin15_ite_add (e m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ i : Fin 11, (if (i : ℕ) + e = m then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin 11 => (i : ℕ) + e = m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have h1 : ((Finset.univ.filter (fun i : Fin 11 => (i : ℕ) + e = m)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith

end B2Level.L04

open B2Level.L04 in
theorem B2Level.itemL04 : B2Level.ItemL04 := by
  intro z f d β _hd hProb hSupp hpos
  have hβ0 : ∀ k, 0 ≤ β k := hProb.1
  have hSupp' : ∀ k : Fin 11, inD z (k : ℕ) = false → β k = 0 := hSupp
  -- termwise bound
  have term : ∀ k l : Fin 11,
      (f.s : ℝ) / 1000 * (if ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = (d : ℤ) then Real.sqrt (β k * β l) else 0)
        ≤ (if (l : ℕ) + d = (k : ℕ) then cA z f d l * β l else 0)
          + (if (l : ℕ) + d = (k : ℕ) then cB z f d k * β k else 0) := by
    intro k l
    by_cases h : (l : ℕ) + d = (k : ℕ)
    · have hint : ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = (d : ℤ) := by omega
      rw [ite_eq_left hint, ite_eq_left h, ite_eq_left h]
      exact pair_bound z f d (l : ℕ) (k : ℕ) h l.isLt hpos (β k) (β l) (hβ0 k) (hβ0 l)
        (hSupp' k) (hSupp' l)
    · have hint : ¬ (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = (d : ℤ)) := by omega
      rw [ite_eq_right hint, ite_eq_right h, ite_eq_right h, mul_zero, add_zero]
  have step1 : (f.s : ℝ) / 1000 * B3Block.rho (H := 10) β (d : ℤ)
      ≤ ∑ k : Fin 11, ∑ l : Fin 11, ((if (l : ℕ) + d = (k : ℕ) then cA z f d l * β l else 0)
          + (if (l : ℕ) + d = (k : ℕ) then cB z f d k * β k else 0)) := by
    unfold B3Block.rho
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    exact term k l
  have hA : ∑ k : Fin 11, ∑ l : Fin 11, (if (l : ℕ) + d = (k : ℕ) then cA z f d l * β l else 0)
      ≤ ∑ l : Fin 11, cA z f d l * β l := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l _
    exact fin15_ite_eq ((l : ℕ) + d) (cA z f d l * β l) (mul_nonneg (cA_nonneg z f d l) (hβ0 l))
  have hB : ∑ k : Fin 11, ∑ l : Fin 11, (if (l : ℕ) + d = (k : ℕ) then cB z f d k * β k else 0)
      ≤ ∑ k : Fin 11, cB z f d k * β k := by
    apply Finset.sum_le_sum
    intro k _
    exact fin15_ite_add d (k : ℕ) (cB z f d k * β k) (mul_nonneg (cB_nonneg z f d k) (hβ0 k))
  have hfinal : ∑ k : Fin 11, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10)
      = ∑ l : Fin 11, cA z f d l * β l + ∑ k : Fin 11, cB z f d k * β k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [ellN_split]
    ring
  calc (f.s : ℝ) / 1000 * B3Block.rho (H := 10) β (d : ℤ)
      ≤ ∑ k : Fin 11, ∑ l : Fin 11, ((if (l : ℕ) + d = (k : ℕ) then cA z f d l * β l else 0)
          + (if (l : ℕ) + d = (k : ℕ) then cB z f d k * β k else 0)) := step1
    _ = ∑ k : Fin 11, ∑ l : Fin 11, (if (l : ℕ) + d = (k : ℕ) then cA z f d l * β l else 0)
          + ∑ k : Fin 11, ∑ l : Fin 11, (if (l : ℕ) + d = (k : ℕ) then cB z f d k * β k else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ l : Fin 11, cA z f d l * β l + ∑ k : Fin 11, cB z f d k * β k := add_le_add hA hB
    _ = ∑ k : Fin 11, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10) := hfinal.symm


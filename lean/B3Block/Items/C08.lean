import B3Block.Statements

namespace B3Block.C08
open B3Block Finset

def pairs9 (d : ℤ) : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p : Fin 9 × Fin 9 => ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) = d

lemma rho_eq_pairs9 (β : Fin 9 → ℝ) (hβ : ∀ k, 0 ≤ β k) (d : ℤ) :
    rho (H := 8) β d = ∑ p ∈ pairs9 d, Real.sqrt (β p.1) * Real.sqrt (β p.2) := by
  unfold rho
  rw [← Fintype.sum_prod_type']
  rw [pairs9, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · exact Real.sqrt_mul (hβ p.1) (β p.2)
  · rfl

lemma pairs9_3 : pairs9 3 = {(3, 0), (4, 1), (5, 2), (6, 3), (7, 4), (8, 5)} := by decide
lemma pairs9_6 : pairs9 6 = {(6, 0), (7, 1), (8, 2)} := by decide
lemma pairs9_7 : pairs9 7 = {(7, 0), (8, 1)} := by decide
lemma pairs9_4 : pairs9 4 = {(4, 0), (5, 1), (6, 2), (7, 3), (8, 4)} := by decide

lemma sum_univ_nine (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

lemma sq_cs_r7 {a₁ a₂ b₁ b₂ u y : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = u) (hb : b₁ ^ 2 + b₂ ^ 2 ≤ 1 - u)
    (_hu₀ : 0 ≤ u) (hu : u ≤ y) (hy : y ≤ 1 / 2) :
    a₁ * b₁ + a₂ * b₂ ≤ r7 y := by
  unfold r7
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have h2 : u * (1 - u) ≤ y * (1 - y) := by nlinarith
  nlinarith

end B3Block.C08

theorem B3Block.itemC08 : B3Block.ItemC08 := by
  intro β y hβ hsum hmin hy
  let ξ : Fin 9 → ℝ := fun k => Real.sqrt (β k)
  have hξ_sq : ∀ k, ξ k ^ 2 = β k := fun k => Real.sq_sqrt (hβ k)
  have hξ_sum : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 + ξ 4 ^ 2 +
      ξ 5 ^ 2 + ξ 6 ^ 2 + ξ 7 ^ 2 + ξ 8 ^ 2 = 1 := by
    simp only [hξ_sq]
    rw [← B3Block.C08.sum_univ_nine]
    exact hsum
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_le : Real.sqrt 2 ≤ 2 := by nlinarith
  have h0 : rho (H := 8) β 0 ≤ 1 := by
    have hrho0 : rho (H := 8) β 0 = ∑ k : Fin 9, β k := by
      unfold rho
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ∀ l : Fin 9, (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = 0 ↔ l = k) := by
        intro l
        constructor
        · intro h
          ext
          omega
        · intro h
          subst h
          simp
      simp only [hk]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp [Real.sqrt_mul_self (hβ k)]
    rw [hrho0, hsum]
  have h3 : rho (H := 8) β 3 ≤ 1 / Real.sqrt 2 := by
    rw [B3Block.C08.rho_eq_pairs9 β hβ 3, B3Block.C08.pairs9_3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [le_div_iff₀ hs2_pos]
    change (ξ 3 * ξ 0 + (ξ 4 * ξ 1 + (ξ 5 * ξ 2 + (ξ 6 * ξ 3 + (ξ 7 * ξ 4 + ξ 8 * ξ 5))))) *
      Real.sqrt 2 ≤ 1
    nlinarith [sq_nonneg (Real.sqrt 2 * ξ 0 - ξ 3), sq_nonneg (Real.sqrt 2 * ξ 6 - ξ 3),
      sq_nonneg (Real.sqrt 2 * ξ 1 - ξ 4), sq_nonneg (Real.sqrt 2 * ξ 7 - ξ 4),
      sq_nonneg (Real.sqrt 2 * ξ 2 - ξ 5), sq_nonneg (Real.sqrt 2 * ξ 8 - ξ 5), hs2_sq]
  have h6 : rho (H := 8) β 6 ≤ 1 / 2 := by
    rw [B3Block.C08.rho_eq_pairs9 β hβ 6, B3Block.C08.pairs9_6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton]
    change ξ 6 * ξ 0 + (ξ 7 * ξ 1 + ξ 8 * ξ 2) ≤ 1 / 2
    nlinarith [sq_nonneg (ξ 6 - ξ 0), sq_nonneg (ξ 7 - ξ 1), sq_nonneg (ξ 8 - ξ 2),
      sq_nonneg (ξ 3), sq_nonneg (ξ 4), sq_nonneg (ξ 5)]
  have h7 : rho (H := 8) β 7 ≤ r7 y := by
    rw [B3Block.C08.rho_eq_pairs9 β hβ 7, B3Block.C08.pairs9_7]
    simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, not_false_eq_true, Finset.sum_singleton]
    change ξ 7 * ξ 0 + ξ 8 * ξ 1 ≤ r7 y
    rcases le_total (β 0 + β 1) (β 7 + β 8) with hab | hba
    · have hu : β 0 + β 1 ≤ y := by simpa [min_eq_left hab] using hmin
      have hb : ξ 7 ^ 2 + ξ 8 ^ 2 ≤ 1 - (β 0 + β 1) := by
        nlinarith [hξ_sq 0, hξ_sq 1, sq_nonneg (ξ 2), sq_nonneg (ξ 3), sq_nonneg (ξ 4),
          sq_nonneg (ξ 5), sq_nonneg (ξ 6)]
      have ha : ξ 0 ^ 2 + ξ 1 ^ 2 = β 0 + β 1 := by rw [hξ_sq, hξ_sq]
      simpa [mul_comm] using
        B3Block.C08.sq_cs_r7 ha hb (add_nonneg (hβ 0) (hβ 1)) hu hy
    · have hu : β 7 + β 8 ≤ y := by simpa [min_eq_right hba] using hmin
      have hb : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ 1 - (β 7 + β 8) := by
        nlinarith [hξ_sq 7, hξ_sq 8, sq_nonneg (ξ 2), sq_nonneg (ξ 3), sq_nonneg (ξ 4),
          sq_nonneg (ξ 5), sq_nonneg (ξ 6)]
      have ha : ξ 7 ^ 2 + ξ 8 ^ 2 = β 7 + β 8 := by rw [hξ_sq, hξ_sq]
      exact B3Block.C08.sq_cs_r7 ha hb (add_nonneg (hβ 7) (hβ 8)) hu hy
  have h4 : rho (H := 8) β 4 ≤ r4 y := by
    rw [B3Block.C08.rho_eq_pairs9 β hβ 4, B3Block.C08.pairs9_4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton]
    change ξ 4 * ξ 0 + (ξ 5 * ξ 1 + (ξ 6 * ξ 2 + (ξ 7 * ξ 3 + ξ 8 * ξ 4))) ≤ r4 y
    refine le_min ?_ ?_
    · rw [le_div_iff₀ hs2_pos]
      nlinarith [sq_nonneg (Real.sqrt 2 * ξ 0 - ξ 4), sq_nonneg (Real.sqrt 2 * ξ 8 - ξ 4),
        sq_nonneg (ξ 5 - ξ 1), sq_nonneg (ξ 6 - ξ 2), sq_nonneg (ξ 7 - ξ 3),
        mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg (Real.sqrt_nonneg (β 5)) (Real.sqrt_nonneg (β 1))),
        sq_nonneg (ξ 5 + ξ 1), sq_nonneg (ξ 6 + ξ 2), sq_nonneg (ξ 7 + ξ 3), hs2_sq]
    · rcases le_total (β 0 + β 1) (β 7 + β 8) with hab | hba
      · have hu : β 0 + β 1 ≤ y := by simpa [min_eq_left hab] using hmin
        have ha : ξ 0 ^ 2 + ξ 1 ^ 2 = β 0 + β 1 := by rw [hξ_sq, hξ_sq]
        have hb : ξ 4 ^ 2 + ξ 5 ^ 2 ≤ 1 - (β 0 + β 1) := by
          nlinarith [hξ_sq 0, hξ_sq 1, sq_nonneg (ξ 2), sq_nonneg (ξ 3), sq_nonneg (ξ 6),
            sq_nonneg (ξ 7), sq_nonneg (ξ 8)]
        have hcs : ξ 0 * ξ 4 + ξ 1 * ξ 5 ≤ r7 y :=
          B3Block.C08.sq_cs_r7 ha hb (add_nonneg (hβ 0) (hβ 1)) hu hy
        have hrest : ξ 6 * ξ 2 + ξ 7 * ξ 3 + ξ 8 * ξ 4 ≤ 1 / 2 := by
          nlinarith [sq_nonneg (ξ 6 - ξ 2), sq_nonneg (ξ 7 - ξ 3), sq_nonneg (ξ 8 - ξ 4),
            sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 5)]
        linarith
      · have hu : β 7 + β 8 ≤ y := by simpa [min_eq_right hba] using hmin
        have ha : ξ 7 ^ 2 + ξ 8 ^ 2 = β 7 + β 8 := by rw [hξ_sq, hξ_sq]
        have hb : ξ 3 ^ 2 + ξ 4 ^ 2 ≤ 1 - (β 7 + β 8) := by
          nlinarith [hξ_sq 7, hξ_sq 8, sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2),
            sq_nonneg (ξ 5), sq_nonneg (ξ 6)]
        have hcs : ξ 7 * ξ 3 + ξ 8 * ξ 4 ≤ r7 y :=
          B3Block.C08.sq_cs_r7 ha hb (add_nonneg (hβ 7) (hβ 8)) hu hy
        have hrest : ξ 4 * ξ 0 + ξ 5 * ξ 1 + ξ 6 * ξ 2 ≤ 1 / 2 := by
          nlinarith [sq_nonneg (ξ 4 - ξ 0), sq_nonneg (ξ 5 - ξ 1), sq_nonneg (ξ 6 - ξ 2),
            sq_nonneg (ξ 3), sq_nonneg (ξ 7), sq_nonneg (ξ 8)]
        linarith
  exact ⟨h0, h3, h6, h7, h4⟩

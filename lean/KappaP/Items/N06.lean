import KappaP.Statements
import KappaOmega2.Items.LK10_Base

-- further imports: KappaOmega2.Items.LK10_Base (as in N05, K10)

namespace KappaP.N06
open Finset
open Palprimes (cK)
open KappaOmega2 (Gg mw4 IsDigitWeight Mmid)

/-- Copied from K01: the weighted sum with digits `< b` plus the tail stays below. -/
lemma key (b N : ℕ) : ∀ r, r ≤ N → ∀ u : Fin r → ℕ, (∀ i, u i < b) →
    ∑ i : Fin r, u i * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) + b ^ (2 * N + 1 - r) + 1 ≤
      b ^ (2 * N + 1) + b ^ r := by
  intro r
  induction r with
  | zero => intro _ u _; simp
  | succ r ih =>
    intro hr u hu
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hIH : ∑ i : Fin r, u (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) +
        b ^ (2 * N + 1 - r) + 1 ≤ b ^ (2 * N + 1) + b ^ r :=
      ih (by omega) (fun i => u (Fin.castSucc i)) (fun i => hu _)
    have hur : u (Fin.last r) + 1 ≤ b := hu _
    have hY : b ^ (2 * N + 1 - r) = b * b ^ (2 * N - r) := by
      rw [← pow_succ']; congr 1; omega
    have hX : b ^ (r + 1) = b * b ^ r := by rw [pow_succ']
    have hE : b ^ (2 * N + 1 - (r + 1)) = b ^ (2 * N - r) := by congr 1; omega
    rw [hE, hX]
    rw [hY] at hIH
    have hm : (u (Fin.last r) + 1) * (b ^ r + b ^ (2 * N - r)) ≤ b * (b ^ r + b ^ (2 * N - r)) :=
      Nat.mul_le_mul_right _ hur
    nlinarith [hm, hIH]

/-- Copied from L09: the coefficients shift by `b ^ (N - j)`. -/
lemma cK_shift (b N j i : ℕ) (hi : i < j) (hjN : j ≤ N) :
    cK b N (N - j + i) = b ^ (N - j) * cK b j i := by
  unfold cK
  rw [if_pos (by omega), if_pos hi, mul_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- The digit vectors of the window have values below `b ^ (2 j + 1)`. -/
lemma dbox_lt (b j : ℕ) (t : Fin j → ℕ) (ht : t ∈ dbox j (fun _ => b)) (hb : 3 ≤ b) :
    dval j (cK b j) t < b ^ (2 * j + 1) := by
  have ht' : ∀ i : Fin j, t i < b := by
    intro i
    unfold dbox at ht
    rw [Fintype.mem_piFinset] at ht
    have := ht i
    simpa using this
  have hsum : dval j (cK b j) t = ∑ i : Fin j, t i * (b ^ (i : ℕ) + b ^ (2 * j - (i : ℕ))) := by
    unfold dval
    apply Finset.sum_congr rfl
    intro i _
    unfold cK
    rw [if_pos i.isLt]
  have hk := key b j j le_rfl t ht'
  have h1 : b ^ (2 * j + 1 - j) = b ^ (j + 1) := by congr 1; omega
  have h2 : b ^ j ≤ b ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hsum]
  rw [h1] at hk
  omega

/-- The coefficients `cK b j` of the first `j` digits have no additive relation. -/
lemma noRel_cK (b j : ℕ) (hb : 3 ≤ b) : NoRel j (fun _ => b) (cK b j) := by
  unfold NoRel
  intro t hbd hsum
  have hbound : ∀ k ≤ j, |if k < j then t k else 0| ≤ 2 * (b : ℤ) - 2 := by
    intro k hk
    by_cases hkj : k < j
    · rw [if_pos hkj]
      have := hbd k hkj
      simpa using this
    · rw [if_neg hkj, abs_zero]
      have : (3 : ℤ) ≤ b := by exact_mod_cast hb
      linarith
  have hsum' : ∑ k ∈ range (j + 1), (if k < j then t k else 0) * (cK b j k : ℤ) = 0 := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ k ∈ range j, (if k < j then t k else 0) * (cK b j k : ℤ) =
        ∑ i ∈ range j, t i * (cK b j i : ℤ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (mem_range.1 hk)]
    have e2 : (if j < j then t j else 0) = 0 := if_neg (lt_irrefl j)
    rw [e1, e2, zero_mul, add_zero]
    exact hsum
  have hall := Palprimes.sum_cK_eq_zero b j (by omega) (fun k => if k < j then t k else 0) hbound hsum'
  intro i hi
  have := hall i (by omega)
  simpa [hi] using this

/-- The digit law is nonnegative. -/
lemma dlaw_nonneg (j b : ℕ) (g : ℕ → ℝ) (hg : IsDigitWeight b g) (n : ℕ) :
    0 ≤ dlaw j (fun _ => b) (cK b j) (fun _ => g) n := by
  have hg0 : ∀ m, 0 ≤ g m := by
    intro m
    unfold IsDigitWeight at hg
    exact hg.1 m
  unfold dlaw
  apply Finset.sum_nonneg
  intro t _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hg0 _
  · exact le_refl _

lemma mul_two_le (P x y : ℝ) (hP : 0 ≤ P) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    P * x * y ≤ P := by
  nlinarith [mul_le_mul_of_nonneg_left hy1 (mul_nonneg hP hx), mul_le_mul_of_nonneg_left hx1 hP]

/-- The transform of T2 is at most the transform of the window law, factor by factor. -/
lemma window_le (b N j : ℕ) (g : ℕ → ℝ) (hb : 3 ≤ b) (hN : 4 ≤ N) (hg : IsDigitWeight b g)
    (hj : j < nN N) (hT : TransfN) (hD : ItemD01) (α : ℝ) :
    ‖Gg (b ^ (2 * N + 1)) (aN b g N) α‖ ≤
      ‖Gg (b ^ (2 * j + 1)) (dlaw j (fun _ => b) (cK b j) (fun _ => g))
        ((b : ℝ) ^ (fN N + (nN N - j)) * α)‖ := by
  have hjN : j ≤ nN N := hj.le
  have hVpos : 1 ≤ VN b N := Nat.one_le_pow _ _ (by omega)
  have hD' : Gg (b ^ (2 * j + 1)) (dlaw j (fun _ => b) (cK b j) (fun _ => g))
      ((b : ℝ) ^ (fN N + (nN N - j)) * α) =
      ∏ i ∈ range j, Gg b g (((cK b j i : ℕ) : ℝ) * ((b : ℝ) ^ (fN N + (nN N - j)) * α)) :=
    hD j (b ^ (2 * j + 1)) (fun _ => b) (cK b j) (fun _ => g) (fun t ht => dbox_lt b j t ht hb) _
  have hNorm : ‖Gg (b ^ (2 * j + 1)) (dlaw j (fun _ => b) (cK b j) (fun _ => g))
      ((b : ℝ) ^ (fN N + (nN N - j)) * α)‖ =
      ∏ i ∈ range j, ‖Gg b g (((cK b j i : ℕ) : ℝ) * ((b : ℝ) ^ (fN N + (nN N - j)) * α))‖ := by
    rw [hD', norm_prod]
  have hL := hT b N g α hb hN
  have hM1 : ‖Mmid (VN b N) α‖ ≤ 1 := KappaOmega2.LK10_Mmid_le_one (VN b N) hVpos α
  have hM2 : ‖Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖ ≤ 1 :=
    KappaOmega2.LK10_Mmid_le_one (VN b N) hVpos _
  have hG1 : ∀ t : ℝ, ‖Gg b g t‖ ≤ 1 := fun t => KappaOmega2.LK10_Gg_norm_le b g hg t
  have hsub : Ico (nN N - j) (nN N) ⊆ Icc 1 (nN N) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_Icc]
    omega
  have hP1 : ∏ k ∈ Icc 1 (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ ≤
      ∏ k ∈ Ico (nN N - j) (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ :=
    prod_le_prod_of_subset_of_le_one₀ hsub (fun k _ => norm_nonneg _)
      (fun k _ _ => hG1 _)
  have hS : ∏ k ∈ Ico (nN N - j) (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ =
      ∏ i ∈ range j, ‖Gg b g (((cK b j i : ℕ) : ℝ) * ((b : ℝ) ^ (fN N + (nN N - j)) * α))‖ := by
    rw [Finset.prod_Ico_eq_prod_range, show nN N - (nN N - j) = j by omega]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i < j := mem_range.1 hi
    have harg : ((b ^ fN N * cK b (nN N) (nN N - j + i) : ℕ) : ℝ) * α =
        ((cK b j i : ℕ) : ℝ) * ((b : ℝ) ^ (fN N + (nN N - j)) * α) := by
      rw [cK_shift b (nN N) j i hi' hjN]
      push_cast
      rw [pow_add]
      ring
    rw [harg]
  have hP0 : 0 ≤ ∏ k ∈ Icc 1 (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ :=
    Finset.prod_nonneg fun k _ => norm_nonneg _
  rw [hL, hNorm, ← hS]
  exact le_trans (mul_two_le _ _ _ hP0 (norm_nonneg _) (norm_nonneg _) hM1 hM2) hP1

end KappaP.N06

open Finset in
open KappaOmega2 (Gg mw4 IsDigitWeight Mmid) in
theorem KappaP.itemN06 : KappaP.ItemN06 := by
  intro hT hD hEn b N j g hb hN hg hj
  unfold KappaP.Win
  refine ⟨KappaP.fN N + (KappaP.nN N - j), KappaP.dlaw j (fun _ => b) (Palprimes.cK b j) (fun _ => g),
    KappaP.N06.dlaw_nonneg j b g hg, fun α => KappaP.N06.window_le b N j g hb hN hg hj hT hD α, ?_⟩
  have hbox : ∀ t ∈ KappaP.dbox j (fun _ => b),
      KappaP.dval j (Palprimes.cK b j) t < b ^ (2 * j + 1) :=
    fun t ht => KappaP.N06.dbox_lt b j t ht hb
  have hE := hEn j (b ^ (2 * j + 1)) (fun _ => b) (Palprimes.cK b j) (fun _ => g) hbox
    (KappaP.N06.noRel_cK b j hb)
  exact hE.trans (le_of_eq (by simp))

import KappaP.Statements
import KappaOmega2.LemmaR
import KappaOmega2.Items.LK10_Base

namespace KappaP.K05
open Finset
open KappaOmega2 (Gg mw4 IsDigitWeight Mmid)
open Palprimes (cK)

/-- Digit ranges of the window: `j` digits `< b`, then the middle block `[0, W)`. -/
def winB (b N j i : ℕ) : ℕ := if i < j then b else WK b N

/-- Coefficients of the window: `b^i + b^(ℓ+2j-1-i)` for `i < j`, and `b^j` for the middle digit. -/
def winC (b N j i : ℕ) : ℕ := if i < j then b ^ i + b ^ (ellK N + 2 * j - 1 - i) else b ^ j

/-- Weights of the window: the digit law `g` for `i < j`, the uniform law for the middle digit. -/
noncomputable def winG (b N j : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℕ → ℝ :=
  if i < j then g else unifW (WK b N)

lemma unifW_nonneg (W a : ℕ) : 0 ≤ unifW W a := by
  unfold unifW
  split_ifs <;> positivity

lemma winG_nonneg (b N j : ℕ) (g : ℕ → ℝ) (hg : IsDigitWeight b g) (i x : ℕ) :
    0 ≤ winG b N j g i x := by
  unfold winG
  split_ifs
  · exact hg.1 x
  · exact unifW_nonneg _ _

lemma dlaw_nonneg (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (h : ∀ i < j, ∀ x, 0 ≤ g i x) :
    ∀ n, 0 ≤ dlaw j B c g n := by
  intro n
  unfold dlaw
  refine Finset.sum_nonneg (fun t _ => ?_)
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => h i i.isLt _)
  · exact le_refl _

lemma mw4_nonneg (X : ℕ) (a : ℕ → ℝ) : 0 ≤ mw4 X a := by
  unfold mw4
  positivity

/-- Induction on the number of digits (as `K01.key`, with the exponent `M` in place of `2N`). -/
lemma key (b M : ℕ) : ∀ r, r ≤ M → ∀ u : Fin r → ℕ, (∀ i, u i < b) →
    ∑ i : Fin r, u i * (b ^ (i : ℕ) + b ^ (M - (i : ℕ))) + b ^ (M + 1 - r) + 1 ≤
      b ^ (M + 1) + b ^ r := by
  intro r
  induction r with
  | zero => intro _ u _; simp
  | succ r ih =>
    intro hr u hu
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hIH : ∑ i : Fin r, u (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (M - (i : ℕ))) +
        b ^ (M + 1 - r) + 1 ≤ b ^ (M + 1) + b ^ r :=
      ih (by omega) (fun i => u (Fin.castSucc i)) (fun i => hu _)
    have hur : u (Fin.last r) + 1 ≤ b := hu _
    have hY : b ^ (M + 1 - r) = b * b ^ (M - r) := by
      rw [← pow_succ']; congr 1; omega
    have hX : b ^ (r + 1) = b * b ^ r := by rw [pow_succ']
    have hE : b ^ (M + 1 - (r + 1)) = b ^ (M - r) := by congr 1; omega
    rw [hE, hX]
    rw [hY] at hIH
    have hm : (u (Fin.last r) + 1) * (b ^ r + b ^ (M - r)) ≤ b * (b ^ r + b ^ (M - r)) :=
      Nat.mul_le_mul_right _ hur
    nlinarith [hm, hIH]

/-- The window values stay below `W b^(2j)`. -/
lemma win_val (b N j : ℕ) (hb : 3 ≤ b) (hj : j < mK N) (t : Fin (j + 1) → ℕ)
    (ht : t ∈ dbox (j + 1) (winB b N j)) :
    dval (j + 1) (winC b N j) t < WK b N * b ^ (2 * j) := by
  have hmN : mK N ≤ N := by unfold mK; omega
  have hl : 1 ≤ ellK N := by unfold ellK; omega
  rw [dbox, Fintype.mem_piFinset] at ht
  have ht' : ∀ i : Fin (j + 1), t i < winB b N j i := fun i => Finset.mem_range.mp (ht i)
  have hval : dval (j + 1) (winC b N j) t =
      ∑ i : Fin j, t (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (ellK N + 2 * j - 1 - (i : ℕ))) +
        t (Fin.last j) * b ^ j := by
    unfold dval
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [winC, Fin.coe_castSucc, if_pos i.isLt]
    · simp [winC]
  have hu : ∀ i : Fin j, t (Fin.castSucc i) < b := by
    intro i
    have h := ht' (Fin.castSucc i)
    simp only [winB, Fin.coe_castSucc, if_pos i.isLt] at h
    exact h
  have hlast : t (Fin.last j) + 1 ≤ WK b N := by
    have h := ht' (Fin.last j)
    simp [winB] at h
    omega
  have hkey : ∑ i : Fin j, t (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (ellK N + 2 * j - 1 - (i : ℕ))) +
      b ^ (ellK N + 2 * j - 1 + 1 - j) + 1 ≤ b ^ (ellK N + 2 * j - 1 + 1) + b ^ j :=
    key b (ellK N + 2 * j - 1) j (by omega) (fun i => t (Fin.castSucc i)) hu
  have e1 : ellK N + 2 * j - 1 + 1 - j = ellK N + j := by omega
  have e2 : ellK N + 2 * j - 1 + 1 = ellK N + 2 * j := by omega
  have hW1 : b ^ (ellK N + j) = WK b N * b ^ j := by unfold WK; rw [← pow_add]
  have hW2 : b ^ (ellK N + 2 * j) = WK b N * b ^ (2 * j) := by unfold WK; rw [← pow_add]
  rw [e1, e2, hW1, hW2] at hkey
  have hmul : (t (Fin.last j) + 1) * b ^ j ≤ WK b N * b ^ j := Nat.mul_le_mul_right _ hlast
  rw [hval]
  nlinarith [hkey, hmul]

/-- The exponent identity behind the shift `cK (m - j + i) = b^(m-j) c_i`. -/
lemma winC_cK (b N j i : ℕ) (hj : j < mK N) (hi : i < j) :
    winC b N j i * b ^ (mK N - j) = cK b N (mK N - j + i) := by
  have hmN : mK N ≤ N := by unfold mK; omega
  have hlt : mK N - j + i < N := by omega
  unfold winC cK
  rw [if_pos hi, if_pos hlt]
  have e : 2 * N - (mK N - j + i) = (ellK N + 2 * j - 1 - i) + (mK N - j) := by
    unfold ellK; omega
  rw [e, add_mul, ← pow_add, ← pow_add, Nat.add_comm i]

lemma winC_cK_real (b N j i : ℕ) (α : ℝ) (hj : j < mK N) (hi : i < j) :
    (winC b N j i : ℝ) * ((b : ℝ) ^ (mK N - j) * α) = (cK b N (mK N - j + i) : ℝ) * α := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (winC_cK b N j i hj hi)
  simp only [Nat.cast_mul, Nat.cast_pow] at h
  linear_combination α * h

lemma prod_split (f : ℕ → ℝ) (m j : ℕ) (h : j ≤ m) :
    ∏ k ∈ range m, f k = (∏ k ∈ range (m - j), f k) * ∏ i ∈ range j, f (m - j + i) := by
  have h2 := Finset.prod_range_add f (m - j) j
  rw [show m - j + j = m by omega] at h2
  exact h2

/-- No additive relation between the digits of the window. -/
lemma win_noRel (b N j : ℕ) (hb : 3 ≤ b) (hj : j < mK N) :
    NoRel (j + 1) (winB b N j) (winC b N j) := by
  have hmN : mK N ≤ N := by unfold mK; omega
  have hl : 1 ≤ ellK N := by unfold ellK; omega
  intro t hbox hsum
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have h0' : t 0 = 0 := by simpa [winC] using hsum
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
    exact h0'
  · have hb3 : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hS : ∑ i ∈ range j, (if i < j then t i else 0) *
        ((b : ℤ) ^ (ellK N + 2 * j - 1 - i) + (b : ℤ) ^ i) =
        ∑ i ∈ range j, t i * ((winC b N j i : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      simp only [winC, if_pos hij]
      push_cast
      ring
    have hc2 : ((winC b N j j : ℕ) : ℤ) = (b : ℤ) ^ j := by simp [winC]
    have hsum' := hsum
    rw [Finset.sum_range_succ, hc2] at hsum'
    have heq : ∑ i ∈ range j, (if i < j then t i else 0) *
        ((b : ℤ) ^ (ellK N + 2 * j - 1 - i) + (b : ℤ) ^ i) + t j * (b : ℤ) ^ j = 0 := by
      rw [hS]
      exact hsum'
    have hbox' : ∀ i, |(if i < j then t i else 0)| ≤ 2 * (b : ℤ) - 2 := by
      intro i
      by_cases hij : i < j
      · rw [if_pos hij]
        have h := hbox i (by omega)
        simp only [winB, if_pos hij] at h
        exact h
      · rw [if_neg hij, abs_zero]
        linarith
    have hs : |t j| ≤ 2 * (b : ℤ) ^ (ellK N + 2 * j - 2 * j) - 2 := by
      have h := hbox j (by omega)
      rw [show ellK N + 2 * j - 2 * j = ellK N by omega]
      have hWc : ((winB b N j j : ℕ) : ℤ) = (b : ℤ) ^ ellK N := by simp [winB, WK]
      rw [hWc] at h
      exact h
    obtain ⟨hz, hs0⟩ := KappaOmega2.lemmaE (b : ℤ) hb3 j (ellK N + 2 * j) hpos (by omega)
      (fun i => if i < j then t i else 0) (t j) hbox' hs heq
    intro i hi
    by_cases hij : i < j
    · have := hz i hij
      simpa [hij] using this
    · have hij' : i = j := by omega
      rw [hij']
      exact hs0

end KappaP.K05

open KappaP KappaP.K05 Finset in
open KappaOmega2 (Gg mw4 IsDigitWeight Mmid) in
open Palprimes (cK) in
theorem KappaP.itemK05 : KappaP.ItemK05 := by
  unfold ItemK05
  intro hTr hD01 hEn hD04 b N j g hb hg hmw hj
  have hmN : mK N ≤ N := by unfold mK; omega
  have hl : 1 ≤ ellK N := by unfold ellK; omega
  have hW1 : 1 ≤ WK b N := by unfold WK; exact Nat.one_le_pow _ _ (by omega)
  have hD := hD04 (WK b N) hW1
  have hval : ∀ t ∈ dbox (j + 1) (winB b N j), dval (j + 1) (winC b N j) t < WK b N * b ^ (2 * j) :=
    fun t ht => win_val b N j hb hj t ht
  have hnr : NoRel (j + 1) (winB b N j) (winC b N j) := win_noRel b N j hb hj
  have hjm : j ≤ mK N := by omega
  unfold Win
  refine ⟨mK N - j, dlaw (j + 1) (winB b N j) (winC b N j) (winG b N j g),
    dlaw_nonneg _ _ _ _ (fun i _ x => winG_nonneg b N j g hg i x), ?_, ?_⟩
  · intro α
    have hR := hD01 (j + 1) (WK b N * b ^ (2 * j)) (winB b N j) (winC b N j) (winG b N j g) hval
      ((b : ℝ) ^ (mK N - j) * α)
    rw [hTr b N g α hb, hR, norm_prod, Finset.prod_range_succ _ j]
    have hk : ((b ^ j : ℕ) : ℝ) * ((b : ℝ) ^ (mK N - j) * α) = (b : ℝ) ^ (mK N) * α := by
      rw [Nat.cast_pow, ← mul_assoc, ← pow_add, show j + (mK N - j) = mK N by omega]
    have hlastR : ‖Gg (winB b N j j) (winG b N j g j)
        ((winC b N j j : ℝ) * ((b : ℝ) ^ (mK N - j) * α))‖ =
        ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖ := by
      have h1 : winB b N j j = WK b N := by simp [winB]
      have h2 : winG b N j g j = unifW (WK b N) := by simp [winG]
      have h3 : winC b N j j = b ^ j := by simp [winC]
      rw [h1, h2, h3, hk, hD.1]
    have hprod : ∏ i ∈ range j, ‖Gg (winB b N j i) (winG b N j g i)
        ((winC b N j i : ℝ) * ((b : ℝ) ^ (mK N - j) * α))‖ =
        ∏ i ∈ range j, ‖Gg b g ((cK b N (mK N - j + i) : ℝ) * α)‖ := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hij : i < j := Finset.mem_range.mp hi
      have h1 : winB b N j i = b := by simp [winB, hij]
      have h2 : winG b N j g i = g := by simp [winG, hij]
      rw [h1, h2, winC_cK_real b N j i α hj hij]
    have hsplit : ∏ k ∈ range (mK N), ‖Gg b g ((cK b N k : ℝ) * α)‖ =
        (∏ k ∈ range (mK N - j), ‖Gg b g ((cK b N k : ℝ) * α)‖) *
          ∏ i ∈ range j, ‖Gg b g ((cK b N (mK N - j + i) : ℝ) * α)‖ :=
      prod_split (fun k => ‖Gg b g ((cK b N k : ℝ) * α)‖) (mK N) j hjm
    have hnn : 0 ≤ ∏ i ∈ range j, ‖Gg b g ((cK b N (mK N - j + i) : ℝ) * α)‖ :=
      Finset.prod_nonneg (fun i _ => norm_nonneg _)
    have hle1 : ∏ k ∈ range (mK N - j), ‖Gg b g ((cK b N k : ℝ) * α)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => KappaOmega2.LK10_Gg_norm_le b g hg _)
    rw [hlastR, hprod, hsplit]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hnn hle1) (norm_nonneg _)
  · have hEn' := hEn (j + 1) (WK b N * b ^ (2 * j)) (winB b N j) (winC b N j)
      (winG b N j g) hval hnr
    refine hEn'.trans ?_
    rw [Finset.prod_range_succ _ j]
    have hlast : mw4 (winB b N j j) (winG b N j g j) ≤ 1 / (WK b N : ℝ) := by
      have h1 : winB b N j j = WK b N := by simp [winB]
      have h2 : winG b N j g j = unifW (WK b N) := by simp [winG]
      rw [h1, h2]
      exact hD.2.2.2.2.1
    have hpre : ∏ i ∈ range j, mw4 (winB b N j i) (winG b N j g i) ≤ (1 / (b : ℝ)) ^ j := by
      have hc : ∏ i ∈ range j, mw4 (winB b N j i) (winG b N j g i) =
          ∏ i ∈ range j, mw4 b g := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hij : i < j := Finset.mem_range.mp hi
        have h1 : winB b N j i = b := by simp [winB, hij]
        have h2 : winG b N j g i = g := by simp [winG, hij]
        rw [h1, h2]
      rw [hc]
      calc ∏ i ∈ range j, mw4 b g ≤ ∏ i ∈ range j, (1 / (b : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ => mw4_nonneg _ _) (fun i _ => hmw)
        _ = (1 / (b : ℝ)) ^ j := by simp
    calc (∏ i ∈ range j, mw4 (winB b N j i) (winG b N j g i)) *
          mw4 (winB b N j j) (winG b N j g j)
        ≤ (1 / (b : ℝ)) ^ j * (1 / (WK b N : ℝ)) :=
          mul_le_mul hpre hlast (mw4_nonneg _ _) (pow_nonneg (by positivity) _)
      _ = (1 / (b : ℝ)) ^ j / (WK b N : ℝ) := by ring

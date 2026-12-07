import KappaP.Statements

-- further imports: none beyond KappaP.Statements

set_option linter.style.longLine false

namespace KappaP.N15

open Finset
open Palprimes (cK sum_cK_eq_zero)

/-- Digit vector as integers, zero beyond its length. -/
def Tz (j : ℕ) (t : Fin j → ℕ) (i : ℕ) : ℤ := if h : i < j then (t ⟨i, h⟩ : ℤ) else 0

lemma Tz_lt (j : ℕ) (t : Fin j → ℕ) (i : ℕ) (h : i < j) : Tz j t i = (t ⟨i, h⟩ : ℤ) := by
  unfold Tz
  rw [dif_pos h]

lemma Tz_fin (j : ℕ) (t : Fin j → ℕ) (i : Fin j) : Tz j t i = (t i : ℤ) := by
  rw [Tz_lt j t i i.isLt]

lemma dval_int (j : ℕ) (c : ℕ → ℕ) (t : Fin j → ℕ) :
    (dval j c t : ℤ) = ∑ i ∈ range j, Tz j t i * (c i : ℤ) := by
  unfold dval
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tz_fin]

lemma mem_dbox_iff (j : ℕ) (B : ℕ → ℕ) (t : Fin j → ℕ) :
    t ∈ dbox j B ↔ ∀ i : Fin j, t i < B i := by
  simp [dbox, Fintype.mem_piFinset]

lemma nC_zero' (b N : ℕ) : nC b N 0 = 1 := by
  simp [nC]

lemma nC_core' (b N i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ nN N) :
    nC b N i = b ^ fN N * Palprimes.cK b (nN N) i := by
  unfold nC
  rw [if_neg (show i ≠ 0 by omega), if_pos h2]

lemma nC_top' (b N : ℕ) : nC b N (nN N + 1) = b ^ (2 * N + 1 - fN N) := by
  unfold nC
  rw [if_neg (show nN N + 1 ≠ 0 by omega), if_neg (show ¬ (nN N + 1 ≤ nN N) by omega)]

lemma nB_zero' (b N : ℕ) : nB b N 0 = VN b N := by
  simp [nB]

lemma nB_core' (b N i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ nN N) : nB b N i = b := by
  unfold nB
  rw [if_neg (show i ≠ 0 by omega), if_pos h2]

lemma nG_zero' (b N : ℕ) (g : ℕ → ℝ) : nG b g N 0 = unifW (VN b N) := by
  unfold nG
  rw [if_pos rfl]

lemma nG_mid' (b N : ℕ) (g : ℕ → ℝ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ nN N) :
    nG b g N i = g := by
  unfold nG
  rw [if_neg (show i ≠ 0 by omega), if_pos h2]

lemma nG_top' (b N : ℕ) (g : ℕ → ℝ) : nG b g N (nN N + 1) = hiW (VN b N) := by
  unfold nG
  rw [if_neg (show nN N + 1 ≠ 0 by omega), if_neg (show ¬ (nN N + 1 ≤ nN N) by omega)]

lemma unifW_le' (V a : ℕ) : unifW V a ≤ 1 / (V : ℝ) := by
  unfold unifW
  split_ifs
  · exact le_refl _
  · positivity

lemma unifW_nn' (V a : ℕ) : 0 ≤ unifW V a := by
  unfold unifW
  split_ifs <;> positivity

lemma hiW_le' (V a : ℕ) : hiW V a ≤ 1 / (V : ℝ) := by
  unfold hiW
  split_ifs
  · exact le_refl _
  · positivity

lemma hiW_nn' (V a : ℕ) : 0 ≤ hiW V a := by
  unfold hiW
  split_ifs <;> positivity

lemma prod_split' (L : ℕ) (F : Fin (L + 1 + 1) → ℝ) :
    ∏ i, F i = F 0 * ((∏ i : Fin L, F i.castSucc.succ) * F (Fin.last L).succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]

/-- One term of the sum: at most `(1/V) (1/2)^n (1/V)`. -/
lemma term_bound' (b N : ℕ) (g : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1 / 2)
    (t : Fin (nN N + 1 + 1) → ℕ) :
    ∏ i : Fin (nN N + 1 + 1), nG b g N i (t i) ≤
      (1 / (VN b N : ℝ)) * (1 / 2) ^ nN N * (1 / (VN b N : ℝ)) := by
  rw [prod_split']
  have hV0 : (0 : ℝ) ≤ 1 / (VN b N : ℝ) := by positivity
  have hF0 : nG b g N ((0 : Fin (nN N + 1 + 1)) : ℕ) (t 0) ≤ 1 / (VN b N : ℝ) := by
    rw [Fin.val_zero, nG_zero']
    exact unifW_le' _ _
  have hFl : nG b g N ((Fin.last (nN N)).succ : ℕ) (t (Fin.last (nN N)).succ) ≤
      1 / (VN b N : ℝ) := by
    rw [Fin.val_succ, Fin.val_last, nG_top']
    exact hiW_le' _ _
  have hFln : 0 ≤ nG b g N ((Fin.last (nN N)).succ : ℕ) (t (Fin.last (nN N)).succ) := by
    rw [Fin.val_succ, Fin.val_last, nG_top']
    exact hiW_nn' _ _
  have hF1 : ∀ i : Fin (nN N),
      nG b g N ((i.castSucc.succ : Fin (nN N + 1 + 1)) : ℕ) (t i.castSucc.succ) =
        g (t i.castSucc.succ) := by
    intro i
    have hi := i.isLt
    rw [Fin.val_succ, Fin.coe_castSucc, nG_mid' b N g ((i : ℕ) + 1) (by omega) (by omega)]
  have hmid0 : ∀ i : Fin (nN N),
      0 ≤ nG b g N ((i.castSucc.succ : Fin (nN N + 1 + 1)) : ℕ) (t i.castSucc.succ) := by
    intro i
    rw [hF1 i]
    exact hg0 _
  have hmid1 : ∀ i : Fin (nN N),
      nG b g N ((i.castSucc.succ : Fin (nN N + 1 + 1)) : ℕ) (t i.castSucc.succ) ≤ 1 / 2 := by
    intro i
    rw [hF1 i]
    exact hg1 _
  have hmid : ∏ i : Fin (nN N),
      nG b g N ((i.castSucc.succ : Fin (nN N + 1 + 1)) : ℕ) (t i.castSucc.succ) ≤
        (1 / 2 : ℝ) ^ nN N := by
    calc _ ≤ ∏ _i : Fin (nN N), (1 / 2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => hmid0 i) (fun i _ => hmid1 i)
      _ = (1 / 2 : ℝ) ^ nN N := by simp
  have hmid' : 0 ≤ ∏ i : Fin (nN N),
      nG b g N ((i.castSucc.succ : Fin (nN N + 1 + 1)) : ℕ) (t i.castSucc.succ) :=
    Finset.prod_nonneg (fun i _ => hmid0 i)
  calc _ ≤ (1 / (VN b N : ℝ)) * ((1 / 2 : ℝ) ^ nN N * (1 / (VN b N : ℝ))) :=
        mul_le_mul hF0 (mul_le_mul hmid hFl hFln (by positivity)) (mul_nonneg hmid' hFln) hV0
    _ = _ := by ring

lemma palin_identity' (b L : ℕ) (s t : ℕ → ℤ)
    (ht : ∀ j, t j = if j ≤ L then s j else s (2 * L - j)) :
    ∑ j ∈ range (2 * L + 1), t j * (b : ℤ) ^ j =
      ∑ k ∈ range (L + 1), s k * (Palprimes.cK b L k : ℤ) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : L + 1 ≤ 2 * L + 1),
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_succ (fun k => s k * (Palprimes.cK b L k : ℤ))]
  have hc : ∀ k ∈ range L, s k * (Palprimes.cK b L k : ℤ) =
      s k * (b : ℤ) ^ k + s k * (b : ℤ) ^ (2 * L - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp [Palprimes.cK, hk]
    ring
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ range L, t x * (b : ℤ) ^ x = ∑ x ∈ range L, s x * (b : ℤ) ^ x :=
    Finset.sum_congr rfl (fun x hx => by
      rw [Finset.mem_range] at hx
      simp [ht, show x ≤ L by omega])
  have h2 : t L = s L := by simp [ht]
  have h3 : (Palprimes.cK b L L : ℤ) = (b : ℤ) ^ L := by simp [Palprimes.cK]
  have h4 : ∑ k ∈ range (2 * L + 1 - (L + 1)), t (L + 1 + k) * (b : ℤ) ^ (L + 1 + k) =
      ∑ k ∈ range L, s k * (b : ℤ) ^ (2 * L - k) := by
    rw [show 2 * L + 1 - (L + 1) = L by omega,
      ← Finset.sum_range_reflect (fun k => s k * (b : ℤ) ^ (2 * L - k)) L]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [ht, show ¬ (L + 1 + k ≤ L) by omega, ite_false]
    rw [show 2 * L - (L + 1 + k) = L - 1 - k by omega,
      show 2 * L - (L - 1 - k) = L + 1 + k by omega]
  rw [h1, h2, h3, h4]
  ring

/-- The core sum of a symmetric digit combination is below `b^(2L+1)` in absolute value. -/
lemma core_bound' (b L : ℕ) (s : ℕ → ℤ) (hs : ∀ k ≤ L, |s k| ≤ (b : ℤ) - 1) :
    |∑ k ∈ range (L + 1), s k * (Palprimes.cK b L k : ℤ)| < (b : ℤ) ^ (2 * L + 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℤ, ∀ j, t j = if j ≤ L then s j else s (2 * L - j) :=
    ⟨fun j => if j ≤ L then s j else s (2 * L - j), fun j => rfl⟩
  rw [← palin_identity' b L s t ht]
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hbt : ∀ j ∈ range (2 * L + 1), |t j| ≤ (b : ℤ) - 1 := by
    intro j hj
    rw [mem_range] at hj
    rw [ht]
    split_ifs with h
    · exact hs j h
    · exact hs (2 * L - j) (by omega)
  have hgeom : ∑ j ∈ range (2 * L + 1), ((b : ℤ) - 1) * (b : ℤ) ^ j =
      (b : ℤ) ^ (2 * L + 1) - 1 := by
    rw [← Finset.mul_sum]
    linear_combination geom_sum_mul (b : ℤ) (2 * L + 1)
  calc |∑ j ∈ range (2 * L + 1), t j * (b : ℤ) ^ j|
      ≤ ∑ j ∈ range (2 * L + 1), |t j * (b : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range (2 * L + 1), |t j| * (b : ℤ) ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 j)]
    _ ≤ ∑ j ∈ range (2 * L + 1), ((b : ℤ) - 1) * (b : ℤ) ^ j :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hbt j hj) (pow_nonneg hb0 j)
    _ = (b : ℤ) ^ (2 * L + 1) - 1 := hgeom
    _ < (b : ℤ) ^ (2 * L + 1) := by linarith

/-- Digit vectors of T2 with equal value coincide. -/
lemma uniq_digits' (b N : ℕ) (hb : 3 ≤ b) (hN : 4 ≤ N) (t t' : Fin (nN N + 2) → ℕ)
    (ht : ∀ i : Fin (nN N + 2), t i < nB b N i) (ht' : ∀ i : Fin (nN N + 2), t' i < nB b N i)
    (hd : dval (nN N + 2) (nC b N) t = dval (nN N + 2) (nC b N) t') : t = t' := by
  have hf1 : 1 ≤ fN N := by unfold fN; omega
  have hfN : fN N ≤ N := by unfold fN; omega
  have hLf : nN N + fN N = N := by unfold nN; omega
  have hVle : VN b N ≤ b ^ fN N := by
    unfold VN
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have htop : b ^ (2 * N + 1 - fN N) = b ^ fN N * b ^ (2 * nN N + 1) := by
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ, ∀ i, s i = Tz (nN N + 2) t i - Tz (nN N + 2) t' i :=
    ⟨_, fun i => rfl⟩
  have hsum : ∑ i ∈ range (nN N + 2), s i * (nC b N i : ℤ) = 0 := by
    have h1 := dval_int (nN N + 2) (nC b N) t
    have h2 := dval_int (nN N + 2) (nC b N) t'
    have h3 : ∑ i ∈ range (nN N + 2), s i * (nC b N i : ℤ) =
        (dval (nN N + 2) (nC b N) t : ℤ) - (dval (nN N + 2) (nC b N) t' : ℤ) := by
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs]
      ring
    rw [h3, hd, sub_self]
  have hsb : ∀ i, i < nN N + 2 → -(nB b N i : ℤ) < s i ∧ s i < (nB b N i : ℤ) := by
    intro i hi
    have h1 : 0 ≤ Tz (nN N + 2) t i ∧ Tz (nN N + 2) t i < (nB b N i : ℤ) := by
      rw [Tz_lt _ _ _ hi]
      exact ⟨by positivity, by exact_mod_cast ht ⟨i, hi⟩⟩
    have h2 : 0 ≤ Tz (nN N + 2) t' i ∧ Tz (nN N + 2) t' i < (nB b N i : ℤ) := by
      rw [Tz_lt _ _ _ hi]
      exact ⟨by positivity, by exact_mod_cast ht' ⟨i, hi⟩⟩
    rw [hs]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hT0 := hsb 0 (by omega)
  have hVz : ((VN b N : ℕ) : ℤ) ≤ (b : ℤ) ^ fN N := by exact_mod_cast hVle
  rw [nB_zero'] at hT0
  have hs0abs : |s 0| < (b : ℤ) ^ fN N :=
    abs_lt.mpr ⟨by linarith [hT0.1], by linarith [hT0.2]⟩
  have hsplit : ∑ i ∈ range (nN N + 2), s i * (nC b N i : ℤ) =
      s 0 + (b : ℤ) ^ fN N * (∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ)
        + s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1)) := by
    rw [show nN N + 2 = nN N + 1 + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid : ∑ i ∈ range (nN N), s (i + 1) * (nC b N (i + 1) : ℤ) =
        (b : ℤ) ^ fN N * ∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [nC_core' b N (i + 1) (by omega) (by omega)]
      push_cast
      ring
    have htopc : (nC b N (nN N + 1) : ℤ) = (b : ℤ) ^ fN N * (b : ℤ) ^ (2 * nN N + 1) := by
      rw [nC_top', htop, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rw [hmid, htopc, nC_zero', Nat.cast_one]
    ring
  have h0eq : s 0 + (b : ℤ) ^ fN N * (∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ)
        + s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1)) = 0 := by
    rw [← hsplit]
    exact hsum
  have hdvd : (b : ℤ) ^ fN N ∣ s 0 :=
    ⟨-(∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ)
        + s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1)), by linear_combination h0eq⟩
  have hs0 : s 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hs0abs
  rw [hs0, zero_add] at h0eq
  have hb0 : (b : ℤ) ≠ 0 := by omega
  have hM : ∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ)
        + s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1) = 0 := by
    rcases mul_eq_zero.mp h0eq with h | h
    · exact absurd h (pow_ne_zero _ hb0)
    · exact h
  have hcore : ∑ k ∈ range (nN N + 1), s k * (Palprimes.cK b (nN N) k : ℤ) =
      ∑ i ∈ range (nN N), s (i + 1) * (Palprimes.cK b (nN N) (i + 1) : ℤ) := by
    rw [Finset.sum_range_succ', hs0, zero_mul, add_zero]
  have hbnd : ∀ k ≤ nN N, |s k| ≤ (b : ℤ) - 1 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      rw [hs0, abs_zero]
      omega
    · have hk2 := hsb k (by omega)
      rw [nB_core' b N k (by omega) hk] at hk2
      obtain ⟨h1, h2⟩ := hk2
      rw [abs_le]
      constructor <;> omega
  have hs1 : s (nN N + 1) = 0 := by
    have hbound := core_bound' b (nN N) s hbnd
    have hx : s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1) =
        -(∑ k ∈ range (nN N + 1), s k * (Palprimes.cK b (nN N) k : ℤ)) := by
      rw [hcore]
      linarith [hM]
    have hpos : (0 : ℤ) < (b : ℤ) ^ (2 * nN N + 1) := pow_pos (by omega) _
    have h2 : |s (nN N + 1) * (b : ℤ) ^ (2 * nN N + 1)| < (b : ℤ) ^ (2 * nN N + 1) := by
      rw [hx, abs_neg]
      exact hbound
    rw [abs_mul, abs_of_pos hpos] at h2
    have habs : |s (nN N + 1)| < 1 := by
      by_contra hc
      push_neg at hc
      nlinarith
    obtain ⟨h4, h5⟩ := abs_lt.mp habs
    omega
  have hkz : ∀ k ≤ nN N, s k = 0 := by
    have hsumz : ∑ k ∈ range (nN N + 1), s k * (Palprimes.cK b (nN N) k : ℤ) = 0 := by
      rw [hcore]
      rw [hs1, zero_mul, add_zero] at hM
      exact hM
    have hbd2 : ∀ k ≤ nN N, |s k| ≤ 2 * (b : ℤ) - 2 := fun k hk => by
      have := hbnd k hk
      have hb1 : (3 : ℤ) ≤ b := by exact_mod_cast hb
      linarith
    exact sum_cK_eq_zero b (nN N) (by omega) s hbd2 hsumz
  funext i
  have hz : s i = 0 := by
    by_cases h : (i : ℕ) ≤ nN N
    · exact hkz (i : ℕ) h
    · have h' : (i : ℕ) = nN N + 1 := by
        have := i.isLt
        omega
      rw [h']
      exact hs1
  rw [hs, Tz_fin, Tz_fin] at hz
  omega

end KappaP.N15

open KappaP KappaP.N15 Finset in
theorem KappaP.itemN15 : KappaP.ItemN15 := by
  unfold KappaP.ItemN15
  intro b N n g hb hN hg0 hg1
  unfold aN dlaw
  have hM : (1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2 =
      (1 / (VN b N : ℝ)) * (1 / 2) ^ nN N * (1 / (VN b N : ℝ)) := by
    ring
  rw [hM, ← Finset.sum_filter]
  have hcard : ((dbox (nN N + 2) (nB b N)).filter
      (fun t => dval (nN N + 2) (nC b N) t = n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, mem_dbox_iff] at ht ht'
    exact uniq_digits' b N hb hN t t' ht.1 ht'.1 (ht.2.trans ht'.2.symm)
  have hnn : (0 : ℝ) ≤ (1 / (VN b N : ℝ)) * (1 / 2) ^ nN N * (1 / (VN b N : ℝ)) := by
    positivity
  have hsc := Finset.sum_le_card_nsmul
    ((dbox (nN N + 2) (nB b N)).filter (fun t => dval (nN N + 2) (nC b N) t = n))
    (fun t => ∏ i : Fin (nN N + 2), nG b g N i (t i))
    ((1 / (VN b N : ℝ)) * (1 / 2) ^ nN N * (1 / (VN b N : ℝ)))
    (fun t ht => by
      rw [Finset.mem_filter, mem_dbox_iff] at ht
      exact term_bound' b N g hg0 hg1 t)
  rw [nsmul_eq_mul] at hsc
  exact hsc.trans (mul_le_of_le_one_left hnn (by exact_mod_cast hcard))

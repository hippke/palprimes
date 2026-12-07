import KappaP.Statements

open KappaOmega2 (IsDigitWeight)

namespace KappaP.N14
open Finset

lemma one_le_VN (b N : ℕ) (hb : 3 ≤ b) : 1 ≤ KappaP.VN b N := by
  unfold KappaP.VN
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

/-- The digit weights of T2 (as in N03). -/
lemma weights (b N : ℕ) (g : ℕ → ℝ) (hb : 3 ≤ b) (hg : IsDigitWeight b g)
    (hD04 : KappaP.ItemD04) (i : ℕ) (hi : i < KappaP.nN N + 2) :
    IsDigitWeight (KappaP.nB b N i) (KappaP.nG b g N i) := by
  have hD := hD04 (KappaP.VN b N) (one_le_VN b N hb)
  by_cases h0 : i = 0
  · subst h0
    have e1 : KappaP.nB b N 0 = KappaP.VN b N := by simp [KappaP.nB]
    have e2 : KappaP.nG b g N 0 = KappaP.unifW (KappaP.VN b N) := by simp [KappaP.nG]
    rw [e1, e2]
    exact hD.2.2.1
  · by_cases hle : i ≤ KappaP.nN N
    · have e1 : KappaP.nB b N i = b := by simp [KappaP.nB, h0, hle]
      have e2 : KappaP.nG b g N i = g := by simp [KappaP.nG, h0, hle]
      rw [e1, e2]
      exact hg
    · have e1 : KappaP.nB b N i = 2 * KappaP.VN b N := by simp [KappaP.nB, h0, hle]
      have e2 : KappaP.nG b g N i = KappaP.hiW (KappaP.VN b N) := by simp [KappaP.nG, h0, hle]
      rw [e1, e2]
      exact hD.2.2.2.1

/-- Value of a digit vector with the digit `i₀` replaced by `w`. -/
lemma dval_upd {j : ℕ} (c : ℕ → ℕ) (t : Fin j → ℕ) (i₀ : Fin j) (w : ℕ) :
    KappaP.dval j c (Function.update t i₀ w) =
      w * c i₀ + ∑ i ∈ univ.erase i₀, t i * c i := by
  unfold KappaP.dval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  · rw [Function.update_self]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Among `r` consecutive blocks one can always pick a residue `s` with `r k + s + R` coprime to `r`. -/
lemma exists_block (r R : ℕ) (hr : 2 ≤ r) :
    ∃ s, s < r ∧ ∀ k : ℕ, Nat.Coprime (r * k + s + R) r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  refine ⟨(m * R + 1) % (m + 1), Nat.mod_lt _ (by omega), fun k => ?_⟩
  have h2 : (m * R + 1) % (m + 1) + R ≡ m * R + 1 + R [MOD m + 1] :=
    (Nat.mod_modEq _ _).add_right R
  have h3 : m * R + 1 + R = 1 + (m + 1) * R := by ring
  rw [h3] at h2
  have h5 : ((m * R + 1) % (m + 1) + R) % (m + 1) = 1 := by
    unfold Nat.ModEq at h2
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
  have h6 : Nat.Coprime ((m * R + 1) % (m + 1) + R) (m + 1) := by
    have hd := Nat.mod_add_div ((m * R + 1) % (m + 1) + R) (m + 1)
    rw [h5] at hd
    rw [← hd]
    exact (Nat.coprime_add_mul_left_left 1 (m + 1) _).mpr (Nat.coprime_one_left _)
  have h7 : (m + 1) * k + (m * R + 1) % (m + 1) + R
      = (m + 1) * k + ((m * R + 1) % (m + 1) + R) := by ring
  rw [h7]
  exact (Nat.coprime_mul_left_add_left _ _ _).mpr h6

/-- At least `V / r` of the `w < V` have `w + R` coprime to `r`. -/
lemma block_lower (r V R : ℕ) (hr : 2 ≤ r) (hV : 2 * r ≤ V) :
    ((V / r : ℕ) : ℝ) * (1 / (V : ℝ)) ≤
      ∑ w ∈ range V, if Nat.Coprime (w + R) r then 1 / (V : ℝ) else 0 := by
  obtain ⟨s, hs, hcop⟩ := exists_block r R hr
  have hr0 : 0 < r := by omega
  have hsub : (range (V / r)).image (fun k => r * k + s) ⊆ range V := by
    intro w hw
    rw [mem_image] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    rw [mem_range] at hk ⊢
    have h1 : (k + 1) * r ≤ V / r * r := Nat.mul_le_mul_right _ hk
    have h2 : V / r * r ≤ V := Nat.div_mul_le_self V r
    nlinarith
  calc ((V / r : ℕ) : ℝ) * (1 / (V : ℝ))
      = ∑ k ∈ range (V / r), (1 / (V : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ w ∈ (range (V / r)).image (fun k => r * k + s),
          (if Nat.Coprime (w + R) r then 1 / (V : ℝ) else 0) := by
        rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hr0 (Nat.add_right_cancel h))]
        apply sum_congr rfl
        intro k _
        rw [if_pos (hcop k)]
    _ ≤ ∑ w ∈ range V, if Nat.Coprime (w + R) r then 1 / (V : ℝ) else 0 := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        split_ifs <;> positivity

/-- `1 / (2r) ≤ (V / r) / V` when `2r ≤ V`. -/
lemma q_bound (r V : ℕ) (hr : 2 ≤ r) (hV : 2 * r ≤ V) :
    1 / (2 * (r : ℝ)) ≤ ((V / r : ℕ) : ℝ) * (1 / (V : ℝ)) := by
  have hr0 : 0 < r := by omega
  have hq2 : 2 ≤ V / r := (Nat.le_div_iff_mul_le hr0).mpr hV
  have hd := Nat.div_add_mod V r
  have hm := Nat.mod_lt V hr0
  have hmul : r * 1 ≤ r * (V / r) := Nat.mul_le_mul_left r (by omega)
  have hVq : V ≤ 2 * r * (V / r) := by nlinarith
  have hVqR : (V : ℝ) ≤ 2 * (r : ℝ) * ((V / r : ℕ) : ℝ) := by exact_mod_cast hVq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hV' : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have e : ((V / r : ℕ) : ℝ) * (1 / (V : ℝ)) = ((V / r : ℕ) : ℝ) / (V : ℝ) := by ring
  rw [e, div_le_div_iff₀ (by linarith) hV']
  nlinarith

/-- `b³ - b ≥ b + 2` for `b ≥ 3`. -/
lemma bigB_ge (b : ℕ) (hb : 3 ≤ b) : b + 2 ≤ Palprimes.bigB b := by
  unfold Palprimes.bigB
  have h9 : 9 ≤ b * b := by nlinarith
  have h3 : b ^ 3 = b * (b * b) := by ring
  have key : 2 * b + 2 ≤ b * (b * b) := by nlinarith
  rw [h3]
  omega

/-- `V = b^(f-1) ≥ 2 (b³ - b)` once `f ≥ 5`. -/
lemma VN_ge (b N : ℕ) (hb : 3 ≤ b) (hf : 5 ≤ KappaP.fN N) :
    2 * Palprimes.bigB b ≤ KappaP.VN b N := by
  unfold KappaP.VN Palprimes.bigB
  have h4 : b ^ 4 ≤ b ^ (KappaP.fN N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 * b ^ 3 ≤ b ^ 4 := by
    have e : b ^ 4 = b * b ^ 3 := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The top digit of T2 has coefficient `b^(2N+1-f)`. -/
lemma nC_top (b N i : ℕ) (h : i = KappaP.nN N + 1) :
    KappaP.nC b N i = b ^ (2 * N + 1 - KappaP.fN N) := by
  unfold KappaP.nC
  rw [if_neg (show ¬ (i = 0) by omega), if_neg (show ¬ (i ≤ KappaP.nN N) by omega)]

lemma nB_top (b N i : ℕ) (h : i = KappaP.nN N + 1) :
    KappaP.nB b N i = 2 * KappaP.VN b N := by
  unfold KappaP.nB
  rw [if_neg (show ¬ (i = 0) by omega), if_neg (show ¬ (i ≤ KappaP.nN N) by omega)]

lemma nG_top (b : ℕ) (g : ℕ → ℝ) (N i : ℕ) (h : i = KappaP.nN N + 1) :
    KappaP.nG b g N i = KappaP.hiW (KappaP.VN b N) := by
  unfold KappaP.nG
  rw [if_neg (show ¬ (i = 0) by omega), if_neg (show ¬ (i ≤ KappaP.nN N) by omega)]

/-- Digit sets: the top digit ranges over `[V, 2V)`, the others over `[0, B i)`. -/
def sT (b N : ℕ) (i : Fin (KappaP.nN N + 2)) : Finset ℕ :=
  if (i : ℕ) = KappaP.nN N + 1 then Ico (KappaP.VN b N) (2 * KappaP.VN b N)
  else range (KappaP.nB b N i)

/-- The digit vectors with top digit in `[V, 2V)`. -/
def TT (b N : ℕ) : Finset (Fin (KappaP.nN N + 2) → ℕ) := Fintype.piFinset (sT b N)

lemma TT_sub (b N : ℕ) : TT b N ⊆ KappaP.dbox (KappaP.nN N + 2) (KappaP.nB b N) := by
  intro t ht
  unfold TT at ht
  rw [Fintype.mem_piFinset] at ht
  unfold KappaP.dbox
  rw [Fintype.mem_piFinset]
  intro i
  have h := ht i
  unfold sT at h
  split_ifs at h with hi
  · rw [mem_range, nB_top b N (i : ℕ) hi]
    have := mem_Ico.mp h
    omega
  · exact h

lemma TT_closed (b N : ℕ) (i₀ : Fin (KappaP.nN N + 2)) (hi₀ : (i₀ : ℕ) = 0) :
    ∀ t ∈ TT b N, ∀ w ∈ range (KappaP.nB b N i₀), Function.update t i₀ w ∈ TT b N := by
  intro t ht w hw
  unfold TT at ht ⊢
  rw [Fintype.mem_piFinset] at ht ⊢
  intro i
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    unfold sT
    rw [if_neg (show ¬ ((i₀ : ℕ) = KappaP.nN N + 1) by omega)]
    exact hw
  · exact ht i

/-- The product of the digit weights summed over `TT b N` is `1`. -/
lemma prod_TT (b : ℕ) (g : ℕ → ℝ) (N : ℕ) (hVpos : 1 ≤ KappaP.VN b N)
    (hw : ∀ i < KappaP.nN N + 2, IsDigitWeight (KappaP.nB b N i) (KappaP.nG b g N i)) :
    ∑ t ∈ TT b N, ∏ i : Fin (KappaP.nN N + 2), KappaP.nG b g N (i : ℕ) (t i) = 1 := by
  have h := Finset.prod_univ_sum (sT b N)
    (fun (i : Fin (KappaP.nN N + 2)) (w : ℕ) => KappaP.nG b g N (i : ℕ) w)
  beta_reduce at h
  unfold TT
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : (i : ℕ) = KappaP.nN N + 1
  · have hs : sT b N i = Ico (KappaP.VN b N) (2 * KappaP.VN b N) := by
      unfold sT
      rw [if_pos hi]
    rw [hs, nG_top b g N (i : ℕ) hi]
    have hV0 : (KappaP.VN b N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < KappaP.VN b N := by exact_mod_cast (show 0 < KappaP.VN b N by omega)
      exact ne_of_gt this
    have hsum : ∑ w ∈ Ico (KappaP.VN b N) (2 * KappaP.VN b N), KappaP.hiW (KappaP.VN b N) w
        = ∑ w ∈ Ico (KappaP.VN b N) (2 * KappaP.VN b N), (1 / (KappaP.VN b N : ℝ)) := by
      apply sum_congr rfl
      intro w hw
      unfold KappaP.hiW
      rw [if_pos (mem_Ico.mp hw)]
    rw [hsum, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have e : 2 * KappaP.VN b N - KappaP.VN b N = KappaP.VN b N := by omega
    rw [e]
    field_simp
  · have hs : sT b N i = range (KappaP.nB b N (i : ℕ)) := by
      unfold sT
      rw [if_neg hi]
    rw [hs]
    have hi' := hw (i : ℕ) i.isLt
    unfold IsDigitWeight at hi'
    exact hi'.2

end KappaP.N14

open KappaP KappaP.N14 Finset in
open KappaOmega2 (IsDigitWeight) in
theorem KappaP.itemN14 : KappaP.ItemN14 := by
  unfold KappaP.ItemN14
  intro hD04 hD07 hN01 hSupp b g hb hg
  unfold KappaP.FamMass
  have hr2 : 2 ≤ Palprimes.bigB b := by have := bigB_ge b hb; omega
  have hr0 : (0 : ℝ) < (Palprimes.bigB b : ℝ) := by
    exact_mod_cast (show 0 < Palprimes.bigB b by omega)
  refine ⟨1 / (2 * (Palprimes.bigB b : ℝ)), div_pos one_pos (by linarith), 20, fun N hN => ?_⟩
  have hf5 : 5 ≤ KappaP.fN N := by unfold KappaP.fN; omega
  have hfN : KappaP.fN N ≤ 2 * N + 1 := by unfold KappaP.fN; omega
  have hV2 : 2 * Palprimes.bigB b ≤ KappaP.VN b N := VN_ge b N hb hf5
  have hVpos : 1 ≤ KappaP.VN b N := by omega
  have hw : ∀ i < KappaP.nN N + 2, IsDigitWeight (KappaP.nB b N i) (KappaP.nG b g N i) :=
    fun i hi => weights b N g hb hg hD04 i hi
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (KappaP.nN N + 2), (i₀ : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hB0 : KappaP.nB b N 0 = KappaP.VN b N := by simp [KappaP.nB]
  have hG0 : KappaP.nG b g N 0 = KappaP.unifW (KappaP.VN b N) := by simp [KappaP.nG]
  have hc0 : KappaP.nC b N 0 = 1 := by simp [KappaP.nC]
  have hprod := prod_TT b g N hVpos hw
  have hmass : ∀ t ∈ TT b N, 1 / (2 * (Palprimes.bigB b : ℝ)) ≤
      ∑ w ∈ range (KappaP.nB b N i₀),
        if KappaP.dval (KappaP.nN N + 2) (KappaP.nC b N) (Function.update t i₀ w)
            ∈ Sfam b (b ^ (2 * N + 1))
        then KappaP.nG b g N i₀ w else 0 := by
    intro t ht
    rw [hi₀, hB0, hG0]
    have hc0' : KappaP.nC b N (i₀ : ℕ) = 1 := by rw [hi₀]; exact hc0
    obtain ⟨R, hR⟩ : ∃ R, R = ∑ i ∈ univ.erase i₀, t i * KappaP.nC b N i := ⟨_, rfl⟩
    have hdv : ∀ w, KappaP.dval (KappaP.nN N + 2) (KappaP.nC b N) (Function.update t i₀ w)
        = w + R := by
      intro w
      rw [dval_upd, hc0', mul_one, hR]
    -- the top index `a`
    obtain ⟨a, ha⟩ : ∃ a : Fin (KappaP.nN N + 2), (a : ℕ) = KappaP.nN N + 1 :=
      ⟨⟨KappaP.nN N + 1, by omega⟩, rfl⟩
    have hia : a ∈ univ.erase i₀ := by
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro h
      have h' : (a : ℕ) = (i₀ : ℕ) := by rw [h]
      omega
    have hVt : KappaP.VN b N ≤ t a := by
      have h1 := Fintype.mem_piFinset.mp ht a
      unfold sT at h1
      rw [if_pos ha] at h1
      exact (mem_Ico.mp h1).1
    have hsingle : t a * KappaP.nC b N (a : ℕ) ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (f := fun i : Fin (KappaP.nN N + 2) => t i * KappaP.nC b N i)
        (fun i _ => Nat.zero_le _) hia
    have hprod2 : KappaP.VN b N * b ^ (2 * N + 1 - KappaP.fN N) = b ^ (2 * N) := by
      unfold KappaP.VN
      rw [← pow_add]
      congr 1
      omega
    have hRb : b ^ (2 * N) ≤ R := by
      calc b ^ (2 * N) = KappaP.VN b N * KappaP.nC b N (a : ℕ) := by
            rw [ha, nC_top b N _ rfl, hprod2]
        _ ≤ t a * KappaP.nC b N (a : ℕ) := Nat.mul_le_mul_right _ hVt
        _ ≤ R := hsingle
    have hbpow : b ≤ b ^ (2 * N) := Nat.le_self_pow (by omega) b
    have hR2 : 2 ≤ R := by omega
    have hX : ∀ w < KappaP.VN b N, w + R < b ^ (2 * N + 1) := by
      intro w hw
      have hmem := TT_sub b N (TT_closed b N i₀ hi₀ t ht w
        (by rw [hi₀, hB0]; exact mem_range.mpr hw))
      have := hN01 b N hb (by omega) _ hmem
      rw [hdv] at this
      exact this
    calc 1 / (2 * (Palprimes.bigB b : ℝ))
        ≤ ((KappaP.VN b N / Palprimes.bigB b : ℕ) : ℝ) * (1 / (KappaP.VN b N : ℝ)) :=
          q_bound _ _ hr2 hV2
      _ ≤ ∑ w ∈ range (KappaP.VN b N),
            if Nat.Coprime (w + R) (Palprimes.bigB b) then 1 / (KappaP.VN b N : ℝ) else 0 :=
          block_lower _ _ _ hr2 hV2
      _ = ∑ w ∈ range (KappaP.VN b N),
            if KappaP.dval (KappaP.nN N + 2) (KappaP.nC b N) (Function.update t i₀ w)
                ∈ Sfam b (b ^ (2 * N + 1))
            then KappaP.unifW (KappaP.VN b N) w else 0 := by
          apply sum_congr rfl
          intro w hw
          have hwV : w < KappaP.VN b N := mem_range.mp hw
          have hiff : w + R ∈ Sfam b (b ^ (2 * N + 1)) ↔ Nat.Coprime (w + R) (Palprimes.bigB b) := by
            unfold Sfam
            rw [mem_filter, mem_Ico]
            constructor
            · intro h
              exact h.2
            · intro h
              exact ⟨⟨by omega, hX w hwV⟩, h⟩
          rw [hdv w]
          unfold KappaP.unifW
          rw [if_pos hwV]
          by_cases hc : Nat.Coprime (w + R) (Palprimes.bigB b)
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have key := hD07 (KappaP.nN N + 2) (KappaP.nB b N) (KappaP.nC b N) (KappaP.nG b g N) i₀
    (Sfam b (b ^ (2 * N + 1))) (1 / (2 * (Palprimes.bigB b : ℝ))) (TT b N) hw
    (TT_sub b N) (TT_closed b N i₀ hi₀) hmass
  rw [hprod, mul_one] at key
  exact key

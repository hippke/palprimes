import KappaP.Statements

open KappaOmega2 (IsDigitWeight)

namespace KappaP.K12
open Finset

/-- The coefficient `c_0 = 1 + b^(2N)` of the outermost digit. -/
lemma kC_zero (b N : ℕ) (hN : 0 < N) (hm : 0 < mK N) : kC b N 0 = 1 + b ^ (2 * N) := by
  simp [kC, Palprimes.cK, hm, hN]

/-- Every coefficient `c_k`, `1 ≤ k ≤ m`, is a multiple of `b`. -/
lemma kC_dvd (b N k : ℕ) (hN : 0 < N) (hk : 1 ≤ k) (hkm : k ≤ mK N) : b ∣ kC b N k := by
  unfold kC
  split_ifs with h
  · unfold Palprimes.cK
    split_ifs with h2
    · exact dvd_add (dvd_pow_self b (by omega)) (dvd_pow_self b (by omega))
    · exact dvd_pow_self b (by omega)
  · exact dvd_pow_self b (by omega)

lemma bigB_eq (b : ℕ) : Palprimes.bigB b = b * (b ^ 2 - 1) := by
  unfold Palprimes.bigB
  rw [Nat.mul_sub, mul_one, ← pow_succ']

lemma sq_mod (q : ℕ) (hq : 2 ≤ q) : (q + 1) % q = 1 := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < q by omega)]

/-- Among the `w < W`, at least `⌊W/q⌋` satisfy `A + w c ≡ 1 (mod q)`, when `c² ≡ 1 (mod q)`. -/
lemma count_mod (q A c W : ℕ) (hq : 2 ≤ q) (hc : c * c % q = 1) :
    W / q ≤ ((range W).filter (fun w => (A + w * c) % q = 1)).card := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : ZMod q, x = (1 - (A : ZMod q)) * (c : ZMod q) := ⟨_, rfl⟩
  have hcc : (c : ZMod q) * (c : ZMod q) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (c * c) 1 q).2
      (by rw [hc, Nat.mod_eq_of_lt (show 1 < q by omega)])
    push_cast at h
    exact h
  have hgood : ∀ j : ℕ, (A + (x.val + q * j) * c) % q = 1 := by
    intro j
    have hcast : ((A + (x.val + q * j) * c : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hx]
      linear_combination (1 - (A : ZMod q)) * hcc
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    exact hcast.trans (Nat.mod_eq_of_lt (show 1 < q by omega))
  have hxlt : x.val < q := ZMod.val_lt x
  have hsub : (range (W / q)).image (fun j => x.val + q * j) ⊆
      (range W).filter (fun w => (A + w * c) % q = 1) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    have hj' := Finset.mem_range.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hgood j⟩
    have h1 : q * (j + 1) ≤ q * (W / q) := Nat.mul_le_mul_left q hj'
    have h2 : q * (W / q) ≤ W := Nat.mul_div_le W q
    have h3 : x.val + q * j < q * (j + 1) := by rw [mul_add, mul_one]; omega
    omega
  have hinj : Set.InjOn (fun j => x.val + q * j) (range (W / q) : Set ℕ) := by
    intro i _ j _ h
    simp only at h
    have : q * i = q * j := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  calc W / q = ((range (W / q)).image (fun j => x.val + q * j)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- The outer-digit part of a digit vector: `∑_{i<m} t_i c_i`. -/
def K12A (b N : ℕ) (t : Fin (mK N + 1) → ℕ) : ℕ :=
  ∑ i : Fin (mK N), t (Fin.castSucc i) * kC b N (i : ℕ)

/-- The value of a vector whose last digit is replaced by `w`. -/
lemma dval_last (b N : ℕ) (t : Fin (mK N + 1) → ℕ) (w : ℕ) :
    dval (mK N + 1) (kC b N) (Function.update t (Fin.last (mK N)) w) =
      K12A b N t + w * b ^ mK N := by
  unfold dval K12A
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hne : Fin.castSucc i ≠ Fin.last (mK N) := (Fin.castSucc_lt_last i).ne
    rw [Function.update_of_ne hne, Fin.val_castSucc]
  · simp [kC]

/-- Modulo `b`, the value is `1` when the first digit is `1`. -/
lemma mod_b (b N : ℕ) (hb : 3 ≤ b) (hN : 0 < N) (hm : 0 < mK N) (t : Fin (mK N + 1) → ℕ)
    (ht0 : t 0 = 1) (w : ℕ) : (K12A b N t + w * b ^ mK N) % b = 1 := by
  have hX : ((K12A b N t + w * b ^ mK N : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := by
    unfold K12A
    rw [Nat.cast_add, Nat.cast_sum, Finset.sum_eq_single (⟨0, hm⟩ : Fin (mK N))]
    · have hc0 : Fin.castSucc (⟨0, hm⟩ : Fin (mK N)) = 0 := Fin.ext (by simp)
      rw [hc0, ht0]
      simp [kC_zero b N hN hm, zero_pow (show 2 * N ≠ 0 by omega),
        zero_pow (show mK N ≠ 0 by omega)]
    · intro i _ hi
      have hi1 : 1 ≤ (i : ℕ) := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
        · exact absurd (Fin.ext h) hi
        · exact h
      have hd : b ∣ kC b N (i : ℕ) := kC_dvd b N (i : ℕ) hN hi1 i.isLt.le
      simp [(ZMod.natCast_eq_zero_iff _ _).2 hd]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).1 hX).trans (Nat.mod_eq_of_lt (show 1 < b by omega))

/-- The digit sets: the digit `0` is fixed to `{1}`, the others run over their ranges. -/
def K12fac (b N : ℕ) (i : Fin (mK N + 1)) : Finset ℕ :=
  if (i : ℕ) = 0 then {1} else range (kB b N (i : ℕ))

/-- The digit vectors with first digit `1`. -/
def K12T (b N : ℕ) : Finset (Fin (mK N + 1) → ℕ) := Fintype.piFinset (K12fac b N)

lemma T_mem (b N : ℕ) (hm : 0 < mK N) (hb : 3 ≤ b) (t : Fin (mK N + 1) → ℕ)
    (ht : t ∈ K12T b N) (i : Fin (mK N + 1)) : t i ∈ range (kB b N (i : ℕ)) := by
  unfold K12T at ht
  rw [Fintype.mem_piFinset] at ht
  have h := ht i
  unfold K12fac at h
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0, Finset.mem_singleton] at h
    have hlt : (i : ℕ) < mK N := by omega
    have hk : kB b N (i : ℕ) = b := by unfold kB; rw [if_pos hlt]
    rw [h, hk, Finset.mem_range]
    omega
  · rw [if_neg h0] at h
    exact h

lemma T_zero (b N : ℕ) (t : Fin (mK N + 1) → ℕ) (ht : t ∈ K12T b N) : t 0 = 1 := by
  unfold K12T at ht
  rw [Fintype.mem_piFinset] at ht
  have h := ht 0
  simpa [K12fac] using h

lemma update_mem (b N : ℕ) (hm : 0 < mK N) (hb : 3 ≤ b) (t : Fin (mK N + 1) → ℕ)
    (ht : t ∈ K12T b N) (w : ℕ) (hw : w < WK b N) :
    Function.update t (Fin.last (mK N)) w ∈ dbox (mK N + 1) (kB b N) := by
  rw [dbox, Fintype.mem_piFinset]
  intro i
  by_cases hi : i = Fin.last (mK N)
  · rw [hi, Function.update_self]
    have hk : kB b N (Fin.last (mK N) : ℕ) = WK b N := by simp [kB]
    rw [hk, Finset.mem_range]
    exact hw
  · rw [Function.update_of_ne hi]
    exact T_mem b N hm hb t ht i

lemma update_T (b N : ℕ) (hm : 0 < mK N) (t : Fin (mK N + 1) → ℕ) (ht : t ∈ K12T b N) (w : ℕ)
    (hw : w ∈ range (kB b N (Fin.last (mK N) : ℕ))) :
    Function.update t (Fin.last (mK N)) w ∈ K12T b N := by
  unfold K12T at ht ⊢
  rw [Fintype.mem_piFinset] at ht ⊢
  intro i
  by_cases hi : i = Fin.last (mK N)
  · rw [hi, Function.update_self]
    unfold K12fac
    have h0 : ¬ ((Fin.last (mK N) : Fin (mK N + 1)) : ℕ) = 0 := by
      rw [Fin.val_last]; omega
    rw [if_neg h0]
    exact hw
  · rw [Function.update_of_ne hi]
    exact ht i

/-- The sum of the products of the weights over the digit vectors with first digit `1` is `g 1`. -/
lemma sum_T (b N : ℕ) (g : ℕ → ℝ) (hb : 3 ≤ b) (hg : IsDigitWeight b g) (hm : 0 < mK N)
    (hU : IsDigitWeight (WK b N) (unifW (WK b N))) :
    ∑ t ∈ K12T b N, ∏ i : Fin (mK N + 1), kG b g N (i : ℕ) (t i) = g 1 := by
  have hL : ∏ i : Fin (mK N + 1), ∑ a ∈ K12fac b N i, kG b g N (i : ℕ) a = g 1 := by
    rw [Finset.prod_eq_single (0 : Fin (mK N + 1))]
    · have h0 : K12fac b N 0 = {1} := by simp [K12fac]
      rw [h0, Finset.sum_singleton]
      simp [kG, hm]
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by rw [h]; simp))
      have hle : (i : ℕ) ≤ mK N := by have := i.isLt; omega
      unfold K12fac
      rw [if_neg hi0]
      by_cases hlt : (i : ℕ) < mK N
      · have hk : kB b N (i : ℕ) = b := by unfold kB; rw [if_pos hlt]
        have hk2 : kG b g N (i : ℕ) = g := by unfold kG; rw [if_pos hlt]
        rw [hk, hk2]
        exact hg.2
      · have hk : kB b N (i : ℕ) = WK b N := by unfold kB; rw [if_neg hlt]
        have hk2 : kG b g N (i : ℕ) = unifW (WK b N) := by unfold kG; rw [if_neg hlt]
        rw [hk, hk2]
        exact hU.2
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h : ∏ i : Fin (mK N + 1), ∑ a ∈ K12fac b N i, kG b g N (i : ℕ) a =
      ∑ t ∈ K12T b N, ∏ i : Fin (mK N + 1), kG b g N (i : ℕ) (t i) :=
    Finset.prod_univ_sum (K12fac b N) (fun i a => kG b g N (i : ℕ) a)
  rw [← h, hL]

/-- The sum over the middle digit of the indicator, for a uniform weight. -/
lemma sum_unif_ite (W : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ w ∈ range W, (if P w then unifW W w else 0) =
      (((range W).filter P).card : ℝ) * (1 / (W : ℝ)) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have h : ∑ w ∈ (range W).filter P, unifW W w = ∑ w ∈ (range W).filter P, (1 / (W : ℝ)) := by
    apply Finset.sum_congr rfl
    intro w hw
    unfold unifW
    rw [if_pos (Finset.mem_range.1 (Finset.mem_filter.1 hw).1)]
  rw [h, Finset.sum_const, nsmul_eq_mul]

/-- The lower bound for one digit vector `t` with first digit `1`. -/
lemma lower_t (b N : ℕ) (g : ℕ → ℝ) (hb : 3 ≤ b) (hN : 0 < N) (hm : 0 < mK N)
    (hK : ∀ t ∈ dbox (mK N + 1) (kB b N), dval (mK N + 1) (kC b N) t < b ^ (2 * N + 1))
    (t : Fin (mK N + 1) → ℕ) (ht : t ∈ K12T b N) :
    ((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ) ≤
      ∑ w ∈ range (kB b N (Fin.last (mK N) : ℕ)),
        if dval (mK N + 1) (kC b N) (Function.update t (Fin.last (mK N)) w) ∈
            Sfam b (b ^ (2 * N + 1))
        then kG b g N (Fin.last (mK N) : ℕ) w else 0 := by
  have hlast : (Fin.last (mK N) : ℕ) = mK N := Fin.val_last _
  have hkB : kB b N (Fin.last (mK N) : ℕ) = WK b N := by rw [hlast]; simp [kB]
  have hkG : ∀ w, kG b g N (Fin.last (mK N) : ℕ) w = unifW (WK b N) w := by
    intro w
    rw [hlast]
    simp [kG]
  rw [hkB]
  simp only [hkG]
  have h9 : 9 ≤ b ^ 2 := by nlinarith
  have hq2 : 2 ≤ b ^ 2 - 1 := by omega
  have hb2 : b ^ 2 % (b ^ 2 - 1) = 1 := by
    have h := sq_mod (b ^ 2 - 1) hq2
    rwa [show b ^ 2 - 1 + 1 = b ^ 2 by omega] at h
  have hcc : b ^ mK N * b ^ mK N % (b ^ 2 - 1) = 1 := by
    have e : b ^ mK N * b ^ mK N = (b ^ 2) ^ mK N := by ring
    rw [e, Nat.pow_mod, hb2, one_pow, Nat.mod_eq_of_lt (show 1 < b ^ 2 - 1 by omega)]
  have hcount : WK b N / (b ^ 2 - 1) ≤
      ((range (WK b N)).filter (fun w => dval (mK N + 1) (kC b N)
        (Function.update t (Fin.last (mK N)) w) ∈ Sfam b (b ^ (2 * N + 1)))).card := by
    refine le_trans (count_mod (b ^ 2 - 1) (K12A b N t) (b ^ mK N) (WK b N) hq2 hcc)
      (Finset.card_le_card ?_)
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    obtain ⟨hwr, hmod⟩ := hw
    have hwW : w < WK b N := Finset.mem_range.1 hwr
    refine ⟨hwr, ?_⟩
    rw [dval_last]
    have hmemd := update_mem b N hm hb t ht w hwW
    have hlt := hK _ hmemd
    rw [dval_last] at hlt
    have hbmod : (K12A b N t + w * b ^ mK N) % b = 1 :=
      mod_b b N hb hN hm t (T_zero b N t ht) w
    have hA : 1 + b ^ (2 * N) ≤ K12A b N t := by
      have h := Finset.single_le_sum
        (f := fun i : Fin (mK N) => t (Fin.castSucc i) * kC b N (i : ℕ))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin (mK N)))
      have hc0 : Fin.castSucc (⟨0, hm⟩ : Fin (mK N)) = 0 := Fin.ext (by simp)
      simp only [hc0, T_zero b N t ht, kC_zero b N hN hm, one_mul] at h
      unfold K12A
      exact h
    have hpos : 1 ≤ b ^ (2 * N) := Nat.one_le_pow _ _ (by omega)
    have hge : 2 ≤ K12A b N t + w * b ^ mK N := by omega
    have hcb : Nat.Coprime b (K12A b N t + w * b ^ mK N) := by
      unfold Nat.Coprime
      rw [Nat.gcd_rec, hbmod, Nat.gcd_one_left]
    have hcq : Nat.Coprime (b ^ 2 - 1) (K12A b N t + w * b ^ mK N) := by
      unfold Nat.Coprime
      rw [Nat.gcd_rec, hmod, Nat.gcd_one_left]
    unfold Sfam
    rw [Finset.mem_filter, Finset.mem_Ico, bigB_eq]
    exact ⟨⟨hge, hlt⟩, Nat.Coprime.mul_right hcb.symm hcq.symm⟩
  rw [sum_unif_ite (WK b N)]
  rw [mul_one_div]
  gcongr

end KappaP.K12

open KappaP KappaP.K12 Finset in
open KappaOmega2 (IsDigitWeight) in
theorem KappaP.itemK12 : KappaP.ItemK12 := by
  unfold KappaP.ItemK12
  intro hD04 hD07 hK01 b g hb hg hg1
  have h9 : 9 ≤ b ^ 2 := by nlinarith
  have hqR : (0 : ℝ) < ((b ^ 2 - 1 : ℕ) : ℝ) := by
    have : 0 < b ^ 2 - 1 := by omega
    exact_mod_cast this
  refine ⟨g 1 / (2 * ((b ^ 2 - 1 : ℕ) : ℝ)), div_pos hg1 (mul_pos two_pos hqR), 4,
    fun N hN => ?_⟩
  have hN0 : 0 < N := by omega
  have hm : 0 < mK N := by unfold mK; omega
  have hell : 3 ≤ ellK N := by unfold ellK mK; omega
  have hW1 : 1 ≤ WK b N := by unfold WK; exact Nat.one_le_pow _ _ (by omega)
  have hWb : b ^ 3 ≤ WK b N := by unfold WK; exact Nat.pow_le_pow_right (by omega) hell
  have hWq : 2 * (b ^ 2 - 1) ≤ WK b N := by
    have h3 : b ^ 3 = b * b ^ 2 := by ring
    have h4 : 3 * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right _ hb
    omega
  have hWpos : (0 : ℝ) < (WK b N : ℝ) := by exact_mod_cast (show 0 < WK b N by omega)
  have hU : IsDigitWeight (WK b N) (unifW (WK b N)) := (hD04 (WK b N) hW1).2.2.1
  have hK : ∀ t ∈ dbox (mK N + 1) (kB b N), dval (mK N + 1) (kC b N) t < b ^ (2 * N + 1) :=
    hK01 b N hb
  have hk1 : 0 < WK b N / (b ^ 2 - 1) :=
    Nat.div_pos (show b ^ 2 - 1 ≤ WK b N by omega) (show 0 < b ^ 2 - 1 by omega)
  have hρ : 1 / (2 * ((b ^ 2 - 1 : ℕ) : ℝ)) ≤ ((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ) := by
    have hdm := Nat.div_add_mod (WK b N) (b ^ 2 - 1)
    have hml := Nat.mod_lt (WK b N) (show b ^ 2 - 1 > 0 by omega)
    have hkq : (b ^ 2 - 1) ≤ (b ^ 2 - 1) * (WK b N / (b ^ 2 - 1)) :=
      Nat.le_mul_of_pos_right _ hk1
    have hNat : WK b N ≤ 2 * ((b ^ 2 - 1) * (WK b N / (b ^ 2 - 1))) := by omega
    have hR : (WK b N : ℝ) ≤ 2 * (((b ^ 2 - 1 : ℕ) : ℝ) * ((WK b N / (b ^ 2 - 1) : ℕ) : ℝ)) := by
      exact_mod_cast hNat
    rw [div_le_div_iff₀ (mul_pos two_pos hqR) hWpos]
    linarith
  have hsub : K12T b N ⊆ dbox (mK N + 1) (kB b N) := by
    intro t ht
    rw [dbox, Fintype.mem_piFinset]
    exact fun i => T_mem b N hm hb t ht i
  have hclos : ∀ t ∈ K12T b N, ∀ w ∈ range (kB b N (Fin.last (mK N) : ℕ)),
      Function.update t (Fin.last (mK N)) w ∈ K12T b N :=
    fun t ht w hw => update_T b N hm t ht w hw
  have hlow : ∀ t ∈ K12T b N, ((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ) ≤
      ∑ w ∈ range (kB b N (Fin.last (mK N) : ℕ)),
        if dval (mK N + 1) (kC b N) (Function.update t (Fin.last (mK N)) w) ∈
            Sfam b (b ^ (2 * N + 1))
        then kG b g N (Fin.last (mK N) : ℕ) w else 0 :=
    fun t ht => lower_t b N g hb hN0 hm hK t ht
  have hw : ∀ i < mK N + 1, IsDigitWeight (kB b N i) (kG b g N i) := by
    intro i _
    by_cases hi' : i < mK N
    · simpa [kB, kG, hi'] using hg
    · simpa [kB, kG, hi'] using hU
  have hD := hD07 (mK N + 1) (kB b N) (kC b N) (kG b g N) (Fin.last (mK N))
    (Sfam b (b ^ (2 * N + 1))) (((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ)) (K12T b N)
    hw hsub hclos hlow
  rw [sum_T b N g hb hg hm hU] at hD
  calc g 1 / (2 * ((b ^ 2 - 1 : ℕ) : ℝ)) = g 1 * (1 / (2 * ((b ^ 2 - 1 : ℕ) : ℝ))) := by ring
    _ ≤ g 1 * (((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ)) :=
        mul_le_mul_of_nonneg_left hρ hg1.le
    _ = ((WK b N / (b ^ 2 - 1) : ℕ) : ℝ) / (WK b N : ℝ) * g 1 := mul_comm _ _
    _ ≤ ∑ n ∈ Sfam b (b ^ (2 * N + 1)), aK b g N n := hD

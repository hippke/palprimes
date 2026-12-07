import KappaP.Statements
import KappaOmega2.LemmaR

namespace KappaP.K14

open Finset

/-- A digit vector as a function on `ℕ`, zero outside its domain. -/
def ext14 {j : ℕ} (t : Fin j → ℕ) (i : ℕ) : ℕ := if h : i < j then t ⟨i, h⟩ else 0

/-- Signed difference of two digit functions below `m`, zero from `m` on. -/
def dd14 (m : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℤ := if i < m then (f i : ℤ) - (g i : ℤ) else 0

lemma dval_eq_range14 (j : ℕ) (c : ℕ → ℕ) (t : Fin j → ℕ) :
    dval j c t = ∑ i ∈ range j, ext14 t i * c i := by
  have h : ∑ i : Fin j, ext14 t i * c i = ∑ i ∈ range j, ext14 t i * c i :=
    Fin.sum_univ_eq_sum_range (fun i => ext14 t i * c i) j
  rw [← h]
  unfold dval
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ext14]

lemma ext14_val14 {j : ℕ} (t : Fin j → ℕ) (i : Fin j) : ext14 t i = t i := by
  simp [ext14]

lemma lt14 (b N : ℕ) (t : Fin (mK N + 1) → ℕ) (ht : t ∈ dbox (mK N + 1) (kB b N)) :
    ∀ i, i < mK N + 1 → ext14 t i < kB b N i := by
  intro i hi
  unfold dbox at ht
  rw [Fintype.mem_piFinset] at ht
  have h := Finset.mem_range.1 (ht ⟨i, hi⟩)
  unfold ext14
  rw [dif_pos hi]
  exact h

/-- Digit functions with equal weighted sums agree (Lemma E of `KappaOmega2`). -/
lemma uniqF14 (b N : ℕ) (hb : 3 ≤ b) (f g : ℕ → ℕ)
    (hf : ∀ i, i < mK N + 1 → f i < kB b N i) (hg : ∀ i, i < mK N + 1 → g i < kB b N i)
    (hv : ∑ i ∈ range (mK N + 1), f i * kC b N i = ∑ i ∈ range (mK N + 1), g i * kC b N i) :
    ∀ i, i < mK N + 1 → f i = g i := by
  have hmN : mK N ≤ N := by unfold mK; omega
  have hZ : ∑ i ∈ range (mK N + 1), ((f i : ℤ) - (g i : ℤ)) * (kC b N i : ℤ) = 0 := by
    have hv' : ∑ i ∈ range (mK N + 1), (f i : ℤ) * (kC b N i : ℤ)
        = ∑ i ∈ range (mK N + 1), (g i : ℤ) * (kC b N i : ℤ) := by
      exact_mod_cast hv
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [Finset.sum_range_succ] at hZ
  have hkm : (kC b N (mK N) : ℤ) = (b : ℤ) ^ mK N := by
    unfold kC
    rw [if_neg (lt_irrefl _)]
    norm_cast
  rw [hkm] at hZ
  have hsum : ∑ i ∈ range (mK N), ((f i : ℤ) - (g i : ℤ)) * (kC b N i : ℤ)
      = ∑ i ∈ range (mK N), dd14 (mK N) f g i * ((b : ℤ) ^ (2 * N + 1 - 1 - i) + (b : ℤ) ^ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < mK N := Finset.mem_range.1 hi
    have hiN : i < N := by omega
    unfold dd14
    rw [if_pos hi']
    unfold kC
    rw [if_pos hi']
    unfold Palprimes.cK
    rw [if_pos hiN]
    have e : 2 * N + 1 - 1 - i = 2 * N - i := by omega
    rw [e]
    push_cast
    ring
  rw [hsum] at hZ
  -- digit bounds for the difference
  have hbox : ∀ i, |dd14 (mK N) f g i| ≤ 2 * (b : ℤ) - 2 := by
    intro i
    unfold dd14
    split_ifs with h
    · have h1 := hf i (by omega)
      have h2 := hg i (by omega)
      have hk : kB b N i = b := by unfold kB; rw [if_pos h]
      rw [hk] at h1 h2
      rw [abs_le]
      constructor <;> omega
    · rw [abs_zero]; omega
  -- middle bound
  have hs : |(f (mK N) : ℤ) - (g (mK N) : ℤ)| ≤ 2 * (b : ℤ) ^ (2 * N + 1 - 2 * mK N) - 2 := by
    have hkW : kB b N (mK N) = b ^ (2 * N + 1 - 2 * mK N) := by
      unfold kB WK ellK
      rw [if_neg (lt_irrefl _)]
    have h1 := hf (mK N) (Nat.lt_succ_self _)
    have h2 := hg (mK N) (Nat.lt_succ_self _)
    rw [hkW] at h1 h2
    have c1 : (f (mK N) : ℤ) < (b : ℤ) ^ (2 * N + 1 - 2 * mK N) := by exact_mod_cast h1
    have c2 : (g (mK N) : ℤ) < (b : ℤ) ^ (2 * N + 1 - 2 * mK N) := by exact_mod_cast h2
    rw [abs_le]
    generalize (b : ℤ) ^ (2 * N + 1 - 2 * mK N) = W at c1 c2 ⊢
    constructor <;> omega
  have hres : (∀ i < mK N, dd14 (mK N) f g i = 0)
      ∧ ((f (mK N) : ℤ) - (g (mK N) : ℤ)) = 0 := by
    rcases Nat.eq_zero_or_pos (mK N) with hm0 | hm1
    · refine ⟨fun i hi => absurd hi (by omega), ?_⟩
      have hsum0 : ∑ i ∈ range (mK N), dd14 (mK N) f g i
          * ((b : ℤ) ^ (2 * N + 1 - 1 - i) + (b : ℤ) ^ i) = 0 := by
        rw [hm0]; simp
      rw [hsum0, zero_add] at hZ
      have hpow : (b : ℤ) ^ mK N ≠ 0 := pow_ne_zero _ (by positivity)
      exact (mul_eq_zero.1 hZ).resolve_right hpow
    · obtain ⟨h1, h2⟩ := KappaOmega2.lemmaE (b : ℤ) (by exact_mod_cast hb) (mK N) (2 * N + 1)
        (by omega) (by omega) (dd14 (mK N) f g) ((f (mK N) : ℤ) - (g (mK N) : ℤ))
        hbox hs hZ
      exact ⟨h1, h2⟩
  intro i hi
  rcases Nat.lt_or_ge i (mK N) with h | h
  · have h1 := hres.1 i h
    unfold dd14 at h1
    rw [if_pos h] at h1
    exact_mod_cast (sub_eq_zero.1 h1)
  · have hi0 : i = mK N := by omega
    rw [hi0]
    exact_mod_cast (sub_eq_zero.1 hres.2)

/-- Two digit vectors in the box with the same value coincide. -/
lemma uniq14 (b N : ℕ) (hb : 3 ≤ b) (t t' : Fin (mK N + 1) → ℕ)
    (ht : t ∈ dbox (mK N + 1) (kB b N)) (ht' : t' ∈ dbox (mK N + 1) (kB b N))
    (hv : dval (mK N + 1) (kC b N) t = dval (mK N + 1) (kC b N) t') : t = t' := by
  have hsum : ∑ i ∈ range (mK N + 1), ext14 t i * kC b N i
      = ∑ i ∈ range (mK N + 1), ext14 t' i * kC b N i := by
    have h1 := dval_eq_range14 (mK N + 1) (kC b N) t
    have h2 := dval_eq_range14 (mK N + 1) (kC b N) t'
    rw [h1, h2] at hv
    exact hv
  have key := uniqF14 b N hb (ext14 t) (ext14 t') (lt14 b N t ht) (lt14 b N t' ht') hsum
  funext i
  calc t i = ext14 t i := (ext14_val14 t i).symm
    _ = ext14 t' i := key i i.isLt
    _ = t' i := ext14_val14 t' i

lemma kG14_nonneg (b : ℕ) (g : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a) (N i a : ℕ) :
    0 ≤ kG b g N i a := by
  unfold kG
  split_ifs
  · exact hg0 a
  · unfold unifW
    split_ifs <;> positivity

lemma prod14 (b N : ℕ) (g : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1 / 2)
    (t : Fin (mK N + 1) → ℕ) :
    ∏ i : Fin (mK N + 1), kG b g N (i : ℕ) (t i) ≤ (1 / 2 : ℝ) ^ mK N / (WK b N : ℝ) := by
  rw [Fin.prod_univ_castSucc]
  have hA : ∀ i : Fin (mK N),
      kG b g N ((Fin.castSucc i : Fin (mK N + 1)) : ℕ) (t (Fin.castSucc i)) ≤ 1 / 2 := by
    intro i
    have hi : ((Fin.castSucc i : Fin (mK N + 1)) : ℕ) < mK N := by simp
    unfold kG
    rw [if_pos hi]
    exact hg1 _
  have hP : ∏ i : Fin (mK N), kG b g N ((Fin.castSucc i : Fin (mK N + 1)) : ℕ)
      (t (Fin.castSucc i)) ≤ (1 / 2 : ℝ) ^ mK N := by
    calc _ ≤ ∏ _i : Fin (mK N), (1 / 2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => kG14_nonneg b g hg0 N _ _) (fun i _ => hA i)
      _ = (1 / 2 : ℝ) ^ mK N := by simp
  have hl : ¬ ((Fin.last (mK N) : Fin (mK N + 1)) : ℕ) < mK N := by simp
  have hL : kG b g N ((Fin.last (mK N) : Fin (mK N + 1)) : ℕ) (t (Fin.last (mK N)))
      ≤ 1 / (WK b N : ℝ) := by
    unfold kG
    rw [if_neg hl]
    unfold unifW
    split_ifs <;> first | exact le_rfl | positivity
  calc _ ≤ (1 / 2 : ℝ) ^ mK N * (1 / (WK b N : ℝ)) :=
        mul_le_mul hP hL (kG14_nonneg b g hg0 N _ _) (pow_nonneg (by norm_num) _)
    _ = (1 / 2 : ℝ) ^ mK N / (WK b N : ℝ) := by rw [mul_one_div]

end KappaP.K14

open KappaP KappaP.K14 Finset in
theorem KappaP.itemK14 : KappaP.ItemK14 := by
  unfold KappaP.ItemK14
  intro b N n g hb hg0 hg1
  have hWpos : (0 : ℝ) < (WK b N : ℝ) := by
    have : 0 < WK b N := by unfold WK; exact pow_pos (by omega) _
    exact_mod_cast this
  unfold aK dlaw
  by_cases hex : ∃ t ∈ dbox (mK N + 1) (kB b N), dval (mK N + 1) (kC b N) t = n
  · obtain ⟨t0, ht0, hv0⟩ := hex
    rw [Finset.sum_eq_single_of_mem t0 ht0]
    · exact (if_pos hv0).trans_le (prod14 b N g hg0 hg1 t0)
    · intro t ht hne
      exact if_neg (fun hv => hne (uniq14 b N hb t t0 ht ht0 (hv.trans hv0.symm)))
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun t ht => if_neg fun h => hex ⟨t, ht, h⟩)) ?_
    exact div_nonneg (pow_nonneg (by norm_num) _) hWpos.le

import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.A12

open Finset

/-- The summand of `sqBlock`, with the cast of `p ^ 2` written out (as in the bound of A11). -/
noncomputable def termA12 (F : ℝ → ℂ) (p : ℕ) : ℝ :=
  ((p ^ 2 : ℕ) : ℝ)⁻¹ * ∑ h ∈ range (p ^ 2), ‖F ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖

lemma termA12_nonneg (F : ℝ → ℂ) (p : ℕ) : 0 ≤ termA12 F p := by
  unfold termA12
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun h _ => norm_nonneg _))

lemma sqBlock_eq (F : ℝ → ℂ) (Q : ℕ) :
    KappaP.sqBlock F Q = ∑ r ∈ KappaP.primesIn Q, termA12 F r := by
  simp only [KappaP.sqBlock, termA12, Nat.cast_pow]

lemma log_card_le (X : ℕ) (hX : 1 ≤ X) : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X := by
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 X) ≤ Real.log X :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h4.le hn]

lemma gap_rpow (x : ℝ) (hx : 0 < x) (hL : 1100 ≤ Real.log x) :
    x ^ (1 / 200 : ℝ) * 2 ≤ x ^ (1 / 167 : ℝ) := by
  have e : (1 / 167 : ℝ) = 1 / 200 + 33 / 33400 := by norm_num
  rw [e, Real.rpow_add hx]
  have h2 : (2 : ℝ) ≤ x ^ (33 / 33400 : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    have h1 : (1 : ℝ) ≤ Real.log x * (33 / 33400) := by linarith
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (Real.log x * (33 / 33400)) := Real.exp_le_exp.mpr h1
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hx _).le

end KappaP.A12

open Finset KappaP KappaP.A12 in
theorem KappaP.itemA12 : KappaP.ItemA12 := by
  intro hA11 b a hb hFam hSave
  obtain ⟨M₀, hM₀⟩ := hFam
  obtain ⟨η, hη, N₀, hN₀⟩ := hSave
  obtain ⟨N₁, hN₁⟩ := KappaOmega2.xx_large b hb (Real.exp 1100)
  obtain ⟨N₂, hN₂⟩ := KappaOmega2.logx_pow_le_rpow b hb hη 3 (by norm_num : (0 : ℝ) < 3)
  refine ⟨max (max M₀ N₀) (max N₁ N₂), fun N hN => ?_⟩
  have hNM : M₀ ≤ N := (le_max_left M₀ N₀).trans ((le_max_left _ (max N₁ N₂)).trans hN)
  have hN0 : N₀ ≤ N := (le_max_right M₀ N₀).trans ((le_max_left _ (max N₁ N₂)).trans hN)
  have hN1 : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_right _ (max N₁ N₂)).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_right _ (max N₁ N₂)).trans hN)
  have hDW : KappaOmega2.IsDigitWeight (b ^ (2 * N + 1)) (a N) := (hM₀ N hNM).1
  unfold KappaOmega2.IsDigitWeight at hDW
  obtain ⟨hnn, -⟩ := hDW
  have hxge : Real.exp 1100 ≤ KappaOmega2.xx b N := hN₁ N hN1
  have hpow3 : 3 * Real.log (KappaOmega2.xx b N) ^ 3 ≤ KappaOmega2.xx b N ^ η := hN₂ N hN2
  have hSB := hN₀ N hN0
  have hXcast : KappaOmega2.xx b N = ((b ^ (2 * N + 1) : ℕ) : ℝ) := by
    simp [KappaOmega2.xx]
  have hX1 : 1 ≤ b ^ (2 * N + 1) := Nat.one_le_pow _ _ (by omega)
  generalize hx : KappaOmega2.xx b N = x at hxge hpow3 hSB hXcast
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxge
  have hL : 1100 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1100) hxge
    rwa [Real.log_exp] at this
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1100 : ℝ)]) hxge
  have hxle : x ^ (83 / 167 : ℝ) ≤ x :=
    calc x ^ (83 / 167 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hy0 : 0 ≤ x ^ (85 / 167 : ℝ) := Real.rpow_nonneg hx0.le _
  have eU : (x ^ (85 / 167 : ℝ)) ^ Omega3.UU = x ^ (83 / 167 : ℝ) := by
    unfold Omega3.UU
    rw [← Real.rpow_mul hx0.le]
    norm_num
  have em : (x ^ (85 / 167 : ℝ)) ^ Omega3.mm = x ^ (1 / 167 : ℝ) := by
    unfold Omega3.mm
    rw [← Real.rpow_mul hx0.le]
    norm_num
  -- the primes of the square range
  have hPmem : ∀ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
      1 ≤ p ∧ p.Prime ∧ x ^ (1 / 167 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (83 / 167 : ℝ) := by
    intro p hp
    unfold Omega3.R2.Pset at hp
    rw [mem_filter, mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine ⟨h1, h3, ?_, ?_⟩
    · rw [← em]
      exact h4
    · rw [← eU]
      exact le_trans (by exact_mod_cast h2) (Nat.floor_le (Real.rpow_nonneg hy0 _))
  -- the term bound from A11
  have hT : ∀ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
      Omega3.R2.Ad (KappaP.Sfam b (b ^ (2 * N + 1))) (a N) (p ^ 2)
        ≤ termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p := by
    intro p hp
    obtain ⟨hp1, -, -, -⟩ := hPmem p hp
    exact hA11 b (b ^ (2 * N + 1)) (p ^ 2) (a N) (Nat.one_le_pow _ _ hp1) hnn
  -- the dyadic block of each prime lies in `range (log₂ X + 1)`
  have hmaps : ∀ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
      Nat.log 2 p ∈ range (Nat.log 2 (b ^ (2 * N + 1)) + 1) := by
    intro p hp
    obtain ⟨-, -, -, hphi⟩ := hPmem p hp
    have hpX : p ≤ b ^ (2 * N + 1) := by
      have : (p : ℝ) ≤ ((b ^ (2 * N + 1) : ℕ) : ℝ) := hphi.trans (hxle.trans_eq hXcast)
      exact_mod_cast this
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hpX)
  have hsplit : ∑ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
      termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p
      = ∑ i ∈ range (Nat.log 2 (b ^ (2 * N + 1)) + 1),
          ∑ p ∈ (Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i),
            termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  -- each dyadic block contributes at most `x^{-η}`
  have hfib : ∀ i ∈ range (Nat.log 2 (b ^ (2 * N + 1)) + 1),
      ∑ p ∈ (Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i),
        termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p ≤ x ^ (-η) := by
    intro i _
    by_cases hne : ((Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      rw [mem_filter] at hp₀
      obtain ⟨hp₀P, hp₀i⟩ := hp₀
      obtain ⟨hp₀1, hp₀pr, hp₀lo, hp₀hi⟩ := hPmem p₀ hp₀P
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 ^ i := ⟨_, rfl⟩
      have hQle : Q ≤ p₀ := by
        rw [hQ, ← hp₀i]
        exact Nat.pow_log_le_self 2 (by omega)
      have hp₀lt : p₀ < 2 * Q := by
        have h : p₀ < 2 ^ (i + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p₀
          rwa [hp₀i] at this
        rw [hQ]
        rw [pow_succ'] at h
        exact h
      have hQlo : x ^ (1 / 200 : ℝ) ≤ (Q : ℝ) := by
        have h2Q : (p₀ : ℝ) < 2 * (Q : ℝ) := by exact_mod_cast hp₀lt
        have hg := gap_rpow x hx0 hL
        linarith
      have hQhi : (Q : ℝ) ≤ x ^ (85 / 167 : ℝ) := by
        have h1 : (Q : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hQle
        have h2 : x ^ (83 / 167 : ℝ) ≤ x ^ (85 / 167 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      have hsub : (Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i)
          ⊆ KappaP.primesIn Q := by
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨hpP, hpi⟩ := hp
        obtain ⟨hp1, hpp, -, -⟩ := hPmem p hpP
        unfold KappaP.primesIn
        rw [mem_filter, mem_Ico]
        refine ⟨⟨?_, ?_⟩, hpp⟩
        · rw [hQ, ← hpi]
          exact Nat.pow_log_le_self 2 (by omega)
        · have h : p < 2 ^ (i + 1) := by
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
            rwa [hpi] at this
          rw [hQ]
          rw [pow_succ'] at h
          exact h
      have hsum : ∑ p ∈ (Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i),
          termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p
          ≤ ∑ p ∈ KappaP.primesIn Q, termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => termA12_nonneg _ p)
      have hsave := hSB Q hQlo hQhi
      rw [sqBlock_eq] at hsave
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact Real.rpow_nonneg hx0.le _
  have htot : ∑ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
      termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p
      ≤ ((Nat.log 2 (b ^ (2 * N + 1)) + 1 : ℕ) : ℝ) * x ^ (-η) := by
    rw [hsplit]
    calc ∑ i ∈ range (Nat.log 2 (b ^ (2 * N + 1)) + 1),
          ∑ p ∈ (Omega3.R2.Pset (x ^ (85 / 167 : ℝ))).filter (fun p => Nat.log 2 p = i),
            termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p
        ≤ ∑ _i ∈ range (Nat.log 2 (b ^ (2 * N + 1)) + 1), x ^ (-η) := Finset.sum_le_sum hfib
      _ = ((Nat.log 2 (b ^ (2 * N + 1)) + 1 : ℕ) : ℝ) * x ^ (-η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the number of blocks is at most `3 log x`
  have hK3 : ((Nat.log 2 (b ^ (2 * N + 1)) + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    have h := log_card_le (b ^ (2 * N + 1)) hX1
    rw [← hXcast] at h
    push_cast
    linarith
  have hfinal : ((Nat.log 2 (b ^ (2 * N + 1)) + 1 : ℕ) : ℝ) * x ^ (-η) ≤ 1 / Real.log x ^ 2 := by
    rw [Real.rpow_neg hx0.le]
    have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
    have hLpos : 0 < Real.log x := by linarith
    have hcube : 3 * Real.log x * Real.log x ^ 2 = 3 * Real.log x ^ 3 := by ring
    have hkey : 3 * Real.log x * Real.log x ^ 2 ≤ 1 * x ^ η := by linarith
    calc ((Nat.log 2 (b ^ (2 * N + 1)) + 1 : ℕ) : ℝ) * (x ^ η)⁻¹
        ≤ (3 * Real.log x) * (x ^ η)⁻¹ :=
          mul_le_mul_of_nonneg_right hK3 (inv_nonneg.mpr hxη.le)
      _ ≤ 1 / Real.log x ^ 2 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hxη (pow_pos hLpos 2)]
          exact hkey
  calc Omega3.R2.sqSum (KappaP.Sfam b (b ^ (2 * N + 1))) (a N) (x ^ (85 / 167 : ℝ))
      = ∑ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
          Omega3.R2.Ad (KappaP.Sfam b (b ^ (2 * N + 1))) (a N) (p ^ 2) := rfl
    _ ≤ ∑ p ∈ Omega3.R2.Pset (x ^ (85 / 167 : ℝ)),
          termA12 (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) p := Finset.sum_le_sum hT
    _ ≤ _ := htot.trans hfinal

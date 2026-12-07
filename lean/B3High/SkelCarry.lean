import B3High.SkelFar

/-! # Skeleton, carries: BT Lemma 0, R 2.2 (Lemma C), R section 4 (adapted from `B3Block.SkelCarry`) -/

set_option linter.style.longLine false

open Finset B3Block

namespace B3High

/-- Row sums of products (BT 1.3, product rule). -/
lemma rowSum_prod (J : AllItems) {H R : ℕ} (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (b : Fin R → ℝ)
    (h0 : ∀ i v, 0 ≤ μ i v) (hb : ∀ i, ∀ s ∈ relStates, rowSum H (μ i) s ≤ b i) (s) (hs : s ∈ relStates) :
    rowSum H (prodMu κ μ) s ≤ ∏ i, b i := by
  refine le_trans (le_of_eq ?_) (J.C04 J.C15 J.C16 J.C17 H R κ μ b h0 hb s hs)
  unfold rowSum
  refine Finset.sum_bij' (fun v _ => restr κ v) (fun u _ => unrestr κ u) ?_ ?_ ?_ ?_ ?_
  · intro v hv; exact Fintype.mem_piFinset.2 fun i => restr_mem hv i
  · intro u hu; exact unrestr_mem (Fintype.mem_piFinset.1 hu)
  · intro v _; exact unrestr_restr κ v
  · intro u _; exact restr_unrestr κ u
  · intro v _; rw [I.C03 R κ v]; rfl

/-- BT Lemma 0: `ν(M) ≤ b^M` if all row sums are at most `b`. -/
lemma nu_le (J : AllItems) {K : ℕ} (μ : (Fin K → ℤ) → ℝ) (b : ℝ) (h0 : ∀ v, 0 ≤ μ v)
    (hb : ∀ s ∈ relStates, rowSum 14 μ s ≤ b) (N M : ℕ) (hN : M * K ≤ N) : carryNu 14 K μ N M ≤ b ^ M := by
  have hO : ((0, 0) : ℤ × ℤ) ∈ relStates := by decide
  have h4 := J.C04 J.C15 J.C16 J.C17 14 M (fun _ => K) (fun _ => μ) (fun _ => b) (fun _ => h0) (fun _ => hb) (0, 0) hO
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  refine le_trans ?_ h4
  unfold carryNu
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun u hu => ?_
  have hp : 0 ≤ ∏ m, μ (u m) := Finset.prod_nonneg fun _ _ => h0 _
  have hr := (J.C14 (List.ofFn fun i => List.ofFn (u i)).flatten (0, 0) hO).1.1
  split_ifs with hW
  swap
  · exact mul_nonneg hp hr
  · have hbox := Fintype.mem_piFinset.1 hu
    set κ : Fin M → ℕ := fun _ => K
    set v : Fin (∑ i, κ i) → ℤ := unrestr κ u with hv
    have hru : restr κ v = u := restr_unrestr κ u
    have hlist : (List.ofFn fun i => List.ofFn (u i)).flatten = List.ofFn v := by
      rw [I.C03 M κ v, hru]
    have hS : ∑ i, κ i = M * K := by simp [κ]
    have hsum : ∑ k : Fin (∑ i, κ i), v k * palCoeff (∑ i, κ i) k = 0 := by
      have h3 : (3 : ℤ) ^ (N - M * K) * ∑ k : Fin (∑ i, κ i), v k * palCoeff (∑ i, κ i) k = carryW K N M u := by
        unfold carryW
        rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e1 : v (finSigmaFinEquiv ⟨m, i⟩) = u m i := congrFun (congrFun hru m) i
        have e2 : ((finSigmaFinEquiv (⟨m, i⟩ : (i : Fin M) × Fin (κ i)) : Fin (∑ i, κ i)) : ℕ) = m * K + i := by
          rw [finSigmaFinEquiv_apply]; simp [κ]
        have hlt : (m : ℕ) * K + i < M * K := by
          have h1 : (m : ℕ) + 1 ≤ M := m.2
          have h2 : (i : ℕ) < K := i.2
          nlinarith
        rw [e1, e2, hS]
        unfold palCoeff
        have e3 : 2 * N - (N - M * K + m * K + i) = (N - M * K) + (2 * (M * K) - (m * K + i)) := by omega
        rw [e3, add_assoc (N - M * K), pow_add, pow_add]
        ring
      rw [hW] at h3
      exact (mul_eq_zero.1 h3).resolve_left (by positivity)
    obtain ⟨s, hs, hacc⟩ := I.C01 _ v hsum
    have hd : ∀ d ∈ List.ofFn v, |d| ≤ 14 := by
      intro d hd
      obtain ⟨p, rfl⟩ := (List.mem_ofFn' v d).1 hd
      exact_mod_cast mem_box.1 (unrestr_mem (H := 14) (κ := κ) hbox) p
    rw [hlist, J.C02 _ s hd hs hacc, mul_one]

/-- `ϱ(0) = 1`. -/
lemma rho_zero {β : Fin 15 → ℝ} (hβ : Prob β) : rho (H := 14) β 0 = 1 := by
  unfold rho
  rw [← hβ.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [Real.sqrt_mul_self (hβ.1 k)]
  · intro l _ hl
    rw [ite_eq_right]
    intro h
    apply hl
    ext
    omega

/-- Lemma C (R 2.2). -/
lemma rowSum_type (J : AllItems) {n : ℕ} {m : Fin (14 + 1) → ℕ} (hn : 1 ≤ n) (hm : m ∈ types 14 n) (s)
    (hs : s ∈ relStates) :
    rowSum 14 (typeMu n m) s ≤ 2 * 10 ^ 6 * ((n : ℝ) + 1) ^ 14 / Neff pen n m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := clsN_pos I hm
  have hsum := sum_of_mem_types hm
  set β : Fin 15 → ℝ := fun k => (m k : ℝ) / (n : ℝ) with hβd
  have hβe : betaOf m = β := by
    funext k
    unfold betaOf
    rw [hsum]
  have hβ : Prob β := hβe ▸ betaOf_prob (by rw [hsum]; omega)
  obtain ⟨L, hL, hfit, hch⟩ := charge_attained J hβ
  obtain ⟨hw, hrow⟩ := J.C10 J.C09 L hL
  have row := hrow (rho (H := 14) β) (fun d => (I.C13 14 β d).1) (fun d hd => by
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · rw [Nat.cast_zero, rho_zero hβ]
      unfold tauR tauN
      norm_num
    · exact hfit d hd1 hd)
  have it := J.C05 14 (rho (H := 14) β) (wR L) (Real.exp (gR L)) (fun d => (I.C13 14 β d).2) (Real.exp_pos _).le row n s hs
  have hpen : pen m = n * gR L := by
    unfold pen
    rw [hsum, hβe, hch]
  have hexp : Real.exp (gR L) ^ n = Real.exp (pen m) := by rw [hpen, ← Real.exp_natCast_mul]
  rw [hexp] at it
  have hcoef : 0 ≤ ((n : ℝ) + 1) ^ 14 / clsN n m := div_nonneg (by positivity) hN.le
  calc rowSum 14 (typeMu n m) s
      ≤ ∑ v ∈ box 14 n, ((n : ℝ) + 1) ^ 14 / clsN n m *
          ((∏ j, rho (H := 14) β (v j)) * runW (wR L) s (List.ofFn v)) := by
        unfold rowSum
        refine Finset.sum_le_sum fun v _ => ?_
        have hc := J.C14 (List.ofFn v) s hs
        have h1 := typeMu_le I hn hm v
        have hpr : 0 ≤ ∏ j, rho (H := 14) β (v j) := Finset.prod_nonneg fun j _ => (I.C13 14 β _).2
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 hc.1.1
          _ ≤ _ := mul_le_mul_of_nonneg_left (hc.2 (wR L) 1 zero_le_one fun s' hs' => by
              rw [one_mul]; exact (hw s' hs').1) (mul_nonneg hcoef hpr)
          _ = _ := by ring
    _ = ((n : ℝ) + 1) ^ 14 / clsN n m *
          ∑ v ∈ box 14 n, (∏ j, rho (H := 14) β (v j)) * runW (wR L) s (List.ofFn v) := by rw [Finset.mul_sum]
    _ ≤ ((n : ℝ) + 1) ^ 14 / clsN n m * (Real.exp (pen m) * (2 * 10 ^ 6)) := by
        refine mul_le_mul_of_nonneg_left (it.trans ?_) hcoef
        exact mul_le_mul_of_nonneg_left (hw s hs).2 (Real.exp_pos _).le
    _ = _ := by
        unfold Neff
        rw [Real.exp_neg]
        have := Real.exp_pos (pen m)
        field_simp

/-- R 4.2. -/
lemma rowSum_far (J : AllItems) {θ : ℝ} (hθ : 0 < θ) {R : ℕ} {κ : Fin R → ℕ}
    (hW : 1 ≤ farTot (H := 14) pen θ κ) (h2 : ∀ i, 1 ≤ κ i) (s) (hs : s ∈ relStates) :
    rowSum 14 (farMu (H := 14) pen θ κ) s ≤
      θ ^ (∑ i, κ i) * ∏ i, (((κ i : ℝ) + 1) ^ 14 * (2 * 10 ^ 6 * ((κ i : ℝ) + 1) ^ 14)) := by
  have e : rowSum 14 (farMu (H := 14) pen θ κ) s =
      ∑ M ∈ tuples 14 κ, farW pen θ κ M / farTot pen θ κ * rowSum 14 (prodMu κ fun i => typeMu (κ i) (M i)) s := by
    unfold rowSum farMu
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine far_functional I hθ hW _ _ (fun i => by positivity) fun M hM => ?_
  have hM' := mem_tuples.1 hM
  refine rowSum_prod J κ _ _ (fun i v => ?_) (fun i s hs => rowSum_type J (h2 i) (hM' i) s hs) s hs
  unfold typeMu; positivity

/-- R 4.3. -/
lemma rowSum_near (J : AllItems) {n : ℕ} (hn : 4 ≤ n) {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ}
    (hμ : IsPair 2 n μ T) (s) (hs : s ∈ relStates) : rowSum 14 μ s ≤ μ 0 := by
  classical
  have h0 : (0 : Fin n → ℤ) ∈ box 14 n := mem_box.2 fun j => by simp
  unfold rowSum
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · exact mul_le_of_le_one_right (hμ.nonneg _) (J.C14 _ s hs).1.2
  · intro v _ hv
    by_cases h2 : v ∈ box 2 n
    · rw [J.C12 n v hn h2 hv s hs, mul_zero]
    · rw [hμ.supp v h2, zero_mul]

lemma rowSum_mix {n : ℕ} (α : ℝ) (μ μ' : (Fin n → ℤ) → ℝ) (s) :
    rowSum 14 (fun v => (1 - α) * μ v + α * μ' v) s = (1 - α) * rowSum 14 μ s + α * rowSum 14 μ' s := by
  unfold rowSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end B3High

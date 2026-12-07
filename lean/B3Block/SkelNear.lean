import B3Block.SkelFar

/-! # Skeleton, the neighbourhood of the origin: BT section 6 -/

set_option linter.style.longLine false

open Finset

namespace B3Block

lemma pair_mix2 (I : AllItems) {H n : ℕ} {μ μ' : (Fin n → ℤ) → ℝ} {T T' : (Fin n → ℝ) → ℝ} {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (h : IsPair H n μ T) (h' : IsPair H n μ' T') :
    IsPair H n (fun v => (1 - α) * μ v + α * μ' v) (fun x => (1 - α) * T x + α * T' x) := by
  have := I.P03 H n Bool Finset.univ (fun b => if b then 1 - α else α) (fun b => if b then μ else μ')
    (fun b => if b then T else T') (by intro b _; cases b <;> simp [h0, h1]) (by simp)
    (by intro b _; cases b <;> simp [h, h'])
  simpa using this

lemma signAvg_pair (I : AllItems) {H n : ℕ} {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ} (h : IsPair H n μ T) :
    IsPair H n (signAvgMu μ) (signAvg T) := by
  refine I.P03 H n (Fin n → ℤˣ) Finset.univ (fun _ => ((2 : ℝ) ^ n)⁻¹) _ _ (fun _ _ => by positivity) ?_
    fun e _ => I.P05 H n e μ T h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma permAvg_pair (I : AllItems) {H n : ℕ} {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ} (h : IsPair H n μ T) :
    IsPair H n (permAvgMu μ) (permAvg T) := by
  refine I.P03 H n (Equiv.Perm (Fin n)) Finset.univ (fun _ => ((n.factorial : ℝ))⁻¹) _ _ (fun _ _ => by positivity) ?_
    fun σ _ => I.P04 H n σ μ T h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

lemma signAvg_const {n : ℕ} (T : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (c : ℝ)
    (h : ∀ e : Fin n → ℤˣ, T (fun j => (((e j : ℤˣ) : ℤ) : ℝ) * x j) = c) : signAvg T x = c := by
  unfold signAvg
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma signAvgMu_zero {n : ℕ} (μ : (Fin n → ℤ) → ℝ) : signAvgMu μ 0 = μ 0 := by
  unfold signAvgMu
  have : ∀ e : Fin n → ℤˣ, (μ fun j => ((e j : ℤˣ) : ℤ) * (0 : Fin n → ℤ) j) = μ 0 := fun e => by
    congr 1; funext j; simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma permAvgMu_zero {n : ℕ} (μ : (Fin n → ℤ) → ℝ) : permAvgMu μ 0 = μ 0 := by
  unfold permAvgMu
  have : ∀ σ : Equiv.Perm (Fin n), μ ((0 : Fin n → ℤ) ∘ σ) = μ 0 := fun σ => rfl
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Constants -/

lemma q0_pos : 0 < q0 := by unfold q0; norm_num
lemma q0_le_one : q0 ≤ 1 := by unfold q0; norm_num

lemma tileM_mem : tileM ∈ types 2 200 := by
  simp [types, tileM, Fin.sum_univ_three]

lemma eta0_ge (I : AllItems) : (4 : ℝ) / 10 ^ 66 ≤ eta0 := by
  have h : (4 : ℝ) / 10 ^ 66 + 1 / (Nat.multinomial Finset.univ tileM : ℝ) ≤ q0 ^ 200 := I.N10
  unfold eta0 clsN
  rw [I.T01 2 200 tileM tileM_mem]
  linarith

lemma eta0_pos (I : AllItems) : 0 < eta0 := lt_of_lt_of_le (by positivity) (eta0_ge I)

lemma eta0_le (I : AllItems) : eta0 ≤ 1 := by
  have h1 : q0 ^ 200 ≤ 1 := pow_le_one₀ q0_pos.le q0_le_one
  have h2 : 0 < 1 / clsN 200 tileM := div_pos one_pos (clsN_pos I tileM_mem)
  unfold eta0; linarith

/-! ### The tile -/

lemma tile_pair (I : AllItems) : IsPair 2 200 tileMu tileT := by
  have := pair_mix2 I (eta0_pos I).le (eta0_le I) (signAvg_pair I (I.P01 2 200 tileM tileM_mem)) (I.P07 2 200)
  unfold tileMu tileT
  simpa using this

lemma eta0_le_tileT (I : AllItems) (x : Fin 200 → ℝ) : eta0 ≤ tileT x := by
  have h : 0 ≤ signAvg (typeT 200 tileM) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (by unfold typeT; positivity)
  have := mul_nonneg (sub_nonneg.2 (eta0_le I)) h
  unfold tileT; linarith

lemma tileMu_zero (I : AllItems) : tileMu 0 ≤ q0 ^ 200 := by
  have hN := clsN_pos I tileM_mem
  have : tileMu 0 = (1 - eta0) * (1 / clsN 200 tileM) + eta0 := by
    unfold tileMu; rw [signAvgMu_zero, I.T06]; simp
  rw [this]
  have h2 : q0 ^ 200 = eta0 + 1 / clsN 200 tileM := by unfold eta0; ring
  have h3 : 0 ≤ eta0 * (1 / clsN 200 tileM) := mul_nonneg (eta0_pos I).le (by positivity)
  rw [h2]; linarith

lemma tile_single (I : AllItems) (x : Fin 200 → ℝ) (j : Fin 200) (hx : ∀ i, i ≠ j → x i = 0) :
    tileT x = rhoT (x j) := by
  unfold tileT rhoT
  rw [signAvg_const _ _ ((1 - 27 / 100 * (1 - Real.cos (x j))) ^ 2)]
  intro e
  rw [I.N02 I.T05 _ j fun i hi => by rw [hx i hi, mul_zero]]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h]

/-- BT Lemma 6 for a tile of general length (general, so that nothing is evaluated at `n = 200`). -/
lemma tile_log_gen (I : AllItems) {n : ℕ} {m : Fin (2 + 1) → ℕ} (hm : m ∈ types 2 n) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (T : (Fin n → ℝ) → ℝ) (hT : ∀ x, T x = (1 - e) * signAvg (typeT n m) x + e) (hT1 : T 0 = 1) (hge : ∀ x, e ≤ T x)
    (x : Fin n → ℝ) :
    ∑ j, Real.log (T fun i => if i = j then x i else 0) - 16 / e ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (T x) := by
  classical
  let p : Option ((Fin n → Fin (2 + 1)) × (Fin n → Fin (2 + 1))) → ℝ := fun o => o.elim e fun q =>
    if q ∈ cls n m ×ˢ cls n m then (1 - e) * (clsN n m ^ 2)⁻¹ else 0
  let g : Option ((Fin n → Fin (2 + 1)) × (Fin n → Fin (2 + 1))) → Fin n → ℝ := fun o j => o.elim 1 fun q =>
    Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)
  have hexp : ∀ J : Finset (Fin n), ∑ ω, p ω * ∏ j ∈ J, g ω j = T fun j => if j ∈ J then x j else 0 := by
    intro J
    have h1 : ∀ q : (Fin n → Fin (2 + 1)) × (Fin n → Fin (2 + 1)),
        ∏ j, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * (if j ∈ J then x j else 0)) =
        ∏ j ∈ J, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j) := by
      intro q
      refine (Finset.prod_subset_one_on_sdiff (Finset.subset_univ J) ?_ ?_).symm
      · intro j hj
        rw [ite_eq_right (Finset.mem_sdiff.1 hj).2, mul_zero, Real.cos_zero]
      · intro j hj
        rw [ite_eq_left hj]
    have h2 : ∑ q : (Fin n → Fin (2 + 1)) × (Fin n → Fin (2 + 1)), p (some q) * ∏ j ∈ J, g (some q) j =
        ∑ q ∈ cls n m ×ˢ cls n m, (1 - e) * (clsN n m ^ 2)⁻¹ *
          ∏ j ∈ J, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j) := by
      refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_).symm
      · intro q hq
        have : p (some q) = 0 := ite_eq_right (Finset.mem_sdiff.1 hq).2
        rw [this, zero_mul]
      · intro q hq
        have : p (some q) = (1 - e) * (clsN n m ^ 2)⁻¹ := ite_eq_left hq
        rw [this]; rfl
    have h3 : p none * ∏ j ∈ J, g none j = e := by
      have : ∀ j ∈ J, g none j = 1 := fun _ _ => rfl
      rw [Finset.prod_eq_one this, mul_one]; rfl
    rw [hT, I.N01, Fintype.sum_option, h2, h3, ← Finset.mul_sum, Finset.sum_congr rfl fun q _ => h1 q]
    ring
  have hN := clsN_pos I hm
  have hp0 : ∀ ω, 0 ≤ p ω := by
    rintro (_ | q)
    · exact he0.le
    · simp only [p, Option.elim]
      split_ifs
      · exact mul_nonneg (sub_nonneg.2 he1) (by positivity)
      · exact le_rfl
  have hp1 : ∑ ω, p ω = 1 := by
    have := hexp ∅
    simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, ite_false] at this
    rw [this]; exact hT1
  have hs : ∀ j, 0 ≤ 1 - Real.cos (x j) := fun j => by linarith [Real.cos_le_one (x j)]
  have h := I.N04 I.N03 _ n p g (fun j => 1 - Real.cos (x j)) e he0 hp0 hp1
    (by
      rintro (_ | q) j
      · simp [g]
      · exact Real.abs_cos_le_one _)
    hs
    (by
      rintro (_ | q) j
      · simp only [g, Option.elim, sub_self, abs_zero]; linarith [hs j]
      · have h5 := I.N05 (((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ)) (x j) (by
          have h1 := (q.1 j).2; have h2 := (q.2 j).2
          rw [abs_le]; omega)
        push_cast at h5
        exact h5)
    (fun J => by rw [hexp]; exact hge _)
  have e1 : ∑ ω, p ω * ∏ j, g ω j = T x := by rw [hexp]; simp
  have e2 : ∀ j, ∑ ω, p ω * g ω j = T fun i => if i = j then x i else 0 := by
    intro j
    have := hexp {j}
    simpa only [Finset.prod_singleton, Finset.mem_singleton] using this
  rw [e1] at h
  simp_rw [e2] at h
  linarith [(abs_le.1 h).1]

/-- BT Lemma 6 for the tile. -/
lemma tile_log (I : AllItems) (x : Fin 200 → ℝ) :
    ∑ j, Real.log (rhoT (x j)) - 16 / eta0 ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin 200)).offDiag,
      (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tileT x) := by
  have h := tile_log_gen I tileM_mem (eta0_pos I) (eta0_le I) tileT (fun _ => rfl) (tile_pair I).one (eta0_le_tileT I) x
  have e2 : ∀ j, (tileT fun i => if i = j then x i else 0) = rhoT (x j) := by
    intro j
    rw [tile_single I _ j fun i hi => ite_eq_right hi, ite_eq_left rfl]
  simp_rw [e2] at h
  exact h

/-- BT 6.4: the near-origin law (the tile length is a variable, so that nothing is evaluated). -/
theorem near_gen (I : AllItems) (n b : ℕ) (hb : b = 200) (hn : 1 ≤ n) (tMu : (Fin b → ℤ) → ℝ) (tT : (Fin b → ℝ) → ℝ)
    (hpair : IsPair 2 b tMu tT) (hzero : tMu 0 ≤ q0 ^ b) (hge : ∀ y, eta0 ≤ tT y)
    (hlog : ∀ x : Fin b → ℝ, ∑ j, Real.log (rhoT (x j)) - 16 / eta0 ^ 2 *
      ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag, (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tT x)) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 2 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ q0 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  have he := eta0_pos I
  have hbr : (b : ℝ) = 200 := by rw [hb]; norm_num
  have h8 := I.N08 I.N06 (I.N07 I.T13) n b tT (fun θ => Real.log (rhoT θ)) (16 / eta0 ^ 2) (by omega) hn (by positivity)
    (fun y => lt_of_lt_of_le he (hge y)) hlog
  refine ⟨permAvgMu (prodMu (fun _ : Fin n => b) fun _ => tMu), permAvg (prodT (fun _ : Fin n => b) fun _ => tT),
    permAvg_pair I (I.P02 2 n _ _ _ fun _ => hpair), fun x => (h8 x).1.le, ?_, ?_⟩
  · rw [permAvgMu_zero]
    unfold prodMu
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (hpair).nonneg _) fun i _ => hzero
  · intro x hx
    obtain ⟨hpos, hle⟩ := h8 x
    have hf0 : ∀ θ, 0 ≤ digitF θ := fun θ => abs_nonneg _
    have hFn : 0 ≤ Fprod digitF x := Finset.prod_nonneg fun j _ => hf0 (x j)
    rcases hFn.eq_or_lt with hF | hF
    · rw [← hF, zero_mul]; exact hpos.le
    have hfk : ∀ k, 0 < digitF (x k) := fun k => by
      refine lt_of_le_of_ne (hf0 _) fun h0 => ?_
      unfold Fprod at hF
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0.symm] at hF
      exact lt_irrefl _ hF
    have hmarg : ∀ k, Real.log (digitF (x k)) + (1 - Real.cos (x k)) / 40 ≤ Real.log (rhoT (x k)) := by
      intro k
      set s := 1 - Real.cos (x k) with hs
      have hs0 : 0 ≤ s := by linarith [Real.cos_le_one (x k)]
      have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos (x k)]
      have h9 := I.N09 s hs0 hs2
      have hfs : digitF (x k) = |1 - (3 / 5 : ℝ) * s| := by unfold digitF; congr 1; rw [hs]; ring
      have hr : (1 - 27 / 100 * s) ^ 2 ≤ rhoT (x k) := by
        unfold rhoT
        rw [← hs]
        have h1 : (1 - 27 / 100 * s) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      rw [← hfs] at h9
      calc _ = Real.log (digitF (x k) * Real.exp (s / 40)) := by
            rw [Real.log_mul (hfk k).ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ _ := Real.log_le_log (mul_pos (hfk k) (Real.exp_pos _)) (h9.trans hr)
    have hsum : Real.log (Fprod digitF x) + Sx x / 40 ≤ ∑ k, Real.log (rhoT (x k)) := by
      unfold Fprod Sx
      rw [Real.log_prod fun k _ => (hfk k).ne', Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hmarg k
    have hS0 : 0 ≤ Sx x := Finset.sum_nonneg fun k _ => by linarith [Real.cos_le_one (x k)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK : ((∑ _i : Fin n, b : ℕ) : ℝ) = n * 200 := by push_cast; simp [hbr]
    have hrem : 16 / eta0 ^ 2 * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * Sx x ^ 2 ≤ Sx x / 80 := by
      rw [hK] at hx
      unfold dlt at hx
      rw [hbr]
      have hden : (0 : ℝ) < (n : ℝ) * 200 - 1 := by linarith
      have hx' : Sx x * 509440 ≤ eta0 ^ 2 * (n * 200) := by
        have := mul_le_mul_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 509440)
        calc _ ≤ _ := this
          _ = _ := by field_simp
      rw [div_mul_eq_mul_div, div_le_iff₀ hden, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 : Sx x * (Sx x * 509440) ≤ Sx x * (eta0 ^ 2 * (n * 200)) := mul_le_mul_of_nonneg_left hx' hS0
      have h4 : Sx x * eta0 ^ 2 * (n * 200) ≤ Sx x * eta0 ^ 2 * (2 * (n * 200 - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hfin : Real.log (Fprod digitF x) + Sx x / 80 ≤
        Real.log (permAvg (prodT (fun _ : Fin n => b) fun _ => tT) x) := by
      refine le_trans ?_ hle
      linarith
    have := Real.exp_le_exp.2 hfin
    rwa [Real.exp_add, Real.exp_log hF, Real.exp_log hpos] at this

theorem near (I : AllItems) (n b : ℕ) (hb : b = 200) (hn : 1 ≤ n) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 2 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ q0 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  have hb' := hb
  subst hb'
  exact near_gen I n _ hb hn tileMu tileT (tile_pair I) (tileMu_zero I) (eta0_le_tileT I) (tile_log I)

end B3Block

import B3Block.SkelFar

/-! # Skeleton, carries: BT section 1.3 (Lemma 0) and section 8 -/

set_option linter.style.longLine false

open Finset

namespace B3Block

/-- Inverse of `restr`. -/
def unrestr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (u : ∀ i, Fin (κ i) → α) : Fin (∑ i, κ i) → α :=
  fun p => u (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

lemma restr_unrestr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (u : ∀ i, Fin (κ i) → α) : restr κ (unrestr κ u) = u := by
  funext i j
  have key : ∀ q : (i : Fin R) × Fin (κ i), q = ⟨i, j⟩ → u q.1 q.2 = u i j := by rintro _ rfl; rfl
  exact key _ (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)

lemma unrestr_restr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → α) : unrestr κ (restr κ v) = v := by
  funext p
  simp [restr, unrestr]

lemma mem_box {H n : ℕ} {v : Fin n → ℤ} : v ∈ box H n ↔ ∀ j, |v j| ≤ H := by
  simp [box, Fintype.mem_piFinset, abs_le]

lemma restr_mem {H R : ℕ} {κ : Fin R → ℕ} {v : Fin (∑ i, κ i) → ℤ} (hv : v ∈ box H _) (i : Fin R) :
    restr κ v i ∈ box H (κ i) := mem_box.2 fun _ => mem_box.1 hv _

lemma unrestr_mem {H R : ℕ} {κ : Fin R → ℕ} {u : ∀ i, Fin (κ i) → ℤ} (hu : ∀ i, u i ∈ box H (κ i)) :
    unrestr κ u ∈ box H _ := mem_box.2 fun _ => mem_box.1 (hu _) _

/-- Row sums of products (BT 1.3, product rule). -/
lemma rowSum_prod (I : AllItems) {H R : ℕ} (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (b : Fin R → ℝ)
    (h0 : ∀ i v, 0 ≤ μ i v) (hb : ∀ i, ∀ s ∈ relStates, rowSum H (μ i) s ≤ b i) (s) (hs : s ∈ relStates) :
    rowSum H (prodMu κ μ) s ≤ ∏ i, b i := by
  refine le_trans (le_of_eq ?_) (I.C04 I.C15 I.C16 I.C17 H R κ μ b h0 hb s hs)
  unfold rowSum
  refine Finset.sum_bij' (fun v _ => restr κ v) (fun u _ => unrestr κ u) ?_ ?_ ?_ ?_ ?_
  · intro v hv; exact Fintype.mem_piFinset.2 fun i => restr_mem hv i
  · intro u hu; exact unrestr_mem (Fintype.mem_piFinset.1 hu)
  · intro v _; exact unrestr_restr κ v
  · intro u _; exact restr_unrestr κ u
  · intro v _; rw [I.C03 R κ v]; rfl

/-- BT Lemma 0: `ν(M) ≤ b^M` if all row sums are at most `b`. -/
lemma nu_le (I : AllItems) {K : ℕ} (μ : (Fin K → ℤ) → ℝ) (b : ℝ) (h0 : ∀ v, 0 ≤ μ v)
    (hb : ∀ s ∈ relStates, rowSum 8 μ s ≤ b) (N M : ℕ) (hN : M * K ≤ N) : carryNu 8 K μ N M ≤ b ^ M := by
  have hO : ((0, 0) : ℤ × ℤ) ∈ relStates := by decide
  have h4 := I.C04 I.C15 I.C16 I.C17 8 M (fun _ => K) (fun _ => μ) (fun _ => b) (fun _ => h0) (fun _ => hb) (0, 0) hO
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  refine le_trans ?_ h4
  unfold carryNu
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun u hu => ?_
  have hp : 0 ≤ ∏ m, μ (u m) := Finset.prod_nonneg fun _ _ => h0 _
  have hr := (I.C14 (List.ofFn fun i => List.ofFn (u i)).flatten (0, 0) hO).1.1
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
    have hd : ∀ d ∈ List.ofFn v, |d| ≤ 8 := by
      intro d hd
      obtain ⟨p, rfl⟩ := (List.mem_ofFn' v d).1 hd
      exact_mod_cast mem_box.1 (unrestr_mem (H := 8) (κ := κ) hbox) p
    rw [hlist, I.C02 _ s hd hs hacc, mul_one]

/-- BT Lemma 9. -/
lemma typeMu_le (I : AllItems) {H n : ℕ} {m : Fin (H + 1) → ℕ} (hn : 1 ≤ n) (hm : m ∈ types H n) (v : Fin n → ℤ) :
    typeMu n m v ≤ ((n : ℝ) + 1) ^ H / clsN n m * ∏ j, rho (fun k => (m k : ℝ) / (n : ℝ)) (v j) := by
  have hN := clsN_pos I hm
  have h6 := I.C06 H n m v hn hm
  have h7 := I.C07 H n m hn hm
  rw [← I.T01 H n m hm] at h7
  change 1 ≤ _ * (clsN n m * _) at h7
  set B := ∏ k, ((m k : ℝ) / (n : ℝ)) ^ m k
  have hB : 0 ≤ B := Finset.prod_nonneg fun k _ => by positivity
  have hT : 0 ≤ typeMu n m v := by unfold typeMu; positivity
  have h8 : 1 ≤ ((n : ℝ) + 1) ^ H * (clsN n m * B) :=
    h7.trans (mul_le_mul_of_nonneg_right (I.T02 H n) (by positivity))
  calc typeMu n m v ≤ typeMu n m v * (((n : ℝ) + 1) ^ H * (clsN n m * B)) := le_mul_of_one_le_right hT h8
    _ = ((n : ℝ) + 1) ^ H / clsN n m * (typeMu n m v * clsN n m ^ 2 * B) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- BT Proposition 12 (constant 1200 in place of 700). -/
lemma rowSum_type (I : AllItems) {n : ℕ} {m : Fin (8 + 1) → ℕ} (hn : 2 ≤ n) (hm : m ∈ types 8 n) (s)
    (hs : s ∈ relStates) :
    rowSum 8 (typeMu n m) s ≤ 1200 * n * ((n : ℝ) + 1) ^ 8 / Neff penW n m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN := clsN_pos I hm
  set β : Fin 9 → ℝ := fun k => (m k : ℝ) / (n : ℝ) with hβ
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by positivity
  have hmsum : ∑ k, (m k : ℝ) = n := by exact_mod_cast sum_of_mem_types hm
  have hβ1 : ∑ k, β k = 1 := by
    rw [hβ, ← Finset.sum_div, hmsum, div_self hn0.ne']
  set y0 := min (β 0 + β 1) (β 7 + β 8) with hy0
  have hy0h : y0 ≤ 1 / 2 := by
    have h1 : β 0 + β 1 + (β 7 + β 8) ≤ 1 := by
      rw [← hβ1]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      have := hβ0 2; have := hβ0 3; have := hβ0 4; have := hβ0 5; have := hβ0 6
      change β 0 + β 1 + (β 7 + β 8) ≤ β 0 + (β 1 + (β 2 + (β 3 + (β 4 + (β 5 + (β 6 + (β 7 + (β 8 + 0))))))))
      linarith
    rcases min_le_iff.1 (le_refl y0) with h | h <;>
      linarith [min_le_left (β 0 + β 1) (β 7 + β 8), min_le_right (β 0 + β 1) (β 7 + β 8)]
  set y := max y0 (1 / (n : ℝ)) with hy
  have hyn : 1 / (n : ℝ) ≤ y := le_max_right _ _
  have hyh : y ≤ 1 / 2 := max_le hy0h (one_div_le_one_div_of_le two_pos hn2)
  obtain ⟨wA, wC, wD, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, r1, r2, r3, r4'⟩ := I.C11 I.C10 n y hn hyn hyh
  set L := Real.exp (12 / 5 * y) with hL
  obtain ⟨p0, p3, p6, p7, p4⟩ := I.C08 β y hβ0 hβ1 (le_max_left _ _) hyh
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  have hA : 0 ≤ wA := hpos.le.trans a1
  have hC : 0 ≤ wC := hpos.le.trans a2
  have hDw : 0 ≤ wD := hpos.le.trans a3
  have m1 := mul_le_mul_of_nonneg_right p3 hA
  have m2 := mul_le_mul_of_nonneg_right p7 hC
  have m3 := mul_le_mul_of_nonneg_right p4 hC
  have m4 := mul_le_mul_of_nonneg_right p7 hDw
  have m5 := mul_le_mul_of_nonneg_right p0 hA
  have m6 := mul_le_mul_of_nonneg_right p6 hA
  have row := I.C09 (rho (H := 8) β) wA wC wD L (fun d => (I.C13 8 β d).1) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have it := I.C05 8 (rho (H := 8) β) (wvec wA wC wD) L (fun d => (I.C13 8 β d).2) (Real.exp_pos _).le row n s hs
  have hw100 : wvec wA wC wD s ≤ 100 := by
    unfold wvec; split_ifs <;> linarith
  have hwn : ∀ s' ∈ relStates, 1 ≤ (n : ℝ) * wvec wA wC wD s' := by
    intro s' _
    have : 1 / (n : ℝ) ≤ wvec wA wC wD s' := by
      unfold wvec; split_ifs
      · rw [div_le_one hn0]; linarith
      all_goals assumption
    rwa [div_le_iff₀' hn0] at this
  have hrow : rowSum 8 (typeMu n m) s ≤ ((n : ℝ) + 1) ^ 8 / clsN n m * n * (L ^ n * 100) := by
    calc rowSum 8 (typeMu n m) s
        ≤ ∑ v ∈ box 8 n, ((n : ℝ) + 1) ^ 8 / clsN n m * n *
            ((∏ j, rho (H := 8) β (v j)) * runW (wvec wA wC wD) s (List.ofFn v)) := by
          unfold rowSum
          refine Finset.sum_le_sum fun v _ => ?_
          have hc := (I.C14 (List.ofFn v) s hs)
          have h1 := typeMu_le I (by omega) hm v
          have hpr : 0 ≤ ∏ j, rho (H := 8) β (v j) := Finset.prod_nonneg fun j _ => (I.C13 8 β _).2
          calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 hc.1.1
            _ ≤ _ := mul_le_mul_of_nonneg_left (hc.2 _ n hn0.le hwn)
                (mul_nonneg (div_nonneg (by positivity) hN.le) hpr)
            _ = _ := by ring
      _ = ((n : ℝ) + 1) ^ 8 / clsN n m * n *
            ∑ v ∈ box 8 n, (∏ j, rho (H := 8) β (v j)) * runW (wvec wA wC wD) s (List.ofFn v) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (it.trans ?_) (mul_nonneg (div_nonneg (by positivity) hN.le) hn0.le)
          exact mul_le_mul_of_nonneg_left hw100 (pow_pos (Real.exp_pos _) n).le
  have hLn : L ^ n * 100 ≤ 1200 * Real.exp (penW m) := by
    have hny : (n : ℝ) * y0 = ((min (m 0 + m 1) (m 7 + m 8) : ℕ) : ℝ) := by
      rw [hy0, mul_min_of_nonneg _ _ hn0.le]
      push_cast
      simp only [hβ]
      congr 1 <;> field_simp
    have hy' : y ≤ y0 + 1 / n := by
      refine max_le (by linarith) ?_
      have : 0 ≤ y0 := le_min (add_nonneg (hβ0 _) (hβ0 _)) (add_nonneg (hβ0 _) (hβ0 _))
      linarith
    have h1 : (n : ℝ) * (12 / 5 * y) ≤ penW m + 12 / 5 := by
      unfold penW
      rw [← hny]
      have := mul_le_mul_of_nonneg_left hy' hn0.le
      rw [mul_add, mul_one_div, div_self hn0.ne'] at this
      linarith
    calc L ^ n * 100 = Real.exp (n * (12 / 5 * y)) * 100 := by rw [hL, ← Real.exp_natCast_mul]
      _ ≤ Real.exp (penW m + 12 / 5) * 100 := by gcongr
      _ = Real.exp (penW m) * (100 * Real.exp (12 / 5)) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (penW m) * 1200 := mul_le_mul_of_nonneg_left I.K10.2 (Real.exp_pos _).le
      _ = _ := by ring
  calc _ ≤ _ := hrow
    _ ≤ ((n : ℝ) + 1) ^ 8 / clsN n m * n * (1200 * Real.exp (penW m)) :=
        mul_le_mul_of_nonneg_left hLn (mul_nonneg (div_nonneg (by positivity) hN.le) hn0.le)
    _ = _ := by
        unfold Neff
        rw [Real.exp_neg]
        have := Real.exp_pos (penW m)
        field_simp

/-- BT (8.3). -/
lemma rowSum_far (I : AllItems) {θ : ℝ} (hθ : 0 < θ) {R : ℕ} {κ : Fin R → ℕ}
    (hW : 1 ≤ farTot (H := 8) penW θ κ) (h2 : ∀ i, 2 ≤ κ i) (s) (hs : s ∈ relStates) :
    rowSum 8 (farMu (H := 8) penW θ κ) s ≤
      θ ^ (∑ i, κ i) * ∏ i, (((κ i : ℝ) + 1) ^ 8 * (1200 * κ i * ((κ i : ℝ) + 1) ^ 8)) := by
  have e : rowSum 8 (farMu (H := 8) penW θ κ) s =
      ∑ M ∈ tuples 8 κ, farW penW θ κ M / farTot penW θ κ * rowSum 8 (prodMu κ fun i => typeMu (κ i) (M i)) s := by
    unfold rowSum farMu
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine far_functional I hθ hW _ _ (fun i => by positivity) fun M hM => ?_
  have hM' := mem_tuples.1 hM
  refine rowSum_prod I κ _ _ (fun i v => ?_) (fun i s hs => rowSum_type I (h2 i) (hM' i) s hs) s hs
  unfold typeMu; positivity

/-- BT (8.4). -/
lemma rowSum_near (I : AllItems) {n : ℕ} (hn : 2 ≤ n) {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ}
    (hμ : IsPair 2 n μ T) (s) (hs : s ∈ relStates) : rowSum 8 μ s ≤ μ 0 := by
  classical
  have h0 : (0 : Fin n → ℤ) ∈ box 8 n := mem_box.2 fun j => by simp
  unfold rowSum
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · exact mul_le_of_le_one_right (hμ.nonneg _) (I.C14 _ s hs).1.2
  · intro v _ hv
    by_cases h2 : v ∈ box 2 n
    · rw [I.C12 n v hn h2 hv s hs, mul_zero]
    · rw [hμ.supp v h2, zero_mul]

lemma rowSum_mix {n : ℕ} (α : ℝ) (μ μ' : (Fin n → ℤ) → ℝ) (s) :
    rowSum 8 (fun v => (1 - α) * μ v + α * μ' v) s = (1 - α) * rowSum 8 μ s + α * rowSum 8 μ' s := by
  unfold rowSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end B3Block

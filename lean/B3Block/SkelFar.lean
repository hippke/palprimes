import B3Block.Statements

/-! # Skeleton, far part: BT sections 3 to 5 (general degree `H`, general `f`, weights and penalty) -/

set_option linter.style.longLine false

open Finset

namespace B3Block

variable {H : ℕ}

lemma one_le_clsN (I : AllItems) {n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n) : 1 ≤ clsN n m := by
  unfold clsN
  rw [I.T01 H n m hm]
  exact_mod_cast Nat.multinomial_pos _ _

lemma clsN_pos (I : AllItems) {n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n) : 0 < clsN n m :=
  lt_of_lt_of_le one_pos (one_le_clsN I hm)

lemma Neff_pos (I : AllItems) (pen : (Fin (H + 1) → ℕ) → ℝ) {n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n) :
    0 < Neff pen n m := mul_pos (clsN_pos I hm) (Real.exp_pos _)

lemma sum_of_mem_types {n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n) : ∑ k, m k = n := by
  simpa [types] using hm

/-- The Hölder split with weights (BT Lemma 1). -/
lemma holder_weighted (I : AllItems) {n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n)
    (z φ : Fin (H + 1) → ℝ) (pen : (Fin (H + 1) → ℕ) → ℝ) (hpen : pen m ≤ ∑ k, φ k * m k)
    {θ₁ p l : ℝ} (hθ : 0 < θ₁) (hp : 1 ≤ p) (hl : l = 1 - 1 / p) (hB : NormCond z φ θ₁ p) :
    (∏ k, |z k| ^ m k) * clsN n m ≤ (θ₁ ^ n * Neff pen n m) ^ l := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 ≤ l := by
    rw [hl, sub_nonneg, div_le_one hp0]; exact hp
  have hpl : p * l = p - 1 := by rw [hl]; field_simp
  have hN := clsN_pos I hm
  have hNm : clsN n m = (Nat.multinomial Finset.univ m : ℝ) := by unfold clsN; rw [I.T01 H n m hm]
  have h := I.T04 (Fin (H + 1)) (fun k => |z k| * Real.exp (l * φ k)) (fun k => by positivity) m p hp
  rw [← hNm, sum_of_mem_types hm, ← hl] at h
  have e1 : ∏ k, (|z k| * Real.exp (l * φ k)) ^ m k = (∏ k, |z k| ^ m k) * Real.exp (l * ∑ k, φ k * m k) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.exp_natCast_mul]
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, (|z k| * Real.exp (l * φ k)) ^ p = ∑ k, |z k| ^ p * Real.exp ((p - 1) * φ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    rw [← hpl]; ring
  rw [e1, e2] at h
  have hZ0 : 0 ≤ ∑ k, |z k| ^ p * Real.exp ((p - 1) * φ k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have e3 : ((∑ k, |z k| ^ p * Real.exp ((p - 1) * φ k)) ^ n) ^ (1 / p) ≤ (θ₁ ^ n) ^ l := by
    calc _ ≤ ((θ₁ ^ (p - 1)) ^ n) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hZ0 hB n) (by positivity)
      _ = (θ₁ ^ n) ^ l := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, ← Real.rpow_mul hθ.le,
            ← Real.rpow_mul hθ.le]
          congr 1
          rw [hl]; field_simp
  have hE := Real.exp_pos (l * ∑ k, φ k * m k)
  have hZ1 : 0 ≤ ∏ k, |z k| ^ m k := Finset.prod_nonneg fun k _ => by positivity
  have e4 : (θ₁ ^ n * Neff pen n m) ^ l = (θ₁ ^ n) ^ l * clsN n m ^ l * Real.exp (-(l * pen m)) := by
    unfold Neff
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hN.le (Real.exp_pos _).le, ← Real.exp_mul]
    rw [show -pen m * l = -(l * pen m) by ring]; ring
  rw [e4, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc (∏ k, |z k| ^ m k) * clsN n m * Real.exp (l * pen m)
      ≤ (∏ k, |z k| ^ m k) * clsN n m * Real.exp (l * ∑ k, φ k * m k) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hpen hl0
    _ = (∏ k, |z k| ^ m k) * Real.exp (l * ∑ k, φ k * m k) * clsN n m := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right e3 (Real.rpow_nonneg hN.le _)

lemma types_nonempty (I : AllItems) (n : ℕ) : (types H n).Nonempty := ⟨_, (I.T07 H n 0).1⟩

/-- BT Lemma 1 + Lemma 3, (4.1), in exponential form. -/
lemma one_block (I : AllItems) {f : ℝ → ℝ} (hf : ∀ θ, 0 ≤ f θ) {φ : Fin (H + 1) → ℝ} {θ₁ : ℝ} (hθ : 0 < θ₁)
    (hP : PolyHyp H f φ θ₁) (pen : (Fin (H + 1) → ℕ) → ℝ) (hpen : ∀ m, pen m ≤ ∑ k, φ k * m k)
    {n : ℕ} (x : Fin n → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ m ∈ types H n, Fprod f x ≤ (((n : ℝ) + 1) ^ H) ^ 2 * (θ₁ ^ n * Neff pen n m) ^ τ * typeT n m x := by
  set l := τ / 2
  set p := 1 / (1 - l)
  have hl1 : 0 < 1 - l := by simp only [l]; linarith
  have hp1 : 1 ≤ p := by rw [le_div_iff₀ hl1]; simp only [l]; linarith
  have hp2 : p ≤ 2 := by rw [div_le_iff₀ hl1]; simp only [l]; linarith
  have hlp : l = 1 - 1 / p := by simp [p]
  obtain ⟨z, hA, hB⟩ := hP p hp1 hp2
  set g : (Fin (H + 1) → ℕ) → ℝ := fun m => (θ₁ ^ n * Neff pen n m) ^ l * ‖typeS n m x‖
  obtain ⟨m, hm, hmax⟩ := (types H n).exists_max_image g (types_nonempty I n)
  refine ⟨m, hm, ?_⟩
  have hg0 : 0 ≤ g m := by
    have := Neff_pos I pen hm
    positivity
  have key : ∏ j, ‖trigP z (x j)‖ ≤ ((n : ℝ) + 1) ^ H * g m := by
    calc _ ≤ _ := I.T03 H n z x
      _ ≤ ∑ m' ∈ types H n, g m := Finset.sum_le_sum fun m' hm' => le_trans
          (mul_le_mul_of_nonneg_right (holder_weighted I hm' z φ pen (hpen m') hθ hp1 hlp hB) (norm_nonneg _)) (hmax m' hm')
      _ = ((types H n).card : ℝ) * g m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (I.T02 H n) hg0
  have hG : 0 ≤ θ₁ ^ n * Neff pen n m := (mul_pos (pow_pos hθ n) (Neff_pos I pen hm)).le
  calc Fprod f x ≤ ∏ j, ‖trigP z (x j)‖ ^ 2 := Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hA _
    _ = (∏ j, ‖trigP z (x j)‖) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ (((n : ℝ) + 1) ^ H * g m) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) key 2
    _ = _ := by
      have : ((θ₁ ^ n * Neff pen n m) ^ l) ^ 2 = (θ₁ ^ n * Neff pen n m) ^ τ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hG]; congr 1; simp [l]
      simp only [g, mul_pow, this, typeT]; ring

lemma prod_restr {R : ℕ} (κ : Fin R → ℕ) {α : Type} (g : α → ℝ) (x : Fin (∑ i, κ i) → α) :
    ∏ k, g (x k) = ∏ i, ∏ j, g (restr κ x i j) := by
  rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]; rfl

lemma sum_restr {R : ℕ} (κ : Fin R → ℕ) {α : Type} (g : α → ℝ) (x : Fin (∑ i, κ i) → α) :
    ∑ k, g (x k) = ∑ i, ∑ j, g (restr κ x i j) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]; rfl

lemma Fprod_restr {R : ℕ} (κ : Fin R → ℕ) (f : ℝ → ℝ) (x : Fin (∑ i, κ i) → ℝ) :
    Fprod f x = ∏ i, Fprod f (restr κ x i) := prod_restr κ f x

/-- The selection step (BT 5.2) in abstract form. -/
lemma select (I : AllItems) {R : ℕ} {α : Type} (t : Fin R → Finset α) (a b : Fin R → α → ℝ) (L D : ℝ) (hD : 0 ≤ D)
    (hne : ∀ i, (t i).Nonempty) (hspread : ∀ i, ∀ m ∈ t i, ∀ m' ∈ t i, a i m - a i m' ≤ D)
    (hL : ∀ τ M, 0 ≤ τ → τ ≤ 1 → Active t a b τ M → L ≤ ∑ i, (b i (M i) + τ * a i (M i))) :
    ∃ M : Fin R → α, (∀ i, M i ∈ t i) ∧ L - D ≤ ∑ i, b i (M i) + min 0 (∑ i, a i (M i)) := by
  have hsplit : ∀ (τ : ℝ) (M : Fin R → α), ∑ i, (b i (M i) + τ * a i (M i)) = ∑ i, b i (M i) + τ * ∑ i, a i (M i) := fun τ M => by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rcases I.S01 I.S03 I.S04 (Fin R) α t a b hne with ⟨M, hM, h⟩ | ⟨M, hM, h⟩ | ⟨τ, h0, h1, M, M', hM, hM', h, h'⟩
  · refine ⟨M, hM.1, ?_⟩
    have := hL 0 M le_rfl zero_le_one hM
    rw [hsplit] at this
    rw [min_eq_left h]; linarith
  · refine ⟨M, hM.1, ?_⟩
    have := hL 1 M zero_le_one le_rfl hM
    rw [hsplit] at this
    rw [min_eq_right h]; linarith
  · obtain ⟨M'', hA, hp, hq⟩ := I.S02 (Fin R) α t a b τ D M M' hD hspread hM hM' h h'
    refine ⟨M'', hA.1, ?_⟩
    have := hL τ M'' h0 h1 hA
    rw [hsplit] at this
    rw [min_eq_left hp]
    nlinarith

/-- Parameters of the far part. -/
structure FarData (H : ℕ) (f : ℝ → ℝ) (φ : Fin (H + 1) → ℝ) (pen : (Fin (H + 1) → ℕ) → ℝ) (θ₁ η h Ph : ℝ)
    (k0 : Fin (H + 1)) : Prop where
  f0 : ∀ θ, 0 ≤ f θ
  th : 0 < θ₁
  eta : 0 < η
  h0 : 0 < h
  hth : -h ≤ Real.log θ₁
  poly : PolyHyp H f φ θ₁
  pen0 : ∀ m, 0 ≤ pen m
  penle : ∀ m, pen m ≤ ∑ k, φ k * m k
  Ph0 : 0 ≤ Ph
  penub : ∀ n, ∀ m ∈ types H n, pen m ≤ Ph * n
  pencen : ∀ n, pen (Pi.single k0 n) = 0

variable {f : ℝ → ℝ} {φ : Fin (H + 1) → ℝ} {pen : (Fin (H + 1) → ℕ) → ℝ} {θ₁ η h Ph : ℝ} {k0 : Fin (H + 1)}

lemma log_Neff_spread (I : AllItems) (P : FarData H f φ pen θ₁ η h Ph k0) {n : ℕ} {m m' : Fin (H + 1) → ℕ}
    (hm : m ∈ types H n) (hm' : m' ∈ types H n) :
    Real.log (Neff pen n m) - Real.log (Neff pen n m') ≤ (Real.log ((H : ℝ) + 1) + Ph) * n := by
  have e : ∀ m ∈ types H n, Real.log (Neff pen n m) = Real.log (clsN n m) - pen m := fun m hm => by
    unfold Neff
    rw [Real.log_mul (clsN_pos I hm).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [e m hm, e m' hm']
  have h1 : Real.log (clsN n m) ≤ n * Real.log ((H : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (clsN_pos I hm) (I.T11 H n m)
  have h2 := Real.log_nonneg (one_le_clsN I hm')
  have h3 := P.pen0 m
  have h4 := P.penub n m' hm'
  linarith

/-- BT Proposition 5 up to the division by `W`. -/
lemma far_select (I : AllItems) (P : FarData H f φ pen θ₁ η h Ph k0) {R : ℕ} (κ : Fin R → ℕ) (k : ℝ) (hk : 0 ≤ k)
    (hκ : ∀ i, (κ i : ℝ) ≤ k) (d : ℝ) (_hd0 : 0 ≤ d)
    (x : Fin (∑ i, κ i) → ℝ) (hF : 0 < Fprod f x) (hd : d * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod f x)) :
    ∃ M ∈ tuples H κ, Fprod f x * Real.exp (d * η / (h + η) * ((∑ i, κ i : ℕ) : ℝ)
        - 2 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) - (Real.log ((H : ℝ) + 1) + Ph) * k) ≤
      farW pen (θ₁ * Real.exp η) κ M * prodT κ (fun i => typeT (κ i) (M i)) x := by
  classical
  set θ := θ₁ * Real.exp η with hθdef
  have hθ : 0 < θ := mul_pos P.th (Real.exp_pos _)
  have hlogθ : Real.log θ = Real.log θ₁ + η := by
    rw [hθdef, Real.log_mul P.th.ne' (Real.exp_pos _).ne', Real.log_exp]
  set D := (Real.log ((H : ℝ) + 1) + Ph) * k
  have hlogH : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hD : 0 ≤ D := mul_nonneg (add_nonneg hlogH P.Ph0) hk
  have hFr := Fprod_restr κ f x
  have hFi0 : ∀ i, 0 ≤ Fprod f (restr κ x i) := fun i => Finset.prod_nonneg fun j _ => P.f0 _
  have hFi : ∀ i, 0 < Fprod f (restr κ x i) := fun i => by
    refine lt_of_le_of_ne (hFi0 i) fun h0 => ?_
    rw [hFr, Finset.prod_eq_zero (Finset.mem_univ i) h0.symm] at hF
    exact lt_irrefl _ hF
  have hlogF : Real.log (Fprod f x) = ∑ i, Real.log (Fprod f (restr κ x i)) := by
    rw [hFr, Real.log_prod fun i _ => (hFi i).ne']
  set t : Fin R → Finset (Fin (H + 1) → ℕ) := fun i =>
    (types H (κ i)).filter fun m => 0 < typeT (κ i) m (restr κ x i) with ht
  set a : Fin R → (Fin (H + 1) → ℕ) → ℝ := fun i m => Real.log (Neff pen (κ i) m) + κ i * Real.log θ with ha
  set b : Fin R → (Fin (H + 1) → ℕ) → ℝ := fun i m =>
    Real.log (typeT (κ i) m (restr κ x i)) - Real.log (Fprod f (restr κ x i)) with hb
  have htm : ∀ i m, m ∈ t i → m ∈ types H (κ i) ∧ 0 < typeT (κ i) m (restr κ x i) := fun i m hm => by
    simpa [ht] using hm
  have cen : ∀ i, (Pi.single k0 (κ i) : Fin (H + 1) → ℕ) ∈ t i := fun i => by
    simp only [ht, Finset.mem_filter]
    refine ⟨(I.T07 H (κ i) k0).1, ?_⟩
    rw [(I.T07 H (κ i) k0).2.2]; exact one_pos
  set LV := ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) with hLV
  have hLVi : ∀ i, 0 ≤ Real.log (((κ i : ℝ) + 1) ^ H) := fun i =>
    Real.log_nonneg (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (κ i)]))
  have hLV0 : 0 ≤ LV := Finset.sum_nonneg fun i _ => hLVi i
  set K : ℝ := ((∑ i, κ i : ℕ) : ℝ) with hKdef
  have hK : K = ∑ i, (κ i : ℝ) := by rw [hKdef]; push_cast; rfl
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the two lower bounds
  have low1 : ∀ i τ, 0 ≤ τ → τ ≤ 1 → ∃ m ∈ t i,
      τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H) ≤ b i m + τ * a i m := by
    intro i τ h0 h1
    obtain ⟨m, hm, hle⟩ := one_block I P.f0 P.th P.poly pen P.penle (restr κ x i) h0 h1
    have hN := Neff_pos I pen hm
    have hV : (0 : ℝ) < ((κ i : ℝ) + 1) ^ H := by positivity
    have hG : 0 < θ₁ ^ κ i * Neff pen (κ i) m := mul_pos (pow_pos P.th _) hN
    have hGt : 0 < (θ₁ ^ κ i * Neff pen (κ i) m) ^ τ := Real.rpow_pos_of_pos hG _
    have hT : 0 < typeT (κ i) m (restr κ x i) := by
      refine lt_of_le_of_ne (by unfold typeT; positivity) fun h0 => ?_
      rw [← h0, mul_zero] at hle
      exact absurd (hFi i) (not_lt.2 hle)
    refine ⟨m, by simp [ht, hm, hT], ?_⟩
    have hlog := Real.log_le_log (hFi i) hle
    rw [Real.log_mul (by positivity) hT.ne', Real.log_mul (by positivity) hGt.ne', Real.log_pow _ 2,
      Real.log_rpow hG, Real.log_mul (pow_pos P.th _).ne' hN.ne', Real.log_pow θ₁ (κ i)] at hlog
    simp only [ha, hb, hlogθ]
    push_cast at hlog
    nlinarith
  have low2 : ∀ i τ, 0 ≤ τ → -Real.log (Fprod f (restr κ x i)) - τ * κ i * h ≤
      b i (Pi.single k0 (κ i)) + τ * a i (Pi.single k0 (κ i)) := by
    intro i τ h0
    have hN : Neff pen (κ i) (Pi.single k0 (κ i)) = 1 := by
      unfold Neff; rw [P.pencen, (I.T07 H (κ i) k0).2.1]; simp
    simp only [ha, hb, hN, (I.T07 H (κ i) k0).2.2, Real.log_one, hlogθ]
    have : 0 ≤ τ * (κ i * (Real.log θ₁ + η + h)) :=
      mul_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) (by linarith [P.hth, P.eta]))
    nlinarith
  have hhe : 0 < h + η := add_pos P.h0 P.eta
  obtain ⟨M, hMt, hM⟩ := select I t a b (d * η / (h + η) * K - 2 * LV) D hD (fun i => ⟨_, cen i⟩)
    (by
      intro i m hm m' hm'
      have := log_Neff_spread I P (htm i m hm).1 (htm i m' hm').1
      have h2 : (Real.log ((H : ℝ) + 1) + Ph) * (κ i : ℝ) ≤ D :=
        mul_le_mul_of_nonneg_left (hκ i) (add_nonneg hlogH P.Ph0)
      simp only [ha]; linarith)
    (by
      intro τ M h0 h1 hA
      rcases le_total d (τ * (h + η)) with hc | hc
      · have s1 : ∑ i, (τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H)) ≤ ∑ i, (b i (M i) + τ * a i (M i)) :=
          Finset.sum_le_sum fun i _ => by
            obtain ⟨m, hm, hle⟩ := low1 i τ h0 h1
            exact hle.trans (hA.2 i m hm)
        have s2 : ∑ i, (τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H)) = τ * K * η - 2 * LV := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← hK]
        have s3 : d * η / (h + η) ≤ τ * η := by
          rw [div_le_iff₀ hhe]; nlinarith [P.eta]
        nlinarith
      · have s1 : ∑ i, (-Real.log (Fprod f (restr κ x i)) - τ * κ i * h) ≤ ∑ i, (b i (M i) + τ * a i (M i)) :=
          Finset.sum_le_sum fun i _ => (low2 i τ h0).trans (hA.2 i _ (cen i))
        have s2 : ∑ i, (-Real.log (Fprod f (restr κ x i)) - τ * κ i * h) = -Real.log (Fprod f x) - τ * K * h := by
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hlogF, ← Finset.sum_mul, ← Finset.mul_sum, ← hK]
        have s3 : d * η / (h + η) ≤ d - τ * h := by
          have : d * η / (h + η) = d - d / (h + η) * h := by field_simp; ring
          rw [this]
          have : τ ≤ d / (h + η) := by rw [le_div_iff₀ hhe]; exact hc
          nlinarith [P.h0]
        have s4 : d * η / (h + η) * K ≤ (d - τ * h) * K := mul_le_mul_of_nonneg_right s3 hK0
        linarith [s1, s2, s4, hd, hLV0, sub_mul d (τ * h) K, mul_right_comm τ K h])
  have hMty : ∀ i, M i ∈ types H (κ i) := fun i => (htm i _ (hMt i)).1
  refine ⟨M, by simpa [tuples, Fintype.mem_piFinset] using hMty, ?_⟩
  have hw : farW pen θ κ M = Real.exp (min 0 (∑ i, a i (M i))) := by
    unfold farW
    have : ∏ i, (Neff pen (κ i) (M i) * θ ^ κ i) = Real.exp (∑ i, a i (M i)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [ha]
      rw [Real.exp_add, Real.exp_log (Neff_pos I pen (hMty i)), ← Real.log_pow, Real.exp_log (pow_pos hθ _)]
    rw [this]
    rcases le_total 0 (∑ i, a i (M i)) with hc | hc
    · rw [min_eq_left hc, Real.exp_zero, min_eq_left (Real.one_le_exp hc)]
    · rw [min_eq_right hc, min_eq_right (Real.exp_le_one_iff.2 hc)]
  have hT : prodT κ (fun i => typeT (κ i) (M i)) x = Fprod f x * Real.exp (∑ i, b i (M i)) := by
    unfold prodT
    rw [Real.exp_sum, hFr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hb]
    rw [Real.exp_sub, Real.exp_log (htm i _ (hMt i)).2, Real.exp_log (hFi i), mul_div_cancel₀ _ (hFi i).ne']
  rw [hw, hT]
  calc _ ≤ Fprod f x * Real.exp (∑ i, b i (M i) + min 0 (∑ i, a i (M i))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hM) hF.le
    _ = _ := by rw [Real.exp_add]; ring

/-! ### The mixture -/

lemma mem_tuples {R : ℕ} {κ : Fin R → ℕ} {M : Fin R → Fin (H + 1) → ℕ} :
    M ∈ tuples H κ ↔ ∀ i, M i ∈ types H (κ i) := by simp [tuples, Fintype.mem_piFinset]

lemma farW_nonneg (I : AllItems) {θ : ℝ} (hθ : 0 < θ) {R : ℕ} {κ : Fin R → ℕ} {M : Fin R → Fin (H + 1) → ℕ}
    (hM : M ∈ tuples H κ) : 0 ≤ farW pen θ κ M :=
  le_min zero_le_one (Finset.prod_nonneg fun i _ =>
    mul_nonneg (Neff_pos I pen (mem_tuples.1 hM i)).le (pow_pos hθ _).le)

lemma card_tuples_le (I : AllItems) {R : ℕ} (κ : Fin R → ℕ) :
    ((tuples H κ).card : ℝ) ≤ ∏ i, ((κ i : ℝ) + 1) ^ H := by
  unfold tuples
  rw [Fintype.card_piFinset]
  push_cast
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => I.T02 H (κ i)

lemma farTot_le (I : AllItems) {θ : ℝ} {R : ℕ} (κ : Fin R → ℕ) :
    farTot (H := H) pen θ κ ≤ ∏ i, ((κ i : ℝ) + 1) ^ H := by
  refine le_trans ?_ (card_tuples_le I κ)
  unfold farTot
  calc _ ≤ ∑ M ∈ tuples H κ, (1 : ℝ) := Finset.sum_le_sum fun M _ => min_le_left _ _
    _ = _ := by simp

/-- BT Lemma 4, `W ≥ 1`, from one good type per sub-block. -/
lemma one_le_farTot (I : AllItems) {θ : ℝ} (hθ : 0 < θ) {R : ℕ} (κ : Fin R → ℕ)
    (hbig : ∀ i, ∃ m ∈ types H (κ i), 1 ≤ Neff pen (κ i) m * θ ^ κ i) : 1 ≤ farTot (H := H) pen θ κ := by
  choose M hM hM1 using hbig
  have hMt : M ∈ tuples H κ := mem_tuples.2 hM
  have : farW pen θ κ M = 1 := min_eq_left (Finset.one_le_prod₀ fun i _ => hM1 i)
  calc (1 : ℝ) = farW pen θ κ M := this.symm
    _ ≤ _ := Finset.single_le_sum (f := fun M => farW pen θ κ M) (fun M hM => farW_nonneg I hθ hM) hMt

/-- Second moment of `(ζ - ζ')·x` (replaces the variance computation of BT 7.1 (ii)). -/
lemma second_moment (I : AllItems) {n : ℕ} (m : Fin (H + 1) → ℕ) (x : Fin n → ℝ) (hn : 2 ≤ n) :
    ∑ q ∈ cls n m ×ˢ cls n m, (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j) ^ 2 ≤
      clsN n m ^ 2 * (2 * (H : ℝ) ^ 2 * ∑ j, x j ^ 2) := by
  set X : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1)) → Fin n → ℝ :=
    fun q j => ((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ) with hX
  set E : Fin n → Fin n → ℝ := fun i j => ∑ q ∈ cls n m ×ˢ cls n m, X q i * X q j with hE
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) i j, E (σ i) (σ j) = E i j := fun σ i j => I.T12 H n m σ i j
  have expand : ∀ y : Fin n → ℝ, ∑ q ∈ cls n m ×ˢ cls n m, (∑ j, X q j * y j) ^ 2 =
      ∑ i, ∑ j, E i j * (y i * y j) := by
    intro y
    simp only [hE, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hd : ∀ i, E i i = E i0 i0 := fun i => by
    have := hinv (Equiv.swap i0 i) i0 i0
    rwa [Equiv.swap_apply_left] at this
  have he : ∀ i j, i ≠ j → E i j = E i0 i1 := fun i j hij => by
    obtain ⟨σ, h0, h1⟩ := I.T13 n i0 i1 i j h01 hij
    rw [← h0, ← h1]; exact hinv σ i0 i1
  have hd0 : 0 ≤ E i0 i0 := Finset.sum_nonneg fun q _ => mul_self_nonneg _
  have hsum : ∑ i, ∑ j, E i j = 0 := by
    have h1 := expand fun _ => 1
    simp only [mul_one] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_product.1 hq
    have h14 := I.T14 H n m q.1 hq'.1 q.2 hq'.2
    have : ∑ j, X q j = 0 := by
      simp only [hX]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast h14
    rw [this]; norm_num
  have hdle : E i0 i0 ≤ clsN n m ^ 2 * (H : ℝ) ^ 2 := by
    calc E i0 i0 ≤ ∑ q ∈ cls n m ×ˢ cls n m, (H : ℝ) ^ 2 := Finset.sum_le_sum fun q _ => by
          have h1 : ((q.1 i0 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.1 (q.1 i0).2
          have h2 : ((q.2 i0 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.1 (q.2 i0).2
          have h3 : (0 : ℝ) ≤ ((q.1 i0 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h4 : (0 : ℝ) ≤ ((q.2 i0 : ℕ) : ℝ) := Nat.cast_nonneg _
          simp only [hX]
          nlinarith
      _ = _ := by simp [clsN, Finset.card_product, sq]
  have h8 := I.T08 n E _ _ x hn hd0 hd he hsum
  rw [← expand x] at h8
  have hx0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine h8.trans ?_
  have := mul_le_mul_of_nonneg_right hdle hx0
  linarith

section mixture
variable (I : AllItems) {θ : ℝ} (hθ : 0 < θ) {R : ℕ} {κ : Fin R → ℕ} (hW : 1 ≤ farTot (H := H) pen θ κ)
include I hθ hW

lemma far_pair : IsPair H (∑ i, κ i) (farMu (H := H) pen θ κ) (farT (H := H) pen θ κ) := by
  refine I.P03 H _ _ (tuples H κ) (fun M => farW pen θ κ M / farTot pen θ κ) _ _ ?_ ?_ ?_
  · exact fun M hM => div_nonneg (farW_nonneg I hθ hM) (by linarith)
  · rw [← Finset.sum_div]; exact div_self (by unfold farTot at hW; linarith)
  · intro M hM
    exact I.P02 H R κ _ _ fun i => I.P01 H _ _ (mem_tuples.1 hM i)

omit I hθ hW in
lemma prodT_nonneg (M : Fin R → Fin (H + 1) → ℕ) (x : Fin (∑ i, κ i) → ℝ) :
    0 ≤ prodT κ (fun i => typeT (κ i) (M i)) x :=
  Finset.prod_nonneg fun i _ => by unfold typeT; positivity

lemma farT_nonneg (x) : 0 ≤ farT (H := H) pen θ κ x :=
  Finset.sum_nonneg fun M hM => mul_nonneg (div_nonneg (farW_nonneg I hθ hM) (by linarith)) (prodT_nonneg M x)

lemma farT_ge {M : Fin R → Fin (H + 1) → ℕ} (hM : M ∈ tuples H κ) (x) :
    farW pen θ κ M * prodT κ (fun i => typeT (κ i) (M i)) x ≤
      farT (H := H) pen θ κ x * Real.exp (∑ i, Real.log (((κ i : ℝ) + 1) ^ H)) := by
  have hW0 : 0 < farTot (H := H) pen θ κ := by linarith
  have e : Real.exp (∑ i, Real.log (((κ i : ℝ) + 1) ^ H)) = ∏ i, ((κ i : ℝ) + 1) ^ H := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => Real.exp_log (by positivity)
  rw [e]
  have h1 : farW pen θ κ M / farTot pen θ κ * prodT κ (fun i => typeT (κ i) (M i)) x ≤ farT (H := H) pen θ κ x :=
    Finset.single_le_sum (f := fun M => farW pen θ κ M / farTot pen θ κ * prodT κ (fun i => typeT (κ i) (M i)) x)
      (fun M hM => mul_nonneg (div_nonneg (farW_nonneg I hθ hM) hW0.le) (prodT_nonneg M x)) hM
  calc _ = farW pen θ κ M / farTot pen θ κ * prodT κ (fun i => typeT (κ i) (M i)) x * farTot (H := H) pen θ κ := by
        field_simp
    _ ≤ farT (H := H) pen θ κ x * farTot (H := H) pen θ κ := mul_le_mul_of_nonneg_right h1 hW0.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (farTot_le I κ) (farT_nonneg I hθ hW x)

/-- BT 7.1 (ii) with the constant `5 H²`. -/
lemma farT_near_one (h2 : ∀ i, 2 ≤ κ i) (x : Fin (∑ i, κ i) → ℝ) :
    1 - 5 * (H : ℝ) ^ 2 * Sx x ≤ farT (H := H) pen θ κ x := by
  have one : ∀ (n : ℕ) (m : Fin (H + 1) → ℕ) (y : Fin n → ℝ), 2 ≤ n → m ∈ types H n →
      1 - 5 * (H : ℝ) ^ 2 * Sx y ≤ typeT n m y := by
    intro n m y hn hm
    obtain ⟨y', hy, hsq⟩ := I.T10 H n y
    rw [← hy m, I.T09 H n m y']
    have hN := clsN_pos I hm
    have h8 := second_moment I m y' hn
    have hsum : ∑ j, y' j ^ 2 ≤ 5 * Sx y := by
      unfold Sx; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hsq j
    set A := ∑ q ∈ cls n m ×ˢ cls n m, (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * y' j) ^ 2
    set C := ∑ q ∈ cls n m ×ˢ cls n m, Real.cos (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * y' j)
    have hC : clsN n m ^ 2 - A / 2 ≤ C := by
      have : clsN n m ^ 2 = ∑ q ∈ cls n m ×ˢ cls n m, (1 : ℝ) := by
        simp [clsN, Finset.card_product, sq]
      rw [this, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun q _ => Real.one_sub_sq_div_two_le_cos
    have hb : A ≤ clsN n m ^ 2 * (2 * (H : ℝ) ^ 2 * (5 * Sx y)) := h8.trans (by gcongr)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hprod : ∀ M ∈ tuples H κ, 1 - 5 * (H : ℝ) ^ 2 * Sx x ≤ prodT κ (fun i => typeT (κ i) (M i)) x := by
    intro M hM
    have hM' := mem_tuples.1 hM
    have hs : Sx x = ∑ i, Sx (restr κ x i) := sum_restr κ (fun θ => 1 - Real.cos θ) x
    have hle1 : ∀ i, typeT (κ i) (M i) (restr κ x i) ≤ 1 := fun i =>
      ((I.P08 H _ _ _ (I.P01 H _ _ (hM' i))).1 _)
    have h0 : ∀ i, 0 ≤ typeT (κ i) (M i) (restr κ x i) := fun i => by unfold typeT; positivity
    have : ∀ s : Finset (Fin R), 1 - ∑ i ∈ s, (1 - typeT (κ i) (M i) (restr κ x i)) ≤
        ∏ i ∈ s, typeT (κ i) (M i) (restr κ x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        have hp1 : ∏ i ∈ s, typeT (κ i) (M i) (restr κ x i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => hle1 i
        nlinarith [h0 i, hle1 i]
    refine le_trans ?_ (this Finset.univ)
    rw [hs, Finset.mul_sum]
    have : ∑ i, (1 - typeT (κ i) (M i) (restr κ x i)) ≤ ∑ i, 5 * (H : ℝ) ^ 2 * Sx (restr κ x i) :=
      Finset.sum_le_sum fun i _ => by linarith [one _ _ (restr κ x i) (h2 i) (hM' i)]
    linarith
  have hW0 : 0 < farTot (H := H) pen θ κ := by linarith
  calc 1 - 5 * (H : ℝ) ^ 2 * Sx x = ∑ M ∈ tuples H κ, farW pen θ κ M / farTot pen θ κ * (1 - 5 * (H : ℝ) ^ 2 * Sx x) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ M ∈ tuples H κ, farW pen θ κ M = farTot pen θ κ from rfl,
          div_self hW0.ne', one_mul]
    _ ≤ _ := Finset.sum_le_sum fun M hM =>
        mul_le_mul_of_nonneg_left (hprod M hM) (div_nonneg (farW_nonneg I hθ hM) hW0.le)

/-- A linear functional of `T_far` is at most `θ^K ∏ (κ_i+1)^H ∏ B_i`, if on every component it is at most
`∏ B_i / N^eff` (BT 7.5 with `B = 1`, BT (8.3)). -/
lemma far_functional (Λ : (Fin R → Fin (H + 1) → ℕ) → ℝ) (B : Fin R → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hΛ : ∀ M ∈ tuples H κ, Λ M ≤ ∏ i, (B i / Neff pen (κ i) (M i))) :
    ∑ M ∈ tuples H κ, farW pen θ κ M / farTot pen θ κ * Λ M ≤
      θ ^ (∑ i, κ i) * ∏ i, (((κ i : ℝ) + 1) ^ H * B i) := by
  have hW0 : 0 < farTot (H := H) pen θ κ := by linarith
  have hBp : 0 ≤ θ ^ (∑ i, κ i) * ∏ i, B i := mul_nonneg (pow_pos hθ _).le (Finset.prod_nonneg fun i _ => hB i)
  have each : ∀ M ∈ tuples H κ, farW pen θ κ M / farTot pen θ κ * Λ M ≤ θ ^ (∑ i, κ i) * ∏ i, B i := by
    intro M hM
    have hN : ∀ i, 0 < Neff pen (κ i) (M i) := fun i => Neff_pos I pen (mem_tuples.1 hM i)
    have hq : 0 ≤ ∏ i, (B i / Neff pen (κ i) (M i)) := Finset.prod_nonneg fun i _ => div_nonneg (hB i) (hN i).le
    have hw0 := farW_nonneg I (pen := pen) hθ hM
    calc _ ≤ farW pen θ κ M / farTot pen θ κ * ∏ i, (B i / Neff pen (κ i) (M i)) :=
          mul_le_mul_of_nonneg_left (hΛ M hM) (div_nonneg hw0 hW0.le)
      _ ≤ farW pen θ κ M * ∏ i, (B i / Neff pen (κ i) (M i)) :=
          mul_le_mul_of_nonneg_right (div_le_self hw0 hW) hq
      _ ≤ (∏ i, (Neff pen (κ i) (M i) * θ ^ κ i)) * ∏ i, (B i / Neff pen (κ i) (M i)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hq
      _ = _ := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have := (hN i).ne'
          field_simp
  calc _ ≤ ∑ M ∈ tuples H κ, θ ^ (∑ i, κ i) * ∏ i, B i := Finset.sum_le_sum each
    _ = ((tuples H κ).card : ℝ) * (θ ^ (∑ i, κ i) * ∏ i, B i) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ i, ((κ i : ℝ) + 1) ^ H) * (θ ^ (∑ i, κ i) * ∏ i, B i) :=
        mul_le_mul_of_nonneg_right (card_tuples_le I κ) hBp
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

end mixture

/-- BT Proposition 5. -/
lemma far_lower (I : AllItems) (P : FarData H f φ pen θ₁ η h Ph k0) {R : ℕ} (κ : Fin R → ℕ) (k : ℝ) (hk : 0 ≤ k)
    (hκ : ∀ i, (κ i : ℝ) ≤ k) (hW : 1 ≤ farTot (H := H) pen (θ₁ * Real.exp η) κ) (d : ℝ) (_hd0 : 0 ≤ d)
    (x : Fin (∑ i, κ i) → ℝ) (hF : 0 < Fprod f x) (hd : d * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod f x)) :
    Fprod f x * Real.exp (d * η / (h + η) * ((∑ i, κ i : ℕ) : ℝ)
        - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) - (Real.log ((H : ℝ) + 1) + Ph) * k) ≤
      farT (H := H) pen (θ₁ * Real.exp η) κ x := by
  obtain ⟨M, hM, hle⟩ := far_select I P κ k hk hκ d _hd0 x hF hd
  have h2 := hle.trans (farT_ge I (mul_pos P.th (Real.exp_pos η)) hW hM x)
  rw [← div_le_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 2; ring

end B3Block

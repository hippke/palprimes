import B3Block.Statements

namespace B3Block.N03
open B3Block Finset

private lemma abs_prod_le_one {Ω : Type} {n : ℕ} (g : Ω → Fin n → ℝ)
    (hg : ∀ ω j, |g ω j| ≤ 1) (K : Finset (Fin n)) (ω : Ω) :
    |∏ j ∈ K, g ω j| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hg ω j)

private lemma abs_one_sub_prod_le {Ω : Type} {n : ℕ} (g : Ω → Fin n → ℝ)
    (hg : ∀ ω j, |g ω j| ≤ 1) (K : Finset (Fin n)) (ω : Ω) :
    |1 - ∏ j ∈ K, g ω j| ≤ ∑ j ∈ K, |1 - g ω j| := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert x K hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : 1 - g ω x * ∏ j ∈ K, g ω j = (1 - g ω x) + g ω x * (1 - ∏ j ∈ K, g ω j) := by
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hmul : |g ω x| * |1 - ∏ j ∈ K, g ω j| ≤ 1 * |1 - ∏ j ∈ K, g ω j| :=
      mul_le_mul_of_nonneg_right (hg ω x) (abs_nonneg _)
    linarith [ih]

private lemma abs_log_sub_log_le {X Y c : ℝ} (hc : 0 < c) (hX : c ≤ X) (hY : c ≤ Y) :
    |Real.log X - Real.log Y| ≤ |X - Y| / c := by
  have hX_pos : 0 < X := hc.trans_le hX
  have hY_pos : 0 < Y := hc.trans_le hY
  have h_upper : ∀ {u v : ℝ}, c ≤ u → c ≤ v → 0 < u → 0 < v →
      Real.log u - Real.log v ≤ |u - v| / c := by
    intro u v _ hvc hu hv
    rw [← Real.log_div hu.ne' hv.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
    have h1 : u / v - 1 = (u - v) / v := by
      field_simp [hv.ne']
    have h2 : (u - v) / v ≤ |u - v| / v :=
      div_le_div_of_nonneg_right (le_abs_self _) hv.le
    have h3 : |u - v| / v ≤ |u - v| / c :=
      div_le_div_of_nonneg_left (abs_nonneg _) hc hvc
    linarith
  refine abs_le.mpr ⟨?_, h_upper hX hY hX_pos hY_pos⟩
  have hsym := h_upper hY hX hY_pos hX_pos
  rw [abs_sub_comm] at hsym
  linarith

end B3Block.N03

theorem B3Block.itemN03 : B3Block.ItemN03 := by
  intro Ω _ n p g s η J a ha hη hp0 hp1 hg hs0 hs_bd hη_prod
  let U : Ω → ℝ := fun ω => ∏ j ∈ J, g ω j
  let G : Ω → ℝ := fun ω => g ω a
  let A : ℝ := ∑ ω, p ω * (U ω * G ω)
  let B : ℝ := ∑ ω, p ω * U ω
  let C : ℝ := ∑ ω, p ω * G ω
  have hA_eq : ∑ ω, p ω * ∏ j ∈ insert a J, g ω j = A := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_insert ha]
    dsimp [U, G]
    ring
  rw [hA_eq]
  have hA_ge : η ≤ A := by
    rw [← hA_eq]
    exact hη_prod (insert a J)
  have hB_ge : η ≤ B := hη_prod J
  have hC_ge : η ≤ C := by
    simpa [C, G] using hη_prod {a}
  have hB_le : B ≤ 1 := by
    calc B = ∑ ω, p ω * U ω := rfl
      _ ≤ ∑ ω, p ω * 1 := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B3Block.N03.abs_prod_le_one g hg J ω)) (hp0 ω)
      _ = 1 := by simp [hp1]
  have hη_le_one : η ≤ 1 := hB_ge.trans hB_le
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hη2_le_η : η ^ 2 ≤ η := by nlinarith
  have hA_ge2 : η ^ 2 ≤ A := hη2_le_η.trans hA_ge
  have hBC_ge2 : η ^ 2 ≤ B * C := by
    rw [sq]
    exact mul_le_mul hB_ge hC_ge hη.le (hη.le.trans hB_ge)
  have hB_pos : 0 < B := hη.trans_le hB_ge
  have hC_pos : 0 < C := hη.trans_le hC_ge
  have hlog : Real.log A - Real.log B - Real.log C = Real.log A - Real.log (B * C) := by
    rw [Real.log_mul hB_pos.ne' hC_pos.ne']
    ring
  change |Real.log A - Real.log B - Real.log C| ≤ 32 / η ^ 2 * (s a * ∑ j ∈ J, s j)
  rw [hlog]
  refine (B3Block.N03.abs_log_sub_log_le hη2_pos hA_ge2 hBC_ge2).trans ?_
  have hU_err : ∀ ω, |U ω - 1| ≤ 4 * ∑ j ∈ J, s j := by
    intro ω
    rw [abs_sub_comm]
    refine (B3Block.N03.abs_one_sub_prod_le g hg J ω).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hs_bd ω j
  have hG_err : ∀ ω, |G ω - 1| ≤ 4 * s a := fun ω => by
    rw [abs_sub_comm]
    exact hs_bd ω a
  have hS_nonneg : 0 ≤ ∑ j ∈ J, s j := Finset.sum_nonneg fun j _ => hs0 j
  have hABC : A - B * C = (∑ ω, p ω * ((U ω - 1) * (G ω - 1))) - (B - 1) * (C - 1) := by
    have hsum : ∑ ω, p ω * ((U ω - 1) * (G ω - 1)) = A - B - C + 1 := by
      have hexp : ∀ ω, p ω * ((U ω - 1) * (G ω - 1)) =
          p ω * (U ω * G ω) - p ω * U ω - p ω * G ω + p ω := fun ω => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1]
      rfl
    rw [hsum]
    ring
  have hterm1 : |∑ ω, p ω * ((U ω - 1) * (G ω - 1))| ≤ 16 * (s a * ∑ j ∈ J, s j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ ω, |p ω * ((U ω - 1) * (G ω - 1))| ≤ p ω * (16 * (s a * ∑ j ∈ J, s j)) := by
      intro ω
      rw [abs_mul, abs_of_nonneg (hp0 ω), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 ω)
      have hmul := mul_le_mul (hU_err ω) (hG_err ω) (abs_nonneg _) (by positivity)
      linarith
    calc ∑ ω, |p ω * ((U ω - 1) * (G ω - 1))|
        ≤ ∑ ω, p ω * (16 * (s a * ∑ j ∈ J, s j)) := Finset.sum_le_sum fun ω _ => hpt ω
      _ = (∑ ω, p ω) * (16 * (s a * ∑ j ∈ J, s j)) := by rw [← Finset.sum_mul]
      _ = 16 * (s a * ∑ j ∈ J, s j) := by rw [hp1, one_mul]
  have hB1 : |B - 1| ≤ 4 * ∑ j ∈ J, s j := by
    have hBeq : B - 1 = ∑ ω, p ω * (U ω - 1) := by
      have hexp : ∀ ω, p ω * (U ω - 1) = p ω * U ω - p ω := fun ω => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, hp1]
      rfl
    rw [hBeq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω, |p ω * (U ω - 1)|
        = ∑ ω, p ω * |U ω - 1| := Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (hp0 ω)]
      _ ≤ ∑ ω, p ω * (4 * ∑ j ∈ J, s j) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hU_err ω) (hp0 ω)
      _ = (∑ ω, p ω) * (4 * ∑ j ∈ J, s j) := by rw [← Finset.sum_mul]
      _ = 4 * ∑ j ∈ J, s j := by rw [hp1, one_mul]
  have hC1 : |C - 1| ≤ 4 * s a := by
    have hCeq : C - 1 = ∑ ω, p ω * (G ω - 1) := by
      have hexp : ∀ ω, p ω * (G ω - 1) = p ω * G ω - p ω := fun ω => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, hp1]
      rfl
    rw [hCeq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω, |p ω * (G ω - 1)|
        = ∑ ω, p ω * |G ω - 1| := Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (hp0 ω)]
      _ ≤ ∑ ω, p ω * (4 * s a) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hG_err ω) (hp0 ω)
      _ = (∑ ω, p ω) * (4 * s a) := by rw [← Finset.sum_mul]
      _ = 4 * s a := by rw [hp1, one_mul]
  have hterm2 : |(B - 1) * (C - 1)| ≤ 16 * (s a * ∑ j ∈ J, s j) := by
    rw [abs_mul]
    have hmul := mul_le_mul hB1 hC1 (abs_nonneg _) (by positivity)
    linarith
  have hdiff : |A - B * C| ≤ 32 * (s a * ∑ j ∈ J, s j) := by
    rw [hABC]
    refine (abs_sub _ _).trans ?_
    linarith
  have hdiv : |A - B * C| / η ^ 2 ≤ (32 * (s a * ∑ j ∈ J, s j)) / η ^ 2 :=
    div_le_div_of_nonneg_right hdiff hη2_pos.le
  linarith [show (32 * (s a * ∑ j ∈ J, s j)) / η ^ 2 = 32 / η ^ 2 * (s a * ∑ j ∈ J, s j) by ring]

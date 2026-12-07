import B2Cons.Statements

namespace B2Cons.W05

lemma hasDerivAt_Phi (A B t : ℝ) (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    HasDerivAt (fun t : ℝ => A * (Real.log t - Real.log (1 - t)) + B * Real.log (1 - t))
      ((A - B * t) / (1 - t) / t) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log t) t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t := by
    have := ((hasDerivAt_id' t).const_sub 1).log ht1
    convert this using 1
  have h := ((h1.sub h2).const_mul A).add (h2.const_mul B)
  convert h using 1
  field_simp
  ring

end B2Cons.W05

theorem B2Cons.itemW05 : B2Cons.ItemW05 := by
  unfold B2Cons.ItemW05
  intro s₀ v A B hs hv1 hv2
  have hs0 : 0 < s₀ := by linarith
  set a : ℝ := 1 / s₀ with ha_def
  have ha0 : 0 < a := by rw [ha_def]; positivity
  have ha_lt_half : a < 1 / 2 := by
    rw [ha_def]
    rw [div_lt_div_iff₀ hs0 (by norm_num)]
    linarith
  have hav : a ≤ v := hv1.le
  have hsub : ∀ t ∈ Set.uIcc a v, 0 < t ∧ t < 1 := by
    intro t ht
    rw [Set.uIcc_of_le hav] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ x ∈ Set.uIcc a v,
      HasDerivAt (fun t : ℝ => A * (Real.log t - Real.log (1 - t)) + B * Real.log (1 - t))
        ((fun t : ℝ => (A - B * t) / (1 - t) / t) x) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hsub x hx
    exact B2Cons.W05.hasDerivAt_Phi A B x h0.ne' (by linarith : (0:ℝ) < 1 - x).ne'
  have hcont : ContinuousOn (fun t : ℝ => (A - B * t) / (1 - t) / t) (Set.uIcc a v) := by
    have hnum : ContinuousOn (fun t : ℝ => A - B * t) (Set.uIcc a v) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    have hden : ContinuousOn (fun t : ℝ => 1 - t) (Set.uIcc a v) :=
      continuousOn_const.sub continuousOn_id
    have hden' : ∀ x ∈ Set.uIcc a v, (1 - x) ≠ 0 := by
      intro x hx
      exact (by linarith [(hsub x hx).2] : (0:ℝ) < 1 - x).ne'
    exact ((hnum.div hden hden').div continuousOn_id (fun x hx => (hsub x hx).1.ne'))
  have hint : IntervalIntegrable (fun t : ℝ => (A - B * t) / (1 - t) / t) MeasureTheory.volume a v :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  -- endpoint values
  have hv0 : 0 < v := by linarith
  have h1v : 0 < 1 - v := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hs1 : 0 < s₀ - 1 := by linarith
  have e1 : Real.log a = -Real.log s₀ := by
    rw [ha_def, one_div, Real.log_inv]
  have e2 : Real.log (1 - a) = Real.log (s₀ - 1) - Real.log s₀ := by
    rw [show 1 - a = (s₀ - 1) / s₀ by rw [ha_def]; field_simp,
      Real.log_div hs1.ne' hs0.ne']
  have e3 : Real.log ((1 - a) / (1 - v)) = Real.log (1 - a) - Real.log (1 - v) :=
    Real.log_div h1a.ne' h1v.ne'
  have e4 : Real.log (v / (1 - v)) = Real.log v - Real.log (1 - v) :=
    Real.log_div hv0.ne' h1v.ne'
  have e5 : (1 - 1 / s₀) = 1 - a := rfl
  rw [e5, e3, e4]
  rw [e1, e2]
  ring

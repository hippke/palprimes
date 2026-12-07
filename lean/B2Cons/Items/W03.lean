import B2Cons.Statements
import Palprimes.MainTerm.Approx3
import Palprimes.E1.Main

set_option linter.style.longLine false

open Filter Palprimes.MT Palprimes.Greaves

namespace B2Cons.W03

/-- `V(w) ≥ (log y / log w - δ) V(y)`. -/
theorem VB_ge_of_ratio (b : ℕ) (y w δ : ℝ) (h : |VB b w / VB b y - Real.log y / Real.log w| ≤ δ) :
    (Real.log y / Real.log w - δ) * VB b y ≤ VB b w := by
  have hV := VB_pos b y
  have := (abs_le.1 h).1
  have e : VB b w = VB b w / VB b y * VB b y := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le

theorem lower (s₀ ε : ℝ) (h2 : 2 < s₀) (h4 : s₀ ≤ 4) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      (2 * Real.exp Real.eulerMascheroniConstant * Real.log (s₀ - 1) - ε) * VB 2 y ≤ ros false y (y ^ (1 / s₀)) := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hEpos : 0 < E := by positivity
  have hL : 0 < Real.log (s₀ - 1) := Real.log_pos (by linarith)
  have hs0 : 0 < s₀ := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = E * Real.log (s₀ - 1) / s₀ := ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hf]; positivity
  have hfs : E * Real.log (s₀ - 1) = f * s₀ := by rw [hf]; field_simp
  have hfj : fjr s₀ = f := by rw [fjr_eq h2.le h4, hf]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * f)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδf : δ * f ≤ ε / 2 := by
    have h : δ ≤ ε / (2 * f) := by rw [hδ]; exact min_le_right _ _
    calc δ * f ≤ ε / (2 * f) * f := by gcongr
      _ = ε / 2 := by field_simp
  obtain ⟨z₀, hz₀⟩ := Palprimes.E1.rosserAsymp_of_two_le 2 le_rfl (ε / 10) (by positivity)
  have hi1 : 1 / s₀ ≤ 1 := by rw [div_le_one hs0]; linarith
  filter_upwards [ev_VB_ratio 2 le_rfl (1 / s₀) (by positivity) hi1 δ hδ0, eventually_ge_atTop z₀,
    eventually_ge_atTop 2] with y hr hy0 hy2
  have hy : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hS := (hz₀ y hy0).2 s₀ h2.le (by linarith)
  have hr' := hr (y ^ (1 / s₀)) le_rfl (Real.rpow_le_self_of_one_le (by linarith) hi1)
  have hlog : Real.log y / Real.log (y ^ (1 / s₀)) = s₀ := by
    rw [Real.log_rpow hy]; field_simp
  have hVl := VB_ge_of_ratio 2 y _ δ hr'
  have hVu := VB_le_of_ratio 2 y _ δ hr'
  rw [hlog] at hVl hVu
  rw [hfj] at hS
  have hS' := (abs_le.1 hS).1
  have hros : ros false y (y ^ (1 / s₀)) = Sminus 2 y s₀ := rfl
  rw [hros, hfs]
  have hVy := VB_pos 2 y
  have h1 := mul_le_mul_of_nonneg_right hVl hf0.le
  have h3 : δ * f * VB 2 y ≤ ε / 2 * VB 2 y := by gcongr
  have h5 : VB 2 (y ^ (1 / s₀)) ≤ 5 * VB 2 y := hVu.trans (by gcongr; linarith)
  have h6 : ε / 10 * VB 2 (y ^ (1 / s₀)) ≤ ε / 10 * (5 * VB 2 y) := by gcongr
  linarith

theorem upper (s₀ v ε : ℝ) (h2 : 2 < s₀) (h4 : s₀ ≤ 4) (hv1 : v < 1) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ p : ℕ, y ^ (1 / s₀) ≤ (p : ℝ) → (p : ℝ) < y ^ v →
      ros true (y / p) (min (y ^ (1 / s₀)) (y / p)) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / (1 - Real.log p / Real.log y) + ε) * VB 2 y := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hEpos : 0 < E := by positivity
  have hs0 : 0 < s₀ := by linarith
  have hi1 : 1 / s₀ ≤ 1 := by rw [div_le_one hs0]; linarith
  have hi0 : 0 < 1 / s₀ := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = min (1 / s₀) (1 - v) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min hi0 (by linarith)
  have has : a ≤ 1 / s₀ := by rw [ha]; exact min_le_left _ _
  have hav : a ≤ 1 - v := by rw [ha]; exact min_le_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (2 * E)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδE : δ * E ≤ ε / 2 := by
    have h : δ ≤ ε / (2 * E) := by rw [hδ]; exact min_le_right _ _
    calc δ * E ≤ ε / (2 * E) * E := by gcongr
      _ = ε / 2 := by field_simp
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (1 / a + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηa : (1 / a + 1) * η = ε / 2 := by rw [hη]; field_simp
  obtain ⟨z₀, hz₀⟩ := Palprimes.E1.rosserAsymp_of_two_le 2 le_rfl η hη0
  filter_upwards [ev_VB_ratio 2 le_rfl a ha0 (by linarith) δ hδ0, ev_rpow_ge (1 - v) (by linarith) z₀,
    eventually_ge_atTop 2] with y hr hyv hy2 p hp1 hp2
  have hy : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hy _) hp1
  have hpge1 : (1 : ℝ) ≤ p := le_trans (Real.one_le_rpow hy1.le hi0.le) hp1
  obtain ⟨D, hD⟩ : ∃ D, D = y / (p : ℝ) := ⟨_, rfl⟩
  rw [← hD]
  have hDv : y ^ (1 - v) ≤ D := by
    rw [hD, Real.rpow_sub hy, Real.rpow_one]; gcongr
  have hDy : D ≤ y := by rw [hD]; exact div_le_self hy.le hpge1
  have hDz : z₀ ≤ D := hyv.trans hDv
  have hD1 : 1 < D := lt_of_lt_of_le (Real.one_lt_rpow hy1 (by linarith)) hDv
  have hD0 : 0 < D := by linarith
  have hlD : 0 < Real.log D := Real.log_pos hD1
  have hlDe : Real.log D = Real.log y - Real.log p := by rw [hD, Real.log_div hy.ne' hp0.ne']
  have hlp : 1 / s₀ * Real.log y ≤ Real.log p := by
    rw [← Real.log_rpow hy]; exact Real.log_le_log (Real.rpow_pos_of_pos hy _) hp1
  obtain ⟨w, hw⟩ : ∃ w, w = min (y ^ (1 / s₀)) D := ⟨_, rfl⟩
  rw [← hw]
  have hwD : w ≤ D := by rw [hw]; exact min_le_right _ _
  have hw1 : 1 < w := by rw [hw]; exact lt_min (Real.one_lt_rpow hy1 hi0) hD1
  have hwa : y ^ a ≤ w := by
    rw [hw]
    exact le_min (Real.rpow_le_rpow_of_exponent_le hy1.le has)
      ((Real.rpow_le_rpow_of_exponent_le hy1.le hav).trans hDv)
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlwa : a * Real.log y ≤ Real.log w := by
    rw [← Real.log_rpow hy]; exact Real.log_le_log (Real.rpow_pos_of_pos hy _) hwa
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log D / Real.log w := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs, one_le_div hlw]; exact Real.log_le_log (by linarith) hwD
  have hs3 : s ≤ 3 := by
    rw [hs, div_le_iff₀ hlw]
    rcases min_choice (y ^ (1 / s₀)) D with h | h
    · have e : Real.log w = 1 / s₀ * Real.log y := by rw [hw, h, Real.log_rpow hy]
      have e2 : s₀ * Real.log w = Real.log y := by rw [e]; field_simp
      nlinarith
    · rw [hw, h]; linarith
  have hwpow : D ^ (1 / s) = w := by
    rw [hs]; exact rpow_one_div_logdiv D w hD0 hlD.ne' (by linarith)
  have hF : FjrC s = E / s := by
    unfold FjrC
    split_ifs with h
    · rw [h, div_one]
    · exact Fjr_eq (lt_of_le_of_ne hs1 (Ne.symm h)) hs3
  have hS := (hz₀ D hDz).1 s hs1 (by linarith)
  have hros : Splus 2 D s = ros true D w := by unfold Splus ros; rw [hwpow]
  rw [hwpow, hF, hros] at hS
  have hS' := (abs_le.1 hS).2
  have hVw := VB_le_of_ratio 2 y w δ (hr w hwa (hwD.trans hDy))
  have hVy := VB_pos 2 y
  have hratio : Real.log y / Real.log w ≤ 1 / a := by
    rw [div_le_div_iff₀ hlw ha0]; linarith
  have hEs : E / s ≤ E := div_le_self hEpos.le hs1
  have hEs0 : 0 < E / s := by positivity
  have hmain : Real.log y / Real.log w * (E / s) = E / (1 - Real.log p / Real.log y) := by
    have e : 1 - Real.log p / Real.log y = Real.log D / Real.log y := by rw [hlDe]; field_simp
    rw [e, hs]; field_simp
  rw [← hmain]
  have k1 : VB 2 w * (E / s) ≤ (Real.log y / Real.log w + δ) * VB 2 y * (E / s) := by gcongr
  have k2 : δ * (E / s) * VB 2 y ≤ ε / 2 * VB 2 y := by
    have : δ * (E / s) ≤ ε / 2 := le_trans (by gcongr) hδE
    gcongr
  have k3 : η * VB 2 w ≤ ε / 2 * VB 2 y := by
    calc η * VB 2 w ≤ η * ((Real.log y / Real.log w + δ) * VB 2 y) := by gcongr
      _ ≤ η * ((1 / a + 1) * VB 2 y) := by gcongr
      _ = (1 / a + 1) * η * VB 2 y := by ring
      _ = ε / 2 * VB 2 y := by rw [hηa]
  linarith

end B2Cons.W03

theorem B2Cons.itemW03 : B2Cons.ItemW03 := by
  intro s₀ v ε h2 h4 _ hv1 hε
  obtain ⟨y₀, h⟩ := eventually_atTop.1
    ((B2Cons.W03.lower s₀ ε h2 h4 hε).and (B2Cons.W03.upper s₀ v ε h2 h4 hv1 hε))
  exact ⟨max y₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _),
    fun y hy => h y (le_trans (le_max_left _ _) hy)⟩

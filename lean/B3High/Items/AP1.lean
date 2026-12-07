import B3High.Statements
set_option linter.style.longLine false
set_option maxHeartbeats 4000000
namespace B3High.AP1

theorem bern {c u v : ℝ} (hu : u ≤ c) (hv : c ≤ v) (b0 b1 b2 : ℝ)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) :
    0 ≤ b0 * (c - u) ^ 0 * (v - c) ^ 2 + b1 * (c - u) ^ 1 * (v - c) ^ 1 + b2 * (c - u) ^ 2 * (v - c) ^ 0 := by
  have h1 : 0 ≤ c - u := sub_nonneg.mpr hu
  have h2 : 0 ≤ v - c := sub_nonneg.mpr hv
  positivity

theorem neg0 (c : ℝ) (hu : (-1 : ℝ) ≤ c) (hv : c ≤ (-2 / 3 : ℝ)) : 0 ≤ QP1 c + (2 / 5 + 3 / 5 * c) := by
  have h : QP1 c + (2 / 5 + 3 / 5 * c) =
      (9 / 400 : ℝ) * (c - (-1 : ℝ)) ^ 0 * ((-2 / 3 : ℝ) - c) ^ 2 +
      (207 / 80 : ℝ) * (c - (-1 : ℝ)) ^ 1 * ((-2 / 3 : ℝ) - c) ^ 1 +
      (169 / 64 : ℝ) * (c - (-1 : ℝ)) ^ 2 * ((-2 / 3 : ℝ) - c) ^ 0 := by
    unfold QP1; ring
  rw [h]
  exact bern hu hv _ _ _  (by norm_num) (by norm_num) (by norm_num)

theorem neg (c : ℝ) (hu : (-1 : ℝ) ≤ c) (hv : c ≤ (-2 / 3 : ℝ)) : 0 ≤ QP1 c + (2 / 5 + 3 / 5 * c) := by
  exact neg0 c hu hv

theorem pos0 (c : ℝ) (hu : (-2 / 3 : ℝ) ≤ c) (hv : c ≤ (1 : ℝ)) : 0 ≤ QP1 c - (2 / 5 + 3 / 5 * c) := by
  have h : QP1 c - (2 / 5 + 3 / 5 * c) =
      (169 / 1600 : ℝ) * (c - (-2 / 3 : ℝ)) ^ 0 * ((1 : ℝ) - c) ^ 2 +
      (3 / 100 : ℝ) * (c - (-2 / 3 : ℝ)) ^ 1 * ((1 : ℝ) - c) ^ 1 +
      (0 : ℝ) * (c - (-2 / 3 : ℝ)) ^ 2 * ((1 : ℝ) - c) ^ 0 := by
    unfold QP1; ring
  rw [h]
  exact bern hu hv _ _ _  (by norm_num) (by norm_num) (by norm_num)

theorem pos (c : ℝ) (hu : (-2 / 3 : ℝ) ≤ c) (hv : c ≤ (1 : ℝ)) : 0 ≤ QP1 c - (2 / 5 + 3 / 5 * c) := by
  exact pos0 c hu hv

end B3High.AP1

theorem B3High.itemAP1 : B3High.ItemAP1 := by
  intro c h1 h2
  rcases le_total c (-2 / 3 : ℝ) with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith [B3High.AP1.neg c h1 h]
  · rw [abs_of_nonneg (by linarith)]
    linarith [B3High.AP1.pos c h h2]

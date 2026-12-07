import KappaP.Statements
import KappaOmega2.Items.LK09

-- A01: large sieve with the fourth power. Squaring `Gg` (`KappaOmega2.LK09.Gsq`) and applying the
-- weighted large sieve `KappaOmega2.LK09.ls_w` with frequencies `Fin (2X-1)`, `Y' = Fin.val`.

namespace KappaP.A01

open Finset

set_option linter.style.longLine false

lemma fourth_eq (X : ℕ) (hX : 1 ≤ X) (a : ℕ → ℝ) (t : ℝ) :
    ‖KappaOmega2.Gg X a t‖ ^ 4 =
      ‖∑ s : Fin (2 * X - 1), (KappaOmega2.LK09.cc X a s : ℂ) * Palprimes.ee ((s : ℕ) * t)‖ ^ 2 := by
  have e4 : ∀ z : ℂ, ‖z‖ ^ 4 = ‖z ^ 2‖ ^ 2 := fun z => by rw [norm_pow]; ring
  rw [e4, KappaOmega2.LK09.Gsq X hX a t]

lemma fibre_eq (N : ℕ) (w : Fin N → ℝ) :
    ∑ n ∈ range N, (∑ x ∈ (univ : Finset (Fin N)).filter (fun x : Fin N => (x : ℕ) = n), w x) ^ 2 =
      ∑ x : Fin N, w x ^ 2 := by
  have e1 : ∀ n ∈ range N, (∑ x ∈ (univ : Finset (Fin N)).filter (fun x : Fin N => (x : ℕ) = n), w x) ^ 2 =
      ∑ x ∈ (univ : Finset (Fin N)).filter (fun x : Fin N => (x : ℕ) = n), w x ^ 2 := by
    intro n _
    apply KappaOmega2.LK09.sq_sum_le_one
    apply Finset.card_le_one.2
    intro x hx x' hx'
    exact Fin.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)
  rw [Finset.sum_congr rfl e1,
    Finset.sum_fiberwise_of_maps_to (g := Fin.val) (t := range N) (fun x _ => mem_range.2 x.2)]

lemma mw4_fin (X : ℕ) (a : ℕ → ℝ) :
    ∑ x : Fin (2 * X - 1), KappaOmega2.LK09.cc X a x ^ 2 = KappaOmega2.mw4 X a := by
  rw [KappaOmega2.LK09.mw4_eq]
  exact Fin.sum_univ_eq_sum_range (fun s => KappaOmega2.LK09.cc X a s ^ 2) (2 * X - 1)

end KappaP.A01

open Finset in
theorem KappaP.itemA01 : KappaP.ItemA01 := by
  intro b e X D β a hb hD _ha
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [KappaOmega2.Gg, KappaOmega2.mw4]
  set Qs := (Ico D (2 * D)).filter (fun d => Nat.Coprime d b) with hQs
  have hQ : ∀ q ∈ Qs, D ≤ q ∧ q ≤ 2 * D ∧ Nat.Coprime q b := by
    intro q hq
    simp only [hQs, mem_filter, mem_Ico] at hq
    exact ⟨hq.1.1, hq.1.2.le, hq.2⟩
  have hls := KappaOmega2.LK09.ls_w b e (Fin (2 * X - 1)) (fun s => KappaOmega2.LK09.cc X a s) Fin.val
    (2 * X - 1) (fun x => x.2) D hD Qs hQ β

  rw [KappaP.A01.fibre_eq, KappaP.A01.mw4_fin] at hls
  have hterm : ∀ d h : ℕ, ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / d + β))‖ ^ 4 =
      ‖∑ x : Fin (2 * X - 1), (KappaOmega2.LK09.cc X a x : ℂ) *
        Palprimes.ee (((b ^ e * (x : ℕ) : ℕ) : ℝ) * ((h : ℝ) / d + β))‖ ^ 2 := by
    intro d h
    rw [KappaP.A01.fourth_eq X hX a]
    have key : ∑ s : Fin (2 * X - 1), (KappaOmega2.LK09.cc X a s : ℂ) *
          Palprimes.ee ((s : ℕ) * ((b : ℝ) ^ e * ((h : ℝ) / d + β))) =
        ∑ x : Fin (2 * X - 1), (KappaOmega2.LK09.cc X a x : ℂ) *
          Palprimes.ee (((b ^ e * (x : ℕ) : ℕ) : ℝ) * ((h : ℝ) / d + β)) := by
      apply Finset.sum_congr rfl
      intro s _
      have hs : ((s : ℕ) : ℝ) * ((b : ℝ) ^ e * ((h : ℝ) / d + β)) =
          ((b ^ e * (s : ℕ) : ℕ) : ℝ) * ((h : ℝ) / d + β) := by
        push_cast; ring
      rw [hs]
    rw [key]
  simp only [hterm]
  refine le_trans hls ?_
  have hN : ((2 * X - 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    have : 2 * X - 1 ≤ 2 * X := Nat.sub_le _ _
    exact_mod_cast this
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hconst : 4 * ((2 * X - 1 : ℕ) : ℝ) + 12 * (D : ℝ) ^ 2 + 2 ≤ 16 * ((D : ℝ) ^ 2 + X) := by
    linarith
  have hm : 0 ≤ KappaOmega2.mw4 X a := by unfold KappaOmega2.mw4; positivity
  exact mul_le_mul_of_nonneg_right hconst hm

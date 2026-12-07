import KappaP.Statements
import B3Level.Items.B04

namespace KappaP.M02
open Finset

/-- Product over a block of `M` consecutive blocks of length `K`. -/
lemma prod_range_mul_K (f : ℕ → ℝ) (K M : ℕ) :
    ∏ j ∈ range (M * K), f j = ∏ m ∈ range M, ∏ i ∈ range K, f (m * K + i) := by
  induction M with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

/-- The phase of one block against the flattened digits. -/
lemma arg_eq (K M : ℕ) (C : ℕ → ℕ) (α : ℝ) (u : Fin M → Fin K → ℤ) :
    (∑ m : Fin M, ∑ j : Fin K, (u m j : ℝ) * (2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))) =
      2 * Real.pi * (uform C u : ℝ) * α := by
  unfold uform
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end KappaP.M02

open KappaP in
open KappaP.M02 in
open Finset in
/-- M02. The product of `M` blocks as one cosine sum (`B3Level` items G03 and B04 in base `b`). -/
theorem KappaP.itemM02 : KappaP.ItemM02 := by
  intro b H K M g p μ C α _ hμ hB
  have hnnB : ∀ m : Fin M, 0 ≤ ∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖ :=
    fun m => Finset.prod_nonneg fun i _ => norm_nonneg _
  -- the left side as a product over the blocks, each raised to `p`
  have hL : (∏ j ∈ range (M * K), ‖KappaOmega2.Gg b g ((C j : ℝ) * α)‖) ^ p =
      ∏ m : Fin M, (∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖) ^ p := by
    rw [prod_range_mul_K (fun j => ‖KappaOmega2.Gg b g ((C j : ℝ) * α)‖) K M]
    simp only [Finset.prod_range]
    rw [← Real.finsetProd_rpow]
    intro m _
    exact Finset.prod_nonneg fun i _ => norm_nonneg _
  -- one block: the majorant of `BMajor` at the phases `C(mK+i) α`
  have hm : ∀ m : Fin M,
      (∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖) ^ p ≤
        ∑ v ∈ B3Block.box H K, μ v *
          Real.cos (∑ j : Fin K, (v j : ℝ) * (2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))) := by
    intro m
    rw [← Real.finsetProd_rpow]
    · refine (hB (fun i => (C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro v _
      congr 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro i _
      exact norm_nonneg _
  rw [hL]
  refine (Finset.prod_le_prod₀ (fun m _ => Real.rpow_nonneg (hnnB m) p) (fun m _ => hm m)).trans
    (le_of_eq ((B3Level.itemB04 H K M μ hμ (fun m j => 2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))).trans ?_))
  unfold ubox
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 2
  exact arg_eq K M C α u

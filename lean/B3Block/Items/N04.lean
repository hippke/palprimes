import B3Block.Statements

namespace B3Block.N04
open B3Block Finset

private lemma sum_offDiag_eq {n : ℕ} (J : Finset (Fin n)) (s : Fin n → ℝ) :
    ∑ q ∈ J.offDiag, s q.1 * s q.2 = (∑ j ∈ J, s j) ^ 2 - ∑ j ∈ J, s j ^ 2 := by
  have h1 : ∑ q ∈ J.diag, s q.1 * s q.2 = ∑ j ∈ J, s j ^ 2 := by
    refine Finset.sum_bij (fun q _ => q.1) (fun q hq => (Finset.mem_diag.mp hq).1)
      (fun q₁ hq₁ q₂ hq₂ h => Prod.ext h (by
        rw [← (Finset.mem_diag.mp hq₁).2, ← (Finset.mem_diag.mp hq₂).2, h]))
      (fun j hj => ⟨(j, j), Finset.mem_diag.mpr ⟨hj, rfl⟩, rfl⟩)
      (fun q hq => by rw [(Finset.mem_diag.mp hq).2, sq])
  have h2 : ∑ q ∈ J.diag ∪ J.offDiag, s q.1 * s q.2 = ∑ q ∈ J ×ˢ J, s q.1 * s q.2 := by
    rw [Finset.diag_union_offDiag]
  rw [Finset.sum_union (Finset.disjoint_diag_offDiag J), h1, Finset.sum_product,
    ← Finset.sum_mul_sum, ← sq] at h2
  linarith

end B3Block.N04

theorem B3Block.itemN04 : B3Block.ItemN04 := by
  intro hN03 Ω _ n p g s η hη hp0 hp1 hg hs0 hs_bd hη_prod
  suffices hgen : ∀ J : Finset (Fin n),
      |Real.log (∑ ω, p ω * ∏ j ∈ J, g ω j) - ∑ j ∈ J, Real.log (∑ ω, p ω * g ω j)| ≤
        16 / η ^ 2 * ((∑ j ∈ J, s j) ^ 2 - ∑ j ∈ J, s j ^ 2) by
    have h := hgen Finset.univ
    rwa [← B3Block.N04.sum_offDiag_eq Finset.univ s] at h
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp [hp1]
  | @insert a J ha ih =>
    have hstep := hN03 Ω n p g s η J a ha hη hp0 hp1 hg hs0 hs_bd hη_prod
    have hsplit :
        Real.log (∑ ω, p ω * ∏ j ∈ insert a J, g ω j) -
          ∑ j ∈ insert a J, Real.log (∑ ω, p ω * g ω j) =
        (Real.log (∑ ω, p ω * ∏ j ∈ insert a J, g ω j) -
          Real.log (∑ ω, p ω * ∏ j ∈ J, g ω j) - Real.log (∑ ω, p ω * g ω a)) +
        (Real.log (∑ ω, p ω * ∏ j ∈ J, g ω j) - ∑ j ∈ J, Real.log (∑ ω, p ω * g ω j)) := by
      rw [Finset.sum_insert ha]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hbound := add_le_add hstep ih
    refine hbound.trans_eq ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    ring

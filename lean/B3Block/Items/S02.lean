import B3Block.Statements

namespace B3Block.S02
open B3Block Finset
end B3Block.S02

theorem B3Block.itemS02 : B3Block.ItemS02 := by
  classical
  intro ι α _ t a b τ D M M' hD hdiff hM hM' hsumM hsumM'
  let hyb : Finset ι → ι → α := fun s i => if i ∈ s then M' i else M i
  let A : Finset ι → ℝ := fun s => ∑ i : ι, a i (hyb s i)
  have hactive : ∀ s : Finset ι, B3Block.Active t a b τ (hyb s) := by
    intro s
    refine ⟨fun i => ?_, fun i m hm => ?_⟩
    · dsimp [hyb]
      split_ifs
      · exact hM'.1 i
      · exact hM.1 i
    · dsimp [hyb]
      split_ifs
      · exact hM'.2 i m hm
      · exact hM.2 i m hm
  have hA0 : A ∅ ≤ 0 := by
    simpa [A, hyb] using hsumM
  have hAuniv : 0 ≤ A Finset.univ := by
    simpa [A, hyb] using hsumM'
  have hstep : ∀ (i : ι) (s : Finset ι), i ∉ s → A (insert i s) ≤ A s + D := by
    intro i s hi
    have h1 : A (insert i s) = a i (M' i) + ∑ j ∈ Finset.univ.erase i, a j (hyb s j) := by
      dsimp [A]
      rw [← Finset.add_sum_erase Finset.univ (fun j => a j (hyb (insert i s) j)) (Finset.mem_univ i)]
      congr 1
      · simp [hyb]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hyb, hji]
    have h2 : A s = a i (M i) + ∑ j ∈ Finset.univ.erase i, a j (hyb s j) := by
      dsimp [A]
      rw [← Finset.add_sum_erase Finset.univ (fun j => a j (hyb s j)) (Finset.mem_univ i)]
      simp [hyb, hi]
    have hd : a i (M' i) - a i (M i) ≤ D := hdiff i (M' i) (hM'.1 i) (M i) (hM.1 i)
    linarith
  have hclaim : ∀ s : Finset ι, A s ≤ 0 ∨ ∃ s' : Finset ι, 0 ≤ A s' ∧ A s' ≤ D := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Or.inl hA0
    | insert i s hi ih =>
      rcases ih with hAs | hfound
      · have hle : A (insert i s) ≤ D := (hstep i s hi).trans (by linarith)
        rcases le_total (A (insert i s)) 0 with hneg | hpos
        · exact Or.inl hneg
        · exact Or.inr ⟨insert i s, hpos, hle⟩
      · exact Or.inr hfound
  rcases hclaim Finset.univ with hle0 | ⟨s', hs'0, hs'D⟩
  · exact ⟨hyb Finset.univ, hactive Finset.univ, hAuniv, hle0.trans hD⟩
  · exact ⟨hyb s', hactive s', hs'0, hs'D⟩

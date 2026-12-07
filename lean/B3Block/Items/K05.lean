import B3Block.Statements

namespace B3Block.K05
open B3Block Finset

lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have ha1' : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have hai1 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha1 i (Finset.mem_insert_self i s))
    have hsum0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha0'
    have hstep : 1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih ha0' ha1') hai1)

end B3Block.K05

theorem B3Block.itemK05 : B3Block.ItemK05 := by
  intro n x hS
  unfold B3Block.Fprod B3Block.digitF B3Block.Sx at *
  let a : Fin n → ℝ := fun j => 3 / 5 * (1 - Real.cos (x j))
  have hs0 : ∀ j : Fin n, 0 ≤ 1 - Real.cos (x j) := fun j => sub_nonneg.mpr (Real.cos_le_one (x j))
  have ha0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a j := fun j _ => by
    dsimp [a]
    linarith [hs0 j]
  have ha1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), a j ≤ 1 := fun j _ => by
    have hj : 1 - Real.cos (x j) ≤ ∑ k : Fin n, (1 - Real.cos (x k)) :=
      Finset.single_le_sum (fun k _ => hs0 k) (Finset.mem_univ j)
    dsimp [a]
    linarith
  have hprod : ∏ j : Fin n, |2 / 5 + 3 / 5 * Real.cos (x j)| = ∏ j : Fin n, (1 - a j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : 1 - a j = 2 / 5 + 3 / 5 * Real.cos (x j) := by dsimp [a]; ring
    rw [← h1, abs_of_nonneg (sub_nonneg.mpr (ha1 j (Finset.mem_univ j)))]
  rw [hprod]
  have hsum : 3 / 5 * ∑ j : Fin n, (1 - Real.cos (x j)) = ∑ j : Fin n, a j := by
    rw [Finset.mul_sum]
  rw [hsum]
  exact B3Block.K05.one_sub_sum_le_prod Finset.univ a ha0 ha1

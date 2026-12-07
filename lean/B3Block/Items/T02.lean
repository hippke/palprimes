import B3Block.Statements

namespace B3Block.T02
open B3Block Finset

end B3Block.T02

theorem B3Block.itemT02 : B3Block.ItemT02 := by
  intro H n
  unfold B3Block.types
  let f : (Fin (H + 1) → ℕ) → (Fin H → ℕ) := fun m i => m i.succ
  let T : Finset (Fin H → ℕ) := Fintype.piFinset (fun _ : Fin H => Finset.range (n + 1))
  have hmaps : Set.MapsTo f ↑(Finset.piAntidiag (Finset.univ : Finset (Fin (H + 1))) n) ↑T := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_piAntidiag] at hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : m i.succ ≤ ∑ k : Fin (H + 1), m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)
    exact hle.trans hm.1.le
  have hinj : Set.InjOn f ↑(Finset.piAntidiag (Finset.univ : Finset (Fin (H + 1))) n) := by
    intro m₁ hm₁ m₂ hm₂ hfeq
    rw [Finset.mem_coe, Finset.mem_piAntidiag] at hm₁ hm₂
    have hsucc : ∀ i : Fin H, m₁ i.succ = m₂ i.succ := congrFun hfeq
    have hsum₁ : m₁ 0 + ∑ i : Fin H, m₁ i.succ = n := by
      simpa [Fin.sum_univ_succ] using hm₁.1
    have hsum₂ : m₂ 0 + ∑ i : Fin H, m₂ i.succ = n := by
      simpa [Fin.sum_univ_succ] using hm₂.1
    have hsum_eq : ∑ i : Fin H, m₁ i.succ = ∑ i : Fin H, m₂ i.succ :=
      Finset.sum_congr rfl fun i _ => hsucc i
    have h0 : m₁ 0 = m₂ 0 := by omega
    ext k
    exact Fin.cases h0 hsucc k
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin (H + 1))) n).card ≤ (n + 1) ^ H := by
    calc
      (Finset.piAntidiag (Finset.univ : Finset (Fin (H + 1))) n).card
          ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = (Finset.range (n + 1)).card ^ H := Fintype.card_piFinset_const _ H
      _ = (n + 1) ^ H := by simp
  exact_mod_cast hcard

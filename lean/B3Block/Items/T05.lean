import B3Block.Statements

namespace B3Block.T05
open B3Block Finset

lemma swap_mem_cls {H n : ℕ} {m : Fin (H + 1) → ℕ} {ζ : Fin n → Fin (H + 1)}
    (hζ : ζ ∈ B3Block.cls n m) (j₁ j₂ : Fin n) :
    (ζ ∘ Equiv.swap j₁ j₂) ∈ B3Block.cls n m := by
  simp only [B3Block.cls, Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
  intro k
  rw [← hζ k]
  refine Finset.card_bij (fun l _ => Equiv.swap j₁ j₂ l) ?_ ?_ ?_
  · intro l hl
    simpa [Finset.mem_filter] using hl
  · intro l₁ _ l₂ _ h
    exact (Equiv.swap j₁ j₂).injective h
  · intro l hl
    refine ⟨Equiv.swap j₁ j₂ l, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.swap_apply_self]
      exact (Finset.mem_filter.mp hl).2
    · simp

lemma card_filter_eq_const {H n : ℕ} (m : Fin (H + 1) → ℕ) (k : Fin (H + 1)) (j₁ j₂ : Fin n) :
    ((B3Block.cls n m).filter fun ζ => ζ j₁ = k).card =
      ((B3Block.cls n m).filter fun ζ => ζ j₂ = k).card := by
  refine Finset.card_bij (fun ζ _ => ζ ∘ Equiv.swap j₁ j₂) ?_ ?_ ?_
  · intro ζ hζ
    rw [Finset.mem_filter] at hζ ⊢
    exact ⟨swap_mem_cls hζ.1 j₁ j₂, by simp [hζ.2]⟩
  · intro ζ₁ _ ζ₂ _ h
    funext l
    have hl := congrFun h (Equiv.swap j₁ j₂ l)
    simpa using hl
  · intro η hη
    rw [Finset.mem_filter] at hη
    refine ⟨η ∘ Equiv.swap j₁ j₂, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨swap_mem_cls hη.1 j₁ j₂, by simp [hη.2]⟩
    · funext l
      simp

end B3Block.T05

theorem B3Block.itemT05 : B3Block.ItemT05 := by
  intro H n m j k _
  have hconst :
      ∑ j' : Fin n, ((B3Block.cls n m).filter fun ζ => ζ j' = k).card =
        n * ((B3Block.cls n m).filter fun ζ => ζ j = k).card := by
    calc
      ∑ j' : Fin n, ((B3Block.cls n m).filter fun ζ => ζ j' = k).card
          = ∑ _j' : Fin n, ((B3Block.cls n m).filter fun ζ => ζ j = k).card :=
            Finset.sum_congr rfl fun j' _ => B3Block.T05.card_filter_eq_const m k j' j
      _ = n * ((B3Block.cls n m).filter fun ζ => ζ j = k).card := by
            simp [Finset.sum_const]
  have hdouble :
      ∑ j' : Fin n, ((B3Block.cls n m).filter fun ζ => ζ j' = k).card =
        m k * (B3Block.cls n m).card := by
    calc
      ∑ j' : Fin n, ((B3Block.cls n m).filter fun ζ => ζ j' = k).card
          = ∑ j' : Fin n, ∑ ζ ∈ B3Block.cls n m, if ζ j' = k then 1 else 0 := by
            refine Finset.sum_congr rfl fun j' _ => ?_
            simp [Finset.sum_boole]
      _ = ∑ ζ ∈ B3Block.cls n m, ∑ j' : Fin n, if ζ j' = k then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ ζ ∈ B3Block.cls n m, m k := by
            refine Finset.sum_congr rfl fun ζ hζ => ?_
            simp only [B3Block.cls, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
            simp [Finset.sum_boole, hζ k]
      _ = m k * (B3Block.cls n m).card := by
            simp [Finset.sum_const, mul_comm]
  exact hconst.symm.trans hdouble

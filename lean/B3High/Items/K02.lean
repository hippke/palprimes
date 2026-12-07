import B3High.Statements
import B3Block.Items.T02

namespace B3High.K02
open B3High Finset

def typeOf (H n : ℕ) (ζ : Fin n → Fin (H + 1)) : Fin (H + 1) → ℕ :=
  fun k => (Finset.univ.filter fun j => ζ j = k).card

lemma typeOf_mem_types (H n : ℕ) (ζ : Fin n → Fin (H + 1)) :
    typeOf H n ζ ∈ B3Block.types H n := by
  unfold B3Block.types
  rw [Finset.mem_piAntidiag]
  refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin (H + 1)))) (f := ζ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma cls_eq_filter (H n : ℕ) (m : Fin (H + 1) → ℕ) :
    B3Block.cls (H := H) n m = Finset.univ.filter fun ζ => typeOf H n ζ = m := by
  ext ζ
  simp [B3Block.cls, typeOf, funext_iff]

end B3High.K02

theorem B3High.itemK02 : B3High.ItemK02 := by
  intro H n
  have hne : (B3Block.types H n).Nonempty :=
    ⟨B3High.K02.typeOf H n (fun _ => 0), B3High.K02.typeOf_mem_types H n _⟩
  obtain ⟨m, hm, hm_max⟩ :=
    Finset.exists_max_image (B3Block.types H n) (fun m => (B3Block.cls (H := H) n m).card) hne
  have hsum : (H + 1) ^ n = ∑ m' ∈ B3Block.types H n, (B3Block.cls (H := H) n m').card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n → Fin (H + 1))))
      (t := B3Block.types H n) (f := B3High.K02.typeOf H n)
      (fun ζ _ => B3High.K02.typeOf_mem_types H n ζ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [B3High.K02.cls_eq_filter]
  have hle_nat : (H + 1) ^ n ≤ (B3Block.cls (H := H) n m).card * (B3Block.types H n).card := by
    rw [hsum]
    have hs := Finset.sum_le_card_nsmul (B3Block.types H n)
      (fun m' => (B3Block.cls (H := H) n m').card) (B3Block.cls (H := H) n m).card
      (fun m' hm' => hm_max m' hm')
    simpa [smul_eq_mul, mul_comm] using hs
  have hle_real : ((H : ℝ) + 1) ^ n ≤
      B3Block.clsN (H := H) n m * ((B3Block.types H n).card : ℝ) := by
    unfold B3Block.clsN
    exact_mod_cast hle_nat
  have ht02 : ((B3Block.types H n).card : ℝ) ≤ ((n : ℝ) + 1) ^ H := B3Block.itemT02 H n
  refine ⟨m, hm, hle_real.trans ?_⟩
  exact mul_le_mul_of_nonneg_left ht02 (by unfold B3Block.clsN; positivity)

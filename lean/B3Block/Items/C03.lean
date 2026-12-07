import B3Block.Statements

namespace B3Block.C03
open B3Block Finset

lemma ofFn_finSigma {α : Type} :
    ∀ (R : ℕ) (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → α),
      List.ofFn v = (List.ofFn fun i => List.ofFn (restr κ v i)).flatten
  | 0, κ, v => by
    have h0 : ∑ i : Fin 0, κ i = 0 := by simp
    rw [List.ofFn_congr h0, List.ofFn_zero, List.ofFn_zero, List.flatten_nil]
  | R + 1, κ, v => by
    have hsum : ∑ i : Fin (R + 1), κ i = (∑ i : Fin R, κ i.castSucc) + κ (Fin.last R) :=
      Fin.sum_univ_castSucc κ
    rw [List.ofFn_congr hsum, List.ofFn_add]
    have ih := ofFn_finSigma R (fun i => κ i.castSucc)
      (fun k => v (Fin.cast hsum.symm (Fin.castAdd (κ (Fin.last R)) k)))
    have hleft : ∀ i : Fin R, restr (fun i => κ i.castSucc)
        (fun k => v (Fin.cast hsum.symm (Fin.castAdd (κ (Fin.last R)) k))) i =
        restr κ v i.castSucc := by
      intro i
      funext j
      simp only [restr]
      congr 1
      ext
      simp [finSigmaFinEquiv_apply]
    have hright : (fun j : Fin (κ (Fin.last R)) =>
        v (Fin.cast hsum.symm (Fin.natAdd (∑ i : Fin R, κ i.castSucc) j))) =
        restr κ v (Fin.last R) := by
      funext j
      simp only [restr]
      congr 1
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply, Fin.val_last]
      rfl
    simp_rw [hleft] at ih
    change (List.ofFn fun k => v (Fin.cast hsum.symm (Fin.castAdd (κ (Fin.last R)) k))) ++
      (List.ofFn fun j => v (Fin.cast hsum.symm (Fin.natAdd (∑ i : Fin R, κ i.castSucc) j))) = _
    rw [ih, hright, List.ofFn_succ' (fun i => List.ofFn (restr κ v i)), List.concat_eq_append,
      List.flatten_concat]

end B3Block.C03

theorem B3Block.itemC03 : B3Block.ItemC03 :=
  fun R κ v => B3Block.C03.ofFn_finSigma R κ v

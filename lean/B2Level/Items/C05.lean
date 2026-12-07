import B2Level.Statements

namespace B2Level.C05
open B3Block Finset

lemma c05_aux (H : ℕ) (r : ℤ → ℝ) (w : ℤ × ℤ → ℝ) (L : ℝ) (hr : ∀ d, 0 ≤ r d) (hL : 0 ≤ L)
    (hstep : ∀ s ∈ relStates, ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), r d * runW w s [d] ≤ L * w s) :
    ∀ (n : ℕ), ∀ s ∈ relStates, ∑ v ∈ B3Block.box H n, (∏ j, r (v j)) * runW w s (List.ofFn v) ≤ L ^ n * w s
  | 0, s, _ => by
    have hbox : B3Block.box H 0 = {Fin.elim0} := by
      ext v
      simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    simp [runW]
  | n + 1, s, hs => by
    let I := Finset.Icc (-(H : ℤ)) (H : ℤ)
    let F : (Fin (n + 1) → ℤ) → ℝ := fun v => (∏ j, r (v j)) * runW w s (List.ofFn v)
    have hbij : ∑ v ∈ B3Block.box H (n + 1), F v = ∑ p ∈ I ×ˢ B3Block.box H n, F (Fin.cons p.1 p.2) := by
      refine Finset.sum_bij' (fun v _ => (v 0, Fin.tail v)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        simp only [B3Block.box, Fintype.mem_piFinset] at hv
        simp only [Finset.mem_product, I, B3Block.box, Fintype.mem_piFinset]
        exact ⟨hv 0, fun i => hv i.succ⟩
      · intro p hp
        simp only [Finset.mem_product, I, B3Block.box, Fintype.mem_piFinset] at hp
        simp only [B3Block.box, Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact hp
      · intro v _
        exact Fin.cons_self_tail v
      · intro p _
        exact Prod.ext rfl (funext fun _ => rfl)
      · intro v _
        change F v = F (Fin.cons (v 0) (Fin.tail v))
        rw [Fin.cons_self_tail]
    change ∑ v ∈ B3Block.box H (n + 1), F v ≤ _
    rw [hbij, Finset.sum_product]
    have hd : ∀ d ∈ I, (∑ v' ∈ B3Block.box H n, F (Fin.cons d v')) ≤ L ^ n * (r d * runW w s [d]) := by
      intro d _
      have hrewrite : (∑ v' ∈ B3Block.box H n, F (Fin.cons d v')) =
          r d * ∑ v' ∈ B3Block.box H n, (∏ j, r (v' j)) * runW w s (d :: List.ofFn v') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        dsimp only [F]
        rw [Fin.prod_univ_succ, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      rw [hrewrite]
      by_cases hcond : 2 ∣ s.1 + d ∧ ((s.1 + d) / 2, 2 * s.2 + d) ∈ relStates
      · let s' := ((s.1 + d) / 2, 2 * s.2 + d)
        have hrun1 : ∀ (v' : Fin n → ℤ), runW w s (d :: List.ofFn v') = runW w s' (List.ofFn v') := by
          intro v'
          simp [runW, hcond, s']
        have hrun2 : runW w s [d] = w s' := by
          simp [runW, hcond, s']
        simp_rw [hrun1]
        rw [hrun2]
        calc
          r d * ∑ v' ∈ B3Block.box H n, (∏ j, r (v' j)) * runW w s' (List.ofFn v')
              ≤ r d * (L ^ n * w s') := by
            apply mul_le_mul_of_nonneg_left _ (hr d)
            exact c05_aux H r w L hr hL hstep n s' hcond.2
          _ = L ^ n * (r d * w s') := by ring
      · have hrun1 : ∀ (v' : Fin n → ℤ), runW w s (d :: List.ofFn v') = 0 := by
          intro v'
          simp [runW, hcond]
        have hrun2 : runW w s [d] = 0 := by
          simp [runW, hcond]
        simp [hrun1, hrun2]
    calc
      ∑ d ∈ I, ∑ v' ∈ B3Block.box H n, F (Fin.cons d v')
          ≤ ∑ d ∈ I, L ^ n * (r d * runW w s [d]) := Finset.sum_le_sum hd
      _ = L ^ n * ∑ d ∈ I, r d * runW w s [d] := (Finset.mul_sum _ _ _).symm
      _ ≤ L ^ n * (L * w s) := mul_le_mul_of_nonneg_left (hstep s hs) (pow_nonneg hL n)
      _ = L ^ (n + 1) * w s := by rw [pow_succ]; ring

end B2Level.C05

theorem B2Level.itemC05 : B2Level.ItemC05 :=
  fun H r w L hr hL hstep n s hs => B2Level.C05.c05_aux H r w L hr hL hstep n s hs

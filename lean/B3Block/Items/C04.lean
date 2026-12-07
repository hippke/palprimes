import B3Block.Statements

namespace B3Block.C04
open B3Block Finset

lemma runW_one_nonneg (l : List ℤ) (s : ℤ × ℤ) : 0 ≤ runW (fun _ => 1) s l := by
  induction l generalizing s with
  | nil => simp [runW]
  | cons d l ih =>
    simp only [runW]
    split_ifs
    · exact ih _
    · exact le_rfl

lemma rowSum_nonneg (H : ℕ) {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (hμ : ∀ v, 0 ≤ μ v) (s : ℤ × ℤ) :
    0 ≤ rowSum H μ s := by
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (hμ v) (runW_one_nonneg _ _)

lemma c04_aux (hC15 : ItemC15) (hC16 : ItemC16) (hC17 : ItemC17) (H : ℕ) :
    ∀ (R : ℕ) (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (b : Fin R → ℝ),
      (∀ i v, 0 ≤ μ i v) → (∀ i, ∀ s ∈ relStates, rowSum H (μ i) s ≤ b i) → ∀ s ∈ relStates,
      ∑ u ∈ Fintype.piFinset (fun i => box H (κ i)),
        (∏ i, μ i (u i)) * runW (fun _ => 1) s (List.ofFn fun i => List.ofFn (u i)).flatten ≤ ∏ i, b i
  | 0, κ, μ, b, _, _, s, _ => by
    have hpi : Fintype.piFinset (fun i : Fin 0 => box H (κ i)) = {fun i => i.elim0} := by
      ext u
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hpi, Finset.sum_singleton]
    simp [runW]
  | R + 1, κ, μ, b, hμ, hb, s, hs => by
    let T0 := box H (κ 0)
    let T' := Fintype.piFinset (fun i : Fin R => box H (κ i.succ))
    let F : (∀ i : Fin (R + 1), Fin (κ i) → ℤ) → ℝ := fun u =>
      (∏ i, μ i (u i)) * runW (fun _ => 1) s (List.ofFn fun i => List.ofFn (u i)).flatten
    have hbij : ∑ u ∈ Fintype.piFinset (fun i => box H (κ i)), F u =
        ∑ p ∈ T0 ×ˢ T', F (Fin.cons p.1 p.2) := by
      refine Finset.sum_bij' (fun u _ => (u 0, Fin.tail u)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Fintype.mem_piFinset] at hu
        simp only [Finset.mem_product, T0, T', Fintype.mem_piFinset]
        exact ⟨hu 0, fun i => hu i.succ⟩
      · intro p hp
        simp only [Finset.mem_product, T0, T', Fintype.mem_piFinset] at hp
        simp only [Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact hp
      · intro u _
        exact Fin.cons_self_tail u
      · intro p _
        exact Prod.ext rfl (funext fun _ => rfl)
      · intro u _
        change F u = F (Fin.cons (u 0) (Fin.tail u))
        rw [Fin.cons_self_tail]
    change ∑ u ∈ Fintype.piFinset (fun i => box H (κ i)), F u ≤ _
    rw [hbij, Finset.sum_product]
    let B := ∏ i : Fin R, b i.succ
    have hB_nonneg : 0 ≤ B := by
      apply Finset.prod_nonneg
      intro i _
      have h00 : ((0 : ℤ), (0 : ℤ)) ∈ relStates := by simp [relStates]
      exact (rowSum_nonneg H (μ i.succ) (hμ i.succ) (0, 0)).trans (hb i.succ (0, 0) h00)
    have hstep : ∀ v ∈ T0,
        (∑ u' ∈ T', F (Fin.cons v u')) ≤ μ 0 v * (B * runW (fun _ => 1) s (List.ofFn v)) := by
      intro v _
      have hrewrite : (∑ u' ∈ T', F (Fin.cons v u')) =
          μ 0 v * ∑ u' ∈ T', (∏ i : Fin R, μ i.succ (u' i)) *
            runW (fun s' => runW (fun _ => 1) s' (List.ofFn fun i => List.ofFn (u' i)).flatten)
              s (List.ofFn v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        dsimp only [F]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.flatten_cons]
        rw [hC15 (fun _ => 1) (List.ofFn v) (List.ofFn fun i => List.ofFn (u' i)).flatten s, mul_assoc]
      rw [hrewrite]
      apply mul_le_mul_of_nonneg_left _ (hμ 0 v)
      rw [← hC16 (∀ i : Fin R, Fin (κ i.succ) → ℤ) T' (fun u' => ∏ i : Fin R, μ i.succ (u' i))
        (fun u' s' => runW (fun _ => 1) s' (List.ofFn fun i => List.ofFn (u' i)).flatten)
        (List.ofFn v) s]
      apply hC17 _ B (List.ofFn v) s hs
      intro s' hs'
      exact c04_aux hC15 hC16 hC17 H R (fun i => κ i.succ) (fun i => μ i.succ) (fun i => b i.succ)
        (fun i => hμ i.succ) (fun i => hb i.succ) s' hs'
    calc
      ∑ v ∈ T0, ∑ u' ∈ T', F (Fin.cons v u')
          ≤ ∑ v ∈ T0, μ 0 v * (B * runW (fun _ => 1) s (List.ofFn v)) :=
        Finset.sum_le_sum hstep
      _ = B * rowSum H (μ 0) s := by
        simp only [rowSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * b 0 := mul_le_mul_of_nonneg_left (hb 0 s hs) hB_nonneg
      _ = ∏ i : Fin (R + 1), b i := by
        rw [Fin.prod_univ_succ, mul_comm]

end B3Block.C04

theorem B3Block.itemC04 : B3Block.ItemC04 :=
  fun hC15 hC16 hC17 H R κ μ b hμ hb s hs =>
    B3Block.C04.c04_aux hC15 hC16 hC17 H R κ μ b hμ hb s hs

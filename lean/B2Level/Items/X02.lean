import B2Level.Statements

namespace B2Level.X02
open B2Level Finset

/-- The factor of the `k`-th position: `√ψ(c_k α)`. -/
noncomputable def gg (N : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (Palprimes.psiB 2 ((Palprimes.cK 2 N k : ℝ) * α))

lemma gg_nonneg (N : ℕ) (α : ℝ) (k : ℕ) : 0 ≤ gg N α k := Real.sqrt_nonneg _

lemma gg_le_one (N : ℕ) (α : ℝ) (k : ℕ) : gg N α k ≤ 1 :=
  Palprimes.sqrt_psiB_le_one 2 (by norm_num) _

lemma palC_cast (N k : ℕ) (hk : k < N) :
    ((Palprimes.cK 2 N k : ℕ) : ℝ) = ((B2Level.palC N k : ℤ) : ℝ) := by
  unfold Palprimes.cK B2Level.palC
  rw [ite_eq_left hk]
  push_cast
  rfl

lemma claimA (N n : ℕ) (α : ℝ) (hn : n + 1 ≤ N)
    (h : ∀ t : ℝ, Real.sqrt (Palprimes.psiB 2 t) = B2Level.f2 (2 * Real.pi * t)) :
    B3Block.Fprod B2Level.f2 (B2Level.ang N n α) = ∏ k ∈ Ico (N - n) N, gg N α k := by
  unfold B3Block.Fprod
  have hterm : ∀ j : Fin n, B2Level.f2 (B2Level.ang N n α j) = gg N α (N - n + (j : ℕ)) := by
    intro j
    have hj : (j : ℕ) < n := j.isLt
    have hlt : N - n + (j : ℕ) < N := by omega
    unfold gg
    rw [h]
    congr 1
    unfold B2Level.ang
    rw [palC_cast N _ hlt]
    ring
  calc ∏ j : Fin n, B2Level.f2 (B2Level.ang N n α j)
      = ∏ j : Fin n, gg N α (N - n + (j : ℕ)) := Finset.prod_congr rfl (fun j _ => hterm j)
    _ = ∏ k ∈ range n, gg N α (N - n + k) := Fin.prod_univ_eq_prod_range (fun k => gg N α (N - n + k)) n
    _ = ∏ k ∈ Ico (N - n) N, gg N α k := by
        rw [Finset.prod_Ico_eq_prod_range, Nat.sub_sub_self (by omega : n ≤ N)]

end B2Level.X02

open Finset in
theorem B2Level.itemX02 : B2Level.ItemX02 := by
  intro hX01 N n α hn
  have h : ∀ t : ℝ, Real.sqrt (Palprimes.psiB 2 t) = B2Level.f2 (2 * Real.pi * t) := hX01
  have hA := B2Level.X02.claimA N n α hn h
  constructor
  · unfold Palprimes.Fprod
    rw [hA]
    exact Palprimes.prod_le_prod_subset (Ico (N - n) N) (Ico 1 N)
      (Finset.Ico_subset_Ico_left (by omega)) (B2Level.X02.gg N α)
      (B2Level.X02.gg_nonneg N α) (B2Level.X02.gg_le_one N α)
  · intro j hj
    rw [hA, ← Finset.prod_pow]
    have hsq : ∏ k ∈ Ico (N - n) N, B2Level.X02.gg N α k ^ 2 =
        ∏ k ∈ Ico (N - n) N, Palprimes.psiB 2 ((Palprimes.cK 2 N k : ℝ) * α) := by
      apply Finset.prod_congr rfl
      intro k _
      unfold B2Level.X02.gg
      rw [Real.sq_sqrt (Palprimes.psiB_nonneg _ _)]
    rw [hsq]
    unfold Palprimes.piK
    exact Palprimes.prod_le_prod_subset (Ico (N - j) N) (Ico (N - n) N)
      (Finset.Ico_subset_Ico_left (by omega)) (fun k => Palprimes.psiB 2 ((Palprimes.cK 2 N k : ℝ) * α))
      (fun k => Palprimes.psiB_nonneg _ _) (fun k => Palprimes.psiB_le_one 2 (by norm_num) _)

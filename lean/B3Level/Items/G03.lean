import B3Level.Statements
import Omega3.Items.L10

namespace B3Level.G03
open B3Level B3Block Finset

/-- Product over a block of `M` consecutive blocks of length `K`. -/
lemma prod_range_mul_K (f : ℕ → ℝ) (K : ℕ) (M : ℕ) :
    ∏ j ∈ range (M * K), f j = ∏ m ∈ Finset.range M, ∏ i ∈ Finset.range K, f (m * K + i) := by
  induction M with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

/-- Reindexing a product over `Ico A B` (with `B = A + M K`) as a double product. -/
lemma reindex (φ : ℕ → ℝ) (A B M K : ℕ) (h : B = A + M * K) :
    ∏ k ∈ Finset.Ico A B, φ k = ∏ m ∈ Finset.range M, ∏ i ∈ Finset.range K, φ (A + m * K + i) := by
  subst h
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
    prod_range_mul_K (fun j => φ (A + j)) K M]
  apply Finset.prod_congr rfl
  intro m _
  apply Finset.prod_congr rfl
  intro i _
  simp only [add_assoc]

end B3Level.G03

theorem B3Level.itemG03 : B3Level.ItemG03 := by
  intro hG01 hG02 K M N α hMK
  unfold ItemG01 at hG01
  unfold ItemG02 at hG02
  have hw : Omega3.IsDigitWeight 3 g3 := hG01.1
  have hJ : Finset.Ico (N - M * K) N ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  calc ‖Omega3.fg 3 g3 N α‖
      ≤ ‖Omega3.gJ 3 g3 N (Finset.Ico (N - M * K) N) α‖ :=
        Omega3.L10_F_le_G 3 g3 hw N _ hJ α
    _ = ∏ k ∈ Finset.Ico (N - M * K) N,
          B3Block.digitF (2 * Real.pi * ((B3Block.palCoeff N k : ℤ) : ℝ) * α) := by
        unfold Omega3.gJ
        rw [norm_prod]
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hc : ((Palprimes.cK 3 N k : ℕ) : ℝ) = ((B3Block.palCoeff N k : ℤ) : ℝ) := by
          have hk' : k < N := hk.2
          simp only [Palprimes.cK, B3Block.palCoeff, hk', ↓reduceIte]
          push_cast
          ring
        rw [hG02, hc]
        congr 1
        ring
    _ = ∏ m ∈ Finset.range M, ∏ i ∈ Finset.range K,
          B3Block.digitF (2 * Real.pi * ((B3Block.palCoeff N (N - M * K + m * K + i) : ℤ) : ℝ) * α) :=
        B3Level.G03.reindex (fun k => B3Block.digitF (2 * Real.pi * ((B3Block.palCoeff N k : ℤ) : ℝ) * α))
          (N - M * K) N M K (by omega)
    _ = ∏ m : Fin M, ∏ i : Fin K,
          B3Block.digitF (2 * Real.pi * ((B3Block.palCoeff N (N - M * K + m * K + i) : ℤ) : ℝ) * α) := by
        simp only [Finset.prod_range]

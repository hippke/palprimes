import B4Level.Statements
import Omega3.Items.L10

namespace B4Level.G03
open B4Level B3Block Finset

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

end B4Level.G03

theorem B4Level.itemG03 : B4Level.ItemG03 := by
  intro hG01 K M N α hMK
  unfold ItemG01 at hG01
  have hw : Omega3.IsDigitWeight 4 g4 := hG01.1
  have hJ : Finset.Ico (N - M * K) N ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  calc ‖Omega3.fg 4 g4 N α‖
      ≤ ‖Omega3.gJ 4 g4 N (Finset.Ico (N - M * K) N) α‖ :=
        Omega3.L10_F_le_G 4 g4 hw N _ hJ α
    _ = ∏ k ∈ Finset.Ico (N - M * K) N,
          ‖Omega3.Gg 4 g4 (((palC N k : ℤ) : ℝ) * α)‖ := by
        unfold Omega3.gJ
        rw [norm_prod]
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hc : ((Palprimes.cK 4 N k : ℕ) : ℝ) = ((palC N k : ℤ) : ℝ) := by
          have hk' : k < N := hk.2
          simp only [Palprimes.cK, palC, hk', ↓reduceIte]
          push_cast
          ring
        rw [hc]
    _ = ∏ m ∈ Finset.range M, ∏ i ∈ Finset.range K,
          ‖Omega3.Gg 4 g4 (((palC N (N - M * K + m * K + i) : ℤ) : ℝ) * α)‖ :=
        B4Level.G03.reindex (fun k => ‖Omega3.Gg 4 g4 (((palC N k : ℤ) : ℝ) * α)‖)
          (N - M * K) N M K (by omega)
    _ = ∏ m : Fin M, ∏ i : Fin K,
          ‖Omega3.Gg 4 g4 (((palC N (N - M * K + m * K + i) : ℤ) : ℝ) * α)‖ := by
        simp only [Finset.prod_range]

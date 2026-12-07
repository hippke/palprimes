import KappaP.Statements

-- further imports: none beyond KappaP.Statements

namespace KappaP.N04
open Finset
open KappaOmega2 (Gg Mmid)
open Palprimes (cK)

/-- The factor of index `k ∈ Icc 1 n` is the factor of the uniform middle digit. -/
lemma term_mid (b N : ℕ) (g : ℕ → ℝ) (α : ℝ) (k : ℕ) (hk : k ∈ Icc 1 (nN N)) :
    ‖Gg (nB b N k) (nG b g N k) ((nC b N k : ℝ) * α)‖ =
      ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ := by
  rw [mem_Icc] at hk
  have h0 : k ≠ 0 := by omega
  have h1 : k ≤ nN N := hk.2
  simp only [nB, nG, nC, h0, h1, ↓reduceIte]

/-- Reindexing `range n` to `Icc 1 n`. -/
lemma reindex (n : ℕ) (F G : ℕ → ℝ) (h : ∀ k ∈ Icc 1 n, F k = G k) :
    ∏ i ∈ range n, F (i + 1) = ∏ k ∈ Icc 1 n, G k := by
  apply prod_nbij' (fun i => i + 1) (fun k => k - 1)
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_Icc]
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    simp only [mem_range]
    omega
  · intro a _
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    omega
  · intro a ha
    simp only [mem_range] at ha
    exact h (a + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)

end KappaP.N04

open KappaP KappaP.N04 in
open Finset in
open KappaOmega2 (Gg Mmid) in
open Palprimes (cK) in
theorem KappaP.itemN04 : KappaP.ItemN04 := by
  intro hD01 hD04 hN01 b N g α hb hN
  have hV : 1 ≤ VN b N := Nat.one_le_pow _ _ (by omega)
  have key : Gg (b ^ (2 * N + 1)) (aN b g N) α =
      ∏ i ∈ range (nN N + 2), Gg (nB b N i) (nG b g N i) ((nC b N i : ℝ) * α) :=
    hD01 (nN N + 2) (b ^ (2 * N + 1)) (nB b N) (nC b N) (nG b g N) (hN01 b N hb hN) α
  have hfirst : ‖Gg (nB b N 0) (nG b g N 0) ((nC b N 0 : ℝ) * α)‖ = ‖Mmid (VN b N) α‖ := by
    simp only [nB, nG, nC, ite_true, Nat.cast_one, one_mul]
    exact (hD04 (VN b N) hV).1 α
  have hlast : ‖Gg (nB b N (nN N + 1)) (nG b g N (nN N + 1)) ((nC b N (nN N + 1) : ℝ) * α)‖ =
      ‖Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖ := by
    have hne : nN N + 1 ≠ 0 := Nat.succ_ne_zero _
    have hnle : ¬ (nN N + 1 ≤ nN N) := by omega
    simp only [nB, nG, nC, hne, hnle, ite_false, Nat.cast_pow]
    exact (hD04 (VN b N) hV).2.1 _
  have hmid : ∏ i ∈ range (nN N), ‖Gg (nB b N (i + 1)) (nG b g N (i + 1)) ((nC b N (i + 1) : ℝ) * α)‖ =
      ∏ k ∈ Icc 1 (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖ :=
    reindex (nN N) (fun k => ‖Gg (nB b N k) (nG b g N k) ((nC b N k : ℝ) * α)‖)
      (fun k => ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖)
      (fun k hk => term_mid b N g α k hk)
  rw [key, norm_prod, prod_range_succ _ (nN N + 1), prod_range_succ' _ (nN N), hmid, hfirst, hlast]

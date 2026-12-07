import KappaP.Statements

-- further imports: none beyond KappaP.Statements (the statement uses Palprimes, KappaOmega2 and KappaP names)

namespace KappaP.K03
open Finset
open KappaOmega2 (Gg Mmid)
open Palprimes (cK)
-- helper lemmas here
end KappaP.K03

open Finset in
open KappaOmega2 (Gg Mmid) in
open Palprimes (cK) in
theorem KappaP.itemK03 : KappaP.ItemK03 := by
  intro hD01 hD04 hK01 b N g α hb
  have hW : 1 ≤ KappaP.WK b N := by
    unfold KappaP.WK
    exact Nat.one_le_pow _ _ (by omega)
  have key : Gg (b ^ (2 * N + 1)) (KappaP.aK b g N) α =
      ∏ i ∈ range (KappaP.mK N + 1), Gg (KappaP.kB b N i) (KappaP.kG b g N i) ((KappaP.kC b N i : ℝ) * α) :=
    hD01 (KappaP.mK N + 1) (b ^ (2 * N + 1)) (KappaP.kB b N) (KappaP.kC b N) (KappaP.kG b g N)
      (hK01 b N hb) α
  have hU : ∀ t : ℝ, ‖Gg (KappaP.WK b N) (KappaP.unifW (KappaP.WK b N)) t‖ = ‖Mmid (KappaP.WK b N) t‖ :=
    (hD04 (KappaP.WK b N) hW).1
  have h1 : ∏ i ∈ range (KappaP.mK N), Gg (KappaP.kB b N i) (KappaP.kG b g N i) ((KappaP.kC b N i : ℝ) * α) =
      ∏ k ∈ range (KappaP.mK N), Gg b g ((cK b N k : ℝ) * α) := by
    apply prod_congr rfl
    intro i hi
    have hi' : i < KappaP.mK N := mem_range.mp hi
    simp only [KappaP.kB, KappaP.kG, KappaP.kC, hi', ite_true]
  have h2 : Gg (KappaP.kB b N (KappaP.mK N)) (KappaP.kG b g N (KappaP.mK N))
        ((KappaP.kC b N (KappaP.mK N) : ℝ) * α) =
      Gg (KappaP.WK b N) (KappaP.unifW (KappaP.WK b N)) ((b : ℝ) ^ KappaP.mK N * α) := by
    simp only [KappaP.kB, KappaP.kG, KappaP.kC, lt_irrefl, ite_false, Nat.cast_pow]
  rw [key, prod_range_succ, norm_mul, h1, norm_prod, h2, hU]

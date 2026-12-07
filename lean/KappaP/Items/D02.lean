import KappaP.Statements

namespace KappaP.D02
open Finset

lemma dlaw_nonneg (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ i < j, ∀ a, 0 ≤ g i a) (n : ℕ) :
    0 ≤ KappaP.dlaw j B c g n := by
  unfold KappaP.dlaw
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hg i i.isLt (t i)
  · exact le_refl 0

lemma dlaw_sum_eq (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ)
    (hlt : ∀ t ∈ KappaP.dbox j B, KappaP.dval j c t < X) :
    ∑ n ∈ range X, KappaP.dlaw j B c g n = ∑ t ∈ KappaP.dbox j B, ∏ i : Fin j, g i (t i) := by
  unfold KappaP.dlaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hlt t ht))]

lemma dbox_sum_eq_one (j : ℕ) (B : ℕ → ℕ) (g : ℕ → ℕ → ℝ)
    (hw : ∀ i < j, ∑ a ∈ range (B i), g i a = 1) :
    ∑ t ∈ KappaP.dbox j B, ∏ i : Fin j, g i (t i) = 1 := by
  unfold KappaP.dbox
  rw [← Finset.prod_univ_sum (fun i : Fin j => range (B i)) (fun i a => g i a)]
  exact Finset.prod_eq_one fun i _ => hw i i.isLt

end KappaP.D02

open Finset in
theorem KappaP.itemD02 : KappaP.ItemD02 := by
  unfold KappaP.ItemD02
  intro j X B c g hlt hw
  have hw' : ∀ i < j, (∀ a, 0 ≤ g i a) ∧ ∑ a ∈ range (B i), g i a = 1 := hw
  have hnn : ∀ n, 0 ≤ KappaP.dlaw j B c g n :=
    KappaP.D02.dlaw_nonneg j B c g (fun i hi a => (hw' i hi).1 a)
  unfold KappaOmega2.IsDigitWeight
  refine ⟨hnn, ?_⟩
  rw [KappaP.D02.dlaw_sum_eq j X B c g hlt,
    KappaP.D02.dbox_sum_eq_one j B g (fun i hi => (hw' i hi).2)]

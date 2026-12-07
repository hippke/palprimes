import B3Block.Statements

namespace B3Block.T08
open B3Block Finset

lemma entry_eq {n : ℕ} (E : Fin n → Fin n → ℝ) (d e : ℝ)
    (hdiag : ∀ i, E i i = d) (hoff : ∀ i j, i ≠ j → E i j = e) (i j : Fin n) :
    E i j = e + if i = j then d - e else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · simp [hoff i j hij, hij]

end B3Block.T08

theorem B3Block.itemT08 : B3Block.ItemT08 := by
  intro n E d e x hn hd hdiag hoff hsum
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hE : ∀ i j, E i j = e + if i = j then d - e else 0 :=
    B3Block.T08.entry_eq E d e hdiag hoff
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, E i j = (n : ℝ) * (d + ((n : ℝ) - 1) * e) := by
    simp [hE, Finset.sum_add_distrib, Finset.sum_ite_eq]
    ring
  rw [hsum_eq] at hsum
  have hrel : d + ((n : ℝ) - 1) * e = 0 := by nlinarith
  have he_nonpos : e ≤ 0 := by nlinarith
  have hde_le : d - e ≤ 2 * d := by nlinarith
  have hquad : ∑ i : Fin n, ∑ j : Fin n, E i j * (x i * x j) =
      e * (∑ i : Fin n, x i) ^ 2 + (d - e) * ∑ i : Fin n, x i ^ 2 := by
    have h1 : ∀ i j : Fin n, E i j * (x i * x j) =
        e * (x i * x j) + if i = j then (d - e) * (x i * x j) else 0 := by
      intro i j
      rw [hE i j]
      by_cases hij : i = j <;> simp [hij]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hmul : ∑ i : Fin n, ∑ j : Fin n, e * (x i * x j) = e * (∑ i : Fin n, x i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hsq : ∑ i : Fin n, (d - e) * (x i * x i) = (d - e) * ∑ i : Fin n, x i ^ 2 := by
      rw [← Finset.mul_sum]
      refine congrArg ((d - e) * ·) (Finset.sum_congr rfl fun i _ => ?_)
      ring
    rw [hmul, hsq]
  rw [hquad]
  have hsq_nonneg : 0 ≤ (∑ i : Fin n, x i) ^ 2 := sq_nonneg _
  have hsum_sq_nonneg : 0 ≤ ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  nlinarith

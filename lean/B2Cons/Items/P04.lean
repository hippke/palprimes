import B2Cons.Statements

open Finset

theorem B2Cons.itemP04 : B2Cons.ItemP04 := by
  intro n n' α hn'
  obtain ⟨r, rfl⟩ : ∃ r, n = n' + r := ⟨n - n', by omega⟩
  have hr : n' + r - n' = r := by omega
  rw [hr]
  unfold Palprimes.Fprod
  -- the factors are at most one, so dropping the outer positions `k ≤ r` only increases the product
  have hsub : Ico (r + 1) (n' + r) ⊆ Ico 1 (n' + r) := by
    intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  have h1 : ∏ k ∈ Ico 1 (n' + r), Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 (n' + r) k * α)) ≤
      ∏ k ∈ Ico (r + 1) (n' + r), Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 (n' + r) k * α)) :=
    Palprimes.prod_le_prod_subset _ _ hsub _ (fun k => Real.sqrt_nonneg _)
      (fun k => Palprimes.sqrt_psiB_le_one 2 (by norm_num) _)
  -- shift the index by `r`
  have hshift := Finset.prod_Ico_add' (fun k => Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 (n' + r) k * α))) 1 n' r
  have hpt : ∀ k ∈ Ico 1 n', Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 (n' + r) (k + r) * α)) =
      Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 n' k * (2 ^ r * α))) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    have hc : Palprimes.cK 2 (n' + r) (k + r) = 2 ^ r * Palprimes.cK 2 n' k := by
      unfold Palprimes.cK
      rw [ite_eq_left (by omega : k + r < n' + r), ite_eq_left (by omega : k < n')]
      rw [show 2 * (n' + r) - (k + r) = r + (2 * n' - k) by omega]
      ring
    have e : ((Palprimes.cK 2 (n' + r) (k + r) : ℕ) : ℝ) * α =
        ((Palprimes.cK 2 n' k : ℕ) : ℝ) * (2 ^ r * α) := by
      rw [hc]; push_cast; ring
    rw [e]
  have h2 : ∏ k ∈ Ico (r + 1) (n' + r), Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 (n' + r) k * α)) =
      ∏ k ∈ Ico 1 n', Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 n' k * (2 ^ r * α))) := by
    rw [show r + 1 = 1 + r from add_comm r 1, ← hshift]
    exact Finset.prod_congr rfl fun k hk => hpt k hk
  rw [h2] at h1
  exact h1

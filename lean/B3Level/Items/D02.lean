import B3Level.Statements

namespace B3Level.D02
open B3Level B3Block Finset

/-- Digit weight at position `k` with the two boundary conditions switched on: the outer digit
`0` and the middle digit `≠ 1` are killed. -/
noncomputable def psi (N : ℕ) (k : Fin (N + 1)) (a : Fin 3) : ℝ :=
  if (k = 0 ∧ (a : ℕ) = 0) ∨ (k = Fin.last N ∧ (a : ℕ) ≠ 1) then 0 else g3 (a : ℕ)

lemma if_prod_eq_prod_psi (N : ℕ) (d : Fin (N + 1) → Fin 3) :
    (if ((d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1) then ∏ k, g3 ((d k : Fin 3) : ℕ) else 0)
      = ∏ k, psi N k (d k) := by
  classical
  by_cases h : (d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro k _
    unfold psi
    split_ifs with hc
    · exfalso
      rcases hc with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · exact h.1 h0
      · exact h1 h.2
    · rfl
  · rw [ite_eq_right h]
    symm
    by_cases h0 : (d 0 : ℕ) = 0
    · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (N + 1))) (by simp [psi, h0])
    · have h1 : (d (Fin.last N) : ℕ) ≠ 1 := fun h1 => h ⟨h0, h1⟩
      exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last N)) (by simp [psi, h1])

lemma sum_prod_psi (N : ℕ) (hN : 1 ≤ N) :
    ∑ d : Fin (N + 1) → Fin 3, ∏ k, psi N k (d k) = 7 / 25 := by
  have h1 := Finset.prod_univ_sum (fun _ : Fin (N + 1) => (Finset.univ : Finset (Fin 3)))
    (fun k a => psi N k a)
  simp only [Fintype.piFinset_univ] at h1
  rw [← h1]
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hN0 : N ≠ 0 := by omega
  rw [Finset.prod_eq_mul (0 : Fin (N + 1)) (Fin.last N) hne ?_ ?_ ?_]
  · norm_num [Fin.sum_univ_three, psi, g3, hne, hne.symm, hN0]
  · intro c _ hc
    have hc0 : c ≠ 0 := hc.1
    have hcl : c ≠ Fin.last N := hc.2
    simp [Fin.sum_univ_three, psi, hc0, hcl, g3]
    norm_num
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end B3Level.D02

theorem B3Level.itemD02 : B3Level.ItemD02 := by
  intro hD N hN
  have hN0 : N ≠ 0 := by omega
  have hD' : ∀ (N : ℕ) (d : Palprimes.DigVec 3 N), 1 ≤ N →
      (Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3) ↔
        ((d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1)) := hD
  classical
  have hX : Omega3.XW 3 g3 N = ∑ d : Palprimes.DigVec 3 N,
      (if ((d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1) then ∏ k, g3 ((d k : Fin 3) : ℕ) else 0) := by
    unfold Omega3.XW Omega3.AW
    apply Finset.sum_congr rfl
    intro d _
    unfold Palprimes.bigB at *
    by_cases h : (d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1
    · have hc := (hD' N d hN).2 h
      rw [ite_eq_left ⟨hc, one_dvd _⟩, ite_eq_left h]
      rfl
    · have hc : ¬ Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3) :=
        fun hc => h ((hD' N d hN).1 hc)
      rw [ite_eq_right (fun hh => hc hh.1), ite_eq_right h]
  rw [hX]
  simp only [B3Level.D02.if_prod_eq_prod_psi]
  exact B3Level.D02.sum_prod_psi N hN

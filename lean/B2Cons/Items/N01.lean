import B2Cons.Statements

open Finset

namespace B2Cons.N01

lemma log_bounds {p j : ℕ} (hp : p ≠ 0) (hj : Nat.log 2 p = j) :
    2 ^ j ≤ p ∧ p < 2 ^ (j + 1) := by
  subst hj
  exact ⟨Nat.pow_log_le_self 2 hp, Nat.lt_pow_succ_log_self (by norm_num) p⟩

end B2Cons.N01

theorem B2Cons.itemN01 : B2Cons.ItemN01 := by
  intro F P0 P1 E hF hE hyp
  set s := (Icc 1 ⌊P1⌋₊).filter (fun p : ℕ => p.Prime ∧ P0 < (p : ℝ)) with hs
  have hmem : ∀ p ∈ s, 1 ≤ p ∧ p ≤ ⌊P1⌋₊ ∧ p.Prime ∧ P0 < (p : ℝ) := by
    intro p hp
    rw [hs, mem_filter, mem_Icc] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hPle : ∀ p ∈ s, (p : ℝ) ≤ P1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hmem p hp
    by_cases h0 : 0 ≤ P1
    · exact le_trans (by exact_mod_cast h2) (Nat.floor_le h0)
    · rw [Nat.floor_of_nonpos (not_le.mp h0).le] at h2
      omega
  have hfib : ∀ j : ℕ, ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), F p ≤ E := by
    intro j
    by_cases hc : P0 < (2 : ℝ) ^ (j + 1) ∧ (2 : ℝ) ^ j ≤ P1
    · obtain ⟨hc1, hc2⟩ := hc
      have hsub : s.filter (fun p => Nat.log 2 p = j) ⊆ primesIn (2 ^ j) := by
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hmem p hp.1
        have hb := B2Cons.N01.log_bounds (by omega : p ≠ 0) hp.2
        unfold primesIn
        rw [mem_filter, mem_Ico]
        refine ⟨⟨hb.1, ?_⟩, h3⟩
        rw [← pow_succ']
        exact hb.2
      calc ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), F p
          ≤ ∑ p ∈ primesIn (2 ^ j), F p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hF i)
        _ ≤ E := hyp j hc1 hc2
    · have hz : ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), F p = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hmem p hp.1
        have hb := B2Cons.N01.log_bounds (by omega : p ≠ 0) hp.2
        exfalso
        apply hc
        have hlt : (p : ℝ) < (2 : ℝ) ^ (j + 1) := by
          have : (p : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hb.2
          push_cast at this
          exact this
        have hge : (2 : ℝ) ^ j ≤ (p : ℝ) := by
          have : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hb.1
          push_cast at this
          exact this
        constructor
        · linarith
        · linarith [hPle p hp.1]
      rw [hz]
      exact hE
  have hsplit : ∑ p ∈ s, F p
      = ∑ j ∈ range (Nat.log 2 ⌊P1⌋₊ + 1), ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), F p := by
    refine (Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) ?_ F).symm
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hmem p hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right h2
  rw [hsplit]
  calc ∑ j ∈ range (Nat.log 2 ⌊P1⌋₊ + 1), ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), F p
      ≤ ∑ j ∈ range (Nat.log 2 ⌊P1⌋₊ + 1), E := Finset.sum_le_sum (fun j _ => hfib j)
    _ = ((Nat.log 2 ⌊P1⌋₊ : ℝ) + 1) * E := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

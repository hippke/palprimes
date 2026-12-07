import B3Level.Statements

namespace B3Level.Q02
open B3Level B3Block Finset

end B3Level.Q02

theorem B3Level.itemQ02 : B3Level.ItemQ02 := by
  classical
  intro Y Q w hw hwY
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ,
      R = (primesIn Q).filter (fun p : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ w) := ⟨_, rfl⟩
  have hmem : ∀ p, p ∈ R ↔ p ∈ primesIn Q ∧ ((p ^ 2 : ℕ) : ℤ) ∣ w := by
    intro p; rw [hR, Finset.mem_filter]
  have hsub : ((primesIn Q).image (fun p => p ^ 2)).filter (fun q : ℕ => (q : ℤ) ∣ w)
      ⊆ R.image (fun p => p ^ 2) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_image] at hq ⊢
    obtain ⟨⟨p, hp, rfl⟩, hd⟩ := hq
    exact ⟨p, (hmem p).2 ⟨hp, hd⟩, rfl⟩
  have hPrime : ∀ p ∈ R, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.1 ((hmem p).1 hp).1).2
  have hdvd : ∀ p ∈ R, p ∣ w.natAbs := by
    intro p hp
    have h1 : ((p : ℕ) : ℤ) ∣ w :=
      dvd_trans (by push_cast; exact dvd_pow_self (p : ℤ) two_ne_zero) ((hmem p).1 hp).2
    exact Int.natCast_dvd.1 h1
  have hprod : (∏ p ∈ R, p) ∣ w.natAbs := Finset.prod_primes_dvd _ (fun p hp => (hPrime p hp).prime) hdvd
  have hnz : w.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hw
  have h1 : (∏ p ∈ R, p) ≤ w.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hprod
  have h2 : 2 ^ R.card ≤ ∏ p ∈ R, p :=
    Finset.pow_card_le_prod R (fun p => p) 2 (fun p hp => (hPrime p hp).two_le)
  have h3 : w.natAbs ≤ Y := by
    have : ((w.natAbs : ℕ) : ℤ) ≤ (Y : ℤ) := by rw [Int.natCast_natAbs]; exact hwY
    exact_mod_cast this
  have h4 : 2 ^ R.card ≤ Y := h2.trans (h1.trans h3)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Nat.le_log_of_pow_le (by norm_num) h4))

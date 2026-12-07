import B2Cons.Statements

open Finset

namespace B2Cons.P01

/-- The map `h ↦ c h mod q` permutes any finite set `S ⊆ [0, q)` that it maps into itself, when `c` is a unit mod `q`. -/
lemma perm_sum (q c : ℕ) (hc : Nat.Coprime c q) (S : Finset ℕ) (hS : ∀ h ∈ S, h < q)
    (hmap : ∀ h ∈ S, c * h % q ∈ S) (F : ℕ → ℝ) :
    ∑ h ∈ S, F (c * h % q) = ∑ h ∈ S, F h := by
  have hinj : Set.InjOn (fun h => c * h % q) (S : Set ℕ) := by
    intro h1 hh1 h2 hh2 heq
    have hm : c * h1 ≡ c * h2 [MOD q] := heq
    have h12 : h1 ≡ h2 [MOD q] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hc) hm
    unfold Nat.ModEq at h12
    rw [Nat.mod_eq_of_lt (hS h1 hh1), Nat.mod_eq_of_lt (hS h2 hh2)] at h12
    exact h12
  have himg : S.image (fun h => c * h % q) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
      exact hmap h hh
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

end B2Cons.P01

theorem B2Cons.itemP01 : B2Cons.ItemP01 := by
  intro q f β G hq1 hq2 hG
  have per : ∀ (x : ℝ) (j : ℕ), G (x + j) = G x := by
    intro x j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show x + ((j + 1 : ℕ) : ℝ) = (x + (j : ℝ)) + 1 by push_cast; ring, hG, ih]
  have hc : Nat.Coprime (2 ^ f) q := Nat.Coprime.pow_left f hq2.symm
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ h : ℕ, G (2 ^ f * ((h : ℝ) / q + β)) = G (((2 ^ f * h % q : ℕ) : ℝ) / q + 2 ^ f * β) := by
    intro h
    have hd : (q : ℝ) * ((2 ^ f * h / q : ℕ) : ℝ) + ((2 ^ f * h % q : ℕ) : ℝ) = (2 : ℝ) ^ f * h := by
      have := Nat.div_add_mod (2 ^ f * h) q
      exact_mod_cast this
    rw [show (2 : ℝ) ^ f * ((h : ℝ) / q + β) = ((2 : ℝ) ^ f * h) / q + 2 ^ f * β by ring, ← hd]
    rw [show ((q : ℝ) * ((2 ^ f * h / q : ℕ) : ℝ) + ((2 ^ f * h % q : ℕ) : ℝ)) / q + 2 ^ f * β =
        ((2 ^ f * h % q : ℕ) : ℝ) / q + 2 ^ f * β + ((2 ^ f * h / q : ℕ) : ℝ) by
      rw [add_div, mul_div_cancel_left₀ _ hqR]; ring]
    exact per _ _
  constructor
  · have hmapR : ∀ h ∈ Palprimes.redRes q, 2 ^ f * h % q ∈ Palprimes.redRes q := by
      intro h hh
      simp only [Palprimes.redRes, Finset.mem_filter, Finset.mem_range] at hh ⊢
      have hcop : Nat.Coprime (2 ^ f * h) q := (Nat.coprime_mul_iff_left).2 ⟨hc, hh.2⟩
      exact ⟨Nat.mod_lt _ (by omega), (ZMod.coprime_mod_iff_coprime _ _).mpr hcop⟩
    have hlt : ∀ h ∈ Palprimes.redRes q, h < q := fun h hh => Finset.mem_range.1 (Finset.mem_filter.1 hh).1
    rw [Finset.sum_congr rfl fun h _ => key h]
    exact B2Cons.P01.perm_sum q (2 ^ f) hc (Palprimes.redRes q) hlt hmapR (fun x : ℕ => G ((x : ℝ) / q + 2 ^ f * β))
  · have hmapR : ∀ h ∈ range q, 2 ^ f * h % q ∈ range q := fun h _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    have hlt : ∀ h ∈ range q, h < q := fun h hh => Finset.mem_range.1 hh
    rw [Finset.sum_congr rfl fun h _ => key h]
    exact B2Cons.P01.perm_sum q (2 ^ f) hc (range q) hlt hmapR (fun x : ℕ => G ((x : ℝ) / q + 2 ^ f * β))

import B2Cons.Statements

namespace B2Cons.S03

open Finset

/-- The partner of `a`: `a ↦ a+1` for even `a`, `a ↦ a-1` for odd `a` (swaps the pairs `{0,1}`, `{2,3}`, …). -/
def g (a : ℕ) : ℕ := if a % 2 = 0 then a + 1 else a - 1

lemma g_inj : Function.Injective g := by
  intro a b h
  unfold g at h
  split_ifs at h <;> omega

lemma g_spec (a : ℕ) : (a % 2 = 0 ∧ g a = a + 1) ∨ (a % 2 ≠ 0 ∧ g a = a - 1) := by
  unfold g
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

lemma g_lt (m a : ℕ) (hm : 1 ≤ m) (ha : a < 2 ^ m) : g a < 2 ^ m := by
  obtain ⟨k, hk⟩ : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rw [hk] at ha ⊢
  unfold g
  split_ifs <;> omega

/-- Flip the first `a`-coordinate of an index to its partner. -/
def F (n m : ℕ) (hm : 1 ≤ m) (t : Idx n m) : Idx n m :=
  (t.1, (⟨g (t.2.1.1 : ℕ), g_lt m _ hm t.2.1.1.isLt⟩, t.2.1.2), t.2.2)

lemma F_inj (n m : ℕ) (hm : 1 ≤ m) : Function.Injective (F n m hm) := by
  rintro ⟨d, ⟨a, b⟩, c⟩ ⟨d', ⟨a', b'⟩, c'⟩ h
  simp only [F, Prod.mk.injEq] at h
  obtain ⟨rfl, ⟨h1, rfl⟩, rfl⟩ := h
  have h2 : (a : ℕ) = (a' : ℕ) := g_inj (Fin.mk.inj_iff.mp h1)
  have h3 : a = a' := Fin.ext h2
  subst h3
  rfl

/-- The partner flip changes the value by `±2` in the `a`-slot: `apVal` changes by `2 (g a - a)`. -/
lemma apVal_F (n m : ℕ) (hm : 1 ≤ m) (t : Idx n m) :
    apVal n m (F n m hm t) + 2 * (t.2.1.1 : ℕ) = apVal n m t + 2 * g (t.2.1.1 : ℕ) := by
  unfold apVal F
  dsimp only
  omega

end B2Cons.S03

open Finset in
theorem B2Cons.itemS03 : B2Cons.ItemS03 := by
  intro n m hm
  have hcard : (univ : Finset (Idx n m)).card = 2 ^ (n + 1) * (2 ^ m) ^ 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Idx,
      Palprimes.DigVec]
    ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Idx n m)))
    (fun t => 3 ∣ apVal n m t)
  have hinj : (univ.filter fun t : Idx n m => 3 ∣ apVal n m t).card ≤
      (univ.filter fun t : Idx n m => ¬ 3 ∣ apVal n m t).card := by
    apply Finset.card_le_card_of_injOn (B2Cons.S03.F n m hm)
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have := B2Cons.S03.apVal_F n m hm t
      have hg := B2Cons.S03.g_spec (t.2.1.1 : ℕ)
      omega
    · intro t _ t' _ h
      exact B2Cons.S03.F_inj n m hm h
  simp only [cnt, Nat.one_dvd, true_and]
  omega

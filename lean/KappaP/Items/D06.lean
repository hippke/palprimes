import KappaP.Statements

namespace KappaP.D06
open Finset

lemma d06_mem_dbox (j : ℕ) (B : ℕ → ℕ) (t : Fin j → ℕ) : t ∈ dbox j B ↔ ∀ i, t i < B i := by
  simp [dbox, Fintype.mem_piFinset]

lemma d06_conv2_eq_sum (X : ℕ) (a : ℕ → ℝ) (s : ℕ) :
    conv2 X a s = ∑ p ∈ (range X ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 + p.2 = s), a p.1 * a p.2 := by
  unfold conv2
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun i => (i, s - i)) (fun p => p.1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_product] at hi ⊢
    omega
  · intro p hp
    simp only [mem_filter, mem_range, mem_product] at hp ⊢
    omega
  · intro i _
    rfl
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    ext
    · rfl
    · simp only; omega
  · intro i _
    rfl

lemma d06_dval_add (j : ℕ) (c : ℕ → ℕ) (t t' : Fin j → ℕ) :
    dval j c (fun i => t i + t' i) = dval j c t + dval j c t' := by
  unfold dval
  simp only [add_mul, Finset.sum_add_distrib]

lemma d06_dlaw_vanish (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (hX : ∀ t ∈ dbox j B, dval j c t < X)
    (m : ℕ) (hm : X ≤ m) : dlaw j B c g m = 0 := by
  unfold dlaw
  apply Finset.sum_eq_zero
  intro t ht
  have h1 := hX t ht
  have hne : dval j c t ≠ m := by omega
  rw [if_neg hne]

lemma d06_conv2_of_vanish (X : ℕ) (a : ℕ → ℝ) (s : ℕ) (ha : ∀ m, X ≤ m → a m = 0) :
    conv2 X a s = ∑ i ∈ range (s + 1), a i * a (s - i) := by
  unfold conv2
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rfl
  · by_cases h1 : X ≤ i
    · rw [ha i h1, zero_mul]
    · rw [ha (s - i) (by omega), mul_zero]

lemma d06_core (s u v : ℕ) (a b : ℝ) :
    ∑ i ∈ range (s + 1), (if u = i then a else 0) * (if v = s - i then b else 0)
      = if u + v = s then a * b else 0 := by
  by_cases h : u + v = s
  · rw [if_pos h, Finset.sum_eq_single u]
    · have hv : v = s - u := by omega
      simp [hv]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hu
      have hmem : u ∈ range (s + 1) := Finset.mem_range.2 (by omega)
      exact absurd hmem hu
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hui : u = i
    · subst hui
      have hv : v ≠ s - u := by omega
      simp [hv]
    · simp [hui]

lemma d06_lhs (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (hX : ∀ t ∈ dbox j B, dval j c t < X) (s : ℕ) :
    conv2 X (dlaw j B c g) s = ∑ p ∈ dbox j B ×ˢ dbox j B,
      if dval j c p.1 + dval j c p.2 = s then (∏ i : Fin j, g i (p.1 i)) * ∏ i : Fin j, g i (p.2 i) else 0 := by
  rw [d06_conv2_of_vanish X (dlaw j B c g) s (fun m hm => d06_dlaw_vanish j X B c g hX m hm)]
  unfold dlaw
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_product]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  exact d06_core s (dval j c t) (dval j c t') (∏ i : Fin j, g i (t i)) (∏ i : Fin j, g i (t' i))

lemma d06_fibre (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (T : Fin j → ℕ) :
    ∑ p ∈ (dbox j B ×ˢ dbox j B).filter (fun p : (Fin j → ℕ) × (Fin j → ℕ) => (fun i => p.1 i + p.2 i) = T),
      (∏ i : Fin j, g i (p.1 i)) * ∏ i : Fin j, g i (p.2 i) = ∏ i : Fin j, conv2 (B i) (g i) (T i) := by
  have h1 : ∀ i : Fin j, conv2 (B i) (g i) (T i) =
      ∑ q ∈ (range (B i) ×ˢ range (B i)).filter (fun q : ℕ × ℕ => q.1 + q.2 = T i), g i q.1 * g i q.2 :=
    fun i => d06_conv2_eq_sum (B i) (g i) (T i)
  simp only [h1]
  rw [Finset.prod_univ_sum]
  simp only [Finset.prod_mul_distrib]
  apply Finset.sum_nbij' (fun p : (Fin j → ℕ) × (Fin j → ℕ) => fun i : Fin j => (p.1 i, p.2 i))
    (fun x : Fin j → ℕ × ℕ => ((fun i : Fin j => (x i).1), (fun i : Fin j => (x i).2)))
  · rintro ⟨t, t'⟩ hp
    obtain ⟨hdm, hT⟩ := Finset.mem_filter.1 hp
    obtain ⟨ht, ht'⟩ := Finset.mem_product.1 hdm
    have hT' : ∀ i, t i + t' i = T i := fun i => congrFun hT i
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨(d06_mem_dbox _ _ _).1 ht i, (d06_mem_dbox _ _ _).1 ht' i⟩, hT' i⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx' : ∀ i, (x i).1 < B i ∧ (x i).2 < B i ∧ (x i).1 + (x i).2 = T i := by
      intro i
      have h := hx i
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    rw [Finset.mem_filter, Finset.mem_product, d06_mem_dbox, d06_mem_dbox]
    refine ⟨⟨fun i => (hx' i).1, fun i => (hx' i).2.1⟩, ?_⟩
    funext i
    exact (hx' i).2.2
  · intro p _
    rfl
  · intro x _
    rfl
  · intro p _
    rfl

lemma d06_main (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (hX : ∀ t ∈ dbox j B, dval j c t < X) (s : ℕ) :
    conv2 X (dlaw j B c g) s = dlaw j (fun i => 2 * B i - 1) c (fun i => conv2 (B i) (g i)) s := by
  rw [d06_lhs j X B c g hX s]
  unfold dlaw
  try dsimp only
  have hmaps : ∀ p ∈ dbox j B ×ˢ dbox j B, (fun i => p.1 i + p.2 i) ∈ dbox j (fun i => 2 * B i - 1) := by
    rintro ⟨t, t'⟩ hp
    obtain ⟨ht, ht'⟩ := Finset.mem_product.1 hp
    rw [d06_mem_dbox]
    intro i
    have h1 : t i < B i := (d06_mem_dbox _ _ _).1 ht i
    have h2 : t' i < B i := (d06_mem_dbox _ _ _).1 ht' i
    show t i + t' i < 2 * B i - 1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : dval j c T = s
  · rw [if_pos hT, ← d06_fibre j B c g T]
    apply Finset.sum_congr rfl
    intro p hp
    have hp2 : (fun i => p.1 i + p.2 i) = T := (Finset.mem_filter.1 hp).2
    have hpv : dval j c p.1 + dval j c p.2 = s := by
      rw [← d06_dval_add, hp2]
      exact hT
    rw [if_pos hpv]
  · rw [if_neg hT]
    apply Finset.sum_eq_zero
    intro p hp
    have hp2 : (fun i => p.1 i + p.2 i) = T := (Finset.mem_filter.1 hp).2
    have hpv : dval j c p.1 + dval j c p.2 ≠ s := by
      rw [← d06_dval_add, hp2]
      exact hT
    rw [if_neg hpv]

end KappaP.D06

theorem KappaP.itemD06 : KappaP.ItemD06 := by
  unfold KappaP.ItemD06
  intro j X B c g hX s
  exact KappaP.D06.d06_main j X B c g hX s

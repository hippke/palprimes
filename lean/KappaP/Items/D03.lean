import KappaP.Statements

namespace KappaP.D03
open Finset

/-- Without additive relations the values of the digit vectors of the doubled box are distinct. -/
lemma inj_of_noRel (j : ℕ) (B c : ℕ → ℕ) (hN : NoRel j B c) (t T : Fin j → ℕ)
    (ht : t ∈ dbox j (fun i => 2 * B i - 1)) (hT : T ∈ dbox j (fun i => 2 * B i - 1))
    (h : dval j c t = dval j c T) : t = T := by
  simp only [dbox, Fintype.mem_piFinset, Finset.mem_range] at ht hT
  have hb : ∀ n (hn : n < j), t ⟨n, hn⟩ < 2 * B n - 1 ∧ T ⟨n, hn⟩ < 2 * B n - 1 :=
    fun n hn => ⟨ht ⟨n, hn⟩, hT ⟨n, hn⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℤ, ∀ i : Fin j, u i = (t i : ℤ) - (T i : ℤ) :=
    ⟨fun n => if hn : n < j then (t ⟨n, hn⟩ : ℤ) - (T ⟨n, hn⟩ : ℤ) else 0, fun i => by simp⟩
  have hbound : ∀ n < j, |u n| ≤ 2 * (B n : ℤ) - 2 := by
    intro n hn
    have hun : u n = (t ⟨n, hn⟩ : ℤ) - (T ⟨n, hn⟩ : ℤ) := hu ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := hb n hn
    rw [hun, abs_le]
    constructor <;> omega
  have hdv : ∀ v : Fin j → ℕ, (dval j c v : ℤ) = ∑ i : Fin j, (v i : ℤ) * (c i : ℤ) := by
    intro v
    simp [dval]
  have hz : ∑ i : Fin j, ((t i : ℤ) - (T i : ℤ)) * (c i : ℤ) = 0 := by
    have h' : (dval j c t : ℤ) = (dval j c T : ℤ) := by rw [h]
    have e1 := hdv t
    have e2 := hdv T
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hzero := hN u hbound (by
    calc ∑ n ∈ range j, u n * (c n : ℤ)
        = ∑ i : Fin j, u i * (c i : ℤ) :=
          (Fin.sum_univ_eq_sum_range (fun n => u n * (c n : ℤ)) j).symm
      _ = ∑ i : Fin j, ((t i : ℤ) - (T i : ℤ)) * (c i : ℤ) :=
          Finset.sum_congr rfl (fun i _ => by rw [hu i])
      _ = 0 := hz)
  funext i
  have hi := hzero i.1 i.2
  have hi' := hu i
  omega

/-- The sum of the squares of a digit law is at most the sum over digit vectors, when the values are distinct. -/
lemma sum_sq_dlaw_le (j : ℕ) (Bp c : ℕ → ℕ) (h : ℕ → ℕ → ℝ)
    (hinj : ∀ t ∈ dbox j Bp, ∀ T ∈ dbox j Bp, dval j c t = dval j c T → t = T) (S : Finset ℕ) :
    ∑ s ∈ S, (dlaw j Bp c h s) ^ 2 ≤ ∑ t ∈ dbox j Bp, (∏ i : Fin j, h i (t i)) ^ 2 := by
  have hpt : ∀ s, (dlaw j Bp c h s) ^ 2 =
      ∑ t ∈ dbox j Bp, if dval j c t = s then (∏ i : Fin j, h i (t i)) ^ 2 else 0 := by
    intro s
    by_cases hs : ∃ t ∈ dbox j Bp, dval j c t = s
    · obtain ⟨t0, ht0, hv0⟩ := hs
      have hL : dlaw j Bp c h s = ∏ i : Fin j, h i (t0 i) := by
        unfold dlaw
        rw [Finset.sum_eq_single t0]
        · rw [if_pos hv0]
        · intro t ht hne
          have hne' : dval j c t ≠ s := fun hv => hne (hinj t ht t0 ht0 (hv.trans hv0.symm))
          rw [if_neg hne']
        · intro hn
          exact absurd ht0 hn
      rw [hL, Finset.sum_eq_single t0]
      · rw [if_pos hv0]
      · intro t ht hne
        have hne' : dval j c t ≠ s := fun hv => hne (hinj t ht t0 ht0 (hv.trans hv0.symm))
        rw [if_neg hne']
      · intro hn
        exact absurd ht0 hn
    · have h0 : dlaw j Bp c h s = 0 := by
        unfold dlaw
        apply Finset.sum_eq_zero
        intro t ht
        exact if_neg (fun hv => hs ⟨t, ht, hv⟩)
      have h1 : ∑ t ∈ dbox j Bp, (if dval j c t = s then (∏ i : Fin j, h i (t i)) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero (fun t ht => if_neg (fun hv => hs ⟨t, ht, hv⟩))
      rw [h0, h1]
      norm_num
  calc ∑ s ∈ S, (dlaw j Bp c h s) ^ 2
      = ∑ s ∈ S, ∑ t ∈ dbox j Bp, if dval j c t = s then (∏ i : Fin j, h i (t i)) ^ 2 else 0 :=
        Finset.sum_congr rfl (fun s _ => hpt s)
    _ = ∑ t ∈ dbox j Bp, ∑ s ∈ S, if dval j c t = s then (∏ i : Fin j, h i (t i)) ^ 2 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ t ∈ dbox j Bp, (∏ i : Fin j, h i (t i)) ^ 2 := by
        apply Finset.sum_le_sum
        intro t _
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · positivity

/-- The sum of the squares of a product of digit weights is the product of the sums of squares. -/
lemma prod_sq_sum (j : ℕ) (Bp : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ t ∈ dbox j Bp, (∏ i : Fin j, G i (t i)) ^ 2 = ∏ i : Fin j, ∑ x ∈ range (Bp i), (G i x) ^ 2 := by
  unfold dbox
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_pow]

end KappaP.D03

open KappaP KappaP.D03 in
open Finset in
theorem KappaP.itemD03 : KappaP.ItemD03 := by
  intro hD06 j X B c g hX hNR
  have hinj : ∀ t ∈ dbox j (fun i => 2 * B i - 1), ∀ T ∈ dbox j (fun i => 2 * B i - 1),
      dval j c t = dval j c T → t = T :=
    fun t ht T hT h => KappaP.D03.inj_of_noRel j B c hNR t T ht hT h
  have h1 : KappaOmega2.mw4 X (dlaw j B c g) =
      ∑ s ∈ range (2 * X - 1), (conv2 X (dlaw j B c g) s) ^ 2 := rfl
  have h2 : ∑ s ∈ range (2 * X - 1), (conv2 X (dlaw j B c g) s) ^ 2 =
      ∑ s ∈ range (2 * X - 1), (dlaw j (fun i => 2 * B i - 1) c (fun i => conv2 (B i) (g i)) s) ^ 2 := by
    apply Finset.sum_congr rfl
    intro s _
    rw [hD06 j X B c g hX s]
  calc KappaOmega2.mw4 X (dlaw j B c g)
      = ∑ s ∈ range (2 * X - 1),
          (dlaw j (fun i => 2 * B i - 1) c (fun i => conv2 (B i) (g i)) s) ^ 2 := h1.trans h2
    _ ≤ ∑ t ∈ dbox j (fun i => 2 * B i - 1), (∏ i : Fin j, conv2 (B i) (g i) (t i)) ^ 2 :=
        KappaP.D03.sum_sq_dlaw_le j (fun i => 2 * B i - 1) c (fun i => conv2 (B i) (g i)) hinj
          (range (2 * X - 1))
    _ = ∏ i : Fin j, ∑ x ∈ range (2 * B i - 1), (conv2 (B i) (g i) x) ^ 2 :=
        KappaP.D03.prod_sq_sum j (fun i => 2 * B i - 1) (fun i => conv2 (B i) (g i))
    _ = ∏ i ∈ range j, KappaOmega2.mw4 (B i) (g i) := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => KappaOmega2.mw4 (B i) (g i)) j]
        rfl

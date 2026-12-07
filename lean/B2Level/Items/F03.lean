import B2Level.Statements

namespace B2Level.F03
open B2Level Finset

end B2Level.F03

open Finset in
theorem B2Level.itemF03 : B2Level.ItemF03 := by
  intro hF01 hF02 H N n μ T hnN hμ Qs β Td hQs hTd0 hTd
  classical
  have h01 : ∀ (q : ℕ) (w : ℤ) (β : ℝ), 1 ≤ q →
      ∑ h ∈ range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β)) =
        if (q : ℤ) ∣ w then (q : ℝ) * Real.cos (2 * Real.pi * (w : ℝ) * β) else 0 := hF01
  have h02 : ∀ (H N n : ℕ) (u : Fin n → ℤ), n ≤ N → u ∈ B3Block.box H n →
      |Wn N n u| ≤ (H : ℤ) * 2 ^ (2 * N + 1) := hF02
  -- mass
  have hmass : ∑ u ∈ B3Block.box H n, μ u = 1 := by
    have h := hμ.char 0
    simp [B3Block.dot, hμ.one] at h
    exact_mod_cast h
  -- cosine form of the transform
  have hcos : ∀ α : ℝ, T (ang N n α) =
      ∑ u ∈ B3Block.box H n, μ u * Real.cos (2 * Real.pi * (Wn N n u : ℝ) * α) := by
    intro α
    have hdot : ∀ u : Fin n → ℤ, B3Block.dot u (ang N n α) = 2 * Real.pi * (Wn N n u : ℝ) * α := by
      intro u
      unfold B3Block.dot ang Wn
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h := congrArg Complex.re (hμ.char (ang N n α))
    rw [Complex.re_sum, Complex.ofReal_re] at h
    simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
    simp only [hdot] at h
    exact h.symm
  -- per denominator q
  have hq : ∀ q ∈ Qs, ∑ h ∈ range q, T (ang N n ((h : ℝ) / q + β)) ≤
      ∑ u ∈ B3Block.box H n, μ u * (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) := by
    intro q hq'
    have hq1 : 1 ≤ q := hQs q hq'
    calc ∑ h ∈ range q, T (ang N n ((h : ℝ) / q + β))
        = ∑ h ∈ range q, ∑ u ∈ B3Block.box H n,
            μ u * Real.cos (2 * Real.pi * (Wn N n u : ℝ) * ((h : ℝ) / q + β)) :=
          Finset.sum_congr rfl (fun h _ => hcos _)
      _ = ∑ u ∈ B3Block.box H n, μ u *
            ∑ h ∈ range q, Real.cos (2 * Real.pi * (Wn N n u : ℝ) * ((h : ℝ) / q + β)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u ∈ B3Block.box H n, μ u * (if (q : ℤ) ∣ Wn N n u then
            (q : ℝ) * Real.cos (2 * Real.pi * (Wn N n u : ℝ) * β) else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [h01 q (Wn N n u) β hq1]
      _ ≤ ∑ u ∈ B3Block.box H n, μ u * (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hd : (q : ℤ) ∣ Wn N n u
          · rw [ite_eq_left hd, ite_eq_left hd]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (Nat.cast_nonneg q) (Real.cos_le_one _)) (hμ.nonneg u)
          · simp [hd]
  -- pointwise bound over the denominators
  have hpt : ∀ u ∈ B3Block.box H n,
      ∑ q ∈ Qs, (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0)
        ≤ (if Wn N n u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) + ((Qs.sup id : ℕ) : ℝ) * Td := by
    intro u hu
    have hWle := h02 H N n u hnN hu
    have hSTd : (0 : ℝ) ≤ ((Qs.sup id : ℕ) : ℝ) * Td := mul_nonneg (Nat.cast_nonneg _) hTd0
    by_cases hW : Wn N n u = 0
    · rw [ite_eq_left hW]
      have e : ∑ q ∈ Qs, (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) = ∑ q ∈ Qs, (q : ℝ) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hW]
        simp
      rw [e]
      linarith
    · rw [ite_eq_right hW, zero_add]
      have e1 : ∑ q ∈ Qs, (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0)
          = ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ Wn N n u), (q : ℝ) := by
        rw [Finset.sum_filter]
      rw [e1]
      calc ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ Wn N n u), (q : ℝ)
          ≤ ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ Wn N n u), ((Qs.sup id : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq'
            have hqS : q ≤ Qs.sup id := Finset.le_sup (f := id) (Finset.mem_filter.1 hq').1
            exact_mod_cast hqS
        _ = ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ Wn N n u)).card : ℝ) * ((Qs.sup id : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Td * ((Qs.sup id : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hTd _ hW hWle) (Nat.cast_nonneg _)
        _ = ((Qs.sup id : ℕ) : ℝ) * Td := mul_comm _ _
  -- the sum over u
  have hsum_le : ∑ q ∈ Qs, ∑ h ∈ range q, T (ang N n ((h : ℝ) / q + β)) ≤
      ∑ u ∈ B3Block.box H n, μ u * ((if Wn N n u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
        + ((Qs.sup id : ℕ) : ℝ) * Td) := by
    calc ∑ q ∈ Qs, ∑ h ∈ range q, T (ang N n ((h : ℝ) / q + β))
        ≤ ∑ q ∈ Qs, ∑ u ∈ B3Block.box H n,
            μ u * (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) := Finset.sum_le_sum hq
      _ = ∑ u ∈ B3Block.box H n, ∑ q ∈ Qs,
            μ u * (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) := Finset.sum_comm
      _ = ∑ u ∈ B3Block.box H n, μ u *
            ∑ q ∈ Qs, (if (q : ℤ) ∣ Wn N n u then (q : ℝ) else 0) :=
          Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ u ∈ B3Block.box H n, μ u * ((if Wn N n u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
          + ((Qs.sup id : ℕ) : ℝ) * Td) :=
          Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hμ.nonneg u))
  have hA : ∑ u ∈ B3Block.box H n, μ u * (if Wn N n u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
      = (∑ q ∈ Qs, (q : ℝ)) * ∑ u ∈ (B3Block.box H n).filter (fun u => Wn N n u = 0), μ u := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  calc _ ≤ _ := hsum_le
    _ = (∑ u ∈ B3Block.box H n, μ u * (if Wn N n u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0))
          + (∑ u ∈ B3Block.box H n, μ u) * (((Qs.sup id : ℕ) : ℝ) * Td) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun u _ => by ring)
    _ = (∑ q ∈ Qs, (q : ℝ)) * nuW H N n μ + ((Qs.sup id : ℕ) : ℝ) * Td := by
          unfold nuW
          rw [hA, hmass, one_mul]

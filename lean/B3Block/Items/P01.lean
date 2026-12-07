import B3Block.Statements

namespace B3Block.P01

open B3Block Finset

lemma cls_nonempty : ∀ {H n : ℕ} {m : Fin (H + 1) → ℕ}, m ∈ types H n → (cls n m).Nonempty
  | H, 0, m, hm => by
    unfold types at hm
    rw [Finset.mem_piAntidiag] at hm
    have hzero : ∀ k, m k = 0 := fun k =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hm.1.le)
    refine ⟨Fin.elim0, ?_⟩
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, hzero]
    intro k
    simp
  | H, n + 1, m, hm => by
    unfold types at hm
    rw [Finset.mem_piAntidiag] at hm
    have hsum_m : ∑ k : Fin (H + 1), m k = n + 1 := hm.1
    have hpos_ex : ∃ k₀ : Fin (H + 1), 0 < m k₀ := by
      by_contra h
      push Not at h
      have hsum : ∑ k : Fin (H + 1), m k = 0 :=
        Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (h k)
      omega
    rcases hpos_ex with ⟨k₀, hk₀⟩
    let m' : Fin (H + 1) → ℕ := fun k => if k = k₀ then m k₀ - 1 else m k
    have hm'_sum : ∑ k : Fin (H + 1), m' k = n := by
      have hsplit := Finset.add_sum_erase Finset.univ m (Finset.mem_univ k₀)
      have hsplit' := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ k₀)
      have herase : ∑ k ∈ Finset.univ.erase k₀, m' k = ∑ k ∈ Finset.univ.erase k₀, m k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [m', hne]
      have hk0' : m' k₀ = m k₀ - 1 := by simp [m']
      omega
    have hm'_mem : m' ∈ types H n := by
      unfold types
      rw [Finset.mem_piAntidiag]
      exact ⟨hm'_sum, fun _ _ => Finset.mem_univ _⟩
    rcases cls_nonempty hm'_mem with ⟨ζ', hζ'⟩
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hζ'
    refine ⟨Fin.cons k₀ ζ', ?_⟩
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, hζ' k]
    by_cases hk : k = k₀
    · subst hk; simp [m']; omega
    · simp [m', hk, Ne.symm hk]

lemma clsN_pos {H n : ℕ} {m : Fin (H + 1) → ℕ} (hm : m ∈ types H n) : 0 < clsN n m := by
  unfold clsN
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr (cls_nonempty hm))

def diffVec {H n : ℕ} (q : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))) : Fin n → ℤ :=
  fun j => ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ)

lemma diffVec_mem_box {H n : ℕ} (q : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))) :
    diffVec q ∈ box H n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, diffVec]
  intro j
  have h1 : (q.1 j : ℕ) ≤ H := Nat.lt_succ_iff.mp (q.1 j).isLt
  have h2 : (q.2 j : ℕ) ≤ H := Nat.lt_succ_iff.mp (q.2 j).isLt
  omega

lemma dot_diffVec {H n : ℕ} (q : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))) (x : Fin n → ℝ) :
    dot (diffVec q) x = (∑ j, ((q.1 j : ℕ) : ℝ) * x j) - ∑ j, ((q.2 j : ℕ) : ℝ) * x j := by
  simp only [dot, diffVec, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]

end B3Block.P01

theorem B3Block.itemP01 : B3Block.ItemP01 := by
  intro H n m hm
  have hNpos : 0 < clsN n m := P01.clsN_pos hm
  have hNne : (clsN n m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  refine
    { nonneg := fun v => by unfold typeMu clsN; positivity
      supp := fun v hv => ?_
      symm := fun v => ?_
      one := ?_
      char := fun x => ?_ }
  · unfold typeMu
    have hemp : (cls n m ×ˢ cls n m).filter (fun q => ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = v j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hq
      apply hv
      have heq : v = P01.diffVec q := funext fun j => (hq j).symm
      rw [heq]
      exact P01.diffVec_mem_box q
    simp [hemp]
  · unfold typeMu
    congr 1
    exact congrArg (Nat.cast (R := ℝ)) <|
      Finset.card_bij' (fun q _ => (q.2, q.1)) (fun q _ => (q.2, q.1))
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_product, Pi.neg_apply] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, fun j => by have := hq.2 j; omega⟩)
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_product, Pi.neg_apply] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, fun j => by have := hq.2 j; omega⟩)
        (fun q _ => by ext <;> rfl)
        (fun q _ => by ext <;> rfl)
  · unfold typeT typeS
    have hS0 : (clsN n m : ℂ)⁻¹ *
        ∑ ζ ∈ cls n m, Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * (0 : Fin n → ℝ) j : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((cls n m).card : ℂ) = (clsN n m : ℂ) := by simp [clsN]
      rw [hcard, inv_mul_cancel₀ hNne]
    rw [hS0]
    norm_num
  · let eFn : (Fin n → Fin (H + 1)) → ℂ :=
      fun ζ => Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I)
    let A : ℂ := ∑ ζ ∈ cls n m, eFn ζ
    have hfib :
        ∑ v ∈ box H n,
          ((((cls n m ×ˢ cls n m).filter fun q => P01.diffVec q = v).card : ℂ)) *
            Complex.exp ((dot v x : ℂ) * Complex.I) =
        ∑ q ∈ cls n m ×ˢ cls n m, Complex.exp ((dot (P01.diffVec q) x : ℂ) * Complex.I) := by
      calc
        ∑ v ∈ box H n,
            ((((cls n m ×ˢ cls n m).filter fun q => P01.diffVec q = v).card : ℂ)) *
              Complex.exp ((dot v x : ℂ) * Complex.I)
            = ∑ v ∈ box H n, ∑ _q ∈ (cls n m ×ˢ cls n m).filter (fun q => P01.diffVec q = v),
                Complex.exp ((dot v x : ℂ) * Complex.I) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ q ∈ cls n m ×ˢ cls n m, Complex.exp ((dot (P01.diffVec q) x : ℂ) * Complex.I) := by
              exact Finset.sum_fiberwise_of_maps_to' (fun q _ => P01.diffVec_mem_box q)
                (fun v => Complex.exp ((dot v x : ℂ) * Complex.I))
    have hprod :
        ∑ q ∈ cls n m ×ˢ cls n m, Complex.exp ((dot (P01.diffVec q) x : ℂ) * Complex.I) =
          A * starRingEnd ℂ A := by
      have hterm : ∀ q : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1)),
          Complex.exp ((dot (P01.diffVec q) x : ℂ) * Complex.I) =
            eFn q.1 * starRingEnd ℂ (eFn q.2) := by
        intro q
        dsimp [eFn]
        rw [P01.dot_diffVec, Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg, ← Complex.exp_conj]
        congr 2
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp_rw [hterm]
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, ← map_sum]
    have hLHS :
        ∑ v ∈ box H n, (typeMu n m v : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) =
          (clsN n m : ℂ)⁻¹ * A * (starRingEnd ℂ ((clsN n m : ℂ)⁻¹ * A)) := by
      have hrewrite :
          ∑ v ∈ box H n, (typeMu n m v : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) =
            ((clsN n m : ℂ) ^ 2)⁻¹ *
              ∑ v ∈ box H n,
                ((((cls n m ×ˢ cls n m).filter fun q => P01.diffVec q = v).card : ℂ)) *
                  Complex.exp ((dot v x : ℂ) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hfilt :
            ((cls n m ×ˢ cls n m).filter fun q => ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = v j) =
              (cls n m ×ˢ cls n m).filter fun q => P01.diffVec q = v := by
          ext q
          simp [P01.diffVec, funext_iff]
        unfold typeMu
        rw [hfilt]
        push_cast [div_eq_mul_inv]
        ring
      rw [hrewrite, hfib, hprod]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    have hRHS : (typeT n m x : ℂ) =
        ((clsN n m : ℂ)⁻¹ * A) * starRingEnd ℂ ((clsN n m : ℂ)⁻¹ * A) := by
      unfold typeT
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rfl
    rw [hLHS, hRHS]

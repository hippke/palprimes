import B3Block.Statements

namespace B3Block.N02
open B3Block Finset

private lemma cls_nonempty {H n : ℕ} (m : Fin (H + 1) → ℕ) (hm : ∑ k, m k = n) :
    (cls n m).Nonempty := by
  induction n generalizing m with
  | zero =>
    have hm0 : ∀ k, m k = 0 := fun k =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hm.le)
    refine ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩⟩
    simp [hm0 k]
  | succ n ih =>
    have hpos : ∃ k₀ : Fin (H + 1), 0 < m k₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ k : Fin (H + 1), m k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (h k)
      omega
    obtain ⟨k₀, hk₀⟩ := hpos
    let m' : Fin (H + 1) → ℕ := fun k => if k = k₀ then m k - 1 else m k
    have hm' : ∑ k, m' k = n := by
      have h1 : ∑ k, m' k = m' k₀ + ∑ k ∈ Finset.univ.erase k₀, m' k :=
        (Finset.add_sum_erase Finset.univ m' (Finset.mem_univ k₀)).symm
      have h2 : ∑ k, m k = m k₀ + ∑ k ∈ Finset.univ.erase k₀, m k :=
        (Finset.add_sum_erase Finset.univ m (Finset.mem_univ k₀)).symm
      have h3 : ∑ k ∈ Finset.univ.erase k₀, m' k = ∑ k ∈ Finset.univ.erase k₀, m k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [m', hne]
      rw [h1, h3]
      have hk0' : m' k₀ = m k₀ - 1 := by simp [m']
      rw [hk0']
      omega
    obtain ⟨ζ', hζ'⟩ := ih m' hm'
    have hζ'_mem := (Finset.mem_filter.mp hζ').2
    let ζ : Fin (n + 1) → Fin (H + 1) := Fin.cases k₀ ζ'
    refine ⟨ζ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩⟩
    have hcard : (Finset.univ.filter fun j : Fin (n + 1) => ζ j = k).card =
        (if k₀ = k then 1 else 0) + (Finset.univ.filter fun j : Fin n => ζ' j = k).card := by
      simp_rw [Finset.card_filter, Fin.sum_univ_succ]
      rfl
    rw [hcard, hζ'_mem k]
    dsimp [m']
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceIte]
      omega
    · have hk' : k₀ ≠ k := Ne.symm hk
      simp [hk, hk']

private lemma typeS_single_coord (hT05 : ItemT05) {H n : ℕ} (hn : 0 < n) (m : Fin (H + 1) → ℕ)
    (hm : m ∈ types H n) (j₀ : Fin n) (x : Fin n → ℝ) (hx : ∀ j, j ≠ j₀ → x j = 0) :
    typeS n m x = ∑ k : Fin (H + 1), ((m k : ℂ) / (n : ℂ)) *
      Complex.exp ((((k : ℕ) : ℝ) * x j₀ : ℝ) * Complex.I) := by
  have hm_sum : ∑ k : Fin (H + 1), m k = n := by
    unfold types at hm
    exact (Finset.mem_piAntidiag.mp hm).1
  have hne : (cls n m).Nonempty := cls_nonempty m hm_sum
  have hcard_pos : 0 < (cls n m).card := hne.card_pos
  have hclsN_ne : (clsN n m : ℂ) ≠ 0 := by
    unfold clsN
    exact Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold typeS
  have harg : ∀ ζ : Fin n → Fin (H + 1),
      Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((ζ j₀ : ℕ) : ℝ) * x j₀ : ℝ) * Complex.I) := by
    intro ζ
    congr 3
    exact Finset.sum_eq_single j₀ (fun j _ hj => by rw [hx j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ j₀) h)
  have hsum_eq : ∑ ζ ∈ cls n m, Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) =
      ∑ ζ ∈ cls n m, Complex.exp ((((ζ j₀ : ℕ) : ℝ) * x j₀ : ℝ) * Complex.I) :=
    Finset.sum_congr rfl fun ζ _ => harg ζ
  rw [hsum_eq, Finset.mul_sum]
  rw [← Finset.sum_fiberwise' (cls n m) (fun ζ => ζ j₀)
    (fun k => (clsN n m : ℂ)⁻¹ * Complex.exp ((((k : ℕ) : ℝ) * x j₀ : ℝ) * Complex.I))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have ht := hT05 H n m j₀ k hm
  have htC : (n : ℂ) * (((cls n m).filter fun ζ => ζ j₀ = k).card : ℂ) =
      (m k : ℂ) * (clsN n m : ℂ) := by
    unfold clsN
    exact_mod_cast ht
  rw [mul_comm _ (clsN n m : ℂ)⁻¹, ← div_eq_inv_mul, div_eq_div_iff hclsN_ne hn_ne, mul_comm _ (n : ℂ), htC, mul_comm]

private lemma tile_factor (y : ℝ) :
    (27 : ℂ) / (200 : ℂ) + (146 : ℂ) / (200 : ℂ) * Complex.exp ((y : ℂ) * Complex.I) +
      (27 : ℂ) / (200 : ℂ) * Complex.exp ((2 : ℂ) * (y : ℂ) * Complex.I) =
    Complex.exp ((y : ℂ) * Complex.I) * ((1 - 27 / 100 * (1 - Real.cos y) : ℝ) : ℂ) := by
  have hcos : ((Real.cos y : ℝ) : ℂ) =
      (Complex.exp ((y : ℂ) * Complex.I) + Complex.exp (-(y : ℂ) * Complex.I)) / 2 := by
    have hneg : -(y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I y, Complex.exp_ofReal_mul_I (-y), Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp2 : Complex.exp ((2 : ℂ) * (y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    exact congrArg Complex.exp (by ring)
  have hexp_neg : Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : (y : ℂ) * Complex.I + -(y : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  rw [hcos, hexp2]
  linear_combination -((27 : ℂ) / (200 : ℂ)) * hexp_neg

end B3Block.N02

theorem B3Block.itemN02 : B3Block.ItemN02 := by
  intro hT05 x j₀ hx
  have hmem : tileM ∈ types 2 200 := by
    unfold types
    rw [Finset.mem_piAntidiag, Fin.sum_univ_three]
    exact ⟨rfl, fun _ _ => Finset.mem_univ _⟩
  have hS := B3Block.N02.typeS_single_coord hT05 (by decide : 0 < 200) tileM hmem j₀ x hx
  unfold typeT
  rw [hS, Fin.sum_univ_three]
  have h0 : tileM 0 = 27 := rfl
  have h1 : tileM 1 = 146 := rfl
  have h2 : tileM 2 = 27 := rfl
  rw [h0, h1, h2]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    Fin.val_one, Nat.cast_one, one_mul, Fin.val_two, Nat.cast_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [B3Block.N02.tile_factor (x j₀), norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

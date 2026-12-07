import B3Level.Statements
import Palprimes.ExpSum.Collision

namespace B3Level.B01
open B3Level B3Block Finset

private lemma sum_cos_grid (H K : ℕ) (v : Fin K → ℤ) (hv : v ∈ B3Block.box H K) :
    (∑ h : Fin K → Fin (2 * H + 1),
      Real.cos (∑ j : Fin K, (v j : ℝ) * (2 * Real.pi * ((h j : ℕ) : ℝ) / ((2 * H + 1 : ℕ) : ℝ)))) =
      if v = 0 then ((2 * H + 1 : ℕ) : ℝ) ^ K else 0 := by
  set R : ℕ := 2 * H + 1
  have hR : 0 < R := by omega
  have hcos : ∀ h : Fin K → Fin R,
      Real.cos (∑ j : Fin K, (v j : ℝ) * (2 * Real.pi * ((h j : ℕ) : ℝ) / (R : ℝ))) =
        (Palprimes.ee (∑ j : Fin K, (v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ))).re := by
    intro h
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 1
    unfold Palprimes.ee
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hcos, ← Complex.re_sum]
  have hsum_ee :
      (∑ h : Fin K → Fin R, Palprimes.ee (∑ j : Fin K, (v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ))) =
        ∏ j : Fin K, if (R : ℤ) ∣ v j then (R : ℂ) else 0 := by
    have hprod : ∀ h : Fin K → Fin R,
        Palprimes.ee (∑ j : Fin K, (v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ)) =
          ∏ j : Fin K, Palprimes.ee ((v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ)) :=
      fun h => Palprimes.ee_sum Finset.univ _
    simp_rw [hprod]
    symm
    calc
      (∏ j : Fin K, if (R : ℤ) ∣ v j then (R : ℂ) else 0)
        = ∏ j : Fin K, ∑ k ∈ (Finset.univ : Finset (Fin R)),
            Palprimes.ee ((v j : ℝ) * ((k : ℕ) : ℝ) / (R : ℝ)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [Fin.sum_univ_eq_sum_range (fun k => Palprimes.ee ((v j : ℝ) * (k : ℝ) / (R : ℝ))) R]
          exact (Palprimes.sum_ee_root R hR (v j)).symm
      _ = ∑ h ∈ Fintype.piFinset (fun _ : Fin K => (Finset.univ : Finset (Fin R))),
            ∏ j : Fin K, Palprimes.ee ((v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ)) :=
          Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset (Fin R)))
            (fun j k => Palprimes.ee ((v j : ℝ) * ((k : ℕ) : ℝ) / (R : ℝ)))
      _ = ∑ h : Fin K → Fin R, ∏ j : Fin K, Palprimes.ee ((v j : ℝ) * ((h j : ℕ) : ℝ) / (R : ℝ)) := by
          rw [Fintype.piFinset_univ]
  rw [hsum_ee]
  split_ifs with hv0
  · simp only [hv0, Pi.zero_apply, dvd_zero, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_pow, Complex.natCast_re, Nat.cast_pow]
  · have hex : ∃ j : Fin K, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    rcases hex with ⟨j, hj⟩
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hv
    have hmem := hv j
    have habs : |v j| < (R : ℤ) := by
      have : (R : ℤ) = 2 * (H : ℤ) + 1 := by omega
      rw [abs_lt]
      omega
    have hndvd : ¬ ((R : ℤ) ∣ v j) := fun hdvd =>
      hj (Int.eq_zero_of_abs_lt_dvd hdvd habs)
    have hzero : (∏ i : Fin K, if (R : ℤ) ∣ v i then (R : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hndvd])
    simp [hzero]

end B3Level.B01

theorem B3Level.itemB01 : B3Level.ItemB01 := by
  intro H K μ hμ
  set R : ℕ := 2 * H + 1
  have hRpos : (0 : ℝ) < (R : ℝ) ^ K := by positivity
  let x : (Fin K → Fin R) → (Fin K → ℝ) :=
    fun h j => 2 * Real.pi * ((h j : ℕ) : ℝ) / (R : ℝ)
  have hmajor_sum :
      (∑ h : Fin K → Fin R, ∏ j : Fin K, B3Block.digitF (x h j)) ≤
        ∑ h : Fin K → Fin R, ∑ v ∈ B3Block.box H K, μ v * Real.cos (∑ j : Fin K, (v j : ℝ) * x h j) :=
    Finset.sum_le_sum fun h _ => hμ.major (x h)
  have hrhs :
      (∑ h : Fin K → Fin R, ∑ v ∈ B3Block.box H K, μ v * Real.cos (∑ j : Fin K, (v j : ℝ) * x h j)) =
        μ 0 * (R : ℝ) ^ K := by
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ B3Block.box H K,
        (∑ h : Fin K → Fin R, μ v * Real.cos (∑ j : Fin K, (v j : ℝ) * x h j)) =
          if v = 0 then μ 0 * (R : ℝ) ^ K else 0 := by
      intro v hv
      rw [← Finset.mul_sum]
      have hcos := B3Level.B01.sum_cos_grid H K v hv
      change (∑ h : Fin K → Fin R,
        Real.cos (∑ j : Fin K, (v j : ℝ) * (2 * Real.pi * ((h j : ℕ) : ℝ) / (R : ℝ)))) =
        if v = 0 then (R : ℝ) ^ K else 0 at hcos
      simp only [x]
      rw [hcos]
      split_ifs with hv0 <;> simp [hv0]
    rw [Finset.sum_congr rfl hterm]
    have h0mem : (0 : Fin K → ℤ) ∈ B3Block.box H K := by
      simp [B3Block.box]
    rw [Finset.sum_eq_single (0 : Fin K → ℤ)]
    · simp
    · intro v _ hv0
      simp [hv0]
    · intro h0
      exact absurd h0mem h0
  have hlhs : (1 : ℝ) ≤ ∑ h : Fin K → Fin R, ∏ j : Fin K, B3Block.digitF (x h j) := by
    let h0 : Fin K → Fin R := fun _ => ⟨0, by omega⟩
    have h0val : (∏ j : Fin K, B3Block.digitF (x h0 j)) = 1 := by
      have h0x : ∀ j : Fin K, B3Block.digitF (x h0 j) = 1 := by
        intro j
        simp [x, h0, B3Block.digitF]
        norm_num
      simp [h0x]
    calc
      (1 : ℝ) = ∏ j : Fin K, B3Block.digitF (x h0 j) := h0val.symm
      _ ≤ ∑ h : Fin K → Fin R, ∏ j : Fin K, B3Block.digitF (x h j) :=
        Finset.single_le_sum (f := fun h : Fin K → Fin R => ∏ j : Fin K, B3Block.digitF (x h j))
          (fun h _ => Finset.prod_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ h0)
  have hprod_pos : 0 < μ 0 * (R : ℝ) ^ K := by linarith
  exact pos_of_mul_pos_left hprod_pos hRpos.le

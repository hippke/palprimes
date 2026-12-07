import B3Block.SkelCarry
import B3Block.SkelNear
import B3Block.SkelPoly

/-! # The skeleton: `AllItems → MainTheorem1` (BT sections 7, 8.7, 9.1) -/

set_option linter.style.longLine false
set_option exponentiation.threshold 2000

open Finset

namespace B3Block

/-! ### The parameters -/

lemma th_log (I : AllItems) {e : ℝ} (he : 0 ≤ e) : -(749 / 1000) ≤ Real.log (q0 * Real.exp e) := by
  rw [Real.log_mul q0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have := Real.log_le_log (Real.exp_pos _) I.K10.1
  rw [Real.log_exp] at this
  linarith

lemma nine (g : Fin 9 → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

lemma penW_le (m : Fin 9 → ℕ) : penW m ≤ ∑ k, phiW k * m k := by
  have h : ((min (m 0 + m 1) (m 7 + m 8) : ℕ) : ℝ) ≤ (m 7 : ℝ) + m 8 := by exact_mod_cast min_le_right _ _
  have e : ∑ k, phiW k * m k = 12 / 5 * ((m 7 : ℝ) + m 8) := by
    rw [nine]
    have e0 : phiW 0 = 0 := rfl
    have e1 : phiW 1 = 0 := rfl
    have e2 : phiW 2 = 0 := rfl
    have e3 : phiW 3 = 0 := rfl
    have e4 : phiW 4 = 0 := rfl
    have e5 : phiW 5 = 0 := rfl
    have e6 : phiW 6 = 0 := rfl
    have e7 : phiW 7 = 12 / 5 := rfl
    have e8 : phiW 8 = 12 / 5 := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; ring
  rw [e]; unfold penW; linarith

lemma penW_ub (n : ℕ) (m : Fin 9 → ℕ) (hm : m ∈ types 8 n) : penW m ≤ 6 / 5 * n := by
  have hs := sum_of_mem_types hm
  have hs' : (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 : ℝ) = n := by
    rw [← hs]; push_cast; exact (nine fun k => (m k : ℝ)).symm
  have hn : 2 * min (m 0 + m 1) (m 7 + m 8) ≤ m 0 + m 1 + m 7 + m 8 := by omega
  have hn' : 2 * ((min (m 0 + m 1) (m 7 + m 8) : ℕ) : ℝ) ≤ m 0 + m 1 + m 7 + m 8 := by exact_mod_cast hn
  have : (0 : ℝ) ≤ m 2 + m 3 + m 4 + m 5 + m 6 := by positivity
  unfold penW; linarith

lemma farDataW (I : AllItems) :
    FarData 8 digitF phiW penW thW (1 / 25000) (749 / 1000) (6 / 5) 4 where
  f0 := fun _ => abs_nonneg _
  th := th_pos
  eta := by norm_num
  h0 := by norm_num
  hth := th_log I (by norm_num)
  poly := polyW I
  pen0 := fun m => by unfold penW; positivity
  penle := penW_le
  Ph0 := by norm_num
  penub := penW_ub
  pencen := fun n => by
    have h0 : (Pi.single 4 n : Fin 9 → ℕ) 0 = 0 := rfl
    have h1 : (Pi.single 4 n : Fin 9 → ℕ) 1 = 0 := rfl
    unfold penW
    change 12 / 5 * ((min ((Pi.single 4 n : Fin 9 → ℕ) 0 + (Pi.single 4 n : Fin 9 → ℕ) 1) _ : ℕ) : ℝ) = 0
    rw [h0, h1]; simp

/-! ### Size of `K` -/

/-- All facts about the sub-blocks that the gluing needs. -/
structure Cut {R : ℕ} (κ : Fin R → ℕ) (k : ℕ) : Prop where
  big : 10 ^ 147 ≤ k
  lo : ∀ i, k ≤ κ i
  hi : ∀ i, κ i ≤ k + 1
  R1 : R ≤ k + 2
  sq : k * k ≤ ∑ i, κ i

lemma exists_cut (I : AllItems) (K : ℕ) (hK : 10 ^ 294 ≤ K) :
    ∃ (R : ℕ) (κ : Fin R → ℕ) (k : ℕ), K = ∑ i, κ i ∧ Cut κ k := by
  obtain ⟨R, κ, hs, hb, -, hR2⟩ := I.K01 K (le_trans Nat.one_le_two_pow (le_trans (by norm_num : 2 ^ 0 ≤ 10 ^ 294) hK))
  refine ⟨R, κ, K.sqrt, hs, ⟨?_, fun i => (hb i).1, fun i => (hb i).2, hR2, ?_⟩⟩
  · rw [Nat.le_sqrt]
    exact le_trans (by norm_num) hK
  · rw [← hs]; exact Nat.sqrt_le K

section glue
variable {R : ℕ} {κ : Fin R → ℕ} {k : ℕ}

lemma Cut.kreal (C : Cut κ k) : (10 : ℝ) ^ 147 ≤ k := by exact_mod_cast C.big

lemma Cut.two_le (C : Cut κ k) (i : Fin R) : 2 ≤ κ i :=
  le_trans (le_trans (by norm_num) C.big) (C.lo i)

lemma Cut.sqr (C : Cut κ k) : (k : ℝ) ^ 2 ≤ ((∑ i, κ i : ℕ) : ℝ) := by
  rw [pow_two]; exact_mod_cast C.sq

/-- BT Lemma 4. -/
lemma Cut.farTot (C : Cut κ k) (I : AllItems) {pen : (Fin 9 → ℕ) → ℝ} {θ : ℝ} (hθ : q0 ≤ θ)
    (hpen : ∀ m : Fin 9 → ℕ, m 0 = 0 ∧ m 1 = 0 ∧ m 7 = 0 ∧ m 8 = 0 → pen m = 0) :
    1 ≤ farTot (H := 8) pen θ κ := by
  refine one_le_farTot I (lt_of_lt_of_le q0_pos hθ) κ fun i => ?_
  obtain ⟨m, hm, hz, h5⟩ := I.K02 (κ i)
  refine ⟨m, hm, ?_⟩
  have h3 := I.K03 (κ i) (le_trans (le_trans (by norm_num) C.big) (C.lo i))
  have hN : Neff pen (κ i) m = clsN (H := 8) (κ i) m := by unfold Neff; rw [hpen m hz]; simp
  have hc := clsN_pos I hm
  rw [hN]
  have hp : (0 : ℝ) < ((κ i : ℝ) + 1) ^ 4 := by positivity
  have hq : 0 < q0 ^ κ i := pow_pos q0_pos _
  have h6 : ((κ i : ℝ) + 1) ^ 4 ≤ (clsN (H := 8) (κ i) m * q0 ^ κ i) * ((κ i : ℝ) + 1) ^ 4 := by
    calc _ ≤ _ := h3
      _ = 5 ^ κ i * q0 ^ κ i := mul_pow _ _ _
      _ ≤ clsN (H := 8) (κ i) m * ((κ i : ℝ) + 1) ^ 4 * q0 ^ κ i := mul_le_mul_of_nonneg_right h5 hq.le
      _ = _ := by ring
  have h7 : 1 ≤ clsN (H := 8) (κ i) m * q0 ^ κ i := by
    by_contra hlt
    push Not at hlt
    nlinarith
  exact h7.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0_pos.le hθ _) hc.le)

lemma dlt_ge (I : AllItems) : (16 : ℝ) / 10 ^ 132 / 509440 ≤ dlt := by
  have h := eta0_ge I
  have h2 : ((4 : ℝ) / 10 ^ 66) ^ 2 ≤ eta0 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h3 : ((4 : ℝ) / 10 ^ 66) ^ 2 = 16 / 10 ^ 132 := by norm_num
  unfold dlt
  rw [← h3]
  exact div_le_div_of_nonneg_right h2 (by norm_num)

/-- BT 7.3: the exponent in case 3. -/
lemma Cut.exponent (C : Cut κ k) (I : AllItems) :
    Real.log 50000 ≤ 3 / 5 * dlt * (1 / 25000) / (749 / 1000 + 1 / 25000) * ((∑ i, κ i : ℕ) : ℝ)
        - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 8) - (Real.log (((8 : ℕ) : ℝ) + 1) + 6 / 5) * ((k : ℝ) + 1) := by
  have hk := C.kreal
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h6 := I.K06 k hk
  have hl0 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog : ∑ i, Real.log (((κ i : ℝ) + 1) ^ 8) ≤ 8 * ((k : ℝ) + 2) * Real.log (k + 2) := by
    calc _ ≤ ∑ _i : Fin R, 8 * Real.log ((k : ℝ) + 2) := Finset.sum_le_sum fun i _ => by
          rw [Real.log_pow]
          push_cast
          have : (κ i : ℝ) ≤ k + 1 := by exact_mod_cast C.hi i
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
      _ = R * (8 * Real.log ((k : ℝ) + 2)) := by simp
      _ ≤ ((k : ℝ) + 2) * (8 * Real.log ((k : ℝ) + 2)) := by
          have : (R : ℝ) ≤ k + 2 := by exact_mod_cast C.R1
          gcongr
      _ = _ := by ring
  have hc : (1 : ℝ) / 10 ^ 142 ≤ 3 / 5 * dlt * (1 / 25000) / (749 / 1000 + 1 / 25000) := by
    have := dlt_ge I
    calc (1 : ℝ) / 10 ^ 142 ≤ 3 / 5 * ((16 : ℝ) / 10 ^ 132 / 509440) * (1 / 25000) / (749 / 1000 + 1 / 25000) := by norm_num
      _ ≤ _ := by gcongr
  have hcK : 1 / 10 ^ 142 * (k : ℝ) ^ 2 ≤
      3 / 5 * dlt * (1 / 25000) / (749 / 1000 + 1 / 25000) * ((∑ i, κ i : ℕ) : ℝ) :=
    mul_le_mul hc C.sqr (by positivity) (le_trans (by positivity) hc)
  have h9 : ((8 : ℕ) : ℝ) + 1 = 9 := by norm_num
  rw [h9]
  linarith

lemma Cut.dltK (C : Cut κ k) (I : AllItems) : 1 / 2 ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) := by
  calc (1 : ℝ) / 2 ≤ (16 : ℝ) / 10 ^ 132 / 509440 * ((10 : ℝ) ^ 147) ^ 2 := by norm_num
    _ ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) := by
        refine mul_le_mul (dlt_ge I) (le_trans ?_ C.sqr) (by positivity) (le_trans (by positivity) (dlt_ge I))
        exact pow_le_pow_left₀ (by positivity) C.kreal 2

/-- BT 8.7: the polynomial factors. -/
lemma Cut.poly (C : Cut κ k) (I : AllItems) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, n ≤ k + 1 → g n ≤ 1200 * ((k : ℝ) + 2) ^ 17) :
    ∏ i, g (κ i) ≤ Real.exp (1 / 10 ^ 6) ^ (∑ i, κ i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => hg0 _) fun i _ => ?_
  rw [← Real.exp_natCast_mul]
  refine (hg _ (C.hi i)).trans ((I.K07 k C.kreal).trans (Real.exp_le_exp.2 ?_))
  have : (k : ℝ) ≤ κ i := by exact_mod_cast C.lo i
  linarith

lemma near_K (I : AllItems) (K : ℕ) (h200 : 200 ∣ K) (hK : 1 ≤ K) :
    ∃ (μ : (Fin K → ℤ) → ℝ) (T : (Fin K → ℝ) → ℝ), IsPair 2 K μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ q0 ^ K ∧
      ∀ x, Sx x ≤ dlt * (K : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 200 := ⟨_, rfl⟩
  rw [← hb] at h200
  obtain ⟨n, rfl⟩ := h200
  have e : b * n = ∑ _i : Fin n, b := by simp [mul_comm]
  rw [e]
  exact near I n b hb (Nat.pos_of_mul_pos_left (by omega : 0 < b * n))

/-- BT section 7: the glued law is a block. -/
lemma glue (C : Cut κ k) (I : AllItems) {φ : Fin 9 → ℝ} {pen : (Fin 9 → ℕ) → ℝ} {θ₁ : ℝ}
    (P : FarData 8 digitF φ pen θ₁ (1 / 25000) (749 / 1000) (6 / 5) 4)
    (hW : 1 ≤ B3Block.farTot (H := 8) pen (θ₁ * Real.exp (1 / 25000)) κ)
    {μ : (Fin (∑ i, κ i) → ℤ) → ℝ} {T : (Fin (∑ i, κ i) → ℝ) → ℝ} (hp : IsPair 2 (∑ i, κ i) μ T) (hT0 : ∀ x, 0 ≤ T x)
    (hT : ∀ x, Sx x ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x) :
    IsBlock digitF 8 (∑ i, κ i) fun v =>
      (1 - 1 / 50000) * μ v + 1 / 50000 * farMu (H := 8) pen (θ₁ * Real.exp (1 / 25000)) κ v := by
  have hθ : 0 < θ₁ * Real.exp (1 / 25000) := mul_pos P.th (Real.exp_pos _)
  have hfar := far_pair I hθ hW
  have hpair := pair_mix2 I (α := 1 / 50000) (by norm_num) (by norm_num) (I.P06 2 8 _ _ _ (by norm_num) hp) hfar
  refine (I.P08 8 _ _ _ hpair).2 digitF fun x => ?_
  set Tf := farT (H := 8) pen (θ₁ * Real.exp (1 / 25000)) κ x with hTf
  have hTf0 : 0 ≤ Tf := farT_nonneg I hθ hW x
  have hT0x := hT0 x
  have hF0 : 0 ≤ Fprod digitF x := Finset.prod_nonneg fun j _ => abs_nonneg _
  have hsj : ∀ j, 0 ≤ 1 - Real.cos (x j) := fun j => by linarith [Real.cos_le_one (x j)]
  have hS0 : 0 ≤ Sx x := Finset.sum_nonneg fun j _ => hsj j
  have hfle : ∀ j, digitF (x j) ≤ Real.exp (-(3 / 5) * (1 - Real.cos (x j))) := fun j => I.K04 (x j)
  have hFexp : Fprod digitF x ≤ Real.exp (-(3 / 5) * Sx x) := by
    unfold Fprod Sx
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hfle j
  have hF1 : Fprod digitF x ≤ 1 := hFexp.trans (Real.exp_le_one_iff.2 (by linarith))
  rcases le_or_gt (Sx x) (dlt * ((∑ i, κ i : ℕ) : ℝ)) with hS | hS
  · have hTx := hT x hS
    rcases le_total (Sx x) (1 / 2) with h1 | h1
    · have hF7 := I.K05 _ x h1
      have hn := farT_near_one I hθ hW C.two_le x
      rw [← hTf] at hn
      push_cast at hn
      have he : 1 + Sx x / 80 ≤ Real.exp (Sx x / 80) := by linarith [Real.add_one_le_exp (Sx x / 80)]
      have hTx' : Fprod digitF x * (1 + Sx x / 80) ≤ T x := (mul_le_mul_of_nonneg_left he hF0).trans hTx
      have hFS : 7 / 10 * Sx x ≤ Fprod digitF x * Sx x := mul_le_mul_of_nonneg_right (by linarith) hS0
      nlinarith
    · have he : 1 + 1 / 160 ≤ Real.exp (Sx x / 80) := by linarith [Real.add_one_le_exp (Sx x / 80)]
      have hTx' : Fprod digitF x * (1 + 1 / 160) ≤ T x := (mul_le_mul_of_nonneg_left he hF0).trans hTx
      nlinarith
  · rcases hF0.eq_or_lt with hF | hF
    · rw [← hF]
      have h1 : 0 ≤ (1 - 1 / 50000) * T x := mul_nonneg (by norm_num) hT0x
      have h2 : 0 ≤ 1 / 50000 * Tf := mul_nonneg (by norm_num) hTf0
      linarith
    · have hlogF : 3 / 5 * dlt * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod digitF x) := by
        have := Real.log_le_log hF hFexp
        rw [Real.log_exp] at this
        nlinarith
      have hd0 : 0 ≤ 3 / 5 * dlt := by
        have : 0 ≤ dlt := le_trans (by positivity) (dlt_ge I)
        linarith
      have hlow := far_lower I P κ ((k : ℝ) + 1) (by positivity) (fun i => by exact_mod_cast C.hi i) hW (3 / 5 * dlt) hd0
        x hF hlogF
      rw [← hTf] at hlow
      have h5 : (50000 : ℝ) ≤ Real.exp (3 / 5 * dlt * (1 / 25000) / (749 / 1000 + 1 / 25000) * ((∑ i, κ i : ℕ) : ℝ)
          - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 8) - (Real.log (((8 : ℕ) : ℝ) + 1) + 6 / 5) * ((k : ℝ) + 1)) := by
        calc (50000 : ℝ) = Real.exp (Real.log 50000) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (C.exponent I)
      have h6 : Fprod digitF x * 50000 ≤ Tf := (mul_le_mul_of_nonneg_left h5 hF0).trans hlow
      have h1 : 0 ≤ (1 - 1 / 50000) * T x := mul_nonneg (by norm_num) hT0x
      linarith

end glue

/-- The final rate: `(1-α) q₀^K + α θ^K E^K ≤ (3^(-r))^K`. -/
lemma rate {θ A E r : ℝ} {K : ℕ} (hθ : q0 ≤ θ) (hA : A ≤ θ ^ K * E ^ K) (hE : 1 ≤ E) (hr : θ * E ≤ (3 : ℝ) ^ (-r)) :
    (1 - 1 / 50000) * q0 ^ K + 1 / 50000 * A ≤ ((3 : ℝ) ^ (-r)) ^ K := by
  have hθ0 : 0 ≤ θ := q0_pos.le.trans hθ
  have h1 : q0 ^ K ≤ (θ * E) ^ K := pow_le_pow_left₀ q0_pos.le (hθ.trans (le_mul_of_one_le_right hθ0 hE)) K
  rw [← mul_pow] at hA
  have h2 : (θ * E) ^ K ≤ ((3 : ℝ) ^ (-r)) ^ K := pow_le_pow_left₀ (mul_nonneg hθ0 (by linarith)) hr K
  linarith

theorem main1 (I : AllItems) : MainTheorem1 := by
  intro K h200 hK
  obtain ⟨R, κ, k, hKs, C⟩ := exists_cut I K hK
  obtain ⟨μ, T, hp, hT0, hz, hT⟩ := near_K I K h200 (le_trans (by norm_num) hK)
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK
  subst hKs
  have P := farDataW I
  set θ := thW * Real.exp (1 / 25000) with hθd
  have hθ1 : θ = q0 * Real.exp (404 / 100000) := by
    rw [hθd, thW, mul_assoc, ← Real.exp_add]; norm_num
  have hθq : q0 ≤ θ := by
    rw [hθ1]; exact le_mul_of_one_le_right q0_pos.le (Real.one_le_exp (by norm_num))
  have hθ : 0 < θ := lt_of_lt_of_le q0_pos hθq
  have hW : 1 ≤ farTot (H := 8) penW θ κ := C.farTot I hθq fun m hm => by
    unfold penW; rw [hm.1, hm.2.1]; simp
  refine ⟨_, glue C I P hW hp hT0 hT, fun N M hN => ?_⟩
  have hblk := glue C I P hW hp hT0 hT
  have hrow : ∀ s ∈ relStates, rowSum 8 (fun v => (1 - 1 / 50000) * μ v + 1 / 50000 * farMu (H := 8) penW θ κ v) s ≤
      ((3 : ℝ) ^ (-(6739 / 10000 : ℝ))) ^ (∑ i, κ i) := by
    intro s hs
    rw [rowSum_mix]
    have hn := (rowSum_near I hK2 hp s hs).trans hz
    have hf := rowSum_far I hθ hW C.two_le s hs
    refine le_trans ?_ (rate (A := rowSum 8 (farMu (H := 8) penW θ κ) s) (E := Real.exp (1 / 10 ^ 6)) hθq
      (hf.trans (mul_le_mul_of_nonneg_left ?_ (pow_pos hθ _).le)) (Real.one_le_exp (by positivity)) ?_)
    · have := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 1 - 1 / 50000)
      linarith
    · refine C.poly I (fun n => ((n : ℝ) + 1) ^ 8 * (1200 * n * ((n : ℝ) + 1) ^ 8)) (fun n => by positivity) fun n hn => ?_
      have hn' : (n : ℝ) ≤ k + 1 := by exact_mod_cast hn
      calc ((n : ℝ) + 1) ^ 8 * (1200 * n * ((n : ℝ) + 1) ^ 8)
          ≤ ((k : ℝ) + 2) ^ 8 * (1200 * (k + 2) * ((k : ℝ) + 2) ^ 8) := by
            have hq : ((n : ℝ) + 1) ^ 8 ≤ ((k : ℝ) + 2) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
            exact mul_le_mul hq (mul_le_mul (by linarith) hq (by positivity) (by positivity)) (by positivity)
              (by positivity)
        _ = _ := by ring
    · rw [hθ1, mul_assoc, ← Real.exp_add]; exact I.K08
  refine (nu_le I _ _ hblk.nonneg hrow N M hN).trans (le_of_eq ?_)
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  rfl

/-- **The skeleton.** -/
theorem skeleton : AllItems → MainTheorem1 := main1

end B3Block

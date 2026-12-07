import B3High.SkelCarry
import B3High.SkelNear

/-! # The skeleton: `AllItems → MainTheorem` (R section 5; adapted from `B3Block.Skeleton`) -/

set_option linter.style.longLine false
set_option exponentiation.threshold 2000

open Finset B3Block

namespace B3High

/-! ### The parameters -/

lemma log_th1 : Real.log th1 = -(7472 / 10000) := by unfold th1; exact Real.log_exp _

lemma farData (J : AllItems) : FarData 14 digitF pen th1 (1 / 200000) 2 (9 / 10) where
  f0 := fun _ => abs_nonneg _
  th := th1_pos
  eta := by norm_num
  h0 := by norm_num
  hth := by rw [log_th1]; norm_num
  lad := ladHyp J
  pen0 := fun m => mul_nonneg (Nat.cast_nonneg _) (charge_nonneg _)
  Ph0 := by norm_num
  penub := fun n m hm => by
    unfold pen
    rw [sum_of_mem_types hm, mul_comm]
    exact mul_le_mul_of_nonneg_right (charge_le J _) (Nat.cast_nonneg _)

/-! ### Size of `K` -/

/-- All facts about the sub-blocks that the gluing needs. -/
structure Cut {R : ℕ} (κ : Fin R → ℕ) (k : ℕ) : Prop where
  big : 10 ^ 278 ≤ k
  lo : ∀ i, k ≤ κ i
  hi : ∀ i, κ i ≤ k + 1
  R1 : R ≤ k + 2
  sq : k * k ≤ ∑ i, κ i

lemma exists_cut (K : ℕ) (hK : 10 ^ 556 ≤ K) :
    ∃ (R : ℕ) (κ : Fin R → ℕ) (k : ℕ), K = ∑ i, κ i ∧ Cut κ k := by
  obtain ⟨R, κ, hs, hb, -, hR2⟩ := I.K01 K (le_trans Nat.one_le_two_pow (le_trans (by norm_num : 2 ^ 0 ≤ 10 ^ 556) hK))
  refine ⟨R, κ, K.sqrt, hs, ⟨?_, fun i => (hb i).1, fun i => (hb i).2, hR2, ?_⟩⟩
  · rw [Nat.le_sqrt]
    exact le_trans (by norm_num) hK
  · rw [← hs]; exact Nat.sqrt_le K

section glue
variable {R : ℕ} {κ : Fin R → ℕ} {k : ℕ}

lemma Cut.kreal (C : Cut κ k) : (10 : ℝ) ^ 278 ≤ k := by exact_mod_cast C.big

lemma Cut.four_le (C : Cut κ k) (i : Fin R) : 4 ≤ κ i :=
  le_trans (le_trans (by norm_num) C.big) (C.lo i)

lemma Cut.sqr (C : Cut κ k) : (k : ℝ) ^ 2 ≤ ((∑ i, κ i : ℕ) : ℝ) := by
  rw [pow_two]; exact_mod_cast C.sq

/-- BT Lemma 4. -/
lemma Cut.farTot (C : Cut κ k) (J : AllItems) {θ : ℝ} (hθ : th1 ≤ θ) : 1 ≤ B3Block.farTot (H := 14) pen θ κ := by
  refine one_le_farTot I (lt_of_lt_of_le th1_pos hθ) κ fun i => ?_
  obtain ⟨m, hm, h5⟩ := J.K02 14 (κ i)
  refine ⟨m, hm, ?_⟩
  have h3 := J.K03 (κ i) (le_trans (le_trans (by norm_num) C.big) (C.lo i))
  have hc := clsN_pos I hm
  have hpen := (farData J).penub _ m hm
  have hN : clsN (H := 14) (κ i) m * Real.exp (-(9 / 10)) ^ κ i ≤ Neff pen (κ i) m := by
    unfold Neff
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hp : (0 : ℝ) < ((κ i : ℝ) + 1) ^ 14 := by positivity
  have hq : 0 < th1 ^ κ i := pow_pos th1_pos _
  have hE : 0 < Real.exp (-(9 / 10)) ^ κ i := pow_pos (Real.exp_pos _) _
  push_cast at h5
  have h6 : ((κ i : ℝ) + 1) ^ 14 ≤ (clsN (H := 14) (κ i) m * Real.exp (-(9 / 10)) ^ κ i * th1 ^ κ i) * ((κ i : ℝ) + 1) ^ 14 := by
    calc _ ≤ _ := h3
      _ = (14 + 1) ^ κ i * (Real.exp (-(9 / 10)) ^ κ i * th1 ^ κ i) := by rw [mul_pow, mul_pow, mul_assoc]; norm_num
      _ ≤ clsN (H := 14) (κ i) m * ((κ i : ℝ) + 1) ^ 14 * (Real.exp (-(9 / 10)) ^ κ i * th1 ^ κ i) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h7 : 1 ≤ clsN (H := 14) (κ i) m * Real.exp (-(9 / 10)) ^ κ i * th1 ^ κ i := by
    by_contra hlt
    push Not at hlt
    nlinarith
  refine h7.trans (mul_le_mul hN (pow_le_pow_left₀ th1_pos.le hθ _) hq.le (Neff_pos I pen hm).le)

lemma dlt_ge : (1 : ℝ) / 10 ^ 260 / 1021440 ≤ dlt := by
  unfold dlt eta0
  norm_num

/-- BT 7.3: the exponent in case 3. -/
lemma Cut.exponent (C : Cut κ k) (J : AllItems) :
    Real.log 200000 ≤ 3 / 5 * dlt * (1 / 200000) / (2 + 1 / 200000) * ((∑ i, κ i : ℕ) : ℝ)
        - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 14) - (Real.log (((14 : ℕ) : ℝ) + 1) + 9 / 10) * ((k : ℝ) + 1) := by
  have hk := C.kreal
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h6 := J.K06 k hk
  have hl0 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog : ∑ i, Real.log (((κ i : ℝ) + 1) ^ 14) ≤ 14 * ((k : ℝ) + 2) * Real.log (k + 2) := by
    calc _ ≤ ∑ _i : Fin R, 14 * Real.log ((k : ℝ) + 2) := Finset.sum_le_sum fun i _ => by
          rw [Real.log_pow]
          push_cast
          have : (κ i : ℝ) ≤ k + 1 := by exact_mod_cast C.hi i
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
      _ = R * (14 * Real.log ((k : ℝ) + 2)) := by simp
      _ ≤ ((k : ℝ) + 2) * (14 * Real.log ((k : ℝ) + 2)) := by
          have : (R : ℝ) ≤ k + 2 := by exact_mod_cast C.R1
          gcongr
      _ = _ := by ring
  have hc : (1 : ℝ) / 10 ^ 272 ≤ 3 / 5 * dlt * (1 / 200000) / (2 + 1 / 200000) := by
    have := dlt_ge
    calc (1 : ℝ) / 10 ^ 272 ≤ 3 / 5 * ((1 : ℝ) / 10 ^ 260 / 1021440) * (1 / 200000) / (2 + 1 / 200000) := by norm_num
      _ ≤ _ := by gcongr
  have hcK : 1 / 10 ^ 272 * (k : ℝ) ^ 2 ≤
      3 / 5 * dlt * (1 / 200000) / (2 + 1 / 200000) * ((∑ i, κ i : ℕ) : ℝ) :=
    mul_le_mul hc C.sqr (by positivity) (le_trans (by positivity) hc)
  have h9 : ((14 : ℕ) : ℝ) + 1 = 15 := by norm_num
  rw [h9]
  linarith

lemma Cut.dltK (C : Cut κ k) : 1 / 2 ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) := by
  calc (1 : ℝ) / 2 ≤ (1 : ℝ) / 10 ^ 260 / 1021440 * ((10 : ℝ) ^ 278) ^ 2 := by norm_num
    _ ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) := by
        refine mul_le_mul (dlt_ge) (le_trans ?_ C.sqr) (by positivity) (le_trans (by positivity) (dlt_ge))
        exact pow_le_pow_left₀ (by positivity) C.kreal 2

/-- BT 8.7: the polynomial factors. -/
lemma Cut.poly (C : Cut κ k) (J : AllItems) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, n ≤ k + 1 → g n ≤ 2 * 10 ^ 6 * ((k : ℝ) + 2) ^ 28) :
    ∏ i, g (κ i) ≤ Real.exp (1 / 10 ^ 6) ^ (∑ i, κ i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => hg0 _) fun i _ => ?_
  rw [← Real.exp_natCast_mul]
  refine (hg _ (C.hi i)).trans ((J.K07 k C.kreal).trans (Real.exp_le_exp.2 ?_))
  have : (k : ℝ) ≤ κ i := by exact_mod_cast C.lo i
  linarith

lemma near_K (J : AllItems) (K : ℕ) (h400 : 400 ∣ K) (hK : 1 ≤ K) :
    ∃ (μ : (Fin K → ℤ) → ℝ) (T : (Fin K → ℝ) → ℝ), IsPair 2 K μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ th1 ^ K ∧
      ∀ x, Sx x ≤ dlt * (K : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 400 := ⟨_, rfl⟩
  rw [← hb] at h400
  obtain ⟨n, rfl⟩ := h400
  have e : b * n = ∑ _i : Fin n, b := by simp [mul_comm]
  rw [e]
  exact near J n b hb (Nat.pos_of_mul_pos_left (by omega : 0 < b * n))

/-- BT section 7: the glued law is a block. -/
lemma glue (C : Cut κ k) (J : AllItems) {pen : (Fin 15 → ℕ) → ℝ} {θ₁ : ℝ}
    (P : FarData 14 digitF pen θ₁ (1 / 200000) 2 (9 / 10))
    (hW : 1 ≤ B3Block.farTot (H := 14) pen (θ₁ * Real.exp (1 / 200000)) κ)
    {μ : (Fin (∑ i, κ i) → ℤ) → ℝ} {T : (Fin (∑ i, κ i) → ℝ) → ℝ} (hp : IsPair 2 (∑ i, κ i) μ T) (hT0 : ∀ x, 0 ≤ T x)
    (hT : ∀ x, Sx x ≤ dlt * ((∑ i, κ i : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x) :
    IsBlock digitF 14 (∑ i, κ i) fun v =>
      (1 - 1 / 200000) * μ v + 1 / 200000 * farMu (H := 14) pen (θ₁ * Real.exp (1 / 200000)) κ v := by
  have hθ : 0 < θ₁ * Real.exp (1 / 200000) := mul_pos P.th (Real.exp_pos _)
  have hfar := far_pair I hθ hW
  have hpair := pair_mix2 I (α := 1 / 200000) (by norm_num) (by norm_num) (I.P06 2 14 _ _ _ (by norm_num) hp) hfar
  refine (I.P08 14 _ _ _ hpair).2 digitF fun x => ?_
  set Tf := farT (H := 14) pen (θ₁ * Real.exp (1 / 200000)) κ x with hTf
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
      have hn := farT_near_one I hθ hW (fun i => le_trans (by norm_num) (C.four_le i)) x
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
      have h1 : 0 ≤ (1 - 1 / 200000) * T x := mul_nonneg (by norm_num) hT0x
      have h2 : 0 ≤ 1 / 200000 * Tf := mul_nonneg (by norm_num) hTf0
      linarith
    · have hlogF : 3 / 5 * dlt * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod digitF x) := by
        have := Real.log_le_log hF hFexp
        rw [Real.log_exp] at this
        nlinarith
      have hd0 : 0 ≤ 3 / 5 * dlt := by
        have : 0 ≤ dlt := le_trans (by positivity) (dlt_ge)
        linarith
      have hlow := far_lower P κ (fun i => le_trans (by norm_num) (C.four_le i)) ((k : ℝ) + 1) (by positivity) (fun i => by exact_mod_cast C.hi i) hW (3 / 5 * dlt) hd0
        x hF hlogF
      rw [← hTf] at hlow
      have h5 : (200000 : ℝ) ≤ Real.exp (3 / 5 * dlt * (1 / 200000) / (2 + 1 / 200000) * ((∑ i, κ i : ℕ) : ℝ)
          - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 14) - (Real.log (((14 : ℕ) : ℝ) + 1) + 9 / 10) * ((k : ℝ) + 1)) := by
        calc (200000 : ℝ) = Real.exp (Real.log 200000) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (C.exponent J)
      have h6 : Fprod digitF x * 200000 ≤ Tf := (mul_le_mul_of_nonneg_left h5 hF0).trans hlow
      have h1 : 0 ≤ (1 - 1 / 200000) * T x := mul_nonneg (by norm_num) hT0x
      linarith

end glue

/-- The final rate: `(1-α) q₀^K + α θ^K E^K ≤ (3^(-r))^K`. -/
lemma rate {θ A E r : ℝ} {K : ℕ} (hθ : th1 ≤ θ) (hA : A ≤ θ ^ K * E ^ K) (hE : 1 ≤ E) (hr : θ * E ≤ (3 : ℝ) ^ (-r)) :
    (1 - 1 / 200000) * th1 ^ K + 1 / 200000 * A ≤ ((3 : ℝ) ^ (-r)) ^ K := by
  have hθ0 : 0 ≤ θ := th1_pos.le.trans hθ
  have h1 : th1 ^ K ≤ (θ * E) ^ K := pow_le_pow_left₀ th1_pos.le (hθ.trans (le_mul_of_one_le_right hθ0 hE)) K
  rw [← mul_pow] at hA
  have h2 : (θ * E) ^ K ≤ ((3 : ℝ) ^ (-r)) ^ K := pow_le_pow_left₀ (mul_nonneg hθ0 (by linarith)) hr K
  linarith

theorem main1 (J : AllItems) : MainTheorem := by
  intro K h400 hK
  obtain ⟨R, κ, k, hKs, C⟩ := exists_cut K hK
  obtain ⟨μ, T, hp, hT0, hz, hT⟩ := near_K J K h400 (le_trans (by norm_num) hK)
  have hK2 : 4 ≤ K := le_trans (by norm_num) hK
  subst hKs
  have P := farData J
  set θ := th1 * Real.exp (1 / 200000) with hθd
  have hθq : th1 ≤ θ := le_mul_of_one_le_right th1_pos.le (Real.one_le_exp (by norm_num))
  have hθ : 0 < θ := lt_of_lt_of_le th1_pos hθq
  have hW : 1 ≤ B3Block.farTot (H := 14) pen θ κ := C.farTot J hθq
  refine ⟨_, glue C J P hW hp hT0 hT, fun N M hN => ?_⟩
  have hblk := glue C J P hW hp hT0 hT
  have hrow : ∀ s ∈ relStates, rowSum 14 (fun v => (1 - 1 / 200000) * μ v + 1 / 200000 * farMu (H := 14) pen θ κ v) s ≤
      ((3 : ℝ) ^ (-(6801 / 10000 : ℝ))) ^ (∑ i, κ i) := by
    intro s hs
    rw [rowSum_mix]
    have hn := (rowSum_near J hK2 hp s hs).trans hz
    have hf := rowSum_far J hθ hW (fun i => le_trans (by norm_num) (C.four_le i)) s hs
    refine le_trans ?_ (rate (A := rowSum 14 (farMu (H := 14) pen θ κ) s) (E := Real.exp (1 / 10 ^ 6)) hθq
      (hf.trans (mul_le_mul_of_nonneg_left ?_ (pow_pos hθ _).le)) (Real.one_le_exp (by positivity)) ?_)
    · have := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 1 - 1 / 200000)
      linarith
    · refine C.poly J (fun n => ((n : ℝ) + 1) ^ 14 * (2 * 10 ^ 6 * ((n : ℝ) + 1) ^ 14)) (fun n => by positivity) fun n hn => ?_
      have hn' : (n : ℝ) ≤ k + 1 := by exact_mod_cast hn
      calc ((n : ℝ) + 1) ^ 14 * (2 * 10 ^ 6 * ((n : ℝ) + 1) ^ 14)
          ≤ ((k : ℝ) + 2) ^ 14 * (2 * 10 ^ 6 * ((k : ℝ) + 2) ^ 14) := by
            have hq : ((n : ℝ) + 1) ^ 14 ≤ ((k : ℝ) + 2) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith) 14
            exact mul_le_mul hq (mul_le_mul (by linarith) hq (by positivity) (by positivity)) (by positivity)
              (by positivity)
        _ = _ := by ring
    · exact J.K08
  refine (nu_le J _ _ hblk.nonneg hrow N M hN).trans (le_of_eq ?_)
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  rfl

/-- **The skeleton.** -/
theorem skeleton : AllItems → MainTheorem := main1

end B3High

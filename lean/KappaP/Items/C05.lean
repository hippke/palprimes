import KappaP.Statements
import KappaOmega2.Items.LK06
import KappaOmega2.Items.LK07
import KappaOmega2.Items.L01
import KappaOmega2.Items.L02
import KappaOmega2.Items.L03
import KappaOmega2.Items.LK01
import Palprimes.Digits.LemmaThree

/-!
# C05: the Fejér majorant as a block of length one, for `b ≥ 5`

With `K = 1`, `H = recHK b`, `p = recPK b`, the law is `μ v = τ_{|v|}` on `[-H, H]` (`τ = recTauK b`), and the carry
quantity is `ν(M) = τ₀^M` because the palindrome form vanishes only at `u = 0`.
-/

namespace KappaP.C05

open Finset

/-- The cosine polynomial `trigEval` written as a sum over the full range `[-H, H]`. -/
lemma C05_trig_icc (H : ℕ) (τ : ℕ → ℝ) (t : ℝ) :
    ∑ u ∈ Icc (-(H : ℤ)) H, τ u.natAbs * Real.cos (2 * Real.pi * (u : ℝ) * t) =
      KappaOmega2.trigEval H τ t := by
  induction H with
  | zero =>
    have h : Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [h]; simp [KappaOmega2.trigEval]
  | succ H ih =>
    have e : Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert (-((H + 1 : ℕ) : ℤ)) (insert ((H + 1 : ℕ) : ℤ) (Icc (-(H : ℤ)) H)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : (-((H + 1 : ℕ) : ℤ)) ∉ insert ((H + 1 : ℕ) : ℤ) (Icc (-(H : ℤ)) H) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or]; push_cast; omega
    have h2 : ((H + 1 : ℕ) : ℤ) ∉ Icc (-(H : ℤ)) H := by
      simp only [Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert h1, Finset.sum_insert h2, ih]
    have hs : KappaOmega2.trigEval (H + 1) τ t = KappaOmega2.trigEval H τ t +
        2 * (τ (H + 1) * Real.cos (2 * Real.pi * ((H + 1 : ℕ) : ℝ) * t)) := by
      unfold KappaOmega2.trigEval
      rw [Finset.sum_Icc_succ_top (by omega)]
      ring
    have hn1 : (-((H + 1 : ℕ) : ℤ)).natAbs = H + 1 := by omega
    have hn2 : (((H + 1 : ℕ) : ℤ)).natAbs = H + 1 := by omega
    have hc : Real.cos (2 * Real.pi * ((-((H + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((H + 1 : ℕ) : ℝ) * t) := by
      rw [show 2 * Real.pi * ((-((H + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t =
        -(2 * Real.pi * ((H + 1 : ℕ) : ℝ) * t) by push_cast; ring, Real.cos_neg]
    rw [hn1, hn2, hc, hs, Int.cast_natCast]
    ring

/-- The total mass of `τ` on `[-H, H]` is `trigMass`, for nonnegative `τ`. -/
lemma C05_trig_mass (H : ℕ) (τ : ℕ → ℝ) (hτ : ∀ u, 0 ≤ τ u) :
    ∑ u ∈ Icc (-(H : ℤ)) H, τ u.natAbs = KappaOmega2.trigMass H τ := by
  rw [KappaOmega2.LK07_mass_eq H τ hτ, ← C05_trig_icc]
  simp

/-- Membership in the box of dimension one. -/
lemma C05_mem_box (H : ℕ) (v : Fin 1 → ℤ) : v ∈ B3Block.box H 1 ↔ |v 0| ≤ (H : ℤ) := by
  unfold B3Block.box
  rw [Fintype.mem_piFinset, abs_le]
  constructor
  · intro h
    have := Finset.mem_Icc.1 (h 0)
    exact ⟨this.1, this.2⟩
  · intro h i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact Finset.mem_Icc.2 h

/-- The law of one digit: `μ v = τ_{|v₀|}` on the box, `0` outside. -/
noncomputable def C05_mu (H : ℕ) (τ : ℕ → ℝ) (v : Fin 1 → ℤ) : ℝ :=
  if |v 0| ≤ (H : ℤ) then τ (v 0).natAbs else 0

lemma C05_mu_nonneg (H : ℕ) (τ : ℕ → ℝ) (hτ : ∀ u, 0 ≤ τ u) (v : Fin 1 → ℤ) : 0 ≤ C05_mu H τ v := by
  unfold C05_mu
  split_ifs
  · exact hτ _
  · exact le_rfl

lemma C05_mu_supp (H : ℕ) (τ : ℕ → ℝ) (v : Fin 1 → ℤ) (hv : v ∉ B3Block.box H 1) : C05_mu H τ v = 0 := by
  unfold C05_mu
  rw [if_neg (fun h => hv ((C05_mem_box H v).2 h))]

lemma C05_mu_symm (H : ℕ) (τ : ℕ → ℝ) (v : Fin 1 → ℤ) : C05_mu H τ (-v) = C05_mu H τ v := by
  unfold C05_mu
  simp only [Pi.neg_apply, abs_neg, Int.natAbs_neg]

/-- Summing over the box of dimension one is summing over `[-H, H]`. -/
lemma C05_sum_box {M : Type*} [AddCommMonoid M] (H : ℕ) (F : (Fin 1 → ℤ) → M) :
    ∑ v ∈ B3Block.box H 1, F v = ∑ u ∈ Icc (-(H : ℤ)) H, F (fun _ : Fin 1 => u) := by
  refine Finset.sum_nbij' (fun v => v 0) (fun u => fun _ : Fin 1 => u) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_Icc.2 (abs_le.1 ((C05_mem_box H v).1 hv))
  · intro u hu
    exact (C05_mem_box H _).2 (abs_le.2 (Finset.mem_Icc.1 hu))
  · intro v _
    funext i
    rw [Subsingleton.elim i 0]
  · intro u _
    rfl
  · intro v _
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

/-- `κ`-majorant: the coefficients `τ` are nonnegative. -/
lemma C05_tau_nonneg (b : ℕ) (hb : 3 ≤ b) (u : ℕ) : 0 ≤ KappaOmega2.recTauK b u := by
  obtain ⟨hp, hε0, hε1⟩ := KappaOmega2.LK07_recPK_bounds b hb
  have hpn : 0 ≤ KappaOmega2.recPK b := by rw [hp]; linarith
  have h1p : 0 ≤ 1 - KappaOmega2.recPK b := by rw [hp]; linarith
  have hm := mul_nonneg hpn (KappaOmega2.LK07_recPolyK_nonneg b u)
  unfold KappaOmega2.recTauK
  split_ifs <;> linarith

lemma C05_Gg_zero (b : ℕ) (hb : 3 ≤ b) : KappaOmega2.Gg b (KappaOmega2.recGKR b) 0 = 1 := by
  have hw : ∑ a ∈ range b, KappaOmega2.recGKR b a = 1 :=
    (KappaOmega2.itemLK07 KappaOmega2.itemL03 b hb).1.2
  unfold KappaOmega2.Gg
  have h0 : ∀ a : ℕ, Palprimes.ee ((a : ℝ) * 0) = 1 := by
    intro a
    rw [mul_zero, Palprimes.ee_zero]
  simp only [h0, mul_one]
  have := congrArg (fun x : ℝ => (x : ℂ)) hw
  push_cast at this
  exact this

/-- The majorant `BMajor` of the block. -/
lemma C05_majorant (b : ℕ) (hb : 3 ≤ b) :
    ∀ y : Fin 1 → ℝ, ∏ i, ‖KappaOmega2.Gg b (KappaOmega2.recGKR b) (y i)‖ ^ KappaOmega2.recPK b ≤
      ∑ v ∈ B3Block.box (KappaOmega2.recHK b) 1,
        C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b) v *
          Real.cos (2 * Real.pi * ∑ i, (v i : ℝ) * y i) := by
  intro y
  have hmaj := KappaOmega2.itemLK06 KappaOmega2.itemL02 KappaOmega2.itemL01 KappaOmega2.itemLK01 b hb
  rw [Fin.prod_univ_one, C05_sum_box]
  refine le_trans (hmaj (y 0)) (le_of_eq ?_)
  rw [← C05_trig_icc]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : |u| ≤ (KappaOmega2.recHK b : ℤ) := abs_le.2 (Finset.mem_Icc.1 hu)
  simp only [C05_mu, Fin.sum_univ_one]
  rw [if_pos hu']
  congr 2
  push_cast
  ring

/-- The mass of the law is `1`. -/
lemma C05_mass (b : ℕ) (hb : 3 ≤ b) :
    ∑ v ∈ B3Block.box (KappaOmega2.recHK b) 1, C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b) v = 1 := by
  have hτnn : ∀ u, 0 ≤ KappaOmega2.recTauK b u := C05_tau_nonneg b hb
  have hT1 : KappaOmega2.trigMass (KappaOmega2.recHK b) (KappaOmega2.recTauK b) ≤ 1 :=
    (KappaOmega2.itemLK07 KappaOmega2.itemL03 b hb).2.2.2.2.2.2.2.1
  have hsum : ∑ v ∈ B3Block.box (KappaOmega2.recHK b) 1,
      C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b) v =
      ∑ u ∈ Icc (-((KappaOmega2.recHK b : ℕ) : ℤ)) (KappaOmega2.recHK b),
        KappaOmega2.recTauK b u.natAbs := by
    rw [C05_sum_box]
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : |u| ≤ (KappaOmega2.recHK b : ℤ) := abs_le.2 (Finset.mem_Icc.1 hu)
    simp only [C05_mu]
    rw [if_pos hu']
  rw [hsum, C05_trig_mass _ _ hτnn]
  have hmaj0 := KappaOmega2.itemLK06 KappaOmega2.itemL02 KappaOmega2.itemL01 KappaOmega2.itemLK01 b hb 0
  rw [C05_Gg_zero b hb] at hmaj0
  have hge : 1 ≤ KappaOmega2.trigMass (KappaOmega2.recHK b) (KappaOmega2.recTauK b) := by
    rw [KappaOmega2.LK07_mass_eq _ _ hτnn]
    simpa using hmaj0
  exact le_antisymm hT1 hge

lemma C05_palW_zero (b M : ℕ) (hb : 2 ≤ b) (u : Fin M → Fin 1 → ℤ)
    (hu : ∀ m, |u m 0| ≤ 2 * (b : ℤ) - 2) (h : KappaP.palW b u = 0) : u = 0 := by
  have key : KappaP.palW b u = ∑ m : Fin M, u m 0 * (Palprimes.cK b M m : ℤ) := by
    unfold KappaP.palW KappaP.uform
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp [Fin.sum_univ_one, Palprimes.cK, m.2]
  set s : ℕ → ℤ := fun k => if hk : k < M then u ⟨k, hk⟩ 0 else 0 with hs
  have hsM : s M = 0 := by simp [hs]
  have hbound : ∀ k ≤ M, |s k| ≤ 2 * (b : ℤ) - 2 := by
    intro k _
    simp only [hs]
    split_ifs with hk
    · exact hu _
    · simp only [abs_zero]; omega
  have hsum : ∑ k ∈ range (M + 1), s k * (Palprimes.cK b M k : ℤ) = 0 := by
    rw [Finset.sum_range_succ, hsM, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
    have hc : ∑ m : Fin M, s m * (Palprimes.cK b M m : ℤ) = ∑ m : Fin M, u m 0 * (Palprimes.cK b M m : ℤ) :=
      Finset.sum_congr rfl (fun m _ => by simp [hs, m.2])
    rw [hc, ← key, h]
  have hz := Palprimes.sum_cK_eq_zero b M hb s hbound hsum
  funext m
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h1 := hz m.1 (le_of_lt m.2)
  simpa [hs] using h1

lemma C05_nu (b : ℕ) (hb : 5 ≤ b) (ρ : ℝ) (hτ : KappaOmega2.recTauK b 0 ≤ (b : ℝ) ^ (-ρ)) (M : ℕ) :
    KappaP.nuP b (KappaOmega2.recHK b) 1 (C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b)) M ≤
      (b : ℝ) ^ (-ρ * (((1 : ℕ) : ℝ) * (M : ℝ))) := by
  have hHle : KappaOmega2.recHK b ≤ b := by
    unfold KappaOmega2.recHK; split_ifs <;> omega
  have hH' : (KappaOmega2.recHK b : ℤ) ≤ 2 * (b : ℤ) - 2 := by omega
  have hτnn : ∀ u, 0 ≤ KappaOmega2.recTauK b u := C05_tau_nonneg b (by omega)
  unfold KappaP.nuP
  have hsub : Finset.filter (fun u => KappaP.palW b u = 0) (KappaP.ubox (KappaOmega2.recHK b) 1 M) ⊆
      ({0} : Finset (Fin M → Fin 1 → ℤ)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_singleton]
    apply C05_palW_zero b M (by omega) u _ hu.2
    intro m
    have hm := hu.1
    rw [KappaP.ubox, Fintype.mem_piFinset] at hm
    exact le_trans ((C05_mem_box _ (u m)).1 (hm m)) hH'
  calc _ ≤ ∑ u ∈ ({0} : Finset (Fin M → Fin 1 → ℤ)),
        ∏ m, C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b) (u m) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro u _ _
        exact Finset.prod_nonneg (fun m _ => C05_mu_nonneg _ _ hτnn _)
    _ = (KappaOmega2.recTauK b 0) ^ M := by
        rw [Finset.sum_singleton]
        simp [C05_mu]
    _ ≤ ((b : ℝ) ^ (-ρ)) ^ M := pow_le_pow_left₀ (hτnn 0) hτ M
    _ = (b : ℝ) ^ (-ρ * (((1 : ℕ) : ℝ) * (M : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring

end KappaP.C05

theorem KappaP.itemC05 : KappaP.ItemC05 := by
  unfold KappaP.ItemC05
  intro b ρ hb hτ
  exact ⟨KappaP.C05.C05_mu (KappaOmega2.recHK b) (KappaOmega2.recTauK b),
    ⟨KappaP.C05.C05_mu_nonneg _ _ (KappaP.C05.C05_tau_nonneg b (by omega)) ,
      fun v hv => KappaP.C05.C05_mu_supp _ _ v hv,
      KappaP.C05.C05_mass b (by omega),
      fun v => KappaP.C05.C05_mu_symm _ _ v⟩,
    KappaP.C05.C05_majorant b (by omega),
    fun M => KappaP.C05.C05_nu b hb ρ hτ M⟩

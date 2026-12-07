import KappaP.Statements
import KappaOmega2.Items.LK10_Base
import B3Level.Items.B04

namespace KappaP.N12
open Finset

/-! ## Helpers copied from the finished items M01 and M02 -/

lemma sint_sum (S : ℕ) (g : ℤ → ℝ) :
    ∑ s ∈ sint S, g s = g 0 + ∑ u ∈ Icc 1 S, (g (u : ℤ) + g (-(u : ℤ))) := by
  induction S with
  | zero =>
    have h0 : sint 0 = {0} := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_singleton]; push_cast; omega
    rw [h0, Finset.sum_singleton]
    simp
  | succ S ih =>
    have e : sint (S + 1) = insert ((S + 1 : ℕ) : ℤ) (insert (-((S + 1 : ℕ) : ℤ)) (sint S)) := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : -((S + 1 : ℕ) : ℤ) ∉ sint S := by
      simp only [sint, Finset.mem_Icc]; push_cast; omega
    have h2 : ((S + 1 : ℕ) : ℤ) ∉ insert (-((S + 1 : ℕ) : ℤ)) (sint S) := by
      simp only [sint, Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert h2, Finset.sum_insert h1, ih,
      Finset.sum_Icc_succ_top (show 1 ≤ S + 1 by omega)]
    ring

lemma cos_pair_term (c : ℝ) (φ E : ℤ) (κ : ℕ → ℝ) (α : ℝ) (u : ℕ) :
    c * κ (u : ℤ).natAbs * Real.cos (2 * Real.pi * ((φ + (u : ℤ) * E : ℤ) : ℝ) * α) +
      c * κ (-(u : ℤ)).natAbs * Real.cos (2 * Real.pi * ((φ + (-(u : ℤ)) * E : ℤ) : ℝ) * α) =
    2 * (c * Real.cos (2 * Real.pi * (φ : ℝ) * α)) *
      (κ u * Real.cos (2 * Real.pi * (u : ℝ) * ((E : ℝ) * α))) := by
  have h1 : (u : ℤ).natAbs = u := by simp
  have h2 : (-(u : ℤ)).natAbs = u := by simp
  rw [h1, h2]
  have ha : 2 * Real.pi * ((φ + (u : ℤ) * E : ℤ) : ℝ) * α =
      2 * Real.pi * (φ : ℝ) * α + 2 * Real.pi * (u : ℝ) * ((E : ℝ) * α) := by
    push_cast; ring
  have hb : 2 * Real.pi * ((φ + (-(u : ℤ)) * E : ℤ) : ℝ) * α =
      2 * Real.pi * (φ : ℝ) * α - 2 * Real.pi * (u : ℝ) * ((E : ℝ) * α) := by
    push_cast; ring
  rw [ha, hb, Real.cos_add, Real.cos_sub]
  ring

lemma cos_pair_per (c : ℝ) (φ E : ℤ) (S : ℕ) (κ : ℕ → ℝ) (α : ℝ) :
    c * Real.cos (2 * Real.pi * (φ : ℝ) * α) * KappaOmega2.trigEval S κ ((E : ℝ) * α) =
      ∑ s ∈ sint S, (c * κ s.natAbs) * Real.cos (2 * Real.pi * ((φ + s * E : ℤ) : ℝ) * α) := by
  rw [sint_sum]
  unfold KappaOmega2.trigEval
  have h0 : (c * κ (0 : ℤ).natAbs) * Real.cos (2 * Real.pi * ((φ + (0 : ℤ) * E : ℤ) : ℝ) * α) =
      c * Real.cos (2 * Real.pi * (φ : ℝ) * α) * κ 0 := by
    rw [show ((φ + (0 : ℤ) * E : ℤ) : ℝ) = (φ : ℝ) by push_cast; ring,
      show (0 : ℤ).natAbs = 0 from rfl]
    ring
  rw [h0, Finset.sum_congr rfl (fun u _ => cos_pair_term c φ E κ α u), ← Finset.mul_sum]
  ring

/-- M01 for a general index. -/
lemma m01 (ι : Type) (I : Finset ι) (c : ι → ℝ) (φ : ι → ℤ) (S : ℕ) (κ : ℕ → ℝ) (E : ℤ) (α : ℝ) :
    (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) * KappaOmega2.trigEval S κ ((E : ℝ) * α) =
      ∑ q ∈ I ×ˢ sint S, (c q.1 * κ q.2.natAbs) * Real.cos (2 * Real.pi * ((φ q.1 + q.2 * E : ℤ) : ℝ) * α) := by
  rw [Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  exact cos_pair_per (c i) (φ i) E S κ α

/-- M01 with `E = 1`. -/
lemma m01_one (ι : Type) (I : Finset ι) (c : ι → ℝ) (φ : ι → ℤ) (S : ℕ) (κ : ℕ → ℝ) (α : ℝ) :
    (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) * KappaOmega2.trigEval S κ α =
      ∑ q ∈ I ×ˢ sint S, (c q.1 * κ q.2.natAbs) * Real.cos (2 * Real.pi * ((φ q.1 + q.2 * 1 : ℤ) : ℝ) * α) := by
  have h := m01 ι I c φ S κ 1 α
  rw [Int.cast_one, one_mul] at h
  exact h

lemma prod_range_mul_K (f : ℕ → ℝ) (K M : ℕ) :
    ∏ j ∈ range (M * K), f j = ∏ m ∈ range M, ∏ i ∈ range K, f (m * K + i) := by
  induction M with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

lemma arg_eq (K M : ℕ) (C : ℕ → ℕ) (α : ℝ) (u : Fin M → Fin K → ℤ) :
    (∑ m : Fin M, ∑ j : Fin K, (u m j : ℝ) * (2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))) =
      2 * Real.pi * (uform C u : ℝ) * α := by
  unfold uform
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- M02 for a general coefficient sequence. -/
lemma m02 (b H K M : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ) (C : ℕ → ℕ) (α : ℝ)
    (hμ : B3Level.IsLaw H K μ) (hB : BMajor b g H K p μ) :
    (∏ j ∈ range (M * K), ‖KappaOmega2.Gg b g ((C j : ℝ) * α)‖) ^ p ≤
      ∑ u ∈ ubox H K M, (∏ m, μ (u m)) * Real.cos (2 * Real.pi * (uform C u : ℝ) * α) := by
  have hnnB : ∀ m : Fin M, 0 ≤ ∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖ :=
    fun m => Finset.prod_nonneg fun i _ => norm_nonneg _
  have hL : (∏ j ∈ range (M * K), ‖KappaOmega2.Gg b g ((C j : ℝ) * α)‖) ^ p =
      ∏ m : Fin M, (∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖) ^ p := by
    rw [prod_range_mul_K (fun j => ‖KappaOmega2.Gg b g ((C j : ℝ) * α)‖) K M]
    simp only [Finset.prod_range]
    rw [← Real.finsetProd_rpow]
    intro m _
    exact Finset.prod_nonneg fun i _ => norm_nonneg _
  have hm : ∀ m : Fin M,
      (∏ i : Fin K, ‖KappaOmega2.Gg b g ((C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)‖) ^ p ≤
        ∑ v ∈ B3Block.box H K, μ v *
          Real.cos (∑ j : Fin K, (v j : ℝ) * (2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))) := by
    intro m
    rw [← Real.finsetProd_rpow]
    · refine (hB (fun i => (C ((m : ℕ) * K + (i : ℕ)) : ℝ) * α)).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro v _
      congr 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro i _
      exact norm_nonneg _
  rw [hL]
  refine (Finset.prod_le_prod₀ (fun m _ => Real.rpow_nonneg (hnnB m) p) (fun m _ => hm m)).trans
    (le_of_eq ((B3Level.itemB04 H K M μ hμ (fun m j => 2 * Real.pi * ((C ((m : ℕ) * K + (j : ℕ)) : ℝ) * α))).trans ?_))
  unfold ubox
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 2
  exact arg_eq K M C α u

/-! ## Helpers for N12 -/

/-- Splitting `rpow` of a triple product. -/
lemma rpow_three (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (p : ℝ) :
    (x * y * z) ^ p = x ^ p * y ^ p * z ^ p := by
  rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]

/-- The total mass of the block law over `ubox` is one. -/
lemma sum_ubox_prod (H K M : ℕ) (μ : (Fin K → ℤ) → ℝ) (hμ : B3Level.IsLaw H K μ) :
    ∑ u ∈ ubox H K M, ∏ m, μ (u m) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin M => B3Block.box H K) (fun _ v => μ v)
  simp only [hμ.mass, Finset.prod_const_one] at h
  exact h.symm

/-- The sum of the absolute coefficients over `sint S` is the trigonometric mass. -/
lemma sint_mass (S : ℕ) (κ : ℕ → ℝ) (hκ : ∀ s, 0 ≤ κ s) :
    ∑ s ∈ sint S, κ s.natAbs = KappaOmega2.trigMass S κ := by
  have h := sint_sum S (fun s : ℤ => κ s.natAbs)
  rw [h]
  unfold KappaOmega2.trigMass
  have h1 : ∀ u ∈ Icc 1 S, κ (u : ℤ).natAbs + κ (-(u : ℤ)).natAbs = 2 * |κ u| := by
    intro u _
    rw [show (u : ℤ).natAbs = u by simp, show (-(u : ℤ)).natAbs = u by simp, abs_of_nonneg (hκ u)]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Int.natAbs_zero, abs_of_nonneg (hκ 0)]

/-- The weight of a point `((u, s), s')` of the index set. -/
noncomputable def n12wt {K M : ℕ} (μ : (Fin K → ℤ) → ℝ) (κ : ℕ → ℝ)
    (q : ((Fin M → Fin K → ℤ) × ℤ) × ℤ) : ℝ :=
  (∏ m, μ (q.1.1 m)) * κ q.1.2.natAbs * κ q.2.natAbs

lemma n12wt_nonneg {K M : ℕ} (μ : (Fin K → ℤ) → ℝ) (κ : ℕ → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (hκ : ∀ s, 0 ≤ κ s) (q : ((Fin M → Fin K → ℤ) × ℤ) × ℤ) : 0 ≤ n12wt μ κ q := by
  unfold n12wt
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun m _ => hμ _) (hκ _)) (hκ _)

/-- The total weight factors into the three sums. -/
lemma n12_mass_split (H K M S : ℕ) (μ : (Fin K → ℤ) → ℝ) (κ : ℕ → ℝ) :
    ∑ q ∈ (ubox H K M ×ˢ sint S) ×ˢ sint S, n12wt μ κ q =
      (∑ u ∈ ubox H K M, ∏ m, μ (u m)) * (∑ s ∈ sint S, κ s.natAbs) * (∑ s ∈ sint S, κ s.natAbs) := by
  unfold n12wt
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl
    fun s' _ => by ring

/-- The points with frequency zero lie in this set. -/
def n12T (b H K M : ℕ) : Finset (((Fin M → Fin K → ℤ) × ℤ) × ℤ) :=
  ((ubox H K M).filter (fun u => palW b u = 0) ×ˢ ({0} : Finset ℤ)) ×ˢ ({0} : Finset ℤ)

lemma n12_T_sum (b H K M : ℕ) (μ : (Fin K → ℤ) → ℝ) (κ : ℕ → ℝ) :
    ∑ i ∈ n12T b H K M, n12wt μ κ i = nuP b H K μ M * (κ 0 * κ 0) := by
  unfold n12T nuP n12wt
  simp only [Finset.sum_product, Finset.sum_singleton, Int.natAbs_zero, Finset.sum_mul, mul_assoc]

/-- The cosine frequencies of the lower end. -/
def n12Cf (b N K M : ℕ) : ℕ → ℕ := fun j => b ^ fN N * Palprimes.cK b (nN N) (nN N - M * K + j)

/-- The product of the middle majorant over the core. -/
noncomputable def n12Xp (b : ℕ) (g : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ∏ k ∈ Icc 1 (nN N), ‖KappaOmega2.Gg b g (((b ^ fN N * Palprimes.cK b (nN N) k : ℕ) : ℝ) * α)‖

/-- The product of `M` blocks, bounded by M02 after dropping the factors `≤ 1`. -/
lemma n12_X_le (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ) (α : ℝ)
    (_hb : 3 ≤ b) (hg : KappaOmega2.IsDigitWeight b g) (hp0 : 0 ≤ p) (hμ : B3Level.IsLaw H K μ)
    (hB : BMajor b g H K p μ) (hMK : M * K + 4 ≤ nN N) :
    n12Xp b g N α ^ p ≤
      ∑ u ∈ ubox H K M, (∏ m, μ (u m)) * Real.cos (2 * Real.pi * (uform (n12Cf b N K M) u : ℝ) * α) := by
  have hsub : Ico (nN N - M * K) (nN N) ⊆ Icc 1 (nN N) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_Icc]
    omega
  have h1 : n12Xp b g N α ≤ ∏ j ∈ range (M * K), ‖KappaOmega2.Gg b g (((n12Cf b N K M j : ℕ) : ℝ) * α)‖ := by
    unfold n12Xp
    refine (Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun k _ => norm_nonneg _)
      (fun k _ _ => KappaOmega2.LK10_Gg_norm_le b g hg _)).trans (le_of_eq ?_)
    rw [Finset.prod_Ico_eq_prod_range, show nN N - (nN N - M * K) = M * K by omega] <;> rfl
  have hX0 : 0 ≤ n12Xp b g N α := by
    unfold n12Xp; exact Finset.prod_nonneg fun k _ => norm_nonneg _
  have h2 := m02 b H K M g p μ (n12Cf b N K M) α hμ hB
  exact (Real.rpow_le_rpow hX0 h1 hp0).trans h2

/-! ## The majorant -/

lemma main_bound (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ)
    (hb : 3 ≤ b) (hg : KappaOmega2.IsDigitWeight b g) (hH : H ≤ (b - 1) ^ 2 * (b + 1))
    (hp1 : 1 / 2 ≤ p) (hp2 : p < 1) (hμ : B3Level.IsLaw H K μ) (hB : BMajor b g H K p μ)
    (hN4 : 4 ≤ N) (hMK : M * K + 4 ≤ nN N) (hV : 16 ≤ VN b N)
    (hT : TransfN) (hN10 : ItemN10) (hN11 : ItemN11) (hK : KappaOmega2.KmidStmt) :
    CosMaj (KappaOmega2.xx b N) (KappaOmega2.Gg (b ^ (2 * N + 1)) (aN b g N)) p
      ((100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 * nuP b H K μ M)
      (10000 * ((H : ℝ) + 1)) := by
  obtain ⟨S, κ, hS2, hκnn, hκM, hκ0, hκmass⟩ := hK (VN b N) p hV hp1 hp2
  have hp0 : 0 ≤ p := by linarith
  have hμnn : ∀ v, 0 ≤ μ v := hμ.nonneg
  have hcast : (((b ^ (2 * N + 1 - fN N) : ℕ) : ℤ) : ℝ) = (b : ℝ) ^ (2 * N + 1 - fN N) := by
    simp
  have hS_le : ∀ s ∈ sint S, 2 * |s| ≤ (VN b N : ℤ) := by
    intro s hs
    have h1 : |s| ≤ (S : ℤ) := abs_le.mpr (mem_Icc.1 hs)
    have h2 : (2 * S : ℤ) < (VN b N : ℤ) := by exact_mod_cast hS2
    linarith
  have hnn : ∀ q : ((Fin M → Fin K → ℤ) × ℤ) × ℤ, 0 ≤ n12wt μ κ q :=
    fun q => n12wt_nonneg μ κ hμnn hκnn q
  have hmass : ∑ q ∈ (ubox H K M ×ˢ sint S) ×ˢ sint S, n12wt μ κ q ≤ 10000 * ((H : ℝ) + 1) := by
    have hA0 : 0 ≤ ∑ s ∈ sint S, κ s.natAbs := Finset.sum_nonneg fun s _ => hκnn _
    have hA1 : ∑ s ∈ sint S, κ s.natAbs ≤ 100 := by
      rw [sint_mass S κ hκnn]; exact hκmass
    have hAA : (∑ s ∈ sint S, κ s.natAbs) * (∑ s ∈ sint S, κ s.natAbs) ≤ 100 * 100 :=
      mul_le_mul hA1 hA1 hA0 (by norm_num)
    have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    rw [n12_mass_split H K M S μ κ, sum_ubox_prod H K M μ hμ, one_mul]
    linarith
  unfold CosMaj
  refine ⟨((Fin M → Fin K → ℤ) × ℤ) × ℤ, (ubox H K M ×ˢ sint S) ×ˢ sint S, n12wt μ κ,
    freqN b N K M, fun q _ => hnn q, ?_, ?_, ?_, ?_⟩
  · -- the majorant itself
    intro α
    have hF : ‖KappaOmega2.Gg (b ^ (2 * N + 1)) (aN b g N) α‖ ^ p =
        n12Xp b g N α ^ p * ‖KappaOmega2.Mmid (VN b N) α‖ ^ p *
          ‖KappaOmega2.Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖ ^ p := by
      rw [hT b N g α hb hN4]
      unfold n12Xp
      exact rpow_three _ _ _ (Finset.prod_nonneg fun k _ => norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) p
    have hX0 : 0 ≤ n12Xp b g N α := by
      unfold n12Xp; exact Finset.prod_nonneg fun k _ => norm_nonneg _
    have hA : 0 ≤ ‖KappaOmega2.Mmid (VN b N) α‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have hB2 : 0 ≤ ‖KappaOmega2.Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖ ^ p :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hL := n12_X_le b H K M N g p μ α hb hg hp0 hμ hB hMK
    have hL0 := le_trans (Real.rpow_nonneg hX0 p) hL
    have hT1 : ‖KappaOmega2.Mmid (VN b N) α‖ ^ p ≤ KappaOmega2.trigEval S κ α := hκM α
    have hT2 : ‖KappaOmega2.Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖ ^ p ≤
        KappaOmega2.trigEval S κ ((((b ^ (2 * N + 1 - fN N) : ℕ) : ℤ) : ℝ) * α) := by
      rw [hcast]; exact hκM _
    have hmain := mul_le_mul (mul_le_mul hL hT1 hA hL0) hT2 hB2 (mul_nonneg hL0 (le_trans hA hT1))
    have s1 : (∑ u ∈ ubox H K M, (∏ m, μ (u m)) *
          Real.cos (2 * Real.pi * (uform (n12Cf b N K M) u : ℝ) * α)) * KappaOmega2.trigEval S κ α =
        ∑ q ∈ ubox H K M ×ˢ sint S, ((∏ m, μ (q.1 m)) * κ q.2.natAbs) *
          Real.cos (2 * Real.pi * ((uform (n12Cf b N K M) q.1 + q.2 * 1 : ℤ) : ℝ) * α) :=
      m01_one (Fin M → Fin K → ℤ) (ubox H K M) (fun u => ∏ m, μ (u m))
        (uform (n12Cf b N K M)) S κ α
    have s2 : (∑ q ∈ ubox H K M ×ˢ sint S, ((∏ m, μ (q.1 m)) * κ q.2.natAbs) *
          Real.cos (2 * Real.pi * ((uform (n12Cf b N K M) q.1 + q.2 * 1 : ℤ) : ℝ) * α)) *
        KappaOmega2.trigEval S κ ((((b ^ (2 * N + 1 - fN N) : ℕ) : ℤ) : ℝ) * α) =
        ∑ i ∈ (ubox H K M ×ˢ sint S) ×ˢ sint S,
          n12wt μ κ i * Real.cos (2 * Real.pi * (freqN b N K M i : ℝ) * α) :=
      m01 ((Fin M → Fin K → ℤ) × ℤ) (ubox H K M ×ˢ sint S)
        (fun q => (∏ m, μ (q.1 m)) * κ q.2.natAbs)
        (fun q => uform (n12Cf b N K M) q.1 + q.2 * 1) S κ ((b ^ (2 * N + 1 - fN N) : ℕ) : ℤ) α
    refine hF.le.trans (hmain.trans (le_of_eq ?_))
    rw [s1, s2]
  · -- the mass at frequency zero
    have hk2 : κ 0 * κ 0 ≤ (100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 := by
      rw [sq]; exact mul_le_mul hκ0 hκ0 (hκnn 0) (le_trans (hκnn 0) hκ0)
    have hnu : 0 ≤ nuP b H K μ M := by
      unfold nuP; exact Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun m _ => hμnn _
    have hsub : ((ubox H K M ×ˢ sint S) ×ˢ sint S).filter (fun i => freqN b N K M i = 0) ⊆
        n12T b H K M := by
      intro q hq
      obtain ⟨hqI, hf⟩ := mem_filter.1 hq
      obtain ⟨hq1, _⟩ := mem_product.1 hqI
      obtain ⟨hu, hs1⟩ := mem_product.1 hq1
      obtain ⟨h1, h2, h3⟩ :=
        hN10 b H K M N q.1.1 q.1.2 q.2 hb hH hN4 hMK hu (hS_le _ hs1) hf
      unfold n12T
      exact mem_product.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨hu, h3⟩, mem_singleton.2 h1⟩,
        mem_singleton.2 h2⟩
    calc ∑ i ∈ ((ubox H K M ×ˢ sint S) ×ˢ sint S).filter (fun i => freqN b N K M i = 0), n12wt μ κ i
        ≤ ∑ i ∈ n12T b H K M, n12wt μ κ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
      _ = nuP b H K μ M * (κ 0 * κ 0) := n12_T_sum b H K M μ κ
      _ ≤ nuP b H K μ M * (100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2 hnu
      _ = (100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 * nuP b H K μ M := mul_comm _ _
  · exact hmass
  · intro q hq
    exact hN11 b H K M N S hb hN4 hMK hS2 q hq

end KappaP.N12

open KappaP KappaP.N12 Finset in
/-- N12. The majorant at length `N`. -/
theorem KappaP.itemN12 : KappaP.ItemN12 := by
  intro hT hN10 hN11 _ _ hK b H K M N g p μ hb hg hH hp1 hp2 hμ hB hN4 hMK hV
  exact KappaP.N12.main_bound b H K M N g p μ hb hg hH hp1 hp2 hμ hB hN4 hMK hV hT hN10 hN11 hK

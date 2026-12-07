import B2Cons.Statements
import Palprimes.MainTerm.Decomp

set_option linter.style.longLine false

open Finset

namespace B2Cons.W01

open Palprimes.Greaves

/-- The sign weight of a set `T` of primes in state `σ` at level `D`: `(-1)^|T|` if Rosser's conditions hold. -/
noncomputable def tm (σ : Bool) (D : ℝ) (T : Finset ℕ) : ℝ :=
  open Classical in if RosOK σ D (toDec T) then (-1 : ℝ) ^ T.card else 0

lemma abs_tm_le (σ : Bool) (D : ℝ) (T : Finset ℕ) : |tm σ D T| ≤ 1 := by
  unfold tm
  split_ifs <;> simp

lemma tm_zero_of_not (σ : Bool) (D : ℝ) (T : Finset ℕ) (h : ¬ RosOK σ D (toDec T)) : tm σ D T = 0 := by
  unfold tm
  rw [ite_eq_right h]

lemma tm_insert (M : ℕ) (σ : Bool) (D : ℝ) (T : Finset ℕ) (hTM : ∀ x ∈ T, x < M) (hMT : M ∉ T) :
    tm σ D (insert M T) = -(if headOK σ D M then tm (!σ) (D / M) T else 0) := by
  classical
  unfold tm
  rw [toDec_insert_max M T hTM, Finset.card_insert_of_notMem hMT]
  simp only [RosOK, pow_succ]
  by_cases h : headOK σ D M <;> by_cases h2 : RosOK (!σ) (D / M) (toDec T) <;> simp [h, h2]

/-- Subset form of the Rosser sum `Sg` (copy of `G_eq_sum`). -/
lemma sub_form (g : ℕ → ℝ) (P : Finset ℕ) : ∀ (σ : Bool) (D : ℝ),
    Sg g σ D (toDec P) = ∑ T ∈ P.powerset, tm σ D T * ∏ p ∈ T, g p := by
  classical
  induction P using Finset.induction_on_max with
  | empty => intro σ D; simp [toDec_empty, Sg, tm, RosOK]
  | insert M S hM ih =>
    intro σ D
    have hMS : M ∉ S := fun h => lt_irrefl M (hM M h)
    have hsplit : ∀ T ∈ S.powerset, tm σ D (insert M T) * ∏ p ∈ insert M T, g p =
        -(if headOK σ D M then g M * (tm (!σ) (D / M) T * ∏ p ∈ T, g p) else 0) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.1 hT
      have hMT : M ∉ T := fun h => hMS (hTS h)
      have hTM : ∀ x ∈ T, x < M := fun x hx => hM x (hTS hx)
      rw [Finset.prod_insert hMT, tm_insert M σ D T hTM hMT]
      by_cases h : headOK σ D M <;> simp [h] <;> ring
    have hneg : ∑ T ∈ S.powerset, -(if headOK σ D M then g M * (tm (!σ) (D / M) T * ∏ p ∈ T, g p) else 0)
        = -(if headOK σ D M then g M * Sg g (!σ) (D / M) (toDec S) else 0) := by
      rw [ih (!σ) (D / M)]
      by_cases h : headOK σ D M <;> simp [h, Finset.mul_sum]
    rw [toDec_insert_max M S hM]
    simp only [Sg]
    rw [Finset.sum_powerset_insert hMS]
    rw [Finset.sum_congr rfl hsplit, ih σ D, hneg]
    ring

lemma ind_one : ∀ (l : List ℕ) (D : ℝ),
    Sg (fun _ => (1 : ℝ)) false D l ≤ (if l = [] then 1 else 0) ∧
      (if l = [] then (1 : ℝ) else 0) ≤ Sg (fun _ => (1 : ℝ)) true D l := by
  intro l
  induction l with
  | nil => intro D; simp [Sg]
  | cons P l ih =>
    intro D
    obtain ⟨a1, a2⟩ := ih D
    obtain ⟨b1, b2⟩ := ih (D / P)
    have hne : P :: l ≠ [] := List.cons_ne_nil _ _
    have hz : (0 : ℝ) ≤ if l = [] then 1 else 0 := by split_ifs <;> norm_num
    rw [ite_eq_right hne]
    constructor
    · simp only [Sg, headOK, ite_true, one_mul, Bool.not_false]
      linarith
    · simp only [Sg, headOK, one_mul, Bool.not_true]
      split_ifs <;> linarith

lemma toDec_eq_nil_iff (P : Finset ℕ) : toDec P = [] ↔ P = ∅ := by
  constructor
  · intro h; ext p; rw [← mem_toDec P p, h]; simp
  · intro h; rw [h, toDec_empty]

lemma pt_false (w D : ℝ) (A : Finset ℕ) : ∑ T ∈ A.powerset, tm false D T ≤ if A = ∅ then 1 else 0 := by
  have e : ∑ T ∈ A.powerset, tm false D T = Sg (fun _ => (1 : ℝ)) false D (toDec A) := by
    rw [sub_form]; simp
  have := (ind_one (toDec A) D).1
  rw [e]
  simp only [toDec_eq_nil_iff] at this
  exact this

lemma pt_true (w D : ℝ) (A : Finset ℕ) : (if A = ∅ then 1 else 0) ≤ ∑ T ∈ A.powerset, tm true D T := by
  have e : ∑ T ∈ A.powerset, tm true D T = Sg (fun _ => (1 : ℝ)) true D (toDec A) := by
    rw [sub_form]; simp
  have := (ind_one (toDec A) D).2
  rw [e]
  simp only [toDec_eq_nil_iff] at this
  exact this

lemma rough_mem (S : Finset ℕ) (w : ℝ) (n : ℕ) : n ∈ rough S w ↔ n ∈ S ∧ ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p : ℝ) := by
  classical
  unfold rough
  rw [Finset.mem_filter]

lemma mem_rough_iff (S : Finset ℕ) (w : ℝ) (n : ℕ) (hnS : n ∈ S) (hn : n ≠ 0) :
    n ∈ rough S w ↔ Aset n w = ∅ := by
  rw [rough_mem]
  constructor
  · rintro ⟨-, h⟩
    ext p
    constructor
    · intro hp
      obtain ⟨h1, h2⟩ := (mem_Aset n w p).1 hp
      exact absurd (h p (Nat.prime_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h1)) (not_le.2 h2)
    · intro hp; simp at hp
  · intro h
    refine ⟨hnS, fun p hp hpn => ?_⟩
    by_contra hlt
    push Not at hlt
    have : p ∈ Aset n w := (mem_Aset n w p).2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩, hlt⟩
    rw [h] at this
    simp at this

lemma card_rough (S : Finset ℕ) (w : ℝ) :
    ((rough S w).card : ℝ) = ∑ n ∈ S, if n ∈ rough S w then (1 : ℝ) else 0 := by
  have hsub : rough S w ⊆ S := fun n hn => (rough_mem S w n).1 hn |>.1
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  simp

/-- Swap of the sums over `T` and over `n` (copy of the first step of `sieve_ineq`). -/
lemma swap_sum (S : Finset ℕ) (w : ℝ) (hS : ∀ n ∈ S, n ≠ 0) (f : Finset ℕ → ℝ) :
    ∑ T ∈ (primesBelow w).powerset, f T * ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) =
      ∑ n ∈ S, ∑ T ∈ (Aset n w).powerset, f T := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset]
  rw [subset_Aset_iff T w n (hS n hn)]

lemma sand_false (S : Finset ℕ) (w D : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) :
    ∑ T ∈ (primesBelow w).powerset, tm false D T * ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ)
      ≤ ((rough S w).card : ℝ) := by
  rw [swap_sum S w (fun n hn => (hS n hn).1) (tm false D), card_rough S w]
  apply Finset.sum_le_sum
  intro n hn
  have h := pt_false w D (Aset n w)
  simp only [mem_rough_iff S w n hn (hS n hn).1]
  exact h

lemma sand_true (S : Finset ℕ) (w D : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) :
    ((rough S w).card : ℝ) ≤
      ∑ T ∈ (primesBelow w).powerset, tm true D T * ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) := by
  rw [swap_sum S w (fun n hn => (hS n hn).1) (tm true D), card_rough S w]
  apply Finset.sum_le_sum
  intro n hn
  have h := pt_true w D (Aset n w)
  simp only [mem_rough_iff S w n hn (hS n hn).1]
  exact h

lemma prod_le_D (σ : Bool) (w D : ℝ) (T : Finset ℕ) (hT : T ⊆ primesBelow w) (hσ : σ = true ∨ w ≤ D)
    (hD : 1 ≤ D) (hR : RosOK σ D (toDec T)) : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D := by
  have hpr : ∀ p ∈ T, p.Prime ∧ (p : ℝ) < w := fun p hp => (mem_primesBelow w p).1 (hT hp)
  have hl := prod_le_of_RosOK (toDec T) D (toDec_pairwise T)
    (fun p hp => (hpr p ((mem_toDec T p).1 hp)).1.pos)
  have hprod : ((toDec T).map (fun p : ℕ => (p : ℝ))).prod = ((∏ p ∈ T, p : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.prod_map_toList]
    exact List.Perm.prod_eq (List.Perm.map _ (Finset.sort_perm_toList T _))
  have key : ((toDec T).map (fun p : ℕ => (p : ℝ))).prod ≤ D ∨ toDec T = [] := by
    cases σ with
    | true => exact hl.1 hR
    | false =>
      rcases hσ with h | h
      · simp at h
      · exact hl.2 hR (fun p hp => lt_of_lt_of_le (hpr p ((mem_toDec T p).1 hp)).2 h)
  rcases key with h | h
  · rw [hprod] at h; exact h
  · rw [toDec_eq_nil_iff] at h
    subst h
    simpa using hD

lemma prime_mem_of_dvd (T : Finset ℕ) (hTp : ∀ p ∈ T, p.Prime) (p : ℕ) (hp : p.Prime)
    (hpd : p ∣ ∏ q ∈ T, q) : p ∈ T := by
  have h := Nat.primeFactors_prod hTp
  have hne : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hTp q hq).ne_zero
  rw [← h]
  exact Nat.mem_primeFactors.2 ⟨hp, hpd, hne⟩

lemma rem (S : Finset ℕ) (X D w : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) (hD : 1 ≤ D)
    (σ : Bool) (hσ : σ = true ∨ w ≤ D) :
    |∑ T ∈ (primesBelow w).powerset, tm σ D T *
        (((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p)| ≤
      rr S X D w := by
  classical
  have hPpr : ∀ p ∈ primesBelow w, p.Prime := fun p hp => ((mem_primesBelow w p).1 hp).1
  have hb : Palprimes.bigB 2 = 6 := rfl
  have hzero : ∀ T ∈ (primesBelow w).powerset, ¬ Nat.Coprime (∏ p ∈ T, p) 6 →
      ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p = 0 := by
    intro T hT hnc
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.1 hT hp)
    have hprod : ∏ p ∈ T, Palprimes.MT.gB 2 p = 0 := by
      rw [Palprimes.MT.prod_gB 2 T hTp, hb, ite_eq_right hnc]
    have hcard : (S.filter fun n => (∏ p ∈ T, p) ∣ n).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn hdvd
      obtain ⟨p, hp, hp1, hp6⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      have h1 : p ∣ Nat.gcd n 6 := Nat.dvd_gcd (dvd_trans hp1 hdvd) hp6
      rw [Nat.Coprime.gcd_eq_one (hS n hn).2] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
    rw [hcard, hprod]
    simp
  have hcop : ∀ T ∈ (primesBelow w).powerset, Nat.Coprime (∏ p ∈ T, p) 6 →
      ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p
        = ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    intro T hT hc
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPpr p (Finset.mem_powerset.1 hT hp)
    rw [Palprimes.MT.prod_gB 2 T hTp, hb, ite_eq_left hc, mul_one_div]
  -- Step 1: terms outside the Rosser sets with coprime product vanish
  have step1 : ∑ T ∈ (primesBelow w).powerset, tm σ D T *
        (((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p) =
      ∑ T ∈ ((primesBelow w).powerset).filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6),
        tm σ D T * (((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p) := by
    symm
    refine Finset.sum_filter_of_ne (fun T hT hne => ?_)
    by_cases hR : RosOK σ D (toDec T)
    · refine ⟨hR, ?_⟩
      by_contra hc
      exact (hne (by rw [hzero T hT hc, mul_zero])).elim
    · exact (hne (by rw [tm_zero_of_not σ D T hR, zero_mul])).elim
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (((primesBelow w).powerset.filter
        (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T1 h1 T2 h2 h
    have h1' := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).1
    have h2' := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).1
    exact prod_injOn (primesBelow w) hPpr (Finset.mem_coe.2 h1') (Finset.mem_coe.2 h2') h
  -- Step 2: triangle inequality
  have step2 : |∑ T ∈ ((primesBelow w).powerset).filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6),
        tm σ D T * (((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p)| ≤
      ∑ T ∈ ((primesBelow w).powerset).filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6),
        |((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_tm_le σ D T)
  -- Step 3: rewrite as a sum over the products, with the main term 1/q
  have step3 : ∑ T ∈ ((primesBelow w).powerset).filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6),
        |((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p| =
      ∑ q ∈ ((primesBelow w).powerset.filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6)).image (fun T => ∏ p ∈ T, p),
        |((S.filter fun n => q ∣ n).card : ℝ) - X / q| := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro T hT
    have hT' := Finset.mem_filter.1 hT
    rw [hcop T hT'.1 hT'.2.2]
  -- Step 4: the products are distinct, in `[1, D]`, coprime to 6, with prime factors `< w`
  have step4 : ∑ q ∈ ((primesBelow w).powerset.filter
          (fun T => RosOK σ D (toDec T) ∧ Nat.Coprime (∏ p ∈ T, p) 6)).image (fun T => ∏ p ∈ T, p),
        |((S.filter fun n => q ∣ n).card : ℝ) - X / q| ≤ rr S X D w := by
    unfold rr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hTP, hR, hc⟩ := Finset.mem_filter.1 hT
      have hTs : T ⊆ primesBelow w := Finset.mem_powerset.1 hTP
      have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPpr p (hTs hp)
      have hle : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D := prod_le_D σ w D T hTs hσ hD hR
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Finset.prod_pos (fun p hp => (hTp p hp).pos), Nat.le_floor hle⟩,
        hc, fun p hp hpd => ?_⟩
      exact ((mem_primesBelow w p).1 (hTs (prime_mem_of_dvd T hTp p hp hpd))).2
    · intro i _ _
      exact abs_nonneg _
  rw [step1]
  exact (step2.trans (step3.le.trans step4))

lemma main (S : Finset ℕ) (X D w : ℝ) (hS : ∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) (hD : 1 ≤ D) :
    (w ≤ D → X * ros false D w - rr S X D w ≤ ((rough S w).card : ℝ)) ∧
    ((rough S w).card : ℝ) ≤ X * ros true D w + rr S X D w := by
  have hro : ∀ σ : Bool, ros σ D w =
      ∑ T ∈ (primesBelow w).powerset, tm σ D T * ∏ p ∈ T, Palprimes.MT.gB 2 p :=
    fun σ => sub_form (Palprimes.MT.gB 2) (primesBelow w) σ D
  have hsplit : ∀ σ : Bool, ∑ T ∈ (primesBelow w).powerset, tm σ D T *
      ((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) =
      X * ros σ D w + ∑ T ∈ (primesBelow w).powerset, tm σ D T *
        (((S.filter fun n => (∏ p ∈ T, p) ∣ n).card : ℝ) - X * ∏ p ∈ T, Palprimes.MT.gB 2 p) := by
    intro σ
    rw [hro σ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  constructor
  · intro hwD
    have h1 := sand_false S w D hS
    have h2 := abs_le.1 (rem S X D w hS hD false (Or.inr hwD))
    rw [hsplit false] at h1
    linarith [h2.1]
  · have h1 := sand_true S w D hS
    have h2 := abs_le.1 (rem S X D w hS hD true (Or.inl rfl))
    rw [hsplit true] at h1
    linarith [h2.2]

end B2Cons.W01

theorem B2Cons.itemW01 : B2Cons.ItemW01 := by
  unfold B2Cons.ItemW01
  intro S X D w hS hD
  exact B2Cons.W01.main S X D w hS hD

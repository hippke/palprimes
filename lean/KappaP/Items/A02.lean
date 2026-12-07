import KappaP.Statements
import Palprimes.ExpSum.Collision
import KappaOmega2.Items.LK09_Core

namespace KappaP.A02
open Finset

set_option linter.style.longLine false

/-- The convolution coefficients `A_s = (g ∗ g)(s)` are nonnegative. -/
lemma cc_nonneg (X : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (s : ℕ) :
    0 ≤ KappaOmega2.LK09.cc X a s := by
  unfold KappaOmega2.LK09.cc
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact mul_nonneg (ha _) (ha _)
  · exact le_rfl

/-- Residue classes: at most `N / q + 1` elements of `range N` are congruent to `t` mod `q`. -/
lemma count_le (q N : ℕ) (hq : 0 < q) (t : ℤ) :
    ∑ s ∈ range N, (if (q : ℤ) ∣ t - s then (1 : ℝ) else 0) ≤ ((N / q + 1 : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have hcard : ((range N).filter (fun s : ℕ => (q : ℤ) ∣ t - s)).card ≤ N / q + 1 := by
    calc ((range N).filter (fun s : ℕ => (q : ℤ) ∣ t - s)).card
        ≤ (range (N / q + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun s : ℕ => s / q)
          · intro s hs
            simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
              Set.mem_setOf_eq, Finset.mem_range] at hs ⊢
            have := Nat.div_le_div_right (c := q) (le_of_lt hs.1)
            omega
          · intro s1 hs1 s2 hs2 heq
            simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
              Set.mem_setOf_eq] at hs1 hs2
            simp only at heq
            have hd : (q : ℤ) ∣ (s1 : ℤ) - s2 := by
              have h3 := dvd_sub hs2.2 hs1.2
              rwa [show t - (s2 : ℤ) - (t - (s1 : ℤ)) = (s1 : ℤ) - s2 by ring] at h3
            have hm : (s2 : ℤ) ≡ s1 [ZMOD q] := Int.modEq_iff_dvd.2 hd
            have hm2 : ((s2 % q : ℕ) : ℤ) = ((s1 % q : ℕ) : ℤ) := by
              push_cast
              exact hm
            have hm3 : s2 % q = s1 % q := by exact_mod_cast hm2
            calc s1 = q * (s1 / q) + s1 % q := (Nat.div_add_mod s1 q).symm
              _ = q * (s2 / q) + s2 % q := by rw [heq, hm3]
              _ = s2 := Nat.div_add_mod s2 q
      _ = N / q + 1 := Finset.card_range _
  exact_mod_cast hcard

/-- The same count with the summation variable on the left. -/
lemma count_le' (q N : ℕ) (hq : 0 < q) (t : ℤ) :
    ∑ s ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - t then (1 : ℝ) else 0) ≤ ((N / q + 1 : ℕ) : ℝ) := by
  calc ∑ s ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - t then (1 : ℝ) else 0)
      = ∑ s ∈ range N, (if (q : ℤ) ∣ t - (s : ℤ) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun s _ => by simp only [dvd_sub_comm])
    _ ≤ ((N / q + 1 : ℕ) : ℝ) := count_le q N hq t

/-- The pair sum with the divisibility condition, bounded by the diagonal times the count. -/
lemma pair_le (q N : ℕ) (hq : 0 < q) (g : ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) :
    ∑ s ∈ range N, ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s * g s' else 0)
      ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ s ∈ range N, g s ^ 2 := by
  have key : ∀ s s' : ℕ, 2 * (if (q : ℤ) ∣ (s : ℤ) - s' then g s * g s' else 0) ≤
      (if (q : ℤ) ∣ (s : ℤ) - s' then g s ^ 2 else 0) +
        (if (q : ℤ) ∣ (s : ℤ) - s' then g s' ^ 2 else 0) := by
    intro s s'
    split_ifs <;> nlinarith [sq_nonneg (g s - g s')]
  have hL : 2 * ∑ s ∈ range N, ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s * g s' else 0)
      ≤ ∑ s ∈ range N, ∑ s' ∈ range N, ((if (q : ℤ) ∣ (s : ℤ) - s' then g s ^ 2 else 0) +
        (if (q : ℤ) ∣ (s : ℤ) - s' then g s' ^ 2 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s' _
    exact key s s'
  simp only [Finset.sum_add_distrib] at hL
  have h1 : ∑ s ∈ range N, ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s ^ 2 else 0)
      ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ s ∈ range N, g s ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    calc ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s ^ 2 else 0)
        = g s ^ 2 * ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s' _
          split_ifs <;> ring
      _ ≤ g s ^ 2 * ((N / q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (count_le q N hq _) (sq_nonneg _)
      _ = ((N / q + 1 : ℕ) : ℝ) * g s ^ 2 := mul_comm _ _
  have h2 : ∑ s ∈ range N, ∑ s' ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s' ^ 2 else 0)
      ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ s ∈ range N, g s ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s' _
    calc ∑ s ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then g s' ^ 2 else 0)
        = g s' ^ 2 * ∑ s ∈ range N, (if (q : ℤ) ∣ (s : ℤ) - s' then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> ring
      _ ≤ g s' ^ 2 * ((N / q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (count_le' q N hq _) (sq_nonneg _)
      _ = ((N / q + 1 : ℕ) : ℝ) * g s' ^ 2 := mul_comm _ _
  linarith

/-- `‖G_X(γ)‖⁴ = ‖Σ_{s<2X-1} A_s e(sγ)‖²`. -/
lemma sum_gg_sq (X : ℕ) (hX : 1 ≤ X) (a : ℕ → ℝ) (γ : ℝ) :
    ‖KappaOmega2.Gg X a γ‖ ^ 4 =
      ‖∑ s ∈ range (2 * X - 1), ((KappaOmega2.LK09.cc X a s : ℝ) : ℂ) * Palprimes.ee ((s : ℝ) * γ)‖ ^ 2 := by
  have h1 : ‖KappaOmega2.Gg X a γ ^ 2‖ ^ 2 = ‖KappaOmega2.Gg X a γ‖ ^ 4 := by
    rw [norm_pow]
    ring
  rw [← h1, KappaOmega2.LK09.Gsq X hX a γ,
    Fin.sum_univ_eq_sum_range (fun s : ℕ => ((KappaOmega2.LK09.cc X a s : ℝ) : ℂ) * Palprimes.ee ((s : ℝ) * γ))]

/-- The coefficient on the lattice `b^e ℤ`. -/
noncomputable def fA (b e X : ℕ) (a : ℕ → ℝ) (z : ℤ) : ℝ :=
  KappaOmega2.LK09.cc X a ((z / (b : ℤ) ^ e).toNat)

lemma fA_nonneg (b e X : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (z : ℤ) : 0 ≤ fA b e X a z :=
  cc_nonneg X a ha _

lemma fA_mul (b e X : ℕ) (hb : 2 ≤ b) (a : ℕ → ℝ) (s : ℕ) :
    fA b e X a ((b : ℤ) ^ e * (s : ℤ)) = KappaOmega2.LK09.cc X a s := by
  unfold fA
  have hc : (b : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by omega)
  rw [Int.mul_ediv_cancel_left _ hc, Int.toNat_natCast]

/-- The lattice map `s ↦ b^e s` is injective. -/
lemma inj_lat (b e X : ℕ) (hb : 2 ≤ b) :
    ∀ s ∈ range (2 * X - 1), ∀ s' ∈ range (2 * X - 1),
      (b : ℤ) ^ e * (s : ℤ) = (b : ℤ) ^ e * (s' : ℤ) → s = s' := by
  intro s _ s' _ h
  have hc : (b : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by omega)
  exact_mod_cast mul_left_cancel₀ hc h

/-- One fourth power as a norm of a sum over the lattice `b^e ℤ`. -/
lemma step (b e X : ℕ) (hb : 2 ≤ b) (hX : 1 ≤ X) (a : ℕ → ℝ) (x : ℝ) :
    ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * x)‖ ^ 4 =
      ‖∑ z ∈ (range (2 * X - 1)).image (fun s : ℕ => (b : ℤ) ^ e * (s : ℤ)),
          (fA b e X a z : ℂ) * Palprimes.ee ((z : ℝ) * x)‖ ^ 2 := by
  have hsum : ∑ s ∈ range (2 * X - 1),
      ((KappaOmega2.LK09.cc X a s : ℝ) : ℂ) * Palprimes.ee ((s : ℝ) * ((b : ℝ) ^ e * x))
      = ∑ z ∈ (range (2 * X - 1)).image (fun s : ℕ => (b : ℤ) ^ e * (s : ℤ)),
          (fA b e X a z : ℂ) * Palprimes.ee ((z : ℝ) * x) := by
    rw [Finset.sum_image (inj_lat b e X hb)]
    apply Finset.sum_congr rfl
    intro s _
    rw [fA_mul b e X hb a s]
    have hr : ((s : ℝ) * ((b : ℝ) ^ e * x)) = ((((b : ℤ) ^ e * (s : ℤ) : ℤ) : ℝ) * x) := by
      push_cast
      ring
    rw [hr]
  rw [sum_gg_sq X hX a ((b : ℝ) ^ e * x), hsum]

end KappaP.A02

open Finset KappaP.A02 in
theorem KappaP.itemA02 : KappaP.ItemA02 := by
  intro b e X q β a hb hq hcop ha
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [KappaOmega2.Gg, KappaOmega2.mw4]
  have hc : (b : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by omega)
  have hqpos : 0 < q := hq
  have hcop' : IsCoprime (q : ℤ) ((b : ℤ) ^ e) :=
    IsCoprime.pow_right (Nat.isCoprime_iff_coprime.2 hcop)
  have hdiv : ∀ s s' : ℕ, (q : ℤ) ∣ (b : ℤ) ^ e * (s : ℤ) - (b : ℤ) ^ e * (s' : ℤ) →
      (q : ℤ) ∣ (s : ℤ) - (s' : ℤ) := by
    intro s s' h
    rw [← mul_sub] at h
    exact hcop'.dvd_of_dvd_mul_left h
  have hL : ∑ h ∈ range q, ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / q + β))‖ ^ 4
      = ∑ h ∈ range q, ‖∑ z ∈ (range (2 * X - 1)).image (fun s : ℕ => (b : ℤ) ^ e * (s : ℤ)),
          (fA b e X a z : ℂ) * Palprimes.ee ((z : ℝ) * ((h : ℝ) / q + β))‖ ^ 2 :=
    Finset.sum_congr rfl (fun h _ => step b e X hb hX a _)
  rw [hL]
  have hC := Palprimes.sum_sq_fourier_le_collision q hqpos
    ((range (2 * X - 1)).image (fun s : ℕ => (b : ℤ) ^ e * (s : ℤ))) (fA b e X a)
    (fA_nonneg b e X a ha) β
  refine hC.trans ?_
  have hI := inj_lat b e X hb
  simp only [Finset.sum_image hI, fA_mul b e X hb a]
  have hle : ∀ s s' : ℕ,
      (if (q : ℤ) ∣ (b : ℤ) ^ e * (s : ℤ) - (b : ℤ) ^ e * (s' : ℤ)
        then KappaOmega2.LK09.cc X a s * KappaOmega2.LK09.cc X a s' else 0)
      ≤ (if (q : ℤ) ∣ (s : ℤ) - (s' : ℤ)
        then KappaOmega2.LK09.cc X a s * KappaOmega2.LK09.cc X a s' else 0) := by
    intro s s'
    by_cases h1 : (q : ℤ) ∣ (b : ℤ) ^ e * (s : ℤ) - (b : ℤ) ^ e * (s' : ℤ)
    · rw [if_pos h1, if_pos (hdiv s s' h1)]
    · rw [if_neg h1]
      split_ifs
      · exact mul_nonneg (cc_nonneg X a ha _) (cc_nonneg X a ha _)
      · exact le_rfl
  have hD := pair_le q (2 * X - 1) hqpos (KappaOmega2.LK09.cc X a) (cc_nonneg X a ha)
  have hstep := le_trans (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => hle s s') hD
  have hn : q * ((2 * X - 1) / q + 1) ≤ q + 4 * X := by
    have := Nat.mul_div_le (2 * X - 1) q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hR : (q : ℝ) * ((((2 * X - 1) / q + 1 : ℕ)) : ℝ) ≤ (q : ℝ) + 4 * (X : ℝ) := by
    exact_mod_cast hn
  have hS : 0 ≤ ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s ^ 2 :=
    Finset.sum_nonneg (fun s _ => sq_nonneg _)
  rw [KappaOmega2.LK09.mw4_eq]
  calc (q : ℝ) * ∑ s ∈ range (2 * X - 1), ∑ s' ∈ range (2 * X - 1),
        (if (q : ℤ) ∣ (b : ℤ) ^ e * (s : ℤ) - (b : ℤ) ^ e * (s' : ℤ)
          then KappaOmega2.LK09.cc X a s * KappaOmega2.LK09.cc X a s' else 0)
      ≤ (q : ℝ) * (((2 * X - 1) / q + 1 : ℕ) : ℝ) * ∑ s ∈ range (2 * X - 1),
          KappaOmega2.LK09.cc X a s ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg q)
    _ ≤ ((q : ℝ) + 4 * (X : ℝ)) * ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s ^ 2 :=
        mul_le_mul_of_nonneg_right hR hS

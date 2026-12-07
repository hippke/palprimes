import B2Cons.Statements

namespace B2Cons.W07

open Finset

lemma gB_two_of_lt {p : ℕ} (hp : p.Prime) (h6 : 6 < p) : Palprimes.MT.gB 2 p = 1 / (p : ℝ) :=
  Palprimes.MT.gB_eq 2 p le_rfl hp (by rw [show Palprimes.bigB 2 = 6 from rfl]; exact h6)

lemma mem_primesZU' {z u : ℝ} {p : ℕ} :
    p ∈ B2Cons.primesZU z u ↔ (p.Prime ∧ (p : ℝ) < u) ∧ z ≤ (p : ℝ) := by
  unfold B2Cons.primesZU
  rw [Finset.mem_filter, Palprimes.Greaves.mem_primesBelow]

lemma sum_le_add_of_subset (s t : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) (hf : ∀ p, 0 ≤ f p)
    (h : s ⊆ insert x t) : ∑ p ∈ s, f p ≤ ∑ p ∈ t, f p + f x := by
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ insert x t, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hf i)
    _ ≤ ∑ p ∈ t, f p + f x := by
        by_cases hx : x ∈ t
        · rw [Finset.insert_eq_of_mem hx]; linarith [hf x]
        · rw [Finset.sum_insert hx]; linarith

end B2Cons.W07

open Finset

theorem B2Cons.itemW07 : B2Cons.ItemW07 := by
  unfold B2Cons.ItemW07
  intro a v ρ ha hav hv1 hρ
  obtain ⟨C, hC⟩ := Palprimes.mertens2_interval
  have hρne : ρ ≠ 0 := hρ.ne'
  obtain ⟨X₀, hX8, hX4, hXe⟩ : ∃ X₀ : ℝ, 8 ≤ X₀ ∧ 4 / ρ ≤ X₀ ∧ Real.exp (2 * |C| / ρ) ≤ X₀ :=
    ⟨max (max 8 (4 / ρ)) (Real.exp (2 * |C| / ρ)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  refine ⟨max 2 (X₀ ^ a⁻¹), fun y hy => ?_⟩
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
  have hyX : X₀ ^ a⁻¹ ≤ y := le_trans (le_max_right _ _) hy
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hX0 : 0 < X₀ := by linarith
  have hXy : X₀ ≤ y ^ a := by
    have h1 : (X₀ ^ a⁻¹) ^ a ≤ y ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hyX ha.le
    rwa [Real.rpow_inv_rpow hX0.le ha.ne'] at h1
  have hXpos : 0 < y ^ a := by linarith
  have hX8' : (8 : ℝ) ≤ y ^ a := le_trans hX8 hXy
  have hX2 : (2 : ℝ) ≤ y ^ a := by linarith
  have hTX : y ^ a ≤ y ^ v := Real.rpow_le_rpow_of_exponent_le hy1.le hav.le
  have hv0 : 0 < v := by linarith
  have hTpos : 0 < y ^ v := lt_of_lt_of_le hXpos hTX
  -- the floors
  have hm_le : ((⌊y ^ a⌋₊ : ℕ) : ℝ) ≤ y ^ a := Nat.floor_le hXpos.le
  have hm_lt : y ^ a < ((⌊y ^ a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm6 : (6 : ℝ) < ((⌊y ^ a⌋₊ : ℕ) : ℝ) := by linarith
  have hmpos : (0 : ℝ) < ((⌊y ^ a⌋₊ : ℕ) : ℝ) := by linarith
  have hmM : ⌊y ^ a⌋₊ ≤ ⌊y ^ v⌋₊ := Nat.floor_le_floor hTX
  have hmM' : ((⌊y ^ a⌋₊ : ℕ) : ℝ) ≤ ((⌊y ^ v⌋₊ : ℕ) : ℝ) := by exact_mod_cast hmM
  -- the prime sum with weights gB 2 equals the sum of 1/p
  have hS : ∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), Palprimes.MT.gB 2 p =
      ∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [B2Cons.W07.mem_primesZU'] at hp
    apply B2Cons.W07.gB_two_of_lt hp.1.1
    have h6 : (6 : ℝ) < p := by linarith [hp.2]
    exact_mod_cast h6
  -- A ⊆ {m} ∪ B and B ⊆ {M} ∪ A, with m = ⌊y^a⌋₊, M = ⌊y^v⌋₊, B = primes in (m, M]
  have hsub1 : B2Cons.primesZU (y ^ a) (y ^ v) ⊆
      insert ⌊y ^ a⌋₊ (Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊)) := by
    intro p hp
    rw [B2Cons.W07.mem_primesZU'] at hp
    obtain ⟨⟨hpp, hpv⟩, hpa⟩ := hp
    have hpm : ⌊y ^ a⌋₊ ≤ p := by
      have : ((⌊y ^ a⌋₊ : ℕ) : ℝ) ≤ p := le_trans hm_le hpa
      exact_mod_cast this
    have hpM : p ≤ ⌊y ^ v⌋₊ := Nat.le_floor hpv.le
    by_cases hpe : p = ⌊y ^ a⌋₊
    · rw [hpe]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨lt_of_le_of_ne hpm (Ne.symm hpe), hpM⟩, hpp⟩
  have hsub2 : Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊) ⊆
      insert ⌊y ^ v⌋₊ (B2Cons.primesZU (y ^ a) (y ^ v)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hmp, hpM⟩, hpp⟩ := hp
    by_cases hpe : p = ⌊y ^ v⌋₊
    · rw [hpe]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [B2Cons.W07.mem_primesZU']
      refine ⟨⟨hpp, ?_⟩, ?_⟩
      · have h0 : p < ⌊y ^ v⌋₊ := lt_of_le_of_ne hpM hpe
        have h1 : (p : ℝ) < ((⌊y ^ v⌋₊ : ℕ) : ℝ) := by exact_mod_cast h0
        have h2 : ((⌊y ^ v⌋₊ : ℕ) : ℝ) ≤ y ^ v := Nat.floor_le hTpos.le
        linarith
      · have hmp' : ⌊y ^ a⌋₊ + 1 ≤ p := hmp
        have h4 : ((⌊y ^ a⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmp'
        linarith
  have hf : ∀ p : ℕ, (0 : ℝ) ≤ 1 / (p : ℝ) := fun p => by positivity
  have hA_le : ∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ) +
        (1 : ℝ) / ((⌊y ^ a⌋₊ : ℕ) : ℝ) :=
    B2Cons.W07.sum_le_add_of_subset _ _ (fun p : ℕ => (1 : ℝ) / (p : ℝ)) _ hf hsub1
  have hB_le : ∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) +
        (1 : ℝ) / ((⌊y ^ v⌋₊ : ℕ) : ℝ) :=
    B2Cons.W07.sum_le_add_of_subset _ _ (fun p : ℕ => (1 : ℝ) / (p : ℝ)) _ hf hsub2
  have hMm : (1 : ℝ) / ((⌊y ^ v⌋₊ : ℕ) : ℝ) ≤ 1 / ((⌊y ^ a⌋₊ : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hmpos hmM'
  have hmX : (1 : ℝ) / ((⌊y ^ a⌋₊ : ℕ) : ℝ) ≤ 2 / y ^ a := by
    rw [div_le_div_iff₀ hmpos hXpos]
    linarith
  have hdiff : |∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) -
      ∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ)| ≤ 2 / y ^ a := by
    rw [abs_le]
    constructor <;> linarith
  -- the error terms are at most ρ/2
  have h2X : 2 / y ^ a ≤ ρ / 2 := by
    rw [div_le_iff₀ hXpos]
    have h4 : 4 ≤ y ^ a * ρ := (div_le_iff₀ hρ).1 (le_trans hX4 hXy)
    have e : ρ / 2 * y ^ a = y ^ a * ρ / 2 := by ring
    rw [e]
    linarith
  have hC' := hC (y ^ a) (y ^ v) hX2 hTX
  have hΔ : Real.log (Real.log (y ^ v)) - Real.log (Real.log (y ^ a)) = Real.log (v / a) := by
    rw [Real.log_div hv0.ne' ha.ne', Real.log_rpow hy0 v, Real.log_rpow hy0 a,
      Real.log_mul hv0.ne' hlogy.ne', Real.log_mul ha.ne' hlogy.ne']
    ring
  have hlogX : 2 * |C| / ρ ≤ Real.log (y ^ a) := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans hXe hXy)
    rwa [Real.log_exp] at this
  have hlogXpos : 0 < Real.log (y ^ a) := Real.log_pos (by linarith)
  have h2C : C / Real.log (y ^ a) ≤ ρ / 2 := by
    have hk : ρ / 2 * (2 * |C| / ρ) = |C| := by field_simp
    have hm := mul_le_mul_of_nonneg_left hlogX (by linarith : (0 : ℝ) ≤ ρ / 2)
    have hCle : C / Real.log (y ^ a) ≤ |C| / Real.log (y ^ a) :=
      div_le_div_of_nonneg_right (le_abs_self C) hlogXpos.le
    have : |C| / Real.log (y ^ a) ≤ ρ / 2 := by
      rw [div_le_iff₀ hlogXpos]
      linarith
    linarith
  -- assemble
  rw [hS, ← hΔ]
  have hsplit : ∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) -
      (Real.log (Real.log (y ^ v)) - Real.log (Real.log (y ^ a))) =
      (∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) -
        ∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ) -
        (Real.log (Real.log (y ^ v)) - Real.log (Real.log (y ^ a)))) := by ring
  rw [hsplit]
  have hB : |∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ) -
      (Real.log (Real.log (y ^ v)) - Real.log (Real.log (y ^ a)))| ≤ ρ / 2 :=
    le_trans hC' h2C
  have htri := abs_add_le
    (∑ p ∈ B2Cons.primesZU (y ^ a) (y ^ v), (1 : ℝ) / (p : ℝ) -
      ∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ))
    (∑ p ∈ Finset.filter Nat.Prime (Ioc ⌊y ^ a⌋₊ ⌊y ^ v⌋₊), (1 : ℝ) / (p : ℝ) -
      (Real.log (Real.log (y ^ v)) - Real.log (Real.log (y ^ a))))
  linarith [hdiff, h2X, hB, htri]

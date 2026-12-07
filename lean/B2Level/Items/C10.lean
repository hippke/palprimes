import B2Level.Statements

namespace B2Level.C10
open B2Level Finset

lemma relStates_mem_rep :
    ∀ s ∈ relStates, ∃ i ∈ Finset.range 60,
      s = repStates.getD i (0, 0) ∨ s = -repStates.getD i (0, 0) := by
  decide +kernel

lemma repStates_idx_pos :
    ∀ i ∈ Finset.range 60,
      idxS (repStates.getD i (0, 0)) = i := by
  decide +kernel

lemma repStates_idx_neg :
    ∀ i ∈ Finset.range 60,
      idxS (-repStates.getD i (0, 0)) = i := by
  decide +kernel

lemma rowsN_bounds :
    ∀ i ∈ Finset.range 60, ∀ e ∈ rowsN.getD i [], e.1 ≤ 10 ∧ e.2 < 60 := by
  decide +kernel

lemma wR_rep (L : Level) {i : ℕ} (hi : i < 60) :
    wR L (repStates.getD i (0, 0)) = (L.w.getD i 0 : ℝ) / 10 ^ 8 := by
  unfold wR
  rw [repStates_idx_pos i (Finset.mem_range.mpr hi)]

lemma wR_neg_rep (L : Level) {i : ℕ} (hi : i < 60) :
    wR L (-repStates.getD i (0, 0)) = (L.w.getD i 0 : ℝ) / 10 ^ 8 := by
  unfold wR
  rw [repStates_idx_neg i (Finset.mem_range.mpr hi)]

lemma wR_even (L : Level) : ∀ s ∈ relStates, wR L (-s) = wR L s := by
  intro s hs
  obtain ⟨i, hi, rfl | rfl⟩ := relStates_mem_rep s hs
  · have hi' : i < 60 := Finset.mem_range.mp hi
    rw [wR_neg_rep L hi', wR_rep L hi']
  · have hi' : i < 60 := Finset.mem_range.mp hi
    rw [neg_neg, wR_rep L hi', wR_neg_rep L hi']

lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma list_map_sum_natCast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

lemma list_map_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun x => f x / c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_div, ih]

lemma list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    simp [ih]

lemma factorial_dvd_479001600 :
    ∀ k ∈ Finset.range 13, 479001600 / Nat.factorial k * Nat.factorial k = 479001600 := by
  decide

lemma expNum_le (g : ℕ) :
    (expNum g : ℝ) / (10 ^ 84 * 479001600) ≤ Real.exp ((g : ℝ) / 10 ^ 7) := by
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) / 10 ^ 7 by positivity) 13
  have heq : (expNum g : ℝ) / (10 ^ 84 * 479001600) =
      ∑ k ∈ Finset.range 13, ((g : ℝ) / 10 ^ 7) ^ k / (Nat.factorial k : ℝ) := by
    unfold expNum
    rw [list_range_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk13 : k < 13 := Finset.mem_range.mp hk
    have hfac : ((479001600 / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ) = 479001600 := by
      exact_mod_cast factorial_dvd_479001600 k hk
    have hpow : (10 : ℝ) ^ (7 * (12 - k)) * ((10 : ℝ) ^ 7) ^ k = (10 : ℝ) ^ 84 := by
      rw [← pow_mul, ← pow_add, show 7 * (12 - k) + 7 * k = 84 by omega]
    rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc ((g : ℝ) ^ k * 10 ^ (7 * (12 - k)) * ↑(479001600 / k.factorial)) * ((10 ^ 7) ^ k * ↑k.factorial)
        = (g : ℝ) ^ k * (10 ^ (7 * (12 - k)) * (10 ^ 7) ^ k) * (↑(479001600 / k.factorial) * ↑k.factorial) := by ring
      _ = (g : ℝ) ^ k * 10 ^ 84 * 479001600 := by rw [hpow, hfac]
      _ = (g : ℝ) ^ k * (10 ^ 84 * 479001600) := by ring
  rw [heq]
  exact hexp

end B2Level.C10

theorem B2Level.itemC10 : B2Level.ItemC10 := by
  intro hD hC09 L hOK
  simp only [B2Level.levelOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hOK
  rcases hOK with ⟨hw, hrow⟩
  have hbounds : ∀ s ∈ B2Level.relStates, 1 ≤ B2Level.wR L s ∧ B2Level.wR L s ≤ 3 * 10 ^ 6 := by
    intro s hs
    obtain ⟨i, hi, rfl | rfl⟩ := B2Level.C10.relStates_mem_rep s hs
    · have hi' : i < 60 := Finset.mem_range.mp hi
      rw [B2Level.C10.wR_rep L hi']
      obtain ⟨hlo, hhi⟩ := hw i hi'
      have hlo' : (10 ^ 8 : ℝ) ≤ (L.w.getD i 0 : ℝ) := by exact_mod_cast hlo
      have hhi' : (L.w.getD i 0 : ℝ) ≤ 3 * 10 ^ 14 := by exact_mod_cast hhi
      constructor <;> linarith
    · have hi' : i < 60 := Finset.mem_range.mp hi
      rw [B2Level.C10.wR_neg_rep L hi']
      obtain ⟨hlo, hhi⟩ := hw i hi'
      have hlo' : (10 ^ 8 : ℝ) ≤ (L.w.getD i 0 : ℝ) := by exact_mod_cast hlo
      have hhi' : (L.w.getD i 0 : ℝ) ≤ 3 * 10 ^ 14 := by exact_mod_cast hhi
      constructor <;> linarith
  refine ⟨hbounds, ?_⟩
  intro r hr_even hr_le s hs
  obtain ⟨i, hi, hs_rep⟩ := B2Level.C10.relStates_mem_rep s hs
  have hi' : i < 60 := Finset.mem_range.mp hi
  rw [hC09 hD r (B2Level.wR L) hr_even (B2Level.C10.wR_even L) i hi' s hs_rep]
  have hw_s : B2Level.wR L s = (L.w.getD i 0 : ℝ) / 10 ^ 8 := by
    rcases hs_rep with rfl | rfl
    · exact B2Level.C10.wR_rep L hi'
    · exact B2Level.C10.wR_neg_rep L hi'
  have hw_nn : 0 ≤ B2Level.wR L s := by
    have h1 := (hbounds s hs).1
    linarith
  have hsum_le :
      ((B2Level.rowsN.getD i []).map fun e => r (e.1 : ℤ) * B2Level.wR L (B2Level.repStates.getD e.2 (0, 0))).sum ≤
        (((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) / 10 ^ 15 := by
    rw [B2Level.C10.list_map_sum_natCast, B2Level.C10.list_map_sum_div]
    apply B2Level.C10.list_map_sum_le
    intro e he
    obtain ⟨he1, he2⟩ := B2Level.C10.rowsN_bounds i hi e he
    have hr_e : r (e.1 : ℤ) ≤ (B2Level.tauN L e.1 : ℝ) / 10 ^ 7 := hr_le e.1 he1
    have hw_e : B2Level.wR L (B2Level.repStates.getD e.2 (0, 0)) = (L.w.getD e.2 0 : ℝ) / 10 ^ 8 :=
      B2Level.C10.wR_rep L he2
    have hw_e_nn : (0 : ℝ) ≤ (L.w.getD e.2 0 : ℝ) / 10 ^ 8 := by positivity
    rw [hw_e]
    calc r (e.1 : ℤ) * ((L.w.getD e.2 0 : ℝ) / 10 ^ 8)
        ≤ ((B2Level.tauN L e.1 : ℝ) / 10 ^ 7) * ((L.w.getD e.2 0 : ℝ) / 10 ^ 8) :=
          mul_le_mul_of_nonneg_right hr_e hw_e_nn
      _ = ((B2Level.tauN L e.1 * L.w.getD e.2 0 : ℕ) : ℝ) / 10 ^ 15 := by
          push_cast; ring
  have hrow_r :
      (((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) * (10 ^ 84 * 479001600) ≤
        (B2Level.expNum L.g : ℝ) * ((L.w.getD i 0 : ℝ) * 10 ^ 7) := by
    exact_mod_cast hrow i hi'
  have hrow_div :
      (((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) / 10 ^ 15 ≤
        ((B2Level.expNum L.g : ℝ) / (10 ^ 84 * 479001600)) * ((L.w.getD i 0 : ℝ) / 10 ^ 8) := by
    have h1 : (((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) / 10 ^ 15 =
        ((((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) * (10 ^ 84 * 479001600)) /
          (10 ^ 15 * (10 ^ 84 * 479001600)) := by ring
    have h2 : ((B2Level.expNum L.g : ℝ) / (10 ^ 84 * 479001600)) * ((L.w.getD i 0 : ℝ) / 10 ^ 8) =
        ((B2Level.expNum L.g : ℝ) * ((L.w.getD i 0 : ℝ) * 10 ^ 7)) / (10 ^ 15 * (10 ^ 84 * 479001600)) := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hrow_r (by positivity)
  have hexp := B2Level.C10.expNum_le L.g
  have hgR : B2Level.gR L = (L.g : ℝ) / 10 ^ 7 := rfl
  calc ((B2Level.rowsN.getD i []).map fun e => r (e.1 : ℤ) * B2Level.wR L (B2Level.repStates.getD e.2 (0, 0))).sum
      ≤ (((B2Level.rowsN.getD i []).map fun e => B2Level.tauN L e.1 * L.w.getD e.2 0).sum : ℝ) / 10 ^ 15 := hsum_le
    _ ≤ ((B2Level.expNum L.g : ℝ) / (10 ^ 84 * 479001600)) * ((L.w.getD i 0 : ℝ) / 10 ^ 8) := hrow_div
    _ = ((B2Level.expNum L.g : ℝ) / (10 ^ 84 * 479001600)) * B2Level.wR L s := by rw [hw_s]
    _ ≤ Real.exp (B2Level.gR L) * B2Level.wR L s := by
        rw [hgR]
        exact mul_le_mul_of_nonneg_right hexp hw_nn

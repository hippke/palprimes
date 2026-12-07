import B2Level.Statements

set_option linter.style.longLine false
set_option maxHeartbeats 4000000

open Finset

namespace B2Level.C09

/-- The target of a run step from `s` with letter `d`. -/
def tgt (s : ℤ × ℤ) (d : ℤ) : ℤ × ℤ := ((s.1 + d) / 2, 2 * s.2 + d)

/-- A step from `s` with letter `d` is allowed: parity and the target is relevant. -/
def ok (s : ℤ × ℤ) (d : ℤ) : Bool := decide ((s.1 + d) % 2 = 0) && relB (tgt s d)

lemma relB_iff (t : ℤ × ℤ) : relB t = true ↔
    (-9 ≤ t.1 ∧ t.1 ≤ 9 ∧ -9 ≤ t.2 ∧ t.2 ≤ 9 ∧ (t.1 + t.2) % 3 = 0 ∧
      ¬(t.1 = 9 ∧ t.2 = -9) ∧ ¬(t.1 = -9 ∧ t.2 = 9)) := by
  unfold relB
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  tauto

lemma relB_neg (t : ℤ × ℤ) : relB (-t) = relB t := by
  rw [Bool.eq_iff_iff, relB_iff, relB_iff]
  simp only [Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro ⟨a, b, c, d, e, f, g⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> omega
  · rintro ⟨a, b, c, d, e, f, g⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> omega

lemma mem_rel (t : ℤ × ℤ) : t ∈ relStates ↔ relB t = true := by
  unfold relStates
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [relB_iff] at h
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩

lemma ok_mem {s : ℤ × ℤ} {d : ℤ} (h : ok s d = true) : tgt s d ∈ relStates := by
  unfold ok at h
  rw [Bool.and_eq_true] at h
  exact (mem_rel _).2 h.2

lemma run1 (g : ℤ × ℤ → ℝ) (s : ℤ × ℤ) (d : ℤ) :
    runW g s [d] = if ok s d = true then g (tgt s d) else 0 := by
  have key : (2 ∣ s.1 + d ∧ tgt s d ∈ relStates) ↔ ok s d = true := by
    unfold ok
    rw [Bool.and_eq_true, decide_eq_true_eq, mem_rel]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  by_cases h : ok s d = true
  · have h2 := key.2 h
    have e : runW g s [d] = g (tgt s d) := by
      show (if 2 ∣ s.1 + d ∧ tgt s d ∈ relStates then runW g (tgt s d) [] else 0) = g (tgt s d)
      rw [ite_eq_left h2]
      rfl
    rw [e, ite_eq_left h]
  · have e : runW g s [d] = 0 := by
      show (if 2 ∣ s.1 + d ∧ tgt s d ∈ relStates then runW g (tgt s d) [] else 0) = 0
      rw [ite_eq_right (fun h2 => h (key.1 h2))]
    rw [e, ite_eq_right h]

lemma tgt_neg (s : ℤ × ℤ) (d : ℤ) (hp : (s.1 + -d) % 2 = 0) : tgt (-s) d = -tgt s (-d) := by
  refine Prod.ext ?_ ?_ <;> simp only [tgt, Prod.fst_neg, Prod.snd_neg] <;> omega

lemma ok_neg (s : ℤ × ℤ) (d : ℤ) : ok (-s) d = ok s (-d) := by
  have hpar : decide (((-s).1 + d) % 2 = 0) = decide ((s.1 + -d) % 2 = 0) := by
    apply decide_eq_decide.mpr
    simp only [Prod.fst_neg]
    constructor <;> intro h <;> omega
  unfold ok
  rw [hpar]
  by_cases hp : (s.1 + -d) % 2 = 0
  · rw [tgt_neg s d hp, relB_neg]
  · simp [hp]

lemma rep_fix : ∀ t ∈ relStates, repStates.getD (idxS t) (0, 0) = t ∨ repStates.getD (idxS t) (0, 0) = -t := by
  decide +kernel

lemma rep_W (W : ℤ × ℤ → ℝ) (hW : ∀ s ∈ relStates, W (-s) = W s) :
    ∀ t ∈ relStates, W (repStates.getD (idxS t) (0, 0)) = W t := by
  intro t ht
  rcases rep_fix t ht with h | h
  · rw [h]
  · rw [h, hW t ht]

lemma r_natAbs (r : ℤ → ℝ) (hr : ∀ d, r (-d) = r d) (d : ℤ) : r ((d.natAbs : ℕ) : ℤ) = r d := by
  rcases Int.natAbs_eq d with h | h
  · exact (congrArg r h).symm
  · calc r ((d.natAbs : ℕ) : ℤ) = r (-((d.natAbs : ℕ) : ℤ)) := (hr _).symm
      _ = r d := by rw [← h]

lemma range_sum (f : ℤ → ℝ) :
    ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), f d = ((List.range 21).map fun t : ℕ => f ((t : ℤ) - 10)).sum := by
  have hI : Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ) = (((List.range 21).map fun t : ℕ => (t : ℤ) - 10)).toFinset := by
    decide +kernel
  have hnd : ((List.range 21).map fun t : ℕ => (t : ℤ) - 10).Nodup := by decide +kernel
  rw [hI, List.sum_toFinset f hnd, List.map_map]
  rfl

lemma lhs_list (r : ℤ → ℝ) (W : ℤ × ℤ → ℝ) (s : ℤ × ℤ) :
    ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW W s [d] =
      ((List.range 21).map fun t : ℕ =>
        r ((t : ℤ) - 10) * (if ok s ((t : ℤ) - 10) = true then W (tgt s ((t : ℤ) - 10)) else 0)).sum := by
  rw [range_sum (fun d => r d * runW W s [d])]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [run1]

lemma run_neg (W : ℤ × ℤ → ℝ) (hW : ∀ s ∈ relStates, W (-s) = W s) (s : ℤ × ℤ) (a : ℤ) :
    runW W (-s) [a] = runW W s [-a] := by
  rw [run1, run1, ok_neg]
  by_cases h : ok s (-a) = true
  · rw [ite_eq_left h, ite_eq_left h]
    have hp : (s.1 + -a) % 2 = 0 := by
      unfold ok at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    rw [tgt_neg s a hp]
    exact hW _ (ok_mem h)
  · simp [h]

lemma neg_sum (r : ℤ → ℝ) (hr : ∀ d, r (-d) = r d) (W : ℤ × ℤ → ℝ) (hW : ∀ s ∈ relStates, W (-s) = W s)
    (s : ℤ × ℤ) :
    ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW W (-s) [d] =
      ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW W s [d] := by
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    rw [hr a, run_neg W hW s a]

lemma getD_map_of_lt {α β : Type} (L : List α) (F : α → List β) (x : α) (i : ℕ) (hi : i < L.length) :
    (L.map F).getD i [] = F (L.getD i x) := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma rowC_eq (i : ℕ) (hi : i < 60) :
    rowsC.getD i [] = (List.range 21).filterMap fun t : ℕ =>
      if ok (repStates.getD i (0, 0)) ((t : ℤ) - 10) = true then
        some ((((t : ℤ) - 10).natAbs), idxS (tgt (repStates.getD i (0, 0)) ((t : ℤ) - 10)))
      else none := by
  have hlen : i < repStates.length := by
    have h60 : repStates.length = 60 := by decide +kernel
    omega
  unfold rowsC
  rw [getD_map_of_lt _ _ (0, 0) i hlen]
  rfl

lemma filterMap_sum (φ : ℕ × ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℕ × ℕ) (l : List ℕ) :
    ((l.filterMap fun t => if p t then some (g t) else none).map φ).sum =
      (l.map fun t => if p t then φ (g t) else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => by_cases h : p t <;> simp [h, ih]

lemma rep_sum (r : ℤ → ℝ) (hr : ∀ d, r (-d) = r d) (W : ℤ × ℤ → ℝ) (hW : ∀ s ∈ relStates, W (-s) = W s)
    (i : ℕ) (hi : i < 60) :
    ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW W (repStates.getD i (0, 0)) [d] =
      ((rowsC.getD i []).map fun e => r (e.1 : ℤ) * W (repStates.getD e.2 (0, 0))).sum := by
  rw [lhs_list, rowC_eq i hi, filterMap_sum]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  by_cases h : ok (repStates.getD i (0, 0)) ((t : ℤ) - 10) = true
  · simp only [h, ite_true]
    rw [r_natAbs r hr, rep_W W hW _ (ok_mem h)]
  · simp only [ite_eq_right h, mul_zero]

end B2Level.C09

theorem B2Level.itemC09 : B2Level.ItemC09 := by
  intro hD r W hr hW i hi s hs
  have hD' : B2Level.rowsC = B2Level.rowsN := hD
  rw [← hD']
  rcases hs with rfl | rfl
  · exact B2Level.C09.rep_sum r hr W hW i hi
  · rw [B2Level.C09.neg_sum r hr W hW]
    exact B2Level.C09.rep_sum r hr W hW i hi

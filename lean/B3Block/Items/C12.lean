import B3Block.Statements

namespace B3Block.C12
open B3Block Finset

/-- A move `s ↦ ((s.1 + d) / 3, 3 * s.2 + d)` between relevant states with `|d| ≤ 2` has `d = 0`. -/
lemma move_zero (s : ℤ × ℤ) (hs : s ∈ relStates) (d : ℤ) (h1 : -2 ≤ d) (h2 : d ≤ 2)
    (h : 3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates) : d = 0 := by
  have key : ∀ s ∈ relStates, ∀ d ∈ Finset.Icc (-2 : ℤ) 2,
      (3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates) → d = 0 := by
    decide
  exact key s hs d (Finset.mem_Icc.2 ⟨h1, h2⟩) h

/-- Along a run of letters in `[-2, 2]` with nonzero weight, every letter is `0`. -/
lemma runW_all_zero (l : List ℤ) : ∀ (s : ℤ × ℤ), s ∈ relStates → (∀ d ∈ l, -2 ≤ d ∧ d ≤ 2) →
    runW (fun _ => 1) s l ≠ 0 → ∀ d ∈ l, d = 0 := by
  induction l with
  | nil =>
    intro s _ _ _ d hd
    simp at hd
  | cons a l ih =>
    intro s hs hb hne d hd
    have ha : -2 ≤ a ∧ a ≤ 2 := hb a (by simp)
    have hc : 3 ∣ s.1 + a ∧ ((s.1 + a) / 3, 3 * s.2 + a) ∈ relStates := by
      by_contra hc
      apply hne
      simp only [runW, ite_eq_right hc]
    have ha0 : a = 0 := move_zero s hs a ha.1 ha.2 hc
    have hne' : runW (fun _ => 1) ((s.1 + a) / 3, 3 * s.2 + a) l ≠ 0 := by
      intro h0
      apply hne
      simp only [runW, ite_eq_left hc, h0]
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact ha0
    · exact ih _ hc.2 (fun e he => hb e (List.mem_cons_of_mem _ he)) hne' d hd'

end B3Block.C12

theorem B3Block.itemC12 : B3Block.ItemC12 := by
  intro n v _hn hv hv0 s hs
  by_contra hne
  have hb : ∀ d ∈ List.ofFn v, -2 ≤ d ∧ d ≤ 2 := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    unfold box at hv
    have hi := Fintype.mem_piFinset.1 hv i
    simp only [Finset.mem_Icc] at hi
    push_cast at hi
    exact hi
  apply hv0
  funext i
  exact B3Block.C12.runW_all_zero (List.ofFn v) s hs hb hne (v i) (by simp)

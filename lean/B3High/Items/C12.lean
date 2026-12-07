import B3High.Statements

namespace B3High.C12
open B3High Finset

def dep (s : ℤ × ℤ) : ℕ :=
  if s ∈ ({(5, -1), (-5, 1)} : Finset (ℤ × ℤ)) then 2
  else if s ∈ ({(6, 2), (-6, -2), (3, 1), (-3, -1), (2, -2), (-2, 2)} : Finset (ℤ × ℤ)) then 1
  else 0

lemma dep_le_two (s : ℤ × ℤ) : dep s ≤ 2 := by
  unfold dep
  split_ifs <;> omega

lemma step_prop (s : ℤ × ℤ) (hs : s ∈ relStates) (d : ℤ) (h1 : -2 ≤ d) (h2 : d ≤ 2)
    (h : 3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates) :
    (s = (0, 0) ∧ d = 0) ∨
      (s ≠ (0, 0) ∧ ((s.1 + d) / 3, 3 * s.2 + d) ≠ (0, 0) ∧
        dep ((s.1 + d) / 3, 3 * s.2 + d) < dep s) := by
  have key : ∀ s ∈ relStates, ∀ d ∈ Finset.Icc (-2 : ℤ) 2,
      (3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates) →
        (s = (0, 0) ∧ d = 0) ∨
          (s ≠ (0, 0) ∧ ((s.1 + d) / 3, 3 * s.2 + d) ≠ (0, 0) ∧
            dep ((s.1 + d) / 3, 3 * s.2 + d) < dep s) := by
    decide +kernel
  exact key s hs d (Finset.mem_Icc.2 ⟨h1, h2⟩) h

lemma runW_nonzero_length (l : List ℤ) :
    ∀ s ∈ relStates, s ≠ (0, 0) → (∀ d ∈ l, -2 ≤ d ∧ d ≤ 2) →
      runW (fun _ => 1) s l ≠ 0 → l.length ≤ dep s := by
  induction l with
  | nil =>
    intro s _ _ _ _
    simp
  | cons a l ih =>
    intro s hs hs0 hb hne
    have ha : -2 ≤ a ∧ a ≤ 2 := hb a (by simp)
    have hc : 3 ∣ s.1 + a ∧ ((s.1 + a) / 3, 3 * s.2 + a) ∈ relStates := by
      by_contra hc
      apply hne
      simp [runW, hc]
    have hne' : runW (fun _ => 1) ((s.1 + a) / 3, 3 * s.2 + a) l ≠ 0 := by
      intro h0
      apply hne
      simp [runW, hc, h0]
    rcases step_prop s hs a ha.1 ha.2 hc with ⟨rfl, _⟩ | ⟨_, hs'0, hlt⟩
    · exact absurd rfl hs0
    · have ih' := ih _ hc.2 hs'0 (fun e he => hb e (List.mem_cons_of_mem _ he)) hne'
      simp only [List.length_cons]
      omega

lemma runW_origin_all_zero (l : List ℤ) :
    (∀ d ∈ l, -2 ≤ d ∧ d ≤ 2) → runW (fun _ => 1) (0, 0) l ≠ 0 → ∀ d ∈ l, d = 0 := by
  induction l with
  | nil =>
    intro _ _ d hd
    simp at hd
  | cons a l ih =>
    intro hb hne d hd
    have ha : -2 ≤ a ∧ a ≤ 2 := hb a (by simp)
    have hc : 3 ∣ (0 : ℤ) + a ∧ (((0 : ℤ) + a) / 3, 3 * (0 : ℤ) + a) ∈ relStates := by
      by_contra hc
      apply hne
      simp only [runW]
      split_ifs
      rfl
    have h0mem : (0, 0) ∈ relStates := by decide
    have ha0 : a = 0 := by
      rcases step_prop (0, 0) h0mem a ha.1 ha.2 hc with ⟨_, ha0⟩ | ⟨hne0, _⟩
      · exact ha0
      · exact absurd rfl hne0
    have hnext : (((0 : ℤ) + a) / 3, 3 * (0 : ℤ) + a) = (0, 0) := by
      simp [ha0]
    have hne' : runW (fun _ => 1) (0, 0) l ≠ 0 := by
      intro h0
      apply hne
      simp only [runW]
      split_ifs
      rw [hnext, h0]
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact ha0
    · exact ih (fun e he => hb e (List.mem_cons_of_mem _ he)) hne' d hd'

end B3High.C12

theorem B3High.itemC12 : B3High.ItemC12 := by
  intro n v hn hv hv0 s hs
  by_contra hne
  have hb : ∀ d ∈ List.ofFn v, -2 ≤ d ∧ d ≤ 2 := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    unfold B3Block.box at hv
    have hi := Fintype.mem_piFinset.1 hv i
    simp only [Finset.mem_Icc] at hi
    push_cast at hi
    exact hi
  by_cases hs0 : s = (0, 0)
  · subst hs0
    apply hv0
    funext i
    exact B3High.C12.runW_origin_all_zero (List.ofFn v) hb hne (v i) (by simp)
  · have hlen := B3High.C12.runW_nonzero_length (List.ofFn v) s hs hs0 hb hne
    have hle2 := B3High.C12.dep_le_two s
    rw [List.length_ofFn] at hlen
    omega

import B3High.Statements

namespace B3High.C02
open B3Block Finset

lemma fwd_c_bound :
    ∀ (l : List ℤ) (s e : ℤ × ℤ), |s.1| ≤ 6 → (∀ d ∈ l, |d| ≤ 14) → run s l = some e → |e.1| ≤ 6
  | [], s, e, hs, _, hrun => by
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    exact hs
  | d :: l, s, e, hs, hd, hrun => by
    simp only [run, step, Option.bind_eq_some_iff] at hrun
    rcases hrun with ⟨s', hstep, hrun'⟩
    split_ifs at hstep with hdvd
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hd8 : |d| ≤ 14 := hd d (by simp)
    have hs' : |((s.1 + d) / 3, 3 * s.2 + d).1| ≤ 6 := by
      simp only [abs_le] at hs hd8 ⊢
      omega
    exact fwd_c_bound l _ e hs' (fun x hx => hd x (by simp [hx])) hrun'

lemma bwd_r_bound :
    ∀ (l : List ℤ) (s e : ℤ × ℤ), (∀ d ∈ l, |d| ≤ 14) → run s l = some e → |e.2| ≤ 6 → |s.2| ≤ 6
  | [], s, e, _, hrun, he => by
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    exact he
  | d :: l, s, e, hd, hrun, he => by
    simp only [run, step, Option.bind_eq_some_iff] at hrun
    rcases hrun with ⟨s', hstep, hrun'⟩
    split_ifs at hstep with hdvd
    simp only [Option.some.injEq] at hstep
    have hs' : |s'.2| ≤ 6 := bwd_r_bound l s' e (fun x hx => hd x (by simp [hx])) hrun' he
    rw [← hstep] at hs'
    have hd8 : |d| ≤ 14 := hd d (by simp)
    simp only [abs_le] at hs' hd8 ⊢
    omega

lemma rel_step_closed :
    ∀ s ∈ relStates, ∀ d ∈ Finset.Icc (-14 : ℤ) 14,
      3 ∣ s.1 + d → |3 * s.2 + d| ≤ 6 → ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates := by
  decide +kernel

lemma rel_fst_bound (s : ℤ × ℤ) (hs : s ∈ relStates) : |s.1| ≤ 6 := by
  revert s hs
  decide +kernel

lemma run_to_runW :
    ∀ (l : List ℤ) (s e : ℤ × ℤ),
      s ∈ relStates → (∀ d ∈ l, |d| ≤ 14) → run s l = some e → Accepting e →
      runW (fun _ => 1) s l = 1
  | [], _, _, _, _, _, _ => by simp [runW]
  | d :: l, s, e, hs, hd, hrun, he => by
    simp only [run, step, Option.bind_eq_some_iff] at hrun
    rcases hrun with ⟨s', hstep, hrun'⟩
    split_ifs at hstep with hdvd
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hd8 : |d| ≤ 14 := hd d (by simp)
    have hdIcc : d ∈ Finset.Icc (-14 : ℤ) 14 := by
      simp only [Finset.mem_Icc, abs_le] at hd8 ⊢
      exact hd8
    have hs1 : |((s.1 + d) / 3, 3 * s.2 + d).1| ≤ 6 := by
      have hs1_old := rel_fst_bound s hs
      simp only [abs_le] at hs1_old hd8 ⊢
      omega
    have he1 : |e.1| ≤ 6 := fwd_c_bound l _ e hs1 (fun x hx => hd x (by simp [hx])) hrun'
    have he2 : |e.2| ≤ 6 := by
      unfold Accepting at he
      simp only [abs_le] at he1 ⊢
      omega
    have hs2 : |3 * s.2 + d| ≤ 6 :=
      bwd_r_bound l ((s.1 + d) / 3, 3 * s.2 + d) e (fun x hx => hd x (by simp [hx])) hrun' he2
    have hs'rel : ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates :=
      rel_step_closed s hs d hdIcc hdvd hs2
    simp only [runW, hdvd, hs'rel, and_self, ↓reduceIte]
    exact run_to_runW l _ e hs'rel (fun x hx => hd x (by simp [hx])) hrun' he

end B3High.C02

theorem B3High.itemC02 : B3High.ItemC02 := by
  intro l s hd hrun he
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ relStates := by decide +kernel
  exact B3High.C02.run_to_runW l (0, 0) s h00 hd hrun he

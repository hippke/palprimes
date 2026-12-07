import B3Block.Statements

namespace B3Block.K02
open B3Block Finset

def Dg : Finset (Fin 9) := {2, 3, 4, 5, 6}

lemma Dg_card : Dg.card = 5 := by decide

lemma zero_notMem_Dg : (0 : Fin 9) ∉ Dg := by decide
lemma one_notMem_Dg : (1 : Fin 9) ∉ Dg := by decide
lemma seven_notMem_Dg : (7 : Fin 9) ∉ Dg := by decide
lemma eight_notMem_Dg : (8 : Fin 9) ∉ Dg := by decide

def typeOf (n : ℕ) (ζ : Fin n → Fin 9) : Fin 9 → ℕ :=
  fun k => (Finset.univ.filter fun j => ζ j = k).card

lemma typeOf_mem_types (n : ℕ) (ζ : Fin n → Fin 9) : typeOf n ζ ∈ types 8 n := by
  unfold types
  rw [Finset.mem_piAntidiag]
  refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin 9))) (f := ζ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma sum_fin9 (m : Fin 9 → ℕ) :
    ∑ k : Fin 9, m k = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

end B3Block.K02

theorem B3Block.itemK02 : B3Block.ItemK02 := by
  intro n
  let A : Finset (Fin n → Fin 9) := Fintype.piFinset fun _ : Fin n => B3Block.K02.Dg
  have hA_card : A.card = 5 ^ n := by
    rw [Fintype.card_piFinset_const, B3Block.K02.Dg_card]
  have hA_pos : 0 < A.card := by
    rw [hA_card]
    exact pow_pos (by decide) n
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  let τ : (Fin n → Fin 9) → (Fin 9 → ℕ) := B3Block.K02.typeOf n
  let M : Finset (Fin 9 → ℕ) := A.image τ
  have hM_ne : M.Nonempty := hA_ne.image τ
  have hM_zero : ∀ m ∈ M, m 0 = 0 ∧ m 1 = 0 ∧ m 7 = 0 ∧ m 8 = 0 := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨ζ, hζA, rfl⟩ := hm
    have hζ : ∀ j : Fin n, ζ j ∈ B3Block.K02.Dg :=
      (Fintype.mem_piFinset.mp hζA)
    have hvan : ∀ k : Fin 9, k ∉ B3Block.K02.Dg → τ ζ k = 0 := by
      intro k hk
      dsimp [τ, B3Block.K02.typeOf]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hjk
      exact hk (hjk ▸ hζ j)
    exact ⟨hvan 0 B3Block.K02.zero_notMem_Dg,
           hvan 1 B3Block.K02.one_notMem_Dg,
           hvan 7 B3Block.K02.seven_notMem_Dg,
           hvan 8 B3Block.K02.eight_notMem_Dg⟩
  have hM_types : ∀ m ∈ M, m ∈ B3Block.types 8 n := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨ζ, _, rfl⟩ := hm
    exact B3Block.K02.typeOf_mem_types n ζ
  have hM_card : M.card ≤ (n + 1) ^ 4 := by
    let proj : (Fin 9 → ℕ) → (Fin 4 → ℕ) := fun m i => m ⟨i.val + 2, by omega⟩
    let T : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => Finset.range (n + 1)
    have hT_card : T.card = (n + 1) ^ 4 := by
      rw [Fintype.card_piFinset_const, Finset.card_range]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro m hm
      have hm_type := hM_types m hm
      unfold B3Block.types at hm_type
      rw [Finset.mem_piAntidiag] at hm_type
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hsum : ∑ k : Fin 9, m k = n := hm_type.1
      have hle : m ⟨i.val + 2, by omega⟩ ≤ n := by
        calc m ⟨i.val + 2, by omega⟩ ≤ ∑ k : Fin 9, m k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          _ = n := hsum
      dsimp [proj]
      omega
    · intro m₁ hm₁ m₂ hm₂ hproj
      have ht₁ := hM_types m₁ hm₁
      have ht₂ := hM_types m₂ hm₂
      unfold B3Block.types at ht₁ ht₂
      rw [Finset.mem_piAntidiag] at ht₁ ht₂
      have hs₁ := ht₁.1
      have hs₂ := ht₂.1
      rw [B3Block.K02.sum_fin9] at hs₁ hs₂
      obtain ⟨hz₁0, hz₁1, hz₁7, hz₁8⟩ := hM_zero m₁ hm₁
      obtain ⟨hz₂0, hz₂1, hz₂7, hz₂8⟩ := hM_zero m₂ hm₂
      have hp0 : m₁ 2 = m₂ 2 := congr_fun hproj 0
      have hp1 : m₁ 3 = m₂ 3 := congr_fun hproj 1
      have hp2 : m₁ 4 = m₂ 4 := congr_fun hproj 2
      have hp3 : m₁ 5 = m₂ 5 := congr_fun hproj 3
      have hp6 : m₁ 6 = m₂ 6 := by omega
      ext k
      fin_cases k <;> simp [*]
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image M
    (fun m => (A.filter fun ζ => τ ζ = m).card) hM_ne
  have hpig : A.card ≤ (A.filter fun ζ => τ ζ = m).card * M.card :=
    Finset.card_le_mul_card_image A _ hm_max
  have hfib_le : (A.filter fun ζ => τ ζ = m).card ≤ (B3Block.cls n m).card := by
    refine Finset.card_le_card fun ζ hζ => ?_
    rw [Finset.mem_filter] at hζ
    unfold B3Block.cls
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun k => ?_⟩
    exact congr_fun hζ.2 k
  have hnat : 5 ^ n ≤ (B3Block.cls n m).card * (n + 1) ^ 4 := by
    calc 5 ^ n = A.card := hA_card.symm
      _ ≤ (A.filter fun ζ => τ ζ = m).card * M.card := hpig
      _ ≤ (B3Block.cls n m).card * (n + 1) ^ 4 := Nat.mul_le_mul hfib_le hM_card
  refine ⟨m, hM_types m hm, hM_zero m hm, ?_⟩
  unfold B3Block.clsN
  exact_mod_cast hnat

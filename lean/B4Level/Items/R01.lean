import B4Level.Statements

namespace B4Level.R01

open B4Level B3Block Finset

lemma sum_range_blocks (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ range K, φ (a + m * K + i) = ∑ j ∈ range (M * K), φ (a + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]

lemma sum_blocks_eq_Ico (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m : Fin M, ∑ i : Fin K, φ (a + m * K + i) = ∑ k ∈ Ico a (a + M * K), φ k := by
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ i : Fin K, φ (a + m * K + i))]
  rw [Finset.sum_congr rfl (fun m _ => Fin.sum_univ_eq_sum_range (fun i => φ (a + m * K + i)) K)]
  rw [sum_range_blocks, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]

lemma zero_mem_box (H K : ℕ) : (0 : Fin K → ℤ) ∈ B3Block.box H K := by
  simp [B3Block.box]

lemma carW_zero (K N M : ℕ) : carW K N M 0 = 0 := by
  simp [carW]

end B4Level.R01

theorem B4Level.itemR01 : B4Level.ItemR01 := by
  intro hNC H K N M μ hH hMK
  have hS :
      (Fintype.piFinset fun _ : Fin M => B3Block.box H K).filter (fun u => carW K N M u = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hW⟩
      let a : ℕ := N - M * K
      let ext : ℕ → ℤ := fun j =>
        if h : j < M * K then
          have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK0 => by simp [hK0] at h
          u ⟨j / K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨j % K, Nat.mod_lt j hKpos⟩
        else 0
      have hext : ∀ (m : Fin M) (i : Fin K), ext ((m : ℕ) * K + (i : ℕ)) = u m i := by
        intro m i
        have hlt : (m : ℕ) * K + (i : ℕ) < M * K := by
          calc (m : ℕ) * K + (i : ℕ)
              < (m : ℕ) * K + K := Nat.add_lt_add_left i.isLt _
            _ = ((m : ℕ) + 1) * K := by rw [Nat.succ_mul]
            _ ≤ M * K := Nat.mul_le_mul_right K m.isLt
        have hKpos : 0 < K := Nat.zero_lt_of_lt i.isLt
        simp only [ext, hlt, ↓reduceDIte]
        congr 1
        · apply Fin.ext
          dsimp only
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt i.isLt, zero_add]
        · apply Fin.ext
          dsimp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      let w : Fin N → ℤ := fun k => if a ≤ (k : ℕ) then ext ((k : ℕ) - a) else 0
      have hw_bound : ∀ k : Fin N, |w k| ≤ 12 := by
        intro k
        dsimp only [w]
        split_ifs with ha
        · dsimp only [ext]
          split_ifs with hlt
          · have hum := hu ⟨((k : ℕ) - a) / K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hum
            have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK0 => by simp [hK0] at hlt
            have habs : |u ⟨((k : ℕ) - a) / K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                ⟨((k : ℕ) - a) % K, Nat.mod_lt _ hKpos⟩| ≤ (H : ℤ) :=
              abs_le.2 (hum _)
            omega
          · norm_num
        · norm_num
      let φ : ℕ → ℤ := fun k => (if a ≤ k then ext (k - a) else 0) * palC N k
      have hsum_eq : ∑ k : Fin N, w k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) = carW K N M u := by
        have h1 : ∑ k : Fin N, w k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) = ∑ k ∈ Finset.range N, φ k := by
          change ∑ k : Fin N, φ (k : ℕ) = ∑ k ∈ Finset.range N, φ k
          exact Fin.sum_univ_eq_sum_range φ N
        have h2 : ∑ k ∈ Finset.Ico a N, φ k = ∑ k ∈ Finset.range N, φ k := by
          refine Finset.sum_subset ?_ ?_
          · intro k hk
            exact Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
          · intro k hk1 hk2
            have hna : ¬ a ≤ k := fun ha => hk2 (Finset.mem_Ico.2 ⟨ha, Finset.mem_range.1 hk1⟩)
            simp [φ, hna]
        have h3 : carW K N M u = ∑ k ∈ Finset.Ico a N, φ k := by
          unfold carW
          have hsub : ∀ (m : Fin M) (i : Fin K),
              u m i * palC N (a + (m : ℕ) * K + (i : ℕ)) = φ (a + (m : ℕ) * K + (i : ℕ)) := by
            intro m i
            dsimp only [φ]
            have ha : a ≤ a + (m : ℕ) * K + (i : ℕ) := by omega
            have hka : a + (m : ℕ) * K + (i : ℕ) - a = (m : ℕ) * K + (i : ℕ) := by omega
            simp only [ha, ↓reduceIte, hka, hext m i]
          simp_rw [show N - M * K = a from rfl, hsub]
          rw [B4Level.R01.sum_blocks_eq_Ico φ a M K, Nat.sub_add_cancel hMK]
        rw [h1, ← h2, h3]
      have hsum0 : ∑ k : Fin N, w k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) + 0 * 4 ^ N = 0 := by
        rw [hsum_eq, hW, zero_mul, add_zero]
      have hw0 : w = 0 := (hNC N w 0 hw_bound (by norm_num) hsum0).1
      ext m i
      have hlt : (m : ℕ) * K + (i : ℕ) < M * K := by
        calc (m : ℕ) * K + (i : ℕ)
            < (m : ℕ) * K + K := Nat.add_lt_add_left i.isLt _
          _ = ((m : ℕ) + 1) * K := by rw [Nat.succ_mul]
          _ ≤ M * K := Nat.mul_le_mul_right K m.isLt
      have hk_lt : a + (m : ℕ) * K + (i : ℕ) < N := by omega
      have hwk : w ⟨a + (m : ℕ) * K + (i : ℕ), hk_lt⟩ = 0 := congrFun hw0 _
      have ha : a ≤ a + (m : ℕ) * K + (i : ℕ) := by omega
      have hka : a + (m : ℕ) * K + (i : ℕ) - a = (m : ℕ) * K + (i : ℕ) := by omega
      dsimp only [w] at hwk
      simp only [ha, ↓reduceIte, hka, hext m i] at hwk
      exact hwk
    · rintro rfl
      exact ⟨fun m => B4Level.R01.zero_mem_box H K, B4Level.R01.carW_zero K N M⟩
  rw [carNu, hS, Finset.sum_singleton]
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

import B3Block.Statements

namespace B3Block.C01
open B3Block Finset

def V : List ℤ → ℤ
  | [] => 0
  | d :: l => d + 3 * V l

def U : ℤ → List ℤ → ℤ
  | r, [] => r
  | r, d :: l => U (3 * r + d) l

lemma run_of_dvd :
    ∀ (l : List ℤ) (c r : ℤ), (3 : ℤ) ^ l.length ∣ c + V l →
      ∃ c', c + V l = (3 : ℤ) ^ l.length * c' ∧ run (c, r) l = some (c', U r l)
  | [], c, r, _ => ⟨c, by simp [V], rfl⟩
  | d :: l, c, r, hdvd => by
    simp only [List.length_cons, V] at hdvd ⊢
    have hpow : (3 : ℤ) ^ (l.length + 1) = 3 * (3 : ℤ) ^ l.length := by ring
    have h3 : (3 : ℤ) ∣ c + d := by
      have h3dvd : (3 : ℤ) ∣ c + (d + 3 * V l) :=
        dvd_trans (⟨(3 : ℤ) ^ l.length, hpow⟩) hdvd
      have hsub : c + d = (c + (d + 3 * V l)) - 3 * V l := by ring
      rw [hsub]
      exact dvd_sub h3dvd (dvd_mul_right 3 _)
    let c₁ := (c + d) / 3
    have hc₁ : c + d = 3 * c₁ := (Int.mul_ediv_cancel' h3).symm
    have hsum : c + (d + 3 * V l) = 3 * (c₁ + V l) := by linarith
    have hdvd' : (3 : ℤ) ^ l.length ∣ c₁ + V l := by
      rw [hpow, hsum] at hdvd
      exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd
    rcases run_of_dvd l c₁ (3 * r + d) hdvd' with ⟨c', hc', hrun⟩
    refine ⟨c', ?_, ?_⟩
    · rw [hsum, hc', hpow]
      ring
    · simp only [run, step, h3, ↓reduceIte, Option.bind_some]
      exact hrun

lemma V_ofFn :
    ∀ (N : ℕ) (u : Fin N → ℤ), V (List.ofFn u) = ∑ k : Fin N, u k * (3 : ℤ) ^ (k : ℕ)
  | 0, _ => by simp [V]
  | N + 1, u => by
    rw [List.ofFn_succ, V, V_ofFn N (fun k => u k.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    ring

lemma U_ofFn :
    ∀ (N : ℕ) (r : ℤ) (u : Fin N → ℤ),
      U r (List.ofFn u) = (3 : ℤ) ^ N * r + ∑ k : Fin N, u k * (3 : ℤ) ^ (N - 1 - (k : ℕ))
  | 0, r, _ => by simp [U]
  | N + 1, r, u => by
    rw [List.ofFn_succ, U, U_ofFn N (3 * r + u 0) (fun k => u k.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    have hcongr : (∑ k : Fin N, u k.succ * (3 : ℤ) ^ (N - 1 - (k : ℕ))) =
        ∑ k : Fin N, u k.succ * (3 : ℤ) ^ (N - ((k : ℕ) + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have : N - 1 - (k : ℕ) = N - ((k : ℕ) + 1) := by omega
      rw [this]
    rw [hcongr]
    ring

end B3Block.C01

theorem B3Block.itemC01 : B3Block.ItemC01 := by
  intro N u hsum
  let S₁ : ℤ := ∑ k : Fin N, u k * (3 : ℤ) ^ (k : ℕ)
  let S₂ : ℤ := ∑ k : Fin N, u k * (3 : ℤ) ^ (2 * N - (k : ℕ))
  let S₃ : ℤ := ∑ k : Fin N, u k * (3 : ℤ) ^ (N - 1 - (k : ℕ))
  have hS₁₂ : S₁ + S₂ = 0 := by
    calc
      S₁ + S₂ = ∑ k : Fin N, (u k * (3 : ℤ) ^ (k : ℕ) + u k * (3 : ℤ) ^ (2 * N - (k : ℕ))) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ k : Fin N, u k * palCoeff N k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [palCoeff, mul_add]
      _ = 0 := hsum
  have hS₂ : S₂ = (3 : ℤ) ^ (N + 1) * S₃ := by
    simp only [S₂, S₃, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < N := k.isLt
    have hexp : 2 * N - (k : ℕ) = (N + 1) + (N - 1 - (k : ℕ)) := by omega
    rw [hexp, pow_add]
    ring
  have hV : B3Block.C01.V (List.ofFn u) = S₁ := B3Block.C01.V_ofFn N u
  have hU : B3Block.C01.U 0 (List.ofFn u) = S₃ := by
    simpa using B3Block.C01.U_ofFn N 0 u
  have hdvd : (3 : ℤ) ^ (List.ofFn u).length ∣ 0 + B3Block.C01.V (List.ofFn u) := by
    rw [List.length_ofFn, hV]
    refine ⟨-(3 * S₃), ?_⟩
    have : S₁ = -(3 ^ (N + 1) * S₃) := by linarith
    rw [this, pow_succ]
    ring
  rcases B3Block.C01.run_of_dvd (List.ofFn u) 0 0 hdvd with ⟨c', hc', hrun⟩
  rw [List.length_ofFn, zero_add, hV] at hc'
  rw [hU] at hrun
  refine ⟨(c', S₃), hrun, ?_⟩
  unfold Accepting
  have hzero : (3 : ℤ) ^ N * (c' + 3 * S₃) = 0 := by
    calc
      (3 : ℤ) ^ N * (c' + 3 * S₃) = (3 : ℤ) ^ N * c' + (3 : ℤ) ^ (N + 1) * S₃ := by
        rw [pow_succ]; ring
      _ = S₁ + S₂ := by rw [hc', hS₂]
      _ = 0 := hS₁₂
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero N (by norm_num))

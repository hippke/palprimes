import B3Block.Statements

namespace B3Block.P05

open B3Block Finset

def signMulZ {n : ℕ} (e : Fin n → ℤˣ) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun j => (e j : ℤ) * v j

def signMulR {n : ℕ} (e : Fin n → ℤˣ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ((e j : ℤ) : ℝ) * x j

lemma signMulZ_involutive {n : ℕ} (e : Fin n → ℤˣ) (v : Fin n → ℤ) :
    signMulZ e (signMulZ e v) = v := by
  ext j
  dsimp [signMulZ]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h]

lemma signMulZ_mem_box {H n : ℕ} (e : Fin n → ℤˣ) {v : Fin n → ℤ}
    (hv : v ∈ box H n) : signMulZ e v ∈ box H n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hv ⊢
  intro j
  have hvj := hv j
  dsimp [signMulZ]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h] <;> omega

lemma dot_signMul {n : ℕ} (e : Fin n → ℤˣ) (v : Fin n → ℤ) (x : Fin n → ℝ) :
    dot (signMulZ e v) (signMulR e x) = dot v x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [signMulZ, signMulR]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h]

end B3Block.P05

theorem B3Block.itemP05 : B3Block.ItemP05 := by
  intro H n e μ T hP
  refine
    { nonneg := fun v => hP.nonneg (P05.signMulZ e v)
      supp := fun v hv => hP.supp (P05.signMulZ e v) fun hmem => hv <| by
        rw [← P05.signMulZ_involutive e v]
        exact P05.signMulZ_mem_box e hmem
      symm := fun v => by
        have h : (fun j => (e j : ℤ) * (-v) j) = -P05.signMulZ e v := by
          ext j
          simp [P05.signMulZ]
        rw [h]
        exact hP.symm (P05.signMulZ e v)
      one := by
        have h : (fun j => ((e j : ℤ) : ℝ) * (0 : Fin n → ℝ) j) = 0 := by
          ext j
          simp
        rw [h]
        exact hP.one
      char := fun x => ?_ }
  change ∑ v ∈ box H n, (μ (P05.signMulZ e v) : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) =
    (T (P05.signMulR e x) : ℂ)
  rw [← hP.char (P05.signMulR e x)]
  refine Finset.sum_bij' (fun v _ => P05.signMulZ e v) (fun w _ => P05.signMulZ e w)
    (fun v hv => P05.signMulZ_mem_box e hv)
    (fun w hw => P05.signMulZ_mem_box e hw)
    (fun v _ => P05.signMulZ_involutive e v)
    (fun w _ => P05.signMulZ_involutive e w)
    (fun v _ => by rw [P05.dot_signMul e v x])

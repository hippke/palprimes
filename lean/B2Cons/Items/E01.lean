import B2Cons.Statements

namespace B2Cons.E01

open Finset

/-- `Σ_{d<2} e(d t) = 1 + e(t)`. -/
lemma sum_two (t : ℝ) : ∑ d ∈ range 2, Palprimes.ee ((d : ℝ) * t) = 1 + Palprimes.ee t := by
  simp [Finset.sum_range_succ, Palprimes.ee_zero]

/-- `|φ_2(t)| = 2 |cos(πt)|` (as in `B2Level.X01`). -/
lemma sum_eq (t : ℝ) :
    ∑ d ∈ range 2, Palprimes.ee ((d : ℝ) * t) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Palprimes.ee (((0 : ℕ) : ℝ) * t) = 1 := by
    simp [Palprimes.ee]
  have h1 : Palprimes.ee (((1 : ℕ) : ℝ) * t) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold Palprimes.ee
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) + Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [Complex.two_cos]
  have hinv : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show ((Real.pi * t : ℝ) : ℂ) * Complex.I + -((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  rw [h0, h1, h2, mul_add, hinv]
  ring

lemma phi_eq (t : ℝ) : Palprimes.phiB 2 t = 2 * |Real.cos (Real.pi * t)| := by
  unfold Palprimes.phiB
  rw [sum_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

lemma one_add_ee_sq (t : ℝ) : ‖1 + Palprimes.ee t‖ ^ 2 = 4 * Real.cos (Real.pi * t) ^ 2 := by
  have h1 : ‖1 + Palprimes.ee t‖ = Palprimes.phiB 2 t := by
    unfold Palprimes.phiB
    rw [sum_two]
  rw [h1, phi_eq, mul_pow, sq_abs]
  norm_num

/-- The geometric product: `Σ_{a<2^m} e(a y) = Π_{i<m} (1 + e(2^i y))`. -/
lemma geom (m : ℕ) (y : ℝ) :
    ∑ a ∈ range (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * y) = ∏ i ∈ range m, (1 + Palprimes.ee ((2 : ℝ) ^ i * y)) := by
  induction m with
  | zero => simp [Palprimes.ee_zero]
  | succ m ih =>
    have hs : (2 : ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hs, Finset.sum_range_add, Finset.prod_range_succ, ← ih]
    have h3 : ∑ a ∈ range (2 ^ m), Palprimes.ee (((2 ^ m + a : ℕ) : ℝ) * y) =
        Palprimes.ee ((2 : ℝ) ^ m * y) * ∑ a ∈ range (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Palprimes.ee_add]
      congr 1
      push_cast
      ring
    rw [h3]
    ring

/-- The directional sum over `Fin (2^m)`: its squared norm is `(2^m)^2 · fej m y`. -/
lemma dir_sq (m : ℕ) (y : ℝ) :
    ‖∑ a : Fin (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * y)‖ ^ 2 = ((2 : ℝ) ^ m) ^ 2 * fej m y := by
  rw [Fin.sum_univ_eq_sum_range (fun a => Palprimes.ee (((a : ℕ) : ℝ) * y)) (2 ^ m), geom m y, norm_prod,
    ← Finset.prod_pow]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ range m) => one_add_ee_sq ((2 : ℝ) ^ i * y))]
  unfold fej
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]

/-- The core: the exponential sum over the palindrome digit vectors is at most `2^(n+1) Fprod`. -/
lemma core (n : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    ‖∑ d : Palprimes.DigVec 2 n, Palprimes.ee (((Palprimes.palVal 2 n d : ℕ) : ℝ) * β)‖ ≤
      2 ^ (n + 1) * Palprimes.Fprod 2 n β := by
  have hprod : ∀ d : Palprimes.DigVec 2 n, Palprimes.ee (((Palprimes.palVal 2 n d : ℕ) : ℝ) * β) =
      ∏ i : Fin (n + 1), Palprimes.ee (((d i : ℕ) : ℝ) * (Palprimes.cK 2 n i * β)) := by
    intro d
    unfold Palprimes.palVal
    push_cast
    rw [Finset.sum_mul, Palprimes.ee_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  simp only [hprod]
  have hfac := Finset.prod_univ_sum (fun _ : Fin (n + 1) => (univ : Finset (Fin 2)))
    (fun (i : Fin (n + 1)) (a : Fin 2) => Palprimes.ee (((a : ℕ) : ℝ) * (Palprimes.cK 2 n i * β)))
  rw [Fintype.piFinset_univ] at hfac
  rw [← hfac, norm_prod]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin (n + 1)))) =>
      Palprimes.norm_sum_fin_ee 2 (Palprimes.cK 2 n i * β))]
  rw [Fin.prod_univ_eq_prod_range (fun k => Palprimes.phiB 2 (Palprimes.cK 2 n k * β)) (n + 1)]
  rw [Finset.prod_range_succ, Finset.prod_range_eq_mul_Ico _ (by omega : 0 < n)]
  have hIco : ∏ k ∈ Ico 1 n, Palprimes.phiB 2 (Palprimes.cK 2 n k * β) =
      2 ^ (n - 1) * Palprimes.Fprod 2 n β := by
    have h2 : ∀ k, Palprimes.phiB 2 (Palprimes.cK 2 n k * β) =
        2 * Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 n k * β)) := fun k => by
      rw [Palprimes.phiB_eq_sqrt 2 (by norm_num)]
      norm_num
    rw [Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    unfold Palprimes.Fprod
    rfl
  have hF : 0 ≤ Palprimes.Fprod 2 n β := Finset.prod_nonneg (fun k _ => Real.sqrt_nonneg _)
  have h0 : Palprimes.phiB 2 (Palprimes.cK 2 n 0 * β) ≤ 2 := (Palprimes.phiB_le 2 _).trans (by norm_num)
  have hN : Palprimes.phiB 2 (Palprimes.cK 2 n n * β) ≤ 2 := (Palprimes.phiB_le 2 _).trans (by norm_num)
  rw [hIco]
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ (n - 1) * 2 := by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
    ring
  rw [hpow]
  have hP : 0 ≤ (2 : ℝ) ^ (n - 1) * Palprimes.Fprod 2 n β := mul_nonneg (by positivity) hF
  calc Palprimes.phiB 2 (Palprimes.cK 2 n 0 * β) * (2 ^ (n - 1) * Palprimes.Fprod 2 n β) *
        Palprimes.phiB 2 (Palprimes.cK 2 n n * β)
      ≤ (2 * (2 ^ (n - 1) * Palprimes.Fprod 2 n β)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h0 hP) hN (Palprimes.phiB_nonneg _ _)
          (mul_nonneg (by norm_num) hP)
    _ = 2 * 2 ^ (n - 1) * 2 * Palprimes.Fprod 2 n β := by ring

/-- Sum of a product over the index set `D × X × Y` with a common factor. -/
lemma prod3 {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y] (K : ℂ) (p : D → ℂ) (F : X → ℂ) (H : Y → ℂ) :
    ∑ t : D × X × Y, K * (p t.1 * F t.2.1 * H t.2.2) = K * ((∑ d, p d) * ((∑ x, F x) * (∑ y, H y))) := by
  simp only [Fintype.sum_prod_type, mul_assoc]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

/-- The sum of `f x.1 * f x.2` over pairs is the square of the sum. -/
lemma pair_sum {A : Type} [Fintype A] (f : A → ℂ) :
    ∑ x : A × A, f x.1 * f x.2 = (∑ a, f a) * (∑ a, f a) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma factor_all (n m : ℕ) (K : ℂ) (p : Palprimes.DigVec 2 n → ℂ) (f g : Fin (2 ^ m) → ℂ) :
    ∑ t : Idx n m, K * (p t.1 * (f t.2.1.1 * f t.2.1.2) * (g t.2.2.1 * g t.2.2.2)) =
      K * ((∑ d, p d) * (((∑ a, f a) * (∑ b, f b)) * ((∑ a, g a) * (∑ b, g b)))) := by
  refine Eq.trans (prod3 K p (fun x : Fin (2 ^ m) × Fin (2 ^ m) => f x.1 * f x.2)
    (fun y : Fin (2 ^ m) × Fin (2 ^ m) => g y.1 * g y.2)) ?_
  rw [pair_sum f, pair_sum g]

/-- The exponential sum over the index set, factored into digit, end and tail parts. -/
lemma expS_split (n m : ℕ) (α : ℝ) :
    ∑ t : Idx n m, Palprimes.ee (((apVal n m t : ℕ) : ℝ) * α) =
      Palprimes.ee α * Palprimes.ee (((2 : ℝ) ^ (2 * n + m + 3) * 2 ^ (m + 1)) * α) *
        ((∑ d : Palprimes.DigVec 2 n, Palprimes.ee (((Palprimes.palVal 2 n d : ℕ) : ℝ) * (2 ^ (m + 2) * α))) *
          ((((∑ a : Fin (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * (2 * α))) *
            (∑ b : Fin (2 ^ m), Palprimes.ee (((b : ℕ) : ℝ) * (2 * α)))) *
          ((∑ a : Fin (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α))) *
            (∑ b : Fin (2 ^ m), Palprimes.ee (((b : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α))))))) := by
  have key : ∀ t : Idx n m, Palprimes.ee (((apVal n m t : ℕ) : ℝ) * α) =
      Palprimes.ee α * Palprimes.ee (((2 : ℝ) ^ (2 * n + m + 3) * 2 ^ (m + 1)) * α) *
        (Palprimes.ee (((Palprimes.palVal 2 n t.1 : ℕ) : ℝ) * (2 ^ (m + 2) * α)) *
          (Palprimes.ee (((t.2.1.1 : ℕ) : ℝ) * (2 * α)) * Palprimes.ee (((t.2.1.2 : ℕ) : ℝ) * (2 * α))) *
          (Palprimes.ee (((t.2.2.1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)) *
            Palprimes.ee (((t.2.2.2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)))) := by
    intro t
    have e : ((apVal n m t : ℕ) : ℝ) * α =
        α + (((t.2.1.1 : ℕ) : ℝ) * (2 * α) + (((t.2.1.2 : ℕ) : ℝ) * (2 * α) +
          (((Palprimes.palVal 2 n t.1 : ℕ) : ℝ) * (2 ^ (m + 2) * α) +
            (((2 : ℝ) ^ (2 * n + m + 3) * 2 ^ (m + 1)) * α +
              (((t.2.2.1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α) +
                ((t.2.2.2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)))))) := by
      unfold apVal
      push_cast
      ring
    rw [e]
    simp only [Palprimes.ee_add]
    ring
  calc ∑ t : Idx n m, Palprimes.ee (((apVal n m t : ℕ) : ℝ) * α)
      = ∑ t : Idx n m, Palprimes.ee α * Palprimes.ee (((2 : ℝ) ^ (2 * n + m + 3) * 2 ^ (m + 1)) * α) *
          (Palprimes.ee (((Palprimes.palVal 2 n t.1 : ℕ) : ℝ) * (2 ^ (m + 2) * α)) *
            (Palprimes.ee (((t.2.1.1 : ℕ) : ℝ) * (2 * α)) * Palprimes.ee (((t.2.1.2 : ℕ) : ℝ) * (2 * α))) *
            (Palprimes.ee (((t.2.2.1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)) *
              Palprimes.ee (((t.2.2.2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)))) :=
        Finset.sum_congr rfl (fun t _ => key t)
    _ = _ := factor_all n m _ (fun d => Palprimes.ee (((Palprimes.palVal 2 n d : ℕ) : ℝ) * (2 ^ (m + 2) * α)))
          (fun a => Palprimes.ee (((a : ℕ) : ℝ) * (2 * α)))
          (fun a => Palprimes.ee (((a : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)))

end B2Cons.E01

open Finset B2Cons in
theorem B2Cons.itemE01 : B2Cons.ItemE01 := by
  intro n m α hn
  show ‖∑ t : Idx n m, Palprimes.ee (((apVal n m t : ℕ) : ℝ) * α)‖ ≤ _
  rw [B2Cons.E01.expS_split]
  have hc := B2Cons.E01.core n hn (2 ^ (m + 2) * α)
  have hy := B2Cons.E01.dir_sq m (2 * α)
  have hz := B2Cons.E01.dir_sq m ((2 : ℝ) ^ (2 * n + m + 3) * α)
  have hF : 0 ≤ Palprimes.Fprod 2 n (2 ^ (m + 2) * α) := Finset.prod_nonneg (fun k _ => Real.sqrt_nonneg _)
  have hfy : 0 ≤ fej m (2 * α) := by
    unfold fej
    exact Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have hfz : 0 ≤ fej m ((2 : ℝ) ^ (2 * n + m + 3) * α) := by
    unfold fej
    exact Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have hK : ‖Palprimes.ee α * Palprimes.ee (((2 : ℝ) ^ (2 * n + m + 3) * 2 ^ (m + 1)) * α)‖ = 1 := by
    rw [norm_mul, Palprimes.norm_ee, Palprimes.norm_ee, one_mul]
  rw [norm_mul, hK, one_mul]
  simp only [norm_mul]
  set P0 := ∑ d : Palprimes.DigVec 2 n, Palprimes.ee (((Palprimes.palVal 2 n d : ℕ) : ℝ) * (2 ^ (m + 2) * α)) with hP0
  set Dy := ∑ a : Fin (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * (2 * α)) with hDy
  set Dz := ∑ a : Fin (2 ^ m), Palprimes.ee (((a : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n + m + 3) * α)) with hDz
  have hDy2 : ‖Dy‖ * ‖Dy‖ = ((2 : ℝ) ^ m) ^ 2 * fej m (2 * α) := by
    rw [← sq]
    exact hy
  have hDz2 : ‖Dz‖ * ‖Dz‖ = ((2 : ℝ) ^ m) ^ 2 * fej m ((2 : ℝ) ^ (2 * n + m + 3) * α) := by
    rw [← sq]
    exact hz
  unfold GG
  have hX2 : 0 ≤ ((2 : ℝ) ^ m) ^ 2 * fej m (2 * α) := mul_nonneg (by positivity) hfy
  have hX3 : 0 ≤ ((2 : ℝ) ^ m) ^ 2 * fej m ((2 : ℝ) ^ (2 * n + m + 3) * α) :=
    mul_nonneg (by positivity) hfz
  rw [hDy2, hDz2]
  refine le_trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hX2 hX3)) (le_of_eq ?_)
  ring

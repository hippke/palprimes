import B4Block.Statements

namespace B4Block.R01
open B4Block Finset

def S (N : ℕ) (u : Fin N → ℤ) (w : ℤ) : ℤ :=
  ∑ k : Fin N, u k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) + w * 4 ^ N

lemma S_succ (N : ℕ) (u : Fin (N + 1) → ℤ) (w : ℤ) :
    S (N + 1) u w = u 0 * (1 + 4 ^ (2 * N + 2)) + 4 * S N (fun k => u k.succ) w := by
  unfold S
  rw [Fin.sum_univ_succ]
  have h0 : (4 : ℤ) ^ ((0 : Fin (N + 1)) : ℕ) + 4 ^ (2 * (N + 1) - ((0 : Fin (N + 1)) : ℕ)) =
      1 + 4 ^ (2 * N + 2) := by
    simp
    ring_nf
  have htail : ∑ k : Fin N, u k.succ * (4 ^ (k.succ : ℕ) + 4 ^ (2 * (N + 1) - (k.succ : ℕ))) =
      4 * ∑ k : Fin N, u k.succ * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < N := k.isLt
    have hexp : 2 * (N + 1) - (k.succ : ℕ) = (2 * N - (k : ℕ)) + 1 := by
      simp only [Fin.val_succ]
      omega
    rw [hexp, Fin.val_succ, pow_succ', pow_succ']
    ring
  have hw : w * (4 : ℤ) ^ (N + 1) = 4 * (w * 4 ^ N) := by
    rw [pow_succ']
    ring
  rw [h0, htail, hw]
  ring

lemma S_bound (N : ℕ) (u : Fin N → ℤ) (w : ℤ)
    (hu : ∀ k, |u k| ≤ 12) (hw : |w| ≤ 12) :
    |S N u w| ≤ 4 * (4 ^ (2 * N + 1) - 1) := by
  induction N with
  | zero =>
    unfold S
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, mul_one, mul_zero,
      zero_add]
    norm_num
    exact hw
  | succ N ih =>
    rw [S_succ]
    set X : ℤ := (4 : ℤ) ^ (2 * N)
    have hX_pos : 0 < X := by positivity
    have hpow2 : (4 : ℤ) ^ (2 * N + 2) = 16 * X := by
      dsimp [X]; rw [pow_add]; norm_num; ring
    have hpow3 : (4 : ℤ) ^ (2 * (N + 1) + 1) = 64 * X := by
      dsimp [X]
      have he : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
      rw [he, pow_add]; norm_num; ring
    rw [hpow2, hpow3]
    have h1 : |u 0 * (1 + 16 * X)| ≤ 12 * (1 + 16 * X) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + 16 * X by linarith)]
      exact mul_le_mul_of_nonneg_right (hu 0) (by linarith)
    have h2 : |S N (fun k => u k.succ) w| ≤ 4 * (4 * X - 1) := by
      have hpow1 : (4 : ℤ) ^ (2 * N + 1) = 4 * X := by
        dsimp [X]; rw [pow_succ']
      have hih := ih (fun k => u k.succ) (fun k => hu k.succ)
      rwa [hpow1] at hih
    have htri := abs_add_le (u 0 * (1 + 16 * X)) (4 * S N (fun k => u k.succ) w)
    have h4 : |4 * S N (fun k => u k.succ) w| = 4 * |S N (fun k => u k.succ) w| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith

lemma no_carry (N : ℕ) (u : Fin N → ℤ) (w : ℤ)
    (hu : ∀ k, |u k| ≤ 12) (hw : |w| ≤ 12) (hS : S N u w = 0) :
    u = 0 ∧ w = 0 := by
  induction N with
  | zero =>
    unfold S at hS
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, mul_one] at hS
    exact ⟨funext fun k => Fin.elim0 k, hS⟩
  | succ N ih =>
    rw [S_succ] at hS
    set X : ℤ := (4 : ℤ) ^ (2 * N)
    have hX_pos : 0 < X := by positivity
    have hpow2 : (4 : ℤ) ^ (2 * N + 2) = 16 * X := by
      dsimp [X]; rw [pow_add]; norm_num; ring
    rw [hpow2] at hS
    let u' : Fin N → ℤ := fun k => u k.succ
    let a : ℤ := -(u 0 * (4 * X) + S N u' w)
    have hu0 : u 0 = 4 * a := by
      dsimp [a, u']
      linarith
    have ha_eq : S N u' w = -a * (1 + 16 * X) := by
      have hmul : 4 * (a * (1 + 16 * X) + S N u' w) = 0 := by
        dsimp [u']
        rw [hu0] at hS
        linarith
      have hzero : a * (1 + 16 * X) + S N u' w = 0 := by omega
      linarith
    have hbd := S_bound N u' w (fun k => hu k.succ) hw
    have hpow1 : (4 : ℤ) ^ (2 * N + 1) = 4 * X := by
      dsimp [X]; rw [pow_succ']
    rw [hpow1] at hbd
    have hS_le : -(16 * X - 4) ≤ S N u' w ∧ S N u' w ≤ 16 * X - 4 := by
      have h := abs_le.mp hbd
      constructor <;> linarith
    have ha0 : a = 0 := by
      by_contra hne
      have h16 : 0 < 1 + 16 * X := by linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : 1 ≤ -a := by omega
        nlinarith
      · have : 1 ≤ a := by omega
        nlinarith
    have hu0_zero : u 0 = 0 := by rw [hu0, ha0]; ring
    have hS'_zero : S N u' w = 0 := by rw [ha_eq, ha0]; ring
    obtain ⟨hu', hw0⟩ := ih u' (fun k => hu k.succ) hS'_zero
    refine ⟨funext fun k => Fin.cases hu0_zero (fun j => congrFun hu' j) k, hw0⟩

end B4Block.R01

open B4Block in
theorem B4Block.itemR01 : B4Block.ItemR01 := by
  intro N u w hu hw hS
  exact R01.no_carry N u w hu hw hS

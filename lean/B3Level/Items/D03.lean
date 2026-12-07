import B3Level.Statements
import Omega3.Items.L17

namespace B3Level.D03
open B3Level Finset Palprimes

lemma coprime24 (n : ℕ) : Nat.Coprime n (bigB 3) ↔ Nat.Coprime n 6 := by
  rw [show bigB 3 = 24 by rfl, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
    show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by norm_num)]

lemma palSet_eq (N : ℕ) : palSet N = piStar 3 N := by
  unfold palSet piStar
  exact Finset.filter_congr fun n _ => and_congr Iff.rfl (coprime24 n).symm

lemma palWeight_palVal (N : ℕ) (d : DigVec 3 N) (hd : (d 0 : ℕ) ≠ 0) :
    palWeight N (palVal 3 N d) = Omega3.wDig 3 g3 N d := by
  unfold palWeight Omega3.wDig
  have hterm : ∀ k : Fin (N + 1), palVal 3 N d / 3 ^ (k : ℕ) % 3 = (d k : ℕ) := by
    intro k
    have hklen : (k : ℕ) < (palList 3 N d).length := by
      rw [length_palList]
      omega
    calc palVal 3 N d / 3 ^ (k : ℕ) % 3
        = (Nat.digits 3 (palVal 3 N d)).getD (k : ℕ) 0 := (Nat.getD_digits _ (k : ℕ) (by norm_num)).symm
      _ = (palList 3 N d).getD (k : ℕ) 0 := by rw [digits_palVal 3 N (by norm_num) d hd]
      _ = (palList 3 N d)[(k : ℕ)] := List.getD_eq_getElem _ 0 hklen
      _ = extDig d (Palprimes.fold N (k : ℕ)) := getElem_palList 3 N d (k : ℕ) hklen
      _ = extDig d (k : ℕ) := by
          have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.1 k.isLt
          simp [Palprimes.fold, hkN]
      _ = (d k : ℕ) := extDig_fin d k
  calc ∏ k ∈ range (N + 1), g3 (palVal 3 N d / 3 ^ k % 3)
      = ∏ k : Fin (N + 1), g3 (palVal 3 N d / 3 ^ (k : ℕ) % 3) := (Fin.prod_univ_eq_prod_range _ (N + 1)).symm
    _ = ∏ k : Fin (N + 1), g3 (d k : ℕ) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hterm k]

end B3Level.D03

theorem B3Level.itemD03 : B3Level.ItemD03 := by
  intro N q
  classical
  have hwA : B3Level.wA N q =
      ∑ d ∈ (Palprimes.D0 3 N).filter (fun d => Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3)),
        if q ∣ Palprimes.palVal 3 N d then B3Level.palWeight N (Palprimes.palVal 3 N d) else 0 := by
    unfold B3Level.wA
    rw [B3Level.D03.palSet_eq, Palprimes.piStar_eq_image 3 N (by norm_num)]
    exact Finset.sum_image (fun x _ y _ h => Palprimes.palVal_injective 3 N (by norm_num) h)
  have hwA2 : B3Level.wA N q =
      ∑ d ∈ (Palprimes.D0 3 N).filter (fun d => Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3)),
        if q ∣ Palprimes.palVal 3 N d then Omega3.wDig 3 B3Level.g3 N d else 0 := by
    rw [hwA]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d 0 : ℕ) ≠ 0 := by
      have hD0 := (Finset.mem_filter.1 hd).1
      exact (Finset.mem_filter.1 hD0).2
    rw [B3Level.D03.palWeight_palVal N d hd0]
  have hset : (Finset.univ : Finset (Palprimes.DigVec 3 N)).filter
        (fun d => Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3)) =
      (Palprimes.D0 3 N).filter (fun d => Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Palprimes.D0]
    constructor
    · intro hc
      exact ⟨Omega3.L17_d0 3 N (by norm_num) d hc, hc⟩
    · rintro ⟨_, hc⟩
      exact hc
  rw [hwA2, ← hset, Finset.sum_filter]
  unfold Omega3.AW
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3) <;>
    by_cases hq : q ∣ Palprimes.palVal 3 N d <;> simp [hc, hq]

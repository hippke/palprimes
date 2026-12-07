import B4Level.Statements
import Omega3.Items.L17

namespace B4Level.D03
open B4Level Finset Palprimes

lemma palSet_eq (N : ℕ) : palSet N = piStar 4 N := by
  unfold palSet piStar
  rfl

lemma palWeight_palVal (N : ℕ) (d : DigVec 4 N) (hd : (d 0 : ℕ) ≠ 0) :
    palWeight N (palVal 4 N d) = Omega3.wDig 4 g4 N d := by
  unfold palWeight Omega3.wDig
  have hterm : ∀ k : Fin (N + 1), palVal 4 N d / 4 ^ (k : ℕ) % 4 = (d k : ℕ) := by
    intro k
    have hklen : (k : ℕ) < (palList 4 N d).length := by
      rw [length_palList]
      omega
    calc palVal 4 N d / 4 ^ (k : ℕ) % 4
        = (Nat.digits 4 (palVal 4 N d)).getD (k : ℕ) 0 := (Nat.getD_digits _ (k : ℕ) (by norm_num)).symm
      _ = (palList 4 N d).getD (k : ℕ) 0 := by rw [digits_palVal 4 N (by norm_num) d hd]
      _ = (palList 4 N d)[(k : ℕ)] := List.getD_eq_getElem _ 0 hklen
      _ = extDig d (Palprimes.fold N (k : ℕ)) := getElem_palList 4 N d (k : ℕ) hklen
      _ = extDig d (k : ℕ) := by
          have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.1 k.isLt
          simp [Palprimes.fold, hkN]
      _ = (d k : ℕ) := extDig_fin d k
  calc ∏ k ∈ range (N + 1), g4 (palVal 4 N d / 4 ^ k % 4)
      = ∏ k : Fin (N + 1), g4 (palVal 4 N d / 4 ^ (k : ℕ) % 4) := (Fin.prod_univ_eq_prod_range _ (N + 1)).symm
    _ = ∏ k : Fin (N + 1), g4 (d k : ℕ) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hterm k]

end B4Level.D03

theorem B4Level.itemD03 : B4Level.ItemD03 := by
  intro N q
  classical
  have hwA : B4Level.wA N q =
      ∑ d ∈ (Palprimes.D0 4 N).filter (fun d => Nat.Coprime (Palprimes.palVal 4 N d) (Palprimes.bigB 4)),
        if q ∣ Palprimes.palVal 4 N d then B4Level.palWeight N (Palprimes.palVal 4 N d) else 0 := by
    unfold B4Level.wA
    rw [B4Level.D03.palSet_eq, Palprimes.piStar_eq_image 4 N (by norm_num)]
    exact Finset.sum_image (fun x _ y _ h => Palprimes.palVal_injective 4 N (by norm_num) h)
  have hwA2 : B4Level.wA N q =
      ∑ d ∈ (Palprimes.D0 4 N).filter (fun d => Nat.Coprime (Palprimes.palVal 4 N d) (Palprimes.bigB 4)),
        if q ∣ Palprimes.palVal 4 N d then Omega3.wDig 4 B4Level.g4 N d else 0 := by
    rw [hwA]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d 0 : ℕ) ≠ 0 := by
      have hD0 := (Finset.mem_filter.1 hd).1
      exact (Finset.mem_filter.1 hD0).2
    rw [B4Level.D03.palWeight_palVal N d hd0]
  have hset : (Finset.univ : Finset (Palprimes.DigVec 4 N)).filter
        (fun d => Nat.Coprime (Palprimes.palVal 4 N d) (Palprimes.bigB 4)) =
      (Palprimes.D0 4 N).filter (fun d => Nat.Coprime (Palprimes.palVal 4 N d) (Palprimes.bigB 4)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Palprimes.D0]
    constructor
    · intro hc
      exact ⟨Omega3.L17_d0 4 N (by norm_num) d hc, hc⟩
    · rintro ⟨_, hc⟩
      exact hc
  rw [hwA2, ← hset, Finset.sum_filter]
  unfold Omega3.AW
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : Nat.Coprime (Palprimes.palVal 4 N d) (Palprimes.bigB 4) <;>
    by_cases hq : q ∣ Palprimes.palVal 4 N d <;> simp [hc, hq]

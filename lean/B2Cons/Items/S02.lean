import B2Cons.Statements

namespace B2Cons.S02

open Finset

/-- Splitting `apVal` into the low part `u`, the palindrome `c` and the high part `h`. -/
lemma apVal_eq (n m : ℕ) (t : Idx n m) :
    apVal n m t = (1 + 2 * ((t.2.1.1 : ℕ) + (t.2.1.2 : ℕ))) +
      2 ^ (m + 2) * (Palprimes.palVal 2 n t.1 + 2 ^ (2 * n + 1) * (2 ^ (m + 1) + ((t.2.2.1 : ℕ) + (t.2.2.2 : ℕ)))) := by
  have h : 2 ^ (2 * n + m + 3) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) := by
    rw [← pow_add]; congr 1; omega
  unfold apVal
  rw [h]
  ring

lemma palVal_lt (n : ℕ) (d : Palprimes.DigVec 2 n) : Palprimes.palVal 2 n d < 2 ^ (2 * n + 1) := by
  rw [← Palprimes.ofDigits_palList]
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := Palprimes.palList 2 n d) (by norm_num) ?_
  · rwa [Palprimes.length_palList] at h
  · intro x hx
    unfold Palprimes.palList at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Palprimes.extDig_lt' (by norm_num) d _

lemma u_lt (m a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) : 1 + 2 * (a + b) < 2 ^ (m + 2) := by
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [h4]
  omega

/-- Arithmetic core: `u + P (c + Q h)` determines `u`, `c`, `h` when `u < P` and `c < Q`. -/
lemma arith (P Q u u' c c' h h' : ℕ) (hP : 0 < P) (hQ : 0 < Q) (hu : u < P) (hu' : u' < P) (hc : c < Q) (hc' : c' < Q)
    (e : u + P * (c + Q * h) = u' + P * (c' + Q * h')) : u = u' ∧ c = c' ∧ h = h' := by
  have e1 : (u + P * (c + Q * h)) % P = (u' + P * (c' + Q * h')) % P := by rw [e]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at e1
  have e2 : c + Q * h = c' + Q * h' := by
    have e3 : (u + P * (c + Q * h)) / P = (u' + P * (c' + Q * h')) / P := by rw [e]
    rw [Nat.add_mul_div_left _ _ hP, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hu',
      zero_add, zero_add] at e3
    exact e3
  have e4 : c = c' := by
    have e5 : (c + Q * h) % Q = (c' + Q * h') % Q := by rw [e2]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at e5
    exact e5
  refine ⟨e1, e4, ?_⟩
  have e6 : h = h' := by
    have e7 : (c + Q * h) / Q = (c' + Q * h') / Q := by rw [e2]
    rw [Nat.add_mul_div_left _ _ hQ, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc',
      zero_add, zero_add] at e7
    exact e7
  exact e6

lemma inj_fiber (n m : ℕ) (t t' : Idx n m) (h : apVal n m t = apVal n m t')
    (ha : (t.2.1.1 : ℕ) = (t'.2.1.1 : ℕ)) (ha' : (t.2.2.1 : ℕ) = (t'.2.2.1 : ℕ)) : t = t' := by
  have hP : 0 < 2 ^ (m + 2) := by positivity
  have hu := u_lt m t.2.1.1 t.2.1.2 t.2.1.1.isLt t.2.1.2.isLt
  have hu' := u_lt m t'.2.1.1 t'.2.1.2 t'.2.1.1.isLt t'.2.1.2.isLt
  have hc := palVal_lt n t.1
  have hc' := palVal_lt n t'.1
  obtain ⟨e1, e2, e3⟩ := arith (2 ^ (m + 2)) (2 ^ (2 * n + 1)) _ _ _ _ _ _ hP (by positivity) hu hu' hc hc'
    (by rw [← apVal_eq, ← apVal_eq]; exact h)
  have hd : t.1 = t'.1 := Palprimes.palVal_injective 2 n (by norm_num) e2
  have hb : (t.2.1.2 : ℕ) = (t'.2.1.2 : ℕ) := by omega
  have hb' : (t.2.2.2 : ℕ) = (t'.2.2.2 : ℕ) := by omega
  exact Prod.ext hd (Prod.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)) (Prod.ext (Fin.ext ha') (Fin.ext hb')))

end B2Cons.S02

open Finset in
theorem B2Cons.itemS02 : B2Cons.ItemS02 := by
  intro n m x
  have hcard : (univ : Finset (Fin (2 ^ m) × Fin (2 ^ m))).card = (2 ^ m) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun t : Idx n m => (t.2.1.1, t.2.2.1))
  · intro _ _
    exact mem_univ _
  · intro t ht t' ht' heq
    rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
    rw [Prod.mk.injEq] at heq
    exact B2Cons.S02.inj_fiber n m t t' (ht.2.trans ht'.2.symm) (congrArg Fin.val heq.1) (congrArg Fin.val heq.2)

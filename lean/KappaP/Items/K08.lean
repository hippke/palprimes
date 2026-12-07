import KappaP.Statements

namespace KappaP.K08
open Finset

/-- The flattened digits: `t_(m K + i) = u m i` for `j < M K`, zero beyond. -/
def tflat {M K : ℕ} (u : Fin M → Fin K → ℤ) (j : ℕ) : ℤ :=
  if h : j < M * K then u (finProdFinEquiv.symm ⟨j, h⟩).1 (finProdFinEquiv.symm ⟨j, h⟩).2 else 0

lemma tflat_pair {M K : ℕ} (u : Fin M → Fin K → ℤ) (x : Fin M × Fin K) :
    tflat u ((finProdFinEquiv x : Fin (M * K)) : ℕ) = u x.1 x.2 := by
  have h : ((finProdFinEquiv x : Fin (M * K)) : ℕ) < M * K := (finProdFinEquiv x).isLt
  unfold tflat
  rw [dif_pos h]
  have e : (⟨((finProdFinEquiv x : Fin (M * K)) : ℕ), h⟩ : Fin (M * K)) = finProdFinEquiv x :=
    Fin.eta _ _
  rw [e, Equiv.symm_apply_apply]

lemma sum_flat {M K : ℕ} (u : Fin M → Fin K → ℤ) (g : ℕ → ℤ) :
    ∑ m, ∑ i, u m i * g ((m : ℕ) * K + (i : ℕ)) = ∑ j ∈ range (M * K), tflat u j * g j := by
  calc ∑ m, ∑ i, u m i * g ((m : ℕ) * K + (i : ℕ))
      = ∑ x : Fin M × Fin K, u x.1 x.2 * g ((x.1 : ℕ) * K + (x.2 : ℕ)) :=
        (Fintype.sum_prod_type
          (fun x : Fin M × Fin K => u x.1 x.2 * g ((x.1 : ℕ) * K + (x.2 : ℕ)))).symm
    _ = ∑ x : Fin M × Fin K, tflat u ((finProdFinEquiv x : Fin (M * K)) : ℕ) *
          g ((finProdFinEquiv x : Fin (M * K)) : ℕ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hv : ((finProdFinEquiv x : Fin (M * K)) : ℕ) = (x.1 : ℕ) * K + (x.2 : ℕ) := by
          show (x.2 : ℕ) + K * (x.1 : ℕ) = _
          ring
        rw [tflat_pair, hv]
    _ = ∑ j : Fin (M * K), tflat u (j : ℕ) * g (j : ℕ) :=
        Equiv.sum_comp finProdFinEquiv (fun j : Fin (M * K) => tflat u (j : ℕ) * g (j : ℕ))
    _ = ∑ j ∈ range (M * K), tflat u j * g j :=
        Fin.sum_univ_eq_sum_range (fun j => tflat u j * g j) (M * K)

lemma uform_flat {K M : ℕ} (C : ℕ → ℕ) (u : Fin M → Fin K → ℤ) :
    uform C u = ∑ j ∈ range (M * K), tflat u j * (C j : ℤ) := by
  unfold uform
  exact sum_flat u (fun j => (C j : ℤ))

lemma mK_le (N : ℕ) : KappaP.mK N ≤ N := by
  unfold KappaP.mK
  omega

lemma cK_nat (b N M K j : ℕ) (hMK : M * K ≤ KappaP.mK N) (hj : j < M * K) :
    Palprimes.cK b N (KappaP.mK N - M * K + j) =
      b ^ (KappaP.mK N - M * K) * (b ^ j + b ^ (KappaP.ellK N + 2 * (M * K) - 1 - j)) := by
  have hL := mK_le N
  have hk : KappaP.mK N - M * K + j < N := by omega
  have e : 2 * N - (KappaP.mK N - M * K + j) =
      (KappaP.mK N - M * K) + (KappaP.ellK N + 2 * (M * K) - 1 - j) := by
    unfold KappaP.ellK
    omega
  unfold Palprimes.cK
  rw [if_pos hk, e]
  simp only [pow_add]
  ring

lemma cK_cast (b N M K j : ℕ) (hMK : M * K ≤ KappaP.mK N) (hj : j < M * K) :
    ((Palprimes.cK b N (KappaP.mK N - M * K + j) : ℕ) : ℤ) =
      (b : ℤ) ^ (KappaP.mK N - M * K) *
        ((b : ℤ) ^ j + (b : ℤ) ^ (KappaP.ellK N + 2 * (M * K) - 1 - j)) := by
  rw [cK_nat b N M K j hMK hj]
  push_cast
  ring

lemma palW_split (b M K : ℕ) (u : Fin M → Fin K → ℤ) :
    KappaP.palW b u = ∑ j ∈ range (M * K), tflat u j * (b : ℤ) ^ j +
      (b : ℤ) ^ (M * K + 1) * ∑ j ∈ range (M * K), tflat u j * (b : ℤ) ^ (M * K - 1 - j) := by
  have hpal : KappaP.palW b u =
      ∑ j ∈ range (M * K), tflat u j * ((b : ℤ) ^ j + (b : ℤ) ^ (2 * (M * K) - j)) := by
    unfold KappaP.palW
    rw [uform_flat]
    simp only [Nat.cast_add, Nat.cast_pow]
  rw [hpal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have e : 2 * (M * K) - j = (M * K + 1) + (M * K - 1 - j) := by omega
  rw [e]
  simp only [pow_add]
  ring

end KappaP.K08

open KappaP KappaP.K08 Finset in
theorem KappaP.itemK08 : KappaP.ItemK08 := by
  intro hK7 b H K M N u s hb hH hMK hW hu hs hfreq
  have hL : KappaP.mK N ≤ N := mK_le N
  have h3 : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hbZ : (b : ℤ) ≠ 0 := by omega
  have hHZ : (H : ℤ) ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) := by
    have h1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have h2 : (H : ℤ) ≤ ((b - 1 : ℕ) : ℤ) ^ 2 * ((b : ℤ) + 1) := by exact_mod_cast hH
    rw [h1] at h2
    exact h2
  have hu2 : ∀ a c, -(H : ℤ) ≤ u a c ∧ u a c ≤ (H : ℤ) := by
    intro a c
    have h := hu
    simp only [ubox, B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at h
    exact h a c
  have hbound : ∀ i, |tflat u i| ≤ (H : ℤ) := by
    intro i
    unfold tflat
    split_ifs with h
    · exact abs_le.mpr (hu2 _ _)
    · simp
  have hlt : 2 * ((b : ℤ) ^ 2 - 1) < (b : ℤ) ^ KappaP.ellK N := by
    have h := hW
    unfold KappaP.WK at h
    have h' : 2 * (b : ℤ) ^ 2 ≤ (b : ℤ) ^ KappaP.ellK N := by exact_mod_cast h
    linarith
  have hs2 : 2 * |s| ≤ (b : ℤ) ^ KappaP.ellK N := by
    have h := hs
    unfold KappaP.WK at h
    push_cast at h
    exact h
  dsimp only [KappaP.freqK] at hfreq
  rw [uform_flat] at hfreq
  have hcast : ∀ j ∈ range (M * K),
      tflat u j * ((Palprimes.cK b N (KappaP.mK N - M * K + j) : ℕ) : ℤ) =
        (b : ℤ) ^ (KappaP.mK N - M * K) *
          (tflat u j * ((b : ℤ) ^ j + (b : ℤ) ^ (KappaP.ellK N + 2 * (M * K) - 1 - j))) := by
    intro j hj
    rw [mem_range] at hj
    rw [cK_cast b N M K j hMK hj]
    ring
  rw [Finset.sum_congr rfl hcast, ← Finset.mul_sum] at hfreq
  have hpowL : ((b ^ KappaP.mK N : ℕ) : ℤ) = (b : ℤ) ^ (KappaP.mK N - M * K) * (b : ℤ) ^ (M * K) := by
    rw [← pow_add, Nat.sub_add_cancel hMK]
    norm_cast
  rw [hpowL] at hfreq
  have hX : ∑ j ∈ range (M * K), tflat u j * ((b : ℤ) ^ j + (b : ℤ) ^ (KappaP.ellK N + 2 * (M * K) - 1 - j))
      + s * (b : ℤ) ^ (M * K) = 0 := by
    have hne : (b : ℤ) ^ (KappaP.mK N - M * K) ≠ 0 := pow_ne_zero _ hbZ
    have hmul : (b : ℤ) ^ (KappaP.mK N - M * K) *
        (∑ j ∈ range (M * K), tflat u j * ((b : ℤ) ^ j + (b : ℤ) ^ (KappaP.ellK N + 2 * (M * K) - 1 - j))
          + s * (b : ℤ) ^ (M * K)) = 0 := by
      linear_combination hfreq
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨hs0, h1, h2⟩ := hK7 b (M * K) (KappaP.ellK N) (H : ℤ) (tflat u) s hb hHZ hbound hlt hs2 hX
  refine ⟨hs0, ?_⟩
  rw [palW_split b M K u, h1, h2]
  simp

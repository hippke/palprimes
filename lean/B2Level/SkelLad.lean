import B2Level.SkelPoly
import B3High.Items.L01
import B3High.Items.L02

/-! # Skeleton, the ladder (R 2.1 to 2.5): Lemma L and the charge `φ(β)` -/

set_option linter.style.longLine false

open Finset

namespace B2Level

theorem L01 : B3High.ItemL01 := B3High.itemL01
theorem L02 : B3High.ItemL02 := B3High.itemL02

/-! ### The charge -/

lemma chargeL_le {gmax : ℝ} {β : Fin 11 → ℝ} {L : Level} (hL : Fits β L) :
    ∀ {Ls : List Level}, L ∈ Ls → chargeL gmax β Ls ≤ gR L
  | L' :: Ls, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [chargeL, hL, ite_true]; exact min_le_left _ _
    · have := chargeL_le (gmax := gmax) hL h
      simp only [chargeL]
      split_ifs
      · exact (min_le_right _ _).trans this
      · exact this

lemma chargeL_attained (gmax : ℝ) (β : Fin 11 → ℝ) :
    ∀ Ls : List Level, chargeL gmax β Ls = gmax ∨ ∃ L ∈ Ls, Fits β L ∧ chargeL gmax β Ls = gR L
  | [] => Or.inl rfl
  | L :: Ls => by
    simp only [chargeL]
    split_ifs with h
    · rcases min_choice (gR L) (chargeL gmax β Ls) with e | e
      · exact Or.inr ⟨L, by simp, h, e⟩
      · rcases chargeL_attained gmax β Ls with e' | ⟨L', hL', hf, e'⟩
        · exact Or.inl (e.trans e')
        · exact Or.inr ⟨L', by simp [hL'], hf, e.trans e'⟩
    · rcases chargeL_attained gmax β Ls with e' | ⟨L', hL', hf, e'⟩
      · exact Or.inl e'
      · exact Or.inr ⟨L', by simp [hL'], hf, e'⟩

/-! ### Single functionals -/

lemma posOK_s {z : List ℤ} {f : Fn} {d : ℕ} (h : posOK z f d = true) : (0 : ℝ) < f.s := by
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1

/-- Kind (v): `ϱ_β(d)` never exceeds the threshold. -/
lemma vac_rho (J : AllItems) {z : List ℤ} {f : Fn} {d t : ℕ} {β : Fin 11 → ℝ} (hd : 1 ≤ d) (hβ : Prob β) (hs : SuppIn z β)
    (hp : posOK z f d = true) (hv : vacOK z f d t = true) : B3Block.rho (H := 10) β (d : ℤ) ≤ (t : ℝ) / 10 ^ 7 := by
  have h4 := J.L04 z f d β hd hβ hs hp
  have hs0 := posOK_s hp
  have h5 : ∑ k : Fin 11, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10) ≤ ∑ k : Fin 11, β k * ((f.s : ℝ) * t / 10 ^ 10) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rcases hD : inD z (k : ℕ) with _ | _
    · rw [hs k hD]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (hβ.1 k)
      have h := List.all_eq_true.1 hv (k : ℕ) (List.mem_range.2 k.2)
      simp only [hD, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
      have h' : (ellN z f d (k : ℕ) : ℝ) ≤ (f.s : ℝ) * t := by exact_mod_cast h
      gcongr
  rw [← Finset.sum_mul, hβ.2, one_mul] at h5
  have h6 := h4.trans h5
  have e : (f.s : ℝ) * t / 10 ^ 10 = f.s / 1000 * (t / 10 ^ 7) := by ring
  rw [e] at h6
  exact le_of_mul_le_mul_left h6 (by positivity)

/-- Kind (f): if `ϱ_β(d)` exceeds the threshold, the functional is at least the charge of the level above. -/
lemma fn_ge (J : AllItems) {z : List ℤ} {f : Fn} {d t g : ℕ} {β : Fin 11 → ℝ} (hd : 1 ≤ d) (hβ : Prob β) (hs : SuppIn z β)
    (hp : posOK z f d = true) (hr : (t : ℝ) / 10 ^ 7 < B3Block.rho (H := 10) β (d : ℤ)) :
    (g : ℝ) / 10 ^ 7 ≤ ∑ k : Fin 11, β k * ((phiZ z f g d t (k : ℕ) : ℝ) / 10 ^ 10) := by
  have h4 := J.L04 z f d β hd hβ hs hp
  have hs0 := posOK_s hp
  have e : ∑ k : Fin 11, β k * ((phiZ z f g d t (k : ℕ) : ℝ) / 10 ^ 10) =
      ∑ k : Fin 11, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10) + ((g : ℝ) / 10 ^ 7 - f.s / 1000 * (t / 10 ^ 7)) := by
    have : ∀ k : Fin 11, β k * ((phiZ z f g d t (k : ℕ) : ℝ) / 10 ^ 10) =
        β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10) + β k * ((g : ℝ) / 10 ^ 7 - f.s / 1000 * (t / 10 ^ 7)) := fun k => by
      unfold phiZ; push_cast; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hβ.2, one_mul]
  rw [e]
  have : (f.s : ℝ) / 1000 * (t / 10 ^ 7) ≤ f.s / 1000 * B3Block.rho (H := 10) β (d : ℤ) :=
    mul_le_mul_of_nonneg_left hr.le (by positivity)
  linarith

/-! ### Lemma L -/

/-- What the ladder gives for one `β`. -/
def LadConcl (C : PCert) (β : Fin 11 → ℝ) (t : ℝ) : Prop :=
  ∃ φ : Fin 11 → ℝ, t ≤ ∑ k, β k * φ k ∧
    B3Block.NormCond (H := 10) (zR C.z) φ th1 ((C.p0 : ℝ) / 10000) ∧
    B3Block.NormCond (H := 10) (zR C.z) φ th1 ((C.p1 : ℝ) / 10000)

lemma lad_sound (J : AllItems) (C : PCert) (hlz : lzOK C.z C.lz = true) (h0 : 10000 < C.p0) (h1 : 10000 < C.p1)
    {β : Fin 11 → ℝ} (hβ : Prob β) (hs : SuppIn C.z β) (t : ℝ) :
    ∀ (rs : List Rung) (g : ℕ), ladOK C g rs = true → t ≤ (g : ℝ) / 10 ^ 7 →
      (∀ r ∈ rs, Fits β r.lev → t ≤ gR r.lev) → LadConcl C β t
  | [], g, h, ht, _ => by
    simp only [ladOK, Bool.and_eq_true] at h
    refine ⟨fun _ => (((g : ℤ) * 1000 : ℤ) : ℝ) / 10 ^ 10, ?_, J.L03 L01 L02 C.z C.lz C.p0 (fun _ => (g : ℤ) * 1000) h0 hlz h.1,
      J.L03 L01 L02 C.z C.lz C.p1 (fun _ => (g : ℤ) * 1000) h1 hlz h.2⟩
    rw [← Finset.sum_mul, hβ.2, one_mul]
    refine ht.trans (le_of_eq ?_)
    push_cast; ring
  | r :: rs, g, h, ht, hfit => by
    simp only [ladOK, Bool.and_eq_true] at h
    by_cases hf : Fits β r.lev
    · exact lad_sound J C hlz h0 h1 hβ hs t rs r.lev.g h.2 (hfit r (by simp) hf) fun r' hr' => hfit r' (by simp [hr'])
    · unfold Fits at hf
      push Not at hf
      obtain ⟨d, hd1, hd10, hd⟩ := hf
      have hi := List.all_eq_true.1 h.1 (d - 1) (List.mem_range.2 (by omega))
      rw [show d - 1 + 1 = d by omega] at hi
      simp only [fnOK, Bool.and_eq_true, Bool.or_eq_true] at hi
      obtain ⟨hp, hv | ⟨hn0, hn1⟩⟩ := hi
      · exact absurd (vac_rho J hd1 hβ hs hp hv) (not_le.2 hd)
      · exact ⟨fun k => (phiZ C.z (r.fns.getD (d - 1) ⟨0, []⟩) g d (tauN r.lev d) (k : ℕ) : ℝ) / 10 ^ 10,
          ht.trans (fn_ge J hd1 hβ hs hp hd), J.L03 L01 L02 C.z C.lz C.p0 _ h0 hlz hn0,
          J.L03 L01 L02 C.z C.lz C.p1 _ h1 hlz hn1⟩

/-! ### The universal level -/

lemma D0 (J : AllItems) : ∀ C ∈ certs, certOK uniL.g C = true ∧ levsOK uniL.g C = true := by
  have h : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun h => Bool.and_eq_true_iff.1 h
  intro C hC
  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h J.D01, h J.D02, h J.D03, h J.D04, h J.D05, h J.D06, h J.D07, h J.D08]

lemma D09' (J : AllItems) : uniOK uniL uniFns = true ∧ levelOK uniL = true ∧ uniL.g ≤ 13000000 ∧
    ∃ L ∈ levels, L.g ≤ 100000 := by
  have h := J.D09
  unfold ItemD09 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, L, hL, h4⟩ := h
  exact ⟨h1, h2, h3, L, hL, of_decide_eq_true h4⟩

lemma levs (J : AllItems) {L : Level} (hL : L ∈ levels) : levelOK L = true ∧ L.g ≤ uniL.g := by
  unfold levels at hL
  obtain ⟨C, hC, hm⟩ := List.mem_flatMap.1 hL
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
  have h := List.all_eq_true.1 (D0 J C hC).2 r hr
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

lemma uni_fits (J : AllItems) {β : Fin 11 → ℝ} (hβ : Prob β) : Fits β uniL := by
  intro d hd1 hd10
  have h := List.all_eq_true.1 (D09' J).1 (d - 1) (List.mem_range.2 (by omega))
  rw [show d - 1 + 1 = d by omega] at h
  simp only [Bool.and_eq_true] at h
  refine vac_rho J hd1 hβ (fun k hk => ?_) h.1 h.2
  exfalso
  revert hk k
  decide

/-- The charge `φ(β)`. -/
noncomputable def charge (β : Fin 11 → ℝ) : ℝ := chargeL (gR uniL) β levels

lemma charge_attained (J : AllItems) {β : Fin 11 → ℝ} (hβ : Prob β) :
    ∃ L : Level, levelOK L = true ∧ Fits β L ∧ charge β = gR L := by
  rcases chargeL_attained (gR uniL) β levels with e | ⟨L, hL, hf, e⟩
  · exact ⟨uniL, (D09' J).2.1, uni_fits J hβ, e⟩
  · exact ⟨L, (levs J hL).1, hf, e⟩

lemma charge_nonneg (β : Fin 11 → ℝ) : 0 ≤ charge β := by
  have hg : ∀ L : Level, 0 ≤ gR L := fun L => by unfold gR; positivity
  unfold charge
  rcases chargeL_attained (gR uniL) β levels with e | ⟨L, _, _, e⟩ <;> rw [e] <;> exact hg _

lemma charge_le_uni (J : AllItems) (β : Fin 11 → ℝ) : charge β ≤ gR uniL := by
  unfold charge
  rcases chargeL_attained (gR uniL) β levels with e | ⟨L, hL, _, e⟩ <;> rw [e]
  have := (levs J hL).2
  have h' : (L.g : ℝ) ≤ uniL.g := by exact_mod_cast this
  unfold gR; gcongr

lemma charge_le (J : AllItems) (β : Fin 11 → ℝ) : charge β ≤ 13 / 10 := by
  refine (charge_le_uni J β).trans ?_
  have h' : (uniL.g : ℝ) ≤ 13000000 := by exact_mod_cast (D09' J).2.2.1
  unfold gR
  rw [div_le_iff₀ (by positivity)]
  refine h'.trans (by norm_num)

/-- A type with one digit only pays almost nothing (PF 2.3, last line). -/
lemma charge_single (J : AllItems) {β : Fin 11 → ℝ} (hβ : ∀ k, k ≠ 0 → β k = 0) : charge β ≤ 1 / 100 := by
  obtain ⟨-, -, -, L, hL, hg⟩ := D09' J
  have hf : Fits β L := by
    intro d hd1 _
    have h0 : B3Block.rho (H := 10) β (d : ℤ) = 0 := by
      unfold B3Block.rho
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h
      · by_cases hk : k = 0
        · subst hk
          exfalso
          simp only [Fin.val_zero] at h
          omega
        · rw [hβ k hk, zero_mul, Real.sqrt_zero]
      · rfl
    rw [h0]
    unfold tauR; positivity
  refine (chargeL_le hf hL).trans ?_
  have h' : (L.g : ℝ) ≤ 100000 := by exact_mod_cast hg
  unfold gR
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Lemma L for one certificate. -/
lemma cert_sound (J : AllItems) {C : PCert} (hC : certOK uniL.g C = true) (hmem : C ∈ certs) {β : Fin 11 → ℝ}
    (hβ : Prob β) (hs : SuppIn C.z β) : LadConcl C β (charge β) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨h0, h01⟩, hlz⟩, hl⟩ := hC
  refine lad_sound J C hlz h0 (by omega) hβ hs _ C.rungs uniL.g hl (charge_le_uni J β) fun r hr hf => ?_
  refine chargeL_le hf ?_
  unfold levels
  exact List.mem_flatMap.2 ⟨C, hmem, List.mem_map.2 ⟨r, hr, rfl⟩⟩

/-! ### The polynomial hypothesis -/

/-- The frequencies of a type. -/
noncomputable def betaOf (m : Fin 11 → ℕ) (k : Fin 11) : ℝ := (m k : ℝ) / ((∑ k, m k : ℕ) : ℝ)

/-- The penalty `κ φ(m/κ)` of a type. -/
noncomputable def pen (m : Fin 11 → ℕ) : ℝ := ((∑ k, m k : ℕ) : ℝ) * charge (betaOf m)

lemma betaOf_prob {m : Fin 11 → ℕ} (hm : 0 < ∑ k, m k) : Prob (betaOf m) := by
  refine ⟨fun k => by unfold betaOf; positivity, ?_⟩
  unfold betaOf
  rw [← Finset.sum_div, ← Nat.cast_sum, div_self (by exact_mod_cast hm.ne')]

/-- (P1) and (P2) of R 2.3 for every `p ∈ [20/19, 2]`, with a polynomial that satisfies (A). -/
def LadHyp (H : ℕ) (f : ℝ → ℝ) (pn : (Fin (H + 1) → ℕ) → ℝ) (θ₁ : ℝ) : Prop :=
  ∀ p : ℝ, 20 / 19 ≤ p → p ≤ 2 → ∃ z : Fin (H + 1) → ℝ, (∀ θ, f θ ≤ ‖B3Block.trigP z θ‖ ^ 2) ∧
    ∀ m : Fin (H + 1) → ℕ, 0 < ∑ k, m k → (∀ k, z k = 0 → m k = 0) →
      ∃ φ : Fin (H + 1) → ℝ, pn m ≤ ∑ k, φ k * m k ∧ B3Block.NormCond z φ θ₁ p

lemma th1_pos : 0 < th1 := by unfold th1; exact Real.exp_pos _

lemma type_lad (J : AllItems) {C : PCert} (hC : certOK uniL.g C = true) (hmem : C ∈ certs) {m : Fin 11 → ℕ}
    (hm : 0 < ∑ k, m k) (hz : ∀ k, zR C.z k = 0 → m k = 0) :
    ∃ φ : Fin 11 → ℝ, pen m ≤ ∑ k, φ k * m k ∧
      B3Block.NormCond (H := 10) (zR C.z) φ th1 ((C.p0 : ℝ) / 10000) ∧
      B3Block.NormCond (H := 10) (zR C.z) φ th1 ((C.p1 : ℝ) / 10000) := by
  have hs : SuppIn C.z (betaOf m) := fun k hk => by
    have h0 : C.z.getD (k : ℕ) 0 = 0 := by simpa [inD] using hk
    have : m k = 0 := hz k (by unfold zR; rw [h0]; simp)
    unfold betaOf; rw [this]; simp
  obtain ⟨φ, h1, h2, h3⟩ := cert_sound J hC hmem (betaOf_prob hm) hs
  refine ⟨φ, ?_, h2, h3⟩
  have hn : (0 : ℝ) < ((∑ k, m k : ℕ) : ℝ) := by exact_mod_cast hm
  unfold pen
  refine (mul_le_mul_of_nonneg_left h1 hn.le).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold betaOf
  field_simp

lemma lad_use (J : AllItems) {C : PCert} (hC : certOK uniL.g C = true) (hmem : C ∈ certs) {Q : ℝ → ℝ} (hQ : Majorises Q)
    (hmod : ∀ θ, ‖B3Block.trigP (H := 10) (zR C.z) θ‖ ^ 2 = Q (f2 θ)) {p : ℝ}
    (ha : (C.p0 : ℝ) / 10000 ≤ p) (hb : p ≤ (C.p1 : ℝ) / 10000) :
    ∃ z : Fin 11 → ℝ, (∀ θ, f2 θ ≤ ‖B3Block.trigP (H := 10) z θ‖ ^ 2) ∧
    ∀ m : Fin 11 → ℕ, 0 < ∑ k, m k → (∀ k, z k = 0 → m k = 0) →
      ∃ φ : Fin 11 → ℝ, pen m ≤ ∑ k, φ k * m k ∧ B3Block.NormCond (H := 10) z φ th1 p := by
  refine ⟨zR C.z, f2_le_of _ _ hQ hmod, fun m hm hz => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := type_lad J hC hmem hm hz
  have h0 : (1 : ℝ) ≤ (C.p0 : ℝ) / 10000 := by
    simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hC
    have : (10000 : ℝ) < C.p0 := by exact_mod_cast hC.1.1.1
    rw [le_div_iff₀ (by norm_num)]; linarith
  exact ⟨φ, h1, B3High.I.B01 10 _ _ _ _ _ p th1_pos h0 ha hb h2 h3⟩

theorem ladHyp (J : AllItems) : LadHyp 10 f2 pen th1 := by
  intro p h1 h2
  have e1 : ((cert1.p1 : ℕ) : ℝ) / 10000 = 11715 / 10000 := by norm_num [cert1]
  have f1 : ((cert1.p0 : ℕ) : ℝ) / 10000 = 10520 / 10000 := by norm_num [cert1]
  have e2 : ((cert2.p1 : ℕ) : ℝ) / 10000 = 12685 / 10000 := by norm_num [cert2]
  have f2 : ((cert2.p0 : ℕ) : ℝ) / 10000 = 11715 / 10000 := by norm_num [cert2]
  have e3 : ((cert3.p1 : ℕ) : ℝ) / 10000 = 13075 / 10000 := by norm_num [cert3]
  have f3 : ((cert3.p0 : ℕ) : ℝ) / 10000 = 12685 / 10000 := by norm_num [cert3]
  have e4 : ((cert4.p1 : ℕ) : ℝ) / 10000 = 13465 / 10000 := by norm_num [cert4]
  have f4 : ((cert4.p0 : ℕ) : ℝ) / 10000 = 13075 / 10000 := by norm_num [cert4]
  have e5 : ((cert5.p1 : ℕ) : ℝ) / 10000 = 14355 / 10000 := by norm_num [cert5]
  have f5 : ((cert5.p0 : ℕ) : ℝ) / 10000 = 13465 / 10000 := by norm_num [cert5]
  have e6 : ((cert6.p1 : ℕ) : ℝ) / 10000 = 15065 / 10000 := by norm_num [cert6]
  have f6 : ((cert6.p0 : ℕ) : ℝ) / 10000 = 14355 / 10000 := by norm_num [cert6]
  have e7 : ((cert7.p1 : ℕ) : ℝ) / 10000 = 17915 / 10000 := by norm_num [cert7]
  have f7 : ((cert7.p0 : ℕ) : ℝ) / 10000 = 15065 / 10000 := by norm_num [cert7]
  have e8 : ((cert8.p1 : ℕ) : ℝ) / 10000 = 20000 / 10000 := by norm_num [cert8]
  have f8 : ((cert8.p0 : ℕ) : ℝ) / 10000 = 17915 / 10000 := by norm_num [cert8]
  have a0 : (10520 / 10000 : ℝ) ≤ p := le_trans (by norm_num) h1
  rcases le_total p (11715 / 10000) with b1 | a1
  · exact lad_use J (D0 J cert1 (by simp [certs])).1 (by simp [certs]) J.AP1 mod1 (f1.le.trans a0) (b1.trans e1.ge)
  rcases le_total p (12685 / 10000) with b2 | a2
  · exact lad_use J (D0 J cert2 (by simp [certs])).1 (by simp [certs]) J.AP2 mod2 (f2.le.trans a1) (b2.trans e2.ge)
  rcases le_total p (13075 / 10000) with b3 | a3
  · exact lad_use J (D0 J cert3 (by simp [certs])).1 (by simp [certs]) J.AP3 mod3 (f3.le.trans a2) (b3.trans e3.ge)
  rcases le_total p (13465 / 10000) with b4 | a4
  · exact lad_use J (D0 J cert4 (by simp [certs])).1 (by simp [certs]) J.AP4 mod4 (f4.le.trans a3) (b4.trans e4.ge)
  rcases le_total p (14355 / 10000) with b5 | a5
  · exact lad_use J (D0 J cert5 (by simp [certs])).1 (by simp [certs]) J.AP5 mod5 (f5.le.trans a4) (b5.trans e5.ge)
  rcases le_total p (15065 / 10000) with b6 | a6
  · exact lad_use J (D0 J cert6 (by simp [certs])).1 (by simp [certs]) J.AP6 mod6 (f6.le.trans a5) (b6.trans e6.ge)
  rcases le_total p (17915 / 10000) with b7 | a7
  · exact lad_use J (D0 J cert7 (by simp [certs])).1 (by simp [certs]) J.AP7 mod7 (f7.le.trans a6) (b7.trans e7.ge)
  · exact lad_use J (D0 J cert8 (by simp [certs])).1 (by simp [certs]) J.AP8 mod8 (f8.le.trans a7) (h2.trans (le_trans (by norm_num) e8.ge))

end B2Level

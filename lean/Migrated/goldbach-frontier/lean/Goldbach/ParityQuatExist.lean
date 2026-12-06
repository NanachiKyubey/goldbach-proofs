import Goldbach.ParityQuatDefs

/-!
# Jacobi's four-square count, part 2: a norm-`p` quaternion in every line

For an odd prime `p`, `a² + b² = -1` in `ZMod p`, and every `o : Option (ZMod p)`, there is a Lipschitz
quaternion `y` with `N y = p` and `phi y (vec o) = 0`.  Pigeonhole on `[0, √p]⁴` gives `N = m p`, `m ≤ 4`;
then a halving step (`N` even) and a `m = 3` step.
-/

open scoped Quaternion
open Finset

namespace Goldbach.Parity

noncomputable section

lemma qmk_mul (a b c d a' b' c' d' : ℤ) :
    qmk a b c d * qmk a' b' c' d' =
      qmk (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') := by
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

lemma qmk_sub (a b c d a' b' c' d' : ℤ) :
    qmk a b c d - qmk a' b' c' d' = qmk (a - a') (b - b') (c - c') (d - d') := by
  apply Quaternion.ext <;> simp

lemma qmk_add (a b c d a' b' c' d' : ℤ) :
    qmk a b c d + qmk a' b' c' d' = qmk (a + a') (b + b') (c + c') (d + d') := by
  apply Quaternion.ext <;> simp

lemma qmk_star (a b c d : ℤ) : star (qmk a b c d) = qmk a (-b) (-c) (-d) := by
  apply Quaternion.ext <;> simp

lemma qmk_smul (n a b c d : ℤ) : n • qmk a b c d = qmk (n * a) (n * b) (n * c) (n * d) := by
  apply Quaternion.ext <;> simp

section Exist

variable {p : ℕ} [hp : Fact p.Prime] (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1)

lemma step_of_mul (v : Fin 2 → ZMod p) (u y y' : ℍ[ℤ]) (c : ℤ) (hc : (c : ZMod p) ≠ 0)
    (h : u * y = c • y') (hy : (phi a b hab y).mulVec v = 0) : (phi a b hab y').mulVec v = 0 := by
  have h1 : (phi a b hab (u * y)).mulVec v = 0 := by
    rw [map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  rw [h, map_zsmul, Matrix.smul_mulVec] at h1
  funext i
  have := congrFun h1 i
  simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hc

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : ((2 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma three_ne_zero_zmod (hp3 : p ≠ 3) : ((3 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this)

/-- Halving step: an even norm can be halved inside the kernel. -/
lemma half_step (hp2 : p ≠ 2) (v : Fin 2 → ZMod p) (y : ℍ[ℤ])
    (hy : (phi a b hab y).mulVec v = 0) (hev : Quaternion.normSq y % 2 = 0) :
    ∃ y' : ℍ[ℤ], 2 * Quaternion.normSq y' = Quaternion.normSq y ∧
      (phi a b hab y').mulVec v = 0 := by
  have h2 := two_ne_zero_zmod (p := p) hp2
  have hn : Quaternion.normSq y = y.re ^ 2 + y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 :=
    Quaternion.normSq_def' y
  rw [hn] at hev
  have s0 := sq_mod4 y.re
  have s1 := sq_mod4 y.imI
  have s2 := sq_mod4 y.imJ
  have s3 := sq_mod4 y.imK
  have hsum : (y.re + y.imI + y.imJ + y.imK) % 2 = 0 := by omega
  have hy' : y = qmk y.re y.imI y.imJ y.imK := rfl
  by_cases hA : y.re % 2 = y.imI % 2
  · obtain ⟨s₁, s₂, s₃, s₄, hs⟩ : ∃ s₁ s₂ s₃ s₄ : ℤ, y.re = s₁ - s₂ ∧ y.imI = s₁ + s₂ ∧
        y.imJ = s₃ - s₄ ∧ y.imK = s₃ + s₄ :=
      ⟨(y.re + y.imI) / 2, (y.imI - y.re) / 2, (y.imJ + y.imK) / 2, (y.imK - y.imJ) / 2,
        by omega, by omega, by omega, by omega⟩
    obtain ⟨e0, e1, e2, e3⟩ := hs
    refine ⟨qmk s₁ s₂ s₃ s₄, ?_, ?_⟩
    · rw [normSq_qmk, hn, e0, e1, e2, e3]; ring
    · refine step_of_mul a b hab v (qmk 1 (-1) 0 0) y _ 2 h2 ?_ hy
      rw [hy', e0, e1, e2, e3, qmk_mul, qmk_smul]
      congr 1 <;> ring
  · by_cases hB : y.re % 2 = y.imJ % 2
    · obtain ⟨s₁, s₂, s₃, s₄, hs⟩ : ∃ s₁ s₂ s₃ s₄ : ℤ, y.re = s₁ - s₃ ∧ y.imI = s₂ + s₄ ∧
          y.imJ = s₁ + s₃ ∧ y.imK = s₄ - s₂ :=
        ⟨(y.re + y.imJ) / 2, (y.imI - y.imK) / 2, (y.imJ - y.re) / 2, (y.imK + y.imI) / 2,
          by omega, by omega, by omega, by omega⟩
      obtain ⟨e0, e1, e2, e3⟩ := hs
      refine ⟨qmk s₁ s₂ s₃ s₄, ?_, ?_⟩
      · rw [normSq_qmk, hn, e0, e1, e2, e3]; ring
      · refine step_of_mul a b hab v (qmk 1 0 (-1) 0) y _ 2 h2 ?_ hy
        rw [hy', e0, e1, e2, e3, qmk_mul, qmk_smul]
        congr 1 <;> ring
    · obtain ⟨s₁, s₂, s₃, s₄, hs⟩ : ∃ s₁ s₂ s₃ s₄ : ℤ, y.re = s₁ - s₄ ∧ y.imI = s₂ - s₃ ∧
          y.imJ = s₂ + s₃ ∧ y.imK = s₁ + s₄ :=
        ⟨(y.re + y.imK) / 2, (y.imI + y.imJ) / 2, (y.imJ - y.imI) / 2, (y.imK - y.re) / 2,
          by omega, by omega, by omega, by omega⟩
      obtain ⟨e0, e1, e2, e3⟩ := hs
      refine ⟨qmk s₁ s₂ s₃ s₄, ?_, ?_⟩
      · rw [normSq_qmk, hn, e0, e1, e2, e3]; ring
      · refine step_of_mul a b hab v (qmk 1 0 0 (-1)) y _ 2 h2 ?_ hy
        rw [hy', e0, e1, e2, e3, qmk_mul, qmk_smul]
        congr 1 <;> ring

/-- The `N = 3p` step. -/
lemma three_step (hp3 : p ≠ 3) (v : Fin 2 → ZMod p) (y : ℍ[ℤ])
    (hy : (phi a b hab y).mulVec v = 0) (hN : Quaternion.normSq y = 3 * p) :
    ∃ y' : ℍ[ℤ], Quaternion.normSq y' = p ∧ (phi a b hab y').mulVec v = 0 := by
  have h3 := three_ne_zero_zmod (p := p) hp3
  have hn : Quaternion.normSq y = y.re ^ 2 + y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 :=
    Quaternion.normSq_def' y
  have hN0 := hN
  rw [hn] at hN
  obtain ⟨q₀, r₀, h₀, hr₀, hr₀'⟩ : ∃ q r : ℤ, y.re = 3 * q + r ∧ -1 ≤ r ∧ r ≤ 1 :=
    ⟨(y.re + 1) / 3, (y.re + 1) % 3 - 1, by omega, by omega, by omega⟩
  obtain ⟨q₁, r₁, h₁, hr₁, hr₁'⟩ : ∃ q r : ℤ, y.imI = 3 * q + r ∧ -1 ≤ r ∧ r ≤ 1 :=
    ⟨(y.imI + 1) / 3, (y.imI + 1) % 3 - 1, by omega, by omega, by omega⟩
  obtain ⟨q₂, r₂, h₂, hr₂, hr₂'⟩ : ∃ q r : ℤ, y.imJ = 3 * q + r ∧ -1 ≤ r ∧ r ≤ 1 :=
    ⟨(y.imJ + 1) / 3, (y.imJ + 1) % 3 - 1, by omega, by omega, by omega⟩
  obtain ⟨q₃, r₃, h₃, hr₃, hr₃'⟩ : ∃ q r : ℤ, y.imK = 3 * q + r ∧ -1 ≤ r ∧ r ≤ 1 :=
    ⟨(y.imK + 1) / 3, (y.imK + 1) % 3 - 1, by omega, by omega, by omega⟩
  have hy' : y = qmk (3 * q₀ + r₀) (3 * q₁ + r₁) (3 * q₂ + r₂) (3 * q₃ + r₃) := by
    rw [← h₀, ← h₁, ← h₂, ← h₃]; rfl
  -- the norm of r is 3
  have hr_le : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr₀') (by linarith : (0:ℤ) ≤ r₀ + 1),
      mul_nonneg (sub_nonneg.2 hr₁') (by linarith : (0:ℤ) ≤ r₁ + 1),
      mul_nonneg (sub_nonneg.2 hr₂') (by linarith : (0:ℤ) ≤ r₂ + 1),
      mul_nonneg (sub_nonneg.2 hr₃') (by linarith : (0:ℤ) ≤ r₃ + 1)]
  have hexp : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 3 * (p - 3 * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) -
      2 * (q₀ * r₀ + q₁ * r₁ + q₂ * r₂ + q₃ * r₃)) := by
    rw [h₀, h₁, h₂, h₃] at hN
    linear_combination hN
  have hr3 : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 3 := by
    have hnn : 0 ≤ r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by positivity
    generalize hw : p - 3 * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) -
      2 * (q₀ * r₀ + q₁ * r₁ + q₂ * r₂ + q₃ * r₃) = w at hexp
    generalize hS : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = S at hexp hnn hr_le ⊢
    have hS0 : S = 0 ∨ S = 3 := by omega
    rcases hS0 with hS0 | hS3
    · exfalso
      rw [← hS] at hS0
      have e0 : r₀ ^ 2 = 0 := by linarith [sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
      have e1 : r₁ ^ 2 = 0 := by linarith [sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
      have e2 : r₂ ^ 2 = 0 := by linarith [sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
      have e3 : r₃ ^ 2 = 0 := by linarith [sq_nonneg r₀, sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
      have hr0 : r₀ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e0
      have hr1 : r₁ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
      have hr2 : r₂ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e2
      have hr3' : r₃ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e3
      rw [h₀, h₁, h₂, h₃, hr0, hr1, hr2, hr3'] at hN
      have hdvd : (3 : ℤ) ∣ (p : ℤ) := ⟨q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2, by nlinarith [hN]⟩
      have hdvd' : (3 : ℕ) ∣ p := by exact_mod_cast hdvd
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 hdvd').symm
    · exact hS3
  set q : ℍ[ℤ] := qmk q₀ q₁ q₂ q₃ with hq
  set r : ℍ[ℤ] := qmk r₀ r₁ r₂ r₃ with hr
  have hrr : star r * r = qmk 3 0 0 0 := by
    rw [hr, qmk_star, qmk_mul]
    congr 1 <;> first | ring1 | linear_combination hr3
  have e1 : star r * y = (3 : ℤ) • (star r * q + 1) := by
    have : y = (3 : ℤ) • q + r := by
      rw [hy', hq, hr, qmk_smul, qmk_add]
    rw [this, mul_add, mul_smul_comm, hrr, smul_add]
    congr 1
  refine ⟨star r * q + 1, ?_, step_of_mul a b hab v (star r) y _ 3 h3 e1 hy⟩
  have e2 := congrArg Quaternion.normSq e1
  rw [map_mul, Quaternion.normSq_smul] at e2
  have hnr : Quaternion.normSq (star r) = 3 := by
    rw [Quaternion.normSq_star, hr, normSq_qmk]; exact hr3
  rw [hnr, hN0] at e2
  linarith [e2]

/-- Pigeonhole: a nonzero quaternion with small coordinates in the kernel of `v`. -/
lemma exists_small (v : Fin 2 → ZMod p) :
    ∃ d : ℍ[ℤ], (phi a b hab d).mulVec v = 0 ∧ d ≠ 0 ∧
      Quaternion.normSq d ≤ 4 * ((Nat.sqrt p : ℕ) : ℤ) ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = Nat.sqrt p := ⟨_, rfl⟩
  rw [← hT]
  have hTp : p < (T + 1) * (T + 1) := by rw [hT]; exact Nat.lt_succ_sqrt p
  let D : Finset (ℕ × ℕ × ℕ × ℕ) :=
    range (T + 1) ×ˢ range (T + 1) ×ˢ range (T + 1) ×ˢ range (T + 1)
  let f : ℕ × ℕ × ℕ × ℕ → (Fin 2 → ZMod p) := fun t =>
    (phi a b hab (qmk t.1 t.2.1 t.2.2.1 t.2.2.2)).mulVec v
  have hcard : (Finset.univ : Finset (Fin 2 → ZMod p)).card < D.card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp only [D, card_product, card_range]
    nlinarith [hTp]
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [D, mem_product, mem_range] at ht₁ ht₂
  refine ⟨qmk t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2 - qmk t₂.1 t₂.2.1 t₂.2.2.1 t₂.2.2.2, ?_, ?_, ?_⟩
  · rw [map_sub, Matrix.sub_mulVec]
    have := hf
    simp only [f] at this
    rw [this, sub_self]
  · intro h0
    apply hne
    rw [qmk_sub] at h0
    obtain ⟨h1, h2, h3, h4⟩ := qmk_inj (h0.trans (by rfl : (0 : ℍ[ℤ]) = qmk 0 0 0 0))
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · rw [qmk_sub, normSq_qmk]
    obtain ⟨h1, h2, h3, h4⟩ := ht₁
    obtain ⟨h5, h6, h7, h8⟩ := ht₂
    have b1 : ((t₁.1 : ℤ) - t₂.1) ^ 2 ≤ (T : ℤ) ^ 2 := by
      nlinarith [(by omega : (-(T:ℤ)) ≤ (t₁.1 : ℤ) - t₂.1), (by omega : (t₁.1 : ℤ) - t₂.1 ≤ T)]
    have b2 : ((t₁.2.1 : ℤ) - t₂.2.1) ^ 2 ≤ (T : ℤ) ^ 2 := by
      nlinarith [(by omega : (-(T:ℤ)) ≤ (t₁.2.1 : ℤ) - t₂.2.1), (by omega : (t₁.2.1 : ℤ) - t₂.2.1 ≤ T)]
    have b3 : ((t₁.2.2.1 : ℤ) - t₂.2.2.1) ^ 2 ≤ (T : ℤ) ^ 2 := by
      nlinarith [(by omega : (-(T:ℤ)) ≤ (t₁.2.2.1 : ℤ) - t₂.2.2.1), (by omega : (t₁.2.2.1 : ℤ) - t₂.2.2.1 ≤ T)]
    have b4 : ((t₁.2.2.2 : ℤ) - t₂.2.2.2) ^ 2 ≤ (T : ℤ) ^ 2 := by
      nlinarith [(by omega : (-(T:ℤ)) ≤ (t₁.2.2.2 : ℤ) - t₂.2.2.2), (by omega : (t₁.2.2.2 : ℤ) - t₂.2.2.2 ≤ T)]
    linarith

/-- (E): a norm-`p` quaternion in the kernel of every line. -/
theorem exists_norm_p (hp2 : p ≠ 2) (o : Option (ZMod p)) :
    ∃ y : ℍ[ℤ], Quaternion.normSq y = p ∧ (phi a b hab y).mulVec (vec o) = 0 := by
  obtain ⟨d, hd, hd0, hdN⟩ := exists_small a b hab (vec o)
  have hdet := det_eq_zero_of_mulVec _ o hd
  rw [det_phi] at hdet
  have hdvd : (p : ℤ) ∣ Quaternion.normSq d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hdet
  obtain ⟨m, hm⟩ := hdvd
  have hNpos : 0 < Quaternion.normSq d :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hd0 (Quaternion.normSq_eq_zero.1 h.symm))
  have hT2 : ((Nat.sqrt p : ℕ) : ℤ) ^ 2 ≤ p := by
    have := Nat.sqrt_le' p
    exact_mod_cast this
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hm_pos : 0 < m := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hm_le : m ≤ 4 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hmcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hmcases with rfl | rfl | rfl | rfl
  · exact ⟨d, by rw [hm]; ring, hd⟩
  · obtain ⟨y', hy', hk⟩ := half_step a b hab hp2 (vec o) d hd (by rw [hm]; omega)
    exact ⟨y', by rw [hm] at hy'; linarith, hk⟩
  · by_cases hp3 : p = 3
    · exfalso
      subst hp3
      have : Nat.sqrt 3 = 1 := by norm_num [Nat.sqrt_eq']
      rw [this] at hdN
      rw [hm] at hdN
      norm_num at hdN
    · exact three_step a b hab hp3 (vec o) d hd (by rw [hm]; ring)
  · obtain ⟨y', hy', hk⟩ := half_step a b hab hp2 (vec o) d hd (by rw [hm]; omega)
    obtain ⟨y'', hy'', hk'⟩ := half_step a b hab hp2 (vec o) y' hk
      (by rw [hm] at hy'; omega)
    exact ⟨y'', by rw [hm] at hy'; linarith, hk'⟩

end Exist

end

end Goldbach.Parity

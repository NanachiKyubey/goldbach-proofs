import Goldbach.ParityAux

/-!
# Jacobi's four-square count, part 1: Lipschitz quaternions and the matrix model mod `p`

For an odd prime `p` and `a² + b² = -1` in `ZMod p`, the
algebra hom `phi : ℍ[ℤ] →ₐ[ℤ] M₂(ZMod p)` has `det (phi x) = N x`, `phi (star x) = adjugate (phi x)`,
and `phi x = 0 ↔ p ∣ x`.  A nonzero singular `2 × 2` matrix over a field kills exactly one of the `p + 1`
vectors `vec o`, `o : Option (ZMod p)`.
-/

open scoped Quaternion
open Finset

namespace Goldbach.Parity

noncomputable section

/-! ### Lipschitz quaternions of a given norm -/

/-- The quaternion `a + b i + c j + d k` (as an element of `ℍ[ℤ]`). -/
def qmk (a b c d : ℤ) : ℍ[ℤ] := QuaternionAlgebra.mk a b c d

@[simp] lemma qmk_re (a b c d : ℤ) : (qmk a b c d).re = a := rfl
@[simp] lemma qmk_imI (a b c d : ℤ) : (qmk a b c d).imI = b := rfl
@[simp] lemma qmk_imJ (a b c d : ℤ) : (qmk a b c d).imJ = c := rfl
@[simp] lemma qmk_imK (a b c d : ℤ) : (qmk a b c d).imK = d := rfl

lemma qmk_eta (x : ℍ[ℤ]) : qmk x.re x.imI x.imJ x.imK = x := rfl

lemma qmk_inj {a b c d a' b' c' d' : ℤ} (h : qmk a b c d = qmk a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := congrArg (fun x : ℍ[ℤ] => x.re) h
  have h2 := congrArg (fun x : ℍ[ℤ] => x.imI) h
  have h3 := congrArg (fun x : ℍ[ℤ] => x.imJ) h
  have h4 := congrArg (fun x : ℍ[ℤ] => x.imK) h
  exact ⟨h1, h2, h3, h4⟩

open scoped Classical in
/-- The Lipschitz quaternions of norm `m`. -/
def Sq (m : ℕ) : Finset ℍ[ℤ] :=
  (sq4 m).image (fun t => qmk t.1 t.2.1 t.2.2.1 t.2.2.2)

lemma normSq_qmk (a b c d : ℤ) :
    Quaternion.normSq (qmk a b c d) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Quaternion.normSq_def']; rfl

lemma mem_Sq {m : ℕ} {x : ℍ[ℤ]} : x ∈ Sq m ↔ Quaternion.normSq x = (m : ℤ) := by
  classical
  unfold Sq
  rw [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_sq4] at ht
    rw [normSq_qmk]; exact ht
  · intro h
    refine ⟨(x.re, x.imI, x.imJ, x.imK), ?_, rfl⟩
    rw [mem_sq4]; rw [Quaternion.normSq_def'] at h; exact h

lemma card_Sq (m : ℕ) : (Sq m).card = (sq4 m).card := by
  classical
  unfold Sq
  refine card_image_of_injective _ ?_
  intro s t h
  obtain ⟨h1, h2, h3, h4⟩ := qmk_inj h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-! ### The matrix model -/

section Phi

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p)

/-- The matrix of `i`. -/
def mI : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

/-- The matrix of `j`. -/
def mJ : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a, b; b, -a]

/-- A quaternion basis in `M₂(ZMod p)` when `a² + b² = -1`. -/
def qB (hab : a ^ 2 + b ^ 2 = -1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) (ZMod p)) (-1 : ℤ) 0 (-1) where
  i := mI
  j := mJ a b
  k := mI * mJ a b
  i_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mI, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mJ, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | ring1 | linear_combination hab
  i_mul_j := rfl
  j_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two]

variable (hab : a ^ 2 + b ^ 2 = -1)

/-- The ring hom `ℍ[ℤ] → M₂(ZMod p)`. -/
def phi : ℍ[ℤ] →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (qB a b hab).liftHom

lemma phi_eq_lift (x : ℍ[ℤ]) : phi a b hab x = (qB a b hab).lift x := rfl

lemma phi_apply (x : ℍ[ℤ]) :
    phi a b hab x = !![(x.re : ZMod p) + x.imJ * a - x.imK * b,
        -(x.imI : ZMod p) + x.imJ * b + x.imK * a;
      (x.imI : ZMod p) + x.imJ * b + x.imK * a, (x.re : ZMod p) - x.imJ * a + x.imK * b] := by
  rw [phi_eq_lift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.lift, qB, mI, mJ, Matrix.intCast_apply] <;> ring

lemma det_phi (x : ℍ[ℤ]) : (phi a b hab x).det = ((Quaternion.normSq x : ℤ) : ZMod p) := by
  rw [phi_apply, Matrix.det_fin_two_of, Quaternion.normSq_def']
  push_cast
  linear_combination (-((x.imJ : ZMod p) ^ 2 + (x.imK : ZMod p) ^ 2)) * hab

lemma phi_star (x : ℍ[ℤ]) : phi a b hab (star x) = (phi a b hab x).adjugate := by
  rw [phi_apply, phi_apply, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma phi_eq_zero_iff (hp2 : p ≠ 2) (x : ℍ[ℤ]) :
    phi a b hab x = 0 ↔ (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.imI ∧ (p : ℤ) ∣ x.imJ ∧ (p : ℤ) ∣ x.imK := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hp := (Fact.out : p.Prime)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    rw [phi_apply] at e00 e01 e10 e11
    simp at e00 e01 e10 e11
    have hre : (x.re : ZMod p) = 0 := by
      have : 2 * (x.re : ZMod p) = 0 := by linear_combination e00 + e11
      exact (mul_eq_zero.1 this).resolve_left h2
    have hI : (x.imI : ZMod p) = 0 := by
      have : 2 * (x.imI : ZMod p) = 0 := by linear_combination e10 - e01
      exact (mul_eq_zero.1 this).resolve_left h2
    have hJ : (x.imJ : ZMod p) = 0 := by
      have : (x.imJ : ZMod p) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination a * (e00 - hre) + b * (e01 + hI)
      rw [hab] at this
      simpa using this
    have hK : (x.imK : ZMod p) = 0 := by
      have : (x.imK : ZMod p) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination (-b) * (e00 - hre) + a * (e01 + hI)
      rw [hab] at this
      simpa using this
    exact ⟨hre, hI, hJ, hK⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [phi_apply, h1, h2, h3, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Phi

/-! ### Lines in `K²` and singular `2 × 2` matrices -/

section Lines

variable {K : Type*} [Field K]

/-- Representatives `(0, 1)` and `(1, t)` of the lines of `K²`. -/
def vec : Option K → (Fin 2 → K)
  | none => ![0, 1]
  | some t => ![1, t]

lemma mulVec_vec_none (M : Matrix (Fin 2) (Fin 2) K) : M.mulVec (vec none) = ![M 0 1, M 1 1] := by
  ext i; fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mulVec_vec_some (M : Matrix (Fin 2) (Fin 2) K) (t : K) :
    M.mulVec (vec (some t)) = ![M 0 0 + M 0 1 * t, M 1 0 + M 1 1 * t] := by
  ext i; fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma vec_ne_zero (o : Option K) : vec o ≠ 0 := by
  intro h
  cases o with
  | none => have := congrFun h 1; simp [vec] at this
  | some t => have := congrFun h 0; simp [vec] at this

lemma det_eq_zero_of_mulVec (M : Matrix (Fin 2) (Fin 2) K) (o : Option K)
    (h : M.mulVec (vec o) = 0) : M.det = 0 := by
  rw [Matrix.det_fin_two]
  cases o with
  | none =>
    rw [mulVec_vec_none] at h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rw [e0, e1]; ring
  | some t =>
    rw [mulVec_vec_some] at h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    linear_combination M 1 1 * e0 - M 0 1 * e1

lemma line_unique {M : Matrix (Fin 2) (Fin 2) K} (hM : M ≠ 0) {o₁ o₂ : Option K}
    (h₁ : M.mulVec (vec o₁) = 0) (h₂ : M.mulVec (vec o₂) = 0) : o₁ = o₂ := by
  have zero_of : M 0 0 = 0 → M 0 1 = 0 → M 1 0 = 0 → M 1 1 = 0 → False := by
    intro a b c d; apply hM; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some t =>
      rw [mulVec_vec_none] at h₁
      rw [mulVec_vec_some] at h₂
      have a0 := congrFun h₁ 0
      have a1 := congrFun h₁ 1
      have b0 := congrFun h₂ 0
      have b1 := congrFun h₂ 1
      simp at a0 a1 b0 b1
      exact (zero_of (by rw [a0] at b0; simpa using b0) a0 (by rw [a1] at b1; simpa using b1) a1).elim
  | some t =>
    cases o₂ with
    | none =>
      rw [mulVec_vec_some] at h₁
      rw [mulVec_vec_none] at h₂
      have a0 := congrFun h₂ 0
      have a1 := congrFun h₂ 1
      have b0 := congrFun h₁ 0
      have b1 := congrFun h₁ 1
      simp at a0 a1 b0 b1
      exact (zero_of (by rw [a0] at b0; simpa using b0) a0 (by rw [a1] at b1; simpa using b1) a1).elim
    | some t' =>
      rw [mulVec_vec_some] at h₁ h₂
      have a0 := congrFun h₁ 0
      have a1 := congrFun h₁ 1
      have b0 := congrFun h₂ 0
      have b1 := congrFun h₂ 1
      simp at a0 a1 b0 b1
      by_cases htt : t = t'
      · rw [htt]
      · exfalso
        have hsub : t - t' ≠ 0 := sub_ne_zero.2 htt
        have hB : M 0 1 = 0 := by
          have : M 0 1 * (t - t') = 0 := by linear_combination a0 - b0
          exact (mul_eq_zero.1 this).resolve_right hsub
        have hD : M 1 1 = 0 := by
          have : M 1 1 * (t - t') = 0 := by linear_combination a1 - b1
          exact (mul_eq_zero.1 this).resolve_right hsub
        exact zero_of (by rw [hB] at a0; simpa using a0) hB (by rw [hD] at a1; simpa using a1) hD

lemma line_exists {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det = 0) : ∃ o : Option K,
    M.mulVec (vec o) = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases hB : M 0 1 = 0 ∧ M 1 1 = 0
  · refine ⟨none, ?_⟩
    rw [mulVec_vec_none, hB.1, hB.2]
    ext i; fin_cases i <;> simp
  · by_cases hB0 : M 0 1 = 0
    · have hD : M 1 1 ≠ 0 := fun h => hB ⟨hB0, h⟩
      have hA : M 0 0 = 0 := by
        rw [hB0] at hdet
        have : M 0 0 * M 1 1 = 0 := by linear_combination hdet
        exact (mul_eq_zero.1 this).resolve_right hD
      refine ⟨some (-(M 1 0) / M 1 1), ?_⟩
      rw [mulVec_vec_some]
      ext i; fin_cases i
      · simp [hA, hB0]
      · simp; field_simp; ring
    · refine ⟨some (-(M 0 0) / M 0 1), ?_⟩
      rw [mulVec_vec_some]
      ext i; fin_cases i
      · simp; field_simp; ring
      · simp
        field_simp
        linear_combination (-1 : K) * hdet

lemma mul_adjugate_eq_zero (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) (o : Option K)
    (h₁ : M₁.mulVec (vec o) = 0) (h₂ : M₂.mulVec (vec o) = 0) : M₁ * M₂.adjugate = 0 := by
  rw [Matrix.adjugate_fin_two]
  cases o with
  | none =>
    rw [mulVec_vec_none] at h₁ h₂
    have a0 := congrFun h₁ 0
    have a1 := congrFun h₁ 1
    have b0 := congrFun h₂ 0
    have b1 := congrFun h₂ 1
    simp at a0 a1 b0 b1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a0, a1, b0, b1]
  | some t =>
    rw [mulVec_vec_some] at h₁ h₂
    have a0 := congrFun h₁ 0
    have a1 := congrFun h₁ 1
    have b0 := congrFun h₂ 0
    have b1 := congrFun h₂ 1
    simp at a0 a1 b0 b1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (M₂ 1 1) * a0 - (M₁ 0 1) * b1
    · linear_combination (-(M₂ 0 1)) * a0 + (M₁ 0 1) * b0
    · linear_combination (M₂ 1 1) * a1 - (M₁ 1 1) * b1
    · linear_combination (-(M₂ 0 1)) * a1 + (M₁ 1 1) * b0

end Lines

end

end Goldbach.Parity

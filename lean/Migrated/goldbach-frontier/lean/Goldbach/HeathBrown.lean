import Goldbach.HeathBrownAuxDivisors
import Goldbach.HeathBrownAuxTuples
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Heath–Brown's identity in the Dirichlet convolution ring and as a sum over tuples. -/

namespace Goldbach

open Finset
open scoped ArithmeticFunction

/-- The Möbius function with values set to zero at arguments greater than `z`. -/
noncomputable def muLe (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

@[simp]
theorem muLe_apply (z n : ℕ) :
    muLe z n = if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0 := rfl

/-- The arithmetic zeta function with real values. -/
noncomputable abbrev ζR : ArithmeticFunction ℝ := ArithmeticFunction.zeta

/-- The real logarithm on natural numbers, as an arithmetic function. -/
noncomputable abbrev logR : ArithmeticFunction ℝ := ArithmeticFunction.log

private theorem sub_muLe_mul_zeta_apply_eq_zero (z n : ℕ) (hn : n < z + 1) :
    (1 - muLe z * ζR) n = 0 := by
  change (1 : ArithmeticFunction ℝ) n - (muLe z * ζR) n = 0
  rw [sub_eq_zero]
  calc
    (1 : ArithmeticFunction ℝ) n =
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ζR) n := by
      rw [show (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ζR = 1 from
        ArithmeticFunction.coe_moebius_mul_coe_zeta]
    _ = (muLe z * ζR) n := by
      simp only [ζR, ArithmeticFunction.coe_mul_zeta_apply]
      apply sum_congr rfl
      intro d hd
      rw [muLe_apply, if_pos ((Nat.divisor_le hd).trans (Nat.lt_succ_iff.mp hn)),
        ArithmeticFunction.intCoe_apply]

private theorem convolution_apply_eq_zero_of_lt {f g : ArithmeticFunction ℝ} {A B n : ℕ}
    (hf : ∀ d < A, f d = 0) (hg : ∀ d < B, g d = 0) (hn : n < A * B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  by_cases ha : p.1 < A
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < B := by
      by_contra! hb
      exact (not_le_of_gt hn) ((Nat.mul_le_mul (not_lt.mp ha) hb).trans_eq
        (Nat.mem_divisorsAntidiagonal.mp hp).1)
    rw [hg _ hb, mul_zero]

private theorem convolution_pow_apply_eq_zero_of_lt (f : ArithmeticFunction ℝ) {A : ℕ}
    (hf : ∀ n < A, f n = 0) (k n : ℕ) (hn : n < A ^ k) : (f ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply_ne]
    simpa only [pow_zero] using hn.ne
  | succ k ih =>
    rw [pow_succ]
    exact convolution_apply_eq_zero_of_lt ih hf (by simpa only [pow_succ] using hn)

private theorem one_sub_one_sub_pow {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    1 - (1 - a) ^ k = ∑ j ∈ Icc 1 k, (-1 : R) ^ (j - 1) * (k.choose j : R) * a ^ j := by
  have hrange : range (k + 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [sub_eq_add_neg (1 : R) a, add_comm (1 : R) (-a), add_pow, hrange,
    sum_insert (by simp : 0 ∉ Icc 1 k)]
  simp only [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_add_cancel_left,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have hsign : (-1 : R) ^ j = -((-1 : R) ^ (j - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (mem_Icc.mp hj).1]
    rw [pow_succ, mul_neg_one]
  rw [neg_pow, hsign, neg_mul, neg_mul, neg_neg, mul_right_comm]

/-- Heath–Brown's identity for `m < (z + 1)^k`, with Dirichlet convolution powers. -/
theorem heathBrown_identity (k z m : ℕ) (_hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < (z + 1) ^ k) :
    ArithmeticFunction.vonMangoldt m =
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
        ((muLe z) ^ j * ζR ^ (j - 1) * logR) m := by
  let u : ArithmeticFunction ℝ := 1 - muLe z * ζR
  have hzero : (Λ * u ^ k) m = 0 := by
    rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro p hp
    have hpdiv := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).1
    have hlt := (Nat.le_of_dvd hm1 hpdiv).trans_lt hm
    rw [convolution_pow_apply_eq_zero_of_lt u (sub_muLe_mul_zeta_apply_eq_zero z) k _ hlt,
      mul_zero]
  have hexpand : Λ * (1 - u ^ k) =
      ∑ j ∈ Icc 1 k, ((-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ)) •
        (muLe z ^ j * ζR ^ (j - 1) * logR) := by
    change Λ * (1 - (1 - muLe z * ζR) ^ k) = _
    rw [one_sub_one_sub_pow, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hzeta : ζR ^ j = ζR ^ (j - 1) * ζR := by
      rw [← pow_succ, Nat.sub_add_cancel (mem_Icc.mp hj).1]
    have hterm : Λ * (muLe z * ζR) ^ j = muLe z ^ j * ζR ^ (j - 1) * logR := by
      calc
        _ = (muLe z ^ j * ζR ^ (j - 1)) * (Λ * ζR) := by
          rw [mul_pow, hzeta]
          ac_rfl
        _ = _ := by rw [show Λ * ζR = logR from ArithmeticFunction.vonMangoldt_mul_zeta]
    let c : ℤ := (-1) ^ (j - 1) * (k.choose j : ℤ)
    have hcR : (c : ℝ) = (-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ) := by
      simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have hcA : (c : ArithmeticFunction ℝ) =
        (-1 : ArithmeticFunction ℝ) ^ (j - 1) * (k.choose j : ArithmeticFunction ℝ) := by
      simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have hmul (f : ArithmeticFunction ℝ) : (c : ArithmeticFunction ℝ) * f = (c : ℝ) • f := by
      refine DFunLike.ext _ _ fun n => ?_
      let ev : ArithmeticFunction ℝ →+ ℝ :=
        { toFun := fun g => g n
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      calc
        ((c : ArithmeticFunction ℝ) * f) n = (c : ℝ) * f n := by
          change ev ((c : ArithmeticFunction ℝ) * f) = (c : ℝ) * ev f
          simpa only [zsmul_eq_mul] using (map_zsmul ev c f)
        _ = ((c : ℝ) • f) n := by
          simpa only [smul_eq_mul] using (ArithmeticFunction.smul_map (c : ℝ) f n).symm
    rw [← hcA, ← hcR]
    calc
      Λ * ((c : ArithmeticFunction ℝ) * (muLe z * ζR) ^ j) =
          (c : ArithmeticFunction ℝ) * (Λ * (muLe z * ζR) ^ j) := by ac_rfl
      _ = (c : ℝ) • (Λ * (muLe z * ζR) ^ j) := hmul _
      _ = (c : ℝ) • (muLe z ^ j * ζR ^ (j - 1) * logR) := by rw [hterm]
  let eval : ArithmeticFunction ℝ →+ ℝ :=
    { toFun := fun f ↦ f m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  calc
    Λ m = (Λ * (1 - u ^ k)) m := by
      rw [mul_sub, mul_one]
      change Λ m = Λ m - (Λ * u ^ k) m
      rw [hzero, sub_zero]
    _ = _ := by
      rw [hexpand]
      change eval (∑ j ∈ Icc 1 k, _) = _
      rw [map_sum]
      exact sum_congr rfl fun _ _ ↦ ArithmeticFunction.smul_map _ _ _

/-- The pairs `(d, e)` of ordered `j`-tuples of positive factors whose joint product is `m`, with
`d i ≤ z` for every `i`. The two `Fin j` index sets let each coordinate carry its own dyadic
range. When `j > 0`, `e 0` is the factor carrying the logarithm. -/
def heathBrownFactorizations (z j m : ℕ) : Finset ((Fin j → ℕ) × (Fin j → ℕ)) :=
  ((orderedFactorizations (j + j) m).filter fun t ↦ ∀ i : Fin j, t (Fin.castAdd j i) ≤ z).map
    (Fin.appendEquiv j j).symm.toEmbedding

theorem mem_heathBrownFactorizations {z j m : ℕ} {p : (Fin j → ℕ) × (Fin j → ℕ)} :
    p ∈ heathBrownFactorizations z j m ↔
      (∏ i, p.1 i) * (∏ i, p.2 i) = m ∧ m ≠ 0 ∧ ∀ i, p.1 i ≤ z := by
  simp only [heathBrownFactorizations, mem_map_equiv, Equiv.symm_symm, mem_filter,
    mem_orderedFactorizations, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, and_assoc]

private theorem heathBrown_summand (z j m : ℕ) :
    (muLe z ^ (j + 1) * ζR ^ j * logR) m =
      ∑ p ∈ heathBrownFactorizations z (j + 1) m,
        (∏ i, (ArithmeticFunction.moebius (p.1 i) : ℝ)) * Real.log (p.2 0) := by
  let f : Fin (j + 1) → ArithmeticFunction ℝ := fun _ ↦ muLe z
  let g : Fin (j + 1) → ArithmeticFunction ℝ := Fin.cons logR (fun _ : Fin j ↦ ζR)
  have hprod : (∏ i, Fin.append f g i) = muLe z ^ (j + 1) * ζR ^ j * logR := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.prod_univ_succ g]
    simp [f, g, mul_assoc, mul_comm logR]
  rw [← hprod, prod_arithmeticFunction_apply]
  simp only [heathBrownFactorizations, sum_map, Equiv.toEmbedding_apply,
    Fin.appendEquiv, Equiv.coe_fn_symm_mk, sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, f, g]
  by_cases hz : ∀ i : Fin (j + 1), t (Fin.castAdd (j + 1) i) ≤ z
  · rw [if_pos hz]
    congr 1
    · apply prod_congr rfl
      intro i _
      rw [muLe_apply, if_pos (hz i)]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, logR, ArithmeticFunction.log_apply]
      have hones : (∏ i : Fin j, ζR (t (Fin.natAdd (j + 1) i.succ))) = 1 := by
        apply prod_eq_one
        intro i _
        have hi := Nat.pos_of_mem_divisors (mem_divisors_of_mem_orderedFactorizations ht
          (Fin.natAdd (j + 1) i.succ))
        rw [ζR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hi.ne',
          Nat.cast_one]
      rw [hones, mul_one]
  · rw [if_neg hz]
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hi0 : muLe z (t (Fin.castAdd (j + 1) i)) = 0 := by rw [muLe_apply, if_neg hi]
    rw [prod_eq_zero (mem_univ i) hi0, zero_mul]

/-- The pointwise Heath–Brown identity over factor tuples. The outer index `i` corresponds to
`i + 1` factors in each tuple. -/
theorem heathBrown_identity_pointwise (k z m : ℕ) (hk : 1 ≤ k) (hm1 : 1 ≤ m)
    (hm : m < (z + 1) ^ k) :
    ArithmeticFunction.vonMangoldt m =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (Nat.choose k (i + 1) : ℝ) *
        (∑ p ∈ heathBrownFactorizations z (i + 1) m,
          (∏ a, (ArithmeticFunction.moebius (p.1 a) : ℝ)) * Real.log (p.2 0)) := by
  rw [heathBrown_identity k z m hk hm1 hm]
  refine sum_nbij' (fun j ↦ j - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    exact Nat.sub_add_cancel (mem_Icc.mp hj).1
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro j hj
    rw [← heathBrown_summand, Nat.sub_add_cancel (mem_Icc.mp hj).1]

end Goldbach

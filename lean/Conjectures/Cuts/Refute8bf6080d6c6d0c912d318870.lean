import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.Complex

-- All support results below belong to this file.
namespace WindowRefutation8bf6080d

namespace G2Research

open Finset

/-- Twisted sum over the even integers strictly above a and at most z. -/
noncomputable def evenTwist (ζ : ℂ) (f : ℕ → ℝ) (a z : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc a z with Even n, (f n : ℂ) * ζ^n

/-- Squared deviations on the even samples of the integer block of length b. -/
noncomputable def evenVariance (f : ℕ → ℝ) (a b : ℕ) (c : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc a (a+b) with Even n, (f n - c)^2

noncomputable def dyadicScale (Y : ℕ) : ℕ :=
  6 * ⌊(Y : ℝ) ^ (1/3 : ℝ) / 6⌋₊

theorem cubicUnit {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) : ‖ζ‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)

private theorem cubicGeometricSum {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) :
    1 + ζ + ζ ^ 2 = 0 := by
  have hfactor : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    calc
      _ = ζ ^ 3 - 1 := by ring
      _ = 0 := by rw [hz.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp hfactor).resolve_left
    (sub_ne_zero.mpr (hz.ne_one (by decide)))

private theorem evenPhaseSix {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (a : ℕ) :
    (∑ n ∈ Finset.Ioc a (a + 6), if Even n then ζ ^ n else 0) = 0 := by
  classical
  have h3 : ζ ^ 3 = 1 := hz.pow_eq_one
  have h4 : ζ ^ 4 = ζ := by
    calc
      _ = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [h3, one_mul]
  have h5 : ζ ^ 5 = ζ ^ 2 := by
    calc
      _ = ζ ^ 3 * ζ ^ 2 := by ring
      _ = ζ ^ 2 := by rw [h3, one_mul]
  have h6 : ζ ^ 6 = 1 := by
    calc
      _ = (ζ ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3, one_pow]
  have hset : Finset.Ioc a (a + 6) =
      {a + 1, a + 2, a + 3, a + 4, a + 5, a + 6} := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ = ζ ^ a * (1 + ζ + ζ ^ 2) := by
      rw [hset]
      by_cases ha : Even a <;>
        simp [Nat.even_add, ha,
          show Even (2 : ℕ) by decide,
          show ¬Even (3 : ℕ) by decide,
          show Even (4 : ℕ) by decide,
          show ¬Even (5 : ℕ) by decide,
          show Even (6 : ℕ) by decide,
          pow_add, h3, h4, h5, h6] <;> ring
    _ = 0 := by rw [cubicGeometricSum hz, mul_zero]

private theorem evenPhaseCompleteBlock {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    (a m : ℕ) :
    (∑ n ∈ Finset.Ioc a (a + 6 * m) with Even n, ζ ^ n) = 0 := by
  classical
  rw [Finset.sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : a + 6 * (m + 1) = (a + 6 * m) + 6 := by omega
      rw [hsplit]
      rw [← Finset.sum_Ioc_consecutive
        (fun n => if Even n then ζ ^ n else 0)
        (show a ≤ a + 6 * m by omega)
        (show a + 6 * m ≤ (a + 6 * m) + 6 by omega)]
      rw [ih, evenPhaseSix hz (a + 6 * m), zero_add]

theorem completeBlockSq (f : ℕ → ℝ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3)
    (a m : ℕ) (c : ℝ) :
    ‖evenTwist ζ f a (a + 6 * m)‖ ^ 2 ≤
      (6 * (m : ℝ)) * evenVariance f a (6 * m) c := by
  classical
  let S := (Finset.Ioc a (a + 6 * m)).filter Even
  have hcancel : (∑ n ∈ S, ζ ^ n) = 0 :=
    evenPhaseCompleteBlock hz a m
  have hcenter : evenTwist ζ f a (a + 6 * m) =
      ∑ n ∈ S, ((f n - c : ℝ) : ℂ) * ζ ^ n := by
    change (∑ n ∈ S, (f n : ℂ) * ζ ^ n) = _
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hcancel, mul_zero, sub_zero]
  have hnorm : ‖evenTwist ζ f a (a + 6 * m)‖ ≤
      ∑ n ∈ S, |f n - c| := by
    rw [hcenter]
    calc
      _ ≤ ∑ n ∈ S, ‖((f n - c : ℝ) : ℂ) * ζ ^ n‖ := norm_sum_le _ _
      _ = ∑ n ∈ S, |f n - c| := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [norm_mul, norm_pow, cubicUnit hz, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
  have hCS : (∑ n ∈ S, |f n - c|) ^ 2 ≤
      (S.card : ℝ) * ∑ n ∈ S, (f n - c) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs]
      using (Finset.sum_mul_sq_le_sq_mul_sq S
        (fun _ => (1 : ℝ)) (fun n => |f n - c|))
  have hcardNat : S.card ≤ 6 * m := by
    calc
      S.card ≤ (Finset.Ioc a (a + 6 * m)).card := Finset.card_filter_le _ _
      _ = 6 * m := by simp
  have hcard : (S.card : ℝ) ≤ 6 * (m : ℝ) := by
    calc
      _ ≤ ((6 * m : ℕ) : ℝ) := Nat.cast_le.mpr hcardNat
      _ = 6 * (m : ℝ) := by simp
  have hvariance : 0 ≤ ∑ n ∈ S, (f n - c) ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg (f n - c))
  calc
    ‖evenTwist ζ f a (a + 6 * m)‖ ^ 2 ≤ (∑ n ∈ S, |f n - c|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, (f n - c) ^ 2 := hCS
    _ ≤ (6 * (m : ℝ)) * ∑ n ∈ S, (f n - c) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard hvariance
    _ = (6 * (m : ℝ)) * evenVariance f a (6 * m) c := rfl

theorem tileIoc (g : ℕ → ℂ) (Y Z b : ℕ) (hb : 0 < b)
    (hYZ : Y ≤ Z) (hZY : Z ≤ 2 * Y) (M Q : ℝ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hfull : ∀ i : ℕ, Y + i * b + b ≤ Z →
      ‖∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n‖ ≤ (b : ℝ) * M)
    (hone : ∀ n ∈ Finset.Ioc Y Z, ‖g n‖ ≤ Q) :
    ‖∑ n ∈ Finset.Ioc Y Z, g n‖ ≤ (Y : ℝ) * M + (b : ℝ) * Q := by
  let q := (Z - Y) / b
  let r := (Z - Y) % b
  have hqr : q * b + r = Z - Y := by
    simpa only [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (Z - Y) b
  have hr : r < b := Nat.mod_lt (Z - Y) hb
  have hz : Y + q * b + r = Z := by
    rw [Nat.add_assoc, hqr, Nat.add_sub_of_le hYZ]
  have hcut : Y + q * b ≤ Z := by
    calc
      Y + q * b ≤ Y + q * b + r := Nat.le_add_right _ _
      _ = Z := hz
  have hqb : q * b ≤ Y := by omega
  have htiles (k : ℕ) :
      (∑ n ∈ Finset.Ioc Y (Y + k * b), g n) =
        ∑ i ∈ Finset.range k,
          ∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n := by
    induction k with
    | zero => simp
    | succ k hk =>
        rw [Finset.sum_range_succ, ← hk]
        simpa only [Nat.succ_mul, Nat.add_assoc] using
          (Finset.sum_Ioc_consecutive g
            (m := Y) (n := Y + k * b) (k := Y + k * b + b)
            (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
  have hsplit :
      (∑ n ∈ Finset.Ioc Y Z, g n) =
        (∑ i ∈ Finset.range q,
          ∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n) +
        ∑ n ∈ Finset.Ioc (Y + q * b) Z, g n := by
    rw [← htiles q]
    exact (Finset.sum_Ioc_consecutive g (Nat.le_add_right _ _) hcut).symm
  have hcard : (Finset.Ioc (Y + q * b) Z).card = r := by
    rw [Nat.card_Ioc, ← hz, Nat.add_sub_cancel_left]
  have hblock (i : ℕ) (hi : i ∈ Finset.range q) :
      ‖∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n‖ ≤ (b : ℝ) * M := by
    apply hfull i
    calc
      Y + i * b + b = Y + (i + 1) * b := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ Y + q * b :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_right b (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) Y
      _ ≤ Z := hcut
  have hblocks :
      ‖∑ i ∈ Finset.range q,
        ∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n‖ ≤
        ((q * b : ℕ) : ℝ) * M := by
    calc
      _ ≤ ∑ i ∈ Finset.range q,
          ‖∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range q, (b : ℝ) * M := Finset.sum_le_sum hblock
      _ = ((q * b : ℕ) : ℝ) * M := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hrest :
      ‖∑ n ∈ Finset.Ioc (Y + q * b) Z, g n‖ ≤ (r : ℝ) * Q := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc (Y + q * b) Z, ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc (Y + q * b) Z, Q := by
        apply Finset.sum_le_sum
        intro n hn
        apply hone n
        rcases Finset.mem_Ioc.mp hn with ⟨hleft, hright⟩
        exact Finset.mem_Ioc.mpr
          ⟨(Nat.le_add_right Y (q * b)).trans_lt hleft, hright⟩
      _ = (r : ℝ) * Q := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
  calc
    ‖∑ n ∈ Finset.Ioc Y Z, g n‖ =
        ‖(∑ i ∈ Finset.range q,
          ∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n) +
          ∑ n ∈ Finset.Ioc (Y + q * b) Z, g n‖ := by rw [hsplit]
    _ ≤ ‖∑ i ∈ Finset.range q,
          ∑ n ∈ Finset.Ioc (Y + i * b) (Y + i * b + b), g n‖ +
        ‖∑ n ∈ Finset.Ioc (Y + q * b) Z, g n‖ := norm_add_le _ _
    _ ≤ ((q * b : ℕ) : ℝ) * M + (r : ℝ) * Q := add_le_add hblocks hrest
    _ ≤ (Y : ℝ) * M + (b : ℝ) * Q := by
      have hfullMass : ((q*b : ℕ) : ℝ) * M ≤ (Y : ℝ) * M :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqb) hM
      have hrestMass : (r : ℝ) * Q ≤ (b : ℝ) * Q :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.le) hQ
      linarith only [hfullMass, hrestMass]

theorem dyadicScale_bounds (Y : ℕ) (hY : 2 ^ 21 ≤ Y) :
    (Y : ℝ) ^ (2 / 7 : ℝ) ≤ (dyadicScale Y : ℝ) ∧
      (dyadicScale Y : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
  have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hYreal : (2 : ℝ) ^ 21 ≤ (Y : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hY : ((2 ^ 21 : ℕ) : ℝ) ≤ (Y : ℝ))
  have hYpos : (0 : ℝ) < (Y : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 21) hYreal
  have hroot : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 21 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ 21) ^ (1 / 21 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 21
          (1 / 21 : ℝ)]
        norm_num
      _ ≤ (Y : ℝ) ^ (1 / 21 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hYreal (by norm_num)
  have hsmall : (6 : ℝ) ≤ (Y : ℝ) ^ (2 / 7 : ℝ) := by
    calc
      (6 : ℝ) ≤ ((2 : ℝ) ^ 21) ^ (2 / 7 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 21
          (2 / 7 : ℝ)]
        norm_num
      _ ≤ (Y : ℝ) ^ (2 / 7 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hYreal (by norm_num)
  have hfactor : (Y : ℝ) ^ (1 / 3 : ℝ) =
      (Y : ℝ) ^ (2 / 7 : ℝ) * (Y : ℝ) ^ (1 / 21 : ℝ) := by
    rw [show (1 / 3 : ℝ) = 2 / 7 + 1 / 21 by norm_num,
      Real.rpow_add hYpos]
  have htwice : 2 * (Y : ℝ) ^ (2 / 7 : ℝ) ≤
      (Y : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      2 * (Y : ℝ) ^ (2 / 7 : ℝ) = (Y : ℝ) ^ (2 / 7 : ℝ) * 2 :=
        mul_comm _ _
      _ ≤ (Y : ℝ) ^ (2 / 7 : ℝ) * (Y : ℝ) ^ (1 / 21 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hY0 _)
      _ = (Y : ℝ) ^ (1 / 3 : ℝ) := hfactor.symm
  have hfloorLower := Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ) / 6)
  have hfloorUpper : (⌊(Y : ℝ) ^ (1 / 3 : ℝ) / 6⌋₊ : ℝ) ≤
      (Y : ℝ) ^ (1 / 3 : ℝ) / 6 :=
    Nat.floor_le (div_nonneg (Real.rpow_nonneg hY0 _) (by norm_num))
  constructor <;> simp only [dyadicScale, Nat.cast_mul, Nat.cast_ofNat]
  · linarith only [hsmall, htwice, hfloorLower]
  · linarith only [hfloorUpper]

private theorem blockAmplitude (y b δ C s : ℝ) (hy : 0 < y) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : y ^ (2/7 : ℝ) ≤ b) (h : s^2 ≤ b * (C * b^(1-δ) * y^2)) :
    s ≤ b * (Real.sqrt C * y^(1-δ/7)) := by
  have hbpos := (Real.rpow_pos_of_pos hy (2/7 : ℝ)).trans_le hb
  have hneg : b^(-δ) ≤ y^((2/7 : ℝ)*(-δ)) := calc
    _ ≤ (y^(2/7 : ℝ))^(-δ) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy _) hb (neg_nonpos.mpr hδ.le)
    _ = _ := (Real.rpow_mul hy.le _ _).symm
  have hbpow : b^(1-δ) = b * b^(-δ) := by rw [sub_eq_add_neg, Real.rpow_add hbpos, Real.rpow_one]
  have hypow : y^((2/7 : ℝ)*(-δ)) * y^2 = (y^(1-δ/7))^2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy, ← Real.rpow_mul_natCast hy.le _ 2]
    congr 1
    ring
  apply le_of_sq_le_sq _ (mul_nonneg hbpos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hy.le _)))
  calc
    s^2 ≤ b * (C * b^(1-δ) * y^2) := h
    _ = ((C*b^2)*b^(-δ))*y^2 := by rw [hbpow]; ring
    _ ≤ ((C*b^2)*y^((2/7 : ℝ)*(-δ)))*y^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg (mul_nonneg hC (sq_nonneg b))) (sq_nonneg y)
    _ = (C*b^2)*(y^(1-δ/7))^2 := by rw [mul_assoc, hypow]
    _ = (b*(Real.sqrt C * y^(1-δ/7)))^2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring

private theorem tailBudget (y b δ C : ℝ) (hy : 1 ≤ y) (hδ : δ < 1)
    (hb : b ≤ y^(1/3 : ℝ)) :
    y*(Real.sqrt C * y^(1-δ/7)) + b*(2*y+1) ≤ (Real.sqrt C+3)*y^(2-δ/7) := by
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hmain : y*(Real.sqrt C * y^(1-δ/7)) = Real.sqrt C * y^(2-δ/7) := calc
    _ = Real.sqrt C * (y^(1:ℝ) * y^(1-δ/7)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hypos, show (1:ℝ) + (1-δ/7) = 2-δ/7 by ring]
  have htail : b*(2*y+1) ≤ 3*y^(2-δ/7) := calc
    _ ≤ y^(1/3:ℝ)*(3*y) := mul_le_mul hb (by linarith) (by linarith) (Real.rpow_nonneg hypos.le _)
    _ = 3*(y^(1/3:ℝ)*y^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ ≤ _ := by
      rw [← Real.rpow_add hypos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith only [hδ])) (by norm_num)
  calc
    _ ≤ Real.sqrt C * y^(2-δ/7) + 3*y^(2-δ/7) := add_le_add hmain.le htail
    _ = _ := by ring

/-- The sharp block constant is not needed: complete blocks and one short remainder suffice. -/
theorem blockPartialAt (f : ℕ → ℝ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ) + 1)
    (Y : ℕ) (hY : 2^21 ≤ Y)
    (hblocks : ∀ i : ℕ, Y + i*dyadicScale Y + dyadicScale Y ≤ 2*Y → ∃ c : ℝ,
      evenVariance f (Y+i*dyadicScale Y) (dyadicScale Y) c ≤ C * (dyadicScale Y : ℝ)^(1-δ) * (Y : ℝ)^2) :
    ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y → ‖evenTwist ζ f Y Z‖ ≤ (Real.sqrt C + 3) * (Y : ℝ)^(2-δ/7) := by
  intro Z hYZ hZY
  let m : ℕ := ⌊(Y : ℝ) ^ (1/3 : ℝ) / 6⌋₊
  let b := dyadicScale Y
  let M : ℝ := Real.sqrt C * (Y : ℝ)^(1-δ/7)
  let Q : ℝ := 2*(Y : ℝ) + 1
  let g (n : ℕ) : ℂ := if Even n then (f n : ℂ)*ζ^n else 0
  have sumG (a z : ℕ) : (∑ n ∈ Finset.Ioc a z, g n) = evenTwist ζ f a z := by
    simp only [evenTwist, g, Finset.sum_filter]
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hypos : (0 : ℝ) < Y := zero_lt_one.trans_le hy
  obtain ⟨hlo, hhi⟩ := dyadicScale_bounds Y hY
  have hb : 0 < b := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hypos _).trans_le hlo)
  have hone (n : ℕ) (hn : n ∈ Finset.Ioc Y Z) : ‖g n‖ ≤ Q := by
    by_cases h : Even n
    · have hn' : (n : ℝ) ≤ 2*(Y : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2.trans hZY
      calc
        ‖g n‖ = |f n| := by simp only [g, ite_eq_left h, norm_mul, norm_pow, cubicUnit hz, one_pow,
          mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Q := (hf n).trans (add_le_add hn' (le_refl (1 : ℝ)))
    · simp only [g, ite_eq_right h, norm_zero]
      dsimp [Q]; positivity
  have hfull (i : ℕ) (hs : Y+i*b+b ≤ Z) :
      ‖∑ n ∈ Finset.Ioc (Y+i*b) (Y+i*b+b), g n‖ ≤ (b : ℝ)*M := by
    let a := Y+i*b
    obtain ⟨c, hc⟩ := hblocks i (hs.trans hZY)
    change ‖∑ n ∈ Finset.Ioc a (a+b), g n‖ ≤ (b : ℝ)*M
    have hsq : ‖evenTwist ζ f a (a+b)‖^2 ≤ (b : ℝ) * evenVariance f a b c := by
      change ‖evenTwist ζ f a (a+6*m)‖^2 ≤ ((6*m : ℕ) : ℝ) * evenVariance f a (6*m) c
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using completeBlockSq f ζ hz a m c
    rw [sumG]
    exact blockAmplitude _ _ _ _ _ hypos hδ hC hlo
      (hsq.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)))
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hypos.le _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  calc
    ‖evenTwist ζ f Y Z‖ = ‖∑ n ∈ Finset.Ioc Y Z, g n‖ := congrArg _ (sumG Y Z).symm
    _ ≤ (Y : ℝ)*M + (b : ℝ)*Q := tileIoc g Y Z b hb hYZ hZY M Q hM hQ hfull hone
    _ ≤ _ := tailBudget (Y : ℝ) (b : ℝ) δ C hy hδ' hhi

/-- The same constant works for every endpoint Z and for all sufficiently large Y. -/
theorem eventuallyBlockPartials (f : ℕ → ℝ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ) + 1)
    (hblocks : ∀ᶠ Y : ℕ in Filter.atTop, ∀ i : ℕ, Y + i*dyadicScale Y + dyadicScale Y ≤ 2*Y → ∃ c : ℝ,
      evenVariance f (Y+i*dyadicScale Y) (dyadicScale Y) c ≤ C * (dyadicScale Y : ℝ)^(1-δ) * (Y : ℝ)^2) :
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
      ‖evenTwist ζ f Y Z‖ ≤ (Real.sqrt C + 3) * (Y : ℝ)^(2-δ/7) := by
  exact ((Filter.eventually_ge_atTop (2^21 : ℕ)).and hblocks).mono fun Y h =>
    blockPartialAt f ζ hz C δ hC hδ hδ' hf Y h.1 h.2

/-- In particular no root-of-unity assumption is needed for the standard cubic phase. -/
theorem standardCubicPartials (f : ℕ → ℝ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ) + 1)
    (hblocks : ∀ᶠ Y : ℕ in Filter.atTop, ∀ i : ℕ, Y + i*dyadicScale Y + dyadicScale Y ≤ 2*Y → ∃ c : ℝ,
      evenVariance f (Y+i*dyadicScale Y) (dyadicScale Y) c ≤ C * (dyadicScale Y : ℝ)^(1-δ) * (Y : ℝ)^2) :
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
      ‖evenTwist (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) f Y Z‖ ≤
        (Real.sqrt C + 3) * (Y : ℝ)^(2-δ/7) :=
  eventuallyBlockPartials f _ (Complex.isPrimitiveRoot_exp 3 (by decide)) C δ hC hδ hδ' hf hblocks

end G2Research

namespace G2Research

/-- Keep the entire initial segment, including the zero coefficient. -/
noncomputable def prefixAllowance (a : ℕ → ℂ) (Y₀ : ℕ) (K : ℝ) : ℝ :=
  1 + 3 * max K 0 + ∑ n ∈ Finset.range (2*Y₀+2), ‖a n‖

theorem prefixAllowance_pos (a : ℕ → ℂ) (Y₀ : ℕ) (K : ℝ) :
    0 < prefixAllowance a Y₀ K := by
  have hF : 0 ≤ ∑ n ∈ Finset.range (2*Y₀+2), ‖a n‖ :=
    Finset.sum_nonneg fun n _ => norm_nonneg _
  have hK : 0 ≤ max K 0 := le_max_right _ _
  unfold prefixAllowance
  linarith only [hF, hK]

/-- The inclusive initial sum contains the cut point; the appended interval does not. -/
theorem inclusivePrefixJoin (a : ℕ → ℂ) {y m : ℕ} (h : y ≤ m) :
    (∑ n ∈ Finset.range (m+1), a n) =
      (∑ n ∈ Finset.range (y+1), a n) + ∑ n ∈ Finset.Ioc y m, a n := by
  have hs : Finset.range (m+1) = Finset.range (y+1) ∪ Finset.Ioc y m := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.range (y+1)) (Finset.Ioc y m) := by
    apply Finset.disjoint_left.mpr
    intro n hn hi
    have h₁ := Finset.mem_range.mp hn
    have h₂ := (Finset.mem_Ioc.mp hi).1
    omega
  rw [hs, Finset.sum_union hd]

private theorem contractThreeQuarters {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ≤ (3/4 : ℝ)*v) (hp : 1 ≤ p) : u^p ≤ (3/4 : ℝ)*v^p := calc
  _ ≤ ((3/4 : ℝ)*v)^p := Real.rpow_le_rpow hu h (by linarith only [hp])
  _ = (3/4 : ℝ)^p * v^p := Real.mul_rpow (by norm_num) hv
  _ ≤ _ := mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hp) (Real.rpow_nonneg hv p)

/-- A bound on all dyadic subintervals above a threshold controls every inclusive initial sum. -/
theorem globalPrefixAt (a : ℕ → ℂ) (p K : ℝ) (hp : 1 ≤ p) (Y₀ : ℕ)
    (shell : ∀ Y : ℕ, Y₀ ≤ Y → ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
      ‖∑ n ∈ Finset.Ioc Y Z, a n‖ ≤ K*(Y : ℝ)^p) :
    ∀ m : ℕ, ‖∑ n ∈ Finset.range (m+1), a n‖ ≤ prefixAllowance a Y₀ K * ((m : ℝ)+1)^p := by
  let k := max K 0
  let F : ℝ := ∑ n ∈ Finset.range (2*Y₀+2), ‖a n‖
  let L := prefixAllowance a Y₀ K
  have hk : 0 ≤ k := le_max_right _ _
  have hKk : K ≤ k := le_max_left _ _
  have hF : 0 ≤ F := Finset.sum_nonneg fun n _ => norm_nonneg _
  have hFL : F ≤ L := by change F ≤ 1 + 3*k + F; linarith only [hk]
  have hL3 : 3*k ≤ L := by change 3*k ≤ 1 + 3*k + F; linarith only [hF]
  have hL := hF.trans hFL
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  change ∀ m : ℕ, ‖∑ n ∈ Finset.range (m+1), a n‖ ≤ L * ((m : ℝ)+1)^p
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 2*Y₀+1
    · have hsub : Finset.range (m+1) ⊆ Finset.range (2*Y₀+2) := by
        intro n hn
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega)
      have hge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
      calc
        _ ≤ ∑ n ∈ Finset.range (m+1), ‖a n‖ := norm_sum_le _ _
        _ ≤ F := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => norm_nonneg _)
        _ ≤ L := hFL
        _ ≤ _ := by simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left (Real.one_le_rpow hge hp₀) hL)
    · let Y := (m+1)/2
      have hYlt : Y < m := by dsimp only [Y]; omega
      have hY₀ : Y₀ ≤ Y := by dsimp only [Y]; omega
      have hle : m ≤ 2*Y := by dsimp only [Y]; omega
      have hh : 4*(Y+1) ≤ 3*(m+1) := by dsimp only [Y]; omega
      have hh' : 4*((Y : ℝ)+1) ≤ 3*((m : ℝ)+1) := by exact_mod_cast hh
      have hc : ((Y : ℝ)+1)^p ≤ (3/4 : ℝ) * ((m : ℝ)+1)^p :=
        contractThreeQuarters (by positivity) (by positivity) (by linarith only [hh']) hp
      have htail : ‖∑ n ∈ Finset.Ioc Y m, a n‖ ≤ k * ((Y : ℝ)+1)^p := calc
        _ ≤ K * (Y : ℝ)^p := shell Y hY₀ m hYlt.le hle
        _ ≤ k * (Y : ℝ)^p := mul_le_mul_of_nonneg_right hKk (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hp₀) hk
      calc
        _ = ‖(∑ n ∈ Finset.range (Y+1), a n) + ∑ n ∈ Finset.Ioc Y m, a n‖ :=
          congrArg _ (inclusivePrefixJoin a hYlt.le)
        _ ≤ ‖∑ n ∈ Finset.range (Y+1), a n‖ + ‖∑ n ∈ Finset.Ioc Y m, a n‖ := norm_add_le _ _
        _ ≤ L * ((Y : ℝ)+1)^p + k * ((Y : ℝ)+1)^p := add_le_add (ih Y hYlt) htail
        _ = (L+k) * ((Y : ℝ)+1)^p := (add_mul ..).symm
        _ ≤ (L+k) * ((3/4 : ℝ)*((m : ℝ)+1)^p) := mul_le_mul_of_nonneg_left hc (add_nonneg hL hk)
        _ = ((3/4 : ℝ)*(L+k))*((m : ℝ)+1)^p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL3]) (Real.rpow_nonneg (by positivity) p)

theorem globalPrefixOfEventually (a : ℕ → ℂ) (p K : ℝ) (hp : 1 ≤ p)
    (shell : ∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
      ‖∑ n ∈ Finset.Ioc Y Z, a n‖ ≤ K*(Y : ℝ)^p) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, ‖∑ n ∈ Finset.range (m+1), a n‖ ≤ L*((m : ℝ)+1)^p := by
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp shell
  exact ⟨prefixAllowance a Y₀ K, prefixAllowance_pos a Y₀ K, globalPrefixAt a p K hp Y₀ hY₀⟩

end G2Research

namespace ResearchAbel
noncomputable section

/-- The upper endpoint is inclusive and the sequence starts at zero. -/
def partialSum (a : ℕ → ℂ) (m : ℕ) : ℂ := ∑ n ∈ Finset.range (m + 1), a n

theorem partialSum_zero (a : ℕ → ℂ) : partialSum a 0 = a 0 := by simp [partialSum]

theorem partialSum_succ (a : ℕ → ℂ) (m : ℕ) : partialSum a (m + 1) = partialSum a m + a (m + 1) :=
  Finset.sum_range_succ a (m + 1)

private def delay (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => b n

/-- Absolute convergence for the weighted inclusive sums suffices for Abel's identity. -/
theorem abel_of_absolute (a : ℕ → ℂ) (z : ℂ)
    (hb : Summable (fun n : ℕ => ‖partialSum a n * z ^ n‖)) :
    Summable (fun n : ℕ => ‖a n * z ^ n‖) ∧
      (∑' n : ℕ, a n * z ^ n) = (1 - z) * ∑' n : ℕ, partialSum a n * z ^ n := by
  let b : ℕ → ℂ := fun n => partialSum a n * z ^ n
  let c : ℕ → ℂ := delay (fun n => b n * z)
  have hbN : Summable (fun n => ‖b n‖) := hb
  have hcN : Summable (fun n => ‖c n‖) := by
    apply (summable_nat_add_iff 1).mp
    change Summable (fun n : ℕ => ‖b n * z‖)
    simpa only [norm_mul] using hbN.mul_right ‖z‖
  have diff (n : ℕ) : a n * z ^ n = b n - c n := by
    cases n with
    | zero => simp [b, c, delay, partialSum_zero]
    | succ n =>
      change a (n + 1) * z ^ (n + 1) = partialSum a (n + 1) * z ^ (n + 1) - partialSum a n * z ^ n * z
      rw [partialSum_succ, pow_succ]
      ring
  have absA : Summable (fun n : ℕ => ‖a n * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by rw [diff n]; exact norm_sub_le _ _) (hbN.add hcN)
  have bs : Summable b := hbN.of_norm
  have cs : Summable c := hcN.of_norm
  have shiftSum : (∑' n, c n) = (∑' n, b n) * z := calc
    _ = c 0 + ∑' n : ℕ, c (n + 1) := cs.tsum_eq_zero_add
    _ = _ := by change 0 + (∑' n, b n * z) = _; rw [zero_add, tsum_mul_right]
  refine ⟨absA, ?_⟩
  calc
    (∑' n : ℕ, a n * z ^ n) = ∑' n, (b n - c n) := tsum_congr diff
    _ = (∑' n, b n) - ∑' n, c n := bs.tsum_sub cs
    _ = (1 - z) * ∑' n, b n := by rw [shiftSum]; ring

/-- The real exponential weight, embedded in the complex numbers in the series. -/
def weight (X : ℝ) : ℝ := Real.exp (-1 / X)

/-- Half of the exponential decay absorbs the polynomial after rescaling by X. -/
private theorem envelope (n : ℕ) {s X : ℝ} (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hX : 1 ≤ X) :
    ((n : ℝ) + 1) ^ s * (weight X) ^ n ≤ 16 * X ^ s * (Real.exp (-1 / (2 * X))) ^ n := by
  have hX₀ : 0 < X := by linarith only [hX]
  let y := (n : ℝ) / X
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg n) hX₀.le
  have hxy : X * y = (n : ℝ) := by dsimp [y]; field_simp
  have hnx : (n : ℝ) + 1 ≤ X * (1 + y) := by linarith only [hxy,hX]
  have hy₁ : 1 ≤ 1 + y := by linarith only [hy]
  have poly : ((n : ℝ) + 1) ^ s ≤ X ^ s * (1 + y) ^ (2 : ℕ) := calc
    _ ≤ (X * (1 + y)) ^ s := Real.rpow_le_rpow (by positivity) hnx hs
    _ = X ^ s * (1 + y) ^ s := Real.mul_rpow hX₀.le (by linarith only [hy])
    _ ≤ X ^ s * (1 + y) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy₁ hs₂) (Real.rpow_nonneg hX₀.le _)
    _ = _ := by rw [Real.rpow_two]
  have lin : 1 + y ≤ 4 * Real.exp (y / 4) := by linarith only [Real.add_one_le_exp (y / 4)]
  have square : (1 + y) ^ (2 : ℕ) ≤ 16 * Real.exp (y / 2) := calc
    _ ≤ (4 * Real.exp (y / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hy]) lin 2
    _ = _ := by rw [show y / 2 = y / 4 + y / 4 by ring, Real.exp_add]; ring
  have combine : Real.exp (y / 2) * (weight X) ^ n = (Real.exp (-1 / (2 * X))) ^ n := by
    simp only [weight, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp [y]
    field_simp; ring
  calc
    _ ≤ (X ^ s * (16 * Real.exp (y / 2))) * (weight X) ^ n := mul_le_mul_of_nonneg_right
      (poly.trans (mul_le_mul_of_nonneg_left square (Real.rpow_nonneg hX₀.le _))) (pow_nonneg (Real.exp_pos _).le n)
    _ = 16 * X ^ s * (Real.exp (y / 2) * (weight X) ^ n) := by ring
    _ = _ := by rw [combine]

/-- Both series converge absolutely; the constant is uniform even for real X at least one. -/
theorem abel_exponential (a : ℕ → ℂ) {C η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (growth : ∀ m : ℕ, ‖partialSum a m‖ ≤ C * ((m : ℝ) + 1) ^ (2 - η)) (X : ℝ) (hX : 1 ≤ X) :
    let t := weight X
    Summable (fun n : ℕ => ‖a n * (t : ℂ) ^ n‖) ∧
    Summable (fun n : ℕ => ‖partialSum a n * (t : ℂ) ^ n‖) ∧
    (∑' n : ℕ, a n * (t : ℂ) ^ n) = (1 - (t : ℂ)) * (∑' n : ℕ, partialSum a n * (t : ℂ) ^ n) ∧
    ‖∑' n : ℕ, a n * (t : ℂ) ^ n‖ ≤ (32 * C) * X ^ (2 - η) := by
  intro t
  let s : ℝ := 2 - η
  have hs : 0 ≤ s := by dsimp [s]; linarith only [hη₁]
  have hs₂ : s ≤ 2 := by dsimp [s]; linarith only [hη₀]
  have hC : 0 ≤ C := (norm_nonneg (partialSum a 0)).trans (by simpa using growth 0)
  have hX₀ : 0 < X := by linarith only [hX]
  have ht₀ : 0 < t := Real.exp_pos _
  have ht₁ : t < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hX₀)
  let q := Real.exp (-1 / (2 * X))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) hX₀))
  have htq : t = q * q := by
    change Real.exp (-1 / X) = _
    rw [show (-1 : ℝ) / X = -1 / (2 * X) + -1 / (2 * X) by field_simp; ring, Real.exp_add]
  let T : ℝ := 16 * C * X ^ s
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hX₀.le _)
  have maj (n : ℕ) : ‖partialSum a n * (t : ℂ) ^ n‖ ≤ T * q ^ n := calc
    _ = ‖partialSum a n‖ * t ^ n := by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
    _ ≤ (C * ((n : ℝ) + 1) ^ s) * t ^ n := mul_le_mul_of_nonneg_right (growth n) (pow_nonneg ht₀.le _)
    _ = C * (((n : ℝ) + 1) ^ s * t ^ n) := mul_assoc ..
    _ ≤ C * (16 * X ^ s * q ^ n) := mul_le_mul_of_nonneg_left (envelope n hs hs₂ hX) hC
    _ = _ := by dsimp only [T]; ring
  have geom : Summable (fun n : ℕ => T * q ^ n) := (summable_geometric_of_lt_one hq₀.le hq₁).mul_left T
  have bs : Summable (fun n : ℕ => ‖partialSum a n * (t : ℂ) ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) maj geom
  obtain ⟨absA, eq⟩ := abel_of_absolute a (t : ℂ) bs
  refine ⟨absA, bs, eq, ?_⟩
  have sm := bs.tsum_le_tsum maj geom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀.le hq₁] at sm
  have fac : ‖1 - (t : ℂ)‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁.le)]
  have cancel : (1 - t) * (T * (1 - q)⁻¹) = T * (1 + q) := by
    rw [htq]
    field_simp [sub_ne_zero.mpr hq₁.ne']; ring
  calc
    ‖∑' n : ℕ, a n * (t : ℂ) ^ n‖ = (1 - t) * ‖∑' n : ℕ, partialSum a n * (t : ℂ) ^ n‖ := by rw [eq, norm_mul, fac]
    _ ≤ (1 - t) * (T * (1 - q)⁻¹) := mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm bs).trans sm) (sub_nonneg.mpr ht₁.le)
    _ = T * (1 + q) := cancel
    _ ≤ T * 2 := mul_le_mul_of_nonneg_left (by linarith only [hq₁]) hT
    _ = (32 * C) * X ^ (2 - η) := by dsimp only [T,s]; ring

end
end ResearchAbel

namespace ResearchPrimeConvolution
noncomputable section

/-- Frozen convention: the summation index is the first prime, not an unordered pair. -/
def R (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (n - p).Prime).card

def oddTerm (z : ℂ) (n : ℕ) : ℂ := if n.Prime ∧ n ≠ 2 then z ^ n else 0
def oddSeries (z : ℂ) : ℂ := ∑' n : ℕ, oddTerm z n

def evenTerm (z : ℂ) (n : ℕ) : ℂ := if 4 ≤ n ∧ Even n then (R n : ℂ) * z ^ n else 0
def evenSeries (z : ℂ) : ℂ := ∑' n : ℕ, evenTerm z n

def massTerm (t : ℝ) (n : ℕ) : ℝ := if n.Prime ∧ n ≠ 2 then t ^ n else 0
def mass (t : ℝ) : ℝ := ∑' n : ℕ, massTerm t n

private theorem massTerm_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ massTerm t n := by
  unfold massTerm
  split <;> positivity

theorem massTerm_summable {t : ℝ} (ht : 0 < t) (h1 : t < 1) : Summable (massTerm t) := by
  apply Summable.of_nonneg_of_le (massTerm_nonneg ht.le) _ (summable_geometric_of_lt_one ht.le h1)
  intro n
  unfold massTerm
  split
  · exact le_rfl
  · exact pow_nonneg ht.le _

theorem oddTerm_abs {z : ℂ} (h : ‖z‖ < 1) : Summable (fun n => ‖oddTerm z n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg z) h)
  intro n
  unfold oddTerm
  split
  · exact (norm_pow z n).le
  · simpa only [norm_zero] using pow_nonneg (norm_nonneg z) n

private theorem norm_twist {t : ℝ} (ht : 0 ≤ t) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ‖(t : ℂ) * ζ‖ = t := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hζ.norm'_eq_one (by decide), mul_one]

/-- Lower bound from a one-variable prime count at an inclusive cutoff. -/
theorem mass_at_cutoff {t : ℝ} (ht : 0 < t) (h1 : t < 1) (y : ℕ) (hy : 2 ≤ y) :
    t ^ y * ((y.primeCounting : ℝ) - 1) ≤ mass t := by
  let F := y.primesLE.erase 2
  have htwo : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
  have hc : F.card + 1 = y.primeCounting := (Finset.card_erase_add_one htwo).trans (Nat.primesLE_card_eq_primeCounting y)
  have hr : (F.card : ℝ) + 1 = (y.primeCounting : ℝ) := by exact_mod_cast hc
  calc
    _ = ∑ _p ∈ F, t ^ y := by rw [Finset.sum_const, nsmul_eq_mul, ← hr]; ring
    _ ≤ ∑ p ∈ F, massTerm t p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp'
      rw [massTerm, ite_eq_left ⟨hprime,hne⟩]
      exact pow_le_pow_of_le_one ht.le h1.le hle
    _ ≤ _ := (massTerm_summable ht h1).sum_le_tsum F (fun p _ => massTerm_nonneg ht.le p)

theorem R_four : R 4 = 1 := by
  decide

theorem odd_prime_pair_constraints {n p : ℕ} (hp : p ≤ n)
    (hpp : p.Prime ∧ p ≠ 2) (hpq : (n - p).Prime ∧ n - p ≠ 2) :
    6 ≤ n ∧ Even n := by
  constructor
  · have hp_min := hpp.1.two_le
    have hq_min := hpq.1.two_le
    have hp_ne := hpp.2
    have hq_ne := hpq.2
    omega
  · have he := (hpp.1.odd_of_ne_two hpp.2).add_odd
      (hpq.1.odd_of_ne_two hpq.2)
    simpa only [Nat.add_sub_of_le hp] using he

theorem prime_pair_ne_two_of_even_ne_four {n p : ℕ} (hn : Even n)
    (hfour : n ≠ 4) (hp : p ≤ n) (hpp : p.Prime) (hpq : (n - p).Prime) :
    p ≠ 2 ∧ n - p ≠ 2 := by
  have hmod := Nat.even_iff.mp hn
  constructor
  · intro hp_two
    rcases hpq.eq_two_or_odd with hq_two | hq_odd
    · exact hfour (by omega)
    · omega
  · intro hq_two
    rcases hpp.eq_two_or_odd with hp_two | hp_odd
    · exact hfour (by omega)
    · omega

theorem odd_convolution_zero (z : ℂ) (n : ℕ)
    (hn : ¬ (6 ≤ n ∧ Even n)) :
    (∑ p ∈ Finset.range (n + 1), oddTerm z p * oddTerm z (n - p)) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hp_le : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  by_cases hpp : p.Prime ∧ p ≠ 2
  · by_cases hpq : (n - p).Prime ∧ n - p ≠ 2
    · exact (hn (odd_prime_pair_constraints hp_le hpp hpq)).elim
    · simp [oddTerm, hpq]
  · simp [oddTerm, hpp]

-- The range is the closed natural interval 0,...,n. Each first coordinate p
-- represents the ordered pair (p,n-p); the two orientations are not identified.
theorem odd_convolution_coefficient (z : ℂ) {n : ℕ} (hn : Even n)
    (hfour : n ≠ 4) :
    (∑ p ∈ Finset.range (n + 1), oddTerm z p * oddTerm z (n - p)) =
      (R n : ℂ) * z ^ n := by
  classical
  calc
    (∑ p ∈ Finset.range (n + 1), oddTerm z p * oddTerm z (n - p)) =
        ∑ p ∈ Finset.range (n + 1),
          if p.Prime ∧ (n - p).Prime then z ^ n else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp_le : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
      by_cases hpair : p.Prime ∧ (n - p).Prime
      · obtain ⟨hp_two, hq_two⟩ :=
          prime_pair_ne_two_of_even_ne_four hn hfour hp_le hpair.1 hpair.2
        have hpp : p.Prime ∧ p ≠ 2 := ⟨hpair.1, hp_two⟩
        have hpq : (n - p).Prime ∧ n - p ≠ 2 := ⟨hpair.2, hq_two⟩
        simp only [oddTerm, ite_eq_left hpp, ite_eq_left hpq, ite_eq_left hpair]
        rw [← pow_add, Nat.add_sub_of_le hp_le]
      · by_cases hpp : p.Prime
        · have hpq : ¬ (n - p).Prime := fun hq => hpair ⟨hpp, hq⟩
          simp [oddTerm, hpq]
        · simp [oddTerm, hpp]
    _ = ∑ p ∈ ((Finset.range (n + 1)).filter
          fun p => p.Prime ∧ (n - p).Prime), z ^ n := by
      rw [Finset.sum_filter]
    _ = (R n : ℂ) * z ^ n := by
      simp only [Finset.sum_const, nsmul_eq_mul, R]

theorem evenTerm_eq_odd_convolution_add_four (z : ℂ) (n : ℕ) :
    evenTerm z n =
      (∑ p ∈ Finset.range (n + 1), oddTerm z p * oddTerm z (n - p)) +
        (if n = 4 then z ^ 4 else 0) := by
  by_cases hfour : n = 4
  · subst n
    have hzero := odd_convolution_zero z 4 (by omega)
    have he : 4 ≤ (4 : ℕ) ∧ Even (4 : ℕ) := ⟨le_rfl, ⟨2, rfl⟩⟩
    simp [evenTerm, he, R_four, hzero]
  · by_cases hn : 4 ≤ n ∧ Even n
    · simpa only [evenTerm, ite_eq_left hn, ite_eq_right hfour, add_zero] using
        (odd_convolution_coefficient z hn.2 hfour).symm
    · have hno : ¬ (6 ≤ n ∧ Even n) := by
        rintro ⟨hge, he⟩
        exact hn ⟨by omega, he⟩
      have hzero := odd_convolution_zero z n hno
      simp only [evenTerm, ite_eq_right hn, hzero, ite_eq_right hfour, add_zero]

theorem even_convolution {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖evenTerm z n‖) ∧
      evenSeries z = (oddSeries z) ^ 2 + z ^ 4 := by
  classical
  let c : ℕ → ℂ := fun n =>
    ∑ p ∈ Finset.range (n + 1), oddTerm z p * oddTerm z (n - p)
  let d : ℕ → ℂ := fun n => if n = 4 then z ^ 4 else 0
  have hpoint (n : ℕ) : evenTerm z n = c n + d n :=
    evenTerm_eq_odd_convolution_add_four z n
  have ha : Summable (fun n : ℕ => ‖oddTerm z n‖) := oddTerm_abs hz
  have hc : Summable (fun n : ℕ => ‖c n‖) :=
    summable_norm_sum_mul_range_of_summable_norm ha ha
  have hd : HasSum d (z ^ 4) := hasSum_ite_eq (4 : ℕ) (z ^ 4)
  have hd_norm : Summable (fun n : ℕ => ‖d n‖) := by
    apply (hasSum_ite_eq (4 : ℕ) ‖z ^ 4‖).summable.congr
    intro n
    by_cases hn : n = 4 <;> simp [d, hn]
  have he_norm : Summable (fun n : ℕ => ‖evenTerm z n‖) :=
    (hc.add hd_norm).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [hpoint n]
      exact norm_add_le (c n) (d n))
  refine ⟨he_norm, ?_⟩
  have hproduct : (oddSeries z) ^ 2 = ∑' n : ℕ, c n := by
    simpa only [oddSeries, pow_two, c] using
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha ha
  change (∑' n : ℕ, evenTerm z n) = (oddSeries z) ^ 2 + z ^ 4
  calc
    (∑' n : ℕ, evenTerm z n) = ∑' n : ℕ, (c n + d n) :=
      tsum_congr hpoint
    _ = (∑' n : ℕ, c n) + ∑' n : ℕ, d n :=
      hc.of_norm.tsum_add hd.summable
    _ = (oddSeries z) ^ 2 + z ^ 4 := by
      rw [← hproduct, hd.tsum_eq]

theorem cubic_root_real_part {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ζ.re = -(1 : ℝ) / 2 := by
  have hnorm : ‖ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide)
  have hne : ζ ≠ 0 := by
    intro hz
    simpa [hz] using hζ.pow_eq_one
  have hconj : starRingEnd ℂ ζ = ζ ^ 2 := by
    apply mul_left_cancel₀ hne
    calc
      ζ * starRingEnd ℂ ζ = 1 := by
        simpa only [hnorm, one_pow, Complex.ofReal_one] using Complex.mul_conj' ζ
      _ = ζ * ζ ^ 2 := by
        rw [← pow_succ', hζ.pow_eq_one]
  have hsum : (1 : ℂ) + ζ + ζ ^ 2 = 0 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      pow_one, zero_add] using hζ.geom_sum_eq_zero (by decide : 1 < 3)
  have hsq_re : (ζ ^ 2).re = ζ.re := by
    simpa only [Complex.conj_re] using (congrArg Complex.re hconj).symm
  have hsum_re : 1 + ζ.re + ζ.re = 0 := by
    simpa only [Complex.add_re, Complex.one_re, Complex.zero_re, hsq_re]
      using congrArg Complex.re hsum
  linarith

theorem cubic_prime_pow_real_part {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (ζ ^ p).re = -(1 : ℝ) / 2 := by
  have hnotdvd : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  exact cubic_root_real_part (hζ.pow_of_prime hp hnotdvd)

theorem oddTerm_cubic_real_part {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (t : ℝ) (n : ℕ) :
    (oddTerm ((t : ℂ) * ζ) n).re =
      (-1 / 2 : ℝ) * massTerm t n +
        (if n = 3 then 3 * t ^ 3 / 2 else 0) := by
  by_cases hn3 : n = 3
  · subst n
    have hthree : Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 := ⟨Nat.prime_three, by decide⟩
    simp only [oddTerm, massTerm, ite_eq_left hthree, eq_self, ite_true,
      mul_pow, hζ.pow_eq_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  · by_cases hn : n.Prime ∧ n ≠ 2
    · have hreal := cubic_prime_pow_real_part hζ hn.1 hn3
      simp only [oddTerm, massTerm, ite_eq_left hn, ite_eq_right hn3, mul_pow,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hreal, add_zero]
      ring
    · simp only [oddTerm, massTerm, ite_eq_right hn, ite_eq_right hn3, Complex.zero_re,
        mul_zero, add_zero]

theorem cubic_real_part {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (oddSeries ((t : ℂ) * ζ)).re = -(mass t) / 2 + 3 * t ^ 3 / 2 := by
  have hz : ‖(t : ℂ) * ζ‖ < 1 := (norm_twist h0.le hζ).trans_lt h1
  have hodd : Summable (oddTerm ((t : ℂ) * ζ)) := (oddTerm_abs hz).of_norm
  have hm : Summable (massTerm t) := massTerm_summable h0 h1
  have hbase : HasSum (fun n : ℕ => (-1 / 2 : ℝ) * massTerm t n)
      ((-1 / 2 : ℝ) * mass t) := by
    simpa only [mass] using hm.hasSum.mul_left (-1 / 2 : ℝ)
  have hcorrection : HasSum (fun n : ℕ => if n = 3 then 3 * t ^ 3 / 2 else 0)
      (3 * t ^ 3 / 2) :=
    hasSum_ite_eq (3 : ℕ) (3 * t ^ 3 / 2)
  calc
    (oddSeries ((t : ℂ) * ζ)).re =
        ∑' n : ℕ, (oddTerm ((t : ℂ) * ζ) n).re := by
      simpa only [oddSeries] using Complex.re_tsum hodd
    _ = ∑' n : ℕ, ((-1 / 2 : ℝ) * massTerm t n +
        (if n = 3 then 3 * t ^ 3 / 2 else 0)) :=
      tsum_congr fun n => oddTerm_cubic_real_part hζ t n
    _ = (-1 / 2 : ℝ) * mass t + 3 * t ^ 3 / 2 :=
      (hbase.add hcorrection).tsum_eq
    _ = -(mass t) / 2 + 3 * t ^ 3 / 2 := by ring

theorem odd_norm_lower {t : ℝ} (ht : 0 < t) (h1 : t < 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (y : ℕ) (hy : 2 ≤ y) :
    (t ^ y * ((y.primeCounting : ℝ) - 1) - 3 * t ^ 3) / 2 ≤ ‖oddSeries ((t : ℂ) * ζ)‖ := by
  have re := cubic_real_part hζ ht h1
  have hmass := mass_at_cutoff ht h1 y hy
  have rn := (neg_le_abs (oddSeries ((t : ℂ) * ζ)).re).trans (Complex.abs_re_le_norm _)
  linarith only [re, hmass, rn]

theorem even_norm_comparison {t : ℝ} (ht : 0 < t) (h1 : t < 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ‖oddSeries ((t : ℂ) * ζ)‖ ^ 2 - t ^ 4 ≤ ‖evenSeries ((t : ℂ) * ζ)‖ := by
  let z := (t : ℂ) * ζ
  have hn : ‖z‖ = t := norm_twist ht.le hζ
  have he := (even_convolution (z := z) (hn.trans_lt h1)).2
  have eq : evenSeries z - z ^ 4 = (oddSeries z) ^ 2 := by rw [he, add_sub_cancel_right]
  have htri := norm_sub_le (evenSeries z) (z ^ 4)
  rw [eq, norm_pow, norm_pow, hn] at htri
  change ‖oddSeries z‖ ^ 2 - t ^ 4 ≤ ‖evenSeries z‖
  linarith only [htri]

/-- No prime count modulo three: an ordinary Chebyshev lower bound suffices. -/
theorem exponential_lower (X : ℕ) (hX : 256 ≤ X) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / 1152 ≤
      ‖evenSeries (((Real.exp (-1 / (X : ℝ)) : ℝ) : ℂ) * ζ)‖ := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let t := Real.exp (-1 / (X : ℝ))
  have ht : 0 < t := Real.exp_pos _
  have h1 : t < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  let z := (t : ℂ) * ζ
  let H := (X : ℝ) / Real.log (X : ℝ)
  have hH : 0 ≤ H := div_nonneg hx.le (Real.log_pos hx1).le
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have l256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  have h32 : (32 : ℝ) ≤ ((256 : ℕ).primeCounting : ℝ) := calc
    (32 : ℝ) = (256 : ℝ) * Real.log 2 / Real.log 256 := by rw [l256]; field_simp; ring
    _ ≤ _ := Chebyshev.pi_ge_of_four_le (n := 256) (by decide)
  have pi32 : (32 : ℝ) ≤ (X.primeCounting : ℝ) := h32.trans (by exact_mod_cast Nat.monotone_primeCounting hX)
  have compare : H / 2 ≤ (X.primeCounting : ℝ) := calc
    H / 2 = (X : ℝ) * (1 / 2) / Real.log (X : ℝ) := by dsimp [H]; ring
    _ ≤ (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) hx.le) (Real.log_pos hx1).le
    _ ≤ _ := Chebyshev.pi_ge_of_four_le (n := X) (by omega)
  have powX : t ^ X = Real.exp (-1) := by
    change Real.exp (-1 / (X : ℝ)) ^ X = _
    rw [← Real.exp_nat_mul]
    congr 1; field_simp
  have weightL : (1 / 3 : ℝ) ≤ t ^ X := by rw [powX]; linarith only [Real.exp_neg_one_gt_d9]
  have w := mul_le_mul_of_nonneg_right weightL (show 0 ≤ (X.primeCounting : ℝ) - 1 by linarith only [pi32])
  have s3 : t ^ (3 : ℕ) ≤ 1 := pow_le_one₀ ht.le h1.le
  have s4 : t ^ (4 : ℕ) ≤ 1 := pow_le_one₀ ht.le h1.le
  have point : (t ^ X * ((X.primeCounting : ℝ) - 1) - 3 * t ^ 3) / 2 ≤ ‖oddSeries z‖ :=
    odd_norm_lower ht h1 hζ X (by omega)
  have sL : (X.primeCounting : ℝ) / 12 ≤ ‖oddSeries z‖ := by linarith only [point,w,s3,pi32]
  have ss := pow_le_pow_left₀ (show (0 : ℝ) ≤ (X.primeCounting : ℝ) / 12 by positivity) sL 2
  have large := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) pi32 2
  have gc : ‖oddSeries z‖ ^ 2 - t ^ 4 ≤ ‖evenSeries z‖ := even_norm_comparison ht h1 hζ
  have gL : (X.primeCounting : ℝ) ^ 2 / 288 ≤ ‖evenSeries z‖ := by linarith only [ss,large,gc,s4]
  have hh := pow_le_pow_left₀ (show 0 ≤ H / 2 by linarith only [hH]) compare 2
  change H ^ 2 / 1152 ≤ ‖evenSeries z‖
  linarith only [hh,gL]

end
end ResearchPrimeConvolution

namespace G2Research

/-- The low coefficients are unconstrained. The cubic phase occurs in a, not in the Abel weight. -/
theorem cubicBlockPrefixAbel (f : ℕ → ℝ) (a : ℕ → ℂ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ)+1)
    (ha : ∀ n : ℕ, 4 ≤ n → a n = if Even n then
      (f n : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) ^ n else 0)
    (hblocks : ∀ᶠ Y : ℕ in Filter.atTop, ∀ i : ℕ, Y+i*dyadicScale Y+dyadicScale Y ≤ 2*Y →
      ∃ c : ℝ, evenVariance f (Y+i*dyadicScale Y) (dyadicScale Y) c ≤
        C*(dyadicScale Y : ℝ)^(1-δ)*(Y : ℝ)^2) :
    ∃ L : ℝ, 0 < L ∧
      (∀ m : ℕ, ‖ResearchAbel.partialSum a m‖ ≤ L*((m : ℝ)+1)^(2-δ/7)) ∧
      ∀ X : ℝ, 1 ≤ X →
        let t := ResearchAbel.weight X
        Summable (fun n : ℕ => ‖a n * (t : ℂ)^n‖) ∧
        Summable (fun n : ℕ => ‖ResearchAbel.partialSum a n * (t : ℂ)^n‖) ∧
        (∑' n : ℕ, a n * (t : ℂ)^n) =
          (1-(t : ℂ)) * (∑' n : ℕ, ResearchAbel.partialSum a n * (t : ℂ)^n) ∧
        ‖∑' n : ℕ, a n * (t : ℂ)^n‖ ≤ (32*L)*X^(2-δ/7) := by
  have hb := standardCubicPartials f C δ hC hδ hδ' hf hblocks
  have hs : ∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
      ‖∑ n ∈ Finset.Ioc Y Z, a n‖ ≤ (Real.sqrt C+3)*(Y : ℝ)^(2-δ/7) := by
    refine (hb.and (Filter.eventually_ge_atTop (3 : ℕ))).mono ?_
    intro Y h Z hYZ hZY
    have heq : (∑ n ∈ Finset.Ioc Y Z, a n) =
        evenTwist (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) f Y Z := by
      unfold evenTwist
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun n hn => ha n (h.2.trans_lt (Finset.mem_Ioc.mp hn).1))
    rw [heq]
    exact h.1 Z hYZ hZY
  obtain ⟨L, hL, hg⟩ := globalPrefixOfEventually a (2-δ/7) (Real.sqrt C + 3)
    (by linarith only [hδ']) hs
  have growth : ∀ m : ℕ, ‖ResearchAbel.partialSum a m‖ ≤ L*((m : ℝ)+1)^(2-δ/7) := hg
  refine ⟨L, hL, growth, ?_⟩
  intro X hX
  exact ResearchAbel.abel_exponential a (C := L) (η := δ/7) (by linarith only [hδ])
    (by linarith only [hδ']) growth X hX

end G2Research

namespace G2Research

open Finset

def closedSamples (X H : ℕ) : Finset ℕ :=
  (Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n)

noncomputable def closedMean (f : ℕ → ℝ) (X H : ℕ) : ℝ :=
  (∑ n ∈ closedSamples X H, f n) / ((closedSamples X H).card : ℝ)

noncomputable def closedVariance (f : ℕ → ℝ) (X H : ℕ) : ℝ :=
  ∑ n ∈ closedSamples X H, (f n - closedMean f X H)^2

/-- Both the exponent cutoffs and the logarithmic normalization are inputs, not conclusions. -/
def WindowLawAt (f : ℕ → ℝ) (γ δ : ℝ) (T : ℕ) : Prop :=
  ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ)^γ < (H : ℝ) → (H : ℝ) < (X : ℝ)^(1/2 : ℝ) →
    closedVariance f X H ≤ ((closedSamples X H).card : ℝ) *
      ((X : ℝ) / (Real.log (X : ℝ))^2)^2 * (H : ℝ)^(-δ)

def CommonWindowLaw (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, WindowLawAt f (7/120 + ε) δ T

theorem windowPowers (Y u : ℕ) (hY : 2 ^ 21 ≤ Y) (hu : Y ≤ u)
    (hx : u + dyadicScale Y ≤ 2 * Y) :
    let b := dyadicScale Y
    let X := u + b
    let H := b - 1
    0 < H ∧ H ≤ X ∧
      (X : ℝ) ^ (19 / 120 : ℝ) < (H : ℝ) ∧
      (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := by
  let b := dyadicScale Y
  let X := u + b
  let H := b - 1
  change 0 < H ∧ H ≤ X ∧
    (X : ℝ) ^ (19 / 120 : ℝ) < (H : ℝ) ∧
    (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ)
  have hbBounds :
      (Y : ℝ) ^ (2 / 7 : ℝ) ≤ (b : ℝ) ∧
        (b : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) :=
    dyadicScale_bounds Y hY
  have hYOneNat : 1 ≤ Y := le_trans (by norm_num) hY
  have hYOne : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast hYOneNat
  have hYPos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le zero_lt_one hYOne
  have hYXNat : Y ≤ X := by
    dsimp only [X]
    omega
  have hYX : (Y : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hYXNat
  have hXOne : (1 : ℝ) ≤ (X : ℝ) := hYOne.trans hYX
  have hXTwoYNat : X ≤ 2 * Y := hx
  have hXTwoY : (X : ℝ) ≤ 2 * (Y : ℝ) := by
    exact_mod_cast hXTwoYNat
  have hYReal : (2 : ℝ) ^ (21 : ℕ) ≤ (Y : ℝ) := by
    exact_mod_cast hY
  have hFour : (4 : ℝ) ≤ (Y : ℝ) ^ (2 / 21 : ℝ) := by
    calc
      (4 : ℝ) = ((2 : ℝ) ^ (21 : ℕ)) ^ (2 / 21 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)
          21 (2 / 21 : ℝ)]
        norm_num [Real.rpow_two]
      _ ≤ (Y : ℝ) ^ (2 / 21 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hYReal (by norm_num)
  have hAOne : (1 : ℝ) ≤ (Y : ℝ) ^ (4 / 21 : ℝ) :=
    Real.one_le_rpow hYOne (by norm_num)
  have hSplit :
      (Y : ℝ) ^ (2 / 7 : ℝ) =
        (Y : ℝ) ^ (2 / 21 : ℝ) * (Y : ℝ) ^ (4 / 21 : ℝ) := by
    rw [← Real.rpow_add hYPos]
    norm_num
  have hFourTimes :
      4 * (Y : ℝ) ^ (4 / 21 : ℝ) ≤ (Y : ℝ) ^ (2 / 7 : ℝ) := by
    rw [hSplit]
    exact mul_le_mul_of_nonneg_right hFour
      (Real.rpow_nonneg (Nat.cast_nonneg Y) _)
  have hXPower :
      (X : ℝ) ^ (19 / 120 : ℝ) ≤ 2 * (Y : ℝ) ^ (4 / 21 : ℝ) := by
    calc
      (X : ℝ) ^ (19 / 120 : ℝ) ≤ (X : ℝ) ^ (4 / 21 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXOne (by norm_num)
      _ ≤ (2 * (Y : ℝ)) ^ (4 / 21 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg X) hXTwoY (by norm_num)
      _ = (2 : ℝ) ^ (4 / 21 : ℝ) * (Y : ℝ) ^ (4 / 21 : ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg Y)
      _ ≤ 2 * (Y : ℝ) ^ (4 / 21 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le
            (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (4 / 21 : ℝ) ≤ 1))
          (Real.rpow_nonneg (Nat.cast_nonneg Y) _)
  have hGap : (X : ℝ) ^ (19 / 120 : ℝ) + 1 < (b : ℝ) := by
    calc
      (X : ℝ) ^ (19 / 120 : ℝ) + 1 ≤
          2 * (Y : ℝ) ^ (4 / 21 : ℝ) + 1 := add_le_add hXPower (le_refl (1 : ℝ))
      _ < 4 * (Y : ℝ) ^ (4 / 21 : ℝ) := by
        linarith only [hAOne]
      _ ≤ (Y : ℝ) ^ (2 / 7 : ℝ) := hFourTimes
      _ ≤ (b : ℝ) := hbBounds.1
  have hbGtOne : 1 < b := by
    have h : (1 : ℝ) < (b : ℝ) := by
      linarith only [hAOne, hFourTimes, hbBounds.1]
    exact_mod_cast h
  have hHCast : (H : ℝ) = (b : ℝ) - 1 := by
    dsimp only [H]
    rw [Nat.cast_sub hbGtOne.le, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [H]
    omega
  · dsimp only [H, X]
    omega
  · rw [hHCast]
    linarith only [hGap]
  · calc
      (H : ℝ) < (b : ℝ) := by linarith only [hHCast]
      _ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := hbBounds.2
      _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hYOne (by norm_num)
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Y) hYX (by norm_num)

theorem windowSamplesBlock (u m : ℕ) (hm : 0 < m) (hu : 4 ≤ u) :
    let b := 6 * m
    let X := u + b
    let H := b - 1
    H + 1 = b ∧ X - H = u + 1 ∧
      closedSamples X H = (Finset.Ioc u (u + b)).filter Even ∧
      (closedSamples X H).card = 3 * m := by
  classical
  have hH : 6 * m - 1 + 1 = 6 * m := by omega
  have hXH : u + 6 * m - (6 * m - 1) = u + 1 := by omega
  have hSamples :
      closedSamples (u + 6 * m) (6 * m - 1) =
        (Finset.Ioc u (u + 6 * m)).filter Even := by
    ext n
    simp only [closedSamples, hXH, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, _, he⟩
      exact ⟨⟨by omega, hhi⟩, he⟩
    · rintro ⟨⟨hlo, hhi⟩, he⟩
      exact ⟨⟨by omega, hhi⟩, by omega, he⟩
  have hcard :
      (Finset.Ioc (u / 2) ((u + 6 * m) / 2)).card =
        ((Finset.Ioc u (u + 6 * m)).filter Even).card := by
    refine Finset.card_bij (fun t _ => 2 * t) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_Ioc.mp ht with ⟨hlo, hhi⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, even_two_mul t⟩ <;> omega
    · intro a ha b hb hab
      omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, he⟩
      rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
      rcases he with ⟨t, ht⟩
      refine ⟨n / 2, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  refine ⟨hH, hXH, hSamples, ?_⟩
  rw [hSamples, ← hcard, Nat.card_Ioc]
  omega

/-- The multiplicity is the number of even samples, not the length of the closed window. -/
private theorem normalizeWindowBudget (j x h b y δ : ℝ) (hj : j ≤ h) (hh : 0 < h)
    (hhb : h ≤ b) (hx : 3 ≤ x) (hxy : x ≤ 2*y) (hδ : δ < 1) :
    j * (x / (Real.log x)^2)^2 * h^(-δ) ≤ 4 * b^(1-δ) * y^2 := by
  have hxpos : 0 < x := by linarith only [hx]
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_three.le.trans hx)
  have hden : 1 ≤ (Real.log x)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hlog 2
  have hquot : x / (Real.log x)^2 ≤ x :=
    (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hxpos.le)
  have hq : (x / (Real.log x)^2)^2 ≤ (2*y)^2 :=
    pow_le_pow_left₀ (div_nonneg hxpos.le (sq_nonneg _)) (hquot.trans hxy) 2
  have hp : h * h^(-δ) = h^(1-δ) := by rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
  calc
    _ ≤ (h*(2*y)^2)*h^(-δ) := mul_le_mul_of_nonneg_right
      (mul_le_mul hj hq (sq_nonneg _) hh.le) (Real.rpow_nonneg hh.le _)
    _ = (h*h^(-δ))*(2*y)^2 := by ring
    _ = h^(1-δ)*(2*y)^2 := by rw [hp]
    _ ≤ b^(1-δ)*(2*y)^2 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hh.le hhb (sub_nonneg.mpr hδ.le)) (sq_nonneg _)
    _ = _ := by ring

/-- This form records the actual mean used, not just an existentially chosen center. -/
def MeanBlockBudget (f : ℕ → ℝ) (δ : ℝ) (Y : ℕ) : Prop :=
  ∀ i : ℕ, Y+i*dyadicScale Y+dyadicScale Y ≤ 2*Y →
    let b := dyadicScale Y
    let u := Y+i*b
    evenVariance f u b (closedMean f (u+b) (b-1)) ≤ 4*(b : ℝ)^(1-δ)*(Y : ℝ)^2

theorem fixedWindowToBudget (f : ℕ → ℝ) (δ : ℝ) (T : ℕ) (hδ : δ < 1)
    (hw : WindowLawAt f (19/120 : ℝ) δ T) (Y : ℕ) (hY : max T (2^21) ≤ Y) :
    MeanBlockBudget f δ Y := by
  intro i hend
  let m := ⌊(Y : ℝ)^(1/3 : ℝ) / 6⌋₊
  let b := dyadicScale Y
  let u := Y+i*b
  let X := u+b
  let H := b-1
  have hy : 2^21 ≤ Y := (le_max_right T _).trans hY
  have hyu : Y ≤ u := Nat.le_add_right _ _
  have hyx : Y ≤ X := hyu.trans (Nat.le_add_right u b)
  have hT : T ≤ X := ((le_max_left T _).trans hY).trans hyx
  have ⟨hH, hHX, hlo, hhi⟩ := windowPowers Y u hy hyu hend
  have hm : 0 < m := by
    have h : 0 < 6*m - 1 := hH
    omega
  have hu : 4 ≤ u := by omega
  obtain ⟨_, _, hs, hc⟩ := windowSamplesBlock u m hm hu
  have hs' : closedSamples X H = (Finset.Ioc u (u+b)).filter Even := hs
  have hcard : (closedSamples X H).card ≤ H := calc
    _ = 3*m := hc
    _ ≤ 6*m - 1 := by omega
  have hcenter : evenVariance f u b (closedMean f X H) = closedVariance f X H :=
    congrArg (fun s : Finset ℕ => ∑ n ∈ s, (f n - closedMean f X H)^2) hs'.symm
  have hx3 : (3 : ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
  have hx2 : (X : ℝ) ≤ 2*(Y : ℝ) := by exact_mod_cast hend
  change evenVariance f u b (closedMean f X H) ≤ 4*(b : ℝ)^(1-δ)*(Y : ℝ)^2
  calc
    _ = closedVariance f X H := hcenter
    _ ≤ _ := hw X H hT hHX hlo hhi
    _ ≤ _ := normalizeWindowBudget _ _ _ _ _ _ (Nat.cast_le.mpr hcard) (Nat.cast_pos.mpr hH)
      (Nat.cast_le.mpr (Nat.sub_le b 1)) hx3 hx2 hδ

/-- Epsilon is instantiated before Y or the block index is introduced. -/
theorem chooseWindowBudget (f : ℕ → ℝ) (hw : CommonWindowLaw f) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ Y : ℕ, max T (2^21) ≤ Y → MeanBlockBudget f δ Y := by
  obtain ⟨δ, hδ, hδ', T, hwT⟩ := hw (1/10) (by norm_num)
  rw [show (7/120 : ℝ)+1/10 = 19/120 by norm_num] at hwT
  exact ⟨δ, hδ, hδ', T, fixedWindowToBudget f δ T hδ' hwT⟩

theorem commonWindowToStandardCubic (f : ℕ → ℝ) (hw : CommonWindowLaw f)
    (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ)+1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ,
      (∀ Y : ℕ, max T (2^21) ≤ Y → MeanBlockBudget f δ Y) ∧
      (∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
        ‖evenTwist (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) f Y Z‖ ≤
          5*(Y : ℝ)^(2-δ/7)) := by
  obtain ⟨δ, hδ, hδ', T, hB⟩ := chooseWindowBudget f hw
  refine ⟨δ, hδ, hδ', T, hB, ?_⟩
  have feed : ∀ᶠ Y : ℕ in Filter.atTop, ∀ i : ℕ, Y+i*dyadicScale Y+dyadicScale Y ≤ 2*Y →
      ∃ c : ℝ, evenVariance f (Y+i*dyadicScale Y) (dyadicScale Y) c ≤
        (4 : ℝ) * (dyadicScale Y : ℝ)^(1-δ) * (Y : ℝ)^2 := by
    refine (Filter.eventually_ge_atTop (max T (2^21 : ℕ))).mono ?_
    intro Y hy i hi
    exact ⟨closedMean f (Y+i*dyadicScale Y+dyadicScale Y) (dyadicScale Y-1), hB Y hy i hi⟩
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [hsqrt, show (2 : ℝ)+3 = 5 by norm_num] using
    standardCubicPartials f 4 δ (by norm_num) hδ hδ' hf feed

/-- Real value of the ordered count: choose p; the other summand is determined by n-p. -/
noncomputable def orderedPairValue (n : ℕ) : ℝ :=
  ↑(((Finset.range (n+1)).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)).card)

theorem orderedPairValue_bound (n : ℕ) : |orderedPairValue n| ≤ (n : ℝ)+1 := by
  let A := (Finset.range (n+1)).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)
  have hc : A.card ≤ n+1 := calc
    _ ≤ (Finset.range (n+1)).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_range _
  change |(A.card : ℝ)| ≤ (n : ℝ)+1
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hc

/-- The public reference text is a hypothesis, not a registered submission or a verdict. -/
theorem referenceWindowToCubic
    (h : ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → (↑x10 : ℝ) < (↑x9 : ℝ) ^ (1 / 2 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ,
      (∀ Y : ℕ, max T (2^21) ≤ Y → MeanBlockBudget orderedPairValue δ Y) ∧
      (∀ᶠ Y : ℕ in Filter.atTop, ∀ Z : ℕ, Y ≤ Z → Z ≤ 2*Y →
        ‖evenTwist (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) orderedPairValue Y Z‖ ≤
          5*(Y : ℝ)^(2-δ/7)) :=
  commonWindowToStandardCubic orderedPairValue h orderedPairValue_bound

end G2Research

namespace ResearchSeriesComparison
noncomputable section
open Filter

/-- The orientation used by G2, not its complex conjugate. -/
def phase : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem phase_primitive : IsPrimitiveRoot phase 3 := by
  simpa [phase] using Complex.isPrimitiveRoot_exp 3 (by decide)

def realCount (n : ℕ) : ℝ := (ResearchPrimeConvolution.R n : ℝ)

/-- The coefficient already contains the cubic phase; its Abel weight is real. -/
def coeff (n : ℕ) : ℂ := ResearchPrimeConvolution.evenTerm phase n

theorem count_le_succ (n : ℕ) : ResearchPrimeConvolution.R n ≤ n + 1 :=
  (Finset.card_filter_le (Finset.range (n + 1)) _).trans_eq (Finset.card_range (n + 1))

theorem realCount_abs_le (n : ℕ) : |realCount n| ≤ (n : ℝ) + 1 := by
  rw [realCount, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast count_le_succ n

theorem coeff_from_four {n : ℕ} (hn : 4 ≤ n) :
    coeff n = if Even n then (realCount n : ℂ) * phase ^ n else 0 := by
  simp [coeff, realCount, ResearchPrimeConvolution.evenTerm, hn]

theorem weighted_term (t : ℝ) (n : ℕ) : coeff n * (t : ℂ) ^ n =
    ResearchPrimeConvolution.evenTerm ((t : ℂ) * phase) n := by
  by_cases h : 4 ≤ n ∧ Even n
  · simp only [coeff, ResearchPrimeConvolution.evenTerm, ite_eq_left h, mul_pow]
    ring
  · simp only [coeff, ResearchPrimeConvolution.evenTerm, ite_eq_right h, zero_mul]

theorem same_series (t : ℝ) : (∑' n : ℕ, coeff n * (t : ℂ) ^ n) =
    ResearchPrimeConvolution.evenSeries ((t : ℂ) * phase) := tsum_congr (weighted_term t)

theorem same_norm (t : ℝ) : ‖∑' n : ℕ, coeff n * (t : ℂ) ^ n‖ =
    ‖ResearchPrimeConvolution.evenSeries ((t : ℂ) * phase)‖ := congrArg (fun z : ℂ => ‖z‖) (same_series t)

def dampedSum (X : ℝ) : ℂ := ∑' n : ℕ, coeff n * ((ResearchAbel.weight X : ℝ) : ℂ) ^ n

theorem same_series_lower (X : ℕ) (hX : 256 ≤ X) :
    ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / 1152 ≤ ‖dampedSum (X : ℝ)‖ := by
  unfold dampedSum
  rw [same_norm]
  exact ResearchPrimeConvolution.exponential_lower X hX phase_primitive

/-- Only complete blocks; the real center may depend on the block. -/
def blockBudget (C δ : ℝ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∀ i : ℕ,
    Y + i * G2Research.dyadicScale Y + G2Research.dyadicScale Y ≤ 2 * Y →
    ∃ c : ℝ, G2Research.evenVariance realCount (Y + i * G2Research.dyadicScale Y)
      (G2Research.dyadicScale Y) c ≤ C * (G2Research.dyadicScale Y : ℝ) ^ (1 - δ) * (Y : ℝ) ^ 2

/-- L precedes both universal quantifiers. -/
theorem uniform_upper_of_budget {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1)
    (budget : blockBudget C δ) : ∃ L : ℝ, 0 < L ∧
      (∀ m : ℕ, ‖ResearchAbel.partialSum coeff m‖ ≤ L * ((m : ℝ) + 1) ^ (2 - δ / 7)) ∧
      ∀ X : ℕ, 1 ≤ X → ‖dampedSum (X : ℝ)‖ ≤ (32 * L) * (X : ℝ) ^ (2 - δ / 7) := by
  obtain ⟨L,hL,hprefix,hall⟩ := G2Research.cubicBlockPrefixAbel realCount coeff C δ hC hδ hδ'
    realCount_abs_le (fun _ hn => coeff_from_four hn) budget
  refine ⟨L,hL,hprefix,?_⟩
  intro X hX
  exact (hall (X : ℝ) (by exact_mod_cast hX)).2.2.2

private theorem isolate_power {x η L : ℝ} (hx : 1 < x)
    (ineq : (x / Real.log x) ^ 2 / 1152 ≤ (32 * L) * x ^ (2 - η)) :
    x ^ η ≤ 36864 * L * (Real.log x) ^ 2 := by
  have hx₀ : 0 < x := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  have hp := Real.rpow_pos_of_pos hx₀ η
  have frac : x ^ 2 / ((Real.log x) ^ 2 * 1152) ≤ (32 * L * x ^ 2) / x ^ η := calc
    _ = (x / Real.log x) ^ 2 / 1152 := by rw [div_pow, div_div]
    _ ≤ _ := ineq
    _ = _ := by rw [Real.rpow_sub hx₀, Real.rpow_two]; ring
  have cleared := (div_le_div_iff₀ (mul_pos (pow_pos hl 2) (by norm_num : (0 : ℝ) < 1152)) hp).mp frac
  by_contra! bad
  have impossible := mul_lt_mul_of_pos_left bad (pow_pos hx₀ 2)
  linarith only [cleared,impossible]

/-- Necessary all-integer power bound, with the very same uniform L as in the initial sum estimate. -/
theorem power_comparison_of_budget {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1)
    (budget : blockBudget C δ) : ∃ L : ℝ, 0 < L ∧
      (∀ m : ℕ, ‖ResearchAbel.partialSum coeff m‖ ≤ L * ((m : ℝ) + 1) ^ (2 - δ / 7)) ∧
      ∀ X : ℕ, 256 ≤ X → (X : ℝ) ^ (δ / 7) ≤ 36864 * L * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨L,hL,hprefix,upper⟩ := uniform_upper_of_budget hC hδ hδ' budget
  refine ⟨L,hL,hprefix,?_⟩
  intro X hX
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  exact isolate_power hx ((same_series_lower X hX).trans (upper X (by omega)))

open Asymptotics in
theorem log_sq_littleO_nat {η : ℝ} (hη : 0 < η) :
    (fun X : ℕ => (Real.log (X : ℝ)) ^ (2 : ℕ)) =o[atTop] (fun X : ℕ => (X : ℝ) ^ η) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_two] using h

theorem eventually_log_sq_lt {η K : ℝ} (hη : 0 < η) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, K * (Real.log (X : ℝ)) ^ 2 < (X : ℝ) ^ η := by
  have hsmall := (log_sq_littleO_nat hη).bound (show 0 < 1 / (2 * K) by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with X h hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp := Real.rpow_pos_of_pos hx η
  have hh : (Real.log (X : ℝ)) ^ 2 ≤ 1 / (2 * K) * (X : ℝ) ^ η := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (X : ℝ))), abs_of_nonneg hp.le] using h
  calc
    _ ≤ K * (1 / (2 * K) * (X : ℝ) ^ η) := mul_le_mul_of_nonneg_left hh hK.le
    _ = (X : ℝ) ^ η / 2 := by field_simp
    _ < _ := by linarith only [hp]

/-- The block budget before it is specialized to the short-window variance law. -/
theorem no_block_budget {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) : ¬ blockBudget C δ := by
  intro budget
  obtain ⟨L,hL,_,bound⟩ := power_comparison_of_budget hC hδ hδ' budget
  have ev := eventually_log_sq_lt (η := δ / 7) (K := 36864 * L) (by linarith only [hδ]) (by positivity)
  obtain ⟨X,hX,strict⟩ := ((eventually_ge_atTop (256 : ℕ)).and ev).exists
  exact (bound X hX).not_gt strict

end
end ResearchSeriesComparison

end WindowRefutation8bf6080d

open WindowRefutation8bf6080d WindowRefutation8bf6080d.G2Research in
theorem Conjectures.Cuts.Refute8bf6080d6c6d0c912d318870 : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → (↑x10 : ℝ) < (↑x9 : ℝ) ^ (1 / 2 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  intro h
  obtain ⟨δ, hδ, hδ', T, hblocks, _⟩ := referenceWindowToCubic h
  refine ResearchSeriesComparison.no_block_budget (C := 4) (by norm_num) hδ hδ' ?_
  unfold ResearchSeriesComparison.blockBudget
  refine (Filter.eventually_ge_atTop (max T (2^21 : ℕ))).mono ?_
  intro Y hY i hfit
  let b := dyadicScale Y
  let u := Y + i*b
  refine ⟨closedMean orderedPairValue (u+b) (b-1), ?_⟩
  have hR : ResearchSeriesComparison.realCount = orderedPairValue := rfl
  rw [hR]
  exact hblocks Y hY i hfit

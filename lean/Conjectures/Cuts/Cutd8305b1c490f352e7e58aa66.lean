import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- child 1 zh: 在截断素数区间上，给出低、高指数带离散傅里叶交叉项的主弧下界。
-- child 1 en: Lower-bound the major-arc part of the mixed low and high dyadic spectrum for primes in the truncated interval.
-- child 2 zh: 在次弧中，控制二幂指数和乘积未过大区域的有符号损失。
-- child 2 en: Bound the signed loss on minor frequencies where the product of lacunary sums is at most half its trivial bound.
-- child 3 zh: 在次弧中，控制二幂指数和乘积过大区域的有符号损失。
-- child 3 en: Bound the signed loss on the complementary large-value part of the minor frequencies.

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cutd8305b1c490f352e7e58aa66
    (hMajor : ∃ T : ℕ, ∀ X ≥ T,
      let M := 4 * (X + 1);
      let lo := Finset.Icc 1 (Nat.log 2 X / 2 / 2);
      let hi := Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2);
      let primes := (Finset.Ico X (X + X / 2)).filter Nat.Prime;
      let phase := fun (k : ZMod M) (n : ℕ) => ZMod.stdAddChar ((n : ZMod M) * k);
      let w := fun (k : ZMod M) =>
        ((∑ e ∈ lo, ∑ p ∈ primes, phase k (p + 2 ^ e)) *
          (∑ f ∈ hi, ∑ q ∈ primes, phase (-k) (q + 2 ^ f))).re;
      let Q := Nat.log 2 X ^ 2;
      let major := (Finset.univ : Finset (ZMod M)).filter fun k =>
        ∃ q : Fin (Q + 1), ∃ a : Fin (Q + 1),
          0 < q.val ∧ a.val ≤ q.val ∧ a.val.Coprime q.val ∧
          X * (q.val * k.val - a.val * M) ≤ Q * M ∧
          X * (a.val * M - q.val * k.val) ≤ Q * M;
      (M : ℝ) * X / 20 ≤ ∑ k ∈ major, w k)
    (hRegular : ∃ T : ℕ, ∀ X ≥ T,
      let M := 4 * (X + 1);
      let lo := Finset.Icc 1 (Nat.log 2 X / 2 / 2);
      let hi := Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2);
      let primes := (Finset.Ico X (X + X / 2)).filter Nat.Prime;
      let phase := fun (k : ZMod M) (n : ℕ) => ZMod.stdAddChar ((n : ZMod M) * k);
      let w := fun (k : ZMod M) =>
        ((∑ e ∈ lo, ∑ p ∈ primes, phase k (p + 2 ^ e)) *
          (∑ f ∈ hi, ∑ q ∈ primes, phase (-k) (q + 2 ^ f))).re;
      let Q := Nat.log 2 X ^ 2;
      let major := (Finset.univ : Finset (ZMod M)).filter fun k =>
        ∃ q : Fin (Q + 1), ∃ a : Fin (Q + 1),
          0 < q.val ∧ a.val ≤ q.val ∧ a.val.Coprime q.val ∧
          X * (q.val * k.val - a.val * M) ≤ Q * M ∧
          X * (a.val * M - q.val * k.val) ≤ Q * M;
      let large := fun (k : ZMod M) =>
        (lo.card : ℝ) * hi.card / 2 <
          ‖∑ e ∈ lo, phase k (2 ^ e)‖ * ‖∑ f ∈ hi, phase (-k) (2 ^ f)‖;
      let minor := (Finset.univ : Finset (ZMod M)) \ major;
      let rare := minor.filter large;
      let regular := minor \ rare;
      -((M : ℝ) * X / 50) ≤ ∑ k ∈ regular, w k)
    (hRare : ∃ T : ℕ, ∀ X ≥ T,
      let M := 4 * (X + 1);
      let lo := Finset.Icc 1 (Nat.log 2 X / 2 / 2);
      let hi := Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2);
      let primes := (Finset.Ico X (X + X / 2)).filter Nat.Prime;
      let phase := fun (k : ZMod M) (n : ℕ) => ZMod.stdAddChar ((n : ZMod M) * k);
      let w := fun (k : ZMod M) =>
        ((∑ e ∈ lo, ∑ p ∈ primes, phase k (p + 2 ^ e)) *
          (∑ f ∈ hi, ∑ q ∈ primes, phase (-k) (q + 2 ^ f))).re;
      let Q := Nat.log 2 X ^ 2;
      let major := (Finset.univ : Finset (ZMod M)).filter fun k =>
        ∃ q : Fin (Q + 1), ∃ a : Fin (Q + 1),
          0 < q.val ∧ a.val ≤ q.val ∧ a.val.Coprime q.val ∧
          X * (q.val * k.val - a.val * M) ≤ Q * M ∧
          X * (a.val * M - q.val * k.val) ≤ Q * M;
      let large := fun (k : ZMod M) =>
        (lo.card : ℝ) * hi.card / 2 <
          ‖∑ e ∈ lo, phase k (2 ^ e)‖ * ‖∑ f ∈ hi, phase (-k) (2 ^ f)‖;
      let minor := (Finset.univ : Finset (ZMod M)) \ major;
      let rare := minor.filter large;
      -((M : ℝ) * X / 50) ≤ ∑ k ∈ rare, w k) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ)) := by
  classical
  obtain ⟨A, hA⟩ := hMajor
  obtain ⟨B, hB⟩ := hRegular
  obtain ⟨C, hC⟩ := hRare
  refine ⟨1 / 100, by norm_num, max 4 (max A (max B C)), ?_⟩
  intro X hX
  have hFour : 4 ≤ X := by omega
  have hAX : A ≤ X := by omega
  have hBX : B ≤ X := by omega
  have hCX : C ≤ X := by omega
  let M := 4 * (X + 1)
  let lo := Finset.Icc 1 (Nat.log 2 X / 2 / 2)
  let hi := Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2)
  let primes := (Finset.Ico X (X + X / 2)).filter Nat.Prime
  let phase := fun (k : ZMod M) (n : ℕ) => ZMod.stdAddChar ((n : ZMod M) * k)
  let w := fun (k : ZMod M) =>
    ((∑ e ∈ lo, ∑ p ∈ primes, phase k (p + 2 ^ e)) *
      (∑ f ∈ hi, ∑ q ∈ primes, phase (-k) (q + 2 ^ f))).re
  let Q := Nat.log 2 X ^ 2
  let major := (Finset.univ : Finset (ZMod M)).filter fun k =>
    ∃ q : Fin (Q + 1), ∃ a : Fin (Q + 1),
      0 < q.val ∧ a.val ≤ q.val ∧ a.val.Coprime q.val ∧
      X * (q.val * k.val - a.val * M) ≤ Q * M ∧
      X * (a.val * M - q.val * k.val) ≤ Q * M
  let large := fun (k : ZMod M) =>
    (lo.card : ℝ) * hi.card / 2 <
      ‖∑ e ∈ lo, phase k (2 ^ e)‖ * ‖∑ f ∈ hi, phase (-k) (2 ^ f)‖
  let minor := (Finset.univ : Finset (ZMod M)) \ major
  let rare := minor.filter large
  let regular := minor \ rare
  have hMaj : (M : ℝ) * X / 20 ≤ ∑ k ∈ major, w k := hA X hAX
  have hReg : -((M : ℝ) * X / 50) ≤ ∑ k ∈ regular, w k := hB X hBX
  have hRare' : -((M : ℝ) * X / 50) ≤ ∑ k ∈ rare, w k := hC X hCX
  have hParts :
      (∑ k ∈ regular, w k) + (∑ k ∈ rare, w k) +
        (∑ k ∈ major, w k) = ∑ k : ZMod M, w k := by
    rw [show (∑ k ∈ regular, w k) + (∑ k ∈ rare, w k) =
      ∑ k ∈ minor, w k from
        Finset.sum_sdiff (Finset.filter_subset _ _) ]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hBudget : (M : ℝ) * ((1 / 100 : ℝ) * X) ≤ ∑ k : ZMod M, w k := by
    linarith only [hMaj, hReg, hRare', hParts]
  let hNonzero : NeZero M := ⟨by dsimp [M]; omega⟩
  have hOrth (χ : AddChar (ZMod M) ℂ) (hχ : χ.IsPrimitive) (u v : ZMod M) :
      (∑ k : ZMod M, χ (u * k) * χ (v * (-k))) =
        if u = v then (M : ℂ) else 0 := by
    have hEq (k : ZMod M) :
        χ (u * k) * χ (v * (-k)) = χ ((u - v) * k) := by
      rw [← AddChar.map_add_eq_mul]
      apply congrArg (fun t : ZMod M => χ t)
      ring
    simp only [hEq]
    by_cases h : u = v
    · simp [h, ZMod.card]
    · rw [ite_eq_right h]
      exact AddChar.sum_eq_zero_of_ne_one (hχ (sub_ne_zero.mpr h))
  have hPhase (u v : ℕ) :
      (∑ k : ZMod M, phase k u * phase (-k) v) =
        if (u : ZMod M) = (v : ZMod M) then (M : ℂ) else 0 :=
    hOrth ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar M) u v
  have hExp (f : ℕ) (hf : f ∈ hi) : 2 ^ f ≤ X := by
    apply Nat.pow_le_of_le_log (by omega)
    have hb := (Finset.mem_Icc.mp hf).2
    omega
  have hExpLow (e : ℕ) (he : e ∈ lo) : 2 ^ e ≤ X / 2 := by
    have hb := (Finset.mem_Icc.mp he).2
    have hLog : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa using hFour)
    have hPow : 2 ^ (e + 1) ≤ X := Nat.pow_le_of_le_log (by omega) (by omega)
    rw [pow_succ] at hPow
    omega
  have hAlias (e f p q : ℕ) (he : e ∈ lo) (hf : f ∈ hi)
      (hp : p ∈ primes) (hq : q ∈ primes) :
      (((p + 2 ^ e : ℕ) : ZMod M) = ((q + 2 ^ f : ℕ) : ZMod M)) ↔
        p + 2 ^ e = q + 2 ^ f := by
    have hp' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
    have hq' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hL := hExpLow e he
    have hH := hExp f hf
    constructor
    · intro h
      have hVal := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by dsimp [M]; omega),
        ZMod.val_natCast_of_lt (by dsimp [M]; omega)] at hVal
      exact hVal
    · intro h
      exact congrArg (fun n : ℕ => (n : ZMod M)) h
  have hTotal : (∑ k : ZMod M, w k) =
      (M : ℝ) * (∑ e ∈ lo, ∑ f ∈ hi, ∑ p ∈ primes, ∑ q ∈ primes,
        if p + 2 ^ e = q + 2 ^ f then (1 : ℝ) else 0) := by
    calc
      _ = ∑ e ∈ lo, ∑ p ∈ primes, ∑ f ∈ hi, ∑ q ∈ primes,
          (∑ k : ZMod M, phase k (p + 2 ^ e) * phase (-k) (q + 2 ^ f)).re := by
        dsimp [w]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro f hf
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_comm (s := primes) (t := hi)]
        apply Finset.sum_congr rfl
        intro f hf
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [hPhase]
        by_cases h : p + 2 ^ e = q + 2 ^ f
        · rw [ite_eq_left ((hAlias e f p q he hf hp hq).2 h), ite_eq_left h]
          simp
        · rw [ite_eq_right ((hAlias e f p q he hf hp hq).not.mpr h), ite_eq_right h]
          simp
  have hSubset : primes ⊆ Finset.range (2 * X) := by
    intro p hp
    have hp' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (by omega)
  have hCounts :
      (∑ e ∈ lo, ∑ f ∈ hi, ∑ p ∈ primes, ∑ q ∈ primes,
        if p + 2 ^ e = q + 2 ^ f then (1 : ℝ) else 0) ≤
      ∑ e ∈ lo, ∑ f ∈ hi, ∑ p ∈ Finset.range (2 * X), ∑ q ∈ Finset.range (2 * X),
        if Nat.Prime p ∧ Nat.Prime q ∧ X ≤ p + 2 ^ e ∧ p + 2 ^ e < 2 * X ∧
          p + 2 ^ e = q + 2 ^ f then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro e he
    apply Finset.sum_le_sum
    intro f hf
    let g := fun p q : ℕ =>
      if Nat.Prime p ∧ Nat.Prime q ∧ X ≤ p + 2 ^ e ∧ p + 2 ^ e < 2 * X ∧
          p + 2 ^ e = q + 2 ^ f then (1 : ℝ) else 0
    have hg : ∀ p q, 0 ≤ g p q := by
      intro p q
      dsimp [g]
      split_ifs <;> norm_num
    calc
      _ = ∑ p ∈ primes, ∑ q ∈ primes, g p q := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hp', hpP⟩ := Finset.mem_filter.mp hp
        have hqP := (Finset.mem_filter.mp hq).2
        obtain ⟨hpLow, hpHigh⟩ : X ≤ p ∧ p < X + X / 2 := Finset.mem_Ico.mp hp'
        have hE := hExpLow e he
        have hL : X ≤ p + 2 ^ e := hpLow.trans (Nat.le_add_right p _)
        have hU : p + 2 ^ e < 2 * X := by omega
        simp [g, hpP, hqP, hL, hU]
      _ ≤ ∑ p ∈ primes, ∑ q ∈ Finset.range (2 * X), g p q := by
        exact Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun q _ _ => hg p q)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSubset fun p _ _ =>
        Finset.sum_nonneg fun q _ => hg p q
  rw [hTotal] at hBudget
  have hM : 0 < (M : ℝ) := by
    have h : 0 < M := by dsimp [M]; omega
    exact_mod_cast h
  exact (le_of_mul_le_mul_left hBudget hM).trans hCounts

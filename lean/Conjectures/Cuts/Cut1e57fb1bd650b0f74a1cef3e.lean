import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- child 1 en: At each selected reduced fraction, bound the short divisor part with d to the sixth power at most N by N to the power 17/24 for sufficiently large N.
-- child 1 zh: 对每个允许的既约分数，在充分大的 N 处，以 N 的 17/24 次幂控制满足 d 的六次方不超过 N 的短除数和。
-- child 2 en: Bound the mean square of the complementary long Möbius divisor sums at the selected prime denominators by N to the power 23/12 plus an arbitrary positive exponent loss.
-- child 2 zh: 对每个正的指数损失，在选定的素分母上控制长除数莫比乌斯和的平方总和，指数为 23/12 加上该损失。

theorem Conjectures.Cuts.Cut1e57fb1bd650b0f74a1cef3e
    (hShort : let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let short := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
        ((∑ d ∈ m.divisors.filter (fun d => d^6 ≤ N), w d : ℝ) : ℂ) * E m x
      ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2),
        ∀ r : ℕ, r < q → Nat.Coprime r q → ‖short N ((r : ℝ)/q)‖ ≤ (N:ℝ)^(17/24:ℝ))
    (hLong : let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let long := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
        ((∑ d ∈ m.divisors.filter (fun d => ¬ d^6 ≤ N), w d : ℝ) : ℂ) * E m x
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖long N ((a q : ℝ)/q)‖^2)
          ≤ (N:ℝ)^(23/12+δ)) : (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  classical
  let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  let short := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
        ((∑ d ∈ m.divisors.filter (fun d => d^6 ≤ N), w d : ℝ) : ℂ) * E m x
  let long := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
        ((∑ d ∈ m.divisors.filter (fun d => ¬ d^6 ≤ N), w d : ℝ) : ℂ) * E m x
  let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m x
  have splitSum (N : ℕ) (x : ℝ) : short N x + long N x = -S N x := by
    unfold short long S
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← add_mul, ← Complex.ofReal_add, Finset.sum_filter_add_sum_filter_not]
    have hid : (∑ d ∈ m.divisors, w d) = -ArithmeticFunction.vonMangoldt m :=
      ArithmeticFunction.sum_moebius_mul_log_eq
    rw [hid, Complex.ofReal_neg, neg_mul]
  intro _ η hη
  obtain ⟨T₁, H₁⟩ := hShort
  obtain ⟨T₂, H₂⟩ := hLong (η/2) (by linarith)
  have grow := (tendsto_rpow_atTop (show 0 < η/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T₃, H₃⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop 4)
  refine ⟨max (max T₁ T₂) T₃, ?_⟩
  intro N hTN hN a ha
  let Q := (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)
  let x := fun q : ℕ => (a q : ℝ)/(q : ℝ)
  change (∑ q ∈ Q, ‖S N (x q)‖^2) ≤ _
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hone : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hcard : Q.card ≤ N.sqrt := by
    have hc := Finset.card_le_card (Finset.filter_subset
      (fun q : ℕ => Nat.Prime q ∧ N ≤ 4*q^2) (Finset.Icc 2 N.sqrt))
    change Q.card ≤ (Finset.Icc 2 N.sqrt).card at hc
    rw [Nat.card_Icc] at hc
    omega
  have hQr : (Q.card : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (show (Q.card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hcard).trans Real.nat_sqrt_le_real_sqrt
  have hSmall : (∑ q ∈ Q, ‖short N (x q)‖^2) ≤ (N:ℝ)^(23/12 : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Q, ((N:ℝ)^(17/24 : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro q hq
        have hp : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
        exact pow_le_pow_left₀ (norm_nonneg _) (H₁ N (by omega) hN q hq (a q) (ha q hp).1 (ha q hp).2) 2
      _ = (Q.card : ℝ) * ((N:ℝ)^(17/24 : ℝ))^2 := by simp
      _ ≤ (N:ℝ)^(1/2 : ℝ) * ((N:ℝ)^(17/24 : ℝ))^2 :=
        mul_le_mul_of_nonneg_right hQr (sq_nonneg _)
      _ = _ := by
        rw [sq, ← Real.rpow_add hn, ← Real.rpow_add hn]
        norm_num
  have hLarge : (∑ q ∈ Q, ‖long N (x q)‖^2) ≤ (N:ℝ)^(23/12+η/2) :=
    H₂ N (by omega) hN a ha
  have hTerm (q : ℕ) : ‖S N (x q)‖^2 ≤ 2 * ‖short N (x q)‖^2 + 2 * ‖long N (x q)‖^2 := by
    have htriangle := norm_add_le (short N (x q)) (long N (x q))
    rw [splitSum, norm_neg] at htriangle
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    nlinarith only [hsquare, sq_nonneg (‖short N (x q)‖ - ‖long N (x q)‖)]
  have hMono : (N:ℝ)^(23/12:ℝ) ≤ (N:ℝ)^(23/12+η/2) :=
    Real.rpow_le_rpow_of_exponent_le hone (by linarith)
  have hFour : (4:ℝ) ≤ (N:ℝ)^(η/2) := H₃ N (by omega)
  calc
    _ ≤ ∑ q ∈ Q, (2 * ‖short N (x q)‖^2 + 2 * ‖long N (x q)‖^2) :=
      Finset.sum_le_sum fun q _ => hTerm q
    _ = 2 * (∑ q ∈ Q, ‖short N (x q)‖^2) + 2 * (∑ q ∈ Q, ‖long N (x q)‖^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * (N:ℝ)^(23/12+η/2) := by linarith only [hSmall, hLarge, hMono]
    _ ≤ (N:ℝ)^(η/2) * (N:ℝ)^(23/12+η/2) :=
      mul_le_mul_of_nonneg_right hFour (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

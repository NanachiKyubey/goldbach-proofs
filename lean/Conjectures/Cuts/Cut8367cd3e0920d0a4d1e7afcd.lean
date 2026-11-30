import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The two inputs are weaker, restricted specializations of Theorem 1.9 of
Bennett, Martin, O'Bryant and Rechnitzer, Illinois J. Math. 62 (2018).
The modulus-one input measures the change of center from y to the total mass.
The theorem below establishes the reduction for these two explicit inputs. -/
-- child 1 zh: 在指定网格上，证明每个既约剩余类的切比雪夫和相对 y/φ(q) 的绝对偏差不超过 2√y。
-- child 1 en: At the specified grid points bound the discrepancy in each reduced progression from y divided by the totient by twice the square root of y.
-- child 2 zh: 在同一网格上，证明全部冯·曼戈尔特权重的总和相对 y 的绝对偏差不超过 2√y。
-- child 2 en: At the same grid points bound the discrepancy of the total von Mangoldt mass from y by twice the square root of y.
theorem Conjectures.Cuts.Cut8367cd3e0920d0a4d1e7afcd
    (hAP : ∀ q a y : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      8000000000 ≤ y → y ≤ 10^12 → 1024 ∣ y-8000000000 →
      |(∑ k ∈ (Finset.range (y+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (y:ℝ)/(q.totient:ℝ)| ≤ 2 * Real.sqrt y)
    (hTotal : ∀ y : ℕ, 8000000000 ≤ y → y ≤ 10^12 → 1024 ∣ y-8000000000 →
      |(∑ k ∈ Finset.range (y+1), ArithmeticFunction.vonMangoldt k) - (y:ℝ)| ≤ 2 * Real.sqrt y) :
    (have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4 - (∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4) / ↑x1.totient; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (4 : ℝ) * √↑x3 + Real.log ↑x3 - (94 / 100 : ℝ) * √↑x3 / ↑x2.totient; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (8000000000 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x5 - (8000000000 : ℕ) → |x1 x3 x4 x5| + (1023 : ℝ) * Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ x2 x3 x5) := by
  intro D B q a y hq hqMax ha hcop hlo hhi hgrid
  let A := (∑ k ∈ (Finset.range (y+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k)
  let T := (∑ k ∈ Finset.range (y+1), ArithmeticFunction.vonMangoldt k)
  let f : ℝ := q.totient
  let r := Real.sqrt (y:ℝ)
  have hfN : 2 ≤ q.totient := by
    have hp := Nat.totient_pos.mpr (show 0 < q by omega)
    obtain ⟨k,hk⟩ := Nat.totient_even (show 2 < q by omega)
    omega
  have hf : (2:ℝ) ≤ f := by dsimp [f]; exact_mod_cast hfN
  have hf0 : 0 < f := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hp : |A - (y:ℝ)/f| ≤ 2*r := hAP q a y hq hqMax ha hcop hlo hhi hgrid
  have ht : |T - (y:ℝ)| ≤ 2*r := hTotal y hlo hhi hgrid
  have ht' : |((y:ℝ)-T)/f| ≤ r := by
    rw [abs_div, abs_of_pos hf0, abs_sub_comm]
    apply (div_le_iff₀ hf0).mpr
    exact ht.trans (by nlinarith only [mul_le_mul_of_nonneg_right hf hr])
  have hd : |A - T/f| ≤ 3*r := by
    calc |A - T/f| = |(A-(y:ℝ)/f) + (((y:ℝ)-T)/f)| := by rw [sub_div]; congr 1; ring
         _ ≤ |A-(y:ℝ)/f| + |((y:ℝ)-T)/f| := abs_add_le _ _
         _ ≤ 3*r := by linarith only [hp,ht']
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlog : Real.log (10^12:ℝ) ≤ 40 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10^12) (by norm_num : (10:ℝ)^12 ≤ 2^40)
    calc Real.log (10^12:ℝ) ≤ Real.log ((2:ℝ)^40) := h
         _ = (40:ℝ)*Real.log 2 := by simp only [Real.log_pow, Nat.cast_ofNat]
         _ ≤ 40 := by linarith only [hlog2]
  have hyr : (8000000000:ℝ) ≤ y := by exact_mod_cast hlo
  have hrbig : 84000 ≤ r := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ y by positivity)
    change r^2 = (y:ℝ) at hs
    nlinarith only [hr,hs,hyr]
  have hres : (94/100:ℝ)*r/f ≤ r/2 := by
    apply (div_le_iff₀ hf0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hf hr,hr]
  have hlogy : 0 ≤ Real.log (y:ℝ) := Real.log_nonneg (by linarith only [hyr])
  change |A - T/f| + 1023*Real.log (10^12:ℝ) ≤ 4*r + Real.log (y:ℝ) - (94/100:ℝ)*r/f
  have hmargin : (1023:ℝ)*Real.log (10^12:ℝ) ≤ r/2 := by
    calc _ ≤ 1023*(40:ℝ) := mul_le_mul_of_nonneg_left hlog (by norm_num)
         _ ≤ r/2 := by linarith only [hrbig]
  calc _ ≤ 3*r + r/2 := add_le_add hd hmargin
       _ ≤ 4*r + Real.log (y:ℝ) - r/2 := by linarith only [hlogy]
       _ ≤ _ := sub_le_sub_left hres _

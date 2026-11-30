import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- child 1 zh: 对互素偶差根 u<v，令 a=(v−u)/2、b=(v+u)/2。证明 0<a<b、a 与 b 互素、b−a 为奇数，且 b−a=u、b+a=v、v≤2b。
-- child 1 en: For coprime roots with positive even difference, prove that the half difference and half sum are positive coprime a<b with odd difference, recovering u=b−a and v=b+a≤2b.
-- child 2 zh: 复用奇差根的高质量分支。对互素的 0<a<b 且 b−a 为奇数，当四因子乘积的根基小于 b² 时，证明既有的统一对数高度界。
-- child 2 en: Use the existing high-quality odd-difference height bound for coprime a<b when the radical of the four-factor product is below b².

theorem Conjectures.Cuts.Cutbf673dcc236d53e5b838ac25
    (hnorm : ∀ u v : ℕ, 0 < u → u < v → u.Coprime v → Even (v-u) →
      let a := (v-u)/2
      let b := (v+u)/2
      0 < a ∧ a < b ∧ a.Coprime b ∧ Odd (b-a) ∧ b-a = u ∧ b+a = v ∧ v ≤ 2*b)
    (hodd : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) + x3) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 ≠ (3 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) := by
  intro ε hε
  obtain ⟨C,hC⟩ := hodd ε hε
  refine ⟨max 0 C + Real.log 4, ?_⟩
  intro u v hu huv hcop he _ _
  let a := (v-u)/2
  let b := (v+u)/2
  obtain ⟨ha,hab,hcop',ho,hd,hs,hv⟩ := hnorm u v hu huv hcop he
  change b-a = u at hd
  change b+a = v at hs
  change v ≤ 2*b at hv
  let r := (u*v*a*b).primeFactors.prod id
  change Real.log (↑(v^2) : ℝ) ≤ (1+ε)*Real.log (r:ℝ)+(max 0 C+Real.log 4)
  have hprod : a*b*(b-a)*(b+a) = u*v*a*b := by rw [hd,hs]; ac_rfl
  have hrad : (a*b*(b-a)*(b+a)).primeFactors.prod id = r := congrArg
    (fun z : ℕ => z.primeFactors.prod id) hprod
  have hvpos : 0 < v := lt_trans hu huv
  have hb : 0 < b := lt_trans ha hab
  have hsize : (↑(v^2):ℝ) ≤ 4*↑(b^2) := by
    exact_mod_cast (show v^2 ≤ 4*b^2 by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left hv 2)
  have hheight : Real.log (↑(v^2):ℝ) ≤ Real.log (↑(b^2):ℝ) + Real.log 4 := by
    calc
      _ ≤ Real.log (4*↑(b^2):ℝ) := Real.log_le_log (by positivity) hsize
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity),add_comm]
  by_cases hq : r < b^2
  · have hlow := hC a b ha hab hcop' ho (hrad.trans_lt hq)
    rw [hrad] at hlow
    linarith only [hheight, hlow, le_max_right (0:ℝ) C]
  · have hsmall : Real.log (↑(b^2):ℝ) ≤ Real.log (r:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_not_gt hq)
    linarith only [hheight, hsmall, mul_nonneg hε.le (Real.log_natCast_nonneg r),
      le_max_left (0:ℝ) C]

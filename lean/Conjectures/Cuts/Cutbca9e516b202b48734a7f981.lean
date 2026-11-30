import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 一般互素对的 abc 高度界：对每个 ε>0，存在常数 C，使 log(a+b) 不超过 (1+ε) 倍合并根基对数再加 C。
-- child 1 en: abc height bound for coprime pairs: for every eps > 0 there is C with log(a+b) <= (1+eps) log rad(a b (a+b)) + C.
-- child 2 zh: 平方三元组的根基代数：u、v 互素且 v−u 为奇数时，u² 与 v²−u² 互素，且 rad(u²(v²−u²)v²) 恰为四个因子的根基之积。
-- child 2 en: square-triple radical algebra: for coprime u < v with v-u odd, u^2 is coprime to v^2-u^2 and rad(u^2 (v^2-u^2) v^2) is the product of the four radical factors.

theorem Conjectures.Cuts.Cutbca9e516b202b48734a7f981
    (h₁ : ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a b : ℕ), 0 < a → 0 < b → a.Coprime b →
      Real.log ↑(a + b) ≤ (1 + ε) * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + C)
    (h₂ : ∀ (u v : ℕ), 0 < u → u < v → u.Coprime v → Odd (v - u) → v ≠ 2 * u →
      (u ^ 2).Coprime (v ^ 2 - u ^ 2) ∧
      (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id
        = u.primeFactors.prod id * v.primeFactors.prod id
          * (v - u).primeFactors.prod id * (v + u).primeFactors.prod id) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 ≠ (2 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id) + x3) := by
  intro ε hε
  obtain ⟨C, hC⟩ := h₁ ε hε
  refine ⟨C, ?_⟩
  intro u v hu huv hcop hodd hne
  obtain ⟨hcop2, hrad⟩ := h₂ u v hu huv hcop hodd hne
  have huv2 : u ^ 2 < v ^ 2 := by
    have hmul := Nat.mul_self_lt_mul_self huv
    simpa [pow_two] using hmul
  have hub : u ^ 2 ≤ v ^ 2 := le_of_lt huv2
  have hsum : u ^ 2 + (v ^ 2 - u ^ 2) = v ^ 2 := by
    rw [add_comm, Nat.sub_add_cancel hub]
  have h := hC (u ^ 2) (v ^ 2 - u ^ 2) (pow_pos hu 2) (Nat.sub_pos_of_lt huv2) hcop2
  simp only [hsum] at h
  rw [hrad] at h
  exact h

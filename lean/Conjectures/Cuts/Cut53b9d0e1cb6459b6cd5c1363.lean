import Mathlib

-- child 1 zh: 统一 Frey 上界：对每个素数 l 给出指数 1+4l/((l-3)(l+1)) 的 abc 型上界。
-- child 1 en: Uniform Frey upper bound: an abc-type bound with exponent 1+4l/((l-3)(l+1)) for every prime l.
-- child 2 zh: 初等比较：log(a+b) 不超过 log(16(a^2+ab+b^2)) 的一半。
-- child 2 en: Elementary comparison: log(a+b) is at most half of log(16(a^2+ab+b^2)).

theorem Conjectures.Cuts.Cut53b9d0e1cb6459b6cd5c1363
    (h₁ : let rad := fun (n : ℕ) => n.primeFactors.prod id; let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∀ l : ℕ, l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2 ≤ (1+4*(l:ℝ)/(((l:ℝ)-3)*(l+1)))*r a b+K)
    (h₂ : ∀ a b : ℕ, 0 < a → 0 < b →
            Real.log ((a:ℝ)+b) ≤ Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id; let h := fun (a b : ℕ) => Real.log ((a:ℝ)+b); let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∃ B C : ℝ, 1 < B ∧ ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → h a b ≤ B*r a b+C) := by
  obtain ⟨K, hK⟩ := h₁ 7 (by decide) (by norm_num)
  refine ⟨15/8, K, by norm_num, ?_⟩
  intro a b ha hb hc
  have hcmp := h₂ a b ha hb
  have hup := hK a b ha hb hc
  have hc7 : (1 + 4*(7:ℝ)/(((7:ℝ)-3)*(7+1))) = 15/8 := by norm_num
  have key : Real.log ((a:ℝ)+b)
      ≤ (1 + 4*(7:ℝ)/(((7:ℝ)-3)*(7+1))) * Real.log (↑((Nat.primeFactors (a*b*(a+b))).prod id)) + K :=
    le_trans hcmp hup
  calc Real.log ((a:ℝ)+b)
      ≤ (1 + 4*(7:ℝ)/(((7:ℝ)-3)*(7+1))) * Real.log (↑((Nat.primeFactors (a*b*(a+b))).prod id)) + K := key
    _ = 15/8 * Real.log (↑((Nat.primeFactors (a*b*(a+b))).prod id)) + K := by rw [hc7]

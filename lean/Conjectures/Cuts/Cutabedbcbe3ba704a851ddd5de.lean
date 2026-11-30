import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

-- child 1 zh: 在半窗允许的正间距上，偶间距的素因子局部修正因子的平方和至多为常数乘以对数平方窗宽。
-- child 1 en: Bound the sum of squared local factors over positive gaps of the half-window by a constant times the log-squared scale.
-- child 2 zh: 对半窗内奇素数按正间距计数，以局部因子乘以素数个数平方为主项，给出各间距误差平方和的统一上界。
-- child 2 en: Bound the summed squared deviations of the scaled prime-pair gap counts from the local-factor model in each half-window.

theorem Conjectures.Cuts.Cutabedbcbe3ba704a851ddd5de
    (localFactors : let w : ℕ → ℝ := fun d : ℕ => if Even d then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    else 0
     ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 2 ≤ x →
       let h := (Real.log x)^2
       let lo := ⌊x / 2⌋₊
       let hi := ⌊(x + 123*h) / 2⌋₊
       (∑ d ∈ Finset.Icc 1 (hi-lo), (w d)^2) ≤ A*h)
    (dispersion : let w : ℕ → ℝ := fun d : ℕ => if Even d then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    else 0
     ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
       let h := (Real.log x)^2
       let lo := ⌊x / 2⌋₊
       let hi := ⌊(x + 123*h) / 2⌋₊
       let P := (Finset.Ioc lo hi).filter (fun p : ℕ => Nat.Prime p ∧ Odd p)
       let m := (P.card : ℝ)^2
       let r := fun d : ℕ => ((P.filter (fun p => p+d ∈ P)).card : ℝ)
       (∑ d ∈ Finset.Icc 1 (hi-lo), (h*r d - m*w d)^2) ≤ B*h*(m*h + m^2)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         have x7 : Finset ((ℕ × ℕ) × ℕ × ℕ) := {x7 ∈ (x5.product x5).product (x5.product x5) | x7.1.1 < x7.1.2 ∧ x7.1.2 < x7.2.1 ∧ x7.2.1 < x7.2.2 ∧ x7.1.1 + x7.2.2 = x7.1.2 + x7.2.1};         ↑x7.card * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ))) := by
  classical
  let w : ℕ → ℝ := fun d : ℕ => if Even d then
      ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    else 0
  obtain ⟨A, hA, hW⟩ := localFactors
  obtain ⟨B, hB, hV⟩ := dispersion
  refine ⟨2*(A+B), by positivity, ?_⟩
  intro x hx
  let h := (Real.log x)^2
  let lo := ⌊x / 2⌋₊
  let hi := ⌊(x + 123*h) / 2⌋₊
  let P := (Finset.Ioc lo hi).filter (fun p : ℕ => Nat.Prime p ∧ Odd p)
  let m := (P.card : ℝ)^2
  let D := Finset.Icc 1 (hi-lo)
  let T := fun d : ℕ => P.filter (fun p => p+d ∈ P)
  let r := fun d : ℕ => ((T d).card : ℝ)
  let Q := ((P.product P).product (P.product P)).filter
    (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1.1 + t.2.2 = t.1.2 + t.2.1)
  change (Q.card : ℝ)*h ≤ 2*(A+B)*(m*h + m^2)
  have hh : 0 < h := by
    exact pow_pos (Real.log_pos (by linarith : 1 < x)) 2
  have hm : 0 ≤ m := sq_nonneg _
  have hw : (∑ d ∈ D, (w d)^2) ≤ A*h := hW x hx
  have hv : (∑ d ∈ D, (h*r d - m*w d)^2) ≤ B*h*(m*h + m^2) := hV x hx

  -- The equal-sum equation fixes the two right endpoints from the gap and the two starts.
  let encode (t : (ℕ × ℕ) × (ℕ × ℕ)) : (Σ _ : ℕ, ℕ × ℕ) :=
    ⟨t.1.2 - t.1.1, (t.1.1, t.2.1)⟩
  have hcount : Q.card ≤ ∑ d ∈ D, (T d).card^2 := by
    calc
      Q.card ≤ (D.sigma (fun d => (T d).product (T d))).card := by
        apply Finset.card_le_card_of_injOn encode
        · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ ht
          change ((a,b),(c,e)) ∈ Q at ht
          rcases Finset.mem_filter.mp ht with ⟨ht, hab, hbc, hce, heq⟩
          rcases Finset.mem_product.mp ht with ⟨habP, hceP⟩
          rcases Finset.mem_product.mp habP with ⟨haP, hbP⟩
          rcases Finset.mem_product.mp hceP with ⟨hcP, heP⟩
          change a < b at hab
          change a + e = b + c at heq
          have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp haP).1).1
          have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hbP).1).2
          change lo < a at ha
          change b ≤ hi at hb
          apply Finset.mem_sigma.mpr
          refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
          · change 1 ≤ b-a
            omega
          · change b-a ≤ hi-lo
            omega
          · change a ∈ T (b-a)
            exact Finset.mem_filter.mpr ⟨haP, by
              rwa [show a + (b-a) = b by omega]⟩
          · change c ∈ T (b-a)
            exact Finset.mem_filter.mpr ⟨hcP, by
              rwa [show c + (b-a) = e by omega]⟩
        · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ ht ⟨⟨a',b'⟩,⟨c',e'⟩⟩ ht' he
          have hg := congrArg Sigma.fst he
          have hs := congrArg (fun z : (Σ _ : ℕ, ℕ × ℕ) => z.2) he
          change b-a = b'-a' at hg
          change (a,c) = (a',c') at hs
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
          have hfirst := (Finset.mem_filter.mp ht).2
          have hsecond := (Finset.mem_filter.mp ht').2
          change a < b ∧ b < c ∧ c < e ∧ a+e = b+c at hfirst
          change a < b' ∧ b' < c ∧ c < e' ∧ a+e' = b'+c at hsecond
          have hbb : b = b' := by omega
          have hee : e = e' := by omega
          simp only [hbb, hee]
      _ = _ := by simp [Finset.card_sigma, pow_two]
  have hcountR : (Q.card : ℝ) ≤ ∑ d ∈ D, (r d)^2 := by
    dsimp [r]
    exact_mod_cast hcount
  -- Expand each scaled gap count about its arithmetic model before summing.
  have hscale : h^2 * (∑ d ∈ D, (r d)^2) ≤
      2 * (∑ d ∈ D, (h*r d - m*w d)^2) + 2*m^2 * (∑ d ∈ D, (w d)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    nlinarith only [sq_nonneg (h*r d - 2*m*w d)]
  have hmain : 2*m^2 * (∑ d ∈ D, (w d)^2) ≤ 2*m^2 * (A*h) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have herr : 2 * (∑ d ∈ D, (h*r d-m*w d)^2) ≤ 2*(B*h*(m*h+m^2)) :=
    mul_le_mul_of_nonneg_left hv (by norm_num)
  have hscaled := (mul_le_mul_of_nonneg_left hcountR (sq_nonneg h)).trans
    (hscale.trans (add_le_add herr hmain))
  apply (le_of_mul_le_mul_left · hh)
  nlinarith only [hscaled, mul_nonneg (mul_nonneg hA.le hm) (sq_nonneg h)]

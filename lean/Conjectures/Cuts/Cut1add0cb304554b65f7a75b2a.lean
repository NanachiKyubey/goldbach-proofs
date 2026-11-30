import Mathlib

open Finset MeasureTheory
open scoped Interval

-- child 1 en: On any measurable mask, trimming proper prime powers and small prime cofactors changes the band coefficient by o(n).
-- child 1 zh: 对任何可测弧区，移除高次素数幂与小素数余因子只使中心带系数改变 o(n)。
-- child 2 en: The retained equal-prime cofactors contribute o(n) on the original deep-minor mask.
-- child 2 zh: 保留的同素数余因子项在原深次弧上的贡献为 o(n)。
-- child 3 en: After removing the equal-prime terms, the remaining packet product has signed floor minus epsilon n.
-- child 3 zh: 去掉同素数项后，不同素数包的交叉乘积在深次弧上有最终单侧下界。
-- child 4 en: The trimmed Vaughan exponential sum equals the sum of its prime packets exactly.
-- child 4 zh: 截断后的 Vaughan 指数和精确等于各素数包之和。
set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Cut1add0cb304554b65f7a75b2a
    (hTrim : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
      let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
      let A := fun (n : ℕ) (w : ℕ → ℝ) (m : ℕ) =>
  ∑ a ∈ m.divisors with K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < m / a, M n a*w (m / a)
      let P := fun (n p : ℕ) => if p.Prime ∧ K n (1/4) < p then Real.log (p:ℝ) else 0
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
  ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
      let C := fun (s : Set ℝ) (n : ℕ) (w : ℕ → ℝ) => J s n (fun t => S n (A n w) t*S n (A n w) t)
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set ℝ, MeasurableSet s →
  ‖C s n ArithmeticFunction.vonMangoldt-C s n (P n)‖ ≤ δ*(n:ℝ)))
    (hSame : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
      let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
      let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
      let F := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
      let R := fun (n p : ℕ) (t : ℝ) =>
  ∑ a ∈ Finset.range (n/p+1),
    (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
      ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
      let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
  ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
  ‖∑ p ∈ F n, J (W n)ᶜ n (fun t => R n p t*R n p t)‖ ≤ δ*(n:ℝ)))
    (hOther : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
      let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
      let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
      let F := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
      let R := fun (n p : ℕ) (t : ℝ) =>
  ∑ a ∈ Finset.range (n/p+1),
    (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
      ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
      let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
  ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
      let D := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t*R n p t
      let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, Even n →
  -(δ*(n:ℝ)) ≤ (J (W n)ᶜ n (fun t => T n t*T n t-D n t)).re))
    (hPackets : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
      let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
      let A := fun (n : ℕ) (w : ℕ → ℝ) (m : ℕ) =>
  ∑ a ∈ m.divisors with K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < m / a, M n a*w (m / a)
      let P := fun (n p : ℕ) => if p.Prime ∧ K n (1/4) < p then Real.log (p:ℝ) else 0
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let F := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
      let R := fun (n p : ℕ) (t : ℝ) =>
  ∑ a ∈ Finset.range (n/p+1),
    (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
      ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
      let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
      ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, S n (A n (P n)) t = T n t)) :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (Jdeep n (τ₃ n) (τ₃ n)).re) := by
  classical
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
  let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
  let A := fun (n : ℕ) (w : ℕ → ℝ) (m : ℕ) =>
    ∑ a ∈ m.divisors with K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < m / a, M n a*w (m / a)
  let P := fun (n p : ℕ) => if p.Prime ∧ K n (1/4) < p then Real.log (p:ℝ) else 0
  let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
  let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
  let F := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
  let R := fun (n p : ℕ) (t : ℝ) =>
    ∑ a ∈ Finset.range (n/p+1),
      (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
        ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
  let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
    ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
  let D := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t*R n p t
  let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
  let C := fun (s : Set ℝ) (n : ℕ) (w : ℕ → ℝ) => J s n (fun t => S n (A n w) t*S n (A n w) t)
  change ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, Even n →
    -(δ*(n:ℝ)) ≤ (C (W n)ᶜ n ArithmeticFunction.vonMangoldt).re
  change ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set ℝ, MeasurableSet s →
    ‖C s n ArithmeticFunction.vonMangoldt-C s n (P n)‖ ≤ δ*(n:ℝ) at hTrim
  change ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ‖∑ p ∈ F n, J (W n)ᶜ n (fun t => R n p t*R n p t)‖ ≤ δ*(n:ℝ) at hSame
  change ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, Even n →
    -(δ*(n:ℝ)) ≤ (J (W n)ᶜ n (fun t => T n t*T n t-D n t)).re at hOther
  change ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, S n (A n (P n)) t = T n t at hPackets
  have hW (n : ℕ) : MeasurableSet (W n) := by
    unfold W
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases H : 1 ≤ q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := H
      have hL : MeasurableSet {t : ℝ |
          |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))} :=
        measurableSet_le (show Continuous (fun t : ℝ => |t-(a:ℝ)/q|) by fun_prop).measurable
          measurable_const
      convert hL using 1
      ext t
      exact ⟨fun h => h.2.2.2.2,fun h => ⟨h₁,h₂,h₃,h₄,h⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨h₁,h₂,h₃,h₄,_⟩
      exact H ⟨h₁,h₂,h₃,h₄⟩
  have hRow (n p : ℕ) : Continuous (R n p) := by
    dsimp [R,E]
    fun_prop
  have hSig (n : ℕ) : Continuous (fun t : ℝ => E (-(n:ℝ)*t)) := by unfold E; fun_prop
  have hInt (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
      IntervalIntegrable (s.indicator (fun t => f t*E (-(n:ℝ)*t))) volume 0 1 := by
    have z : IntervalIntegrable (fun t => f t*E (-(n:ℝ)*t)) volume 0 1 :=
      (hf.mul (hSig n)).intervalIntegrable _ _
    exact ⟨z.1.indicator hs,z.2.indicator hs⟩
  have hAdd (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (f g : ℝ → ℂ)
      (hf : Continuous f) (hg : Continuous g) :
      J s n (fun t => f t+g t) = J s n f+J s n g := by
    unfold J
    rw [← intervalIntegral.integral_add (hInt s hs n f hf) (hInt s hs n g hg)]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t∈s <;> simp [ht,add_mul]
  have hSum (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
      J s n (D n) = ∑ p ∈ F n, J s n (fun t => R n p t*R n p t) := by
    unfold J
    rw [← intervalIntegral.integral_finsetSum
      (fun p _ => hInt s hs n (fun t => R n p t*R n p t) ((hRow n p).mul (hRow n p)))]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t∈s <;> simp [D,ht,Finset.sum_mul]
  have hSplit (n : ℕ) (hn : 1≤n) :
      C (W n)ᶜ n (P n) =
        J (W n)ᶜ n (D n)+J (W n)ᶜ n (fun t => T n t*T n t-D n t) := by
    have hT : Continuous (T n) := continuous_finsetSum _ (fun p _ => hRow n p)
    have hD : Continuous (D n) := continuous_finsetSum _ (fun p _ => (hRow n p).mul (hRow n p))
    have hG := (hT.mul hT).sub hD
    have hF : (fun t => S n (A n (P n)) t*S n (A n (P n)) t) =
        fun t => D n t + (T n t*T n t-D n t) := by
      funext t
      rw [hPackets n hn t]
      ring
    unfold C
    rw [hF]
    exact hAdd _ (hW n).compl n (D n) (fun t => T n t*T n t-D n t) hD
      (hT.mul hT |>.sub hD)
  intro δ hδ
  have hp : 0 < δ/3 := by positivity
  obtain ⟨N₁,h₁⟩ := hTrim (δ/3) hp
  obtain ⟨N₂,h₂⟩ := hSame (δ/3) hp
  obtain ⟨N₃,h₃⟩ := hOther (δ/3) hp
  refine ⟨max N₁ (max N₂ (max N₃ 1)),?_⟩
  intro n hn he
  have h₁' := h₁ n ((le_max_left _ _).trans hn) _ (hW n).compl
  have h₂' := h₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h₃' := h₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))) he
  have hn1 : 1≤n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hR₁ : -((δ/3)*(n:ℝ)) ≤ (C (W n)ᶜ n ArithmeticFunction.vonMangoldt - C (W n)ᶜ n (P n)).re :=
    (neg_le_neg ((Complex.abs_re_le_norm _).trans h₁')).trans (neg_abs_le _)
  rw [← hSum n _ (hW n).compl] at h₂'
  have hR₂ : -((δ/3)*(n:ℝ)) ≤ (J (W n)ᶜ n (D n)).re :=
    (neg_le_neg ((Complex.abs_re_le_norm _).trans h₂')).trans (neg_abs_le _)
  rw [Complex.sub_re,hSplit n hn1,Complex.add_re] at hR₁
  linarith only [hR₁,hR₂,h₃']

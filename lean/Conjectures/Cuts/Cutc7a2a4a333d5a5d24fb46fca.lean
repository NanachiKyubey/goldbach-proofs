import Mathlib
import Conjectures.Goldbach.CircleCoefficient

open MeasureTheory Set

-- child 1 en: On D*, the actual fixed-105 major-arc real integral exceeds the signed Moebius model by at most 33n/20.
-- child 1 zh: 对 D* 的每个 n，实际 105 主弧积分实部至多比带符号的莫比乌斯模型高 33n/20。
-- child 2 en: On D*, the log-weighted ordered prime-pair count is at least the same explicit signed model minus 3n/20.
-- child 2 zh: 对 D* 的每个 n，有序素数对的对数加权和至少等于同一显式带符号模型减去 3n/20。
theorem Conjectures.Cuts.Cutc7a2a4a333d5a5d24fb46fca
    (hu : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (α : ℝ) => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*E ((k:ℝ)*α); let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))};
      let T := fun (n : ℕ) =>
      ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        let h := (105:ℝ) / ((q:ℝ) * (n:ℝ))
        (intervalIntegral (fun β : ℝ =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) *
           (∑ k ∈ Finset.Icc 1 n, E ((k:ℝ)*β)))^2 * E (-(n:ℝ)*((a:ℝ)/q + β)))
          (-h) h MeasureTheory.volume).re;
      ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n → (n : ℝ) < Real.exp (Real.exp (19/5)) →
      (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 ∩ arcs n))
        (fun t => (S n t)^2 * E (-(n:ℝ)*t))).re ≤ T n + (33/20:ℝ)*n)
    (hl : let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
      let T := fun (n : ℕ) =>
      ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        let h := (105:ℝ) / ((q:ℝ) * (n:ℝ))
        (intervalIntegral (fun β : ℝ =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) *
           (∑ k ∈ Finset.Icc 1 n, E ((k:ℝ)*β)))^2 * E (-(n:ℝ)*((a:ℝ)/q + β)))
          (-h) h MeasureTheory.volume).re;
      ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n → (n : ℝ) < Real.exp (Real.exp (19/5)) →
      T n - (3/20:ℝ)*n ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k => Nat.Prime k ∧ Nat.Prime (n-k)),
        Real.log (k:ℝ) * Real.log ((n-k:ℕ):ℝ)) :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (α : ℝ) => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*E ((k:ℝ)*α); let arcs := fun (n : ℕ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤105/((q:ℝ)*(n:ℝ))}; ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) → -(9/5:ℝ)*(n:ℝ) ≤ (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 \ arcs n)) (fun t => (S n t)^2*E (-(n:ℝ)*t))).re) := by
  intro E S arcs n hn hd hx
  let F := fun (m : ℕ) (t : ℝ) => (S m t)^2 * E (-(m:ℝ)*t)
  let conv := fun (m : ℕ) => ∑ k ∈ Finset.range (m+1),
    ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
  have hm : MeasurableSet (arcs n) := by
    dsimp only [arcs]
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    apply MeasurableSet.iUnion
    intro z
    by_cases h : 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hm : MeasurableSet {t : ℝ | |t - ((a : ℝ) / q + (z : ℝ))| ≤ 105 / ((q : ℝ) * n)} :=
        measurableSet_le
          (show Continuous (fun t : ℝ => |t - ((a : ℝ) / q + (z : ℝ))|) by fun_prop).measurable
          measurable_const
      convert hm using 1
      ext t
      exact ⟨fun ht => ht.2.2.2.2, fun ht => ⟨h₁, h₂, h₃, h₄, ht⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h₁, h₂, h₃, h₄, _⟩
      exact h ⟨h₁, h₂, h₃, h₄⟩
  have hall : (∫ t in Set.Icc (0 : ℝ) 1, F n t) = (conv n : ℂ) := by
    have hset : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hcoeff := Conjectures.Goldbach.CircleCoefficient n ArithmeticFunction.vonMangoldt
    change (∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range (n+1),
      (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ)*t))^2 * E (-(n : ℝ)*t)) = (conv n : ℂ) at hcoeff
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [hset, F, S] using hcoeff
  have hf : Continuous (F n) := by dsimp only [F, S, E]; fun_prop
  have hdiff : Set.Icc (0 : ℝ) 1 \ arcs n = Set.Icc (0 : ℝ) 1 \ (Set.Icc 0 1 ∩ arcs n) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hsplit : (∫ t in Set.Icc (0 : ℝ) 1 \ arcs n, F n t).re =
      conv n - (∫ t in Set.Icc (0 : ℝ) 1 ∩ arcs n, F n t).re := by
    rw [hdiff, setIntegral_sdiff (measurableSet_Icc.inter hm)
      hf.continuousOn.integrableOn_Icc Set.inter_subset_left, hall]
    rfl
  have hsubset : (∑ k ∈ (Finset.range (n+1)).filter (fun k => Nat.Prime k ∧ Nat.Prime (n-k)),
        Real.log (k:ℝ) * Real.log ((n-k:ℕ):ℝ)) ≤ conv n := by
    let primes := (Finset.range (n+1)).filter (fun k => Nat.Prime k ∧ Nat.Prime (n-k))
    calc
      _ = ∑ k ∈ primes, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp hk).2
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hq]
      _ ≤ conv n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  have ha := hu n hn hd hx
  have hb := hl n hn hd hx
  let T := fun (n : ℕ) =>
      ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        let h := (105:ℝ) / ((q:ℝ) * (n:ℝ))
        (intervalIntegral (fun β : ℝ =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) *
           (∑ k ∈ Finset.Icc 1 n, E ((k:ℝ)*β)))^2 * E (-(n:ℝ)*((a:ℝ)/q + β)))
          (-h) h MeasureTheory.volume).re
  change (∫ t in Set.Icc (0 : ℝ) 1 ∩ arcs n, F n t).re ≤ T n + (33/20:ℝ)*n at ha
  change T n - (3/20:ℝ)*n ≤ _ at hb
  change -(9/5:ℝ)*n ≤ (∫ t in Set.Icc (0 : ℝ) 1 \ arcs n, F n t).re
  rw [hsplit]
  linarith only [ha, hb.trans hsubset]

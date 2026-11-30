import Mathlib

open MeasureTheory
open scoped BigOperators

-- child 1 zh: 在原共振次弧上，完整素数对数谱的平方能量最终对每个偶数 n 不超过 n/800。
-- child 1 en: On the original resonant minor arcs, the full prime-log spectrum eventually has squared energy at most n/800 for every even n.
-- child 2 zh: 高次素数幂余项的全圆平方能量最终对每个自然数 n 不超过 n/96000。
-- child 2 en: The higher-prime-power remainder eventually has full-circle squared energy at most n/96000 for every natural n.

theorem Conjectures.Cuts.Cutb520d4917f5ecfb834ffcd8e
    (hprime : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let B := fun n : ℕ => {t : ℝ | (¬ ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))) ∧ (1:ℝ)/2 < (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ)}; ∃ N : ℕ, ∀ n ≥ N, Even n → intervalIntegral ((B n).indicator (fun t => ‖∑ k ∈ Finset.range (n+1), (((if Nat.Prime k then Real.log (k:ℝ) else 0):ℝ):ℂ)*E ((k:ℝ)*t)‖^2)) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/800))
    (htail : (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let r := fun k : ℕ => ArithmeticFunction.vonMangoldt k - w k; ∃ N : ℕ, ∀ n ≥ N, intervalIntegral (fun t => ‖S n r t‖^2) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/96000)) :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let m := fun (s : Set ℝ) (f : ℝ → ℝ) => intervalIntegral (s.indicator f) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → m (B n) (fun t => ‖S n (fun k => ArithmeticFunction.vonMangoldt k) t‖^2) ≤ (n:ℝ)/640) := by
  intro E S Q arcs L K B m
  have norm_add_sq_budget (z w : ℂ) :
      ‖z + w‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖z‖ ^ 2 + 6 * ‖w‖ ^ 2 := by
    calc
      ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
        gcongr
        exact norm_add_le z w
      _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - 5 * ‖w‖)]
  have masked_sq_integrable (A : Set ℝ) (hA : MeasurableSet A)
      (F : ℝ → ℂ) (hF : Continuous F) :
      IntervalIntegrable (A.indicator (fun t => ‖F t‖ ^ 2)) volume 0 1 := by
    have h : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume (0 : ℝ) 1 :=
      (hF.norm.pow 2).intervalIntegrable (0 : ℝ) 1
    exact ⟨h.1.indicator hA, h.2.indicator hA⟩
  have energy_budget (A : Set ℝ) (hA : MeasurableSet A)
      (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
      (∫ t in (0 : ℝ)..1, A.indicator (fun u => ‖F u + G u‖ ^ 2) t) ≤
        (6 / 5 : ℝ) * (∫ t in (0 : ℝ)..1, A.indicator (fun u => ‖F u‖ ^ 2) t) +
          6 * (∫ t in (0 : ℝ)..1, ‖G t‖ ^ 2) := by
    have hFG := masked_sq_integrable A hA (fun t => F t + G t) (hF.add hG)
    have hFI := masked_sq_integrable A hA F hF
    have hGI : IntervalIntegrable (fun t => ‖G t‖ ^ 2) volume (0 : ℝ) 1 :=
      (hG.norm.pow 2).intervalIntegrable (0 : ℝ) 1
    calc
      _ ≤ ∫ t in (0 : ℝ)..1,
          (6 / 5 : ℝ) * A.indicator (fun u => ‖F u‖ ^ 2) t + 6 * ‖G t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on zero_le_one hFG
          ((hFI.const_mul (6 / 5 : ℝ)).add (hGI.const_mul 6))
        intro t ht
        by_cases htA : t ∈ A
        · simp only [Set.indicator_of_mem htA]
          exact norm_add_sq_budget (F t) (G t)
        · simp only [Set.indicator_of_notMem htA]
          positivity
      _ = _ := by
        rw [intervalIntegral.integral_add (hFI.const_mul (6 / 5 : ℝ)) (hGI.const_mul 6),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let r : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k - w k
  change (∃ N : ℕ, ∀ n ≥ N, Even n →
    m (B n) (fun t => ‖S n w t‖ ^ 2) ≤ (n : ℝ) / 800) at hprime
  change (∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0 : ℝ)..1, ‖S n r t‖ ^ 2) ≤ (n : ℝ) / 96000) at htail
  obtain ⟨Np, hp⟩ := hprime
  obtain ⟨Nr, hr⟩ := htail
  refine ⟨max Np Nr, ?_⟩
  intro n hn he
  have harcs : MeasurableSet (arcs n) := by
    dsimp only [arcs]
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases h : 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hmeas : MeasurableSet {t : ℝ |
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} :=
        measurableSet_le
          (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
          measurable_const
      convert hmeas using 1
      ext t
      exact ⟨fun ht => ht.2.2.2.2, fun ht => ⟨h₁, h₂, h₃, h₄, ht⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h₁, h₂, h₃, h₄, _⟩
      exact h ⟨h₁, h₂, h₃, h₄⟩
  have hK : Continuous (K n) := by dsimp [K]; fun_prop
  have hB : MeasurableSet (B n) :=
    harcs.compl.inter (isOpen_lt
      (show Continuous (fun _ : ℝ => (1 : ℝ) / 2) from continuous_const) hK).measurableSet
  have hw : Continuous (S n w) := by dsimp [S, E]; fun_prop
  have hrc : Continuous (S n r) := by dsimp [S, E]; fun_prop
  have hsplit (t : ℝ) :
      S n (fun k => ArithmeticFunction.vonMangoldt k) t = S n w t + S n r t := by
    dsimp only [S, r]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  have hfunctions :
      (fun t => ‖S n (fun k => ArithmeticFunction.vonMangoldt k) t‖ ^ 2) =
        (fun t => ‖S n w t + S n r t‖ ^ 2) := by
    funext t
    rw [hsplit]
  change (∫ t in (0 : ℝ)..1,
    (B n).indicator (fun u => ‖S n (fun k => ArithmeticFunction.vonMangoldt k) u‖ ^ 2) t) ≤ _
  rw [hfunctions]
  calc
    _ ≤ (6 / 5 : ℝ) * (∫ t in (0 : ℝ)..1,
          (B n).indicator (fun u => ‖S n w u‖ ^ 2) t) +
        6 * (∫ t in (0 : ℝ)..1, ‖S n r t‖ ^ 2) :=
      energy_budget (B n) hB
        (S n w) (S n r) hw hrc
    _ ≤ (6 / 5 : ℝ) * ((n : ℝ) / 800) + 6 * ((n : ℝ) / 96000) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hp n (le_trans (le_max_left _ _) hn) he) (by norm_num))
        (mul_le_mul_of_nonneg_left (hr n (le_trans (le_max_right _ _) hn)) (by norm_num))
    _ = (n : ℝ) / 640 := by ring

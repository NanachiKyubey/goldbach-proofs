import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

-- child 1 en: Bound the measure of each dyadic superlevel set near rationals with denominator at most the square root of M, after scaling the frequency by the leading coefficient.
-- child 1 zh: 在首项系数缩放后的频率靠近分母不超过 M 平方根的有理数时，控制各倍增高度的超水平集测度。
-- child 2 en: Give the same weak eighth-moment estimate on the complementary minor arcs, uniformly for arbitrary supports and dyadic heights.
-- child 2 zh: 在互补的次弧上，对任意支撑和倍增高度证明同一弱八阶矩估计。

theorem Conjectures.Cuts.Cut0dc66aa3c1392a9de055ee90
    (hNear : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
      let arc := {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
        |(q:ℝ) * (P.leadingCoeff:ℝ) * t - a| ≤ (M.sqrt:ℝ)/(M:ℝ)^P.natDegree}
      ∀ j : ℕ, ((2:ℝ)^j)^8 * (volume.restrict (Set.Ioc (0:ℝ) 1)).real
        ({t : ℝ | (2:ℝ)^j ≤ ‖K t‖} ∩ arc) ≤
        C*(M:ℝ)^δ*(A.card:ℝ)^(if P.natDegree = 3 then (5:ℕ) else 4))
    (hFar : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
      let arc := {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
        |(q:ℝ) * (P.leadingCoeff:ℝ) * t - a| ≤ (M.sqrt:ℝ)/(M:ℝ)^P.natDegree}
      ∀ j : ℕ, ((2:ℝ)^j)^8 * (volume.restrict (Set.Ioc (0:ℝ) 1)).real
        ({t : ℝ | (2:ℝ)^j ≤ ‖K t‖} \ arc) ≤
        C*(M:ℝ)^δ*(A.card:ℝ)^(if P.natDegree = 3 then (5:ℕ) else 4)) : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
    intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤ C * (M : ℝ)^ε * (A.card : ℝ)^(if P.natDegree = 3 then (5 : ℕ) else 4)) := by
  classical
  intro P hP ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  obtain ⟨U, hU, nearBound⟩ := hNear P hP d hd
  obtain ⟨V, hV, farBound⟩ := hFar P hP d hd
  let D := 1 + 1 / (d * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 + 256 * D * (U+V), by positivity, ?_⟩
  intro M hM A hA K
  by_cases hEmpty : A = ∅
  · subst A
    simp [K]
  have hZ : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  let p : ℕ := if P.natDegree = 3 then 5 else 4
  let Z : ℝ := (A.card : ℝ)^p
  have hZ1 : 1 ≤ Z := one_le_pow₀ hZ
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let arc := {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ M.sqrt ∧ ∃ a : ℤ,
    |(q:ℝ) * (P.leadingCoeff:ℝ) * t - a| ≤ (M.sqrt:ℝ)/(M:ℝ)^P.natDegree}
  let H := fun j : ℕ => {t : ℝ | (2:ℝ)^j ≤ ‖K t‖}
  let b := fun j : ℕ => ((2:ℝ)^j)^8
  let J := Nat.log 2 M + 1
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hMpos : (0:ℝ) < M := by linarith
  have hmPow : 1 ≤ (M:ℝ)^d := Real.one_le_rpow hMr hd.le
  have hmSum : (M:ℝ)^d * (M:ℝ)^d = (M:ℝ)^ε := by
    rw [← Real.rpow_add hMpos, show d+d=ε by dsimp [d]; ring]
  have hJ : (J : ℝ) ≤ D*(M:ℝ)^d := by
    have hn := Real.natLog_le_logb M 2
    change (Nat.log 2 M : ℝ) ≤ Real.log (M:ℝ) / Real.log 2 at hn
    have hz := Real.log_le_rpow_div hMpos.le hd
    have h := hn.trans (div_le_div_of_nonneg_right hz hlog.le)
    dsimp [D,J]
    push_cast
    rw [show (M:ℝ)^d/d/Real.log 2 = 1/(d*Real.log 2)*(M:ℝ)^d by ring] at h
    linarith
  have normCap (t : ℝ) : ‖K t‖ ≤ (M:ℝ) := by
    have c : A.card ≤ M := (Finset.card_le_card hA).trans (by simp)
    refine (norm_sum_le ..).trans ?_
    calc
      _ = (A.card:ℝ) := by
        have unit (n : ℕ) : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((P.eval (n:ℤ) : ℤ):ℂ) * (t:ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re,Complex.mul_im]
        simp only [unit, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by exact_mod_cast c
  have cont : Continuous K := by dsimp [K]; fun_prop
  have hm (j : ℕ) : MeasurableSet (H j) := isClosed_le continuous_const cont.norm |>.measurableSet
  have tail (j : ℕ) : b j * μ.real (H j) ≤ (U+V)*(M:ℝ)^d*Z := by
    have hl := nearBound M hM A hA j
    have hr := farBound M hM A hA j
    change b j * μ.real (H j ∩ arc) ≤ U*(M:ℝ)^d*Z at hl
    change b j * μ.real (H j \ arc) ≤ V*(M:ℝ)^d*Z at hr
    have split : (H j ∩ arc) ∪ (H j \ arc) = H j := by ext; simp
    have hu := measureReal_union_le (μ := μ) (H j ∩ arc) (H j \ arc)
    rw [split] at hu
    have hb : 0 ≤ b j := by dsimp [b]; positivity
    calc
      _ ≤ b j * (μ.real (H j ∩ arc) + μ.real (H j \ arc)) := mul_le_mul_of_nonneg_left hu hb
      _ ≤ _ := by linarith only [hl,hr]
  let band := fun (j : ℕ) => (H j).indicator (fun _ => 256 * b j)
  have bandInt (j : ℕ) : Integrable (band j) μ := (integrable_const _).indicator (hm j)
  have bandPos (j : ℕ) (t : ℝ) : 0 ≤ band j t := by
    apply Set.indicator_nonneg
    intro t ht
    dsimp [b]
    positivity
  have dom (t : ℝ) : ‖K t‖^8 ≤ Z + ∑ j ∈ Finset.range J, band j t := by
    have hsum := Finset.sum_nonneg (s:=Finset.range J) (fun j _ => bandPos j t)
    by_cases ht : ‖K t‖ < 1
    · have hsmall := pow_le_pow_left₀ (norm_nonneg (K t)) ht.le 8
      norm_num at hsmall
      linarith
    let k := ⌊‖K t‖⌋₊
    let j := Nat.log 2 k
    have hk : 1 ≤ k := (Nat.le_floor_iff (norm_nonneg _)).mpr (by simpa using le_of_not_gt ht)
    have hkm : k ≤ M := Nat.floor_le_of_le (normCap t)
    have hj : j ∈ Finset.range J := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hkm))
    have hpow : (2:ℝ)^j ≤ ‖K t‖ := by
      exact (show (2:ℝ)^j ≤ (k:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)).trans
        (Nat.floor_le (norm_nonneg _))
    have upper : ‖K t‖ ≤ 2*(2:ℝ)^j := by
      have hk' := Nat.lt_pow_succ_log_self (by decide : 1<2) k
      have hcast : (k:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast hk'
      rw [pow_succ] at hcast
      linarith [Nat.lt_floor_add_one ‖K t‖]
    have hb := pow_le_pow_left₀ (norm_nonneg _) upper 8
    have hs := Finset.single_le_sum (fun i _ => bandPos i t) hj
    have hh : t ∈ H j := hpow
    change (H j).indicator (fun _ => 256*b j) t ≤ _ at hs
    rw [Set.indicator_of_mem hh] at hs
    dsimp [b] at hs
    rw [mul_pow] at hb
    norm_num at hb
    linarith
  have boundInt (j : ℕ) : ∫ t, band j t ∂μ ≤ 256*((U+V)*(M:ℝ)^d*Z) := by
    rw [show (∫ t, band j t ∂μ) = μ.real (H j) * (256*b j) by
      simpa only [band, smul_eq_mul] using integral_indicator_const (μ:=μ) (256*b j) (hm j)]
    linarith only [tail j]
  have hμ : μ.real Set.univ = 1 := by
    simp [μ, measureReal_def, Real.volume_Ioc]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  change (∫ t, ‖K t‖^8 ∂μ) ≤ (1+256*D*(U+V))*(M:ℝ)^ε*Z
  calc
    _ ≤ (∫ t, Z + ∑ j ∈ Finset.range J, band j t ∂μ) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) _)
        ((integrable_const _).add (integrable_finsetSum _ fun j _ => bandInt j))
      exact Filter.Eventually.of_forall dom
    _ = Z + ∑ j ∈ Finset.range J, ∫ t, band j t ∂μ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => bandInt j),
        integral_finsetSum _ fun j _ => bandInt j, integral_const, hμ, one_smul]
    _ ≤ Z + (J:ℝ) * (256*((U+V)*(M:ℝ)^d*Z)) := by
      apply add_le_add_right
      simpa using Finset.sum_le_sum (s:=Finset.range J) (fun j _ => boundInt j)
    _ ≤ Z + (D*(M:ℝ)^d) * (256*((U+V)*(M:ℝ)^d*Z)) := by
      gcongr
    _ = Z + 256*D*(U+V)*(M:ℝ)^ε*Z := by rw [← hmSum]; ring
    _ ≤ _ := by
      have hε1 := Real.one_le_rpow hMr hε.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hε1) (show 0 ≤ Z by linarith)]

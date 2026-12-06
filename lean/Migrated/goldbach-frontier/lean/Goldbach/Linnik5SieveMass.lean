import Goldbach.Linnik5SieveMassAuxEuler
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Module 5M · `Linnik5SieveMass`: the dimension-one sieve mass

* `lk5_mass_lower_of : lk5_mass_lower`. With the residual `b = h * (μ/n)` of
  `Linnik5SieveMassAuxResidual`, `Σ_{d ≤ t} h(d) = Σ_{d ≤ t} b(d) · harmonic ⌊t/d⌋`. Since
  `Σ |b| < ∞` and `harmonic ⌊t/d⌋ / log t → 1` for each fixed `d`, Tannery's theorem gives
  `Σ_{d ≤ t} h(d) / log t → Σ b = 1/(2 C₂)` (`Linnik5SieveMassAuxEuler`).
* `lk5_mass_split_of : lk5_mass_split`. The coprime split `d = gcd(d,h) · (d / gcd(d,h))`
  of `Linnik5SieveMassAuxSplit`, with `localMass h = shiftFactor h` from `lk_arithmetic_of`.

Both theorems take no hypotheses: the K = 4 inputs `lk_twin` and `lk_arithmetic` are discharged
by the proved `lk_twin_of` and `lk_arithmetic_of`.
-/

namespace Goldbach.Lk5M

open ArithmeticFunction Filter Finset Goldbach.Linnik
open scoped Classical Topology

noncomputable section

lemma mass_convolution (Q : ℕ) :
    (∑ n ∈ Icc 1 Q, hWeight n) = ∑ d ∈ Icc 1 Q, residual d * (harmonic (Q / d) : ℝ) := by
  calc
    (∑ n ∈ Icc 1 Q, hWeight n) = ∑ n ∈ Icc 1 Q, ∑ p ∈ n.divisorsAntidiagonal,
        residual p.1 * harmonicTerm p.2 :=
      sum_congr rfl fun n _ => congrArg (fun a : ArithmeticFunction ℝ => a n)
        residual_mul_harmonic.symm
    _ = ∑ d ∈ Icc 1 Q, ∑ m ∈ Icc 1 (Q / d), residual d * harmonicTerm m := by
      rw [sum_sigma' (Icc 1 Q) Nat.divisorsAntidiagonal (fun _ p => residual p.1 * harmonicTerm p.2),
        sum_sigma' (Icc 1 Q) (fun d => Icc 1 (Q / d)) (fun d m => residual d * harmonicTerm m)]
      refine sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, d, m⟩ ha
        obtain ⟨hn, hdm⟩ := mem_sigma.mp ha
        obtain ⟨hprod, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
        change d * m = n at hprod
        change n ≠ 0 at hn₀
        change n ∈ Icc 1 Q at hn
        subst n
        obtain ⟨hn₁, hnQ⟩ := mem_Icc.mp hn
        have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn₀)
        have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn₀)
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.le_of_dvd hn₁ (dvd_mul_right _ _)).trans hnQ⟩,
          mem_Icc.mpr ⟨hm, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hnQ)⟩⟩
      · rintro ⟨n, d, m⟩ ha ⟨n', d', m'⟩ ha' he
        have h := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
        have h' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha').2).1
        change d * m = n at h
        change d' * m' = n' at h'
        have hd : d = d' := congrArg Sigma.fst he
        have hm : m = m' := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
        subst d' m' n n'
        rfl
      · rintro ⟨d, m⟩ ha
        obtain ⟨hd, hm⟩ := mem_sigma.mp ha
        obtain ⟨hd₀, _⟩ := mem_Icc.mp hd
        obtain ⟨hm₀, hmQ⟩ := mem_Icc.mp hm
        have hprod : 0 < d * m := Nat.mul_pos hd₀ hm₀
        refine ⟨⟨d * m, d, m⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod, ?_⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩⟩, rfl⟩
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp hmQ
      · intros
        rfl
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, harmonic_eq_sum_Icc]
      push_cast
      rfl

lemma harmonic_div_le (Q d : ℕ) :
    (harmonic (Q / d) : ℝ) ≤ 1 + Real.log Q := by
  calc
    _ ≤ (harmonic Q : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩)
        (fun _ _ _ => by positivity)
    _ ≤ _ := harmonic_le_one_add_log _

lemma harmonic_div_tendsto {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun Q : ℕ => (harmonic (Q / d) : ℝ) / Real.log Q) atTop (𝓝 1) := by
  have hlog : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim (c : ℝ) : Tendsto (fun Q : ℕ => 1 + c / Real.log Q) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := c)).div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-Real.log d)) (hlim 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with Q hQ
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
    have hQ₀ : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hdiv : (Q : ℝ) / d ≤ ((Q / d + 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ hd₀).mpr
      have h := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mp
        (Nat.lt_succ_self (Q / d))
      exact_mod_cast h.le
    have hlower : Real.log Q - Real.log d ≤ (harmonic (Q / d) : ℝ) := by
      rw [← Real.log_div hQ₀ hd₀.ne']
      exact (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hd₀) hdiv).trans
        (log_add_one_le_harmonic _)
    calc
      _ = (Real.log Q - Real.log d) / Real.log Q := by
        rw [sub_div, div_self hlogQ.ne', neg_div, sub_eq_add_neg]
      _ ≤ _ := (div_le_div_iff_of_pos_right hlogQ).mpr hlower
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with Q hQ
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
    calc
      _ ≤ (Real.log Q + 1) / Real.log Q :=
        (div_le_div_iff_of_pos_right hlogQ).mpr (by linarith [harmonic_div_le Q d])
      _ = _ := by rw [add_div, div_self hlogQ.ne']

/-- `Σ_{d ≤ t} h(d) / log t → 1/(2 C₂)`. -/
lemma mass_div_log :
    Tendsto (fun Q : ℕ => (∑ n ∈ Icc 1 Q, hWeight n) / Real.log Q) atTop
      (𝓝 (1 / (2 * C₂))) := by
  have hpoint (d : ℕ) : Tendsto
      (fun Q : ℕ => residual d * ((harmonic (Q / d) : ℝ) / Real.log Q))
      atTop (𝓝 (residual d)) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simpa using (harmonic_div_tendsto hd).const_mul (residual d)
  have hlog : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_tsum_of_dominated_convergence (residual_summable_norm.mul_right 2) hpoint
    (show ∀ᶠ Q : ℕ in atTop, ∀ d, ‖residual d *
        ((harmonic (Q / d) : ℝ) / Real.log Q)‖ ≤ ‖residual d‖ * 2 by
      filter_upwards [hlog.eventually_ge_atTop 1] with Q hQ
      intro d
      have hh : 0 ≤ (harmonic (Q / d) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        exact sum_nonneg fun _ _ => by positivity
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hh (by linarith))]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (div_le_iff₀ (show 0 < Real.log Q by linarith)).mpr (by linarith [harmonic_div_le Q d]))
  rw [residual_tsum] at ht
  apply ht.congr
  intro Q
  rw [tsum_eq_sum (s := Icc 1 Q)]
  · rw [mass_convolution, sum_div]
    exact sum_congr rfl fun _ _ => by rw [mul_div_assoc]
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd₀
    · simp
    have hQd : Q < d := by
      by_contra! h
      exact hd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd₀, h⟩)
    simp [Nat.div_eq_of_lt hQd]

end
end Goldbach.Lk5M

namespace Goldbach

open Filter Finset Linnik Linnik5
open scoped Topology

/-- Module 5M, first interface: `(1 - ε) log t ≤ 2 C₂ Σ_{d ≤ t} h(d)` for all large `t`. -/
theorem lk5_mass_lower_of : lk5_mass_lower := by
  intro ε hε
  have hC : 0 < C₂ := by
    have := lk_twin_of.2.1
    linarith
  have hlt : (1 - ε) / (2 * C₂) < 1 / (2 * C₂) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  filter_upwards [Lk5M.mass_div_log.eventually (lt_mem_nhds hlt), eventually_ge_atTop 2]
    with t ht ht2
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht2)
  rw [div_lt_div_iff₀ (by positivity) hlog] at ht
  linarith

/-- Module 5M, second interface: the coprime split `Σ_{d ≤ z} h(d) ≤ shiftFactor h · H_h(z)`,
with `localMass h = shiftFactor h` from the proved `lk_arithmetic_of`. -/
theorem lk5_mass_split_of : lk5_mass_split := by
  intro h z hh he
  rw [← lk_arithmetic_of.1 h hh he]
  exact Lk5M.mass_split_localMass h z hh

end Goldbach

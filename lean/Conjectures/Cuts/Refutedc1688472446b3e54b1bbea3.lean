import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.FrontierSkirtPolylogModuli
import Conjectures.Goldbach.ShortProgressionsMeanTheta
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.FiniteMajorPhaseReducedParseval
import Mathlib
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

section Goldbach5eaCompatibleCharacterEstimate

/-!
The low-height input uses Vta.V10u, V1bf and V1n2 from
FrontierSkirtPolylogModuli and the published FrontierNoSiegelZero from OpenAI
Math and Joseph M. Reilly. The Mellin window comes from BinaryShiftExceptionUnion
at the revision cited below. These modules' original attribution and licenses apply.
-/

namespace GoldbachPrimitiveBoundedGap

open OAI.Ostmann

/-- Bounded-height zero classification and the quadratic Dirichlet zero gap give a
uniform bound for the real part of each zero of a primitive nonprincipal character. -/
theorem primitive_low_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ), 2 ≤ T →
      ∀ (ψ : PrimitiveComplexCharacter) (z : ℂ), 0 < z.re → z.re < 1 →
        |z.im| ≤ T → ψ.L z = 0 →
        z.re ≤ 1 - c / Real.log (2 * (ψ.modulus : ℝ) * T) := by
  obtain ⟨cClass, hClassPos, hClass⟩ := Vta.V10u
  obtain ⟨cReal, hRealPos, hReal⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  refine ⟨min cClass cReal, lt_min hClassPos hRealPos, ?_⟩
  intro T hT ψ z hzPos hzLt hzHeight hzZero
  have hq : (1 : ℝ) ≤ (ψ.modulus : ℝ) := by exact_mod_cast ψ.positive
  have hscale : (ψ.modulus : ℝ) + 2 ≤ 2 * (ψ.modulus : ℝ) * T := by
    have h := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * (ψ.modulus : ℝ))
    nlinarith only [hq, h]
  have hlog : Real.log ((ψ.modulus : ℝ) + 2) ≤ Real.log (2 * (ψ.modulus : ℝ) * T) :=
    Real.log_le_log (by positivity) hscale
  have hsmallPos : 0 < Real.log ((ψ.modulus : ℝ) + 2) :=
    Real.log_pos (by linarith)
  have hlargePos : 0 < Real.log (2 * (ψ.modulus : ℝ) * T) := hsmallPos.trans_le hlog
  by_contra! hnear
  have hclassNear : 1 - cClass / Real.log (2 * (ψ.modulus : ℝ) * T) ≤ z.re := by
    have h := div_le_div_of_nonneg_right (min_le_left cClass cReal) hlargePos.le
    linarith only [h, hnear]
  obtain ⟨i, hi⟩ := V1bf ψ z (show z ∈ V17 ψ from ⟨hzPos, hzLt, hzZero⟩)
  obtain ⟨e, hmod, hbeta, _⟩ :=
    hClass ψ.modulus ψ.positive T hT ψ le_rfl i
      (by simpa only [hi] using hzHeight) (by simpa only [hi] using hclassNear)
  have hgap : min cClass cReal / Real.log (2 * (ψ.modulus : ℝ) * T) ≤
      cReal / Real.log ((ψ.modulus : ℝ) + 2) := by
    exact (div_le_div_of_nonneg_right (min_le_right cClass cReal) hlargePos.le).trans
      (div_le_div_of_nonneg_left hRealPos.le hsmallPos hlog)
  let : NeZero e.modulus := ⟨Nat.ne_of_gt e.positive⟩
  have hquad : (e.character.ringHomComp Complex.ofRealHom) ^ 2 = 1 :=
    ((V1n2 e.character).comp Complex.ofRealHom).sq_eq_one
  have hrealNear : 1 - cReal / Real.log ((e.modulus : ℝ) + 2) < e.beta := by
    rw [hmod, hbeta, hi]
    linarith only [hnear, hgap]
  exact (hReal e.modulus _ e.beta hquad hrealNear e.beta_lt_one) e.zero

end GoldbachPrimitiveBoundedGap

/-!
The Euler-factor argument adapts changeLevel_nonzero from FrontierNoSiegelZero
to complex arguments of positive real part.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/FrontierNoSiegelZero.lean#L8875
-/

open Set Complex DirichletCharacter Goldbach GoldbachTwistedMellin

namespace GoldbachNearSkirt

theorem regularized_zero_iff_dirichlet_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ≠ 1) :
    regularizedL χ z = 0 ↔ χ.LFunction z = 0 := by
  by_cases hχ : χ = 1
  · subst χ
    simp [regularizedL, LFunctionTrivChar₁, Function.update_of_ne hz, sub_ne_zero.mpr hz]
  · simp [regularizedL, hχ]

theorem regularized_zero_re_lt_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : regularizedL χ z = 0) : z.re < 1 := by
  by_contra! h
  have hz' : z ≠ 1 := by
    rintro rfl
    exact regularizedL_ne_zero_at_one χ hz
  exact LFunction_ne_zero_of_one_le_re χ (Or.inr hz') h
    ((regularized_zero_iff_dirichlet_zero χ hz').mp hz)

theorem dirichlet_zero_of_changeLevel_zero {m q : ℕ} [NeZero m] [NeZero q]
    (hmq : m ∣ q) (χ : DirichletCharacter ℂ m)
    {z : ℂ} (hz : 0 < z.re) (hz' : z ≠ 1) (h : (changeLevel hmq χ).LFunction z = 0) :
    χ.LFunction z = 0 := by
  rw [LFunction_changeLevel hmq χ (Or.inr hz')] at h
  refine (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hs : ‖(p : ℂ) ^ (-z)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt)
      (by simpa using neg_lt_zero.mpr hz)
  have hl : ‖χ (p : ZMod m) * (p : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hs
  intro he
  rw [(sub_eq_zero.mp he).symm, norm_one] at hl
  exact (lt_irrefl _) hl

theorem primitive_dirichlet_zero_of_regularized_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re)
    (h : regularizedL χ z = 0) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction z = 0 := by
  have hlt := regularized_zero_re_lt_one χ h
  have hz' : z ≠ 1 := by rintro rfl; norm_num at hlt
  have hc := (regularized_zero_iff_dirichlet_zero χ hz').mp h
  have hc' : (changeLevel χ.conductor_dvd_level χ.primitiveCharacter).LFunction z = 0 := by
    rwa [changeLevel_primitiveCharacter]
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact dirichlet_zero_of_changeLevel_zero χ.conductor_dvd_level χ.primitiveCharacter hz hz' hc'

theorem fixed_character_bounded_height_zero_gap {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → |z.im| ≤ B →
      regularizedL χ z = 0 → z.re ≤ 1 - d := by
  let Z := boxZeros χ (1 / 2) 1 (-B) B
  have memZ (z : ℂ) (hr : 1 / 2 ≤ z.re) (hi : |z.im| ≤ B)
      (h : regularizedL χ z = 0) : z ∈ Z := by
    apply (mem_boxZeros χ _ _ _ _ z).mpr
    exact ⟨mem_reProdIm.mpr ⟨⟨hr, (regularized_zero_re_lt_one χ h).le⟩, abs_le.mp hi⟩, h⟩
  by_cases hZ : Z.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := Z.exists_max_image Complex.re hZ
    have hz₀zero := ((mem_boxZeros χ _ _ _ _ z₀).mp hz₀).2
    refine ⟨1 - z₀.re, sub_pos.mpr (regularized_zero_re_lt_one χ hz₀zero), ?_⟩
    intro z hr hi h
    simpa using hmax z (memZ z hr hi h)
  · exact ⟨1, zero_lt_one, fun z hr hi h => (hZ ⟨z, memZ z hr hi h⟩).elim⟩

theorem principal_bounded_height_zero_gap (B : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (q : ℕ) [NeZero q] (z : ℂ),
      1 / 2 ≤ z.re → |z.im| ≤ B →
      regularizedL (1 : DirichletCharacter ℂ q) z = 0 → z.re ≤ 1 - d := by
  obtain ⟨d, hd, gap⟩ := fixed_character_bounded_height_zero_gap
    (1 : DirichletCharacter ℂ 1) B
  refine ⟨d, hd, ?_⟩
  intro q _ z hr hi hz
  have hlt := regularized_zero_re_lt_one _ hz
  have hz' : z ≠ 1 := by rintro rfl; norm_num at hlt
  have hc := (regularized_zero_iff_dirichlet_zero _ hz').mp hz
  have hc' : (changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1)).LFunction z = 0 := by
    simpa only [changeLevel_one] using hc
  apply gap z hr hi
  exact (regularized_zero_iff_dirichlet_zero _ hz').mpr
    (dirichlet_zero_of_changeLevel_zero (one_dvd q) _ (by linarith) hz' hc')

end GoldbachNearSkirt

/-!
The large-height width is OAI.Vg.V1bc in the published
FrontierSkirtPolylogModuli, which also provides the packaged primitive
character Vm6 used at bounded height.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/FrontierSkirtPolylogModuli.lean#L30092
-/

open Complex DirichletCharacter Goldbach OAI.Vg

namespace GoldbachNearSkirt

private theorem log_height_ge_one (t : ℝ) : 1 ≤ V96 t := by
  unfold V96
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  linarith [Real.exp_one_lt_three, abs_nonneg t]

private theorem high_gap_width_anti {q : ℕ} [NeZero q] {t u : ℝ}
    (h : |t| ≤ |u|) {c : ℝ} (hc : 0 ≤ c) :
    c * V36 u / Vcw q u ≤ c * V36 t / Vcw q t := by
  have htu : V96 t ≤ V96 u := Real.log_le_log (by positivity) (by linarith)
  have hpos (x : ℝ) : 0 < V96 x := zero_lt_one.trans_le (log_height_ge_one x)
  have hnum : V36 u ≤ V36 t := by
    exact Real.rpow_le_rpow_of_nonpos (hpos t) htu (by norm_num)
  have hden : Vcw q t ≤ Vcw q u := by
    unfold Vcw
    exact add_le_add le_rfl (Real.log_le_log (hpos t) htu)
  have hdenpos (x : ℝ) : 0 < Vcw q x := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    unfold Vcw
    linarith [Real.log_nonneg hq, Real.log_nonneg (log_height_ge_one x)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc)
    (hdenpos u).le).trans
  exact div_le_div_of_nonneg_left (mul_nonneg hc (Real.rpow_nonneg (hpos t).le _))
    (hdenpos t) hden

set_option maxHeartbeats 500000 in
/-- A single gap works for every regularized zero in the specified height
range. The minimum keeps the three input regions explicit. -/
theorem regularized_rectangular_zero_gap_of_primitive_low_gap
    (primitiveLowGap : ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ), 2 ≤ T →
      ∀ (ψ : OAI.Ostmann.PrimitiveComplexCharacter) (z : ℂ), 0 < z.re → z.re < 1 →
        |z.im| ≤ T → ψ.L z = 0 → z.re ≤ 1 - c / Real.log (2 * (ψ.modulus : ℝ) * T)) :
    ∃ c d B : ℝ, 0 < c ∧ 0 < d ∧ 2 ≤ B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (H : ℝ) (z : ℂ),
        B ≤ H → 1 / 2 ≤ z.re → |z.im| ≤ H → regularizedL χ z = 0 →
        z.re ≤ 1 - min (c * V36 (2 * H) / Vcw q (2 * H))
          (min d (c / Real.log (2 * (q : ℝ) * B))) := by
  obtain ⟨c₁, C, T, hc₁, _, _, high⟩ := V1bc
  obtain ⟨c₂, hc₂, low⟩ := primitiveLowGap
  let B := max 2 T
  have hB : 2 ≤ B := le_max_left _ _
  obtain ⟨d, hd, principal⟩ := principal_bounded_height_zero_gap B
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, d, B, hc, hd, hB, ?_⟩
  intro q _ χ H z hBH hzr hH hz
  have hlt := regularized_zero_re_lt_one χ hz
  by_cases ht : T ≤ |z.im|
  · have hL : χ.LFunction z = 0 := (regularized_zero_iff_dirichlet_zero χ
      (by rintro rfl; norm_num at hlt)).mp hz
    have hupper : z.re ≤ 1 + V36 (2 * z.im) / 16 := by
      have hp : 0 ≤ V36 (2 * z.im) := Real.rpow_nonneg
        (zero_le_one.trans (log_height_ge_one _)) _
      linarith
    have hform : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      apply Complex.ext <;> simp
    have hsharp : z.re ≤ 1 - c₁ * V36 (2 * z.im) / Vcw q (2 * z.im) := by
      by_contra! hh
      apply (high q χ z.im z.re ht hh.le hupper).1
      rwa [hform]
    have habs : |2 * z.im| ≤ |2 * H| := by
      simpa [abs_mul, abs_of_nonneg (show 0 ≤ H by linarith)] using hH
    have hw := high_gap_width_anti (q := q) habs hc₁.le
    have hden : 0 < Vcw q (2 * H) := by
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      unfold Vcw
      linarith [Real.log_nonneg hq, Real.log_nonneg (log_height_ge_one (2 * H))]
    have hnum : 0 ≤ V36 (2 * H) :=
      Real.rpow_nonneg (zero_le_one.trans (log_height_ge_one _)) _
    have hle : c * V36 (2 * H) / Vcw q (2 * H) ≤
        c₁ * V36 (2 * H) / Vcw q (2 * H) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hnum) hden.le
    exact hsharp.trans (sub_le_sub_left
      ((min_le_left _ _).trans (hle.trans hw)) 1)
  · have hlow : |z.im| ≤ B := (le_of_not_ge ht).trans (le_max_right _ _)
    by_cases hχ : χ = 1
    · subst χ
      exact (principal q z hzr hlow hz).trans (sub_le_sub_left
        ((min_le_right _ _).trans (min_le_left _ _)) 1)
    · let ψ := OAI.Ostmann.Vm6 χ hχ
      have hψ : ψ.L z = 0 := primitive_dirichlet_zero_of_regularized_zero χ (by linarith) hz
      have hgap := low B hB ψ z (by linarith) hlt hlow hψ
      have hq' : (ψ.modulus : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have hψ₁ : (1 : ℝ) ≤ ψ.modulus := by exact_mod_cast ψ.positive
      have hscale : 4 ≤ 2 * (ψ.modulus : ℝ) * B := by
        calc
          _ = 2 * (1 : ℝ) * 2 := by norm_num
          _ ≤ _ := by gcongr
      have hlog₀ : 0 < Real.log (2 * (ψ.modulus : ℝ) * B) :=
        Real.log_pos (by linarith)
      have hlog₁ : Real.log (2 * (ψ.modulus : ℝ) * B) ≤ Real.log (2 * (q : ℝ) * B) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hw : c / Real.log (2 * (q : ℝ) * B) ≤
          c₂ / Real.log (2 * (ψ.modulus : ℝ) * B) :=
        (div_le_div_of_nonneg_right (min_le_right _ _) (hlog₀.trans_le hlog₁).le).trans
          (div_le_div_of_nonneg_left hc₂.le hlog₀ hlog₁)
      exact hgap.trans (sub_le_sub_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans hw)) 1)

end GoldbachNearSkirt

/-!
Uses the published GoldbachTwistedMellin theorems dyadic_zero_model,
near_line_residues, and principal_approx, including the attribution in the
source module at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/BinaryShiftExceptionUnion.lean
-/

open Set Complex Goldbach GoldbachSmoothing GoldbachTwistedMellin
open scoped BigOperators

namespace GoldbachNearSkirt

theorem transform_untwisted_one {a b : ℕ} (ha : 0 < a) (hab : a + 1 ≤ b) :
    transform a b 0 1 = ((b : ℝ) - a : ℂ) := by
  have h := principal_approx ha hab 0
  have hzero : transform a b 0 1 - (∑ k ∈ Finset.Ioc a b, phase 0 k) = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))
  rw [sub_eq_zero] at hzero
  rw [hzero]
  simp [phase, Nat.cast_sub (by omega : a ≤ b)]

/-- Explicit-formula error on an interval, assuming an upper bound on the real
parts of zeros only in the rectangle reached by the contour. -/
theorem twisted_mangoldt_error_of_zero_bound :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (X V : ℝ),
        1 ≤ X → X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X → V ≤ 1 →
        (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → |z.im| ≤ heightCut X + 1 →
          regularizedL χ z = 0 → z.re ≤ V) →
        ‖(∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k) -
          principalFlag χ * ((b : ℝ) - a : ℂ)‖ ≤
          C * X ^ (1 / 2 + 2 * (1 / 400 : ℝ)) * (logBudget q X) ^ 2 *
            (2 + Real.log (heightCut X)) +
          K * X ^ V * logHeight q (heightCut X + 1) * (2 + Real.log (heightCut X + 1)) := by
  obtain ⟨C, hC, model⟩ := dyadic_zero_model (d := 1 / 400) (by norm_num) (by norm_num)
  obtain ⟨K, hK, residues⟩ := near_line_residues
  refine ⟨C, K, hC, hK, ?_⟩
  intro q _ χ a b X V hX ha hab hb hV hzeros
  obtain ⟨T, hT, σ, hσ, hmodel⟩ := model q χ a b X 0 hX ha hab hb (by simp)
  have hB : 2 ≤ heightCut X + 1 := by linarith [heightCut_ge hX]
  have hGeom (z : ℂ) (hz : z ∈ boxZeros χ σ 2 (-T) T) :
      1 / 2 ≤ z.re ∧ z.re ≤ V ∧ |z.im| ≤ heightCut X + 1 := by
    obtain ⟨hzbox, hz0⟩ := (mem_boxZeros χ σ 2 (-T) T z).mp hz
    obtain ⟨hr, hi⟩ := mem_reProdIm.mp hzbox
    have hr' : 1 / 2 ≤ z.re := by linarith [hσ.1, hr.1]
    have hi' : |z.im| ≤ heightCut X + 1 := (abs_le.mpr hi).trans hT.2
    exact ⟨hr', hzeros z hr' hr.2 hi' hz0, hi'⟩
  have hz := residues q χ (boxZeros χ σ 2 (-T) T) a b X 0 (heightCut X + 1) V
    hX ha hab hb hB hV hGeom
  have hn : ‖zeroContribution χ a b 0 σ T‖ ≤
      K * X ^ V * logHeight q (heightCut X + 1) * (2 + Real.log (heightCut X + 1)) := by
    unfold zeroContribution
    apply (norm_sum_le _ _).trans
    simpa [norm_mul, show (1 : ℝ) + 1 = 2 by norm_num] using hz
  have ha' : 0 < a := by exact_mod_cast (show 0 < (a : ℝ) by linarith)
  have hab' : a + 1 ≤ b := by exact_mod_cast hab
  let S := ∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k
  let M := principalFlag χ * ((b : ℝ) - a : ℂ)
  let Z := zeroContribution χ a b 0 σ T
  have he : ‖S - (M - Z)‖ ≤
      C * X ^ (1 / 2 + 2 * (1 / 400 : ℝ)) * (logBudget q X) ^ 2 *
        (2 + Real.log (heightCut X)) := by
    simpa [S, M, Z, phase, transform_untwisted_one ha' hab',
      show (1 : ℝ) + 1 = 2 by norm_num] using hmodel
  change ‖S - M‖ ≤ _
  rw [show S - M = (S - (M - Z)) - Z by abel]
  exact (norm_sub_le _ _).trans (add_le_add he hn)

end GoldbachNearSkirt


namespace GoldbachNearSkirt

/-- Uniform error for untwisted von Mangoldt sums on dyadic-scale intervals. -/
theorem twisted_mangoldt_error_in_rectangular_height :
    ∃ C K c d B : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧ 0 < d ∧ 2 ≤ B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (X : ℝ),
        1 ≤ X → X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X →
        B ≤ heightCut X + 1 →
        let H := heightCut X + 1
        let V := min 1 (1 - min (c * V36 (2 * H) / Vcw q (2 * H))
          (min d (c / Real.log (2 * (q : ℝ) * B))))
        ‖(∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k) -
          principalFlag χ * ((b : ℝ) - a : ℂ)‖ ≤
          C * X ^ (1 / 2 + 2 * (1 / 400 : ℝ)) * (logBudget q X) ^ 2 *
            (2 + Real.log (heightCut X)) +
          K * X ^ V * logHeight q H * (2 + Real.log H) := by
  obtain ⟨C, K, hC, hK, error⟩ := twisted_mangoldt_error_of_zero_bound
  obtain ⟨c, d, B, hc, hd, hB, gap⟩ :=
    regularized_rectangular_zero_gap_of_primitive_low_gap
      GoldbachPrimitiveBoundedGap.primitive_low_gap
  refine ⟨C, K, c, d, B, hC, hK, hc, hd, hB, ?_⟩
  intro q _ χ a b X hX ha hab hb hH
  refine error q χ a b X _ hX ha hab hb (min_le_left _ _) ?_
  intro z hr _ hi hz
  exact le_min (regularized_zero_re_lt_one χ hz).le (gap q χ _ z hH hr hi hz)

end GoldbachNearSkirt

end Goldbach5eaCompatibleCharacterEstimate

section Goldbach5eaPrimeIntervalEstimate

open Finset
open scoped Classical

namespace GoldbachNearSkirt

theorem character_weighted_residue_sum (I : Finset ℕ) (f : ℕ → ℝ)
    {q r : ℕ} [NeZero q] (hr : r < q) (hcop : r.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, χ ((r : ZMod q)⁻¹) *
      (∑ k ∈ I, χ (k : ZMod q) * (f k : ℂ))) =
    (q.totient : ℂ) * ((∑ k ∈ I with k % q = r, f k : ℝ) : ℂ) := by
  have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have hres (k : ℕ) : (r : ZMod q) = (k : ZMod q) ↔ k % q = r := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, eq_comm]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, hres]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  split_ifs <;> simp

theorem residue_sum_error_le_of_character_error (I : Finset ℕ) (f : ℕ → ℝ)
    {q r : ℕ} (hq : 0 < q) (hr : r < q) (hcop : r.Coprime q) (M B : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ I, χ (k : ZMod q) * (f k : ℂ)) -
          (if χ = 1 then (M : ℂ) else 0)‖ ≤ B) :
    |(∑ k ∈ I with k % q = r, f k) - M / q.totient| ≤ B := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have huinv : IsUnit ((r : ZMod q)⁻¹) := by
    obtain ⟨u, h⟩ := hu
    rw [← h, ZMod.inv_coe_unit]
    exact u⁻¹ |>.isUnit
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  let E (χ : DirichletCharacter ℂ q) :=
    (∑ k ∈ I, χ (k : ZMod q) * (f k : ℂ)) -
      (if χ = 1 then (M : ℂ) else 0)
  have hmain :
      (∑ χ : DirichletCharacter ℂ q,
        χ ((r : ZMod q)⁻¹) * (if χ = 1 then (M : ℂ) else 0)) = (M : ℂ) := by
    rw [Finset.sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (Finset.mem_univ _)]
    · simp [MulChar.one_apply huinv]
    · intro χ hmem hne
      simp [hne]
  have hinv :
      (∑ χ : DirichletCharacter ℂ q, χ ((r : ZMod q)⁻¹) * E χ) =
        (q.totient : ℂ) * (((∑ k ∈ I with k % q = r, f k) - M / q.totient : ℝ) : ℂ) := by
    simp only [E, mul_sub, Finset.sum_sub_distrib, hmain]
    rw [character_weighted_residue_sum I f hr hcop]
    push_cast
    field_simp
  apply (mul_le_mul_iff_of_pos_right hφ).mp
  calc
    _ = ‖(q.totient : ℂ) *
        (((∑ k ∈ I with k % q = r, f k) - M / q.totient : ℝ) : ℂ)‖ := by
        rw [Complex.norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ ((r : ZMod q)⁻¹) * E χ‖ := congrArg norm hinv.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ ((r : ZMod q)⁻¹) * E χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [Complex.norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (by by_cases h : χ = 1 <;> simpa [E, h] using hχ χ)
    _ = B * (q.totient : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_comm]

theorem interval_mangoldt_error_le_of_character_error {q r a b : ℕ}
    (hq : 0 < q) (hr : r < q) (hcop : r.Coprime q) (B : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Ioc a b, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) -
          (if χ = 1 then (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) else 0)‖ ≤ B) :
    |(∑ k ∈ Ioc a b with k % q = r, ArithmeticFunction.vonMangoldt k) -
        ((b : ℝ) - a) / q.totient| ≤ B :=
  residue_sum_error_le_of_character_error (Ioc a b) ArithmeticFunction.vonMangoldt
    hq hr hcop ((b : ℝ) - a) B hχ

theorem interval_prime_log_error_le_of_character_error {q r a b : ℕ}
    (hq : 0 < q) (hr : r < q) (hcop : r.Coprime q) (hb : 1 ≤ b) (B : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Ioc a b, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) -
          (if χ = 1 then (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) else 0)‖ ≤ B) :
    |(∑ k ∈ Ioc a b with k % q = r, if k.Prime then Real.log (k : ℝ) else 0) -
        ((b : ℝ) - a) / q.totient| ≤ B + 2 * Real.sqrt b * Real.log b := by
  let w (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0
  let Λ := ArithmeticFunction.vonMangoldt
  let S := (Ioc a b).filter (fun k => k % q = r)
  have hw (k : ℕ) : w k ≤ Λ k := by
    by_cases hk : k.Prime
    · simp [w, Λ, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
    · simp [w, Λ, hk]
  have hrem : |(∑ k ∈ S, w k) - ∑ k ∈ S, Λ k| ≤ 2 * Real.sqrt b * Real.log b := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hw k))]
    calc
      _ ≤ ∑ k ∈ Icc 0 b, (Λ k - w k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => sub_nonneg.mpr (hw k))
        intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2⟩
      _ = Chebyshev.psi b - Chebyshev.theta b := by
        simp only [Finset.sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
          Nat.floor_natCast, Finset.sum_filter, w, Λ]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hb)
  have hmass := interval_mangoldt_error_le_of_character_error hq hr hcop B hχ
  change |(∑ k ∈ S, w k) - ((b : ℝ) - a) / q.totient| ≤ _
  apply (abs_sub_le _ (∑ k ∈ S, Λ k) _).trans
  exact (add_le_add hrem hmass).trans_eq (add_comm _ _)
end GoldbachNearSkirt

open Goldbach GoldbachSmoothing GoldbachTwistedMellin OAI.Vg

namespace GoldbachNearSkirt

/-- Explicit dyadic interval error for a unit residue class of prime log weights. -/
theorem prime_log_interval_error_in_rectangular_height :
    ∃ C K c d B : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧ 0 < d ∧ 2 ≤ B ∧
      ∀ (q r a b : ℕ) (X : ℝ), 0 < q → r < q → r.Coprime q →
        1 ≤ X → X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X →
        B ≤ heightCut X + 1 →
        let H := heightCut X + 1
        let V := min 1 (1 - min (c * V36 (2 * H) / Vcw q (2 * H))
          (min d (c / Real.log (2 * (q : ℝ) * B))))
        |(∑ k ∈ Finset.Ioc a b with k % q = r,
            if k.Prime then Real.log (k : ℝ) else 0) -
          ((b : ℝ) - a) / q.totient| ≤
          C * X ^ (1 / 2 + 2 * (1 / 400 : ℝ)) * (logBudget q X) ^ 2 *
            (2 + Real.log (heightCut X)) +
          K * X ^ V * logHeight q H * (2 + Real.log H) + 2 * Real.sqrt b * Real.log b := by
  obtain ⟨C, K, c, d, B, hC, hK, hc, hd, hB, error⟩ :=
    twisted_mangoldt_error_in_rectangular_height
  refine ⟨C, K, c, d, B, hC, hK, hc, hd, hB, ?_⟩
  intro q r a b X hq hr hcop hX ha hab hb hH
  have hb' : 1 ≤ b := by exact_mod_cast (show 1 ≤ (b : ℝ) by linarith)
  let : NeZero q := ⟨hq.ne'⟩
  refine interval_prime_log_error_le_of_character_error hq hr hcop hb' _ ?_
  intro χ
  simpa [twistedCoefficient, principalFlag, apply_ite] using error q χ a b X hX ha hab hb hH

end GoldbachNearSkirt

end Goldbach5eaPrimeIntervalEstimate

section Goldbach5eaScalableSkirtExactCompat

/-!
The following local variance and arc machinery is adapted from LiChenguang6,
Goldbach PR #3605, Apache-2.0 (commit 9e51ca782e5c349b37b8c16ae67a4c0bc1f95f6b).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9e51ca782e5c349b37b8c16ae67a4c0bc1f95f6b/lean/Conjectures/Goldbach/LowSkirtFromShortProgressions.lean
A local namespace keeps these formulas distinct from independently imported
arithmetic-progression modules that reuse parts of the same upstream source.
-/

namespace Goldbach5eaLocalSkirt

/-!
# A common short-window criterion for the full low-modulus skirt

The full range q ≤ log₂(n+2)² and the cube-root outer radius both vary with n.
Theorem 1.2 of D. Koukoulopoulos, Primes in short arithmetic progressions, enters only through the explicit real-integral hypothesis below, with A=18 and epsilon=1/16. Discretization, dyadic summation, all moduli and endpoints, the common short window, and the transfer to the full frozen target are proved here.
The displayed implication takes the short-interval prime distribution estimate as its explicit hypothesis.

The circle-method model, arc geometry and Gallagher estimates below adapt unconditional components
from LogTruSoul, goldbach-proofs PR 2829, cfde193e18afc4e0ffac53868d514142e908cd36,
and its Apache-2.0 source PR 2486, f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f.
The moving-window variance criterion and its specialization to the full skirt are new here.
-/

section GoldbachDeepFourthPrimeDenominator

namespace GoldbachFourthMoment
open Finset

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- Finite character calculation adapted from DFQDZZ, goldbach-proofs PR 316.
theorem full_phase_sum (q h : ℕ) (hq : 0 < q) :
    (∑ a ∈ range q, phase ((h : ℝ) * a / q)) = if q ∣ h then (q : ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
      apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
      · intro a ha
        exact mem_univ _
      · intro a ha b hb hab
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
      · intro x _
        exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
      · intro a _
        have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
        rw [cast_eq, ZMod.stdAddChar_coe]
        dsimp [phase]
        congr 1
        push_cast
        ring
    _ = _ := by
      by_cases hd : q ∣ h
      · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
        simp [hd, hz, ZMod.card]
      · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
        rw [ite_eq_right hd]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)

theorem prime_phase_sum {q : ℕ} (hq : q.Prime) (h : ℕ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)) =
      (if q ∣ h then (q : ℂ) else 0) - 1 := by
  have hF : (range q).filter (fun a => a.Coprime q) = range q \ {0} := by
    ext a
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨ha, hc⟩
      refine ⟨ha, ?_⟩
      rintro rfl
      exact hq.ne_one (by simpa using hc)
    · rintro ⟨ha, hz⟩
      refine ⟨ha, (hq.coprime_iff_not_dvd.mpr ?_).symm⟩
      exact fun hd => hz (Nat.eq_zero_of_dvd_of_lt hd (mem_range.mp ha))
  have hsub : ({0} : Finset ℕ) ⊆ range q := by simpa using hq.pos
  rw [hF]
  calc
    _ = (∑ a ∈ range q, phase ((h : ℝ) * a / q)) -
        (∑ a ∈ ({0} : Finset ℕ), phase ((h : ℝ) * a / q)) :=
      eq_sub_of_add_eq (sum_sdiff hsub)
    _ = _ := by rw [full_phase_sum q h hq.pos]; simp [phase]

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

noncomputable def primeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (primeWeight k : ℂ) * phase ((k : ℝ) * t)

theorem sum_prime_centers {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) (β : ℝ) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), primeSum n ((a : ℝ) / q + β) =
      -primeSum n β + (q : ℂ) * (Real.log (q : ℝ) : ℂ) * phase ((q : ℝ) * β) := by
  let centers := (range q).filter (fun a => a.Coprime q)
  let term (k : ℕ) := (primeWeight k : ℂ) * phase ((k : ℝ) * β)
  have hphase (k a : ℕ) : (primeWeight k : ℂ) * phase ((k : ℝ) * (a / q + β)) =
      term k * phase ((k : ℝ) * a / q) := by
    rw [show (k : ℝ) * (a / q + β) = (k : ℝ) * a / q + k * β by ring, phase_add]
    dsimp [term]
    ring
  have hterm (k : ℕ) :
      term k * (∑ a ∈ centers, phase ((k : ℝ) * a / q)) =
        -term k + if k = q then (q : ℂ) * term q else 0 := by
    rw [prime_phase_sum hq]
    by_cases hk : k.Prime
    · have hd : q ∣ k ↔ k = q := by
        constructor
        · intro h
          exact ((Nat.dvd_prime hk).mp h).resolve_left hq.ne_one |>.symm
        · rintro rfl
          exact dvd_refl _
      by_cases h : k = q
      · subst k
        rw [ite_eq_left (dvd_refl _), ite_eq_left rfl]
        ring
      · rw [ite_eq_right (fun hh => h (hd.mp hh)), ite_eq_right h]
        ring
    · have hne : k ≠ q := by
        rintro rfl
        exact hk hq
      simp [term, primeWeight, hk, hne]
  unfold primeSum
  simp_rw [hphase]
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ k ∈ range (n + 1), term k * ∑ a ∈ centers, phase ((k : ℝ) * a / q)) = _
  simp_rw [hterm, sum_add_distrib, sum_neg_distrib]
  have hqmem : q ∈ range (n + 1) := mem_range.mpr (by omega)
  simp [hqmem, term, primeWeight, hq, mul_assoc]

theorem fourth_power_of_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖f i‖ ^ 4 := by
  let x := ∑ i ∈ s, ‖f i‖
  let y := ∑ i ∈ s, ‖f i‖ ^ 2
  let z := ∑ i ∈ s, ‖f i‖ ^ 4
  let k : ℝ := s.card
  have hx : ‖∑ i ∈ s, f i‖ ≤ x := norm_sum_le _ _
  have h₁ : x ^ 2 ≤ k * y := by
    simpa [x, y, k] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  have h₂ : y ^ 2 ≤ k * z := by
    calc
      y ^ 2 ≤ k * ∑ i ∈ s, (‖f i‖ ^ 2) ^ 2 := by
        simpa [y, k] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖ ^ 2)
      _ = k * z := by
        congr 1
        exact sum_congr rfl (fun i _ => by ring)
  change _ ≤ k ^ 3 * z
  calc
    _ ≤ x ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hx 4
    _ = (x ^ 2) ^ 2 := by ring
    _ ≤ (k * y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = k ^ 2 * y ^ 2 := by ring
    _ ≤ k ^ 2 * (k * z) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring


theorem reduced_eq_Ico {q : ℕ} (hq : q.Prime) :
    (range q).filter (fun a => a.Coprime q) = Ico 1 q := by
  ext a
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨?_, ha⟩
    by_contra! hz
    obtain rfl : a = 0 := by omega
    exact hq.ne_one (by simpa using hc)
  · rintro ⟨ha₁, ha₂⟩
    refine ⟨ha₂, (hq.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro hd
    have := Nat.eq_zero_of_dvd_of_lt hd ha₂
    omega

private theorem primeWeight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem primeSum_re (n : ℕ) (β : ℝ) : (primeSum n β).re =
    ∑ k ∈ range (n + 1), primeWeight k * Real.cos (2 * Real.pi * (k : ℝ) * β) := by
  unfold primeSum
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro k _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    phase, Complex.exp_ofReal_mul_I_re, mul_assoc]

theorem one_prime_denominator {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n)
    (β : ℝ) (hβ : |β| ≤ 1 / (20 * (n : ℝ)))
    (hθ : (n : ℝ) / 4 ≤ ∑ k ∈ range (n + 1), primeWeight k)
    (hsmall : (q : ℝ) * Real.log q ≤ (n : ℝ) / 16) :
    ((n : ℝ) / 16) ^ 4 / (q : ℝ) ^ 3 ≤
      ∑ a ∈ Ico 1 q, ‖primeSum n ((a : ℝ) / q + β)‖ ^ 4 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hq.pos.trans_le hqn
  have hcos (k : ℕ) (hk : k ∈ range (n + 1)) :
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (k : ℝ) * β) := by
    have hkN : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    have hangle : |2 * Real.pi * (k : ℝ) * β| ≤ Real.pi / 3 := by
      calc
        _ = 2 * Real.pi * (k : ℝ) * |β| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 2 * Real.pi * (n : ℝ) * (1 / (20 * (n : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkN (by positivity)) hβ
            (abs_nonneg _) (by positivity)
        _ = Real.pi / 10 := by
          field_simp
          ring
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    calc
      _ = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |2 * Real.pi * (k : ℝ) * β| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
      _ = _ := Real.cos_abs _
  have hs : (n : ℝ) / 8 ≤ (primeSum n β).re := by
    rw [primeSum_re]
    calc
      _ ≤ (∑ k ∈ range (n + 1), primeWeight k) * (1 / 2 : ℝ) := by linarith
      _ = ∑ k ∈ range (n + 1), primeWeight k * (1 / 2 : ℝ) := by rw [sum_mul]
      _ ≤ _ := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcos k hk) (primeWeight_nonneg k)
  let C := Ico 1 q
  let F (a : ℕ) := primeSum n ((a : ℝ) / q + β)
  let Z : ℂ := (q : ℂ) * (Real.log (q : ℝ) : ℂ) * phase ((q : ℝ) * β)
  have hsum : (∑ a ∈ C, F a) = -primeSum n β + Z := by
    simpa only [C, F, ← reduced_eq_Ico hq, Z] using sum_prime_centers hq hqn β
  have hZ : ‖Z‖ = (q : ℝ) * Real.log q := by
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
    have hphase : ‖phase ((q : ℝ) * β)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [Z, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog, hphase, mul_one]
  have hback : ‖primeSum n β‖ ≤ ‖-primeSum n β + Z‖ + ‖Z‖ := by
    simpa only [add_sub_cancel_right, norm_neg] using norm_sub_le (-primeSum n β + Z) Z
  have hnorm : (n : ℝ) / 16 ≤ ‖∑ a ∈ C, F a‖ := by
    have hre : (primeSum n β).re ≤ ‖primeSum n β‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [hZ] at hback
    rw [hsum]
    linarith
  have hC : C.card ≤ q := by
    calc
      _ ≤ (range q).card := card_le_card fun a ha => mem_range.mpr (mem_Ico.mp ha).2
      _ = _ := card_range _
  have hnonneg : 0 ≤ ∑ a ∈ C, ‖F a‖ ^ 4 := sum_nonneg fun _ _ => by positivity
  apply (div_le_iff₀ (pow_pos hqR 3)).2
  change ((n : ℝ) / 16) ^ 4 ≤ (∑ a ∈ C, ‖F a‖ ^ 4) * (q : ℝ) ^ 3
  calc
    _ ≤ ‖∑ a ∈ C, F a‖ ^ 4 := pow_le_pow_left₀ (by positivity) hnorm 4
    _ ≤ (C.card : ℝ) ^ 3 * ∑ a ∈ C, ‖F a‖ ^ 4 := fourth_power_of_sum_le C F
    _ ≤ (q : ℝ) ^ 3 * ∑ a ∈ C, ‖F a‖ ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hC) 3) hnonneg
    _ = _ := mul_comm _ _

end GoldbachFourthMoment

end GoldbachDeepFourthPrimeDenominator

section GoldbachDeepFourthPrimeCount

open Filter Finset
open scoped BigOperators

namespace GoldbachFourthMoment

theorem theta_eq_prime_log_sum (n : ℕ) :
    Chebyshev.theta n =
      ∑ k ∈ Finset.range (n + 1), if Nat.Prime k then Real.log (k : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
    Nat.range_succ_eq_Icc_zero]

theorem eventually_theta_half : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ Chebyshev.theta n := by
  have h := Chebyshev.isLittleO_psi_sub_theta_id.def (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [h.natCast_atTop, eventually_ge_atTop 7] with n hn h7
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hn'] at hn
  have hlog : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlo := mul_le_mul_of_nonneg_left hlog hn'
  linarith [Chebyshev.psi_ge_of_seven_le h7, (abs_le.mp hn).2]

theorem eventually_theta_quarter : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  filter_upwards [eventually_theta_half] with n hn
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem prime_denominators_log_floor :
    ∀ᶠ R : ℕ in atTop,
      (R : ℝ) / 2 ≤
        (((Finset.Ioc R (4 * R)).filter Nat.Prime).card : ℝ) * Real.log (4 * (R : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_theta_half
  filter_upwards [eventually_ge_atTop N] with R hR
  have hR4 : R ≤ 4 * R := by omega
  have hhigh := hN (4 * R) (hR.trans hR4)
  push_cast at hhigh
  have hlow := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg R)
  have hlog : Real.log 4 ≤ (3 / 2 : ℝ) := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hlow' := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg R : 0 ≤ (R : ℝ))
  have hsplit : Chebyshev.theta (R : ℝ) +
      (∑ p ∈ (Finset.Ioc R (4 * R)).filter Nat.Prime, Real.log (p : ℝ)) =
        Chebyshev.theta ((4 * R : ℕ) : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
    exact Finset.sum_Ioc_consecutive
      (fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0) (Nat.zero_le R) hR4
  push_cast at hsplit
  have hupper :
      (∑ p ∈ (Finset.Ioc R (4 * R)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        (((Finset.Ioc R (4 * R)).filter Nat.Prime).card : ℝ) * Real.log (4 * (R : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
    apply Real.log_le_log (by exact_mod_cast hpPrime.pos)
    exact_mod_cast (Finset.mem_Ioc.mp hpI).2
  linarith

private theorem eventually_log_le_mul_rpow (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_atTop hs).def hc
  filter_upwards [h.natCast_atTop] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
    using (le_abs_self (Real.log (n : ℝ))).trans hn

private theorem cube_root_floor_tendsto :
    Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_atTop.2 fun m =>
    ((tendsto_atTop.1 h) (m : ℝ)).mono fun n hn => Nat.le_floor hn

theorem eventually_many_prime_denominators : ∀ᶠ n : ℕ in atTop,
    let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (((Finset.Ioc R (4*R)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [cube_root_floor_tendsto.eventually prime_denominators_log_floor,
    eventually_log_le_mul_rpow (1 / 12) (1 / 8) (by norm_num) (by norm_num),
    eventually_ge_atTop 4] with n hc hlog hn
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  change (R : ℝ) / 2 ≤ _ at hc
  change (n : ℝ) ^ (1 / 4 : ℝ) ≤ _
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnPos : 0 < (n : ℝ) := by linarith
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/3))
  have hR1' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hRlo : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (R : ℝ) := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ))
    change (n : ℝ) ^ (1 / 3 : ℝ) < (R : ℝ) + 1 at h
    linarith
  have hRhi : (R : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
      _ ≤ _ := by simpa using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/3 : ℝ) ≤ 1)
  have hlogR : Real.log (4 * (R : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    calc
      _ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith)
        (by nlinarith only [hRhi, hnR, sq_nonneg ((n : ℝ) - 4)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) =
      (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hnPos]
    congr 1
    norm_num
  apply le_of_mul_le_mul_right _ (Real.log_pos (by linarith : 1 < 4 * (R : ℝ)))
  calc
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogR (Real.rpow_nonneg hnPos.le _)
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (2 * ((1 / 8 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ = (n : ℝ) ^ (1 / 3 : ℝ) / 4 := by rw [← hpow]; ring
    _ ≤ (R : ℝ) / 2 := by linarith
    _ ≤ _ := hc

theorem eventually_small_denominator_log : ∀ᶠ n : ℕ in atTop,
    ∀ q : ℕ, q ≤ 4 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ →
      (q : ℝ) * Real.log (q : ℝ) ≤ (n : ℝ) / 16 := by
  filter_upwards [eventually_log_le_mul_rpow (2 / 3) (1 / 128) (by norm_num) (by norm_num),
    eventually_ge_atTop 4] with n hlog hn
  intro q hq
  rcases q.eq_zero_or_pos with rfl | hqPos
  · simp
    positivity
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnPos : 0 < (n : ℝ) := by linarith
  have hqPos' : 0 < (q : ℝ) := by exact_mod_cast hqPos
  have hqHi : (q : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 3 : ℝ) := calc
    _ ≤ 4 * (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hq
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hnPos.le _)) (by norm_num)
  have hqHi' : (q : ℝ) ≤ 4 * (n : ℝ) := hqHi.trans <|
    mul_le_mul_of_nonneg_left
      (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/3 : ℝ) ≤ 1))
      (by norm_num)
  have hlogq : Real.log (q : ℝ) ≤ 2 * Real.log (n : ℝ) := calc
    _ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hqPos'
      (by nlinarith only [hqHi', hnR, sq_nonneg ((n : ℝ) - 4)])
    _ = _ := by rw [Real.log_pow]; norm_num
  have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hnPos]
    norm_num
  calc
    _ ≤ (4 * (n : ℝ) ^ (1 / 3 : ℝ)) * (2 * Real.log (n : ℝ)) := by
      apply mul_le_mul hqHi hlogq
      · exact Real.log_nonneg (by exact_mod_cast hqPos)
      · positivity
    _ ≤ (4 * (n : ℝ) ^ (1 / 3 : ℝ)) * (2 * ((1 / 128 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / 16 := by ring
    _ = _ := congrArg (fun x : ℝ => x / 16) hpow

end GoldbachFourthMoment

end GoldbachDeepFourthPrimeCount

section GoldbachWideArcSeparation

open Filter
open scoped Topology

namespace GoldbachWideArcs

/-- The triangle inequality and spacing of rational centers give this general width condition.
    This uses the rational-separation argument from goldbach-proofs PR 153. -/
theorem reduced_centers_eq_of_common_point {n H B q r a b : ℕ} {t : ℝ}
    (hn : 2 * H * B < n) (hq : 1 ≤ q) (hr : 1 ≤ r) (hqB : q ≤ B) (hrB : r ≤ B)
    (hca : a.Coprime q) (hcb : b.Coprime r)
    (ha : |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n))
    (hb : |t - (b : ℝ)/r| ≤ (H : ℝ)/((r : ℝ)*n)) : q = r ∧ a = b := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : H*r + H*q < n := by
    nlinarith only [hn, Nat.mul_le_mul_left H hrB, Nat.mul_le_mul_left H hqB]
  have hradii : (H : ℝ)/(q*n) + H/(r*n) < 1/(q*r) := calc
    _ = ((H : ℝ)*r+H*q)/(q*r*n) := by field_simp
    _ < (n : ℝ)/(q*r*n) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
    _ = _ := by field_simp
  have he : a*r = b*q := by
    by_contra hne
    have hsep : 1/((q : ℝ)*r) ≤ |(a : ℝ)/q - b/r| := by
      rw [show (a:ℝ)/q - b/r = (a*r-b*q)/(q*r) by field_simp, abs_div, abs_of_pos (mul_pos hqr hrr)]
      apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hgap : (a:ℝ)*r + 1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
        linarith [neg_le_abs ((a:ℝ)*r - b*q)]
      · have hgap : (b:ℝ)*q + 1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
        linarith [le_abs_self ((a:ℝ)*r - b*q)]
    have htriangle := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
    rw [abs_sub_comm ((a:ℝ)/q) t] at htriangle
    linarith
  have hdiv₁ : q ∣ r := hca.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hdiv₂ : r ∣ q := hcb.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hdiv₁ hdiv₂
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

theorem eventually_wide_arc_budget :
    ∃ N : ℕ, ∀ n ≥ N,
      let Q := (Nat.log 2 (n+2))^2
      let Q₁ := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
      let H := 256 * Q₁ * Q
      2 * H * Q₁ < n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / x^(1/3 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1/3) 2 (by norm_num)).tendsto_div_nhds_zero
    have heq (x : ℝ) : Real.log x ^ (2 : ℝ) = Real.log x ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log x) 2
    simpa only [heq] using h
  have hseq := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε : 0 < c^2/512 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually_lt_const hε)
  refine ⟨max N 2, ?_⟩
  intro n hn Q Q₁ H
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  let z := (n : ℝ)^(1/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hnpos _
  have hpow : (2 : ℝ) ^ Nat.log 2 (n+2) ≤ ((n+2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hlogbase := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (n+2)) hpow
  rw [Real.log_pow] at hlogbase
  have hlogplus : Real.log ((n+2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hcomp : ((n+2 : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
      push_cast
      nlinarith only [hnR, sq_nonneg ((n : ℝ) - 2)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ)) hcomp
  have hnatlog : (Nat.log 2 (n+2) : ℝ) ≤ Real.log (n : ℝ) / c := by
    apply (le_div_iff₀ hc).2
    dsimp [c]
    linarith only [hlogbase, hlogplus]
  have hsmall : Real.log (n : ℝ)^2 / z < c^2/512 := hN n hnN
  have hscaled : 512 * (Real.log (n : ℝ) / c)^2 < z := by
    have h1 := (div_lt_iff₀ hz).1 hsmall
    have h2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 512)).1
      (show Real.log (n : ℝ)^2 < c^2*z/512 by simpa only [div_mul_eq_mul_div] using h1)
    rw [div_pow, ← mul_div_assoc]
    apply (div_lt_iff₀ (sq_pos_of_pos hc)).2
    simpa only [mul_comm] using h2
  have hQ : (512 : ℝ) * (Q : ℝ) < z := by
    have hsq : (Q : ℝ) ≤ (Real.log (n : ℝ) / c)^2 := by
      dsimp [Q]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hnatlog _
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_lt hscaled
  have hB : (Q₁ : ℝ) ≤ z := Nat.floor_le hz.le
  have hz3 : z * z^2 = (n : ℝ) := by
    have heq : z^2 = (n : ℝ)^(2/3 : ℝ) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num
    rw [heq]
    dsimp [z]
    rw [← Real.rpow_add hnpos]
    norm_num
  have hr : (512 : ℝ) * (Q : ℝ) * (Q₁ : ℝ)^2 < (n : ℝ) := calc
    _ ≤ 512 * (Q : ℝ) * z^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) (by positivity)
    _ < z * z^2 := mul_lt_mul_of_pos_right hQ (sq_pos_of_pos hz)
    _ = _ := hz3
  have hnat : 512 * Q * Q₁^2 < n := by exact_mod_cast hr
  change 2 * (256 * Q₁ * Q) * Q₁ < n
  rw [show 2 * (256 * Q₁ * Q) * Q₁ = 512 * Q * Q₁^2 by ring]
  exact hnat

end GoldbachWideArcs

end GoldbachWideArcSeparation

section GoldbachDeepFourthGeometry

open Filter
open scoped Topology

private theorem eventuallyExtendedBudget :
    ∃ N : ℕ, ∀ n ≥ N,
      let Q := (Nat.log 2 (n+2))^2
      let Q₁ := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
      let H := 256 * Q₁ * Q
      2 * H * (4*Q₁) < n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / x^(1/3 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1/3) 2 (by norm_num)).tendsto_div_nhds_zero
    have heq (x : ℝ) : Real.log x ^ (2 : ℝ) = Real.log x ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log x) 2
    simpa only [heq] using h
  have hseq := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε : 0 < c^2/2048 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually_lt_const hε)
  refine ⟨max N 2, ?_⟩
  intro n hn Q Q₁ H
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  let z := (n : ℝ)^(1/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hnpos _
  have hpow : (2 : ℝ) ^ Nat.log 2 (n+2) ≤ ((n+2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hlogbase := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (n+2)) hpow
  rw [Real.log_pow] at hlogbase
  have hlogplus : Real.log ((n+2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hcomp : ((n+2 : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
      push_cast
      nlinarith only [hnR, sq_nonneg ((n : ℝ) - 2)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ)) hcomp
  have hnatlog : (Nat.log 2 (n+2) : ℝ) ≤ Real.log (n : ℝ) / c := by
    apply (le_div_iff₀ hc).2
    dsimp [c]
    linarith only [hlogbase, hlogplus]
  have hsmall : Real.log (n : ℝ)^2 / z < c^2/2048 := hN n hnN
  have hscaled : 2048 * (Real.log (n : ℝ) / c)^2 < z := by
    have h1 := (div_lt_iff₀ hz).1 hsmall
    have h2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2048)).1
      (show Real.log (n : ℝ)^2 < c^2*z/2048 by simpa only [div_mul_eq_mul_div] using h1)
    rw [div_pow, ← mul_div_assoc]
    apply (div_lt_iff₀ (sq_pos_of_pos hc)).2
    simpa only [mul_comm] using h2
  have hQ : (2048 : ℝ) * (Q : ℝ) < z := by
    have hsq : (Q : ℝ) ≤ (Real.log (n : ℝ) / c)^2 := by
      dsimp [Q]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hnatlog _
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_lt hscaled
  have hB : (Q₁ : ℝ) ≤ z := Nat.floor_le hz.le
  have hz3 : z * z^2 = (n : ℝ) := by
    have heq : z^2 = (n : ℝ)^(2/3 : ℝ) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num
    rw [heq]
    dsimp [z]
    rw [← Real.rpow_add hnpos]
    norm_num
  have hr : (2048 : ℝ) * (Q : ℝ) * (Q₁ : ℝ)^2 < (n : ℝ) := calc
    _ ≤ 2048 * (Q : ℝ) * z^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) (by positivity)
    _ < z * z^2 := mul_lt_mul_of_pos_right hQ (sq_pos_of_pos hz)
    _ = _ := hz3
  have hnat : 2048 * Q * Q₁^2 < n := by exact_mod_cast hr
  change 2 * (256 * Q₁ * Q) * (4*Q₁) < n
  rw [show 2 * (256 * Q₁ * Q) * (4*Q₁) = 2048 * Q * Q₁^2 by ring]
  exact hnat

open Set

namespace GoldbachFourthGeometry

noncomputable def strip (n q a : ℕ) : Set ℝ :=
  Set.Icc ((a:ℝ)/q - 1/(20*(n:ℝ))) ((a:ℝ)/q + 1/(20*(n:ℝ)))

noncomputable def wide (n R H : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤R ∧ a≤q ∧ Nat.Coprime a q ∧
    |t - (a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)}

theorem mem_strip {n q a : ℕ} {t : ℝ} :
    t ∈ strip n q a ↔ |t-(a:ℝ)/q| ≤ 1/(20*(n:ℝ)) := by
  unfold strip
  rw [Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem center_coprime {q a : ℕ} (hq : q.Prime) (ha : a ∈ Finset.Ico 1 q) :
    a.Coprime q := by
  obtain ⟨ha₀,ha₁⟩ := Finset.mem_Ico.mp ha
  exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha₀ ha₁)).symm

theorem bigger_radius {n q H : ℕ} (hn : 0 < n) (hq : 0 < q) (hqH : q ≤ H) :
    1/(20*(n:ℝ)) ≤ (H:ℝ)/((q:ℝ)*n) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq' : (q:ℝ) ≤ (H:ℝ) := by exact_mod_cast hqH
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hs := mul_le_mul_of_nonneg_right hq' hnr.le
  nlinarith only [hs, mul_nonneg (Nat.cast_nonneg H) hnr.le]

theorem point_in_unit {n q a : ℕ} (hn : 0 < n) (hqn : q ≤ n) (ha : a ∈ Finset.Ico 1 q)
    {t : ℝ} (ht : t ∈ strip n q a) : t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha₀,ha₁⟩ := Finset.mem_Ico.mp ha
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hqn' : (q:ℝ) ≤ (n:ℝ) := by exact_mod_cast hqn
  have hδ : 1/(20*(n:ℝ)) ≤ 1/(q:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hq).2
    linarith
  have hlow : 1/(q:ℝ) ≤ (a:ℝ)/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₀) hq.le
  have hhigh : (a:ℝ)/q ≤ 1-1/(q:ℝ) := by
    have ht : (a:ℝ)+1≤(q:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha₁
    calc
      _ ≤ ((q:ℝ)-1)/q := div_le_div_of_nonneg_right (by linarith) hq.le
      _ = _ := by rw [sub_div, div_self hq.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_strip.mp ht)
  exact ⟨by linarith, by linarith⟩

theorem point_outside_wide {n R H q a : ℕ} (hcut : 2*H*(4*R)<n) (hH : 4*R ≤ H)
    (hq : q.Prime) (hqR : R < q) (hq4 : q ≤ 4*R) (ha : a ∈ Finset.Ico 1 q)
    {t : ℝ} (ht : t ∈ strip n q a) : t ∈ (wide n R H)ᶜ := by
  intro hw
  obtain ⟨r,b,hr,hrR,_,hcb,hradius⟩ := hw
  have hnr : 0 < n := by omega
  have hqa := center_coprime hq ha
  have hδ := (mem_strip.mp ht).trans (bigger_radius hnr hq.pos (hq4.trans hH))
  have ⟨heq,_⟩ := GoldbachWideArcs.reduced_centers_eq_of_common_point hcut hq.pos hr
    hq4 (hrR.trans (by omega)) hqa hcb hδ hradius
  omega

theorem strip_index_unique {n R H q r a b : ℕ} (hcut : 2*H*(4*R)<n) (hH : 4*R ≤ H)
    (hq : q.Prime) (hr : r.Prime) (hq4 : q ≤ 4*R) (hr4 : r ≤ 4*R)
    (ha : a ∈ Finset.Ico 1 q) (hb : b ∈ Finset.Ico 1 r) {t : ℝ}
    (htq : t ∈ strip n q a) (htr : t ∈ strip n r b) : q=r ∧ a=b := by
  have hnr : 0 < n := by omega
  exact GoldbachWideArcs.reduced_centers_eq_of_common_point hcut hq.pos hr.pos hq4 hr4
    (center_coprime hq ha) (center_coprime hr hb)
    ((mem_strip.mp htq).trans (bigger_radius hnr hq.pos (hq4.trans hH)))
    ((mem_strip.mp htr).trans (bigger_radius hnr hr.pos (hr4.trans hH)))

theorem eventually_strip_budget :
    ∃ N : ℕ, ∀ n ≥ N,
      let R := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := 256 * R * (Nat.log 2 (n+2))^2
      2*H*(4*R) < n ∧ 4*R ≤ H ∧ 4*R ≤ n := by
  obtain ⟨N,hN⟩ := eventuallyExtendedBudget
  refine ⟨N, ?_⟩
  intro n hn R H
  have hbudget : 2*H*(4*R) < n := hN n hn
  have hlog : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hH : 4*R ≤ H := calc
    _ ≤ 256*R := Nat.mul_le_mul_right _ (by decide)
    _ = 256*R*1 := by simp
    _ ≤ H := Nat.mul_le_mul_left _ (by
      have hx := Nat.pow_le_pow_left hlog 2
      simpa using hx)
  have hsize : 4*R ≤ n := by
    by_cases hzero : R=0
    · simp [hzero]
    · have hHp : 1 ≤ H := by omega
      exact (Nat.le_mul_of_pos_left _ (show 0<2*H by omega)).trans hbudget.le
  exact ⟨hbudget,hH,hsize⟩

end GoldbachFourthGeometry

end GoldbachDeepFourthGeometry

section GoldbachDiscreteWindowEstimate

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace GoldbachWindow

open GoldbachFourthMoment (phase phase_add)

/-- The finite Fourier series with coefficient list indexed by `range N`. -/
noncomputable def poly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range N, b j * phase ((j : ℝ) * t)

private theorem phase_cont : Continuous phase := by unfold phase; fun_prop

private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (poly N b) := by
  unfold poly
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (phase_cont.comp (by fun_prop))

private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

-- The mode integral uses the same orthogonality as Clrs17, Goldbach PR 158.
private theorem mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly N b t‖^2) = ∑ k ∈ range N, ‖b k‖^2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * phase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term phase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖poly N b t‖^2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [poly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, phase_conj]
    simp only [Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t =
      -((k : ℝ) * t) + (j : ℝ) * t by ring, phase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) = (↑(∑ k ∈ range N, ‖b k‖^2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then 1 else 0) := by
      have hm : (∫ t in (0 : ℝ)..1, phase (((j : ℝ) - (k : ℝ)) * t)) =
          if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using mode_integral ((j : ℤ) - (k : ℤ))
      unfold term
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre :
      (∫ t in (0 : ℝ)..1, (cross t).re) = (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

/-- The coefficient at frequency `m` after multiplying by the length-`h` box. -/
noncomputable def moving (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ ((range N) ×ˢ (range h)).filter (fun x => x.1 + x.2 = m), b x.1

theorem moving_eq_sum (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    moving N h b m = ∑ k ∈ (range N).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m), b k := by
  classical
  unfold moving
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨⟨hk, hj⟩, heq⟩ := (Finset.mem_filter.mp hx).imp (fun hp => Finset.mem_product.mp hp) id
    have hj' := mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩
  · intro x hx y hy hxy
    have heqx := (Finset.mem_filter.mp hx).2
    have heqy := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (by omega)
  · intro k hk
    obtain ⟨hk', hlo, hhi⟩ := Finset.mem_filter.mp hk
    refine ⟨(k, m - k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk', mem_range.mpr (by omega)⟩, by omega⟩

theorem poly_moving_mul (N h : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly (N + h) (moving N h b) t = poly N b t * poly h (fun _ => 1) t := by
  unfold poly
  have hmaps (x : ℕ × ℕ) (hx : x ∈ (range N) ×ˢ (range h)) :
      x.1 + x.2 ∈ range (N + h) := by
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
    simp only [Finset.mem_range] at hk hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ m ∈ range (N + h), ∑ x ∈ ((range N) ×ˢ (range h)).filter
        (fun x => x.1 + x.2 = m), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [moving, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      have hsumR : (x.1 : ℝ) + x.2 = m := by exact_mod_cast hsum
      rw [← add_mul, hsumR]
    _ = ∑ x ∈ (range N) ×ˢ (range h), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp only [one_mul, phase_add, mul_assoc]

private theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 600000 in
/-- A finite version of the low-frequency window estimate, using exact Parseval on one period. -/
theorem low_frequency_le (N h : ℕ) (b : ℕ → ℂ) (δ : ℝ)
    (hpos : 0 < h) (hδ : 0 ≤ δ) (hwidth : 6 * (h : ℝ) * δ ≤ 1) :
    (h : ℝ)^2 / 4 * (∫ t in (-δ)..δ, ‖poly N b t‖^2) ≤
      ∑ m ∈ range (N + h), ‖moving N h b m‖^2 := by
  have hδsmall : δ ≤ 1 / 2 := by
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    have hmul := mul_le_mul_of_nonneg_right hh hδ
    nlinarith only [hmul, hwidth]
  have hre : -δ ≤ δ := by linarith
  have hline (t : ℝ) (ht : t ∈ Set.Icc (-δ) δ) :
      (h : ℝ)^2 / 4 * ‖poly N b t‖^2 ≤ ‖poly (N + h) (moving N h b) t‖^2 := by
    have ht' : |t| ≤ δ := abs_le.mpr ht
    have hb := box_lower ((mul_le_mul_of_nonneg_left ht'
      (by positivity : 0 ≤ 6 * (h : ℝ))).trans hwidth)
    rw [poly_moving_mul, norm_mul, mul_pow]
    have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ) / 2) hb 2
    rw [show (h : ℝ)^2 / 4 = ((h : ℝ) / 2)^2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  let F (t : ℝ) := ‖poly (N + h) (moving N h b) t‖^2
  have hF : Continuous F := (poly_cont _ _).norm.pow 2
  have hpolyper : Function.Periodic (poly (N + h) (moving N h b)) 1 := by
    intro t
    unfold poly
    apply Finset.sum_congr rfl
    intro m _
    have hm : phase (m : ℝ) = 1 := by
      simpa only [Int.cast_natCast] using phase_int (m : ℤ)
    rw [mul_add, phase_add, mul_one, hm, mul_one]
  have hper : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    rw [hpolyper t]
  calc
    _ = ∫ t in (-δ)..δ, (h : ℝ)^2 / 4 * ‖poly N b t‖^2 :=
      (intervalIntegral.integral_const_mul _ (fun t : ℝ => ‖poly N b t‖^2)).symm
    _ ≤ ∫ t in (-δ)..δ, F t :=
      intervalIntegral.integral_mono_on hre
        ((continuous_const.mul ((poly_cont _ _).norm.pow 2)).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) hline
    _ ≤ ∫ t in (-(1/2):ℝ)..(-(1/2)+1), F t :=
      intervalIntegral.integral_mono_interval (by linarith) hre (by linarith)
        (Filter.Eventually.of_forall (fun _ => by dsimp [F]; positivity)) (hF.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..1, F t := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (-(1/2)) 0
    _ = _ := parseval _ _

end GoldbachWindow

end GoldbachDiscreteWindowEstimate

section GoldbachMinorArcAbelTail

open scoped BigOperators

theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ : ℝ) (K : ℕ)
    (hθ : 0 < |θ - (round θ : ℝ)|) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (2 * |θ - (round θ : ℝ)|) := by
  let k : ℤ := round θ
  let d : ℝ := θ - (k : ℝ)
  let z : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
  have hpos : 0 < |d| := hθ
  have habs : |d| ≤ 1 / 2 := abs_sub_round θ
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) := by
    have hsplit :
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [d]
      push_cast
      ring
    dsimp only [z]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
  have hsin : 2 * |d| ≤ |Real.sin (Real.pi * d)| := calc
    _ = 2 / Real.pi * |Real.pi * d| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * |d| ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * d) / 2 = Real.pi * d by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hsin]
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod : ‖∑ j ∈ Finset.range K, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ Finset.range K, z ^ j‖ * (4 * |d|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z^j := by
    have he : (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (j : ℂ) * ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    simpa only [z, he] using Complex.exp_nat_mul
      ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) j
  simp_rw [hterm]
  change ‖∑ j ∈ Finset.range K, z ^ j‖ ≤ 1 / (2 * |d|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
  nlinarith only [hscaled]


open MeasureTheory

theorem goldbach_periodic_integral_mul_nat
    (g : ℝ → ℝ) (hg : Function.Periodic g 1)
    (hi : IntervalIntegrable g volume 0 1) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, g ((m : ℝ) * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hperiod := hg.intervalIntegral_add_zsmul_eq (m : ℤ) 0
    (fun a b => hg.intervalIntegrable₀ (by norm_num) hi a b)
  have hscaled : (∫ t in (0 : ℝ)..(m : ℝ), g t) =
      (m : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using hperiod
  rw [intervalIntegral.integral_comp_mul_left g hmR, mul_zero, mul_one, hscaled,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]


open Set

noncomputable def goldbach_round_tail (δ x : ℝ) : ℝ :=
  if δ ≤ |x - (round x : ℝ)| then 1 / |x - (round x : ℝ)| ^ 2 else 0

theorem goldbach_round_tail_periodic (δ : ℝ) : Function.Periodic (goldbach_round_tail δ) 1 := by
  intro x
  simp only [goldbach_round_tail, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

theorem goldbach_round_tail_integral (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    IntervalIntegrable (goldbach_round_tail δ) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, goldbach_round_tail δ x) = 2 / δ - 4 := by
  let g := goldbach_round_tail δ
  let f : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  have hr {x : ℝ} (hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) : round x = 0 :=
    round_eq_zero_iff.2 ⟨hx.1.le, hx.2⟩
  have hpow (x : ℝ) : f x = 1 / |x| ^ 2 := by
    simp [f, zpow_neg, sq_abs, one_div]
  have heL : (Ioo (-(1 / 2 : ℝ)) (-δ)).EqOn g f := by
    intro x hx
    have hxr : x < 1 / 2 := by linarith only [hx.2, hδ]
    have hx0 : x < 0 := by linarith only [hx.2, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_neg hx0]; linarith only [hx.2]
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hx.1,hxr⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heR : (Ioo δ (1 / 2 : ℝ)).EqOn g f := by
    intro x hx
    have hxl : -(1 / 2 : ℝ) < x := by linarith only [hx.1, hδ]
    have hx0 : 0 < x := by linarith only [hx.1, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_pos hx0]; exact hx.1.le
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hxl,hx.2⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heC : (Ioo (-δ) δ).EqOn g (fun _ : ℝ => (0 : ℝ)) := by
    intro x hx
    have hx₁ : -(1 / 2 : ℝ) < x := by linarith only [hd, hx.1]
    have hx₂ : x < (1 / 2 : ℝ) := hx.2.trans_le hd
    have hxd : |x| < δ := abs_lt.2 ⟨hx.1, hx.2⟩
    simp only [g, goldbach_round_tail, hr ⟨hx₁,hx₂⟩, Int.cast_zero, sub_zero,
      ite_eq_right hxd.not_ge]
  have hAway (l r : ℝ) (hab : l ≤ r) (h0 : (0 : ℝ) ∉ Icc l r) (he : (Ioo l r).EqOn g f) :
      IntervalIntegrable g volume l r ∧ (∫ x in l..r, g x) = l⁻¹ - r⁻¹ := by
    have hz : (0 : ℝ) ∉ uIcc l r := by simpa only [uIcc_of_le hab] using h0
    have hIf : IntervalIntegrable f volume l r :=
      intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)
    refine ⟨hIf.congr_uIoo (by simpa only [uIoo_of_le hab] using he.symm), ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hab he]
    change (∫ x in l..r, x ^ (-2 : ℤ)) = _
    rw [integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num
    ring
  obtain ⟨hIL,hVL⟩ := hAway (-(1/2)) (-δ) (by linarith only [hd])
    (by intro hz; have hh := (mem_Icc.mp hz).2; linarith only [hh,hδ]) heL
  obtain ⟨hIR,hVR⟩ := hAway δ (1/2) hd
    (by intro hz; have hh := (mem_Icc.mp hz).1; linarith only [hh,hδ]) heR
  have hcent : -δ ≤ δ := by linarith only [hδ]
  have hIC : IntervalIntegrable g volume (-δ) δ :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (-δ) δ).congr_uIoo
      (by simpa only [uIoo_of_le hcent] using heC.symm)
  have hVC : (∫ x in -δ..δ, g x) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hcent heC]
    exact intervalIntegral.integral_zero
  have hp := goldbach_round_tail_periodic δ
  have hiBase : IntervalIntegrable g volume (-(1/2)) (1/2) := hIL.trans (hIC.trans hIR)
  have hBaseEnd : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  have hInt : IntervalIntegrable g volume 0 1 :=
    hp.intervalIntegrable (by norm_num) (t := -(1/2 : ℝ)) (by simpa only [hBaseEnd] using hiBase) 0 1
  refine ⟨hInt, ?_⟩
  have hperiod := hp.intervalIntegral_add_eq (-(1/2 : ℝ)) 0
  change (∫ x in (0 : ℝ)..1, g x) = _
  rw [show (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-(1/2 : ℝ))..(1/2), g x by
      simpa only [hBaseEnd, zero_add] using hperiod.symm,
      ← intervalIntegral.integral_add_adjacent_intervals hIL (hIC.trans hIR),
      ← intervalIntegral.integral_add_adjacent_intervals hIC hIR,
      hVL, hVC, hVR]
  norm_num [inv_neg, div_eq_mul_inv]
  ring

theorem goldbach_sum_Icc_one_eq_shifted_range {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, f j) = ∑ j ∈ Finset.range K, f (j+1) := by
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

theorem goldbach_exponential_shifted_range_norm (θ : ℝ) (K : ℕ) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * ((j+1 : ℕ) : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ =
      ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ := by
  let e : ℕ → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hshift (j : ℕ) : e (j+1) = e 1 * e j := by
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hunit : ‖e 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs : (∑ j ∈ Finset.range K, e (j+1)) = e 1 * (∑ j ∈ Finset.range K, e j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hshift j)
  change ‖∑ j ∈ Finset.range K, e (j+1)‖ = ‖∑ j ∈ Finset.range K, e j‖
  rw [hs, norm_mul, hunit, one_mul]

theorem goldbach_positive_exponential_prefix_norm (θ : ℝ) (K : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ =
      ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ := by
  rw [goldbach_sum_Icc_one_eq_shifted_range]
  exact goldbach_exponential_shifted_range_norm θ K

theorem goldbach_norm_weighted_prefix_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (w : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hw : Monotone w) (hw₀ : ∀ j, 0 ≤ w j) (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ K, ‖∑ j ∈ Finset.range n, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range K, w j • a j‖ ≤ 2 * w (K-1) * B := by
  have htel (N : ℕ) :
      (∑ j ∈ Finset.range N, (w (j+1) - w j)) = w N - w 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hlead :
      ‖w (K-1) • (∑ j ∈ Finset.range K, a j)‖ ≤ w (K-1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]
    exact mul_le_mul_of_nonneg_left (hprefix K le_rfl) (hw₀ _)
  have hrest :
      ‖∑ j ∈ Finset.range (K-1), (w (j+1) - w j) • (∑ i ∈ Finset.range (j+1), a i)‖
        ≤ (w (K-1)-w 0) * B := by
    calc
      _ ≤ ∑ j ∈ Finset.range (K-1),
          ‖(w (j+1)-w j) • (∑ i ∈ Finset.range (j+1), a i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (K-1), (w (j+1)-w j)*B := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j + 1 ≤ K := by
          have := Finset.mem_range.mp hj
          omega
        have hdiff : 0 ≤ w (j+1)-w j := sub_nonneg.mpr (hw (Nat.le_succ j))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hprefix (j+1) hj') hdiff
      _ = _ := by rw [← Finset.sum_mul, htel]
  rw [Finset.sum_range_by_parts]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ w (K-1)*B + (w (K-1)-w 0)*B := by exact add_le_add hlead hrest
    _ = (2*w (K-1)-w 0)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (hw₀ 0)) hB

theorem goldbach_log_exponential_prefix_bound (θ B : ℝ) (K : ℕ) (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ K,
      ‖∑ j ∈ Finset.range n, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖∑ j ∈ Finset.Icc 1 K,
      (Real.log (j : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * Real.log (K : ℝ) * B := by
  let e : ℕ → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  let w : ℕ → ℝ := fun j => Real.log ((j+1 : ℕ) : ℝ)
  have hw : Monotone w := by
    intro i j hij
    dsimp [w]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hw₀ (j : ℕ) : 0 ≤ w j :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 1))
  have hshifted (n : ℕ) (hn : n ≤ K) :
      ‖∑ j ∈ Finset.range n, e (j+1)‖ ≤ B := by
    calc
      _ = ‖∑ j ∈ Finset.range n, e j‖ := goldbach_exponential_shifted_range_norm θ n
      _ ≤ _ := hprefix n hn
  have hreindex :
      (∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) * e j) =
        ∑ j ∈ Finset.range K, w j • e (j+1) := by
    simpa only [w, Complex.real_smul] using
      goldbach_sum_Icc_one_eq_shifted_range (fun j => (Real.log (j : ℝ) : ℂ) * e j) K
  change ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) * e j‖ ≤ _
  rw [hreindex]
  by_cases hK : K = 0
  · simp [hK]
  · have hterm : w (K-1) = Real.log (K : ℝ) := by
      dsimp [w]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
    simpa only [hterm] using
      goldbach_norm_weighted_prefix_le (fun j => e (j+1)) w K B hw hw₀ hB hshifted

theorem goldbach_truncated_square_comparison (F : ℝ → ℝ) (hF : Continuous F)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|)
    (hpoint : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      F t ≤ A * (1 / |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)| ^ 2)) :
    (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ A * (2/δ - 4) := by
  let g := goldbach_round_tail δ
  have hi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable 0 1
  have hiind : IntervalIntegrable (s.indicator F) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi).indicator hs
  obtain ⟨hiUnit, hvalue⟩ := goldbach_round_tail_integral δ hδ hd
  have hp := goldbach_round_tail_periodic δ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hiWide : IntervalIntegrable g volume 0 (m : ℝ) :=
    hp.intervalIntegrable₀ one_ne_zero hiUnit 0 (m : ℝ)
  have hiScaled : IntervalIntegrable (fun t => g ((m : ℝ) * t)) volume 0 1 := by
    simpa only [zero_div, div_self hmR] using hiWide.comp_mul_left (c := (m : ℝ))
  have hnonneg (t : ℝ) : 0 ≤ g t := by dsimp [g, goldbach_round_tail]; split <;> positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, A * g ((m : ℝ)*t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hiind (hiScaled.const_mul A)
      intro t ht
      by_cases hb : t ∈ s
      · rw [indicator_of_mem hb]
        dsimp [g]
        rw [goldbach_round_tail, ite_eq_left (hcut t ht hb)]
        exact hpoint t ht hb
      · rw [indicator_of_notMem hb]
        exact mul_nonneg hA (hnonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        goldbach_periodic_integral_mul_nat g hp hiUnit m hm, hvalue]

theorem goldbach_geometric_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.range K,
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 1 / (2 * δ) := by
  let F : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.range K,
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ (1/4 : ℝ) * (2/δ - 4) := by
    apply goldbach_truncated_square_comparison F hF (1/4) (by norm_num) m hm δ hδ hd s hs hcut
    intro t ht hb
    have hpos := hδ.trans_le (hcut t ht hb)
    have hgeo := goldbach_geometric_sum_le_inv_twice_round_distance ((m : ℝ)*t) K hpos
    let d : ℝ := |(m : ℝ)*t - (round ((m : ℝ)*t) : ℝ)|
    have hn : 0 < d := hpos
    calc
      _ ≤ (1 / (2 * d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
      _ = (1/4 : ℝ) * (1 / d^2) := by
        field_simp [hn.ne']
        ring
  change (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ _
  have hEq : (1/4 : ℝ) * (2/δ - 4) = 1/(2*δ) - 1 := by
    field_simp [hδ.ne']
    ring
  rw [hEq] at hI
  linarith only [hI]

theorem goldbach_positive_exponential_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.Icc 1 K,
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 1 / (2 * δ) := by
  simp_rw [goldbach_positive_exponential_prefix_norm]
  exact goldbach_geometric_tail_l2 K m hm δ hδ hd s hs hcut

theorem goldbach_log_exponential_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 2 * Real.log (K : ℝ)^2 / δ := by
  let F : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  let A : ℝ := Real.log (K : ℝ)^2
  have hA : 0 ≤ A := sq_nonneg _
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ A * (2/δ - 4) := by
    apply goldbach_truncated_square_comparison F hF A hA m hm δ hδ hd s hs hcut
    intro t ht hb
    have hpos := hδ.trans_le (hcut t ht hb)
    let d : ℝ := |(m : ℝ)*t - (round ((m : ℝ)*t) : ℝ)|
    have hn : 0 < d := hpos
    have hgeo := goldbach_log_exponential_prefix_bound ((m : ℝ)*t) (1/(2*d)) K
      (by positivity) (fun n _ => goldbach_geometric_sum_le_inv_twice_round_distance ((m : ℝ)*t) n hpos)
    have hEq : 2 * Real.log (K : ℝ) * (1/(2*d)) = Real.log (K : ℝ)/d := by
      field_simp [hn.ne']
    rw [hEq] at hgeo
    calc
      _ ≤ (Real.log (K : ℝ)/d)^2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
      _ = A * (1/d^2) := by dsimp [A]; rw [div_pow,one_div,div_eq_mul_inv]
  change (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ _
  calc
    _ ≤ A * (2/δ - 4) := hI
    _ ≤ A * (2/δ) := mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hA
    _ = _ := by dsimp [A]; ring

end GoldbachMinorArcAbelTail

section FrontierMedcoreModelHelpers

open scoped BigOperators ComplexConjugate

theorem frontierMedcoreWeightedPrefixLower (a w : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hw : Antitone w) (hw₀ : ∀ j, 0 ≤ w j)
    (hPrefix : ∀ m ≤ K, -B ≤ ∑ j ∈ Finset.range m, a j) :
    -(B * w 0) ≤ ∑ j ∈ Finset.range K, w j * a j := by
  have hTel (N : ℕ) :
      (∑ j ∈ Finset.range N, (w (j+1) - w j)) = w N - w 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hLast : -B * w (K-1) ≤ w (K-1) * (∑ j ∈ Finset.range K, a j) := by
    rw [mul_comm (-B)]
    exact mul_le_mul_of_nonneg_left (hPrefix K le_rfl) (hw₀ _)
  have hRest :
      (∑ j ∈ Finset.range (K-1),
        (w (j+1) - w j) * (∑ i ∈ Finset.range (j+1), a i)) ≤ (w (K-1) - w 0) * -B := by
    calc
      _ ≤ ∑ j ∈ Finset.range (K-1), (w (j+1) - w j) * -B := by
        apply Finset.sum_le_sum
        intro j hj
        have hjK : j + 1 ≤ K := by
          have := Finset.mem_range.mp hj
          omega
        exact mul_le_mul_of_nonpos_left (hPrefix (j+1) hjK)
          (sub_nonpos.mpr (hw (Nat.le_succ j)))
      _ = _ := by rw [← Finset.sum_mul, hTel]
  change -(B * w 0) ≤ ∑ j ∈ Finset.range K, w j • a j
  rw [Finset.sum_range_by_parts]
  simp only [smul_eq_mul]
  calc
    _ = -B * w (K-1) - (w (K-1) - w 0) * -B := by ring
    _ ≤ _ := sub_le_sub hLast hRest

private noncomputable def frontierMedcorePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem frontierMedcoreKernelReflection (n : ℕ) (β : ℝ) :
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let K := ∑ k ∈ Finset.range (n+1), E ((k : ℝ) * β)
    K^2 * E (-(n : ℝ) * β) = (Complex.normSq K : ℂ) := by
  dsimp only
  let F : ℕ → ℂ := fun k => frontierMedcorePhase ((k : ℝ) * β)
  change (∑ k ∈ Finset.range (n+1), F k)^2 * frontierMedcorePhase (-(n : ℝ) * β) =
    (Complex.normSq (∑ k ∈ Finset.range (n+1), F k) : ℂ)
  have hPhaseAdd (x y : ℝ) : frontierMedcorePhase (x + y) =
      frontierMedcorePhase x * frontierMedcorePhase y := by
    unfold frontierMedcorePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hPhaseConj (x : ℝ) : conj (frontierMedcorePhase x) = frontierMedcorePhase (-x) := by
    unfold frontierMedcorePhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hConj : (∑ k ∈ Finset.range (n+1), F k) * frontierMedcorePhase (-(n : ℝ) * β) =
      conj (∑ k ∈ Finset.range (n+1), F k) := by
    rw [Finset.sum_mul, map_sum, ← Finset.sum_range_reflect (fun k => F k * _)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hIdx : n + 1 - 1 - k = n - k := by omega
    rw [hIdx]
    dsimp only [F]
    rw [← hPhaseAdd, hPhaseConj, Nat.cast_sub hk']
    congr 1
    ring
  rw [pow_two, mul_assoc, hConj, Complex.normSq_eq_conj_mul_self, mul_comm]

end FrontierMedcoreModelHelpers

section GoldbachGRHWindowParseval

open scoped BigOperators ComplexConjugate
open Finset

namespace GoldbachGRHWindow

noncomputable section

private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖ ^ 2) =
      ∑ r : A, D r * ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

variable {q : ℕ} [NeZero q]

local instance : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

theorem additive_energy (f : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖∑ r : ZMod q, f r * ZMod.stdAddChar (a * r)‖ ^ 2) =
      (q : ℝ) * ∑ r : ZMod q, ‖f r‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply norm_energy_of_columns (fun r a => ZMod.stdAddChar (a * r)) (fun _ => (q : ℝ))
  intro r s
  have hc (z : ZMod q) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [AddChar.map_neg_eq_inv]
    exact (Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply])).symm
  simp only [hc, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  by_cases h : r = s
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    have hne : -r + s ≠ 0 := by
      simpa only [sub_eq_add_neg, add_comm] using (sub_ne_zero.mpr (fun he : s = r => h he.symm) : s - r ≠ 0)
    calc
      _ = ∑ a : ZMod q, ZMod.stdAddChar ((-r + s) * a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
      _ = 0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hne)

omit [NeZero q] in
private theorem char_conj_of_unit (χ : DirichletCharacter ℂ q) {r : ZMod q}
    (hr : IsUnit r) : conj (χ r) = χ r⁻¹ := by
  have hχr : χ r ≠ 0 := (hr.map χ).ne_zero
  have hi : χ r⁻¹ = (χ r)⁻¹ := by
    calc
      _ = χ r⁻¹ * (χ r * (χ r)⁻¹) := by rw [mul_inv_cancel₀ hχr, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit r hr, map_one, one_mul]
  exact (MulChar.star_apply' χ r).trans ((MulChar.inv_apply_eq_inv' χ r).trans hi.symm)

theorem multiplicative_energy (f : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, f r * χ r‖ ^ 2) =
      (q.totient : ℝ) * ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖f r‖ ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  have hParseval := norm_energy_of_columns (fun r (χ : DirichletCharacter ℂ q) => χ r)
    (fun r : ZMod q => if IsUnit r then (q.totient : ℝ) else 0)
    (f := f) (by
      intro r s
      by_cases hr : IsUnit r
      · simp only [char_conj_of_unit _ hr, ite_eq_left hr, Complex.ofReal_natCast]
        exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr s
      · simp [hr, MulChar.map_nonunit _ hr])
  rw [hParseval]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r <;> simp [hr]

/-- The additive coefficient of the unit-uniform residue distribution. -/
noncomputable def additiveModel (q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))) / (q.totient : ℂ)

private noncomputable def residueSum (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

private noncomputable def residueError (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  residueSum I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

private theorem sum_residueSum_mul (I : Finset ℕ) (w : ℕ → ℂ) (K : ZMod q → ℂ) :
    (∑ r : ZMod q, residueSum I w r * K r) =
      ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
        w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [residueSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

private theorem sum_if_isUnit (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  rw [← Finset.sum_filter]
  have hs : (univ : Finset (ZMod q)).filter IsUnit =
      (univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r
    simp [IsUnit]
  rw [hs, Finset.sum_map]
  rfl

private theorem residueError_character (I : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, residueError I w r * χ r) =
      (∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0) := by
  classical
  unfold residueError
  simp only [sub_mul, Finset.sum_sub_distrib, sum_residueSum_mul]
  congr 1
  have hs : (∑ r : ZMod q, (if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0) * χ r) =
      ((I.card : ℂ) / (q.totient : ℂ)) * (∑ r : ZMod q, χ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · simp [hr]
    · simp [hr, MulChar.map_nonunit χ hr]
  rw [hs]
  by_cases hχ : χ = 1
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, ite_eq_left rfl]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, ite_eq_right hχ]

private theorem residueError_additive (I : Finset ℕ) (w : ℕ → ℂ) (a : ZMod q) :
    (∑ r : ZMod q, residueError I w r * ZMod.stdAddChar (a * r)) =
      ∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a) := by
  classical
  simp only [residueError, sub_mul, Finset.sum_sub_distrib, sum_residueSum_mul]
  congr 1
  calc
    _ = ((I.card : ℂ) / (q.totient : ℂ)) *
        (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r <;> simp [hr]
    _ = _ := by
      rw [sum_if_isUnit, Finset.sum_const, nsmul_eq_mul]
      unfold additiveModel
      simp only [div_eq_mul_inv]
      ring

/-- Squared short-window error at all additive numerators, from uniform
    individual character bounds and an absolute mass bound at nonunits. -/
theorem sum_additive_window_error_sq_le (I : Finset ℕ) (w : ℕ → ℂ)
    (B P : ℝ) (_hB : 0 ≤ B) (_hP : 0 ≤ P)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0)‖ ≤ B)
    (hnon : (∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖w k‖) ≤ P) :
    (∑ a : ZMod q,
      ‖∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a)‖ ^ 2) ≤
      (q : ℝ) * (B ^ 2 + P ^ 2) := by
  classical
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hUnit : (∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖residueError I w r‖ ^ 2) ≤
      B ^ 2 := by
    apply le_of_mul_le_mul_left _ hφ
    rw [← multiplicative_energy]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, B ^ 2 := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [residueError_character]
        exact pow_le_pow_left₀ (norm_nonneg _) (hχ χ) 2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard]
  let V : Finset (ZMod q) := univ.filter (fun r => ¬ IsUnit r)
  have hV : (∑ r ∈ V, ‖residueError I w r‖) ≤ P := by
    calc
      _ ≤ ∑ r ∈ V, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), ‖w k‖ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (Finset.mem_filter.mp hr).2
        simpa [residueError, hr', residueSum] using
          norm_sum_le (I.filter (fun k : ℕ => (k : ZMod q) = r)) w
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖w k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp [V]
      _ ≤ _ := hnon
  have hNonUnit : (∑ r ∈ V, ‖residueError I w r‖ ^ 2) ≤ P ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  simp_rw [← residueError_additive]
  rw [additive_energy]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (univ : Finset (ZMod q))) (p := IsUnit)]
  exact add_le_add hUnit hNonUnit

/-- The additive kernel written with the phase convention used in the frozen theorem. -/
theorem stdAddChar_mul_nat (a : ZMod q) (k : ℕ) :
    ZMod.stdAddChar (a * (k : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((k : ℝ) * ((a.val : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
        Complex.I) := by
  have ha : (↑(a.val * k) : ZMod q) = a * (k : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  calc
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (↑(a.val * k) : ℂ) / q) := by
      rw [← ha]
      simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := q) (a.val * k : ℕ)
    _ = _ := by
      congr 1
      push_cast
      ring

/-- Write the character of two natural residues without reducing either natural number. -/
theorem stdAddChar_nat_pair (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * k : ℕ)
  push_cast at h
  rw [h]
  congr 1
  push_cast
  ring

/-- Express the unit-model coefficient as the exact reduced numerator sum
    occurring in the major-arc statements. -/
theorem additiveModel_eq_reduced_sum (a : ℕ) :
    additiveModel q (a : ZMod q) =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        Complex.exp (((2 * Real.pi * ((a : ℝ) * (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
          Complex.I)) / (q.totient : ℂ) := by
  unfold additiveModel
  congr 1
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := Finset.mem_filter.mp hr
    let hrunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hrunit.unit, Finset.mem_univ _, by
      rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (Finset.mem_range.mp hrange)]⟩
  · intro u _
    rw [← stdAddChar_nat_pair (q := q) a ((u : ZMod q).val), ZMod.natCast_zmod_val]

/-- A reduced numerator changes only the order of the same unit residues. -/
theorem additiveModel_of_unit (a : ZMod q) (ha : IsUnit a) :
    additiveModel q a = additiveModel q 1 := by
  unfold additiveModel
  apply congrArg (fun z : ℂ => z / (q.totient : ℂ))
  let e : (ZMod q)ˣ ≃ (ZMod q)ˣ := Equiv.mulLeft ha.unit
  refine Fintype.sum_equiv e (fun u => ZMod.stdAddChar (a * (u : ZMod q)))
    (fun u => ZMod.stdAddChar (1 * (u : ZMod q))) ?_
  intro u
  change ZMod.stdAddChar (a * (u : ZMod q)) =
    ZMod.stdAddChar (1 * (((ha.unit * u) : (ZMod q)ˣ) : ZMod q))
  rw [one_mul, Units.val_mul, IsUnit.unit_spec]

/-- Prime-logarithmic weights, represented in the complex field. -/
noncomputable def primeLog (k : ℕ) : ℂ :=
  ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ)

/-- A prime in a nonunit residue must divide the modulus. Its total
    logarithmic mass in any window is at most the logarithm of the modulus. -/
theorem primeLog_nonunit_mass_le (I : Finset ℕ) :
    (∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖primeLog k‖) ≤
      Real.log (q : ℝ) := by
  let J := I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q))
  change (∑ k ∈ J, ‖primeLog k‖) ≤ _
  have hsub : J.filter Nat.Prime ⊆ q.primeFactors := by
    intro k hk
    obtain ⟨hkJ, hp⟩ := Finset.mem_filter.mp hk
    have hnu := (Finset.mem_filter.mp hkJ).2
    have hd : k ∣ q := by
      by_contra hnd
      exact hnu ((ZMod.isUnit_iff_coprime k q).mpr ((hp.coprime_iff_not_dvd).mpr hnd))
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne q⟩
  calc
    _ = ∑ k ∈ J.filter Nat.Prime, Real.log (k : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : Nat.Prime k
      · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hp.pos)
        simp only [primeLog, ite_eq_left hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk)]
      · simp [primeLog, hp]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
      symm
      exact Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ _ := by
      apply Real.log_le_log (Finset.prod_pos fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

end

end GoldbachGRHWindow

end GoldbachGRHWindowParseval

section GoldbachGRHBandBase

/- The arithmetic foundation is adapted from muxkin's goldbach-proofs PR #2458,
   commit 25c1ef60495052eb22212b5560f90bbc6a4a0917 (Apache-2.0).
   Its source notes attributing earlier components are retained below. -/

/- The finite Ramanujan identities, kernel identities, CRT and prime-power computations
used below adapt DFQDZZ's goldbach-proofs PR #316, commit
e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0). Original credits are
retained with the corresponding sections. The multiplicative averaging, sieve estimates,
convolution bounds and the moving-modulus-window argument are derived below. -/

section

/-!
# An explicit lower bound for the Ramanujan-weighted major-arc model

The arithmetic and kernel estimates below are extracted from DFQDZZ's
goldbach-proofs PR #316 (commit e4ab24712555ae8c2c926adf19d368a9fb392c35,
Apache-2.0). The CRT and prime-power computations are credited below.
The estimate applies to every positive even target.
-/

open Finset Filter MeasureTheory

namespace GoldbachExplicitModeledMajor
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def cutoff (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def kernel (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (n + 1), phase ((k : ℝ) * β)

def width (n q : ℕ) : ℝ := (cutoff n : ℝ) / ((q : ℝ) * n)

def kernelMass (n : ℕ) (b : ℝ) : ℝ := ∫ β in -b..b, ‖kernel n β‖ ^ 2

private theorem continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel phase
  fun_prop

theorem kernelMass_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    kernelMass n u ≤ kernelMass n v :=
  intervalIntegral.integral_mono_interval (neg_le_neg huv) (by linarith) huv
    (Eventually.of_forall fun _ => sq_nonneg _) (((continuous_kernel n).norm.pow 2).intervalIntegrable _ _)

private theorem kernel_on_zero_arc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / (6 * (n : ℝ)))) : (n : ℝ) / 2 ≤ ‖kernel n t‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnt := (le_div_iff₀ (show 0 < 6 * (n : ℝ) by positivity)).mp ht.2
  have hc (k : ℕ) (hk : k ∈ range (n + 1)) :
      1 / 2 ≤ (phase ((k : ℝ) * t)).re := by
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    · linarith [Real.pi_pos]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkt := mul_le_mul_of_nonneg_right hk' ht.1
    nlinarith only [mul_le_mul_of_nonneg_left hnt Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hkt Real.pi_pos.le]
  calc
    _ ≤ ∑ _k ∈ range (n + 1), (1 / 2 : ℝ) := by simp; linarith
    _ ≤ ∑ k ∈ range (n + 1), (phase ((k : ℝ) * t)).re := sum_le_sum hc
    _ = (kernel n t).re := by rw [kernel, Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

/-- Each width at least 1/(6n) captures a positive linear amount of the model's mass. -/
theorem kernelMass_floor {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 / (6 * (n : ℝ)) ≤ b) :
    (n : ℝ) / 24 ≤ kernelMass n b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := 1 / (6 * (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb0 : 0 ≤ b := hu.trans hb
  have hc := (continuous_kernel n).norm.pow 2
  calc
    _ = ∫ _t in (0 : ℝ)..u, ((n : ℝ) / 2) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, u]
      field_simp
      ring
    _ ≤ ∫ t in (0 : ℝ)..u, ‖kernel n t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hu (by simp) (hc.intervalIntegrable _ _) fun _ ht =>
        pow_le_pow_left₀ (by positivity) (kernel_on_zero_arc hn ht) 2
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_nonpos.mpr hb0) hu hb
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)

theorem cutoff_positive (n : ℕ) : 1 ≤ cutoff n :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)).ne')

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

end
end GoldbachExplicitModeledMajor

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachExplicitModeledMajor.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachExplicitModeledMajor.RamanujanCRT
namespace GoldbachExplicitModeledMajor.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachExplicitModeledMajor.RamanujanPower

namespace GoldbachExplicitModeledMajor

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

theorem ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

private theorem ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

def localCoefficient (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

def coefficient (q n : ℕ) : ℂ := (ram q 1 / (q.totient : ℂ)) ^ 2 * conj (ram q n)

theorem coefficient_one (n : ℕ) : coefficient 1 n = 1 := by simp [coefficient, ram_one]

theorem coefficient_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    coefficient (q * r) n = coefficient q n * coefficient r n := by
  unfold coefficient
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

theorem coefficient_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coefficient p n = (localCoefficient p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coefficient, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoefficient, hd] <;> field_simp

theorem coefficient_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coefficient (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coefficient, h]

end
end GoldbachExplicitModeledMajor

namespace GoldbachExplicitModeledMajor

open Finset

noncomputable section
theorem coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

theorem coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]


end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor
noncomputable section

private theorem coprime_prod_factors {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ r∈s, r.Prime) (hps : p∉s) : p.Coprime (∏ r∈s, r) :=
  Nat.coprime_prod_right_iff.mpr (fun r hr => (Nat.coprime_primes hp (hs r hr)).mpr (fun e => hps (e ▸ hr)))

theorem coeff_norm_le (q n : ℕ) (hq : 0<q) :
    ‖coefficient q n‖ ≤ 1/(q.totient:ℝ) := by
  by_cases hsf : Squarefree q
  · suffices H : ∀ s : Finset ℕ, (∀ p∈s, p.Prime) →
        ‖coefficient (∏ p∈s, p) n‖ ≤ 1/((∏ p∈s, p).totient:ℝ) by
      simpa only [Nat.prod_primeFactors_of_squarefree hsf] using H q.primeFactors
        (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coefficient_one]
    | @insert p s hp ih =>
      intro hs
      have hprime := hs p (mem_insert_self ..)
      have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
      have hc := coprime_prod_factors hprime hs' hp
      have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).pos
      rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,Nat.cast_mul,norm_mul,
        coefficient_prime hprime, Complex.norm_real,Real.norm_eq_abs]
      have hR : (2:ℝ)≤p := by exact_mod_cast hprime.two_le
      have hp1 : 0≤(p:ℝ)-1 := by linarith
      have hf : |localCoefficient p n| ≤ 1/(p.totient:ℝ) := by
        rw [Nat.totient_prime hprime,Nat.cast_sub hprime.one_le,Nat.cast_one]
        dsimp [localCoefficient]
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_neg,abs_of_nonneg (by positivity)]
          apply one_div_le_one_div_of_le (by linarith)
          nlinarith [mul_nonneg (show 0≤(p:ℝ)-1 by linarith) (show 0≤(p:ℝ)-2 by linarith)]
      exact (mul_le_mul hf (ih hs') (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [coefficient_not_squarefree n hq hsf, norm_zero]; positivity

theorem coeff_bad_prime (p r n : ℕ) (hp : p.Prime) (hpn : ¬p∣n) (hr : 0<r) :
    ‖coefficient (p*r) n‖ ≤ 1/((p:ℝ)-1)^2 * (1/(r.totient:ℝ)) := by
  by_cases hc : p.Coprime r
  · rw [coefficient_mul hp.pos hr hc,norm_mul,coefficient_prime hp,Complex.norm_real,Real.norm_eq_abs,
      localCoefficient,if_neg hpn,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (coeff_norm_le r n hr) (by positivity)
  · have hpr : p∣r := by simpa [hp.coprime_iff_not_dvd] using hc
    have hsf : ¬Squarefree (p*r) := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp h p hp (Nat.mul_dvd_mul_left _ hpr)
    rw [coefficient_not_squarefree n (Nat.mul_pos hp.pos hr) hsf,norm_zero]
    positivity

theorem good_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ p∣n) :
    coefficient (∏ p∈s, p) n = ((1/((∏ p∈s, p).totient:ℝ):ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_pos hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,←Complex.ofReal_mul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem bad_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ ¬p∣n) :
    coefficient (∏ p∈s, p) n =
      (((ArithmeticFunction.moebius (∏ p∈s, p):ℝ)/((∏ p∈s, p).totient:ℝ)^2:ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_neg hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,ArithmeticFunction.moebius_apply_prime hprime,←Complex.ofReal_mul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem coefficient_factorization (q n : ℕ) (hsq : Squarefree q) (hn : 0<n) :
    ∃ d m : ℕ, q=d*m ∧ d∣n ∧ m.Coprime n ∧
      coefficient q n = (((ArithmeticFunction.moebius m:ℝ)/((d.totient:ℝ)*(m.totient:ℝ)^2):ℝ):ℂ) := by
  classical
  let G := q.primeFactors.filter (fun p => p∣n)
  let B := q.primeFactors \ G
  let d := ∏ p∈G, p
  let m := ∏ p∈B, p
  have hG (p : ℕ) (hp : p∈G) : p.Prime ∧ p∣n := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,h2⟩
  have hB (p : ℕ) (hp : p∈B) : p.Prime ∧ ¬p∣n := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,fun hd => h2 (mem_filter.mpr ⟨h1,hd⟩)⟩
  have hqm : q=d*m := by
    have h := Finset.prod_sdiff (f:=id) (s₁:=G) (s₂:=q.primeFactors) (Finset.filter_subset ..)
    simpa [d,m,B,Nat.prod_primeFactors_of_squarefree hsq,mul_comm] using h.symm
  have hdn : d∣n := by
    have hsub : G ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(hG p hp).1,(hG p hp).2,hn.ne'⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset G n.primeFactors id hsub) (Nat.prod_primeFactors_dvd n)
  have hmn : m.Coprime n := Nat.coprime_prod_left_iff.mpr fun p hp => (hB p hp).1.coprime_iff_not_dvd.mpr (hB p hp).2
  refine ⟨d,m,hqm,hdn,hmn,?_⟩
  rw [hqm,coefficient_mul (prod_pos (fun p hp => (hG p hp).1.pos)) (prod_pos (fun p hp => (hB p hp).1.pos))
    (hmn.of_dvd_right hdn).symm, show coefficient d n = _ from good_product hG,
    show coefficient m n = _ from bad_product hB,←Complex.ofReal_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring
end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction GoldbachExplicitModeledMajor
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def smooth (n k : ℕ) : Prop := ∀ p ∈ k.primeFactors, p∣n
instance smoothDec (n k : ℕ) : Decidable (smooth n k) := by unfold smooth; infer_instance

def g (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k=0 then 0 else if smooth n k then 1 else 0,by simp⟩

@[simp] theorem g_one (n : ℕ) : g n 1=1 := by simp [g,smooth]
theorem g_mul (n a b : ℕ) : g n (a*b)=g n a*g n b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hs : smooth n (a*b) ↔ smooth n a ∧ smooth n b := by
    simp only [smooth,Nat.primeFactors_mul ha hb,mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨x,y⟩ p (h|h)
      · exact x p h
      · exact y p h
  simp only [g,coe_mk, mul_ne_zero ha hb,ha,hb,ite_false]
  by_cases h1 : smooth n a <;> by_cases h2 : smooth n b <;> simp [hs,h1,h2]
theorem g_mult (n : ℕ) : IsMultiplicative (g n) := ⟨g_one n, fun {_ _} _ => g_mul n _ _⟩
theorem g_prime (n p : ℕ) (hp : p.Prime) : g n p=if p∣n then 1 else 0 := by
  simp [g,smooth,hp.ne_zero,hp.primeFactors]

def F (n : ℕ) : ArithmeticFunction ℝ := ⟨fun q => (q:ℝ)*(coefficient q n).re,by simp⟩

theorem coeff_real {q : ℕ} (hq : 0<q) (n : ℕ) : coefficient q n = (((coefficient q n).re:ℝ):ℂ) := by
  by_cases hsf : Squarefree q
  · have he := coefficient_prime_product n q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hsf] at he
    rw [he]; rfl
  · rw [coefficient_not_squarefree n hq hsf]; simp
theorem F_mult (n : ℕ) : IsMultiplicative (F n) := by
  refine ⟨by simp [F,coefficient_one],fun {a b} hab => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hzero : (coefficient a n).im=0 := by rw [coeff_real ha.bot_lt n]; rfl
  simp [F,coefficient_mul ha.bot_lt hb.bot_lt hab,Complex.mul_re,hzero]
  ring
theorem F_prime (n p : ℕ) (hp : p.Prime) : F n p=(p:ℝ)*localCoefficient p n := by simp [F,coefficient_prime hp]
theorem F_higher (n p j : ℕ) (hp : p.Prime) : F n (p^(j+2))=0 := by simp [F,coefficient_higher_power hp j n]

def invG (n : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (g n)
def h (n : ℕ) : ArithmeticFunction ℝ := invG n * F n

theorem h_mult (n : ℕ) : IsMultiplicative (h n) :=
  (isMultiplicative_moebius.intCast.pmul (g_mult n)).mul (F_mult n)

theorem inverse_id (n : ℕ) : g n * invG n = 1 := by
  ext k
  have heq : (g n*invG n) k = g n k * (((ζ : ArithmeticFunction ℝ)*μ) k) := by
    simp only [ArithmeticFunction.mul_apply,Finset.mul_sum,invG,pmul_apply]
    apply Finset.sum_congr rfl
    intro ab hab
    have h0 : 0<ab.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hab)
    have hG : g n k=g n ab.1*g n ab.2 := (Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ g_mul n ab.1 ab.2
    rw [hG]
    simp [zeta_apply,h0.ne']; ring
  rw [heq,coe_zeta_mul_coe_moebius]
  by_cases hk : k=1 <;> simp [ArithmeticFunction.one_apply,hk]
theorem convolution (n : ℕ) : F n = g n*h n := by rw [h,←mul_assoc,inverse_id,one_mul]

theorem h_prime_recurrence (n p j : ℕ) (hp : p.Prime) :
    h n (p^(j+1))=F n (p^(j+1))-g n p*F n (p^j) := by
  let q := p^(j+1)
  have hq : q≠0 := pow_ne_zero _ hp.ne_zero
  let v := fun d : ℕ => invG n d * F n (q/d)
  have hv : h n q = ∑ d ∈ q.divisors, v d := by
    rw [h,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b : ℕ => invG n a * F n b)]
  have h1 : ({1,p}:Finset ℕ) ⊆ q.divisors := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hq⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by omega),hq⟩
  have hsum : ∑ d ∈ q.divisors,v d = ∑ d ∈ ({1,p}:Finset ℕ),v d := by
    symm; apply sum_subset h1
    intro d hd hn
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    by_cases hi0 : i=0
    · exfalso; apply hn; simp [he,hi0]
    by_cases hi1 : i=1
    · exfalso; apply hn; simp [he,hi1]
    have hm : μ d=0 := by rw [he, moebius_apply_prime_pow hp hi0,if_neg hi1]
    simp [v,invG,pmul_apply,intCoe_apply,hm]
  have hdiv : q/p=p^j := by dsimp [q]; rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  change h n q = _
  rw [hv,hsum,Finset.sum_insert (by simpa using hp.ne_one.symm : (1:ℕ)∉({p}:Finset ℕ)),Finset.sum_singleton]
  simp [v,invG,pmul_apply,intCoe_apply,moebius_apply_prime hp,hdiv,q]
  ring

theorem h_prime (n p : ℕ) (hp : p.Prime) : h n p =
    if p∣n then 1/((p:ℝ)-1) else -(p:ℝ)/((p:ℝ)-1)^2 := by
  have he := h_prime_recurrence n p 0 hp
  have he1 : F n 1=1 := (F_mult n).map_one
  simp only [Nat.zero_add,pow_one,pow_zero,he1,F_prime n p hp,g_prime n p hp,mul_one] at he
  rw [he]; dsimp [localCoefficient]
  have hr1 : (p:ℝ)-1≠0 := by
    have ht : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    linarith
  split_ifs <;> field_simp <;> ring
theorem h_square (n p : ℕ) (hp : p.Prime) : h n (p^2) =
    if p∣n then -(p:ℝ)/((p:ℝ)-1) else 0 := by
  have he := h_prime_recurrence n p 1 hp
  rw [F_higher n p 0 hp,pow_one,g_prime n p hp,F_prime n p hp] at he
  rw [he]; dsimp [localCoefficient]; split_ifs <;> ring
theorem h_cube (n p j : ℕ) (hp : p.Prime) : h n (p^(j+3))=0 := by
  have he := h_prime_recurrence n p (j+2) hp
  rw [F_higher n p j hp,show j+2+1=(j+1)+2 by omega,F_higher n p (j+1) hp] at he
  simpa [show j+2+1=j+3 by omega] using he

end
end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

private theorem pairPos {q : ℕ} {v : ℕ × ℕ} (hv : v ∈ q.divisorsAntidiagonal) : 0<v.1 ∧ 0<v.2 :=
  ⟨Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hv),
   Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hv)⟩

theorem unpair (U : ℕ) (F : ℕ×ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ q ∈ Icc 1 U, ∑ v ∈ q.divisorsAntidiagonal, F v) ≤
      ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := by
  classical
  let S := Icc 1 U
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro h; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), F v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), F v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ v ∈ S ×ˢ S, F v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hF v)
    _ = _ := Finset.sum_product _ _ _

theorem invSquares (U : ℕ) : (∑ k ∈ Icc 1 U, ((k:ℝ)^2)⁻¹) ≤ 2 := by
  rcases U with _ | u
  · simp
  · have hUU : 1≤u+1 := by omega
    have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : 1 ≠ 0) hUU
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hUU]
    norm_num at H ⊢
    linarith [show 0 ≤ ((u:ℝ)+1)⁻¹ by positivity]

theorem scaledInvSquares (X v U : ℕ) (hv : 0<v) :
    (X:ℝ) * (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2*v := by
  by_cases h : X<v
  · have hc : (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2 :=
      (sum_le_sum fun k _ => by split_ifs <;> first | rfl | positivity).trans (invSquares U)
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by exact_mod_cast (by omega : X*2 ≤ 2*v))
  have hm : 0<X/v := Nat.div_pos (by omega) hv
  have he : ∑ k ∈ Icc 1 U, (if X<v*k then ((k:ℝ)^2)⁻¹ else 0) =
      ∑ k ∈ Ioc (X/v) U, ((k:ℝ)^2)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_Icc,mem_Ioc,Nat.div_lt_iff_lt_mul hv]
    constructor <;> rintro h
    · exact ⟨by simpa [mul_comm] using h.2,h.1.2⟩
    · exact ⟨⟨by cases k <;> simp_all, h.2⟩,by simpa [mul_comm] using h.1⟩
  rw [he]
  by_cases hU : X/v≤U
  · have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) hm.ne' hU
    have hc := H.trans (sub_le_self _ (by positivity))
    have hlim := Nat.div_add_mod X v
    have hmod := Nat.mod_lt X hv
    have hle : X ≤ 2*v*(X/v) := by nlinarith only [hlim,hmod,Nat.mul_le_mul_left v hm]
    have hr : 0<((X/v:ℕ):ℝ) := by exact_mod_cast hm
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0≤(X:ℝ))).trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ hr]
    exact_mod_cast hle
  · simp [Finset.Ioc_eq_empty_of_le (by omega : U≤X/v)]

theorem totient_series (U : ℕ) : (∑ q ∈ Icc 1 U, 1/((q:ℝ)*q.totient)) ≤ 4 := by
  let F := fun ab : ℕ×ℕ => ((ab.1:ℝ)^2)⁻¹ * ((ab.2:ℝ)^2)⁻¹
  calc
    _ ≤ ∑ q ∈ Icc 1 U, ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hφ := Nat.totient_pos.mpr hq0
      have hcount : q ≤ q.divisors.card*q.totient := calc
        _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
        _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd => Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        _ = _ := by simp
      calc
        _ ≤ (q.divisors.card:ℝ)/(q:ℝ)^2 := by
          have hr : (0:ℝ)<q := by exact_mod_cast hq0
          have hφr : (0:ℝ)<q.totient := by exact_mod_cast hφ
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hc : (q:ℝ)≤q.divisors.card*q.totient := by exact_mod_cast hcount
          nlinarith only [mul_le_mul_of_nonneg_left hc hr.le]
        _ = ∑ ab ∈ q.divisorsAntidiagonal, ((q:ℝ)^2)⁻¹ := by
          rw [Nat.sum_divisorsAntidiagonal (fun _ _ => ((q:ℝ)^2)⁻¹)]; simp [div_eq_mul_inv]
        _ = _ := by
          apply sum_congr rfl; intro ab hab
          dsimp [F]
          rw [←(Nat.mem_divisorsAntidiagonal.mp hab).1,Nat.cast_mul,mul_pow,mul_inv]
    _ ≤ ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := unpair U F (by intro x; dsimp [F]; positivity)
    _ = (∑ a ∈ Icc 1 U, ((a:ℝ)^2)⁻¹)^2 := by dsimp [F]; rw [sq,Finset.sum_mul_sum]
    _ ≤ 4 := by
      have h := pow_le_pow_left₀ (by exact sum_nonneg (fun _ _ => by positivity)) (invSquares U) 2
      norm_num at h ⊢; exact h

theorem totient_tail (X v U : ℕ) (hv : 0<v) :
    (X:ℝ)*(∑ q ∈ Icc 1 U, if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ 8*v := by
  let F := fun ab : ℕ×ℕ => (1 / ((ab.1:ℝ)^2*ab.1.totient)) *
      (if X<v*ab.1*ab.2 then ((ab.2:ℝ)^2)⁻¹ else 0)
  have hF (x : ℕ×ℕ) : 0≤F x := by dsimp [F]; split_ifs <;> positivity
  have hh (q : ℕ) (hq : q ∈ Icc 1 U) :
      (if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
    by_cases h : X<v*q
    · rw [if_pos h]
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0:ℝ)<q := by exact_mod_cast hq0
      have hφR : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have he : ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ) = (q:ℝ) := by
        exact_mod_cast (by rw [Nat.sum_divisorsAntidiagonal (fun (_ : ℕ) (b : ℕ) => b.totient), Nat.sum_div_divisors]; exact Nat.sum_totient q : ∑ ab ∈ q.divisorsAntidiagonal, ab.2.totient=q)
      calc
        _ = (∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ))/((q:ℝ)^2*q.totient) := by rw [he]; field_simp
        _ = ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ)/((q:ℝ)^2*q.totient) := Finset.sum_div _ _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro ab hab
          obtain ⟨ha,hb⟩ := pairPos hab
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have habR : (ab.1:ℝ)*ab.2=q := by exact_mod_cast hprod
          have hφa : (0:ℝ)<ab.1.totient := by exact_mod_cast Nat.totient_pos.mpr ha
          have hbR : (0:ℝ)<ab.2 := by exact_mod_cast hb
          have haR : (0:ℝ)<ab.1 := by exact_mod_cast ha
          have hs := Nat.totient_super_multiplicative ab.1 ab.2
          rw [hprod] at hs
          have hs' : (ab.1.totient:ℝ)*ab.2.totient≤q.totient := by exact_mod_cast hs
          dsimp [F]
          rw [mul_assoc,hprod,if_pos h]
          rw [←habR,mul_pow]
          field_simp
          nlinarith only [hs']
    · rw [if_neg h]; exact sum_nonneg fun ab _ => hF ab
  calc
    _ ≤ (X:ℝ)*(∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum hh).trans (unpair U F hF)) (by positivity)
    _ = ∑ a ∈ Icc 1 U, (1 / ((a:ℝ)^2*a.totient)) *
        ((X:ℝ) * ∑ b ∈ Icc 1 U, if X<(v*a)*b then ((b:ℝ)^2)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro a _
      dsimp [F]
      rw [←Finset.mul_sum]; ring
    _ ≤ ∑ a ∈ Icc 1 U, 2*(v:ℝ)*(1/((a:ℝ)*a.totient)) := by
      apply sum_le_sum; intro a ha
      have ha0 := (Finset.mem_Icc.mp ha).1
      have hs := scaledInvSquares X (v*a) U (Nat.mul_pos hv ha0)
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤1/((a:ℝ)^2*a.totient))).trans_eq ?_
      push_cast
      have haR : (0:ℝ)<a := by exact_mod_cast ha0
      have hφR : (0:ℝ)<a.totient := by exact_mod_cast Nat.totient_pos.mpr ha0
      field_simp
    _ = 2*(v:ℝ)*(∑ a ∈ Icc 1 U, 1/((a:ℝ)*a.totient)) := (Finset.mul_sum ..).symm
    _ ≤ 8*v := by nlinarith only [mul_le_mul_of_nonneg_left (totient_series U) (show 0≤(v:ℝ) by positivity)]

end
end BandTail

end

section

/- The finite phase and Ramanujan identities in this section are adapted from
DFQDZZ's Apache-2.0 proof in goldbach-proofs PR #316,
commit e4ab24712555ae8c2c926adf19d368a9fb392c35. -/
namespace GoldbachExplicitModeledMajor
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem windowPhaseAdd (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem windowConjPhase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Centering the square of the geometric sum makes its phase cancel exactly. -/
theorem windowKernelSquare (n : ℕ) (β : ℝ) :
    kernel n β ^ 2 * phase (-(n : ℝ) * β) = ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) := by
  have hsym : kernel n β * phase (-(n : ℝ) * β) = conj (kernel n β) := by
    unfold kernel
    rw [sum_mul, map_sum]
    calc
      _ = ∑ k ∈ range (n + 1), conj (phase (((n - k : ℕ) : ℝ) * β)) := by
        refine sum_congr rfl fun k hk => ?_
        rw [windowConjPhase, ← windowPhaseAdd, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        congr 1
        ring
      _ = _ := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => conj (phase ((k : ℝ) * β))) (n + 1))
  calc
    _ = kernel n β * (kernel n β * phase (-(n : ℝ) * β)) := by ring
    _ = _ := by rw [hsym, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem windowRamPower {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

theorem windowRamUnit (q h : ℕ) (hc : h.Coprime q) : ram q h = ram q 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hc' := (Nat.coprime_pow_right_iff (Nat.succ_pos k) h p).mp hc
      rw [windowRamPower hp k h hc', windowRamPower hp k 1 (by simp)]
  | coprime q r hq hr hqr iq ir =>
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [ram_mul (by omega) (by omega) hqr, ram_mul (by omega) (by omega) hqr, iq h₁, ir h₂]

def windowAvg (q a : ℕ) : ℂ := (∑ r ∈ (range q).filter (fun r => r.Coprime q),
  phase ((r:ℝ)*a/q))/(q.totient:ℂ)

private theorem avg_const (q a : ℕ) (ha : a.Coprime q) :
    windowAvg q a = ram q 1/(q.totient:ℂ) := by
  have hm : (∑ r ∈ (range q).filter (fun r => r.Coprime q), phase ((r:ℝ)*a/q)) = ram q a := by
    unfold ram; apply sum_congr rfl; intro r _; congr 1; ring
  rw [windowAvg,hm,windowRamUnit q a ha]

def windowModel (n A B : ℕ) : ℂ :=
  ∑ q ∈ Ioc A B, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    ∫ t in (a:ℝ)/q-width n q..(a:ℝ)/q+width n q,
      (windowAvg q a * kernel n (t-(a:ℝ)/q))^2 * phase (-(n:ℝ)*t)

private theorem windowIntegral (n : ℕ) (c b : ℝ) (z : ℂ) :
    (∫ t in c-b..c+b, (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) =
      z^2*phase (-(n:ℝ)*c)*(kernelMass n b:ℂ) := by
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) (a := -b) (b := b) c
  rw [sub_eq_add_neg,← ht]
  calc
    _ = ∫ x in -b..b, (z^2*phase (-(n:ℝ)*c))*((‖kernel n x‖^2:ℝ):ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [add_sub_cancel_left,mul_add,windowPhaseAdd,← windowKernelSquare]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]; rfl

theorem windowModel_re (n A B : ℕ) (hA : 1≤A) :
    (windowModel n A B).re = ∑ q ∈ Ioc A B, (coefficient q n).re * kernelMass n (width n q) := by
  unfold windowModel
  simp_rw [windowIntegral]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  have hq' : 1<q := lt_of_le_of_lt hA (mem_Ioc.mp hq).1
  have hrange : (range (q+1)).filter (fun a => a.Coprime q) = (range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨ha,hc⟩
      have hne : a ≠ q := by
        rintro rfl
        simp [Nat.Coprime] at hc
        omega
      exact ⟨by omega,hc⟩
    · rintro ⟨ha,hc⟩; exact ⟨by omega,hc⟩
  rw [hrange,← sum_mul]
  have hc : (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      windowAvg q a ^ 2 * phase (-(n:ℝ)*((a:ℝ)/q))) = coefficient q n := by
    unfold coefficient ram
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [avg_const _ _ (mem_filter.mp ha).2,windowConjPhase]
    congr 2
    ring
  rw [hc,Complex.mul_re]; simp

end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor MeasureTheory Filter Topology
noncomputable section

private theorem mass_nonneg (n q : ℕ) : 0 ≤ kernelMass n (width n q) := by
  apply intervalIntegral.integral_nonneg
  · linarith only [width_nonneg n q]
  · intro t _; positivity

theorem mass_upper (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    kernelMass n (width n q) ≤ 8*(n:ℝ)*(cutoff n:ℝ)/q := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hK (x : ℝ) : ‖kernel n x‖ ≤ (n:ℝ)+1 := by
    unfold kernel
    exact (norm_sum_le ..).trans (by simp [phase,Complex.norm_exp])
  have hnn := mass_nonneg n q
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(width n q)) (b := width n q)
    (f := fun x : ℝ => ‖kernel n x‖^2) (C := ((n:ℝ)+1)^2) (fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t) 2)
  change |kernelMass n (width n q)| ≤ _ at h
  rw [abs_of_nonneg hnn,abs_of_nonneg (by linarith only [width_nonneg n q])] at h
  refine h.trans ?_
  unfold width
  have hnpos : (0:ℝ) < n := by linarith
  have hQ : 0 ≤ (cutoff n:ℝ) := by positivity
  have hsq : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ 3*(n:ℝ)+1 by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hsq hQ]

private def bandWeight (n q : ℕ) : ℝ := kernelMass n (width n q)/(q:ℝ)

private theorem weight_mono (n i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : bandWeight n j ≤ bandWeight n i := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hi.trans hij
  have hr : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hw : width n j ≤ width n i := by
    by_cases hn : n=0
    · simp [width,hn]
    · unfold width
      gcongr
  unfold bandWeight
  apply div_le_div₀ (mass_nonneg n i) (kernelMass_mono (width_nonneg n j) hw n) hi' hr

theorem weighted_prefix_lower (A B : ℕ) (f w : ℕ → ℝ) (k : ℝ)
    (hab : A ≤ B) (hk : 0 ≤ k) (hw : ∀ i ≥ A,0 ≤ w i) (hm : ∀ i ≥ A,w (i+1) ≤ w i)
    (hp : ∀ i ≥ A,i ≤ B → -k ≤ ∑ j ∈ Ioc A i,f j) :
    -(k*w A) ≤ ∑ j ∈ Ioc A B,f j*w j := by
  have strong (i : ℕ) (hi : A ≤ i) (hiB : i ≤ B) :
      w i*((∑ j ∈ Ioc A i,f j)+k) ≤ (∑ j ∈ Ioc A i,f j*w j)+k*w A := by
    induction i,hi using Nat.le_induction with
    | base => simp [mul_comm]
    | succ i hi ih =>
      have h := ih (by omega)
      have hmono := hm i hi
      have hx := hp i hi (by omega)
      rw [sum_Ioc_succ_top hi,sum_Ioc_succ_top hi]
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hmono) (show 0 ≤ (∑ j ∈ Ioc A i,f j)+k by linarith)]
  have h := strong B hab le_rfl
  have v := hp B hab le_rfl
  nlinarith only [h,mul_nonneg (hw B hab) (show 0 ≤ (∑ j ∈ Ioc A B, f j)+k by linarith)]

theorem model_from_prefix (n B R : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hprefix : ∀ i ≥ cutoff n,i ≤ R*cutoff n → -(δ*(cutoff n:ℝ)) ≤ ∑ q ∈ Ioc (cutoff n) i, F n q) :
    -((8*δ + 64/(R:ℝ))*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  let A := cutoff n
  have ha : 1 ≤ A := cutoff_positive n
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hr' : (0:ℝ) < R := by exact_mod_cast hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [windowModel_re _ _ _ ha]
  change _ ≤ ∑ q ∈ Ioc A B, _
  by_cases hab : A ≤ B
  · let T := min B (R*A)
    have hT : A ≤ T := le_min hab (by dsimp [A]; nlinarith [Nat.mul_le_mul_right (cutoff n) hR])
    have hind := weighted_prefix_lower A T (F n) (bandWeight n) (δ*(A:ℝ)) hT (by positivity)
      (fun i _ => div_nonneg (mass_nonneg n i) (by positivity)) (fun i hi => weight_mono n _ _ (ha.trans hi) (by omega))
      (fun i hi hmax => hprefix i hi (hmax.trans (min_le_right _ _)))
    have hweight : bandWeight n A ≤ 8*(n:ℝ)/A := by
      have h := mass_upper n A hn ha
      change kernelMass n (width n A) ≤ 8*(n:ℝ)*A/A at h
      rw [mul_div_cancel_right₀ _ ha'.ne'] at h
      exact div_le_div_of_nonneg_right h ha'.le
    have hs : -(8*δ*(n:ℝ)) ≤ ∑ q ∈ Ioc A T, (coefficient q n).re * kernelMass n (width n q) := by
      calc
        _ ≤ -(δ*(A:ℝ)*bandWeight n A) := by
          have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ δ*(A:ℝ) by positivity)
          field_simp at h
          nlinarith only [h]
        _ ≤ _ := hind
        _ = _ := sum_congr rfl (fun q hq => by
          have hq' : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by have := (mem_Ioc.mp hq).1; omega)
          change (q:ℝ)*_ * (_/(q:ℝ)) = _
          field_simp)
    have ht : -(64*(n:ℝ)/R) ≤ ∑ q ∈ Ioc T B, (coefficient q n).re * kernelMass n (width n q) := by
      by_cases hB : B ≤ R*A
      · simp [T,min_eq_left hB]; positivity
      · rw [show T = R*A from min_eq_right (by omega)]
        have hsum := totient_tail (R*A) 1 B (by decide)
        let S := Ioc (R*A) B
        have he : ∑ q ∈ S, 1/((q:ℝ)*q.totient) ≤
          ∑ q ∈ Icc 1 B, if R*A < 1*q then 1/((q:ℝ)*q.totient) else 0 := by
          rw [← sum_filter]
          apply le_of_eq
          congr 1
          ext q; simp only [S,mem_Ioc,mem_filter,mem_Icc,one_mul]
          constructor <;> rintro h <;> omega
        have hsz : ((R:ℝ)*A)*(∑ q ∈ S,1/((q:ℝ)*q.totient)) ≤ 8 := by
          push_cast at hsum
          exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by simpa only [Nat.cast_one,mul_one] using hsum)
        have hterm (q : ℕ) (hq : q∈S) : -((8*(n:ℝ)*A)*(1/((q:ℝ)*q.totient))) ≤
            (coefficient q n).re * kernelMass n (width n q) := by
          have hq0 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
          have hq' : (0:ℝ) < q := by exact_mod_cast hq0
          have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
          have hc := (Complex.abs_re_le_norm (coefficient q n)).trans (coeff_norm_le q n hq0)
          have hmass := mass_upper n q hn hq0
          have hprod := mul_le_mul hc hmass (mass_nonneg n q) (by positivity)
          have habs : |(coefficient q n).re * kernelMass n (width n q)| ≤ (1/(q.totient:ℝ))*(8*(n:ℝ)*(cutoff n:ℝ)/q) := by
            simpa only [abs_mul,abs_of_nonneg (mass_nonneg n q)] using hprod
          have hneg := (neg_le_of_abs_le habs)
          convert hneg using 1 <;> dsimp [A] <;> ring
        have hsum' := sum_le_sum hterm
        rw [sum_neg_distrib,← mul_sum] at hsum'
        refine le_trans ?_ hsum'
        apply neg_le_neg
        apply (le_div_iff₀ hr').mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsz (show 0 ≤ 8*(n:ℝ) by positivity)]
    rw [← sum_Ioc_consecutive _ hT (min_le_left _ _)]
    have hid : 64*(n:ℝ)/R = (64/(R:ℝ))*(n:ℝ) := by ring
    linarith
  · simp [Ioc_eq_empty (by omega : ¬ A < B)]
    positivity

end
end BandTail

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor Filter Topology
noncomputable section

theorem floor_from_uniform
    (uniform : ∀ R : ℕ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → ∃ A₀ : ℕ,
      ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A → -(δ*(A:ℝ)) ≤ ∑ q ∈ Ioc A i, F n q) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ B : ℕ,
      -(e*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  intro e he
  let R : ℕ := ⌈128/e⌉₊+1
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hlarge : 128 / e ≤ (R:ℝ) := by
    dsimp [R]; push_cast; linarith only [Nat.le_ceil (128/e)]
  have hratio : 64/(R:ℝ) ≤ e/2 := (div_le_iff₀ hR').mpr (by
    have h := (div_le_iff₀ he).mp hlarge
    linarith)
  obtain ⟨A₀,hA⟩ := uniform R hR (e/16) (by positivity)
  refine ⟨2^A₀+1,?_⟩
  intro n hn B
  have hn' : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le (2^A₀))).trans hn
  have hlog : A₀ ≤ Nat.log 2 (n+2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hl : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hc : A₀ ≤ cutoff n := hlog.trans (by
    dsimp [cutoff]; nlinarith [Nat.mul_le_mul_left (Nat.log 2 (n+2)) hl])
  apply le_trans _ (model_from_prefix n B R (e/16) hn' hR (by positivity) (hA _ hc n))
  have hk : 8*(e/16)+64/(R:ℝ) ≤ e := by linarith
  exact neg_le_neg (mul_le_mul_of_nonneg_right hk (by positivity))

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
def w (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |h n d|/(d:ℝ)^(3/4:ℝ),by simp⟩
def z (n : ℕ) : ArithmeticFunction ℝ := ⟨fun d => h n d/(d:ℝ),by simp⟩
theorem w_mult (n : ℕ) : IsMultiplicative (w n) := by
  refine ⟨by simp [w,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp only [w,coe_mk,(h_mult n).map_mul_of_coprime hab,Nat.cast_mul,abs_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  ring
theorem z_mult (n : ℕ) : IsMultiplicative (z n) := by
  refine ⟨by simp [z,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp [z,(h_mult n).map_mul_of_coprime hab]; ring
theorem w_nonneg (n d : ℕ) : 0≤w n d := by dsimp [w]; positivity

theorem localReduce (f : ℕ → ℝ) (hf : ∀ j, f (j+3)=0) (k : ℕ) :
    (∑ i ∈ range (k+1), f i)=f 0 + (if k≥1 then f 1 else 0) + (if k≥2 then f 2 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    rcases k with _ | _ | j
    · simp
    · simp
    · simp [hf,show 2≤j+1+1 by omega,show 2≤j+1+1+1 by omega]

theorem wLocal (p n k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^k).divisors, w n d) ≤ 1+6/((p:ℝ)^(3/2:ℝ)) := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hW1 : w n p ≤ 4/((p:ℝ)^(3/2:ℝ)) := by
    have h₁ : |h n p| ≤ 4/(p:ℝ) := by
      rw [h_prime n p hp]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; field_simp; linarith
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg (sq_nonneg _)]
        field_simp
        nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤3*(p:ℝ)-2 by linarith)]
    dsimp [w]
    calc
      _ ≤ (4/(p:ℝ))/((p:ℝ)^(3/4:ℝ)) := div_le_div_of_nonneg_right h₁ (by positivity)
      _ = 4/(p:ℝ)^(1+(3/4):ℝ) := by rw [Real.rpow_add hpr,Real.rpow_one,div_div]
      _ ≤ _ := by apply div_le_div_of_nonneg_left (by norm_num) (by positivity); exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hW2 : w n (p^2) ≤ 2/(p:ℝ)^(3/2:ℝ) := by
    have he : |h n (p^2)| ≤ 2 := by
      rw [h_square n p hp]; split_ifs
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg hp1.le]; apply (div_le_iff₀ hp1).mpr; linarith
      · norm_num
    change |h n (p^2)| / ((p^2:ℕ):ℝ)^(3/4:ℝ) ≤ _
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hpr.le,show (↑(2:ℕ):ℝ)*(3/4)=3/2 by norm_num]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => w n (p^j)) (fun j => by simp [w,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(w_mult n).map_one]
  simp only [div_eq_mul_inv] at hW1 hW2 ⊢
  split_ifs <;> linarith [w_nonneg n p,w_nonneg n (p^2)]

theorem zLocal (p n k : ℕ) (hp : p.Prime) : 0≤∑ d ∈ (p^k).divisors,z n d := by
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => z n (p^j)) (fun j => by simp [z,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(z_mult n).map_one]
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hsq : 1≤((p:ℝ)-1)^2 := by nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤(p:ℝ) by linarith)]
  simp only [z,coe_mk,h_prime n p hp,h_square n p hp,Nat.cast_pow]
  by_cases hpn : p∣n
  · simp only [hpn,ite_true]
    split_ifs with hk hk2
    · field_simp; nlinarith [mul_pos hpr hp1]
    · positivity
    · omega
    · norm_num
  · simp only [hpn,ite_false,zero_div,ite_self,add_zero]
    split_ifs
    · field_simp; nlinarith [mul_le_mul_of_nonneg_right hsq hpr.le]
    · norm_num

def universal : ℝ := Real.exp (6*∑' j : ℕ, ((j:ℝ)^(3/2:ℝ))⁻¹)

theorem uniformDivisors (n M : ℕ) (hM : 0<M) :
    (∑ d ∈ M.divisors, w n d) ≤ universal := by
  let A : ArithmeticFunction ℝ := w n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (w_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,w n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  calc
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (6/((p:ℝ)^(3/2:ℝ))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · rw [he]; exact sum_nonneg fun d _ => w_nonneg n d
      · rw [he]
        have hh : p ∈ M.primeFactors := M.support_factorization ▸ hp
        exact (wLocal p n _ (Nat.prime_of_mem_primeFactors hh)).trans (by linarith [Real.add_one_le_exp (6/((p:ℝ)^(3/2:ℝ)))])
    _ ≤ universal := by
      rw [←Real.exp_sum,universal]
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤6)
      exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<3/2)).sum_le_tsum _ (by intro _ _; positivity)

theorem signedDivisors (n M : ℕ) (hM : 0<M) :
    0 ≤ ∑ d ∈ M.divisors, z n d := by
  let A : ArithmeticFunction ℝ := z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,z n d := coe_mul_zeta_apply
  have hh := hA.multiplicative_factorization A hM.ne'
  rw [he] at hh
  rw [hh,Finsupp.prod]
  apply Finset.prod_nonneg
  intro p hp
  rw [he]
  exact zLocal p n _ (Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp))

theorem prefixDiv (J : ℕ) : Icc 1 J ⊆ J.factorial.divisors := by
  intro d hd
  obtain ⟨hd1, hdJ⟩ := mem_Icc.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd1 hdJ,J.factorial_pos.ne'⟩

theorem uniformPrefix (n J : ℕ) : (∑ d ∈ Icc 1 J, w n d)≤universal :=
  (sum_le_sum_of_subset_of_nonneg (prefixDiv J) (fun d _ _ => w_nonneg n d)).trans
    (uniformDivisors n _ J.factorial_pos)

theorem tailTerm (n J d : ℕ) (hJ : 0<J) (hJd : J≤d) :
    |z n d| ≤ w n d / ((J:ℝ)^(1/4:ℝ)) := by
  have hd : 0<(d:ℝ) := by exact_mod_cast hJ.trans_le hJd
  have hJr : 0<(J:ℝ) := by exact_mod_cast hJ
  have he : (d:ℝ)^(3/4:ℝ)*(d:ℝ)^(1/4:ℝ)=d := by
    rw [←Real.rpow_add hd,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  change |h n d / (d:ℝ)| ≤ |h n d| / _ / _
  rw [abs_div,abs_of_pos hd,div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hJr _))
  apply le_trans _ he.le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hJd) (by norm_num)) (by positivity)

theorem uniformTail (n J : ℕ) (s : Finset ℕ) (hJ : 0<J) (hs : ∀ d ∈ s,J≤d) :
    (∑ d ∈ s, |z n d|) ≤ universal / (J:ℝ)^(1/4:ℝ) := by
  have hb : s⊆Icc 1 (s.sup id) := by
    intro d hd
    exact mem_Icc.mpr ⟨by have := hs d hd; omega, le_sup (f:=id) hd⟩
  calc
    _ ≤ ∑ d ∈ s, w n d / (J:ℝ)^(1/4:ℝ) := sum_le_sum fun d hd => tailTerm n J d hJ (hs d hd)
    _ = _ := (sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hb (fun d _ _ => w_nonneg n d)).trans (uniformPrefix n _)) (by positivity)

theorem signedPrefix (n J : ℕ) (hJ : 0<J) :
    -(universal / (J:ℝ)^(1/4:ℝ)) ≤ ∑ d ∈ Icc 1 J, z n d := by
  have hu := uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ (by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc,not_and] at hd'
    omega)
  have hh := signedDivisors n J.factorial J.factorial_pos
  rw [←sum_sdiff (s₁:=Icc 1 J) (s₂:=J.factorial.divisors) (prefixDiv J)] at hh
  have ht := sum_le_sum (s:=J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (z n d))
  linarith

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
noncomputable section

def gSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, g n k
def gAvg (n X : ℕ) : ℝ := gSum n X / X
def fSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, F n k

theorem g_sum_bounds (n X : ℕ) : 0≤gSum n X ∧ gSum n X≤X := by
  constructor
  · apply sum_nonneg
    intro k hk
    simp [g]; split_ifs <;> norm_num
  · calc
      _ ≤ ∑ k ∈ Icc 1 X,(1:ℝ) := by
        apply sum_le_sum
        intro k hk
        simp [g]; split_ifs <;> norm_num
      _ = _ := by simp

theorem g_avg_bounds (n X : ℕ) : 0≤gAvg n X ∧ gAvg n X≤1 := by
  have hb := g_sum_bounds n X
  exact ⟨div_nonneg hb.1 (Nat.cast_nonneg _),div_le_one_of_le₀ hb.2 (Nat.cast_nonneg _)⟩

theorem fSum_convolution (n X : ℕ) :
    fSum n X = ∑ d ∈ Icc 1 X,h n d * gSum n (X/d) := by
  classical
  let S := Icc 1 X
  let f := fun v : ℕ × ℕ => h n v.1 * g n v.2
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S,∑ v ∈ q.divisorsAntidiagonal,f v := by
      simp [fSum,S,convolution n,mul_comm (g n) (h n),ArithmeticFunction.mul_apply,f]
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      simp only [f,gSum,mul_sum]
      rw [←sum_filter,hkd]

theorem prefix_split (f : ℕ→ℝ) {J X : ℕ} (hJX : J≤X) :
    (∑ d ∈ Icc 1 X,f d)=(∑ d ∈ Icc 1 J,f d)+(∑ d ∈ Ioc J X,f d) := by
  have he : Icc 1 X=Icc 1 J ∪ Ioc J X := by ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  rw [he,sum_union (by rw [Finset.disjoint_left]; intro k hk hj; have := (mem_Icc.mp hk).2; have := (mem_Ioc.mp hj).1; omega)]

def scaleFactor (X d : ℕ) : ℝ := (d:ℝ)*(X/d:ℕ)/X

theorem scale_bounds (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    0≤ scaleFactor X d ∧ scaleFactor X d ≤ 1 ∧ 1-scaleFactor X d ≤ (d:ℝ)/X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hx0 : (d:ℝ)*(X/d:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
  have hx1 : (X:ℝ) < (d:ℝ)*((X/d:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X hd
  unfold scaleFactor
  refine ⟨by positivity,(div_le_iff₀ hx).mpr (by linarith),?_⟩
  rw [sub_div' hx.ne',div_le_div_iff_of_pos_right hx]
  linarith

theorem scaled_piece (n X d : ℕ) (hd : 0<d) :
    h n d * gSum n (X/d) / X = z n d * (scaleFactor X d * gAvg n (X/d)) := by
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  by_cases hy : X/d=0
  · simp [gSum,gAvg,scaleFactor,hy]
  · have hyr : ((X/d:ℕ):ℝ)≠0 := by exact_mod_cast hy
    simp only [z,coe_mk,scaleFactor,gAvg]
    field_simp

theorem piece_approx (n X d : ℕ) (hX : 0<X) (hd : 0<d) (t e : ℝ)
    (he : |gAvg n (X/d)-t|≤e) (hdX : (d:ℝ)/X≤e) :
    |h n d * gSum n (X/d) / X - z n d * t| ≤ |z n d| *(2*e) := by
  obtain ⟨_,hs,hs'⟩ := scale_bounds X d hX hd
  have hg := g_avg_bounds n (X/d)
  have hc : |scaleFactor X d * gAvg n (X/d)-gAvg n (X/d)| ≤ e := by
    rw [←sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg hg.1]
    calc
      _ ≤ -(scaleFactor X d-1)*1 := mul_le_mul_of_nonneg_left hg.2 (by linarith)
      _ ≤ e := by linarith
  rw [scaled_piece n X d hd,←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub_le _ (gAvg n (X/d)) _).trans (by linarith)

theorem dyadic_approx (n X J : ℕ) (hX : 0<X) (hJ : 0<J) (hJX : J≤X) (t e : ℝ) (he : 0≤e)
    (hne : ∀ d ∈ Icc 1 J,|gAvg n (X/d)-t|≤e) (hJr : (J:ℝ)/X ≤ e) :
    |fSum n X / X - (∑ d ∈ Icc 1 J,z n d)*t| ≤
      universal*(2*e)+universal/(J:ℝ)^(1/4:ℝ) := by
  let a := fun d => h n d * gSum n (X/d) / X
  have hsmall : |∑ d ∈ Icc 1 J,(a d-z n d*t)|≤universal*(2*e) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ d ∈ Icc 1 J, |z n d| *(2*e) := by
        refine sum_le_sum fun d hd => piece_approx n X d hX (mem_Icc.mp hd).1 t e (hne _ hd) ?_
        exact (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) (Nat.cast_nonneg _)).trans hJr
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ _ := by
        have hu := uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
        norm_num at hu
        exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hlarge : |∑ d ∈ Ioc J X,a d| ≤ universal/(J:ℝ)^(1/4:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (uniformTail n J (Ioc J X) hJ (fun d hd => (mem_Ioc.mp hd).1.le))
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := hJ.trans (mem_Ioc.mp hd).1
    obtain ⟨hs,hs',_⟩ := scale_bounds X d hX hd0
    have hg := g_avg_bounds n (X/d)
    dsimp only [a]; rw [scaled_piece n X d hd0,abs_mul,abs_of_nonneg (mul_nonneg hs hg.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ hs' hg.1 hg.2)
  have htotal : fSum n X / X = (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d) := by
    rw [fSum_convolution,sum_div]
    exact prefix_split a hJX
  rw [htotal,sum_mul]
  rw [show (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d)-(∑ d ∈ Icc 1 J,z n d*t)=
      (∑ d ∈ Icc 1 J,(a d-z n d*t))+(∑ d ∈ Ioc J X,a d) by rw [sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add hsmall hlarge)

end
end BandTail

end

section

namespace GoldbachModelMean

open Finset Filter Topology

private def modProd (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, (p:ℕ)

private theorem modProd_pos (s : Finset Nat.Primes) : 0 < modProd s :=
  Finset.prod_pos (fun p _ => p.property.pos)

private theorem totientProd (s : Finset Nat.Primes) :
    ((modProd s).totient:ℝ)*(1+∑ p ∈ s, 1/(p:ℝ)) ≤ modProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modProd]
  | @insert p s hps ih =>
    have hcop : (p:ℕ).Coprime (modProd s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes p.property q.property).mpr
      intro h
      exact hps ((Subtype.ext h : p=q) ▸ hq)
    have heq : modProd (insert p s) = (p:ℕ)*modProd s := Finset.prod_insert hps
    have hp : (1:ℕ)≤p.val := p.property.one_lt.le
    have hp' : (0:ℝ)<p := by exact_mod_cast p.property.pos
    have hsum : 0 ≤ ∑ q ∈ s, (1:ℝ)/(q:ℝ) := sum_nonneg fun q _ => by positivity
    rw [heq,Nat.totient_mul hcop,Nat.totient_prime p.property,Finset.sum_insert hps]
    push_cast [Nat.cast_sub hp]
    calc
      _ ≤ (p:ℝ)*(((modProd s).totient:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ))) := by
        have : ((p:ℝ)-1)*(1+(1/(p:ℝ)+∑ q ∈ s, 1/(q:ℝ))) ≤ (p:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ)) := by
          field_simp
          nlinarith [mul_nonneg hp'.le hsum]
        nlinarith only [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (modProd s).totient (α:=ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih hp'.le

theorem exists_thin_modulus (e : ℝ) (he : 0<e) :
    ∃ D : ℕ, 0<D ∧ (D.totient:ℝ)/(D:ℝ)<e := by
  classical
  have hs : ∃ s : Finset Nat.Primes, (1/e:ℝ) < ∑ p ∈ s, 1/(p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨s,hs⟩ := hs
  refine ⟨modProd s,modProd_pos s,(div_lt_iff₀ (by exact_mod_cast modProd_pos s)).mpr ?_⟩
  have h := totientProd s
  have ht : (0:ℝ) < (modProd s).totient := by exact_mod_cast Nat.totient_pos.mpr (modProd_pos s)
  have h1 := (div_lt_iff₀ he).mp hs
  nlinarith only [mul_le_mul_of_nonneg_right h he.le,
    mul_lt_mul_of_pos_right h1 ht,mul_pos he ht]

def fewFactors (k X : ℕ) : Finset ℕ :=
  (range X).filter fun n => 0 < n ∧ n.primeFactorsList.length ≤ k

private theorem few_step (k X D : ℕ) (hD : 0<D) :
    (fewFactors (k+1) X).card ≤ D.totient*(X/D+1)+(D+1)*(fewFactors k X).card := by
  classical
  let R := (range X).filter fun n => D.Coprime n
  let cover := (range (D+1)).biUnion fun p => (fewFactors k X).image fun y => p*y
  have hsub : fewFactors (k+1) X ⊆ R ∪ cover := by
    intro x hx
    obtain ⟨hxX,hxp,hxk⟩ := mem_filter.mp hx
    by_cases hc : D.Coprime x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxX,hc⟩)
    obtain ⟨p,hp,hpd,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨y,rfl⟩ := hpx
    have hy : y ≠ 0 := by intro hz; simp [hz] at hxp
    have hlen := (Nat.perm_primeFactorsList_mul hp.ne_zero hy).length_eq
    simp [Nat.primeFactorsList_prime hp] at hlen
    have hyX : y < X := lt_of_le_of_lt (by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left y hp.pos) (mem_range.mp hxX)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_range.mpr (by have := Nat.le_of_dvd hD hpd; omega),
      mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hyX,by omega,by omega⟩,rfl⟩⟩)
  have hR : R.card ≤ D.totient*(X/D+1) := by
    simpa only [R,zero_add,← range_eq_Ico] using Nat.Ico_filter_coprime_le 0 X hD.ne'
  have hc : cover.card ≤ (D+1)*(fewFactors k X).card := calc
    _ ≤ ∑ p ∈ range (D+1), ((fewFactors k X).image fun y => p*y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (D+1), (fewFactors k X).card := by exact Finset.sum_le_sum (fun p _ => card_image_le)
    _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hR hc))

theorem fewFactors_eventually (k : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ((fewFactors k X).card:ℝ) ≤ e*X := by
  induction k generalizing e with
  | zero =>
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/e)] with X hX
    have hsub : fewFactors 0 X ⊆ {1} := by
      intro x hx
      obtain ⟨_,hp,hl⟩ := mem_filter.mp hx
      have hn := (Nat.primeFactorsList_eq_nil x).mp (List.length_eq_zero_iff.mp (by omega))
      simp only [mem_singleton]
      omega
    have hc : (fewFactors 0 X).card ≤ 1 := by simpa using card_le_card hsub
    change 1/e ≤ (X:ℝ) at hX
    have hh := (div_le_iff₀ he).mp hX
    exact (by exact_mod_cast hc : ((fewFactors 0 X).card:ℝ) ≤ 1) |>.trans (by linarith)
  | succ k ih =>
    obtain ⟨D,hD,hphi⟩ := exists_thin_modulus (e/4) (by positivity)
    have hD' : (0:ℝ)<D := by exact_mod_cast hD
    filter_upwards [ih (e/(4*(D+1))) (by positivity),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(D.totient:ℝ)/e)] with X hprev hlarge
    change 4*(D.totient:ℝ)/e ≤ X at hlarge
    have hr := (div_le_iff₀ he).mp hlarge
    have hp := (div_lt_iff₀ hD').mp hphi
    have hquot : ((X/D:ℕ):ℝ) ≤ (X:ℝ)/D := by
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast Nat.div_mul_le_self X D
    have h := few_step k X D hD
    have h' : ((fewFactors (k+1) X).card:ℝ) ≤ D.totient*(((X/D:ℕ):ℝ)+1)+((D:ℝ)+1)*(fewFactors k X).card := by exact_mod_cast h
    have hf : ((D:ℝ)+1)*((fewFactors k X).card:ℝ) ≤ (e/4)*X := by
      calc
        _ ≤ ((D:ℝ)+1)*(e/(4*(D+1))*X) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ = _ := by field_simp
    have hg : (D.totient:ℝ)*((X/D:ℕ):ℝ) ≤ (e/4)*X := calc
      _ ≤ (D.totient:ℝ)*((X:ℝ)/D) := mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = ((D.totient:ℝ)/D)*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hphi.le (by positivity)
    nlinarith only [h',hf,hg,hr,mul_nonneg he.le (Nat.cast_nonneg X (α:=ℝ))]

end GoldbachModelMean

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

def product (s : Finset ℕ) := ∏ p ∈ s, p
def hits (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)
def count (P : Finset ℕ) (X : ℕ) : ℝ := ∑ m ∈ Ioc 0 X, if (hits P m).card=0 then 1 else 0
def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)
def divisCount (P : Finset ℕ) (j X : ℕ) : ℝ :=
  ∑ s ∈ P.powersetCard j, ((X / product s : ℕ):ℝ)
def trunc (P : Finset ℕ) (r X : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j*divisCount P j X

lemma prodPos (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : 0<product s :=
  prod_pos (fun p h => (hp p h).pos)

lemma prodDvd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (m : ℕ) :
    product s ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (product s) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp' (hs q hq)).mpr fun he => hps (he ▸ hq))
    rw [product,prod_insert hps,forall_mem_insert]
    change p*product s ∣ m ↔ _
    exact ⟨fun h => ⟨(dvd_mul_right p _).trans h,(ih hs).mp ((dvd_mul_left (product s) p).trans h)⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 ((ih hs).mpr h.2)⟩

lemma omegaProd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : (product s).primeFactorsList.length=s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have he := (Nat.perm_primeFactorsList_mul hp'.ne_zero (prodPos s hs).ne').length_eq
    change (∏ q ∈ insert p s,q).primeFactorsList.length=_
    rw [prod_insert hps,card_insert_of_notMem hps]
    change (p*product s).primeFactorsList.length=_
    simpa [Nat.primeFactorsList_prime hp',ih hs,Nat.add_comm] using he

theorem divisAsChoose (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (j X : ℕ) :
    divisCount P j X = ∑ m ∈ Ioc 0 X, (((hits P m).card.choose j:ℕ):ℝ) := by
  classical
  have hs (m : ℕ) :
      (P.powersetCard j).filter (fun s => product s ∣ m) = (hits P m).powersetCard j := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub,hj⟩,hd⟩
      exact ⟨fun q hq => mem_filter.mpr ⟨hsub hq,(prodDvd s (fun p h => hp p (hsub h)) m).mp hd q hq⟩,hj⟩
    · rintro ⟨hsub,hj⟩
      have hP (q) (hq:q∈s) := (mem_filter.mp (hsub hq)).1
      exact ⟨⟨fun q hq => hP q hq,hj⟩,(prodDvd s (fun p h => hp p (hP p h)) m).mpr
        (fun q hq => (mem_filter.mp (hsub hq)).2)⟩
  unfold divisCount
  simp_rw [←Nat.Ioc_filter_dvd_card_eq_div, ←Finset.sum_boole]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_boole,hs,card_powersetCard]

private theorem localTrunc (k r : ℕ) :
    |(if k=0 then (1:ℝ) else 0) - ∑ j ∈ range (r+1), (-1:ℝ)^j*(k.choose j:ℕ)| ≤ k.choose r := by
  cases k with
  | zero =>
    have hy : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((0:ℕ).choose j):ℕ))=1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        have hh : (0:ℕ).choose j=0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hh];simp
      · simp
    simp [hy]
  | succ k =>
    have hi := @Int.alternating_sum_range_choose_eq_choose k r
    have hr : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((k+1).choose j):ℕ))=(-1:ℝ)^r*(k.choose r:ℕ) := by exact_mod_cast hi
    rw [if_neg (by omega),zero_sub,abs_neg,hr,abs_mul,abs_pow]
    simpa using (show ((k.choose r:ℕ):ℝ) ≤ ((k+1).choose r:ℕ) by exact_mod_cast Nat.choose_le_succ k r)

theorem truncateError (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ divisCount P r X := by
  unfold count trunc
  simp_rw [divisAsChoose P hp,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (r+1)),←sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun m _ => localTrunc (hits P m).card r))

theorem reciprocalLayer (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r : ℕ) :
    (∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) ≤ Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ s ∈ P.powersetCard r, ∏ p ∈ s, (2/(p:ℝ)) := by
      apply sum_congr rfl
      intro s hs
      rw [prod_div_distrib,prod_const,(mem_powersetCard.mp hs).2]
      simp [product,div_eq_mul_inv,mul_comm]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, (2/(p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        (fun s _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p ∈ P, (1+2/(p:ℝ)) := (prod_one_add ..).symm
    _ ≤ ∏ p ∈ P, Real.exp (2/(p:ℝ)) := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      simpa [add_comm] using (Real.add_one_le_exp (2/(p:ℝ)))
    _ = _ := by rw [←Real.exp_sum]; congr 1;unfold harmonic;rw [mul_sum];apply sum_congr rfl;intros;ring

theorem errorEnvelope (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ (X:ℝ)*Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (truncateError P hp r X).trans
  calc
    divisCount P r X ≤ (X:ℝ)*(∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) := by
      unfold divisCount
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      simpa only [mul_one_div] using (Nat.cast_div_le (m:=X) (n:=product s) : ((X/product s:ℕ):ℝ)≤X/(product s:ℝ))
    _ ≤ (X:ℝ)*(Real.exp (2*harmonic P)/(2:ℝ)^r) :=
      mul_le_mul_of_nonneg_left (reciprocalLayer P hp r) (Nat.cast_nonneg _)
    _ = _ := by ring
end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

private lemma floorIneq (m d : ℕ) (hd : 0<d) :
    (m:ℝ)/d-1 ≤ ((m/d:ℕ):ℝ) ∧ ((m/d:ℕ):ℝ) ≤ m/(d:ℝ) := by
  refine ⟨?_,Nat.cast_div_le⟩
  have h : (m:ℝ) < d * (((m/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hd
  have hh : (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := (div_lt_iff₀ (by exact_mod_cast hd)).mpr (by linarith)
  linarith

private lemma floorDiff (X Y d : ℕ) (hd : 0<d) (hY : 0<Y) :
    |((X/d:ℕ):ℝ)-(X:ℝ)/Y*((Y/d:ℕ):ℝ)| ≤ 1+(X:ℝ)/Y := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hpos : 0≤(X:ℝ)/Y := by positivity
  obtain ⟨a,b⟩ := floorIneq X d hd
  obtain ⟨c,e⟩ := floorIneq Y d hd
  have h : (X:ℝ)/Y*(Y/(d:ℝ))=X/(d:ℝ) := by field_simp
  have h1 := mul_le_mul_of_nonneg_left c hpos
  have h2 := mul_le_mul_of_nonneg_left e hpos
  rw [h] at h2
  rw [mul_sub,h,mul_one] at h1
  rw [abs_le]
  constructor <;> linarith

private lemma layerCard (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X : ℕ) (hj : j≤r) :
    ((P.powersetCard j).filter (fun s => product s ≤ X)).card ≤
      (GoldbachModelMean.fewFactors r (X+1)).card := by
  apply Finset.card_le_card_of_injOn product
  · intro s hs
    obtain ⟨hP,hX⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hP
    have hPrime (q) (hq:q∈s) := hp q (hsub hq)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prodPos s hPrime,(omegaProd s hPrime).trans_le (hcard.trans_le hj)⟩
  · intro s hs t ht e
    have h1 := (mem_powersetCard.mp (mem_filter.mp hs).1).1
    have h2 := (mem_powersetCard.mp (mem_filter.mp ht).1).1
    have hs' : (product s).primeFactors=s := Nat.primeFactors_prod (fun q hq => hp q (h1 hq))
    have ht' : (product t).primeFactors=t := Nat.primeFactors_prod (fun q hq => hp q (h2 hq))
    rw [←hs',e,ht']

private lemma layerDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X Y : ℕ)
    (hj : j≤r) (hY : 0<Y) (hYX : Y≤X) :
    |divisCount P j X-(X:ℝ)/Y*divisCount P j Y| ≤
      ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  classical
  unfold divisCount
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ P.powersetCard j, if product s≤X then 1+(X:ℝ)/Y else 0 := by
      apply sum_le_sum
      intro s hs
      split_ifs with h
      · exact floorDiff X Y (product s) (prodPos s (fun q hq => hp q ((mem_powersetCard.mp hs).1 hq))) hY
      · have hx : X<product s := by omega
        simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt (hYX.trans_lt hx)]
    _ = (((P.powersetCard j).filter (fun s => product s ≤ X)).card:ℝ)*(1+(X:ℝ)/Y) := by
      rw [←sum_filter];simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast layerCard P hp r j X hj) (by positivity)

theorem truncDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r X Y : ℕ)
    (hY : 0<Y) (hYX : Y≤X) :
    |trunc P r X-(X:ℝ)/Y*trunc P r Y| ≤
      ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  unfold trunc
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range (r+1), ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
      apply sum_le_sum
      intro j hj
      have hh := layerDiff P hp r j X Y (by have := mem_range.mp hj;omega) hY hYX
      rw [show (X:ℝ)/Y*((-1:ℝ)^j*divisCount P j Y)=(-1:ℝ)^j*((X:ℝ)/Y*divisCount P j Y) by ring,
        ←mul_sub,abs_mul,abs_pow]
      simpa using hh
    _ = _ := by simp [mul_assoc]

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

theorem uniform_lowH (H C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → harmonic P≤H →
    |count P X/X - count P Y/Y| ≤ e := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4*Real.exp (2*H)/e) (show (1:ℝ)<2 by norm_num)
  let A : ℝ := ((r:ℝ)+1)*(1+C)
  have hA : 0<A := by dsimp [A];positivity
  have heps : 0<e/(4*A) := by positivity
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp (GoldbachModelMean.fewFactors_eventually r (e/(4*A)) heps)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop 1] with X hX hX1
  intro Y hY hYX hscale P hp hH
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hX' : (0:ℝ)<X := by exact_mod_cast hX1
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX1
  have hRatio : (X:ℝ)/Y≤C := (div_le_iff₀ hY').mpr hscale
  have hR : 0≤(X:ℝ)/Y := by positivity
  have hExp := Real.exp_le_exp.mpr (show 2*harmonic P≤2*H by linarith)
  have hcoeff : Real.exp (2*harmonic P)/(2:ℝ)^r ≤ e/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_lt_iff₀ he).mp hr
    nlinarith
  have err (W : ℕ) : |count P W-trunc P r W| ≤ (W:ℝ)*(e/4) := by
    refine (errorEnvelope P hp r W).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  have hf := hx (X+1) (by omega)
  push_cast at hf
  have hL : ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) ≤ (X:ℝ)*(e/2) := by
    calc
      _ ≤ ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+C) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ) := by dsimp [A];ring
      _ ≤ A*(e/(4*A)*((X:ℝ)+1)) := mul_le_mul_of_nonneg_left hf hA.le
      _ = e/4*((X:ℝ)+1) := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx1)]
  have ht := (truncDiff P hp r X Y hY hYX).trans hL
  have hE : |(X:ℝ)/Y*trunc P r Y-(X:ℝ)/Y*count P Y| ≤ (X:ℝ)*(e/4) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hR,abs_sub_comm]
    calc
      _ ≤ ((X:ℝ)/Y)*(Y*(e/4)) := mul_le_mul_of_nonneg_left (err _) hR
      _ = _ := by field_simp
  have hT := abs_sub_le (count P X) (trunc P r X) ((X:ℝ)/Y*count P Y)
  have hU := abs_sub_le (trunc P r X) ((X:ℝ)/Y*trunc P r Y) ((X:ℝ)/Y*count P Y)
  have hab : |count P X-(X:ℝ)/Y*count P Y|≤e*X := by linarith [err X]
  rw [show count P X/(X:ℝ)-count P Y/Y=(count P X-(X:ℝ)/Y*count P Y)/X by field_simp,
    abs_div,abs_of_pos hX']
  exact (div_le_iff₀ hX').mpr hab

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

def exceptionalPrimes (n X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun p => p.Prime ∧ ¬p∣n)
def meanG (n X : ℕ) : ℝ := (∑ k ∈ Icc 1 X,g n k)/X

theorem count_eq_g (n X T : ℕ) (hT : T≤X) :
    count (exceptionalPrimes n X) T = ∑ k ∈ Icc 1 T,g n k := by
  unfold count
  have hset : Ioc 0 T=Icc 1 T := by ext k;simp;omega
  rw [hset]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1,hkT⟩ := mem_Icc.mp hk
  have h0 : k≠0 := by omega
  have he : (hits (exceptionalPrimes n X) k).card=0 ↔ smooth n k := by
    rw [Finset.card_eq_zero]
    constructor
    · intro h p hp
      by_contra hn
      obtain ⟨hp',hpk,_⟩ := Nat.mem_primeFactors.mp hp
      have hpX := (Nat.le_of_dvd (by omega : 0<k) hpk).trans (hkT.trans hT)
      have hmem : p ∈ hits (exceptionalPrimes n X) k := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_lt.le,hpX⟩,hp',hn⟩,hpk⟩
      simp [h] at hmem
    · intro hs
      apply eq_empty_iff_forall_notMem.mpr
      intro p hpm
      obtain ⟨hP,hpk⟩ := mem_filter.mp hpm
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hP
      exact hn (hs p (Nat.mem_primeFactors.mpr ⟨hp,hpk,h0⟩))
  simp [g,h0,he]

theorem meanG_nonneg (n X : ℕ) : 0≤ meanG n X := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro k _
  simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num

theorem meanG_le_one (n X : ℕ) : meanG n X≤1 := by
  rcases eq_or_ne X 0 with rfl|hx
  · simp [meanG]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx)).mpr
    calc
      _ ≤ ∑ k ∈ Icc 1 X, (1:ℝ) := by
        apply sum_le_sum
        intro k _
        simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num
      _ = _ := by simp

end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

def frequency (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹
def hit (p k : ℕ) : ℝ := if p ∣ k then 1 else 0
def hitCount (P : Finset ℕ) (k : ℕ) : ℝ := ∑ p ∈ P, hit p k

theorem hit_sum (p X : ℕ) : (∑ k ∈ Icc 1 X, hit p k) = (X/p : ℕ) := by
  have he : Icc 1 X=Ioc 0 X := by ext k; simp only [mem_Icc,mem_Ioc]; omega
  unfold hit
  rw [he,Finset.sum_boole,Nat.Ioc_filter_dvd_card_eq_div]

theorem firstMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, 0<p) :
    (X:ℝ)*frequency P-P.card ≤ ∑ k ∈ Icc 1 X,hitCount P k := by
  simp only [hitCount,Finset.sum_comm (s:=Icc 1 X) (t:=P),hit_sum]
  calc
    _ = ∑ p ∈ P, ((X:ℝ)*(p:ℝ)⁻¹-1) := by simp [frequency,mul_sum,sum_sub_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hpr : 0<(p:ℝ) := by exact_mod_cast hP p hp
      have hc : (X:ℝ) < (p:ℝ)*((X/p:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X (hP p hp)
      have hh : (X:ℝ)/(p:ℝ) ≤ ((X/p:ℕ):ℝ)+1 := (div_le_iff₀ hpr).mpr (by linarith)
      linarith [show (X:ℝ)*(p:ℝ)⁻¹ = X/p by rw [div_eq_mul_inv]]

theorem hitPair (X p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    (∑ k ∈ Icc 1 X,hit p k * hit r k) ≤
      (X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹) + (if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0) := by
  by_cases he : p=r
  · subst r
    have hh (k : ℕ) : hit p k*hit p k=hit p k := by by_cases hk : p∣k <;> simp [hit,hk]
    simp only [hh,hit_sum,ite_true]
    exact (Nat.cast_div_le (α:=ℝ)).trans (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_left (by positivity))
  · have hh (k : ℕ) : hit p k*hit r k=hit (p*r) k := by
      have hc := (Nat.coprime_primes hp hr).mpr he
      have eqv : p*r∣k ↔ p∣k ∧ r∣k := ⟨fun hk => ⟨(dvd_mul_right p r).trans hk,(dvd_mul_left r p).trans hk⟩,fun hk => hc.mul_dvd_of_dvd_of_dvd hk.1 hk.2⟩
      by_cases ha : p∣k <;> by_cases hb : r∣k <;> simp [hit,eqv,ha,hb]
    simp only [hh,hit_sum,if_neg he,add_zero]
    exact (Nat.cast_div_le (α:=ℝ)).trans_eq (by simp [div_eq_mul_inv,mul_comm])

theorem secondMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ k ∈ Icc 1 X,(hitCount P k)^2) ≤ (X:ℝ)*(frequency P)^2+X*frequency P := by
  have hswap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ k ∈ Icc 1 X,∑ p ∈ P,∑ r ∈ P,f k p r)=∑ p ∈ P,∑ r ∈ P,∑ k ∈ Icc 1 X,f k p r := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hitCount,sq,sum_mul_sum,hswap]
  calc
    _ ≤ ∑ p ∈ P,∑ r ∈ P, ((X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹)+(if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun r hr => hitPair X p r (hP p hp) (hP r hr)
    _ = _ := by
      simp only [sum_add_distrib,←mul_sum,sum_ite_eq]
      unfold frequency
      congr 1
      · rw [←Finset.sum_mul]
      · rw [mul_sum]
        exact sum_congr rfl fun p hp => by simp [hp]

theorem highH (n X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬p∣n) :
    frequency P * (∑ k ∈ Icc 1 X, g n k) ≤ (X:ℝ) + 2*P.card := by
  let H := frequency P
  have hH : 0≤H := sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  rcases hH.eq_or_lt with hz | hpos
  · change H*_ ≤ _
    rw [←hz,zero_mul]; positivity
  have h1 := firstMoment P X (fun p hp => (hP p hp).1.pos)
  have h2 := secondMoment P X (fun p hp => (hP p hp).1)
  have hdom : (∑ k ∈ Icc 1 X, g n k * H^2) ≤ ∑ k ∈ Icc 1 X, (hitCount P k-H)^2 := by
    apply sum_le_sum
    intro k hk
    have hk0 : k≠0 := by have := (mem_Icc.mp hk).1; omega
    by_cases hsm : smooth n k
    · have h0 : hitCount P k=0 := by
        apply sum_eq_zero
        intro p hp
        have hn := (hP p hp).2
        have hpk : ¬p∣k := fun hpk => hn (hsm p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hpk,hk0⟩))
        simp [hit,hpk]
      simp [g,hk0,hsm,h0]
    · simp [g,hk0,hsm,sq_nonneg]
  have he (k : ℕ) : (hitCount P k-H)^2=(hitCount P k)^2 - hitCount P k*(2*H)+ H^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hdom
  change (X:ℝ)*H-_≤_ at h1
  change _≤(X:ℝ)*H^2+X*H at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0:ℝ)≤2) hpos.le)
  apply le_of_mul_le_mul_right (a:=H) _ hpos
  nlinarith only [hdom,h3,h2]
end
end BandTail

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

theorem mean_slow (C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ n, |meanG n X-meanG n Y|≤e := by
  let H : ℝ := (1+2*C)/e
  have hHpos : 0<H := by dsimp [H];positivity
  filter_upwards [uniform_lowH H C e hC he] with X hlow
  intro Y hY hYX hscale n
  let P := exceptionalPrimes n X
  have hprime (p) (hp : p∈P) : p.Prime ∧ ¬p∣n := (mem_filter.mp hp).2
  have hh : harmonic P=frequency P := by simp [GoldbachModelMean.Brun.harmonic,frequency,one_div]
  by_cases hc : harmonic P≤H
  · have hh := hlow Y hY hYX hscale P (fun p h => (hprime p h).1) hc
    rwa [count_eq_g n X X le_rfl,count_eq_g n X Y hYX] at hh
  · have hPH := lt_of_not_ge hc
    rw [hh] at hPH
    have hPcard : P.card≤X := (card_filter_le ..).trans_eq (by simp)
    have hX' : (0:ℝ)<X := by exact_mod_cast hY.trans_le hYX
    have hyp : (0:ℝ)<Y := by exact_mod_cast hY
    have hscaleX : (X:ℝ)≤C*X := by simpa using (mul_le_mul_of_nonneg_right hC hX'.le)
    have hb (T : ℕ) (ht : (0:ℝ)<T) (hscaleT : (X:ℝ)≤C*T) : meanG n T≤e := by
      have hcard' : (P.card:ℝ) ≤ C*T := (show (P.card:ℝ)≤X by exact_mod_cast hPcard).trans hscaleT
      have hbound := highH n T P hprime
      have hp : 0≤∑ k ∈ Icc 1 T,g n k := by
        have hh := meanG_nonneg n T
        unfold meanG at hh
        simpa [ht.ne'] using mul_nonneg hh ht.le
      have hlo := mul_le_mul_of_nonneg_right hPH.le hp
      have hHS : H*(∑ k ∈ Icc 1 T,g n k) ≤ (1+2*C)*T := by linarith
      have hid : (1+2*C)*T=H*(e*T) := by dsimp [H];field_simp
      rw [hid] at hHS
      exact (div_le_iff₀ ht).mpr ((mul_le_mul_iff_right₀ hHpos).mp hHS)
    have hx := hb X hX' hscaleX
    have hy := hb Y hyp hscale
    rw [abs_le]
    constructor <;> linarith [meanG_nonneg n X, meanG_nonneg n Y]

end BandTail

end

section

namespace BandTail
open Finset Filter
noncomputable section

theorem uniform_prefix_floor (R : ℕ) (hR : 1 ≤ R) (δ : ℝ) (hδ : 0<δ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A →
      -(δ*(A:ℝ))  ≤  ∑ q ∈ Finset.Ioc A i,F n q := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hu : 0<universal := Real.exp_pos _
  let τ : ℝ := δ/(8*((R:ℝ)+1))
  have hτ : 0<τ := by dsimp [τ]; positivity
  let e : ℝ := τ/(universal+1)
  have he : 0<e := by dsimp [e]; positivity
  have heu : universal*e  ≤  τ := by
    have heq : e*(universal+1)=τ := by dsimp [e]; field_simp
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_ge (universal/τ)
  let J := (N+1)^4
  have hJ : 0<J := by dsimp [J]; positivity
  have hj : (J:ℝ)^(1/4:ℝ)=(N:ℝ)+1 := by
    dsimp [J]; push_cast
    rw [←Real.rpow_natCast_mul (by positivity),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one]
  have ht : universal/(J:ℝ)^(1/4:ℝ)  ≤  τ := by
    rw [hj]
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_le_iff₀ hτ).mp hN
    nlinarith
  let C : ℝ := 2*(R:ℝ)*J
  have hjr : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_le_mul hr hjr (by norm_num) (by positivity)]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (mean_slow C e hC he)
  obtain ⟨L,hL⟩ := exists_nat_ge ((J:ℝ)/e)
  refine ⟨max J (max M L),?_⟩
  intro A hA n i hAi hiA
  have hJA : J ≤ A := by omega
  have hA0 : 0<A := hJ.trans_le hJA
  have hAr : (0:ℝ)<A := by exact_mod_cast hA0
  have hi0 : 0 < i := hA0.trans_le hAi
  have hir : (0:ℝ) < i := by exact_mod_cast hi0
  have hscale : (i:ℝ) ≤ R*(A:ℝ) := by exact_mod_cast hiA
  let t := gAvg n i
  let Z := ∑ d ∈ Icc 1 J,z n d
  have ht01 : 0 ≤ t ∧ t ≤ 1 := g_avg_bounds n i
  have hz : -τ ≤ Z := by have hz' := signedPrefix n J hJ; dsimp [Z]; linarith
  have hlin (X : ℕ) (hAX : A ≤ X) (hXi : X ≤ i) :
      |fSum n X-(X:ℝ)*(Z*t)|  ≤  X*(3*τ) := by
    have hX : 0<X := hA0.trans_le hAX
    have hxr : (0:ℝ)<X := by exact_mod_cast hX
    have hjx : (J:ℝ)/X ≤ e := by
      apply (div_le_iff₀ hxr).mpr
      have hLX : (L:ℝ) ≤ X := by exact_mod_cast (show L ≤ X by omega)
      have := (div_le_iff₀ he).mp (hL.trans hLX)
      linarith
    have hnear (d : ℕ) (hd : d∈Icc 1 J) : |gAvg n (X/d)-t| ≤ e := by
      obtain ⟨hd0,hdJ⟩ := mem_Icc.mp hd
      have hdX : d ≤ X := by omega
      have hy : 0<X/d := Nat.div_pos hdX hd0
      have hii : i ≤ R*X := hiA.trans (Nat.mul_le_mul_left R hAX)
      have hratio : X ≤ (2*J)*(X/d) := by
        calc
          X  ≤  d*(X/d+1) := (Nat.lt_mul_div_succ X hd0).le
          _  ≤  J*(2*(X/d)) := Nat.mul_le_mul hdJ (by omega)
          _ = _ := by ring
      have hcxy : (i:ℝ) ≤ C*(X/d:ℕ) := by
        dsimp [C]
        exact_mod_cast (show i ≤ 2*R*J*(X/d) from hii.trans (by calc
          R*X  ≤  R*((2*J)*(X/d)) := Nat.mul_le_mul_left R hratio
          _ = _ := by ring))
      rw [abs_sub_comm]
      exact hM i (by omega) (X/d) hy ((Nat.div_le_self X d).trans hXi) hcxy n
    have h := dyadic_approx n X J hX hJ (by omega) t e he.le hnear hjx
    have ha : |fSum n X / X - Z*t| ≤ 3*τ := h.trans (by linarith)
    have eqv : fSum n X-(X:ℝ)*(Z*t)=(X:ℝ)*(fSum n X/X-Z*t) := by field_simp
    rw [eqv,abs_mul,abs_of_pos hxr]
    exact mul_le_mul_of_nonneg_left ha hxr.le
  have ha := abs_le.mp (hlin A le_rfl hAi)
  have hb := abs_le.mp (hlin i hAi le_rfl)
  have htZ : -τ  ≤  Z*t := by
    calc
      -τ  ≤  -τ*t := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr ht01.2)]
      _  ≤  _ := mul_le_mul_of_nonneg_right hz ht01.1
  have hia : (A:ℝ) ≤ i := by exact_mod_cast hAi
  have hdiff := mul_le_mul_of_nonneg_left htZ (sub_nonneg.mpr hia)
  have heqτ : (8*((R:ℝ)+1))*τ=δ := by dsimp [τ]; field_simp
  have htot : (i:ℝ)*τ  ≤  R*A*τ := mul_le_mul_of_nonneg_right hscale hτ.le
  have hgood : -(δ*(A:ℝ)) ≤ fSum n i-fSum n A := by
    have δeq : δ*(A:ℝ)=(8*((R:ℝ)+1))*τ*A := by rw [heqτ]
    nlinarith only [ha.1,ha.2,hb.1,hb.2,hdiff,htot,δeq,
      mul_nonneg (Nat.cast_nonneg R) (mul_nonneg hAr.le hτ.le),mul_nonneg hAr.le hτ.le]
  have hsplit := prefix_split (fun q => F n q) hAi
  change fSum n i=fSum n A+_ at hsplit
  linarith

end
end BandTail

end

end
end
end
end
end

end GoldbachGRHBandBase

section GoldbachGRHRamanujanMobius

open scoped BigOperators

namespace GoldbachExplicitModeledMajor

/-- The reduced-residue exponential sum at numerator one is the Möbius value. -/
theorem ram_one_eq_moebius (q : ℕ) :
    ram q 1 = (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hd (a : ℕ) : ¬ p ^ (a + 1) ∣ 1 := by
        intro ha
        exact (Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt).ne' (Nat.dvd_one.mp ha)
      rw [ram_primePower p k 1 hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k), ite_eq_right (hd k)]
      cases k with
      | zero => norm_num
      | succ k => simp [hd k]
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr, Int.cast_mul]

end GoldbachExplicitModeledMajor


namespace GoldbachGRHWindow

/-- A reduced additive numerator has the exact Möbius/totient model. -/
theorem additiveModel_eq_moebius {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    additiveModel q a = (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
  rw [additiveModel_of_unit a ha]
  have h := additiveModel_eq_reduced_sum (q := q) 1
  have hr : additiveModel q 1 =
      GoldbachExplicitModeledMajor.ram q 1 / (q.totient : ℂ) := by
    simpa only [Nat.cast_one, GoldbachExplicitModeledMajor.ram,
      GoldbachExplicitModeledMajor.phase] using h
  rw [hr, GoldbachExplicitModeledMajor.ram_one_eq_moebius]

end GoldbachGRHWindow

end GoldbachGRHRamanujanMobius

section GoldbachGRHKernel

open MeasureTheory Set Finset
open scoped Interval

namespace GoldbachGRHKernel

open GoldbachFourthMoment (phase phase_add)

noncomputable def kernel (n : ℕ) : ℝ → ℂ :=
  GoldbachWindow.poly (n + 1) fun _ => 1

noncomputable def mass (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (-r)..r, ‖kernel n t‖ ^ 2

theorem kernel_eq_sum (n : ℕ) (t : ℝ) :
    kernel n t = ∑ k ∈ range (n + 1), phase ((k : ℝ) * t) := by
  simp [kernel, GoldbachWindow.poly]

theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (k : ℤ)

theorem kernel_periodic (n : ℕ) : Function.Periodic (kernel n) 1 := by
  intro t
  simp only [kernel_eq_sum, mul_add, mul_one, phase_add, phase_nat, mul_one]

theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  rw [show kernel n = fun t => ∑ k ∈ range (n + 1), phase ((k : ℝ) * t) from
    funext (kernel_eq_sum n)]
  unfold phase
  fun_prop

theorem reflect (n : ℕ) (t : ℝ) :
    kernel n t ^ 2 * phase (-(n : ℝ) * t) = (↑(‖kernel n t‖ ^ 2) : ℂ) := by
  simp only [kernel_eq_sum, ← Complex.normSq_eq_norm_sq]
  exact frontierMedcoreKernelReflection n t

theorem full_parseval (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖kernel n t‖ ^ 2) = (n : ℝ) + 1 := by
  simpa [kernel] using GoldbachWindow.parseval (n + 1) (fun _ => (1 : ℂ))

theorem mass_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mass n r :=
  intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _

theorem mass_mono (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    mass n r ≤ mass n s := by
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hrs
  · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
  · exact ((kernel_continuous n).norm.pow 2).intervalIntegrable _ _

theorem mass_loss (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r ≤ 1 / 2) :
    0 ≤ (n : ℝ) + 1 - mass n r ∧
      (n : ℝ) + 1 - mass n r ≤ 1 / (2 * r) := by
  let F : ℝ → ℝ := fun t => ‖kernel n t‖ ^ 2
  have hF : Continuous F := (kernel_continuous n).norm.pow 2
  have hp : Function.Periodic F 1 := by
    intro t
    simp only [F, kernel_periodic n t]
  have hfull : (∫ t in (-r)..(1 - r), F t) = (n : ℝ) + 1 := by
    have h := hp.intervalIntegral_add_eq (-r) 0
    rw [show -r + 1 = 1 - r by ring, zero_add] at h
    exact h.trans (full_parseval n)
  have hsplit :
      mass n r + (∫ t in r..(1 - r), F t) = (n : ℝ) + 1 := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (-r) r) (hF.intervalIntegrable r (1 - r))
    exact h.trans hfull
  have htail : (n : ℝ) + 1 - mass n r = ∫ t in r..(1 - r), F t := by
    linarith only [hsplit]
  have hordered : r ≤ 1 - r := by linarith only [hh]
  have hrepr : (∫ t in (0 : ℝ)..1, (Ioc r (1 - r)).indicator F t) =
      ∫ t in r..(1 - r), F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hordered,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr (Ioc_subset_Ioc hr.le (by linarith only [hr]))]
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioc r (1 - r) →
      r ≤ |(1 : ℝ) * t - (round ((1 : ℝ) * t) : ℝ)| := by
    intro t ht hz
    rw [one_mul]
    by_cases hhalf : t < 1 / 2
    · have hround : round t = 0 :=
        round_eq_zero_iff.mpr ⟨by linarith only [ht.1], hhalf⟩
      simp only [hround, Int.cast_zero, sub_zero, abs_of_nonneg ht.1]
      exact hz.1.le
    · have hround : round t = 1 := round_eq_iff.mpr (by
        change ((1 : ℤ) : ℝ) - 1 / 2 ≤ t ∧ t < ((1 : ℤ) : ℝ) + 1 / 2
        push_cast
        constructor <;> linarith only [hhalf, ht.2])
      simp only [hround, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith only [hz.2]
  have hbound := goldbach_geometric_tail_l2 (n + 1) 1 Nat.one_pos r hr hh
    (Ioc r (1 - r)) measurableSet_Ioc hcut
  simp only [Nat.cast_one, one_mul] at hbound
  have hboundF : (∫ t in (0 : ℝ)..1, (Ioc r (1 - r)).indicator F t) ≤ 1 / (2 * r) := by
    simpa only [F, kernel_eq_sum, phase, mul_assoc] using hbound
  rw [hrepr] at hboundF
  rw [htail]
  exact ⟨intervalIntegral.integral_nonneg_of_forall hordered (fun _ => sq_nonneg _), hboundF⟩

end GoldbachGRHKernel

end GoldbachGRHKernel

section GoldbachGRHArcs

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachGRHArcs

noncomputable abbrev cap := GoldbachFourthGeometry.wide

/-- Indices of reduced fractions in the closed unit interval. The two endpoints are both
present when the denominator is one. -/
def centers (U : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 U) ×ˢ (Finset.range (U+1))).filter
    (fun i => i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1)

theorem mem_centers {U : ℕ} {i : ℕ × ℕ} :
    i ∈ centers U ↔ 1 ≤ i.1 ∧ i.1 ≤ U ∧ i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1 := by
  simp only [centers, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, _⟩, h₃, h₄⟩
    exact ⟨h₁,h₂,h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨⟨h₁,h₂⟩, by omega⟩,h₃,h₄⟩

theorem centers_mono {Q U : ℕ} (h : Q ≤ U) : centers Q ⊆ centers U := by
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_centers.mp hi
  exact mem_centers.mpr ⟨h₁,h₂.trans h,h₃,h₄⟩

noncomputable def radius (n H q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * (n : ℝ))

noncomputable def center (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

noncomputable def arc (n H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ radius n H i.1}

theorem measurable_arc (n H : ℕ) (i : ℕ × ℕ) : MeasurableSet (arc n H i) := by
  unfold arc
  exact measurableSet_le (show Continuous (fun t : ℝ => |t - center i|) by fun_prop).measurable
    measurable_const

theorem arc_eq_Icc (n H : ℕ) (i : ℕ × ℕ) :
    arc n H i = Set.Icc (center i - radius n H i.1) (center i + radius n H i.1) := by
  ext t
  change |t - center i| ≤ radius n H i.1 ↔ _
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem mem_cap {n U H : ℕ} {t : ℝ} :
    t ∈ cap n U H ↔ ∃ i ∈ centers U, t ∈ arc n H i := by
  constructor
  · rintro ⟨q,a,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨(q,a),mem_centers.mpr ⟨h₁,h₂,h₃,h₄⟩,h₅⟩
  · rintro ⟨⟨q,a⟩,hi,ht⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_centers.mp hi
    exact ⟨q,a,h₁,h₂,h₃,h₄,ht⟩

theorem measurable_cap (n U H : ℕ) : MeasurableSet (cap n U H) := by
  have h : cap n U H = ⋃ i ∈ centers U, arc n H i := by
    ext t
    rw [mem_cap]
    simp only [Set.mem_iUnion]
    constructor <;> rintro ⟨i,hi,ht⟩ <;> exact ⟨i,hi,ht⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurable_arc n H i

theorem arc_mono {n R H : ℕ} (h : R ≤ H) (i : ℕ × ℕ) : arc n R i ⊆ arc n H i := by
  intro t ht
  change |t - center i| ≤ radius n R i.1 at ht
  change |t - center i| ≤ radius n H i.1
  exact ht.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem cap_mono {n Q U R H : ℕ} (hQ : Q ≤ U) (hH : R ≤ H) :
    cap n Q R ⊆ cap n U H := by
  intro t ht
  obtain ⟨i,hi,hit⟩ := mem_cap.mp ht
  exact mem_cap.mpr ⟨i,centers_mono hQ hi,arc_mono hH i hit⟩

theorem common_arc_unique {n U H : ℕ} (hbudget : 2 * H * U < n)
    {i j : ℕ × ℕ} (hi : i ∈ centers U) (hj : j ∈ centers U) {t : ℝ}
    (hti : t ∈ arc n H i) (htj : t ∈ arc n H j) : i = j := by
  obtain ⟨hi₁,hi₂,_,hi₄⟩ := mem_centers.mp hi
  obtain ⟨hj₁,hj₂,_,hj₄⟩ := mem_centers.mp hj
  obtain ⟨h₁,h₂⟩ := GoldbachWideArcs.reduced_centers_eq_of_common_point
    hbudget hi₁ hj₁ hi₂ hj₂ hi₄ hj₄ hti htj
  exact Prod.ext h₁ h₂

/-- A wide arc clipped to the unit interval, with its narrow interval removed when appropriate. -/
noncomputable def cell (n Q H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (arc n H i \ (if i.1 ≤ Q then arc n Q i else ∅)) ∩ Set.Ioc 0 1

theorem measurable_cell (n Q H : ℕ) (i : ℕ × ℕ) : MeasurableSet (cell n Q H i) := by
  unfold cell
  apply MeasurableSet.inter _ measurableSet_Ioc
  apply (measurable_arc n H i).diff
  split
  · exact measurable_arc n Q i
  · exact MeasurableSet.empty

theorem cell_disjoint {n Q U H : ℕ} (hbudget : 2 * H * U < n) :
    (↑(centers U) : Set (ℕ × ℕ)).PairwiseDisjoint (cell n Q H) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  exact hij (common_arc_unique hbudget hi hj hti.1.1 htj.1.1)

theorem cells_eq {n Q U H : ℕ} (hQ : Q ≤ U) (hH : Q ≤ H) (hbudget : 2 * H * U < n) :
    (⋃ i ∈ centers U, cell n Q H i) = (cap n U H \ cap n Q Q) ∩ Set.Ioc 0 1 := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨i,hi,ht⟩
    refine ⟨⟨mem_cap.mpr ⟨i,hi,ht.1.1⟩,?_⟩, ht.2⟩
    intro hN
    obtain ⟨j,hj,htj⟩ := mem_cap.mp hN
    have he := common_arc_unique hbudget hi (centers_mono hQ hj) ht.1.1 (arc_mono hH j htj)
    subst j
    apply ht.1.2
    rw [ite_eq_left (mem_centers.mp hj).2.1]
    exact htj
  · rintro ⟨⟨ht,hnot⟩,hunit⟩
    obtain ⟨i,hi,hti⟩ := mem_cap.mp ht
    refine ⟨i,hi,⟨⟨hti,?_⟩,hunit⟩⟩
    by_cases hic : i.1 ≤ Q
    · rw [ite_eq_left hic]
      intro hnarrow
      apply hnot
      obtain ⟨h₁,_,h₃,h₄⟩ := mem_centers.mp hi
      exact mem_cap.mpr ⟨i,mem_centers.mpr ⟨h₁,hic,h₃,h₄⟩,hnarrow⟩
    · simp [hic]

theorem integrate_difference_eq_sum {n Q U H : ℕ}
    (hQ : Q ≤ U) (hH : Q ≤ H) (hbudget : 2 * H * U < n) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (cap n U H \ cap n Q Q).indicator F t) =
      ∑ i ∈ centers U, ∫ t in cell n Q H i, F t := by
  have hm := (measurable_cap n U H).diff (measurable_cap n Q Q)
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume :=
    (hF.intervalIntegrable (0 : ℝ) 1).1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), setIntegral_indicator hm,
    inter_comm, ← cells_eq hQ hH hbudget]
  exact integral_biUnion_finset (centers U) (fun i _ => measurable_cell n Q H i)
    (cell_disjoint hbudget) (fun i _ => hint.mono_set inter_subset_right)

theorem integrate_middle_split {n Q U H : ℕ}
    (hQ : Q ≤ U) (hH : Q ≤ H) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (cap n U Q \ cap n Q Q).indicator F t) +
      (∫ t in (0 : ℝ)..1, (cap n U H \ cap n U Q).indicator F t) =
        ∫ t in (0 : ℝ)..1, (cap n U H \ cap n Q Q).indicator F t := by
  let L := cap n Q Q
  let M := cap n U Q
  let W := cap n U H
  have hLM : L ⊆ M := cap_mono hQ le_rfl
  have hMW : M ⊆ W := cap_mono le_rfl hH
  have hm := (measurable_cap n U Q).diff (measurable_cap n Q Q)
  have hw := (measurable_cap n U H).diff (measurable_cap n U Q)
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume :=
    (hF.intervalIntegrable (0 : ℝ) 1).1
  have hmi : IntervalIntegrable ((M \ L).indicator F) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator hm)
  have hwi : IntervalIntegrable ((W \ M).indicator F) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator hw)
  change (∫ t in (0 : ℝ)..1, (M \ L).indicator F t) +
    (∫ t in (0 : ℝ)..1, (W \ M).indicator F t) =
    ∫ t in (0 : ℝ)..1, (W \ L).indicator F t
  rw [← intervalIntegral.integral_add hmi hwi]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases hl : t ∈ L
  · have hmt := hLM hl
    simp [hl, hmt]
  · by_cases hmt : t ∈ M
    · have hwt := hMW hmt
      simp [hl, hmt, hwt]
    · by_cases hwt : t ∈ W <;> simp [hl, hmt, hwt]

end GoldbachGRHArcs

end GoldbachGRHArcs

section GoldbachGRHCenterSums

open scoped BigOperators

namespace GoldbachGRHArcs

/-- Group the reduced arc centers by denominator. -/
theorem sum_centers_eq (U : ℕ) {A : Type*} [AddCommMonoid A] (F : ℕ × ℕ → A) :
    (∑ i ∈ centers U, F i) =
      ∑ q ∈ Finset.Icc 1 U, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        F (q, a) := by
  rw [centers, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q hq => ?_
  change (∑ a ∈ Finset.range (U + 1), if a ≤ q ∧ a.Coprime q then F (q, a) else 0) = _
  rw [← Finset.sum_filter]
  have hqU := (Finset.mem_Icc.mp hq).2
  have hs : (Finset.range (U + 1)).filter (fun a => a ≤ q ∧ a.Coprime q) =
      (Finset.range (q + 1)).filter (fun a => a.Coprime q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, ha, hcop⟩
      exact ⟨Nat.lt_succ_of_le ha, hcop⟩
    · rintro ⟨ha, hcop⟩
      exact ⟨by omega, by omega, hcop⟩
  rw [hs]

/-- The least nonnegative representatives enumerate all residues once. -/
theorem sum_range_natCast_zmod (q : ℕ) [NeZero q] {A : Type*} [AddCommMonoid A]
    (f : ZMod q → A) :
    (∑ a ∈ Finset.range q, f (a : ZMod q)) = ∑ a : ZMod q, f a := by
  apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
  · intro a _
    exact Finset.mem_univ _
  · intro a ha b hb hab
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
  · intro a _
    exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  · intro a _
    rfl

/-- Restrict to the reduced numerators of the closed unit interval. The factor
    two allows the endpoints \(0/1\) and \(1/1\) to share their residue. -/
theorem sum_numerators_le_real (q : ℕ) [NeZero q] (f : ZMod q → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), f (a : ZMod q)) ≤
      2 * (∑ a : ZMod q, f a) := by
  calc
    _ ≤ ∑ a ∈ Finset.range (q + 1), f (a : ZMod q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hf a)
    _ = (∑ a ∈ Finset.range q, f (a : ZMod q)) + f (q : ZMod q) :=
      Finset.sum_range_succ _ _
    _ = (∑ a : ZMod q, f a) + f 0 := by
      rw [sum_range_natCast_zmod, ZMod.natCast_self]
    _ ≤ _ := by
      have hzero : f 0 ≤ ∑ a : ZMod q, f a :=
        Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ 0)
      linarith

end GoldbachGRHArcs

end GoldbachGRHCenterSums

section GoldbachGRHArcTransport

open MeasureTheory
open Set hiding center
open scoped Interval

namespace GoldbachGRHArcTransport

open GoldbachGRHArcs

private theorem radius_nonnegative (n H q : ℕ) : 0 ≤ radius n H q := by
  unfold radius
  positivity

private theorem continuous_translate {E : Type*} [TopologicalSpace E]
    {G : ℝ → E} (hG : Continuous G) (c : ℝ) : Continuous (fun t => G (t - c)) :=
  hG.comp (continuous_id.sub continuous_const)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem arc_integral (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E) :
    (∫ t in arc n H i, G (t - center i)) =
      ∫ t in (-(radius n H i.1))..(radius n H i.1), G t := by
  have hr := radius_nonnegative n H i.1
  rw [arc_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] :
      center i - radius n H i.1 ≤ center i + radius n H i.1),
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

private theorem clipped_arc_integral_closed (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E) :
    (∫ t in arc n H i ∩ Ioc 0 1, G (t - center i)) =
      ∫ t in arc n H i ∩ Icc 0 1, G (t - center i) := by
  apply setIntegral_congr_set
  have h : Ioc (0 : ℝ) 1 =ᵐ[volume] Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
  filter_upwards [h] with t ht
  simp only [mem_inter_iff, ht]

theorem clipped_arc_integral_of_interior (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E)
    (hleft : radius n H i.1 ≤ center i) (hright : center i + radius n H i.1 ≤ 1) :
    (∫ t in arc n H i ∩ Ioc 0 1, G (t - center i)) =
      ∫ t in (-(radius n H i.1))..(radius n H i.1), G t := by
  rw [clipped_arc_integral_closed, inter_eq_left.mpr, arc_integral]
  rw [arc_eq_Icc]
  exact Icc_subset_Icc (sub_nonneg.mpr hleft) hright

theorem clipped_arc_integral_zero (n H : ℕ) (G : ℝ → E)
    (hr : radius n H 1 ≤ 1) :
    (∫ t in arc n H (1, 0) ∩ Ioc 0 1, G (t - center (1, 0))) =
      ∫ t in (0 : ℝ)..(radius n H 1), G t := by
  have hnonneg := radius_nonnegative n H 1
  rw [clipped_arc_integral_closed, arc_eq_Icc]
  simp only [show center (1, 0) = 0 by norm_num [center], zero_sub, zero_add, sub_zero]
  rw [Icc_inter_Icc, sup_eq_right.mpr (neg_nonpos.mpr hnonneg), inf_eq_left.mpr hr,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hnonneg]

theorem clipped_arc_integral_one (n H : ℕ) (G : ℝ → E)
    (hr : radius n H 1 ≤ 1) :
    (∫ t in arc n H (1, 1) ∩ Ioc 0 1, G (t - center (1, 1))) =
      ∫ t in (-(radius n H 1))..(0 : ℝ), G t := by
  have hnonneg := radius_nonnegative n H 1
  rw [clipped_arc_integral_closed, arc_eq_Icc]
  simp only [show center (1, 1) = 1 by norm_num [center] ]
  rw [Icc_inter_Icc, sup_eq_left.mpr (sub_nonneg.mpr hr),
    inf_eq_right.mpr (by linarith only [hnonneg] : (1 : ℝ) ≤ 1 + radius n H 1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hnonneg] :
      1 - radius n H 1 ≤ 1), intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

theorem cell_integral_eq_clipped_sub {n Q H : ℕ} (hQH : Q ≤ H) (i : ℕ × ℕ)
    (G : ℝ → E) (hG : Continuous G) :
    (∫ t in cell n Q H i, G (t - center i)) =
      (∫ t in arc n H i ∩ Ioc 0 1, G (t - center i)) -
        if i.1 ≤ Q then (∫ t in arc n Q i ∩ Ioc 0 1, G (t - center i)) else 0 := by
  by_cases hq : i.1 ≤ Q
  · simp only [cell, ite_eq_left hq]
    rw [show (arc n H i \ arc n Q i) ∩ Ioc (0 : ℝ) 1 =
        (arc n H i ∩ Ioc 0 1) \ (arc n Q i ∩ Ioc 0 1) by
      ext t
      simp only [mem_inter_iff, mem_sdiff]
      tauto]
    apply setIntegral_sdiff ((measurable_arc n Q i).inter measurableSet_Ioc)
    · exact ((continuous_translate hG (center i)).intervalIntegrable 0 1).1.mono_set inter_subset_right
    · exact inter_subset_inter_left _ (arc_mono hQH i)
  · simp [cell, hq]

end Integral

/-- A nonnegative translated integrand on the clipped cell is bounded by its full window. -/
theorem cell_l2_le (n Q H : ℕ) (i : ℕ × ℕ) (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) :
    (∫ t in cell n Q H i, G (t - center i)) ≤
      ∫ t in (-(radius n H i.1))..(radius n H i.1), G t := by
  rw [← arc_integral]
  apply setIntegral_mono_set
  · rw [arc_eq_Icc, integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((continuous_translate hG (center i)).intervalIntegrable _ _).1
  · exact Filter.Eventually.of_forall fun t => hG0 (t - center i)
  · exact (show cell n Q H i ⊆ arc n H i from fun _ ht => ht.1.1).eventuallySubset

theorem arc_interior_bounds {n H q a : ℕ} (hH : H ≤ n) (hq : 2 ≤ q) (ha : a ≤ q)
    (hcop : Nat.Coprime a q) :
    radius n H q ≤ center (q, a) ∧ center (q, a) + radius n H q ≤ 1 := by
  have ha0 : 1 ≤ a := by
    by_contra! hn
    have ha' : a = 0 := by omega
    subst a
    have h := (Nat.coprime_zero_left q).mp hcop
    omega
  have haq : a + 1 ≤ q := by
    by_contra! hn
    have ha' : a = q := by omega
    subst a
    have h : q = 1 := by simpa [Nat.Coprime] using hcop
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr : radius n H q ≤ 1 / (q : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radius]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hHn : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hH
    unfold radius
    apply (div_le_iff₀ (mul_pos hqR hnR)).mpr
    rw [← mul_assoc, one_div_mul_cancel hqR.ne', one_mul]
    exact hHn
  refine ⟨hr.trans ?_, (add_le_add_right hr (center (q, a))).trans ?_⟩
  · unfold center
    exact div_le_div_of_nonneg_right (by exact_mod_cast ha0) hqR.le
  · unfold center
    rw [← add_div]
    apply (div_le_iff₀ hqR).mpr
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using (show ((a + 1 : ℕ) : ℝ) ≤ q by
      exact_mod_cast haq)

theorem radius_one_le {n H : ℕ} (hH : H ≤ n) : radius n H 1 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radius]
  · simpa [radius] using (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      (show (H : ℝ) ≤ n by exact_mod_cast hH)


theorem cell_integral_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n Q H q a : ℕ} (hQH : Q ≤ H) (hHn : H ≤ n) (hq : 2 ≤ q) (ha : a ≤ q)
    (hcop : Nat.Coprime a q) (G : ℝ → E) (hG : Continuous G) :
    (∫ t in cell n Q H (q, a), G (t - center (q, a))) =
      (∫ t in (-(radius n H q))..(radius n H q), G t) -
        if q ≤ Q then (∫ t in (-(radius n Q q))..(radius n Q q), G t) else 0 := by
  obtain ⟨hHl, hHr⟩ := arc_interior_bounds hHn hq ha hcop
  obtain ⟨hQl, hQr⟩ := arc_interior_bounds (hQH.trans hHn) hq ha hcop
  rw [cell_integral_eq_clipped_sub hQH (q, a) G hG,
    clipped_arc_integral_of_interior n H (q, a) G hHl hHr,
    clipped_arc_integral_of_interior n Q (q, a) G hQl hQr]

/-- The two denominator-one cells assemble to a full translated window. -/
theorem cell_integral_endpoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n Q H : ℕ} (hQH : Q ≤ H) (hHn : H ≤ n) (G : ℝ → E) (hG : Continuous G) :
    (∫ t in cell n Q H (1, 0), G (t - center (1, 0))) +
      (∫ t in cell n Q H (1, 1), G (t - center (1, 1))) =
      (∫ t in (-(radius n H 1))..(radius n H 1), G t) -
        if 1 ≤ Q then (∫ t in (-(radius n Q 1))..(radius n Q 1), G t) else 0 := by
  have hQn := hQH.trans hHn
  have hfull (R : ℕ) :
      (∫ t in (0 : ℝ)..(radius n R 1), G t) +
        (∫ t in (-(radius n R 1))..(0 : ℝ), G t) =
          ∫ t in (-(radius n R 1))..(radius n R 1), G t := by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _)
  simp only [cell_integral_eq_clipped_sub hQH _ G hG,
    clipped_arc_integral_zero n H G (radius_one_le hHn),
    clipped_arc_integral_zero n Q G (radius_one_le hQn),
    clipped_arc_integral_one n H G (radius_one_le hHn),
    clipped_arc_integral_one n Q G (radius_one_le hQn)]
  by_cases h : 1 ≤ Q
  · simp only [ite_eq_left h]
    rw [← hfull H, ← hfull Q]
    abel
  · simpa only [ite_eq_right h, sub_zero] using hfull H

theorem cell_kernel_interior {n Q H q a : ℕ} (hQH : Q ≤ H) (hHn : H ≤ n)
    (hq : 2 ≤ q) (ha : a ≤ q) (hcop : Nat.Coprime a q) :
    (∫ t in cell n Q H (q, a), ‖GoldbachGRHKernel.kernel n (t - center (q, a))‖ ^ 2) =
      GoldbachGRHKernel.mass n (radius n H q) -
        if q ≤ Q then GoldbachGRHKernel.mass n (radius n Q q) else 0 :=
  cell_integral_interior hQH hHn hq ha hcop _
    ((GoldbachGRHKernel.kernel_continuous n).norm.pow 2)

theorem cell_kernel_endpoints {n Q H : ℕ} (hQH : Q ≤ H) (hHn : H ≤ n) :
    (∫ t in cell n Q H (1, 0), ‖GoldbachGRHKernel.kernel n (t - center (1, 0))‖ ^ 2) +
      (∫ t in cell n Q H (1, 1), ‖GoldbachGRHKernel.kernel n (t - center (1, 1))‖ ^ 2) =
      GoldbachGRHKernel.mass n (radius n H 1) -
        if 1 ≤ Q then GoldbachGRHKernel.mass n (radius n Q 1) else 0 :=
  cell_integral_endpoints hQH hHn _ ((GoldbachGRHKernel.kernel_continuous n).norm.pow 2)

end GoldbachGRHArcTransport

end GoldbachGRHArcTransport

section GoldbachGRHModelDef

namespace GoldbachGRHModel

/-- The principal model on a single reduced rational arc. -/
noncomputable def model (n : ℕ) (i : ℕ × ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) *
    GoldbachGRHKernel.kernel n (t - GoldbachGRHArcs.center i)

theorem model_continuous (n : ℕ) (i : ℕ × ℕ) : Continuous (model n i) :=
  continuous_const.mul ((GoldbachGRHKernel.kernel_continuous n).comp
    (continuous_id.sub continuous_const))

end GoldbachGRHModel

end GoldbachGRHModelDef

section GoldbachGRHModelAssembly

open Finset MeasureTheory
open scoped ComplexConjugate

namespace GoldbachGRHModelAssembly

open GoldbachGRHArcs (cell centers center radius)
open GoldbachGRHKernel (kernel mass)
open GoldbachFourthMoment (phase phase_add)
open GoldbachGRHModel (model)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)

noncomputable def massDifference (n Q H q : ℕ) : ℝ :=
  mass n (radius n H q) - if q ≤ Q then mass n (radius n Q q) else 0

noncomputable def signedFactor (n q a : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    phase (-(n : ℝ) * center (q, a))

private theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  symm
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem signedFactor_zero (n : ℕ) : signedFactor n 1 0 = 1 := by
  simp [signedFactor, center, phase]

private theorem signedFactor_one (n : ℕ) : signedFactor n 1 1 = 1 := by
  simp [signedFactor, center, phase_neg, GoldbachGRHKernel.phase_nat]

theorem model_square_eq (n q a : ℕ) (t : ℝ) :
    model n (q, a) t ^ 2 * phase (-(n : ℝ) * t) =
      signedFactor n q a * (↑(‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  have hphase : -(n : ℝ) * t =
      -(n : ℝ) * center (q, a) + -(n : ℝ) * (t - center (q, a)) := by ring
  rw [← GoldbachGRHKernel.reflect n (t - center (q, a)), model, hphase, phase_add]
  unfold signedFactor
  ring

theorem cell_model_integral (n Q H q a : ℕ) :
    (∫ t in cell n Q H (q, a), model n (q, a) t ^ 2 * phase (-(n : ℝ) * t)) =
      signedFactor n q a *
        (↑(∫ t in cell n Q H (q, a), ‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  simp_rw [model_square_eq]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

theorem sum_signedFactor (n q : ℕ) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), signedFactor n q a) =
      coefficient q n := by
  rw [coefficient, ram_one_eq_moebius, ram, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold signedFactor
  congr 1
  have h : -(n : ℝ) * center (q, a) = -((n : ℝ) * a / q) := by
    simp only [center, ← mul_div_assoc, neg_mul, neg_div]
  rw [h, phase_neg]
  rfl

/-- Grouping the centered kernels by denominator recovers the exact Ramanujan model. -/
theorem sum_cell_model {n Q H U : ℕ} (_hU : 1 ≤ U) (hQH : Q ≤ H) (hHn : H ≤ n) :
    (∑ i ∈ centers U, ∫ t in cell n Q H i, model n i t ^ 2 * phase (-(n : ℝ) * t)) =
      ∑ q ∈ Icc 1 U, coefficient q n * (massDifference n Q H q : ℂ) := by
  classical
  rw [GoldbachGRHArcs.sum_centers_eq]
  refine sum_congr rfl fun q hq => ?_
  have hq1 := (mem_Icc.mp hq).1
  by_cases hqOne : q = 1
  · subst q
    have hf : ((range (1 + 1)).filter (fun a : ℕ => Nat.Coprime a 1)) =
        ({0, 1} : Finset ℕ) := by
      ext a
      simp only [mem_filter, mem_range, Nat.coprime_one_right_iff, and_true,
        mem_insert, mem_singleton]
      omega
    rw [hf, sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [cell_model_integral, signedFactor_zero, signedFactor_one, one_mul,
      ← Complex.ofReal_add, GoldbachGRHArcTransport.cell_kernel_endpoints hQH hHn,
      GoldbachExplicitModeledMajor.coefficient_one, massDifference]
  · have hq2 : 2 ≤ q := by omega
    have hf : ((range (q + 1)).filter (fun a => Nat.Coprime a q)) =
        (range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨haq, hcop⟩
        have hne : a ≠ q := by
          intro heq
          subst a
          have h : q = 1 := by simpa [Nat.Coprime] using hcop
          exact hqOne h
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp haq) hne, hcop⟩
      · rintro ⟨haq, hcop⟩
        exact ⟨haq.trans (Nat.lt_succ_self q), hcop⟩
    rw [hf, ← sum_signedFactor, Finset.sum_mul]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨haq, hcop⟩ := mem_filter.mp ha
    rw [cell_model_integral, GoldbachGRHArcTransport.cell_kernel_interior hQH hHn hq2
      (mem_range.mp haq).le hcop, massDifference]

theorem sum_cell_model_re {n Q H U : ℕ} (hU : 1 ≤ U) (hQH : Q ≤ H) (hHn : H ≤ n) :
    (∑ i ∈ centers U, ∫ t in cell n Q H i, model n i t ^ 2 * phase (-(n : ℝ) * t)).re =
      ∑ q ∈ Icc 1 U, (coefficient q n).re * massDifference n Q H q := by
  rw [sum_cell_model hU hQH hHn, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end GoldbachGRHModelAssembly

end GoldbachGRHModelAssembly

section GoldbachGRHWindowEnergy

open Finset MeasureTheory
open scoped Interval

namespace GoldbachGRHWindowEnergy

open GoldbachWindow

/-- The low-frequency estimate summed over a finite family with a common window length. -/
theorem sum_low_frequency_le {ι : Type*} (s : Finset ι) (N h : ℕ)
    (b : ι → ℕ → ℂ) (δ C : ℝ) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hwidth : 6 * (h : ℝ) * δ ≤ 1)
    (hwindow : ∀ m ∈ range (N + h), ∑ i ∈ s, ‖moving N h (b i) m‖^2 ≤ C) :
    (h : ℝ)^2 / 4 * (∑ i ∈ s, ∫ t in (-δ)..δ, ‖poly N (b i) t‖^2) ≤
      ((N + h : ℕ) : ℝ) * C := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ∑ m ∈ range (N + h), ‖moving N h (b i) m‖^2 :=
      Finset.sum_le_sum fun i _ => low_frequency_le N h (b i) δ hh hδ hwidth
    _ = ∑ m ∈ range (N + h), ∑ i ∈ s, ‖moving N h (b i) m‖^2 := Finset.sum_comm
    _ ≤ ∑ _ ∈ range (N + h), C := Finset.sum_le_sum hwindow
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

/-- Choose the integer window by rounding down the reciprocal of the frequency width. -/
theorem sum_low_frequency_width_le {ι : Type*} (s : Finset ι) (N : ℕ)
    (b : ι → ℕ → ℂ) (δ C : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/24)
    (hlarge : 1 ≤ (N : ℝ) * δ) (hC : 0 ≤ C)
    (hwindow : ∀ m : ℕ, ∑ i ∈ s,
      ‖moving N ⌊1 / (12 * δ)⌋₊ (b i) m‖^2 ≤ C) :
    (∑ i ∈ s, ∫ t in (-δ)..δ, ‖poly N (b i) t‖^2) ≤ 4608 * (N : ℝ) * δ^2 * C := by
  let h := ⌊1 / (12 * δ)⌋₊
  have hz : 0 < 12 * δ := by positivity
  have hrec : 2 ≤ 1 / (12 * δ) := (le_div_iff₀ hz).2 (by linarith)
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_floor (by simpa using hrec))
  have hhlo : 1 / (24 * δ) ≤ (h : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (1 / (12 * δ))
    change 1 / (12 * δ) < (h : ℝ) + 1 at hfloor
    have heq : 1 / (24 * δ) = (1 / (12 * δ)) / 2 := by ring
    rw [heq]
    linarith
  have hhhi : (h : ℝ) ≤ 1 / (12 * δ) := Nat.floor_le (by positivity)
  have hwidth : 6 * (h : ℝ) * δ ≤ 1 := by
    have h := (le_div_iff₀ hz).1 hhhi
    nlinarith only [h]
  have hhN : (h : ℝ) ≤ (N : ℝ) := hhhi.trans <|
    (div_le_iff₀ hz).2 (by nlinarith only [hlarge])
  have hb := sum_low_frequency_le s N h b δ C hh hδ.le hwidth (fun m _ => hwindow m)
  let E := ∑ i ∈ s, ∫ t in (-δ)..δ, ‖poly N (b i) t‖^2
  have hE : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro i hi
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hhscale : 1 ≤ (24 * δ) * (h : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < 24 * δ)).1 hhlo
    simpa [mul_comm] using h
  have hEbound : (h : ℝ)^2 / 4 * E ≤ 2 * (N : ℝ) * C := by
    exact hb.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hC)
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hhscale 2
  calc
    E ≤ ((24 * δ) * (h : ℝ))^2 * E := by
      simpa only [one_pow, one_mul] using (mul_le_mul_of_nonneg_right hsq hE)
    _ = (4 * (24 * δ)^2) * ((h : ℝ)^2 / 4 * E) := by ring
    _ ≤ (4 * (24 * δ)^2) * (2 * (N : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hEbound (by positivity)
    _ = _ := by ring

/-- Young's inequality written with the energy of the original sum. -/
private theorem norm_square_sub_square_le (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z^2 - w^2‖ ≤ (1 + 1/η) * ‖z-w‖^2 + η * ‖z‖^2 := by
  have hfactor : z^2 - w^2 = (2 : ℂ) * z * (z-w) - (z-w)^2 := by ring
  have hmain :
      2 * ‖z‖ * ‖z - w‖ ≤ (1 / η) * ‖z - w‖^2 + η * ‖z‖^2 := by
    apply (le_of_mul_le_mul_right ?_ hη)
    have hsq := sq_nonneg (η * ‖z‖ - ‖z-w‖)
    field_simp
    nlinarith only [hsq]
  calc
    _ ≤ ‖(2 : ℂ) * z * (z-w)‖ + ‖(z-w)^2‖ := hfactor ▸ norm_sub_le _ _
    _ = 2 * ‖z‖ * ‖z-w‖ + ‖z-w‖^2 := by simp [norm_pow]
    _ ≤ _ := by linarith [hmain]

set_option maxHeartbeats 1500000 in
/-- On disjoint sets, compare the squared model with the original squared sum using its
global energy. The factors of modulus at most one can encode any target frequency. -/
theorem sum_setIntegral_square_difference_le {ι : Type*} (s : Finset ι)
    (D : ι → Set ℝ) (hD : ∀ i ∈ s, MeasurableSet (D i))
    (hsub : ∀ i ∈ s, D i ⊆ Set.Ioc 0 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint D) (S : ℝ → ℂ) (M : ι → ℝ → ℂ)
    (osc : ℝ → ℂ) (hS : Continuous S) (hM : ∀ i ∈ s, Continuous (M i))
    (hosc : Continuous osc) (hnorm : ∀ t, ‖osc t‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    (∑ i ∈ s, ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖) ≤
      (1 + 1/η) * (∑ i ∈ s, ∫ t in D i, ‖S t - M i t‖^2) +
      η * (∫ t in (0 : ℝ)..1, ‖S t‖^2) := by
  let A (t : ℝ) := ‖S t‖^2
  let C (i : ι) (t : ℝ) := ‖S t - M i t‖^2
  have hA : Continuous A := hS.norm.pow 2
  have hAI : IntegrableOn A (Set.Ioc 0 1) volume := (hA.intervalIntegrable 0 1).1
  have hAi (i : ι) (hi : i ∈ s) : IntegrableOn A (D i) volume := hAI.mono_set (hsub i hi)
  have hUsed : (⋃ i ∈ s, D i) ⊆ Set.Ioc 0 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  have htotal : (∑ i ∈ s, ∫ t in D i, A t) ≤ ∫ t in (0 : ℝ)..1, A t := by
    rw [← integral_biUnion_finset s hD hdisj hAi,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_mono_set hAI (Filter.Eventually.of_forall (fun _ => by positivity))
      hUsed.eventuallySubset
  have hlocal (i : ι) (hi : i ∈ s) :
      ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖ ≤
        (1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t) := by
    have hCt : Continuous (C i) := ((hS.sub (hM i hi)).norm.pow 2)
    have hCi : IntegrableOn (C i) (D i) volume :=
      (hCt.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hF : Continuous fun t => (S t ^ 2 - M i t ^ 2) * osc t :=
      ((hS.pow 2).sub ((hM i hi).pow 2)).mul hosc
    have hFi : IntegrableOn (fun t => ‖(S t ^ 2 - M i t ^ 2) * osc t‖) (D i) volume :=
      (hF.norm.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    calc
      _ ≤ ∫ t in D i, ‖(S t ^ 2 - M i t ^ 2) * osc t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D i, (1+1/η) * C i t + η * A t := by
        apply integral_mono hFi ((hCi.const_mul _).add ((hAi i hi).const_mul _))
        intro t
        change ‖(S t ^ 2 - M i t ^ 2) * osc t‖ ≤
          (1+1/η) * ‖S t - M i t‖^2 + η * ‖S t‖^2
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm t)).trans
          (norm_square_sub_square_le (S t) (M i t) hη)
      _ = _ := by rw [integral_add (hCi.const_mul _) ((hAi i hi).const_mul _),
        integral_const_mul, integral_const_mul]
  calc
    _ ≤ ∑ i ∈ s, ((1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t)) :=
      Finset.sum_le_sum hlocal
    _ = (1+1/η) * (∑ i ∈ s, ∫ t in D i, C i t) + η * (∑ i ∈ s, ∫ t in D i, A t) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal hη.le)

end GoldbachGRHWindowEnergy

end GoldbachGRHWindowEnergy

section GoldbachGRHAnalytic

open Finset
open scoped Interval Classical

namespace GoldbachGRHAnalytic

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachWindow (poly moving)
open GoldbachGRHWindow (additiveModel primeLog)
open GoldbachGRHKernel (kernel)

/-- Fourier coefficients of the deviation from the principal local model. -/
noncomputable def errorCoeff {q : ℕ} [NeZero q] (a : ZMod q) (k : ℕ) : ℂ :=
  primeLog k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a

theorem shifted_error_eq {q : ℕ} [NeZero q] (n a : ℕ) (β : ℝ) :
    poly (n+1) (errorCoeff (a : ZMod q)) β =
      primeSum n ((a : ℝ) / (q:ℝ) + β) -
        additiveModel q (a : ZMod q) * kernel n β := by
  unfold kernel poly errorCoeff primeSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_mul, one_mul, GoldbachGRHWindow.stdAddChar_nat_pair]
  change (primeWeight k : ℂ) * phase ((a:ℝ)*(k:ℝ)/(q:ℝ)) * phase ((k:ℝ)*β) -
    additiveModel q (a : ZMod q) * phase ((k:ℝ)*β) =
      (primeWeight k : ℂ) * phase ((k:ℝ)*((a:ℝ)/(q:ℝ)+β)) -
        additiveModel q (a : ZMod q) * phase ((k:ℝ)*β)
  rw [mul_assoc, ← phase_add]
  congr 3
  ring

theorem prime_sum_energy_le (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in (0:ℝ)..1, ‖primeSum n t‖^2) ≤ ((n:ℝ)+1)*(Real.log (n:ℝ))^2 := by
  change (∫ t in (0:ℝ)..1, ‖poly (n+1) (fun k => (primeWeight k:ℂ)) t‖^2) ≤ _
  rw [GoldbachWindow.parseval]
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  calc
    _ ≤ ∑ k ∈ range (n+1), (Real.log (n:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro k hk
      unfold primeWeight
      by_cases hp : k.Prime
      · rw [ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
          (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
        exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
          (Real.log_le_log (by exact_mod_cast hp.pos)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))) _
      · simpa [hp] using (sq_nonneg (Real.log (n:ℝ)))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]


end GoldbachGRHAnalytic
end GoldbachGRHAnalytic

section GoldbachGRHBudget

open Filter Finset
open scoped Topology

namespace GoldbachGRHBudget

def narrow (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
noncomputable def width (n : ℕ) : ℕ := 256 * cutoff n * narrow n

private theorem log_nat_le (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n+2) : ℝ) ≤ 4 * Real.log (n:ℝ) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnon : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hpow : (2:ℝ)^(Nat.log 2 (n+2)) ≤ ((n+2 : ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hraw := Real.log_le_log (by positivity) hpow
  have hin : ((n+2 : ℕ) : ℝ) ≤ (n:ℝ)^2 := by
    push_cast
    nlinarith only [hnR, sq_nonneg ((n:ℝ)-2)]
  have hlog := Real.log_le_log (by positivity) hin
  rw [Real.log_pow] at hraw hlog
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 (n+2)) : 0≤(_ : ℝ))
  push_cast at hlog hraw
  linarith only [hm, hraw, hlog]

theorem eventually_log_pow_le (k : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n:ℝ))^k ≤ c * (n:ℝ)^a := by
  have h := (isLittleO_log_rpow_rpow_atTop (s:=a) k ha).def hc
  filter_upwards [h.natCast_atTop] with n hn
  simpa only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
    using (le_abs_self ((Real.log (n:ℝ))^(k:ℝ))).trans hn

theorem eventual_geometry :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ narrow n ∧ narrow n ≤ cutoff n ∧ cutoff n ≤ n ∧
      24 * width n ≤ n ∧ 2 * width n * cutoff n < n := by
  obtain ⟨N,hN⟩ := GoldbachFourthGeometry.eventually_strip_budget
  have hroot : ∀ᶠ n : ℕ in atTop, (3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (3:ℝ))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ), hroot,
    eventually_log_pow_le 2 (1/3) (1/32) (by norm_num) (by norm_num)] with n hnN hn h3 hlog
  obtain ⟨hU,hH,hNn⟩ := hN n hnN
  change 2 * width n * (4 * cutoff n) < n at hU
  have hQ₀ : 1 ≤ narrow n := by
    unfold narrow
    exact Nat.pow_pos (Nat.log_pos (by decide) (by omega))
  have hQ : narrow n ≤ cutoff n := by
    apply Nat.le_floor
    calc
      (narrow n : ℝ) ≤ (4 * Real.log (n:ℝ))^2 := by
        unfold narrow
        push_cast
        exact pow_le_pow_left₀ (by positivity) (log_nat_le n hn) _
      _ = 16 * Real.log (n:ℝ)^2 := by ring
      _ ≤ (n:ℝ)^(1/3:ℝ) := by
        have ht := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤16 by norm_num)
        nlinarith only [ht, Real.rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ)]
  have hU3 : 3 ≤ cutoff n := Nat.le_floor (by exact h3)
  have hW : 24 * width n ≤ n := by
    have ht := Nat.mul_le_mul_left (2*width n) (show 12 ≤ 4*cutoff n by omega)
    omega
  have hBudget : 2 * width n * cutoff n < n := by
    have ht := Nat.mul_le_mul_left (2*width n) (show cutoff n ≤ 4*cutoff n by omega)
    exact ht.trans_lt hU
  exact ⟨hn,hQ₀,hQ,(by change 4 * cutoff n ≤ n at hNn; omega),hW,hBudget⟩

theorem width_ge_cutoff (n : ℕ) (h : 1 ≤ narrow n) : cutoff n ≤ width n := by
  unfold width
  have hh := Nat.mul_le_mul_left (256 * cutoff n) h
  omega

end GoldbachGRHBudget
end GoldbachGRHBudget

section GoldbachGRHSignedModel

open Filter
open scoped Topology BigOperators ComplexConjugate

namespace GoldbachGRHSignedModel

open Finset

theorem weighted_suffix_lower (f : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (m A : ℕ) (w : ℕ → ℝ), Monotone w → (∀ q ≥ A, 0 ≤ w q) →
      (∀ k, A ≤ k → k ≤ A+m → -ε ≤ ∑ q ∈ Ioc k (A+m), f q) →
      -(ε * w (A+m)) ≤ ∑ q ∈ Ioc A (A+m), f q * w q := by
  intro m
  induction m with
  | zero =>
    intro A w _ hw _
    simpa using neg_nonpos.mpr (mul_nonneg hε (hw A le_rfl))
  | succ m ih =>
    intro A w hw hw₀ hfloor
    let B := A + (m+1)
    let v : ℕ → ℝ := fun q => w q-w (A+1)
    have hB : A+1+m=B := by dsimp [B]; omega
    have hv : Monotone v := by
      intro i j hij
      exact sub_le_sub_right (hw hij) _
    have hv₀ (q : ℕ) (hq : A+1 ≤ q) : 0 ≤ v q := sub_nonneg.mpr (hw hq)
    have hsub : -(ε * v B) ≤ ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [← hB]
      apply ih (A+1) v hv hv₀
      intro k hk hkB
      simpa only [hB] using hfloor k (by omega) (show k ≤ B from hB ▸ hkB)
    have hs : Ioc A B = insert (A+1) (Ioc (A+1) B) := by
      ext k
      have hAB : A+1 ≤ B := by dsimp [B]; omega
      simp only [mem_Ioc, mem_insert]
      omega
    have hnin : A+1 ∉ Ioc (A+1) B := by simp
    have hsum :
        (∑ q ∈ Ioc A B, f q * w q) =
          w (A+1) * (∑ q ∈ Ioc A B, f q) +
            ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [hs]
      simp only [sum_insert hnin, v, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    have hf := hfloor A le_rfl (by omega)
    have hfirst : -(ε * w (A+1)) ≤ w (A+1) * (∑ q ∈ Ioc A B, f q) := by
      simpa [B, mul_comm] using mul_le_mul_of_nonneg_left hf (hw₀ (A+1) (by omega))
    change -(ε * w B) ≤ ∑ q ∈ Ioc A B, f q * w q
    rw [hsum]
    dsimp [v] at hsub
    calc
      _ = -(ε*w (A+1)) + -(ε*(w B-w (A+1))) := by ring
      _ ≤ _ := add_le_add hfirst hsub

theorem weighted_suffix_lower_of_le_one (f w : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    {A B : ℕ} (hAB : A ≤ B) (hw : Monotone w) (hw₀ : ∀ q ≥ A, 0 ≤ w q) (hwend : w B ≤ 1)
    (hfloor : ∀ k, A ≤ k → k ≤ B → -ε ≤ ∑ q ∈ Ioc k B, f q) :
    -ε ≤ ∑ q ∈ Ioc A B, f q * w q := by
  have hlen : A+(B-A)=B := Nat.add_sub_of_le hAB
  have hh := weighted_suffix_lower f ε hε (B-A) A w hw hw₀
  rw [hlen] at hh
  exact (by nlinarith [mul_le_mul_of_nonneg_left hwend hε] : -ε ≤ -(ε * w B)).trans (hh hfloor)

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

private theorem inverse_squares_ge_two_le (X : ℕ) :
    (∑ j ∈ Icc 2 X, ((j : ℝ)^2)⁻¹) ≤ 3/4 := by
  by_cases hX : 2 ≤ X
  · rw [← sum_Ioc_add_eq_sum_Icc hX]
    have hh := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (2 : ℕ) ≠ 0) hX
    norm_num at hh ⊢
    linarith [show 0 ≤ ((X : ℝ))⁻¹ by positivity]
  · norm_num [Icc_eq_empty_of_lt (lt_of_not_ge hX)]

private theorem product_one_sub_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haF := hf a (mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (hs i hi).1
    have hh := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr haF.2)
    nlinarith only [hh, mul_nonneg haF.1 hsum]

private noncomputable def correctionLoss (n p : ℕ) : ℝ :=
  if p ∣ n then 0 else (((p : ℝ)-1)^2)⁻¹

private theorem odd_prime_ge_three {n p : ℕ} (hn : Even n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) : 3 ≤ p := by
  have hp2 := hp.two_le
  by_contra! hh
  have hp₂ : p = 2 := by omega
  apply hpn
  rw [hp₂]
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by omega⟩

private theorem correctionLoss_bounds {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    0 ≤ correctionLoss n p ∧ correctionLoss n p ≤ 1 := by
  unfold correctionLoss
  by_cases hpN : p ∣ n
  · simp [hpN]
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_ge_three hn hp hpN
    rw [ite_eq_right hpN]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((p:ℝ)-2)])⟩

private theorem local_correction_floor (n p k : ℕ) (hp : p.Prime) :
    1 - correctionLoss n p ≤ ∑ d ∈ (p^k).divisors, BandTail.z n d := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  rw [Nat.sum_divisors_prime_pow hp,
    BandTail.localReduce (fun j => BandTail.z n (p^j))
      (fun j => by simp [BandTail.z,BandTail.h_cube n p j hp])]
  simp only [pow_zero,pow_one,(BandTail.z_mult n).map_one]
  simp only [correctionLoss,BandTail.z,ArithmeticFunction.coe_mk,
    BandTail.h_prime n p hp,BandTail.h_square n p hp,Nat.cast_pow]
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true, sub_zero]
    have hpos : 0 ≤ (1 / ((p : ℝ)-1)) / (p : ℝ) := by positivity
    have hcancel : (1 / ((p : ℝ)-1)) / (p : ℝ) +
        (-(p : ℝ) / ((p : ℝ)-1)) / (p : ℝ)^2 = 0 := by
      field_simp; ring
    split_ifs <;> first | omega | linarith only [hpos,hcancel]
  · simp only [hpn, ite_false, zero_div, ite_self, add_zero]
    have hneg : (-(p : ℝ) / ((p : ℝ)-1)^2) / (p : ℝ) = -(((p : ℝ)-1)^2)⁻¹ := by
      field_simp
    rw [hneg]
    split_ifs <;> linarith [show 0 ≤ (((p : ℝ)-1)^2)⁻¹ by positivity]

theorem signed_divisors_quarter (n M : ℕ) (hn : Even n) (hM : 0 < M) :
    (1/4 : ℝ) ≤ ∑ d ∈ M.divisors, BandTail.z n d := by
  classical
  let s := M.factorization.support
  let P := s.filter (fun p => ¬ p ∣ n)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp))
  have hle (p : ℕ) (hp : p ∈ s) : p ≤ M :=
    Nat.le_of_dvd hM (Nat.dvd_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp)))
  have hM' (p : ℕ) (hp : p ∈ P) : 3 ≤ p :=
    odd_prime_ge_three hn (hprime p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hinj : Set.InjOn (fun p : ℕ => p-1) (↑P : Set ℕ) := by
    intro p hp q hq he
    have h1 := hM' p hp
    have h2 := hM' q hq
    change p - 1 = q - 1 at he
    omega
  have himage : P.image (fun p => p-1) ⊆ Icc 2 M := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have h1 := hM' p hp
    have h2 := hle p (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ p ∈ s, correctionLoss n p) ≤ 3/4 := by
    calc
      _ = ∑ p ∈ P, (((p : ℝ)-1)^2)⁻¹ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases hpN : p ∣ n <;> simp [correctionLoss,hpN]
      _ = ∑ p ∈ P, ((((p-1 : ℕ) : ℝ)^2))⁻¹ := by
        apply sum_congr rfl
        intro p hp
        rw [Nat.cast_sub (by have := hM' p hp; omega)]
        norm_cast
      _ = ∑ j ∈ P.image (fun p : ℕ => p-1), ((j : ℝ)^2)⁻¹ := by rw [sum_image hinj]
      _ ≤ ∑ j ∈ Icc 2 M, ((j : ℝ)^2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => by positivity)
      _ ≤ _ := inverse_squares_ge_two_le M
  let A : ArithmeticFunction ℝ := BandTail.z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (BandTail.z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,BandTail.z n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  change _ ≤ ∏ p ∈ s, A (p^M.factorization p)
  calc
    _ ≤ 1 - ∑ p ∈ s, correctionLoss n p := by linarith
    _ ≤ ∏ p ∈ s, (1 - correctionLoss n p) :=
      product_one_sub_ge s _ (fun p hp => correctionLoss_bounds hn (hprime p hp))
    _ ≤ _ := by
      apply prod_le_prod₀
      · exact fun p hp => sub_nonneg.mpr (correctionLoss_bounds hn (hprime p hp)).2
      · intro p hp
        rw [he]
        exact local_correction_floor n p _ (hprime p hp)

theorem correction_prefix_eighth :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, Even n →
      (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (8 * BandTail.universal)]
    with J hJ hlarge
  refine ⟨hJ, ?_⟩
  intro n hn
  have hJ' : 0 < J := hJ
  have hu := BandTail.uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ' (by
    intro d hd
    obtain ⟨hd, hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc, not_and] at hd'
    omega)
  have hh := signed_divisors_quarter n J.factorial hn J.factorial_pos
  rw [← sum_sdiff (s₁ := Icc 1 J) (s₂ := J.factorial.divisors) (BandTail.prefixDiv J)] at hh
  have ht := sum_le_sum (s := J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (BandTail.z n d))
  have hsmall : BandTail.universal / (J : ℝ)^(1/4 : ℝ) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    change 8 * BandTail.universal ≤ (J : ℝ)^(1/4 : ℝ) at hlarge
    linarith
  linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

noncomputable def harmonicG (n X : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 X, BandTail.g n k / (k : ℝ)

noncomputable def harmonicF (n X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, BandTail.F n q / (q : ℝ)

theorem g_unit_interval (n k : ℕ) : 0 ≤ BandTail.g n k ∧ BandTail.g n k ≤ 1 := by
  simp [BandTail.g]
  split_ifs <;> norm_num

private theorem harmonicG_sub (n : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    harmonicG n B - harmonicG n A =
      ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) := by
  have h := BandTail.prefix_split (fun k => BandTail.g n k / (k : ℝ)) hAB
  unfold harmonicG
  linarith

theorem harmonicG_mono (n : ℕ) : Monotone (harmonicG n) := by
  intro A B hAB
  have h := harmonicG_sub n hAB
  have hn : 0 ≤ ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) :=
    sum_nonneg fun k _ => div_nonneg (g_unit_interval n k).1 (Nat.cast_nonneg _)
  linarith

theorem g_boundary_le_mean (n X d : ℕ) (hX : 0 < X) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ (d : ℝ) * BandTail.gAvg n X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hsub : Ioc (X/d) X ⊆ Icc 1 X := by
    intro k hk
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le (X/d)).trans_lt (mem_Ioc.mp hk).1), (mem_Ioc.mp hk).2⟩
  rw [harmonicG_sub n (Nat.div_le_self X d)]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, BandTail.g n k * ((d : ℝ)/X) := by
      apply sum_le_sum
      intro k hk
      have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
      have hxk := (Nat.div_lt_iff_lt_mul hd).mp (mem_Ioc.mp hk).1
      have hxkR : (X : ℝ) ≤ k * d := by exact_mod_cast hxk.le
      have hcoeff : (1 : ℝ)/(k : ℝ) ≤ (d : ℝ)/X :=
        (div_le_div_iff₀ hkR hXR).mpr (by nlinarith)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hcoeff (g_unit_interval n k).1
    _ ≤ ∑ k ∈ Icc 1 X, BandTail.g n k * ((d : ℝ)/X) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (g_unit_interval n k).1 (by positivity))
    _ = _ := by
      rw [← sum_mul]
      unfold BandTail.gAvg BandTail.gSum
      ring

theorem g_boundary_le_log (n X d : ℕ) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ 1 + Real.log d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  by_cases hX : X = 0
  · simp [hX, harmonicG]
    positivity
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hfloor := Nat.div_le_self X d
  have hQ : (0 : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by positivity
  have hdiv : (X : ℝ) / (((X / d : ℕ) : ℝ) + 1) ≤ d := by
    apply (div_le_iff₀ hQ).mpr
    exact_mod_cast (Nat.lt_mul_div_succ X hd).le
  have hlogs : Real.log (X : ℝ) - Real.log (((X / d : ℕ) : ℝ) + 1) ≤ Real.log d := by
    rw [← Real.log_div hXR.ne' hQ.ne']
    exact Real.log_le_log (div_pos hXR hQ) hdiv
  have hH := harmonic_le_one_add_log X
  have hL := log_add_one_le_harmonic (X/d)
  have hsum : (∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹) =
      (harmonic X:ℝ) - (harmonic (X/d):ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hp := BandTail.prefix_split (fun k : ℕ => (k : ℝ)⁻¹) hfloor
    linarith
  rw [harmonicG_sub n hfloor]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹ := by
      apply sum_le_sum
      intro k _
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg k)) (g_unit_interval n k).2
    _ = _ := hsum
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one] at hL
      linarith

theorem harmonic_doubling_lower (n A : ℕ) (hA : 0 < A) (t η : ℝ)
    (hlo : |BandTail.gAvg n A - t| ≤ η)
    (hhi : |BandTail.gAvg n (2*A) - t| ≤ η) :
    t/2 - (3/2)*η ≤ harmonicG n (2*A) - harmonicG n A := by
  have hAB : A ≤ 2*A := by omega
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBA := BandTail.prefix_split (BandTail.g n) hAB
  change BandTail.gSum n (2*A) = BandTail.gSum n A + _ at hBA
  have hweak : BandTail.gAvg n (2*A) - BandTail.gAvg n A / 2 ≤
      harmonicG n (2*A) - harmonicG n A := by
    rw [harmonicG_sub n hAB]
    calc
      _ = (∑ j ∈ Ioc A (2*A), BandTail.g n j) / ((2*A : ℕ) : ℝ) := by
        unfold BandTail.gAvg
        rw [← sub_eq_of_eq_add hBA]
        push_cast
        field_simp; ring
      _ ≤ _ := by
        rw [sum_div]
        apply sum_le_sum
        intro k hk
        apply div_le_div_of_nonneg_left (g_unit_interval n k).1
        · exact_mod_cast hA.trans (mem_Ioc.mp hk).1
        · exact_mod_cast (mem_Ioc.mp hk).2
  linarith [(abs_le.mp hlo).2, (abs_le.mp hhi).1]

theorem harmonic_dyadic_lower (n : ℕ) (t η : ℝ) :
    ∀ (L A : ℕ), 0 < A →
      (∀ j ≤ L, |BandTail.gAvg n (2^j*A) - t| ≤ η) →
      (L : ℝ) * (t/2 - (3/2)*η) ≤ harmonicG n (2^L*A) - harmonicG n A := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    intro A hA hnear
    have hm := ih A hA (fun j hj => hnear j (by omega))
    have ht : 0 < 2^L*A := Nat.mul_pos (pow_pos (by decide) _) hA
    have hh := harmonic_doubling_lower n (2^L*A) ht t η (hnear L (by omega)) (by
      simpa only [pow_succ', mul_assoc] using hnear (L+1) le_rfl)
    push_cast
    rw [pow_succ', mul_assoc]
    linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

private theorem sum_divisors_reindex (X : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v) =
      ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := by
  classical
  let S := Icc 1 X
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      rw [←sum_filter,hkd]

theorem harmonicF_convolution (n X : ℕ) :
    harmonicF n X = ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (X/d) := by
  let f := fun v : ℕ × ℕ => BandTail.z n v.1 * (BandTail.g n v.2 / (v.2 : ℝ))
  calc
    _ = ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_congr rfl
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply,sum_div]
      apply sum_congr rfl
      intro v hv
      change BandTail.h n v.1*BandTail.g n v.2/(q:ℝ) =
        (BandTail.h n v.1/(v.1:ℝ))*(BandTail.g n v.2/(v.2:ℝ))
      rw [←(Nat.mem_divisorsAntidiagonal.mp hv).1, Nat.cast_mul,div_eq_mul_inv,mul_inv]
      simp only [div_eq_mul_inv]
      ring
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ = _ := by simp [f,harmonicG,mul_sum]

theorem absolute_prefix_le (n X : ℕ) :
    (∑ q ∈ Icc 1 X, |BandTail.F n q|) ≤ BandTail.universal * (X:ℝ) := by
  classical
  let f : ℕ × ℕ → ℝ := fun v => |BandTail.h n v.1|
  calc
    _ ≤ ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_le_sum
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro v _
      rw [abs_mul,abs_of_nonneg (g_unit_interval n v.2).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (g_unit_interval n v.2).2
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ ≤ ∑ d ∈ Icc 1 X, |BandTail.z n d| * (X:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hdR : (0:ℝ)<d := by exact_mod_cast hd0
      have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
        apply (le_div_iff₀ hdR).2
        exact_mod_cast Nat.div_mul_le_self X d
      calc
        _ = ((X/d:ℕ):ℝ)*|BandTail.h n d| := by
          simp [f,Nat.card_Icc,nsmul_eq_mul]
        _ ≤ ((X:ℝ)/(d:ℝ))*|BandTail.h n d| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
        _ = _ := by
          rw [BandTail.z,ArithmeticFunction.coe_mk,abs_div,abs_of_pos hdR]
          ring
    _ = (∑ d ∈ Icc 1 X, |BandTail.z n d|) * (X:ℝ) := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using BandTail.uniformTail n 1 (Icc 1 X) (by decide) (fun d hd => (mem_Icc.mp hd).1)

theorem harmonic_convolution_interval (n K X : ℕ) (hKX : K ≤ X) :
    (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) =
      ∑ d ∈ Icc 1 X, BandTail.z n d * (harmonicG n (X/d)-harmonicG n (K/d)) := by
  have hsub := BandTail.prefix_split (fun q => BandTail.F n q / (q:ℝ)) hKX
  have hsub' : (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) = harmonicF n X-harmonicF n K := by
    unfold harmonicF
    linarith
  have hK :
      ∑ d ∈ Icc 1 K, BandTail.z n d * harmonicG n (K/d) =
        ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (K/d) := by
    apply sum_subset (Icc_subset_Icc_right hKX)
    intro d hd hnot
    have hdK : K<d := by
      simp only [mem_Icc,not_and] at hnot
      have hd' := mem_Icc.mp hd
      omega
    simp [Nat.div_eq_of_lt hdK,harmonicG]
  rw [hsub',harmonicF_convolution n X,harmonicF_convolution n K,hK,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem uniform_log_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, ∀ s : Finset ℕ, (∀ d ∈ s, J ≤ d) →
      (∑ d ∈ s, |BandTail.z n d| *(1+Real.log d)) ≤ ε := by
  have hC : 0 < BandTail.universal := Real.exp_pos _
  let τ := ε/(2*BandTail.universal)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hm := ((isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/4)).comp_tendsto hc).bound hτ
  have hlog := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (1:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hlog)
  filter_upwards [eventually_ge_atTop (max N 1)] with J hJ
  have hJ' : 0<J := lt_of_lt_of_le (by decide : 0<1) ((le_max_right N 1).trans hJ)
  refine ⟨hJ',?_⟩
  intro n s hs
  have hbound (d : ℕ) (hd : d ∈ s) : |BandTail.z n d| *(1+Real.log d) ≤
      (ε/BandTail.universal)*BandTail.w n d := by
    have hdJ := hs d hd
    have hd0 := hJ'.trans_le hdJ
    have hz : (0:ℝ)<(d:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hd0) _
    obtain ⟨ha,hb⟩ := hN d ((le_max_left N 1).trans (hJ.trans hdJ))
    change ‖(Real.log (d:ℝ))^(1:ℝ)‖ ≤ τ*‖(d:ℝ)^(1/4:ℝ)‖ at ha
    change 1 ≤ Real.log (d:ℝ) at hb
    rw [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤Real.log (d:ℝ)),
      Real.norm_eq_abs,abs_of_pos hz] at ha
    have hh : 1+Real.log (d:ℝ) ≤ (ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ) := by
      have hτ' : 2*τ=ε/BandTail.universal := by dsimp [τ]; ring
      rw [←hτ',mul_assoc]
      linarith
    calc
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*(1+Real.log d) :=
        mul_le_mul_of_nonneg_right (BandTail.tailTerm n d d hd0 le_rfl) (by linarith)
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*((ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (div_nonneg (BandTail.w_nonneg n d) hz.le)
      _ = _ := by field_simp
  have hu : ∑ d ∈ s, BandTail.w n d ≤ BandTail.universal := by
    apply le_trans _ (BandTail.uniformPrefix n (s.sup id))
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Icc.mpr ⟨hJ'.trans_le (hs d hd),le_sup (f:=id) hd⟩
    · intro d _ _
      exact BandTail.w_nonneg n d
  calc
    _ ≤ ∑ d ∈ s, (ε/BandTail.universal)*BandTail.w n d := sum_le_sum hbound
    _ = (ε/BandTail.universal)*(∑ d ∈ s,BandTail.w n d) := (mul_sum ..).symm
    _ ≤ (ε/BandTail.universal)*BandTail.universal := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

private theorem harmonic_diff_boundary (n K X d : ℕ) :
    harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K) =
      (harmonicG n K - harmonicG n (K/d)) -
      (harmonicG n X - harmonicG n (X/d)) := by ring

private theorem harmonic_diff_abs (n K X d : ℕ) :
    |harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K)| ≤
      (harmonicG n K - harmonicG n (K/d)) +
      (harmonicG n X - harmonicG n (X/d)) := by
  rw [harmonic_diff_boundary]
  have hK := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self K d))
  have hX := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self X d))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem gAvg_nonneg (n X : ℕ) : 0 ≤ BandTail.gAvg n X := by
  unfold BandTail.gAvg BandTail.gSum
  exact div_nonneg (sum_nonneg fun k _ => (g_unit_interval n k).1) (by positivity)

theorem harmonic_convolution_lower (n K X J : ℕ) (hK : 0 < K) (hKX : K ≤ X)
    (hJX : J ≤ X) (e : ℝ)
    (hZ : (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 X, BandTail.z n d)
    (hlog : (∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d)) ≤ e) :
    (1/8 : ℝ) * (harmonicG n X - harmonicG n K) -
      (J : ℝ) * BandTail.universal * (BandTail.gAvg n K + BandTail.gAvg n X) - 2*e ≤
      ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  let A := harmonicG n X - harmonicG n K
  let D (d : ℕ) := harmonicG n (X/d) - harmonicG n (K/d) - A
  let t := BandTail.gAvg n K + BandTail.gAvg n X
  have ht := add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X)
  have hpos := sub_nonneg.mpr (harmonicG_mono n hKX)
  have hlow (d : ℕ) : -(abs (BandTail.z n d) * abs (D d)) ≤ BandTail.z n d * D d := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hsmall : -((J : ℝ) * BandTail.universal * t) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Icc 1 J) : |D d| ≤ (J : ℝ) * t := by
      have hd0 := (mem_Icc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (d : ℝ) * t := by
          dsimp [t]
          rw [mul_add]
          exact add_le_add (g_boundary_le_mean n K d hK hd0)
            (g_boundary_le_mean n X d (hK.trans_le hKX) hd0)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) ht
    have hU : (∑ d ∈ Icc 1 J, |BandTail.z n d|) ≤ BandTail.universal := by
      simpa using BandTail.uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
    calc
      _ = -(BandTail.universal * ((J : ℝ) * t)) := by ring
      _ ≤ -((∑ d ∈ Icc 1 J, |BandTail.z n d|) * ((J : ℝ) * t)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hU (mul_nonneg (Nat.cast_nonneg J) ht))
      _ = ∑ d ∈ Icc 1 J, -(|BandTail.z n d| * ((J : ℝ) * t)) := by rw [sum_neg_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hlarge : -(2*e) ≤ ∑ d ∈ Ioc J X, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Ioc J X) : |D d| ≤ 2 * (1 + Real.log d) := by
      have hd0 := (Nat.zero_le J).trans_lt (mem_Ioc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (1 + Real.log d) + (1 + Real.log d) := by
          exact add_le_add (g_boundary_le_log n K d hd0) (g_boundary_le_log n X d hd0)
        _ = _ := by ring
    calc
      _ ≤ -(2*(∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hlog (by norm_num))
      _ = ∑ d ∈ Ioc J X, -(|BandTail.z n d| * (2 * (1 + Real.log d))) := by
        rw [sum_neg_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hsplit := BandTail.prefix_split (fun d => BandTail.z n d * D d) hJX
  rw [harmonic_convolution_interval n K X hKX]
  have hrewrite : (∑ d ∈ Icc 1 X, BandTail.z n d *
      (harmonicG n (X/d) - harmonicG n (K/d))) =
      (∑ d ∈ Icc 1 X, BandTail.z n d) * A + ∑ d ∈ Icc 1 X, BandTail.z n d * D d := by
    rw [sum_mul, ←sum_add_distrib]
    apply sum_congr rfl
    intro d _
    dsimp [D]
    ring
  rw [hrewrite, hsplit]
  change (1/8 : ℝ) * A - (J : ℝ)*BandTail.universal*t - 2*e ≤ _
  linarith [mul_le_mul_of_nonneg_right hZ hpos]

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

theorem harmonic_suffix_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ n X : ℕ, Even n → K ≤ X →
      -ε ≤ ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (correction_prefix_eighth.and (uniform_log_tail (ε/4) (by positivity)))
  obtain ⟨hJ₀,_⟩ := (hJ J le_rfl).1
  obtain ⟨m,hm⟩ := exists_nat_ge (16 * ((J:ℝ) * BandTail.universal))
  let L := m+1
  let T : ℕ := 2^L
  have hT : 0 < T := pow_pos (by decide) _
  have hC : (1:ℝ) ≤ 2*(T:ℝ) := by
    have ht' : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.zero_lt_succ m)
  have hLJ : (J:ℝ)*BandTail.universal ≤ (L:ℝ)/16 := by
    change (J:ℝ)*BandTail.universal ≤ ((m+1:ℕ):ℝ)/16
    push_cast
    linarith
  let η := ε/(L:ℝ)
  have hη : 0 < η := div_pos hε hL
  have hLη : (L:ℝ)*η=ε := by dsimp [η]; field_simp
  obtain ⟨M,hM⟩ := eventually_atTop.mp (BandTail.mean_slow (2*(T:ℝ)) η hC hη)
  have hR : 1 ≤ T*T := Nat.mul_pos hT hT
  obtain ⟨N,hN⟩ := BandTail.uniform_prefix_floor (T*T) hR ε hε
  refine ⟨max J (max M N),?_⟩
  intro K hK₀ n X hn hKX
  have hJK : J ≤ K := (le_max_left J (max M N)).trans hK₀
  have hMK : M ≤ K := ((le_max_left M N).trans (le_max_right J (max M N))).trans hK₀
  have hNK : N ≤ K := ((le_max_right M N).trans (le_max_right J (max M N))).trans hK₀
  have hK : 0 < K := hJ₀.trans_le hJK
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  by_cases hnear : X ≤ (T*T)*K
  · have hh := BandTail.weighted_prefix_lower K X (BandTail.F n)
      (fun q => (q:ℝ)⁻¹) (ε*(K:ℝ)) hKX (by positivity)
      (fun i _ => by positivity)
      (fun i hi => by
        apply inv_anti₀
        · exact_mod_cast hK.trans_le hi
        · exact_mod_cast Nat.le_succ i)
      (fun i hi hiX => hN K hNK n i hi (hiX.trans hnear))
    have hEq : -(ε*(K:ℝ)*(K:ℝ)⁻¹) = -ε := by field_simp
    rw [hEq] at hh
    simpa [div_eq_mul_inv] using hh
  · let B := X/T
    have hfar : (T*T)*K ≤ X := le_of_lt (lt_of_not_ge hnear)
    have hKB : T*K ≤ B := by
      apply (Nat.le_div_iff_mul_le hT).2
      calc
        T*K*T = (T*T)*K := by ring
        _ ≤ X := hfar
    have hB : 0<B := (Nat.mul_pos hT hK).trans_le hKB
    have hBX : T*B ≤ X := Nat.mul_div_le X T
    have hXT : X ≤ 2*T*B := by
      have hmod := Nat.mod_lt X hT
      have hdiv : X % T + T * B = X := Nat.mod_add_div X T
      have hTB : T ≤ T*B := by
        simpa using Nat.mul_le_mul_left T (show 1≤B from hB)
      have he : 2*T*B=T*B+T*B := by ring
      rw [he]
      omega
    have hdT (j : ℕ) (hj : j≤L) : (2:ℕ)^j≤T := Nat.pow_le_pow_right (by decide) hj
    have hd1 (j : ℕ) : 1≤(2:ℕ)^j := pow_pos (by decide : 0<(2:ℕ)) j
    have hKm (j : ℕ) : K ≤ 2^j*K := by simpa using Nat.mul_le_mul_right K (hd1 j)
    have hBm (j : ℕ) : B ≤ 2^j*B := by simpa using Nat.mul_le_mul_right B (hd1 j)
    have hslowK (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*K)-BandTail.gAvg n K| ≤ η := by
      apply hM (2^j*K) (hMK.trans (hKm j)) K hK (hKm j) _ n
      have hx : (2:ℕ)^j*K≤T*K := Nat.mul_le_mul_right K (hdT j hj)
      have hx' : (((2:ℕ)^j*K : ℕ):ℝ) ≤ (T:ℝ)*(K:ℝ) := by exact_mod_cast hx
      nlinarith [show (0:ℝ)≤(T:ℝ)*(K:ℝ) by positivity]
    have hslowX (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*B)-BandTail.gAvg n X| ≤ η := by
      rw [abs_sub_comm]
      apply hM X (hMK.trans hKX) (2^j*B) (hB.trans_le (hBm j))
        ((Nat.mul_le_mul_right B (hdT j hj)).trans hBX) _ n
      have hXj : X ≤ 2*T*(2^j*B) := hXT.trans (Nat.mul_le_mul_left (2*T) (hBm j))
      exact_mod_cast hXj
    have hnearK := harmonic_dyadic_lower n (BandTail.gAvg n K) η L K hK hslowK
    have hnearX := harmonic_dyadic_lower n (BandTail.gAvg n X) η L B hB hslowX
    have hmid := harmonicG_mono n hKB
    have hlast := harmonicG_mono n hBX
    change (L:ℝ)*(BandTail.gAvg n K/2 - (3/2)*η) ≤ harmonicG n (T*K)-harmonicG n K at hnearK
    change (L:ℝ)*(BandTail.gAvg n X/2 - (3/2)*η) ≤ harmonicG n (T*B)-harmonicG n B at hnearX
    have hlong : ((L:ℝ)/2)*(BandTail.gAvg n K+BandTail.gAvg n X)-3*ε ≤
      harmonicG n X-harmonicG n K := by linarith
    have hJX := hJK.trans hKX
    have hZ := (hJ X hJX).1.2 n hn
    have hlog := (hJ J le_rfl).2.2 n (Ioc J X) (fun d hd => (mem_Ioc.mp hd).1.le)
    have hlower := harmonic_convolution_lower n K X J hK hKX hJX (ε/4) hZ hlog
    have hdom := mul_le_mul_of_nonneg_right hLJ
      (add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X))
    linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset

theorem coefficient_re_eq (n q : ℕ) (hq : 0 < q) :
    (GoldbachExplicitModeledMajor.coefficient q n).re = BandTail.F n q / (q:ℝ) := by
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [BandTail.F,hqR]

/-- A monotone weight that is at most q/Q near the origin preserves the asymptotic
lower floor of the full initial Ramanujan sum. -/
theorem harmonic_tapered_prefix_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ n : ℕ, Even n → ∀ w : ℕ → ℝ, Monotone w →
      (∀ q, 0 ≤ w q) → w Q ≤ 2 →
      (∀ q ∈ Icc 1 Q, w q ≤ (q:ℝ)/(Q:ℝ)) →
      -ε ≤ ∑ q ∈ Icc 1 Q, (BandTail.F n q / (q:ℝ)) * w q := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨K₀,hK₀⟩ := harmonic_suffix_floor (ε/4) hδ
  let K := max K₀ 1
  have hK₁ : 1 ≤ K := le_max_right _ _
  obtain ⟨M,hM⟩ := exists_nat_ge (2 * (BandTail.universal * (K:ℝ)) / ε)
  refine ⟨max K M, ?_⟩
  intro Q hQ n hn w hw hw₀ hwQ hweight
  have hKQ : K ≤ Q := (le_max_left _ _).trans hQ
  have hMQ : M ≤ Q := (le_max_right _ _).trans hQ
  have hQR : (0:ℝ) < Q := by exact_mod_cast hK₁.trans hKQ
  have hQM : 2 * (BandTail.universal * (K:ℝ)) / ε ≤ (Q:ℝ) :=
    hM.trans (by exact_mod_cast hMQ)
  have hcut : BandTail.universal * (K:ℝ) / (Q:ℝ) ≤ ε/2 := by
    have hs := (div_le_iff₀ hε).1 hQM
    apply (div_le_iff₀ hQR).2
    linarith
  have hterm (q : ℕ) (hq : q ∈ Icc 1 K) :
      -(|BandTail.F n q| / (Q:ℝ)) ≤ (BandTail.F n q / (q:ℝ)) * w q := by
    have hqR : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hh := hweight q ((Icc_subset_Icc_right hKQ) hq)
    calc
      _ = -((|BandTail.F n q| / (q:ℝ)) * ((q:ℝ)/(Q:ℝ))) := by field_simp
      _ ≤ -((|BandTail.F n q| / (q:ℝ)) * w q) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hh (div_nonneg (abs_nonneg _) hqR.le))
      _ ≤ _ := by
        have he : |(BandTail.F n q / (q:ℝ)) * w q| =
            (|BandTail.F n q| / (q:ℝ)) * w q := by
          rw [abs_mul, abs_div, abs_of_pos hqR, abs_of_nonneg (hw₀ q)]
        rw [←he]
        exact neg_abs_le _
  have hsmall :
      -(ε/2) ≤ ∑ q ∈ Icc 1 K, (BandTail.F n q / (q:ℝ)) * w q := by
    calc
      _ ≤ -(BandTail.universal * (K:ℝ) / (Q:ℝ)) := neg_le_neg hcut
      _ ≤ -((∑ q ∈ Icc 1 K, |BandTail.F n q|) / (Q:ℝ)) :=
        neg_le_neg (div_le_div_of_nonneg_right (absolute_prefix_le n K) hQR.le)
      _ = ∑ q ∈ Icc 1 K, -(|BandTail.F n q| / (Q:ℝ)) := by
        rw [sum_neg_distrib, sum_div]
      _ ≤ _ := sum_le_sum hterm
  have hlen : K+(Q-K)=Q := Nat.add_sub_of_le hKQ
  have htail := weighted_suffix_lower (fun q => BandTail.F n q/(q:ℝ)) (ε/4) hδ.le
    (Q-K) K w hw (fun q _ => hw₀ q)
  rw [hlen] at htail
  have hrest := htail (fun k hk hkQ => hK₀ k ((le_max_left _ _).trans hk) n Q hn hkQ)
  have hrest' : -(ε/2) ≤ ∑ q ∈ Ioc K Q, (BandTail.F n q/(q:ℝ))*w q := by
    exact (by linarith [mul_le_mul_of_nonneg_left hwQ hδ.le] : -(ε/2) ≤ -(ε/4 * w Q)).trans hrest
  rw [BandTail.prefix_split (fun q => (BandTail.F n q/(q:ℝ))*w q) hKQ]
  linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset

/-- Uniform lower floor for the two model sums after separating the common kernel
mass, the low-denominator taper, and a uniformly small truncation error. -/
theorem medium_model_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ n U : ℕ, Even n → Q ≤ U →
      ∀ mass defect : ℝ, mass ∈ Set.Icc 0 2 → 0 ≤ defect →
      defect * (BandTail.universal * (U:ℝ)) ≤ ε/4 →
      ∀ wide taper : ℕ → ℝ, Monotone taper → (∀ q, 0 ≤ taper q) → taper Q ≤ 2 →
      (∀ q ∈ Icc 1 Q, taper q ≤ (q:ℝ)/(Q:ℝ)) →
      (∀ q ∈ Icc 1 U, |wide q-mass| ≤ defect*(q:ℝ)) →
      -ε ≤ (∑ q ∈ Ioc Q U, (GoldbachExplicitModeledMajor.coefficient q n).re * wide q) +
        ∑ q ∈ Icc 1 Q, (GoldbachExplicitModeledMajor.coefficient q n).re *
          (wide q-mass+taper q) := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨Q₁,hQ₁⟩ := harmonic_suffix_floor (ε/4) hδ
  obtain ⟨Q₂,hQ₂⟩ := harmonic_tapered_prefix_floor (ε/4) hδ
  refine ⟨max Q₁ Q₂,?_⟩
  intro Q hQ n U hn hQU mass defect hmass hdefect hcost wide taper hmono hnonneg
    hcap hscale hwide
  let a (q : ℕ) := (GoldbachExplicitModeledMajor.coefficient q n).re
  have hite (q : ℕ) (hq : q ∈ Ioc Q U) : 0 < q := (Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1
  have hlarge : -(ε/4) ≤ ∑ q ∈ Ioc Q U, a q := by
    have hh := hQ₁ Q ((le_max_left _ _).trans hQ) n U hn hQU
    refine hh.trans (le_of_eq (sum_congr rfl ?_))
    intro q hq
    exact (coefficient_re_eq n q (hite q hq)).symm
  have hmain : -(ε/2) ≤ (∑ q ∈ Ioc Q U, a q)*mass := by
    exact (by linarith [mul_le_mul_of_nonneg_left hmass.2 hδ.le] :
      -(ε/2) ≤ -(ε/4)*mass).trans (mul_le_mul_of_nonneg_right hlarge hmass.1)
  have hsmall : -(ε/4) ≤ ∑ q ∈ Icc 1 Q, a q*taper q := by
    have hh := hQ₂ Q ((le_max_right _ _).trans hQ) n hn taper hmono hnonneg hcap hscale
    refine hh.trans (le_of_eq (sum_congr rfl ?_))
    intro q hq
    exact congrArg (fun x : ℝ => x*taper q) (coefficient_re_eq n q (mem_Icc.mp hq).1).symm
  have herror : -(ε/4) ≤ ∑ q ∈ Icc 1 U, a q*(wide q-mass) := by
    have hterm (q : ℕ) (hq : q ∈ Icc 1 U) :
        -(defect*|BandTail.F n q|) ≤ a q*(wide q-mass) := by
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0:ℝ)<q := by exact_mod_cast hq0
      have hAbs : |a q*(wide q-mass)| ≤ defect*|BandTail.F n q| := by
        dsimp [a]
        rw [abs_mul, coefficient_re_eq n q hq0, abs_div, abs_of_pos hqR]
        calc
          _ ≤ (|BandTail.F n q|/(q:ℝ))*(defect*(q:ℝ)) :=
            mul_le_mul_of_nonneg_left (hwide q hq) (div_nonneg (abs_nonneg _) hqR.le)
          _ = _ := by field_simp
      exact (neg_le_neg hAbs).trans (neg_abs_le _)
    calc
      _ ≤ -(defect*(BandTail.universal*(U:ℝ))) := neg_le_neg hcost
      _ ≤ -(defect*(∑ q ∈ Icc 1 U, |BandTail.F n q|)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left (absolute_prefix_le n U) hdefect)
      _ = ∑ q ∈ Icc 1 U, -(defect*|BandTail.F n q|) := by rw [sum_neg_distrib,mul_sum]
      _ ≤ _ := sum_le_sum hterm
  change -ε ≤ (∑ q ∈ Ioc Q U, a q * wide q) +
    ∑ q ∈ Icc 1 Q, a q * (wide q-mass+taper q)
  have H :
      (∑ q ∈ Ioc Q U, a q * wide q) =
        (∑ q ∈ Ioc Q U, a q)*mass + ∑ q ∈ Ioc Q U, a q*(wide q-mass) := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro q _
    ring
  have E := BandTail.prefix_split (fun q => a q*(wide q-mass)) hQU
  rw [H]
  simp only [mul_add,sum_add_distrib]
  linarith

end GoldbachGRHSignedModel

end GoldbachGRHSignedModel

section GoldbachGRHConcreteFloor

open Filter Finset MeasureTheory
open scoped Topology Interval Classical

namespace GoldbachGRHConcreteFloor

open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (radius centers cell)
open GoldbachGRHKernel (mass)
open GoldbachExplicitModeledMajor (coefficient)

theorem eventually_narrow_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrow n := by
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n≤n+2))
  have h₁ : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n+2)) h₁
  exact h.trans (by simpa [narrow,pow_two] using h₂)

noncomputable def normalized (n T q : ℕ) : ℝ :=
  mass n (radius n T (max 1 q)) / (n:ℝ)

theorem normalized_loss (n T q : ℕ) (hn : 0 < n) (hT : 0 < T) (hbudget : 24*T≤n) :
    0 ≤ ((n:ℝ)+1)/(n:ℝ)-normalized n T q ∧
     ((n:ℝ)+1)/(n:ℝ)-normalized n T q ≤ (max 1 q:ℕ)/(2*(T:ℝ)) := by
  let r := radius n T (max 1 q)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hTR : 0 < (T:ℝ) := by exact_mod_cast hT
  have hqR : (1:ℝ) ≤ (max 1 q:ℕ) := by exact_mod_cast le_max_left 1 q
  have hqpos : (0:ℝ) < ((max 1 q:ℕ):ℝ) := by linarith
  have hbn : 24*(T:ℝ) ≤ (n:ℝ) := by exact_mod_cast hbudget
  have hqp := mul_le_mul_of_nonneg_right hqR hnR.le
  have hr : 0 < r := by unfold r radius; positivity
  have hr' : r ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hqpos hnR)).2
    nlinarith only [hqp,hbn,hTR]
  have hmass := GoldbachGRHKernel.mass_loss n hr hr'
  change 0 ≤ ((n:ℝ)+1)/(n:ℝ) - mass n r/(n:ℝ) ∧
    ((n:ℝ)+1)/(n:ℝ) - mass n r/(n:ℝ) ≤ _
  rw [← sub_div]
  constructor
  · exact div_nonneg hmass.1 hnR.le
  · calc
      _ ≤ (1/(2*r))/(n:ℝ) := div_le_div_of_nonneg_right hmass.2 hnR.le
      _ = _ := by
        unfold r radius
        field_simp [hnR.ne',hqpos.ne',hTR.ne']

end GoldbachGRHConcreteFloor
end GoldbachGRHConcreteFloor

namespace GoldbachGRHApproximation
open GoldbachFourthMoment (phase primeSum)
noncomputable def integrand (n : ℕ) (t : ℝ) : ℂ := primeSum n t ^ 2 * phase (-(n:ℝ)*t)
end GoldbachGRHApproximation

open Filter Finset MeasureTheory
open scoped Topology Interval Classical

namespace GoldbachLowSkirt7

open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (radius centers cell cap)
open GoldbachGRHKernel (mass)
open GoldbachExplicitModeledMajor (coefficient)
open GoldbachGRHConcreteFloor (normalized normalized_loss)
open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHApproximation (integrand)

theorem eventually_narrow_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrow n := by
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n≤n+2))
  have h₁ : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n+2)) h₁
  exact h.trans (by simpa [narrow,pow_two] using h₂)

theorem eventual_low_model_floor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n:ℝ) ≤
      (∑ i ∈ centers (narrow n), ∫ t in cell n (narrow n) (width n) i,
        GoldbachGRHModel.model n i t^2 * GoldbachFourthMoment.phase (-(n:ℝ)*t)).re := by
  obtain ⟨Q₀,hfloor⟩ := GoldbachGRHSignedModel.medium_model_floor ε hε
  obtain ⟨P,hP⟩ := exists_nat_ge (4*(|BandTail.universal|+1)/ε)
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventually_narrow_ge Q₀,
    eventually_narrow_ge P] with n hgeo hQ₀ hQP
  intro hEven
  obtain ⟨hn,hQ,hQU,_,hbudget,_⟩ := hgeo
  let Q := narrow n
  let U := cutoff n
  let H := width n
  let full := ((n:ℝ)+1)/(n:ℝ)
  let d := 1/(2*(H:ℝ))
  let wide := normalized n H
  let taper (q : ℕ) := full - normalized n Q q
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hU₀ : 1≤U := hQ.trans hQU
  have hUH : U≤H := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hQH : Q≤H := hQU.trans hUH
  have hH₀ : 0<H := hU₀.trans hUH
  have hHn : H≤n := by change 24*H≤n at hbudget; omega
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH₀
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU₀
  have hQbudget : 24*Q≤n := (Nat.mul_le_mul_left 24 hQH).trans hbudget
  have hfull : full ∈ Set.Icc 0 2 := ⟨by unfold full; positivity,
    (div_le_iff₀ hnR).2 (by linarith)⟩
  have hcost : d*(BandTail.universal*(U:ℝ)) ≤ ε/4 := by
    have hhQ : (4*(|BandTail.universal|+1)/ε : ℝ) ≤ (Q:ℝ) :=
      hP.trans (by exact_mod_cast hQP)
    have hv := (div_le_iff₀ hε).1 hhQ
    have hconst : BandTail.universal ≤ (ε/4)*(512*(Q:ℝ)) := by
      have hnon := mul_nonneg hε.le hQ'.le
      nlinarith [le_abs_self BandTail.universal]
    have hval : d*(BandTail.universal*(U:ℝ)) = BandTail.universal/(512*(Q:ℝ)) := by
      unfold d H width
      push_cast
      change 1/(2*(256*(U:ℝ)*(Q:ℝ)))*(BandTail.universal*(U:ℝ)) = _
      field_simp [hU'.ne', hQ'.ne']
      ring
    rw [hval]
    exact (div_le_iff₀ (show 0 < 512*(Q:ℝ) by positivity)).2 hconst
  have htaper : ∀ q, 0≤taper q := fun q =>
    (normalized_loss n Q q hn₀ hQ hQbudget).1
  have hmono : Monotone taper := by
    intro q r hqr
    apply sub_le_sub_left
    unfold normalized
    apply div_le_div_of_nonneg_right _ hnR.le
    apply GoldbachGRHKernel.mass_mono
    · unfold radius
      positivity
    · unfold radius
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le
  have htcap : taper Q≤2 := by
    have hnon : 0≤normalized n Q Q := by
      unfold normalized
      apply div_nonneg _ hnR.le
      exact GoldbachGRHKernel.mass_nonneg _ (by unfold radius; positivity)
    unfold taper
    linarith [hfull.2]
  have htbound : ∀ q∈Icc 1 Q, taper q ≤ (q:ℝ)/(Q:ℝ) := by
    intro q hq
    have hh := (normalized_loss n Q q hn₀ hQ hQbudget).2
    rw [max_eq_right (Finset.mem_Icc.mp hq).1] at hh
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) hQ' (by linarith))
  have hwbound : ∀ q∈Icc 1 U, |wide q-full|≤d*(q:ℝ) := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := normalized_loss n H q hn₀ hH₀ hbudget
    rw [max_eq_right (Finset.mem_Icc.mp hq).1] at h₂
    change 0≤full-wide q at h₁
    change full-wide q ≤ _ at h₂
    rw [abs_sub_comm, abs_of_nonneg h₁]
    unfold d
    exact h₂.trans_eq (by ring)
  have hCnon : 0 ≤ BandTail.universal := (Real.exp_pos _).le
  have hcostLow : d * (BandTail.universal * (Q : ℝ)) ≤ ε / 4 := by
    apply le_trans _ hcost
    apply mul_le_mul_of_nonneg_left _ (by unfold d; positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQU) hCnon
  have hwLow : ∀ q ∈ Icc 1 Q, |wide q-full| ≤ d*(q:ℝ) := by
    intro q hq
    exact hwbound q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQU⟩)
  have hm := hfloor Q hQ₀ n Q hEven le_rfl full d hfull (by unfold d; positivity)
    hcostLow wide taper hmono htaper htcap htbound hwLow
  simp only [Finset.Ioc_self, Finset.sum_empty, zero_add] at hm
  rw [GoldbachGRHModelAssembly.sum_cell_model_re hQ hQH hHn]
  have hrew :
      (∑ q ∈ Icc 1 Q, (coefficient q n).re * GoldbachGRHModelAssembly.massDifference n Q H q)
      = (∑ q ∈ Icc 1 Q, (coefficient q n).re * (wide q-full+taper q)) * (n:ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hqL,hqU⟩ := Finset.mem_Icc.mp hq
    simp only [GoldbachGRHModelAssembly.massDifference, ite_eq_left hqU, taper,
      wide, normalized, max_eq_right hqL]
    field_simp [hnR.ne']
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hm hnR.le

noncomputable def lowIntegral (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1,
    (cap n (narrow n) (width n) \ cap n (narrow n) (narrow n)).indicator (integrand n) t

noncomputable def lowModel (n : ℕ) : ℂ :=
  ∑ i ∈ centers (narrow n), ∫ t in cell n (narrow n) (width n) i,
    model n i t ^ 2 * phase (-(n:ℝ)*t)

end GoldbachLowSkirt7

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHWindow (additiveModel primeLog)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachWindow (poly moving)
open GoldbachGRHArcs (radius center cell centers)
open GoldbachFourthMoment (primeSum phase)
open GoldbachGRHModel (model)
variable {q : ℕ} [NeZero q]

-- Finite Fourier identities from the project proof in #2829.
private noncomputable def residueSum (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

noncomputable def residueError (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  residueSum I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

private theorem sum_residueSum_mul (I : Finset ℕ) (w : ℕ → ℂ) (K : ZMod q → ℂ) :
    (∑ r : ZMod q, residueSum I w r * K r) =
      ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
        w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [residueSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

private theorem sum_if_isUnit (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  rw [← Finset.sum_filter]
  have hs : (univ : Finset (ZMod q)).filter IsUnit =
      (univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r
    simp [IsUnit]
  rw [hs, Finset.sum_map]
  rfl

private theorem residueError_additive (I : Finset ℕ) (w : ℕ → ℂ) (a : ZMod q) :
    (∑ r : ZMod q, residueError I w r * ZMod.stdAddChar (a * r)) =
      ∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a) := by
  classical
  simp only [residueError, sub_mul, Finset.sum_sub_distrib, sum_residueSum_mul]
  congr 1
  calc
    _ = ((I.card : ℂ) / (q.totient : ℂ)) *
        (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r <;> simp [hr]
    _ = _ := by
      rw [sum_if_isUnit, Finset.sum_const, nsmul_eq_mul]
      unfold additiveModel
      simp only [div_eq_mul_inv]
      ring



def window (n h m : ℕ) := Icc (m+1-h) (min m n)

theorem moving_fourier (n h m : ℕ) (a : ZMod q) :
    moving (n+1) h (errorCoeff a) m =
      ∑ r : ZMod q, residueError (window n h m) primeLog r * ZMod.stdAddChar (a*r) := by
  rw [residueError_additive, GoldbachWindow.moving_eq_sum]
  have hI : (range (n+1)).filter (fun k => m+1-h≤k ∧ k ≤ m) = window n h m := by
    ext k
    simp only [mem_filter,mem_range,window,mem_Icc,le_min_iff]
    omega
  rw [hI]
  rfl

def windowEnergy (q n h : ℕ) [NeZero q] :=
  (q:ℝ) * ∑ m ∈ range (n+1+h), ∑ r : ZMod q, ‖residueError (window n h m) primeLog r‖^2

theorem denominator_bound (n h : ℕ) (δ : ℝ) (hh : 0<h) (hd : 0≤δ) (hw : 6*(h:ℝ)*δ≤1) :
    (h:ℝ)^2/4 * (∑ a : ZMod q, ∫ t in (-δ)..δ, ‖poly (n+1) (errorCoeff a) t‖^2) ≤
       windowEnergy q n h := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a : ZMod q, ∑ m ∈ range (n+1+h), ‖moving (n+1) h (errorCoeff a) m‖^2 :=
      sum_le_sum fun a _ => GoldbachWindow.low_frequency_le (n+1) h (errorCoeff a) δ hh hd hw
    _ = _ := by
      rw [sum_comm,windowEnergy,Finset.mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp_rw [moving_fourier]
      exact GoldbachGRHWindow.additive_energy _

def cellError (n Q H : ℕ) (i : ℕ × ℕ) :=
  ∫ t in cell n Q H i, ‖primeSum n t - model n i t‖^2

theorem cell_to_poly (n Q H a : ℕ) (ha : a.Coprime q) :
    cellError n Q H (q,a) ≤ ∫ t in -(radius n H q)..(radius n H q),
      ‖poly (n+1) (errorCoeff (a:ZMod q)) t‖^2 := by
  have hunit := (ZMod.isUnit_iff_coprime a q).2 ha
  let G (β : ℝ) := ‖poly (n+1) (errorCoeff (a : ZMod q)) β‖^2
  have hGc : Continuous G := by unfold G poly phase; fun_prop
  have hG₀ (t : ℝ) : 0 ≤ G t := by unfold G; positivity
  have ht (t : ℝ) : G (t - center (q,a)) = ‖primeSum n t - model n (q,a) t‖^2 := by
    unfold G
    rw [shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
    unfold model
    have ha' : (a:ℝ)/q + (t-center (q,a)) = t := by unfold center; ring
    rw [ha']
  have hc := GoldbachGRHArcTransport.cell_l2_le n Q H (q,a) G hGc hG₀
  simpa only [ht, cellError, G] using hc

def mass (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  windowEnergy q n h

def variance (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, mass q n h

theorem common_window (n Q H h : ℕ) (hn : 0<n) (hh : 0<h) (hw : 6*h*H ≤ n) :
    (h:ℝ)^2 * (∑ i ∈ centers Q, cellError n Q H i) ≤ 8*variance n Q h := by
  rw [GoldbachGRHArcs.sum_centers_eq, Finset.mul_sum,variance,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hpos := (mem_Icc.mp hq).1
  have hqn : q ≠ 0 := by omega
  letI : NeZero q := ⟨hqn⟩
  let δ := radius n H q
  let E (a : ZMod q) := ∫ t in (-δ)..δ, ‖poly (n+1) (errorCoeff a) t‖^2
  have hd : 0 ≤ δ := by dsimp [δ,radius]; positivity
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hqR : (1:ℝ)≤q := by exact_mod_cast hpos
  have hwidth : 6*(h:ℝ)*δ ≤ 1 := by
    dsimp [δ,radius]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<(q:ℝ)*(n:ℝ)),one_mul]
    exact (by exact_mod_cast hw : 6*(h:ℝ)*H≤n).trans (by nlinarith only [mul_le_mul_of_nonneg_right hqR hnR.le])
  have hE (a : ZMod q) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hcells : (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), cellError n Q H (q,a)) ≤
      2*∑ a : ZMod q, E a :=
    (sum_le_sum (fun a ha => cell_to_poly n Q H a (mem_filter.mp ha).2)).trans
      (GoldbachGRHArcs.sum_numerators_le_real q E hE)
  have hden := denominator_bound (q:=q) n h δ hh hd hwidth
  change (h:ℝ)^2/4 * (∑ a : ZMod q, E a) ≤ _ at hden
  rw [mass,dite_eq_right hqn]
  linarith only [mul_le_mul_of_nonneg_left hcells (sq_nonneg (h:ℝ)),hden]

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow width cutoff)
open GoldbachGRHArcs (centers cell)
open GoldbachGRHModel (model model_continuous)
open GoldbachFourthMoment (phase primeSum)
open GoldbachGRHApproximation (integrand)
open GoldbachLowSkirt7 (lowIntegral lowModel)

def length (n : ℕ) := n / (12 * width n)

theorem length_ok : ∀ᶠ n : ℕ in atTop, 0 < length n ∧ 6 * length n * width n ≤ n := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry] with n h
  obtain ⟨hn,hQ,hQU,_,hH,_⟩ := h
  have hw : 0 < width n := hQ.trans (hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ))
  have hd : 0 < 12*width n := by omega
  constructor
  · exact Nat.div_pos (by omega) hd
  · calc
      _ ≤ length n*(12*width n) := by nlinarith
      _ ≤ n := Nat.div_mul_le_self _ _

set_option maxHeartbeats 1200000 in
theorem signed_bound {n : ℕ} (hn : 2 ≤ n) (hQH : narrow n ≤ width n)
    (hbudgetLow : 2 * width n * narrow n < n) {η : ℝ} (hη : 0 < η) :
    ‖lowIntegral n - lowModel n‖ ≤ (1+1/η)*(∑ i ∈ centers (narrow n),
      cellError n (narrow n) (width n) i) + η*(((n:ℝ)+1)*(Real.log (n:ℝ))^2) := by
  let osc (t : ℝ) := phase (-(n:ℝ)*t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (integrand n) := (hS.pow 2).mul hOsc
  rw [lowIntegral, GoldbachGRHArcs.integrate_difference_eq_sum le_rfl hQH hbudgetLow _ hF,
    lowModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in cell n (narrow n) (width n) i, integrand n t) -
        (∫ t in cell n (narrow n) (width n) i, model n i t ^ 2 * osc t) =
      ∫ t in cell n (narrow n) (width n) i,
        (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : cell n (narrow n) (width n) i ⊆ Set.Ioc (0:ℝ) 1 :=
      Set.inter_subset_right
    have h₁ : IntegrableOn (integrand n) (cell n (narrow n) (width n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    have h₂ : IntegrableOn (fun t => model n i t ^ 2 * osc t)
        (cell n (narrow n) (width n) i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h₁ h₂]
    simp [integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (centers (narrow n)) (cell n (narrow n) (width n))
    (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (GoldbachGRHArcs.cell_disjoint hbudgetLow)
    (primeSum n) (model n) osc hS (fun i _ => model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n:ℝ)*t)))) hη).trans
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (GoldbachGRHAnalytic.prime_sum_energy_le n hn) hη.le)

def ShortVariance : Prop := ∀ᶠ n : ℕ in atTop,
  variance n (narrow n) (length n) ≤ (n:ℝ)*(length n:ℝ)^2 / (Real.log (n:ℝ))^8

theorem eventual_error_of_variance (hv : ShortVariance) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖lowIntegral n - lowModel n‖ ≤ ε*(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [GoldbachGRHBudget.eventual_geometry, length_ok, hv,
    ht.eventually (eventually_ge_atTop (max 1 (18/ε)))] with n hg hl hvn hL
  obtain ⟨hn,hQ,hQU,_,_,hbudget⟩ := hg
  let L := Real.log (n:ℝ)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : 18/ε ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0<L := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hh : 0 < (length n:ℝ) := by exact_mod_cast hl.1
  have hQH := hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)
  have hbud := (Nat.mul_le_mul_left (2 * width n) hQU).trans_lt hbudget
  let D := ∑ i ∈ centers (narrow n), cellError n (narrow n) (width n) i
  have hD : D ≤ 8*(n:ℝ)/L^8 := by
    have hC := common_window n (narrow n) (width n) (length n) (by omega) hl.1 hl.2
    have h₁ := hC.trans (mul_le_mul_of_nonneg_left hvn (by norm_num : (0:ℝ)≤8))
    change (length n:ℝ)^2 * D ≤ 8*((n:ℝ)*(length n:ℝ)^2/L^8) at h₁
    apply le_of_mul_le_mul_left (a:=(length n:ℝ)^2) _ (by positivity)
    linarith only [show (length n:ℝ)^2 * D ≤ (length n:ℝ)^2 * (8*(n:ℝ)/L^8) from h₁.trans_eq (by ring)]
  have hη : 0<1/L^3 := by positivity
  have hS := signed_bound hn hQH hbud hη
  change ‖_‖ ≤ (1+1/(1/L^3))*D + (1/L^3)*(((n:ℝ)+1)*L^2) at hS
  calc
    _ ≤ _ := hS
    _ ≤ (1+1/(1/L^3))*(8*(n:ℝ)/L^8) + (1/L^3)*((n+1:ℝ)*L^2) := by
      gcongr
    _ ≤ 18*(n:ℝ)/L := by
      have hpow3 : 1≤L^3 := one_le_pow₀ hL1
      have hpow4 : 1≤L^4 := one_le_pow₀ hL1
      have hp : L^3≤L^7 := by
        calc
          _ = L^3*1 := by ring
          _ ≤ L^3*L^4 := by gcongr
          _ = _ := by ring
      have ha : (1+L^3)*(8*(n:ℝ)) ≤ (16*(n:ℝ))*L^7 := by
        nlinarith only [mul_le_mul_of_nonneg_right hpow3 (by positivity : 0≤(n:ℝ)),
          mul_le_mul_of_nonneg_right hp (by positivity : 0≤(n:ℝ))]
      have hb : (1+1/(1/L^3))*(8*(n:ℝ)/L^8) ≤ 16*(n:ℝ)/L := by
        rw [one_div_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hL0]
        convert mul_le_mul_of_nonneg_right ha hL0.le using 1 <;> ring
      have hc : (1/L^3)*((n+1:ℝ)*L^2) ≤ 2*(n:ℝ)/L := by
        have heq : (1/L^3)*((n+1:ℝ)*L^2) = ((n:ℝ)+1)/L := by field_simp <;> ring
        rw [heq]
        gcongr
        linarith
      exact (add_le_add hb hc).trans_eq (by ring)
    _ ≤ _ := by
      apply (div_le_iff₀ hL0).2
      have hε := (div_le_iff₀ he).1 hLe
      nlinarith only [mul_le_mul_of_nonneg_right hε (by positivity : 0≤(n:ℝ))]

theorem low_skirt_of_variance (hv : ShortVariance) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε*(n:ℝ)) ≤ (lowIntegral n).re := by
  intro ε he
  have ht := (eventual_error_of_variance hv (ε/2) (by positivity)).and
    (GoldbachLowSkirt7.eventual_low_model_floor (ε/2) (by positivity))
  apply eventually_atTop.mp
  filter_upwards [ht] with n h
  intro hEven
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans h.1)).1
  rw [Complex.sub_re] at hr
  have hm : -(ε/2)*(n:ℝ) ≤ (lowModel n).re := h.2 hEven
  linarith

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHWindow (primeLog)
variable {q : ℕ} [NeZero q]

def reducedMax (I : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  (univ : Finset (ZMod q)).sup' univ_nonempty
    (fun r => if IsUnit r then ‖residueError I primeLog r‖ else 0)

theorem reduced_le (I : Finset ℕ) (r : ZMod q) (hr : IsUnit r) :
    ‖residueError I primeLog r‖ ≤ reducedMax I q := by
  have h := Finset.le_sup' (f:=fun z : ZMod q => if IsUnit z then ‖residueError I primeLog z‖ else 0)
    (s:=univ) (mem_univ r)
  simpa only [if_pos hr,reducedMax] using h

theorem reduced_nonneg (I : Finset ℕ) : 0 ≤ reducedMax I q :=
  (norm_nonneg _).trans (reduced_le I (1:ZMod q) isUnit_one)

theorem card_window_le (n h m : ℕ) : (window n h m).card ≤ h := by
  simp only [window,Nat.card_Icc]
  omega

theorem trivial_window_error (n h m : ℕ) (hn : 2≤n) (r : ZMod q) :
    ‖residueError (window n h m) primeLog r‖ ≤ (h:ℝ)*(Real.log (n:ℝ)+1) := by
  let I := window n h m
  have hi : I.card ≤ h := card_window_le _ _ _
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hprime (k : ℕ) (hk : k ∈ I) : ‖primeLog k‖ ≤ Real.log (n:ℝ) := by
    have hkn : k≤n := ((mem_Icc.mp hk).2.trans (min_le_right _ _))
    by_cases hp : k.Prime
    · simp only [primeLog,if_pos hp,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ)≤k))]
      exact Real.log_le_log (by exact_mod_cast hp.pos : 0<(k:ℝ)) (by exact_mod_cast hkn : (k:ℝ)≤n)
    · simpa [primeLog,hp] using hL
  let J := I.filter (fun k : ℕ => (k:ZMod q)=r)
  have hj : J.card ≤ h := (card_filter_le _ _).trans hi
  have hsum : ‖∑ k ∈ J, primeLog k‖ ≤ (h:ℝ)*Real.log (n:ℝ) := by
    apply (norm_sum_le J _).trans
    calc
      _ ≤ ∑ k ∈ J, Real.log (n:ℝ) := sum_le_sum fun k hk => hprime k (mem_filter.mp hk).1
      _ = (J.card:ℝ)*Real.log (n:ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hL
  have hmodel : ‖if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0‖ ≤ (h:ℝ) := by
    split_ifs
    · simp only [norm_div,Complex.norm_natCast]
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
      exact (div_le_self (by positivity) hφ).trans (by exact_mod_cast hi)
    · simp
  change ‖(∑ k ∈ J, primeLog k) - (if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0)‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add hsum hmodel).trans_eq (by ring))

theorem classes_l1 (I : Finset ℕ) (B : ℝ) (hB : 0≤B)
    (htriv : ∀ r : ZMod q, ‖residueError I primeLog r‖ ≤ B) :
    (∑ r : ZMod q, ‖residueError I primeLog r‖^2) ≤
      (q:ℝ)*B*reducedMax I q + (Real.log (q:ℝ))^2 := by
  let U := (univ : Finset (ZMod q)).filter IsUnit
  let V := (univ : Finset (ZMod q)).filter (fun r => ¬IsUnit r)
  have hcard : U.card ≤ q := by simpa [ZMod.card] using (Finset.card_filter_le (s:=(univ : Finset (ZMod q))) IsUnit)
  have hU : (∑ r ∈ U, ‖residueError I primeLog r‖^2) ≤ (q:ℝ)*B*reducedMax I q := by
    calc
      _ ≤ ∑ r ∈ U, B*reducedMax I q := by
        apply sum_le_sum
        intro r hr
        rw [pow_two]
        exact mul_le_mul (htriv r) (reduced_le I r (mem_filter.mp hr).2) (norm_nonneg _) hB
      _ = (U.card:ℝ)*(B*reducedMax I q) := by simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hB (reduced_nonneg I))
  have hV : (∑ r ∈ V, ‖residueError I primeLog r‖) ≤ Real.log (q:ℝ) := by
    calc
      _ ≤ ∑ r ∈ V, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), ‖primeLog k‖ := by
        refine sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (mem_filter.mp hr).2
        change ‖(∑ k ∈ I.filter (fun k : ℕ => (k:ZMod q)=r), primeLog k) -
          (if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0)‖ ≤ _
        simpa only [if_neg hr',sub_zero] using norm_sum_le (I.filter (fun k : ℕ => (k:ZMod q)=r)) primeLog
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖primeLog k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]; simp [V]
      _ ≤ _ := GoldbachGRHWindow.primeLog_nonunit_mass_le I
  have hV₂ := (Finset.sum_sq_le_sq_sum_of_nonneg (fun r (_ : r ∈ V) => norm_nonneg (residueError I primeLog r))).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (ZMod q))) (p := IsUnit)]
  exact add_le_add hU hV₂

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section

def endpointSum (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  ∑ m ∈ range (n+1+h), reducedMax (window n h m) q

def clippedL1 (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, endpointSum q n h

theorem variance_of_L1 (n Q h : ℕ) (hn : 2 ≤ n) (hQ : Q ≤ n) :
    variance n Q h ≤
      (Q:ℝ)^2 * ((h:ℝ)*(Real.log (n:ℝ)+1)) * clippedL1 n Q h +
      (Q:ℝ)^2 * ((n+1+h:ℕ):ℝ) * (Real.log (n:ℝ))^2 := by
  let B := (h:ℝ)*(Real.log (n:ℝ)+1)
  let L := Real.log (n:ℝ)
  let M := ((n+1+h:ℕ):ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq' (q : ℕ) (hq : q ∈ Icc 1 Q) :
      mass q n h ≤ (Q:ℝ)^2*B*endpointSum q n h + (Q:ℝ)*M*L^2 := by
    obtain ⟨hqpos,hqQ⟩ := mem_Icc.mp hq
    have hqn : q ≠ 0 := by omega
    letI : NeZero q := ⟨hqn⟩
    let E := ∑ m ∈ range (n+1+h), reducedMax (window n h m) q
    have hE : 0 ≤ E := sum_nonneg fun _ _ => reduced_nonneg _
    have hqQ' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hqpos)
    have hlog' : Real.log (q:ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hqpos : 0<(q:ℝ)) (by exact_mod_cast hqQ.trans hQ)
    have hsum := sum_le_sum (s:=range (n+1+h)) (fun m _ =>
      classes_l1 (q:=q) (window n h m) B hB (trivial_window_error n h m hn))
    rw [mass,dite_eq_right hqn,endpointSum,dite_eq_right hqn,windowEnergy]
    calc
      _ ≤ (q:ℝ)*(((q:ℝ)*B)*E + M*(Real.log (q:ℝ))^2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
        convert hsum using 1
        simp [E,M,Finset.sum_add_distrib,Finset.mul_sum]
      _ = (q:ℝ)^2*B*E + (q:ℝ)*M*(Real.log (q:ℝ))^2 := by ring
      _ ≤ (Q:ℝ)^2*B*E + (Q:ℝ)*M*L^2 := by
        dsimp only [M]
        gcongr
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((Q:ℝ)^2*B*endpointSum q n h + (Q:ℝ)*M*L^2) := sum_le_sum hq'
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      change _ + _ = (Q:ℝ)^2*B*clippedL1 n Q h + (Q:ℝ)^2*M*L^2
      congr 1
      simp [Nat.card_Icc]
      ring

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section

def fullEndpointSum (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  ∑ y ∈ range (n+1), reducedMax (Icc (y+1) (y+h)) q

def fullL1 (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, fullEndpointSum q n h

theorem clipped_to_full (n Q h : ℕ) (hn : 2≤n) (hhn : h≤n) :
    clippedL1 n Q h ≤ fullL1 n Q h + (Q:ℝ)*2*(h:ℝ)^2*(Real.log (n:ℝ)+1) := by
  let B := (h:ℝ)*(Real.log (n:ℝ)+1)
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hB : 0≤B := by dsimp [B]; positivity
  have hq' (q : ℕ) (hq : q ∈ Icc 1 Q) :
      endpointSum q n h ≤ fullEndpointSum q n h + 2*(h:ℝ)*B := by
    have hp := (mem_Icc.mp hq).1
    have hqn : q ≠ 0 := by omega
    letI : NeZero q := ⟨hqn⟩
    let F := fun m => reducedMax (window n h m) q
    let G := fun y => reducedMax (Icc (y+1) (y+h)) q
    have hF (m : ℕ) : F m ≤ B := by
      apply Finset.sup'_le
      intro r _
      split_ifs
      · exact trivial_window_error n h m hn r
      · exact hB
    have cut (a : ℕ) : (∑ i ∈ range h, F (a+i)) ≤ (h:ℝ)*B :=
      (sum_le_sum (fun i (_ : i ∈ range h) => hF (a+i))).trans_eq (by simp)
    have start : (∑ m ∈ range h, F m) ≤ (h:ℝ)*B := by simpa using cut 0
    have middle : (∑ y ∈ range (n+1-h), F (h+y)) ≤ ∑ y ∈ range (n+1), G y := by
      calc
        _ = ∑ y ∈ range (n+1-h), G y := by
          apply sum_congr rfl
          intro y hy
          have hy' := mem_range.mp hy
          have hw : window n h (h+y) = Icc (y+1) (y+h) := by
            unfold window
            congr 1 <;> omega
          simp only [F,G,hw]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => reduced_nonneg _)
    have split' : (∑ m ∈ range (n+1), F m) =
        (∑ m ∈ range h, F m) + ∑ y ∈ range (n+1-h), F (h+y) := by
      have hs := Finset.sum_range_add F h (n+1-h)
      rwa [show h+(n+1-h) = n+1 by omega] at hs
    rw [endpointSum,dite_eq_right hqn,fullEndpointSum,dite_eq_right hqn]
    change (∑ m ∈ range (n+1+h), F m) ≤ (∑ y ∈ range (n+1), G y) + _
    rw [Finset.sum_range_add,split']
    linarith only [start,middle,cut (n+1)]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (fullEndpointSum q n h + 2*(h:ℝ)*B) := sum_le_sum hq'
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      simp [Nat.card_Icc,B]
      ring
end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

private theorem log_nat_le (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n+2) : ℝ) ≤ 4 * Real.log (n:ℝ) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnon : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hpow : (2:ℝ)^(Nat.log 2 (n+2)) ≤ ((n+2 : ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hraw := Real.log_le_log (by positivity) hpow
  have hin : ((n+2 : ℕ) : ℝ) ≤ (n:ℝ)^2 := by
    push_cast
    nlinarith only [hnR, sq_nonneg ((n:ℝ)-2)]
  have hlog := Real.log_le_log (by positivity) hin
  rw [Real.log_pow] at hraw hlog
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 (n+2)) : 0≤(_ : ℝ))
  push_cast at hlog hraw
  linarith only [hm, hraw, hlog]

theorem eventual_scales : ∀ᶠ n : ℕ in atTop,
    let L := Real.log (n:ℝ)
    16 ≤ L ∧ (narrow n:ℝ) ≤ 16*L^2 ∧ 1000000*L^20 ≤ (length n:ℝ) ∧
      1000000*L^20*(length n:ℝ) ≤ (n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [GoldbachGRHBudget.eventual_geometry,GoldbachGRHBudget.eventually_log_pow_le 20
    (1/3) (1/24000000) (by norm_num) (by norm_num),ht.eventually (eventually_ge_atTop 16)]
    with n hg hpow hL
  obtain ⟨hn,hQ,hQU,_,_,hg⟩ := hg
  let L := Real.log (n:ℝ)
  change 16 ≤ L at hL
  have hL1 : 1≤L := by linarith
  have h20 : 1≤L^20 := one_le_pow₀ hL1
  have hlarge : 12000000*L^20 ≤ (cutoff n:ℝ) := by
    have hf := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
    change _ < (cutoff n:ℝ)+1 at hf
    change L^20 ≤ _ at hpow
    linarith only [hf,hpow,h20]
  have hwidth := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hw : 0<width n := hQ.trans (hQU.trans hwidth)
  have hu : cutoff n < 6*(length n+1) := by
    have hh := Nat.lt_mul_div_succ n (by positivity : 0<12*width n)
    apply Nat.lt_of_mul_lt_mul_left (a:=2*width n)
    exact (hg.trans hh).trans_eq (by unfold length; ring)
  have huc : length n * cutoff n ≤ n := by
    apply le_trans _ (Nat.div_mul_le_self n (12*width n))
    apply Nat.mul_le_mul_left
    omega
  refine ⟨hL,?_,?_,?_⟩
  · change (((Nat.log 2 (n+2))^2:ℕ):ℝ) ≤ 16*L^2
    push_cast
    calc
      _ ≤ (4*L)^2 := pow_le_pow_left₀ (by positivity) (log_nat_le n hn) 2
      _ = _ := by ring
  · have hu' : (cutoff n:ℝ)<6*((length n:ℝ)+1) := by exact_mod_cast hu
    linarith only [hlarge,hu',h20]
  · have hv : 1000000*L^20 ≤ (cutoff n:ℝ) := by linarith only [hlarge,h20]
    exact (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (length n))).trans
      (by rw [mul_comm]; exact_mod_cast huc)

theorem number_budget (N h Q L : ℝ) (hN : 1≤N) (hh : 1≤h) (hQ : 0≤Q)
    (hL : 16≤L) (hQN : Q≤16*L^2) (hb : 1000000*L^20 ≤ h) (hc : 1000000*L^20*h≤N) :
    Q^2*(h*(L+1))*(N*h/L^16 + Q*2*h^2*(L+1)) + Q^2*(3*N)*L^2 ≤ N*h^2/L^8 := by
  have hL1 : 1≤L := by linarith
  have hL0 : 0<L := by linarith
  have hhn : 0≤h := by linarith
  have hn : 0≤N := by linarith
  have hp : L+1 ≤ 2*L := by linarith
  have hmain : 3*Q^2*(L+1) ≤ L^8 := by
    calc
      _ ≤ 3*(16*L^2)^2*(2*L) := by gcongr
      _ = 1536*L^5 := by ring
      _ ≤ L^3*L^5 := by
        gcongr
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) hL 3
        norm_num at this
        linarith
      _ = _ := by ring
  have hbdy : 6*Q^3*(L+1)^2*L^8 ≤ 1000000*L^20 := by
    calc
      _ ≤ 6*(16*L^2)^3*(2*L)^2*L^8 := by gcongr
      _ = 98304*L^16 := by ring
      _ ≤ 1000000*L^20 := by
        gcongr <;> norm_num
  have hnon : 9*Q^2*L^10 ≤ h^2 := by
    calc
      _ ≤ 9*(16*L^2)^2*L^10 := by gcongr
      _ = 2304*L^14 := by ring
      _ ≤ 1000000*L^20 := by gcongr <;> norm_num
      _ ≤ h := hb
      _ ≤ h^2 := by nlinarith only [mul_le_mul_of_nonneg_right hh hhn]
  have a : 3*(Q^2*(h*(L+1))*(N*h/L^16))*L^8 ≤ N*h^2 := by
    have hx : 3*(Q^2*(h*(L+1))*(N*h/L^16))*L^8 = (3*Q^2*(L+1))*(N*h^2)/L^8 := by
      field_simp [hL0.ne'] <;> ring
    rw [hx,div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmain (by positivity : 0≤N*h^2)
  have b := (mul_le_mul_of_nonneg_right hbdy hhn).trans hc
  have b' := mul_le_mul_of_nonneg_right b (sq_nonneg h)
  have c := mul_le_mul_of_nonneg_right hnon hn
  apply (le_div_iff₀ (by positivity)).2
  ring_nf at a b' c ⊢
  linarith only [a,b',c]

def FullAverage : Prop := ∀ᶠ n : ℕ in atTop,
  fullL1 n (narrow n) (length n) ≤ (n:ℝ)*(length n:ℝ)/(Real.log (n:ℝ))^16

set_option maxHeartbeats 1200000 in
theorem variance_of_full_average (hA : FullAverage) : ShortVariance := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry,length_ok,eventual_scales,hA] with n hg hl hs hav
  obtain ⟨hn,hQ,hQU,hUn,_,_⟩ := hg
  obtain ⟨hL,hQN,hb,hc⟩ := hs
  have hnat : length n ≤ n := Nat.div_le_self _ _
  have hM : (((n+1+length n : ℕ):ℝ)) ≤ 3*(n:ℝ) := by exact_mod_cast (by omega : n+1+length n≤3*n)
  have hclip := (clipped_to_full n (narrow n) (length n) hn hnat).trans (add_le_add hav (le_refl _))
  have hV := variance_of_L1 n (narrow n) (length n) hn (hQU.trans hUn)
  have hlog : 0 ≤ Real.log (n:ℝ) := by linarith only [hL]
  have hx := number_budget (n:ℝ) (length n:ℝ) (narrow n:ℝ) (Real.log (n:ℝ))
    (by exact_mod_cast (by omega : 1≤n)) (by exact_mod_cast hl.1) (by positivity) hL hQN hb hc
  exact hV.trans ((add_le_add (mul_le_mul_of_nonneg_left hclip (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (sq_nonneg _)) (sq_nonneg _))).trans hx)

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

theorem dyadic_cover (f : ℕ → ℝ) (hf : ∀ y, 0≤f y) (n h : ℕ) (hh : 0<h)
    (K : ℝ) (hK : 0≤K)
    (localBound : ∀ x : ℕ, h≤x → x≤n → (∑ y ∈ Ico x (2*x), f y) ≤ (x:ℝ)*K) :
    (∑ y ∈ range (n+1), f y) ≤ (∑ y ∈ range (2*h), f y) + 2*((n+1:ℕ):ℝ)*K := by
  suffices aux : ∀ m : ℕ, m≤n+1 → (∑ y ∈ range m, f y) ≤
      (∑ y ∈ range (2*h), f y) + 2*(m:ℝ)*K by exact aux _ le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases small : m≤2*h
    · apply (sum_le_sum_of_subset_of_nonneg (range_mono small) (fun y _ _ => hf y)).trans
      linarith only [mul_nonneg (by positivity : 0≤2*(m:ℝ)) hK]
    let x := (m+1)/2
    have hxm : x < m := by dsimp [x]; omega
    have hxN : x ≤ n := by omega
    have hxH : h ≤ x := by dsimp [x]; omega
    have hx2 : m≤2*x := by dsimp [x]; omega
    have hx3 : 3*x≤2*m := by dsimp [x]; omega
    have hleft := ih x hxm (by omega)
    have hright : (∑ y ∈ Ico x m, f y) ≤ (x:ℝ)*K :=
      (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_Ico.mpr
        ⟨(mem_Ico.mp hy).1,(mem_Ico.mp hy).2.trans_le hx2⟩) (fun y _ _ => hf y)).trans (localBound x hxH hxN)
    rw [← sum_range_add_sum_Ico f hxm.le]
    have hxr : 3*(x:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hx3
    linarith only [hleft,hright,mul_le_mul_of_nonneg_right hxr hK]

def pointError (q h y : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  reducedMax (Icc (y+1) (y+h)) q

def row (Q h y : ℕ) := ∑ q ∈ Icc 1 Q, pointError q h y

theorem row_nonneg (Q h y : ℕ) : 0 ≤ row Q h y := by
  apply sum_nonneg
  intro q _
  unfold pointError
  split
  · exact le_rfl
  · rename_i hq
    letI : NeZero q := ⟨hq⟩
    exact reduced_nonneg _

theorem fullL1_rows (n Q h : ℕ) : fullL1 n Q h = ∑ y ∈ range (n+1), row Q h y := by
  unfold fullL1 row
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  have hqn : q≠0 := by have := (mem_Icc.mp hq).1; omega
  simp only [fullEndpointSum,pointError,dite_eq_right hqn]

theorem initial_rows (n Q h : ℕ) (hn : 2≤n) (hh : h≤n) :
    (∑ y ∈ range (2*h), row Q h y) ≤ 2*(Q:ℝ)*(h:ℝ)^2*(Real.log (3*(n:ℝ))+1) := by
  have hB : 0 ≤ (h:ℝ)*(Real.log (3*(n:ℝ))+1) := by
    have hp : 1≤3*(n:ℝ) := by exact_mod_cast (by omega : 1≤3*n)
    have := Real.log_nonneg hp
    positivity
  have hy' (y : ℕ) (hy : y ∈ range (2*h)) :
      row Q h y ≤ (Q:ℝ)*((h:ℝ)*(Real.log (3*(n:ℝ))+1)) := by
    unfold row
    apply le_trans (sum_le_sum (g:=fun _ => (h:ℝ)*(Real.log (3*(n:ℝ))+1)) ?_) ?_
    · intro q hq
      have hqn : q≠0 := by have := (mem_Icc.mp hq).1; omega
      rw [pointError,dite_eq_right hqn]
      letI : NeZero q := ⟨hqn⟩
      apply Finset.sup'_le
      intro r _
      split_ifs
      · have hw : window (3*n) h (y+h) = Icc (y+1) (y+h) := by
          have hy' := mem_range.mp hy
          unfold window
          congr 1 <;> omega
        have hT := trivial_window_error (3*n) h (y+h) (by omega) r
        simpa only [hw,Nat.cast_mul,Nat.cast_ofNat] using hT
      · exact hB
    · simp [Nat.card_Icc]
  apply (sum_le_sum hy').trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

theorem paper_scales : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(5/8:ℝ) ≤ (length n:ℝ) ∧
    (narrow n:ℝ)^2 * (n:ℝ)^(1/4:ℝ) ≤ (length n:ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry,eventual_scales,
    GoldbachGRHBudget.eventually_log_pow_le 2 (1/24) (1/100000) (by norm_num) (by norm_num),
    GoldbachGRHBudget.eventually_log_pow_le 4 (3/8) (1/256) (by norm_num) (by norm_num)]
    with n hg hs h₂ h₄
  obtain ⟨hn,hQ,hQU,_,_,_⟩ := hg
  let L := Real.log (n:ℝ)
  let A := (n:ℝ)^(5/8:ℝ)
  let R := (n:ℝ)^(1/3:ℝ)
  let Y := (n:ℝ)^(1/24:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hA : 1 ≤ A := Real.one_le_rpow hn1 (by norm_num)
  have hR : 0 ≤ R := Real.rpow_nonneg hn0.le _
  have hY : 0 ≤ Y := Real.rpow_nonneg hn0.le _
  have hU : (cutoff n:ℝ) ≤ R := Nat.floor_le hR
  have hid : R*Y*A = (n:ℝ) := by
    unfold R Y A; rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  have hw := hQ.trans (hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ))
  have hW : 0 < (width n:ℝ) := by exact_mod_cast hw
  have hqn : (narrow n:ℝ) ≤ 16*L^2 := hs.2.1
  have hh : 12*(width n:ℝ)*(2*A) ≤ (n:ℝ) := by
    calc
      _ = 98304*(cutoff n:ℝ)*((narrow n:ℝ)/16)*A := by
        unfold width; push_cast; ring
      _ ≤ 98304*R*(Y/100000)*A := by
        have hcut : (narrow n:ℝ)/16 ≤ Y/100000 := by change L^2 ≤ (1/100000:ℝ)*Y at h₂; linarith
        gcongr
      _ ≤ R*Y*A := by
        nlinarith only [mul_nonneg (mul_nonneg hR hY) (le_trans (by norm_num : (0:ℝ)≤1) hA)]
      _ = _ := hid
  have hlen : A ≤ (length n:ℝ) := by
    have hnat := Nat.lt_mul_div_succ n (by positivity : 0<12*width n)
    have hreal : (n:ℝ) < 12*(width n:ℝ)*((length n:ℝ)+1) := by exact_mod_cast hnat
    have := lt_of_mul_lt_mul_left (hh.trans_lt hreal) (by positivity : 0≤12*(width n:ℝ))
    linarith
  refine ⟨hlen,le_trans ?_ hlen⟩
  have hcoef : (narrow n:ℝ)^2 ≤ (n:ℝ)^(3/8:ℝ) := by
    have v := pow_le_pow_left₀ (Nat.cast_nonneg _) hqn 2
    change L^4 ≤ _ at h₄
    nlinarith only [v,h₄]
  calc
    _ ≤ (n:ℝ)^(3/8:ℝ)*(n:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hn0.le _)
    _ = _ := by unfold A; rw [← Real.rpow_add hn0]; norm_num

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow)

def IntegerDyadicAP : Prop := ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ,
  ∀ x h Q : ℕ, X ≤ x → 1 ≤ Q → (x:ℝ)^(5/8:ℝ) ≤ (h:ℝ) → h ≤ x →
    (Q:ℝ)^2*(x:ℝ)^(1/4:ℝ) ≤ (h:ℝ) →
    (∑ y ∈ Ico x (2*x), row Q h y) ≤ C*(x:ℝ)*(h:ℝ)/(Real.log (x:ℝ))^18

theorem full_average_of_dyadic (hyp : IntegerDyadicAP) : FullAverage := by
  obtain ⟨C,hC,X,hX⟩ := hyp
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/8)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [GoldbachGRHBudget.eventual_geometry,eventual_scales,paper_scales,length_ok,
    ht.eventually (eventually_ge_atTop (8*C*2^18)),
    ht'.eventually (eventually_ge_atTop (X:ℝ))] with n hg hs hscale hl hbig hX'
  let L := Real.log (n:ℝ)
  let H := (length n:ℝ)
  let Q := narrow n
  let K := C*(2:ℝ)^18*H/L^18
  obtain ⟨hn,hQ,_,_,_,_⟩ := hg
  obtain ⟨hL,hQN,_,hbudget⟩ := hs
  change 16 ≤ L at hL
  change (Q:ℝ) ≤ 16*L^2 at hQN
  change 1000000*L^20*H ≤ (n:ℝ) at hbudget
  change 8*C*2^18 ≤ L at hbig
  change (X:ℝ) ≤ (n:ℝ)^(5/8:ℝ) at hX'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL1 : 1≤L := by linarith
  have hL0 : 0<L := by linarith
  have hH : 0<H := by dsimp [H]; exact_mod_cast hl.1
  have hhn : length n ≤ n := Nat.div_le_self _ _
  have hK : 0≤K := by dsimp [K]; positivity
  have hlocal (x : ℕ) (hx : length n ≤ x) (hxn : x ≤ n) :
      (∑ y ∈ Ico x (2*x), row Q (length n) y) ≤ (x:ℝ)*K := by
    have hxr : (x:ℝ) ≤ n := by exact_mod_cast hxn
    have hhx : H ≤ (x:ℝ) := by dsimp [H]; exact_mod_cast hx
    have hxl : (n:ℝ)^(5/8:ℝ) ≤ (x:ℝ) := hscale.1.trans hhx
    have hlog : L ≤ 2*Real.log (x:ℝ) := by
      have ht := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hxl
      rw [Real.log_rpow hn0] at ht
      change (5/8:ℝ)*L ≤ _ at ht
      linarith
    have hxp : 0 < Real.log (x:ℝ) := by linarith
    have he := hX x (length n) Q (by exact_mod_cast hX'.trans hxl) hQ
      ((Real.rpow_le_rpow (by positivity) hxr (by norm_num)).trans hscale.1) hx
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hxr (by norm_num)) (sq_nonneg _)).trans hscale.2)
    have hpow := pow_le_pow_left₀ hL0.le hlog 18
    rw [mul_pow] at hpow
    apply he.trans
    change C*(x:ℝ)*H/(Real.log (x:ℝ))^18 ≤ (x:ℝ)*(C*2^18*H/L^18)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0≤C*(x:ℝ)*H)]
  have ht := dyadic_cover (row Q (length n)) (row_nonneg Q _) n (length n) hl.1 K hK hlocal
  have hinit := initial_rows n Q (length n) hn hhn
  have hlog3 : Real.log (3*(n:ℝ))+1 ≤ 3*L := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have ha := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))
    change Real.log 3 + L + 1 ≤ _
    linarith
  have hnon : 0 ≤ Real.log (3*(n:ℝ))+1 := by
    have := Real.log_nonneg (by linarith only [hn1] : 1≤3*(n:ℝ))
    linarith
  have hi : (∑ y ∈ range (2*length n), row Q (length n) y)*L^16 ≤ (n:ℝ)*H/2 := by
    have ha : (∑ y ∈ range (2*length n), row Q (length n) y) ≤ 96*H^2*L^3 := by
      apply hinit.trans
      calc
        _ ≤ 2*(16*L^2)*H^2*(3*L) := by gcongr
        _ = _ := by ring
    have hp19 : L^19 ≤ L^20 := pow_le_pow_right₀ hL1 (by decide)
    have hv : 192*L^19*H ≤ (n:ℝ) := by
      apply le_trans _ hbudget
      gcongr <;> norm_num
    nlinarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0≤L^16),mul_le_mul_of_nonneg_right hv hH.le]
  have he : (2*((n+1:ℕ):ℝ)*K)*L^16 ≤ (n:ℝ)*H/2 := by
    have hcoeff : 8*C*2^18 ≤ L^2 := by nlinarith only [hbig,mul_le_mul_of_nonneg_right hL1 hL0.le]
    have hc : 2*((n+1:ℕ):ℝ) ≤ 4*(n:ℝ) := by push_cast; linarith
    have hx : (2*((n+1:ℕ):ℝ)*K)*L^16 ≤ (4*(n:ℝ)*K)*L^16 := by gcongr
    apply hx.trans
    have hid : (4*(n:ℝ)*K)*L^16 = (4*(n:ℝ)*C*2^18*H)/L^2 := by
      unfold K; field_simp [hL0.ne'] <;> ring
    rw [hid,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(n:ℝ)*H)]
  rw [fullL1_rows]
  apply (le_div_iff₀ (by positivity : 0<L^16)).2
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0≤L^16),hi,he]

end
end GBSkirtVariance

open Finset Filter MeasureTheory
open scoped Topology Interval Classical
namespace GBSkirtVariance
noncomputable section

def thetaClass (q : ℕ) [NeZero q] (r : ZMod q) (y h : ℝ) : ℝ :=
  ∑ k ∈ (Icc (⌊y⌋₊+1) ⌊y+(h:ℝ)⌋₊).filter (fun k : ℕ => (k:ZMod q)=r),
    if k.Prime then Real.log (k:ℝ) else 0

theorem theta_window_spec {y : ℝ} (hy : 0≤y) (h k : ℕ) :
    k ∈ Icc (⌊y⌋₊+1) ⌊y+(h:ℝ)⌋₊ ↔ y < (k:ℝ) ∧ (k:ℝ) ≤ y+h := by
  rw [mem_Icc,Nat.le_floor_iff (by positivity)]
  exact and_congr_left fun _ => by rw [Nat.succ_le_iff,Nat.floor_lt hy]

def realError (q : ℕ) (h y : ℝ) : ℝ := if hq : q=0 then 0 else
  letI : NeZero q := ⟨hq⟩
  (univ : Finset (ZMod q)).sup' univ_nonempty (fun r =>
    if IsUnit r then |thetaClass q r y h - (h:ℝ)/(q.totient:ℝ)| else 0)

def realRow (Q : ℕ) (h y : ℝ) := ∑ q ∈ Icc 1 Q, realError q h y

theorem real_eq_integer (q h k : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (k:ℝ) ((k+1:ℕ):ℝ)) :
    realError q h y = pointError q h k := by
  by_cases hq : q=0
  · simp only [realError,pointError,dite_eq_left hq]
  letI : NeZero q := ⟨hq⟩
  have hy₀ := (Nat.cast_nonneg k (α:=ℝ)).trans hy.1
  have hfloor : ⌊y⌋₊ = k := (Nat.floor_eq_iff hy₀).2 ⟨hy.1,by simpa using hy.2⟩
  have hcard : (Icc (k+1) (k+h)).card = h := by rw [Nat.card_Icc]; omega
  rw [realError,pointError,dite_eq_right hq,dite_eq_right hq,reducedMax]
  congr 1
  funext r
  split_ifs with hr
  · let J := (Icc (k+1) (k+h)).filter (fun j : ℕ => (j:ZMod q)=r)
    have hw : (∑ j ∈ J, GoldbachGRHWindow.primeLog j) =
        ((∑ j ∈ J, if j.Prime then Real.log (j:ℝ) else 0 : ℝ):ℂ) := by
      simp only [Complex.ofReal_sum,GoldbachGRHWindow.primeLog]
    change |thetaClass q r y h - (h:ℝ)/(q.totient:ℝ)| =
        ‖(∑ j ∈ J, GoldbachGRHWindow.primeLog j) -
            (if IsUnit r then ((Icc (k+1) (k+h)).card:ℂ)/(q.totient:ℂ) else 0)‖
    simp only [thetaClass,Nat.floor_add_natCast hy₀,hfloor,ite_eq_left hr,hcard,hw]
    change |(∑ j ∈ J, if j.Prime then Real.log (j:ℝ) else 0 : ℝ) - (h:ℝ)/(q.totient:ℝ)| = _
    rw [← Complex.ofReal_natCast h, ← Complex.ofReal_natCast q.totient, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  · rfl

theorem row_on_unit (Q h k : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (k:ℝ) ((k+1:ℕ):ℝ)) :
    realRow Q h y = row Q h k := sum_congr rfl fun q _ => real_eq_integer q h k hy

theorem paper_integral (x Q h : ℕ) :
    (∫ y in (x:ℝ)..((2*x:ℕ):ℝ), realRow Q h y) =
      ∑ k ∈ Ico x (2*x), row Q h k := by
  let a (k : ℕ) := (k:ℝ)
  have hle (k : ℕ) : a k ≤ a (k+1) := by dsimp [a]; push_cast; linarith
  have hi (k : ℕ) : IntervalIntegrable (realRow Q h) volume (a k) (a (k+1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ico_of_le (hle k)).2
    have hc : IntegrableOn (fun _ : ℝ => row Q h k) (Set.Ico (a k) (a (k+1))) volume :=
      (intervalIntegrable_iff_integrableOn_Ico_of_le (hle k)).1 intervalIntegrable_const
    apply hc.congr_fun _ measurableSet_Ico
    intro y hy
    exact (row_on_unit Q h k hy).symm
  have he (k : ℕ) : (∫ y in a k..a (k+1), realRow Q h y) = row Q h k := by
    rw [intervalIntegral.integral_of_le (hle k), ← integral_Ico_eq_integral_Ioc]
    calc
      _ = ∫ _y in Set.Ico (a k) (a (k+1)), row Q h k := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro y hy
        exact row_on_unit Q h k hy
      _ = _ := by simp [a,Real.volume_Ico]
  have ht := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=a) (m:=x) (n:=2*x)
    (by omega) (fun k _ => hi k)
  exact ht.symm.trans (sum_congr rfl fun k _ => he k)

end
end GBSkirtVariance

open Filter MeasureTheory
open scoped Topology Interval Classical
namespace GBSkirtVariance
noncomputable section

/-- Fixed A=18 and ε=1/16 in the upper θ range in Theorem 1.2 of
D. Koukoulopoulos, Primes in short arithmetic progressions. -/
def PaperInput : Prop := ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ,
  ∀ x θ : ℝ, (X:ℝ) ≤ x → 1 ≤ x → 5/8 ≤ θ → θ ≤ 1 → ∀ Q : ℕ, 1≤Q →
    (Q:ℝ)^2*x^((1-θ)/3+1/16) ≤ x^θ →
    (∫ y in x..2*x, realRow Q (x^θ) y) ≤ C*x*x^θ/(Real.log x)^18

theorem integer_of_paper (hyp : PaperInput) : IntegerDyadicAP := by
  obtain ⟨C,hC,X,hX⟩ := hyp
  refine ⟨C,hC,max 2 X,?_⟩
  intro x h Q hx hQ hh hhn hmod
  have hx2 := (le_max_left _ _).trans hx
  have hxX := (le_max_right _ _).trans hx
  have hx1 : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 := lt_trans zero_lt_one hx1
  have hxp := Real.log_pos hx1
  have hhp := (Real.rpow_pos_of_pos hx0 (5/8:ℝ)).trans_le hh
  let θ := Real.log (h:ℝ)/Real.log (x:ℝ)
  have hθl : 5/8 ≤ θ := by
    apply (le_div_iff₀ hxp).2
    have hm := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hh
    rwa [Real.log_rpow hx0] at hm
  have hθu : θ ≤ 1 := by
    apply (div_le_iff₀ hxp).2
    simpa using (Real.log_le_log hhp (by exact_mod_cast hhn) : Real.log (h:ℝ) ≤ Real.log (x:ℝ))
  have hpow : (x:ℝ)^θ = (h:ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    unfold θ
    rw [show Real.log (x:ℝ)*(Real.log (h:ℝ)/Real.log (x:ℝ)) = Real.log (h:ℝ) by field_simp,Real.exp_log hhp]
  have hm : (Q:ℝ)^2*(x:ℝ)^((1-θ)/3+1/16) ≤ (x:ℝ)^θ := by
    rw [hpow]
    apply le_trans _ hmod
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have ht := hX (x:ℝ) θ (by exact_mod_cast hxX) hx1.le hθl hθu Q hQ hm
  rw [hpow] at ht
  rw [← paper_integral]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht

theorem low_skirt_of_paper (h : PaperInput) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε*(n:ℝ)) ≤ (GoldbachLowSkirt7.lowIntegral n).re :=
  low_skirt_of_variance (variance_of_full_average (full_average_of_dyadic (integer_of_paper h)))

end
end GBSkirtVariance


/-!
Adapted from LiChenguang6, Goldbach PR #3605 (Apache-2.0), the
`GBSkirtVariance.common_window` proof. We keep the denominator ceiling
independent of the inner removal and use the exported denominator variance
and cell comparison without changing their estimates.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9e51ca782e5c349b37b8c16ae67a4c0bc1f95f6b/lean/Conjectures/Goldbach/LowSkirtFromShortProgressions.lean#L5981
-/

namespace GoldbachNearSkirt
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open GoldbachGRHAnalytic (errorCoeff)
open GoldbachWindow (poly)
open GoldbachGRHArcs (radius centers)
open GBSkirtVariance (cellError variance denominator_bound cell_to_poly mass)

/-- The outer center bound B is independent of the inner removal Q. -/
theorem common_window_independent_centers (n B Q H h : ℕ)
    (hn : 0 < n) (hh : 0 < h) (hw : 6 * h * H ≤ n) :
    (h : ℝ)^2 * (∑ i ∈ centers B, cellError n Q H i) ≤ 8 * variance n B h := by
  rw [GoldbachGRHArcs.sum_centers_eq, Finset.mul_sum, variance, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hqpos := (mem_Icc.mp hq).1
  have hqne : q ≠ 0 := by omega
  letI : NeZero q := ⟨hqne⟩
  let δ := radius n H q
  let E (a : ZMod q) := ∫ t in (-δ)..δ, ‖poly (n+1) (errorCoeff a) t‖^2
  have hδ : 0 ≤ δ := by dsimp [δ, radius]; positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hwidth : 6 * (h : ℝ) * δ ≤ 1 := by
    dsimp [δ, radius]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ)), one_mul]
    exact (by exact_mod_cast hw : 6 * (h : ℝ) * H ≤ n).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hqR hnR.le])
  have hE (a : ZMod q) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hcells : (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), cellError n Q H (q,a)) ≤
      2 * ∑ a : ZMod q, E a :=
    (sum_le_sum (fun a ha => cell_to_poly n Q H a (mem_filter.mp ha).2)).trans
      (GoldbachGRHArcs.sum_numerators_le_real q E hE)
  have hden := denominator_bound (q := q) n h δ hh hδ hwidth
  change (h : ℝ)^2 / 4 * (∑ a : ZMod q, E a) ≤ _ at hden
  rw [mass, dite_eq_right hqne]
  linarith only [mul_le_mul_of_nonneg_left hcells (sq_nonneg (h : ℝ)), hden]

/-- The full outer cells, clipped only to the unit interval. -/
theorem common_window_full_centers (n B H h : ℕ)
    (hn : 0 < n) (hh : 0 < h) (hw : 6 * h * H ≤ n) :
    (h : ℝ)^2 * (∑ i ∈ centers B, cellError n 0 H i) ≤ 8 * variance n B h :=
  common_window_independent_centers n B 0 H h hn hh hw

theorem full_cell_eq_arc_inter_unit {n B H : ℕ} {i : ℕ × ℕ}
    (hi : i ∈ centers B) :
    GoldbachGRHArcs.cell n 0 H i = GoldbachGRHArcs.arc n H i ∩ Set.Ioc 0 1 := by
  have hp : ¬i.1 ≤ 0 := by have := (GoldbachGRHArcs.mem_centers.mp hi).1; omega
  simp [GoldbachGRHArcs.cell, hp]

end GoldbachNearSkirt

end Goldbach5eaLocalSkirt

namespace GoldbachNearSkirt
export Goldbach5eaLocalSkirt.GoldbachNearSkirt
  (common_window_independent_centers common_window_full_centers full_cell_eq_arc_inter_unit)
end GoldbachNearSkirt


namespace GoldbachNearSkirt

open Finset Filter Real MeasureTheory
open scoped BigOperators Topology
open Goldbach5eaLocalSkirt.GBSkirtVariance
open Goldbach5eaLocalSkirt.GoldbachGRHArcs (centers)

/-- The dyadic prime error estimate controls the clipped sum at arbitrary
denominator and window scales. -/
theorem scalable_fullL1_bound {C : ℝ} {T n B h : ℕ} (hC : 0 ≤ C)
    (hData : ∀ x k Q : ℕ, T ≤ x → 1 ≤ Q → (x : ℝ)^(5/8:ℝ) ≤ (k : ℝ) →
      k ≤ x → (Q : ℝ)^2 * (x : ℝ)^(1/4:ℝ) ≤ (k : ℝ) →
      (∑ y ∈ Ico x (2*x), row Q k y) ≤ C * (x : ℝ) * (k : ℝ) / (log (x : ℝ))^18)
    (hn : 2 ≤ n) (hh : 0 < h) (hhn : h ≤ n) (hTh : T ≤ h) (hB : 1 ≤ B)
    (hScale : (n : ℝ)^(5/8:ℝ) ≤ (h : ℝ))
    (hMod : (B : ℝ)^2 * (n : ℝ)^(1/4:ℝ) ≤ (h : ℝ)) :
    fullL1 n B h ≤ 2 * (B : ℝ) * (h : ℝ)^2 * (log (3 * (n : ℝ))+1) +
      2 * ((n : ℝ)+1) * (C * (2 : ℝ)^18 * (h : ℝ) / (log (n : ℝ))^18) := by
  let L := log (n : ℝ)
  let K := C * (2 : ℝ)^18 * (h : ℝ) / L^18
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 := zero_lt_one.trans hnR
  have hL : 0 < L := Real.log_pos hnR
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLower : L / 2 ≤ log (h : ℝ) := by
    have hm := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hScale
    rw [Real.log_rpow hn0] at hm
    change (5/8:ℝ) * L ≤ log (h : ℝ) at hm
    linarith only [hm, hL]
  have hLocal (x : ℕ) (hxlo : h ≤ x) (hxhi : x ≤ n) :
      (∑ y ∈ Ico x (2*x), row B h y) ≤ (x : ℝ) * K := by
    have hxloR : (h : ℝ) ≤ x := Nat.cast_le.mpr hxlo
    have hxhiR : (x : ℝ) ≤ n := Nat.cast_le.mpr hxhi
    have hx0 : (0 : ℝ) < x := (Nat.cast_pos.mpr hh).trans_le hxloR
    have hhalf : L / 2 ≤ log (x : ℝ) :=
      hLower.trans (Real.log_le_log (Nat.cast_pos.mpr hh) hxloR)
    have hS : (x : ℝ)^(5/8:ℝ) ≤ (h : ℝ) :=
      (Real.rpow_le_rpow hx0.le hxhiR (by norm_num)).trans hScale
    have hM : (B : ℝ)^2 * (x : ℝ)^(1/4:ℝ) ≤ (h : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxhiR (by norm_num))
        (sq_nonneg _)).trans hMod
    calc
      _ ≤ C * (x : ℝ) * (h : ℝ) / (log (x : ℝ))^18 :=
        hData x h B (hTh.trans hxlo) hB hS hxlo hM
      _ ≤ C * (x : ℝ) * (h : ℝ) / (L/2)^18 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hhalf 18)
      _ = _ := by dsimp only [K]; rw [div_pow]; field_simp [hL.ne']
  rw [fullL1_rows]
  have hcover := dyadic_cover (row B h) (row_nonneg B h) n h hh K hK hLocal
  have hInit := initial_rows n B h hn hhn
  have hsum := add_le_add hInit (le_refl (2 * ((n+1 : ℕ) : ℝ) * K))
  simpa only [Nat.cast_add, Nat.cast_one, K, L] using hcover.trans hsum

/-- Three explicit budgets for complete clipped cells: short progressions,
endpoint windows, and nonunit residues. -/
theorem scalable_full_cell_error {C : ℝ} {T n B H h : ℕ} (hC : 0 ≤ C)
    (hData : ∀ x k Q : ℕ, T ≤ x → 1 ≤ Q → (x : ℝ)^(5/8:ℝ) ≤ (k : ℝ) →
      k ≤ x → (Q : ℝ)^2 * (x : ℝ)^(1/4:ℝ) ≤ (k : ℝ) →
      (∑ y ∈ Ico x (2*x), row Q k y) ≤ C * (x : ℝ) * (k : ℝ) / (log (x : ℝ))^18)
    (hn : 2 ≤ n) (hh : 0 < h) (hhn : h ≤ n) (hTh : T ≤ h) (hB : 1 ≤ B)
    (hBn : B ≤ n) (hL : 2 ≤ log (n : ℝ)) (hBlog : (B : ℝ) ≤ (log (n : ℝ))^4)
    (hScale : (n : ℝ)^(5/8:ℝ) ≤ (h : ℝ))
    (hMod : (B : ℝ)^2 * (n : ℝ)^(1/4:ℝ) ≤ (h : ℝ))
    (hwidth : 6 * h * H ≤ n) :
    (∑ i ∈ centers B, cellError n 0 H i) ≤
      64 * C * (2 : ℝ)^18 * (n : ℝ) / (log (n : ℝ))^9 +
      192 * (h : ℝ) * (log (n : ℝ))^14 +
      24 * (n : ℝ) * (log (n : ℝ))^10 / (h : ℝ)^2 := by
  let L := log (n : ℝ)
  let K := C * (2 : ℝ)^18 * (h : ℝ) / L^18
  change 2 ≤ L at hL
  change (B : ℝ) ≤ L^4 at hBlog
  have hL0 : 0 < L := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hhnR : (h : ℝ) ≤ n := Nat.cast_le.mpr hhn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLn : log (3 * (n : ℝ)) + 1 ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change log 3 + L + 1 ≤ 3 * L
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hL1 : L + 1 ≤ 2 * L := by linarith
  have hN1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hN2 : (n : ℝ) + 1 + (h : ℝ) ≤ 3 * (n : ℝ) := by linarith
  have hfull := scalable_fullL1_bound hC hData hn hh hhn hTh hB hScale hMod
  have hclipped : clippedL1 n B h ≤ 12 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K := by
    have hFull' : fullL1 n B h ≤ 6 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K := by
      apply hfull.trans
      change 2 * (B : ℝ) * (h : ℝ)^2 * (log (3 * (n : ℝ)) + 1) +
        2 * ((n : ℝ) + 1) * K ≤ _
      calc
        _ ≤ 2 * (B : ℝ) * (h : ℝ)^2 * (3 * L) + 2 * (2 * (n : ℝ)) * K := by gcongr
        _ = _ := by ring
    calc
      _ ≤ fullL1 n B h + (B : ℝ) * 2 * (h : ℝ)^2 * (L+1) := clipped_to_full n B h hn hhn
      _ ≤ (6 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K) +
          (B : ℝ) * 2 * (h : ℝ)^2 * (2*L) := by gcongr
      _ ≤ _ := by
        nlinarith only [show 0 ≤ (B : ℝ) * (h : ℝ)^2 * L by positivity]
  have hVari : variance n B h ≤
      (B : ℝ)^2 * ((h : ℝ) * (2*L)) * (12 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K) +
      (B : ℝ)^2 * (3 * (n : ℝ)) * L^2 := by
    apply (variance_of_L1 n B h hn hBn).trans
    push_cast
    change (B : ℝ)^2 * ((h : ℝ) * (L+1)) * clippedL1 n B h +
      (B : ℝ)^2 * ((n : ℝ) + 1 + (h : ℝ)) * L^2 ≤ _
    have hClip0 : 0 ≤ clippedL1 n B h := by
      unfold clippedL1 endpointSum
      refine Finset.sum_nonneg fun q _ => ?_
      split
      · positivity
      · rename_i hq
        letI : NeZero q := ⟨hq⟩
        exact Finset.sum_nonneg fun _ _ => reduced_nonneg _
    gcongr
  have hCon := common_window_full_centers n B H h (by omega) hh hwidth
  have hCells : (∑ i ∈ centers B, cellError n 0 H i) ≤
      8 / (h : ℝ)^2 *
        ((B : ℝ)^2 * ((h : ℝ) * (2*L)) * (12 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K) +
          (B : ℝ)^2 * (3 * (n : ℝ)) * L^2) := by
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ (sq_pos_of_pos hhR)).mpr
    rw [mul_comm (∑ i ∈ centers B, cellError n 0 H i)]
    exact hCon.trans (mul_le_mul_of_nonneg_left hVari (by norm_num))
  have hCollect :
      8 / (h : ℝ)^2 *
        ((B : ℝ)^2 * ((h : ℝ) * (2*L)) * (12 * (B : ℝ) * (h : ℝ)^2 * L + 4 * (n : ℝ) * K) +
          (B : ℝ)^2 * (3 * (n : ℝ)) * L^2) =
      64 * C * (2 : ℝ)^18 * (B : ℝ)^2 * (n : ℝ) / L^17 +
      192 * (B : ℝ)^3 * (h : ℝ) * L^2 +
      24 * (B : ℝ)^2 * (n : ℝ) * L^2 / (h : ℝ)^2 := by
    dsimp only [K]
    field_simp [hhR.ne', hL0.ne']
    ring
  rw [hCollect] at hCells
  refine hCells.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · calc
      _ ≤ 64 * C * (2 : ℝ)^18 * (L^4)^2 * (n : ℝ) / L^17 := by gcongr
      _ = _ := by change _ = 64 * C * (2 : ℝ)^18 * (n : ℝ) / L^9; field_simp [hL0.ne']
  · calc
      _ ≤ 192 * (L^4)^3 * (h : ℝ) * L^2 := by gcongr
      _ = _ := by change _ = 192 * (h : ℝ) * L^14; ring
  · calc
      _ ≤ 24 * (L^4)^2 * (n : ℝ) * L^2 / (h : ℝ)^2 := by gcongr
      _ = _ := by change _ = 24 * (n : ℝ) * L^10 / (h : ℝ)^2; ring


/-- For the window chosen in the near-skirt argument, the full model error is
o(n), uniformly in the denominator bound and the outer cell width. -/
theorem eventually_scalable_full_cell_error (hAP : IntegerDyadicAP) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B H : ℕ, 1 ≤ B → (B : ℝ) ≤ (log (n : ℝ))^4 →
      let h := ⌊(n : ℝ)^(4/5:ℝ)⌋₊
      6*h*H ≤ n → (∑ i ∈ centers B, cellError n 0 H i) ≤ ε * (n : ℝ) := by
  obtain ⟨C, hC, T, hData⟩ := hAP
  let D := 64 * C * (2 : ℝ)^18
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog9 := (tendsto_pow_atTop (by decide : (9 : ℕ) ≠ 0)).comp hLog
  have hPow8 := (tendsto_rpow_atTop (by norm_num : 0 < (4/5:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPowRatio := (tendsto_rpow_atTop (by norm_num : 0 < (7/40:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let le_log := Goldbach5eaLocalSkirt.GoldbachGRHBudget.eventually_log_pow_le
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually_ge_atTop 2,
    hLog9.eventually_ge_atTop (3*D/ε), hPow8.eventually_ge_atTop (2*(T:ℝ)+2),
    hPowRatio.eventually_ge_atTop 2,
    le_log 4 1 1 (by norm_num) (by norm_num),
    le_log 8 (11/20) (1/2) (by norm_num) (by norm_num),
    le_log 14 (1/5) (ε/576) (by norm_num) (by positivity),
    le_log 10 (8/5) (ε/288) (by norm_num) (by positivity)]
    with n hn hL hL9 hLarge hRatio hLog4 hLog8 hLog14 hLog10
  change (2 : ℝ) ≤ log (n : ℝ) at hL
  change 3 * D / ε ≤ (log (n : ℝ))^9 at hL9
  change 2 * (T : ℝ) + 2 ≤ (n : ℝ)^(4/5:ℝ) at hLarge
  change (2 : ℝ) ≤ (n : ℝ)^(7/40:ℝ) at hRatio
  intro B H hB hBlog h hwidth
  let L := log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 := zero_lt_one.trans_le hnR
  have hL0 : 0 < L := by dsimp [L]; linarith only [hL]
  have hFloor : (n : ℝ)^(4/5:ℝ)/2 ≤ (h : ℝ) := by
    have hf : (n : ℝ)^(4/5:ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    change 2*(T:ℝ)+2 ≤ (n : ℝ)^(4/5:ℝ) at hLarge
    linarith only [hf, hLarge, Nat.cast_nonneg (α := ℝ) T]
  have hhR : (0 : ℝ) < h := (by positivity : 0 < (n : ℝ)^(4/5:ℝ)/2).trans_le hFloor
  have hh : 0 < h := Nat.cast_pos.mp hhR
  have hTh : T ≤ h := by
    exact_mod_cast (show (T : ℝ) ≤ h by linarith only [hFloor, hLarge])
  have hUpper : (h : ℝ) ≤ (n : ℝ)^(4/5:ℝ) := Nat.floor_le (by positivity)
  have hhn : h ≤ n := Nat.cast_le.mp (hUpper.trans
    (Real.rpow_le_self_of_one_le hnR (by norm_num : (4/5:ℝ) ≤ 1)))
  have hBn : B ≤ n := Nat.cast_le.mp (hBlog.trans
    (by simpa only [one_mul, Real.rpow_one] using hLog4))
  have hScale : (n : ℝ)^(5/8:ℝ) ≤ (h : ℝ) := by
    apply le_trans _ hFloor
    have hs : 2 * (n : ℝ)^(5/8:ℝ) ≤ (n : ℝ)^(4/5:ℝ) := by
      calc
        _ ≤ (n : ℝ)^(7/40:ℝ) * (n : ℝ)^(5/8:ℝ) :=
          mul_le_mul_of_nonneg_right hRatio (by positivity)
        _ = _ := by rw [← Real.rpow_add hn0]; congr 1; norm_num
    linarith only [hs]
  have hMod : (B : ℝ)^2 * (n : ℝ)^(1/4:ℝ) ≤ (h : ℝ) := by
    calc
      _ ≤ (L^4)^2 * (n : ℝ)^(1/4:ℝ) := by gcongr
      _ = L^8 * (n : ℝ)^(1/4:ℝ) := by ring
      _ ≤ (1/2:ℝ) * (n : ℝ)^(11/20:ℝ) * (n : ℝ)^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_right hLog8 (by positivity)
      _ = (n : ℝ)^(4/5:ℝ)/2 := by rw [mul_assoc, ← Real.rpow_add hn0,
        show (11/20:ℝ) + 1/4 = 4/5 by norm_num]; ring
      _ ≤ _ := hFloor
  have hMain : D * (n : ℝ) / L^9 ≤ (ε/3) * (n : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < L^9)).mpr
    have hd : D ≤ (ε / 3) * L^9 := by
      have h := (div_le_iff₀ hε).mp (show 3*D/ε ≤ L^9 from hL9)
      linarith only [h]
    calc
      _ ≤ (ε/3) * L^9 * (n : ℝ) := mul_le_mul_of_nonneg_right hd hn0.le
      _ = _ := by ring
  have hEdge : 192 * (h : ℝ) * L^14 ≤ (ε/3) * (n : ℝ) := by
    calc
      _ ≤ 192 * (n : ℝ)^(4/5:ℝ) * ((ε/576) * (n : ℝ)^(1/5:ℝ)) := by gcongr
      _ = 192 * (ε/576) * ((n : ℝ)^(4/5:ℝ) * (n : ℝ)^(1/5:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0, show (4/5:ℝ) + 1/5 = 1 by norm_num,
        Real.rpow_one]; ring
  have hHsq : (n : ℝ)^(8/5:ℝ) ≤ 4 * (h : ℝ)^2 := by
    calc
      _ = ((n : ℝ)^(4/5:ℝ))^2 := by rw [← Real.rpow_two, ← Real.rpow_mul hn0.le]; congr 1; norm_num
      _ = 4 * ((n : ℝ)^(4/5:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr
  have hRemainder : 24 * (n : ℝ) * L^10 / (h : ℝ)^2 ≤ (ε/3) * (n : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hhR)).mpr
    calc
      _ ≤ 24 * (n : ℝ) * ((ε/288) * (n : ℝ)^(8/5:ℝ)) := by gcongr
      _ = (ε/12) * (n : ℝ) * (n : ℝ)^(8/5:ℝ) := by ring
      _ ≤ (ε/12) * (n : ℝ) * (4 * (h : ℝ)^2) := mul_le_mul_of_nonneg_left hHsq (by positivity)
      _ = _ := by ring
  have hTri := scalable_full_cell_error hC.le hData hn hh hhn hTh hB hBn hL hBlog hScale hMod hwidth
  refine hTri.trans ?_
  change D * (n : ℝ) / L^9 + 192 * (h : ℝ) * L^14 +
    24 * (n : ℝ) * L^10 / (h : ℝ)^2 ≤ _
  linarith only [hMain, hEdge, hRemainder]

/-! The prime progression estimate is
`Conjectures.Goldbach.ShortProgressionsMeanTheta` at public revision 751cb05d.
The integer and clipped variance transformations come from LiChenguang6's
PR #3605, reused locally above under the Apache-2.0 license. -/

theorem short_progressions_integer_dyadic : IntegerDyadicAP := by
  apply integer_of_paper
  simpa only [PaperInput, realRow, realError, thetaClass] using
    Conjectures.Goldbach.ShortProgressionsMeanTheta

theorem eventually_scalable_full_cell_error_short_progressions {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B H : ℕ, 1 ≤ B → (B : ℝ) ≤ (log (n : ℝ))^4 →
      let h := ⌊(n : ℝ)^(4/5:ℝ)⌋₊
      6*h*H ≤ n → (∑ i ∈ centers B, cellError n 0 H i) ≤ ε * (n : ℝ) :=
  eventually_scalable_full_cell_error short_progressions_integer_dyadic hε

end GoldbachNearSkirt

end Goldbach5eaScalableSkirtExactCompat

section Goldbach5eaResidueAmplitude

open Finset

namespace GoldbachNearSkirt

def residueAmplitude (S : Finset ℕ) (P : ℕ) (A : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ S with k % P = r, A k

theorem sum_residueAmplitude_mul (S : Finset ℕ) {P : ℕ} (hP : 0 < P)
    (A c : ℕ → ℂ) :
    (∑ r ∈ range P, c r * residueAmplitude S P A r) =
      ∑ k ∈ S, c (k % P) * A k := by
  calc
    _ = ∑ r ∈ range P, ∑ k ∈ S with k % P = r, c (k % P) * A k := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [residueAmplitude, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (g := fun k : ℕ => k % P) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hP)) _

theorem sum_residueAmplitude (S : Finset ℕ) {P : ℕ} (hP : 0 < P) (A : ℕ → ℂ) :
    (∑ r ∈ range P, residueAmplitude S P A r) = ∑ k ∈ S, A k := by
  simpa only [one_mul] using sum_residueAmplitude_mul S hP A (fun _ => 1)

theorem norm_residueAmplitude_le (S : Finset ℕ) (P r : ℕ) (w : ℕ → ℝ) (A : ℕ → ℂ)
    (hA : ∀ k ∈ S, ‖A k‖ ≤ w k) :
    ‖residueAmplitude S P A r‖ ≤ ∑ k ∈ S with k % P = r, w k := by
  unfold residueAmplitude
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun k hk => hA k (Finset.mem_filter.mp hk).1

theorem norm_residueAmplitude_weighted_le (S : Finset ℕ) (P r : ℕ)
    (w : ℕ → ℝ) (phase : ℕ → ℂ)
    (hw : ∀ k ∈ S, 0 ≤ w k) (hp : ∀ k ∈ S, ‖phase k‖ ≤ 1) :
    ‖residueAmplitude S P (fun k => (w k : ℂ) * phase k) r‖ ≤
      ∑ k ∈ S with k % P = r, w k := by
  apply norm_residueAmplitude_le
  intro k hk
  rw [Complex.norm_mul, Complex.norm_of_nonneg (hw k hk)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp k hk) (hw k hk)

end GoldbachNearSkirt

end Goldbach5eaResidueAmplitude

section GoldbachCollarIntegral

open MeasureTheory
open scoped BigOperators

namespace GoldbachCollarIntegral

theorem sum_integral_le {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (radius : ι → ℝ) {ρ K : ℝ} (hρ : 0 ≤ ρ)
    (hRadius : ∀ i ∈ s, 0 ≤ radius i ∧ radius i ≤ ρ)
    (hContinuous : ∀ i ∈ s, Continuous (f i))
    (hNonneg : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ ρ → 0 ≤ f i t)
    (hSum : ∀ t : ℝ, |t| ≤ ρ → ∑ i ∈ s, f i t ≤ K) :
    (∑ i ∈ s, ∫ t in -(radius i)..radius i, f i t) ≤ 2 * ρ * K := by
  have hinterval : -ρ ≤ ρ := by linarith
  have hfint : ∀ i ∈ s, IntervalIntegrable (f i) volume (-ρ) ρ :=
    fun i hi => (hContinuous i hi).intervalIntegrable _ _
  have hsumint : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume (-ρ) ρ :=
    (continuous_finsetSum s hContinuous).intervalIntegrable _ _
  calc
    _ ≤ ∑ i ∈ s, ∫ t in (-ρ)..ρ, f i t := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hri, hir⟩ := hRadius i hi
      have hfi : 0 ≤ᵐ[volume.restrict (Set.Ioc (-ρ) ρ)] f i := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hNonneg i hi t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
      exact intervalIntegral.integral_mono_interval (neg_le_neg hir) (by linarith)
        hir hfi (hfint i hi)
    _ = ∫ t in (-ρ)..ρ, ∑ i ∈ s, f i t :=
      (intervalIntegral.integral_finsetSum hfint).symm
    _ ≤ ∫ _ in (-ρ)..ρ, K := by
      exact intervalIntegral.integral_mono_on hinterval hsumint intervalIntegrable_const
        (fun t ht => hSum t (abs_le.mpr ⟨ht.1, ht.2⟩))
    _ = 2 * ρ * K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

end GoldbachCollarIntegral

end GoldbachCollarIntegral

section Goldbach5eaGridParseval

/-!
The finite Fourier identity and the root-of-unity expression for its phase
come from SaladDay, FiniteMajorPhaseReducedParseval, at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/78b6a7a47e3d586bc64d943ddd77d03010050d145/lean/Conjectures/Goldbach/FiniteMajorPhaseReducedParseval.lean.
-/

open scoped BigOperators
open Conjectures.Goldbach.FiniteMajorPhaseReducedParseval_aux (ph parseval_range)

namespace GoldbachNearSkirt

noncomputable def additivePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem additivePhase_add (x y : ℝ) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem grid_phase_mod {P : ℕ} (hP : 0 < P) (a k : ℕ) :
    ph P a k = ph P a (k % P) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / P)
  have hζ : IsPrimitiveRoot ζ P := Complex.isPrimitiveRoot_exp P hP.ne'
  have phase_power (j r : ℕ) : ph P j r = (ζ ^ r) ^ j := by
    unfold ph
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : ζ ^ k = ζ ^ (k % P) := calc
    _ = ζ ^ (k % P + P * (k / P)) :=
      congrArg (fun m : ℕ => ζ ^ m) (Nat.mod_add_div k P).symm
    _ = _ := by rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  simp only [phase_power, hpow]

noncomputable def exponentialSum (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ s, (w k : ℂ) * additivePhase (k * t)

theorem exponentialSum_grid (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ} (hP : 0 < P)
    (a : ℕ) (β : ℝ) :
    exponentialSum s w ((a : ℝ) / P + β) =
      ∑ r ∈ Finset.range P,
        residueAmplitude s P (fun k => (w k : ℂ) * additivePhase (k * β)) r * ph P a r := by
  simp_rw [mul_comm (_ : ℂ) (ph P a _)]
  rw [sum_residueAmplitude_mul s hP]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (k : ℝ) * ((a : ℝ) / P + β) = k * β + (a : ℝ) * k / P := by ring
  change (w k : ℂ) * additivePhase _ = _
  rw [h, additivePhase_add, ← grid_phase_mod hP]
  change (w k : ℂ) * (additivePhase (k * β) * ph P a k) =
    ph P a k * ((w k : ℂ) * additivePhase (k * β))
  ac_rfl

theorem sum_grid_norm_sq (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ}
    (hP : 0 < P) (β : ℝ) :
    (∑ a ∈ Finset.range P, ‖exponentialSum s w ((a : ℝ) / P + β)‖ ^ 2) =
      (P : ℝ) * ∑ r ∈ Finset.range P,
        ‖residueAmplitude s P (fun k => (w k : ℂ) * additivePhase (k * β)) r‖ ^ 2 := by
  simp_rw [exponentialSum_grid s w hP]
  exact parseval_range P _

theorem sum_grid_norm_sq_le (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ}
    (hP : 0 < P) (hw : ∀ k ∈ s, 0 ≤ w k) (β : ℝ) :
    (∑ a ∈ Finset.range P, ‖exponentialSum s w ((a : ℝ) / P + β)‖ ^ 2) ≤
      (P : ℝ) * ∑ r ∈ Finset.range P, (∑ k ∈ s with k % P = r, w k) ^ 2 := by
  rw [sum_grid_norm_sq s w hP]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P)
  refine Finset.sum_le_sum fun r _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact norm_residueAmplitude_weighted_le s P r w _ hw
    (fun k _ => (norm_additivePhase (k * β)).le)

theorem continuous_norm_sq_exponentialSum (s : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) :
    Continuous (fun β : ℝ => ‖exponentialSum s w (c + β)‖ ^ 2) := by
  unfold exponentialSum additivePhase
  fun_prop

theorem sum_grid_collar_integrals_le (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ}
    (hP : 0 < P) (hw : ∀ k ∈ s, 0 ≤ w k) (radius : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ a ∈ Finset.range P, 0 ≤ radius a ∧ radius a ≤ ρ) :
    (∑ a ∈ Finset.range P,
      ∫ β in -(radius a)..radius a, ‖exponentialSum s w ((a : ℝ) / P + β)‖ ^ 2) ≤
      2 * ρ * ((P : ℝ) * ∑ r ∈ Finset.range P, (∑ k ∈ s with k % P = r, w k) ^ 2) :=
  GoldbachCollarIntegral.sum_integral_le (Finset.range P)
    (fun a β => ‖exponentialSum s w ((a : ℝ) / P + β)‖ ^ 2) radius hρ hr
    (fun a _ => continuous_norm_sq_exponentialSum s w ((a : ℝ) / P))
    (fun _ _ _ _ => sq_nonneg _)
    (fun β _ => sum_grid_norm_sq_le s w hP hw β)


theorem sum_grid_collar_integrals_le_of_residue_bound
    (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ} (hP : 0 < P)
    (hw : ∀ k ∈ s, 0 ≤ w k) (radius : ℕ → ℝ) {ρ K : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ a ∈ Finset.range P, 0 ≤ radius a ∧ radius a ≤ ρ)
    (hK : ∀ r ∈ Finset.range P, (∑ k ∈ s with k % P = r, w k) ≤ K) :
    (∑ a ∈ Finset.range P,
      ∫ β in -(radius a)..radius a, ‖exponentialSum s w ((a : ℝ) / P + β)‖ ^ 2) ≤
      2 * ρ * ((P : ℝ) * (K * ∑ k ∈ s, w k)) := by
  apply (sum_grid_collar_integrals_le s w hP hw radius hρ hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P)
  have htotal : (∑ r ∈ Finset.range P, ∑ k ∈ s with k % P = r, w k) =
      ∑ k ∈ s, w k :=
    Finset.sum_fiberwise_of_maps_to
      (g := fun k : ℕ => k % P) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hP)) _
  rw [← htotal, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr' => ?_
  have hn : 0 ≤ ∑ k ∈ s with k % P = r, w k :=
    Finset.sum_nonneg fun k hk => hw k (Finset.mem_filter.mp hk).1
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hK r hr') hn

end GoldbachNearSkirt

end Goldbach5eaGridParseval

section Goldbach5eaUnitWaveEnergy

/-!
The length-one energy identity uses SaladDay's finite Parseval theorem
in AnalyticLargeSieve, PR #3535 (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

open Finset MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex Ex_add Ex_int continuous_Ex parseval)

namespace GoldbachNearSkirt

noncomputable def unitCoefficientWave (N : ℕ) (t : ℝ) : ℂ :=
  exponentialSum (range (N + 1)) (fun _ => 1) t

noncomputable def moebiusTotientCoefficient (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

theorem unitCoefficientWave_continuous (N : ℕ) : Continuous (unitCoefficientWave N) := by
  unfold unitCoefficientWave exponentialSum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact continuous_Ex.comp (continuous_const.mul continuous_id)

theorem unitCoefficientWave_periodic (N : ℕ) : Function.Periodic (unitCoefficientWave N) 1 := by
  intro t
  unfold unitCoefficientWave exponentialSum
  apply Finset.sum_congr rfl
  intro k _
  change (1 : ℝ) * Ex ((k : ℝ) * (t + 1)) = (1 : ℝ) * Ex ((k : ℝ) * t)
  have hk : Ex (k : ℝ) = 1 := by simpa only [Int.cast_natCast] using Ex_int (k : ℤ)
  rw [mul_add, mul_one, Ex_add, hk, mul_one]

theorem unitCoefficientWave_period_energy (N : ℕ) (z : ℂ) (a : ℝ) :
    (∫ t in a..(a + 1), ‖z * unitCoefficientWave N t‖ ^ 2) =
      ((N : ℝ) + 1) * ‖z‖ ^ 2 := by
  have heq (t : ℝ) :
      z * unitCoefficientWave N t = ∑ k ∈ range (N + 1), z * Ex ((k : ℝ) * t) := by
    simp [unitCoefficientWave, exponentialSum, additivePhase, Ex, Finset.mul_sum]
  simp only [heq]
  rw [parseval (range (N + 1)) (fun _ => z) a]
  simp

/-- Any translated interval of length at most one is controlled by the
one-period energy, including intervals straddling an integer. -/
theorem unitCoefficientWave_interval_energy_le (N : ℕ) (z : ℂ) {a b : ℝ}
    (hab : a ≤ b) (hlen : b ≤ a + 1) :
    (∫ t in a..b, ‖z * unitCoefficientWave N t‖ ^ 2) ≤
      ((N : ℝ) + 1) * ‖z‖ ^ 2 := by
  have hc : Continuous (fun t => ‖z * unitCoefficientWave N t‖ ^ 2) :=
    (continuous_const.mul (unitCoefficientWave_continuous N)).norm.pow 2
  exact (intervalIntegral.integral_mono_interval le_rfl hab hlen
    (ae_of_all _ fun t => sq_nonneg ‖z * unitCoefficientWave N t‖)
    (hc.intervalIntegrable _ _)).trans_eq (unitCoefficientWave_period_energy N z a)

theorem unitCoefficientWave_collar_energy_le (N : ℕ) (z : ℂ) (c r : ℝ)
    (hr : 0 ≤ r) (hlen : 2 * r ≤ 1) :
    (∫ β in (-r)..r, ‖z * unitCoefficientWave N (c + β)‖ ^ 2) ≤
      ((N : ℝ) + 1) * ‖z‖ ^ 2 := by
  rw [intervalIntegral.integral_comp_add_left
    (fun t => ‖z * unitCoefficientWave N t‖ ^ 2) c]
  exact unitCoefficientWave_interval_energy_le N z (by linarith) (by linarith)

theorem unitCoefficientWave_wrap_energy (N : ℕ) (z : ℂ) (r : ℝ) :
    (∫ β in (0 : ℝ)..r, ‖z * unitCoefficientWave N β‖ ^ 2) +
      (∫ β in (1 - r)..(1 : ℝ), ‖z * unitCoefficientWave N β‖ ^ 2) =
      ∫ β in (-r)..r, ‖z * unitCoefficientWave N β‖ ^ 2 := by
  let f (t : ℝ) := ‖z * unitCoefficientWave N t‖ ^ 2
  have hf : Continuous f :=
    (continuous_const.mul (unitCoefficientWave_continuous N)).norm.pow 2
  have htrans : (∫ t in (-r)..(0 : ℝ), f t) = ∫ t in (1 - r)..(1 : ℝ), f t := by
    calc
      _ = ∫ t in (-r)..(0 : ℝ), f (t + 1) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp [f]
        rw [unitCoefficientWave_periodic N t]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right f 1, zero_add]
        rw [show -r + 1 = 1 - r by ring]
  change (∫ β in (0 : ℝ)..r, f β) + (∫ β in (1 - r)..(1 : ℝ), f β) = _
  rw [← htrans, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private theorem norm_moebiusTotientCoefficient_le (q : ℕ) :
    ‖moebiusTotientCoefficient q‖ ≤ 1 / (q.totient : ℝ) := by
  rw [moebiusTotientCoefficient, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q.totient)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

theorem moebius_unit_wave_collar_energy_le (N q : ℕ) (c r : ℝ)
    (hr : 0 ≤ r) (hlen : 2 * r ≤ 1) :
    (∫ β in (-r)..r,
      ‖moebiusTotientCoefficient q * unitCoefficientWave N (c + β)‖ ^ 2) ≤
      ((N : ℝ) + 1) * (1 / (q.totient : ℝ)) ^ 2 := by
  apply (unitCoefficientWave_collar_energy_le N (moebiusTotientCoefficient q) c r hr hlen).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_moebiusTotientCoefficient_le q) 2) (by positivity)

private theorem card_reduced_numerators (q : ℕ) :
    ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter]
  exact and_congr Iff.rfl Nat.coprime_comm

/-- Bound a finite family of reduced-centre collar energies by summing
one reciprocal-totient weight per denominator. The centre coordinate is
measured relative to its reduced rational, so the model uses just β. -/
theorem sum_reduced_moebius_collar_energy_le (N : ℕ) (D : Finset ℕ)
    (T : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℝ)
    (hD : ∀ q ∈ D, 0 < q)
    (hT : ∀ z ∈ T, z.1 ∈ D ∧ z.2 < z.1 ∧ z.2.Coprime z.1)
    (hr : ∀ z ∈ T, 0 ≤ r z ∧ 2 * r z ≤ 1) :
    (∑ z ∈ T, ∫ β in -(r z)..r z,
      ‖moebiusTotientCoefficient z.1 * unitCoefficientWave N β‖ ^ 2) ≤
      ∑ q ∈ D, ((N : ℝ) + 1) / q.totient := by
  classical
  let f (z : ℕ × ℕ) := ∫ β in -(r z)..r z,
    ‖moebiusTotientCoefficient z.1 * unitCoefficientWave N β‖ ^ 2
  change (∑ z ∈ T, f z) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun z hz => (hT z hz).1) f]
  refine Finset.sum_le_sum fun q hq => ?_
  let S := T.filter (fun z => z.1 = q)
  change (∑ z ∈ S, f z) ≤ _
  have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
    intro z hz z' hz' heq
    have hz₁ := (Finset.mem_filter.mp (show z ∈ S from hz)).2
    have hz₂ := (Finset.mem_filter.mp (show z' ∈ S from hz')).2
    exact Prod.ext (hz₁.trans hz₂.symm) heq
  have hsub : S.image Prod.snd ⊆ (range q).filter (fun a => a.Coprime q) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hzT, hzq⟩ := Finset.mem_filter.mp (show z ∈ S from hz)
    obtain ⟨_, hlt, hcop⟩ := hT z hzT
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hzq ▸ hlt), hzq ▸ hcop⟩
  have hcard : S.card ≤ q.totient := by
    rw [← Finset.card_image_of_injOn hinj, ← card_reduced_numerators q]
    exact Finset.card_le_card hsub
  have hcardR : (S.card : ℝ) ≤ q.totient := by exact_mod_cast hcard
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (hD q hq)
  calc
    _ ≤ ∑ _z ∈ S, ((N : ℝ) + 1) * (1 / (q.totient : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hzT, hzq⟩ := Finset.mem_filter.mp (show z ∈ S from hz)
      have h := moebius_unit_wave_collar_energy_le N z.1 0 (r z) (hr z hzT).1 (hr z hzT).2
      simpa only [f, zero_add, hzq] using h
    _ = (S.card : ℝ) * (((N : ℝ) + 1) * (1 / (q.totient : ℝ)) ^ 2) := by
      simp [nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) * (((N : ℝ) + 1) * (1 / (q.totient : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = _ := by field_simp [hφ.ne']

end GoldbachNearSkirt

end Goldbach5eaUnitWaveEnergy

section Goldbach5eaLowModelMass

open Finset MeasureTheory
open scoped Interval
open Goldbach5eaLocalSkirt.GoldbachGRHArcs (centers mem_centers cell center radius)
open Goldbach5eaLocalSkirt.GoldbachGRHArcTransport (cell_integral_interior cell_integral_endpoints)
open Goldbach5eaLocalSkirt.GoldbachGRHKernel (kernel kernel_eq_sum)
open Goldbach5eaLocalSkirt.GoldbachGRHModel (model)

namespace GoldbachNearSkirt

/-- Reduced centres on the closed unit interval whose denominators divide P. -/
def lowDivisorCenters (P B : ℕ) : Finset (ℕ × ℕ) :=
  (centers B).filter (fun i => i.1 ∣ P)

private theorem kernel_eq_unit_wave (N : ℕ) (t : ℝ) : kernel N t = unitCoefficientWave N t := by
  simp only [kernel_eq_sum, unitCoefficientWave, exponentialSum,
    Goldbach5eaLocalSkirt.GoldbachFourthMoment.phase, additivePhase, Complex.ofReal_one, one_mul]

private theorem model_as_unit_wave (N : ℕ) (i : ℕ × ℕ) (t : ℝ) :
    model N i t = moebiusTotientCoefficient i.1 * unitCoefficientWave N (t - center i) := by
  rw [model, kernel_eq_unit_wave]
  rfl

private theorem radius_full_energy_le {N H q : ℕ} (hH : 2*H ≤ N) (hq : 0 < q) :
    (∫ β in -(radius N H q)..radius N H q,
      ‖moebiusTotientCoefficient q * unitCoefficientWave N β‖^2) ≤
      ((N : ℝ) + 1) * (1 / (q.totient : ℝ))^2 := by
  have hr : 0 ≤ radius N H q := by unfold radius; positivity
  have hlen : 2 * radius N H q ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [radius]
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [radius, ← mul_div_assoc]
    apply (div_le_one (mul_pos (zero_lt_one.trans_le hqR) hN0)).mpr
    exact (show (2 : ℝ) * H ≤ N from by exact_mod_cast hH).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqR hN0.le)
  simpa only [zero_add] using
    moebius_unit_wave_collar_energy_le N q 0 (radius N H q) hr hlen

private theorem cell_unit_model_interior_le {N H q a : ℕ}
    (hH : 2*H ≤ N) (hq : 2 ≤ q) (ha : a ≤ q) (hcop : a.Coprime q) :
    (∫ t in cell N 0 H (q,a), ‖model N (q,a) t‖^2) ≤
      ((N : ℝ) + 1) * (1 / (q.totient : ℝ))^2 := by
  simp_rw [model_as_unit_wave]
  let F := fun β => ‖moebiusTotientCoefficient q * unitCoefficientWave N β‖^2
  have hc : Continuous F := (continuous_const.mul (unitCoefficientWave_continuous N)).norm.pow 2
  change (∫ t in cell N 0 H (q,a), F (t - center (q,a))) ≤ _
  rw [cell_integral_interior (Nat.zero_le H) (show H ≤ N by omega) hq ha hcop F hc]
  simpa only [ite_false, show ¬ q ≤ 0 by omega, sub_zero] using
    radius_full_energy_le hH (show 0 < q by omega)

private theorem cell_unit_model_endpoints_le {N H : ℕ} (hH : 2*H ≤ N) :
    (∫ t in cell N 0 H (1,0), ‖model N (1,0) t‖^2) +
      (∫ t in cell N 0 H (1,1), ‖model N (1,1) t‖^2) ≤ (N : ℝ) + 1 := by
  simp_rw [model_as_unit_wave]
  let F := fun β => ‖moebiusTotientCoefficient 1 * unitCoefficientWave N β‖^2
  have hc : Continuous F := (continuous_const.mul (unitCoefficientWave_continuous N)).norm.pow 2
  change ((∫ t in cell N 0 H (1,0), F (t - center (1,0))) +
    (∫ t in cell N 0 H (1,1), F (t - center (1,1)))) ≤ _
  rw [cell_integral_endpoints (Nat.zero_le H) (show H ≤ N by omega) F hc]
  simpa [F] using radius_full_energy_le hH (q := 1) (by decide)

private theorem sum_numerator_model_le {N H q : ℕ} (hH : 2*H ≤ N) (hq : 1 ≤ q) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      ∫ t in cell N 0 H (q,a), ‖model N (q,a) t‖^2) ≤ ((N : ℝ) + 1) / q.totient := by
  classical
  rcases eq_or_lt_of_le hq with hq1 | hq2
  · subst q
    have hpair : (range (1+1)).filter (fun a => a.Coprime 1) = {0,1} := by decide
    rw [hpair, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simpa using cell_unit_model_endpoints_le (N := N) (H := H) hH
  · let A := (range (q+1)).filter (fun a => a.Coprime q)
    have hAr : A = (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [A, mem_filter, mem_range]
      refine ⟨fun ⟨ha, hc⟩ => ⟨?_, hc⟩, fun ⟨ha, hc⟩ => ⟨by omega, hc⟩⟩
      by_contra hn
      have he : a = q := by omega
      subst a
      have h1 : q = 1 := by simpa [Nat.Coprime] using hc
      omega
    have hcard : A.card = q.totient := by
      rw [hAr, Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [mem_filter]
      exact and_congr Iff.rfl Nat.coprime_comm
    have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    change (∑ a ∈ A, ∫ t in cell N 0 H (q,a), ‖model N (q,a) t‖^2) ≤ _
    calc
      _ ≤ ∑ _a ∈ A, ((N : ℝ) + 1) * (1 / (q.totient : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨ha, hc⟩ := mem_filter.mp ha
        exact cell_unit_model_interior_le hH (by omega) (by
          have hh := mem_range.mp ha
          omega) hc
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, hcard]
        field_simp [hφ.ne']

theorem sum_full_cell_model_energy_le {N H P B : ℕ} (hH : 2*H ≤ N) (hP : 0 < P) :
    (∑ i ∈ lowDivisorCenters P B, ∫ t in cell N 0 H i, ‖model N i t‖^2) ≤
      ∑ q ∈ P.divisors.filter (fun q => q ≤ B), ((N : ℝ) + 1) / q.totient := by
  classical
  let T := lowDivisorCenters P B
  let D := P.divisors.filter (fun q => q ≤ B)
  let F (i : ℕ × ℕ) := ∫ t in cell N 0 H i, ‖model N i t‖^2
  change ∑ i ∈ T, F i ≤ ∑ q ∈ D, _
  have hmaps (i) (hi : i ∈ T) : i.1 ∈ D := by
    obtain ⟨hi, hdvd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hP.ne'⟩, (mem_centers.mp hi).2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqd, hqB⟩ := mem_filter.mp hq
  have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hqd) hP
  let A := (range (q+1)).filter (fun a => a.Coprime q)
  have hfiber : T.filter (fun i => i.1 = q) = A.map ⟨fun a => (q,a), Prod.mk_right_injective q⟩ := by
    ext i
    rcases i with ⟨b,a⟩
    simp only [T, lowDivisorCenters, mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_centers, mem_range, A, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, _, ha, hc⟩, _⟩, rfl⟩
      exact ⟨a, ⟨by omega, hc⟩, rfl, rfl⟩
    · rintro ⟨c, ⟨hc, hcop⟩, rfl, rfl⟩
      exact ⟨⟨⟨hq1,hqB,by omega,hcop⟩, Nat.dvd_of_mem_divisors hqd⟩, rfl⟩
  rw [hfiber, Finset.sum_map]
  exact sum_numerator_model_le hH hq1

end GoldbachNearSkirt

end Goldbach5eaLowModelMass

section Goldbach5eaAsymptoticContourGap

open Filter Goldbach GoldbachTwistedMellin OAI.Vg

namespace GoldbachNearSkirt

private theorem eventually_log_mul_le_small_power (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log (c * L) ≤ L ^ (1 / 10 : ℝ) := by
  have ho := (isLittleO_log_rpow_atTop (r := (1 / 10 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hg := (tendsto_rpow_atTop (y := (1 / 10 : ℝ)) (by norm_num)).eventually
    (eventually_ge_atTop (2 * Real.log c))
  filter_upwards [eventually_ge_atTop (1 : ℝ), ho, hg] with L hL hl hC
  have hL0 : 0 < L := by linarith
  rw [Real.log_mul hc.ne' hL0.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hL), abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hl
  linarith

theorem contour_log_le_logScale {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) :
    V96 (2 * (heightCut X + 1)) ≤ 530 * Real.log X := by
  have hpow : 1 ≤ X ^ (8 : ℕ) := one_le_pow₀ hX
  have h577 : |2 * (heightCut X + 1)| + 3 ≤ 517 * X ^ (8 : ℕ) := by
    have ht : 0 ≤ heightCut X := by unfold heightCut; positivity
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (heightCut X + 1))]
    unfold heightCut
    rw [mul_pow]
    norm_num
    linarith
  calc
    _ ≤ Real.log (517 * X ^ (8 : ℕ)) := Real.log_le_log (by positivity) h577
    _ = Real.log 517 + 8 * Real.log X := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 517 by norm_num)]

/-- Uniform reduction of the rectangular gap to a power of log X. -/
theorem eventually_contour_gap_of_small_log_modulus {c d B A : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hB : 2 ≤ B) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 0 < q → Real.log (q : ℝ) ≤ A * Real.log X ^ (1 / 10 : ℝ) →
        let H := heightCut X + 1
        δ * (Real.log X) ^ (-(23 / 30 : ℝ)) ≤
          min (c * V36 (2 * H) / Vcw q (2 * H))
            (min d (c / Real.log (2 * (q : ℝ) * B))) := by
  let δ := min (c * (530 : ℝ) ^ (-(2/3 : ℝ)) / (A+2)) (min d (c/(A+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  have hlogmul := Real.tendsto_log_atTop.eventually
    (eventually_log_mul_le_small_power 530 (by norm_num))
  have hlogB := ((tendsto_rpow_atTop (y := (1 / 10 : ℝ)) (by norm_num)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (Real.log (2 * B)))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), hlogmul, hlogB]
    with X hX hL hlogBnd hconst
  intro q hq hqL
  let L := Real.log X
  let H := heightCut X + 1
  change Real.log (2 * B) ≤ L ^ (1 / 10 : ℝ) at hconst
  have hL0 : 0 < L := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hV1 : 1 ≤ V96 (2 * H) := by
    unfold V96
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three, abs_nonneg (2 * H)]
  have hV0 : 0 < V96 (2 * H) := zero_lt_one.trans_le hV1
  have hV := contour_log_le_logScale hX hL
  have hLpower : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hD0 : 0 < Vcw q (2 * H) := by
    unfold Vcw
    linarith [Real.log_nonneg hq1, Real.log_nonneg hV1]
  have hD : Vcw q (2 * H) ≤ (A+2) * L ^ (1 / 10 : ℝ) := by
    unfold Vcw
    have hl := (Real.log_le_log hV0 hV).trans hlogBnd
    linarith only [hqL, hl, hLpower, show (A + 2) * L ^ (1 / 10 : ℝ) =
      A * L ^ (1 / 10 : ℝ) + 2 * L ^ (1 / 10 : ℝ) by ring]
  have hm : L ^ (-(23 / 30 : ℝ)) * L ^ (1 / 10 : ℝ) = L ^ (-(2/3 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hneg : L ^ (-(23 / 30 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  apply le_min
  · have hb : δ * (A+2) ≤ c * (530 : ℝ) ^ (-(2/3 : ℝ)) :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    have hnum : (530 * L) ^ (-(2/3 : ℝ)) ≤ V36 (2 * H) :=
      Real.rpow_le_rpow_of_nonpos hV0 hV (by norm_num)
    apply (le_div_iff₀ hD0).mpr
    calc
      δ * L ^ (-(23 / 30 : ℝ)) * Vcw q (2 * H) ≤
          δ * L ^ (-(23 / 30 : ℝ)) * ((A+2) * L ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = δ * (A+2) * L ^ (-(2/3 : ℝ)) := by rw [← hm]; ring
      _ ≤ (c * (530 : ℝ) ^ (-(2/3 : ℝ))) * L ^ (-(2/3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = c * (530 * L) ^ (-(2/3 : ℝ)) := by rw [Real.mul_rpow (by norm_num) hL0.le]; ring
      _ ≤ c * V36 (2 * H) := mul_le_mul_of_nonneg_left hnum hc.le
  · apply le_min
    · have hh : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_of_le_one_right hδ.le hneg).trans hh
    · have hlogPos : 0 < Real.log (2 * (q : ℝ) * B) := by
        apply Real.log_pos
        have : 4 ≤ 2 * (q : ℝ) * B := by
          calc
            _ = 2 * (1 : ℝ) * 2 := by norm_num
            _ ≤ _ := by gcongr
        linarith
      have hLog : Real.log (2 * (q : ℝ) * B) ≤ (A+1) * L ^ (1 / 10 : ℝ) := by
        rw [show 2 * (q : ℝ) * B = (q : ℝ) * (2 * B) by ring,
          Real.log_mul hq0.ne' (by positivity)]
        linarith only [hqL, hconst, show (A + 1) * L ^ (1 / 10 : ℝ) =
          A * L ^ (1 / 10 : ℝ) + L ^ (1 / 10 : ℝ) by ring]
      have hb : δ * (A+1) ≤ c := (le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans (min_le_right _ _))
      have hneg' : L ^ (-(2/3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
      apply (le_div_iff₀ hlogPos).mpr
      calc
        δ * L ^ (-(23 / 30 : ℝ)) * Real.log (2 * (q : ℝ) * B) ≤
            δ * L ^ (-(23 / 30 : ℝ)) * ((A+1) * L ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLog (by positivity)
        _ = δ * (A+1) * L ^ (-(2/3 : ℝ)) := by rw [← hm]; ring
        _ ≤ δ * (A+1) := mul_le_of_le_one_right (by positivity) hneg'
        _ ≤ c := hb

end GoldbachNearSkirt

end Goldbach5eaAsymptoticContourGap

section Goldbach5eaLogErrorAbsorption

open Filter

namespace GoldbachNearSkirt

theorem eventually_log_error_absorption {A D δ P : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hP : 0 ≤ P) :
    ∀ᶠ L : ℝ in atTop,
      D * L ^ P * Real.exp (A * L ^ (1 / 10 : ℝ)) *
        Real.exp (-δ * L ^ (7 / 30 : ℝ)) ≤ 1 := by
  have hAev := (tendsto_rpow_atTop (y := (2 / 15 : ℝ)) (by norm_num)).eventually
    (eventually_ge_atTop (A / (δ / 3)))
  have hDev := (tendsto_rpow_atTop (y := (7 / 30 : ℝ)) (by norm_num)).eventually
    (eventually_ge_atTop (Real.log D / (δ / 3)))
  have hPev := (isLittleO_log_rpow_atTop (r := (7 / 30 : ℝ)) (by norm_num)).bound
    (show 0 < (δ / 3) / (P + 1) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hAev, hDev, hPev] with L hL hdA hdD hdP
  have hL0 : 0 < L := by linarith
  have hsmall : A * L ^ (1 / 10 : ℝ) ≤ δ / 3 * L ^ (7 / 30 : ℝ) := by
    have h := (div_le_iff₀ (show 0 < δ / 3 by positivity)).mp hdA
    calc
      _ ≤ ((L ^ (2 / 15 : ℝ)) * (δ / 3)) * L ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [show L ^ (2 / 15 : ℝ) * (δ / 3) * L ^ (1 / 10 : ℝ) =
          (δ / 3) * (L ^ (2 / 15 : ℝ) * L ^ (1 / 10 : ℝ)) by ring,
          ← Real.rpow_add hL0]
        norm_num
  have hConst : Real.log D ≤ δ / 3 * L ^ (7 / 30 : ℝ) := by
    have h := (div_le_iff₀ (show 0 < δ / 3 by positivity)).mp hdD
    simpa only [mul_comm] using h
  have hLog : P * Real.log L ≤ δ / 3 * L ^ (7 / 30 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hdP
    have h := (le_div_iff₀ (show 0 < P + 1 by positivity)).mp
      (show Real.log L ≤ ((δ / 3) * L ^ (7 / 30 : ℝ)) / (P + 1) by
        convert hdP using 1
        ring)
    linarith only [h, Real.log_nonneg hL,
      show Real.log L * (P + 1) = P * Real.log L + Real.log L by ring]
  have htotal : Real.log D + Real.log L * P + A * L ^ (1 / 10 : ℝ) -
      δ * L ^ (7 / 30 : ℝ) ≤ 0 := by
    linarith only [hsmall, hConst, hLog, mul_comm (Real.log L) P,
      show δ / 3 * L ^ (7 / 30 : ℝ) = (δ * L ^ (7 / 30 : ℝ)) / 3 by ring]
  conv_lhs =>
    rw [← Real.exp_log hD, Real.rpow_def_of_pos hL0,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [htotal])).trans_eq Real.exp_zero

theorem eventually_rpow_le_stretched_exp {k δ : ℝ} (hk : k < 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      X ^ k ≤ X * Real.exp (-δ * Real.log X ^ (7 / 30 : ℝ)) := by
  have h := ((tendsto_rpow_atTop (y := (23 / 30 : ℝ)) (by norm_num)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop (δ / (1 - k)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with X hX hδX
  have hL := Real.log_pos hX
  change δ / (1 - k) ≤ Real.log X ^ (23 / 30 : ℝ) at hδX
  have hprod := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sub_pos.mpr hk)).mp hδX)
    (Real.rpow_nonneg hL.le (7 / 30 : ℝ))
  have hpow : Real.log X ^ (23 / 30 : ℝ) * Real.log X ^ (7 / 30 : ℝ) = Real.log X := by
    rw [← Real.rpow_add hL]
    norm_num
  have hdiff : δ * Real.log X ^ (7 / 30 : ℝ) ≤ (1 - k) * Real.log X := by
    calc
      _ ≤ Real.log X ^ (23 / 30 : ℝ) * (1 - k) * Real.log X ^ (7 / 30 : ℝ) := hprod
      _ = (1 - k) * (Real.log X ^ (23 / 30 : ℝ) * Real.log X ^ (7 / 30 : ℝ)) := by ring
      _ = _ := congrArg (fun v : ℝ => (1 - k) * v) hpow
  have hx : 0 < X := zero_lt_one.trans hX
  calc
    X ^ k = Real.exp (Real.log X * k) := Real.rpow_def_of_pos hx k
    _ ≤ Real.exp (Real.log X + -δ * Real.log X ^ (7 / 30 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hdiff, show (1-k) * Real.log X = Real.log X - Real.log X * k by ring]
    _ = _ := by rw [Real.exp_add, Real.exp_log hx]

end GoldbachNearSkirt

end Goldbach5eaLogErrorAbsorption

section Goldbach5eaLogZeroGapPower

namespace GoldbachNearSkirt

/-- Conversion of the zero-gap exponent into the error factor. -/
theorem rpow_le_of_log_zero_gap {X V c : ℝ} (hX : 1 < X)
    (hV : V ≤ 1 - c * (Real.log X) ^ (-(23 / 30 : ℝ))) :
    X ^ V ≤ X * Real.exp (-c * (Real.log X) ^ (7 / 30 : ℝ)) := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  apply (Real.rpow_le_rpow_of_exponent_le hX.le hV).trans
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hX)]
  have hmul : Real.log X * (Real.log X) ^ (-(23 / 30 : ℝ)) =
      (Real.log X) ^ (7 / 30 : ℝ) := by
    calc
      _ = (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (-(23 / 30 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hlog]; norm_num
  rw [show Real.log X * (1 - c * (Real.log X) ^ (-(23 / 30 : ℝ))) =
    Real.log X + -c * (Real.log X) ^ (7 / 30 : ℝ) by rw [← hmul]; ring,
    Real.exp_add, Real.exp_log (zero_lt_one.trans hX)]

end GoldbachNearSkirt

end Goldbach5eaLogZeroGapPower

section Goldbach5eaUniformPrimeInterval

open Filter Goldbach GoldbachTwistedMellin OAI.Vg

namespace GoldbachNearSkirt

private theorem interval_contour_budget {A X : ℝ} (hA : 0 < A) (hX : 1 ≤ X)
    (hL : 1 ≤ Real.log X) {q : ℕ} (hq : 0 < q)
    (hqL : Real.log (q : ℝ) ≤ A * Real.log X ^ (1 / 10 : ℝ)) :
    let H := heightCut X + 1
    let M := (A + 535) * Real.log X
    0 ≤ logBudget q X ∧ logBudget q X ≤ M ∧
    0 ≤ 2 + Real.log (heightCut X) ∧ 2 + Real.log (heightCut X) ≤ M ∧
    0 ≤ logHeight q H ∧ logHeight q H ≤ M ∧
    0 ≤ 2 + Real.log H ∧ 2 + Real.log H ≤ M := by
  let H := heightCut X + 1
  let L := Real.log X
  let M := (A + 535) * L
  let : NeZero q := ⟨hq.ne'⟩
  have hH : 1 ≤ H := by dsimp only [H]; linarith [heightCut_ge hX]
  have hT : 1 ≤ heightCut X := by linarith [heightCut_ge hX]
  have hH0 : 0 ≤ H := by linarith
  have hT0 : 0 ≤ heightCut X := by linarith
  have hlog (x : ℝ) (hx : 0 < x) (hx' : x ≤ 2 + H) : Real.log x ≤ 530 * L := by
    have hm : Real.log x ≤ V96 (2 * H) := by
      unfold V96
      apply Real.log_le_log hx
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * H)]
      linarith
    exact hm.trans (contour_log_le_logScale hX hL)
  have hlogT := hlog (heightCut X) (by linarith) (by dsimp [H]; linarith)
  have hlogH := hlog H (by linarith) (by linarith)
  have hlog2H := hlog (2 + H) (by linarith) le_rfl
  have hlogq : Real.log (q : ℝ) ≤ A * L := by
    refine hqL.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogHeight : logHeight q H ≤ (A+531) * L := by
    unfold logHeight
    rw [abs_of_nonneg hH0, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hq0.ne']
    nlinarith only [hlog2, hlogq, hlog2H, hL]
  have hbudget : logBudget q X ≤ 1 + logHeight q H := by
    unfold logBudget
    apply add_le_add le_rfl
    apply logHeight_mono_abs q
    rw [abs_of_nonneg hT0, abs_of_nonneg hH0]
    dsimp only [H]
    linarith
  have hLB := logHeight_ge_one q H
  have hLT := logHeight_ge_one q (heightCut X)
  exact ⟨by unfold logBudget; linarith, by nlinarith only [hlogHeight,hbudget,hL],
    by linarith [Real.log_nonneg hT], by nlinarith only [hA,hL,hlogT],
    by linarith, by nlinarith only [hlogHeight,hL],
    by linarith [Real.log_nonneg hH], by nlinarith only [hA,hL,hlogH]⟩

private theorem prime_power_error_le {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    {b : ℕ} (hb : 1 ≤ (b : ℝ)) (hbX : (b : ℝ) ≤ 2 * X) :
    2 * Real.sqrt b * Real.log b ≤ 8 * X ^ (101 / 200 : ℝ) * Real.log X := by
  have hs : Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hbX).trans
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)])
      (Real.sqrt_nonneg X)
  have hs' : Real.sqrt X ≤ X ^ (101 / 200 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hl : Real.log (b : ℝ) ≤ 2 * Real.log X := by
    apply (Real.log_le_log (by linarith : (0 : ℝ) < b) hbX).trans
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * (2 * X ^ (101 / 200 : ℝ)) * (2 * Real.log X) := by
      apply mul_le_mul _ hl (Real.log_nonneg hb) (by positivity)
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hs' (by norm_num)))
        (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
/-- An arbitrary logarithmic saving, relative to the progression main scale,
uniform for the subexponential range needed by the growing primorialThrough. -/
theorem eventually_prime_log_interval_error_small_log_modulus {A J : ℝ}
    (hA : 0 < A) (hJ : 0 ≤ J) :
    ∀ᶠ X : ℝ in atTop, ∀ q r a b : ℕ, 0 < q → r < q → r.Coprime q →
      Real.log (q : ℝ) ≤ A * Real.log X ^ (1 / 10 : ℝ) →
      X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X →
      |(∑ k ∈ Finset.Ioc a b with k % q = r, if k.Prime then Real.log (k : ℝ) else 0) -
        ((b : ℝ) - a) / q.totient| ≤ X / ((q.totient : ℝ) * Real.log X ^ J) := by
  obtain ⟨C, K, c, d, B, hC, hK, hc, hd, hB, error⟩ :=
    prime_log_interval_error_in_rectangular_height
  obtain ⟨δ, hδ, gap⟩ := eventually_contour_gap_of_small_log_modulus hc hd hB hA
  let M := A + 535
  let D := C * M^3 + K * M^2 + 8
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hAbs := Real.tendsto_log_atTop.eventually
    (eventually_log_error_absorption (A := A) (P := J+3) hD hδ (by positivity))
  have hSmall := eventually_rpow_le_stretched_exp (k := (101 / 200 : ℝ)) (by norm_num) hδ
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), gap, hAbs, hSmall]
    with X hXB hX hL hgap habs hsmall
  intro q r a b hq hr hcop hqL ha hab hb
  let L := Real.log X
  let H := heightCut X + 1
  let g := min (c * V36 (2 * H) / Vcw q (2 * H))
    (min d (c / Real.log (2 * (q : ℝ) * B)))
  let V := min 1 (1 - g)
  let ε := Real.exp (-δ * L ^ (7 / 30 : ℝ))
  let F := X * ε
  have hL0 : 0 < L := by linarith
  have hF : 0 ≤ F := by dsimp [F, ε]; positivity
  have hH : B ≤ H := by dsimp only [H]; linarith [heightCut_ge hX.le]
  have hV : V ≤ 1 - δ * L ^ (-(23 / 30 : ℝ)) :=
    (min_le_right _ _).trans (sub_le_sub_left (hgap q hq hqL) 1)
  have hPow : X ^ V ≤ F := rpow_le_of_log_zero_gap hX hV
  have hBase : X ^ (101 / 200 : ℝ) ≤ F := hsmall
  obtain ⟨hB0, hB1, hT0, hT1, hH0, hH1, hY0, hY1⟩ :=
    interval_contour_budget hA hX.le hL hq hqL
  have hFirst :
      C * X ^ (1 / 2 + 2 * (1 / 400 : ℝ)) * (logBudget q X) ^ 2 *
          (2 + Real.log (heightCut X)) ≤ C * M^3 * F * L^3 := by
    have he : (1 / 2 + 2 * (1 / 400 : ℝ)) = 101 / 200 := by norm_num
    rw [he]
    calc
      _ ≤ C * F * (M * L) ^ 2 * (M * L) := by gcongr
      _ = _ := by ring
  have hL23 : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  have hL13 : L ≤ L^3 := by simpa using (pow_le_pow_right₀ hL (by decide : 1 ≤ 3))
  have hSecond : K * X^V * logHeight q H * (2 + Real.log H) ≤ K * M^2 * F * L^3 := by
    calc
      _ ≤ K * F * (M * L) * (M * L) := by gcongr
      _ = K * M^2 * F * L^2 := by ring
      _ ≤ _ := by gcongr
  have hb1 : 1 ≤ (b : ℝ) := by linarith
  have hThird : 2 * Real.sqrt b * Real.log b ≤ 8 * F * L^3 := by
    apply (prime_power_error_le hX.le hL hb1 (by linarith)).trans
    gcongr
  have hscaled :
      D * F * L^3 * ((q.totient : ℝ) * L^J) ≤ X := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have ht : (q.totient : ℝ) ≤ Real.exp (A * L ^ (1 / 10 : ℝ)) := by
      calc
        _ ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
        _ = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hq0).symm
        _ ≤ _ := Real.exp_le_exp.mpr hqL
    have hLjoin : L^3 * L^J = L ^ (J + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
      norm_num [add_comm]
    calc
      _ ≤ D * F * L^3 * (Real.exp (A * L ^ (1 / 10 : ℝ)) * L^J) := by gcongr
      _ = X * (D * L ^ (J+3) * Real.exp (A * L ^ (1 / 10 : ℝ)) * ε) := by
        rw [← hLjoin]
        dsimp only [F]
        ring
      _ ≤ X * 1 := mul_le_mul_of_nonneg_left habs (by linarith)
      _ = _ := mul_one _
  have ht0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (error q r a b X hq hr hcop hX.le ha hab hb hH).trans
  have hsum := add_le_add (add_le_add hFirst hSecond) hThird
  apply hsum.trans
  calc
    _ = D * F * L^3 := by dsimp [D]; ring
    _ ≤ _ := (le_div_iff₀ (mul_pos ht0 (Real.rpow_pos_of_pos hL0 _))).mpr hscaled

end GoldbachNearSkirt

end Goldbach5eaUniformPrimeInterval

section Goldbach5eaCentralPrimeIntervals

open Filter

namespace GoldbachNearSkirt

set_option maxHeartbeats 750000 in
/-- Every sufficiently long dyadic interval on the central scale gives a
uniform relative lower bound in every unit class of the primorialThrough modulus. -/
theorem eventually_prime_log_interval_lower_on_central_scale {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, ∀ P r a b : ℕ, 0 < P → r < P → r.Coprime P →
      Real.log (P : ℝ) ≤ A * Real.log N ^ (1 / 10 : ℝ) →
      1 ≤ (a : ℝ) → (a : ℝ) ≤ N → Real.log N / 2 ≤ Real.log (a : ℝ) →
      (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * (a : ℝ) →
      N / (2 * Real.log N ^ (20 : ℕ)) ≤ (b : ℝ) - a →
      (1 - η) * ((b : ℝ) - a) / P.totient ≤
         ∑ k ∈ Finset.Ioc a b with k % P = r, if k.Prime then Real.log (k : ℝ) else 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_prime_log_interval_error_small_log_modulus (A := 2*A) (J := 24)
      (by positivity) (by norm_num))
  let U := max 1 T
  have hU : 1 ≤ U := le_max_left _ _
  have hNlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (2 * Real.log U)))
  have hpow := ((tendsto_rpow_atTop (y := (4 : ℝ)) (by norm_num)).comp
    Real.tendsto_log_atTop).eventually (eventually_ge_atTop ((2 : ℝ)^25 / η))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hNlog, hpow]
    with N hN hNlog hpow
  intro P r a b hP hr hc hPlog ha haN hla hab hba hlen
  let L := Real.log N
  let ℓ := Real.log (a : ℝ)
  have hL : 1 ≤ L := (le_max_left _ _).trans hNlog
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 < (a : ℝ) := by linarith
  have hAT : T ≤ (a : ℝ) := by
    apply (le_max_right 1 T).trans
    have hlogU : Real.log U ≤ ℓ := by
      have := (le_max_right (1 : ℝ) (2 * Real.log U)).trans hNlog
      linarith
    exact (Real.log_le_log_iff (by linarith : 0 < U) ha0).mp hlogU
  have hPlog' : Real.log (P : ℝ) ≤ (2*A) * ℓ ^ (1 / 10 : ℝ) := by
    have hLℓ : L ≤ 2 * ℓ := by linarith
    have hhalf : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
    calc
      _ ≤ A * L ^ (1 / 10 : ℝ) := hPlog
      _ ≤ A * (2 * ℓ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0.le hLℓ (by norm_num)) hA.le
      _ = A * (2 : ℝ) ^ (1 / 10 : ℝ) * ℓ ^ (1 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hℓ0.le]
        ring
      _ ≤ _ := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hA.le)
        (Real.rpow_nonneg hℓ0.le _))).trans_eq (by ring)
  have he := hT (a : ℝ) hAT P r a b hP hr hc hPlog' le_rfl hab hba
  have hphi : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP
  have hsmall : (2 : ℝ)^25 / L^4 ≤ η := by
    apply (div_le_iff₀ (pow_pos hL0 _)).mpr
    have hh : (2 : ℝ)^25 / η ≤ L ^ (4 : ℕ) := by
      change (2 : ℝ)^25 / η ≤ L ^ (4 : ℝ) at hpow
      simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using hpow
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hh
  have hparam : (a : ℝ) / ℓ^(24 : ℕ) ≤ η * ((b : ℝ) - a) := by
    calc
      _ ≤ N / (L/2)^(24 : ℕ) := by
        apply div_le_div₀ (by linarith : 0 ≤ N) haN (by positivity)
        exact pow_le_pow_left₀ (by positivity) hla _
      _ = (N / (2 * L^(20 : ℕ))) * ((2 : ℝ)^25 / L^4) := by
        field_simp
      _ ≤ (N / (2 * L^(20 : ℕ))) * η :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hlen hη.le]
  have hErr : (a : ℝ) / ((P.totient : ℝ) * ℓ^(24 : ℝ)) ≤
      η * ((b : ℝ) - a) / P.totient := by
    rw [show (24 : ℝ) = (24 : ℕ) by norm_num, Real.rpow_natCast]
    rw [show (a : ℝ) / ((P.totient : ℝ) * ℓ^(24 : ℕ)) =
      ((a : ℝ) / ℓ^(24 : ℕ)) / P.totient by ring]
    exact div_le_div_of_nonneg_right hparam hphi.le
  have hLower := (abs_le.mp (he.trans hErr)).1
  linarith only [hLower, show (1 - η) * ((b : ℝ) - a) / P.totient =
    ((b : ℝ) - a) / P.totient - η * ((b : ℝ) - a) / P.totient by ring]

end GoldbachNearSkirt

end Goldbach5eaCentralPrimeIntervals

section Goldbach5eaCentralWindowScale

namespace GoldbachNearSkirt

/-- Endpoints and unit-class condition for a central prime's shifted window. -/
theorem central_prime_shift_coordinates {N p Δ P : ℕ}
    (hp : p.Prime) (hq : 0 < P) (hN : 1 < (N : ℝ))
    (hP : (P : ℝ) ≤ Real.sqrt N)
    (hroom : Real.sqrt N + 2 ≤ (N : ℝ) / Real.log N)
    (hΔroom : (Δ : ℝ) + 2 ≤ (N : ℝ) / Real.log N)
    (hΔ : 1 ≤ Δ)
    (hpL : (N : ℝ) / Real.log N ≤ p) (hpR : (p : ℝ) ≤ (N : ℝ) - N / Real.log N) :
    let a := N - p - 1
    let b := a + Δ
    p < N ∧ Δ ≤ p+1 ∧ p.Coprime P ∧ 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ N ∧
    Real.log N / 2 ≤ Real.log (a : ℝ) ∧ (a : ℝ) + 1 ≤ b ∧
    (b : ℝ) + 1 ≤ 2 * (a : ℝ) ∧ (b : ℝ) - a = Δ := by
  let a := N - p - 1
  let b := a + Δ
  have hR : 0 < (N : ℝ) / Real.log N :=
    div_pos (lt_trans zero_lt_one hN) (Real.log_pos hN)
  have hpN : p < N := by exact_mod_cast (show (p : ℝ) < (N : ℝ) by linarith)
  have hΔp : Δ ≤ p+1 := by
    exact_mod_cast (show (Δ : ℝ) ≤ (p : ℝ) + 1 by linarith)
  have hcop : p.Coprime P := hp.coprime_iff_not_dvd.mpr <| fun h => by
    have h' : (p : ℝ) ≤ P := by exact_mod_cast Nat.le_of_dvd hq h
    linarith
  have hcast : (a : ℝ) = (N : ℝ) - p - 1 := by
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ N - p), Nat.cast_sub hpN.le, Nat.cast_one]
  have haR : (N : ℝ) / Real.log N - 1 ≤ (a : ℝ) := by linarith
  have has : Real.sqrt N ≤ (a : ℝ) := by linarith
  have ha1 : 1 ≤ (a : ℝ) := by linarith [Real.sqrt_nonneg (N : ℝ)]
  have hlog : Real.log N / 2 ≤ Real.log (a : ℝ) := by
    have hr : Real.log (Real.sqrt N) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.2 (by linarith)) has
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)] at hr
    linarith
  have hbcast : (b : ℝ) = (a : ℝ) + Δ := Nat.cast_add _ _
  refine ⟨hpN, hΔp, hcop, ha1, by linarith, hlog, ?_, by linarith, by linarith⟩
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  linarith

end GoldbachNearSkirt

end Goldbach5eaCentralWindowScale

section Goldbach5eaCentralConvolutionCheck

open scoped BigOperators

namespace GoldbachGridConvolution

noncomputable def convolution (s t : Finset ℕ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ t with p + q = n, u p * v q

def grid (N length modulus : ℕ) : Finset ℕ :=
  (Finset.Ico N (N + length)).filter (fun n => modulus ∣ n)

/-- Grouping the convolution coefficients on the grid amounts to restricting
each right-hand sum to those pairs whose sum belongs to the grid. -/
theorem sum_convolution (s t g : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ n ∈ g, convolution s t u v n) =
      ∑ p ∈ s, ∑ q ∈ t with p + q ∈ g, u p * v q := by
  simp only [convolution]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ =>
    Finset.sum_fiberwise_eq_sum_filter t g (fun q => p + q) (fun q => u p * v q))

theorem sum_convolution_ge (s t g central : Finset ℕ) (u v : ℕ → ℝ)
    (windows : ℕ → Finset ℕ) (mass : ℝ)
    (hCentral : central ⊆ s) (hu : ∀ p ∈ s, 0 ≤ u p) (hv : ∀ q ∈ t, 0 ≤ v q)
    (hWindows : ∀ p ∈ central, windows p ⊆ t.filter (fun q => p + q ∈ g))
    (hMass : ∀ p ∈ central, mass ≤ ∑ q ∈ windows p, v q) :
    (∑ p ∈ central, u p) * mass ≤ ∑ n ∈ g, convolution s t u v n := by
  calc
    _ = ∑ p ∈ central, u p * mass := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ central, ∑ q ∈ t with p + q ∈ g, u p * v q := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hrestrict :
          (∑ q ∈ windows p, v q) ≤ ∑ q ∈ t with p + q ∈ g, v q :=
        Finset.sum_le_sum_of_subset_of_nonneg (hWindows p hp)
          (fun q hq _ => hv q (Finset.mem_filter.mp hq).1)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hMass p hp).trans hrestrict) (hu p (hCentral hp))
    _ ≤ ∑ p ∈ s, ∑ q ∈ t with p + q ∈ g, u p * v q :=
      Finset.sum_le_sum_of_subset_of_nonneg hCentral (fun p hp _ =>
        Finset.sum_nonneg (fun q hq => mul_nonneg (hu p hp) (hv q (Finset.mem_filter.mp hq).1)))
    _ = _ := (sum_convolution s t g u v).symm

theorem sum_convolution_on_multiples_ge (s t central : Finset ℕ) (u v : ℕ → ℝ)
    (windows : ℕ → Finset ℕ) (mass : ℝ) (N length modulus : ℕ)
    (hCentral : central ⊆ s) (hu : ∀ p ∈ s, 0 ≤ u p) (hv : ∀ q ∈ t, 0 ≤ v q)
    (hWindows : ∀ p ∈ central, ∀ q ∈ windows p,
      q ∈ t ∧ N ≤ p + q ∧ p + q < N + length ∧ modulus ∣ p + q)
    (hMass : ∀ p ∈ central, mass ≤ ∑ q ∈ windows p, v q) :
    (∑ p ∈ central, u p) * mass ≤ ∑ n ∈ grid N length modulus, convolution s t u v n := by
  apply sum_convolution_ge s t (grid N length modulus) central u v windows mass
    hCentral hu hv _ hMass
  intro p hp q hq
  obtain ⟨hqt, hLow, hHigh, hDvd⟩ := hWindows p hp q hq
  exact Finset.mem_filter.mpr
    ⟨hqt, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hLow, hHigh⟩, hDvd⟩⟩

end GoldbachGridConvolution


open Finset GoldbachGridConvolution

namespace GoldbachNearSkirt

def complementaryResidue (P p : ℕ) : ℕ :=
  (P - p % P) % P

theorem complementaryResidue_lt {P : ℕ} (hP : 0 < P) (p : ℕ) :
    complementaryResidue P p < P := Nat.mod_lt _ hP

theorem complementaryResidue_coprime {P p : ℕ} (hP : 0 < P) (hp : p.Coprime P) :
    (complementaryResidue P p).Coprime P := by
  change ((P - p % P) % P).gcd P = 1
  rw [← Nat.gcd_rec P (P - p % P), Nat.gcd_self_sub_right (Nat.mod_lt p hP).le,
    Nat.gcd_comm P (p % P), ← Nat.gcd_rec P p]
  exact hp.symm

theorem dvd_add_iff_mod_complementaryResidue {P : ℕ} (hP : 0 < P) (p q : ℕ) :
    P ∣ p + q ↔ q % P = complementaryResidue P p := by
  let r := complementaryResidue P p
  change P ∣ p + q ↔ q % P = r
  have hr : r % P = r := Nat.mod_eq_of_lt (complementaryResidue_lt hP p)
  have hcomp : Nat.ModEq P (p + r) 0 := by
    have h := (Nat.mod_modEq p P).symm.add (Nat.mod_modEq (P - p % P) P)
    rw [Nat.add_sub_of_le (Nat.mod_lt p hP).le] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl P))
  constructor
  · intro h
    have hqr := Nat.ModEq.add_left_cancel' p ((Nat.modEq_zero_iff_dvd.mpr h).trans hcomp.symm)
    change q % P = r % P at hqr
    rwa [hr] at hqr
  · intro h
    have hqr : Nat.ModEq P q r := h.trans hr.symm
    exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl p).add hqr).trans hcomp)

def centralResidueWindow (N length P p : ℕ) : Finset ℕ :=
  (Ioc (N - p - 1) (N - p - 1 + length)).filter
    (fun q => q % P = complementaryResidue P p)

theorem centralResidueWindow_eq_grid_filter {N length P p : ℕ}
    (hP : 0 < P) (hp : p < N) (hlength : length ≤ p + 1) :
    centralResidueWindow N length P p =
      (range (N + 1)).filter (fun q => p + q ∈ grid N length P) := by
  ext q
  simp only [centralResidueWindow, grid, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico,
    Finset.mem_range, dvd_add_iff_mod_complementaryResidue hP]
  constructor
  · rintro ⟨⟨hl, hh⟩, hr⟩
    exact ⟨by omega, ⟨by omega, by omega⟩, hr⟩
  · rintro ⟨hq, ⟨hl, hh⟩, hr⟩
    exact ⟨⟨by omega, by omega⟩, hr⟩

theorem sum_central_grid_convolution_ge
    {N length P : ℕ} (hP : 0 < P) (central : Finset ℕ)
    (u v : ℕ → ℝ) (A B : ℝ)
    (hcut : ∀ p ∈ central, p < N ∧ length ≤ p + 1 ∧ p.Coprime P)
    (hu : ∀ p ∈ range (N + 1), 0 ≤ u p)
    (hv : ∀ q ∈ range (N + 1), 0 ≤ v q)
    (hA : A ≤ ∑ p ∈ central, u p) (hB : 0 ≤ B)
    (hAP : ∀ p ∈ central, ∀ r < P, r.Coprime P →
      B ≤ ∑ q ∈ Ioc (N - p - 1) (N - p - 1 + length) with q % P = r, v q) :
    A * B ≤ ∑ n ∈ grid N length P,
      convolution (range (N + 1)) (range (N + 1)) u v n := by
  apply (mul_le_mul_of_nonneg_right hA hB).trans
  apply sum_convolution_ge (range (N + 1)) (range (N + 1)) (grid N length P) central u v
    (centralResidueWindow N length P) B
  · intro p hp
    exact Finset.mem_range.mpr (lt_trans (hcut p hp).1 (Nat.lt_succ_self N))
  · exact hu
  · exact hv
  · intro p hp
    rw [centralResidueWindow_eq_grid_filter hP (hcut p hp).1 (hcut p hp).2.1]
  · intro p hp
    exact hAP p hp _ (complementaryResidue_lt hP p)
      (complementaryResidue_coprime hP (hcut p hp).2.2)

end GoldbachNearSkirt

end Goldbach5eaCentralConvolutionCheck

section Goldbach5eaCentralPrimeMass

open Filter Finset

namespace GoldbachNearSkirt

theorem eventually_central_prime_mass_ge (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (1 - η) * (N : ℝ) ≤
        ∑ p ∈ (range (N + 1)).filter (fun p : ℕ =>
            (N : ℝ) / Real.log N ≤ (p : ℝ) ∧
            (p : ℝ) ≤ (N : ℝ) - (N : ℝ) / Real.log N),
          if p.Prime then Real.log (p : ℝ) else 0 := by
  let δ : ℝ := min (η / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδquarter : δ ≤ (1 / 4 : ℝ) := min_le_right _ _
  have hδeta : δ ≤ η / 4 := min_le_left _ _
  have h1δ : 0 < 1 - δ := by linarith
  have hscaleA : Tendsto (fun x : ℝ => δ * x) atTop atTop :=
    Tendsto.const_mul_atTop hδ tendsto_id
  have hscaleB : Tendsto (fun x : ℝ => (1 - δ) * x) atTop atTop :=
    Tendsto.const_mul_atTop h1δ tendsto_id
  have hthetaA : ∀ᶠ x : ℝ in atTop,
      Chebyshev.theta (δ * x) / (δ * x) < 1 + δ :=
    (Chebyshev.tendsto_theta_div_atTop.comp hscaleA).eventually
      (isOpen_Iio.mem_nhds (show (1 : ℝ) ∈ Set.Iio (1 + δ) by
        change (1 : ℝ) < 1 + δ
        linarith))
  have hthetaB : ∀ᶠ x : ℝ in atTop,
      1 - δ < Chebyshev.theta ((1 - δ) * x) / ((1 - δ) * x) :=
    (Chebyshev.tendsto_theta_div_atTop.comp hscaleB).eventually
      (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi (1 - δ) by
        change (1 : ℝ) - δ < 1
        linarith))
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually hthetaA, hcast.eventually hthetaB,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (1 / δ),
    eventually_gt_atTop (0 : ℕ)] with N hA hB hL hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℝ := δ * (N : ℝ)
  let b : ℝ := (1 - δ) * (N : ℝ)
  have ha : 0 < a := mul_pos hδ hNR
  have hb : 0 < b := mul_pos h1δ hNR
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by linarith) hNR.le
  have hbN : b ≤ (N : ℝ) :=
    mul_le_of_le_one_left hNR.le (sub_le_self 1 hδ.le)
  have hlog : 0 < Real.log N := (one_div_pos.mpr hδ).trans_le hL
  have hdiv : (N : ℝ) / Real.log N ≤ a := by
    have hproduct : 1 ≤ (Real.log (N : ℝ)) * δ := (div_le_iff₀ hδ).mp hL
    apply (div_le_iff₀ hlog).mpr
    calc
      (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left hproduct hNR.le
      _ = a * Real.log N := by dsimp [a]; ring
  have hbWindow : b ≤ (N : ℝ) - (N : ℝ) / Real.log N := by
    have heq : a + b = (N : ℝ) := by dsimp [a, b]; ring
    linarith
  have hθA : Chebyshev.theta a < (1 + δ) * a := (div_lt_iff₀ ha).mp hA
  have hθB : (1 - δ) * b < Chebyshev.theta b := (lt_div_iff₀ hb).mp hB
  have hθMass : (1 - η) * (N : ℝ) ≤ Chebyshev.theta b - Chebyshev.theta a := by
    calc
      _ ≤ (1 - 3 * δ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hNR.le
      _ = (1 - δ) * b - (1 + δ) * a := by dsimp [a, b]; ring
      _ ≤ _ := sub_le_sub hθB.le hθA.le
  let inner := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  let central := (range (N + 1)).filter (fun p : ℕ =>
    (N : ℝ) / Real.log N ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) - (N : ℝ) / Real.log N)
  have hsub : inner ⊆ central.filter Nat.Prime := by
    intro p hp
    obtain ⟨hpB, hpNotA⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpF, hpPrime⟩ := Nat.mem_primesLE.mp hpB
    have hpUpper : (p : ℝ) ≤ b :=
      (Nat.cast_le.mpr hpF).trans (Nat.floor_le hb.le)
    have hpLower : a < (p : ℝ) := by
      by_contra! h
      exact hpNotA (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hpPrime⟩)
    have hpN : p ≤ N := Nat.cast_le.mp (hpUpper.trans hbN)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpN),
        hdiv.trans hpLower.le, hpUpper.trans hbWindow⟩, hpPrime⟩
  have hInner : Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ inner, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (Nat.primesLE_mono (Nat.floor_mono hab))
    change (∑ p ∈ inner, Real.log (p : ℝ)) + _ = _ at hsplit
    linarith
  calc
    _ ≤ Chebyshev.theta b - Chebyshev.theta a := hθMass
    _ = ∑ p ∈ inner, Real.log (p : ℝ) := hInner
    _ ≤ ∑ p ∈ central.filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => Real.log_natCast_nonneg p)
    _ = _ := Finset.sum_filter Nat.Prime _

end GoldbachNearSkirt

end Goldbach5eaCentralPrimeMass

section Goldbach5eaGridPrimeMainTerm

open Filter Finset GoldbachGridConvolution

namespace GoldbachNearSkirt

noncomputable def gridPrimeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

/-- The average's full-circle convolution numerator, with its two
relative prime-distribution losses made explicit. -/
theorem eventually_grid_prime_convolution_ge {A η : ℝ} (hA : 0 < A)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ P Δ : ℕ, 0 < P → 1 ≤ Δ →
      Real.log (P : ℝ) ≤ A * Real.log N ^ (1 / 10 : ℝ) →
      (P : ℝ) ≤ Real.sqrt N →
      Real.sqrt N + 2 ≤ (N : ℝ) / Real.log N →
      (Δ : ℝ) + 2 ≤ (N : ℝ) / Real.log N →
      (N : ℝ) / (2 * Real.log N ^ (20 : ℕ)) ≤ Δ →
      ((1 - η) * (N : ℝ)) * ((1 - η) * (Δ : ℝ) / P.totient) ≤
        ∑ n ∈ grid N Δ P,
          convolution (range (N + 1)) (range (N + 1)) gridPrimeWeight gridPrimeWeight n := by
  classical
  have hAP := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_prime_log_interval_lower_on_central_scale hA hη)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hAP, eventually_central_prime_mass_ge η hη]
    with N hN hAP hmass
  intro P Δ hP hΔ hPlog hPs hs hroom hlen
  let central := (range (N + 1)).filter (fun p : ℕ =>
    (N : ℝ) / Real.log N ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) - (N : ℝ) / Real.log N)
  let primes := central.filter Nat.Prime
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hw (p : ℕ) : 0 ≤ gridPrimeWeight p := by
    unfold gridPrimeWeight
    split_ifs with h
    · apply Real.log_nonneg
      exact_mod_cast h.one_lt.le
    · exact le_rfl
  have hcoords (p : ℕ) (hp : p ∈ primes) :=
    central_prime_shift_coordinates (N := N) (Δ := Δ)
      (mem_filter.mp hp).2 hP hN' hPs hs hroom hΔ
      (mem_filter.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp (mem_filter.mp hp).1).2.2
  have hmass' : (1 - η) * (N : ℝ) ≤ ∑ p ∈ primes, gridPrimeWeight p := by
    apply hmass.trans_eq
    change (∑ p ∈ central, gridPrimeWeight p) = _
    symm
    simp only [primes, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [gridPrimeWeight, hp]
  refine sum_central_grid_convolution_ge hP primes gridPrimeWeight gridPrimeWeight _ _
    (fun p hp => ⟨(hcoords p hp).1, (hcoords p hp).2.1, (hcoords p hp).2.2.1⟩)
    (fun p _ => hw p) (fun p _ => hw p) hmass'
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hη') (Nat.cast_nonneg Δ)) (Nat.cast_nonneg _)) ?_
  intro p hp r hr hcop
  obtain ⟨_, _, _, ha, haN, hlog, hab, hba, hdiff⟩ := hcoords p hp
  have hlen' : (N : ℝ) / (2 * Real.log N ^ (20 : ℕ)) ≤
      ((N - p - 1 + Δ : ℕ) : ℝ) - (N - p - 1 : ℕ) := by rwa [hdiff]
  have h := hAP P r (N - p - 1) (N - p - 1 + Δ) hP hr hcop hPlog
    ha haN hlog hab hba hlen'
  simpa only [hdiff, gridPrimeWeight] using h

end GoldbachNearSkirt

end Goldbach5eaGridPrimeMainTerm

section Goldbach5eaGridBlockAverageBridge

open Finset

namespace GoldbachNearSkirt

def intervalMultiples (a b P : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun n => P ∣ n)

def blockMultiples (N H P j : ℕ) : Finset ℕ :=
  intervalMultiples (N + j * H) (N + (j + 1) * H) P

theorem sum_blockMultiples {A : Type*} [AddCommMonoid A]
    (N H P m : ℕ) (f : ℕ → A) :
    (∑ j ∈ range m, ∑ n ∈ blockMultiples N H P j, f n) =
      ∑ n ∈ intervalMultiples N (N + m * H) P, f n := by
  simp only [blockMultiples, intervalMultiples, Finset.sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right H (Nat.le_succ m)) N)

theorem card_blockMultiples_sum (N H P m : ℕ) :
    (∑ j ∈ range m, (blockMultiples N H P j).card) =
      (intervalMultiples N (N + m * H) P).card := by
  simpa using sum_blockMultiples N H P m (fun _ => (1 : ℕ))

theorem mem_blockMultiples_of_mem_interval {N H P m n : ℕ} (hH : 0 < H)
    (hn : n ∈ intervalMultiples N (N + m * H) P) :
    (n - N) / H ∈ range m ∧ n ∈ blockMultiples N H P ((n - N) / H) := by
  obtain ⟨hi, hdvd⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
  let j := (n - N) / H
  have hleft : j * H ≤ n - N := Nat.div_mul_le_self _ _
  have hright : n - N < (j + 1) * H :=
    (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self j)
  have hj : j < m := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
  have hbl : N + j * H ≤ n := by omega
  have hbr : n < N + (j + 1) * H := by omega
  exact ⟨Finset.mem_range.mpr hj, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hbl, hbr⟩, hdvd⟩⟩

theorem exists_block_average_ge {N H P m : ℕ} (hH : 0 < H)
    (f : ℕ → ℝ) (R : ℝ)
    (hne : (intervalMultiples N (N + m * H) P).Nonempty)
    (hR : R * ((intervalMultiples N (N + m * H) P).card : ℝ) ≤
      ∑ n ∈ intervalMultiples N (N + m * H) P, f n) :
    ∃ j ∈ range m, (blockMultiples N H P j).Nonempty ∧
      R * ((blockMultiples N H P j).card : ℝ) ≤
        ∑ n ∈ blockMultiples N H P j, f n := by
  have hgap (S : Finset ℕ) :
      (∑ n ∈ S, (f n - R)) = (∑ n ∈ S, f n) - R * (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
  have htotal : 0 ≤ ∑ j ∈ range m, ∑ n ∈ blockMultiples N H P j, (f n - R) := by
    rw [sum_blockMultiples, hgap]
    exact sub_nonneg.mpr hR
  by_contra h
  have hsmall (j : ℕ) (hj : j ∈ range m) (hj' : (blockMultiples N H P j).Nonempty) :
      (∑ n ∈ blockMultiples N H P j, (f n - R)) < 0 := by
    rw [hgap]
    exact sub_neg.mpr (lt_of_not_ge (fun hjR => h ⟨j, hj, hj', hjR⟩))
  have hnonpos (j : ℕ) (hj : j ∈ range m) :
      (∑ n ∈ blockMultiples N H P j, (f n - R)) ≤ 0 := by
    by_cases hj' : (blockMultiples N H P j).Nonempty
    · exact (hsmall j hj hj').le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hj']
  obtain ⟨n, hn⟩ := hne
  obtain ⟨hj, hnj⟩ := mem_blockMultiples_of_mem_interval hH hn
  have hlt : (∑ j ∈ range m, ∑ n ∈ blockMultiples N H P j, (f n - R)) < ∑ _j ∈ range m, (0 : ℝ) :=
    Finset.sum_lt_sum hnonpos ⟨_, hj, hsmall _ hj ⟨n, hnj⟩⟩
  exact (not_lt_of_ge htotal) (by simpa using hlt)

theorem exists_nonempty_interval_block_with_average_ge {N H P m : ℕ} (hH : 0 < H)
    (f : ℕ → ℝ) (R : ℝ)
    (hne : (intervalMultiples N (N + m * H) P).Nonempty)
    (hR : R ≤ (∑ n ∈ intervalMultiples N (N + m * H) P, f n) /
      ((intervalMultiples N (N + m * H) P).card : ℝ)) :
    ∃ X : ℕ, N ≤ X ∧ X + H ≤ N + m * H ∧
      (intervalMultiples X (X + H) P).Nonempty ∧
      R ≤ (∑ n ∈ intervalMultiples X (X + H) P, f n) /
        ((intervalMultiples X (X + H) P).card : ℝ) := by
  have hpos : (0 : ℝ) < (intervalMultiples N (N + m * H) P).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  obtain ⟨j, hj, hjne, hjR⟩ := exists_block_average_ge hH f R hne ((le_div_iff₀ hpos).mp hR)
  have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
  have heq : N + j * H + H = N + (j + 1) * H := by rw [Nat.succ_mul, Nat.add_assoc]
  refine ⟨N + j * H, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · rw [heq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right H hjm) N
  · rw [heq]
    exact hjne
  · rw [heq]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hjne))).mpr hjR

private theorem le_product_iff_ceiling_le {P : ℕ} (hP : 0 < P) (a k : ℕ) :
    a ≤ k * P ↔ (a + P - 1) / P ≤ k := by
  have hq : (a + P - 1) / P ≤ k ↔ a + P - 1 < (k + 1) * P :=
    Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul hP)
  rw [hq, Nat.succ_mul]
  omega

theorem intervalMultiples_eq_map {P : ℕ} (hP : 0 < P) (a b : ℕ) :
    intervalMultiples a b P =
      (Ico ((a + P - 1) / P) ((b + P - 1) / P)).map
        ⟨fun k => k * P, fun _ _ h => Nat.mul_right_cancel hP h⟩ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnI, k, hk⟩ := Finset.mem_filter.mp hn
    rw [Nat.mul_comm] at hk
    subst n
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hnI
    have hceil := (le_product_iff_ceiling_le hP a k).mp ha
    have hfloor : k < (b + P - 1) / P :=
      lt_of_not_ge (fun h => (not_le_of_gt hb) ((le_product_iff_ceiling_le hP b k).mpr h))
    exact Finset.mem_map.mpr ⟨k, Finset.mem_Ico.mpr ⟨hceil, hfloor⟩, rfl⟩
  · intro hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hk
    have hlow := (le_product_iff_ceiling_le hP a k).mpr ha
    have hhigh : k * P < b :=
      lt_of_not_ge (fun h => (not_le_of_gt hb) ((le_product_iff_ceiling_le hP b k).mp h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow, hhigh⟩, ⟨k, Nat.mul_comm _ _⟩⟩

theorem card_intervalMultiples {P : ℕ} (hP : 0 < P) (a b : ℕ) :
    (intervalMultiples a b P).card = (b + P - 1) / P - (a + P - 1) / P := by
  rw [intervalMultiples_eq_map hP, Finset.card_map, Nat.card_Ico]

end GoldbachNearSkirt
namespace GoldbachNearSkirt

private theorem le_ceiling_multiple {N P : ℕ} (hP : 0 < P) :
    N ≤ ((N + P - 1) / P) * P := by
  have hdiv := Nat.div_add_mod (N + P - 1) P
  rw [Nat.mul_comm P ((N + P - 1) / P)] at hdiv
  have hmod := Nat.mod_lt (N + P - 1) hP
  omega

theorem card_intervalMultiples_mul_le {N Δ P : ℕ} (hP : 0 < P) :
    (intervalMultiples N (N + Δ) P).card * P ≤ Δ + P := by
  have hlo : N ≤ ((N + P - 1) / P) * P := le_ceiling_multiple hP
  have hhi := Nat.div_mul_le_self (N + Δ + P - 1) P
  rw [card_intervalMultiples hP, Nat.sub_mul]
  omega

theorem intervalMultiples_nonempty_of_le_length {N Δ P : ℕ} (hP : 0 < P)
    (hLen : P ≤ Δ) : (intervalMultiples N (N + Δ) P).Nonempty := by
  let k := (N + P - 1) / P
  have hlo : N ≤ k * P := le_ceiling_multiple hP
  have hhi : k * P ≤ N + P - 1 := Nat.div_mul_le_self _ _
  exact ⟨k * P, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, ⟨k, Nat.mul_comm k P⟩⟩⟩

theorem exists_aligned_block_average_from_grid_total {N Δ H P blocks : ℕ}
    {η τ : ℝ} (hH : 0 < H) (hP : 0 < P) (hAlign : Δ = blocks * H)
    (hLen : P ≤ Δ) (hτ : 0 ≤ τ) (hBudget : (P : ℝ) ≤ τ * (Δ : ℝ))
    (f : ℕ → ℝ)
    (hTotal : (1 - η) ^ 2 * (N : ℝ) * (Δ : ℝ) / (P.totient : ℝ) ≤
      ∑ n ∈ GoldbachGridConvolution.grid N Δ P, f n) :
    ∃ j : ℕ, j < blocks ∧
      let X := N + j * H
      X + H ≤ N + Δ ∧ (GoldbachGridConvolution.grid X H P).Nonempty ∧
        ((1 - η) ^ 2 / (1 + τ)) * (N : ℝ) * (P : ℝ) / (P.totient : ℝ) ≤
          (∑ n ∈ GoldbachGridConvolution.grid X H P, f n) /
            ((GoldbachGridConvolution.grid X H P).card : ℝ) := by
  subst Δ
  let U : ℝ := (1 - η) ^ 2 * (N : ℝ) / (P.totient : ℝ)
  let R : ℝ := U / (1 + τ) * (P : ℝ)
  let G := intervalMultiples N (N + blocks * H) P
  have hne : G.Nonempty := intervalMultiples_nonempty_of_le_length hP hLen
  have hcount : (G.card : ℝ) * (P : ℝ) ≤ (blocks * H : ℕ) + (P : ℝ) := by
    exact_mod_cast (card_intervalMultiples_mul_le (N := N) (Δ := blocks * H) hP)
  have hscale : (G.card : ℝ) * (P : ℝ) ≤ (1 + τ) * ((blocks * H : ℕ) : ℝ) := by
    calc
      _ ≤ ((blocks * H : ℕ) : ℝ) + (P : ℝ) := hcount
      _ ≤ ((blocks * H : ℕ) : ℝ) + τ * ((blocks * H : ℕ) : ℝ) := by linarith only [hBudget]
      _ = _ := by ring
  have hden : 0 < 1 + τ := by linarith
  have hR : R * (G.card : ℝ) ≤ ∑ n ∈ G, f n := calc
    _ = U / (1 + τ) * ((G.card : ℝ) * (P : ℝ)) := by dsimp [R]; ring
    _ ≤ U / (1 + τ) * ((1 + τ) * ((blocks * H : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale (by dsimp [U]; positivity)
    _ = (1 - η) ^ 2 * (N : ℝ) * ((blocks * H : ℕ) : ℝ) / (P.totient : ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
      dsimp [U]
      ring
    _ ≤ _ := hTotal
  obtain ⟨j, hj, hBlock, hBlockMass⟩ := exists_block_average_ge hH f R hne hR
  have hjlt := Finset.mem_range.mp hj
  have hend : N + j * H + H = N + (j + 1) * H := by
    rw [Nat.succ_mul, Nat.add_assoc]
  have hgrid : GoldbachGridConvolution.grid (N + j * H) H P = blockMultiples N H P j := by
    change intervalMultiples (N + j * H) (N + j * H + H) P =
      intervalMultiples (N + j * H) (N + (j + 1) * H) P
    rw [hend]
  refine ⟨j, hjlt, ?_, ?_, ?_⟩
  · rw [hend]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right H hjlt) N
  · rw [hgrid]
    exact hBlock
  · rw [hgrid]
    have hpos : (0 : ℝ) < (blockMultiples N H P j).card := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hBlock)
    have hAvg := (le_div_iff₀ hpos).mpr hBlockMass
    calc
      _ = R := by dsimp [R, U]; ring
      _ ≤ _ := hAvg

end GoldbachNearSkirt

end Goldbach5eaGridBlockAverageBridge

section Goldbach5eaRoundedBlockLength

open Filter
open scoped Topology

namespace GoldbachNearSkirt

noncomputable def packetBlockLength (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊

noncomputable def packetBlockCount (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / ((packetBlockLength N : ℝ) * Real.log N ^ (20 : ℕ))⌋₊

noncomputable def packetTotalLength (N : ℕ) : ℕ :=
  packetBlockLength N * packetBlockCount N

theorem floor_block_product_bounds {x L : ℝ} {H : ℕ}
    (hH : 0 < H) (hL : 0 < L) (hx : 2 * (H : ℝ) * L ≤ x) :
    let m := ⌊x / ((H : ℝ) * L)⌋₊
    0 < m ∧ x / (2 * L) ≤ ((H * m : ℕ) : ℝ) ∧
      ((H * m : ℕ) : ℝ) ≤ x / L := by
  intro m
  let y := x / ((H : ℝ) * L)
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hy : 2 ≤ y :=
    (le_div_iff₀ (mul_pos hHr hL)).mpr (by simpa only [mul_assoc] using hx)
  have hm : m = ⌊y⌋₊ := rfl
  have hmpos : 0 < m := hm ▸ Nat.floor_pos.mpr (by linarith)
  have hfloorLow : y / 2 ≤ (m : ℝ) := by
    have hf := Nat.lt_floor_add_one y
    rw [← hm] at hf
    linarith
  have hfloorHigh : (m : ℝ) ≤ y := hm ▸ Nat.floor_le (by linarith)
  have hcancel : (H : ℝ) * y = x / L := by
    dsimp [y]
    field_simp
  refine ⟨hmpos, ?_, ?_⟩
  · rw [Nat.cast_mul]
    calc
      x / (2 * L) = (H : ℝ) * (y / 2) := by
        rw [← mul_div_assoc, hcancel, div_div, mul_comm L]
      _ ≤ (H : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hfloorLow hHr.le
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hfloorHigh hHr.le).trans_eq hcancel

theorem eventually_packet_block_bounds :
    ∀ᶠ N : ℕ in atTop,
      0 < packetBlockLength N ∧
      0 < packetBlockCount N ∧
      packetTotalLength N = packetBlockCount N * packetBlockLength N ∧
      (N : ℝ) / (2 * Real.log N ^ (20 : ℕ)) ≤ (packetTotalLength N : ℝ) ∧
      (packetTotalLength N : ℝ) ≤ (N : ℝ) / Real.log N ^ (20 : ℕ) ∧
      1 ≤ packetTotalLength N := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim : Tendsto (fun N : ℕ => Real.log N ^ (20 : ℕ) / (N : ℝ) ^ (1 / 10 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (s := (1 / 10 : ℝ)) ((20 : ℕ) : ℝ)
        (by norm_num)).tendsto_div_nhds_zero.comp hcast)
  have hsmall := (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
  filter_upwards [hsmall, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hNsmall hlog hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hlogpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  have hpowpos : 0 < (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have h20 : 2 * Real.log (N : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h := (div_lt_iff₀ hpowpos).mp hNsmall
    linarith
  have hH : 0 < packetBlockLength N :=
    Nat.floor_pos.mpr (Real.one_le_rpow hN1 (by norm_num))
  have hfloor : (packetBlockLength N : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hpacket : 2 * (packetBlockLength N : ℝ) * Real.log N ^ (20 : ℕ) ≤ (N : ℝ) := by
    calc
      _ = (packetBlockLength N : ℝ) * (2 * Real.log N ^ (20 : ℕ)) := by ring
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul hfloor h20 (mul_nonneg (by norm_num) (pow_nonneg hlogpos.le _))
          (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  obtain ⟨hm, hlo, hhi⟩ :=
    floor_block_product_bounds hH (pow_pos hlogpos (20 : ℕ)) hpacket
  refine ⟨hH, hm, Nat.mul_comm _ _, hlo, hhi, ?_⟩
  exact Nat.mul_pos hH (show 0 < packetBlockCount N from hm)

end GoldbachNearSkirt

end Goldbach5eaRoundedBlockLength

section Goldbach5eaWindowRoom

open Filter

namespace GoldbachNearSkirt

theorem eventually_central_window_room :
    ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ∧
      Real.sqrt X + 2 ≤ X / Real.log X ∧ X / Real.log X ^ (20 : ℕ) + 2 ≤ X / Real.log X := by
  have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℝ), h,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with X hX hh hL
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hs0] at hh
  have hs : 2 ≤ Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX
    norm_num [show Real.sqrt (4 : ℝ) = 2 by norm_num] at h
    exact h
  have hsQ : Real.sqrt X + 2 ≤ X / Real.log X := by
    have hh' : 2 * Real.sqrt X ≤ X / Real.log X := by
      apply (le_div_iff₀ hL0).mpr
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * Real.sqrt X by positivity)
      calc
        _ ≤ (2 * Real.sqrt X) * ((1/2) * Real.sqrt X) := hm
        _ = (Real.sqrt X)^2 := by ring
        _ = X := Real.sq_sqrt hX0.le
    linarith
  refine ⟨hL, hsQ, ?_⟩
  have hp : 2 * Real.log X ≤ Real.log X ^ (20 : ℕ) := by
    calc
      _ ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right hL hL0.le
      _ = Real.log X ^ (2 : ℕ) := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hhalf : X / Real.log X ^ (20 : ℕ) ≤ (X / Real.log X) / 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hX0.le (by positivity) (by simpa [mul_comm] using hp)
  linarith only [hhalf, hsQ, hs]

theorem eventually_sqrt_le_log_window_mul {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ X : ℝ in atTop, Real.sqrt X ≤ τ * (X / (2 * Real.log X ^ (20 : ℕ))) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 20 (by norm_num)).bound
    (show 0 < τ / 2 by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with X hX hh
  have hl := Real.log_pos hX
  have hx : 0 ≤ X := by linarith
  simp only [show (20 : ℝ) = (20 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le _),
    abs_of_nonneg (Real.sqrt_nonneg X)] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg X)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log X ^ (20 : ℕ))).mpr
  calc
    _ = 2 * (Real.sqrt X * Real.log X ^ (20 : ℕ)) := by ring
    _ ≤ 2 * (Real.sqrt X * (τ / 2 * Real.sqrt X)) := mul_le_mul_of_nonneg_left hh' (by norm_num)
    _ = τ * (Real.sqrt X)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

end GoldbachNearSkirt

end Goldbach5eaWindowRoom

section Goldbach5eaPrimeBlockMean

open Filter Finset GoldbachGridConvolution

namespace GoldbachNearSkirt

set_option maxHeartbeats 500000 in
/-- On a block of rounded length X^(.9), the mean full convolution on
multiples of the primorialThrough is asymptotically at least N P / φ(P). -/
theorem eventually_prime_grid_block_mean {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, 0 < P →
      Real.log (P : ℝ) ≤ 3 * Real.log N ^ (1 / 10 : ℝ) →
      (P : ℝ) ≤ Real.sqrt N →
      let H := packetBlockLength N
      let Δ := packetTotalLength N
      Δ ≤ N / 4 ∧ 0 < H ∧
        ∃ j < packetBlockCount N, let X := N + j * H
          X + H ≤ N + Δ ∧ (grid X H P).Nonempty ∧
            (1 - ε) * (N : ℝ) * (P : ℝ) / P.totient ≤
              (∑ n ∈ grid X H P,
                convolution (range (N + 1)) (range (N + 1)) gridPrimeWeight gridPrimeWeight n) /
                ((grid X H P).card : ℝ) := by
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := by dsimp [η]; linarith
  have hrate : 1 - ε ≤ (1 - η)^2 / (1 + η) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [η]
    nlinarith only [hε, sq_nonneg ε]
  have castTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hroom := castTop.eventually eventually_central_window_room
  have hmod := castTop.eventually (eventually_sqrt_le_log_window_mul hη)
  filter_upwards [hroom, hmod, eventually_packet_block_bounds,
    eventually_grid_prime_convolution_ge (A := 3) (by norm_num) hη hη₁]
    with N hroom hmod hblock hconv
  intro P hP hpLog hpSize
  let H := packetBlockLength N
  let Δ := packetTotalLength N
  let m := packetBlockCount N
  let f := convolution (range (N + 1)) (range (N + 1)) gridPrimeWeight gridPrimeWeight
  obtain ⟨hLog, hSq, hΔroom⟩ := hroom
  obtain ⟨hH, _, hAlign, hlow, hhigh, hΔ⟩ := hblock
  have hsmall : (P : ℝ) ≤ η * (Δ : ℝ) :=
    hpSize.trans (hmod.trans (mul_le_mul_of_nonneg_left hlow hη.le))
  have hLen : P ≤ Δ := by
    exact_mod_cast hsmall.trans (mul_le_of_le_one_left (Nat.cast_nonneg Δ) hη₁)
  have hΔQuarter : Δ ≤ N / 4 := by
    have hPow : (4 : ℝ) ≤ Real.log N ^ (20 : ℕ) := by
      calc
        _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ Real.log N ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hLog _
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    have hf : (Δ : ℝ) ≤ (N : ℝ) / 4 :=
      hhigh.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) hPow)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (4 : ℕ))).mpr
    exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hf
  have hsum : (1 - η)^2 * (N : ℝ) * (Δ : ℝ) / P.totient ≤ ∑ n ∈ grid N Δ P, f n := by
    have hh := hconv P Δ hP hΔ hpLog hpSize hSq (by linarith) hlow
    convert hh using 1
    ring
  obtain ⟨j, hj, hEnd, hne, havg⟩ :=
    exists_aligned_block_average_from_grid_total (N := N) (H := H) (P := P) (Δ := Δ)
      (blocks := m) (η := η) (τ := η) hH hP hAlign hLen hη.le hsmall f hsum
  refine ⟨hΔQuarter, hH, j, hj, hEnd, hne, ?_⟩
  apply le_trans _ havg
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg N)) (Nat.cast_nonneg P))
    (Nat.cast_nonneg _)

end GoldbachNearSkirt

end Goldbach5eaPrimeBlockMean

section Goldbach5eaPrimorialSizeCheck

/- SPDX-License-Identifier: Apache-2.0 -/

/-!
Reciprocal-prime mass in intervals between two fixed powers.
For the Mertens convergence input, the Goldbach project has the exact
inclusive statement proved by LunaChenSun in
`Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7` (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d0aa53cacc6dfb40e2ed3a188c942504816c6d7d/lean/Conjectures/Cuts/Task5ec7200ff0d3a3308cbcb1f7.lean#L4

The proof of the band limit uses only this convergence, subtraction, and
the logarithm identity on the two moving endpoints.
-/

namespace GoldbachPrimePowerBand

open Finset Filter Real
open scoped Topology

noncomputable section

def reciprocalPrimeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p

def reciprocalPrimeBand (a b x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p

private theorem primePrefix_eq (x : ℝ) :
    (range (⌊x⌋₊ + 1)).filter Nat.Prime = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_range, mem_Ioc, Nat.lt_succ_iff]
  exact ⟨fun ⟨h, hp⟩ => ⟨⟨hp.pos, h⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ => ⟨h, hp⟩⟩

theorem band_eq_sub {a b x : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    reciprocalPrimeBand a b x = reciprocalPrimeSum (x ^ b) - reciprocalPrimeSum (x ^ a) := by
  have hh : ⌊x ^ a⌋₊ ≤ ⌊x ^ b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hab)
  have hs := sum_Ioc_consecutive (fun p : ℕ => if p.Prime then (1 : ℝ) / p else 0)
    (Nat.zero_le ⌊x ^ a⌋₊) hh
  unfold reciprocalPrimeSum reciprocalPrimeBand
  rw [primePrefix_eq, primePrefix_eq]
  simp only [sum_filter]
  linarith only [hs]

private theorem loglog_difference {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) :
    log (log (x ^ b)) - log (log (x ^ a)) = log (b / a) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < log x := log_pos hx
  rw [log_rpow hx0 b, log_rpow hx0 a, log_mul hb.ne' hl.ne', log_mul ha.ne' hl.ne',
    log_div hb.ne' ha.ne']
  ring

/-- The constant term in the inclusive Mertens formula cancels between the endpoints. -/
theorem reciprocal_band_tendsto {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    Tendsto (reciprocalPrimeBand a b) atTop (𝓝 (log (b / a))) := by
  have hb : 0 < b := ha.trans_le hab
  have hL := (h.comp (tendsto_rpow_atTop hb)).sub (h.comp (tendsto_rpow_atTop ha))
  have hCalc := hL.add (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => log (b / a)) atTop (𝓝 (log (b / a))))
  rw [sub_self, zero_add] at hCalc
  refine hCalc.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp [Function.comp]
  rw [band_eq_sub hx.le hab, ← loglog_difference ha hb hx]
  ring

theorem eventually_reciprocal_band_bounds {a b M : ℝ} (ha : 0 < a) (hab : a < b)
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∀ᶠ x : ℝ in atTop,
      log (b / a) / 2 ≤ reciprocalPrimeBand a b x ∧
      reciprocalPrimeBand a b x ≤ 2 * log (b / a) := by
  have hpos : 0 < log (b / a) := log_pos ((one_lt_div ha).mpr hab)
  have hl := reciprocal_band_tendsto ha hab.le h
  have hI : Set.Ioo (log (b / a) / 2) (2 * log (b / a)) ∈ 𝓝 (log (b / a)) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  exact (hl.eventually (show ∀ᶠ t in 𝓝 (log (b / a)),
    t ∈ Set.Ioo (log (b / a) / 2) (2 * log (b / a)) from hI)).mono fun _ ht =>
      ⟨ht.1.le, ht.2.le⟩

/-- Reciprocal totient weights at primes, which are the factors in a primorialThrough divisor sum. -/
def eulerPrimeBand (a b x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) - 1)

private theorem telescoping_reciprocal_shift {A B : ℕ} (hAB : A ≤ B) :
    (∑ p ∈ Ioc A B, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) =
      (1 : ℝ) / (A : ℝ) - 1 / (B : ℝ) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [sum_Ioc_succ_top hAB, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

private theorem euler_band_difference {a b x : ℝ} (hx : 1 ≤ x) (hab : a ≤ b)
    (ha : 1 ≤ ⌊x ^ a⌋₊) :
    0 ≤ eulerPrimeBand a b x - reciprocalPrimeBand a b x ∧
      eulerPrimeBand a b x - reciprocalPrimeBand a b x ≤ 1 / (⌊x ^ a⌋₊ : ℝ) := by
  let A := ⌊x ^ a⌋₊
  let B := ⌊x ^ b⌋₊
  have hAB : A ≤ B := Nat.floor_mono (rpow_le_rpow_of_exponent_le hx hab)
  have hnonneg (p : ℕ) (hp : p ∈ Ioc A B) :
      0 ≤ (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    have h2 : 2 ≤ p := by have := (mem_Ioc.mp hp).1; omega
    have h2R : (2 : ℝ) ≤ p := by exact_mod_cast h2
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  unfold eulerPrimeBand reciprocalPrimeBand
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun p hp => hnonneg p (mem_filter.mp hp).1)
  · calc
      _ ≤ ∑ p ∈ Ioc A B, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p hp _ => hnonneg p hp)
      _ = (1 : ℝ) / (A : ℝ) - 1 / (B : ℝ) := telescoping_reciprocal_shift hAB
      _ ≤ _ := sub_le_self _ (by positivity)

/-- Replacing the weight 1/p by 1/(p-1) does not change the between-powers limit. -/
theorem euler_band_tendsto {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    Tendsto (eulerPrimeBand a b) atTop (𝓝 (log (b / a))) := by
  have hNat : Tendsto (fun x : ℝ => ⌊x ^ a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ha)
  have hReal : Tendsto (fun x : ℝ => (⌊x ^ a⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNat
  have hInv : Tendsto (fun x : ℝ => 1 / (⌊x ^ a⌋₊ : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hReal
  have hbounds : ∀ᶠ x : ℝ in atTop,
      0 ≤ eulerPrimeBand a b x - reciprocalPrimeBand a b x ∧
      eulerPrimeBand a b x - reciprocalPrimeBand a b x ≤ 1 / (⌊x ^ a⌋₊ : ℝ) := by
    have hpos : ∀ᶠ x : ℝ in atTop, 1 ≤ ⌊x ^ a⌋₊ :=
      hNat.eventually (eventually_ge_atTop (1 : ℕ))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hpos] with x hx hxa
    exact euler_band_difference hx hab hxa
  have hDiff : Tendsto (fun x => eulerPrimeBand a b x - reciprocalPrimeBand a b x)
      atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hInv (hbounds.mono fun _ hx => hx.1) (hbounds.mono fun _ hx => hx.2)
  have hL := hDiff.add (reciprocal_band_tendsto ha hab h)
  rw [zero_add] at hL
  exact hL.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- A fixed nonempty prime band supplies positive reciprocal-totient mass at late scales. -/
theorem eventually_euler_band_lower {a b M : ℝ} (ha : 0 < a) (hab : a < b)
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∀ᶠ x : ℝ in atTop, log (b / a) / 2 ≤ eulerPrimeBand a b x := by
  have hpos : 0 < log (b / a) := log_pos ((one_lt_div ha).mpr hab)
  exact ((euler_band_tendsto ha hab.le h).eventually
    (eventually_gt_nhds (by linarith : log (b / a) / 2 < log (b / a)))).mono fun _ hx => hx.le

/-- A finite family of power bands admits simultaneous lower bounds. -/
theorem eventually_euler_bands_lower {ι : Type*} [Finite ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) {M : ℝ}
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∀ᶠ x : ℝ in atTop, ∀ i, log (b i / a i) / 2 ≤ eulerPrimeBand (a i) (b i) x :=
  eventually_all.2 fun i => eventually_euler_band_lower (ha i) (hab i) h

/-- Ordered, nonoverlapping exponent bands have disjoint sets of primes. -/
theorem prime_bands_disjoint {a b c d x : ℝ} (hx : 1 ≤ x) (hbc : b ≤ c) :
    Disjoint ((Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime)
      ((Ioc ⌊x ^ c⌋₊ ⌊x ^ d⌋₊).filter Nat.Prime) :=
  (Ioc_disjoint_Ioc_of_le (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx hbc))).mono
    (filter_subset ..) (filter_subset ..)

/-- Every band lower bound contributes independently to the product. -/
theorem eventually_euler_band_product_lower {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) {M : ℝ}
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∀ᶠ x : ℝ in atTop,
      (∏ i, log (b i / a i) / 2) ≤ ∏ i, eulerPrimeBand (a i) (b i) x := by
  filter_upwards [eventually_euler_bands_lower a b ha hab h] with x hx
  apply Finset.prod_le_prod₀
  · intro i _
    exact div_nonneg (log_pos ((one_lt_div (ha i)).mpr (hab i))).le (by norm_num)
  · intro i _
    exact hx i

noncomputable def highBandLeft (i : Fin 51) : ℝ := 4 / 5 + (i.val : ℝ) / 255
noncomputable def highBandRight (i : Fin 51) : ℝ := 4 / 5 + ((i.val : ℝ) + 1) / 255

noncomputable def highBand (y : ℝ) (i : Fin 51) : Finset ℕ :=
  (Ioc ⌊y ^ highBandLeft i⌋₊ ⌊y ^ highBandRight i⌋₊).filter Nat.Prime

private theorem high_band_positive (i : Fin 51) : 0 < highBandLeft i := by
  unfold highBandLeft
  positivity

private theorem high_band_nonempty_exponents (i : Fin 51) : highBandLeft i < highBandRight i := by
  unfold highBandLeft highBandRight
  linarith

theorem high_band_right_le_one (i : Fin 51) : highBandRight i ≤ 1 := by
  unfold highBandRight
  have : (i.val : ℝ) ≤ 50 := by
    exact_mod_cast (show i.val ≤ 50 by have := i.isLt; omega)
  linarith

theorem high_bands_pairwise_disjoint {y : ℝ} (hy : 1 ≤ y) :
    Pairwise (fun i j : Fin 51 => Disjoint (highBand y i) (highBand y j)) := by
  intro i j hne
  have key (i j : Fin 51) (h : i < j) : Disjoint (highBand y i) (highBand y j) := by
    apply prime_bands_disjoint hy
    have h' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from Nat.succ_le_of_lt h)
    unfold highBandRight highBandLeft
    linarith
  exact (lt_or_gt_of_ne hne).elim (key i j) (fun h => (key j i h).symm)

/-- Each admissible choice of one prime from each of the 51 bands exceeds y^40. -/
theorem chosen_product_large {y : ℝ} (hy : 1 < y) {f : Fin 51 → ℕ}
    (hf : f ∈ Fintype.piFinset (highBand y)) :
    y ^ (40 : ℝ) < ((∏ i, f i : ℕ) : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  have hpoint (i : Fin 51) : y ^ (4 / 5 : ℝ) ≤ (f i : ℝ) := by
    have hi := (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1).1
    have h : y ^ highBandLeft i < (f i : ℝ) := (Nat.floor_lt (rpow_nonneg hy0 _)).mp hi
    apply (rpow_le_rpow_of_exponent_le hy.le ?_).trans h.le
    unfold highBandLeft
    exact le_add_of_nonneg_right (by positivity)
  calc
    y ^ (40 : ℝ) < y ^ (204 / 5 : ℝ) := rpow_lt_rpow_of_exponent_lt hy (by norm_num)
    _ = (y ^ (4 / 5 : ℝ)) ^ (51 : ℕ) := by
      rw [← rpow_mul_natCast hy0]
      norm_num
    _ = ∏ _ : Fin 51, y ^ (4 / 5 : ℝ) := by simp
    _ ≤ ∏ i, (f i : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => rpow_nonneg hy0 _) (fun i _ => hpoint i)
    _ = _ := by push_cast; rfl

noncomputable def highBandMassConstant : ℝ :=
  ∏ i : Fin 51, log (highBandRight i / highBandLeft i) / 2

theorem high_band_mass_constant_pos : 0 < highBandMassConstant := by
  unfold highBandMassConstant
  apply Finset.prod_pos
  intro i _
  exact div_pos (log_pos ((one_lt_div (high_band_positive i)).mpr (high_band_nonempty_exponents i)))
    (by norm_num)

theorem eventually_high_band_mass {M : ℝ}
    (h : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∀ᶠ y : ℝ in atTop, highBandMassConstant ≤
      ∏ i : Fin 51, ∑ p ∈ highBand y i, 1 / ((p : ℝ) - 1) :=
  eventually_euler_band_product_lower highBandLeft highBandRight
    high_band_positive high_band_nonempty_exponents h

end
end GoldbachPrimePowerBand



open scoped BigOperators

namespace GoldbachPrimeBands

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def products (bands : ι → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset bands).image (fun f => ∏ i, f i)

omit [Fintype ι] in
private theorem band_index {bands : ι → Finset ℕ}
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    {i j : ι} {p : ℕ} (hi : p ∈ bands i) (hj : p ∈ bands j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hDisjoint hne) hi hj

theorem product_injOn (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime) :
    Set.InjOn (fun f : ι → ℕ => ∏ i, f i) (Fintype.piFinset bands : Set (ι → ℕ)) := by
  intro f hf g hg hp
  have hfBand := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf)
  have hgBand := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg)
  funext i
  have hpi := hPrime i _ (hfBand i)
  change (∏ j, f j) = (∏ j, g j) at hp
  have hd : f i ∣ ∏ j, g j := by
    rw [← hp]
    exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := (hpi.prime.dvd_finsetProd_iff g).mp hd
  have hpq := (Nat.prime_dvd_prime_iff_eq hpi (hPrime j _ (hgBand j))).mp hj
  have hij := band_index hDisjoint (hfBand i) (hpq.symm ▸ hgBand j)
  simpa only [← hij] using hpq

private theorem choice_injective {bands : ι → Finset ℕ}
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    {f : ι → ℕ} (hf : f ∈ Fintype.piFinset bands) : Function.Injective f := by
  have hBand := Fintype.mem_piFinset.mp hf
  intro i j hij
  exact band_index hDisjoint (hBand i) (hij.symm ▸ hBand j)

omit [Fintype ι] in
private theorem totient_prod (f : ι → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) (s : Finset ι) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hc : (f i).Coprime (∏ j ∈ s, f j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hi ((hinj h).symm ▸ hj))
      simp only [Finset.prod_insert hi, Nat.totient_mul hc, Nat.totient_prime (hp i), ih]

theorem sum_totient_weights (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime) :
    (∑ d ∈ products bands, 1 / (d.totient : ℝ)) =
      ∏ i, ∑ p ∈ bands i, 1 / ((p : ℝ) - 1) := by
  rw [products, Finset.sum_image (product_injOn bands hDisjoint hPrime), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hp : ∀ i, (f i).Prime := fun i => hPrime i _ (Fintype.mem_piFinset.mp hf i)
  simp only [one_div, totient_prod f (choice_injective hDisjoint hf) hp Finset.univ,
    Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_sub (hp i).one_lt.le, Nat.cast_one]

theorem choice_product_dvd (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime)
    {P : ℕ} (hP : P ≠ 0) (hDiv : ∀ i p, p ∈ bands i → p ∣ P)
    {f : ι → ℕ} (hf : f ∈ Fintype.piFinset bands) : (∏ i, f i) ∣ P := by
  have hBand := Fintype.mem_piFinset.mp hf
  have hs : Finset.univ.image f ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hPrime i _ (hBand i), hDiv i _ (hBand i), hP⟩
  have hd := (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd P)
  simpa only [Finset.prod_image (choice_injective hDisjoint hf).injOn, id_eq] using hd

theorem prod_sums_le_divisor_mass (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime)
    {P : ℕ} (hP : P ≠ 0) (hDiv : ∀ i p, p ∈ bands i → p ∣ P)
    (Good : ℕ → Prop) [DecidablePred Good]
    (hWindow : ∀ f ∈ Fintype.piFinset bands, Good (∏ i, f i)) :
    (∏ i, ∑ p ∈ bands i, 1 / ((p : ℝ) - 1)) ≤
      ∑ d ∈ P.divisors with Good d, 1 / (d.totient : ℝ) := by
  rw [← sum_totient_weights bands hDisjoint hPrime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨choice_product_dvd bands hDisjoint hPrime hP hDiv hf, hP⟩,
        hWindow f hf⟩
  · intro d _ _
    positivity

end GoldbachPrimeBands


open scoped BigOperators

namespace GoldbachDivisorTail

private theorem gcd_pair_left {A B a b : ℕ} (hAB : A.Coprime B)
    (ha : a ∈ A.divisors) (hb : b ∈ B.divisors) : (a * b).gcd A = a := by
  rw [Nat.mul_comm a b]
  exact Nat.gcd_mul_of_coprime_of_dvd
    (hAB.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hb))
    (Nat.dvd_of_mem_divisors ha)

theorem mass_mul_tail_le {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A.Coprime B) (r : ℝ) :
    (∑ a ∈ A.divisors, 1 / (a.totient : ℝ)) *
        (∑ b ∈ (B.divisors.filter (fun b : ℕ => r < (b : ℝ))), 1 / (b.totient : ℝ)) ≤
      ∑ d ∈ ((A * B).divisors.filter (fun d : ℕ => r < (d : ℝ))), 1 / (d.totient : ℝ) := by
  let tailB := B.divisors.filter (fun b : ℕ => r < (b : ℝ))
  let pairs := A.divisors.product tailB
  let prodPair : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  let w : ℕ → ℝ := fun d => 1 / (d.totient : ℝ)
  have hinj : Set.InjOn prodPair (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hcd)
    have hb' := (Finset.mem_filter.mp hb).1
    have hd' := (Finset.mem_filter.mp hd).1
    change a * b = c * d at he
    have hleft : a = c := calc
      a = (a * b).gcd A := (gcd_pair_left hAB ha hb').symm
      _ = (c * d).gcd A := congrArg (fun n : ℕ => n.gcd A) he
      _ = c := gcd_pair_left hAB hc hd'
    have hright : b = d := calc
      b = (b * a).gcd B := (gcd_pair_left hAB.symm hb' ha).symm
      _ = (d * c).gcd B := by rw [Nat.mul_comm b a, Nat.mul_comm d c, he]
      _ = d := gcd_pair_left hAB.symm hd' hc
    exact Prod.ext hleft hright
  have hsub : pairs.image prodPair ⊆ (A * B).divisors.filter (fun d : ℕ => r < (d : ℝ)) := by
    intro q hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hb', hbr⟩ := Finset.mem_filter.mp hb
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have hba : b ≤ a * b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b ha1
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb'),
          Nat.ne_of_gt (Nat.mul_pos hA hB)⟩,
        hbr.trans_le (by exact_mod_cast hba)⟩
  have hmass :
      (∑ z ∈ pairs, w (prodPair z)) =
        (∑ a ∈ A.divisors, w a) * (∑ b ∈ tailB, w b) := by
    calc
      _ = ∑ a ∈ A.divisors, ∑ b ∈ tailB, w (a * b) :=
        Finset.sum_product A.divisors tailB (fun z => w (prodPair z))
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hc := (hAB.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)
        simp only [w, Nat.totient_mul hc, Nat.cast_mul, one_div, mul_inv_rev] <;> ring
  change (∑ a ∈ A.divisors, w a) * (∑ b ∈ tailB, w b) ≤
    ∑ d ∈ ((A * B).divisors.filter (fun d : ℕ => r < (d : ℝ))), w d
  rw [← hmass, ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by dsimp [w]; positivity)

end GoldbachDivisorTail


open Finset

namespace GoldbachFiniteEulerProduct

theorem prime_band_product_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hrecip : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) :=
      (div_le_div_iff₀ hp1 hp0).2 (by linarith)
    calc
      (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
        field_simp
        ring
      _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := Real.add_one_le_exp _
      _ ≤ Real.exp (2 * (p : ℝ)⁻¹) :=
        Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hrecip)

theorem reciprocal_totient_divisor_sum_eq_prime_product (P : ℕ) (hP : Squarefree P) :
    (∑ d ∈ P.divisors, ((d.totient : ℕ) : ℝ)⁻¹) =
      ∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => ((d.totient : ℕ) : ℝ)⁻¹, by simp⟩
  have hm : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      change ((↑(a * b).totient : ℝ))⁻¹ = ((↑a.totient : ℝ))⁻¹ * ((↑b.totient : ℝ))⁻¹
      rw [Nat.totient_mul hab, Nat.cast_mul, mul_inv_rev, mul_comm]
  change (∑ d ∈ P.divisors, f d) = _
  rw [← hm.prodPrimeFactors_one_add_of_squarefree hP]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp1 : 1 ≤ p := hprime.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hpR : (p : ℝ) - 1 ≠ 0 := by linarith
  change 1 + ((↑p.totient : ℝ))⁻¹ = _
  rw [Nat.totient_prime hprime, Nat.cast_sub hp1, Nat.cast_one]
  field_simp
  ring

theorem reciprocal_totient_divisor_sum_eq (P : ℕ) (hP : Squarefree P) :
    ∑ d ∈ P.divisors, ((d.totient : ℕ) : ℝ)⁻¹ = (P : ℝ) / P.totient := by
  have hφ : P.totient = ∏ p ∈ P.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hP,
      Nat.div_self (Nat.pos_of_ne_zero hP.ne_zero), one_mul]
  rw [reciprocal_totient_divisor_sum_eq_prime_product P hP]
  calc
    (∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ P.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    _ = (P : ℝ) / P.totient := by
      rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hP, ← hφ]

theorem prime_band_reciprocal_totient_sum_le
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ d ∈ (∏ p ∈ S, p).divisors, ((d.totient : ℕ) : ℝ)⁻¹) ≤
      Real.exp (2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  have hP : Squarefree (∏ p ∈ S, p) :=
    squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq))
      (fun p hp => (hS p hp).prime.squarefree)
  rw [reciprocal_totient_divisor_sum_eq_prime_product _ hP, Nat.primeFactors_prod hS]
  exact prime_band_product_le S fun p hp => (hS p hp).two_le

end GoldbachFiniteEulerProduct


namespace Goldbach5eaPrimeTail

open Finset Filter Real GoldbachPrimePowerBand
open scoped Topology

noncomputable section

def primesThrough (y : ℝ) : Finset ℕ := (Ioc 0 ⌊y⌋₊).filter Nat.Prime
def primorialThrough (y : ℝ) : ℕ := ∏ p ∈ primesThrough y, p
def divisorMass (P : ℕ) : ℝ := ∑ d ∈ P.divisors, 1 / (d.totient : ℝ)
def tailMass (P : ℕ) (r : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => r < (d : ℝ)), 1 / (d.totient : ℝ)

private theorem squarefree_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq))
    (fun p hp => (hS p hp).prime.squarefree)

private theorem mass_mul {A B : ℕ} (ha : Squarefree A) (hb : Squarefree B)
    (hab : Squarefree (A * B)) (hcop : A.Coprime B) :
    divisorMass (A * B) = divisorMass A * divisorMass B := by
  unfold divisorMass
  simp only [one_div]
  rw [GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ ha,
    GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ hb,
    GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ hab,
    Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

private theorem high_band_in_large {y : ℝ} (hy : 1 ≤ y) (i : Fin 51) :
    highBand y i ⊆ (Ioc ⌊y ^ (2 / 5 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime := by
  intro p hp
  obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
  have hlo : (2 / 5 : ℝ) ≤ highBandLeft i := by
    unfold highBandLeft
    have hx : 0 ≤ (i.val : ℝ) / 255 := by positivity
    linarith
  have hhi := high_band_right_le_one i
  have hlo' := Nat.floor_mono (rpow_le_rpow_of_exponent_le hy hlo)
  have hhi' : ⌊y ^ highBandRight i⌋₊ ≤ ⌊y⌋₊ := by
    simpa only [rpow_one] using Nat.floor_mono (rpow_le_rpow_of_exponent_le hy hhi)
  obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpI
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo'.trans_lt hpl, hpu.trans hhi'⟩, hpPrime⟩

set_option maxHeartbeats 800000 in
/-- Large divisors carry a fixed positive fraction of the reciprocal-totient
mass of the full primorialThrough, given the inclusive Mertens limit. -/
theorem eventually_relative_primorial_tail {M : ℝ}
    (hM : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * divisorMass (primorialThrough y) ≤ tailMass (primorialThrough y) (y ^ (40 : ℝ)) := by
  let K : ℝ := exp (4 * log (5 / 2))
  let c : ℝ := highBandMassConstant / K
  have hK : K > 0 := exp_pos _
  have hc : c > 0 := div_pos high_band_mass_constant_pos hK
  refine ⟨c, hc, ?_⟩
  have hUL := eventually_reciprocal_band_bounds (a := (2 / 5 : ℝ)) (b := 1)
    (by norm_num) (by norm_num) hM
  filter_upwards [eventually_gt_atTop (1 : ℝ), hUL, eventually_high_band_mass hM] with y hy hu hl
  let S := primesThrough (y ^ (2 / 5 : ℝ))
  let T := (Ioc ⌊y ^ (2 / 5 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime
  let A : ℕ := ∏ p ∈ S, p
  let B : ℕ := ∏ p ∈ T, p
  have hs : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have ht : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp hp).2
  have ha : Squarefree A := squarefree_product hs
  have hb : Squarefree B := squarefree_product ht
  have hp : Squarefree (primorialThrough y) := squarefree_product fun p hp => (mem_filter.mp hp).2
  have hdis : Disjoint S T :=
    (Ioc_disjoint_Ioc_of_le (le_refl ⌊y ^ (2 / 5 : ℝ)⌋₊)).mono
      (filter_subset ..) (filter_subset ..)
  have hsplit : primorialThrough y = A * B := by
    have hfloor : ⌊y ^ (2 / 5 : ℝ)⌋₊ ≤ ⌊y⌋₊ := by
      simpa only [rpow_one] using Nat.floor_mono
        (rpow_le_rpow_of_exponent_le hy.le (show (2 / 5 : ℝ) ≤ 1 by norm_num))
    have hset : S ∪ T = primesThrough y := by
      unfold S T primesThrough
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hfloor]
    unfold primorialThrough A B
    rw [← hset, prod_union hdis]
  have hcop : A.Coprime B := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hs p hp) (ht q hq)).mpr
    intro he
    subst q
    exact Finset.disjoint_left.mp hdis hp hq
  have hApos : 0 < A := Nat.pos_of_ne_zero ha.ne_zero
  have hBpos : 0 < B := Nat.pos_of_ne_zero hb.ne_zero
  have hdiv : ∀ i p, p ∈ highBand y i → p ∣ B := by
    intro i p hp
    exact Finset.dvd_prod_of_mem id (high_band_in_large hy.le i hp)
  have hmass : highBandMassConstant ≤ tailMass B (y ^ (40 : ℝ)) :=
    hl.trans (GoldbachPrimeBands.prod_sums_le_divisor_mass (highBand y)
      (high_bands_pairwise_disjoint hy.le)
      (fun i p hp => ht p (high_band_in_large hy.le i hp))
      hBpos.ne' hdiv (fun d : ℕ => y ^ (40 : ℝ) < (d : ℝ))
      (fun f hf => chosen_product_large hy hf))
  have hBtotal : divisorMass B ≤ K := by
    have hsum : (∑ p ∈ T, (1 : ℝ) / p) ≤ 2 * log (5 / 2) := by
      simpa only [reciprocalPrimeBand, rpow_one, show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
        using hu.2
    have hp := GoldbachFiniteEulerProduct.prime_band_reciprocal_totient_sum_le T ht
    have hbexp : divisorMass B ≤ exp (2 * ∑ p ∈ T, (1 : ℝ) / p) := by
      simpa only [divisorMass, B, one_div] using hp
    exact hbexp.trans (exp_le_exp.mpr (by linarith only [hsum]))
  have hscaled : c * divisorMass B ≤ highBandMassConstant := by
    calc
      _ ≤ c * K := mul_le_mul_of_nonneg_left hBtotal hc.le
      _ = _ := div_mul_cancel₀ _ hK.ne'
  have hAtotal : 0 ≤ divisorMass A := by unfold divisorMass; positivity
  rw [hsplit, mass_mul ha hb (hsplit ▸ hp) hcop]
  calc
    c * (divisorMass A * divisorMass B) = divisorMass A * (c * divisorMass B) := by ring
    _ ≤ divisorMass A * highBandMassConstant := mul_le_mul_of_nonneg_left hscaled hAtotal
    _ ≤ divisorMass A * tailMass B (y ^ (40 : ℝ)) := mul_le_mul_of_nonneg_left hmass hAtotal
    _ ≤ tailMass (A * B) (y ^ (40 : ℝ)) := GoldbachDivisorTail.mass_mul_tail_le hApos hBpos hcop _

/-- The same positive proportion at the primorialThrough scale used for the arc average. -/
theorem eventually_logarithmic_primorial_tail {M : ℝ}
    (hM : Tendsto (fun x : ℝ => reciprocalPrimeSum x - log (log x)) atTop (𝓝 M)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * divisorMass (primorialThrough (log x ^ (1 / 10 : ℝ))) ≤
        tailMass (primorialThrough (log x ^ (1 / 10 : ℝ))) (log x ^ (4 : ℕ)) := by
  obtain ⟨c, hc, htail⟩ := eventually_relative_primorial_tail hM
  refine ⟨c, hc, ?_⟩
  have hs : Tendsto (fun x : ℝ => log x ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp tendsto_log_atTop
  have hx := hs.eventually htail
  filter_upwards [eventually_ge_atTop (1 : ℝ), hx] with x h1 h
  have he : (log x ^ (1 / 10 : ℝ)) ^ (40 : ℝ) = log x ^ (4 : ℕ) := by
    rw [← rpow_mul (log_nonneg h1), show (1 / 10 : ℝ) * 40 = 4 by norm_num]
    exact rpow_ofNat _ 4
  simpa only [he] using h

end
end Goldbach5eaPrimeTail



namespace Goldbach5eaPrimeTail

open Finset Filter Real
open scoped Topology

theorem primesThrough_eq_primesLE (y : ℝ) : primesThrough y = Nat.primesLE ⌊y⌋₊ := by
  ext p
  simp only [primesThrough, mem_filter, mem_Ioc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, hu⟩, hp⟩ => ⟨hu, hp⟩, fun ⟨hu, hp⟩ => ⟨⟨hp.pos, hu⟩, hp⟩⟩

theorem primorial_eq_natPrimorial (y : ℝ) : primorialThrough y = primorial ⌊y⌋₊ := by
  rw [primorialThrough, primesThrough_eq_primesLE, primorial_eq_prod_primesLE]

theorem primorialThrough_pos (y : ℝ) : 0 < primorialThrough y := by
  rw [primorial_eq_natPrimorial]
  exact primorial_pos _

theorem primorial_squarefree (y : ℝ) : Squarefree (primorialThrough y) := by
  rw [primorial_eq_natPrimorial]
  exact squarefree_primorial _

theorem primorial_even {y : ℝ} (hy : 2 ≤ y) : Even (primorialThrough y) := by
  rw [primorial_eq_natPrimorial, even_iff_two_dvd]
  exact Nat.prime_two.dvd_primorial_iff.mpr ((Nat.le_floor_iff (by linarith)).mpr hy)

theorem log_primorial_eq_theta (y : ℝ) : log (primorialThrough y : ℝ) = Chebyshev.theta y := by
  rw [primorial_eq_natPrimorial, primorial_eq_prod_primesLE, Nat.cast_prod,
    Chebyshev.theta_eq_sum_primesLE]
  exact Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero)

theorem log_primorial_le {y : ℝ} (hy : 0 ≤ y) : log (primorialThrough y : ℝ) ≤ 3 * y := by
  rw [log_primorial_eq_theta]
  exact (Chebyshev.theta_le_log4_mul_x hy).trans
    (mul_le_mul_of_nonneg_right (by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hy)

private theorem integer_euler_product {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ Ioc 1 n, (p : ℝ) / ((p : ℝ) - 1)) = (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn, ih, Nat.cast_succ, add_sub_cancel_right]
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp

/-- Bound the reciprocal-totient divisor mass using all integers as Euler factors. -/
theorem primorial_divisorMass_le {y : ℝ} (hy : 1 ≤ y) :
    divisorMass (primorialThrough y) ≤ y := by
  unfold divisorMass
  simp only [one_div]
  rw [GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq_prime_product _
    (primorial_squarefree _), primorial_eq_natPrimorial, primeFactors_primorial]
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Ioc 1 ⌊y⌋₊ :=
    fun p hp => mem_Ioc.mpr ⟨Nat.one_lt_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  have h1 : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hy
  calc
    _ ≤ ∏ p ∈ Ioc 1 ⌊y⌋₊, (p : ℝ) / ((p : ℝ) - 1) := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hp
        have hpr : (1 : ℝ) < p := Nat.cast_lt.mpr (Nat.one_lt_of_mem_primesLE hp)
        exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hpr.le)
      · intro p hp _
        have hpr : (1 : ℝ) < p := Nat.cast_lt.mpr (mem_Ioc.mp hp).1
        apply (le_div_iff₀ (sub_pos.mpr hpr)).mpr
        linarith
    _ = (⌊y⌋₊ : ℝ) := integer_euler_product h1
    _ ≤ y := Nat.floor_le (by linarith)

/-- The chosen primorialThrough is eventually bounded by every fixed positive power. -/
theorem eventually_log_primorial_properties {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℝ in atTop,
      let y := (log X) ^ (1 / 10 : ℝ)
      let P := primorialThrough y
      0 < P ∧ Squarefree P ∧ Even P ∧ log (P : ℝ) ≤ 3 * y ∧
        (P : ℝ) ≤ X ^ s ∧ divisorMass P ≤ y := by
  have hy : Tendsto (fun X : ℝ => log X ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp Real.tendsto_log_atTop
  have hz : Tendsto (fun X : ℝ => log X ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (9 / 10 : ℝ))).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hy.eventually_ge_atTop (2 : ℝ),
    hz.eventually_ge_atTop (3 / s)] with X hX hY hZ
  let y := log X ^ (1 / 10 : ℝ)
  let P := primorialThrough y
  have hL := Real.log_pos hX
  have hX0 := zero_lt_one.trans hX
  have hY0 : 0 ≤ y := by linarith
  have hlog := log_primorial_le hY0
  have hP := primorialThrough_pos y
  have hZ' : 3 ≤ s * log X ^ (9 / 10 : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hs).mp hZ
  have hscale : 3 * y ≤ s * log X := by
    calc
      _ ≤ (s * log X ^ (9 / 10 : ℝ)) * y := mul_le_mul_of_nonneg_right hZ' hY0
      _ = s * ((log X) ^ (9 / 10 : ℝ) * (log X) ^ (1 / 10 : ℝ)) := by dsimp [y]; ring
      _ = _ := by rw [← Real.rpow_add hL, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  refine ⟨hP, primorial_squarefree y, primorial_even hY, hlog, ?_,
    primorial_divisorMass_le (by linarith)⟩
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hP) (Real.rpow_pos_of_pos hX0 _)).mp
  rw [Real.log_rpow hX0]
  exact hlog.trans hscale

theorem eventually_log_primorial_sqrt :
    ∀ᶠ X : ℝ in atTop,
      let y := (log X) ^ (1 / 10 : ℝ)
      let P := primorialThrough y
      0 < P ∧ Squarefree P ∧ Even P ∧ log (P : ℝ) ≤ 3 * y ∧
        (P : ℝ) ≤ Real.sqrt X ∧ divisorMass P ≤ y := by
  simpa only [Real.sqrt_eq_rpow] using eventually_log_primorial_properties
    (s := (1 / 2 : ℝ)) (by norm_num)

end Goldbach5eaPrimeTail

end Goldbach5eaPrimorialSizeCheck

section Goldbach5eaStableSpineLog

namespace GoldbachNearSkirt

private theorem spine_log_from_upper {k n : ℕ}
    (hlo : 3 * 2 ^ k ≤ n) (hhi : n + 2 < 4 * 2 ^ k) :
    Nat.log 2 (n + 2) = k + 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    omega
  · rw [show k + 1 + 1 = k + 2 by omega, pow_add]
    change n + 2 < 2 ^ k * 4
    omega

/-- The binary-log cutoff stays fixed on the right-hand quarter of the spine. -/
theorem spine_log_two {k n Δ : ℕ} (hk : 3 ≤ k) (hΔ : Δ ≤ (3 * 2 ^ k) / 4)
    (hlo : 3 * 2 ^ k ≤ n) (hhi : n < 3 * 2 ^ k + Δ) :
    Nat.log 2 (n + 2) = k + 1 := by
  have hpow : 8 ≤ (2 : ℕ) ^ k := by
    exact Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
  exact spine_log_from_upper hlo (by omega)

/-- The closed version leaves room for the addition of two at the last endpoint. -/
theorem spine_log_two_closed {k n Δ : ℕ} (hk : 4 ≤ k) (hΔ : Δ ≤ (3 * 2 ^ k) / 4)
    (hlo : 3 * 2 ^ k ≤ n) (hhi : n ≤ 3 * 2 ^ k + Δ) :
    Nat.log 2 (n + 2) = k + 1 := by
  have hpow : 16 ≤ (2 : ℕ) ^ k := by
    exact Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
  exact spine_log_from_upper hlo (by omega)

/-- The squared log cutoff equals its value at the spine in the original indexing. -/
theorem spine_cutoff_eq {k n Δ : ℕ} (hk : 5 ≤ k) (hΔ : Δ ≤ (3 * 2 ^ (k - 1)) / 4)
    (hlo : 3 * 2 ^ (k - 1) ≤ n) (hhi : n ≤ 3 * 2 ^ (k - 1) + Δ) :
    (Nat.log 2 (n + 2)) ^ 2 = (Nat.log 2 (3 * 2 ^ (k - 1) + 2)) ^ 2 := by
  have hk' : 4 ≤ k - 1 := by omega
  have hn := spine_log_two_closed hk' hΔ hlo hhi
  have hN := spine_log_two_closed hk' hΔ (le_refl _) (Nat.le_add_right _ _)
  rw [hn, hN]

end GoldbachNearSkirt

end Goldbach5eaStableSpineLog

section Goldbach5eaSpineBlock

open Filter Finset GoldbachGridConvolution Goldbach5eaPrimeTail

namespace GoldbachNearSkirt

/-- The chosen spine gives a block of even targets with a frozen binary-log
cutoff and a large average full convolution. -/
theorem eventually_spine_prime_block {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop,
      let N : ℕ := 3 * 2 ^ k
      let y := Real.log (N : ℝ) ^ (1 / 10 : ℝ)
      let P := primorialThrough y
      let H := packetBlockLength N
      let Δ := packetTotalLength N
      0 < P ∧ Squarefree P ∧ Even P ∧ 0 < H ∧ Δ ≤ N/4 ∧
      ∃ X : ℕ, N ≤ X ∧ X + H ≤ N + Δ ∧ (grid X H P).Nonempty ∧
        (∀ n ∈ grid X H P, Even n ∧ Nat.log 2 (n+2) = k+1) ∧
        (1 - ε) * (N : ℝ) * (P : ℝ) / P.totient ≤
          (∑ n ∈ grid X H P,
            convolution (range (N + 1)) (range (N + 1)) gridPrimeWeight gridPrimeWeight n) /
            ((grid X H P).card : ℝ) := by
  let spine : ℕ → ℕ := fun k => 3 * 2 ^ k
  have hTop : Tendsto spine atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, ?_⟩
    intro k hk
    have hp : k < (2 : ℕ)^k := Nat.lt_two_pow_self
    dsimp only [spine]
    omega
  have hp := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hTop).eventually
    eventually_log_primorial_sqrt
  have hm := hTop.eventually (eventually_prime_grid_block_mean hε hε₁)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hp, hm] with k hk hp hm
  obtain ⟨hP, hsq, he, hLog, hs, _⟩ := hp
  obtain ⟨hΔ, hH, j, _, hEnd, hne, hMean⟩ := hm _ hP hLog hs
  let N := spine k
  let H := packetBlockLength N
  let Δ := packetTotalLength N
  let X := N + j * H
  have hNX : N ≤ X := Nat.le_add_right _ _
  refine ⟨hP, hsq, he, hH, hΔ, X, hNX, hEnd, hne, ?_, hMean⟩
  intro n hn
  obtain ⟨hI, hdvd⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
  exact ⟨even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hdvd),
    spine_log_two hk hΔ (hNX.trans hlo) (hhi.trans_le hEnd)⟩

end GoldbachNearSkirt

end Goldbach5eaSpineBlock

section Goldbach5eaSpineFourierBlock

/-!
Uses phase multiplication, continuity, and orthogonality from SaladDay's
AnalyticLargeSieve, PR #3535 (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

open Finset MeasureTheory

namespace GoldbachGridConvolution

open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable def coefficientWave (s : Finset ℕ) (u : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ s, (u p : ℂ) * Ex ((p : ℝ) * x)

theorem integral_product_eq_convolution (s t : Finset ℕ) (u v : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, coefficientWave s u x * coefficientWave t v x * Ex (-(n : ℝ) * x)) =
      (convolution s t u v n : ℂ) := by
  let k (p q : ℕ) : ℤ := (p : ℤ) + (q : ℤ) - (n : ℤ)
  let F (p q : ℕ) (x : ℝ) : ℂ :=
    ((u p : ℂ) * (v q : ℂ)) * Ex ((k p q : ℝ) * x)
  have hterm (p q : ℕ) : Continuous (F p q) :=
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hpoint (x : ℝ) :
      coefficientWave s u x * coefficientWave t v x * Ex (-(n : ℝ) * x) =
        ∑ p ∈ s, ∑ q ∈ t, F p q x := by
    simp only [coefficientWave]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    calc
      _ = ((u p : ℂ) * (v q : ℂ)) *
          (Ex ((p : ℝ) * x) * Ex ((q : ℝ) * x) * Ex (-(n : ℝ) * x)) := by ring
      _ = _ := by
        rw [← Ex_add, ← Ex_add]
        dsimp only [F, k]
        congr 2
        push_cast
        ring
  have hcollapse (p q : ℕ) :
      (∫ x in (0 : ℝ)..1, F p q x) = if p + q = n then (u p : ℂ) * (v q : ℂ) else 0 := by
    have ho : (∫ x in (0 : ℝ)..1, Ex ((k p q : ℝ) * x)) =
        if k p q = 0 then 1 else 0 := by simpa only [zero_add] using orth (k p q) 0
    have hk : k p q = 0 ↔ p + q = n := by dsimp only [k]; omega
    rw [show (∫ x in (0 : ℝ)..1, F p q x) =
        ((u p : ℂ) * (v q : ℂ)) * (∫ x in (0 : ℝ)..1, Ex ((k p q : ℝ) * x)) from
      intervalIntegral.integral_const_mul _ _]
    by_cases h : p + q = n <;> simp [ho, hk, h]
  rw [intervalIntegral.integral_congr (fun x _ => hpoint x)]
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_finsetSum _ (fun q _ => hterm p q)).intervalIntegrable _ _)]
  simp only [convolution, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hterm p q).intervalIntegrable _ _)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hcollapse]
  split_ifs <;> simp

theorem integral_product_re_eq_convolution (s t : Finset ℕ) (u v : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, coefficientWave s u x * coefficientWave t v x * Ex (-(n : ℝ) * x)).re =
      convolution s t u v n := by
  rw [integral_product_eq_convolution, Complex.ofReal_re]

theorem integral_square_re_eq_convolution (s : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (coefficientWave s u x) ^ 2 * Ex (-(n : ℝ) * x)).re =
      convolution s s u u n := by
  simpa only [pow_two] using integral_product_re_eq_convolution s s u u n

end GoldbachGridConvolution

open Filter Finset MeasureTheory GoldbachGridConvolution Goldbach5eaPrimeTail
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)
open scoped Interval

namespace GoldbachNearSkirt

/-- On the chosen block, the full Fourier coefficient averaged over the
even primorialThrough grid has the required lower bound. -/
theorem eventually_spine_fourier_block {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop,
      let N : ℕ := 3 * 2 ^ k
      let P := primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
      let H := packetBlockLength N
      let Δ := packetTotalLength N
      let S := coefficientWave (range (N + 1)) gridPrimeWeight
      0 < P ∧ Squarefree P ∧ Even P ∧ 0 < H ∧ Δ ≤ N/4 ∧
      ∃ X : ℕ, N ≤ X ∧ X + H ≤ N + Δ ∧ (grid X H P).Nonempty ∧
        (∀ n ∈ grid X H P, Even n ∧ Nat.log 2 (n+2) = k+1) ∧
        (1 - ε) * (N : ℝ) * (P : ℝ) / P.totient ≤
          (∑ n ∈ grid X H P, (∫ t in (0 : ℝ)..1, (S t)^2 * Ex (-(n : ℝ) * t)).re) /
            ((grid X H P).card : ℝ) := by
  simpa only [integral_square_re_eq_convolution] using eventually_spine_prime_block hε hε₁

end GoldbachNearSkirt

end Goldbach5eaSpineFourierBlock

section Goldbach5eaIntegratedGridAverage

open Finset MeasureTheory
open scoped Interval

namespace GoldbachNearSkirt

/-- Averaging over the target set multiplies the integrand by the
normalized sum of its phases. The same formula applies to masks. -/
theorem integral_mul_average {ι : Type*} (s : Finset ι) (F : ℝ → ℂ) (e : ι → ℝ → ℂ)
    (h : ∀ j ∈ s, IntervalIntegrable (fun t => F t * e j t) volume 0 1) :
    (∫ t in (0 : ℝ)..1, F t * ((∑ j ∈ s, e j t) / (s.card : ℂ))) =
      (∑ j ∈ s, ∫ t in (0 : ℝ)..1, F t * e j t) / (s.card : ℂ) := by
  simp only [div_eq_mul_inv]
  rw [← intervalIntegral.integral_finsetSum h, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_assoc, Finset.mul_sum]

theorem re_integral_mul_average {ι : Type*} (s : Finset ι) (F : ℝ → ℂ) (e : ι → ℝ → ℂ)
    (h : ∀ j ∈ s, IntervalIntegrable (fun t => F t * e j t) volume 0 1) :
    (∫ t in (0 : ℝ)..1, F t * ((∑ j ∈ s, e j t) / (s.card : ℂ))).re =
      (∑ j ∈ s, (∫ t in (0 : ℝ)..1, F t * e j t).re) / (s.card : ℝ) := by
  rw [integral_mul_average s F e h, Complex.div_natCast_re, Complex.re_sum]

end GoldbachNearSkirt

end Goldbach5eaIntegratedGridAverage

section Goldbach5eaGridGeometric

namespace GoldbachNearSkirt

open scoped BigOperators
open Finset

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_intCast (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

private theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem phase_nat_mul (j : ℕ) (t : ℝ) :
    phase ((j : ℝ) * t) = phase t ^ j := by
  induction j with
  | zero => simp [phase]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

private theorem chord_lower {s : ℝ} (hs : |s| ≤ (1 / 2 : ℝ)) :
    4 * |s| ≤ ‖phase s - 1‖ := by
  have hp := Real.pi_pos
  have hsmall : Real.pi * |s| ≤ Real.pi / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
  have hsin := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg s)) hsmall
  have hc : 2 * |s| ≤ Real.sin (Real.pi * |s|) := by
    convert hsin using 1
    field_simp [hp.ne']
  have habs : |Real.sin (Real.pi * s)| = Real.sin (Real.pi * |s|) := by
    by_cases h : 0 ≤ s
    · rw [abs_of_nonneg h] at hc ⊢
      exact abs_of_nonneg ((mul_nonneg (by norm_num) h).trans hc)
    · have hn : s < 0 := lt_of_not_ge h
      simp only [abs_of_neg hn, mul_neg, Real.sin_neg] at hc ⊢
      rw [abs_of_nonpos]
      linarith
  have hhalf : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, hhalf, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), habs]
  linarith

theorem chord_round_lower (t : ℝ) :
    4 * |t - (round t : ℝ)| ≤ ‖phase t - 1‖ := by
  have heq : t = (t - (round t : ℝ)) + (round t : ℝ) := by ring
  have hp : phase t = phase (t - (round t : ℝ)) := by
    calc
      phase t = phase ((t - (round t : ℝ)) + (round t : ℝ)) := congrArg phase heq
      _ = phase (t - (round t : ℝ)) := by rw [phase_add, phase_intCast, mul_one]
  rw [hp]
  exact chord_lower (abs_sub_round t)

theorem normalized_geometric_average_bound {M : ℕ} (hM : 0 < M) (offset t : ℝ)
    (hoff : 0 < |t - (round t : ℝ)|) :
    ‖(∑ j ∈ range M, phase (offset + (j : ℝ) * t)) / (M : ℂ)‖ ≤
      min 1 (1 / (2 * (M : ℝ) * |t - (round t : ℝ)|)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hch := chord_round_lower t
  have hden : 0 < ‖phase t - 1‖ := (mul_pos (by norm_num) hoff).trans_le hch
  have hne : phase t ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hden)
  rw [norm_div, Complex.norm_natCast]
  refine le_min ?_ ?_
  · apply (div_le_iff₀ hMr).2
    calc
      ‖∑ j ∈ range M, phase (offset + (j : ℝ) * t)‖ ≤
          ∑ j ∈ range M, ‖phase (offset + (j : ℝ) * t)‖ := norm_sum_le _ _
      _ = 1 * (M : ℝ) := by simp [norm_phase]
  · have hf : (∑ j ∈ range M, phase (offset + (j : ℝ) * t)) =
        phase offset * ((phase t ^ M - 1) / (phase t - 1)) := by
      simp_rw [phase_add, phase_nat_mul, ← Finset.mul_sum, geom_sum_eq hne]
    rw [hf, norm_mul, norm_phase, one_mul, norm_div]
    have hnum : ‖phase t ^ M - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖phase t ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow, norm_phase]; norm_num
    rw [div_div]
    apply (div_le_div_iff₀ (mul_pos hden hMr)
      (mul_pos (mul_pos (by norm_num) hMr) hoff)).2
    calc
      _ ≤ 2 * (2 * (M : ℝ) * |t - (round t : ℝ)|) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (4 * |t - (round t : ℝ)|) * (M : ℝ) := by ring
      _ ≤ ‖phase t - 1‖ * (M : ℝ) := mul_le_mul_of_nonneg_right hch hMr.le
      _ = _ := by ring

theorem normalized_progression_average_off_grid {M P : ℕ} (hM : 0 < M) (hP : 0 < P)
    (start t : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrid : ∀ a : ℤ, ρ ≤ |t - (a : ℝ) / (P : ℝ)|) :
    ‖(∑ j ∈ range M, phase (-((P : ℝ) * (start + j)) * t)) / (M : ℂ)‖ ≤
      1 / (2 * (M : ℝ) * (P : ℝ) * ρ) := by
  let u : ℝ := -(P : ℝ) * t
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hscale : (P : ℝ) * ρ ≤ |u - (round u : ℝ)| := by
    calc
      (P : ℝ) * ρ ≤ (P : ℝ) * |t - ((-round u : ℤ) : ℝ) / (P : ℝ)| :=
        mul_le_mul_of_nonneg_left (hgrid (-round u)) hPr.le
      _ = |(P : ℝ) * (t - ((-round u : ℤ) : ℝ) / (P : ℝ))| := by
        rw [abs_mul, abs_of_pos hPr]
      _ = |u - (round u : ℝ)| := by
        rw [← abs_neg (u - (round u : ℝ)), Int.cast_neg]
        congr 1
        dsimp only [u]
        field_simp [hPr.ne']
        ring
  have hoff : 0 < |u - (round u : ℝ)| := (mul_pos hPr hρ).trans_le hscale
  have hsum : (∑ j ∈ range M, phase (-((P : ℝ) * (start + j)) * t)) =
      ∑ j ∈ range M, phase (-(P : ℝ) * start * t + (j : ℝ) * u) := by
    apply sum_congr rfl
    intro j _
    congr 1
    dsimp [u]
    ring
  rw [hsum]
  apply ((normalized_geometric_average_bound hM (-(P : ℝ) * start * t) u hoff).trans
    (min_le_right _ _)).trans
  rw [mul_assoc (2 * (M : ℝ)) (P : ℝ) ρ]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left hscale (by positivity)

end GoldbachNearSkirt
namespace GoldbachNearSkirt

open Finset
open scoped BigOperators

/-- Counting consecutive multiples in a half-open block loses at most one modulus. -/
theorem grid_card_mul_ge_sub {X H P : ℕ} (hP : 0 < P) :
    H - P ≤ (GoldbachGridConvolution.grid X H P).card * P := by
  change H - P ≤ (intervalMultiples X (X + H) P).card * P
  have hlo := Nat.div_mul_le_self (X + P - 1) P
  have hdiv := Nat.div_add_mod (X + H + P - 1) P
  rw [Nat.mul_comm P ((X + H + P - 1) / P)] at hdiv
  have hmod := Nat.mod_lt (X + H + P - 1) hP
  rw [card_intervalMultiples hP, Nat.sub_mul]
  omega

/-- Rewrite the grid average as an average over a progression with no missing terms. -/
theorem normalized_grid_average_eq_progression {X H P : ℕ} (hP : 0 < P) (t : ℝ) :
    let M := (GoldbachGridConvolution.grid X H P).card
    let start := (X + P - 1) / P
    (∑ n ∈ GoldbachGridConvolution.grid X H P, phase (-(n : ℝ) * t)) / (M : ℂ) =
      (∑ j ∈ range M, phase (-((P : ℝ) * ((start : ℝ) + (j : ℝ))) * t)) / (M : ℂ) := by
  intro M start
  let finish := (X + H + P - 1) / P
  have hgrid : GoldbachGridConvolution.grid X H P = intervalMultiples X (X + H) P := rfl
  have hM : M = finish - start := by
    dsimp only [M, finish, start]
    rw [hgrid, card_intervalMultiples hP]
  have hsum : (∑ n ∈ GoldbachGridConvolution.grid X H P, phase (-(n : ℝ) * t)) =
      ∑ j ∈ range M, phase (-((P : ℝ) * ((start : ℝ) + (j : ℝ))) * t) := by
    calc
      _ = ∑ k ∈ Ico start finish, phase (-((k * P : ℕ) : ℝ) * t) := by
        simp only [hgrid, intervalMultiples_eq_map hP, Finset.sum_map]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      _ = _ := by
        rw [Finset.sum_Ico_eq_sum_range, ← hM]
        apply Finset.sum_congr rfl
        intro j _
        apply congrArg phase
        push_cast
        ring
  exact congrArg (fun z : ℂ => z / (M : ℂ)) hsum

/-- Away from the rational grid, a long enough block gains inverse block length. -/
theorem normalized_grid_average_off_grid {X H P : ℕ}
    (hP : 0 < P) (hH : 2 * P ≤ H) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrid : ∀ a : ℤ, ρ ≤ |t - (a : ℝ) / (P : ℝ)|) :
    ‖(∑ n ∈ GoldbachGridConvolution.grid X H P, phase (-(n : ℝ) * t)) /
        ((GoldbachGridConvolution.grid X H P).card : ℂ)‖ ≤ 1 / ((H : ℝ) * ρ) := by
  let M := (GoldbachGridConvolution.grid X H P).card
  have hCount : H - P ≤ M * P := grid_card_mul_ge_sub hP
  have hGeomDen : H ≤ 2 * (M * P) := by omega
  have hM : 0 < M := by
    by_contra h
    have hz : M = 0 := by omega
    rw [hz, zero_mul, mul_zero] at hGeomDen
    omega
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hh : (H : ℝ) ≤ 2 * (M : ℝ) * (P : ℝ) := by
    have h := (show (H : ℝ) ≤ ((2 * (M * P) : ℕ) : ℝ) by exact_mod_cast hGeomDen)
    push_cast at h
    simpa only [mul_assoc] using h
  rw [normalized_grid_average_eq_progression hP t]
  refine (normalized_progression_average_off_grid hM hP _ t hρ hgrid).trans ?_
  exact one_div_le_one_div_of_le (mul_pos hHpos hρ) (mul_le_mul_of_nonneg_right hh hρ.le)

end GoldbachNearSkirt

end Goldbach5eaGridGeometric

section Goldbach5eaMaskedExteriorEnergy

open Finset MeasureTheory
open scoped Interval
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex continuous_Ex parseval)
open GoldbachGridConvolution

namespace GoldbachNearSkirt

private theorem masked_intervalIntegrable {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (A.indicator f) volume 0 1 :=
  ⟨hf.1.indicator hA, hf.2.indicator hA⟩

theorem abs_re_masked_square_integral_le {A : Set ℝ} (hA : MeasurableSet A)
    {S K : ℝ → ℂ} (hS : Continuous S) (hK : Continuous K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ A, t ∈ Set.Icc (0 : ℝ) 1 → ‖K t‖ ≤ B) :
    |(∫ t in (0 : ℝ)..1, A.indicator (fun x => S x ^ 2 * K x) t).re| ≤
      B * (∫ t in (0 : ℝ)..1, ‖S t‖^2) := by
  have hi := masked_intervalIntegrable hA ((hS.pow 2 |>.mul hK).intervalIntegrable _ _)
  have hreal : Continuous (fun t => B * ‖S t‖^2) := by fun_prop
  refine (Complex.abs_re_le_norm _).trans
    ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hi.norm (hreal.intervalIntegrable _ _)
  intro t ht
  by_cases hAt : t ∈ A
  · rw [Set.indicator_of_mem hAt]
    change ‖S t ^ 2 * K t‖ ≤ _
    rw [norm_mul, norm_pow]
    simpa only [mul_comm B] using mul_le_mul_of_nonneg_left (h t hAt ht) (sq_nonneg _)
  · simp only [Set.indicator_of_notMem hAt, norm_zero]
    positivity

set_option maxHeartbeats 550000 in
/-- The exterior of the primorialThrough grid is controlled by the total Fourier
energy times the inverse-length bound for the normalized phase. -/
theorem abs_re_masked_grid_average_le {X H P : ℕ}
    (hP : 0 < P) (hH : 2*P ≤ H) (s : Finset ℕ) (w : ℕ → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 < ρ)
    (hout : ∀ t ∈ A, t ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℤ, ρ ≤ |t - (a : ℝ) / P|) :
    let S := coefficientWave s w
    let g := grid X H P
    |(∑ n ∈ g, (∫ t in (0 : ℝ)..1,
      A.indicator (fun x => S x ^ 2 * Ex (-(n : ℝ)*x)) t).re) / (g.card : ℝ)| ≤
      (1 / ((H : ℝ)*ρ)) * (∑ k ∈ s, (w k)^2) := by
  let S := coefficientWave s w
  let g := grid X H P
  let E (n : ℕ) (t : ℝ) := Ex (-(n : ℝ) * t)
  let K (t : ℝ) := (∑ n ∈ g, E n t) / (g.card : ℂ)
  have hS : Continuous S := by
    unfold S coefficientWave
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_Ex.comp (continuous_const.mul continuous_id))
  have he (n : ℕ) : Continuous (E n) :=
    continuous_Ex.comp (continuous_const.mul continuous_id)
  have hK : Continuous K :=
    (continuous_finsetSum _ fun n _ => he n).div_const _
  have hMask (F W : ℝ → ℂ) :
      (fun t => A.indicator F t * W t) = A.indicator (fun t => F t * W t) := by
    funext t
    by_cases ht : t ∈ A <;> simp [Set.indicator, ht]
  have hFI (n : ℕ) (_ : n ∈ g) :
      IntervalIntegrable (fun t => A.indicator (fun x => S x^2) t * E n t) volume 0 1 := by
    rw [hMask]
    exact masked_intervalIntegrable hA (((hS.pow 2).mul (he n)).intervalIntegrable _ _)
  have hInt := re_integral_mul_average g (A.indicator (fun t => S t^2)) E hFI
  change (∫ t in (0 : ℝ)..1, A.indicator (fun x => S x^2) t * K t).re =
    (∑ n ∈ g, (∫ t in (0 : ℝ)..1, A.indicator (fun x => S x^2) t * E n t).re) / (g.card : ℝ)
    at hInt
  simp only [hMask] at hInt
  change |(∑ n ∈ g, (∫ t in (0 : ℝ)..1, A.indicator (fun x => S x^2 * E n x) t).re) /
    (g.card : ℝ)| ≤ _
  rw [← hInt]
  have hOut (t : ℝ) (hAt : t ∈ A) (h01 : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖K t‖ ≤ 1 / ((H : ℝ) * ρ) := by
    have hm (z : ℝ) : phase z = Ex z := by
      unfold phase Ex
      rw [mul_comm]
    simpa only [hm, K, E, g] using
      normalized_grid_average_off_grid (X := X) hP hH t hρ (hout t hAt h01)
  have hParse : (∫ t in (0 : ℝ)..1, ‖S t‖^2) = ∑ k ∈ s, (w k)^2 := by
    simpa [S, coefficientWave, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (parseval s (fun k => (w k : ℂ)) (0 : ℝ))
  rw [← hParse]
  exact abs_re_masked_square_integral_le hA hS hK (by positivity) hOut

end GoldbachNearSkirt

end Goldbach5eaMaskedExteriorEnergy

section Goldbach5eaNonunitPrimeMass

open Finset

namespace GoldbachNearSkirt

theorem prime_log_sum_nonunit_residue_le (S : Finset ℕ) {P r : ℕ}
    (hP : 0 < P) (hr : ¬r.Coprime P) :
    (∑ p ∈ S with p.Prime ∧ p % P = r, Real.log (p : ℝ)) ≤ Real.log (P : ℝ) := by
  have hsub : S.filter (fun p => p.Prime ∧ p % P = r) ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨hprime, hmod⟩ := (Finset.mem_filter.mp hp).2
    have hdvd : p ∣ P := by
      by_contra h
      have hc : p.Coprime P := hprime.coprime_iff_not_dvd.mpr h
      apply hr
      change r.gcd P = 1
      rw [← hmod, ← Nat.gcd_rec P p, Nat.gcd_comm]
      exact hc
    exact Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hP.ne'⟩
  have hpos : (0 : ℝ) < ∏ p ∈ P.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ P.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ = Real.log (∏ p ∈ P.primeFactors, (p : ℝ)) :=
      (Real.log_prod (s := P.primeFactors) (f := fun p : ℕ => (p : ℝ)) fun p hp =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos : (0 : ℝ) < p).ne').symm
    _ ≤ Real.log (P : ℝ) := by
      apply Real.log_le_log hpos
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hP (Nat.prod_primeFactors_dvd P)

theorem prime_weight_nonunit_residue_le (S : Finset ℕ) {P r : ℕ}
    (hP : 0 < P) (hr : ¬r.Coprime P) :
    (∑ k ∈ S with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
      Real.log (P : ℝ) := by
  rw [← Finset.sum_filter]
  simpa only [Finset.filter_filter, and_comm] using prime_log_sum_nonunit_residue_le S hP hr

end GoldbachNearSkirt

end Goldbach5eaNonunitPrimeMass

section Goldbach5eaPrimeGridCollars

open scoped BigOperators

namespace GoldbachNearSkirt

theorem prime_grid_collar_integrals_le
    (s : Finset ℕ) {P : ℕ} (hP : 0 < P) (radius : ℕ → ℝ) {ρ K : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ a ∈ Finset.range P, 0 ≤ radius a ∧ radius a ≤ ρ)
    (hlog : Real.log (P : ℝ) ≤ K)
    (hUnits : ∀ r ∈ Finset.range P, r.Coprime P →
      (∑ p ∈ s with p % P = r, if p.Prime then Real.log (p : ℝ) else 0) ≤ K) :
    (∑ a ∈ Finset.range P, ∫ β in -(radius a)..radius a,
        ‖exponentialSum s (fun p => if p.Prime then Real.log (p : ℝ) else 0)
          ((a : ℝ) / P + β)‖ ^ 2) ≤
      2 * ρ * ((P : ℝ) * (K * ∑ p ∈ s, if p.Prime then Real.log (p : ℝ) else 0)) := by
  refine sum_grid_collar_integrals_le_of_residue_bound s _ hP ?_ radius hρ hr ?_
  · intro p _
    split_ifs with hp
    · apply Real.log_nonneg
      exact_mod_cast hp.one_lt.le
    · exact le_rfl
  · intro r hmem
    by_cases h : r.Coprime P
    · exact hUnits r hmem h
    · exact (prime_weight_nonunit_residue_le s hP h).trans hlog

end GoldbachNearSkirt

end Goldbach5eaPrimeGridCollars

section Goldbach5eaHighDenominatorCollars

open Finset

namespace GoldbachNearSkirt

theorem sum_prime_log_weights_eq_theta (N : ℕ) :
    (∑ p ∈ range (N+1), if p.Prime then Real.log (p : ℝ) else 0) =
      Chebyshev.theta (N : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
    Nat.range_succ_eq_Icc_zero]

theorem binary_cutoff_le_log_sq {N X : ℕ} (hN : 1 ≤ Real.log (N : ℝ))
    (hX : X ≤ 2*N) :
    ((Nat.log 2 (X+2) : ℝ) ^ 2) ≤ (9 / Real.log 2 ^ 2) * Real.log (N : ℝ) ^ 2 := by
  have hN' : (1 : ℝ) ≤ N := by
    by_contra! hn
    have hh := Real.log_nonpos (Nat.cast_nonneg N) hn.le
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2 : ℝ) ^ Nat.log 2 (X+2) ≤ ((X+2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X+2 ≠ 0)
  have hb := Real.log_le_log (by positivity : 0 < (2 : ℝ)^Nat.log 2 (X+2)) hp
  rw [Real.log_pow] at hb
  have h4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hX' : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hX
  have hbig : (((X+2 : ℕ) : ℝ)) ≤ 4 * (N : ℝ) := by
    push_cast
    linarith
  have hl := Real.log_le_log (show 0 < (((X+2 : ℕ) : ℝ)) from by positivity) hbig
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  have hnatlog : (Nat.log 2 (X+2) : ℝ) ≤ 3 * Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by linarith)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog 2).trans_eq
  rw [div_pow, mul_pow]
  ring

theorem log_modulus_le_mass {N P : ℕ} (hP : 0 < P)
    (hPs : (P : ℝ) ≤ Real.sqrt N) :
    Real.log (P : ℝ) ≤ (N : ℝ) / P.totient := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hφ0 : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP
  have ht : (P.totient : ℝ) ≤ P := by exact_mod_cast Nat.totient_le P
  have hsq := (pow_le_pow_left₀ hP0.le hPs 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg N))
  calc
    _ ≤ (P : ℝ) := by linarith [Real.log_le_sub_one_of_pos hP0]
    _ ≤ _ := (le_div_iff₀ hφ0).mpr <| calc
      _ ≤ (P : ℝ) * P := mul_le_mul_of_nonneg_left ht hP0.le
      _ ≤ _ := by simpa only [pow_two] using hsq

set_option maxHeartbeats 500000 in
/-- The large-denominator excluded centres can be bounded all at once by one
grid Parseval estimate. Radii at absent centres can be set to zero. -/
theorem major_denominator_collar_energy_le {N P X : ℕ} (hP : 0 < P)
    (hL : 1 ≤ Real.log (N : ℝ))
    (hNX : N ≤ X) (hXN : X ≤ 2*N) (hPs : (P : ℝ) ≤ Real.sqrt N)
    (hmp : (P : ℝ) / P.totient ≤ Real.log (N : ℝ))
    (radius : ℕ → ℝ)
    (hr : ∀ a ∈ range P, 0 ≤ radius a ∧ radius a ≤
      ((Nat.log 2 (X+2) : ℝ)^2) / ((X : ℝ) * Real.log (N : ℝ)^4))
    (hUnits : ∀ r ∈ range P, r.Coprime P →
      (∑ p ∈ range (N+1) with p % P = r, if p.Prime then Real.log (p : ℝ) else 0) ≤
        2 * (N : ℝ) / P.totient) :
    (∑ a ∈ range P, ∫ β in -(radius a)..radius a,
      ‖exponentialSum (range (N+1)) (fun p => if p.Prime then Real.log (p : ℝ) else 0)
        ((a : ℝ) / P + β)‖^2) ≤
      (108 / Real.log 2 ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
  let L := Real.log (N : ℝ)
  let C := 9 / Real.log (2 : ℝ)^2
  let Q := ((Nat.log 2 (X+2) : ℝ)^2)
  let ρ := Q / ((X : ℝ) * L^4)
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : 0 ≤ Q := sq_nonneg _
  have hφ : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP
  have hN0 : (0 : ℝ) < N := by
    by_contra! hh
    have h := Real.log_nonpos (Nat.cast_nonneg N) (hh.trans (by norm_num : (0 : ℝ) ≤ 1))
    linarith
  have hNX' : (N : ℝ) ≤ X := by exact_mod_cast hNX
  have hX0 := hN0.trans_le hNX'
  have hlog : Real.log (P : ℝ) ≤ 2 * (N : ℝ) / P.totient :=
    (log_modulus_le_mass hP hPs).trans
      (div_le_div_of_nonneg_right (by linarith) hφ.le)
  have hθ : (∑ p ∈ range (N+1), if p.Prime then Real.log (p : ℝ) else 0) ≤ 3 * (N : ℝ) := by
    rw [sum_prime_log_weights_eq_theta]
    refine (Chebyshev.theta_le_log4_mul_x hN0.le).trans (mul_le_mul_of_nonneg_right ?_ hN0.le)
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hρ : 0 ≤ ρ := div_nonneg hQ (by positivity)
  apply (prime_grid_collar_integrals_le (range (N+1)) hP radius hρ hr hlog hUnits).trans
  have hratio : (N : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hNX'
  have hCut : Q / L^4 ≤ C / L^2 := by
    calc
      _ ≤ (C * L^2) / L^4 :=
        div_le_div_of_nonneg_right (binary_cutoff_le_log_sq hL hXN) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ 2 * ρ * ((P : ℝ) * ((2 * (N : ℝ) / P.totient) * (3 * (N : ℝ)))) := by gcongr
    _ = 12 * (Q / L^4) * ((N : ℝ) / X) * ((P : ℝ) / P.totient) * (N : ℝ) := by
      dsimp only [ρ]
      ring
    _ ≤ 12 * (C / L^2) * 1 * L * (N : ℝ) := by gcongr
    _ = _ := by
      dsimp only [C, L]
      field_simp <;> ring

end GoldbachNearSkirt

end Goldbach5eaHighDenominatorCollars

section Goldbach5eaReducedGridHigh

open scoped BigOperators

namespace GoldbachReducedGrid

def reducedCenter (P q c : ℕ) : Prop :=
  0 < q ∧ q ∣ P ∧ c ≤ q ∧ c.Coprime q

def numerator (P : ℕ) (z : ℕ × ℕ) : ℕ :=
  z.2 * (P / z.1)

theorem exists_reduced_center {P a : ℕ} (hP : 0 < P) (ha : a ≤ P) :
    ∃ q c : ℕ, reducedCenter P q c ∧
      (a : ℝ) / (P : ℝ) = (c : ℝ) / (q : ℝ) := by
  let g := Nat.gcd a P
  let q := P / g
  let c := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hP
  have hqg : q * g = P := Nat.div_mul_cancel (Nat.gcd_dvd_right a P)
  have hcg : c * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a P)
  have hq : 0 < q := by
    by_contra! h
    have heq : q = 0 := Nat.eq_zero_of_le_zero h
    rw [heq, Nat.zero_mul] at hqg
    omega
  refine ⟨q, c, ⟨hq, ⟨g, hqg.symm⟩, Nat.div_le_div_right ha,
    Nat.coprime_div_gcd_div_gcd hg⟩, ?_⟩
  have hCross : a * q = c * P := calc
    a * q = (c * g) * q := by rw [hcg]
    _ = c * (q * g) := by ac_rfl
    _ = c * P := by rw [hqg]
  apply (div_eq_div_iff (Nat.cast_pos.mpr hP).ne' (Nat.cast_pos.mpr hq).ne').2
  exact_mod_cast hCross

theorem numerator_div {P q c : ℕ} (hP : 0 < P) (h : reducedCenter P q c) :
    (numerator P (q, c) : ℝ) / (P : ℝ) = (c : ℝ) / (q : ℝ) := by
  have hCross : numerator P (q, c) * q = c * P := by
    change (c * (P / q)) * q = c * P
    rw [Nat.mul_assoc, Nat.div_mul_cancel h.2.1]
  apply (div_eq_div_iff (Nat.cast_pos.mpr hP).ne' (Nat.cast_pos.mpr h.1).ne').2
  exact_mod_cast hCross

theorem numerator_lt_iff {P q c : ℕ} (hP : 0 < P) (h : reducedCenter P q c) :
    numerator P (q, c) < P ↔ c < q := by
  have hRealP : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hRealQ : 0 < (q : ℝ) := Nat.cast_pos.mpr h.1
  have ha : numerator P (q, c) < P ↔ (numerator P (q, c) : ℝ) < (P : ℝ) :=
    Nat.cast_lt.symm
  have hc : (c : ℝ) < (q : ℝ) ↔ c < q := Nat.cast_lt
  rw [ha, ← div_lt_one hRealP, numerator_div hP h, div_lt_one hRealQ, hc]

theorem numerator_injOn {P : ℕ} (hP : 0 < P) :
    Set.InjOn (numerator P) {z : ℕ × ℕ | reducedCenter P z.1 z.2} := by
  intro ⟨q, c⟩ hqc ⟨r, d⟩ hrd he
  change reducedCenter P q c at hqc
  change reducedCenter P r d at hrd
  have hRatio : (c : ℝ) / (q : ℝ) = (d : ℝ) / (r : ℝ) := calc
    _ = (numerator P (q, c) : ℝ) / (P : ℝ) := (numerator_div hP hqc).symm
    _ = (numerator P (r, d) : ℝ) / (P : ℝ) := by rw [he]
    _ = _ := numerator_div hP hrd
  have hCross : c * r = d * q := by
    have hReal := (div_eq_div_iff (Nat.cast_pos.mpr hqc.1).ne'
      (Nat.cast_pos.mpr hrd.1).ne').mp hRatio
    exact_mod_cast hReal
  have hDivQ : q ∣ r := hqc.2.2.2.symm.dvd_of_dvd_mul_left (hCross ▸ dvd_mul_left q d)
  have hDivR : r ∣ q := hrd.2.2.2.symm.dvd_of_dvd_mul_left (hCross.symm ▸ dvd_mul_left r c)
  obtain rfl := Nat.dvd_antisymm hDivQ hDivR
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hqc.1 hCross)

def halfOpenCenters (P : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 P).product (Finset.range P)).filter
    (fun z => z.1 ∣ P ∧ z.2 < z.1 ∧ z.2.Coprime z.1)

theorem mem_halfOpenCenters {P q c : ℕ} (hP : 0 < P) :
    (q, c) ∈ halfOpenCenters P ↔ reducedCenter P q c ∧ c < q := by
  simp only [halfOpenCenters, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hq, _⟩, _⟩, hdvd, hc, hco⟩
    exact ⟨⟨hq, hdvd, hc.le, hco⟩, hc⟩
  · rintro ⟨⟨hq, hdvd, _, hco⟩, hc⟩
    have hqP := Nat.le_of_dvd hP hdvd
    exact ⟨⟨⟨hq, hqP⟩, hc.trans_le hqP⟩, hdvd, hc, hco⟩

theorem image_halfOpenCenters {P : ℕ} (hP : 0 < P) :
    (halfOpenCenters P).image (numerator P) = Finset.range P := by
  ext a
  rw [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨q, c⟩, hz, rfl⟩
    obtain ⟨hCenter, hStrict⟩ := (mem_halfOpenCenters hP).mp hz
    exact (numerator_lt_iff hP hCenter).2 hStrict
  · intro ha
    obtain ⟨q, c, hCenter, hRatio⟩ := exists_reduced_center hP ha.le
    have he : numerator P (q, c) = a := by
      have he' := (div_left_inj₀ (Nat.cast_pos.mpr hP).ne').mp
        ((numerator_div hP hCenter).trans hRatio.symm)
      exact_mod_cast he'
    have hStrict := (numerator_lt_iff hP hCenter).1 (he.symm ▸ ha)
    exact ⟨(q, c), (mem_halfOpenCenters hP).2 ⟨hCenter, hStrict⟩, he⟩

theorem sum_halfOpenCenters {P : ℕ} (hP : 0 < P) {M : Type*} [AddCommMonoid M]
    (w : ℕ → M) :
    ∑ z ∈ halfOpenCenters P, w (numerator P z) = ∑ a ∈ Finset.range P, w a := by
  rw [← image_halfOpenCenters hP, Finset.sum_image]
  intro ⟨q, c⟩ hz ⟨r, d⟩ hz' he
  exact numerator_injOn hP ((mem_halfOpenCenters hP).mp hz).1
    ((mem_halfOpenCenters hP).mp hz').1 he

theorem le_dist_int_grid_of_outside {P : ℕ} {t ρ : ℝ} (hP : 0 < P)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ≤ 1 / (P : ℝ))
    (hOutside : ∀ q c, reducedCenter P q c → ρ ≤ |t - (c : ℝ) / (q : ℝ)|)
    (a : ℤ) : ρ ≤ |t - (a : ℝ) / (P : ℝ)| := by
  have hRealP : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  by_cases ha0 : 0 ≤ a
  · by_cases haP : a ≤ (P : ℤ)
    · have heInt : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      have heReal : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast heInt
      have haNat : a.toNat ≤ P := by exact_mod_cast (heInt.trans_le haP)
      obtain ⟨q, c, hCenter, hRatio⟩ := exists_reduced_center hP haNat
      rw [← heReal, hRatio]
      exact hOutside q c hCenter
    · have haP' : ((P : ℤ) + 1) ≤ a := by omega
      have haReal : (P : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast haP'
      have hDiv := div_le_div_of_nonneg_right haReal hRealP.le
      rw [add_div, div_self hRealP.ne'] at hDiv
      have hd : 1 / (P : ℝ) ≤ -(t - (a : ℝ) / (P : ℝ)) := by
        linarith only [ht.2, hDiv]
      exact hρ.trans (hd.trans (neg_le_abs _))
  · have ha' : a ≤ -1 := by omega
    have haReal : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
    have hDiv := div_le_div_of_nonneg_right haReal hRealP.le
    rw [neg_div] at hDiv
    have hd : 1 / (P : ℝ) ≤ t - (a : ℝ) / (P : ℝ) := by
      linarith only [ht.1, hDiv]
    exact hρ.trans (hd.trans (le_abs_self _))

theorem le_dist_int_grid_of_outside_tubes {P : ℕ} {t ρ : ℝ} (hP : 0 < P)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ≤ 1 / (P : ℝ)) (width : ℕ → ℝ)
    (hWidth : ∀ q, 0 < q → q ∣ P → ρ ≤ width q)
    (hOutside : ¬ ∃ q c, reducedCenter P q c ∧ |t - (c : ℝ) / (q : ℝ)| ≤ width q)
    (a : ℤ) : ρ ≤ |t - (a : ℝ) / (P : ℝ)| := by
  refine le_dist_int_grid_of_outside hP ht hρ (fun q c h => ?_) a
  have hlt : width q < |t - (c : ℝ) / (q : ℝ)| :=
    lt_of_not_ge (fun hd => hOutside ⟨q, c, h, hd⟩)
  exact (hWidth q h.1 h.2.1).trans hlt.le

end GoldbachReducedGrid
namespace GoldbachReducedGrid

def reducedDenominator (P a : ℕ) : ℕ :=
  P / Nat.gcd a P

theorem reducedDenominator_numerator {P q c : ℕ}
    (hP : 0 < P) (h : reducedCenter P q c) :
    reducedDenominator P (numerator P (q, c)) = q := by
  let g := P / q
  have hg : 0 < g := Nat.div_pos (Nat.le_of_dvd hP h.2.1) h.1
  have hqg : q * g = P := Nat.mul_div_cancel' h.2.1
  change P / Nat.gcd (c * g) P = q
  have hgcd : Nat.gcd (c * g) P = g := calc
    _ = Nat.gcd (c * g) (q * g) := congrArg (Nat.gcd (c * g)) hqg.symm
    _ = Nat.gcd c q * g := Nat.gcd_mul_right c g q
    _ = g := by rw [h.2.2.2.gcd_eq_one, one_mul]
  rw [hgcd]
  calc
    P / g = (q * g) / g := congrArg (fun n => n / g) hqg.symm
    _ = q := Nat.mul_div_cancel q hg

noncomputable def highCollarRadius (N X Q : ℝ) (P a : ℕ) : ℝ :=
  if Real.log N ^ 4 < (reducedDenominator P a : ℝ) then
    Q / ((reducedDenominator P a : ℝ) * X)
  else 0

theorem highCollarRadius_bounds {N X Q : ℝ} {P : ℕ}
    (hX : 0 < X) (hQ : 0 ≤ Q) (hLog : 0 < Real.log N ^ 4) (a : ℕ) :
    0 ≤ highCollarRadius N X Q P a ∧
      highCollarRadius N X Q P a ≤ Q / (X * Real.log N ^ 4) := by
  have hProduct : 0 < X * Real.log N ^ 4 := mul_pos hX hLog
  unfold highCollarRadius
  split_ifs with ha
  · refine ⟨div_nonneg hQ (mul_nonneg (Nat.cast_nonneg _) hX.le), ?_⟩
    apply div_le_div_of_nonneg_left hQ hProduct
    simpa only [mul_comm X] using mul_le_mul_of_nonneg_right ha.le hX.le
  · exact ⟨le_rfl, div_nonneg hQ hProduct.le⟩

theorem highCollarRadius_numerator {N X Q : ℝ} {P q c : ℕ}
    (hP : 0 < P) (h : reducedCenter P q c) (hHigh : Real.log N ^ 4 < (q : ℝ)) :
    highCollarRadius N X Q P (numerator P (q, c)) = Q / ((q : ℝ) * X) := by
  simp [highCollarRadius, reducedDenominator_numerator hP h, hHigh]

def highGridCollars (N X Q : ℝ) (P : ℕ) : Set ℝ :=
  ⋃ a ∈ Finset.range P,
    {t : ℝ | |t - (a : ℝ) / (P : ℝ)| ≤ highCollarRadius N X Q P a}

theorem mem_highGridCollars_of_reduced {N X Q t : ℝ} {P q c : ℕ}
    (hP : 0 < P) (hLog : 1 ≤ Real.log N ^ 4) (h : reducedCenter P q c)
    (hHigh : Real.log N ^ 4 < (q : ℝ))
    (ht : |t - (c : ℝ) / (q : ℝ)| ≤ Q / ((q : ℝ) * X)) :
    t ∈ highGridCollars N X Q P := by
  have hc : c < q := lt_of_le_of_ne h.2.2.1 (fun he => by
    have hOne : q = 1 := by simpa only [he, Nat.gcd_self] using h.2.2.2.gcd_eq_one
    have hq : (q : ℝ) ≤ Real.log N ^ 4 := by simpa only [hOne, Nat.cast_one] using hLog
    exact (not_lt_of_ge hq) hHigh)
  have ha : numerator P (q, c) ∈ Finset.range P :=
    Finset.mem_range.mpr ((numerator_lt_iff hP h).2 hc)
  exact Set.mem_iUnion.2 ⟨numerator P (q, c), Set.mem_iUnion.2 ⟨ha, by
    change |t - (numerator P (q, c) : ℝ) / (P : ℝ)| ≤
      highCollarRadius N X Q P (numerator P (q, c))
    rwa [numerator_div hP h, highCollarRadius_numerator hP h hHigh]⟩⟩

theorem high_reduced_collars_subset {N X Q : ℝ} {P : ℕ}
    (hP : 0 < P) (hLog : 1 ≤ Real.log N ^ 4) :
    {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧ Real.log N ^ 4 < (q : ℝ) ∧
      |t - (c : ℝ) / (q : ℝ)| ≤ Q / ((q : ℝ) * X)} ⊆ highGridCollars N X Q P := by
  rintro t ⟨q, c, h, hHigh, ht⟩
  exact mem_highGridCollars_of_reduced hP hLog h hHigh ht

end GoldbachReducedGrid

end Goldbach5eaReducedGridHigh

section Goldbach5eaOffGridScale

namespace GoldbachNearSkirt

open Filter Real
open scoped Topology

/-- The rectangular kernel outside the rational grid gains a power of the scale. -/
theorem off_grid_kernel_power_bound {N X P Q H : ℝ}
    (hN : 1 ≤ N) (hNX : N ≤ X) (hXN : X ≤ 2 * N)
    (hP : 0 < P) (hPN : P ≤ N ^ (1 / 100 : ℝ)) (hQ : 1 ≤ Q)
    (hH : N ^ (9 / 10 : ℝ) / 2 ≤ H) :
    1 / (H * (Q * X ^ (-(5 / 6 : ℝ)) / P)) ≤ 4 / N ^ (17 / 300 : ℝ) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hX0 : 0 < X := hN0.trans_le hNX
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hH0 : 0 < H := (by positivity : 0 < N ^ (9 / 10 : ℝ) / 2).trans_le hH
  have hXpow : X ^ (5 / 6 : ℝ) ≤ 2 * N ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ (2 * N) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow hX0.le hXN (by norm_num)
      _ = (2 : ℝ) ^ (5 / 6 : ℝ) * N ^ (5 / 6 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
        (by norm_num)) (by positivity)
  have hDen : N ^ (9 / 10 : ℝ) / 2 ≤ H * Q :=
    hH.trans (le_mul_of_one_le_right hH0.le hQ)
  have hExp : N ^ (5 / 6 : ℝ) * N ^ (1 / 100 : ℝ) * N ^ (17 / 300 : ℝ) = N ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    norm_num
  calc
    _ = P * X ^ (5 / 6 : ℝ) / (H * Q) := by
      rw [Real.rpow_neg hX0.le]
      have hpos : 0 < X ^ (5 / 6 : ℝ) := by positivity
      field_simp [hH0.ne', hQ0.ne', hP.ne', hpos.ne']
    _ ≤ N ^ (1 / 100 : ℝ) * (2 * N ^ (5 / 6 : ℝ)) / (N ^ (9 / 10 : ℝ) / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul hPN hXpow (by positivity) (by positivity))
        (by positivity) hDen
    _ = _ := by
      have hA : 0 < N ^ (5 / 6 : ℝ) := by positivity
      have hB : 0 < N ^ (1 / 100 : ℝ) := by positivity
      have hC : 0 < N ^ (17 / 300 : ℝ) := by positivity
      rw [← hExp]
      field_simp [hA.ne', hB.ne', hC.ne']
      <;> ring

/-- The outside-grid kernel times the elementary Fourier energy is at most
an arbitrarily small multiple of the scale, uniformly over the parameters. -/
theorem eventually_off_grid_scale_real {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ X P Q : ℝ, N ≤ X → X ≤ 2 * N →
      0 < P → P ≤ N ^ (1 / 100 : ℝ) → 1 ≤ Q →
      let H := ⌊N ^ (9 / 10 : ℝ)⌋₊
      let ρ := Q * X ^ (-(5 / 6 : ℝ)) / P
      0 < ρ ∧ 2 * P ≤ (H : ℝ) ∧
        1 / ((H : ℝ) * ρ) * (N + 1) * (log N)^2 ≤ ε * N := by
  have hLog := (isLittleO_log_rpow_rpow_atTop (s := (17 / 300 : ℝ)) 2
    (by norm_num)).def (show 0 < ε / 8 by positivity)
  have hHfloor := (tendsto_rpow_atTop (by norm_num : 0 < (9 / 10 : ℝ))).eventually_ge_atTop (2 : ℝ)
  have hRatio := (tendsto_rpow_atTop (by norm_num : 0 < (89 / 100 : ℝ))).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog, hHfloor, hRatio] with N hN hLog hR hRatio
  intro X P Q hNX hXN hP hPN hQ
  let H : ℕ := ⌊N ^ (9 / 10 : ℝ)⌋₊
  let ρ : ℝ := Q * X ^ (-(5 / 6 : ℝ)) / P
  change 0 < ρ ∧ 2 * P ≤ (H : ℝ) ∧ 1 / ((H : ℝ) * ρ) * (N + 1) * (log N)^2 ≤ ε * N
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hX0 : 0 < X := hN0.trans_le hNX
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hH : N ^ (9 / 10 : ℝ) / 2 ≤ (H : ℝ) := by
    have hf : N ^ (9 / 10 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf, hR]
  have hPower : 4 * N ^ (1 / 100 : ℝ) ≤ N ^ (9 / 10 : ℝ) := by
    calc
      _ ≤ N ^ (89 / 100 : ℝ) * N ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hRatio (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num
  have hP2 : 2 * P ≤ (H : ℝ) := by linarith only [hPower, hH, hPN]
  have hKernel : 1 / ((H : ℝ) * ρ) ≤ 4 / N ^ (17 / 300 : ℝ) :=
    off_grid_kernel_power_bound hN hNX hXN hP hPN hQ hH
  have hlog2 : (log N)^2 ≤ (ε / 8) * N ^ (17 / 300 : ℝ) := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (log N)),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] using hLog
  refine ⟨hρ, hP2, ?_⟩
  calc
    _ ≤ (4 / N ^ (17 / 300 : ℝ)) * (N + 1) * (log N)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKernel (by positivity)) (sq_nonneg _)
    _ ≤ (4 / N ^ (17 / 300 : ℝ)) * (2 * N) * ((ε / 8) * N ^ (17 / 300 : ℝ)) := by
      have hN1 : N + 1 ≤ 2 * N := by linarith only [hN]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hN1 (by positivity)) hlog2
        (sq_nonneg _) (by positivity)
    _ = _ := by
      have hp : 0 < N ^ (17 / 300 : ℝ) := by positivity
      field_simp [hp.ne']
      <;> ring

theorem eventually_off_grid_scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X P Q : ℕ, N ≤ X → X ≤ 2 * N →
      0 < P → (P : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) → 1 ≤ Q →
      let H := ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊
      let ρ := (Q : ℝ) * (X : ℝ) ^ (-(5 / 6 : ℝ)) / (P : ℝ)
      0 < ρ ∧ 2 * P ≤ H ∧
        1 / ((H : ℝ) * ρ) * ((N : ℝ) + 1) * (log (N : ℝ))^2 ≤ ε * N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_off_grid_scale_real hε)] with N hN
  intro X P Q hNX hXN hP hPN hQ
  obtain ⟨hρ, hLen, hBound⟩ := hN X P Q (by exact_mod_cast hNX) (by exact_mod_cast hXN)
    (by exact_mod_cast hP) hPN (by exact_mod_cast hQ)
  exact ⟨hρ, by exact_mod_cast hLen, hBound⟩

end GoldbachNearSkirt

end Goldbach5eaOffGridScale

section Goldbach5eaExteriorFinal

open Filter Finset MeasureTheory GoldbachGridConvolution Goldbach5eaPrimeTail GoldbachReducedGrid
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)
open scoped Interval

namespace GoldbachNearSkirt

def reducedGridTubes (P : ℕ) (width : ℕ → ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedCenter P q a ∧ |t - (a : ℝ)/q| ≤ width q}

theorem measurable_reducedGridTubes (P : ℕ) (width : ℕ → ℝ) :
    MeasurableSet (reducedGridTubes P width) := by
  classical
  let A (q a : ℕ) : Set ℝ :=
    if reducedCenter P q a then {t | |t - (a : ℝ)/q| ≤ width q} else ∅
  have hm (q a : ℕ) : MeasurableSet (A q a) := by
    unfold A
    split_ifs
    · exact measurableSet_le ((continuous_id.sub continuous_const).abs).measurable measurable_const
    · exact MeasurableSet.empty
  have heq : reducedGridTubes P width = ⋃ q, ⋃ a, A q a := by
    ext t
    simp only [reducedGridTubes, Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr
    intro q
    apply exists_congr
    intro a
    by_cases hh : reducedCenter P q a <;> simp [A, hh]
  rw [heq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hm q)

theorem eventually_cutoff_near_factor_le_one :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      ((Nat.log 2 (X+2) : ℝ)^2) * (X : ℝ)^(-(5/6 : ℝ)) ≤ 1 := by
  let C : ℝ := 9 / Real.log 2 ^ 2
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := hcast.eventually
    ((isLittleO_log_rpow_rpow_atTop (s := (5/6 : ℝ)) 2 (by norm_num)).bound
      (show 0 < 1 / C by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hg,
    (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop (1 : ℝ))]
    with N hN hh hL
  intro X hNX hXN
  change 1 ≤ Real.log (N : ℝ) at hL
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNX' : (N : ℝ) ≤ X := by exact_mod_cast hNX
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ (1/C) * ‖(N : ℝ) ^ (5/6 : ℝ)‖ at hh
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hh
  have hsm : Real.log (N : ℝ)^2 * (N : ℝ)^(-(5/6 : ℝ)) ≤ 1/C := by
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr hh
  calc
    _ ≤ (C * Real.log (N : ℝ)^2) * ((N : ℝ)^(-(5/6 : ℝ))) := by
      exact mul_le_mul (binary_cutoff_le_log_sq hL hXN)
        (Real.rpow_le_rpow_of_nonpos hN0 hNX' (by norm_num))
        (Real.rpow_nonneg (hN0.le.trans hNX') _) (by positivity)
    _ = C * (Real.log (N : ℝ)^2 * (N : ℝ)^(-(5/6 : ℝ))) := by ring
    _ ≤ C * (1/C) := mul_le_mul_of_nonneg_left hsm hC.le
    _ = 1 := by field_simp [hC.ne']

set_option maxHeartbeats 650000 in
/-- Exterior contribution of the actual grid for the frozen prime wave. -/
theorem eventually_primorial_exterior_average_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (Real.log (N : ℝ) ^ (1/10 : ℝ))
      let H := packetBlockLength N
      let Q := (Nat.log 2 (X+2))^2
      let width := fun q : ℕ => (Q : ℝ) * (X : ℝ)^(-(5/6 : ℝ)) / q
      let S := coefficientWave (range (N+1)) gridPrimeWeight
      let G := grid X H P
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ (reducedGridTubes P width)ᶜ →
        |(∑ n ∈ G, (∫ t in (0 : ℝ)..1,
            A.indicator (fun x => S x^2 * Ex (-(n : ℝ)*x)) t).re) /
          (G.card : ℝ)| ≤ ε * (N : ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := hc.eventually (eventually_log_primorial_properties (s := 1/100) (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp,
    eventually_cutoff_near_factor_le_one, eventually_off_grid_scale hε] with N hN hp hFactor hScale
  intro X hNX hXN
  let P := primorialThrough (Real.log (N : ℝ) ^ (1/10 : ℝ))
  let H := packetBlockLength N
  let Q := (Nat.log 2 (X+2))^2
  let V := (Q : ℝ) * (X : ℝ)^(-(5/6 : ℝ))
  let width := fun q : ℕ => V / q
  let ρ := width P
  obtain ⟨hP, _, _, _, hpow, _⟩ := hp
  have hQ : 1 ≤ Q := one_le_pow₀ (Nat.log_pos (by decide) (by omega))
  obtain ⟨hρ, hH, hBound⟩ := hScale X P Q hNX hXN hP hpow hQ
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hV1 : V ≤ 1 := by
    simpa only [V, Q, Nat.cast_pow] using hFactor X hNX hXN
  have hρmax : ρ ≤ 1/(P : ℝ) :=
    div_le_div_of_nonneg_right hV1 (Nat.cast_nonneg _)
  have hw (q : ℕ) (hq : 0 < q) (hqp : q ∣ P) : ρ ≤ width q :=
    div_le_div_of_nonneg_left hV (by exact_mod_cast hq)
      (by exact_mod_cast Nat.le_of_dvd hP hqp)
  dsimp only
  intro A hA hOutside
  have hOut (t : ℝ) (ht : t ∈ A) (ht01 : t ∈ Set.Icc (0 : ℝ) 1)
      (a : ℤ) : ρ ≤ |t - (a : ℝ)/P| :=
    le_dist_int_grid_of_outside_tubes hP ht01 hρmax width hw (hOutside ht) a
  have hE : (∑ p ∈ range (N+1), gridPrimeWeight p ^ 2) ≤
      ((N : ℝ) + 1) * Real.log (N : ℝ)^2 := by
    calc
      _ ≤ ∑ p ∈ range (N+1), Real.log (N : ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        unfold gridPrimeWeight
        split_ifs with hprime
        · have hpl : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hprime.pos)
              (by exact_mod_cast (show p ≤ N by simpa using mem_range.mp hp))
          exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)) hpl _
        · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (Real.log (N : ℝ))
      _ = _ := by simp
  apply (abs_re_masked_grid_average_le hP hH (range (N+1)) gridPrimeWeight hA hρ hOut).trans
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans (by simpa only [mul_assoc] using hBound)

end GoldbachNearSkirt

end Goldbach5eaExteriorFinal

section Goldbach5eaPrimorialUnitPrefix

open Filter Finset

namespace GoldbachNearSkirt

private theorem prime_log_prefix_le_theta (b P r : ℕ) :
    (∑ k ∈ range (b + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
      Chebyshev.theta (b : ℝ) := by
  classical
  have hsets : Icc 0 b = range (b + 1) := by ext k; simp
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, hsets]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro k _ _
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

private theorem prime_log_prefix_split {a b : ℕ} (hab : a ≤ b) (P r : ℕ) :
    (∑ k ∈ range (b + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) =
      (∑ k ∈ range (a + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) +
        ∑ k ∈ Ioc a b with k % P = r, if k.Prime then Real.log (k : ℝ) else 0 := by
  have hsets : range (a + 1) ∪ Ioc a b = range (b + 1) := by
    ext k
    simp only [mem_union, mem_range, mem_Ioc]
    omega
  have hdis : Disjoint (range (a + 1)) (Ioc a b) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    have h₁ := mem_range.mp hk₁
    have h₂ := (mem_Ioc.mp hk₂).1
    omega
  rw [← hsets, Finset.filter_union,
    Finset.sum_union (hdis.mono (filter_subset _ _) (filter_subset _ _))]

/-- A dyadic uniform upper estimate controls the full initial sum with an
additive square-root error from the small initial segment. -/
theorem prime_log_prefix_le_of_halving {N P r : ℕ} (hP : 0 < P)
    (hS : 2 ≤ Real.sqrt (N : ℝ))
    (hAP : ∀ a b : ℕ, Real.sqrt (N : ℝ) ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * a → b ≤ N →
      (∑ k ∈ Ioc a b with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
        ((b : ℝ) - a + (a : ℝ) / 4) / P.totient) :
    ∀ b : ℕ, b ≤ N →
      (∑ k ∈ range (b + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
        12 * Real.sqrt (N : ℝ) + (3 / 2 : ℝ) * b / P.totient := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    have hφ : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP
    by_cases hsmall : (b : ℝ) ≤ 4 * Real.sqrt (N : ℝ)
    · have hlog4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      calc
        _ ≤ Chebyshev.theta (b : ℝ) := prime_log_prefix_le_theta b P r
        _ ≤ Real.log 4 * (b : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg b)
        _ ≤ 3 * (b : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg b)
        _ ≤ 12 * Real.sqrt (N : ℝ) := by linarith
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · let a := (b + 2) / 2
      have hbig : 8 ≤ b := by
        have hbig' : (8 : ℝ) ≤ b := by linarith
        exact_mod_cast hbig'
      have ha : a < b := by dsimp [a]; omega
      have hdyadic : b + 1 ≤ 2 * a := by dsimp [a]; omega
      have h3a : 3 * a ≤ 2 * b := by dsimp [a]; omega
      have ha' : Real.sqrt (N : ℝ) ≤ (a : ℝ) := by
        have hh : (b : ℝ) + 1 ≤ 2 * (a : ℝ) := by exact_mod_cast hdyadic
        linarith
      have h3a' : (3 : ℝ) * a ≤ 2 * (b : ℝ) := by exact_mod_cast h3a
      rw [prime_log_prefix_split ha.le P r]
      calc
        _ ≤ (12 * Real.sqrt (N : ℝ) + (3 / 2 : ℝ) * a / P.totient) +
              ((b : ℝ) - a + (a : ℝ) / 4) / P.totient := add_le_add (ih a ha (ha.le.trans hb))
            (hAP a b ha' (Nat.succ_le_of_lt ha) hdyadic hb)
        _ = 12 * Real.sqrt (N : ℝ) +
            ((3 / 2 : ℝ) * a + ((b : ℝ) - a + (a : ℝ) / 4)) / P.totient := by
          rw [add_div]
          ring
        _ ≤ _ := by
          have hc : (3 / 2 : ℝ) * a + ((b : ℝ) - a + (a : ℝ) / 4) ≤
              (3 / 2 : ℝ) * b := by linarith only [h3a']
          exact add_le_add le_rfl (div_le_div_of_nonneg_right hc hφ.le)

/-- For the logarithmic primorialThrough, every unit class has a uniform prime-log
initial sum bound by twice its expected main term. -/
theorem eventually_primorial_unit_prime_log_prefix_le :
    ∀ᶠ N : ℕ in atTop,
      let P := Goldbach5eaPrimeTail.primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
      ∀ r : ℕ, r < P → r.Coprime P →
        (∑ k ∈ range (N + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
          2 * (N : ℝ) / P.totient := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_prime_log_interval_error_small_log_modulus (A := 6) (J := 2)
      (by norm_num) (by norm_num))
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hP := hNat.eventually
    (Goldbach5eaPrimeTail.eventually_log_primorial_properties
      (s := (1 / 4 : ℝ)) (by norm_num))
  have hS := (Real.tendsto_sqrt_atTop.comp hNat).eventually
    (eventually_ge_atTop (max 2 T))
  have hL := (Real.tendsto_log_atTop.comp hNat).eventually (eventually_ge_atTop (4 : ℝ))
  have hQ := ((tendsto_rpow_atTop (y := (1 / 4 : ℝ)) (by norm_num)).comp hNat).eventually
    (eventually_ge_atTop (24 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hP, hS, hL, hQ]
    with N hN hP hS hL hQ
  let P := Goldbach5eaPrimeTail.primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
  change 4 ≤ Real.log (N : ℝ) at hL
  obtain ⟨hPpos, _, _, hPlog, hPpow, _⟩ := hP
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS' : 2 ≤ Real.sqrt (N : ℝ) := (le_max_left 2 T).trans hS
  have hφ : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hPpos
  have hφQ : (P.totient : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    (by exact_mod_cast Nat.totient_le P : (P.totient : ℝ) ≤ P).trans hPpow
  have hAbs : 12 * Real.sqrt (N : ℝ) ≤ ((N : ℝ) / 2) / P.totient := by
    apply (le_div_iff₀ hφ).mpr
    have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
        (N : ℝ) ^ (1 / 4 : ℝ) = N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNr, ← Real.rpow_add hNr]
      norm_num
    calc
      _ ≤ 12 * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hφQ (by positivity)
      _ ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
          (N : ℝ) ^ (1 / 4 : ℝ)) / 2 := by
        have hh := mul_le_mul_of_nonneg_right
          (show (24 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) from hQ)
          (show 0 ≤ Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) by positivity)
        nlinarith only [hh]
      _ = _ := by rw [hpow]
  change ∀ r : ℕ, r < P → r.Coprime P →
    (∑ k ∈ range (N + 1) with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
      2 * (N : ℝ) / P.totient
  intro r hr hcop
  have hAP (a b : ℕ) (ha : Real.sqrt (N : ℝ) ≤ a)
      (hab : a + 1 ≤ b) (hba : b + 1 ≤ 2 * a) (_hb : b ≤ N) :
      (∑ k ∈ Ioc a b with k % P = r, if k.Prime then Real.log (k : ℝ) else 0) ≤
        ((b : ℝ) - a + (a : ℝ) / 4) / P.totient := by
    have haT : T ≤ (a : ℝ) := ((le_max_right 2 T).trans hS).trans ha
    have hlog : Real.log (N : ℝ) / 2 ≤ Real.log (a : ℝ) := by
      rw [← Real.log_sqrt hNr.le]
      exact Real.log_le_log (by linarith) ha
    have hℓ : 2 ≤ Real.log (a : ℝ) := by
      have hh : 4 ≤ Real.log (N : ℝ) := hL
      linarith
    have hlog2 : Real.log (N : ℝ) ≤ 2 * Real.log (a : ℝ) := by linarith
    have htwo : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
    have hplog' : Real.log (P : ℝ) ≤ 6 * Real.log (a : ℝ) ^ (1 / 10 : ℝ) := by
      calc
        _ ≤ 3 * Real.log (N : ℝ) ^ (1 / 10 : ℝ) := hPlog
        _ ≤ 3 * (2 * Real.log (a : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hlog2 (by norm_num))
            (by norm_num)
        _ = (3 * (2 : ℝ) ^ (1 / 10 : ℝ)) * Real.log (a : ℝ) ^ (1 / 10 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have he := hT (a : ℝ) haT P r a b hPpos hr hcop hplog' le_rfl
      (by exact_mod_cast hab) (by exact_mod_cast hba)
    have herr : (a : ℝ) / ((P.totient : ℝ) * Real.log (a : ℝ) ^ (2 : ℝ)) ≤
        ((a : ℝ) / 4) / P.totient := by
      rw [Real.rpow_two, div_div]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity)
      have hfour : (4 : ℝ) ≤ Real.log (a : ℝ) ^ 2 := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hℓ 2
      simpa only [mul_comm (4 : ℝ)] using mul_le_mul_of_nonneg_left hfour hφ.le
    rw [add_div]
    linarith only [(abs_le.mp he).2, herr]
  calc
    _ ≤ 12 * Real.sqrt (N : ℝ) + (3 / 2 : ℝ) * N / P.totient :=
      prime_log_prefix_le_of_halving hPpos hS' hAP N le_rfl
    _ ≤ (N : ℝ) / 2 / P.totient + (3 / 2 : ℝ) * N / P.totient := add_le_add hAbs le_rfl
    _ = _ := by ring

end GoldbachNearSkirt

end Goldbach5eaPrimorialUnitPrefix

section Goldbach5eaPrimorialCollarSmallness

open Filter Finset Goldbach5eaPrimeTail

namespace GoldbachNearSkirt

theorem eventually_high_denominator_collar_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
      ∀ radius : ℕ → ℝ,
        (∀ a ∈ range P, 0 ≤ radius a ∧ radius a ≤
          ((Nat.log 2 (X+2) : ℝ)^2) / ((X : ℝ) * Real.log (N : ℝ)^4)) →
        (∑ a ∈ range P, ∫ β in -(radius a)..radius a,
          ‖exponentialSum (range (N+1)) (fun p => if p.Prime then Real.log (p : ℝ) else 0)
            ((a : ℝ) / P + β)‖^2) ≤ ε * (N : ℝ) := by
  let C := 108 / Real.log (2 : ℝ)^2
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hp := hcast.eventually eventually_log_primorial_sqrt
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    hlog.eventually (eventually_ge_atTop (C/ε)), hp,
    eventually_primorial_unit_prime_log_prefix_le] with N hL hLε hP hUnits
  intro X hNX hXN
  let L := Real.log (N : ℝ)
  let P := primorialThrough (L ^ (1 / 10 : ℝ))
  change 1 ≤ L at hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  change C / ε ≤ L at hLε
  obtain ⟨hP0, hsq, _, _, hPs, hMass⟩ := hP
  have hmass_eq : divisorMass P = (P : ℝ) / P.totient := by
    simpa only [divisorMass, one_div] using
      GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq P hsq
  have hml : (P : ℝ) / P.totient ≤ L := by
    rw [← hmass_eq]
    apply hMass.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hC : C / L ≤ ε := (div_le_iff₀ hL0).mpr <|
    by simpa only [mul_comm] using (div_le_iff₀ hε).mp hLε
  dsimp only
  intro radius hr
  refine (major_denominator_collar_energy_le hP0 hL hNX hXN hPs hml radius hr
    (fun r hr hcr => hUnits r (mem_range.mp hr) hcr)).trans ?_
  change C * ((N : ℝ) / L) ≤ ε * (N : ℝ)
  calc
    _ = (C/L) * (N : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N)

end GoldbachNearSkirt

end Goldbach5eaPrimorialCollarSmallness

section Goldbach5eaCollarUnion

open MeasureTheory

namespace GoldbachNearSkirt

/-- Union of the closed intervals indexed by a finite family of centres and radii. -/
def collarUnion {ι : Type*} (s : Finset ι) (c r : ι → ℝ) : Set ℝ :=
  ⋃ a ∈ s, Set.Icc (c a - r a) (c a + r a)

theorem measurableSet_collarUnion {ι : Type*} (s : Finset ι) (c r : ι → ℝ) :
    MeasurableSet (collarUnion s c r) :=
  Finset.measurableSet_biUnion s fun _ _ => measurableSet_Icc

/-- Bound the energy over a covered measurable set by the sum over all
collars. Overlaps and intervals extending beyond `[0,1]` are allowed. -/
theorem interval_integral_indicator_le_collar_sum {ι : Type*}
    (s : Finset ι) (c r : ι → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (hr : ∀ a ∈ s, 0 ≤ r a)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hcover : A ∩ Set.Icc (0 : ℝ) 1 ⊆ collarUnion s c r) :
    (∫ x in (0 : ℝ)..1, A.indicator F x) ≤
      ∑ a ∈ s, ∫ β in -(r a)..r a, F (c a + β) := by
  classical
  let J (a : ι) : Set ℝ := Set.Icc (c a - r a) (c a + r a)
  have hJ (a : ι) : MeasurableSet (J a) := measurableSet_Icc
  have hFint : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable _ _
  have hFindicator (B : Set ℝ) (hB : MeasurableSet B) :
      IntervalIntegrable (B.indicator F) volume 0 1 :=
    ⟨hFint.1.indicator hB, hFint.2.indicator hB⟩
  have hsumInt : IntervalIntegrable (fun x => ∑ a ∈ s, (J a).indicator F x) volume 0 1 := by
    convert (IntervalIntegrable.sum s (fun a _ => hFindicator (J a) (hJ a))) using 1
    funext x
    rw [Finset.sum_apply]
  have hJ0 (a : ι) (x : ℝ) : 0 ≤ (J a).indicator F x := by
    by_cases hx : x ∈ J a
    · simpa only [Set.indicator_of_mem hx] using hF0 x
    · simp only [Set.indicator_of_notMem hx, le_refl]
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ∑ a ∈ s, (J a).indicator F x := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hFindicator A hA) hsumInt ?_
      intro x hx
      by_cases hxA : x ∈ A
      · have hxU := hcover ⟨hxA, hx⟩
        simp only [collarUnion, Set.mem_iUnion] at hxU
        obtain ⟨a, ha, hxJ⟩ := hxU
        rw [Set.indicator_of_mem hxA]
        calc
          F x = (J a).indicator F x := by rw [Set.indicator_of_mem (show x ∈ J a from hxJ)]
          _ ≤ _ := Finset.single_le_sum (fun i _ => hJ0 i x) ha
      · rw [Set.indicator_of_notMem hxA]
        exact Finset.sum_nonneg fun a _ => hJ0 a x
    _ = ∑ a ∈ s, ∫ x in (0 : ℝ)..1, (J a).indicator F x :=
      intervalIntegral.integral_finsetSum fun a _ => hFindicator (J a) (hJ a)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hrad : c a - r a ≤ c a + r a := by linarith [hr a ha]
      calc
        _ = ∫ x in Set.Ioc (0 : ℝ) 1 ∩ J a, F x := by
          rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator (hJ a)]
        _ ≤ ∫ x in J a, F x :=
          setIntegral_mono_set hF.integrableOn_Icc (ae_of_all _ hF0)
            (Set.inter_subset_right.eventuallySubset)
        _ = ∫ β in -(r a)..r a, F (c a + β) := by
          change (∫ x in Set.Icc (c a - r a) (c a + r a), F x) = _
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrad,
            intervalIntegral.integral_comp_add_left]
          rw [show c a - r a = c a + -(r a) by ring, add_comm (c a) (r a)]

theorem interval_integral_collar_union_le {ι : Type*}
    (s : Finset ι) (c r : ι → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (hr : ∀ a ∈ s, 0 ≤ r a) :
    (∫ x in (0 : ℝ)..1, (collarUnion s c r).indicator F x) ≤
      ∑ a ∈ s, ∫ β in -(r a)..r a, F (c a + β) :=
  interval_integral_indicator_le_collar_sum s c r F hF hF0 hr
    (measurableSet_collarUnion s c r) Set.inter_subset_left

end GoldbachNearSkirt

end Goldbach5eaCollarUnion

section Goldbach5eaHighMaskEnergy

open Filter Finset MeasureTheory GoldbachReducedGrid Goldbach5eaPrimeTail
open scoped Interval

namespace GoldbachNearSkirt

noncomputable def highExcludedCollars (N X P : ℕ) : Set ℝ :=
  {t | ∃ q c : ℕ, reducedCenter P q c ∧ Real.log (N : ℝ)^4 < (q : ℝ) ∧
    |t - (c : ℝ)/(q : ℝ)| ≤ ((Nat.log 2 (X+2) : ℝ)^2) / ((q : ℝ) * X)}

theorem measurable_highExcludedCollars (N X P : ℕ) :
    MeasurableSet (highExcludedCollars N X P) := by
  classical
  let A (q c : ℕ) : Set ℝ := if reducedCenter P q c ∧ Real.log (N : ℝ)^4 < (q : ℝ) then
    {t | |t - (c : ℝ)/(q : ℝ)| ≤ ((Nat.log 2 (X+2) : ℝ)^2) / ((q : ℝ)*X)}
    else ∅
  have hA (q c : ℕ) : MeasurableSet (A q c) := by
    unfold A
    split_ifs
    · apply measurableSet_le _ measurable_const
      exact ((continuous_id.sub continuous_const).abs).measurable
    · exact MeasurableSet.empty
  have hEq : highExcludedCollars N X P = ⋃ q, ⋃ c, A q c := by
    ext t
    simp only [highExcludedCollars, Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr
    intro q
    apply exists_congr
    intro c
    unfold A
    by_cases hc : reducedCenter P q c ∧ Real.log (N : ℝ)^4 < (q : ℝ)
    · simp [hc.1, hc.2]
    · rw [if_neg hc]
      constructor
      · exact fun hh => (hc ⟨hh.1, hh.2.1⟩).elim
      · simp
  rw [hEq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hA q)

theorem eventually_highExcludedCollars_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
      let S := exponentialSum (range (N+1)) (fun p => if p.Prime then Real.log (p : ℝ) else 0)
      (∫ t in (0 : ℝ)..1, (highExcludedCollars N X P).indicator (fun x => ‖S x‖^2) t) ≤
        ε * (N : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := hcast.eventually eventually_log_primorial_sqrt
  have hLog := (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp, hLog,
    eventually_high_denominator_collar_energy_le hε] with N hN hp hL hSmall
  intro X hNX hXN
  let L := Real.log (N : ℝ)
  let P := primorialThrough (L ^ (1 / 10 : ℝ))
  let Q := ((Nat.log 2 (X+2) : ℝ)^2)
  let R := highCollarRadius (N : ℝ) (X : ℝ) Q P
  let F := fun t => ‖exponentialSum (range (N+1))
    (fun p => if p.Prime then Real.log (p : ℝ) else 0) t‖ ^ 2
  change 1 ≤ L at hL
  obtain ⟨hP, _, _, _, _, _⟩ := hp
  have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hL
  have hR (a : ℕ) : 0 ≤ R a ∧ R a ≤ Q / ((X : ℝ) * L^4) :=
    highCollarRadius_bounds hX (sq_nonneg _) (by linarith : 0 < L^4) a
  have hF : Continuous F := by
    simpa only [F, zero_add] using continuous_norm_sq_exponentialSum (range (N+1))
      (fun p => if p.Prime then Real.log (p : ℝ) else 0) (0 : ℝ)
  have hcover : highExcludedCollars N X P ∩ Set.Icc (0 : ℝ) 1 ⊆
      collarUnion (range P) (fun a => (a : ℝ) / P) R := by
    intro t ht
    have hg := high_reduced_collars_subset (N := (N : ℝ)) (X := (X : ℝ)) (Q := Q) hP hL4 ht.1
    simp only [highGridCollars, Set.mem_iUnion, Set.mem_ofPred_eq] at hg
    obtain ⟨a, ha, hta⟩ := hg
    apply Set.mem_iUnion.mpr
    refine ⟨a, Set.mem_iUnion.mpr ⟨ha, ?_⟩⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp hta
    exact ⟨by linarith, by linarith⟩
  change (∫ t in (0 : ℝ)..1, (highExcludedCollars N X P).indicator F t) ≤ _
  refine (interval_integral_indicator_le_collar_sum (range P)
    (fun a => (a : ℝ) / P) R F hF (fun _ => sq_nonneg _)
    (fun a _ => (hR a).1) (measurable_highExcludedCollars N X P) hcover).trans ?_
  exact hSmall X hNX hXN R (fun a _ => hR a)

end GoldbachNearSkirt

end Goldbach5eaHighMaskEnergy

section Goldbach5eaSkirtGeometry

namespace GoldbachSkirtGeometry

def reducedWithin (cap q a : ℕ) : Prop :=
  1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧ a.Coprime q

def arcs (cap : ℕ) (width : ℕ → ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedWithin cap q a ∧ |t - (a : ℝ) / (q : ℝ)| ≤ width q}

def uniqueCenters (cap : ℕ) (width : ℕ → ℝ) : Prop :=
  ∀ (t : ℝ) (q a r b : ℕ), reducedWithin cap q a → reducedWithin cap r b →
    |t - (a : ℝ) / (q : ℝ)| ≤ width q → |t - (b : ℝ) / (r : ℝ)| ≤ width r →
      q = r ∧ a = b

private theorem reducedWithin_mono {Q U q a : ℕ} (hQU : Q ≤ U)
    (h : reducedWithin Q q a) : reducedWithin U q a :=
  ⟨h.1, h.2.1.trans hQU, h.2.2⟩

theorem near_skirt_eq {Q U : ℕ} (hQU : Q ≤ U)
    (narrow wide near : ℕ → ℝ) (hNarrow : ∀ q, narrow q ≤ wide q)
    (hNear : ∀ q, near q ≤ wide q) (hUnique : uniqueCenters U wide) :
    ((arcs U wide \ arcs U narrow) \ (arcs Q wide \ arcs Q narrow)) ∩ arcs U near =
      {t | ∃ q a : ℕ, reducedWithin U q a ∧ Q < q ∧
        narrow q < |t - (a : ℝ) / (q : ℝ)| ∧ |t - (a : ℝ) / (q : ℝ)| ≤ near q} := by
  ext t
  constructor
  · rintro ⟨⟨⟨_, hNotNarrow⟩, hNotLow⟩, q, a, hqa, hdist⟩
    have hgt : Q < q := by
      by_contra! hqQ
      apply hNotLow
      refine ⟨⟨q, a, ⟨hqa.1, hqQ, hqa.2.2⟩, hdist.trans (hNear q)⟩, ?_⟩
      rintro ⟨r, b, hr, hb⟩
      exact hNotNarrow ⟨r, b, reducedWithin_mono hQU hr, hb⟩
    have hlo : narrow q < |t - (a : ℝ) / (q : ℝ)| :=
      lt_of_not_ge (fun h => hNotNarrow ⟨q, a, hqa, h⟩)
    exact ⟨q, a, hqa, hgt, hlo, hdist⟩
  · rintro ⟨q, a, hqa, hgt, hlo, hhi⟩
    have hw := hhi.trans (hNear q)
    refine ⟨⟨⟨⟨q, a, hqa, hw⟩, ?_⟩, ?_⟩, ⟨q, a, hqa, hhi⟩⟩
    · rintro ⟨r, b, hrb, hdist⟩
      obtain ⟨hqr, hab⟩ := hUnique t q a r b hqa hrb hw (hdist.trans (hNarrow r))
      subst r
      subst b
      exact (not_le_of_gt hlo) hdist
    · rintro ⟨⟨r, b, hrb, hdist⟩, _⟩
      obtain ⟨hqr, _⟩ := hUnique t q a r b hqa (reducedWithin_mono hQU hrb) hw hdist
      subst r
      exact (not_le_of_gt hgt) hrb.2.1

/-- Rational separation adapted from GoldbachWideArcs.reduced_centers_eq_of_common_point
in LowSkirtFromShortProgressions. The original proof credits goldbach-proofs PR 153. -/
theorem unique_centers_of_budget {n W U : ℕ} (hBudget : 2 * W * U < n) :
    uniqueCenters U (fun q => (W : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  intro t q a r b hqa hrb ha hb
  have hq : 1 ≤ q := hqa.1
  have hr : 1 ≤ r := hrb.1
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hSmall : W * r + W * q < n := by
    nlinarith only [hBudget, Nat.mul_le_mul_left W hrb.2.1, Nat.mul_le_mul_left W hqa.2.1]
  have hRadii : (W : ℝ) / (q * n) + W / (r * n) < 1 / (q * r) := calc
    _ = ((W : ℝ) * r + W * q) / (q * r * n) := by field_simp
    _ < (n : ℝ) / (q * r * n) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hSmall)
    _ = _ := by field_simp
  have hEq : a * r = b * q := by
    by_contra hNe
    have hSep : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - b / r| := by
      rw [show (a : ℝ) / q - b / r = (a * r - b * q) / (q * r) by field_simp,
        abs_div, abs_of_pos (mul_pos hqR hrR)]
      apply (div_le_div_iff_of_pos_right (mul_pos hqR hrR)).mpr
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · have hgap : (a : ℝ) * r + 1 ≤ (b : ℝ) * q := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith only [hgap, neg_le_abs ((a : ℝ) * r - b * q)]
      · have hgap : (b : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith only [hgap, le_abs_self ((a : ℝ) * r - b * q)]
    have hTri := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
    rw [abs_sub_comm ((a : ℝ) / q) t] at hTri
    linarith only [hSep, hRadii, hTri, ha, hb]
  have hDivQ : q ∣ r := hqa.2.2.2.symm.dvd_of_dvd_mul_left (hEq ▸ dvd_mul_left q b)
  have hDivR : r ∣ q := hrb.2.2.2.symm.dvd_of_dvd_mul_left (hEq.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hDivQ hDivR
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq hEq⟩

theorem frozen_skirt_eq {n Q U : ℕ}
    (hU : U = ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) (hQU : Q ≤ U)
    (hBudget : 2 * (256 * U * Q) * U < n) :
    let narrow : ℕ → ℝ := fun q => (Q : ℝ) / ((q : ℝ) * (n : ℝ))
    let wide : ℕ → ℝ := fun q => ((256 * U * Q : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))
    let near : ℕ → ℝ := fun q =>
      (Q : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
    ((arcs U wide \ arcs U narrow) \ (arcs Q wide \ arcs Q narrow)) ∩ arcs U near =
      {t | ∃ q a : ℕ, reducedWithin U q a ∧ Q < q ∧
        narrow q < |t - (a : ℝ) / (q : ℝ)| ∧ |t - (a : ℝ) / (q : ℝ)| ≤ near q} := by
  dsimp only
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hroot : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hU₁ : 1 ≤ U := by
    rw [hU, Nat.le_floor_iff (by positivity)]
    simpa using hroot
  have hUR : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU₁
  have hFloor : (n : ℝ) ^ (1 / 3 : ℝ) < (U : ℝ) + 1 := by
    rw [hU]
    exact Nat.lt_floor_add_one _
  have hpow : (n : ℝ) ^ (1 / 6 : ℝ) ≤ 256 * (U : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)).trans
      (by linarith only [hFloor, hUR])
  refine near_skirt_eq hQU _ _ _ ?_ ?_ (unique_centers_of_budget hBudget)
  · intro q
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    conv_lhs => rw [← one_mul (Q : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hUR]) (Nat.cast_nonneg Q)
  · intro q
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    calc
      _ ≤ (Q : ℝ) * (256 * (U : ℝ)) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q)
      _ = _ := by ring

end GoldbachSkirtGeometry

end Goldbach5eaSkirtGeometry

section Goldbach5eaSkirtBudget

open Filter
open scoped Topology

namespace GoldbachSkirtBudget

/-- The two frozen skirt cutoff inequalities. The logarithmic estimate and the
wide-width budget adapt GoldbachWideArcs.eventually_wide_arc_budget in
LowSkirtFromShortProgressions at revision ffba36315ee518883f0019900c478ea5b4137be4. -/
theorem eventually_frozen_skirt_budget :
    ∃ T : ℕ, ∀ n ≥ T,
      let Q := (Nat.log 2 (n + 2)) ^ 2
      let U := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      Q ≤ U ∧ 2 * (256 * U * Q) * U < n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / x ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 3) 2 (by norm_num)).tendsto_div_nhds_zero
    have hpow (x : ℝ) : Real.log x ^ (2 : ℝ) = Real.log x ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log x) 2
    simpa only [hpow] using h
  have hseq := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε : 0 < c ^ 2 / 512 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hseq.eventually_lt_const hε)
  refine ⟨max T 2, ?_⟩
  intro n hn Q U
  have hnT : T ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnPos : 0 < (n : ℝ) := by linarith
  let z := (n : ℝ) ^ (1 / 3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hnPos _
  have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlogbase := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (n + 2)) hpow
  rw [Real.log_pow] at hlogbase
  have hlogplus : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hcomp : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      push_cast
      nlinarith only [hnR, sq_nonneg ((n : ℝ) - 2)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < ((n + 2 : ℕ) : ℝ)) hcomp
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.log (n : ℝ) / c := by
    apply (le_div_iff₀ hc).2
    dsimp [c]
    linarith only [hlogbase, hlogplus]
  have hsmall : Real.log (n : ℝ) ^ 2 / z < c ^ 2 / 512 := hT n hnT
  have hscaled : 512 * (Real.log (n : ℝ) / c) ^ 2 < z := by
    have h1 := (div_lt_iff₀ hz).1 hsmall
    have h2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 512)).1
      (show Real.log (n : ℝ) ^ 2 < c ^ 2 * z / 512 by simpa only [div_mul_eq_mul_div] using h1)
    rw [div_pow, ← mul_div_assoc]
    apply (div_lt_iff₀ (sq_pos_of_pos hc)).2
    simpa only [mul_comm] using h2
  have hQ : (512 : ℝ) * (Q : ℝ) < z := by
    have hsq : (Q : ℝ) ≤ (Real.log (n : ℝ) / c) ^ 2 := by
      dsimp [Q]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hnatlog _
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_lt hscaled
  have hU : (U : ℝ) ≤ z := Nat.floor_le hz.le
  have hz3 : z * z ^ 2 = (n : ℝ) := by
    have heq : z ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
      norm_num
    rw [heq]
    dsimp [z]
    rw [← Real.rpow_add hnPos]
    norm_num
  have hProduct : (512 : ℝ) * (Q : ℝ) * (U : ℝ) ^ 2 < (n : ℝ) := calc
    _ ≤ 512 * (Q : ℝ) * z ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU _) (by positivity)
    _ < z * z ^ 2 := mul_lt_mul_of_pos_right hQ (sq_pos_of_pos hz)
    _ = _ := hz3
  have hnat : 512 * Q * U ^ 2 < n := by exact_mod_cast hProduct
  constructor
  · have hQbound : (Q : ℝ) ≤ z := by linarith only [hQ, Nat.cast_nonneg (α := ℝ) Q]
    exact (Nat.le_floor_iff hz.le).2 hQbound
  · rw [show 2 * (256 * U * Q) * U = 512 * Q * U ^ 2 by ring]
    exact hnat

end GoldbachSkirtBudget

end Goldbach5eaSkirtBudget

section Goldbach5eaPrimorialFitsBlock

open Filter Goldbach5eaPrimeTail

namespace GoldbachNearSkirt

theorem eventually_primorial_fits_block :
    ∀ᶠ N : ℕ in atTop,
      let P := primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
      2 * P ≤ packetBlockLength N ∧
        ∀ X : ℕ, N ≤ X → P ≤ ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  have ca := tendsto_natCast_atTop_atTop (R := ℝ)
  have hP := ca.eventually (eventually_log_primorial_properties (s := (1 / 4 : ℝ)) (by norm_num))
  have hr := ((tendsto_rpow_atTop (y := (2 / 5 : ℝ)) (by norm_num)).comp ca).eventually
    (eventually_ge_atTop (4 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hP, hr] with N hN hP hr
  let P := primorialThrough (Real.log (N : ℝ) ^ (1 / 10 : ℝ))
  obtain ⟨_, _, _, _, hPs, _⟩ := hP
  change 4 ≤ (N : ℝ) ^ (2 / 5 : ℝ) at hr
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hPhalf : (P : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hPs.trans (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num))
  have hh : 4 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
    apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ))).trans_eq
    rw [← Real.rpow_add hN0]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold packetBlockLength
    apply Nat.le_floor
    push_cast
    linarith [Real.rpow_nonneg hN0.le (1 / 2 : ℝ)]
  · intro X hNX
    have hNX' : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hNX
    apply Nat.le_floor
    exact hPs.trans ((Real.rpow_le_rpow_of_exponent_le hN' (by norm_num : (1/4 : ℝ) ≤ 1/3)).trans
      (Real.rpow_le_rpow hN0.le hNX' (by norm_num)))

end GoldbachNearSkirt

end Goldbach5eaPrimorialFitsBlock

section Goldbach5eaFrozenComplementCover

namespace GoldbachSkirtGeometry

open GoldbachReducedGrid

theorem reduced_grid_complement_cover {Q U P : ℕ} {B : ℝ} {skirt : Set ℝ}
    (hP : 0 < P) (hPU : P ≤ U) (hQB : (Q : ℝ) ≤ B) (narrow near : ℕ → ℝ)
    (hSkirt : ∀ (t : ℝ) (q c : ℕ), reducedWithin U q c → Q < q →
      narrow q < |t - (c : ℝ) / (q : ℝ)| →
      |t - (c : ℝ) / (q : ℝ)| ≤ near q → t ∈ skirt) :
    skirtᶜ ∩ {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧
      |t - (c : ℝ) / (q : ℝ)| ≤ near q} ⊆
      {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧ B < (q : ℝ) ∧
        |t - (c : ℝ) / (q : ℝ)| ≤ narrow q} ∪
      {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧ (q : ℝ) ≤ B ∧
        |t - (c : ℝ) / (q : ℝ)| ≤ near q} := by
  rintro t ⟨htOff, q, c, hCenter, htNear⟩
  by_cases hSmall : (q : ℝ) ≤ B
  · exact Or.inr ⟨q, c, hCenter, hSmall, htNear⟩
  · have hHigh : B < (q : ℝ) := lt_of_not_ge hSmall
    have hqQ : Q < q := by exact_mod_cast hQB.trans_lt hHigh
    have hqP : q ≤ P := Nat.le_of_dvd hP hCenter.2.1
    have hWithin : reducedWithin U q c := ⟨hCenter.1, hqP.trans hPU, hCenter.2.2⟩
    refine Or.inl ⟨q, c, hCenter, hHigh, le_of_not_gt ?_⟩
    exact fun htNarrow => htOff (hSkirt t q c hWithin hqQ htNarrow htNear)

theorem frozen_near_width_eq {X : ℝ} (hX : 0 < X) (Q q : ℝ) :
    Q * X ^ (-(5 / 6 : ℝ)) / q = Q * X ^ (1 / 6 : ℝ) / (q * X) := by
  rw [show -(5 / 6 : ℝ) = 1 / 6 - 1 by norm_num, Real.rpow_sub hX,
    Real.rpow_one, ← mul_div_assoc, div_div, mul_comm X q]

theorem frozen_grid_complement_cover {X Q U P : ℕ} {B : ℝ}
    (hU : U = ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊) (hQU : Q ≤ U)
    (hBudget : 2 * (256 * U * Q) * U < X)
    (hP : 0 < P) (hPU : P ≤ U) (hQB : (Q : ℝ) ≤ B) :
    let narrow : ℕ → ℝ := fun q => (Q : ℝ) / ((q : ℝ) * (X : ℝ))
    let wide : ℕ → ℝ := fun q => ((256 * U * Q : ℕ) : ℝ) / ((q : ℝ) * (X : ℝ))
    let frozenNear : ℕ → ℝ := fun q =>
      (Q : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (X : ℝ))
    let near : ℕ → ℝ := fun q => (Q : ℝ) * (X : ℝ) ^ (-(5 / 6 : ℝ)) / (q : ℝ)
    let skirt := ((arcs U wide \ arcs U narrow) \ (arcs Q wide \ arcs Q narrow)) ∩
      arcs U frozenNear
    skirtᶜ ∩ {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧
      |t - (c : ℝ) / (q : ℝ)| ≤ near q} ⊆
      {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧ B < (q : ℝ) ∧
        |t - (c : ℝ) / (q : ℝ)| ≤ narrow q} ∪
      {t : ℝ | ∃ q c : ℕ, reducedCenter P q c ∧ (q : ℝ) ≤ B ∧
        |t - (c : ℝ) / (q : ℝ)| ≤ near q} := by
  dsimp only
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  refine reduced_grid_complement_cover hP hPU hQB _ _ ?_
  intro t q c hWithin hqQ hNarrow hNear
  have hFrozen := frozen_skirt_eq hU hQU hBudget
  dsimp only at hFrozen
  rw [hFrozen]
  refine ⟨q, c, hWithin, hqQ, hNarrow, ?_⟩
  rwa [← frozen_near_width_eq hX]

end GoldbachSkirtGeometry

open Filter MeasureTheory Goldbach5eaPrimeTail GoldbachReducedGrid GoldbachSkirtGeometry
open scoped Topology

namespace GoldbachNearSkirt

noncomputable def frozenSkirt (X : ℕ) : Set ℝ :=
  let Q := (Nat.log 2 (X+2))^2
  let U := ⌊(X : ℝ)^(1/3 : ℝ)⌋₊
  let narrow := fun q : ℕ => (Q : ℝ) / ((q : ℝ) * X)
  let wide := fun q : ℕ => ((256 * U * Q : ℕ) : ℝ) / ((q : ℝ) * X)
  let near := fun q : ℕ => (Q : ℝ) * (X : ℝ)^(1/6 : ℝ) / ((q : ℝ) * X)
  ((arcs U wide \ arcs U narrow) \ (arcs Q wide \ arcs Q narrow)) ∩ arcs U near

noncomputable def frozenGridWidth (X q : ℕ) : ℝ :=
  ((Nat.log 2 (X+2) : ℝ)^2) * (X : ℝ)^(-(5/6 : ℝ)) / q

noncomputable def smallGridTubes (N X P : ℕ) : Set ℝ :=
  {t | ∃ q c : ℕ, reducedCenter P q c ∧ (q : ℝ) ≤ Real.log (N : ℝ)^4 ∧
    |t - (c : ℝ)/q| ≤ frozenGridWidth X q}

private theorem measurable_center_tubes (qualifies : ℕ → ℕ → Prop) (width : ℕ → ℝ) :
    MeasurableSet {t : ℝ | ∃ q c : ℕ, qualifies q c ∧ |t - (c : ℝ)/q| ≤ width q} := by
  classical
  let cells (q c : ℕ) : Set ℝ :=
    if qualifies q c then {t | |t - (c : ℝ)/q| ≤ width q} else ∅
  have hm (q c : ℕ) : MeasurableSet (cells q c) := by
    unfold cells
    split_ifs
    · exact measurableSet_le ((continuous_id.sub continuous_const).abs).measurable measurable_const
    · exact MeasurableSet.empty
  have hCells : {t : ℝ | ∃ q c : ℕ, qualifies q c ∧ |t - (c : ℝ)/q| ≤ width q} =
      ⋃ q, ⋃ c, cells q c := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr
    intro q
    apply exists_congr
    intro c
    by_cases h : qualifies q c <;> simp [cells, h]
  rw [hCells]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hm q)

theorem measurable_smallGridTubes (N X P : ℕ) :
    MeasurableSet (smallGridTubes N X P) := by
  simpa only [smallGridTubes, and_assoc] using
    measurable_center_tubes (fun q c => reducedCenter P q c ∧ (q : ℝ) ≤ Real.log (N : ℝ)^4)
      (frozenGridWidth X)

theorem measurable_frozenSkirt (X : ℕ) : MeasurableSet (frozenSkirt X) := by
  have ha (cap : ℕ) (w : ℕ → ℝ) : MeasurableSet (arcs cap w) :=
    measurable_center_tubes (reducedWithin cap) w
  unfold frozenSkirt
  exact (((ha _ _).diff (ha _ _)).diff ((ha _ _).diff (ha _ _))).inter (ha _ _)

theorem eventually_frozen_grid_complement_cover :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (Real.log (N : ℝ)^(1/10 : ℝ))
      (frozenSkirt X)ᶜ ∩ reducedGridTubes P (frozenGridWidth X) ⊆
        highExcludedCollars N X P ∪ smallGridTubes N X P := by
  let C : ℝ := 9 / Real.log 2 ^ 2
  obtain ⟨T, hT⟩ := GoldbachSkirtBudget.eventually_frozen_skirt_budget
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hP := hcast.eventually eventually_log_primorial_sqrt
  have hlogs := (Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_ge_atTop (max 1 C))
  filter_upwards [eventually_ge_atTop T, hP, hlogs, eventually_primorial_fits_block]
    with N hNT hP hL hfit
  intro X hNX hXN
  let Q := (Nat.log 2 (X+2))^2
  let U := ⌊(X : ℝ)^(1/3 : ℝ)⌋₊
  let P := primorialThrough (Real.log (N : ℝ)^(1/10 : ℝ))
  obtain ⟨hQ, hBudget⟩ := hT X (hNT.trans hNX)
  obtain ⟨hP, _, _, _, _, _⟩ := hP
  have hPU : P ≤ U := hfit.2 X hNX
  have hL1 := (le_max_left (1 : ℝ) C).trans hL
  have hLC := (le_max_right (1 : ℝ) C).trans hL
  have hsquare : C ≤ Real.log (N : ℝ)^2 := hLC.trans (by
    calc
      _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hL1 (zero_le_one.trans hL1)
      _ = _ := (pow_two _).symm)
  have hQB : (Q : ℝ) ≤ Real.log (N : ℝ)^4 := by
    calc
      _ ≤ C * Real.log (N : ℝ)^2 := by
        simpa only [Q, Nat.cast_pow] using binary_cutoff_le_log_sq hL1 hXN
      _ ≤ Real.log (N : ℝ)^2 * Real.log (N : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
      _ = _ := by ring
  simpa only [frozenSkirt, frozenGridWidth, reducedGridTubes, highExcludedCollars, smallGridTubes,
    Q, U, P, Nat.cast_pow] using
    frozen_grid_complement_cover (X := X) (Q := Q) (U := U) rfl hQ hBudget hP hPU hQB

end GoldbachNearSkirt

end Goldbach5eaFrozenComplementCover

section Goldbach5eaModelBandwidth

open Filter
open scoped Topology

namespace GoldbachNearSkirt

/-- A common natural radius parameter fits the frozen grid near-tubes and
admits Gallagher's short-window condition across the entire chosen block. -/
theorem eventually_frozen_model_bandwidth :
    ∀ᶠ N : ℕ in atTop,
      let h := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(11/60 : ℝ)⌋₊
      6*h*H ≤ N ∧ ∀ X q : ℕ, N ≤ X → X ≤ 2*N → 0 < q →
        frozenGridWidth X q ≤ (H : ℝ) / ((q : ℝ)*(N : ℝ)) := by
  let C : ℝ := 9 / Real.log 2 ^ 2
  have hC : 0 < C := div_pos (by norm_num) (sq_pos_of_pos (Real.log_pos (by norm_num)))
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL1 := (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop (1 : ℝ))
  have hLog := hcast.eventually
    ((isLittleO_log_rpow_rpow_atTop (s := (1/60 : ℝ)) 2 (by norm_num)).bound
      (show 0 < 1 / (4*C) by positivity))
  have hPow := ((tendsto_rpow_atTop (y := (11/60 : ℝ)) (by norm_num)).comp hcast).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hRoom := ((tendsto_rpow_atTop (y := (1/60 : ℝ)) (by norm_num)).comp hcast).eventually
    (eventually_ge_atTop (6 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL1, hLog, hPow, hRoom]
    with N hN hL1 hLog hPow hRoom
  let h := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
  let H := ⌊(N : ℝ)^(11/60 : ℝ)⌋₊
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hh : (h : ℝ) ≤ (N : ℝ)^(4/5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hH : (H : ℝ) ≤ (N : ℝ)^(11/60 : ℝ) := Nat.floor_le (Real.rpow_nonneg hN0.le _)
  change 2 ≤ (N : ℝ)^(11/60 : ℝ) at hPow
  change 6 ≤ (N : ℝ)^(1/60 : ℝ) at hRoom
  have hHlo : (N : ℝ)^(11/60 : ℝ)/2 ≤ (H : ℝ) := by
    have hRaw := Nat.lt_floor_add_one ((N : ℝ)^(11/60 : ℝ))
    change (N : ℝ)^(11/60 : ℝ) < (H : ℝ)+1 at hRaw
    linarith only [hRaw, hPow]
  have hMerge : (N : ℝ)^(4/5 : ℝ)*(N : ℝ)^(11/60 : ℝ) = (N : ℝ)^(59/60 : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hSix : 6*h*H ≤ N := by
    have hm : (6 : ℝ) * h * H ≤ 6 * (N : ℝ)^(59/60 : ℝ) := by
      rw [mul_assoc, ← hMerge]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hh hH (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)) (by norm_num)
    have h6 : 6*(N : ℝ)^(59/60 : ℝ) ≤ N := by
      apply (mul_le_mul_of_nonneg_right hRoom (Real.rpow_nonneg hN0.le _)).trans_eq
      rw [← Real.rpow_add hN0]
      norm_num
    exact_mod_cast hm.trans h6
  refine ⟨hSix, ?_⟩
  intro X q hNX hXN hq
  have hx0 : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hxUpper : (X : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hXN
  have hxLower : (N : ℝ) ≤ X := Nat.cast_le.mpr hNX
  have hXpow : (X : ℝ)^(1/6 : ℝ) ≤ 2 * (N : ℝ)^(1/6 : ℝ) := by
    apply (Real.rpow_le_rpow hx0.le hxUpper (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num) hN0.le]
    exact mul_le_mul_of_nonneg_right
      (by
        calc
          (2 : ℝ)^(1/6 : ℝ) ≤ (2 : ℝ)^(1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _)
      (Real.rpow_nonneg hN0.le _)
  change 1 ≤ Real.log (N : ℝ) at hL1
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ (1/(4*C)) * ‖(N : ℝ)^(1/60 : ℝ)‖ at hLog
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hLog
  have hLogScaled : C * Real.log (N : ℝ)^2 ≤ (N : ℝ)^(1/60 : ℝ)/4 := by
    apply (mul_le_mul_of_nonneg_left hLog hC.le).trans_eq
    field_simp [hC.ne']
  let Q : ℕ := (Nat.log 2 (X+2))^2
  have hQ : (Q : ℝ) ≤ (N : ℝ)^(1/60 : ℝ)/4 := by
    have hb : (Q : ℝ) ≤ C * Real.log (N : ℝ)^2 := by
      simpa only [Q, Nat.cast_pow] using binary_cutoff_le_log_sq hL1 hXN
    exact hb.trans hLogScaled
  have hRQ : (Q : ℝ) * (X : ℝ)^(1/6 : ℝ) ≤ H := by
    apply (mul_le_mul hQ hXpow (Real.rpow_nonneg hx0.le _) (by positivity)).trans
    apply le_trans _ hHlo
    have hEq : ((N : ℝ)^(1/60 : ℝ)/4) * (2*(N : ℝ)^(1/6 : ℝ)) =
        (N : ℝ)^(11/60 : ℝ)/2 := by
      calc
        _ = ((N : ℝ)^(1/60 : ℝ)*(N : ℝ)^(1/6 : ℝ))/2 := by ring
        _ = _ := by rw [← Real.rpow_add hN0]; norm_num
    exact hEq.le
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hWidth : frozenGridWidth X q = (Q : ℝ)*(X : ℝ)^(1/6 : ℝ)/((q : ℝ)*(X : ℝ)) := by
    simpa only [frozenGridWidth, Q, Nat.cast_pow] using GoldbachSkirtGeometry.frozen_near_width_eq hx0 (Q : ℝ) q
  rw [hWidth]
  apply (div_le_div_of_nonneg_right hRQ (mul_nonneg hq0.le hx0.le)).trans
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hq0 hN0)
    (mul_le_mul_of_nonneg_left hxLower hq0.le)

end GoldbachNearSkirt

end Goldbach5eaModelBandwidth

section Goldbach5eaScalableSkirtLogCheck

namespace GoldbachNearSkirt

open Finset Filter Real MeasureTheory
open scoped BigOperators Topology
open Goldbach5eaLocalSkirt.GBSkirtVariance
open Goldbach5eaLocalSkirt.GoldbachGRHArcs (centers)

/-- For the window chosen in the near-skirt argument, the full model error is
o(n), uniformly in the denominator bound and the outer cell width. -/
theorem eventually_scalable_full_cell_error_log (hAP : IntegerDyadicAP) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B H : ℕ, 1 ≤ B → (B : ℝ) ≤ (log (n : ℝ))^4 →
      let h := ⌊(n : ℝ)^(4/5:ℝ)⌋₊
      6*h*H ≤ n → (∑ i ∈ centers B, cellError n 0 H i) ≤ ε * (n : ℝ) / log (n : ℝ) := by
  obtain ⟨C, hC, T, hData⟩ := hAP
  let D := 64 * C * (2 : ℝ)^18
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog8toTop := (tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp hLog
  have hPow8 := (tendsto_rpow_atTop (by norm_num : 0 < (4/5:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPowRatio := (tendsto_rpow_atTop (by norm_num : 0 < (7/40:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let le_log := Goldbach5eaLocalSkirt.GoldbachGRHBudget.eventually_log_pow_le
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually_ge_atTop 2,
    hLog8toTop.eventually_ge_atTop (3*D/ε), hPow8.eventually_ge_atTop (2*(T:ℝ)+2),
    hPowRatio.eventually_ge_atTop 2,
    le_log 4 1 1 (by norm_num) (by norm_num),
    le_log 8 (11/20) (1/2) (by norm_num) (by norm_num),
    le_log 15 (1/5) (ε/576) (by norm_num) (by positivity),
    le_log 11 (8/5) (ε/288) (by norm_num) (by positivity)]
    with n hn hL hL8 hLarge hRatio hLog4 hLog8 hLog15 hLog11
  change (2 : ℝ) ≤ log (n : ℝ) at hL
  change 3 * D / ε ≤ (log (n : ℝ))^8 at hL8
  change 2 * (T : ℝ) + 2 ≤ (n : ℝ)^(4/5:ℝ) at hLarge
  change (2 : ℝ) ≤ (n : ℝ)^(7/40:ℝ) at hRatio
  intro B H hB hBlog h hwidth
  let L := log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 := zero_lt_one.trans_le hnR
  have hL0 : 0 < L := by dsimp [L]; linarith only [hL]
  have hFloor : (n : ℝ)^(4/5:ℝ)/2 ≤ (h : ℝ) := by
    have hf : (n : ℝ)^(4/5:ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    change 2*(T:ℝ)+2 ≤ (n : ℝ)^(4/5:ℝ) at hLarge
    linarith only [hf, hLarge, Nat.cast_nonneg (α := ℝ) T]
  have hhR : (0 : ℝ) < h := (by positivity : 0 < (n : ℝ)^(4/5:ℝ)/2).trans_le hFloor
  have hh : 0 < h := Nat.cast_pos.mp hhR
  have hTh : T ≤ h := by
    exact_mod_cast (show (T : ℝ) ≤ h by linarith only [hFloor, hLarge])
  have hUpper : (h : ℝ) ≤ (n : ℝ)^(4/5:ℝ) := Nat.floor_le (by positivity)
  have hhn : h ≤ n := Nat.cast_le.mp (hUpper.trans
    (Real.rpow_le_self_of_one_le hnR (by norm_num : (4/5:ℝ) ≤ 1)))
  have hBn : B ≤ n := Nat.cast_le.mp (hBlog.trans
    (by simpa only [one_mul, Real.rpow_one] using hLog4))
  have hScale : (n : ℝ)^(5/8:ℝ) ≤ (h : ℝ) := by
    apply le_trans _ hFloor
    have hs : 2 * (n : ℝ)^(5/8:ℝ) ≤ (n : ℝ)^(4/5:ℝ) := by
      calc
        _ ≤ (n : ℝ)^(7/40:ℝ) * (n : ℝ)^(5/8:ℝ) :=
          mul_le_mul_of_nonneg_right hRatio (by positivity)
        _ = _ := by rw [← Real.rpow_add hn0]; congr 1; norm_num
    linarith only [hs]
  have hMod : (B : ℝ)^2 * (n : ℝ)^(1/4:ℝ) ≤ (h : ℝ) := by
    calc
      _ ≤ (L^4)^2 * (n : ℝ)^(1/4:ℝ) := by gcongr
      _ = L^8 * (n : ℝ)^(1/4:ℝ) := by ring
      _ ≤ (1/2:ℝ) * (n : ℝ)^(11/20:ℝ) * (n : ℝ)^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_right hLog8 (by positivity)
      _ = (n : ℝ)^(4/5:ℝ)/2 := by rw [mul_assoc, ← Real.rpow_add hn0,
        show (11/20:ℝ) + 1/4 = 4/5 by norm_num]; ring
      _ ≤ _ := hFloor
  have hMain : D * (n : ℝ) / L^9 ≤ ((ε/3) * (n : ℝ))/L := by
    have hd : D ≤ (ε / 3) * L^8 := by
      have h := (div_le_iff₀ hε).mp (show 3*D/ε ≤ L^8 from hL8)
      linarith only [h]
    calc
      _ ≤ (ε/3) * L^8 * (n : ℝ) / L^9 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hn0.le) (by positivity)
      _ = _ := by field_simp [hL0.ne']
  have hEdge : 192 * (h : ℝ) * L^14 ≤ ((ε/3) * (n : ℝ))/L := by
    apply (le_div_iff₀ hL0).mpr
    calc
      _ = 192 * (h : ℝ) * L^15 := by ring
      _ ≤ 192 * (n : ℝ)^(4/5:ℝ) * ((ε/576) * (n : ℝ)^(1/5:ℝ)) := by gcongr
      _ = 192 * (ε/576) * ((n : ℝ)^(4/5:ℝ) * (n : ℝ)^(1/5:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0, show (4/5:ℝ) + 1/5 = 1 by norm_num,
        Real.rpow_one]; ring
  have hHsq : (n : ℝ)^(8/5:ℝ) ≤ 4 * (h : ℝ)^2 := by
    calc
      _ = ((n : ℝ)^(4/5:ℝ))^2 := by rw [← Real.rpow_two, ← Real.rpow_mul hn0.le]; congr 1; norm_num
      _ = 4 * ((n : ℝ)^(4/5:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr
  have hRemainder : 24 * (n : ℝ) * L^10 / (h : ℝ)^2 ≤ ((ε/3) * (n : ℝ))/L := by
    apply (le_div_iff₀ hL0).mpr
    rw [div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (sq_pos_of_pos hhR)).mpr
    calc
      _ = 24 * (n : ℝ) * L^11 := by ring
      _ ≤ 24 * (n : ℝ) * ((ε/288) * (n : ℝ)^(8/5:ℝ)) := by gcongr
      _ = (ε/12) * (n : ℝ) * (n : ℝ)^(8/5:ℝ) := by ring
      _ ≤ (ε/12) * (n : ℝ) * (4 * (h : ℝ)^2) := mul_le_mul_of_nonneg_left hHsq (by positivity)
      _ = _ := by ring
  have hTri := scalable_full_cell_error hC.le hData hn hh hhn hTh hB hBn hL hBlog hScale hMod hwidth
  refine hTri.trans ?_
  change D * (n : ℝ) / L^9 + 192 * (h : ℝ) * L^14 +
    24 * (n : ℝ) * L^10 / (h : ℝ)^2 ≤ _
  change _ ≤ ε * (n : ℝ)/L
  rw [show ε * (n : ℝ)/L = 3 * (((ε/3) * (n : ℝ))/L) by ring]
  linarith only [hMain, hEdge, hRemainder]

theorem eventually_scalable_full_cell_error_log_short_progressions {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B H : ℕ, 1 ≤ B → (B : ℝ) ≤ (log (n : ℝ))^4 →
      let h := ⌊(n : ℝ)^(4/5:ℝ)⌋₊
      6*h*H ≤ n → (∑ i ∈ centers B, cellError n 0 H i) ≤ ε * (n : ℝ) / log (n : ℝ) :=
  eventually_scalable_full_cell_error_log short_progressions_integer_dyadic hε


end GoldbachNearSkirt

end Goldbach5eaScalableSkirtLogCheck

section Goldbach5eaModelEnergyError

open Finset MeasureTheory
open scoped Interval

namespace GoldbachNearSkirt

theorem norm_sq_le_model_and_error (u v : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖u‖^2 ≤ (1 + δ) * ‖v‖^2 + (1 + 1/δ) * ‖u-v‖^2 := by
  have hn : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    simpa only [show v + (u-v) = u by ring] using norm_add_le v (u-v)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  have hsq : 0 ≤ (δ * ‖v‖ - ‖u-v‖)^2 := sq_nonneg _
  have hEq : δ * (((1 + δ) * ‖v‖^2 + (1 + 1/δ) * ‖u-v‖^2) -
      (‖v‖ + ‖u-v‖)^2) = (δ * ‖v‖ - ‖u-v‖)^2 := by
    field_simp
    ring
  have hnonneg := hEq.ge.trans' hsq
  by_contra! hh
  exact (not_le_of_gt (mul_neg_of_pos_of_neg hδ (sub_neg.mpr hh))) hnonneg

/-- Squared energy over collars, with a freely chosen parameter for
turning the cross term between model and error into two energy bounds. -/
theorem sum_interval_energy_le_model_error {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) (F M : ι → ℝ → ℂ)
    (hab : ∀ i ∈ s, a i ≤ b i) (hF : ∀ i ∈ s, Continuous (F i))
    (hM : ∀ i ∈ s, Continuous (M i)) {δ : ℝ} (hδ : 0 < δ) :
    (∑ i ∈ s, ∫ t in a i..b i, ‖F i t‖^2) ≤
      (1 + δ) * (∑ i ∈ s, ∫ t in a i..b i, ‖M i t‖^2) +
        (1 + 1/δ) * (∑ i ∈ s, ∫ t in a i..b i, ‖F i t - M i t‖^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hc : Continuous (fun t => (1 + δ) * ‖M i t‖^2) :=
    continuous_const.mul ((hM i hi).norm.pow 2)
  have he : Continuous (fun t => (1 + 1/δ) * ‖F i t - M i t‖^2) :=
    continuous_const.mul (((hF i hi).sub (hM i hi)).norm.pow 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on (hab i hi)
    (((hF i hi).norm.pow 2).intervalIntegrable _ _) ((hc.add he).intervalIntegrable _ _)
    fun t _ => norm_sq_le_model_and_error (F i t) (M i t) hδ

end GoldbachNearSkirt

end Goldbach5eaModelEnergyError

section Goldbach5eaLowMaskEnergy

open Filter Finset MeasureTheory GoldbachReducedGrid GoldbachGridConvolution
open Goldbach5eaLocalSkirt.GoldbachGRHArcs (centers mem_centers cell measurable_cell arc center radius)
open Goldbach5eaLocalSkirt.GoldbachFourthMoment (primeSum primeWeight phase)
open Goldbach5eaLocalSkirt.GoldbachGRHModel (model model_continuous)
open Goldbach5eaLocalSkirt.GBSkirtVariance (cellError)
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)

namespace GoldbachNearSkirt

theorem local_primeSum_eq_coefficientWave (N : ℕ) (t : ℝ) :
    primeSum N t = coefficientWave (range (N+1)) gridPrimeWeight t := by
  simp only [primeSum, coefficientWave, gridPrimeWeight, primeWeight, Ex,
    Goldbach5eaLocalSkirt.GoldbachFourthMoment.phase]

theorem exponentialSum_prime_eq_coefficientWave (N : ℕ) (t : ℝ) :
    exponentialSum (range (N+1)) gridPrimeWeight t =
      coefficientWave (range (N+1)) gridPrimeWeight t := by
  simp only [exponentialSum, additivePhase, coefficientWave, Ex]

private theorem continuous_local_primeSum (N : ℕ) : Continuous (primeSum N) := by
  rw [show primeSum N = coefficientWave (range (N+1)) gridPrimeWeight from
    funext (local_primeSum_eq_coefficientWave N)]
  unfold coefficientWave
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.mul
      (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
        (continuous_const.mul continuous_id))

private theorem integral_indicator_le_cell_cover {ι : Type*} (T : Finset ι)
    (A : Set ℝ) (hA : MeasurableSet A) (J : ι → Set ℝ)
    (hJ : ∀ i ∈ T, MeasurableSet (J i))
    (hIJ : ∀ i ∈ T, J i ⊆ Set.Ioc (0 : ℝ) 1)
    (hcover : ∀ t ∈ A ∩ Set.Ioc (0 : ℝ) 1, ∃ i ∈ T, t ∈ J i)
    (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t) :
    (∫ t in (0 : ℝ)..1, A.indicator F t) ≤ ∑ i ∈ T, ∫ t in J i, F t := by
  classical
  let I := Set.Ioc (0 : ℝ) 1
  have hFI : IntegrableOn F I := (hF.intervalIntegrable (0 : ℝ) 1).1
  have hFJ (i) (hi : i ∈ T) : IntegrableOn ((J i).indicator F) I := hFI.indicator (hJ i hi)
  change (∫ t in (0 : ℝ)..1, A.indicator F t) ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in I, A.indicator F t) ≤ _
  calc
    _ ≤ ∫ t in I, ∑ i ∈ T, (J i).indicator F t := by
      have hInt : IntegrableOn (fun t => ∑ i ∈ T, (J i).indicator F t) I := by
        exact integrable_finsetSum T hFJ
      refine setIntegral_mono_on (hFI.indicator hA) hInt measurableSet_Ioc ?_
      intro t ht
      have hnonneg (i : ι) : 0 ≤ (J i).indicator F t := by
        by_cases hh : t ∈ J i <;> simp [hh, hF0]
      by_cases htA : t ∈ A
      · obtain ⟨i, hi, hti⟩ := hcover t ⟨htA, ht⟩
        rw [Set.indicator_of_mem htA, ← Set.indicator_of_mem hti (f := F)]
        exact Finset.single_le_sum (fun j _ => hnonneg j) hi
      · rw [Set.indicator_of_notMem htA]
        exact Finset.sum_nonneg fun j _ => hnonneg j
    _ = _ := by
      rw [integral_finsetSum T hFJ]
      apply sum_congr rfl
      intro i hi
      rw [setIntegral_indicator (hJ i hi), Set.inter_eq_right.mpr (hIJ i hi)]

private theorem smallGridTubes_subset_full_cells {N X P H : ℕ}
    (hwidth : ∀ q : ℕ, 0 < q → frozenGridWidth X q ≤ radius N H q)
    {t : ℝ} (ht : t ∈ smallGridTubes N X P ∩ Set.Ioc (0 : ℝ) 1) :
    ∃ i ∈ lowDivisorCenters P ⌊Real.log (N : ℝ)^4⌋₊, t ∈ cell N 0 H i := by
  obtain ⟨⟨q,a,⟨hq, hqp, ha, hcop⟩, hql, ht⟩, ht01⟩ := ht
  have hqB : q ≤ ⌊Real.log (N : ℝ)^4⌋₊ := Nat.le_floor hql
  refine ⟨(q,a), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨mem_centers.mpr ⟨hq, hqB, ha, hcop⟩, hqp⟩
  · refine ⟨⟨?_, ?_⟩, ht01⟩
    · exact ht.trans (hwidth q hq)
    · simp [show ¬ q ≤ 0 by omega]

private theorem energy_sum_le_model_and_cellError (N H : ℕ) (T : Finset (ℕ × ℕ))
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ i ∈ T, ∫ t in cell N 0 H i, ‖primeSum N t‖^2) ≤
      (1+δ) * (∑ i ∈ T, ∫ t in cell N 0 H i, ‖model N i t‖^2) +
        (1+1/δ) * (∑ i ∈ T, cellError N 0 H i) := by
  have hc : Continuous (primeSum N) := continuous_local_primeSum N
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi (F : ℝ → ℝ) (hF : Continuous F) : IntegrableOn F (cell N 0 H i) :=
    ((hF.intervalIntegrable (0 : ℝ) 1).1).mono_set Set.inter_subset_right
  let M : ℝ → ℝ := fun t => (1+δ) * ‖model N i t‖^2
  let E : ℝ → ℝ := fun t => (1+1/δ) * ‖primeSum N t - model N i t‖^2
  have hM : Continuous M := continuous_const.mul ((model_continuous N i).norm.pow 2)
  have hE : Continuous E := continuous_const.mul ((hc.sub (model_continuous N i)).norm.pow 2)
  change _ ≤ (1+δ) * (∫ t in cell N 0 H i, ‖model N i t‖^2) +
      (1+1/δ) * (∫ t in cell N 0 H i, ‖primeSum N t - model N i t‖^2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi M hM) (hi E hE)]
  exact setIntegral_mono_on (hi _ (hc.norm.pow 2)) (hi _ (hM.add hE))
    (measurable_cell N 0 H i) fun t _ => norm_sq_le_model_and_error (primeSum N t) (model N i t) hδ

noncomputable def lowDivisorMass (P B : ℕ) : ℝ :=
  ∑ q ∈ P.divisors.filter (fun q => q ≤ B), 1/(q.totient : ℝ)

theorem lowDivisorMass_nonneg (P B : ℕ) : 0 ≤ lowDivisorMass P B := by
  unfold lowDivisorMass
  exact Finset.sum_nonneg fun q _ => by positivity

theorem lowDivisorMass_le (P B : ℕ) : lowDivisorMass P B ≤ Goldbach5eaPrimeTail.divisorMass P := by
  unfold lowDivisorMass Goldbach5eaPrimeTail.divisorMass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun q _ _ => by positivity

theorem smallGridTubes_energy_le_cells {N X P H : ℕ} (hP : 0 < P) (hH : 2*H ≤ N)
    (hwidth : ∀ q : ℕ, 0 < q → frozenGridWidth X q ≤ radius N H q)
    {δ : ℝ} (hδ : 0 < δ) :
    let B := ⌊Real.log (N : ℝ)^4⌋₊
    let S := coefficientWave (range (N+1)) gridPrimeWeight
    (∫ t in (0 : ℝ)..1, (smallGridTubes N X P).indicator (fun x => ‖S x‖^2) t) ≤
      (1+δ) * (((N : ℝ)+1) * lowDivisorMass P B) +
        (1+1/δ) * (∑ i ∈ centers B, cellError N 0 H i) := by
  classical
  let B := ⌊Real.log (N : ℝ)^4⌋₊
  let T := lowDivisorCenters P B
  let F := fun t => ‖primeSum N t‖^2
  have hc : Continuous F := (continuous_local_primeSum N).norm.pow 2
  have hcover : ∀ t ∈ smallGridTubes N X P ∩ Set.Ioc (0 : ℝ) 1, ∃ i ∈ T, t ∈ cell N 0 H i :=
    fun _ => smallGridTubes_subset_full_cells hwidth
  have hin := integral_indicator_le_cell_cover T (smallGridTubes N X P)
    (measurable_smallGridTubes ..) (cell N 0 H) (fun i _ => measurable_cell N 0 H i)
    (fun _ _ => Set.inter_subset_right) hcover F hc (fun _ => sq_nonneg _)
  dsimp only
  simp_rw [← local_primeSum_eq_coefficientWave]
  refine hin.trans ((energy_sum_le_model_and_cellError N H T hδ).trans ?_)
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ((sum_full_cell_model_energy_le hH hP).trans_eq ?_) (by linarith)
    simp only [lowDivisorMass, B, Finset.mul_sum, div_eq_mul_inv, one_mul]
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun i _ _ => integral_nonneg (fun _ => sq_nonneg _)))
      (by positivity)

end GoldbachNearSkirt

end Goldbach5eaLowMaskEnergy

section Goldbach5eaLowMaskFinal

open Filter Finset MeasureTheory Real GoldbachGridConvolution Goldbach5eaPrimeTail
open Goldbach5eaLocalSkirt.GoldbachGRHArcs (radius centers)
open Goldbach5eaLocalSkirt.GBSkirtVariance (cellError)
open scoped Topology

namespace GoldbachNearSkirt

theorem eventually_smallGridTubes_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (log (N : ℝ)^(1/10 : ℝ))
      let B := ⌊log (N : ℝ)^4⌋₊
      let S := coefficientWave (range (N+1)) gridPrimeWeight
      (∫ t in (0 : ℝ)..1, (smallGridTubes N X P).indicator (fun x => ‖S x‖^2) t) ≤
        ((N : ℝ)+1) * lowDivisorMass P B + ε*(N : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hL1 := hlog.eventually (eventually_ge_atTop (1 : ℝ))
  have hP := hcast.eventually eventually_log_primorial_sqrt
  have hY := ((tendsto_rpow_atTop (y := (9/10 : ℝ)) (by norm_num)).comp hlog).eventually
    (eventually_ge_atTop (4/ε))
  have hErr := eventually_scalable_full_cell_error_log_short_progressions
    (show 0 < ε/4 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hP, hL1, hY, hErr,
    eventually_frozen_model_bandwidth] with N hN hP hL1 hY hErr hBand
  intro X hNX hXN
  let L := log (N : ℝ)
  let P := primorialThrough (L^(1/10 : ℝ))
  let B := ⌊L^4⌋₊
  let H := ⌊(N : ℝ)^(11/60 : ℝ)⌋₊
  let h := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
  let δ := 1/L
  obtain ⟨hPpos, _, _, _, _, hpMass⟩ := hP
  obtain ⟨hSix, hWide⟩ := hBand
  change 1 ≤ L at hL1
  change 4/ε ≤ L^(9/10 : ℝ) at hY
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hδ : 0 < δ := one_div_pos.mpr hL0
  have hB1 : 1 ≤ B := Nat.le_floor (by simpa using (one_le_pow₀ hL1 : 1 ≤ L^4))
  have hBL : (B : ℝ) ≤ L^4 := Nat.floor_le (by positivity)
  have hh : 1 ≤ h := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow (Nat.cast_le.mpr hN) (by norm_num : 0 ≤ (4/5 : ℝ)))
  have hH : 2*H ≤ N := by
    refine le_trans ?_ hSix
    calc
      2*H ≤ 6*H := Nat.mul_le_mul_right _ (by decide)
      _ = 6*1*H := by simp
      _ ≤ 6*h*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
  have hCell := hErr B H hB1 hBL hSix
  change (∑ i ∈ centers B, cellError N 0 H i) ≤ (ε/4)*(N : ℝ)/L at hCell
  have hWidth (q : ℕ) (hq : 0 < q) : frozenGridWidth X q ≤ radius N H q := hWide X q hNX hXN hq
  have hE := smallGridTubes_energy_le_cells (X := X) hPpos hH hWidth hδ
  let M := ((N : ℝ)+1) * lowDivisorMass P B
  have hML : M ≤ (2*(N : ℝ))*L^(1/10 : ℝ) := by
    exact mul_le_mul (by exact_mod_cast (show N+1 ≤ 2*N by omega))
      ((lowDivisorMass_le P B).trans hpMass) (lowDivisorMass_nonneg _ _) (by positivity)
  have hScale : δ * L^(1/10 : ℝ) = 1/(L^(9/10 : ℝ)) := by
    calc
      _ = L^(1/10 : ℝ)/L := by dsimp [δ]; ring
      _ = L^((1/10 : ℝ)-1) := (Real.rpow_sub_one hL0.ne' _).symm
      _ = _ := by rw [show (1/10 : ℝ)-1 = -(9/10) by norm_num, Real.rpow_neg hL0.le, one_div]
  have hRecip : 1/(L^(9/10 : ℝ)) ≤ ε/4 := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
    have hh := (div_le_iff₀ hε).mp hY
    linarith only [hh]
  have hInflation : δ*M ≤ (ε/2)*(N : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hML hδ.le).trans ?_
    rw [show δ * (2 * (N : ℝ) * L^(1/10 : ℝ)) = (2*(N : ℝ))*(δ*L^(1/10 : ℝ)) by ring, hScale]
    exact (mul_le_mul_of_nonneg_left hRecip (by positivity)).trans_eq (by ring)
  have hδInv : 1/δ = L := one_div_one_div _
  have hInvLe : 1/L ≤ 1 := (div_le_one hL0).mpr hL1
  have hError : (1+1/δ)*(∑ i ∈ centers B, cellError N 0 H i) ≤ (ε/2)*(N : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hCell (by positivity)).trans ?_
    rw [hδInv]
    calc
      _ = ((ε/4)*(N : ℝ))*(1+1/L) := by field_simp [hL0.ne']; ring
      _ ≤ ((ε/4)*(N : ℝ))*2 := mul_le_mul_of_nonneg_left (by linarith only [hInvLe]) (by positivity)
      _ = _ := by ring
  refine hE.trans ?_
  change (1+δ)*M + _ ≤ M + ε*(N : ℝ)
  rw [add_mul, one_mul]
  linarith only [hInflation,hError]

end GoldbachNearSkirt

end Goldbach5eaLowMaskFinal

section Goldbach5eaFrozenComplementMean

open Filter Finset MeasureTheory GoldbachGridConvolution Goldbach5eaPrimeTail
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex continuous_Ex norm_Ex)

namespace GoldbachNearSkirt

noncomputable def frozenWave (N : ℕ) : ℝ → ℂ :=
  coefficientWave (range (N+1)) gridPrimeWeight

noncomputable def primeMaskEnergy (N : ℕ) (A : Set ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, A.indicator (fun x => ‖frozenWave N x‖^2) t

noncomputable def primeMaskFourier (N n : ℕ) (A : Set ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, A.indicator (fun x => frozenWave N x ^ 2 * Ex (-(n : ℝ)*x)) t).re

noncomputable def primeMaskMean (N : ℕ) (G : Finset ℕ) (A : Set ℝ) : ℝ :=
  (∑ n ∈ G, primeMaskFourier N n A)/(G.card : ℝ)

theorem continuous_frozenWave (N : ℕ) : Continuous (frozenWave N) := by
  unfold frozenWave coefficientWave
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))

private theorem masked_intervalIntegrable' {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) {A : Set ℝ} (hA : MeasurableSet A) :
    IntervalIntegrable (A.indicator F) volume 0 1 :=
  ⟨(hF.intervalIntegrable 0 1).1.indicator hA, (hF.intervalIntegrable 0 1).2.indicator hA⟩

theorem primeMaskEnergy_le_union {N : ℕ} {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (h : A ⊆ B ∪ C) :
    primeMaskEnergy N A ≤ primeMaskEnergy N B + primeMaskEnergy N C := by
  let F := fun x => ‖frozenWave N x‖^2
  have hF : Continuous F := (continuous_frozenWave N).norm.pow 2
  have hF0 (t : ℝ) : 0 ≤ F t := sq_nonneg _
  unfold primeMaskEnergy
  rw [← intervalIntegral.integral_add (masked_intervalIntegrable' hF hB) (masked_intervalIntegrable' hF hC)]
  apply intervalIntegral.integral_mono zero_le_one (masked_intervalIntegrable' hF hA)
    ((masked_intervalIntegrable' hF hB).add (masked_intervalIntegrable' hF hC))
  intro t
  change A.indicator F t ≤ B.indicator F t + C.indicator F t
  by_cases htA : t ∈ A
  · rcases h htA with htB | htC
    · by_cases hh : t ∈ C <;> simp [htA, htB, hh, hF0]
    · by_cases hh : t ∈ B <;> simp [htA, htC, hh, hF0]
  · have hnonneg {D : Set ℝ} : 0 ≤ D.indicator F t := by
      by_cases hh : t ∈ D <;> simp [hh, hF0]
    rw [Set.indicator_of_notMem htA]
    exact add_nonneg hnonneg hnonneg

theorem abs_primeMaskFourier_le_energy {N n : ℕ} {A : Set ℝ} (_hA : MeasurableSet A) :
    |primeMaskFourier N n A| ≤ primeMaskEnergy N A := by
  let f : ℝ → ℂ := fun x => frozenWave N x ^ 2 * Ex (-(n : ℝ)*x)
  let F := fun x => ‖frozenWave N x‖^2
  have hf : Continuous f := ((continuous_frozenWave N).pow 2).mul
    (continuous_Ex.comp (continuous_const.mul continuous_id))
  change |(∫ t in (0 : ℝ)..1, A.indicator f t).re| ≤ ∫ t in (0 : ℝ)..1, A.indicator F t
  apply (Complex.abs_re_le_norm _).trans
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ A
  · simp only [Set.indicator_of_mem ht, f, F, norm_mul, norm_pow, norm_Ex, mul_one]
  · simp [ht]

private theorem primeMaskMean_le_energy {N : ℕ} {G : Finset ℕ} (hG : G.Nonempty)
    {A : Set ℝ} (hA : MeasurableSet A) : primeMaskMean N G A ≤ primeMaskEnergy N A := by
  have hCard : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  apply (div_le_iff₀ hCard).mpr
  calc
    _ ≤ ∑ _n ∈ G, primeMaskEnergy N A :=
      sum_le_sum fun n _ => (le_abs_self _).trans (abs_primeMaskFourier_le_energy (n := n) hA)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_comm]

theorem primeMaskFourier_split (N n : ℕ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    primeMaskFourier N n A =
      primeMaskFourier N n (A ∩ B) + primeMaskFourier N n (A ∩ Bᶜ) := by
  let f : ℝ → ℂ := fun x => frozenWave N x ^ 2 * Ex (-(n : ℝ)*x)
  have hf : Continuous f := ((continuous_frozenWave N).pow 2).mul
    (continuous_Ex.comp (continuous_const.mul continuous_id))
  change (∫ t in (0 : ℝ)..1, A.indicator f t).re =
    (∫ t in (0 : ℝ)..1, (A∩B).indicator f t).re +
      (∫ t in (0 : ℝ)..1, (A∩Bᶜ).indicator f t).re
  rw [← Complex.add_re, ← intervalIntegral.integral_add
    (masked_intervalIntegrable' hf (hA.inter hB)) (masked_intervalIntegrable' hf (hA.inter hB.compl))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change A.indicator f t = (A∩B).indicator f t + (A∩Bᶜ).indicator f t
  by_cases hAt : t ∈ A <;> by_cases hBt : t ∈ B <;> simp [hAt, hBt]

theorem primeMaskMean_split (N : ℕ) (G : Finset ℕ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    primeMaskMean N G A = primeMaskMean N G (A ∩ B) + primeMaskMean N G (A ∩ Bᶜ) := by
  unfold primeMaskMean
  conv_lhs => rw [show (∑ n ∈ G, primeMaskFourier N n A) =
      ∑ n ∈ G, (primeMaskFourier N n (A ∩ B) + primeMaskFourier N n (A ∩ Bᶜ)) from
    sum_congr rfl fun n _ => primeMaskFourier_split N n hA hB]
  rw [sum_add_distrib, add_div]

theorem eventually_frozenSkirt_complement_mean_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      let P := primorialThrough (Real.log (N : ℝ)^(1/10 : ℝ))
      let G := grid X (packetBlockLength N) P
      let B := ⌊Real.log (N : ℝ)^4⌋₊
      G.Nonempty →
        primeMaskMean N G (frozenSkirt X)ᶜ ≤
          ((N : ℝ)+1) * lowDivisorMass P B + ε*(N : ℝ) := by
  have hε3 : 0 < ε/3 := by positivity
  filter_upwards [eventually_primorial_exterior_average_le hε3,
    eventually_highExcludedCollars_energy_le hε3, eventually_smallGridTubes_energy_le hε3,
    eventually_frozen_grid_complement_cover] with N hExt hHigh hLow hCover
  intro X hNX hXN
  let P := primorialThrough (Real.log (N : ℝ)^(1/10 : ℝ))
  let G := grid X (packetBlockLength N) P
  let B := ⌊Real.log (N : ℝ)^4⌋₊
  let C := (frozenSkirt X)ᶜ
  let D := reducedGridTubes P (frozenGridWidth X)
  change G.Nonempty → primeMaskMean N G C ≤ ((N : ℝ)+1)*lowDivisorMass P B + ε*(N : ℝ)
  intro hG
  have hCm : MeasurableSet C := (measurable_frozenSkirt X).compl
  have hDm : MeasurableSet D := measurable_reducedGridTubes .. 
  have hE : |primeMaskMean N G (C ∩ Dᶜ)| ≤ (ε/3)*(N : ℝ) := by
    apply hExt X hNX hXN (C ∩ Dᶜ) (hCm.inter hDm.compl)
    have hWidth : (fun q : ℕ => (((Nat.log 2 (X+2))^2 : ℕ) : ℝ) *
        (X : ℝ)^(-(5/6 : ℝ))/q) = frozenGridWidth X := by
      funext q
      simp only [frozenGridWidth, Nat.cast_pow]
    rw [hWidth]
    exact Set.inter_subset_right
  have hH : primeMaskEnergy N (highExcludedCollars N X P) ≤ (ε/3)*(N : ℝ) := by
    have hh := hHigh X hNX hXN
    change (∫ t in (0 : ℝ)..1, (highExcludedCollars N X P).indicator
      (fun x => ‖exponentialSum (range (N+1)) gridPrimeWeight x‖^2) t) ≤ (ε/3)*(N : ℝ) at hh
    simpa only [primeMaskEnergy, frozenWave, ← exponentialSum_prime_eq_coefficientWave N] using hh
  have hL : primeMaskEnergy N (smallGridTubes N X P) ≤
      ((N : ℝ)+1)*lowDivisorMass P B + (ε/3)*(N : ℝ) := hLow X hNX hXN
  have hU := primeMaskEnergy_le_union (N := N) (hCm.inter hDm)
    (measurable_highExcludedCollars N X P) (measurable_smallGridTubes N X P) (hCover X hNX hXN)
  have hIn := (primeMaskMean_le_energy hG (hCm.inter hDm)).trans hU
  change primeMaskMean N G C ≤ _
  rw [primeMaskMean_split N G hCm hDm]
  have hOut := (le_abs_self _).trans hE
  linarith only [hIn, hH, hL, hOut]

end GoldbachNearSkirt

end Goldbach5eaFrozenComplementMean

section Goldbach5eaMovingSkirtCover

open Filter MeasureTheory GoldbachSkirtGeometry

namespace GoldbachNearSkirt

noncomputable def movingSkirtCap (X : ℕ) : ℕ := ⌊(X : ℝ)^(1/3:ℝ)⌋₊

def movingSkirtCutoff (X : ℕ) : ℕ := (Nat.log 2 (X+2))^2

noncomputable def movingSkirtNarrow (Q X q : ℕ) : ℝ :=
  (Q : ℝ) / ((q : ℝ) * (X : ℝ))

noncomputable def movingSkirtNear (Q X q : ℕ) : ℝ :=
  (Q : ℝ) * (X : ℝ)^(1/6:ℝ) / ((q : ℝ) * (X : ℝ))

def movingSkirtBudget (X : ℕ) : Prop :=
  movingSkirtCutoff X ≤ movingSkirtCap X ∧
    2 * (256 * movingSkirtCap X * movingSkirtCutoff X) * movingSkirtCap X < X

/-- The inner collars that may be added at centres already present at X. -/
noncomputable def movingInnerCollars (Q X n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedWithin (movingSkirtCap X) q a ∧ Q < q ∧
    movingSkirtNarrow Q n q < |t - (a : ℝ)/q| ∧
    |t - (a : ℝ)/q| ≤ movingSkirtNarrow Q X q}

/-- The outer collars that may be removed at centres already present at X. -/
noncomputable def movingOuterCollars (Q X n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedWithin (movingSkirtCap X) q a ∧ Q < q ∧
    movingSkirtNear Q n q < |t - (a : ℝ)/q| ∧
    |t - (a : ℝ)/q| ≤ movingSkirtNear Q X q}

/-- New denominator centres. Enlarging each new band to its full near tube
leaves a set controlled directly by separation at the new time. -/
noncomputable def movingCapTubes (Q X n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedWithin (movingSkirtCap n) q a ∧ movingSkirtCap X < q ∧
    |t - (a : ℝ)/q| ≤ movingSkirtNear Q n q}

theorem movingSkirtCutoff_pos (X : ℕ) : 0 < movingSkirtCutoff X := by
  have h : 1 ≤ Nat.log 2 (X+2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2^1 ≤ X+2)
  exact pow_pos h 2

theorem reducedWithin_num_lt {U q a : ℕ} (hq : 1 < q) (hqa : reducedWithin U q a) :
    a < q := by
  apply lt_of_le_of_ne hqa.2.2.1
  intro he
  have hg := hqa.2.2.2
  rw [he, Nat.Coprime, Nat.gcd_self] at hg
  omega


theorem movingSkirtCap_mono {X n : ℕ} (hXn : X ≤ n) : movingSkirtCap X ≤ movingSkirtCap n :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXn) (by norm_num))

theorem movingSkirtNear_eq_gridWidth {Q X q : ℕ} (hX : 0 < X) (hQ : movingSkirtCutoff X = Q) :
    movingSkirtNear Q X q = frozenGridWidth X q := by
  have hp := frozen_near_width_eq (Nat.cast_pos.mpr hX) (Q : ℝ) (q : ℝ)
  simpa only [movingSkirtNear, frozenGridWidth, ← hQ, movingSkirtCutoff, Nat.cast_pow] using hp.symm

theorem movingSkirtNarrow_anti {Q X n q : ℕ} (hq : 0 < q) (hX : 0 < X) (hXn : X ≤ n) :
    movingSkirtNarrow Q n q ≤ movingSkirtNarrow Q X q := by
  unfold movingSkirtNarrow
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hX))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hXn) (Nat.cast_nonneg _))

theorem movingSkirtNear_anti {Q X n q : ℕ} (hX : 0 < X) (hXn : X ≤ n) :
    movingSkirtNear Q n q ≤ movingSkirtNear Q X q := by
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hXnr : (X : ℝ) ≤ n := Nat.cast_le.mpr hXn
  rw [movingSkirtNear, movingSkirtNear, ← frozen_near_width_eq (hXr.trans_le hXnr),
    ← frozen_near_width_eq hXr]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hXr hXnr (by norm_num)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Exact representation of the frozen mask by its reduced annuli. -/
theorem mem_frozenSkirt_iff_band {X Q : ℕ} {t : ℝ} (hQ : movingSkirtCutoff X = Q)
    (hB : movingSkirtBudget X) :
    t ∈ frozenSkirt X ↔ ∃ q a : ℕ, reducedWithin (movingSkirtCap X) q a ∧ Q < q ∧
      movingSkirtNarrow Q X q < |t - (a : ℝ)/q| ∧
      |t - (a : ℝ)/q| ≤ movingSkirtNear Q X q := by
  subst Q
  have h := frozen_skirt_eq (n := X) (Q := movingSkirtCutoff X)
    (U := movingSkirtCap X) rfl hB.1 hB.2
  exact Set.ext_iff.mp h t

/-- Oriented cover of the two set differences, with the exact open and closed
endpoints inherited from the annuli. -/
theorem moving_frozenSkirt_differences {X n Q : ℕ} (hXn : X ≤ n)
    (hQX : movingSkirtCutoff X = Q) (hQn : movingSkirtCutoff n = Q)
    (hBX : movingSkirtBudget X) (hBn : movingSkirtBudget n) :
    frozenSkirt n \ frozenSkirt X ⊆ movingInnerCollars Q X n ∪ movingCapTubes Q X n ∧
    frozenSkirt X \ frozenSkirt n ⊆ movingOuterCollars Q X n := by
  have hX : 0 < X := (Nat.zero_le _).trans_lt hBX.2
  have hcap := movingSkirtCap_mono hXn
  constructor
  · rintro t ⟨hnt, hXt⟩
    obtain ⟨q, a, hqa, hqQ, hLo, hHi⟩ := (mem_frozenSkirt_iff_band hQn hBn).mp hnt
    by_cases hqX : q ≤ movingSkirtCap X
    · have hqaX : reducedWithin (movingSkirtCap X) q a := ⟨hqa.1, hqX, hqa.2.2⟩
      have hUpper : |t - (a : ℝ)/q| ≤ movingSkirtNarrow Q X q := by
        apply le_of_not_gt
        intro hb
        exact hXt ((mem_frozenSkirt_iff_band hQX hBX).mpr
          ⟨q, a, hqaX, hqQ, hb, hHi.trans (movingSkirtNear_anti hX hXn)⟩)
      exact Or.inl ⟨q, a, hqaX, hqQ, hLo, hUpper⟩
    · exact Or.inr ⟨q, a, hqa, lt_of_not_ge hqX, hHi⟩
  · rintro t ⟨hXt, hnt⟩
    obtain ⟨q, a, hqa, hqQ, hLo, hHi⟩ := (mem_frozenSkirt_iff_band hQX hBX).mp hXt
    have hqaN : reducedWithin (movingSkirtCap n) q a := ⟨hqa.1, hqa.2.1.trans hcap, hqa.2.2⟩
    have hNarrow : movingSkirtNarrow Q n q < |t - (a : ℝ)/q| :=
      (movingSkirtNarrow_anti hqa.1 hX hXn).trans_lt hLo
    have hOuter : movingSkirtNear Q n q < |t - (a : ℝ)/q| :=
      lt_of_not_ge (fun h => hnt ((mem_frozenSkirt_iff_band hQn hBn).mpr
        ⟨q, a, hqaN, hqQ, hNarrow, h⟩))
    exact ⟨q, a, hqa, hqQ, hOuter, hHi⟩

theorem moving_frozenSkirt_symmDiff_cover {X n Q : ℕ} (hXn : X ≤ n)
    (hQX : movingSkirtCutoff X = Q) (hQn : movingSkirtCutoff n = Q)
    (hBX : movingSkirtBudget X) (hBn : movingSkirtBudget n) :
    (frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n) ⊆
      movingInnerCollars Q X n ∪ movingOuterCollars Q X n ∪ movingCapTubes Q X n := by
  obtain ⟨h1, h2⟩ := moving_frozenSkirt_differences hXn hQX hQn hBX hBn
  intro t ht
  rcases ht with ht | ht
  · rcases h1 ht with hI | hC
    · exact Or.inl (Or.inl hI)
    · exact Or.inr hC
  · exact Or.inl (Or.inr (h2 ht))

private theorem measurable_moving_centre_union (valid : ℕ → ℕ → Prop)
    (band : ℕ → ℕ → Set ℝ) (hBand : ∀ q a, MeasurableSet (band q a)) :
    MeasurableSet {t | ∃ q a : ℕ, valid q a ∧ t ∈ band q a} := by
  classical
  let cells (q a : ℕ) : Set ℝ := if valid q a then band q a else ∅
  have h : {t | ∃ q a : ℕ, valid q a ∧ t ∈ band q a} = ⋃ q, ⋃ a, cells q a := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr fun q => exists_congr fun a => ?_
    by_cases hv : valid q a <;> simp [cells, hv]
  rw [h]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => by
    unfold cells
    split_ifs
    · exact hBand q a
    · exact MeasurableSet.empty

private theorem measurable_moving_collar_union (valid : ℕ → ℕ → Prop)
    (lo hi : ℕ → ℝ) :
    MeasurableSet {t | ∃ q a : ℕ, valid q a ∧
      lo q < |t - (a : ℝ)/q| ∧ |t - (a : ℝ)/q| ≤ hi q} := by
  apply measurable_moving_centre_union valid
    (fun q a => {t | lo q < |t - (a : ℝ)/q|} ∩ {t | |t - (a : ℝ)/q| ≤ hi q})
  intro q a
  have hDist : Measurable fun t : ℝ => |t - (a : ℝ)/q| :=
    ((continuous_id.sub continuous_const).abs).measurable
  exact (measurableSet_lt measurable_const hDist).inter (measurableSet_le hDist measurable_const)

theorem measurable_movingInnerCollars (Q X n : ℕ) :
    MeasurableSet (movingInnerCollars Q X n) := by
  simpa only [movingInnerCollars, and_assoc] using
    (measurable_moving_collar_union (fun q a => reducedWithin (movingSkirtCap X) q a ∧ Q < q)
      (movingSkirtNarrow Q n) (movingSkirtNarrow Q X))

theorem measurable_movingOuterCollars (Q X n : ℕ) :
    MeasurableSet (movingOuterCollars Q X n) := by
  simpa only [movingOuterCollars, and_assoc] using
    (measurable_moving_collar_union (fun q a => reducedWithin (movingSkirtCap X) q a ∧ Q < q)
      (movingSkirtNear Q n) (movingSkirtNear Q X))

theorem measurable_movingCapTubes (Q X n : ℕ) : MeasurableSet (movingCapTubes Q X n) := by
  simpa only [movingCapTubes, and_assoc, Set.mem_ofPred_eq] using
    (measurable_moving_centre_union
      (fun q a => reducedWithin (movingSkirtCap n) q a ∧ movingSkirtCap X < q)
      (fun q a => {t | |t - (a : ℝ)/q| ≤ movingSkirtNear Q n q})
      (fun q a => measurableSet_le ((continuous_id.sub continuous_const).abs).measurable
        measurable_const))

theorem eventually_moving_frozenSkirt_symmDiff_cover :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      movingSkirtCutoff X = movingSkirtCutoff n →
      (frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n) ⊆
        movingInnerCollars (movingSkirtCutoff X) X n ∪
          movingOuterCollars (movingSkirtCutoff X) X n ∪
          movingCapTubes (movingSkirtCutoff X) X n := by
  obtain ⟨T, hT⟩ := GoldbachSkirtBudget.eventually_frozen_skirt_budget
  filter_upwards [eventually_ge_atTop T] with N hNT
  intro X n hNX hXn _ hQ
  exact moving_frozenSkirt_symmDiff_cover hXn rfl hQ.symm
    (hT X (hNT.trans hNX)) (hT n (hNT.trans (hNX.trans hXn)))

end GoldbachNearSkirt

end Goldbach5eaMovingSkirtCover

section Goldbach5eaFrozenPositive

open Filter Finset MeasureTheory Real GoldbachGridConvolution Goldbach5eaPrimeTail
open scoped Topology

namespace GoldbachNearSkirt

theorem lowDivisorMass_add_tailMass (P : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    lowDivisorMass P ⌊b⌋₊ + tailMass P b = divisorMass P := by
  classical
  unfold lowDivisorMass tailMass divisorMass
  have h : P.divisors.filter (fun q => q ≤ ⌊b⌋₊) = P.divisors.filter (fun q : ℕ => (q : ℝ) ≤ b) := by
    ext q
    simp only [mem_filter, Nat.le_floor_iff hb]
  rw [h]
  simpa only [not_le] using Finset.sum_filter_add_sum_filter_not (s := P.divisors)
    (fun q : ℕ => (q : ℝ) ≤ b) (fun q => 1/(q.totient : ℝ))

private theorem eventually_divisorMass_le_mul {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      divisorMass (primorialThrough (log (N : ℝ)^(1/10:ℝ))) ≤ δ*(N : ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := hc.eventually eventually_log_primorial_sqrt
  have hInf := ((tendsto_rpow_atTop (y := (9/10 : ℝ)) (by norm_num)).comp hc).eventually
    (eventually_ge_atTop (1/δ))
  filter_upwards [eventually_ge_atTop (1:ℕ), hp, hInf] with N hN hP hLarge
  change 1/δ ≤ (N : ℝ)^(9/10:ℝ) at hLarge
  have hNr : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hNr
  have hLog : log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  have hGrow := (div_le_iff₀ hδ).mp hLarge
  obtain ⟨_, _, _, _, _, hMass⟩ := hP
  refine hMass.trans ((Real.rpow_le_rpow (Real.log_nonneg hNr) hLog (by norm_num)).trans ?_)
  calc
    _ = 1 * (N : ℝ)^(1/10:ℝ) := (one_mul _).symm
    _ ≤ ((N : ℝ)^(9/10:ℝ)*δ)*(N : ℝ)^(1/10:ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hN0.le _)
    _ = δ * ((N : ℝ)^(9/10:ℝ)*(N : ℝ)^(1/10:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hN0]; norm_num

private theorem tendsto_three_twopow : Tendsto (fun k : ℕ => 3 * 2^k) atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  refine tendsto_atTop.2 fun K => ((tendsto_atTop.1 h) K).mono ?_
  intro k hk
  change K ≤ (2 : ℕ)^k at hk
  omega

/-- The chosen grid contains an even target on which the frozen skirt has a
positive linear Fourier coefficient, if a fixed fraction of the primorialThrough
divisor mass lies above the logarithmic denominator cutoff. -/
theorem eventually_exists_frozen_target_of_tail
    (hTail : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let P := primorialThrough (log (N : ℝ)^(1/10:ℝ))
      c * divisorMass P ≤ tailMass P (log (N : ℝ)^4)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop,
      let N : ℕ := 3 * 2^k
      ∃ X n : ℕ, N ≤ X ∧ X ≤ n ∧ n < X + packetBlockLength N ∧
        n ≤ N + packetTotalLength N ∧ n ≤ 2*N ∧ Even n ∧
        movingSkirtCutoff X = movingSkirtCutoff n ∧
        η*(N : ℝ) ≤ primeMaskFourier N n (frozenSkirt X) := by
  obtain ⟨c₀, hc₀, ht⟩ := hTail
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hc1 : c ≤ 1 := min_le_right .. 
  let ε := c/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ), eventually_spine_fourier_block hε hε1,
    tendsto_three_twopow.eventually ht,
    tendsto_three_twopow.eventually (eventually_frozenSkirt_complement_mean_le hε),
    tendsto_three_twopow.eventually (eventually_divisorMass_le_mul hε)]
    with k hk hF hTail hComp hSmall
  let N : ℕ := 3 * 2^k
  let P := primorialThrough (log (N : ℝ)^(1/10:ℝ))
  let H := packetBlockLength N
  let Δ := packetTotalLength N
  let B := ⌊log (N : ℝ)^4⌋₊
  obtain ⟨hP, hSq, _, _, hΔ, X, hNX, hXH, hG, heven, hFull⟩ := hF
  let G := grid X H P
  let M := divisorMass P
  let L := lowDivisorMass P B
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; positivity)
  change Δ ≤ N/4 at hΔ
  change X+H ≤ N+Δ at hXH
  have hXN : X ≤ 2*N := by omega
  have hM : M = (P : ℝ)/P.totient := by
    simpa only [M, divisorMass, one_div] using
      GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq P hSq
  have hM1 : 1 ≤ M := by
    rw [hM]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hP))).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le P) : (P.totient : ℝ) ≤ P)
  have hLow : L ≤ M - c*M := by
    have ht := (mul_le_mul_of_nonneg_right (min_le_left c₀ 1)
      (zero_le_one.trans hM1)).trans hTail
    have hEq := lowDivisorMass_add_tailMass P (b := log (N : ℝ)^4) (by positivity)
    change L + tailMass P (log (N : ℝ)^4) = M at hEq
    linarith only [ht, hEq]
  have hLsmall : L ≤ ε*(N : ℝ) := (lowDivisorMass_le P B).trans hSmall
  have hU : (1-ε)*(N : ℝ)*M ≤ primeMaskMean N G Set.univ := by
    rw [hM, ← mul_div_assoc]
    simpa only [primeMaskMean, primeMaskFourier, frozenWave, Set.indicator_univ] using hFull
  let A := frozenSkirt X
  have hPart : primeMaskMean N G Set.univ = primeMaskMean N G A + primeMaskMean N G Aᶜ := by
    simpa only [Set.univ_inter] using
      primeMaskMean_split N G (A := Set.univ) (B := A) MeasurableSet.univ (measurable_frozenSkirt X)
  have hC : primeMaskMean N G Aᶜ ≤ (N : ℝ)*(M-c*M) + 2*ε*(N : ℝ) := by
    refine (hComp X hNX hXN hG).trans ?_
    change ((N:ℝ)+1)*L + ε*(N : ℝ) ≤ _
    have hq := mul_le_mul_of_nonneg_left hLow hN0.le
    linarith only [hq, hLsmall]
  have hFpos : c/2*(N : ℝ) < primeMaskMean N G A := by
    have hfactor : 0 ≤ (c-ε)*(N : ℝ) := by
      apply mul_nonneg _ hN0.le
      dsimp [ε]
      linarith only [hc]
    have hgain := mul_le_mul_of_nonneg_left hM1 hfactor
    have hd : ε = c/8 := rfl
    nlinarith only [hU, hC, hPart, hgain, hd, mul_pos hc hN0]
  have hex : ∃ n ∈ G, c/2*(N : ℝ) ≤ primeMaskFourier N n A := by
    by_contra! h
    have hCard : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
    refine (not_le_of_gt hFpos) ((div_le_iff₀ hCard).mpr ?_)
    calc
      _ ≤ ∑ n ∈ G, c/2*(N : ℝ) := sum_le_sum fun n hn => (h n hn).le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨n, hn, hpos⟩ := hex
  obtain ⟨hnX, hnH⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hnN : n ≤ N+Δ := by omega
  have hnn : n ≤ 2*N := by omega
  have hLogX := spine_log_two_closed hk hΔ hNX (by omega : X ≤ N+Δ)
  have hLogN := (heven n hn).2
  have hCut : movingSkirtCutoff X = movingSkirtCutoff n := by
    simp only [movingSkirtCutoff, hLogX, hLogN]
  exact ⟨X, n, hNX, hnX, hnH, hnN, hnn, (heven n hn).1, hCut, hpos⟩

end GoldbachNearSkirt

end Goldbach5eaFrozenPositive

section Goldbach5eaSquareWaveChange

/-!
Uses the finite one-period Parseval theorem of SaladDay in AnalyticLargeSieve,
PR #3535 (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

open Finset MeasureTheory

namespace GoldbachGridConvolution

open Conjectures.Goldbach.AnalyticLargeSieve_aux

private theorem interval_norm_mul_norm_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hLp {F : ℝ → ℂ} (hF : Continuous F) : MemLp F (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
      ((hF.norm.pow 2).intervalIntegrable (0 : ℝ) 1).1
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    Real.HolderConjugate.two_two (hLp hf) (hLp hg)
  simpa only [μ, Real.rpow_two, ← Real.sqrt_eq_rpow,
    intervalIntegral.integral_of_le zero_le_one] using h

theorem interval_square_difference_norm_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, ‖f x ^ 2 - g x ^ 2‖) ≤
      (Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2)) *
      Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x - g x‖ ^ 2) := by
  have hfg : Continuous (fun x => f x - g x) := hf.sub hg
  have h1 : Continuous (fun x => ‖f x‖ * ‖f x - g x‖) := hf.norm.mul hfg.norm
  have h2 : Continuous (fun x => ‖g x‖ * ‖f x - g x‖) := hg.norm.mul hfg.norm
  have h0 : Continuous (fun x => ‖f x ^ 2 - g x ^ 2‖) := ((hf.pow 2).sub (hg.pow 2)).norm
  have hbound (x : ℝ) :
      ‖f x ^ 2 - g x ^ 2‖ ≤ ‖f x‖ * ‖f x - g x‖ + ‖g x‖ * ‖f x - g x‖ := by
    rw [show f x ^ 2 - g x ^ 2 = (f x + g x) * (f x - g x) by ring,
      Complex.norm_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (‖f x‖ * ‖f x - g x‖ + ‖g x‖ * ‖f x - g x‖) :=
      intervalIntegral.integral_mono zero_le_one (h0.intervalIntegrable _ _)
        ((h1.add h2).intervalIntegrable _ _) hbound
    _ = (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖f x - g x‖) +
        (∫ x in (0 : ℝ)..1, ‖g x‖ * ‖f x - g x‖) :=
      intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (interval_norm_mul_norm_le hf hfg) (interval_norm_mul_norm_le hg hfg)

theorem continuous_coefficientWave (s : Finset ℕ) (w : ℕ → ℝ) :
    Continuous (coefficientWave s w) :=
  continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id)))

theorem coefficientWave_energy (s : Finset ℕ) (w : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖coefficientWave s w x‖ ^ 2) = ∑ k ∈ s, w k ^ 2 := by
  simpa only [coefficientWave, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    parseval s (fun k => (w k : ℂ)) 0

theorem coefficientWave_sub_range {N n : ℕ} (hN : N ≤ n) (w : ℕ → ℝ) (x : ℝ) :
    coefficientWave (range (n + 1)) w x - coefficientWave (range (N + 1)) w x =
      coefficientWave (Ioc N n) w x := by
  have hsplit : range (n + 1) = range (N + 1) ∪ Ioc N n := by
    ext k
    simp only [mem_range, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (range (N + 1)) (Ioc N n) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := Finset.mem_range.mp h1
    have := (Finset.mem_Ioc.mp h2).1
    omega
  simp only [coefficientWave]
  rw [hsplit, Finset.sum_union hd]
  abel

theorem coefficientWave_square_change_bound {N n : ℕ} (hN : N ≤ n) (w : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1,
      ‖coefficientWave (range (n + 1)) w x ^ 2 - coefficientWave (range (N + 1)) w x ^ 2‖) ≤
      (Real.sqrt (∑ k ∈ range (n + 1), w k ^ 2) +
        Real.sqrt (∑ k ∈ range (N + 1), w k ^ 2)) *
        Real.sqrt (∑ k ∈ Ioc N n, w k ^ 2) := by
  have h := interval_square_difference_norm_le (continuous_coefficientWave (range (n + 1)) w)
    (continuous_coefficientWave (range (N + 1)) w)
  simpa only [coefficientWave_sub_range hN, coefficientWave_energy] using h

end GoldbachGridConvolution

end Goldbach5eaSquareWaveChange

section Goldbach5eaPrimeWaveFreeze

open Finset MeasureTheory

namespace GoldbachGridConvolution

noncomputable def packetPrimeLogWeight (k : ℕ) : ℝ :=
  if k.Prime then Real.log (k : ℝ) else 0

private theorem prime_log_square_mass_le {N : ℕ} (hN : 0 < N)
    (hL : 1 ≤ Real.log (N : ℝ)) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ 2 * N) :
    (∑ k ∈ s, packetPrimeLogWeight k ^ 2) ≤ (s.card : ℝ) * (4 * Real.log (N : ℝ) ^ 2) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc
    _ ≤ ∑ _k ∈ s, (4 * Real.log (N : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hprime : k.Prime
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast hprime.pos
        have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hprime.one_lt.le
        have hkmax : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hs k hk
        have hc := Real.log_le_log hkpos hkmax
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNreal.ne'] at hc
        have hbound : Real.log (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
        rw [packetPrimeLogWeight, if_pos hprime]
        calc
          _ ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hkone) hbound 2
          _ = _ := by ring
      · simp only [packetPrimeLogWeight, if_neg hprime, zero_pow (by decide : 2 ≠ 0)]
        positivity
    _ = _ := by simp [nsmul_eq_mul]

/-- Changing the cutoff by at most `N / (log N)^20` has a uniformly small
one-period error in the square of the prime-log wave. -/
theorem prime_wave_square_freeze_le {N n Δ : ℕ} (hNn : N ≤ n) (hn : n ≤ N + Δ)
    (hL : 1 ≤ Real.log (N : ℝ)) (hΔ : (Δ : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 20) :
    (∫ x in (0 : ℝ)..1,
      ‖coefficientWave (range (n + 1)) packetPrimeLogWeight x ^ 2 -
        coefficientWave (range (N + 1)) packetPrimeLogWeight x ^ 2‖) ≤
      16 * (N : ℝ) / Real.log (N : ℝ) ^ 8 := by
  set L : ℝ := Real.log (N : ℝ) with hLog
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by
    by_contra! hz
    have hzero : N = 0 := Nat.eq_zero_of_le_zero hz
    simp [hLog, hzero] at hL <;> linarith
  have hNreal : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hΔN : Δ ≤ N := by
    exact_mod_cast hΔ.trans (div_le_self hNreal (one_le_pow₀ hL))
  have hnmax : n ≤ 2 * N := by omega
  have hprefix (j : ℕ) (hj : j ≤ 2 * N) :
      (∑ k ∈ range (j + 1), packetPrimeLogWeight k ^ 2) ≤ 16 * (N : ℝ) * L ^ 2 := by
    have hcard : ((range (j + 1)).card : ℝ) ≤ 4 * (N : ℝ) := by
      rw [Finset.card_range]
      exact_mod_cast (show j + 1 ≤ 4 * N by omega)
    calc
      _ ≤ ((range (j + 1)).card : ℝ) * (4 * L ^ 2) :=
        prime_log_square_mass_le hNpos hL _ fun k hk => by
          have := Finset.mem_range.mp hk
          omega
      _ ≤ (4 * (N : ℝ)) * (4 * L ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have htail : (∑ k ∈ Ioc N n, packetPrimeLogWeight k ^ 2) ≤ 4 * (N : ℝ) / L ^ 18 := by
    have hcard : ((Ioc N n).card : ℝ) ≤ (Δ : ℝ) := by
      rw [Nat.card_Ioc]
      exact_mod_cast (show n - N ≤ Δ by omega)
    calc
      _ ≤ ((Ioc N n).card : ℝ) * (4 * L ^ 2) :=
        prime_log_square_mass_le hNpos hL _ fun k hk => (Finset.mem_Ioc.mp hk).2.trans hnmax
      _ ≤ (Δ : ℝ) * (4 * L ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((N : ℝ) / L ^ 20) * (4 * L ^ 2) :=
        mul_le_mul_of_nonneg_right hΔ (by positivity)
      _ = _ := by field_simp [hLpos.ne'] <;> ring
  have hprefixSqrt (j : ℕ) (hj : j ≤ 2 * N) :
      Real.sqrt (∑ k ∈ range (j + 1), packetPrimeLogWeight k ^ 2) ≤
        4 * Real.sqrt (N : ℝ) * L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (hprefix j hj).trans_eq ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hNreal]
    ring
  have htailSqrt : Real.sqrt (∑ k ∈ Ioc N n, packetPrimeLogWeight k ^ 2) ≤
      2 * Real.sqrt (N : ℝ) / L ^ 9 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, htail.trans_eq ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hNreal, ← pow_mul]
    norm_num
  calc
    _ ≤ _ := coefficientWave_square_change_bound hNn packetPrimeLogWeight
    _ ≤ (4 * Real.sqrt (N : ℝ) * L + 4 * Real.sqrt (N : ℝ) * L) *
          (2 * Real.sqrt (N : ℝ) / L ^ 9) :=
      mul_le_mul (add_le_add (hprefixSqrt n hnmax) (hprefixSqrt N (by omega)))
        htailSqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 16 * (Real.sqrt (N : ℝ)) ^ 2 * L / L ^ 9 := by ring
    _ = _ := by
      rw [Real.sq_sqrt hNreal]
      field_simp [hLpos.ne'] <;> ring

/-- The same cutoff bound survives restriction to a measurable set and
multiplication by a continuous phase of modulus at most one. -/
theorem abs_re_integral_indicator_prime_wave_freeze_le
    {N n Δ : ℕ} (hNn : N ≤ n) (hn : n ≤ N + Δ)
    (hL : 1 ≤ Real.log (N : ℝ)) (hΔ : (Δ : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 20)
    {A : Set ℝ} (hA : MeasurableSet A) {phase : ℝ → ℂ} (hphase : Continuous phase)
    (hunit : ∀ x, ‖phase x‖ ≤ 1) :
    |(∫ x in (0 : ℝ)..1, A.indicator (fun y =>
      (coefficientWave (range (n + 1)) packetPrimeLogWeight y ^ 2 -
        coefficientWave (range (N + 1)) packetPrimeLogWeight y ^ 2) * phase y) x).re| ≤
      16 * (N : ℝ) / Real.log (N : ℝ) ^ 8 := by
  let f : ℝ → ℂ := fun x =>
    coefficientWave (range (n + 1)) packetPrimeLogWeight x ^ 2 -
      coefficientWave (range (N + 1)) packetPrimeLogWeight x ^ 2
  let g : ℝ → ℂ := A.indicator (fun x => f x * phase x)
  have hf : Continuous f := by
    exact ((continuous_coefficientWave _ _).pow 2).sub ((continuous_coefficientWave _ _).pow 2)
  have hg0 : IntervalIntegrable (fun x => f x * phase x) volume 0 1 :=
    (hf.mul hphase).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume 0 1 := ⟨hg0.1.indicator hA, hg0.2.indicator hA⟩
  have hnorm : ∀ x, ‖g x‖ ≤ ‖f x‖ := by
    intro x
    by_cases hx : x ∈ A
    · simp only [g, Set.indicator_of_mem hx, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hunit x)
    · simp only [g, Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  change |(∫ x in (0 : ℝ)..1, g x).re| ≤ _
  calc
    _ ≤ ‖∫ x in (0 : ℝ)..1, g x‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ x in (0 : ℝ)..1, ‖g x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ :=
      intervalIntegral.integral_mono (by norm_num) hg.norm (hf.norm.intervalIntegrable _ _) hnorm
    _ ≤ _ := prime_wave_square_freeze_le hNn hn hL hΔ

end GoldbachGridConvolution

end Goldbach5eaPrimeWaveFreeze

section Goldbach5eaMassPNTCheck

namespace Goldbach5eaMassPNT

/- SPDX-License-Identifier: Apache-2.0 -/

/-
Prime number theorem input: Mathlib's Nat.isEquivalent_primeCounting, in
Mathlib.NumberTheory.LSeries.WeakPNT (at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The prime reciprocal band bounds follow from Mathlib.NumberTheory.AbelSummation.
-/

namespace GoldbachPNTBand

open Filter Finset MeasureTheory Set
open scoped Topology Interval

private noncomputable def primeCount (t : ℝ) : ℝ :=
  (Nat.primeCounting ⌊t⌋₊ : ℝ)

private def primeCoeff (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

private theorem prime_count_sum (t : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeCoeff n = primeCount t := by
  unfold primeCount
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Nat.range_succ_eq_Icc_zero, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  simp [primeCoeff]

private theorem inv_sq_continuousOn {l u : ℝ} (hl : 0 < l) :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc l u) :=
  (continuous_pow 2).continuousOn.inv₀
    (fun _ ht => pow_ne_zero 2 (hl.trans_le ht.1).ne')

private theorem count_kernel_integrable {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    IntervalIntegrable (fun t : ℝ => primeCount t / t ^ 2) volume l u := by
  have h := integrableOn_mul_sum_Icc primeCoeff (m := 0) hl.le
    (inv_sq_continuousOn (u := u) hl).integrableOn_Icc
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).2
  simpa only [prime_count_sum, div_eq_mul_inv, mul_comm] using
    h.mono_set Set.Ioc_subset_Icc_self

private theorem reciprocal_band_abel {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    (∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeCount u / u - primeCount l / l +
        ∫ t in l..u, primeCount t / t ^ 2 := by
  have hDiff (t : ℝ) (ht : t ∈ Set.Icc l u) :
      DifferentiableAt ℝ (fun v : ℝ => v⁻¹) t :=
    (hasDerivAt_inv (hl.trans_le ht.1).ne').differentiableAt
  have hInt : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc l u) := by
    rw [deriv_inv']
    exact (inv_sq_continuousOn hl).neg.integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul primeCoeff hl.le hlu hDiff hInt
  have hSum :
      (∑ p ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊, (p : ℝ)⁻¹ * primeCoeff p) =
        ∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [primeCoeff, hp, one_div]
  simp only [hSum, prime_count_sum, deriv_inv, neg_mul, integral_neg, sub_neg_eq_add] at h
  rw [← intervalIntegral.integral_of_le hlu] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

private theorem log_kernel_integrable {l u : ℝ} (hl : 1 < l) (hlu : l ≤ u) :
    IntervalIntegrable (fun t : ℝ => (t * Real.log t)⁻¹) volume l u := by
  apply ContinuousOn.intervalIntegrable_of_Icc hlu
  intro t ht
  have ht0 := zero_lt_one.trans (hl.trans_le ht.1)
  have hlog := Real.log_pos (hl.trans_le ht.1)
  exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
    (mul_ne_zero ht0.ne' hlog.ne')).continuousWithinAt

private theorem log_kernel_integral {l u : ℝ} (hl : 1 < l) (hlu : l ≤ u) :
    (∫ t in l..u, (t * Real.log t)⁻¹) = Real.log (Real.log u) - Real.log (Real.log l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.log (Real.log t)) _ (log_kernel_integrable hl hlu)
  rw [Set.uIcc_of_le hlu]
  intro t ht
  have ht0 := zero_lt_one.trans (hl.trans_le ht.1)
  have hlog := Real.log_pos (hl.trans_le ht.1)
  simpa only [Function.comp_def, mul_inv_rev, mul_comm] using
    (Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log ht0.ne')

private theorem loglog_difference {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) :
    Real.log (Real.log (x ^ b)) - Real.log (Real.log (x ^ a)) = Real.log (b / a) := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [Real.log_rpow hx0 b, Real.log_rpow hx0 a, Real.log_mul hb.ne' hl.ne',
    Real.log_mul ha.ne' hl.ne', Real.log_div hb.ne' ha.ne']
  ring

private theorem eventually_prime_count_bounds :
    ∀ᶠ t : ℝ in atTop,
      (3 / 4 : ℝ) * (t / Real.log t) ≤ primeCount t ∧
      primeCount t ≤ (3 / 2 : ℝ) * (t / Real.log t) := by
  have hnz : ∀ᶠ t : ℝ in atTop, t / Real.log t ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono (fun _ ht =>
      div_ne_zero (zero_lt_one.trans ht).ne' (Real.log_pos ht).ne')
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hnz).1 Nat.isEquivalent_primeCounting
  have hl := htend.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  have hu := htend.eventually_lt_const (show (1 : ℝ) < 3 / 2 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hl, hu] with t ht htl htu
  have hp : 0 < t / Real.log t := div_pos (zero_lt_one.trans ht) (Real.log_pos ht)
  change (3 / 4 : ℝ) < primeCount t / (t / Real.log t) at htl
  change primeCount t / (t / Real.log t) < (3 / 2 : ℝ) at htu
  exact ⟨(lt_div_iff₀ hp).1 htl |>.le, by
    simpa only [mul_comm] using ((div_lt_iff₀ hp).1 htu).le⟩

theorem eventually_reciprocal_band_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (b / a) / 2 ≤
        (∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
      (∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p) ≤
        2 * Real.log (b / a) := by
  let L := Real.log (b / a)
  have hL : 0 < L := Real.log_pos ((one_lt_div ha).2 hab)
  obtain ⟨T, hT⟩ := eventually_atTop.1 eventually_prime_count_bounds
  have hPow : Tendsto (fun x : ℝ => x ^ a) atTop atTop := tendsto_rpow_atTop ha
  have hLog := (Real.tendsto_log_atTop.comp hPow).eventually_ge_atTop (6 / L)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hPow.eventually (eventually_ge_atTop (max 2 T)), hLog] with x hx hxl hLargeLog
  let l := x ^ a
  let u := x ^ b
  have hlo : 1 < l := one_lt_two.trans_le ((le_max_left 2 T).trans hxl)
  have hTlo : T ≤ l := (le_max_right 2 T).trans hxl
  have hlu : l ≤ u := Real.rpow_le_rpow_of_exponent_le hx.le hab.le
  have hEnd (t : ℝ) (ht : l ≤ t) : 0 ≤ primeCount t / t ∧ primeCount t / t ≤ L / 4 := by
    have h1 := hlo.trans_le ht
    have hPos := zero_lt_one.trans h1
    have hLogP := Real.log_pos h1
    have hlog : 6 / L ≤ Real.log t :=
      hLargeLog.trans (Real.log_le_log (zero_lt_one.trans hlo) ht)
    have hSix := (div_le_iff₀ hL).1 hlog
    refine ⟨div_nonneg (Nat.cast_nonneg _) hPos.le, ?_⟩
    calc
      primeCount t / t ≤ ((3 / 2 : ℝ) * (t / Real.log t)) / t :=
        div_le_div_of_nonneg_right (hT t (hTlo.trans ht)).2 hPos.le
      _ = (3 / 2 : ℝ) / Real.log t := by field_simp
      _ ≤ L / 4 := (div_le_iff₀ hLogP).2 (by nlinarith only [hSix])
  have hKernelScale (t : ℝ) (ht : t ∈ Set.Icc l u) (c : ℝ) :
      c * (t / Real.log t) / t ^ 2 = c * (t * Real.log t)⁻¹ := by
    have ht0 := zero_lt_one.trans (hlo.trans_le ht.1)
    have hlog := Real.log_pos (hlo.trans_le ht.1)
    field_simp
  have hIntP := count_kernel_integrable (zero_lt_one.trans hlo) hlu
  have hIntL := log_kernel_integrable hlo hlu
  have hMain :
      (∫ t in l..u, (t * Real.log t)⁻¹) = L :=
    (log_kernel_integral hlo hlu).trans (loglog_difference ha (ha.trans hab) hx)
  have hLow := intervalIntegral.integral_mono_on hlu (hIntL.const_mul (3 / 4 : ℝ)) hIntP
    (fun t ht => by
      rw [← hKernelScale t ht]
      exact div_le_div_of_nonneg_right (hT t (hTlo.trans ht.1)).1 (sq_nonneg t))
  have hUp := intervalIntegral.integral_mono_on hlu hIntP (hIntL.const_mul (3 / 2 : ℝ))
    (fun t ht => by
      rw [← hKernelScale t ht]
      exact div_le_div_of_nonneg_right (hT t (hTlo.trans ht.1)).2 (sq_nonneg t))
  rw [intervalIntegral.integral_const_mul, hMain] at hLow hUp
  change L / 2 ≤
      (∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
    (∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, (1 : ℝ) / p) ≤ 2 * L
  rw [reciprocal_band_abel (zero_lt_one.trans hlo) hlu]
  have hl := hEnd l le_rfl
  have hu := hEnd u hlu
  constructor <;> linarith only [hLow, hUp, hl.1, hl.2, hu.1, hu.2, hL]

end GoldbachPNTBand

namespace GoldbachPrimePowerBand

open Finset Filter Real
open scoped Topology

noncomputable section

def reciprocalPrimeBand (a b x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p

theorem eventually_reciprocal_band_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop,
      log (b / a) / 2 ≤ reciprocalPrimeBand a b x ∧
      reciprocalPrimeBand a b x ≤ 2 * log (b / a) :=
  GoldbachPNTBand.eventually_reciprocal_band_bounds ha hab

def eulerPrimeBand (a b x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, 1 / ((p : ℝ) - 1)

theorem eventually_euler_band_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, log (b / a) / 2 ≤ eulerPrimeBand a b x := by
  filter_upwards [eventually_reciprocal_band_bounds ha hab] with x hx
  apply hx.1.trans
  unfold reciprocalPrimeBand eulerPrimeBand
  apply Finset.sum_le_sum
  intro p hp
  have hPrime := (mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hPrime.two_le
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (sub_le_self _ zero_le_one)

theorem eventually_euler_bands_lower {ι : Type*} [Finite ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    ∀ᶠ x : ℝ in atTop, ∀ i, log (b i / a i) / 2 ≤ eulerPrimeBand (a i) (b i) x :=
  eventually_all.2 fun i => eventually_euler_band_lower (ha i) (hab i)

/-- Ordered, nonoverlapping exponent bands have disjoint sets of primes. -/
theorem prime_bands_disjoint {a b c d x : ℝ} (hx : 1 ≤ x) (hbc : b ≤ c) :
    Disjoint ((Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime)
      ((Ioc ⌊x ^ c⌋₊ ⌊x ^ d⌋₊).filter Nat.Prime) :=
  (Ioc_disjoint_Ioc_of_le (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx hbc))).mono
    (filter_subset ..) (filter_subset ..)

/-- Every band lower bound contributes independently to the product. -/
theorem eventually_euler_band_product_lower {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    ∀ᶠ x : ℝ in atTop,
      (∏ i, log (b i / a i) / 2) ≤ ∏ i, eulerPrimeBand (a i) (b i) x := by
  filter_upwards [eventually_euler_bands_lower a b ha hab] with x hx
  apply Finset.prod_le_prod₀
  · intro i _
    exact div_nonneg (log_pos ((one_lt_div (ha i)).mpr (hab i))).le (by norm_num)
  · intro i _
    exact hx i

noncomputable def highBandLeft (i : Fin 51) : ℝ := 4 / 5 + (i.val : ℝ) / 255
noncomputable def highBandRight (i : Fin 51) : ℝ := 4 / 5 + ((i.val : ℝ) + 1) / 255

noncomputable def highBand (y : ℝ) (i : Fin 51) : Finset ℕ :=
  (Ioc ⌊y ^ highBandLeft i⌋₊ ⌊y ^ highBandRight i⌋₊).filter Nat.Prime

private theorem high_band_positive (i : Fin 51) : 0 < highBandLeft i := by
  unfold highBandLeft
  positivity

private theorem high_band_nonempty_exponents (i : Fin 51) : highBandLeft i < highBandRight i := by
  unfold highBandLeft highBandRight
  linarith

theorem high_band_right_le_one (i : Fin 51) : highBandRight i ≤ 1 := by
  unfold highBandRight
  have : (i.val : ℝ) ≤ 50 := by
    exact_mod_cast (show i.val ≤ 50 by have := i.isLt; omega)
  linarith

theorem high_bands_pairwise_disjoint {y : ℝ} (hy : 1 ≤ y) :
    Pairwise (fun i j : Fin 51 => Disjoint (highBand y i) (highBand y j)) := by
  intro i j hne
  have key (i j : Fin 51) (h : i < j) : Disjoint (highBand y i) (highBand y j) := by
    apply prime_bands_disjoint hy
    have h' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from Nat.succ_le_of_lt h)
    unfold highBandRight highBandLeft
    linarith
  exact (lt_or_gt_of_ne hne).elim (key i j) (fun h => (key j i h).symm)

/-- Each admissible choice of one prime from each of the 51 bands exceeds y^40. -/
theorem chosen_product_large {y : ℝ} (hy : 1 < y) {f : Fin 51 → ℕ}
    (hf : f ∈ Fintype.piFinset (highBand y)) :
    y ^ (40 : ℝ) < ((∏ i, f i : ℕ) : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  have hpoint (i : Fin 51) : y ^ (4 / 5 : ℝ) ≤ (f i : ℝ) := by
    have hi := (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1).1
    have h : y ^ highBandLeft i < (f i : ℝ) := (Nat.floor_lt (rpow_nonneg hy0 _)).mp hi
    apply (rpow_le_rpow_of_exponent_le hy.le ?_).trans h.le
    unfold highBandLeft
    exact le_add_of_nonneg_right (by positivity)
  calc
    y ^ (40 : ℝ) < y ^ (204 / 5 : ℝ) := rpow_lt_rpow_of_exponent_lt hy (by norm_num)
    _ = (y ^ (4 / 5 : ℝ)) ^ (51 : ℕ) := by
      rw [← rpow_mul_natCast hy0]
      norm_num
    _ = ∏ _ : Fin 51, y ^ (4 / 5 : ℝ) := by simp
    _ ≤ ∏ i, (f i : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => rpow_nonneg hy0 _) (fun i _ => hpoint i)
    _ = _ := by push_cast; rfl

noncomputable def highBandMassConstant : ℝ :=
  ∏ i : Fin 51, log (highBandRight i / highBandLeft i) / 2

theorem high_band_mass_constant_pos : 0 < highBandMassConstant := by
  unfold highBandMassConstant
  apply Finset.prod_pos
  intro i _
  exact div_pos (log_pos ((one_lt_div (high_band_positive i)).mpr (high_band_nonempty_exponents i)))
    (by norm_num)

theorem eventually_high_band_mass :
    ∀ᶠ y : ℝ in atTop, highBandMassConstant ≤
      ∏ i : Fin 51, ∑ p ∈ highBand y i, 1 / ((p : ℝ) - 1) :=
  eventually_euler_band_product_lower highBandLeft highBandRight
    high_band_positive high_band_nonempty_exponents

end
end GoldbachPrimePowerBand



open scoped BigOperators

namespace GoldbachPrimeBands

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def products (bands : ι → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset bands).image (fun f => ∏ i, f i)

omit [Fintype ι] in
private theorem band_index {bands : ι → Finset ℕ}
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    {i j : ι} {p : ℕ} (hi : p ∈ bands i) (hj : p ∈ bands j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hDisjoint hne) hi hj

theorem product_injOn (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime) :
    Set.InjOn (fun f : ι → ℕ => ∏ i, f i) (Fintype.piFinset bands : Set (ι → ℕ)) := by
  intro f hf g hg hp
  have hfBand := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf)
  have hgBand := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg)
  funext i
  have hpi := hPrime i _ (hfBand i)
  change (∏ j, f j) = (∏ j, g j) at hp
  have hd : f i ∣ ∏ j, g j := by
    rw [← hp]
    exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := (hpi.prime.dvd_finsetProd_iff g).mp hd
  have hpq := (Nat.prime_dvd_prime_iff_eq hpi (hPrime j _ (hgBand j))).mp hj
  have hij := band_index hDisjoint (hfBand i) (hpq.symm ▸ hgBand j)
  simpa only [← hij] using hpq

private theorem choice_injective {bands : ι → Finset ℕ}
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    {f : ι → ℕ} (hf : f ∈ Fintype.piFinset bands) : Function.Injective f := by
  have hBand := Fintype.mem_piFinset.mp hf
  intro i j hij
  exact band_index hDisjoint (hBand i) (hij.symm ▸ hBand j)

omit [Fintype ι] in
private theorem totient_prod (f : ι → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) (s : Finset ι) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hc : (f i).Coprime (∏ j ∈ s, f j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hi ((hinj h).symm ▸ hj))
      simp only [Finset.prod_insert hi, Nat.totient_mul hc, Nat.totient_prime (hp i), ih]

theorem sum_totient_weights (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime) :
    (∑ d ∈ products bands, 1 / (d.totient : ℝ)) =
      ∏ i, ∑ p ∈ bands i, 1 / ((p : ℝ) - 1) := by
  rw [products, Finset.sum_image (product_injOn bands hDisjoint hPrime), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hp : ∀ i, (f i).Prime := fun i => hPrime i _ (Fintype.mem_piFinset.mp hf i)
  simp only [one_div, totient_prod f (choice_injective hDisjoint hf) hp Finset.univ,
    Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_sub (hp i).one_lt.le, Nat.cast_one]

theorem choice_product_dvd (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime)
    {P : ℕ} (hP : P ≠ 0) (hDiv : ∀ i p, p ∈ bands i → p ∣ P)
    {f : ι → ℕ} (hf : f ∈ Fintype.piFinset bands) : (∏ i, f i) ∣ P := by
  have hBand := Fintype.mem_piFinset.mp hf
  have hs : Finset.univ.image f ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hPrime i _ (hBand i), hDiv i _ (hBand i), hP⟩
  have hd := (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd P)
  simpa only [Finset.prod_image (choice_injective hDisjoint hf).injOn, id_eq] using hd

theorem prod_sums_le_divisor_mass (bands : ι → Finset ℕ)
    (hDisjoint : Pairwise (fun i j => Disjoint (bands i) (bands j)))
    (hPrime : ∀ i p, p ∈ bands i → p.Prime)
    {P : ℕ} (hP : P ≠ 0) (hDiv : ∀ i p, p ∈ bands i → p ∣ P)
    (Good : ℕ → Prop) [DecidablePred Good]
    (hWindow : ∀ f ∈ Fintype.piFinset bands, Good (∏ i, f i)) :
    (∏ i, ∑ p ∈ bands i, 1 / ((p : ℝ) - 1)) ≤
      ∑ d ∈ P.divisors with Good d, 1 / (d.totient : ℝ) := by
  rw [← sum_totient_weights bands hDisjoint hPrime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨choice_product_dvd bands hDisjoint hPrime hP hDiv hf, hP⟩,
        hWindow f hf⟩
  · intro d _ _
    positivity

end GoldbachPrimeBands


open scoped BigOperators

namespace GoldbachDivisorTail

private theorem gcd_pair_left {A B a b : ℕ} (hAB : A.Coprime B)
    (ha : a ∈ A.divisors) (hb : b ∈ B.divisors) : (a * b).gcd A = a := by
  rw [Nat.mul_comm a b]
  exact Nat.gcd_mul_of_coprime_of_dvd
    (hAB.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hb))
    (Nat.dvd_of_mem_divisors ha)

theorem mass_mul_tail_le {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A.Coprime B) (r : ℝ) :
    (∑ a ∈ A.divisors, 1 / (a.totient : ℝ)) *
        (∑ b ∈ (B.divisors.filter (fun b : ℕ => r < (b : ℝ))), 1 / (b.totient : ℝ)) ≤
      ∑ d ∈ ((A * B).divisors.filter (fun d : ℕ => r < (d : ℝ))), 1 / (d.totient : ℝ) := by
  let tailB := B.divisors.filter (fun b : ℕ => r < (b : ℝ))
  let pairs := A.divisors.product tailB
  let prodPair : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  let w : ℕ → ℝ := fun d => 1 / (d.totient : ℝ)
  have hinj : Set.InjOn prodPair (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hcd)
    have hb' := (Finset.mem_filter.mp hb).1
    have hd' := (Finset.mem_filter.mp hd).1
    change a * b = c * d at he
    have hleft : a = c := calc
      a = (a * b).gcd A := (gcd_pair_left hAB ha hb').symm
      _ = (c * d).gcd A := congrArg (fun n : ℕ => n.gcd A) he
      _ = c := gcd_pair_left hAB hc hd'
    have hright : b = d := calc
      b = (b * a).gcd B := (gcd_pair_left hAB.symm hb' ha).symm
      _ = (d * c).gcd B := by rw [Nat.mul_comm b a, Nat.mul_comm d c, he]
      _ = d := gcd_pair_left hAB.symm hd' hc
    exact Prod.ext hleft hright
  have hsub : pairs.image prodPair ⊆ (A * B).divisors.filter (fun d : ℕ => r < (d : ℝ)) := by
    intro q hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hb', hbr⟩ := Finset.mem_filter.mp hb
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have hba : b ≤ a * b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b ha1
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb'),
          Nat.ne_of_gt (Nat.mul_pos hA hB)⟩,
        hbr.trans_le (by exact_mod_cast hba)⟩
  have hmass :
      (∑ z ∈ pairs, w (prodPair z)) =
        (∑ a ∈ A.divisors, w a) * (∑ b ∈ tailB, w b) := by
    calc
      _ = ∑ a ∈ A.divisors, ∑ b ∈ tailB, w (a * b) :=
        Finset.sum_product A.divisors tailB (fun z => w (prodPair z))
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hc := (hAB.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)
        simp only [w, Nat.totient_mul hc, Nat.cast_mul, one_div, mul_inv_rev] <;> ring
  change (∑ a ∈ A.divisors, w a) * (∑ b ∈ tailB, w b) ≤
    ∑ d ∈ ((A * B).divisors.filter (fun d : ℕ => r < (d : ℝ))), w d
  rw [← hmass, ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by dsimp [w]; positivity)

end GoldbachDivisorTail


open Finset

namespace GoldbachFiniteEulerProduct

theorem prime_band_product_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hrecip : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) :=
      (div_le_div_iff₀ hp1 hp0).2 (by linarith)
    calc
      (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
        field_simp
        ring
      _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := Real.add_one_le_exp _
      _ ≤ Real.exp (2 * (p : ℝ)⁻¹) :=
        Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hrecip)

theorem reciprocal_totient_divisor_sum_eq_prime_product (P : ℕ) (hP : Squarefree P) :
    (∑ d ∈ P.divisors, ((d.totient : ℕ) : ℝ)⁻¹) =
      ∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => ((d.totient : ℕ) : ℝ)⁻¹, by simp⟩
  have hm : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      change ((↑(a * b).totient : ℝ))⁻¹ = ((↑a.totient : ℝ))⁻¹ * ((↑b.totient : ℝ))⁻¹
      rw [Nat.totient_mul hab, Nat.cast_mul, mul_inv_rev, mul_comm]
  change (∑ d ∈ P.divisors, f d) = _
  rw [← hm.prodPrimeFactors_one_add_of_squarefree hP]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp1 : 1 ≤ p := hprime.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hpR : (p : ℝ) - 1 ≠ 0 := by linarith
  change 1 + ((↑p.totient : ℝ))⁻¹ = _
  rw [Nat.totient_prime hprime, Nat.cast_sub hp1, Nat.cast_one]
  field_simp
  ring

theorem reciprocal_totient_divisor_sum_eq (P : ℕ) (hP : Squarefree P) :
    ∑ d ∈ P.divisors, ((d.totient : ℕ) : ℝ)⁻¹ = (P : ℝ) / P.totient := by
  have hφ : P.totient = ∏ p ∈ P.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hP,
      Nat.div_self (Nat.pos_of_ne_zero hP.ne_zero), one_mul]
  rw [reciprocal_totient_divisor_sum_eq_prime_product P hP]
  calc
    (∏ p ∈ P.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ P.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    _ = (P : ℝ) / P.totient := by
      rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hP, ← hφ]

theorem prime_band_reciprocal_totient_sum_le
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ d ∈ (∏ p ∈ S, p).divisors, ((d.totient : ℕ) : ℝ)⁻¹) ≤
      Real.exp (2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  have hP : Squarefree (∏ p ∈ S, p) :=
    squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq))
      (fun p hp => (hS p hp).prime.squarefree)
  rw [reciprocal_totient_divisor_sum_eq_prime_product _ hP, Nat.primeFactors_prod hS]
  exact prime_band_product_le S fun p hp => (hS p hp).two_le

end GoldbachFiniteEulerProduct


namespace Goldbach5eaPrimeTail

open Finset Filter Real GoldbachPrimePowerBand
open scoped Topology

noncomputable section

def primesThrough (y : ℝ) : Finset ℕ := (Ioc 0 ⌊y⌋₊).filter Nat.Prime
def primorialThrough (y : ℝ) : ℕ := ∏ p ∈ primesThrough y, p
def divisorMass (P : ℕ) : ℝ := ∑ d ∈ P.divisors, 1 / (d.totient : ℝ)
def tailMass (P : ℕ) (r : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => r < (d : ℝ)), 1 / (d.totient : ℝ)

private theorem squarefree_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq))
    (fun p hp => (hS p hp).prime.squarefree)

private theorem mass_mul {A B : ℕ} (ha : Squarefree A) (hb : Squarefree B)
    (hab : Squarefree (A * B)) (hcop : A.Coprime B) :
    divisorMass (A * B) = divisorMass A * divisorMass B := by
  unfold divisorMass
  simp only [one_div]
  rw [GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ ha,
    GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ hb,
    GoldbachFiniteEulerProduct.reciprocal_totient_divisor_sum_eq _ hab,
    Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

private theorem high_band_in_large {y : ℝ} (hy : 1 ≤ y) (i : Fin 51) :
    highBand y i ⊆ (Ioc ⌊y ^ (2 / 5 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime := by
  intro p hp
  obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
  have hlo : (2 / 5 : ℝ) ≤ highBandLeft i := by
    unfold highBandLeft
    have hx : 0 ≤ (i.val : ℝ) / 255 := by positivity
    linarith
  have hhi := high_band_right_le_one i
  have hlo' := Nat.floor_mono (rpow_le_rpow_of_exponent_le hy hlo)
  have hhi' : ⌊y ^ highBandRight i⌋₊ ≤ ⌊y⌋₊ := by
    simpa only [rpow_one] using Nat.floor_mono (rpow_le_rpow_of_exponent_le hy hhi)
  obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpI
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo'.trans_lt hpl, hpu.trans hhi'⟩, hpPrime⟩

set_option maxHeartbeats 800000 in
/-- Large divisors carry a fixed positive fraction of the reciprocal-totient
mass of the full primorialThrough, using the prime number theorem on fixed bands. -/
theorem eventually_relative_primorial_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * divisorMass (primorialThrough y) ≤ tailMass (primorialThrough y) (y ^ (40 : ℝ)) := by
  let K : ℝ := exp (4 * log (5 / 2))
  let c : ℝ := highBandMassConstant / K
  have hK : K > 0 := exp_pos _
  have hc : c > 0 := div_pos high_band_mass_constant_pos hK
  refine ⟨c, hc, ?_⟩
  have hUL := eventually_reciprocal_band_bounds (a := (2 / 5 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hUL, eventually_high_band_mass] with y hy hu hl
  let S := primesThrough (y ^ (2 / 5 : ℝ))
  let T := (Ioc ⌊y ^ (2 / 5 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime
  let A : ℕ := ∏ p ∈ S, p
  let B : ℕ := ∏ p ∈ T, p
  have hs : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have ht : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp hp).2
  have ha : Squarefree A := squarefree_product hs
  have hb : Squarefree B := squarefree_product ht
  have hp : Squarefree (primorialThrough y) := squarefree_product fun p hp => (mem_filter.mp hp).2
  have hdis : Disjoint S T :=
    (Ioc_disjoint_Ioc_of_le (le_refl ⌊y ^ (2 / 5 : ℝ)⌋₊)).mono
      (filter_subset ..) (filter_subset ..)
  have hsplit : primorialThrough y = A * B := by
    have hfloor : ⌊y ^ (2 / 5 : ℝ)⌋₊ ≤ ⌊y⌋₊ := by
      simpa only [rpow_one] using Nat.floor_mono
        (rpow_le_rpow_of_exponent_le hy.le (show (2 / 5 : ℝ) ≤ 1 by norm_num))
    have hset : S ∪ T = primesThrough y := by
      unfold S T primesThrough
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hfloor]
    unfold primorialThrough A B
    rw [← hset, prod_union hdis]
  have hcop : A.Coprime B := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hs p hp) (ht q hq)).mpr
    intro he
    subst q
    exact Finset.disjoint_left.mp hdis hp hq
  have hApos : 0 < A := Nat.pos_of_ne_zero ha.ne_zero
  have hBpos : 0 < B := Nat.pos_of_ne_zero hb.ne_zero
  have hdiv : ∀ i p, p ∈ highBand y i → p ∣ B := by
    intro i p hp
    exact Finset.dvd_prod_of_mem id (high_band_in_large hy.le i hp)
  have hmass : highBandMassConstant ≤ tailMass B (y ^ (40 : ℝ)) :=
    hl.trans (GoldbachPrimeBands.prod_sums_le_divisor_mass (highBand y)
      (high_bands_pairwise_disjoint hy.le)
      (fun i p hp => ht p (high_band_in_large hy.le i hp))
      hBpos.ne' hdiv (fun d : ℕ => y ^ (40 : ℝ) < (d : ℝ))
      (fun f hf => chosen_product_large hy hf))
  have hBtotal : divisorMass B ≤ K := by
    have hsum : (∑ p ∈ T, (1 : ℝ) / p) ≤ 2 * log (5 / 2) := by
      simpa only [reciprocalPrimeBand, rpow_one, show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
        using hu.2
    have hp := GoldbachFiniteEulerProduct.prime_band_reciprocal_totient_sum_le T ht
    have hbexp : divisorMass B ≤ exp (2 * ∑ p ∈ T, (1 : ℝ) / p) := by
      simpa only [divisorMass, B, one_div] using hp
    exact hbexp.trans (exp_le_exp.mpr (by linarith only [hsum]))
  have hscaled : c * divisorMass B ≤ highBandMassConstant := by
    calc
      _ ≤ c * K := mul_le_mul_of_nonneg_left hBtotal hc.le
      _ = _ := div_mul_cancel₀ _ hK.ne'
  have hAtotal : 0 ≤ divisorMass A := by unfold divisorMass; positivity
  rw [hsplit, mass_mul ha hb (hsplit ▸ hp) hcop]
  calc
    c * (divisorMass A * divisorMass B) = divisorMass A * (c * divisorMass B) := by ring
    _ ≤ divisorMass A * highBandMassConstant := mul_le_mul_of_nonneg_left hscaled hAtotal
    _ ≤ divisorMass A * tailMass B (y ^ (40 : ℝ)) := mul_le_mul_of_nonneg_left hmass hAtotal
    _ ≤ tailMass (A * B) (y ^ (40 : ℝ)) := GoldbachDivisorTail.mass_mul_tail_le hApos hBpos hcop _

/-- The same positive proportion at the primorialThrough scale used for the arc average. -/
theorem eventually_logarithmic_primorial_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * divisorMass (primorialThrough (log x ^ (1 / 10 : ℝ))) ≤
        tailMass (primorialThrough (log x ^ (1 / 10 : ℝ))) (log x ^ (4 : ℕ)) := by
  obtain ⟨c, hc, htail⟩ := eventually_relative_primorial_tail
  refine ⟨c, hc, ?_⟩
  have hs : Tendsto (fun x : ℝ => log x ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp tendsto_log_atTop
  have hx := hs.eventually htail
  filter_upwards [eventually_ge_atTop (1 : ℝ), hx] with x h1 h
  have he : (log x ^ (1 / 10 : ℝ)) ^ (40 : ℝ) = log x ^ (4 : ℕ) := by
    rw [← rpow_mul (log_nonneg h1), show (1 / 10 : ℝ) * 40 = 4 by norm_num]
    exact rpow_ofNat _ 4
  simpa only [he] using h

end
end Goldbach5eaPrimeTail

end Goldbach5eaMassPNT

end Goldbach5eaMassPNTCheck

section Goldbach5eaFinalContradiction

open Filter Finset MeasureTheory GoldbachGridConvolution Goldbach5eaPrimeTail
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex continuous_Ex norm_Ex)
open scoped Topology

namespace GoldbachNearSkirt

theorem abs_primeMaskFourier_change_mask_le {N n : ℕ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |primeMaskFourier N n A - primeMaskFourier N n B| ≤
      primeMaskEnergy N ((A \ B) ∪ (B \ A)) := by
  let f : ℝ → ℂ := fun x => frozenWave N x^2 * Ex (-(n:ℝ)*x)
  let F : ℝ → ℝ := fun x => ‖frozenWave N x‖^2
  have hf : Continuous f := ((continuous_frozenWave N).pow 2).mul
    (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hfi (C : Set ℝ) (hC : MeasurableSet C) : IntervalIntegrable (C.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator hC,(hf.intervalIntegrable 0 1).2.indicator hC⟩
  change |(∫ t in (0:ℝ)..1,A.indicator f t).re - (∫ t in (0:ℝ)..1,B.indicator f t).re| ≤ _
  rw [← Complex.sub_re, ← intervalIntegral.integral_sub (hfi A hA) (hfi B hB)]
  apply (Complex.abs_re_le_norm _).trans
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
  apply intervalIntegral.integral_congr
  intro t _
  change ‖A.indicator f t - B.indicator f t‖ = ((A \ B) ∪ (B \ A)).indicator F t
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;>
    simp [ha,hb,F,f,norm_pow,norm_Ex]

theorem eventually_abs_primeMaskFourier_change_wave_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n → n ≤ N+packetTotalLength N →
      ∀ A : Set ℝ, MeasurableSet A →
        |primeMaskFourier n n A - primeMaskFourier N n A| ≤ ε*(N : ℝ) := by
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (max 1 (16/ε)))
  filter_upwards [eventually_packet_block_bounds, hLog] with N hP hL
  intro n hNn hn A hA
  let L := Real.log (N : ℝ)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 16/ε ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have h8 : L ≤ L^8 := by
    calc
      _ ≤ L * L^7 := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 : (1:ℝ) ≤ L^7) hL0.le
      _ = _ := by ring
  have hratio : 16/L^8 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hL0 _)).mpr
    have hd := (div_le_iff₀ hε).mp (hL2.trans h8)
    simpa only [mul_comm] using hd
  let K : ℝ → ℂ := fun t => Ex (-(n:ℝ)*t)
  have hk : Continuous K := continuous_Ex.comp (continuous_const.mul continuous_id)
  have hu (t : ℝ) : ‖K t‖ ≤ 1 := (norm_Ex _).le
  have hΔ := hP.2.2.2.2.1
  have ht := abs_re_integral_indicator_prime_wave_freeze_le hNn hn hL1 hΔ hA hk hu
  let f (m : ℕ) (t : ℝ) := frozenWave m t^2 * K t
  have hfi (m : ℕ) : IntervalIntegrable (A.indicator (f m)) volume 0 1 := by
    have h : IntervalIntegrable (f m) volume 0 1 :=
      (((continuous_frozenWave m).pow 2).mul hk).intervalIntegrable (0:ℝ) 1
    exact ⟨h.1.indicator hA,h.2.indicator hA⟩
  change |(∫ t in (0:ℝ)..1,A.indicator (f n) t).re - (∫ t in (0:ℝ)..1,A.indicator (f N) t).re| ≤ _
  rw [← Complex.sub_re, ← intervalIntegral.integral_sub (hfi n) (hfi N)]
  have hpoint (t : ℝ) : A.indicator (f n) t - A.indicator (f N) t =
      A.indicator (fun t => (frozenWave n t^2-frozenWave N t^2)*K t) t := by
    by_cases htA : t ∈ A <;> simp [htA,f,sub_mul]
  simp_rw [hpoint]
  have hbase : |(∫ t in (0:ℝ)..1,A.indicator
     (fun t => (frozenWave n t^2-frozenWave N t^2)*K t) t).re| ≤ 16*(N : ℝ)/L^8 := by
    simpa only [frozenWave,show gridPrimeWeight = packetPrimeLogWeight from rfl] using ht
  exact hbase.trans (by
    calc
      _ = (16/L^8)*(N:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

theorem primorial_tail_for_frozen_spine :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let P := primorialThrough (Real.log (N : ℝ)^(1/10:ℝ))
      c * divisorMass P ≤ tailMass P (Real.log (N : ℝ)^4) := by
  obtain ⟨c, hc, ht⟩ := Goldbach5eaMassPNT.Goldbach5eaPrimeTail.eventually_logarithmic_primorial_tail
  refine ⟨c, hc, ?_⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht

theorem not_frozenSkirt_small_of_moving
    (hMove : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ,
      N ≤ X → X ≤ n → n ≤ 2*N → n-X ≤ packetBlockLength N →
      movingSkirtCutoff X = movingSkirtCutoff n →
      primeMaskEnergy N ((frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n)) ≤
        ε*(N : ℝ)) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → Even n →
        |primeMaskFourier n n (frozenSkirt n)| ≤ ε*(n : ℝ)) := by
  intro hh
  obtain ⟨η,hη,hT⟩ := eventually_exists_frozen_target_of_tail primorial_tail_for_frozen_spine
  let ε := η/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK⟩ := hh ε hε
  have hlim : Tendsto (fun k : ℕ => 3*2^k) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
    refine tendsto_atTop.2 fun M => ((tendsto_atTop.1 h) M).mono ?_
    intro k hk
    change M ≤ (2:ℕ)^k at hk
    omega
  have hNow := hlim.eventually (eventually_ge_atTop K)
  have hWave := hlim.eventually (eventually_abs_primeMaskFourier_change_wave_le hε)
  have hMotion := hlim.eventually (hMove ε hε)
  have h := hT.and (hNow.and (hWave.and hMotion))
  obtain ⟨k,hTarget,hN,hWave,hMotion⟩ := h.exists
  let N : ℕ := 3*2^k
  obtain ⟨X,n,hNX,hXn,hnH,hnΔ,hnN,hnEven,hCut,hhFrozen⟩ := hTarget
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; positivity)
  have hM := hMotion X n hNX hXn hnN (by omega) hCut
  have hm := (abs_primeMaskFourier_change_mask_le (N := N) (n := n)
    (measurable_frozenSkirt n) (measurable_frozenSkirt X)).trans hM
  have hw := hWave n (hNX.trans hXn) hnΔ (frozenSkirt n) (measurable_frozenSkirt n)
  have hKn : K ≤ n := hN.trans (hNX.trans hXn)
  have hActual := (le_abs_self _).trans (hK n hKn hnEven)
  have hnReal : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hnN
  have hSmall := hActual.trans (mul_le_mul_of_nonneg_left hnReal hε.le)
  have ha := (abs_le.mp hm).1
  have hb := (abs_le.mp hw).1
  change η*(N:ℝ) ≤ primeMaskFourier N n (frozenSkirt X) at hhFrozen
  have hDef : ε=η/8 := rfl
  nlinarith only [ha,hb,hSmall,hhFrozen,hDef,mul_pos hη hN0]

end GoldbachNearSkirt

end Goldbach5eaFinalContradiction

section Goldbach5eaExactFrozenCheck

open Filter

namespace GoldbachNearSkirt

theorem frozen_near_exact_of_motion
    (hMove : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ,
      N ≤ X → X ≤ n → n ≤ 2*N → n-X ≤ packetBlockLength N →
      movingSkirtCutoff X = movingSkirtCutoff n →
      primeMaskEnergy N ((frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n)) ≤
        ε*(N : ℝ)) :
    ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x4 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x7 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x4 x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ (↑(x8 x11) : ℝ) / ((↑x13 : ℝ) * (↑x11 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x10 x12 \ x9 x12) \ (x11 x12 \ x5 x12); have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → |(∫ (x20 : ℝ) in (0 : ℝ)..(1 : ℝ), (x12 x17 ∩ x13 x17).indicator (x6 x17) x20).re| ≤ x14 * (↑x17 : ℝ)) := by
  simpa only [primeMaskFourier, frozenWave, GoldbachGridConvolution.coefficientWave,
    gridPrimeWeight, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex,
    frozenSkirt, GoldbachSkirtGeometry.arcs, GoldbachSkirtGeometry.reducedWithin, and_assoc] using
    not_frozenSkirt_small_of_moving hMove

end GoldbachNearSkirt

end Goldbach5eaExactFrozenCheck

section Goldbach5eaMovingSkirtScale

namespace GoldbachNearSkirt

theorem movingSkirtNear_half_le {Q X n q : ℕ} (hX : 0 < X) (hqn : 0 < q)
    (hXn : X ≤ n) (hnX : n ≤ 2*X) :
    (Q : ℝ) * (X : ℝ)^(-(5/6:ℝ)) / (2*(q : ℝ)) ≤ movingSkirtNear Q n q := by
  have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hX.trans_le hXn)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqn
  have hnXR : (n : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hnX
  have hTwo : (1/2:ℝ) ≤ (2:ℝ)^(-(5/6:ℝ)) := by
    calc
      _ = (2 : ℝ)^(-(1:ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hHalf : (1/2:ℝ) * (X : ℝ)^(-(5/6:ℝ)) ≤ (n : ℝ)^(-(5/6:ℝ)) := by
    calc
      _ ≤ (2 : ℝ)^(-(5/6:ℝ)) * (X : ℝ)^(-(5/6:ℝ)) :=
        mul_le_mul_of_nonneg_right hTwo (by positivity)
      _ = (2*(X : ℝ))^(-(5/6:ℝ)) := (Real.mul_rpow (by norm_num) hXR.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hnR hnXR (by norm_num)
  unfold movingSkirtNear
  rw [← GoldbachSkirtGeometry.frozen_near_width_eq hnR]
  calc
    _ = (Q : ℝ) * ((1/2:ℝ) * (X : ℝ)^(-(5/6:ℝ))) / (q : ℝ) := by
      field_simp [hqR.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHalf (Nat.cast_nonneg _)) hqR.le

theorem movingSkirtCap_new_denominator_range {N X n q : ℕ}
    (hNX : N ≤ X) (hnN : n ≤ 2*N)
    (hLo : movingSkirtCap X < q) (hHi : q ≤ movingSkirtCap n) :
    (N : ℝ)^(1/3:ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ 2*(N : ℝ)^(1/3:ℝ) := by
  have hNXR : (N : ℝ) ≤ X := Nat.cast_le.mpr hNX
  have hnNR : (n : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hnN
  constructor
  · calc
      _ ≤ (X : ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNXR (by norm_num)
      _ < (movingSkirtCap X : ℝ)+1 := Nat.lt_floor_add_one _
      _ ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hLo)
  · calc
      _ ≤ (movingSkirtCap n : ℝ) := Nat.cast_le.mpr hHi
      _ ≤ (n : ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
      _ ≤ (2*(N : ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hnNR (by norm_num)
      _ = (2 : ℝ)^(1/3:ℝ) * (N : ℝ)^(1/3:ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

end GoldbachNearSkirt

end Goldbach5eaMovingSkirtScale

section Goldbach5eaRimCentres

/-!
The unshifted rational separation is SaladDay's `frac_sep` from
AnalyticLargeSieve, PR #3535 (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cfdaa2e3a47ce80d539b231faaaa318c055ef7a5/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

namespace GoldbachNearSkirt

open Conjectures.Goldbach.AnalyticLargeSieve_aux

/-- A denominator-numerator pair, moved by a scaled shift and a common offset. -/
noncomputable def rimCentre (v w : ℝ) (p : ℕ × ℕ) : ℝ :=
  (p.2 : ℝ) / (p.1 : ℝ) + v / (p.1 : ℝ) + w

private theorem rim_shift_le {D q : ℕ} (hD : 0 < D) (hq : D ≤ q)
    {v : ℝ} (hv : |v| ≤ 1 / (16 * (D : ℝ))) :
    |v / (q : ℝ)| ≤ 1 / (16 * (D : ℝ)^2) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (hD.trans_le hq)
  have hDqr : (D : ℝ) ≤ q := Nat.cast_le.mpr hq
  calc
    _ = |v| / (q : ℝ) := by rw [abs_div, abs_of_pos hqr]
    _ ≤ (1 / (16 * (D : ℝ))) / (q : ℝ) :=
      div_le_div_of_nonneg_right hv hqr.le
    _ ≤ (1 / (16 * (D : ℝ))) / (D : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hDr hDqr
    _ = _ := by rw [div_div]; congr 1; ring

/-- The detuning cancels in the distance between two shifted centres. -/
theorem rim_centre_separation {D : ℕ} (hD : 0 < D) {v : ℝ}
    (hv : |v| ≤ 1 / (16 * (D : ℝ))) (w : ℝ)
    {p p' : ℕ × ℕ} (hp₁ : D ≤ p.1) (hp₂ : p.1 < 2 * D)
    (hp'₁ : D ≤ p'.1) (hp'₂ : p'.1 < 2 * D)
    (hc : p.2.Coprime p.1) (hc' : p'.2.Coprime p'.1) (hne : p ≠ p') :
    1 / (8 * (D : ℝ)^2) ≤ |rimCentre v w p - rimCentre v w p'| := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hne' : p.1 ≠ p'.1 ∨ p.2 ≠ p'.2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  have hfrac := frac_sep (2 * D) p.1 p'.1 p.2 p'.2
    (hD.trans_le hp₁) (hD.trans_le hp'₁) hp₂.le hp'₂.le hc hc' hne'
  push_cast at hfrac
  have hlow : (1 : ℝ) / (2 * (D : ℝ))^2 = 2 * (1 / (8 * (D : ℝ)^2)) := by
    field_simp [hd.ne']
    ring
  rw [hlow] at hfrac
  have hvdiff : |v / (p.1 : ℝ) - v / (p'.1 : ℝ)| ≤ 1 / (8 * (D : ℝ)^2) := by
    calc
      _ ≤ |v / (p.1 : ℝ)| + |v / (p'.1 : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (v / (p.1 : ℝ)) (-(v / (p'.1 : ℝ)))
      _ ≤ 1 / (16 * (D : ℝ)^2) + 1 / (16 * (D : ℝ)^2) := add_le_add (rim_shift_le hD hp₁ hv) (rim_shift_le hD hp'₁ hv)
      _ = _ := by field_simp [hd.ne']; ring
  have htri :
      |(p.2 : ℝ) / (p.1 : ℝ) - (p'.2 : ℝ) / (p'.1 : ℝ)| ≤
        |rimCentre v w p - rimCentre v w p'| + |v / (p.1 : ℝ) - v / (p'.1 : ℝ)| := by
    calc
      _ = |(rimCentre v w p - rimCentre v w p') - (v / (p.1 : ℝ) - v / (p'.1 : ℝ))| :=
        congrArg abs (by unfold rimCentre; ring)
      _ ≤ _ := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
          (rimCentre v w p - rimCentre v w p') (-(v / (p.1 : ℝ) - v / (p'.1 : ℝ)))
  linarith only [hfrac, hvdiff, htri]

/-- The shifted finite set satisfies the hypotheses of separated sampling in
the common interval `[-1/2,3/2]`, and has no duplicated centres. -/
theorem rim_centres_sampling_hypotheses {D : ℕ} (hD : 0 < D)
    {v w : ℝ} (hv : |v| ≤ 1 / (16 * (D : ℝ))) (hw : |w| ≤ 1 / 4)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, D ≤ p.1 ∧ p.1 < 2 * D ∧ p.2 < p.1 ∧ p.2.Coprime p.1) :
    let δ := 1 / (8 * (D : ℝ)^2)
    let X := T.image (rimCentre v w)
    0 < δ ∧ Set.InjOn (rimCentre v w) (↑T : Set (ℕ × ℕ)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x - y|) ∧
      (∀ x ∈ X, -(1 / 2 : ℝ) + δ / 2 ≤ x ∧ x ≤ -(1 / 2 : ℝ) + 2 - δ / 2) := by
  classical
  let δ := 1 / (8 * (D : ℝ)^2)
  have hD1 : (1 : ℝ) ≤ D := Nat.cast_le.mpr hD
  have hD2 : (1 : ℝ) ≤ (D : ℝ)^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul hD1 hD1 (by norm_num) (by positivity)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ / 2 ≤ 1 / 16 := by
    dsimp [δ]
    rw [div_div, show 8 * (D : ℝ)^2 * 2 = 16 * (D : ℝ)^2 by ring]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hD2])
  have hdist {p p' : ℕ × ℕ} (hp : p ∈ T) (hp' : p' ∈ T) (hne : p ≠ p') :
      δ ≤ |rimCentre v w p - rimCentre v w p'| := by
    obtain ⟨hp₁, hp₂, _, hc⟩ := hT p hp
    obtain ⟨hp'₁, hp'₂, _, hc'⟩ := hT p' hp'
    exact rim_centre_separation hD hv w hp₁ hp₂ hp'₁ hp'₂ hc hc' hne
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro p hp p' hp' heq
    by_contra hn
    have h := hdist hp hp' hn
    simp only [heq, sub_self, abs_zero] at h
    exact hδ.not_ge h
  · intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hy
    exact hdist hp hp' (fun heq => hne (congrArg (rimCentre v w) heq))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp₁, _, hap, _⟩ := hT p hp
    have hqr : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (hD.trans_le hp₁)
    have hlo : 0 ≤ (p.2 : ℝ) / (p.1 : ℝ) := by positivity
    have hhi : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 := (div_le_one hqr).mpr (Nat.cast_le.mpr hap.le)
    have hδeq : δ / 2 = 1 / (16 * (D : ℝ)^2) := by
      unfold δ
      rw [div_div]
      congr 1
      ring
    have hvw : |v / (p.1 : ℝ)| ≤ 1 / 16 := (rim_shift_le hD hp₁ hv).trans (hδeq ▸ hδsmall)
    obtain ⟨hvl, hvh⟩ := abs_le.mp hvw
    obtain ⟨hwl, hwh⟩ := abs_le.mp hw
    unfold rimCentre
    constructor <;> linarith only [hlo, hhi, hvl, hvh, hwl, hwh, hδsmall]

end GoldbachNearSkirt

end Goldbach5eaRimCentres

section Goldbach5eaSeparatedSampling

/-!
Uses SaladDay's AnalyticLargeSieve (PR #3535, Apache-2.0, blob
b876395909afedb036b799109ca07a4ff94566eb) for the Gallagher midpoint bound,
the window summation inequality, and the one-period Parseval identity.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

namespace GoldbachNearSkirt
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open MeasureTheory
open scoped BigOperators

/-- Squared samples of a function at separated centres are bounded by its
energy and its derivative product on the containing interval. -/
theorem separated_sampling_energy {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (X : Finset ℝ) {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x - y|)
    (hwin : ∀ x ∈ X, a + δ / 2 ≤ x ∧ x ≤ b - δ / 2) :
    (∑ x ∈ X, ‖f x‖ ^ 2) ≤ (1 / δ) * (∫ t in a..b, ‖f t‖ ^ 2) +
      ∫ t in a..b, ‖f t‖ * ‖f' t‖ := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have heq : 2 * (δ / 2) = δ := by ring
  have hsteps (x : ℝ) : ‖f x‖ ^ 2 ≤
      (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2) +
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖ := by
    simpa only [heq] using gallagher_midpoint hf hf' x (δ / 2) (by positivity)
  have he := sum_windows_le (fun t => ‖f t‖ ^ 2) (hcf.norm.pow 2)
    (fun _ => sq_nonneg _) δ hδ X a b hsep hwin hab
  have hd := sum_windows_le (fun t => ‖f t‖ * ‖f' t‖) (hcf.norm.mul hf'.norm)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) δ hδ X a b hsep hwin hab
  refine (Finset.sum_le_sum fun x _ => hsteps x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hd

private theorem parseval_two_periods (s : Finset ℕ) (c : ℕ → ℂ) (a : ℝ) :
    (∫ t in a..(a + 2), ‖∑ k ∈ s, c k * Ex ((k : ℝ) * t)‖ ^ 2) =
      2 * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖∑ k ∈ s, c k * Ex ((k : ℝ) * t)‖ ^ 2) :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_Ex.comp (continuous_const.mul continuous_id))).norm.pow 2
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hcont.intervalIntegrable a (a + 1))
    (hcont.intervalIntegrable (a + 1) ((a + 1) + 1))
  rw [parseval s c a, parseval s c (a + 1)] at h
  rw [show a + 2 = (a + 1) + 1 by ring, ← h]
  ring

/-- An upper bound for the quadratic sampling energy of a trigonometric
polynomial with frequencies at most N. The radius-δ/2 windows about the
samples lie in a common interval of length two. -/
theorem separated_trig_sum {N : ℕ} (hN : 0 < N) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k ≤ N) (c : ℕ → ℂ) (X : Finset ℝ) {a δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x - y|)
    (hwin : ∀ x ∈ X, a + δ / 2 ≤ x ∧ x ≤ a + 2 - δ / 2) :
    (∑ x ∈ X, ‖∑ k ∈ s, c k * Ex ((k : ℝ) * x)‖ ^ 2) ≤
      (2 * (1 / δ + 2 * Real.pi * (N : ℝ))) * (∑ k ∈ s, ‖c k‖ ^ 2) := by
  let S (t : ℝ) := ∑ k ∈ s, c k * Ex ((k : ℝ) * t)
  let d (k : ℕ) := (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * c k
  let D (t : ℝ) := ∑ k ∈ s, d k * Ex ((k : ℝ) * t)
  let K := 2 * Real.pi * (N : ℝ)
  let E := ∑ k ∈ s, ‖c k‖ ^ 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : ∀ t, HasDerivAt S (D t) t := by
    intro t
    unfold S D
    apply HasDerivAt.fun_sum
    intro k _
    convert (hasDerivAt_Ex (k : ℝ) t).const_mul (c k) using 1
    simp only [d]
    ring
  have hcS : Continuous S := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hcD : Continuous D := continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hS : (∫ t in a..(a + 2), ‖S t‖ ^ 2) = 2 * E := parseval_two_periods s c a
  have hD : (∫ t in a..(a + 2), ‖D t‖ ^ 2) ≤ K ^ 2 * (2 * E) := by
    change (∫ t in a..(a + 2), ‖∑ k ∈ s, d k * Ex ((k : ℝ) * t)‖ ^ 2) ≤ _
    rw [parseval_two_periods]
    have hsD : (∑ k ∈ s, ‖d k‖ ^ 2) ≤ K ^ 2 * E := by
      unfold E
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hcoef : ‖d k‖ ≤ K * ‖c k‖ := by
        have hkr : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hs k hk)
        simp only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, K]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkr (by positivity)) (norm_nonneg _)
      rw [← mul_pow]
      gcongr
    linarith only [hsD]
  have hYoung : (∫ t in a..(a + 2), ‖S t‖ * ‖D t‖) ≤ K * (2 * E) := by
    have hL : IntervalIntegrable (fun t => 2 * K * (‖S t‖ * ‖D t‖)) volume a (a + 2) :=
      (continuous_const.mul (hcS.norm.mul hcD.norm)).intervalIntegrable a (a + 2)
    have hRS : IntervalIntegrable (fun t => K ^ 2 * ‖S t‖ ^ 2) volume a (a + 2) :=
      (continuous_const.mul (hcS.norm.pow 2)).intervalIntegrable a (a + 2)
    have hRD : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume a (a + 2) :=
      (hcD.norm.pow 2).intervalIntegrable a (a + 2)
    have hpt (t : ℝ) : 2 * K * (‖S t‖ * ‖D t‖) ≤ K ^ 2 * ‖S t‖ ^ 2 + ‖D t‖ ^ 2 := by
      nlinarith only [sq_nonneg (K * ‖S t‖ - ‖D t‖)]
    have hi := intervalIntegral.integral_mono (by linarith : a ≤ a + 2) hL (hRS.add hRD) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hRS hRD,
      intervalIntegral.integral_const_mul, hS] at hi
    apply le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * K)
    nlinarith only [hi, hD]
  change (∑ x ∈ X, ‖S x‖ ^ 2) ≤ (2 * (1 / δ + K)) * E
  calc
    _ ≤ (1 / δ) * (∫ t in a..(a + 2), ‖S t‖ ^ 2) +
        ∫ t in a..(a + 2), ‖S t‖ * ‖D t‖ :=
      separated_sampling_energy hd hcD X hδ (by linarith) hsep hwin
    _ ≤ (1 / δ) * (2 * E) + K * (2 * E) := by rw [hS]; exact add_le_add (le_refl _) hYoung
    _ = _ := by ring

end GoldbachNearSkirt

end Goldbach5eaSeparatedSampling

section Goldbach5eaRimEnergy

open Finset MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex continuous_Ex)

namespace GoldbachNearSkirt

/-- Energy in a collar of common half-width r about each tilted centre in
one dyadic denominator band. -/
theorem sum_rim_collar_energy_le {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) (c : ℕ → ℂ)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, D ≤ p.1 ∧ p.1 < 2 * D ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
    {v r : ℝ} (hv : |v| ≤ 1 / (16 * (D : ℝ))) (hr : 0 ≤ r) (hr4 : r ≤ 1/4) :
    let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ) * x)
    (∑ p ∈ T, ∫ w in (-r)..r, ‖S (rimCentre v w p)‖^2) ≤
      (2*r) * (2 * (8*(D : ℝ)^2 + 2*Real.pi*(N : ℝ))) * (∑ k ∈ s, ‖c k‖^2) := by
  classical
  dsimp only
  let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ) * x)
  let E := ∑ k ∈ s, ‖c k‖^2
  let C := 2 * (8*(D : ℝ)^2 + 2*Real.pi*(N : ℝ)) * E
  let I (p : ℕ × ℕ) (w : ℝ) := ‖S (rimCentre v w p)‖^2
  have hS : Continuous S := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hI (p : ℕ × ℕ) : Continuous (I p) := by
    apply Continuous.pow _ 2
    exact (hS.comp (continuous_const.add continuous_id)).norm
  have hpoint (w : ℝ) (hw : w ∈ Set.Icc (-r) r) : ∑ p ∈ T, I p w ≤ C := by
    have hvw : |w| ≤ 1/4 := (abs_le.mpr hw).trans hr4
    obtain ⟨hδ, hinj, hseparation, hwindow⟩ :=
      rim_centres_sampling_hypotheses hD hv hvw T hT
    have hsum := separated_trig_sum hN s hs c (T.image (rimCentre v w))
      hδ hseparation hwindow
    rw [Finset.sum_image (fun _ hp _ hq he => hinj hp hq he)] at hsum
    have hrecip : 1 / (1/(8*(D : ℝ)^2)) = 8*(D : ℝ)^2 := one_div_one_div _
    simpa only [I, S, C, E, hrecip] using hsum
  have horder : -r ≤ r := by linarith
  change (∑ p ∈ T, ∫ w in (-r)..r, I p w) ≤ _
  rw [← intervalIntegral.integral_finsetSum fun p _ => (hI p).intervalIntegrable _ _]
  calc
    _ ≤ ∫ w in (-r)..r, C :=
      intervalIntegral.integral_mono_on horder
        ((continuous_finsetSum _ fun p _ => hI p).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpoint
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul, C, E]; ring

end GoldbachNearSkirt

end Goldbach5eaRimEnergy

section Goldbach5eaMovingCapEnergy

open Finset Filter MeasureTheory GoldbachSkirtGeometry
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)

namespace GoldbachNearSkirt

private theorem cap_denominator_bound {N n : ℕ} (hn : n ≤ 2*N) :
    (movingSkirtCap n : ℝ) ≤ 2*(N : ℝ)^(1/3:ℝ) := by
  have hnR : (n : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    _ ≤ (2*(N : ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hnR (by norm_num)
    _ = (2:ℝ)^(1/3:ℝ)*(N : ℝ)^(1/3:ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

private theorem cap_prime_coefficient_energy_le {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range (N+1),
      ‖((if k.Prime then Real.log (k : ℝ) else 0 : ℝ) : ℂ)‖^2) ≤
      2*(N : ℝ)*(Real.log (N : ℝ))^2 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  calc
    _ ≤ ∑ _k ∈ range (N+1), (Real.log (N : ℝ))^2 := by
      apply sum_le_sum
      intro k hk
      by_cases hkp : k.Prime
      · have hkN : (k : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
        rw [ite_eq_left hkp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_natCast_nonneg k)]
        exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
          (Real.log_le_log (Nat.cast_pos.mpr hkp.pos) hkN) 2
      · simpa [hkp] using sq_nonneg (Real.log (N : ℝ))
    _ = ((N : ℝ)+1)*(Real.log (N : ℝ))^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Apply the separated energy bound at zero shift. All newly admitted
denominators fit in one band based on half of the new cap. -/
theorem movingCapTubes_energy_le {N X n Q : ℕ} (hN : 0 < N)
    (hNX : N ≤ X) (hXn : X ≤ n) (hnN : n ≤ 2*N)
    {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 1/4)
    (hRadius : ∀ q : ℕ, movingSkirtCap X < q → q ≤ movingSkirtCap n →
      movingSkirtNear Q n q ≤ r) :
    let S := exponentialSum (range (N+1)) (fun k => if k.Prime then Real.log (k : ℝ) else 0)
    (∫ t in (0 : ℝ)..1, (movingCapTubes Q X n).indicator (fun x => ‖S x‖^2) t) ≤
      320*r*(N : ℝ)^2*(Real.log (N : ℝ))^2 := by
  classical
  dsimp only
  let U := movingSkirtCap n
  let D := U/2+1
  let T := ((Ioc (movingSkirtCap X) U) ×ˢ (range (U+1))).filter
    (fun p => reducedWithin U p.1 p.2)
  let c (k : ℕ) : ℂ := ((if k.Prime then Real.log (k : ℝ) else 0 : ℝ) : ℂ)
  let F (t : ℝ) : ℝ :=
    ‖exponentialSum (range (N+1)) (fun k => if k.Prime then Real.log (k : ℝ) else 0) t‖^2
  have hN1 : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hD : 0 < D := by dsimp [D]; omega
  have hn1 : (1 : ℝ) ≤ n := Nat.cast_le.mpr (hN.trans_le (hNX.trans hXn))
  have hU : 1 ≤ U := by
    have hup := Real.one_le_rpow hn1 (by norm_num : 0 ≤ (1/3:ℝ))
    exact (Nat.le_floor_iff (by positivity)).2 (by simpa using hup)
  have hUN : (U : ℝ) ≤ 2*(N : ℝ)^(1/3:ℝ) := cap_denominator_bound hnN
  have hDN : D ≤ U := by dsimp [D]; omega
  have hD2 : (D : ℝ)^2 ≤ 4*(N : ℝ) := by
    have hDR := (Nat.cast_le.mpr hDN : (D : ℝ) ≤ U).trans hUN
    calc
      _ ≤ (2*(N : ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (by positivity) hDR _
      _ = 4*(N : ℝ)^(2/3:ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hN1 (by norm_num)) (by norm_num)
  have hT (p : ℕ × ℕ) (hp : p ∈ T) :
      D ≤ p.1 ∧ p.1 < 2*D ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    obtain ⟨q, a⟩ := p
    simp only [T, mem_filter, mem_product, mem_Ioc, mem_range] at hp
    obtain ⟨⟨⟨hLo, hHi⟩, _⟩, hqa⟩ := hp
    have hqR := (movingSkirtCap_new_denominator_range hNX hnN hLo hHi).1
    have hq1R : (1:ℝ) < q :=
      (Real.one_le_rpow hN1 (by norm_num : 0 ≤ (1/3:ℝ))).trans_lt hqR
    have hq1 : 1 < q := by exact_mod_cast hq1R
    have hQt : (U : ℝ) < 2*(q : ℝ) := hUN.trans_lt (mul_lt_mul_of_pos_left hqR (by norm_num))
    have hQNat : U < 2*q := by exact_mod_cast hQt
    exact ⟨by dsimp [D]; omega, by dsimp [D]; omega,
      reducedWithin_num_lt hq1 hqa, hqa.2.2.2⟩
  have hF : Continuous F := by
    simpa only [F, zero_add] using continuous_norm_sq_exponentialSum (range (N+1))
      (fun k => if k.Prime then Real.log (k : ℝ) else 0) (0 : ℝ)
  have hCover : movingCapTubes Q X n ∩ Set.Icc (0 : ℝ) 1 ⊆
      collarUnion T (fun p => (p.2 : ℝ)/(p.1 : ℝ)) (fun _ => r) := by
    rintro t ⟨ht, _⟩
    obtain ⟨q, a, hqa, hLo, hNear⟩ := ht
    have hqU := hqa.2.1
    have haU : a < U+1 := Nat.lt_succ_of_le (hqa.2.2.1.trans hqU)
    have htT : (q,a) ∈ T := by
      simp only [T, mem_filter, mem_product, mem_Ioc, mem_range]
      exact ⟨⟨⟨hLo, hqU⟩, haU⟩, hqa⟩
    have hDist := (abs_le.mp (hNear.trans (hRadius q hLo hqU)))
    simp only [collarUnion, Set.mem_iUnion]
    exact ⟨(q,a), htT, by
      change (a : ℝ)/q-r ≤ t ∧ t ≤ (a : ℝ)/q+r
      constructor <;> linarith only [hDist.1, hDist.2]⟩
  change (∫ t in (0 : ℝ)..1, (movingCapTubes Q X n).indicator F t) ≤ _
  refine (interval_integral_indicator_le_collar_sum T (fun p => (p.2 : ℝ)/(p.1 : ℝ))
    (fun _ => r) F hF (fun _ => sq_nonneg _) (fun _ _ => hr)
    (measurable_movingCapTubes Q X n) hCover).trans ?_
  have hRim := sum_rim_collar_energy_le hN hD (range (N+1))
    (fun k hk => Nat.lt_succ_iff.mp (mem_range.mp hk)) c T hT
    (v := 0) (r := r) (by rw [abs_zero]; positivity) hr hr4
  have hSampling : (∑ p ∈ T, ∫ w in (-r)..r, F ((p.2 : ℝ)/(p.1 : ℝ)+w)) ≤
      (2*r) * (2*(8*(D : ℝ)^2+2*Real.pi*(N : ℝ))) * (∑ k ∈ range (N+1), ‖c k‖^2) := by
    simpa only [F, c, exponentialSum, additivePhase, Ex, rimCentre, zero_div, add_zero] using hRim
  have hDeriv : 2*(8*(D : ℝ)^2+2*Real.pi*(N : ℝ)) ≤ 80*(N : ℝ) := by
    have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg N)
    linarith only [hD2, hp]
  calc
    _ ≤ _ := hSampling
    _ ≤ (2*r)*(80*(N : ℝ))*(2*(N : ℝ)*(Real.log (N : ℝ))^2) := by
      have hC := cap_prime_coefficient_energy_le hN
      change (∑ k ∈ range (N+1), ‖c k‖^2) ≤ _ at hC
      gcongr
    _ = _ := by ring

/-- On the moving cap interval, each near tube has radius at most the
binary-cutoff constant times log squared times N to the power -7/6. -/
theorem moving_cap_radius_le {N X n q : ℕ} (hN : 0 < N) (hL : 1 ≤ Real.log (N : ℝ))
    (hNX : N ≤ X) (hXn : X ≤ n) (hnN : n ≤ 2*N)
    (hLo : movingSkirtCap X < q) (hHi : q ≤ movingSkirtCap n) :
    movingSkirtNear (movingSkirtCutoff X) n q ≤
      (9 / (Real.log 2)^2)*(Real.log (N : ℝ))^2*(N : ℝ)^(-(7/6:ℝ)) := by
  let x := (N : ℝ)
  let L := Real.log x
  let C : ℝ := 9/(Real.log 2)^2
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hnx : x ≤ (n : ℝ) := Nat.cast_le.mpr (hNX.trans hXn)
  have hqB := (movingSkirtCap_new_denominator_range hNX hnN hLo hHi).1
  have hQ : (movingSkirtCutoff X : ℝ) ≤ C * L^2 := by
    simpa only [movingSkirtCutoff, Nat.cast_pow, C, L, x] using
      binary_cutoff_le_log_sq hL (hXn.trans hnN)
  have hqR : (0 : ℝ) < q := (Real.rpow_pos_of_pos hx _).trans hqB
  unfold movingSkirtNear
  rw [← GoldbachSkirtGeometry.frozen_near_width_eq (hx.trans_le hnx)]
  calc
    _ ≤ C*L^2*x^(-(5/6:ℝ))/(q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hqR.le
      exact mul_le_mul hQ (Real.rpow_le_rpow_of_nonpos hx hnx (by norm_num))
        (by positivity) (by positivity)
    _ ≤ C*L^2*x^(-(5/6:ℝ))/x^(1/3:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hqB.le
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hx]; congr 2; norm_num

/-- The total moving-cap contribution is eventually at most epsilon times
N, uniformly on the whole dyadic range of actual cutoffs. -/
theorem eventually_movingCapTubes_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      let S := exponentialSum (range (N+1))
        (fun k => if k.Prime then Real.log (k : ℝ) else 0)
      (∫ t in (0 : ℝ)..1, (movingCapTubes (movingSkirtCutoff X) X n).indicator
        (fun x => ‖S x‖^2) t) ≤ ε * (N : ℝ) := by
  let C : ℝ := 9 / (Real.log 2)^2
  have hC : 0 < C := div_pos (by norm_num) (sq_pos_of_pos (Real.log_pos (by norm_num)))
  let δ : ℝ := min (ε/(320*C)) (1/(4*C))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hSmall := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (s := (1/6:ℝ))
    4 (by norm_num)).bound hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hSmall] with N hN hL hSm
  intro X n hNX hXn hnN
  let x := (N : ℝ)
  let L := Real.log x
  let r := C*L^2*x^(-(7/6:ℝ))
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx : 0 < x := zero_lt_one.trans_le hx1
  change 1 ≤ L at hL
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change ‖L^(4:ℝ)‖ ≤ δ * ‖x^(1/6:ℝ)‖ at hSm
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ L^4),
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hSm
  have hRadPower : x^(-(7/6:ℝ))*x = x^(-(1/6:ℝ)) := by
    calc
      _ = x^(-(7/6:ℝ))*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; norm_num
  have hBudget : r*x*L^2 ≤ C*δ := by
    calc
      _ = C*L^4*(x^(-(7/6:ℝ))*x) := by dsimp only [r]; ring
      _ = C*L^4*x^(-(1/6:ℝ)) := by rw [hRadPower]
      _ ≤ C*(δ*x^(1/6:ℝ))*x^(-(1/6:ℝ)) := by gcongr
      _ = (C*δ)*(x^(1/6:ℝ)*x^(-(1/6:ℝ))) := by ring
      _ = C*δ := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
  have hδ1 : δ ≤ ε/(320*C) := min_le_left _ _
  have hδ2 : δ ≤ 1/(4*C) := min_le_right _ _
  have hr4 : r ≤ 1/4 := by
    have hSq : 1 ≤ L^2 := one_le_pow₀ hL
    calc
      r ≤ r*x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hr
      _ ≤ r*x*L^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ C*δ := hBudget
      _ ≤ C*(1/(4*C)) := mul_le_mul_of_nonneg_left hδ2 hC.le
      _ = _ := by field_simp [hC.ne']
  have hε' : 320*(C*δ) ≤ ε := by
    calc
      _ ≤ 320*(C*(ε/(320*C))) := by gcongr
      _ = _ := by field_simp [hC.ne']
  dsimp only
  refine (movingCapTubes_energy_le hN hNX hXn hnN hr hr4
    (fun q hLo hHi => moving_cap_radius_le hN hL hNX hXn hnN hLo hHi)).trans ?_
  change 320*r*x^2*L^2 ≤ ε*x
  calc
    _ = (320*(r*x*L^2))*x := by ring
    _ ≤ (320*(C*δ))*x := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hε' hx.le

end GoldbachNearSkirt

end Goldbach5eaMovingCapEnergy

section Goldbach5eaAllRimEnergy

open Finset MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex continuous_Ex frac_sep)

namespace GoldbachNearSkirt

/-! The separation argument extends the dyadic-band version in
Goldbach5eaRimCentres. It uses SaladDay's frac_sep in AnalyticLargeSieve,
PR #3535, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean
-/

private theorem all_rim_shift_le {U q : ℕ} {v : ℝ}
    (hq : 0 < q) (hv : |v| ≤ 1/(4*(U : ℝ)^2)) :
    |v/(q : ℝ)| ≤ 1/(4*(U : ℝ)^2) := by
  have hq1 : (1:ℝ) ≤ q := Nat.cast_le.mpr hq
  rw [abs_div, abs_of_pos (show (0 : ℝ) < q from Nat.cast_pos.mpr hq)]
  exact (div_le_self (abs_nonneg _) hq1).trans hv

theorem all_rim_centre_separation {U : ℕ} {v : ℝ}
    (hv : |v| ≤ 1/(4*(U : ℝ)^2)) (w : ℝ)
    {p p' : ℕ × ℕ} (hp₁ : 0 < p.1) (hp₂ : p.1 ≤ U)
    (hp'₁ : 0 < p'.1) (hp'₂ : p'.1 ≤ U)
    (hc : p.2.Coprime p.1) (hc' : p'.2.Coprime p'.1) (hne : p ≠ p') :
    1/(2*(U : ℝ)^2) ≤ |rimCentre v w p - rimCentre v w p'| := by
  have hU : (0:ℝ) < U := Nat.cast_pos.mpr (hp₁.trans_le hp₂)
  have hpNe : p.1 ≠ p'.1 ∨ p.2 ≠ p'.2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  have hSep := frac_sep U p.1 p'.1 p.2 p'.2 hp₁ hp'₁ hp₂ hp'₂ hc hc' hpNe
  have hShift :
      |v/(p.1 : ℝ) - v/(p'.1 : ℝ)| ≤ 1/(2*(U : ℝ)^2) := calc
    _ ≤ |v/(p.1 : ℝ)| + |v/(p'.1 : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (v/(p.1 : ℝ)) (-(v/(p'.1 : ℝ)))
    _ ≤ 1/(4*(U : ℝ)^2) + 1/(4*(U : ℝ)^2) := add_le_add (all_rim_shift_le hp₁ hv) (all_rim_shift_le hp'₁ hv)
    _ = _ := by field_simp [hU.ne'] ; ring
  have hTri :
      |(p.2 : ℝ)/p.1 - (p'.2 : ℝ)/p'.1| ≤
        |rimCentre v w p - rimCentre v w p'| + |v/(p.1 : ℝ)-v/(p'.1 : ℝ)| := by
    calc
      _ = |(rimCentre v w p - rimCentre v w p') -
          (v/(p.1 : ℝ)-v/(p'.1 : ℝ))| := congrArg abs (by unfold rimCentre; ring)
      _ ≤ _ := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
          (rimCentre v w p - rimCentre v w p') (-(v/(p.1 : ℝ)-v/(p'.1 : ℝ)))
  rw [show 1/(U : ℝ)^2 = 2*(1/(2*(U : ℝ)^2)) by field_simp [hU.ne']] at hSep
  linarith only [hSep, hShift, hTri]

theorem all_rim_centres_sampling_hypotheses {U : ℕ} (hU : 2 ≤ U)
    {v w : ℝ} (hv : |v| ≤ 1/(4*(U : ℝ)^2)) (hw : |w| ≤ 1/4)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ U ∧ p.2 < p.1 ∧ p.2.Coprime p.1) :
    let δ := 1/(2*(U : ℝ)^2)
    let X := T.image (rimCentre v w)
    0 < δ ∧ Set.InjOn (rimCentre v w) (↑T : Set (ℕ × ℕ)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) ∧
      (∀ x ∈ X, -(1/2:ℝ)+δ/2 ≤ x ∧ x ≤ -(1/2:ℝ)+2-δ/2) := by
  classical
  let δ := 1/(2*(U : ℝ)^2)
  have hU2 : (2:ℝ) ≤ U := Nat.cast_le.mpr hU
  have hU0 : (0:ℝ) < U := by linarith
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδEq : δ/2 = 1/(4*(U : ℝ)^2) := by dsimp only [δ]; field_simp [hU0.ne'] ; ring
  have hδSm : 1/(4*(U : ℝ)^2) ≤ (1/16:ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hu4 : (4:ℝ) ≤ (U : ℝ)^2 := by
      calc
        _ = (2:ℝ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU2 2
    linarith only [hu4]
  have hδ16 := hδEq.le.trans hδSm
  have hDist {p p' : ℕ × ℕ} (hp : p ∈ T) (hp' : p' ∈ T) (hne : p ≠ p') :
      δ ≤ |rimCentre v w p - rimCentre v w p'| := by
    obtain ⟨hp₁, hp₂, _, hc⟩ := hT p hp
    obtain ⟨hp'₁, hp'₂, _, hc'⟩ := hT p' hp'
    exact all_rim_centre_separation hv w hp₁ hp₂ hp'₁ hp'₂ hc hc' hne
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro p hp p' hp' heq
    by_contra hne
    have h := hDist hp hp' hne
    simp only [heq, sub_self, abs_zero] at h
    exact hδ.not_ge h
  · intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hy
    exact hDist hp hp' (fun he => hne (congrArg (rimCentre v w) he))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hq, _, hA, _⟩ := hT p hp
    have hqR : (0:ℝ) < p.1 := Nat.cast_pos.mpr hq
    have hLo : (0:ℝ) ≤ (p.2 : ℝ)/(p.1 : ℝ) := by positivity
    have hHi : (p.2 : ℝ)/(p.1 : ℝ) ≤ 1 := (div_le_one hqR).mpr (Nat.cast_le.mpr hA.le)
    obtain ⟨hsl, hsh⟩ := abs_le.mp ((all_rim_shift_le hq hv).trans hδSm)
    obtain ⟨hwl, hwh⟩ := abs_le.mp hw
    unfold rimCentre
    constructor <;> linarith only [hLo, hHi, hsl, hsh, hwl, hwh, hδ16]

/-- Separated energy with a denominator cap and no lower dyadic cutoff. -/
theorem sum_all_rim_collar_energy_le {N U : ℕ} (hN : 0 < N) (hU : 2 ≤ U)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) (c : ℕ → ℂ)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ U ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
    {v r : ℝ} (hv : |v| ≤ 1/(4*(U : ℝ)^2)) (hr : 0 ≤ r) (hr4 : r ≤ 1/4) :
    let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ)*x)
    (∑ p ∈ T, ∫ w in (-r)..r, ‖S (rimCentre v w p)‖^2) ≤
      (2*r)*(2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ)))*(∑ k ∈ s, ‖c k‖^2) := by
  classical
  dsimp only
  let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ)*x)
  let E := ∑ k ∈ s, ‖c k‖^2
  let C := 2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ))*E
  let I (p : ℕ × ℕ) (w : ℝ) := ‖S (rimCentre v w p)‖^2
  have hS : Continuous S := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hI (p : ℕ × ℕ) : Continuous (I p) :=
    (hS.comp (continuous_const.add continuous_id)).norm.pow 2
  have hPoint (w : ℝ) (hw : w ∈ Set.Icc (-r) r) : ∑ p ∈ T, I p w ≤ C := by
    obtain ⟨hδ, hinj, hsep, hwin⟩ :=
      all_rim_centres_sampling_hypotheses hU hv ((abs_le.mpr hw).trans hr4) T hT
    have hsum := separated_trig_sum hN s hs c (T.image (rimCentre v w))
      hδ hsep hwin
    rw [Finset.sum_image (fun _ hp _ hq he => hinj hp hq he)] at hsum
    have hInv : 1/(1/(2*(U : ℝ)^2)) = 2*(U : ℝ)^2 := one_div_one_div _
    simpa only [I, S, E, C, hInv] using hsum
  change (∑ p ∈ T, ∫ w in (-r)..r, I p w) ≤ _
  rw [← intervalIntegral.integral_finsetSum fun p _ => (hI p).intervalIntegrable _ _]
  calc
    _ ≤ ∫ w in (-r)..r, C :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_finsetSum _ fun p _ => hI p).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hPoint
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul, C, E]; ring

theorem all_moving_rim_energy_le {N U : ℕ} (hN : 0 < N) (hU : 2 ≤ U)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) (c : ℕ → ℂ)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ U ∧ p.2 < p.1 ∧ p.2.Coprime p.1)
    {v r : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1/(4*(U : ℝ)^2)) (hr : 0 ≤ r) (hr4 : r ≤ 1/4)
    (inner : ℕ × ℕ → ℝ)
    (hMotion : ∀ p ∈ T, v/(p.1 : ℝ)-inner p ≤ r)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAcover : ∀ x ∈ A, ∃ p ∈ T,
      inner p < |x-(p.2 : ℝ)/(p.1 : ℝ)| ∧ |x-(p.2 : ℝ)/(p.1 : ℝ)| ≤ v/(p.1 : ℝ)) :
    let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ) * x)
    (∫ x in (0 : ℝ)..1, A.indicator (fun x => ‖S x‖^2) x) ≤
      2*((2*r)*(2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ)))*(∑ k ∈ s, ‖c k‖^2)) := by
  classical
  dsimp only
  let S := fun x : ℝ => ∑ k ∈ s, c k * Ex ((k : ℝ) * x)
  let F := fun x => ‖S x‖^2
  let I : Finset Bool := {false, true}
  let sign : Bool → ℝ := fun b => if b then v else -v
  let center := fun i : Bool × (ℕ × ℕ) => rimCentre (sign i.1) 0 i.2
  have hF : Continuous F :=
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))).norm.pow 2
  have hcover : A ∩ Set.Icc (0 : ℝ) 1 ⊆ collarUnion (I ×ˢ T) center (fun _ => r) := by
    intro x hx
    obtain ⟨p, hp, hlow, hhigh⟩ := hAcover x hx.1
    have hmotion := hMotion p hp
    simp only [collarUnion, Set.mem_iUnion]
    by_cases hxside : (p.2 : ℝ)/(p.1 : ℝ) ≤ x
    · refine ⟨(true,p), Finset.mem_product.mpr ⟨by simp [I], hp⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hxside)] at hlow hhigh
      simp only [center, sign, rimCentre, ite_true, add_zero, Set.mem_Icc]
      constructor <;> linarith only [hlow, hhigh, hmotion, hr]
    · refine ⟨(false,p), Finset.mem_product.mpr ⟨by simp [I], hp⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxside))] at hlow hhigh
      simp only [center, sign, rimCentre, Bool.false_eq_true, ite_false, add_zero, neg_div, Set.mem_Icc]
      constructor <;> linarith only [hlow, hhigh, hmotion, hr]
  let K := (2*r)*(2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ)))*(∑ k ∈ s, ‖c k‖^2)
  calc
    _ ≤ ∑ i ∈ I ×ˢ T, ∫ w in (-r)..r, F (center i + w) :=
      interval_integral_indicator_le_collar_sum (I ×ˢ T) center (fun _ => r) F hF
        (fun _ => sq_nonneg _) (fun _ _ => hr) hA hcover
    _ = ∑ b ∈ I, ∑ p ∈ T, ∫ w in (-r)..r, ‖S (rimCentre (sign b) w p)‖^2 := by
      rw [Finset.sum_product]
      simp only [F, center, rimCentre, add_zero]
    _ ≤ ∑ _b ∈ I, K := by
      apply Finset.sum_le_sum
      intro b _
      have hsb : |sign b| ≤ 1/(4*(U : ℝ)^2) := by
        cases b <;> simpa [sign, abs_of_nonneg hv0] using hv
      exact sum_all_rim_collar_energy_le hN hU s hs c T hT hsb hr hr4
    _ = _ := by simp [I, K, two_mul]

end GoldbachNearSkirt

end Goldbach5eaAllRimEnergy

section Goldbach5eaMovingInnerEnergy

open Filter Finset MeasureTheory GoldbachSkirtGeometry GoldbachGridConvolution Goldbach5eaPrimeTail
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)

namespace GoldbachNearSkirt

/-- The coefficient energy of the frozen prime trigonometric polynomial. -/
theorem frozen_prime_coefficient_energy_le {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range (N+1), ‖(gridPrimeWeight k : ℂ)‖^2) ≤
      2*(N : ℝ)*(Real.log (N : ℝ))^2 := by
  have hN1 : (1:ℝ) ≤ N := Nat.cast_le.mpr hN
  calc
    _ ≤ ∑ _k ∈ range (N+1), Real.log (N : ℝ)^2 := by
      apply sum_le_sum
      intro k hk
      unfold gridPrimeWeight
      by_cases hp : k.Prime
      · rw [ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_natCast_nonneg k)]
        exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
          (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk)))) 2
      · simpa [hp] using sq_nonneg (Real.log (N : ℝ))
    _ = ((N : ℝ)+1)*(Real.log (N : ℝ))^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN1]) (sq_nonneg _)

/-- Uniform squared upper bound for the cap at any X up to 2N. -/
theorem movingSkirtCap_sq_le {N X : ℕ} (hXN : X ≤ 2*N) :
    (movingSkirtCap X : ℝ)^2 ≤ 4*(N : ℝ)^(2/3:ℝ) := by
  have hXR : (X : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hXN
  have hU : (movingSkirtCap X : ℝ) ≤ 2*(N : ℝ)^(1/3:ℝ) := by
    calc
      _ ≤ (X : ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
      _ ≤ (2*(N : ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hXR (by norm_num)
      _ = (2:ℝ)^(1/3:ℝ)*(N : ℝ)^(1/3:ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  calc
    _ ≤ (2*(N : ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num

theorem movingInnerCollars_energy_le {N X n : ℕ} (hN : 0 < N) (hXN : X ≤ 2*N)
    (hU : 2 ≤ movingSkirtCap X) {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 1/4)
    (hV : (movingSkirtCutoff X : ℝ)/(X : ℝ) ≤ 1/(4*(movingSkirtCap X : ℝ)^2))
    (hWidth : ∀ q : ℕ, 0 < q →
      movingSkirtNarrow (movingSkirtCutoff X) X q -
        movingSkirtNarrow (movingSkirtCutoff X) n q ≤ r) :
    primeMaskEnergy N (movingInnerCollars (movingSkirtCutoff X) X n) ≤
      256*r*(N : ℝ)^2*(Real.log (N : ℝ))^2 := by
  classical
  let U := movingSkirtCap X
  let Q := movingSkirtCutoff X
  let A := movingInnerCollars Q X n
  let v := (Q : ℝ)/(X : ℝ)
  let inner := fun p : ℕ × ℕ => movingSkirtNarrow Q n p.1
  let T := ((Ioc Q U) ×ˢ (range (U+1))).filter (fun p => reducedWithin U p.1 p.2)
  let c : ℕ → ℂ := fun k => (gridPrimeWeight k : ℂ)
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hOuter (q : ℕ) : v/(q : ℝ) = movingSkirtNarrow Q X q := by
    unfold v movingSkirtNarrow
    rw [div_div, mul_comm (X : ℝ) (q : ℝ)]
  have hT (p : ℕ × ℕ) (hp : p ∈ T) :
      0 < p.1 ∧ p.1 ≤ U ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    obtain ⟨q,a⟩ := p
    simp only [T, mem_filter, mem_product, mem_Ioc, mem_range] at hp
    obtain ⟨⟨⟨hLo,hHi⟩,_⟩, hqa⟩ := hp
    have hQ1 : 1 ≤ Q := movingSkirtCutoff_pos X
    have hq1 : 1 < q := hQ1.trans_lt hLo
    exact ⟨hqa.1, hHi, reducedWithin_num_lt hq1 hqa, hqa.2.2.2⟩
  have hMotion (p : ℕ × ℕ) (hp : p ∈ T) : v/(p.1 : ℝ)-inner p ≤ r := by
    rw [hOuter]
    exact hWidth p.1 (hT p hp).1
  have hCover (t : ℝ) (ht : t ∈ A) : ∃ p ∈ T,
      inner p < |t-(p.2 : ℝ)/(p.1 : ℝ)| ∧
      |t-(p.2 : ℝ)/(p.1 : ℝ)| ≤ v/(p.1 : ℝ) := by
    obtain ⟨q,a,hqa,hqQ,hLo,hHi⟩ := ht
    have hqU := hqa.2.1
    have haU : a < U+1 := Nat.lt_succ_of_le (hqa.2.2.1.trans hqU)
    have hpT : (q,a) ∈ T := by
      simp only [T, mem_filter, mem_product, mem_Ioc, mem_range]
      exact ⟨⟨⟨hqQ,hqU⟩,haU⟩,hqa⟩
    exact ⟨(q,a), hpT, hLo, by rw [hOuter]; exact hHi⟩
  have hRim := all_moving_rim_energy_le hN hU (range (N+1))
    (fun k hk => Nat.lt_succ_iff.mp (mem_range.mp hk)) c T hT
    hv0 hV hr hr4 inner hMotion A (measurable_movingInnerCollars Q X n) hCover
  change primeMaskEnergy N A ≤ _
  have hE : primeMaskEnergy N A ≤
      2*((2*r)*(2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ)))*(∑ k ∈ range (N+1), ‖c k‖^2)) := hRim
  have hN1 : (1:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hU2 : (U : ℝ)^2 ≤ 4*(N : ℝ) := (movingSkirtCap_sq_le hXN).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hN1 (by norm_num)) (by norm_num))
  have hSieve : 2*(2*(U : ℝ)^2+2*Real.pi*(N : ℝ)) ≤ 32*(N : ℝ) := by
    have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg N)
    linarith only [hU2, hp]
  calc
    _ ≤ _ := hE
    _ ≤ 2*((2*r)*(32*(N : ℝ))*(2*(N : ℝ)*Real.log (N : ℝ)^2)) := by
      have hCo := frozen_prime_coefficient_energy_le hN
      change (∑ k ∈ range (N+1), ‖c k‖^2) ≤ _ at hCo
      gcongr
    _ = _ := by ring

private theorem moving_narrow_drop_le {N X n q Q : ℕ} (hN : 0 < N)
    (hNX : N ≤ X) (hXn : X ≤ n) (hq : 0 < q)
    (hStep : n-X ≤ packetBlockLength N) :
    movingSkirtNarrow Q X q - movingSkirtNarrow Q n q ≤
      (Q : ℝ)*(N : ℝ)^(-(11/10:ℝ)) := by
  let x := (N : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hXR : x ≤ (X : ℝ) := Nat.cast_le.mpr hNX
  have hnR : x ≤ (n : ℝ) := Nat.cast_le.mpr (hNX.trans hXn)
  have hq1 : (1:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hDX : (0:ℝ) < X := hx.trans_le hXR
  have hDn : (0:ℝ) < n := hx.trans_le hnR
  have hH : (n : ℝ)-(X : ℝ) ≤ x^(9/10:ℝ) := by
    calc
      _ = ((n-X : ℕ) : ℝ) := (Nat.cast_sub hXn).symm
      _ ≤ (packetBlockLength N : ℝ) := Nat.cast_le.mpr hStep
      _ ≤ _ := Nat.floor_le (by positivity)
  have hDen : x^2 ≤ (q : ℝ)*(X : ℝ)*(n : ℝ) := by
    calc
      _ = 1*x*x := by ring
      _ ≤ _ := by gcongr
  have hDiff : 0 ≤ (n : ℝ)-(X : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hXn)
  unfold movingSkirtNarrow
  calc
    _ = (Q : ℝ)*((n : ℝ)-X)/((q : ℝ)*X*n) := by
      field_simp [hq0.ne', hDX.ne', hDn.ne'] <;> ring
    _ ≤ (Q : ℝ)*((n : ℝ)-X)/x^2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hx) hDen
    _ ≤ (Q : ℝ)*x^(9/10:ℝ)/x^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg Q)) (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hx]
      congr 2 <;> norm_num

/-- The newly gained inner annuli contribute at most epsilon times N
uniformly over the moving packet. -/
theorem eventually_movingInnerCollars_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      n-X ≤ packetBlockLength N →
      primeMaskEnergy N (movingInnerCollars (movingSkirtCutoff X) X n) ≤ ε*(N : ℝ) := by
  let C : ℝ := 9/(Real.log 2)^2
  have hC : 0 < C := div_pos (by norm_num) (sq_pos_of_pos (Real.log_pos (by norm_num)))
  let δ : ℝ := min (ε/(256*C)) (1/(16*C))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hRoot := ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hCast).eventually_ge_atTop 2
  have hSmall := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (s := (1/10:ℝ))
    4 (by norm_num)).bound hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hRoot, hSmall] with N hN hL hR hSm
  intro X n hNX hXn hnN hStep
  let x := (N : ℝ)
  let L := Real.log x
  let U := movingSkirtCap X
  let Q := movingSkirtCutoff X
  let r := C*L^2*x^(-(11/10:ℝ))
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hXR : x ≤ (X : ℝ) := Nat.cast_le.mpr hNX
  have hXN := hXn.trans hnN
  change 1 ≤ L at hL
  change (2:ℝ) ≤ x^(1/3:ℝ) at hR
  have hU : 2 ≤ U := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact (hR.trans (Real.rpow_le_rpow hx.le hXR (by norm_num)))
  have hU0 : (0:ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hUSq : (U : ℝ)^2 ≤ 4*x^(2/3:ℝ) := movingSkirtCap_sq_le hXN
  have hQ : (Q : ℝ) ≤ C*L^2 := by
    simpa only [Q, movingSkirtCutoff, Nat.cast_pow, C, L, x] using binary_cutoff_le_log_sq hL hXN
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  change ‖L^(4:ℝ)‖ ≤ δ*‖x^(1/10:ℝ)‖ at hSm
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ L^4), abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hSm
  have hδ1 : δ ≤ ε/(256*C) := min_le_left _ _
  have hδ2 : δ ≤ 1/(16*C) := min_le_right _ _
  have hCδ : C*δ ≤ 1/16 := by
    simpa only [show C*(1/(16*C)) = 1/16 by field_simp [hC.ne']]
      using mul_le_mul_of_nonneg_left hδ2 hC.le
  have hShift : (Q : ℝ)/(X : ℝ) ≤ 1/(4*(U : ℝ)^2) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hU0))).mpr
    have hQ' : (Q : ℝ) ≤ C*(δ*x^(1/3:ℝ)) := by
      calc
        _ ≤ C*L^2 := hQ
        _ ≤ C*L^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 4)) hC.le
        _ ≤ C*(δ*x^(1/10:ℝ)) := mul_le_mul_of_nonneg_left hSm hC.le
        _ ≤ _ := by gcongr; norm_num
    have hDiv : (Q : ℝ)/(X : ℝ) ≤ C*(δ*x^(1/3:ℝ))/x := by
      calc
        _ ≤ (Q : ℝ)/x := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx hXR
        _ ≤ _ := div_le_div_of_nonneg_right hQ' hx.le
    calc
      _ ≤ (C*(δ*x^(1/3:ℝ))/x) * (4*(4*x^(2/3:ℝ))) := by gcongr
      _ = 16*(C*δ)*((x^(1/3:ℝ)*x^(2/3:ℝ))/x) := by ring
      _ = 16*(C*δ) := by
        rw [← Real.rpow_add hx, show (1/3:ℝ)+2/3=1 by norm_num, Real.rpow_one, div_self hx.ne', mul_one]
      _ ≤ _ := by linarith only [hCδ]
  have hRadPower : x^(-(11/10:ℝ))*x = x^(-(1/10:ℝ)) := by
    calc
      _ = x^(-(11/10:ℝ))*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; norm_num
  have hBudget : r*x*L^2 ≤ C*δ := by
    calc
      _ = C*L^4*(x^(-(11/10:ℝ))*x) := by dsimp only [r]; ring
      _ = C*L^4*x^(-(1/10:ℝ)) := by rw [hRadPower]
      _ ≤ C*(δ*x^(1/10:ℝ))*x^(-(1/10:ℝ)) := by gcongr
      _ = (C*δ)*(x^(1/10:ℝ)*x^(-(1/10:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
  have hr4 : r ≤ 1/4 := by
    have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
    calc
      r ≤ r*x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hr
      _ ≤ r*x*L^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ ≤ C*δ := hBudget
      _ ≤ _ := hCδ.trans (by norm_num)
  have hε' : 256*(C*δ) ≤ ε := by
    calc
      _ ≤ 256*(C*(ε/(256*C))) := by gcongr
      _ = _ := by field_simp [hC.ne']
  refine (movingInnerCollars_energy_le hN hXN hU hr hr4 hShift (fun q hq => ?_)).trans ?_
  · exact (moving_narrow_drop_le hN hNX hXn hq hStep).trans
      (mul_le_mul_of_nonneg_right hQ (by positivity))
  · change 256*r*x^2*L^2 ≤ ε*x
    calc
      _ = (256*(r*x*L^2))*x := by ring
      _ ≤ (256*(C*δ))*x := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hε' hx.le

end GoldbachNearSkirt

end Goldbach5eaMovingInnerEnergy

section Goldbach5eaOuterRestricted

namespace GoldbachNearSkirt

open MeasureTheory GoldbachSkirtGeometry

noncomputable def movingOuterRestricted (eligible : ℕ → Prop) (Q X n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, reducedWithin (movingSkirtCap X) q a ∧ Q < q ∧ eligible q ∧
    movingSkirtNear Q n q < |t - (a : ℝ) / q| ∧
    |t - (a : ℝ) / q| ≤ movingSkirtNear Q X q}

theorem measurable_movingOuterRestricted (eligible : ℕ → Prop) (Q X n : ℕ) :
    MeasurableSet (movingOuterRestricted eligible Q X n) := by
  classical
  let valid (q a : ℕ) := reducedWithin (movingSkirtCap X) q a ∧ Q < q ∧ eligible q
  let cell (q a : ℕ) : Set ℝ := if valid q a then
      {t | movingSkirtNear Q n q < |t - (a : ℝ) / q|} ∩
      {t | |t - (a : ℝ) / q| ≤ movingSkirtNear Q X q}
    else ∅
  have he : movingOuterRestricted eligible Q X n = ⋃ q, ⋃ a, cell q a := by
    ext t
    simp only [movingOuterRestricted, Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists_congr fun q => exists_congr fun a => ?_
    by_cases h : valid q a
    · simp [cell, h, valid, and_assoc]
    · simp only [cell, if_neg h, Set.mem_empty_iff_false]
      exact ⟨fun h0 => h ⟨h0.1, h0.2.1, h0.2.2.1⟩, False.elim⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  unfold cell
  split_ifs
  · have hDist : Measurable (fun t : ℝ => |t - (a : ℝ) / q|) :=
      ((continuous_id.sub continuous_const).abs).measurable
    exact (measurableSet_lt measurable_const hDist).inter
      (measurableSet_le hDist measurable_const)
  · exact MeasurableSet.empty

theorem movingOuterRestricted_subset (eligible : ℕ → Prop) (Q X n : ℕ) :
    movingOuterRestricted eligible Q X n ⊆ movingOuterCollars Q X n := by
  rintro t ⟨q, a, hqa, hQ, _, hlo, hhi⟩
  exact ⟨q, a, hqa, hQ, hlo, hhi⟩

theorem movingOuterCollars_eq_restricted_union (Q X n D : ℕ) :
    movingOuterCollars Q X n =
      movingOuterRestricted (fun q => q ≤ D) Q X n ∪
      movingOuterRestricted (fun q => D < q) Q X n := by
  apply Set.Subset.antisymm
  · rintro t ⟨q, a, hqa, hQ, hlo, hhi⟩
    by_cases h : q ≤ D
    · exact Or.inl ⟨q, a, hqa, hQ, h, hlo, hhi⟩
    · exact Or.inr ⟨q, a, hqa, hQ, lt_of_not_ge h, hlo, hhi⟩
  · exact Set.union_subset
      (movingOuterRestricted_subset _ Q X n) (movingOuterRestricted_subset _ Q X n)

end GoldbachNearSkirt

end Goldbach5eaOuterRestricted

section Goldbach5eaRimPointwiseEnergy

open MeasureTheory Finset

namespace GoldbachNearSkirt

private def rimPairs (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 D) ×ˢ range (D+1)).filter fun p => p.2 ≤ p.1

private theorem sum_rimPairs_reciprocal_le (D : ℕ) :
    (∑ p ∈ rimPairs D, 1/(p.1 : ℝ)) ≤ 2*(D : ℝ) := by
  unfold rimPairs
  rw [Finset.sum_filter, Finset.sum_product]
  calc
    _ = ∑ q ∈ Icc 1 D, (∑ a ∈ (range (D+1)).filter (fun a => a ≤ q), 1/(q : ℝ)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_filter]
    _ ≤ ∑ _q ∈ Icc 1 D, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 : (1 : ℝ) ≤ q := Nat.cast_le.mpr (mem_Icc.mp hq).1
      have hqD := (mem_Icc.mp hq).2
      have hs : (range (D+1)).filter (fun a => a ≤ q) = range (q+1) := by
        ext a
        simp only [mem_filter, mem_range]
        omega
      rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div]
      apply (div_le_iff₀ (zero_lt_one.trans_le hq1)).mpr
      linarith only [hq1]
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]

/-- Bound energy on thin rational rims by a pointwise norm bound and the
sum of their widths. Each denominator contributes its multiplicity times
the individual width, which retains the inverse-denominator factor. -/
theorem bounded_rims_energy_le {N D : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    (v C : ℝ) (hC : 0 ≤ C) (M : ℝ) (hM : 0 ≤ M)
    (hpoint : ∀ t ∈ A, ‖frozenWave N t‖^2 ≤ M)
    (hcover : ∀ t ∈ A, ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧
      v/(q : ℝ) - C/(q : ℝ) ≤ |t - (a : ℝ)/q| ∧ |t - (a : ℝ)/q| ≤ v/(q : ℝ)) :
    primeMaskEnergy N A ≤ 8*M*C*(D : ℝ) := by
  classical
  let R := rimPairs D
  let I : Finset Bool := {false,true}
  let c (i : Bool × (ℕ × ℕ)) : ℝ :=
    (i.2.2 : ℝ)/(i.2.1 : ℝ) + (if i.1 then v else -v)/(i.2.1 : ℝ)
  let r (i : Bool × (ℕ × ℕ)) : ℝ := C/(i.2.1 : ℝ)
  have hr (i : Bool × (ℕ × ℕ)) : 0 ≤ r i := div_nonneg hC (Nat.cast_nonneg _)
  have hcov : A ∩ Set.Icc (0 : ℝ) 1 ⊆ collarUnion (I ×ˢ R) c r := by
    intro t ht
    obtain ⟨q,a,hq,hqD,ha,hlo,hhi⟩ := hcover t ht.1
    have hp : (q,a) ∈ R := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq,hqD⟩, mem_range.mpr ?_⟩, ha⟩
      omega
    simp only [collarUnion,Set.mem_iUnion]
    by_cases htSide : (a : ℝ)/(q : ℝ) ≤ t
    · refine ⟨(true,q,a), mem_product.mpr ⟨by simp [I],hp⟩,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr htSide)] at hlo hhi
      simp only [Set.mem_Icc,c,r,ite_true]
      constructor <;> linarith only [hlo,hhi,hr (true,q,a)]
    · refine ⟨(false,q,a), mem_product.mpr ⟨by simp [I],hp⟩,?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge htSide))] at hlo hhi
      simp only [Set.mem_Icc,c,r,Bool.false_eq_true,ite_false,neg_div]
      constructor <;> linarith only [hlo,hhi,hr (false,q,a)]
  let F := fun t => ‖frozenWave N t‖^2
  have hF : Continuous F := (continuous_frozenWave N).norm.pow 2
  have hInt (G : ℝ → ℝ) (hG : Continuous G) :
      IntervalIntegrable (A.indicator G) volume 0 1 :=
    ⟨(hG.intervalIntegrable 0 1).1.indicator hA,(hG.intervalIntegrable 0 1).2.indicator hA⟩
  have hFM : (∫ t in (0:ℝ)..1, A.indicator F t) ≤
      (∫ t in (0:ℝ)..1, A.indicator (fun _ => M) t) := by
    apply intervalIntegral.integral_mono zero_le_one (hInt F hF) (hInt _ continuous_const)
    intro t
    by_cases ht : t ∈ A
    · simpa only [Set.indicator_of_mem ht] using hpoint t ht
    · simp [ht]
  refine hFM.trans ((interval_integral_indicator_le_collar_sum (I ×ˢ R) c r
    (fun _ => M) continuous_const (fun _ => hM) (fun p _ => hr p) hA hcov).trans ?_)
  calc
    _ = 4*M*C*(∑ p ∈ R, 1/(p.1 : ℝ)) := by
      rw [Finset.sum_product]
      have hsum (b : Bool) : (∑ p ∈ R, ∫ _t in -(r (b,p))..r (b,p), M) =
          (2*M*C)*(∑ p ∈ R, 1/(p.1 : ℝ)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro p _
        simp only [intervalIntegral.integral_const,smul_eq_mul,r,div_eq_mul_inv,one_mul]
        ring
      simp_rw [hsum]
      simp only [I,Finset.sum_pair (by decide : false ≠ true)]
      ring
    _ ≤ (4*M*C)*(2*(D : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_rimPairs_reciprocal_le D) (by positivity)
    _ = _ := by ring

end GoldbachNearSkirt

end Goldbach5eaRimPointwiseEnergy

section Goldbach5eaUpperRimBezout

namespace GoldbachNearSkirt

/-- Choose the last positive denominator in a prescribed determinant class. -/
theorem exists_reduced_determinant_below (a : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : a.natAbs.Coprime q) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (L : ℝ) (hL : (q : ℝ) ≤ L) :
    ∃ A : ℤ, ∃ Q : ℕ, 0 < Q ∧ A.natAbs.Coprime Q ∧
      L - (q : ℝ) < (Q : ℝ) ∧ (Q : ℝ) ≤ L ∧
      A * (q : ℤ) - a * (Q : ℤ) = s := by
  obtain ⟨u, v, huv⟩ :
      ∃ u v : ℤ, a * u + (q : ℤ) * v = 1 := by
    have hd := Int.gcd_eq_gcd_ab a (q : ℤ)
    have hgc : Int.gcd a (q : ℤ) = 1 := by
      simpa [Int.gcd_def] using hcop
    rw [hgc] at hd
    exact ⟨Int.gcdA a q, Int.gcdB a q, hd.symm⟩
  let c : ℤ := -s * u
  let d : ℤ := s * v
  let k : ℤ := ⌊(L - (c : ℝ)) / (q : ℝ)⌋
  let A : ℤ := d + a * k
  let Q : ℤ := c + (q : ℤ) * k
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hklo : (k : ℝ) ≤ (L - (c : ℝ)) / (q : ℝ) := Int.floor_le _
  have hkhi : (L - (c : ℝ)) / (q : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hQlo : L - (q : ℝ) < (Q : ℝ) := by
    have hh := (div_lt_iff₀ hqr).mp hkhi
    dsimp only [Q]
    push_cast
    nlinarith only [hh]
  have hQhi : (Q : ℝ) ≤ L := by
    have hh := (le_div_iff₀ hqr).mp hklo
    dsimp only [Q]
    push_cast
    nlinarith only [hh]
  have hQposr : (0 : ℝ) < Q := (sub_nonneg.mpr hL).trans_lt hQlo
  have hQpos : 0 < Q := by exact_mod_cast hQposr
  have hQcast : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hQpos.le
  have hQcastr : (Q.toNat : ℝ) = (Q : ℝ) := by exact_mod_cast hQcast
  have hdet : A * (q : ℤ) - a * Q = s := by
    calc
      _ = s * (a * u + (q : ℤ) * v) := by dsimp [A, Q, c, d]; ring
      _ = s := by rw [huv, mul_one]
  have hdvd : ((Int.gcd A Q : ℕ) : ℤ) ∣ s := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left A Q) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right A Q) _)
  have hdvd1 : ((Int.gcd A Q : ℕ) : ℤ) ∣ 1 := by
    rcases hs with h | h
    · rwa [h] at hdvd
    · rw [h, Int.dvd_neg] at hdvd
      exact hdvd
  have hdvdN : Int.gcd A Q ∣ (1 : ℕ) := by exact_mod_cast hdvd1
  have hcopA : A.natAbs.Coprime Q.toNat := by
    change Nat.gcd A.natAbs Q.toNat = 1
    rw [← Int.natAbs_natCast Q.toNat, hQcast, ← Int.gcd_def]
    exact Nat.dvd_one.mp hdvdN
  have hQnatpos : 0 < Q.toNat :=
    Nat.cast_pos.mp (show (0 : ℝ) < (Q.toNat : ℝ) by rwa [hQcastr])
  refine ⟨A, Q.toNat, hQnatpos, hcopA, ?_, ?_, ?_⟩
  · rwa [hQcastr]
  · rwa [hQcastr]
  · rwa [hQcast]

/-- Reduced rational approximation on either side of an existing reduced fraction. -/
theorem upper_rim_bezout (a : ℤ) {q : ℕ} (hq : 0 < q) (hcop : a.natAbs.Coprime q)
    {β : ℝ} (hβ : β ≠ 0) (hcut : (q : ℝ) ≤ 1 / ((q : ℝ) * |β|)) :
    ∃ A : ℤ, ∃ Q : ℕ, 0 < Q ∧ A.natAbs.Coprime Q ∧
      1 / ((q : ℝ) * |β|) - (q : ℝ) < (Q : ℝ) ∧
      (Q : ℝ) ≤ 1 / ((q : ℝ) * |β|) ∧
      |(a : ℝ) / (q : ℝ) + β - (A : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ)^2 := by
  let L : ℝ := 1 / ((q : ℝ) * |β|)
  let s : ℤ := if 0 < β then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split <;> simp
  obtain ⟨A, Q, hQ, hcopQ, hlo, hhi, hdet⟩ :=
    exists_reduced_determinant_below a hq hcop s hs L hcut
  refine ⟨A, Q, hQ, hcopQ, hlo, hhi, ?_⟩
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hL : 0 < L := hqr.trans_le hcut
  have hdetR : (A : ℝ) * (q : ℝ) - (a : ℝ) * (Q : ℝ) = (s : ℝ) := by
    exact_mod_cast hdet
  have hdiff : (A : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) =
      (s : ℝ) / ((q : ℝ) * (Q : ℝ)) := by
    field_simp [hqr.ne', hQr.ne']
    linarith only [hdetR]
  have hsβ : β = (s : ℝ) / ((q : ℝ) * L) := by
    dsimp [L, s]
    split
    · rename_i hbpos
      rw [abs_of_pos hbpos]
      push_cast
      field_simp [hqr.ne', hbpos.ne']
    · rename_i hbnotpos
      have hbneg : β < 0 := lt_of_le_of_ne (le_of_not_gt hbnotpos) hβ
      rw [abs_of_neg hbneg]
      push_cast
      field_simp [hqr.ne', hbneg.ne]
  have hsabs : |(s : ℝ)| = 1 := by
    rcases hs with h | h <;> norm_num [h]
  have herr : (a : ℝ) / (q : ℝ) + β - (A : ℝ) / (Q : ℝ) =
      -(s : ℝ) * (L - (Q : ℝ)) / ((q : ℝ) * (Q : ℝ) * L) := by
    calc
      _ = β - ((A : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ)) := by ring
      _ = _ := by
        rw [hsβ, hdiff]
        field_simp [hqr.ne', hQr.ne', hL.ne']
        ring
  rw [herr, abs_div, abs_mul, abs_neg, hsabs, one_mul, abs_of_nonneg (sub_nonneg.mpr hhi),
    abs_of_pos (mul_pos (mul_pos hqr hQr) hL)]
  apply (div_le_div_iff₀ (mul_pos (mul_pos hqr hQr) hL) (sq_pos_of_pos hQr)).2
  calc
    (L - (Q : ℝ)) * (Q : ℝ)^2 ≤ (q : ℝ) * (Q : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hlo]) (sq_nonneg _)
    _ = (q : ℝ) * (Q : ℝ) * (Q : ℝ) := by ring
    _ ≤ (q : ℝ) * (Q : ℝ) * L := mul_le_mul_of_nonneg_left hhi (mul_nonneg hqr.le hQr.le)
    _ = _ := by ring

end GoldbachNearSkirt

end Goldbach5eaUpperRimBezout

section Goldbach5eaOuterApprox

namespace GoldbachNearSkirt

theorem outer_band_reduced_approximation {q a : ℕ} (hq : 0 < q)
    (hcop : a.Coprime q) {t V : ℝ} (hV : 0 < V)
    (hcut : 2 * (q : ℝ) ≤ 1/V)
    (hnear : |t - (a : ℝ)/(q : ℝ)| ≤ V/q)
    (haway : V/(2*(q : ℝ)) ≤ |t - (a : ℝ)/(q : ℝ)|) :
    ∃ A : ℤ, ∃ Q : ℕ, 0 < Q ∧ A.natAbs.Coprime Q ∧
      1/(2*V) ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ 2/V ∧
      |t - (A : ℝ)/(Q : ℝ)| ≤ 1 / (Q : ℝ)^2 := by
  let β : ℝ := t - (a : ℝ)/(q : ℝ)
  let u : ℝ := (q : ℝ)*|β|
  let L : ℝ := 1/u
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hβ : 0 < |β| := (by positivity : 0 < V/(2*(q : ℝ))).trans_le haway
  have hu : 0 < u := mul_pos hqR hβ
  have huHi : u ≤ V :=
    (mul_comm (q : ℝ) |β|).trans_le ((le_div_iff₀ hqR).mp hnear)
  have huLo : V/2 ≤ u := by
    have h : (V/2)/(q : ℝ) ≤ |β| := by rwa [div_div]
    exact ((div_le_iff₀ hqR).mp h).trans_eq (mul_comm _ _)
  have hLlo : 1/V ≤ L := one_div_le_one_div_of_le hu huHi
  have hLhi : L ≤ 2/V := by
    change 1/u ≤ 2/V
    apply (div_le_div_iff₀ hu hV).mpr
    linarith only [huLo]
  have hLcut : (q : ℝ) ≤ L := by linarith only [hcut, hLlo, hqR]
  have hA : ((a : ℤ).natAbs).Coprime q := by simpa only [Int.natAbs_natCast] using hcop
  obtain ⟨A, Q, hQ, hcopQ, hLo, hHi, happrox⟩ :=
    upper_rim_bezout (a : ℤ) hq hA (abs_pos.mp hβ) hLcut
  refine ⟨A, Q, hQ, hcopQ, ?_, hHi.trans hLhi, ?_⟩
  · change L - (q : ℝ) < (Q : ℝ) at hLo
    have hhalf : (1 / (2*V) : ℝ) = (1/V)/2 := by rw [div_div, mul_comm 2 V]
    rw [hhalf]
    linarith only [hLo, hLlo, hcut]
  · have ht : (a : ℝ)/(q : ℝ) + β = t := by
      dsimp [β]
      ring
    simpa only [Int.cast_natCast, ht] using happrox

end GoldbachNearSkirt

end Goldbach5eaOuterApprox

section Goldbach5eaUpperRimVaughan

/-!
The weighted approximation bound is from
Conjectures.Goldbach.UnconditionalMinorFiveSixths, revision
751cb05d90b7585fb92ebd0e17b603e9231d25e8, lines 3304–3340. That module
adapts OpenAI's VaughanEstimate in openai/math, revision
3344da59991ed94f9ba711217b29c1d760badfa6, under the Apache-2.0 license.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/751cb05d90b7585fb92ebd0e17b603e9231d25e8/lean/Conjectures/Goldbach/UnconditionalMinorFiveSixths.lean#L3304
The Chebyshev correction uses Mathlib's psi_sub_theta_le.
-/

open Finset Filter
open OAI.Problem337.Vaughan

namespace GoldbachNearSkirt

private theorem upper_rim_vaughan_envelope {x d : ℝ} (hx : 1 ≤ x)
    (hdlo : x^(1/6:ℝ) ≤ d) (hdhi : d ≤ 4*x^(5/6:ℝ)) :
    approximationEnvelope x d ≤ 4*x^(11/12:ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd0 : 0 < d := (Real.rpow_pos_of_pos hx0 _).trans_le hdlo
  have hS : x^(1/12:ℝ) ≤ Real.sqrt d := by
    apply (Real.le_sqrt (by positivity) hd0.le).2
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num at *
    exact hdlo
  have hLeft : x / Real.sqrt d ≤ x^(11/12:ℝ) := by
    calc
      _ ≤ x / x^(1/12:ℝ) := div_le_div_of_nonneg_left hx0.le (by positivity) hS
      _ = x^((1:ℝ)-1/12) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      _ = _ := by norm_num
  have hRight : Real.sqrt (x*d) ≤ 2*x^(11/12:ℝ) := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc
      x*d ≤ x*(4*x^(5/6:ℝ)) := mul_le_mul_of_nonneg_left hdhi hx0.le
      _ = 4*(x^((1:ℝ)+5/6)) := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
      _ = (2*x^(11/12:ℝ))^2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
  have hMid := Real.rpow_le_rpow_of_exponent_le hx (show (4/5:ℝ) ≤ 11/12 by norm_num)
  unfold approximationEnvelope
  linarith only [hLeft, hMid, hRight]

private theorem upper_rim_prime_power_error (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖exponentialSum (range (n+1)) ArithmeticFunction.vonMangoldt t -
      exponentialSum (range (n+1)) (fun k => if k.Prime then Real.log (k : ℝ) else 0) t‖ ≤
      2 * Real.sqrt n * Real.log n := by
  let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w, hk, ArithmeticFunction.vonMangoldt_apply_prime]
  change ‖exponentialSum (range (n+1)) ArithmeticFunction.vonMangoldt t -
    exponentialSum (range (n+1)) w t‖ ≤ _
  simp only [exponentialSum, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
  calc
    _ ≤ ∑ k ∈ range (n+1),
      ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ) : ℂ) * additivePhase (k*t)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul, norm_additivePhase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi, Chebyshev.theta, w, Finset.sum_filter, Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem upper_rim_vonMangoldt_eq (n : ℕ) (t : ℝ) :
    exponentialSum (range (n+1)) ArithmeticFunction.vonMangoldt t =
      weightedSum (Ioc 0 n) (fun k => OAI.Problem337.VaughanBilinear.phase (t*k))
        ArithmeticFunction.vonMangoldt := by
  dsimp [exponentialSum, additivePhase, weightedSum, OAI.Problem337.VaughanBilinear.phase]
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add,
    Real.fourierChar_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm t (k : ℝ)]

/-- The Vaughan bound on the moving upper edge of the widened near-centre
skirt, uniform in the frozen length, the actual centre, and the frequency. -/
theorem eventually_upper_rim_prime_sum_le :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X → X ≤ 2*N →
      ∀ (q a : ℕ) (t : ℝ), 0 < q → a.Coprime q →
        q ≤ ⌊(X : ℝ)^(1/3:ℝ)⌋₊ →
        let V := ((Nat.log 2 (X+2) : ℝ)^2) * (X : ℝ)^(-(5/6:ℝ))
        V/(2*(q : ℝ)) ≤ |t - (a : ℝ)/q| →
        |t - (a : ℝ)/q| ≤ V/q →
        ‖exponentialSum (range (N+1)) (fun p => if p.Prime then Real.log (p : ℝ) else 0) t‖ ≤
          65000 * (N : ℝ)^(11/12:ℝ) * Real.log (N : ℝ)^4 := by
  let C : ℝ := 9 / Real.log 2 ^ 2
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := hcast.eventually
    ((isLittleO_log_rpow_rpow_atTop (s := (1/2:ℝ)) 2 (by norm_num)).bound
      (show 0 < 1 / (2*C) by positivity))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/6:ℝ))).comp hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hg,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    ht.eventually_ge_atTop 4, eventually_vonMangoldt_sum_log_bound]
    with N hn hh hL hPow hVaughan
  intro X hNX hXN q a t hq hcop hqX V hAway hNear
  let n := (N : ℝ)
  let x := (X : ℝ)
  let W := (Nat.log 2 (X+2) : ℝ)^2
  change 1 ≤ Real.log n at hL
  change (4:ℝ) ≤ n^(1/6:ℝ) at hPow
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hnx : n ≤ x := by dsimp [n, x]; exact_mod_cast hNX
  have hx0 : 0 < x := hn0.trans_le hnx
  have hx1 : 1 ≤ x := hn1.trans hnx
  have hxn : x ≤ 2*n := by dsimp [n, x]; exact_mod_cast hXN
  have hQ : 1 ≤ Nat.log 2 (X+2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2^1 ≤ X+2)
  have hW : 1 ≤ W := by
    have hQ' : (1:ℝ) ≤ (Nat.log 2 (X+2) : ℝ) := by exact_mod_cast hQ
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hQ' 2
  have hW0 := zero_lt_one.trans_le hW
  have hV0 : 0 < V := mul_pos hW0 (Real.rpow_pos_of_pos hx0 _)
  change ‖Real.log n ^ (2:ℝ)‖ ≤ (1/(2*C))*‖n^(1/2:ℝ)‖ at hh
  rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hh
  have hWbig : 2*W ≤ x^(1/2:ℝ) := by
    have hCcut : 2*C * Real.log n^2 ≤ n^(1/2:ℝ) := by
      calc
        _ ≤ 2*C * ((1/(2*C))*n^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by field_simp [hC.ne']
    exact (mul_le_mul_of_nonneg_left (binary_cutoff_le_log_sq hL hXN) (by norm_num)).trans
      (by simpa only [C, mul_assoc] using hCcut.trans (Real.rpow_le_rpow hn0.le hnx (by norm_num)))
  have hInv : 1/V = x^(5/6:ℝ)/W := by
    change 1/(W*x^(-(5/6:ℝ))) = _
    rw [Real.rpow_neg hx0.le]
    field_simp [hW0.ne', (Real.rpow_pos_of_pos hx0 (5/6:ℝ)).ne']
  have hLower : x^(1/3:ℝ) ≤ 1/(2*V) := by
    rw [show 1/(2*V) = (1/V)/2 by rw [div_div, mul_comm V 2], hInv, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = x^(1/3:ℝ)*(2*W) := by ring
      _ ≤ x^(1/3:ℝ)*x^(1/2:ℝ) := mul_le_mul_of_nonneg_left hWbig (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; norm_num
  have hqR : (q : ℝ) ≤ x^(1/3:ℝ) :=
    (Nat.cast_le.mpr hqX).trans (Nat.floor_le (by positivity))
  have hcut : 2*(q : ℝ) ≤ 1/V := by
    have h := hqR.trans hLower
    rw [show 1/(2*V) = (1/V)/2 by rw [div_div, mul_comm V 2]] at h
    linarith only [h]
  obtain ⟨A, d, hd, hdCop, hdLo, hdHi, hApprox⟩ :=
    outer_band_reduced_approximation hq hcop hV0 hcut hNear hAway
  have hdLow : n^(1/6:ℝ) ≤ (d : ℝ) :=
    (Real.rpow_le_rpow hn0.le hnx (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/6:ℝ) ≤ 1/3)).trans
        (hLower.trans hdLo))
  have hx56 : x^(5/6:ℝ) ≤ 2*n^(5/6:ℝ) := by
    calc
      _ ≤ (2*n)^(5/6:ℝ) := Real.rpow_le_rpow hx0.le hxn (by norm_num)
      _ = (2:ℝ)^(5/6:ℝ)*n^(5/6:ℝ) := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hdHigh : (d : ℝ) ≤ 4*n^(5/6:ℝ) := by
    calc
      _ ≤ 2/V := hdHi
      _ = 2*(x^(5/6:ℝ)/W) := by rw [← hInv]; ring
      _ ≤ 2*x^(5/6:ℝ) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hW) (by norm_num)
      _ ≤ 2*(2*n^(5/6:ℝ)) := mul_le_mul_of_nonneg_left hx56 (by norm_num)
      _ = _ := by ring
  have hdNR : (d : ℝ) ≤ n := hdHigh.trans (calc
      _ ≤ n^(1/6:ℝ)*n^(5/6:ℝ) := mul_le_mul_of_nonneg_right hPow (by positivity)
      _ = n := by rw [← Real.rpow_add hn0, show (1/6:ℝ)+5/6=1 by norm_num, Real.rpow_one])
  have hdN : d ≤ N := by dsimp [n] at hdNR; exact_mod_cast hdNR
  have hcop' : IsCoprime A (d : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hdCop)
  have hM := hVaughan t A d hd hcop' hApprox hdN
  rw [← upper_rim_vonMangoldt_eq] at hM
  have hEnv := upper_rim_vaughan_envelope hn1 hdLow hdHigh
  have hMain : ‖exponentialSum (range (N+1)) ArithmeticFunction.vonMangoldt t‖ ≤
      64800 * n^(11/12:ℝ) * Real.log n^4 := by
    apply hM.trans
    calc
      _ ≤ 16200*Real.log n^4*(4*n^(11/12:ℝ)) :=
        mul_le_mul_of_nonneg_left hEnv (by positivity)
      _ = _ := by ring
  have hPower : 2*Real.sqrt n*Real.log n ≤ 2*n^(11/12:ℝ)*Real.log n^4 := by
    have hsqrt : Real.sqrt n ≤ n^(11/12:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hLog4 : Real.log n ≤ Real.log n^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)
    gcongr
  let f := exponentialSum (range (N+1)) ArithmeticFunction.vonMangoldt t
  let g := exponentialSum (range (N+1)) (fun p => if p.Prime then Real.log (p : ℝ) else 0) t
  have htriangle := norm_sub_le f (f-g)
  rw [sub_sub_cancel] at htriangle
  have hpp : ‖f-g‖ ≤ 2*Real.sqrt n*Real.log n := upper_rim_prime_power_error N hn t
  change ‖g‖ ≤ _
  have hMain' : ‖f‖ ≤ 64800*n^(11/12:ℝ)*Real.log n^4 := hMain
  change _ ≤ 65000*n^(11/12:ℝ)*Real.log n^4
  nlinarith only [htriangle, hMain', hpp, hPower,
    mul_nonneg (Real.rpow_nonneg hn0.le (11/12:ℝ)) (pow_nonneg (zero_le_one.trans hL) 4)]

end GoldbachNearSkirt

end Goldbach5eaUpperRimVaughan

section Goldbach5eaRadiusMotion

namespace GoldbachRadiusMotion

theorem rpow_radius_drop {N X n κ : ℝ}
    (hN : 0 < N) (hNX : N ≤ X) (hXn : X ≤ n) (hκ : 0 ≤ κ) :
    0 ≤ X ^ (-κ) - n ^ (-κ) ∧
      X ^ (-κ) - n ^ (-κ) ≤ κ * (n - X) * N ^ (-κ - 1) := by
  have hX : 0 < X := hN.trans_le hNX
  have hMono : n ^ (-κ) ≤ X ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hX hXn (neg_nonpos.mpr hκ)
  have hDeriv : ∀ x ∈ Set.Icc X n,
      HasDerivWithinAt (fun y : ℝ => y ^ (-κ)) (-κ * x ^ (-κ - 1)) (Set.Icc X n) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (.inl (hX.trans_le hx.1).ne')).hasDerivWithinAt
  have hDerivBound : ∀ x ∈ Set.Ico X n, ‖-κ * x ^ (-κ - 1)‖ ≤ κ * N ^ (-κ - 1) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hκ,
      abs_of_nonneg (Real.rpow_nonneg (hX.trans_le hx.1).le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hN (hNX.trans hx.1) (by linarith)) hκ
  have hLip := norm_image_sub_le_of_norm_deriv_le_segment' hDeriv hDerivBound n
    (Set.right_mem_Icc.mpr hXn)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hMono), neg_sub] at hLip
  exact ⟨sub_nonneg.mpr hMono, hLip.trans_eq (by ring)⟩

theorem scaled_radius_drop {Q q N X n κ : ℝ}
    (hQ : 0 ≤ Q) (hq : 0 < q) (hN : 0 < N) (hNX : N ≤ X) (hXn : X ≤ n)
    (hκ : 0 ≤ κ) :
    0 ≤ Q / q * X ^ (-κ) - Q / q * n ^ (-κ) ∧
      Q / q * X ^ (-κ) - Q / q * n ^ (-κ) ≤
        Q / q * κ * (n - X) * N ^ (-κ - 1) := by
  obtain ⟨hLower, hUpper⟩ := rpow_radius_drop hN hNX hXn hκ
  have hRatio : 0 ≤ Q / q := div_nonneg hQ hq.le
  constructor <;> rw [← mul_sub]
  · exact mul_nonneg hRatio hLower
  · exact (mul_le_mul_of_nonneg_left hUpper hRatio).trans_eq (by ring)

private theorem scaled_rpow_quotient (Q q x κ : ℝ) (hx : 0 < x) :
    Q / q * x ^ (-κ) = Q * x ^ (1 - κ) / (q * x) := by
  rw [show -κ = (1 - κ) - 1 by ring, Real.rpow_sub_one hx.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem narrow_radius_drop {Q q N X n : ℝ}
    (hQ : 0 ≤ Q) (hq : 0 < q) (hN : 0 < N) (hNX : N ≤ X) (hXn : X ≤ n) :
    0 ≤ Q / (q * X) - Q / (q * n) ∧
      Q / (q * X) - Q / (q * n) ≤ Q / q * (n - X) * N ^ (-(2 : ℝ)) := by
  have hX := hN.trans_le hNX
  have hn := hX.trans_le hXn
  have h := scaled_radius_drop (κ := 1) hQ hq hN hNX hXn (by norm_num)
  rw [scaled_rpow_quotient Q q X 1 hX, scaled_rpow_quotient Q q n 1 hn] at h
  norm_num at h ⊢
  exact h

theorem near_radius_drop {Q q N X n : ℝ}
    (hQ : 0 ≤ Q) (hq : 0 < q) (hN : 0 < N) (hNX : N ≤ X) (hXn : X ≤ n) :
    0 ≤ Q * X ^ (1 / 6 : ℝ) / (q * X) - Q * n ^ (1 / 6 : ℝ) / (q * n) ∧
      Q * X ^ (1 / 6 : ℝ) / (q * X) - Q * n ^ (1 / 6 : ℝ) / (q * n) ≤
        Q / q * (5 / 6 : ℝ) * (n - X) * N ^ (-(11 / 6 : ℝ)) := by
  have hX := hN.trans_le hNX
  have hn := hX.trans_le hXn
  have h := scaled_radius_drop (κ := 5 / 6) hQ hq hN hNX hXn (by norm_num)
  rw [scaled_rpow_quotient Q q X (5 / 6) hX, scaled_rpow_quotient Q q n (5 / 6) hn] at h
  norm_num at h ⊢
  exact h

end GoldbachRadiusMotion

end Goldbach5eaRadiusMotion

section Goldbach5eaSmallOuterEnergy

namespace GoldbachNearSkirt

open Filter Finset GoldbachSkirtGeometry
open scoped Topology

theorem movingSkirtNear_drop_le_block {N X n Q q : ℕ}
    (hN : 0 < N) (hNX : N ≤ X) (hXn : X ≤ n)
    (hSpan : n - X ≤ packetBlockLength N) (hq : 0 < q) :
    movingSkirtNear Q X q - movingSkirtNear Q n q ≤
      ((Q : ℝ) * (packetBlockLength N : ℝ) * (N : ℝ)^(-(11/6:ℝ))) / (q : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNXR : (N : ℝ) ≤ X := Nat.cast_le.mpr hNX
  have hXnR : (X : ℝ) ≤ n := Nat.cast_le.mpr hXn
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hgap : (n : ℝ) - X ≤ (packetBlockLength N : ℝ) := by
    rw [← Nat.cast_sub hXn]
    exact_mod_cast hSpan
  have hgap' : (5/6 : ℝ) * ((n : ℝ) - X) ≤ (packetBlockLength N : ℝ) :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hXnR) (by norm_num)).trans hgap
  have hdrop := (GoldbachRadiusMotion.near_radius_drop
    (Nat.cast_nonneg Q) hqR hNR hNXR hXnR).2
  unfold movingSkirtNear
  refine hdrop.trans ?_
  calc
    _ = ((Q : ℝ)/(q : ℝ)) * ((5/6 : ℝ) * ((n : ℝ) - X)) * (N : ℝ)^(-(11/6:ℝ)) := by ring
    _ ≤ ((Q : ℝ)/(q : ℝ)) * (packetBlockLength N : ℝ) * (N : ℝ)^(-(11/6:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap' (by positivity)) (by positivity)
    _ = _ := by ring

theorem eventually_small_movingOuter_energy_power_le :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      n - X ≤ packetBlockLength N →
      primeMaskEnergy N
        (movingOuterRestricted (fun q => q ≤ ⌊(N : ℝ)^(1/12:ℝ)⌋₊)
          (movingSkirtCutoff X) X n) ≤
        (8 * (65000 : ℝ)^2 * (9 / Real.log 2 ^ 2)) *
          (N : ℝ)^(59/60:ℝ) * Real.log (N : ℝ)^10 := by
  let hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, eventually_upper_rim_prime_sum_le]
    with N hN₁ hL hVaughan
  intro X n hNX hXn hnN hSpan
  let x := (N : ℝ)
  let L := Real.log x
  let Q := movingSkirtCutoff X
  let D := ⌊x^(1/12:ℝ)⌋₊
  let A := movingOuterRestricted (fun q => q ≤ D) Q X n
  let v := (Q : ℝ) * (X : ℝ)^(-(5/6:ℝ))
  let C := (Q : ℝ) * (packetBlockLength N : ℝ) * x^(-(11/6:ℝ))
  let M := ((65000 : ℝ) * x^(11/12:ℝ) * L^4)^2
  have hN : 0 < N := hN₁
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hX : 0 < X := hN.trans_le hNX
  have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hXN := hXn.trans hnN
  have hnX : n ≤ 2*X := hnN.trans (Nat.mul_le_mul_left 2 hNX)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : MeasurableSet A := measurable_movingOuterRestricted _ _ _ _
  have hNear (q : ℕ) : movingSkirtNear Q X q = v / (q : ℝ) := by
    unfold movingSkirtNear v
    exact (frozen_near_width_eq hXR _ _).symm
  have hpoint (t : ℝ) (ht : t ∈ A) : ‖frozenWave N t‖^2 ≤ M := by
    obtain ⟨q, a, hqa, _, _, hlo, hhi⟩ := ht
    have hhalf := movingSkirtNear_half_le (Q := Q) hX hqa.1 hXn hnX
    have hNorm := hVaughan X hNX hXN q a t hqa.1 hqa.2.2.2 hqa.2.1
      (by
        simpa only [v, Q, movingSkirtCutoff, Nat.cast_pow] using hhalf.trans hlo.le)
      (by simpa only [v, Q, movingSkirtCutoff, Nat.cast_pow] using hhi.trans_eq (hNear q))
    rw [frozenWave, ← exponentialSum_prime_eq_coefficientWave N t]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hcover (t : ℝ) (ht : t ∈ A) : ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧
      v / (q : ℝ) - C / (q : ℝ) ≤ |t - (a : ℝ)/q| ∧
      |t - (a : ℝ)/q| ≤ v / (q : ℝ) := by
    obtain ⟨q, a, hqa, _, hqD, hlo, hhi⟩ := ht
    have hDrop := movingSkirtNear_drop_le_block (Q := Q) hN hNX hXn hSpan hqa.1
    change movingSkirtNear Q X q - movingSkirtNear Q n q ≤ C/(q : ℝ) at hDrop
    rw [hNear q] at hDrop hhi
    exact ⟨q, a, hqa.1, hqD, hqa.2.2.1, by linarith only [hDrop, hlo.le], hhi⟩
  refine (bounded_rims_energy_le hA v C hC M (sq_nonneg _) hpoint hcover).trans ?_
  have hQ : (Q : ℝ) ≤ (9 / Real.log 2 ^ 2) * L^2 := by
    simpa only [Q, movingSkirtCutoff, Nat.cast_pow, L, x] using binary_cutoff_le_log_sq hL hXN
  have hH : (packetBlockLength N : ℝ) ≤ x^(9/10:ℝ) := by
    unfold packetBlockLength
    exact Nat.floor_le (by positivity)
  have hD : (D : ℝ) ≤ x^(1/12:ℝ) := Nat.floor_le (by positivity)
  have hCancel : (x^(11/12:ℝ))^2 * x^(-(11/6:ℝ)) = 1 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    norm_num
  have hPow : x^(9/10:ℝ) * x^(1/12:ℝ) = x^(59/60:ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  change 8 * M * C * (D : ℝ) ≤
    (8 * (65000 : ℝ)^2 * (9 / Real.log 2 ^ 2)) * x^(59/60:ℝ) * L^10
  calc
    _ = (8 * (65000 : ℝ)^2) * ((Q : ℝ) * (packetBlockLength N : ℝ) * (D : ℝ) * L^8) *
        ((x^(11/12:ℝ))^2 * x^(-(11/6:ℝ))) := by dsimp only [M, C]; ring
    _ = (8 * (65000 : ℝ)^2) * ((Q : ℝ) * (packetBlockLength N : ℝ) * (D : ℝ) * L^8) := by
      rw [hCancel, mul_one]
    _ ≤ (8 * (65000 : ℝ)^2) * (((9 / Real.log 2 ^ 2) * L^2) *
        x^(9/10:ℝ) * x^(1/12:ℝ) * L^8) := by gcongr
    _ = (8 * (65000 : ℝ)^2 * (9 / Real.log 2 ^ 2)) *
        (x^(9/10:ℝ) * x^(1/12:ℝ)) * L^10 := by ring
    _ = _ := by rw [hPow]

theorem eventually_small_movingOuter_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      n - X ≤ packetBlockLength N →
      primeMaskEnergy N
        (movingOuterRestricted (fun q => q ≤ ⌊(N : ℝ)^(1/12:ℝ)⌋₊)
          (movingSkirtCutoff X) X n) ≤ ε * (N : ℝ) := by
  let K : ℝ := 8 * (65000 : ℝ)^2 * (9 / Real.log 2 ^ 2)
  have hK : 0 < K := by dsimp only [K]; positivity [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (s := (1/60:ℝ))
    10 (by norm_num)).bound (show 0 < ε/K from div_pos hε hK))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hSmall, eventually_small_movingOuter_energy_power_le]
    with N hN hSm hPower
  intro X n hNX hXn hnN hSpan
  let x := (N : ℝ)
  let L := Real.log x
  have hx : 0 < x := Nat.cast_pos.mpr hN
  change ‖L^(10:ℝ)‖ ≤ (ε/K) * ‖x^(1/60:ℝ)‖ at hSm
  rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ L^10),
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hSm
  refine (hPower X n hNX hXn hnN hSpan).trans ?_
  change K * x^(59/60:ℝ) * L^10 ≤ ε * x
  have hprod : x^(59/60:ℝ) * x^(1/60:ℝ) = x := by
    rw [← Real.rpow_add hx, show (59/60:ℝ) + 1/60 = 1 by norm_num, Real.rpow_one]
  calc
    _ ≤ K * x^(59/60:ℝ) * ((ε/K) * x^(1/60:ℝ)) :=
      mul_le_mul_of_nonneg_left hSm (by positivity)
    _ = ε * (x^(59/60:ℝ) * x^(1/60:ℝ)) := by field_simp [hK.ne']
    _ = _ := by rw [hprod]

end GoldbachNearSkirt

end Goldbach5eaSmallOuterEnergy

section Goldbach5eaLargeMovingOuter

open Finset Filter MeasureTheory GoldbachSkirtGeometry GoldbachGridConvolution

namespace GoldbachNearSkirt

private theorem moving_outer_cap_sq_le (X : ℕ) :
    (movingSkirtCap X : ℝ)^2 ≤ (X : ℝ)^(2/3:ℝ) := by
  have hcap : (movingSkirtCap X : ℝ) ≤ (X : ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((X : ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      norm_num

private theorem outer_prime_coefficient_energy_le {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range (N+1), ‖(gridPrimeWeight k : ℂ)‖^2) ≤
      2 * (N : ℝ) * (Real.log (N : ℝ))^2 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  calc
    _ ≤ ∑ _k ∈ range (N+1), (Real.log (N : ℝ))^2 := by
      refine sum_le_sum fun k hk => ?_
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
      by_cases hp : k.Prime
      · rw [gridPrimeWeight, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_natCast_nonneg k)]
        exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
          (Real.log_le_log (Nat.cast_pos.mpr hp.pos) hkN) 2
      · simpa [gridPrimeWeight, hp] using sq_nonneg (Real.log (N : ℝ))
    _ = ((N : ℝ)+1) * (Real.log (N : ℝ))^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Use the denominator cap for the full separated family of outer rims. -/
theorem movingOuterRestricted_energy_le {N X n Q : ℕ} (hN : 0 < N) (hX : 0 < X)
    (hX2N : X ≤ 2*N) (hQ : 0 < Q) (hU : 2 ≤ movingSkirtCap X)
    (eligible : ℕ → Prop) {r : ℝ}
    (hv : (Q : ℝ) * (X : ℝ)^(-(5/6:ℝ)) ≤ 1/(4*(movingSkirtCap X : ℝ)^2))
    (hr : 0 ≤ r) (hr4 : r ≤ 1/4)
    (hWidth : ∀ q : ℕ, eligible q → Q < q →
      movingSkirtNear Q X q - movingSkirtNear Q n q ≤ r) :
    primeMaskEnergy N (movingOuterRestricted eligible Q X n) ≤
      256 * r * (N : ℝ)^2 * (Real.log (N : ℝ))^2 := by
  classical
  let U := movingSkirtCap X
  let v : ℝ := (Q : ℝ) * (X : ℝ)^(-(5/6:ℝ))
  let T := ((Ioc Q U) ×ˢ (range (U+1))).filter
    (fun p => reducedWithin U p.1 p.2 ∧ eligible p.1)
  have hXR : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hX1 : (1:ℝ) ≤ X := Nat.cast_le.mpr hX
  have hX2NR : (X:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hX2N
  have hV0 : 0 ≤ v := by dsimp [v]; positivity
  have hNear (q : ℕ) : movingSkirtNear Q X q = v/(q : ℝ) := by
    exact (GoldbachSkirtGeometry.frozen_near_width_eq hXR (Q : ℝ) (q : ℝ)).symm
  have hT {p : ℕ × ℕ} (hp : p ∈ T) :
      Q < p.1 ∧ p.1 ≤ U ∧ reducedWithin U p.1 p.2 ∧ eligible p.1 := by
    obtain ⟨q,a⟩ := p
    simp only [T, mem_filter, mem_product, mem_Ioc, mem_range] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.2.1, hp.2.2⟩
  have hRim := all_moving_rim_energy_le hN hU (range (N+1))
    (fun k hk => Nat.lt_succ_iff.mp (mem_range.mp hk)) (fun k => (gridPrimeWeight k : ℂ))
    T (fun p hp => by
      obtain ⟨hLo, hHi, hqa, _⟩ := hT hp
      exact ⟨hqa.1, hHi, reducedWithin_num_lt (by omega) hqa, hqa.2.2.2⟩)
    (v := v) (r := r) hV0 hv hr hr4 (fun p => movingSkirtNear Q n p.1)
    (fun p hp => by
      obtain ⟨hLo, _, _, he⟩ := hT hp
      rw [← hNear]; exact hWidth p.1 he hLo)
    (movingOuterRestricted eligible Q X n) (measurable_movingOuterRestricted eligible Q X n) (by
      rintro x ⟨q,a,hqa,hLo,he,hlo,hhi⟩
      refine ⟨(q,a), ?_, hlo, ?_⟩
      · have haq := hqa.2.2.1.trans hqa.2.1
        simp only [T, mem_filter, mem_product, mem_Ioc, mem_range]
        exact ⟨⟨⟨hLo,hqa.2.1⟩,Nat.lt_succ_of_le haq⟩,hqa,he⟩
      · exact hhi.trans_eq (hNear q))
  have hUSq : (U : ℝ)^2 ≤ 4*(N : ℝ) := by
    calc
      _ ≤ (X : ℝ)^(2/3:ℝ) := moving_outer_cap_sq_le X
      _ ≤ (X : ℝ) := Real.rpow_le_self_of_one_le hX1 (by norm_num)
      _ ≤ _ := by linarith only [hX2NR, Nat.cast_nonneg (α := ℝ) N]
  have hSample : 2*(2*(U : ℝ)^2 + 2*Real.pi*(N : ℝ)) ≤ 32*(N : ℝ) := by
    have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg N)
    linarith only [hUSq,hp]
  have hC := outer_prime_coefficient_energy_le hN
  change (∫ x in (0 : ℝ)..1, (movingOuterRestricted eligible Q X n).indicator
    (fun t => ‖∑ k ∈ range (N+1), (gridPrimeWeight k : ℂ) *
      Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex ((k : ℝ)*t)‖^2) x) ≤ _
  calc
    _ ≤ _ := hRim
    _ ≤ 2*((2*r)*(32*(N : ℝ))*(2*(N : ℝ)*(Real.log (N : ℝ))^2)) := by gcongr
    _ = _ := by ring

private theorem high_outer_radius_drop_le {N X n q Q : ℕ} (hN : 0 < N)
    (hNX : N ≤ X) (hXn : X ≤ n) (hnH : n ≤ X + packetBlockLength N)
    (hD : ⌊(N : ℝ)^(1/12:ℝ)⌋₊ < q) :
    movingSkirtNear Q X q - movingSkirtNear Q n q ≤
      (Q : ℝ)*(packetBlockLength N : ℝ)*(N : ℝ)^(-(23/12:ℝ)) := by
  let x := (N : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hqD : x^(1/12:ℝ) < (q : ℝ) := by
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hD)
  have hq : (0 : ℝ) < q := (Real.rpow_pos_of_pos hx _).trans hqD
  have hNX' : x ≤ (X : ℝ) := Nat.cast_le.mpr hNX
  have hXn' : (X : ℝ) ≤ n := Nat.cast_le.mpr hXn
  have hnH' : (n : ℝ) ≤ (X : ℝ) + packetBlockLength N := by exact_mod_cast hnH
  have hdiff : (n : ℝ) - X ≤ (packetBlockLength N : ℝ) := by linarith only [hnH']
  unfold movingSkirtNear
  calc
    _ ≤ (Q : ℝ)/(q : ℝ)*(5/6:ℝ)*((n : ℝ)-X)*x^(-(11/6:ℝ)) :=
      (GoldbachRadiusMotion.near_radius_drop (Nat.cast_nonneg Q) hq hx hNX' hXn').2
    _ ≤ (Q : ℝ)/(q : ℝ)*(packetBlockLength N : ℝ)*x^(-(11/6:ℝ)) := by
      have hm : (5/6:ℝ)*((n : ℝ)-X) ≤ (packetBlockLength N : ℝ) :=
        (mul_le_of_le_one_left (sub_nonneg.mpr hXn') (by norm_num)).trans hdiff
      rw [mul_assoc ((Q : ℝ)/(q : ℝ)) (5/6:ℝ)]
      gcongr
    _ = (Q : ℝ)*(packetBlockLength N : ℝ)*x^(-(11/6:ℝ))/(q : ℝ) := by ring
    _ ≤ (Q : ℝ)*(packetBlockLength N : ℝ)*x^(-(11/6:ℝ))/x^(1/12:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hqD.le
    _ = _ := by
      change _ = (Q : ℝ)*(packetBlockLength N : ℝ)*x^(-(23/12:ℝ))
      rw [mul_div_assoc, ← Real.rpow_sub hx]
      congr 1
      norm_num

/-- The high-denominator moving outer collars are negligible on any one
block. The separated sampling budget is O(N^(59/60) log(N)^4). -/
theorem eventually_largeMovingOuter_energy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ, N ≤ X → X ≤ n → n ≤ 2*N →
      n ≤ X + packetBlockLength N →
      primeMaskEnergy N (movingOuterRestricted (fun q => ⌊(N : ℝ)^(1/12:ℝ)⌋₊ < q)
        (movingSkirtCutoff X) X n) ≤ ε * (N : ℝ) := by
  let C : ℝ := 9/(Real.log 2)^2
  have hC : 0 < C := div_pos (by norm_num) (sq_pos_of_pos (Real.log_pos (by norm_num)))
  let δ : ℝ := min (ε/(256*C)) (1/(4*C))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hCap := ((tendsto_rpow_atTop (y := (1/3:ℝ)) (by norm_num)).comp hCast).eventually_ge_atTop (2:ℝ)
  have hSmall := hCast.eventually ((isLittleO_log_rpow_rpow_atTop
    (s := (1/60:ℝ)) 4 (by norm_num)).bound hδ)
  filter_upwards [eventually_ge_atTop (1:ℕ), hLog, hCap, hSmall]
    with N hN hL hCap hSm
  intro X n hNX hXn hnN hnH
  let x := (N : ℝ)
  let L := Real.log x
  let Q := movingSkirtCutoff X
  let r := C*L^2*x^(-(61/60:ℝ))
  have hNpos : 0 < N := hN
  have hXpos : 0 < X := hNpos.trans_le hNX
  have hx1 : 1 ≤ x := by
    change 1 ≤ (N : ℝ)
    exact_mod_cast hN
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hXR : (0:ℝ) < X := Nat.cast_pos.mpr hXpos
  have hNX' : x ≤ (X : ℝ) := Nat.cast_le.mpr hNX
  change 1 ≤ L at hL
  change (2 : ℝ) ≤ x^(1/3:ℝ) at hCap
  have hU : 2 ≤ movingSkirtCap X := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact hCap.trans (Real.rpow_le_rpow hx.le hNX' (by norm_num))
  have hQ : (Q : ℝ) ≤ C*L^2 := by
    simpa only [Q, movingSkirtCutoff, Nat.cast_pow, C, L, x] using
      binary_cutoff_le_log_sq hL (hXn.trans hnN)
  have hH : (packetBlockLength N : ℝ) ≤ x^(9/10:ℝ) := Nat.floor_le (by positivity)
  change ‖L^(4:ℝ)‖ ≤ δ * ‖x^(1/60:ℝ)‖ at hSm
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ L^4), abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hSm
  have hPowSmall : L^4*x^(-(1/60:ℝ)) ≤ δ := by
    calc
      _ ≤ (δ*x^(1/60:ℝ))*x^(-(1/60:ℝ)) :=
        mul_le_mul_of_nonneg_right hSm (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
  have hRadPower : x^(-(61/60:ℝ))*x = x^(-(1/60:ℝ)) := by
    calc
      _ = x^(-(61/60:ℝ))*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; norm_num
  have hBudget : r*x*L^2 ≤ C*δ := by
    calc
      _ = C*(L^4*(x^(-(61/60:ℝ))*x)) := by dsimp only [r]; ring
      _ = C*(L^4*x^(-(1/60:ℝ))) := by rw [hRadPower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowSmall hC.le
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hQuarter : C*δ ≤ 1/4 := by
    calc
      _ ≤ C*(1/(4*C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp [hC.ne']
  have hr4 : r ≤ 1/4 := by
    have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
    calc
      _ ≤ r*x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hr
      _ ≤ r*x*L^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ r*x)
      _ ≤ C*δ := hBudget
      _ ≤ _ := hQuarter
  have hv : (Q : ℝ)*(X : ℝ)^(-(5/6:ℝ)) ≤ 1/(4*(movingSkirtCap X : ℝ)^2) := by
    have hu : (0:ℝ) < movingSkirtCap X := Nat.cast_pos.mpr (by omega)
    apply (le_div_iff₀ (by positivity)).mpr
    have hU2 := moving_outer_cap_sq_le X
    have hXE : (X : ℝ)^(-(5/6:ℝ))*(X : ℝ)^(2/3:ℝ) = (X : ℝ)^(-(1/6:ℝ)) := by
      rw [← Real.rpow_add hXR]
      congr 1
      norm_num
    have hLogPower : L^2*x^(-(1/6:ℝ)) ≤ δ := by
      apply le_trans _ hPowSmall
      exact mul_le_mul (pow_le_pow_right₀ hL (by decide))
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity) (by positivity)
    calc
      _ ≤ ((Q : ℝ)*(X : ℝ)^(-(5/6:ℝ)))*(4*(X : ℝ)^(2/3:ℝ)) := by gcongr
      _ = 4*(Q : ℝ)*(X : ℝ)^(-(1/6:ℝ)) := by
        rw [← hXE]
        ring
      _ ≤ 4*(C*L^2)*x^(-(1/6:ℝ)) := by
        have hNeg := Real.rpow_le_rpow_of_nonpos hx hNX' (by norm_num : -(1/6:ℝ) ≤ 0)
        gcongr
      _ = (4*C)*(L^2*x^(-(1/6:ℝ))) := by ring
      _ ≤ (4*C)*δ := mul_le_mul_of_nonneg_left hLogPower (by positivity)
      _ ≤ _ := by linarith only [hQuarter]
  have hWidth (q : ℕ) (hq : ⌊(N : ℝ)^(1/12:ℝ)⌋₊ < q) :
      movingSkirtNear Q X q - movingSkirtNear Q n q ≤ r := by
    calc
      _ ≤ (Q : ℝ)*(packetBlockLength N : ℝ)*x^(-(23/12:ℝ)) :=
        high_outer_radius_drop_le hNpos hNX hXn hnH hq
      _ ≤ (C*L^2)*x^(9/10:ℝ)*x^(-(23/12:ℝ)) := by gcongr
      _ = _ := by
        dsimp only [r]
        rw [mul_assoc, ← Real.rpow_add hx]
        congr 1
        norm_num
  have hε' : 256*(C*δ) ≤ ε := by
    calc
      _ ≤ 256*(C*(ε/(256*C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le) (by norm_num)
      _ = _ := by field_simp [hC.ne']
  calc
    _ ≤ 256*r*x^2*L^2 := movingOuterRestricted_energy_le hNpos hXpos (hXn.trans hnN)
      (movingSkirtCutoff_pos X) hU _ hv hr hr4 (fun q hq _ => hWidth q hq)
    _ = (256*(r*x*L^2))*x := by ring
    _ ≤ (256*(C*δ))*x := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hε' hx.le

end GoldbachNearSkirt

end Goldbach5eaLargeMovingOuter

section Goldbach5eaMotionResult

open Filter MeasureTheory Finset GoldbachGridConvolution

namespace GoldbachNearSkirt

theorem eventually_frozen_symmDiff_energy_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X n : ℕ,
      N ≤ X → X ≤ n → n ≤ 2*N → n-X ≤ packetBlockLength N →
      movingSkirtCutoff X = movingSkirtCutoff n →
      primeMaskEnergy N ((frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n)) ≤
        ε*(N : ℝ) := by
  have hε4 : 0 < ε/4 := by positivity
  filter_upwards [eventually_moving_frozenSkirt_symmDiff_cover,
    eventually_movingInnerCollars_energy_le hε4,
    eventually_movingCapTubes_energy_le hε4,
    eventually_small_movingOuter_energy_le hε4,
    eventually_largeMovingOuter_energy_le hε4] with N hCover hInner hCap hSmall hLarge
  intro X n hNX hXn hnN hstep hQ
  let Q := movingSkirtCutoff X
  let D := ⌊(N : ℝ)^(1/12:ℝ)⌋₊
  let A := (frozenSkirt n \ frozenSkirt X) ∪ (frozenSkirt X \ frozenSkirt n)
  let I := movingInnerCollars Q X n
  let O := movingOuterCollars Q X n
  let C := movingCapTubes Q X n
  let L := movingOuterRestricted (fun q => q ≤ D) Q X n
  let R := movingOuterRestricted (fun q => D < q) Q X n
  have hmₙ := measurable_frozenSkirt n
  have hmₓ := measurable_frozenSkirt X
  have hmA : MeasurableSet A := (hmₙ.diff hmₓ).union (hmₓ.diff hmₙ)
  have hmI : MeasurableSet I := measurable_movingInnerCollars .. 
  have hmO : MeasurableSet O := measurable_movingOuterCollars ..
  have hmC : MeasurableSet C := measurable_movingCapTubes ..
  have hmL : MeasurableSet L := measurable_movingOuterRestricted ..
  have hmR : MeasurableSet R := measurable_movingOuterRestricted ..
  have hOA : O ⊆ L ∪ R := by
    exact (movingOuterCollars_eq_restricted_union Q X n D).subset
  have hAll := primeMaskEnergy_le_union (N := N) hmA (hmI.union hmO) hmC
    (hCover X n hNX hXn hnN hQ)
  have hIO := primeMaskEnergy_le_union (N := N) (hmI.union hmO) hmI hmO (Set.Subset.rfl)
  have hLR := primeMaskEnergy_le_union (N := N) hmO hmL hmR hOA
  have hi : primeMaskEnergy N I ≤ (ε/4)*(N : ℝ) := hInner X n hNX hXn hnN hstep
  have hl : primeMaskEnergy N L ≤ (ε/4)*(N : ℝ) := hSmall X n hNX hXn hnN hstep
  have hr : primeMaskEnergy N R ≤ (ε/4)*(N : ℝ) := hLarge X n hNX hXn hnN (by omega)
  have hc : primeMaskEnergy N C ≤ (ε/4)*(N : ℝ) := by
    have h := hCap X n hNX hXn hnN
    change (∫ t in (0:ℝ)..1,C.indicator
      (fun x => ‖exponentialSum (range (N+1)) gridPrimeWeight x‖^2) t) ≤ (ε/4)*(N : ℝ) at h
    simpa only [primeMaskEnergy, frozenWave, ← exponentialSum_prime_eq_coefficientWave N] using h
  change primeMaskEnergy N A ≤ _
  linarith only [hAll,hIO,hLR,hi,hl,hr,hc]

theorem refutes_frozen_near_skirt : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x4 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x7 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x4 x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ (↑(x8 x11) : ℝ) / ((↑x13 : ℝ) * (↑x11 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x10 x12 \ x9 x12) \ (x11 x12 \ x5 x12); have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → |(∫ (x20 : ℝ) in (0 : ℝ)..(1 : ℝ), (x12 x17 ∩ x13 x17).indicator (x6 x17) x20).re| ≤ x14 * (↑x17 : ℝ)) :=
  frozen_near_exact_of_motion eventually_frozen_symmDiff_energy_le

end GoldbachNearSkirt

end Goldbach5eaMotionResult

/- The frozen proposition is the first premise of the project cut Cutfdfa1293b57603c4da6bfd99.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9ed9c822035ad49ca0111e484483a52868afcb36/lean/Conjectures/Cuts/Cutfdfa1293b57603c4da6bfd99.lean -/

theorem Conjectures.Cuts.Refutedc1688472446b3e54b1bbea3 : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x4 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x7 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x4 x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ (↑(x8 x11) : ℝ) / ((↑x13 : ℝ) * (↑x11 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x10 x12 \ x9 x12) \ (x11 x12 \ x5 x12); have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → |(∫ (x20 : ℝ) in (0 : ℝ)..(1 : ℝ), (x12 x17 ∩ x13 x17).indicator (x6 x17) x20).re| ≤ x14 * (↑x17 : ℝ)) :=
  GoldbachNearSkirt.refutes_frozen_near_skirt

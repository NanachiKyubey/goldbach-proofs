import GoldbachBridge.TargetFrequencies
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Divisors

namespace GoldbachBridge.RoughReflection

/-- A labelled pair of primitive frequencies before arithmetic factorizations are attached. -/
@[ext] structure DefectPoint where
  U : ℕ
  V : ℕ
  i : ℤ
  j : ℤ
  deriving DecidableEq

/-- Conditions needed to count a fiber of the two integer lifts. Extra masks can
be imposed by taking any finite subset of this fiber. -/
structure DefectPoint.InFiber (z : DefectPoint) (r s d t v : ℤ) : Prop where
  i_range : 0 ≤ z.i ∧ z.i < z.U
  j_range : 0 ≤ z.j ∧ z.j < z.V
  left_unit : IsCoprime (z.U : ℤ) (r * z.V)
  right_unit : IsCoprime (z.V : ℤ) (s * z.U)
  lifts : ∃ a k : ℤ, targetLift z.U z.V z.i z.j d a = v ∧
                         slopeLift z.U z.V z.i z.j r s k = t

/-- At fixed denominators a lifted cofactor frequency recovers both reduced numerators. -/
theorem slope_numerators_unique {U V r s i j i' j' k k' : ℤ}
    (hU : IsCoprime U (r * V)) (hV : IsCoprime V (s * U))
    (hi : 0 ≤ i ∧ i < U) (hi' : 0 ≤ i' ∧ i' < U)
    (hj : 0 ≤ j ∧ j < V) (hj' : 0 ≤ j' ∧ j' < V)
    (h : slopeLift U V i j r s k = slopeLift U V i' j' r s k') :
    i = i' ∧ j = j' := by
  unfold slopeLift at h
  have h₁ : U ∣ (r * V) * (i - i') :=
    ⟨(k - k') * V - s * (j - j'), by linear_combination h⟩
  have h₂ : V ∣ (s * U) * (j - j') :=
    ⟨(k - k') * U - r * (i - i'), by linear_combination h⟩
  have ei := small_multiple_zero (v := U) (by omega) (hU.dvd_of_dvd_mul_left h₁)
    (by rw [abs_lt]; omega)
  have ej := small_multiple_zero (v := V) (by omega) (hV.dvd_of_dvd_mul_left h₂)
    (by rw [abs_lt]; omega)
  omega

/-- For each fixed row, denominator and two lifts, every eligible pair injects
into a product of *positive* divisor sets. Neither shifted product may be zero. -/
theorem defect_fiber_card (S : Finset DefectPoint) (r s d t v : ℤ)
    (hS : ∀ z ∈ S, z.InFiber r s d t v)
    (h₁ : d * t - r * v ≠ 0) (h₂ : s * v - d * t ≠ 0) :
    S.card ≤ (d * t - r * v).natAbs.divisors.card *
             (s * v - d * t).natAbs.divisors.card := by
  let D := (d * t - r * v).natAbs.divisors ×ˢ (s * v - d * t).natAbs.divisors
  suffices S.card ≤ D.card by simpa [D] using this
  apply Finset.card_le_card_of_injOn (fun z : DefectPoint => (z.U, z.V))
  · intro z hz
    obtain ⟨a, k, hv, ht⟩ := (hS z hz).lifts
    obtain ⟨left, right⟩ := frequency_determinants z.U z.V z.i z.j r s d a k
    rw [hv, ht] at left right
    have hu : (z.U : ℤ) ∣ d * t - r * v := ⟨_, right⟩
    have hw : (z.V : ℤ) ∣ s * v - d * t := ⟨_, left⟩
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hu, by simpa using h₁⟩
    · exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hw, by simpa using h₂⟩
  · intro z hz w hw he
    have eU : z.U = w.U := congrArg Prod.fst he
    have eV : z.V = w.V := congrArg Prod.snd he
    have fz := hS z hz
    have fw := hS w hw
    obtain ⟨_, k, _, ht⟩ := fz.lifts
    obtain ⟨_, k', _, ht'⟩ := fw.lifts
    rw [← eU, ← eV] at ht'
    obtain ⟨ei, ej⟩ := slope_numerators_unique fz.left_unit fz.right_unit
      fz.i_range (eU ▸ fw.i_range) fz.j_range (eV ▸ fw.j_range) (ht.trans ht'.symm)
    exact DefectPoint.ext eU eV ei ej

/-- Multiplicative identities on either defect, including at nonunits. A
quotient by the corresponding character value is valid only on its unit stratum. -/
theorem character_on_defects (c : ℕ) (χ : DirichletCharacter ℂ c)
    (U V i j r s d a k : ℤ) (hc : (c : ℤ) ∣ d) :
    χ ((-leftDefect U i r s d a k : ℤ) : ZMod c) =
      χ (s : ZMod c) * χ (U : ZMod c) * χ (a : ZMod c) ∧
    χ ((rightDefect V j r s d a k : ℤ) : ZMod c) =
      χ (r : ZMod c) * χ (V : ZMod c) * χ (a : ZMod c) := by
  obtain ⟨hl, hm⟩ := defect_numerator_residues U V i j r s d a k
  have el : ((-leftDefect U i r s d a k : ℤ) : ZMod c) = ((s*U*a : ℤ) : ZMod c) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    simpa [add_comm] using hc.trans hl
  have em : ((rightDefect V j r s d a k : ℤ) : ZMod c) = ((r*V*a : ℤ) : ZMod c) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    simpa [neg_sub] using dvd_neg.mpr (hc.trans hm)
  rw [el, em]
  simp only [Int.cast_mul, map_mul, and_self]

/-- Divisors of the moving modulus divide the target lift exactly when they
divide the conductor product. The approximation is reduced. -/
theorem common_target_divisor (U V i j d a g : ℤ) (hg : g ∣ d) (ha : IsCoprime a d) :
    g ∣ targetLift U V i j d a ↔ g ∣ U * V := by
  have hs : g ∣ d * (i * V + j * U) := dvd_mul_of_dvd_left hg _
  constructor
  · intro hv
    apply (ha.symm.of_isCoprime_of_dvd_left hg).dvd_of_dvd_mul_left
    rw [show a * (U * V) = d * (i * V + j * U) - targetLift U V i j d a by
      unfold targetLift; ring]
    exact dvd_sub hs hv
  · intro h
    unfold targetLift
    simpa [mul_assoc] using dvd_sub hs (dvd_mul_of_dvd_right h a)

/-- A nonzero Fourier coefficient on the units forces the multiplicative
conductor to divide every modulus through which the additive phase factors. -/
theorem gauss_conductor_divides {d q : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (e : AddChar (ZMod d) ℂ) (hq : q ∣ d) (he : e.mulShift q = 1)
    (h : gaussSum χ e ≠ 0) : χ.conductor ∣ q :=
  χ.conductor_dvd_of_mem_conductorSet (factorsThrough_of_gaussSum_ne_zero e hq he h)

/-- The primitive factor in the normalized Gauss coefficient has squared norm
equal to its conductor, including for composite conductors. -/
theorem primitive_gauss_norm_sq {c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ c)
    (h : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (c : ℝ) := by
  have hf : ZMod.dft (χ : ZMod c → ℂ) =
      fun j : ZMod c => χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar :=
    funext h.fourierTransform_eq_inv_mul_gaussSum
  have hh := congrFun (ZMod.dft_dft (χ : ZMod c → ℂ)) (-1)
  rw [hf, ZMod.dft_mul_const, ZMod.dft_comp_neg] at hh
  simp only [neg_neg, map_one, smul_eq_mul, mul_one] at hh
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift,
    ← star_gaussSum_eq, Complex.star_def, mul_comm, Complex.mul_conj'] at hh
  exact_mod_cast hh

/-- Cross-multiplied phases before summing in the actual cofactor k. Either
one-sided phase has an error proportional to the same small target lift. -/
theorem one_sided_phase_numerators (U V i j r s d a k₀ n k : ℤ) :
    let A := d * (n * (i*V + j*U) - k * slopeLift U V i j r s k₀)
    A = n*a*U*V + k*V*leftDefect U i r s d a k₀ + (n-s*k)*targetLift U V i j d a ∧
    A = n*a*U*V - k*U*rightDefect V j r s d a k₀ + (n-r*k)*targetLift U V i j d a := by
  dsimp [slopeLift, targetLift, leftDefect, rightDefect]
  constructor <;> ring

theorem phase_error_exponent {ρ : ℝ} (h : ρ ≤ 333/1000) :
    3*ρ + 2/10000 ≤ 1249/1250 := by linarith

/-- At fixed denominators and approximation modulus, the determinant of two
pairs of lifts is a multiple of UV. In a thin enough box the pairs are collinear. -/
theorem common_modulus_lift_ray (U V r s d i j a k i' j' a' k' : ℤ)
    (hM : 0 < U*V) :
    let t := slopeLift U V i j r s k
    let v := targetLift U V i j d a
    let t' := slopeLift U V i' j' r s k'
    let v' := targetLift U V i' j' d a'
    |t*v' - t'*v| < U*V → t*v' = t'*v := by
  intro t v t' v' h
  apply sub_eq_zero.mp
  apply small_multiple_zero hM _ h
  refine ⟨d * ((r-s)*(i*j'-i'*j) - k*(i'*V+j'*U) + k'*(i*V+j*U))
          - a'*t + a*t', ?_⟩
  dsimp [t, v, t', v', targetLift, slopeLift]
  ring

theorem sparse_character_exponent {ρ : ℝ} (h : ρ ≤ 333/1000) :
    (1 + 3*ρ + 1/10000)/2 ≤ 1 - 9/20000 := by linarith

end GoldbachBridge.RoughReflection

import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
import Conjectures.Cuts.Taskdda5bdac590d63962e81a07e
import Conjectures.Cuts.Taske04b04ca28b734601de5fc10

namespace GoldbachCubicSample
open Finset Polynomial

private def fourEntries (z : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → ℕ :=
  ![z.1.1,z.1.2,z.2.1,z.2.2]

private theorem fourEntries_injective : Function.Injective fourEntries := by
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨p,q⟩,r,s⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [fourEntries] at h0 h1 h2 h3
  simp [h0,h1,h2,h3]

theorem eighth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ A ⊆ Icc 1 X,
    (∫ x in (0:ℝ)..1,
      ‖WeycherDiagonalMoment.charSum A (fun t : ℕ => (6:ℤ)*(t:ℤ)^3+4) x‖^8)
      ≤ C*(X:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  classical
  let P : Polynomial ℤ := Polynomial.X^3
  have hp : 3 ≤ P.natDegree := by simp [P]
  obtain ⟨C,hC,hcount⟩ := Taskdda5bdAux.main P hp (1+ε) (by linarith)
  refine ⟨C,hC,?_⟩
  intro X hX A hA
  apply le_trans _ (hcount X hX A hA)
  rw [WeycherDiagonalMoment.eighth_as_collisions]
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn
    (fun z : ((ℕ×ℕ)×(ℕ×ℕ)) × ((ℕ×ℕ)×(ℕ×ℕ)) => (fourEntries z.1, fourEntries z.2)) ?_ ?_
  · rintro ⟨z,w⟩ hz
    obtain ⟨hzw,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hw⟩ := mem_product.mp hzw
    have hmem (v : (ℕ×ℕ)×(ℕ×ℕ)) (hv : v ∈ (A ×ˢ A) ×ˢ (A ×ˢ A)) :
        fourEntries v ∈ Fintype.piFinset (fun _ : Fin 4 => A) := by
      rcases v with ⟨⟨a,b⟩,c,d⟩
      simp only [mem_product] at hv
      apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact hv.1.1
      · exact hv.1.2
      · exact hv.2.1
      · exact hv.2.2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hmem z hz,hmem w hw⟩,?_⟩
    simp only [P,eval_pow,eval_X,Fin.sum_univ_four]
    change (z.1.1:ℤ)^3 + (z.1.2:ℤ)^3 + (z.2.1:ℤ)^3 + (z.2.2:ℤ)^3 =
      (w.1.1:ℤ)^3 + (w.1.2:ℤ)^3 + (w.2.1:ℤ)^3 + (w.2.2:ℤ)^3
    dsimp only at he
    linarith only [he]
  · rintro ⟨z,w⟩ _ ⟨z',w'⟩ _ heq
    exact Prod.ext (fourEntries_injective (congrArg Prod.fst heq))
      (fourEntries_injective (congrArg Prod.snd heq))

theorem eighth_moment_ambient (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ A ⊆ Icc 1 X,
    (∫ x in (0:ℝ)..1,
      ‖WeycherDiagonalMoment.charSum A (fun t : ℕ => (6:ℤ)*(t:ℤ)^3+4) x‖^8)
      ≤ C*(X:ℝ)^(5+ε) := by
  obtain ⟨C,hC,h⟩ := eighth_moment ε hε
  refine ⟨C,hC,?_⟩
  intro X hX A hA
  have hcard : (A.card:ℝ) ≤ (X:ℝ) := by
    exact_mod_cast (Finset.card_le_card hA).trans (by simp)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  calc
    _ ≤ C*(X:ℝ)^(1+ε)*(A.card:ℝ)^4 := h X hX A hA
    _ ≤ C*(X:ℝ)^(1+ε)*(X:ℝ)^4 := by gcongr
    _ = C*(X:ℝ)^(5+ε) := by
      rw [mul_assoc,← Real.rpow_natCast (X:ℝ) 4,←Real.rpow_add hx]
      congr 2
      push_cast
      ring

end GoldbachCubicSample

open Finset MeasureTheory
namespace GoldbachCubicHolder

private theorem continuous_cauchy {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ x in (0 : ℝ)..1, a x * b x)^2 ≤
      (∫ x in (0 : ℝ)..1, a x^2) * (∫ x in (0 : ℝ)..1, b x^2) := by
  let U := ∫ x in (0 : ℝ)..1, a x^2
  let V := ∫ x in (0 : ℝ)..1, b x^2
  let J := ∫ x in (0 : ℝ)..1, a x*b x
  have hquad (s : ℝ) : 0 ≤ U*(s*s) + (2*J)*s + V := by
    have hn : 0 ≤ ∫ x in (0 : ℝ)..1, (s*s) * a x^2 + (2*s) * (a x * b x) + b x^2 := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x _
      nlinarith only [sq_nonneg (s*a x+b x)]
    have h₁ : Continuous (fun x => (s*s)*a x^2) := continuous_const.mul (ha.pow 2)
    have h₂ : Continuous (fun x => (2*s)*(a x*b x)) := continuous_const.mul (ha.mul hb)
    have h₃ : Continuous (fun x => b x^2) := hb.pow 2
    rw [intervalIntegral.integral_add (f := fun x => (s*s)*a x^2+(2*s)*(a x*b x))
      (g := fun x => b x^2) ((h₁.add h₂).intervalIntegrable ..) (h₃.intervalIntegrable ..),
      intervalIntegral.integral_add (f := fun x => (s*s)*a x^2) (g := fun x => (2*s)*(a x*b x))
        (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    change 0 ≤ (s*s)*U+(2*s)*J+V at hn
    linarith only [hn]
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  change J^2 ≤ U*V
  nlinarith only [hdisc]

/-- Three Cauchy–Schwarz steps leave one eighth moment of the sampling kernel. -/
theorem eighth_holder {f g k : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M) :
    (∫ x in (0 : ℝ)..1, f x*g x*k x)^8 ≤
    M^2*(∫ x in (0 : ℝ)..1, f x^2)^3*(∫ x in (0 : ℝ)..1, g x^2)^4*
      (∫ x in (0 : ℝ)..1, k x^8) := by
  let F := ∫ x in (0 : ℝ)..1, f x^2
  let G := ∫ x in (0 : ℝ)..1, g x^2
  let K := ∫ x in (0 : ℝ)..1, k x^8
  let J := ∫ x in (0 : ℝ)..1, f x*g x*k x
  let P := ∫ x in (0 : ℝ)..1, (f x*k x)^2
  let Q := ∫ x in (0 : ℝ)..1, (f x*k x^2)^2
  let R := ∫ x in (0 : ℝ)..1, f x^4
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg zero_le_one fun x _ => by positivity
  have hR : R ≤ M^2*F := by
    dsimp [R,F]; rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ((hf.pow 4).intervalIntegrable ..)
      ((continuous_const.mul (hf.pow 2)).intervalIntegrable ..)
    intro x hx
    calc
      f x^4 = f x^2*f x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf0 x) (hM x hx) 2) (sq_nonneg _)
  have h1 : J^2 ≤ G*P := by
    have eq (x : ℝ) : f x*g x*k x = g x*(f x*k x) := by ring
    simpa only [J,G,P,Pi.mul_apply,eq] using continuous_cauchy hg (hf.mul hk)
  have h2 : P^2 ≤ F*Q := by
    have eq (x : ℝ) : (f x*k x)^2 = f x*(f x*k x^2) := by ring
    simpa only [P,F,Q,Pi.mul_apply,Pi.pow_apply,eq] using continuous_cauchy hf (hf.mul (hk.pow 2))
  have h3 : Q^2 ≤ R*K := by
    have eq (x : ℝ) : (f x*k x^2)^2 = f x^2*k x^4 := by ring
    have eq2 (x : ℝ) : (f x^2)^2 = f x^4 := by ring
    have eq3 (x : ℝ) : (k x^4)^2 = k x^8 := by ring
    simpa only [Q,R,K,Pi.pow_apply,eq,eq2,eq3] using continuous_cauchy (hf.pow 2) (hk.pow 4)
  change J^8 ≤ M^2*F^3*G^4*K
  calc
    J^8 = (J^2)^4 := by ring
    _ ≤ (G*P)^4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ = G^4*(P^2)^2 := by ring
    _ ≤ G^4*(F*Q)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h2 2) (by positivity)
    _ = G^4*F^2*Q^2 := by ring
    _ ≤ G^4*F^2*((M^2*F)*K) := mul_le_mul_of_nonneg_left
      (h3.trans (mul_le_mul_of_nonneg_right hR hK)) (by positivity)
    _ = _ := by ring

end GoldbachCubicHolder

namespace CubicChen
open Finset MeasureTheory ChenSquareSample WeycherDiagonalMoment

private abbrev cubicFrequency (t : ℕ) : ℤ := 6 * (t : ℤ)^3 + 4

private theorem continuous_mode (k : ℤ) : Continuous (WeycherDiagonalMoment.mode k) := by
  unfold WeycherDiagonalMoment.mode
  fun_prop

private theorem prime_as_modes (S : Finset ℕ) (u : ℕ → ℝ) (x : ℝ) :
    primeSum S u x = ∑ a ∈ S, (u a : ℂ) * WeycherDiagonalMoment.mode (-(a:ℤ)) x := by
  change (∑ a ∈ S, (u a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a:ℤ) : ℤ) : ℝ)*x)) = _
  apply sum_congr rfl
  intro a _
  congr 1
  unfold GoldbachTripleMomentCharacter.E WeycherDiagonalMoment.mode
  congr 1
  push_cast
  ring

private theorem continuous_prime (S : Finset ℕ) (u : ℕ → ℝ) : Continuous (primeSum S u) := by
  simp_rw [funext (prime_as_modes S u)]
  exact continuous_finsetSum S fun a _ => continuous_const.mul (continuous_mode _)

private theorem cubic_coefficient (S : Finset ℕ) (u w : ℕ → ℝ) (t : ℕ) :
    (∫ x in (0:ℝ)..1,
      (primeSum S u x * primeSum S w x * WeycherDiagonalMoment.mode (cubicFrequency t) x).re) =
      ∑ a ∈ S, ∑ b ∈ S, if a+b = 6*t^3+4 then u a*w b else 0 := by
  let k (a b : ℕ) : ℤ := -(a:ℤ) + -(b:ℤ) + cubicFrequency t
  let term (a b : ℕ) (x : ℝ) : ℝ :=
    (((u a*w b : ℝ):ℂ) * WeycherDiagonalMoment.mode (k a b) x).re
  have hc (a b : ℕ) : Continuous (fun x => ((u a*w b : ℝ):ℂ) * WeycherDiagonalMoment.mode (k a b) x) :=
    continuous_const.mul (continuous_mode (k a b))
  have hreal (a b : ℕ) : Continuous (term a b) := Complex.continuous_re.comp (hc a b)
  have hterm (a b : ℕ) : (∫ x in (0:ℝ)..1, term a b x) =
      if a+b = 6*t^3+4 then u a*w b else 0 := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm ((hc a b).intervalIntegrable
      (μ := volume) (a := (0:ℝ)) (b := 1))
    change (∫ x in (0:ℝ)..1, term a b x) =
      (∫ x in (0:ℝ)..1, ((u a*w b : ℝ):ℂ) * WeycherDiagonalMoment.mode (k a b) x).re at hre
    rw [hre, intervalIntegral.integral_const_mul, WeycherDiagonalMoment.mode_mean]
    have iff' : k a b = 0 ↔ a+b=6*t^3+4 := by
      dsimp [k,cubicFrequency]; zify; omega
    by_cases h : k a b = 0
    · simp only [if_pos h, if_pos (iff'.mp h), mul_one, Complex.ofReal_re]
    · simp only [if_neg h, if_neg (fun h' => h (iff'.mpr h')), mul_zero, Complex.zero_re]
  have hp (x : ℝ) : (primeSum S u x * primeSum S w x *
      WeycherDiagonalMoment.mode (cubicFrequency t) x).re = ∑ a ∈ S, ∑ b ∈ S, term a b x := by
    rw [prime_as_modes,prime_as_modes,sum_mul,sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro b _
    have phase_eq := WeycherDiagonalMoment.mode_mul (-(a:ℤ) + -(b:ℤ)) (cubicFrequency t) x
    have phase_pair := WeycherDiagonalMoment.mode_mul (-(a:ℤ)) (-(b:ℤ)) x
    unfold term k
    rw [← phase_eq, ← phase_pair, Complex.ofReal_mul]
    apply congrArg Complex.re
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    (continuous_finsetSum S (fun b _ => hreal a b)).intervalIntegrable ..)]
  apply sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun b _ => (hreal a b).intervalIntegrable ..)]
  exact sum_congr rfl fun b _ => hterm a b

private theorem detect_negative {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (A : Finset ℕ) {H : ℝ} (hdet : ∀ t ∈ A, H ≤ -(∫ x in (0:ℝ)..1,
      (f x*g x*WeycherDiagonalMoment.mode (cubicFrequency t) x).re)) :
    H * (A.card:ℝ) ≤ ∫ x in (0:ℝ)..1, ‖f x‖ * ‖g x‖ * ‖charSum A cubicFrequency x‖ := by
  classical
  let F (x : ℝ) := -(f x*g x)
  have hc : Continuous F := (hf.mul hg).neg
  have hk : Continuous (charSum A cubicFrequency) :=
    continuous_finsetSum A fun t _ => continuous_mode _
  have hint (t : ℕ) : IntervalIntegrable (fun x => (F x *
      WeycherDiagonalMoment.mode (cubicFrequency t) x).re) volume 0 1 :=
    (Complex.continuous_re.comp (hc.mul (continuous_mode _))).intervalIntegrable ..
  calc
    _ = ∑ _t ∈ A, H := by simp [mul_comm]
    _ ≤ ∑ t ∈ A, ∫ x in (0:ℝ)..1, (F x * WeycherDiagonalMoment.mode (cubicFrequency t) x).re := by
      apply sum_le_sum
      intro t ht
      simpa only [F,neg_mul,Complex.neg_re,intervalIntegral.integral_neg] using hdet t ht
    _ = ∫ x in (0:ℝ)..1, (F x * charSum A cubicFrequency x).re := by
      rw [← intervalIntegral.integral_finsetSum (fun t _ => hint t)]
      apply intervalIntegral.integral_congr
      intro x _
      simp [charSum,Finset.mul_sum]
    _ ≤ _ := intervalIntegral.integral_mono zero_le_one
      ((Complex.continuous_re.comp (hc.mul hk)).intervalIntegrable ..)
      (((hf.norm.mul hg.norm).mul hk.norm).intervalIntegrable ..) (fun x =>
        (Complex.re_le_norm _).trans_eq (by simp only [F,norm_neg,norm_mul,Pi.mul_apply]))

end CubicChen

namespace CubicChen
open Finset MeasureTheory ChenSquareSample WeycherDiagonalMoment

/-- Sparse, sign-coherent large convolution coefficients at the cubic sampling points. -/
theorem cubic_correlation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ A ⊆ Icc 1 X,
      ∀ (S : Finset ℕ) (u w : ℕ → ℝ) (M H : ℝ), 0 < H →
      (∀ x ∈ Set.Icc (0:ℝ) 1, ‖primeSum S u x‖ ≤ M) →
      (∀ t ∈ A, H ≤ -(∑ a ∈ S, ∑ b ∈ S, if a+b=6*t^3+4 then u a*w b else 0)) →
      H^8*(A.card:ℝ)^8 ≤ C*(X:ℝ)^(5+ε)*M^2*(∑ a ∈ S, u a^2)^3*(∑ a ∈ S, w a^2)^4 := by
  obtain ⟨C,hC,hK⟩ := GoldbachCubicSample.eighth_moment_ambient ε hε
  refine ⟨C,hC,?_⟩
  intro X hX A hA S u w M H hH hM hdet
  let f := primeSum S u
  let g := primeSum S w
  let k := charSum A cubicFrequency
  have hf : Continuous f := continuous_prime S u
  have hg : Continuous g := continuous_prime S w
  have hk : Continuous k := continuous_finsetSum A fun t _ => continuous_mode _
  have h₁ := detect_negative hf hg A (fun t ht => (hdet t ht).trans_eq
    (congrArg Neg.neg (cubic_coefficient S u w t).symm))
  have h₂ := GoldbachCubicHolder.eighth_holder hf.norm hg.norm hk.norm
    (fun x => norm_nonneg _) hM
  have h₃ : (∫ x in (0:ℝ)..1, ‖k x‖^8) ≤ C*(X:ℝ)^(5+ε) := hK X hX A hA
  have hE₁ : (∫ x in (0:ℝ)..1, ‖f x‖^2) = ∑ a ∈ S, u a^2 := prime_sum_energy ..
  have hE₂ : (∫ x in (0:ℝ)..1, ‖g x‖^2) = ∑ a ∈ S, w a^2 := prime_sum_energy ..
  calc
    _ = (H * (A.card:ℝ))^8 := (mul_pow ..).symm
    _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg hH.le (Nat.cast_nonneg _)) h₁ 8).trans h₂
    _ = M^2 * (∑ a ∈ S, u a^2)^3 * (∑ a ∈ S, w a^2)^4 *
      (∫ x in (0:ℝ)..1, ‖k x‖^8) := by rw [hE₁,hE₂]
    _ ≤ M^2 * (∑ a ∈ S, u a^2)^3 * (∑ a ∈ S, w a^2)^4 * (C*(X:ℝ)^(5+ε)) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

end CubicChen

namespace CubicChen
open Finset Filter

noncomputable def exceptionalIndices (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun t => ¬∃ p ∈ range (6 * t^3 + 4 + 1),
    ChenSquareSample.IsChen p ∧ ChenSquareSample.IsChen (6 * t^3 + 4 - p))

noncomputable def slice (X N : ℕ) : Finset ℕ :=
  (exceptionalIndices X).filter (fun t =>
    5 * (2 * N) ≤ 4 * (6 * t ^ 3 + 4) ∧ 4 * (6 * t ^ 3 + 4) ≤ 7 * (2 * N))

private theorem covering_scale {X t : ℕ} (hX : 0 < X)
    (ht : t ∈ Icc (X + X / 2 + 1) (2 * X)) :
    ∃ i ∈ Icc 6 17,
      5 * (2 * (i * X ^ 3)) ≤ 4 * (6 * t ^ 3 + 4) ∧
      4 * (6 * t ^ 3 + 4) ≤ 7 * (2 * (i * X ^ 3)) := by
  obtain ⟨htlo, hthi⟩ := mem_Icc.mp ht
  let D := X ^ 3
  let T := 6 * t ^ 3 + 4
  let i := T / (3 * D)
  have hD : 0 < D := pow_pos hX _
  have hLo : 18 * D ≤ T := by
    have h := Nat.pow_le_pow_left (by omega : 3 * X ≤ 2 * t) 3
    dsimp only [D, T]
    ring_nf at h ⊢
    omega
  have hHi : T < 54 * D := by
    have h := Nat.pow_le_pow_left hthi 3
    dsimp only [D, T] at hD ⊢
    nlinarith only [h, hD]
  have hpos : 0 < 3 * D := by omega
  have hlo : 6 ≤ i := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hhi : i < 18 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hiD : i * (3 * D) ≤ T := Nat.div_mul_le_self _ _
  have hDi : T < (i + 1) * (3 * D) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hpos
  have h6D := Nat.mul_le_mul_right D hlo
  refine ⟨i, mem_Icc.mpr ⟨hlo, by omega⟩, ?_, ?_⟩ <;>
    dsimp only [D, T] at hiD hDi h6D ⊢ <;> nlinarith only [hiD, hDi, h6D]

theorem right_half_of_slices
    (h : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 4 ∧ ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ N : ℕ, M ≤ N → N ≤ 6 * X ^ 3 + 4 → ((slice X N).card : ℝ) ≤ (X : ℝ) ^ (1-k)) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (↑{t ∈ Icc (X + X / 2 + 1) (2 * X) | 1 ≤ t ∧
        ¬∃ p ∈ range (6 * t ^ 3 + 4 + 1),
          (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime (6 * t ^ 3 + 4 - p) ∧ (6 * t ^ 3 + 4 - p + 2).primeFactorsList.length ≤ 2}.card : ℝ)
        ≤ C * (X : ℝ) ^ (1 - δ) := by
  classical
  obtain ⟨k, hk, hk', M, H⟩ := h
  obtain ⟨L, hL⟩ := eventually_atTop.mp H
  refine ⟨k, 24, hk, by linarith, by norm_num, max 1 (max L M), ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hcube : X ≤ X ^ 3 := Nat.le_self_pow (by decide) X
  let F (i : ℕ) := slice (2 * X) (i * X ^ 3)
  let B := (Icc (X + X / 2 + 1) (2 * X)).filter (fun t => 1 ≤ t ∧
    ¬∃ p ∈ range (6 * t ^ 3 + 4 + 1),
      (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
      Nat.Prime (6 * t ^ 3 + 4 - p) ∧ (6 * t ^ 3 + 4 - p + 2).primeFactorsList.length ≤ 2)
  have hcover : B ⊆ (Icc 6 17).biUnion F := by
    intro t ht
    obtain ⟨htr, htpos, hm⟩ := mem_filter.mp ht
    obtain ⟨i, hi, hl, hu⟩ := covering_scale hXpos htr
    refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨?_, hl, hu⟩⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨htpos, (mem_Icc.mp htr).2⟩,
      hm⟩
  have hF (i : ℕ) (hi : i ∈ Icc 6 17) :
      ((F i).card : ℝ) ≤ (↑(2 * X) : ℝ) ^ (1-k) := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    apply hL (2 * X) (by omega) (i * X ^ 3)
    · have hiD := Nat.mul_le_mul_right (X ^ 3) h1
      omega
    · have hiD := Nat.mul_le_mul_right (X ^ 3) h2
      ring_nf at hiD ⊢
      omega
  have hcard := (card_le_card hcover).trans (card_biUnion_le (s := Icc 6 17) (t := F))
  have hcard' : (B.card : ℝ) ≤ ∑ i ∈ Icc 6 17, ((F i).card : ℝ) := by exact_mod_cast hcard
  change (B.card : ℝ) ≤ _
  apply hcard'.trans ((sum_le_sum hF).trans _)
  rw [sum_const, nsmul_eq_mul, show (Icc 6 17).card = 12 by decide]
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
  have h2 : (2 : ℝ) ^ (1-k) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1-k ≤ 1)).trans_eq (Real.rpow_one _)
  nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg X) (1-k))]

end CubicChen

namespace CubicChen

private theorem power_budget {X N κ e C a : ℝ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hNX : N ≤ 10 * X^3)
    (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (he : e = κ/256)
    (hC : 0 < C) (habs : 10*C ≤ X^κ)
    (h : (N^(1-e))^8*a^8 ≤ C*X^(5+e)*(N^(1-κ))^2*
      (N*(N^e)^2)^3*(N*(N^e)^2)^4) : a ≤ X^(1-κ/2) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hx : 0 < X := zero_lt_one.trans_le hX
  let E := 1-2*κ+22*e
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have hE' : E ≤ 1 := by dsimp [E]; linarith
  have eqw : N*(N^e)^2=N^(1+2*e) := by
    rw [Real.rpow_add hn,Real.rpow_one,←Real.rpow_mul_natCast hn.le]
    congr 2 <;> push_cast <;> ring
  have eqp : (N^(1-κ))^2*(N^(1+2*e))^3*(N^(1+2*e))^4 = (N^(1-e))^8*N^E := by
    simp only [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    congr 1; dsimp [E]; push_cast; ring
  have hp : a^8 ≤ C*X^(5+e)*N^E := by
    apply le_of_mul_le_mul_left (a := (N^(1-e))^8) _ (by positivity)
    refine h.trans_eq ?_
    rw [eqw]
    calc
      _ = (C*X^(5+e))*((N^(1-κ))^2*(N^(1+2*e))^3*(N^(1+2*e))^4) := by ring
      _ = _ := by rw [eqp]; ring
  have hne : N^E ≤ 10*X^(3*E) := by
    apply (Real.rpow_le_rpow hn.le hNX hE).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤10) (pow_nonneg hx.le _),←Real.rpow_natCast_mul hx.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤10) hE').trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hx.le _)
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by positivity : 0 ≤ X^(1-κ/2))
  calc
    a^8 ≤ C*X^(5+e)*N^E := hp
    _ ≤ C*X^(5+e)*(10*X^(3*E)) := mul_le_mul_of_nonneg_left hne (by positivity)
    _ = 10*C*(X^(5+e)*X^(3*E)) := by ring
    _ ≤ X^κ*(X^(5+e)*X^(3*E)) := mul_le_mul_of_nonneg_right habs (by positivity)
    _ ≤ (X^(1-κ/2))^8 := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_mul_natCast hx.le]
      apply Real.rpow_le_rpow_of_exponent_le hX
      dsimp only [E]; push_cast; linarith

end CubicChen

namespace CubicChen

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open scoped BigOperators Topology

private theorem range_pair_sum {n L : ℕ} (hn : n < L) (u v : ℕ → ℝ) :
    (∑ a ∈ range L, ∑ b ∈ range L, if a+b=n then u a*v b else 0) =
      ∑ a ∈ range (n+1), u a*v (n-a) := by
  classical
  have row (a : ℕ) : (∑ b ∈ range L, if a+b=n then u a*v b else 0) =
      if a ≤ n then u a*v (n-a) else 0 := by
    by_cases ha : a ≤ n
    · have iff' (b : ℕ) : a+b=n ↔ b=n-a := by omega
      simp only [iff', ite_eq_left ha]
      simp [mem_range, show n-a < L by omega]
    · have hne (b : ℕ) : a+b ≠ n := by omega
      simp [ha,hne]
  simp_rw [row]
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_range]
  omega

private theorem square_energy (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) {H : ℝ}
    (hout : ∀ n,n∉Ioc N (2*N) → f n=0) (hin : ∀ n ∈ Ioc N (2*N),|f n|≤H) :
    (∑ n ∈ S,(f n)^2)≤(N:ℝ)*H^2 := by
  let I := Ioc N (2*N)
  let A := S.filter (·∈I)
  have he : (∑ n ∈ A,(f n)^2)=∑ n ∈ S,(f n)^2 := sum_subset (filter_subset ..)
    (fun n hn h => by rw [hout n (fun hi => h (mem_filter.mpr ⟨hn,hi⟩))]; norm_num)
  rw [←he]
  have hh := sum_le_sum (s:=A) (fun n hn => (sq_abs (f n)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hin n (mem_filter.mp hn).2) 2))
  simp only [sum_const,nsmul_eq_mul] at hh
  have hc : A.card≤N := by
    have h := card_le_card (show A⊆I from fun n hn => (mem_filter.mp hn).2)
    simpa only [I,Nat.card_Ioc,show 2*N-N=N by omega] using h
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg H))

private theorem slice_power :
    ∃ k : ℝ, 0<k ∧ k≤1/4 ∧ ∃ M : ℕ, ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, M≤N → N≤6*X^3+4 →
      ((slice X N).card:ℝ)≤(X:ℝ)^(1-k) := by
  classical
  obtain ⟨κ,hκ,hκ',hlocal⟩ := block_saving
  let e := κ/256
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp (hlocal e he)
  obtain ⟨C,hC,hcount⟩ := cubic_correlation he
  have ht := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop)
  refine ⟨κ/2,by positivity,by linarith,max M₀ 2,?_⟩
  filter_upwards [ht.eventually_ge_atTop (10*C),eventually_ge_atTop (2:ℕ)] with X hconst hX N hN hNX
  change 10*C≤(X:ℝ)^κ at hconst
  let A := slice X N
  let I := Ioc N (2*N)
  let S := range (6*X^3+5)
  have hsub : A⊆Icc 1 X := fun t h => (mem_filter.mp (mem_filter.mp h).1).1
  have hN' : 2≤N := le_trans (le_max_right ..) hN
  have hn : (1:ℝ)≤N := Nat.one_le_cast.mpr (by omega)
  have hx : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
  have hnx : (N:ℝ)≤10*(X:ℝ)^3 := by
    have hh : (N:ℝ)≤6*(X:ℝ)^3+4 := by exact_mod_cast hNX
    nlinarith only [hh,one_le_pow₀ hx (n:=3)]
  rcases A.eq_empty_or_nonempty with hempty | ⟨t, ht'⟩
  · change (A.card:ℝ)≤_; rw [hempty,card_empty,Nat.cast_zero]; positivity
  have hI : I⊆S := by
    have htX := Nat.pow_le_pow_left (mem_Icc.mp (hsub ht')).2 3
    have hb := (mem_filter.mp ht').2.1
    intro n hn'
    have h₂ := (mem_Ioc.mp hn').2
    apply mem_range.mpr; omega
  obtain ⟨ν,m,u,v,hpos,hsupp,hl,ho,hi,hF,hmain⟩ := h₀ N (le_trans (le_max_left ..) hN)
  let w := fun n => ν n+m n
  have hU := square_energy S N u (fun n hh => (ho n hh).1) (fun n hh => (hi n hh).1)
  have hW := square_energy S N w (fun n hh => (ho n hh).2) (fun n hh => (hi n hh).2)
  have hFreq : FourierBound S u ((N:ℝ)^(1-κ)) := (hF.extended hI).congr (fun n _ => by by_cases hh : n∈I; exact if_pos hh; exact (if_neg hh).trans (ho n hh).1.symm)
  have hbad (i : ℕ) (hiA : i∈A) : (N:ℝ)^(1-e) ≤
      -(∑ a ∈ S, ∑ b ∈ S, if a+b=6*i^3+4 then u a*w b else 0) := by
    have hlen : 6*i^3+4 < 6*X^3+5 := by have := Nat.pow_le_pow_left (mem_Icc.mp (hsub hiA)).2 3; omega
    have hu : ¬∃ p ∈ range (6*i^3+4+1), IsChen p ∧ IsChen (6*i^3+4-p) :=
      (mem_filter.mp (mem_filter.mp hiA).1).2
    have hz : pairValue (6*i^3+4) ν ν = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      by_contra hpair
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hpair
      exact hu ⟨p, hp, (hsupp _ ha).2, (hsupp _ hb).2⟩
    have hm := hmain _ (mem_filter.mp hiA).2.1 (mem_filter.mp hiA).2.2
      (show Nat.ModEq 6 (6*i^3+4) (0+4) from ((dvd_mul_right 6 (i^3)).modEq_zero_nat.add_right 4))
    have hp := lower_sieve_pair (6*i^3+4) ν m u v (fun n => (hpos n).1) (fun n => (hpos n).2) hl
    change pairValue (6*i^3+4) m m + pairValue (6*i^3+4) u w - pairValue (6*i^3+4) v w ≤ _ at hp
    change (N:ℝ)^(1-e)+pairValue (6*i^3+4) v w ≤ _ at hm
    rw [range_pair_sum hlen]
    change (N:ℝ)^(1-e) ≤ -pairValue (6*i^3+4) u w
    linarith only [hm,hp,hz]
  have hh := hcount X hX A hsub S u w ((N:ℝ)^(1-κ)) ((N:ℝ)^(1-e)) (by positivity) (fun x _ => hFreq x) hbad
  apply power_budget hx hn hnx hκ hκ' rfl hC hconst
  apply hh.trans
  gcongr

end CubicChen

theorem Conjectures.Cuts.Task7e4bafe6432c6ad53089379d :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | (1 : ℕ) ≤ x6 ∧ ¬∃ x7 ∈ Finset.range ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7) ∧ ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) :=
  CubicChen.right_half_of_slices CubicChen.slice_power

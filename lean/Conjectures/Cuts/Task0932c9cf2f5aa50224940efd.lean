import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen

section

open Finset MeasureTheory Complex DirichletCharacter GoldbachTwistedMellin
open scoped BigOperators Classical ComplexConjugate

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerWeight_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : (ZMod q)ˣ) :
    additiveWeight (a : ZMod q) χ =
      (gaussSum χ⁻¹ ZMod.stdAddChar / (q.totient:ℂ))*χ (a:ZMod q) := by
  rw [outerWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) : additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [outerWeight_unit,outerWeight_eq_gauss,AddChar.mulShift_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [if_pos (mem_univ r)] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [outerWeight_unit_factor, mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerWeight_sq_le_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖additiveWeight 1 χ‖^2 ≤ (χ.conductor : ℝ)/(q.totient : ℝ)^2 := by
  have hg := u9.Cn.ag4 χ⁻¹
  rw [conductor_inv] at hg
  rw [outerWeight_eq_gauss,AddChar.mulShift_one,norm_div,Complex.norm_natCast, div_pow]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)))
    (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outer_arc_character_energy {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) / q.totient * ‖f χ‖^2 := by
  rw [character_energy_identity]
  apply sum_le_sum
  intro χ _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [norm_mul,mul_pow]
  calc
    _ ≤ (q.totient : ℝ) * (‖f χ‖^2 * ((χ.conductor : ℝ) / (q.totient : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (outerWeight_sq_le_conductor χ) (sq_nonneg _)) hφ.le
    _ = _ := by field_simp [hφ.ne']

end GoldbachOuterSkirt


namespace GoldbachOuterConductor

open Finset DirichletCharacter
open scoped Classical


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem changeLevel_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitiveCharacter_sigma_changeLevel {r q : ℕ} [NeZero q] (h : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    (⟨(changeLevel h ψ).conductor, (changeLevel h ψ).primitiveCharacter⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r) = ⟨r, ψ⟩ := by
  let χ := changeLevel h ψ
  have hc : χ.conductor = r := (conductor_changeLevel ψ h).trans hp
  refine Sigma.ext hc ?_
  have hh : cast (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
        changeLevel_cast hc χ.conductor_dvd_level h χ.primitiveCharacter
      _ = χ := changeLevel_primitiveCharacter χ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter).symm.trans (heq_of_eq hh)



set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sum_by_conductor {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
  classical
  let S := q.divisors.sigma fun r => (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive)
  let tag (χ : DirichletCharacter ℂ q) : Σ r : ℕ, DirichletCharacter ℂ r :=
    ⟨χ.conductor, χ.primitiveCharacter⟩
  have hinj : Function.Injective tag := by
    let recover (x : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
      if h : x.1 ∣ q then changeLevel h x.2 else 1
    have hL : Function.LeftInverse recover tag := by
      intro χ
      dsimp only [tag, recover]
      rw [dite_eq_left χ.conductor_dvd_level, changeLevel_primitiveCharacter]
    exact hL.injective
  have hsum : (∑ x ∈ S, F x.1 x.2) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
    simp only [S, Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij (fun χ _ => tag χ) ?_ ?_ ?_ ?_
  · intro χ _
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _ ψ _ h
    exact hinj h
  · rintro ⟨r, ψ⟩ hx
    obtain ⟨hr, hp⟩ := Finset.mem_sigma.mp hx
    let h := (Nat.mem_divisors.mp hr).1
    exact ⟨changeLevel h ψ, mem_univ _,
      primitiveCharacter_sigma_changeLevel h ψ (mem_filter.mp hp).2⟩
  · intro χ _
    rfl

end GoldbachOuterConductor

namespace GoldbachOuterConductor

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def reciprocalSum (P : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 P, (k : ℝ)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem modulus_multiples_weight_le (P r : ℕ) (hr : 0 < r) :
    (∑ q ∈ (Icc 1 P).filter (fun q => r ∣ q), (r : ℝ) / q.totient) ≤
      (4 * Real.log ((P+2 : ℕ) : ℝ)) * reciprocalSum P := by
  let S := (Icc 1 P).filter (fun q => r ∣ q)
  let C := 4 * Real.log ((P+2 : ℕ) : ℝ)
  have hC : 0 ≤ C := by
    unfold C
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ P + 2)
  have hsub : S ⊆ (Icc 1 P).image (fun k => r * k) := by
    intro q hq
    obtain ⟨⟨hq0, hqP⟩, k, rfl⟩ := mem_filter.mp hq |>.imp mem_Icc.mp id
    have hk : 1 ≤ k := by
      by_contra! hh
      have : k = 0 := by omega
      simp [this] at hq0
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, (Nat.le_mul_of_pos_left k hr).trans hqP⟩, rfl⟩
  have hinj : Function.Injective (fun k : ℕ => r*k) :=
    fun _ _ h => mul_left_cancel₀ hr.ne' h
  change (∑ q ∈ S, (r:ℝ)/q.totient) ≤ C * reciprocalSum P
  calc
    _ ≤ ∑ q ∈ S, C * (((q/r : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨⟨hq0, hqP⟩, hdiv⟩ := mem_filter.mp hq |>.imp mem_Icc.mp id
      have hw := DeepThreeQuarters.totient_ratio_le_four_log q hq0
      have hlog : 4 * Real.log ((q+2 : ℕ) : ℝ) ≤ C := by
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hqP 2)) (by norm_num)
      obtain ⟨k, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left k hr]
      have hk : 0 < k := by
        by_contra! hn
        have : k = 0 := by omega
        simp [this] at hq0
      have he : (r:ℝ) / (r*k).totient = ((r*k : ℕ):ℝ) / (r*k).totient * (k:ℝ)⁻¹ := by
        push_cast
        field_simp [Nat.cast_ne_zero.mpr hk.ne']
      rw [he]
      exact mul_le_mul_of_nonneg_right (hw.trans hlog) (by positivity)
    _ ≤ ∑ q ∈ (Icc 1 P).image (fun k => r*k), C * (((q/r : ℕ) : ℝ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ = _ := by
      rw [Finset.sum_image hinj.injOn]
      simp only [reciprocalSum, Nat.mul_div_cancel_left _ hr, mul_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sum_divisor_weight_le (P : ℕ) (F : ℕ → ℝ) (hF : ∀ r, 0 ≤ F r) :
    (∑ q ∈ Icc 1 P, ∑ r ∈ q.divisors, (r : ℝ) / q.totient * F r) ≤
      ((4 * Real.log ((P+2 : ℕ) : ℝ)) * reciprocalSum P) * (∑ r ∈ Icc 1 P, F r) := by
  have hset (q : ℕ) (hq : q ∈ Icc 1 P) :
      q.divisors = (Icc 1 P).filter (fun r => r ∣ q) := by
    obtain ⟨hq0, hqP⟩ := mem_Icc.mp hq
    ext r
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq0, (Nat.le_of_dvd hq0 h.1).trans hqP⟩, h.1⟩
    · exact fun h => ⟨h.2, (show 0 < q from hq0).ne'⟩
  calc
    _ = ∑ q ∈ Icc 1 P, ∑ r ∈ Icc 1 P, if r ∣ q then (r:ℝ)/q.totient * F r else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [hset q hq, sum_filter]
    _ = ∑ r ∈ Icc 1 P, (∑ q ∈ (Icc 1 P).filter (fun q => r ∣ q), (r:ℝ)/q.totient) * F r := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [Finset.sum_mul, sum_filter]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right
        (modulus_multiples_weight_le P r (mem_Icc.mp hr).1) (hF r))

end GoldbachOuterConductor

namespace GoldbachOuterConductor

open Finset MeasureTheory
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def bandEnergy (f : ℝ → ℂ) (R : ℝ) : ℝ :=
  ∫ t in Set.Icc (-R) R, ‖f t‖ ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem bandEnergy_nonneg (f : ℝ → ℂ) (R : ℝ) : 0 ≤ bandEnergy f R :=
  integral_nonneg (fun _ => sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem bandEnergy_mono (f : ℝ → ℂ) (hf : Continuous f) {R S : ℝ} (hRS : R ≤ S) :
    bandEnergy f R ≤ bandEnergy f S :=
  setIntegral_mono_set (hf.norm.pow 2).integrableOn_Icc
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ hx => ⟨(neg_le_neg hRS).trans hx.1, hx.2.trans hRS⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitive_major_energy_le (P : ℕ) (X : ℝ) (hX : 0 < X)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (hF : ∀ r ψ, Continuous (F r ψ)) :
    (∑ q ∈ Icc 1 P, ∑ χ : DirichletCharacter ℂ q,
      (χ.conductor : ℝ)/q.totient *
        bandEnergy (F χ.conductor χ.primitiveCharacter) (P / ((q : ℝ)*X))) ≤
      ((4 * Real.log ((P+2 : ℕ) : ℝ)) * reciprocalSum P) *
        (∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          bandEnergy (F r ψ) (P / ((r : ℝ)*X))) := by
  let U (r : ℕ) := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    bandEnergy (F r ψ) (P / ((r : ℝ)*X))
  calc
    _ ≤ ∑ q ∈ Icc 1 P, ∑ χ : DirichletCharacter ℂ q,
        (χ.conductor : ℝ) / q.totient *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (P / ((χ.conductor : ℝ)*X)) := by
      apply sum_le_sum
      intro q hq
      have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      apply sum_le_sum
      intro χ _
      have hr : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
      have hrq : (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have h01 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) P) (mul_pos hr hX)
        (mul_le_mul_of_nonneg_right hrq hX.le)
      exact mul_le_mul_of_nonneg_left (bandEnergy_mono _ (hF _ _) h01) (by positivity)
    _ = ∑ q ∈ Icc 1 P, ∑ r ∈ q.divisors, (r : ℝ) / q.totient * U r := by
      apply sum_congr rfl
      intro q hq
      have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      simpa only [U, mul_sum] using
        sum_by_conductor q (fun r ψ => (r : ℝ)/q.totient * bandEnergy (F r ψ) (P / ((r : ℝ)*X)))
    _ ≤ _ := sum_divisor_weight_le P U (fun r => sum_nonneg (fun _ _ => bandEnergy_nonneg ..))

end GoldbachOuterConductor

open Complex Finset Filter MeasureTheory OAI.Ostmann dK aZ gW
open scoped BigOperators Classical Topology

namespace GoldbachRectDensity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem short_power (D M : ℝ) (hD : 1 < D) (hM : 1 < M)
    (hlo : D^(1/400:ℝ) ≤ M) (hhi : M ≤ D^(3/8:ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 403 ∧ D^(81/100:ℝ) ≤ M^k ∧ M^k ≤ D^(119/100:ℝ) := by
  have hDpos : 0 < D := by linarith
  have hMpos : 0 < M := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogM : 0 < Real.log M := Real.log_pos hM
  let t : ℝ := Real.log M / Real.log D
  have ht : 0 < t := by dsimp [t]; positivity
  have htlo : (1/400:ℝ) ≤ t := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hlo
    rw [Real.log_rpow hDpos] at h
    exact (le_div_iff₀ hlogD).mpr (by simpa [mul_comm] using h)
  have hthi : t ≤ 3/8 := by
    have h := Real.log_le_log hMpos hhi
    rw [Real.log_rpow hDpos] at h
    exact (div_le_iff₀ hlogD).mpr (by simpa [mul_comm] using h)
  let k : ℕ := ⌈(81/100:ℝ)/t⌉₊
  have hk0 : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hklo : (81/100:ℝ) ≤ (k:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hkhi : (k:ℝ)*t ≤ 119/100 := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ (81/100:ℝ)/t)) ht
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at hh
    linarith
  have hkcap : k ≤ 403 := by
    change ⌈(81/100:ℝ)/t⌉₊ ≤ 403
    apply (Nat.ceil_le).2
    rw [div_le_iff₀ ht]
    norm_num
    linarith
  have he : M^k = D^((k:ℝ)*t) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hMpos,Real.rpow_def_of_pos hDpos]
    apply congrArg Real.exp
    dsimp [t]
    field_simp [hlogD.ne'] <;> ring
  refine ⟨k,hk0,hkcap,?_,?_⟩ <;> rw [he]
  · exact Real.rpow_le_rpow_of_exponent_le hD.le hklo
  · exact Real.rpow_le_rpow_of_exponent_le hD.le hkhi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem short_cost (D N σ : ℝ) (hD : 1 ≤ D) (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 1)
    (hNlo : D^(81/100:ℝ) ≤ N) (hNhi : N ≤ D^(119/100:ℝ)) :
    N^(2-2*σ) ≤ D^((119/50:ℝ)*(1-σ)) ∧
    (σ ≤ 3/4 → D*N^(1-2*σ) ≤ D^((119/50:ℝ)*(1-σ))) ∧
    (3/4 ≤ σ → D*N^(4-6*σ) ≤ D^((119/50:ℝ)*(1-σ))) := by
  have hDpos : 0 < D := by linarith
  have hNpos : 0 < N := (Real.rpow_pos_of_pos hDpos _).trans_le hNlo
  have aux (s : ℝ) (hs : s ≤ 0) (ht : 1+(81/100:ℝ)*s ≤ (119/50:ℝ)*(1-σ)) :
      D*N^s ≤ D^((119/50:ℝ)*(1-σ)) := by
    calc
      _ ≤ D*(D^(81/100:ℝ))^s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hDpos _) hNlo hs) hDpos.le
      _ = D^(1+(81/100:ℝ)*s) := by
        rw [← Real.rpow_mul hDpos.le,Real.rpow_add hDpos,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD ht
  refine ⟨?_,fun h => aux _ (by linarith) (by linarith),fun h => aux _ (by linarith) (by linarith)⟩
  calc
    _ ≤ (D^(119/100:ℝ))^(2-2*σ) := Real.rpow_le_rpow hNpos.le hNhi (by linarith)
    _ = _ := by rw [← Real.rpow_mul hDpos.le]; congr 1; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem short_high_count (R D N S σ : ℝ) (hR : 0 ≤ R) (hD : 1 ≤ D)
    (hS : 1 ≤ S) (hσ : 3/4 ≤ σ) (hσ' : σ ≤ 1)
    (hNlo : D^(81/100:ℝ) ≤ N) (hNhi : N ≤ D^(119/100:ℝ))
    (h : R ≤ S*(N^(2-2*σ)+(N*D)^(1/3:ℝ)*N^(1-2*σ)*R^(2/3:ℝ))) :
    R ≤ 10*S^3*D^((119/50:ℝ)*(1-σ)) := by
  have hDpos : 0 < D := by linarith
  have hNpos : 0 < N := (Real.rpow_pos_of_pos hDpos _).trans_le hNlo
  obtain ⟨hfirst,_,hsecond⟩ := short_cost D N σ hD (by linarith) hσ' hNlo hNhi
  have hp := gW.aA6 R (S*N^(2-2*σ)) (S*((N*D)^(1/3:ℝ)*N^(1-2*σ)))
    hR (by positivity) (by positivity) (by nlinarith only [h])
  have hs3 : S ≤ S^3 := by simpa using pow_le_pow_right₀ hS (by decide : 1 ≤ (3:ℕ))
  calc
    _ ≤ 2*(S*N^(2-2*σ))+8*(S*((N*D)^(1/3:ℝ)*N^(1-2*σ)))^3 := hp
    _ = 2*S*N^(2-2*σ)+8*S^3*(D*N^(4-6*σ)) := by rw [mul_pow,gW.aIL N D σ hNpos hDpos.le]; ring
    _ ≤ 2*S^3*D^((119/50:ℝ)*(1-σ))+8*S^3*D^((119/50:ℝ)*(1-σ)) := by
      gcongr <;> first | exact hfirst | exact hsecond hσ
    _ = _ := by ring


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem detector_high (η:ℝ) (hη:0<η):
  ∃ε:ℝ,0<ε∧ε≤1/4∧∀C:ℝ,0<C→
   ∀ᶠ E:ℝ in atTop,
    ∀ D : ℝ, 1 < D → D^(1/2:ℝ) ≤ E → E ≤ D^(5/8:ℝ) →
    ∀{ι:Type} (R:Finset ι) (c:ι→PrimitiveComplexCharacter) (β t:ι→ℝ)
    (θ:ℝ),3/4≤θ→θ≤1→(∀i∈R,θ≤β i∧β i≤1)→
    (∀i∈R,(c i).L (f6 β t i)=0)→
    (∀i∈R,((c i).modulus:ℝ)*(1+|2*Real.pi*t i|)≤E)→
    (∀N:ℕ,1≤N→∀A:Finset ℕ,A ⊆ Ioc N (2*N)→∀a:ℕ→ℂ,
     (∑i∈R, ‖aP (c i).character A a (f6 β t i)‖^2)≤
      C*((N:ℝ)*D)^(2*ε)*(2+(Real.log (2*N+1:ℕ))^2)*
       ((N:ℝ)+((N:ℝ)*D)^(1/3:ℝ)*(R.card:ℝ)^(2/3:ℝ))*∑n∈A, ‖V6 a θ n‖^2)→
    (R.card:ℝ)≤D^((119/50:ℝ)*(1-θ)+η):=by
 let ε:ℝ:=min (1/8) (η/120)
 let δ:ℝ:=min (1/200) (η/(96*403))
 have hε:0<ε:=lt_min (by norm_num) (by positivity)
 have hε1:ε≤1/4:=(min_le_left _ _).trans (by norm_num)
 have hεη:ε≤η/120:=min_le_right _ _
 have hδ:0<δ:=lt_min (by norm_num) (by positivity)
 have hδ1:δ≤1/100:=(min_le_left _ _).trans (by norm_num)
 have hδη:96*((402:ℕ)+1:ℝ)*δ≤η:=by
  have hh:=min_le_right (1/200:ℝ) (η/(96*403))
  change δ≤η/(96*403) at hh
  norm_num at*
  linarith
 refine ⟨ε,hε,hε1,?_⟩
 intro C hC
 let B:ℝ:=1+e5 1
 have hB:1≤B:=by
  have hh:=vq 1 one_ne_zero
  dsimp [B]
  linarith
 obtain ⟨A₀,hA₀,aeO⟩:=aBG 402 B ε hB hε hε1
 let C₀:ℝ:=C*A₀
 have hC₀:0<C₀:=mul_pos hC hA₀
 have Ez:=SZ (1/100) δ (by norm_num) (by norm_num) hδ hδ1
 have hcover:=aiN (1/2+δ) δ (by linarith) hδ
 have hbudget:=ahe δ hδ
 have hlength:=agX (1/100) δ (by norm_num) (by norm_num) hδ hδ1
 have hlog:=agO ((2:ℝ)^(402+2)) (2*C₀) (η/12)
  (one_le_pow₀ (by norm_num)) (by positivity) (by positivity)
 have hten:=(tendsto_rpow_atTop (by positivity:0<η/4)).eventually (eventually_ge_atTop (10:ℝ))
 obtain ⟨Blog,hlogD⟩ := eventually_atTop.mp hlog
 obtain ⟨Bten,htenD⟩ := eventually_atTop.mp hten
 filter_upwards [eventually_gt_atTop (1:ℝ),Ez,hcover,hbudget,hlength,
   eventually_ge_atTop Blog,eventually_ge_atTop Bten]
  with E hE Ez hcover hbudget hlength hBlog hBten
 intro D hD hDE hE57 ι R c β t θ hθ hθ1 hβ hz hq hmean
 have hDpos:0<D:=by linarith
 have hEpos:0<E:=by linarith
 have hED : E ≤ D := hE57.trans (by
   simpa using Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (5/8:ℝ) ≤ 1))
 have hlog := hlogD _ (hBlog.trans hED)
 have hten := htenD _ (hBten.trans hED)
 by_cases hRe:R=∅
 ·simp only [hRe,card_empty,Nat.cast_zero]
  positivity
 have hR:R.Nonempty:=nonempty_iff_ne_empty.mpr hRe
 let K:=Nat.ceil (E^(1/100:ℝ))
 let X:=Nat.ceil (E^(1/2+δ))
 let H:=Nat.ceil (E^δ)
 let a:ℕ→ℂ:=fF K X (fun m=>jA ((m:ℝ)/E^(1/2:ℝ)))
 let b:ℝ→ℕ→ℂ:=fun v=>fF K X (f9 θ X v)
 have hK:1≤K:=(qP E (1/100) hE.le (by norm_num)).1
 have hX:0<X:=(qP E (1/2+δ) hE.le (by linarith)).1
 have hbc:∀n,Continuous (fun v=>b v n):=TQ K X hX θ
 have ha:∀n, ‖a n‖ ≤B*(n.divisors.card:ℝ):=
  ai7 K X (E^(1/2:ℝ)) (by positivity)
 have hb:∀v n, ‖b v n‖ ≤B*(n.divisors.card:ℝ):=by
  intro v n
  have hh:=Xc K X hX θ v (by linarith) n
  exact hh.trans (by simpa only [one_mul] using
   mul_le_mul_of_nonneg_right hB (show (0:ℝ)≤n.divisors.card by positivity))
 have hβ0:∀i∈R,0≤β i:=fun i hi=>(by linarith [(hβ i hi).1])
 have hdet (i:ι) (hi:i∈R):(1/2:ℝ)≤
   ‖jt (c i).character K X a (f6 β t i)‖+
   E^δ*(∫ v:ℝ, ‖jt (c i).character K X (b v) (f6 β t i)‖*Real.exp (-|v|)):=by
  have hh:=Ez (c i) θ (f6 β t i) (hz i hi) hθ
   (by simpa using (hβ i hi).1) (by simpa using (hβ i hi).2) (by simpa using hq i hi)
  exact hh
 obtain ⟨j,hj,hKM,hMU,Jk⟩:=ajx R hR c β t hβ0 K X H hcover
  a b hbc B (by linarith) hb (E^δ) (E^(-4*δ)) (by positivity) (by positivity) hbudget hdet
 let M:ℕ:=2^j*K
 have hM:1≤M:=hK.trans hKM
 have hMr:1<(M:ℝ):=by
  have hp:1<E^(1/100:ℝ):=Real.one_lt_rpow hE (by norm_num)
  have hk:=Nat.le_ceil (E^(1/100:ℝ))
  have hm:(K:ℝ)≤M:=by exact_mod_cast hKM
  exact hp.trans_le (hk.trans hm)
 have afH:D^(1/400:ℝ)≤(M:ℝ):=by
  calc
   _ ≤ (D^(1/2:ℝ))^(1/100:ℝ) := by
    rw [← Real.rpow_mul hDpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)
   _ ≤ E^(1/100:ℝ) := Real.rpow_le_rpow (by positivity) hDE (by norm_num)
   _ ≤ (K:ℝ) := Nat.le_ceil _
   _ ≤ (M:ℝ) := by exact_mod_cast hKM
 have afG:(M:ℝ)≤D^(3/8:ℝ):=by
  calc
   _ ≤ (K:ℝ)*(X:ℝ) := by exact_mod_cast hMU.le
   _ ≤ E^(3/5:ℝ) := hlength
   _ ≤ (D^(5/8:ℝ))^(3/5:ℝ) := Real.rpow_le_rpow hEpos.le hE57 (by norm_num)
   _ = _ := by rw [← Real.rpow_mul hDpos.le]; norm_num
 obtain ⟨l,hl,hlmax,hlow,hhigh⟩:=short_power D (M:ℝ) hD hMr afH afG
 let k:ℕ:=l-1
 have hkl:k+1=l:=by dsimp [k]; omega
 have hk:k≤402:=by dsimp [k]; omega
 let N:ℕ:=M^(k+1)
 have hN:1≤N:=Nat.one_le_pow _ _ hM
 have hNr:(1:ℝ)≤N:=by exact_mod_cast hN
 have hNpos:(0:ℝ)<N:=by linarith
 have hNlo:D^(81/100:ℝ)≤(N:ℝ):=by simpa only [N,Nat.cast_pow,hkl] using hlow
 have hNhi:(N:ℝ)≤D^(119/100:ℝ):=by simpa only [N,Nat.cast_pow,hkl] using hhigh
 have hND:(N:ℝ)≤D^2:=hNhi.trans (by
  have hh:=Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num:(119/100:ℝ)≤2)
  simpa using hh)
 let F:ℝ:=C₀*((N:ℝ)*D)^(2*ε)*(2+(Real.log (2^(402+2)*N+1:ℕ))^2)*
  ((N:ℝ)+((N:ℝ)*D)^(1/3:ℝ)*(R.card:ℝ)^(2/3:ℝ))*(N:ℝ)^(1+2*ε-2*θ)
 have hF:0≤F:=by dsimp [F]; positivity
 have hp (d:ℕ→ℂ) (hd:∀n∈Ioc M (2*M),‖d n‖≤B*(n.divisors.card:ℝ)):
   (∑i∈R, ‖aP (c i).character (Ioc M (2*M)) d (f6 β t i)‖^(2*(k+1)))≤F:=
  aeO D C hDpos.le hC R c t β θ hθ hmean M hM d hd k hk
 let ac:=j6 (K*X) a
 let bc:=fun v=>j6 (K*X) (b v)
 have hac:∀n,‖ac n‖≤B*(n.divisors.card:ℝ):=JQ (K*X) a B (by linarith) ha
 have hbc':∀v n,‖bc v n‖≤B*(n.divisors.card:ℝ):=
  fun v n=>JQ (K*X) (b v) B (by linarith) (hb v) n
 have hsel:=ahI R c β t hβ0 M k ac bc
  (SX (K*X) b hbc) B (by linarith) (fun n _=>hac n) hbc'
  F (E^(-4*δ)) hF (by positivity) hp Jk
 have hmoment:(R.card:ℝ)*(D^(-4*δ))^(2*(k+1))≤
   2*C₀*((N:ℝ)*D)^(2*ε)*(2+(Real.log ((2:ℝ)^(402+2)*(N:ℝ)+1))^2)*
    ((N:ℝ)+((N:ℝ)*D)^(1/3:ℝ)*(R.card:ℝ)^(2/3:ℝ))*(N:ℝ)^(1+2*ε-2*θ):=by
  calc
   _ ≤ (R.card:ℝ)*(E^(-4*δ))^(2*(k+1)) := mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by positivity)
       (Real.rpow_le_rpow_of_nonpos hEpos hED (by linarith)) _) (Nat.cast_nonneg _)
   _ ≤ 2*F := hsel
   _ = _ := by dsimp [F]; push_cast; ring
 have hnorm:=aBA (R.card:ℝ) C₀ D (N:ℝ) ε δ θ 402 (k+1) hDpos hNpos hmoment
 let S:ℝ:=max 1 (Bz C₀ D (N:ℝ) ε δ 402 (k+1))
 have hS:1≤S:=le_max_left _ _
 have a3K:S≤D^(η/4):=by
  apply max_le (Real.one_le_rpow hD.le (by positivity))
  exact ak3 C₀ D (N:ℝ) ε δ η 402 (k+1) hC₀.le hD.le hNr hND
   hε.le hεη hδ.le hδη (by omega) (hlog (N:ℝ) hNr hND)
 have ae6:(R.card:ℝ)≤S*((N:ℝ)^(2-2*θ)+((N:ℝ)*D)^(1/3:ℝ)*(N:ℝ)^(1-2*θ)*(R.card:ℝ)^(2/3:ℝ)):=
  hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
 have hcount:=short_high_count (R.card:ℝ) D (N:ℝ) S θ (Nat.cast_nonneg _) hD.le hS hθ hθ1 hNlo hNhi ae6
 calc
  _≤10*S^3*D^((119/50:ℝ)*(1-θ)):=hcount
  _≤D^(η/4)*(D^(η/4))^3*D^((119/50:ℝ)*(1-θ)):=by gcongr
  _=_:=by
   rw [← Real.rpow_mul_natCast hDpos.le]
   simp only [← Real.rpow_add hDpos]
   congr 1
   norm_num
   ring

open pU

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem detector_low (η:ℝ) (hη:0<η):
  ∃ε:ℝ,0<ε∧ε≤1/4∧∀C:ℝ,0<C→
   ∀ᶠ E:ℝ in atTop,
    ∀ D : ℝ, 1 < D → D^(1/2:ℝ) ≤ E → E ≤ D^(5/8:ℝ) →
    ∀{ι:Type} (R:Finset ι) (c:ι→PrimitiveComplexCharacter) (β t:ι→ℝ)
    (θ:ℝ),7/12≤θ→θ≤3/4→(∀i∈R,θ≤β i∧β i≤1)→
    (∀i∈R,(c i).L (f6 β t i)=0)→
    (∀i∈R,((c i).modulus:ℝ)*(1+|2*Real.pi*t i|)≤E)→
    (∀N:ℕ,1≤N→∀A:Finset ℕ,A ⊆ Icc 1 N→∀a:ℕ→ℂ,
     (∑i∈R, ‖aP (c i).character A a (f6 β t i)‖^2)≤
      C*((N:ℝ)+D)*(N:ℝ)^ε*(2+(Real.log (N+1:ℕ))^2)*∑n∈A, ‖V6 a θ n‖^2)→
    (R.card:ℝ)≤D^((119/50:ℝ)*(1-θ)+η):=by
 let ε:ℝ:=min (1/8) (η/120)
 let δ:ℝ:=min (1/200) (η/(96*403))
 have hε:0<ε:=lt_min (by norm_num) (by positivity)
 have hε1:ε≤1/4:=(min_le_left _ _).trans (by norm_num)
 have hεη:ε≤η/120:=min_le_right _ _
 have hδ:0<δ:=lt_min (by norm_num) (by positivity)
 have hδ1:δ≤1/100:=(min_le_left _ _).trans (by norm_num)
 have hδη:96*((402:ℕ)+1:ℝ)*δ≤η:=by
  have hh:=min_le_right (1/200:ℝ) (η/(96*403))
  change δ≤η/(96*403) at hh
  norm_num at*
  linarith
 refine ⟨ε,hε,hε1,?_⟩
 intro C hC
 let B:ℝ:=1+e5 1
 have hB:1≤B:=by
  have hh:=vq 1 one_ne_zero
  dsimp [B]
  linarith
 obtain ⟨A₀,hA₀,aeO⟩:=aD5 402 B ε hB hε hε1
 let C₀:ℝ:=C*A₀
 have hC₀:0<C₀:=mul_pos hC hA₀
 have Ez:=aoq.SZ (1/100) δ (by norm_num) (by norm_num) hδ hδ1
 have hcover:=aiN (1/2+δ) δ (by linarith) hδ
 have hbudget:=ahe δ hδ
 have hlength:=agX (1/100) δ (by norm_num) (by norm_num) hδ hδ1
 have hlog:=agO ((2:ℝ)^(402+2)) (2*C₀) (η/12)
  (one_le_pow₀ (by norm_num)) (by positivity) (by positivity)
 have hten:=(tendsto_rpow_atTop (by positivity:0<η/4)).eventually (eventually_ge_atTop (10:ℝ))
 obtain ⟨Blog,hlogD⟩ := eventually_atTop.mp hlog
 obtain ⟨Bten,htenD⟩ := eventually_atTop.mp hten
 filter_upwards [eventually_gt_atTop (1:ℝ),Ez,hcover,hbudget,hlength,
   eventually_ge_atTop Blog,eventually_ge_atTop Bten]
  with E hE Ez hcover hbudget hlength hBlog hBten
 intro D hD hDE hE57 ι R c β t θ hθ hθ1 hβ hz hq hmean
 have hDpos:0<D:=by linarith
 have hEpos:0<E:=by linarith
 have hED : E ≤ D := hE57.trans (by
   simpa using Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (5/8:ℝ) ≤ 1))
 have hlog := hlogD _ (hBlog.trans hED)
 have hten := htenD _ (hBten.trans hED)
 by_cases hRe:R=∅
 ·simp only [hRe,card_empty,Nat.cast_zero]
  positivity
 have hR:R.Nonempty:=nonempty_iff_ne_empty.mpr hRe
 let K:=Nat.ceil (E^(1/100:ℝ))
 let X:=Nat.ceil (E^(1/2+δ))
 let H:=Nat.ceil (E^δ)
 let a:ℕ→ℂ:=fF K X (fun m=>jA ((m:ℝ)/E^(1/2:ℝ)))
 let b:ℝ→ℕ→ℂ:=fun v=>fF K X (f9 θ X v)
 have hK:1≤K:=(qP E (1/100) hE.le (by norm_num)).1
 have hX:0<X:=(qP E (1/2+δ) hE.le (by linarith)).1
 have hbc:∀n,Continuous (fun v=>b v n):=TQ K X hX θ
 have ha:∀n, ‖a n‖ ≤B*(n.divisors.card:ℝ):=
  ai7 K X (E^(1/2:ℝ)) (by positivity)
 have hb:∀v n, ‖b v n‖ ≤B*(n.divisors.card:ℝ):=by
  intro v n
  have hh:=Xc K X hX θ v (by linarith) n
  exact hh.trans (by simpa only [one_mul] using
   mul_le_mul_of_nonneg_right hB (show (0:ℝ)≤n.divisors.card by positivity))
 have hβ0:∀i∈R,0≤β i:=fun i hi=>(by linarith [(hβ i hi).1])
 have hdet (i:ι) (hi:i∈R):(1/2:ℝ)≤
   ‖jt (c i).character K X a (f6 β t i)‖+
   E^δ*(∫ v:ℝ, ‖jt (c i).character K X (b v) (f6 β t i)‖*Real.exp (-|v|)):=by
  have hh:=Ez (c i) θ (f6 β t i) (hz i hi) hθ
   (by simpa using (hβ i hi).1) (by simpa using (hβ i hi).2) (by simpa using hq i hi)
  exact hh
 obtain ⟨j,hj,hKM,hMU,Jk⟩:=ajx R hR c β t hβ0 K X H hcover
  a b hbc B (by linarith) hb (E^δ) (E^(-4*δ)) (by positivity) (by positivity) hbudget hdet
 let M:ℕ:=2^j*K
 have hM:1≤M:=hK.trans hKM
 have hMr:1<(M:ℝ):=by
  have hp:1<E^(1/100:ℝ):=Real.one_lt_rpow hE (by norm_num)
  have hk:=Nat.le_ceil (E^(1/100:ℝ))
  have hm:(K:ℝ)≤M:=by exact_mod_cast hKM
  exact hp.trans_le (hk.trans hm)
 have afH:D^(1/400:ℝ)≤(M:ℝ):=by
  calc
   _ ≤ (D^(1/2:ℝ))^(1/100:ℝ) := by
    rw [← Real.rpow_mul hDpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)
   _ ≤ E^(1/100:ℝ) := Real.rpow_le_rpow (by positivity) hDE (by norm_num)
   _ ≤ (K:ℝ) := Nat.le_ceil _
   _ ≤ (M:ℝ) := by exact_mod_cast hKM
 have afG:(M:ℝ)≤D^(3/8:ℝ):=by
  calc
   _ ≤ (K:ℝ)*(X:ℝ) := by exact_mod_cast hMU.le
   _ ≤ E^(3/5:ℝ) := hlength
   _ ≤ (D^(5/8:ℝ))^(3/5:ℝ) := Real.rpow_le_rpow hEpos.le hE57 (by norm_num)
   _ = _ := by rw [← Real.rpow_mul hDpos.le]; norm_num
 obtain ⟨l,hl,hlmax,hlow,hhigh⟩:=short_power D (M:ℝ) hD hMr afH afG
 let k:ℕ:=l-1
 have hkl:k+1=l:=by dsimp [k]; omega
 have hk:k≤402:=by dsimp [k]; omega
 let N:ℕ:=M^(k+1)
 have hN:1≤N:=Nat.one_le_pow _ _ hM
 have hNr:(1:ℝ)≤N:=by exact_mod_cast hN
 have hNpos:(0:ℝ)<N:=by linarith
 have hNlo:D^(81/100:ℝ)≤(N:ℝ):=by simpa only [N,Nat.cast_pow,hkl] using hlow
 have hNhi:(N:ℝ)≤D^(119/100:ℝ):=by simpa only [N,Nat.cast_pow,hkl] using hhigh
 have hND:(N:ℝ)≤D^2:=hNhi.trans (by
  have hh:=Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num:(119/100:ℝ)≤2)
  simpa using hh)
 let F:ℝ:=C₀*((N:ℝ)*D)^(2*ε)*(2+(Real.log (2^(402+2)*N+1:ℕ))^2)*
  ((N:ℝ)+D)*(N:ℝ)^(1+2*ε-2*θ)
 have hF:0≤F:=by dsimp [F]; positivity
 have hp (d:ℕ→ℂ) (hd:∀n∈Ioc M (2*M),‖d n‖ ≤B*(n.divisors.card:ℝ)):
   (∑i∈R, ‖aP (c i).character (Ioc M (2*M)) d (f6 β t i)‖^(2*(k+1)))≤F:=
  aeO D C hD.le hC R c t β θ (by linarith) hmean M hM d hd k hk
 let ac:=j6 (K*X) a
 let bc:=fun v=>j6 (K*X) (b v)
 have hac:∀n,‖ac n‖ ≤B*(n.divisors.card:ℝ):=JQ (K*X) a B (by linarith) ha
 have hbc':∀v n,‖bc v n‖ ≤B*(n.divisors.card:ℝ):=
  fun v n=>JQ (K*X) (b v) B (by linarith) (hb v) n
 have hsel:=ahI R c β t hβ0 M k ac bc
  (SX (K*X) b hbc) B (by linarith) (fun n _=>hac n) hbc'
  F (E^(-4*δ)) hF (by positivity) hp Jk
 have hmoment:(R.card:ℝ)*(D^(-4*δ))^(2*(k+1))≤
   2*C₀*((N:ℝ)*D)^(2*ε)*(2+(Real.log ((2:ℝ)^(402+2)*(N:ℝ)+1))^2)*
    ((N:ℝ)+D)*(N:ℝ)^(1+2*ε-2*θ):=by
  calc
   _ ≤ (R.card:ℝ)*(E^(-4*δ))^(2*(k+1)) := mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by positivity)
       (Real.rpow_le_rpow_of_nonpos hEpos hED (by linarith)) _) (Nat.cast_nonneg _)
   _ ≤ 2*F := hsel
   _ = _ := by dsimp [F]; push_cast; ring
 have hnorm:=aAj (R.card:ℝ) C₀ D (N:ℝ) ε δ θ 402 (k+1) hDpos hNpos hmoment
 let S:ℝ:=max 1 (Bz C₀ D (N:ℝ) ε δ 402 (k+1))
 have hS:1≤S:=le_max_left _ _
 have a3K:S≤D^(η/4):=by
  apply max_le (Real.one_le_rpow hD.le (by positivity))
  exact ak3 C₀ D (N:ℝ) ε δ η 402 (k+1) hC₀.le hD.le hNr hND
   hε.le hεη hδ.le hδη (by omega) (hlog (N:ℝ) hNr hND)
 have ae6:(R.card:ℝ)≤S*((N:ℝ)^(2-2*θ)+D*(N:ℝ)^(1-2*θ)):=
  hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
 have hcost:=short_cost D (N:ℝ) θ hD.le (by linarith) (by linarith) hNlo hNhi
 have hcount:(R.card:ℝ)≤2*S*D^((119/50:ℝ)*(1-θ)):=by
  apply ae6.trans
  have hh:=mul_le_mul_of_nonneg_left (add_le_add hcost.1 (hcost.2.1 hθ1)) (by linarith:0≤S)
  exact hh.trans_eq (by ring)
 calc
  _≤2*S*D^((119/50:ℝ)*(1-θ)):=hcount
  _≤D^(η/4)*D^(η/4)*D^((119/50:ℝ)*(1-θ)):=by gcongr; linarith
  _=D^((119/50:ℝ)*(1-θ)+η/2):=by
   simp only [← Real.rpow_add hDpos]
   congr 1
   ring
  _≤_:=Real.rpow_le_rpow_of_exponent_le hD.le (by linarith)

end GoldbachRectDensity

open Complex Finset Filter MeasureTheory OAI.Ostmann dK aZ gW
open scoped BigOperators Classical Topology

namespace GoldbachRectDensity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def rectangleScale (Q : ℕ) (T : ℝ) : ℝ :=
  gW.d6*(Q:ℝ)^2*(T+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def detectorScale (Q : ℕ) (T : ℝ) : ℝ :=
  gW.d6*(Q:ℝ)*(T+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rectangle_scales {Q : ℕ} (hQ : 1 ≤ Q) {T : ℝ} (hT : 1 ≤ T) :
    1 < rectangleScale Q T ∧
    (rectangleScale Q T)^(1/2:ℝ) ≤ detectorScale Q T ∧
    (Q:ℝ)^2*(T+1) ≤ rectangleScale Q T := by
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQa : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ hQ'
  have hd := gW.kO
  have hdT : 1 ≤ gW.d6*(T+1) := by nlinarith only [hd,hT,mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ T+1 by positivity)]
  have hQT : 2 ≤ (Q:ℝ)^2*(T+1) := by
    nlinarith only [hT,mul_nonneg (sub_nonneg.mpr hQa) (show 0 ≤ T+1 by positivity)]
  have hDX : (Q:ℝ)^2*(T+1) ≤ rectangleScale Q T := by
    unfold rectangleScale
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hd
  refine ⟨by linarith, ?_, hDX⟩
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  constructor
  · unfold detectorScale
    positivity
  · unfold rectangleScale detectorScale
    have hh := mul_le_mul_of_nonneg_right hdT (show 0 ≤ gW.d6*(T+1) by positivity)
    have hf := mul_le_mul_of_nonneg_right hh (sq_nonneg (Q:ℝ))
    convert hf using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem detectorScale_le_of_cube {Q : ℕ} (hQ : 1 ≤ Q) {T : ℝ} (hT : 1 ≤ T)
    (h : (gW.d6*(T+1))^3 ≤ (Q:ℝ)^2) :
    detectorScale Q T ≤ (rectangleScale Q T)^(5/8:ℝ) := by
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hd : 0 < gW.d6 := zero_lt_one.trans_le gW.kO
  have hT0 : 0 < T+1 := by linarith
  have hlog := Real.log_le_log (pow_pos (mul_pos hd hT0) 3) h
  rw [Real.log_pow,Real.log_pow,Real.log_mul hd.ne' hT0.ne'] at hlog
  apply (Real.log_le_log_iff (by unfold detectorScale; positivity)
    (Real.rpow_pos_of_pos (by unfold rectangleScale; positivity) _)).mp
  unfold detectorScale rectangleScale
  rw [Real.log_rpow (by positivity),Real.log_mul (mul_pos hd hQ0).ne' hT0.ne',
    Real.log_mul (mul_pos hd (pow_pos hQ0 2)).ne' hT0.ne',
    Real.log_mul hd.ne' hQ0.ne',Real.log_mul hd.ne' (pow_pos hQ0 2).ne',Real.log_pow]
  push_cast at hlog ⊢
  linarith only [hlog]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem separated_zeros_rect (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (T : ℝ), 1 ≤ T →
    detectorScale Q T ≤ (rectangleScale Q T)^(5/8:ℝ) →
    ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (β t : ι → ℝ),
    (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
    (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i-t j|) →
    ∀ θ : ℝ, 7/12 ≤ θ → θ ≤ 1 →
    (∀ i ∈ R, θ ≤ β i ∧ β i ≤ 1) →
    (∀ i ∈ R, (c i).L (f6 β t i) = 0) →
    (R.card:ℝ) ≤ C*(rectangleScale Q T)^((119/50:ℝ)*(1-θ)+η) := by
  obtain ⟨ε₁,hε₁,hε₁',hHigh⟩ := detector_high η hη
  obtain ⟨ε₂,hε₂,hε₂',hLow⟩ := detector_low η hη
  obtain ⟨C₁,hC₁,hMean₁⟩ := aZ.SD ε₁ hε₁ (by linarith)
  obtain ⟨C₂,hC₂,hMean₂⟩ := pU.awe ε₂ hε₂
  obtain ⟨E₁,hE₁⟩ := eventually_atTop.mp (hHigh C₁ hC₁)
  obtain ⟨E₂,hE₂⟩ := eventually_atTop.mp (hLow C₂ hC₂)
  let E₀ := max 1 (max E₁ E₂)
  have hE₀ : 1 ≤ E₀ := le_max_left _ _
  let C := 2*E₀^2+1
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,by linarith,?_⟩
  intro Q hQ T hT hrect ι R c β t hq ht hsep θ hθ hθ' hβ hz
  let D := rectangleScale Q T
  let E := detectorScale Q T
  obtain ⟨hD,hDE,hD0⟩ := rectangle_scales hQ hT
  have hE : 0 ≤ E := (Real.rpow_nonneg (by linarith : 0 ≤ D) _).trans hDE
  have hOL : ∀ i ∈ R, ((c i).modulus:ℝ)*(1+|2*Real.pi*t i|) ≤ E := by
    intro i hi
    simpa [E,detectorScale,mul_assoc] using gW.OL _ Q T (t i) (Q:ℝ) (hq i hi)
      (by linarith : 0 ≤ T) (ht i hi) le_rfl
  by_cases hl : E₀ ≤ E
  · have hpow : 0 ≤ D^((119/50:ℝ)*(1-θ)+η) := Real.rpow_nonneg (by linarith) _
    apply le_trans _ (le_mul_of_one_le_left hpow hC)
    by_cases hh : 3/4 ≤ θ
    · have he : E₁ ≤ E := (le_max_left E₁ E₂).trans ((le_max_right _ _).trans hl)
      apply hE₁ E he D hD hDE hrect R c β t θ hh hθ' hβ hz hOL
      intro N hN A hA a
      have hw := hMean₁ N Q hN hQ T hT A hA a R c t β hq ht hsep θ
        (by linarith) hθ' hβ
      apply hw.trans
      exact mul_le_mul_of_nonneg_right
        (gW.aja N _ _ C₁ (2+(Real.log (2*N+1:ℕ))^2) (R.card:ℝ) ε₁
          (by positivity) hD0 hC₁.le (by positivity) (Nat.cast_nonneg _) hε₁.le)
        (sum_nonneg fun _ _ => sq_nonneg _)
    · have he : E₂ ≤ E := (le_max_right E₁ E₂).trans ((le_max_right _ _).trans hl)
      apply hE₂ E he D hD hDE hrect R c β t θ hθ (le_of_not_ge hh) hβ hz hOL
      intro N hN A hA a
      refine (hMean₂ N Q hN hQ T hT A hA a R c t β hq ht hsep θ (by linarith) hθ' hβ).trans ?_
      gcongr
  · have hE0 : E ≤ E₀ := le_of_lt (lt_of_not_ge hl)
    have hD₁ : D ≤ E₀^2 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith : 0 ≤ D) _) hDE 2
      have h2 := pow_le_pow_left₀ hE hE0 2
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ D)] at h1
      norm_num only [Nat.cast_ofNat,one_div_mul_cancel,Real.rpow_one] at h1
      exact h1.trans h2
    have hr := gW.O7 R c t Q T (by linarith) hq ht hsep
    calc
      _ ≤ 2*D := by nlinarith only [hr,hD0]
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hD.le (by positivity))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitive_multiplicity_rect (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (T : ℝ), 1 ≤ T →
    detectorScale Q T ≤ (rectangleScale Q T)^(5/8:ℝ) →
    ∀ (R : Finset (PrimitiveComplexCharacter × ℂ)),
    (∀ i ∈ R, i.1.modulus ≤ Q) → (∀ i ∈ R, |i.2.im| ≤ T) →
    ∀ θ : ℝ, 7/12 ≤ θ → θ ≤ 1 →
    (∀ i ∈ R, θ ≤ i.2.re ∧ i.2.re ≤ 1) →
    (∀ i ∈ R, i.1.L i.2 = 0) →
    (∑ i ∈ R, d7.multiplicity i) ≤ C*(rectangleScale Q T)^((119/50:ℝ)*(1-θ)+η) := by
  obtain ⟨B,hB,hmass⟩ := d7.Nr (η/2) (by positivity)
  obtain ⟨C,hC,hdensity⟩ := separated_zeros_rect (η/2) (by positivity)
  refine ⟨B*C,mul_pos hB hC,?_⟩
  intro Q hQ T hT hrect R hc ht θ hθ hθ1 hβ hz
  let D := rectangleScale Q T
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨_,_,hDX⟩ := rectangle_scales hQ hT
  have hD : (Q:ℝ)*(T+1) ≤ D :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (Q:ℝ) ≤ (Q:ℝ)^2) (by linarith)) hDX
  have hh := hmass Q hQ T D hT hD R hc ht
    (fun i hi => ⟨by linarith [(hβ i hi).1],(hβ i hi).2⟩)
    ((119/50:ℝ)*(1-θ)+η/2) C hC (by
      intro P hPR hsep
      apply hdensity Q hQ T hT hrect P Prod.fst (fun i => i.2.re)
        (fun i => i.2.im/(2*Real.pi))
        (fun i hi => hc i (hPR hi))
        (fun i hi => d7.O8 T (by linarith) i.2 (ht i (hPR hi))) hsep
        θ hθ hθ1 (fun i hi => hβ i (hPR hi))
      intro i hi
      simpa only [f6,d7.alB] using hz i (hPR hi))
  have he : ((119/50:ℝ)*(1-θ)+η/2)+η/2=(119/50:ℝ)*(1-θ)+η := by ring
  simpa only [he] using hh

end GoldbachRectDensity

open Complex Finset Goldbach OAI.Ostmann
open scoped BigOperators Classical

namespace GoldbachRectDensity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
abbrev CharacterTag (Q : ℕ) := Σ r : Fin Q, DirichletCharacter ℂ (r.val + 1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
abbrev ZeroTag (Q : ℕ) := Σ _ : CharacterTag Q, ℂ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nonprincipalFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  @Finset.filter (CharacterTag Q) (fun i => i.2.IsPrimitive ∧ i.2 ≠ 1)
    (fun _ => Classical.propDecidable _) univ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mem_nonprincipalFamily {Q : ℕ} {i : CharacterTag Q} :
    i ∈ nonprincipalFamily Q ↔ i.2.IsPrimitive ∧ i.2 ≠ 1 := by
  simp [nonprincipalFamily]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def primitiveFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  univ.filter (fun i => i.2.IsPrimitive)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def selectedNonprincipal (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (nonprincipalFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def selected (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (primitiveFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mem_selected {Q : ℕ} {F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ}
    {i : ZeroTag Q} : i ∈ selected Q F ↔ i.1.2.IsPrimitive ∧ i.2 ∈ F _ i.1.2 := by
  simp [selected, primitiveFamily]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def order {Q : ℕ} (i : ZeroTag Q) : ℝ :=
  analyticOrderNatAt (regularizedL i.1.2) i.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem selected_filter_re (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (σ : ℝ) :
    (selected Q F).filter (fun i => σ ≤ i.2.re) =
      selected Q (fun r χ => (F r χ).filter (fun z => σ ≤ z.re)) := by
  ext i
  simp only [mem_filter, mem_selected, and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def familyCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem familyCharacter_injective (Q : ℕ) :
    Function.Injective (familyCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_selected_rect (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      7/12 ≤ σ → σ ≤ 1 → detectorScale Q T ≤ (rectangleScale Q T)^(5/8:ℝ) → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * (rectangleScale Q T)^((119/50:ℝ)*(1-σ)+η) := by
  obtain ⟨C, hC, hCount⟩ := primitive_multiplicity_rect η hη
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 hRect F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact hCount Q hQ T (by linarith only [hT]) hRect R hRmod hRim σ hσ hσ1 hRre hRzero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_selected_near :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      (999/1000:ℝ) ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q:ℝ)^2*(T+1))^((203/100:ℝ)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := Binary13.rV.aiO
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact hCount Q hQ T (by linarith only [hT]) σ hσ hσ1 R hRmod hRim hRre hRzero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_selected_hybrid (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q:ℝ)^2*(T+1))^((12/5:ℝ)*(1-σ)+η) := by
  obtain ⟨C, hC, hCount⟩ := vW.ayg η hη
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact hCount Q hQ T (by linarith only [hT]) R hRmod hRim σ hσ hσ1 hRre hRzero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_selected_near_fixed :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      (999/1000:ℝ) ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        r = Q ∧ σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q:ℝ)*(T+1))^((203/100:ℝ)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := Binary13.rV.aHI
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact (hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus = Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact (hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2).1
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact hCount Q hQ T (by linarith only [hT]) σ hσ hσ1 R hRmod hRim hRre hRzero

end GoldbachRectDensity

namespace GoldbachRectDensity

open Complex Finset Filter Set Goldbach GoldbachTwistedMellin OAI.Ostmann
open scoped BigOperators Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_order_le_ostmann {Q : ℕ} (i : ↥(nonprincipalFamily Q))
    {σ T : ℝ} (hσ : 0 < σ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL i.val.2 z = 0) :
    (∑ z ∈ S, analyticOrderNatAt (regularizedL i.val.2) z) ≤
      (V1 (familyCharacter i)).count σ T := by
  let m := fun z : ℂ => analyticOrderNatAt (regularizedL i.val.2) z
  let F := S.attach.sigma (fun z => range (m z.val))
  let χ := familyCharacter i
  have hχ : i.val.2 ≠ 1 := (mem_nonprincipalFamily.mp i.property).2
  have hL : χ.L = i.val.2.LFunction := rfl
  have he : χ.L = regularizedL i.val.2 := by
    simpa only [regularizedL, ite_eq_right hχ] using hL
  let packed (p : ↥F) : V2o χ := by
    obtain ⟨hre, _, hzero⟩ := hS p.val.1.val p.val.1.property
    have hz' : i.val.2.LFunction p.val.1.val = 0 := by
      simpa only [regularizedL, ite_eq_right hχ] using hzero
    have hre' : p.val.1.val.re < 1 := lt_of_not_ge fun h =>
      i.val.2.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz'
    refine ⟨⟨p.val.1.val, p.val.2⟩, ⟨hσ.trans_le hre, hre', by rw [hL, hz']⟩, ?_⟩
    rw [he]
    exact mem_range.mp (mem_sigma.mp p.property).2
  let index (p : ↥F) := (V37 χ).symm (packed p)
  have hIndex (p : ↥F) : (V1 χ).zeros (index p) = p.val.1.val := by
    change ((V37 χ) ((V37 χ).symm (packed p))).val.1 = _
    rw [Equiv.apply_symm_apply]
  have hInj : Function.Injective index := by
    intro p p' hp
    have hh := congrArg Subtype.val ((V37 χ).symm.injective hp : packed p = packed p')
    change (p.val.1.val, p.val.2) = (p'.val.1.val, p'.val.2) at hh
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext (congrArg Prod.fst hh)) ?_
    exact heq_of_eq (congrArg Prod.snd hh)
  have hCard : F.card = ((Finset.univ : Finset ↥F).card) := by simp
  calc
    _ = F.card := by simp only [F, card_sigma, card_range, m, Finset.sum_attach]
    _ = (Finset.univ : Finset ↥F).card := hCard
    _ ≤ _ := by
      unfold ComplexZeroEnumeration.count
      apply card_le_card_of_injOn index
      · intro p _
        obtain ⟨hre, him, _⟩ := hS p.val.1.val p.val.1.property
        refine mem_filter.mpr ⟨(ComplexZeroEnumeration.V2r (V1 χ) T _).mpr ?_, ?_⟩
        · rwa [hIndex]
        · rwa [hIndex]
      · intro p _ p' _ h
        exact hInj h

/- The raw verified density bound on a finite selection of regularized zeros of
primitive nonprincipal characters, including analytic multiplicities. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)/(2-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let g : (↥(nonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨familyCharacter, familyCharacter_injective Q⟩
  let K := (nonprincipalFamily Q).attach.map g
  have hK : ∀ χ ∈ K, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    exact i.val.1.isLt
  refine le_trans ?_ (hCount Q hQ T σ hT hσ hσ1 K hK)
  rw [selectedNonprincipal, Finset.sum_sigma, show K = (nonprincipalFamily Q).attach.map g from rfl,
    Finset.sum_map, ← Finset.sum_attach (s := nonprincipalFamily Q)]
  apply sum_le_sum
  intro i _
  obtain ⟨hprim, hne⟩ := mem_nonprincipalFamily.mp i.property
  have hh := nonprincipal_order_le_ostmann i (show 0 < σ by linarith only [hσ]) _
    (hF _ i.val.2 i.val.1.isLt hprim hne)
  change (∑ z ∈ F (i.val.1.val+1) i.val.2,
    (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) ≤
      ((V1 (familyCharacter i)).count σ T : ℝ)
  exact_mod_cast hh


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem principal_order_eq_zeta_order {ρ : ℂ}
    (h : regularizedL (1 : DirichletCharacter ℂ 1) ρ=0) :
    ρ ∈ Vx.V59 ∨ ρ.re≤0 := by
  by_cases he : 0<ρ.re
  · have hρ : ρ ≠ 1 := fun h1 => regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ 1) (h1 ▸ h)
    have hz : riemannZeta ρ=0 := by
      rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ] at h
      change (ρ-1)*(1:DirichletCharacter ℂ 1).LFunction ρ = 0 at h
      rw [DirichletCharacter.LFunction_modOne_eq] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hρ)
    exact Or.inl ⟨he,lt_of_not_ge (fun h1=>riemannZeta_ne_zero_of_one_le_re h1 hz),hz⟩
  · exact Or.inr (le_of_not_gt he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem principal_zero_multiplicity_eq {ρ : ℂ} (hρ : ρ≠1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ =
      analyticOrderNatAt riemannZeta ρ := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 ρ]
      (fun s : ℂ => (s-1)*riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hρ)] with z hz
    rw [regularizedL,ite_eq_left rfl,DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hz)]
    change (z-1)*(1:DirichletCharacter ℂ 1).LFunction z = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun z : ℂ=>z-1) ρ := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta ρ := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hρ)] with z hz
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hz)
  have hOrd := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he,analyticOrderAt_fun_mul hAn hZ,hOrd,zero_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Transfer the accepted multiplicity-tagged principal count to regularized
Dirichlet L-function zeros in an arbitrary finite set. -/
theorem regularized_principal_finite_count_three :
    ∃ C : ℝ, 0<C ∧ ∀ {T σ : ℝ}, 2≤T → 1/2≤σ → σ≤1 →
      ∀ S : Finset ℂ, (∀ ρ∈S, σ≤ρ.re ∧ |ρ.im|≤T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) ρ=0) →
      (∑ ρ∈S,(analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ)) ≤
        C*T^(3*(1-σ))*(Real.log T)^13 := by
  classical
  obtain ⟨C,hC,hCount⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C,hC,?_⟩
  intro T σ hT hlo hhi S hS
  let m (ρ : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ
  let D := S.attach.sigma (fun z=>range (m z.1))
  have hV (ρ : ℂ) (hρ : ρ∈S) : ρ ∈ Vx.V59 :=
    (principal_order_eq_zeta_order (hS ρ hρ).2.2).resolve_right (by
      have hd := hlo.trans (hS ρ hρ).1
      linarith only [hd])
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),hV t.1.1.1 t.1.1.2,by
    have hh := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_zero_multiplicity_eq (fun h => regularizedL_ne_zero_at_one
      (1:DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hh⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := hCount T σ hT hlo hhi U
    (fun t ht=>by obtain ⟨s,hs,rfl⟩:=mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).1)
    (fun t ht=>by obtain ⟨s,hs,rfl⟩:=mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card:ℝ)=∑ ρ∈S,(m ρ:ℝ) := by
    rw [show U=D.attach.image f from rfl,card_image_of_injective _ hf,card_attach,card_sigma]
    simp only [card_range,Nat.cast_sum]
    exact sum_attach S (fun ρ:ℂ=>(m ρ:ℝ))
  rw [← hCard]
  exact hCount'


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem regularized_principal_finite_count_total {T σ : ℝ}
    (hT : 2 ≤ T) (hlo : 1/2 ≤ σ) (S : Finset ℂ)
    (hS : ∀ ρ∈S, σ≤ρ.re ∧ |ρ.im|≤T ∧ regularizedL (1:DirichletCharacter ℂ 1) ρ=0) :
    (∑ ρ∈S,(analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) ρ:ℝ)) ≤
       (39/Real.log (14/13))*T*Real.log T := by
  classical
  let m (ρ : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ
  let D := S.attach.sigma (fun z=>range (m z.1))
  have hV (ρ : ℂ) (hρ : ρ∈S) : ρ ∈ Vx.V59 :=
    (principal_order_eq_zeta_order (hS ρ hρ).2.2).resolve_right (by
      have hd := hlo.trans (hS ρ hρ).1
      linarith only [hd])
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),hV t.1.1.1 t.1.1.2,by
    have hh := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_zero_multiplicity_eq (fun h => regularizedL_ne_zero_at_one
      (1:DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hh⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := Vam.Vdt T hT U
    (fun t ht=>by obtain ⟨s,hs,rfl⟩:=mem_image.mp ht; exact hlo.trans (hS s.1.1.1 s.1.1.2).1)
    (fun t ht=>by obtain ⟨s,hs,rfl⟩:=mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card:ℝ)=∑ ρ∈S,(m ρ:ℝ) := by
    rw [show U=D.attach.image f from rfl,card_image_of_injective _ hf,card_attach,card_sigma]
    simp only [card_range,Nat.cast_sum]
    exact sum_attach S (fun ρ:ℂ=>(m ρ:ℝ))
  rw [← hCard]
  exact hCount'


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nonprincipal_selected_trivial (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q:ℝ)^2*(T+1))^(1+η) := by
  obtain ⟨C, hC, hCount⟩ := vW.ahP η hη
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact hCount Q hQ T (by linarith only [hT]) R hRmod hRim
    (fun i hi => ⟨hσ.trans (hRre i hi).1,(hRre i hi).2⟩)


end GoldbachRectDensity

namespace GoldbachOuterHigh

open Finset Filter
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def highDensitySlope (d t σ : ℝ) : ℝ :=
  if σ≤29/50 then 1+1/1000000
  else if σ≤18/25 then (47/20)*(1-σ)
  else if 8/25≤d ∧ t≤21/100 then (119/50)*(1-σ)+1/1000000
  else (12/5)*(1-σ)+1/1000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_density_slope_nonneg {d t σ : ℝ} (hσ : σ≤1) : 0≤highDensitySlope d t σ := by
  unfold highDensitySlope
  split_ifs <;> nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ostmann_exponent_le_middle {σ : ℝ} (hσ : σ≤18/25) :
    3*(1-σ)/(2-σ) ≤ (47/20)*(1-σ) := by
  have hA : 0≤1-σ := by linarith
  have hB : 0<2-σ := by linarith
  rw [show 3*(1-σ)/(2-σ) = (1-σ)*(3/(2-σ)) by ring, mul_comm (47/20:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hA
  apply (div_le_iff₀ hB).2
  linarith only [hσ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The analytical dyadic budget in logarithmic coordinates. -/
theorem high_density_power_budget {d t σ : ℝ}
    (hd : 0≤d) (hd' : d≤1667/5000) (ht : 0≤t) (ht' : t≤901/100)
    (hL : 5009/10000≤d+t) (hσ : (1/2:ℝ)≤σ) (hσ' : σ≤1) :
    (1/2:ℝ)-d-t+1/5000-(9999/5000)*(1-σ) +
      (2*d+t+1/10000)*highDensitySlope d t σ ≤ -1/2000 := by
  let e := 1-σ
  let z := d+t-5009/10000
  have he : 0≤e := by dsimp [e]; linarith
  have hz : 0≤z := by dsimp [z]; linarith
  have hDP : 0≤2*d+t+1/10000 := by linarith
  have hTiny : (2*d+t+1/10000)*(1/1000000) ≤ (1/100000:ℝ) := by linarith
  unfold highDensitySlope
  split_ifs with h0 h1 hr
  · nlinarith only [hTiny,hd',h0]
  · have hA : (47/20:ℝ)*e ≤ 1 := by dsimp [e]; linarith only [h0]
    have hb := mul_nonneg (sub_nonneg.mpr hA) hz
    have hc := mul_nonneg (show 0 ≤ (1667/5000:ℝ)-d by linarith) he
    dsimp [e,z] at hb hc he
    nlinarith only [hb,hc,he]
  · have hA : (119/50:ℝ)*e ≤ 1 := by dsimp [e]; linarith only [h1]
    have hb := mul_nonneg (sub_nonneg.mpr hA) hz
    have hc := mul_nonneg (show 0 ≤ (1667/5000:ℝ)-d by linarith) he
    dsimp [e,z] at hb hc he
    nlinarith only [hb,hc,he,hTiny]
  · have hA : (12/5:ℝ)*e ≤ 7/10 := by dsimp [e]; linarith only [h1]
    have hb := mul_nonneg (sub_nonneg.mpr hA) hz
    by_cases hD : d<8/25
    · have hc := mul_nonneg (show 0 ≤ (8/25:ℝ)-d by linarith) he
      dsimp [e,z] at hb hc he hz
      nlinarith only [hb,hc,he,hTiny,hz]
    · have hT : 21/100<t := lt_of_not_ge (fun h => hr ⟨by linarith,h⟩)
      have hZ : (29/1000:ℝ)≤z := by dsimp [z]; linarith
      have hc := mul_nonneg (show 0 ≤ (1667/5000:ℝ)-d by linarith) he
      have he' : e≤7/25 := by dsimp [e]; linarith only [h1]
      dsimp [e,z] at hb hc he hZ he'
      nlinarith only [hb,hc,he,hTiny,hZ,he']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem principal_density_power_budget {t σ : ℝ}
    (ht : 5009/10000≤t) (hσ' : σ≤1) :
    (1/2:ℝ)-t+1/5000-(9999/5000)*(1-σ) +
      t*(if σ≤17/25 then 1 else 3*(1-σ)) ≤ -1/2000 := by
  split_ifs with hσ
  · linarith
  · let e := 1-σ
    have he : 0≤e := by dsimp [e]; linarith
    have hE : 3*e≤1 := by dsimp [e]; linarith
    have h := mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr ht)
    nlinarith only [h,he]

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def powerBin (n y : ℝ) : ℕ :=
  ⌊100000 * (Real.log y / Real.log n)⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def powerExponent (k : ℕ) : ℝ :=
  ((k:ℝ)+1)/100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem powerBin_geometry {n y a : ℝ} (hn : 1<n) (hy : 1 ≤ y)
    (hya : y ≤ n^a) :
    let d := powerExponent (powerBin n y)
    0 ≤ d ∧ d ≤ a+1/100000 ∧ n^(d-1/100000) ≤ y ∧ y ≤ n^d := by
  let u := Real.log y / Real.log n
  have hn0 := zero_lt_one.trans hn
  have hy0 := zero_lt_one.trans_le hy
  have hl := Real.log_pos hn
  have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg hy) hl.le
  have hu : u ≤ a := by
    apply (div_le_iff₀ hl).2
    have h := Real.log_le_log hy0 hya
    rw [Real.log_rpow hn0] at h
    linarith only [h]
  have he : n^u=y := Real.rpow_logb hn0 hn.ne' hy0
  let k := powerBin n y
  have hlo : (k:ℝ) ≤ 100000*u := Nat.floor_le (by positivity)
  have hhi : 100000*u<(k:ℝ)+1 := Nat.lt_floor_add_one _
  change 0 ≤ powerExponent k ∧ powerExponent k ≤ a+1/100000 ∧
    n^(powerExponent k-1/100000) ≤ y ∧ y ≤ n^powerExponent k
  refine ⟨by unfold powerExponent; positivity,?_,?_,?_⟩
  · unfold powerExponent
    linarith only [hlo,hu]
  · rw [←he]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    unfold powerExponent
    linarith only [hlo]
  · rw [←he]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    unfold powerExponent
    linarith only [hhi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def realBin (s : ℝ) : ℕ := ⌊100000*(s-1/2)⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def lowRe (k : ℕ) : ℝ := 1/2+(k:ℝ)/100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem realBin_geometry {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    let l := lowRe (realBin s)
    (1/2:ℝ) ≤ l ∧ l ≤ s ∧ s ≤ l+1/100000 := by
  let k := realBin s
  have hlo : (k:ℝ) ≤ 100000*(s-1/2) := Nat.floor_le (by linarith)
  have hhi : 100000*(s-1/2)<(k:ℝ)+1 := Nat.lt_floor_add_one _
  change (1/2:ℝ) ≤ lowRe k ∧ lowRe k ≤ s ∧ s ≤ lowRe k+1/100000
  unfold lowRe
  exact ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) k], by linarith only [hlo],by linarith only [hhi]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem power_product_threshold {n d t : ℝ} (hn : 1<n)
    (h : n^(5009/10000:ℝ) ≤ n^d*n^t) : 5009/10000 ≤ d+t := by
  rw [←Real.rpow_add (zero_lt_one.trans hn)] at h
  exact (Real.rpow_le_rpow_left_iff hn).1 h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem normalized_high_box_le {n X d t σ y v s : ℝ}
    (hn : 1<n) (hX : n^(9999/10000:ℝ) ≤ X)
    (hy : n^(d-1/100000) ≤ y) (hv : n^(t-1/100000) ≤ v)
    (hs : s ≤ 1) (hsb : s ≤ σ+1/100000) :
    n^(1/2:ℝ)/(y*v)*X^(2*s-2)  ≤
      n^((1/2:ℝ)-d-t+1/5000-(9999/5000)*(1-σ)) := by
  have hn0 := zero_lt_one.trans hn
  have hX0 := (Real.rpow_pos_of_pos hn0 (9999/10000)).trans_le hX
  have hD0 : 0<n^(d-1/100000) := Real.rpow_pos_of_pos hn0 _
  have hT0 : 0<n^(t-1/100000) := Real.rpow_pos_of_pos hn0 _
  have hPow : X^(2*s-2)  ≤  n^((9999/10000:ℝ)*(2*s-2)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hX (by linarith only [hs])
  have hDiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hn0.le (1/2))
    (mul_pos hD0 hT0) (mul_le_mul hy hv hT0.le (hD0.trans_le hy).le)
  calc
    _  ≤  (n^(1/2:ℝ)/(n^(d-1/100000)*n^(t-1/100000)))*
        n^((9999/10000:ℝ)*(2*s-2)) :=
      mul_le_mul hDiv hPow (Real.rpow_nonneg hX0.le _) (by positivity)
    _ = n^((1/2:ℝ) - (d-1/100000+(t-1/100000)) + ((9999/10000)*(2*s-2))) := by
      rw [←Real.rpow_add hn0,←Real.rpow_sub hn0,←Real.rpow_add hn0]
    _  ≤  _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hsb])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sum_product_grid_le {ι : Type*} (S : Finset ι)
    (key : ι → (ℕ×ℕ)×ℕ) (w : ι → ℝ) (A B D : ℕ) (V : ℝ)
    (hK : ∀ i ∈ S, (key i).1.1 < A ∧ (key i).1.2 < B ∧ (key i).2 < D)
    (hW : ∀ j, (∑ i ∈ S.filter (fun i => key i=j),w i) ≤ V) :
    (∑ i ∈ S,w i) ≤ ((A*B*D:ℕ):ℝ)*V := by
  let I : Finset ((ℕ×ℕ)×ℕ) := (range A ×ˢ range B) ×ˢ range D
  have hm (i : ι) (hi : i∈S) : key i∈I := by
    obtain ⟨hA,hB,hD⟩ := hK i hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hA,mem_range.mpr hB⟩,mem_range.mpr hD⟩
  calc
    _ = ∑ j∈I,∑ i ∈ S.filter (fun i => key i=j),w i :=
      (sum_fiberwise_of_maps_to (s:=S) (t:=I) (g:=key) hm w).symm
    _ ≤ ∑ _∈I,V := sum_le_sum (fun j _ => hW j)
    _ = _ := by simp only [I,sum_const,card_product,card_range,nsmul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem grid_saving
    {ι : Type*} (S : Finset ι) (y v s m : ι → ℝ) {n X C c : ℝ} (hn : 1<n) (hc : c ≤ 1/3)
    (slope : ℝ → ℝ → ℝ → ℝ)
    (hX : n^(9999/10000:ℝ) ≤ X) (hC : 0 ≤ C)
    (hS : ∀ i ∈ S, 1 ≤ y i ∧ y i ≤ n^c ∧ 1 ≤ v i ∧ v i ≤ n^(9:ℝ) ∧
      n^(5009/10000:ℝ) ≤ y i*v i ∧ (1/2:ℝ) ≤ s i ∧ s i ≤ 1 ∧ 0 ≤ m i)
    (hCount : ∀ U : Finset ι, U ⊆ S → ∀ {d t σ : ℝ},
      0 ≤ d → d ≤ c+1/100000 → 0 ≤ t → t ≤ 901/100 → 5009/10000 ≤ d+t →
      1/2 ≤ σ → σ ≤ 1 →
      (∀ i ∈ U, y i ≤ n^d ∧ v i ≤ n^t ∧ σ ≤ s i) →
      (∑ i ∈ U,m i) ≤  C * (1+Real.log n)^13 * n^((2*d+t+1/10000)*slope d t σ))
    (hPower : ∀ {d t σ : ℝ}, 0 ≤ d → d ≤ c+1/100000 → 0 ≤ t → t ≤ 901/100 →
      5009/10000 ≤ d+t → 1/2 ≤ σ → σ ≤ 1 →
      (1/2:ℝ)-d-t+1/5000-(9999/5000)*(1-σ)+(2*d+t+1/10000)*slope d t σ ≤ -1/2000) :
    (∑ i ∈ S,m i*(n^(1/2:ℝ)/(y i*v i)*X^(2*s i-2)))  ≤
      (((40000*900001*50001:ℕ):ℝ)*C) * (1+Real.log n)^13 * n^(-1/2000:ℝ) := by
  let key (i : ι) := ((powerBin n (y i),powerBin n (v i)),realBin (s i))
  let w (i : ι) := m i*(n^(1/2:ℝ)/(y i*v i)*X^(2*s i-2))
  have hn0 := zero_lt_one.trans hn
  have hLog : 0 ≤ Real.log n := Real.log_nonneg hn.le
  have hm (i : ι) (hi : i∈S) :
      (key i).1.1 < 40000 ∧ (key i).1.2 < 900001 ∧ (key i).2 < 50001 := by
    obtain ⟨hy,hy',hv,hv',_,hs,hs',_⟩ := hS i hi
    have hd := (powerBin_geometry hn hy hy').2.1
    have ht := (powerBin_geometry hn hv hv').2.1
    have hl := (realBin_geometry hs hs').2.1.trans hs'
    dsimp only [powerExponent] at hd ht
    dsimp only [lowRe] at hl
    have hA : (powerBin n (y i):ℝ)<40000 := by linarith only [hd,hc]
    have hB : (powerBin n (v i):ℝ)<900001 := by linarith only [ht]
    have hD : (realBin (s i):ℝ)<50001 := by linarith only [hl]
    exact ⟨Nat.cast_lt.mp hA,Nat.cast_lt.mp hB,Nat.cast_lt.mp hD⟩

  have hFiber (j : (ℕ×ℕ)×ℕ) :
      (∑ i ∈ S.filter (fun i => key i=j),w i)  ≤  C*(1+Real.log n)^13*n^(-1/2000:ℝ) := by
    let U := S.filter (fun i => key i=j)
    let d := powerExponent j.1.1
    let t := powerExponent j.1.2
    let σ := lowRe j.2
    have hU (i : ι) (hi : i∈U) :
        0 ≤ d ∧ d ≤ c+1/100000 ∧ 0 ≤ t ∧ t ≤ 901/100 ∧ n^(d-1/100000) ≤ y i ∧ y i ≤ n^d ∧
        n^(t-1/100000) ≤ v i ∧ v i ≤ n^t ∧ (1/2:ℝ) ≤ σ ∧ σ ≤ s i ∧ s i ≤ σ+1/100000 := by
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨hy,hy',hv,hv',_,hs,hs',_⟩ := hS i hi
      have he1 := congrArg (fun k : (ℕ×ℕ)×ℕ => k.1.1) he
      have he2 := congrArg (fun k : (ℕ×ℕ)×ℕ => k.1.2) he
      have he3 := congrArg (fun k : (ℕ×ℕ)×ℕ => k.2) he
      change powerBin n (y i)=j.1.1 at he1
      change powerBin n (v i)=j.1.2 at he2
      change realBin (s i)=j.2 at he3
      obtain ⟨hd,hd',hD,hD'⟩ := he1 ▸ powerBin_geometry hn hy hy'
      obtain ⟨ht,ht',hT,hT'⟩ := he2 ▸ powerBin_geometry hn hv hv'
      obtain ⟨hs0,hs1,hs2⟩ := he3 ▸ realBin_geometry hs hs'
      exact ⟨hd,hd',ht,ht'.trans (by norm_num),hD,hD',hT,hT',hs0,hs1,hs2⟩
    by_cases hne : U.Nonempty
    · obtain ⟨i,hi⟩ := hne
      obtain ⟨hd,hd',ht,ht',_,hD,_,hT,hσ,hσi,_⟩ := hU i hi
      have hσ' := hσi.trans (hS i (mem_filter.mp hi).1).2.2.2.2.2.2.1
      have hDT := power_product_threshold hn
        ((hS i (mem_filter.mp hi).1).2.2.2.2.1.trans
          (mul_le_mul hD hT (zero_le_one.trans (hS i (mem_filter.mp hi).1).2.2.1)
            (Real.rpow_nonneg hn0.le _)))
      have hcc := hCount U (filter_subset ..) hd hd' ht ht' hDT hσ hσ'
        (fun q hq => ⟨(hU q hq).2.2.2.2.2.1,(hU q hq).2.2.2.2.2.2.2.1,
          (hU q hq).2.2.2.2.2.2.2.2.2.1⟩)
      let b := (1/2:ℝ)-d-t+1/5000-(9999/5000)*(1-σ)
      let c := (2*d+t+1/10000)*slope d t σ
      have hg := hPower hd hd' ht ht' hDT hσ hσ'
      have hn0 := zero_lt_one.trans hn
      change (∑ i ∈ U,w i) ≤ _
      calc
        _  ≤  ∑ i ∈ U,m i*n^b := by
          apply sum_le_sum
          intro q hq
          have hsAll := hS q (mem_filter.mp hq).1
          obtain ⟨_,_,_,_,hDq,_,hTq,_,_,_,hsb⟩ := hU q hq
          exact mul_le_mul_of_nonneg_left (normalized_high_box_le hn hX hDq hTq hsAll.2.2.2.2.2.2.1 hsb)
            hsAll.2.2.2.2.2.2.2
        _ = (∑ i ∈ U,m i)*n^b := by rw [sum_mul]
        _  ≤  (C*(1+Real.log n)^13*n^c)*n^b := mul_le_mul_of_nonneg_right hcc (by positivity)
        _ = (C*(1+Real.log n)^13)*n^(b+c) := by rw [Real.rpow_add hn0]; ring
        _  ≤  _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.le (by
          dsimp only [b,c] at ⊢
          exact hg)) (by positivity)
    · change (∑ i ∈ U,w i) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
      positivity
  change (∑ i ∈ S,w i) ≤ _
  exact (sum_product_grid_le S key w 40000 900001 50001 _ hm hFiber).trans_eq (by ring)

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Goldbach GoldbachTwistedMellin GoldbachRectDensity
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem box_scale_geometry {n d t : ℝ} (hn : 1<n)
    (hd : 0 ≤ d) (hd' : d ≤ 1667/5000) (ht : 0 ≤ t) (ht' : t ≤ 901/100)
    (hDT : 5009/10000 ≤ d+t) (hpad : 2*gW.d6 ≤ n^(1/10000:ℝ)) :
    let D := n^d
    let Q := ⌊D⌋₊
    let T := n^t
    1 ≤ Q ∧ 2 ≤ T ∧ (Q:ℝ) ≤ D ∧
      ((Q:ℝ)^2*(T+1)) ≤ n^(2*d+t+1/10000) ∧
      rectangleScale Q T ≤ n^(2*d+t+1/10000) ∧
      Real.log ((Q:ℝ)*T) ≤ 10*(1+Real.log n) ∧
      (8/25 ≤ d → t ≤ 21/100 → detectorScale Q T ≤ (rectangleScale Q T)^(5/8:ℝ)) := by
  intro D Q T
  have hn0 := zero_lt_one.trans hn
  have hD : 1 ≤ D := Real.one_le_rpow hn.le hd
  have hQ : 1 ≤ Q := Nat.le_floor hD
  have hQ' : (Q:ℝ) ≤ D := Nat.floor_le (zero_le_one.trans hD)
  have hP : 2 ≤ n^(1/10000:ℝ) := (by linarith only [gW.kO] : 2 ≤ 2*gW.d6).trans hpad
  have hT2 : 2 ≤ T := hP.trans
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hDT,hd']))
  have hscale0 : 0 ≤ gW.d6 := zero_le_one.trans gW.kO
  have hT1 : 1 ≤ T := by linarith
  have hTop : gW.d6*(T+1)  ≤  n^(1/10000:ℝ)*T := by
    calc
      _  ≤  gW.d6*(2*T) := mul_le_mul_of_nonneg_left (by linarith only [hT1])
        (zero_le_one.trans gW.kO)
      _ = (2*gW.d6)*T := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right hpad (by linarith only [hT1])
  have hR : rectangleScale Q T ≤ n^(2*d+t+1/10000) := by
    unfold rectangleScale
    calc
      _ = (Q:ℝ)^2*(gW.d6*(T+1)) := by ring
      _  ≤  D^2*(n^(1/10000:ℝ)*T) := by gcongr
      _ = _ := by
        dsimp only [D,T]
        rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0,←Real.rpow_add hn0]
        congr 1
        push_cast
        ring
  have hQ2 : ((Q:ℝ)^2*(T+1)) ≤ rectangleScale Q T := by
    unfold rectangleScale
    have hQt : 0 ≤ (Q:ℝ)^2*(T+1) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr gW.kO) hQt]
  have hLog : Real.log ((Q:ℝ)*T) ≤ 10*(1+Real.log n) := by
    have hQT : (Q:ℝ)*T ≤ n^(d+t) := by
      rw [Real.rpow_add hn0]
      exact mul_le_mul_of_nonneg_right hQ' (by positivity)
    have hQT0 : 0<(Q:ℝ)*T := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega : Q≠0))
      (by linarith only [hT2])
    have hh := Real.log_le_log hQT0 (hQT.trans (Real.rpow_le_rpow_of_exponent_le hn.le
      (by linarith only [hd',ht'] : d+t ≤ 10)))
    rw [Real.log_rpow hn0] at hh
    linarith only [hh]
  refine ⟨hQ,hT2,hQ',hQ2.trans hR,hR,hLog,?_⟩
  intro hDlow hThigh
  have hQreal : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hDQ : D ≤ 2*(Q:ℝ) := by linarith only [Nat.lt_floor_add_one D,hQreal]
  apply detectorScale_le_of_cube hQ hT1
  have hPadSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 2
  have hProd : (4:ℝ)*(n^(1/10000:ℝ)*T)^3 ≤ D^2 := calc
    _  ≤  (n^(1/10000:ℝ))^2*(n^(1/10000:ℝ)*T)^3 :=
      mul_le_mul_of_nonneg_right (by norm_num at hPadSq ⊢; exact hPadSq) (by positivity)
    _ = n^((2:ℝ)*(1/10000)+3*(1/10000+t)) := by
      dsimp only [T]
      rw [←Real.rpow_add hn0,←Real.rpow_mul_natCast hn0.le,←Real.rpow_mul_natCast hn0.le,
        ←Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    _  ≤  n^(2*d) := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hDlow,hThigh])
    _ = D^2 := by dsimp only [D]; rw [←Real.rpow_mul_natCast hn0.le]; congr 1; push_cast; ring
  have hSq := pow_le_pow_left₀ (zero_le_one.trans hD) hDQ 2
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ gW.d6*(T+1)) hTop 3
  nlinarith only [hProd,hSq,h3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_nonprincipal_box_count :
    ∃ C : ℝ,0<C ∧ ∀ (n d t σ : ℝ),
      1<n → 2*gW.d6 ≤ n^(1/10000:ℝ) →
      0 ≤ d → d ≤ 1667/5000 → 0 ≤ t → t ≤ 901/100 → 5009/10000 ≤ d+t →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ ⌊n^d⌋₊ →
        χ.IsPrimitive → χ≠1 → ∀ z∈F r χ,
        σ ≤ z.re ∧ |z.im| ≤ n^t ∧ regularizedL χ z=0) →
      (∑ i∈selectedNonprincipal ⌊n^d⌋₊ F, order i)  ≤
        C*(1+Real.log n)^13*n^((2*d+t+1/10000)*highDensitySlope d t σ) := by
  obtain ⟨A,hA,hLow⟩ := nonprincipal_selected_trivial (1/1000000) (by norm_num)
  obtain ⟨B,hB,hRaw⟩ := nonprincipal_count
  obtain ⟨C,hC,hRect⟩ := nonprincipal_selected_rect (1/1000000) (by norm_num)
  obtain ⟨D,hD,hOrd⟩ := nonprincipal_selected_hybrid (1/1000000) (by norm_num)
  let K := A+10^13*B+C+D
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n d t σ hn hpad hd hd' ht ht' hDT hσ hσ' F hF
  let Q := ⌊n^d⌋₊
  let T := n^t
  let u := 2*d+t+1/10000
  let L := 1+Real.log n
  let M := ∑ i∈selectedNonprincipal Q F, order i
  obtain ⟨hQ,hT,hQn,hQT,hRn,hLog,hGeom⟩ := box_scale_geometry hn hd hd' ht ht' hDT hpad
  have hn0 := zero_lt_one.trans hn
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_nonneg hn.le]
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hL13 := one_le_pow₀ hL (n:=13)
  have hScale0 : 0 ≤ gW.d6 := zero_le_one.trans gW.kO
  have hU : 0 ≤ u := by unfold u; linarith
  have hBase : (Q:ℝ)^2*T ≤ n^u := (mul_le_mul_of_nonneg_left
    (by dsimp [T]; linarith : T ≤ T+1) (sq_nonneg _)).trans hQT
  have hLogPos : 0 ≤ Real.log ((Q:ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.cast_le.mpr hQ) (by linarith only [hT]))
  have hp (s : ℝ) (hs : 0 ≤ s) {v : ℝ} (hv : 0 ≤ v) (h : v ≤ n^u) : v^s ≤ n^(u*s) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow hv h hs
  change M ≤ K*L^13*n^(u*highDensitySlope d t σ)
  unfold highDensitySlope
  split_ifs with hlo hmid hrect
  · have hb := hLow Q hQ hT hσ hσ' F hF
    refine hb.trans ?_
    exact mul_le_mul
      (show A ≤ K*L^13 from (show A ≤ K by dsimp [K]; linarith).trans
        (le_mul_of_one_le_right (by dsimp [K]; positivity) hL13))
      (hp _ (by norm_num) (by positivity) hQT) (by positivity) (by positivity)
  · have hb := hRaw Q hQ hT hσ hσ' F hF
    have ha : 0 ≤ (47/20:ℝ)*(1-σ) := mul_nonneg (by norm_num) (sub_nonneg.mpr hσ')
    have hb₀ : 1 ≤ (Q:ℝ)^2*T := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.cast_le.mpr hQ))
        (by linarith only [hT])
    have hpow := (Real.rpow_le_rpow_of_exponent_le hb₀ (ostmann_exponent_le_middle hmid)).trans
      (hp _ ha (by positivity) hBase)
    have hLogPow := pow_le_pow_left₀ hLogPos hLog 13
    calc
      _  ≤  B*((Q:ℝ)^2*T)^(3*(1-σ)/(2-σ))*(Real.log ((Q:ℝ)*T))^13 := hb
      _  ≤  B*n^(u*((47/20)*(1-σ)))*(10*L)^13 := by gcongr
      _ = (10^13*B)*L^13*n^(u*((47/20)*(1-σ))) := by ring
      _  ≤  _ := by gcongr; unfold K; linarith
  · have hR0 : 0 ≤ rectangleScale Q T := by
      unfold rectangleScale
      exact mul_nonneg (mul_nonneg hScale0 (sq_nonneg _)) (by positivity)
    have hb := hRect Q hQ hT (by linarith only [hmid] : (7/12:ℝ) ≤ σ) hσ'
      (hGeom hrect.1 hrect.2) F hF
    refine hb.trans ?_
    exact mul_le_mul
      (show C ≤ K*L^13 from (show C ≤ K by dsimp [K]; linarith).trans
        (le_mul_of_one_le_right (by dsimp [K]; positivity) hL13))
      (hp _ (by have := sub_nonneg.mpr hσ'; positivity)
        hR0 hRn) (Real.rpow_nonneg hR0 _)
      (mul_nonneg hK0 (pow_nonneg (zero_le_one.trans hL) _))
  · have hb := hOrd Q hQ hT hσ hσ' F hF
    refine hb.trans ?_
    exact mul_le_mul
      (show D ≤ K*L^13 from (show D ≤ K by dsimp [K]; linarith).trans
        (le_mul_of_one_le_right (by dsimp [K]; positivity) hL13))
      (hp _ (by have := sub_nonneg.mpr hσ'; positivity) (by positivity) hQT)
      (by positivity) (by positivity)

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tagged_nonprincipal_box_count {P : ℕ}
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    {S : Finset (ZeroTag P)} (hS : S ⊆ selectedNonprincipal P F)
    {Q : ℕ} {T σ B : ℝ}
    (hData : ∀ i ∈ S, i.1.1.val+1  ≤  Q ∧ σ  ≤  i.2.re ∧ |i.2.im|  ≤  T)
    (hZero : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ P →
      χ.IsPrimitive → χ≠1 → ∀ z∈F r χ, regularizedL χ z=0)
    (hCount : ∀ (G : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ≠1 → ∀ z∈G r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z=0) →
      (∑ i∈selectedNonprincipal Q G, order i)  ≤  B) :
    (∑ i∈S,order i)  ≤  B := by
  let G (r : ℕ) (χ : DirichletCharacter ℂ r) :=
    (F r χ).filter (fun z => r ≤ P ∧ σ ≤ z.re ∧ |z.im| ≤ T)
  let e (i : S) : ZeroTag Q :=
    ⟨⟨⟨i.val.1.1.val,(hData i.val i.property).1⟩,i.val.1.2⟩,i.val.2⟩
  have he : Function.Injective e := by
    intro i j h
    rcases i with ⟨⟨⟨i,χ⟩,z⟩,hi⟩
    rcases j with ⟨⟨⟨j,ψ⟩,w⟩,hj⟩
    have hij : i=j := Fin.ext (congrArg (fun t : ZeroTag Q => (t.1.1).val) h)
    subst j
    have hχ : χ=ψ := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h)).2
    have hw : z=w := congrArg Sigma.snd h
    subst ψ
    subst w
    rfl
  have hSub : S.attach.image e ⊆ selectedNonprincipal Q G := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hz⟩ := mem_sigma.mp (hS i.property)
    have hChar := mem_nonprincipalFamily.mp hm
    exact mem_sigma.mpr ⟨mem_nonprincipalFamily.mpr hChar,
      mem_filter.mpr ⟨hz,i.val.1.1.isLt,(hData i.val i.property).2⟩⟩
  have hG (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (_hr : r ≤ Q)
      (hp : χ.IsPrimitive) (hne : χ≠1) (z : ℂ) (hz : z∈G r χ) :
      σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z=0 := by
    obtain ⟨hz,hr,hσ,hT⟩ := mem_filter.mp hz
    exact ⟨hσ,hT,hZero r χ hr hp hne z hz⟩
  calc
    _ = ∑ i ∈ S.attach.image e,order i := by
      rw [sum_image he.injOn]
      exact (sum_attach S (fun i => order i)).symm
    _  ≤  ∑ i ∈ selectedNonprincipal Q G,order i :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.cast_nonneg _)
    _  ≤  B := hCount G hG

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_nonprincipal_weighted_saving :
    ∃ C : ℝ,0<C ∧ ∀ (n X : ℝ) (P : ℕ),
      1<n → 2*gW.d6 ≤ n^(1/10000:ℝ) → n^(9999/10000:ℝ) ≤ X →
      (P:ℝ) ≤ n^(1/3:ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ P →
        χ.IsPrimitive → χ≠1 → ∀ z∈F r χ,
        (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ n^(9:ℝ) ∧
          n^(5009/10000:ℝ) ≤ (r:ℝ)*|z.im| ∧ regularizedL χ z=0) →
      (∑ i∈selectedNonprincipal P F,order i*
        (n^(1/2:ℝ)/(((i.1.1.val+1:ℕ):ℝ)*|i.2.im|)*X^(2*i.2.re-2)))  ≤
      C*(1+Real.log n)^13*n^(-1/2000:ℝ) := by
  obtain ⟨C,hC,hCount⟩ := high_nonprincipal_box_count
  refine ⟨((40000*900001*50001:ℕ):ℝ)*C,by positivity,?_⟩
  intro n X P hn hPad hX hP F hF
  let S := selectedNonprincipal P F
  let y (i : ZeroTag P) : ℝ := ((i.1.1.val+1:ℕ):ℝ)
  let v (i : ZeroTag P) : ℝ := |i.2.im|
  let s (i : ZeroTag P) : ℝ := i.2.re
  have hf (i : ZeroTag P) (hi : i∈S) :
      (1/2:ℝ) ≤ s i ∧ s i ≤ 1 ∧ 1 ≤ v i ∧ v i ≤ n^(9:ℝ) ∧
      n^(5009/10000:ℝ) ≤ y i*v i ∧ regularizedL i.1.2 i.2=0 := by
    obtain ⟨hi,hz⟩ := mem_sigma.mp hi
    obtain ⟨hp,hne⟩ := mem_nonprincipalFamily.mp hi
    exact hF _ i.1.2 i.1.1.isLt hp hne _ hz
  have hGeo (i : ZeroTag P) (hi : i∈S) :
      1 ≤ y i ∧ y i ≤ n^(1/3:ℝ) ∧ 1 ≤ v i ∧ v i ≤ n^(9:ℝ) ∧
        n^(5009/10000:ℝ) ≤ y i*v i ∧ (1/2:ℝ) ≤ s i ∧ s i ≤ 1 ∧ 0 ≤ order i := by
    obtain ⟨hS,hS',hV,hV',hT,_⟩ := hf i hi
    exact ⟨Nat.cast_le.mpr (Nat.succ_pos _),(Nat.cast_le.mpr i.1.1.isLt).trans hP,
      hV,hV',hT,hS,hS',Nat.cast_nonneg _⟩
  refine grid_saving S y v s order hn le_rfl highDensitySlope hX hC.le hGeo ?_ ?_
  swap
  · intro d t σ hd hd' ht ht' hDT hσ hσ'
    exact high_density_power_budget hd (hd'.trans (by norm_num)) ht ht' hDT hσ hσ'
  intro U hU d t σ hd hd' ht ht' hDT hσ hσ' hUV
  refine tagged_nonprincipal_box_count F hU ?_ ?_ (hCount n d t σ hn hPad hd (hd'.trans (by norm_num)) ht ht' hDT hσ hσ')
  · intro i hi
    obtain ⟨hD,hT,hR⟩ := hUV i hi
    exact ⟨Nat.le_floor hD,hR,hT⟩
  · intro r _ χ hr hp hne z hz
    exact (hF r χ hr hp hne z hz).2.2.2.2.2

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def principalSlope (_d _t σ : ℝ) : ℝ :=
  if σ ≤ 17/25 then 1 else 3*(1-σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem principal_box_power {d t σ : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 0+1/100000)
    (hL : 5009/10000 ≤ d+t) (hσ' : σ ≤ 1) :
    (1/2:ℝ)-d-t+1/5000-(9999/5000)*(1-σ)+(2*d+t+1/10000)*principalSlope d t σ ≤ -1/2000 := by
  unfold principalSlope
  split_ifs with hσ
  · linarith only [hd',hσ]
  · let e := 1-σ
    let z := d+t-5009/10000
    have he : 0 ≤ e := sub_nonneg.mpr hσ'
    have hE : 3*e ≤ 1 := by dsimp [e]; linarith only [hσ]
    have hz : 0 ≤ z := by dsimp [z]; linarith only [hL]
    have h := mul_nonneg (sub_nonneg.mpr hE) hz
    have hb := mul_nonneg (show 0≤(1/100000:ℝ)-d by linarith only [hd']) he
    dsimp [e,z] at h hb he
    nlinarith only [h,hb,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem high_principal_box_count :
    ∃ C : ℝ,0<C ∧ ∀ (n d t σ : ℝ), 1<n → 2*gW.d6 ≤ n^(1/10000:ℝ) →
      0 ≤ d → d ≤ 0+1/100000 → 0 ≤ t → t ≤ 901/100 → 5009/10000 ≤ d+t →
      1/2 ≤ σ → σ ≤ 1 → ∀ (S : Finset ℂ),
      (∀ z∈S, σ ≤ z.re ∧ |z.im| ≤ n^t ∧ regularizedL (1:DirichletCharacter ℂ 1) z=0) →
      (∑ z∈S,(analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z:ℝ)) ≤
        C*(1+Real.log n)^13*n^((2*d+t+1/10000)*principalSlope d t σ) := by
  obtain ⟨C,hC,hCnt⟩ := regularized_principal_finite_count_three
  let D := 39 / Real.log (14/13)
  have hD : 0 < D := by
    unfold D
    exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  let K := 10*D+10^13*C
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n d t σ hn hpad hd hd' ht ht' hDT hσ hσ' S hS
  let T := n^t
  let L := 1+Real.log n
  let u := 2*d+t+1/10000
  have hn0 := zero_lt_one.trans hn
  obtain ⟨_,hT,_,_,_,_,_⟩ :=
    box_scale_geometry hn hd (hd'.trans (by norm_num)) ht ht' hDT hpad
  have hLog : Real.log T ≤ 10*L := by
    unfold L T
    rw [Real.log_rpow hn0]
    nlinarith only [ht',Real.log_nonneg hn.le,
      mul_nonneg (show 0 ≤ 10-t by linarith only [ht']) (Real.log_nonneg hn.le)]
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_nonneg hn.le]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hP : T ≤ n^u := Real.rpow_le_rpow_of_exponent_le hn.le (by unfold u; linarith)
  have hT0 : 0<T := zero_lt_two.trans_le hT
  have hG : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
  have hM (a : ℝ) (ha : 0 ≤ a) : T^a ≤ n^(u*a) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow hT0.le hP ha
  change _ ≤ K*L^13*n^(u*principalSlope d t σ)
  unfold principalSlope
  split_ifs with h
  · have hcnt := regularized_principal_finite_count_total hT hσ S hS
    have hf : L ≤ L^13 := le_self_pow₀ hL (by decide)
    calc
      _ ≤ D*T*Real.log T := hcnt
      _ ≤ D*n^u*(10*L) := by gcongr
      _ = (10*D)*L*n^(u*1) := by rw [mul_one]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by unfold K; linarith) hf hL0 (by unfold K; positivity)
  · have ha : 0 ≤ 3*(1-σ) := mul_nonneg (by norm_num) (sub_nonneg.mpr hσ')
    have hcnt := hCnt hT hσ hσ' S hS
    calc
      _ ≤ C*T^(3*(1-σ))*(Real.log T)^13 := hcnt
      _ ≤ C*n^(u*(3*(1-σ)))*(10*L)^13 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM _ ha) hC.le)
          (pow_le_pow_left₀ hG hLog 13) (by positivity) (by positivity)
      _ = (10^13*C)*L^13*n^(u*(3*(1-σ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_principal_weighted_saving :
    ∃ C : ℝ,0<C ∧ ∀ (n X : ℝ), 1<n → 2*gW.d6 ≤ n^(1/10000:ℝ) → n^(9999/10000:ℝ) ≤ X →
      ∀ S : Finset ℂ,
      (∀ z ∈ S, (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ n^(9:ℝ) ∧
        n^(5009/10000:ℝ) ≤ |z.im| ∧ regularizedL (1:DirichletCharacter ℂ 1) z=0) →
      (∑ z ∈ S,(analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z:ℝ)*
        (n^(1/2:ℝ)/|z.im| *X^(2*z.re-2))) ≤ C*(1+Real.log n)^13*n^(-1/2000:ℝ) := by
  obtain ⟨C,hC,hCnt⟩ := high_principal_box_count
  refine ⟨((40000*900001*50001:ℕ):ℝ)*C,by positivity,?_⟩
  intro n X hn hpad hX S hS
  let m (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z
  have hGeo (z : ℂ) (hz : z∈S) :
      (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ n^(0:ℝ) ∧ 1 ≤ |z.im| ∧ |z.im| ≤ n^(9:ℝ) ∧
      n^(5009/10000:ℝ) ≤ (1:ℝ)*|z.im| ∧ (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ m z := by
    obtain ⟨hlo,hhi,hm,hM,hP,_⟩ := hS z hz
    simp only [le_refl,Real.rpow_zero,true_and,one_mul]
    exact ⟨hm,hM,hP,hlo,hhi,Nat.cast_nonneg _⟩
  have hN := grid_saving S (fun _ => (1:ℝ)) (fun z => |z.im|) Complex.re m
    hn (by norm_num : (0:ℝ) ≤ 1/3) principalSlope hX hC.le hGeo
    (by
      intro U hU d t σ hd hd' ht ht' hDT hσ hσ' hUV
      exact hCnt n d t σ hn hpad hd hd' ht ht' hDT hσ hσ' U
        (fun z hz => ⟨(hUV z hz).2.2,(hUV z hz).2.1,(hS z (hU hz)).2.2.2.2.2⟩))
    (fun hd hd' _ _ hDT _ hσ' => principal_box_power hd hd' hDT hσ')
  simpa only [m,one_mul] using hN

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset MeasureTheory Goldbach GoldbachTwistedMellin
open scoped Classical Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem logHeight_le_of_level_and_ordinate {q Q : ℕ} [NeZero q]
    {s t : ℝ} (hqQ : q ≤ Q) (h : |s| ≤ |t|) : logHeight q s ≤ logHeight Q t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  unfold logHeight
  apply Real.log_le_log (by positivity)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hqQ' (by norm_num)) (by linarith only [h])
    (by positivity) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unit_height_multiplicity_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Q : ℕ), q ≤ Q →
        ∀ (T : ℝ), 0 ≤ T → ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, 1/2 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ T) →
        ∀ y : ℝ,
          (∑ z ∈ Z.filter (fun z => y ≤ z.im ∧ z.im ≤ y + 1),
            (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ C * logHeight Q (T+2) := by
  classical
  obtain ⟨C, hC, hslice⟩ := unconditional_right_slice_count
  refine ⟨C, hC, ?_⟩
  intro q _ χ Q hqQ T hT Z hZ y
  let S := Z.filter (fun z => y ≤ z.im ∧ z.im ≤ y+1)
  change (∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    have hz' := mem_filter.mp hz
    have hzT := abs_le.mp (hZ z hz'.1).2.2
    have hwindow := hz'.2
    have hy : |y+1/2| ≤ |T+2| := by
      rw [abs_of_nonneg (by linarith only [hT] : 0 ≤ T+2)]
      exact abs_le.mpr ⟨by linarith only [hwindow.2, hzT.1], by linarith only [hwindow.1, hzT.2]⟩
    have hmem (w : ℂ) (hw : w ∈ S) : 1/2 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im-(y+1/2)| ≤ 1 := by
      obtain ⟨hwZ, hwl, hwh⟩ := mem_filter.mp hw
      exact ⟨(hZ w hwZ).1, (hZ w hwZ).2.1, abs_le.mpr ⟨by linarith only [hwl], by linarith only [hwh]⟩⟩
    exact (hslice q χ (y+1/2) S hmem).trans
      (mul_le_mul_of_nonneg_left (logHeight_le_of_level_and_ordinate hqQ hy) hC.le)
  · have : NeZero Q := ⟨((NeZero.pos q).trans_le hqQ).ne'⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact mul_nonneg hC.le (zero_le_one.trans (logHeight_ge_one Q _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unit_abs_height_weight {ι : Type*} (S : Finset ι) (height c : ι → ℝ) {B : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i)
    (hunit : ∀ t : ℝ, (∑ i ∈ S.filter (fun i => t ≤ height i ∧ height i ≤ t+1), c i) ≤ B)
    (t : ℝ) :
    (∑ i ∈ S.filter (fun i => t ≤ |height i| ∧ |height i| ≤ t+1), c i) ≤ 2*B := by
  classical
  let L := S.filter (fun i => t ≤ height i ∧ height i ≤ t+1)
  let R := S.filter (fun i => -t-1 ≤ height i ∧ height i ≤ (-t-1)+1)
  have hsub : S.filter (fun i => t ≤ |height i| ∧ |height i| ≤ t+1) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hiS, h⟩ := mem_filter.mp hi
    apply mem_union.mpr
    rcases le_or_gt 0 (height i) with hh | hh
    · exact Or.inl (mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hh] using h⟩)
    · rw [abs_of_neg hh] at h
      exact Or.inr (mem_filter.mpr ⟨hiS, ⟨by linarith [h.2], by linarith [h.1]⟩⟩)
  calc
    _ ≤ ∑ i ∈ L ∪ R, c i := sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hc i ((mem_union.mp hi).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)))
    _ ≤ (∑ i ∈ L, c i) + ∑ i ∈ R, c i := by
      have he := sum_union_inter (f := c) (s₁ := L) (s₂ := R)
      have hI : 0 ≤ ∑ i ∈ L ∩ R, c i := sum_nonneg (fun i hi => hc i (mem_filter.mp (mem_inter.mp hi).1).1)
      linarith
    _ ≤ _ := by linarith [hunit t, hunit (-t-1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem finite_height_reciprocal {ι : Type*} (S : Finset ι) (h m : ι → ℝ)
    {B M : ℝ} (hM : 1≤M) (hB : 0≤B)
    (hh : ∀ i ∈ S,1≤h i ∧ h i≤M) (hm : ∀ i ∈ S,0 ≤ m i)
    (hUnit : ∀ t, (∑ i ∈ S.filter (fun i => t≤h i ∧ h i≤t+1),m i)≤B) :
    (∑ i ∈ S,m i/(h i)) ≤ B*(1+Real.log M) := by
  let F (i : ι) := ⌊h i⌋₊
  let Q : Finset ℕ := Icc 1 ⌊M⌋₊
  have hF (i : ι) (hi : i∈S) : F i∈Q := by
    exact mem_Icc.mpr ⟨Nat.le_floor (by simpa using (hh i hi).1),Nat.floor_mono (hh i hi).2⟩
  have hEq := sum_fiberwise_of_maps_to hF (fun i => m i/h i)
  rw [←hEq]
  calc
    _ ≤ ∑ k ∈ Q,B*(k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      let U := S.filter (fun i => F i=k)
      have hk0 : 0<(k:ℝ) := by exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hk).1)
      have hbound (i : ι) (hi : i∈U) : (k:ℝ)≤h i ∧ h i≤(k:ℝ)+1 := by
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        rw [←he]
        exact ⟨Nat.floor_le (zero_le_one.trans (hh i hi).1),(Nat.lt_floor_add_one _).le⟩
      have hsub : U ⊆ S.filter (fun i => (k:ℝ)≤h i ∧ h i≤(k:ℝ)+1) :=
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hbound i hi⟩
      have hs : (∑ i ∈ U,m i)≤B :=
        (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hm i (mem_filter.mp hi).1)).trans (hUnit k)
      calc
        (∑ i ∈ U,m i/(h i)) ≤ ∑ i ∈ U,m i*(k:ℝ)⁻¹ := by
          apply sum_le_sum
          intro i hi
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hk0 (hbound i hi).1) (hm i (mem_filter.mp hi).1)
        _ = (∑ i ∈ U,m i)*(k:ℝ)⁻¹ := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = B*(harmonic ⌊M⌋₊:ℝ) := by
      rw [←mul_sum]
      simp only [Q,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log ⌊M⌋₊).trans (add_le_add_right
          (Real.log_le_log (by exact_mod_cast Nat.le_floor hM) (Nat.floor_le (zero_le_one.trans hM))) 1)) hB

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem finite_nonstationary_sq {ι : Type*} (S : Finset ι) (m h b : ι → ℝ)
    (K : ι → ℂ) {X D : ℝ} (hX : 0≤X) (hD : 0≤D)
    (hh : ∀ i ∈ S,0<h i) (hm : ∀ i ∈ S,0 ≤ m i)
    (hb : ∀ i ∈ S,0≤b i)
    (hK : ∀ i ∈ S,‖K i‖≤20*X*b i/(h i))
    (hMass : (∑ i ∈ S,m i/(h i))≤D) :
    ‖∑ i ∈ S,(m i:ℂ)*K i‖^2 ≤ 400*X^2*D*(∑ i ∈ S,m i*b i^2/(h i)) := by
  let w (i : ι) := m i/(h i)
  have hw (i : ι) (hi : i∈S) : 0≤w i := div_nonneg (hm i hi) (hh i hi).le
  have ha (i : ι) (hi : i∈S) : 0≤w i*b i := mul_nonneg (hw i hi) (hb i hi)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r:=fun i => w i*b i)
    (f:=w) (g:=fun i => w i*(b i)^2) hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by rw [mul_pow,←mul_assoc,←pow_two])
  have hnorm : ‖∑ i ∈ S,(m i:ℂ)*K i‖ ≤ 20*X*(∑ i ∈ S,w i*b i) := calc
    _ ≤ ∑ i ∈ S,‖(m i:ℂ)*K i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S,(20*X)*(w i*b i) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm i hi)]
      refine (mul_le_mul_of_nonneg_left (hK i hi) (hm i hi)).trans_eq ?_
      dsimp [w]
      ring
    _ = _ := by rw [mul_sum]
  calc
    _ ≤ (20*X*(∑ i ∈ S,w i*b i))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (400*X^2)*(∑ i ∈ S,w i*b i)^2 := by ring
    _ ≤ (400*X^2)*((∑ i ∈ S,w i)*(∑ i ∈ S,w i*(b i)^2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (400*X^2)*(D*(∑ i ∈ S,w i*(b i)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass
        (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))) (by positivity)
    _ = _ := by
      have h (i : ι) : w i*(b i)^2=m i*b i^2/(h i) := by dsimp [w]; ring
      simp_rw [h]
      ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem continuous_sharpTransform {a b : ℝ} (ha : 0 < a) (hab : a+1≤b) (z : ℂ) :
    Continuous (fun t : ℝ => GoldbachTwistedMellin.transform a b t z) := by
  let f (t x : ℝ) := (taper a b x : ℂ) *
    (GoldbachTwistedMellin.phase t x * ((max (a/2) x : ℝ) : ℂ)^(z-1))
  have hp : Continuous (fun x : ℝ => ((max (a/2) x : ℝ) : ℂ)^(z-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : 0 < max (a/2) x := (half_pos ha).trans_le (le_max_left _ _)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).comp
      (continuous_const.max continuous_id).continuousAt
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry
    have ht : Continuous (fun p : ℝ × ℝ => (taper a b p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
    have hphase : Continuous (fun p : ℝ × ℝ => GoldbachTwistedMellin.phase p.1 p.2) := by
      unfold GoldbachTwistedMellin.phase
      fun_prop
    exact ht.mul (hphase.mul (hp.comp continuous_snd))
  have he (t : ℝ) : GoldbachTwistedMellin.transform a b t z = ∫ x in a..(b+1),f t x := by
    rw [transform_eq_taper_integral ha hab]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a≤b+1)] at hx
    simp only [f,density,max_eq_right (show a/2≤x by linarith only [hx.1,ha])]
  simp_rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a (b+1)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def residue {r : ℕ} [NeZero r] (a b : ℝ)
    (χ : DirichletCharacter ℂ r) (Z : Finset ℂ) (t : ℝ) : ℂ :=
  ∑ z ∈ Z, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    GoldbachTwistedMellin.transform a b (2*Real.pi*t) z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_residue {r : ℕ} [NeZero r] {a b : ℝ} (ha : 0<a) (hab : a+1≤b)
    (χ : DirichletCharacter ℂ r) (Z : Finset ℂ) : Continuous (residue a b χ Z) := by
  apply continuous_finsetSum
  intro z _
  exact ((continuous_sharpTransform ha hab z).comp
    (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t))).const_mul _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_residue_per_character :
    ∃ K : ℝ, 0<K ∧ ∀ (n X a b H : ℝ) (r : ℕ) [NeZero r],
      2≤n → 1≤X → X≤n → X≤a → a+1≤b → b+1≤2*X → (r:ℝ)≤n → 0≤H →
      ∀ (χ : DirichletCharacter ℂ r) (Z : Finset ℂ),
        (∀ z ∈ Z, (1/2:ℝ)≤z.re ∧ z.re≤1 ∧ 1≤|z.im| ∧ |z.im|≤n^9 ∧ 32*H/r≤|z.im|) →
      GoldbachOuterConductor.bandEnergy (residue a b χ Z) (H/((r:ℝ)*n)) ≤
        K*(1+Real.log n)^2*X*
          (∑ z ∈ Z, H/((r:ℝ)*|z.im|)*
            ((analyticOrderNatAt (regularizedL χ) z:ℝ)*X^(2*z.re-2))) := by
  obtain ⟨C,hC,hCount⟩ := unit_height_multiplicity_bound
  refine ⟨176000*C,by positivity,?_⟩
  intro n x a b H r _ hn hx hxn hxa hab hb hrn hH χ Z hZ
  let L := 1+Real.log n
  let R := H/((r:ℝ)*n)
  let m (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  let A (z : ℂ) := x^(z.re-1)
  have hn0 : 0<n := by linarith
  have hx0 : 0<x := by linarith
  have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hR : 0≤R := by positivity
  have hL : 1≤L := by
    unfold L
    linarith only [Real.log_nonneg (show 1≤n by linarith)]
  have hRec : (∑ z∈Z,m z / |z.im|) ≤ 220*C*L^2 := by
    have hUnit := hCount r χ r le_rfl (n^9) (by positivity) Z
      (fun z hz => ⟨(hZ z hz).1,(hZ z hz).2.1.trans (by norm_num),(hZ z hz).2.2.2.1⟩)
    have hLog : Goldbach.logHeight r (n^9+2) ≤ 11*L := by
      unfold Goldbach.logHeight
      rw [abs_of_nonneg (by positivity : 0 ≤ n^9+2)]
      have hp : 4≤n^9 := (show (4:ℝ)≤(2:ℝ)^9 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn _)
      have hg : 2*(r:ℝ)*(n^9+2+2)≤(2*n)^10 := calc
        _ ≤ (2*n)*(2*n^9) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith only [show 0≤n^10 by positivity]
      have hh := Real.log_le_log (by positivity : 0 < 2*(r:ℝ)*(n^9+2+2)) hg
      rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) hn0.ne'] at hh
      rw [show (2:ℝ)+(n^9+2)=n^9+2+2 by ring]
      unfold L
      norm_num only [Nat.cast_ofNat] at hh
      linarith only [hh, Real.log_two_lt_d9,Real.log_nonneg (show 1≤n by linarith)]
    have hu (t : ℝ) : ∑ z∈Z.filter (fun z => t≤z.im ∧ z.im≤t+1),m z ≤ C*(11*L) :=
      (hUnit t).trans (mul_le_mul_of_nonneg_left hLog hC.le)
    have hh := finite_height_reciprocal Z (fun z => |z.im|) m
      (show 1≤n^9 by exact one_le_pow₀ (by linarith))
      (show 0≤2*(C*(11*L)) by positivity)
      (fun z hz => ⟨(hZ z hz).2.2.1,(hZ z hz).2.2.2.1⟩) (fun _ _ => Nat.cast_nonneg _)
      (unit_abs_height_weight Z Complex.im m (fun _ _ => Nat.cast_nonneg _) hu)
    refine hh.trans ?_
    rw [Real.log_pow]
    calc
      _ ≤ (2*(C*(11*L)))*(10*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold L
        push_cast
        linarith only [Real.log_nonneg (show 1≤n by linarith)]
      _ = _ := by ring
  let M := (400*x^2*(220*C*L^2))*(∑ z∈Z,m z*(A z)^2/|z.im|)
  have hM : 0≤M := by unfold M; positivity
  have hpt (t : ℝ) (ht : t∈Set.Icc (-R) R) : ‖residue a b χ Z t‖^2≤M := by
    let γ := 2*Real.pi*t
    have ht' : |t|≤R := abs_le.mpr ht
    have h4 : 4*(2*Real.pi)≤32 := by linarith only [Real.pi_lt_four]
    have hγ : 4 * |γ| * x ≤ 32*H/r := by
      rw [show |γ|=(2*Real.pi)*|t| by unfold γ; rw [abs_mul,abs_of_nonneg (by positivity)] ]
      calc
        _ = (4*(2*Real.pi))*(|t| * x) := by ring
        _ ≤ 32*(R*n) := mul_le_mul h4 (mul_le_mul ht' hxn hx0.le hR) (by positivity) (by norm_num)
        _ = _ := by dsimp [R]; field_simp
    have hP (z : ℂ) (hz : z∈Z) :
        ‖GoldbachTwistedMellin.transform a b γ z‖≤20*x*A z/|z.im| := by
      obtain ⟨hβ,hβ',ht,_,hcut⟩ := hZ z hz
      have hz0 : 0 < |z.im| := zero_lt_one.trans_le ht
      have hMode := (norm_window_modes hx0 hxa hab hb γ z (by linarith only [hβ]) hβ').2.2
        hz0 (hγ.trans hcut)
      refine hMode.trans_eq ?_
      have he : x^z.re=x*A z := by
        rw [show z.re=1+(z.re-1) by ring,Real.rpow_add hx0,Real.rpow_one]
      rw [he]
      ring
    have hh := finite_nonstationary_sq Z m (fun z => |z.im|) A
      (fun z => GoldbachTwistedMellin.transform a b γ z) hx0.le
      (show 0≤220*C*L^2 by positivity)
      (fun z hz => zero_lt_one.trans_le (hZ z hz).2.2.1)
      (fun z _ => Nat.cast_nonneg _) (fun z _ => by unfold A; positivity) hP hRec
    simpa only [residue,M,m,Complex.ofReal_natCast,γ] using hh
  have hCont := continuous_residue (hx0.trans_le hxa) hab χ Z
  have hInt : GoldbachOuterConductor.bandEnergy (residue a b χ Z) R≤(2*R)*M := by
    unfold GoldbachOuterConductor.bandEnergy
    refine (setIntegral_mono_on (hCont.norm.pow 2).integrableOn_Icc
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hpt).trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self hR),smul_eq_mul]
    ring
  refine hInt.trans ?_
  have hR' : R≤H/((r:ℝ)*x) :=
    div_le_div_of_nonneg_left hH (mul_pos hr0 hx0) (mul_le_mul_of_nonneg_left hxn hr0.le)
  calc
    _ ≤ (2*(H/((r:ℝ)*x)))*M := by gcongr
    _ = _ := by
      have hAeq (z : ℂ) : (A z)^2=x^(2*z.re-2) := by
        dsimp only [A]
        rw [←Real.rpow_mul_natCast hx0.le]
        congr 1
        push_cast
        ring
      unfold M
      simp_rw [hAeq]
      change _ = (176000*C*L^2*x)*(∑ z∈Z,H/((r:ℝ)*|z.im|)*(m z*x^(2*z.re-2)))
      simp only [←mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have hHz : 0 < |z.im| := zero_lt_one.trans_le (hZ z hz).2.2.1
      field_simp [hHz.ne'] <;> ring

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tagged_sum_reindex {A : Type*} [AddCommMonoid A] (P : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (f : (r : ℕ) → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i∈selected P F,f (i.1.1.val+1) i.1.2 i.2) =
      ∑ r∈Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive),∑ z∈F r χ,f r χ z := by
  let M (r : ℕ) := ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun χ => χ.IsPrimitive),∑ z∈F r χ,f r χ z
  have hI : Icc 1 P=Ico 1 (P+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  calc
    _ = ∑ u : Fin P, M (u.val+1) := by
      rw [selected,sum_sigma,primitiveFamily,sum_filter,Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      simp only [M,sum_filter]
    _ = ∑ k ∈ range P,M (k+1) := Fin.sum_univ_eq_sum_range (fun x => M (x+1)) P
    _ = _ := by
      change _ = ∑ r∈Icc 1 P,M r
      rw [hI,sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel,Nat.add_comm 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem selected_weight_split {A : Type*} [AddCommMonoid A] (P : ℕ) (hP : 1 ≤ P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (f : (r : ℕ) → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i∈selected P F,f (i.1.1.val+1) i.1.2 i.2) =
      (∑ i∈selectedNonprincipal P F,f (i.1.1.val+1) i.1.2 i.2) +
        ∑ z∈F 1 1,f 1 1 z := by
  let c₀ : CharacterTag P := ⟨⟨0,zero_lt_one.trans_le hP⟩,(1:DirichletCharacter ℂ 1)⟩
  have hc : c₀∉nonprincipalFamily P := by simp [mem_nonprincipalFamily,c₀]
  have hEq : primitiveFamily P=insert c₀ (nonprincipalFamily P) := by
    ext i
    simp only [primitiveFamily,mem_filter,mem_univ,true_and,mem_insert,mem_nonprincipalFamily]
    constructor
    · intro hp
      by_cases hne : i.2≠1
      · exact Or.inr ⟨hp,hne⟩
      · left
        rcases i with ⟨r,χ⟩
        change ¬χ≠1 at hne
        have he : χ=1 := not_ne_iff.mp hne
        subst χ
        change (1:DirichletCharacter ℂ (r.val+1)).conductor=r.val+1 at hp
        rw [DirichletCharacter.conductor_one] at hp
        have hr0 : r.val=0 := by omega
        have hr : r=(⟨0,zero_lt_one.trans_le hP⟩:Fin P) := Fin.ext hr0
        cases hr
        rfl
    · rintro (rfl|⟨hp,_⟩)
      · exact DirichletCharacter.conductor_one
      · exact hp
  rw [selected,selectedNonprincipal,sum_sigma,sum_sigma,hEq,sum_insert hc,add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def highResidueAt (a b : ℝ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ → ℂ :=
  if hr : r≠0 then @residue r ⟨hr⟩ a b χ (F r χ) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_highResidueAt {a b : ℝ} (ha : 0<a) (hab : a+1  ≤  b)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (r : ℕ) (χ : DirichletCharacter ℂ r) :
    Continuous (highResidueAt a b F r χ) := by
  by_cases hr : r=0
  · simp [highResidueAt,hr]
    exact continuous_const
  · simpa only [highResidueAt,dite_eq_left hr] using @continuous_residue r ⟨hr⟩ a b ha hab χ (F r χ)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitive_high_residue_energy :
    ∃ C : ℝ,0<C ∧ ∀ (n X a b H : ℝ) (P : ℕ),
      2  ≤  n → 2*gW.d6  ≤  n^(1/10000:ℝ) → 32  ≤  n^(1/1000:ℝ) →
      n^(9999/10000:ℝ)  ≤  X → X  ≤  n → X  ≤  a → a+1  ≤  b → b+1  ≤  2*X →
      n^(4999/10000:ℝ)  ≤  H → H  ≤  n^(1/2:ℝ) → 1  ≤  P → (P:ℝ)  ≤  n^(1/3:ℝ) →
      ∀ F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ,
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ P →
        χ.IsPrimitive → ∀ z∈F r χ,
        (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ n^9 ∧
        n^(1/1000:ℝ)*H/(r:ℝ) < |z.im| ∧ regularizedL χ z=0) →
      (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        GoldbachOuterConductor.bandEnergy (highResidueAt a b F r χ) (H/((r:ℝ)*n)))  ≤
        C*X*(1+Real.log n)^15*n^(-1/2000:ℝ) := by
  obtain ⟨A,hA,hNp⟩ := high_nonprincipal_weighted_saving
  obtain ⟨B,hB,hPr⟩ := high_principal_weighted_saving
  obtain ⟨D,hD,hEnergy⟩ := high_residue_per_character
  refine ⟨D*(A+B),by positivity,?_⟩
  intro n X a b H P hn hpad hpush hX hXn hXa hab hb hH hH' hP hPn F hF
  let L := 1+Real.log n
  have hn1 : 1<n := by linarith only [hn]
  have hn0 := zero_lt_one.trans hn1
  have hX1 : 1 ≤ X := (Real.one_le_rpow hn1.le (by norm_num)).trans hX
  have hH0 : 0<H := (Real.rpow_pos_of_pos hn0 _).trans_le hH
  have hrn {r : ℕ} (hr : r ≤ P) : (r:ℝ) ≤ n^(1/3:ℝ) := (Nat.cast_le.mpr hr).trans hPn
  have hL0 : 0 ≤ L := by unfold L; linarith only [Real.log_nonneg hn1.le]
  have hgeo (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hr : r ≤ P)
      (hp : χ.IsPrimitive) (z : ℂ) (hz : z∈F r χ) :
      (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ n^9 ∧
        n^(5009/10000:ℝ) ≤ (r:ℝ)*|z.im| ∧ 32*H/r ≤ |z.im| ∧ regularizedL χ z=0 := by
    obtain ⟨hl,hu,hcap,hhi,hz0⟩ := hF r χ hr hp z hz
    have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have hprod : n^(5009/10000:ℝ) ≤ (r:ℝ)*|z.im| := calc
      _ = n^(1/1000:ℝ)*n^(4999/10000:ℝ) := by rw [←Real.rpow_add hn0] <;> norm_num
      _  ≤  n^(1/1000:ℝ)*H := mul_le_mul_of_nonneg_left hH (by positivity)
      _  ≤  _ := (show n^(1/1000:ℝ)*H ≤ |z.im| * (r:ℝ) from ((div_lt_iff₀ hr0).mp hhi).le).trans_eq (mul_comm ..)
    refine ⟨hl,hu,?_,hcap,hprod,?_,hz0⟩
    · apply le_of_mul_le_mul_left _ hr0
      rw [mul_one]
      exact (hrn hr).trans ((Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)).trans hprod)
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpush hH0.le) hr0.le).trans hhi.le
  let f (r : ℕ) (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    if hr : r≠0 then
      let _ : NeZero r := ⟨hr⟩
      (analyticOrderNatAt (regularizedL χ) z:ℝ)*
        (n^(1/2:ℝ)/((r:ℝ)*|z.im|)*X^(2*z.re-2))
    else 0
  have hWeight :
      (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        ∑ z∈F r χ,f r χ z)  ≤  (A+B)*L^13*n^(-1/2000:ℝ) := by
    rw [←tagged_sum_reindex P F f,selected_weight_split P hP F f]
    have hA' := hNp n X P hn1 hpad hX hPn F (fun r _ χ hr hp _ z hz => by
      obtain ⟨hl,hu,h1,hc,hd,_,hz0⟩ := hgeo r χ hr hp z hz
      exact ⟨hl,hu,h1,by simpa only [Real.rpow_ofNat] using hc,hd,hz0⟩)
    have hB' := hPr n X hn1 hpad hX (F 1 1) (fun z hz => by
      obtain ⟨hl,hu,h1,hc,hd,_,hz0⟩ :=
        hgeo 1 1 hP DirichletCharacter.conductor_one z hz
      exact ⟨hl,hu,h1,by simpa only [Real.rpow_ofNat] using hc,
        by simpa only [Nat.cast_one,one_mul] using hd,hz0⟩)
    have hsum := add_le_add hA' hB'
    simpa only [f,order,dite_eq_left (Nat.succ_ne_zero _),Nat.cast_one,one_mul,L,add_mul] using hsum
  calc
    _  ≤  ∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        (D*L^2*X)*(∑ z∈F r χ,f r χ z) := by
      apply sum_le_sum
      intro r hr
      have hrP := (mem_Icc.mp hr).2
      let _ : NeZero r := ⟨(show 0<r from (mem_Icc.mp hr).1).ne'⟩
      have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
      have hnr : (r:ℝ) ≤ n := (hrn hrP).trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1.le
          (show (1/3:ℝ) ≤ 1 by norm_num))
      apply sum_le_sum
      intro χ hχ
      have hp := (mem_filter.mp hχ).2
      rw [highResidueAt,dite_eq_left (NeZero.ne r)]
      refine (hEnergy n X a b H r hn hX1 hXn hXa hab hb hnr hH0.le χ (F r χ) ?_).trans ?_
      · intro z hz
        obtain ⟨hl,hu,h1,hc,_,hphase,_⟩ := hgeo r χ hrP hp z hz
        exact ⟨hl,hu,h1,hc,hphase⟩
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro z hz
        dsimp only [f]
        rw [dite_eq_left (NeZero.ne r)]
        have hh := div_le_div_of_nonneg_right hH' (show 0 ≤ (r:ℝ)*|z.im| by positivity)
        exact (mul_le_mul_of_nonneg_right hh
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hX1) _))).trans_eq (by ring)
    _ = (D*L^2*X)*(∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive),∑ z∈F r χ,f r χ z) := by simp only [mul_sum]
    _  ≤  (D*L^2*X)*((A+B)*L^13*n^(-1/2000:ℝ)) := mul_le_mul_of_nonneg_left hWeight (by positivity)
    _ = _ := by change _=D*(A+B)*X*L^15*n^(-1/2000:ℝ); ring

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin GoldbachOuterConductor
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedHighResidue {q : ℕ} [NeZero q] (a b : ℝ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (u : (ZMod q)ˣ) (t : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, highResidueAt a b F χ.conductor χ.primitiveCharacter t *
    additiveWeight (u:ZMod q) χ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_liftedHighResidue {q : ℕ} [NeZero q] {a b : ℝ}
    (ha : 0<a) (hab : a+1 ≤ b)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (u : (ZMod q)ˣ) :
    Continuous (liftedHighResidue a b F u) := by
  apply continuous_finsetSum
  intro χ _
  exact (continuous_highResidueAt ha hab F χ.conductor χ.primitiveCharacter).mul_const _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unit_high_residue_energy_le {q : ℕ} [NeZero q] {a b : ℝ}
    (ha : 0<a) (hab : a+1 ≤ b)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (R : ℝ) :
    (∑ u : (ZMod q)ˣ,bandEnergy (liftedHighResidue a b F u) R)  ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ)/q.totient*
        bandEnergy (highResidueAt a b F χ.conductor χ.primitiveCharacter) R := by
  simp only [bandEnergy,←integral_const_mul]
  rw [←integral_finsetSum,←integral_finsetSum]
  · apply integral_mono
    · exact integrable_finsetSum _ (fun u _ =>
        ((continuous_liftedHighResidue ha hab F u).norm.pow 2).integrableOn_Icc)
    · exact integrable_finsetSum _ (fun χ _ =>
        (((continuous_highResidueAt ha hab F χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).integrableOn_Icc)
    · intro t
      exact GoldbachOuterSkirt.outer_arc_character_energy
        (fun χ => highResidueAt a b F χ.conductor χ.primitiveCharacter t)
  · intro χ _
    exact (((continuous_highResidueAt ha hab F χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).integrableOn_Icc
  · intro u _
    exact ((continuous_liftedHighResidue ha hab F u).norm.pow 2).integrableOn_Icc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def levelHighEnergy (a b R : ℝ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (q : ℕ) : ℝ :=
  if hq : q≠0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ,bandEnergy (liftedHighResidue a b F u) R
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lifted_high_residue_energy_le {n a b H : ℝ} (hn : 0<n)
    (ha : 0<a) (hab : a+1 ≤ b) (hH : 0<H) (P : ℕ) (hP : 1 ≤ P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    (∑ q∈Icc 1 P,levelHighEnergy a b (H/((q:ℝ)*n)) F q)  ≤
      (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*
        (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (highResidueAt a b F r χ) (H/((r:ℝ)*n))) := by
  let Y := (P:ℝ)*n/H
  have hP0 : 0<(P:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hP)
  have hY : 0<Y := by unfold Y; positivity
  have hR (q : ℕ) (hq : 1 ≤ q) : (P:ℝ)/((q:ℝ)*Y)=H/((q:ℝ)*n) := by
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hq)
    unfold Y
    field_simp
  have hmajor := primitive_major_energy_le P Y hY (highResidueAt a b F)
    (continuous_highResidueAt ha hab F)
  calc
    _ ≤ ∑ q∈Icc 1 P,∑ χ : DirichletCharacter ℂ q,
        (χ.conductor:ℝ)/q.totient *
          bandEnergy (highResidueAt a b F χ.conductor χ.primitiveCharacter) ((P:ℝ)/((q:ℝ)*Y)) := by
      apply sum_le_sum
      intro q hq
      let _ : NeZero q := ⟨(show 0<q from (mem_Icc.mp hq).1).ne'⟩
      rw [levelHighEnergy,dite_eq_left (NeZero.ne q),hR q (mem_Icc.mp hq).1]
      exact unit_high_residue_energy_le ha hab F _
    _ ≤ (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*
        (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (highResidueAt a b F r χ) ((P:ℝ)/((r:ℝ)*Y))) := hmajor
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro r hr
      rw [hR r (mem_Icc.mp hr).1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lift_weight_le_log {n : ℝ} (hn : 2 ≤ n) {P : ℕ} (hP : 1 ≤ P) (hPn : (P:ℝ) ≤ n) :
    4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P  ≤  4*(1+Real.log n)^2 := by
  have hP0 : 0<(P:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hP)
  have hP1 : 1 ≤ (P:ℝ) := Nat.cast_le.mpr hP
  have hn0 : 0<n := by linarith
  have hRec : reciprocalSum P  ≤  1+Real.log n := by
    have hh : (harmonic P:ℝ)=reciprocalSum P := by
      simp only [reciprocalSum,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [←hh]
    exact (harmonic_le_one_add_log P).trans (add_le_add_right (Real.log_le_log hP0 hPn) 1)
  have hRec0 : 0 ≤ reciprocalSum P := by unfold reciprocalSum; positivity
  have hlg : Real.log ((P+2:ℕ):ℝ) ≤ 1+Real.log n := by
    have hh : ((P+2:ℕ):ℝ) ≤ 2*n := by push_cast; linarith only [hPn,hn]
    have h := Real.log_le_log (by positivity : 0<((P+2:ℕ):ℝ)) hh
    rw [Real.log_mul (by norm_num) hn0.ne'] at h
    linarith only [h,Real.log_two_lt_d9]
  have hL := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hn] : 1 ≤ n))
  have h := mul_le_mul hlg hRec hRec0 hL
  rw [mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Asymptotics
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_rpow_eventually_le (m : ℕ) {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n:ℝ))^m  ≤  c*(n:ℝ)^a := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) ha).bound hc
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℕ)] with n hN hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  change ‖(Real.log (n:ℝ))^(m:ℝ)‖  ≤  c*‖(n:ℝ)^a‖ at hN
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn') _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)] using hN

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem power_scale_X_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, (n:ℝ)/(Real.log n)^100 ≤ X →
      (n:ℝ)^(9999/10000:ℝ) ≤ X := by
  filter_upwards [log_rpow_eventually_le 100 (show (0:ℝ)<1/10000 by norm_num)
    (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (2:ℕ)] with n hlog hn X hX
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 := zero_lt_one.trans hn1
  refine (le_div_iff₀ (pow_pos (Real.log_pos hn1) 100)).2 ?_ |>.trans hX
  calc
    _  ≤  (n:ℝ)^(9999/10000:ℝ)*(n:ℝ)^(1/10000:ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hlog) (by positivity)
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_log_power_saving_eventually (m : ℕ) {ε C : ℝ} (hε : 0<ε) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, C*(1+Real.log (n:ℝ))^m*(n:ℝ)^(-1/2000:ℝ)  ≤  ε := by
  let c := ε/(C*2^m)
  have hc : 0<c := by dsimp [c]; positivity
  have hL := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [log_rpow_eventually_le m (show (0:ℝ)<1/2000 by norm_num) hc,hL,
    eventually_ge_atTop (2:ℕ)] with n hpow hl hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  change 1 ≤ Real.log (n:ℝ) at hl
  have hLlog : 0 ≤ Real.log (n:ℝ) := by linarith only [hl]
  have hV : (1+Real.log (n:ℝ))^m ≤  2^m*(Real.log (n:ℝ))^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hLlog]) (by linarith only [hl]) _
  calc
    _  ≤  C*(2^m*(Real.log (n:ℝ))^m)*(n:ℝ)^(-1/2000:ℝ) := by gcongr
    _  ≤  C*(2^m*(c*(n:ℝ)^(1/2000:ℝ)))*(n:ℝ)^(-1/2000:ℝ) := by gcongr
    _ = (C*2^m*c)*((n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(-1/2000:ℝ)) := by ring
    _ = _ := by
      rw [←Real.rpow_add hn0,show (1/2000:ℝ)+(-1/2000)=0 by norm_num,Real.rpow_zero,mul_one]
      dsimp [c]
      field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem height_and_pad_eventually :
    ∀ᶠ n : ℕ in atTop, 2  ≤  n ∧ 2*gW.d6 ≤ (n:ℝ)^(1/10000:ℝ) ∧ 32 ≤ (n:ℝ)^(1/1000:ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha := ((tendsto_rpow_atTop (show (0:ℝ)<1/10000 by norm_num)).comp hNat).eventually_ge_atTop (2*gW.d6)
  have hb := ((tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp hNat).eventually_ge_atTop (32:ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),ha,hb] with n hn ha hb
  exact ⟨hn,ha,hb⟩

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Complex Goldbach GoldbachTwistedMellin GoldbachOuterConductor
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def highContourZeros (n H : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r≠0 then
    let _ : NeZero r := ⟨hr⟩
    (boxZeros χ (σ r χ) 2 (-T r χ) (T r χ)).filter (fun z => n^(1/1000:ℝ)*H/r < |z.im|)
  else ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem highContourZeros_spec {n H : ℝ}
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hσ : (1/2:ℝ)  ≤  σ r χ) (hT : T r χ  ≤  n^9)
    {z : ℂ} (hz : z∈highContourZeros n H σ T r χ) :
    (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ n^9 ∧
      n^(1/1000:ℝ)*H/(r:ℝ) < |z.im| ∧ regularizedL χ z=0 := by
  simp only [highContourZeros,dite_eq_left (NeZero.ne r),mem_filter] at hz
  obtain ⟨hbox,hZero⟩ := (mem_boxZeros χ _ _ _ _ z).mp hz.1
  simp only [mem_reProdIm, Set.mem_Icc] at hbox
  obtain ⟨⟨hRe,_⟩,hIm⟩ := hbox
  have h1 : z.re  ≤  1 := le_of_not_gt (fun hh => regularizedL_ne_zero_right χ hh hZero)
  exact ⟨hσ.trans hRe,h1,(abs_le.mpr hIm).trans hT,hz.2,hZero⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem zeroContribution_eq_high_add_low {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (n a b H β : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    zeroContribution χ a b (2*Real.pi*β) (σ r χ) (T r χ) =
      highResidueAt a b (highContourZeros n H σ T) r χ β +
        ∑ z∈(boxZeros χ (σ r χ) 2 (-T r χ) (T r χ)).filter
          (fun z => |z.im| ≤ n^(1/1000:ℝ)*H/r),
          (analyticOrderNatAt (regularizedL χ) z:ℂ)*transform a b (2*Real.pi*β) z := by
  simp only [zeroContribution,highResidueAt,highContourZeros,dite_eq_left (NeZero.ne r),residue,←not_lt]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_contour_unit_energy_eventually {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (X a b H : ℝ) (P : ℕ), (n:ℝ)/(Real.log n)^100 ≤ X →
      X ≤ n → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X → (n:ℝ)^(4999/10000:ℝ) ≤ H →
      H ≤ (n:ℝ)^(1/2:ℝ) → 1 ≤ P → (P:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
      ∀ (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
      (∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → r ≤ P → χ.IsPrimitive →
        (1/2:ℝ) ≤ σ r χ ∧ T r χ ≤ (n:ℝ)^9) →
      (∑ q∈Icc 1 P, levelHighEnergy a b (H/((q:ℝ)*(n:ℝ))) (highContourZeros n H σ T) q)  ≤
        ε*X/(1+Real.log n)^m := by
  obtain ⟨C,hC,hC'⟩ := primitive_high_residue_energy
  have hSmall := high_log_power_saving_eventually (17+m) hε (show 0<4*C by positivity)
  filter_upwards [hSmall,height_and_pad_eventually,power_scale_X_eventually] with n hSmall hg hx
  obtain ⟨hn,hPad,h32⟩ := hg
  intro X a b H P hX hnX hXa hab hb hH hH' hP hPn σ T hσT
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith only [hn2]
  have hn1 : (1:ℝ) ≤ n := by linarith only [hn2]
  have hX' := hx X hX
  have hX0 : 0<X := (Real.rpow_pos_of_pos hn0 _).trans_le hX'
  have ha : 0<a := hX0.trans_le hXa
  have hH0 : 0<H := (Real.rpow_pos_of_pos hn0 _).trans_le hH
  have hPn' : (P:ℝ) ≤ n := hPn.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num))
  let F := highContourZeros n H σ T
  let L := 1+Real.log (n:ℝ)
  have hL : 0<L := by unfold L; linarith only [Real.log_nonneg hn1]
  have hBound := hC' n X a b H P hn2 hPad h32 hX' hnX hXa hab hb hH hH' hP hPn F
    (fun r _ χ hr hp z hz => highContourZeros_spec σ T χ
      (hσT r χ (NeZero.pos r) hr hp).1 (hσT r χ (NeZero.pos r) hr hp).2 hz)
  let V := ∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    bandEnergy (highResidueAt a b F r χ) (H/((r:ℝ)*(n:ℝ)))
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bandEnergy_nonneg ..
  have hMul : 4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P ≤ 4*L^2 := lift_weight_le_log hn2 hP hPn'
  change (∑ q∈Icc 1 P,levelHighEnergy a b (H/((q:ℝ)*(n:ℝ))) F q)  ≤  ε*X/L^m
  calc
    _  ≤  (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*V :=
      lifted_high_residue_energy_le hn0 ha hab hH0 P hP F
    _  ≤  (4*L^2)*V := mul_le_mul_of_nonneg_right hMul hV
    _  ≤  (4*L^2)*(C*X*L^15*(n:ℝ)^(-1/2000:ℝ)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _  ≤  _ := by
      apply (le_div_iff₀ (pow_pos hL _)).2
      have h := mul_le_mul_of_nonneg_right hSmall hX0.le
      change (4*C)*L^(17+m)*(n:ℝ)^(-1/2000:ℝ)*X  ≤  ε*X at h
      rw [pow_add] at h
      convert h using 1 <;> ring

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem binary_log_le_four_log (n : ℕ) (hn : 2  ≤  n) :
    (Nat.log 2 (n+2):ℝ)  ≤  4 * Real.log n := by
  have hnR : (2:ℝ)  ≤  n := by exact_mod_cast hn
  have hpow : (2:ℝ)^Nat.log 2 (n+2)  ≤  ((n+2 : ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2 ≠ 0)
  have hraw := Real.log_le_log (by positivity) hpow
  have hin : ((n+2 : ℕ) : ℝ)  ≤  (n:ℝ)^2 := by
    push_cast
    nlinarith only [hnR, sq_nonneg ((n:ℝ)-2)]
  have hlog := Real.log_le_log (by positivity) hin
  rw [Real.log_pow] at hraw hlog
  have hl2 : (1/2:ℝ)  ≤  Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 (n+2)) : 0 ≤ (_ : ℝ))
  push_cast at hlog hraw
  linarith only [hm, hraw, hlog]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outer_height_power_eventually :
    ∀ᶠ n : ℕ in atTop,
      let b := Nat.log 2 (n+2)
      let H : ℕ := 256*⌊Real.sqrt (n:ℝ)/(b:ℝ)^4⌋₊*b^2
      (n:ℝ)^(4999/10000:ℝ)  ≤  (H:ℝ) ∧ (H:ℝ)  ≤  (n:ℝ)^(1/2:ℝ) := by
  have h4 := log_rpow_eventually_le 4 (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/512 by norm_num)
  have h2 := log_rpow_eventually_le 2 (show (0:ℝ)<1/10000 by norm_num)
    (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [eventually_ge_atTop (2^16:ℕ),h4,h2] with n hn hg4 hg2
  intro b H
  have hn2 : 2  ≤  n := (show (2:ℕ) ≤ 2^16 by norm_num).trans hn
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (show 0<n by omega)
  have hb : 16  ≤  b := Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))
  let L : ℝ := b
  let U := Real.sqrt (n:ℝ)/L^4
  have hL16 : 16  ≤  L := by
    change (16:ℝ) ≤ (b:ℝ)
    exact_mod_cast hb
  have hL0 : 0<L := by linarith only [hL16]
  have hL : L  ≤  4*Real.log n := binary_log_le_four_log n hn2
  have hL4 : L^4  ≤  (1/2:ℝ)*Real.sqrt (n:ℝ) := by
    have h := pow_le_pow_left₀ hL0.le hL 4
    rw [mul_pow] at h
    rw [Real.sqrt_eq_rpow]
    norm_num at h
    linarith only [h,hg4]
  have hL2 : L^2  ≤  (n:ℝ)^(1/10000:ℝ) := by
    have h := pow_le_pow_left₀ hL0.le hL 2
    rw [mul_pow] at h
    norm_num at h
    linarith only [h,hg2]
  have hU : 2  ≤  U := by
    unfold U
    exact (le_div_iff₀ (pow_pos hL0 _)).2 (by linarith only [hL4])
  let K := ⌊U⌋₊
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hKhi : (K:ℝ) ≤ U := Nat.floor_le (by linarith only [hU])
  have hKlo : U/2  ≤  (K:ℝ) := by linarith only [Nat.lt_floor_add_one U,hU]
  have hH : (H:ℝ) = 256*(K:ℝ)*L^2 := by
    dsimp only [H,K,U,L]
    push_cast
    norm_num
  have h2Pow : (256:ℝ) ≤ L^2 := by nlinarith only [hL16,sq_nonneg (L-16)]
  refine ⟨?_,?_⟩
  · rw [hH]
    calc
      _  ≤  Real.sqrt (n:ℝ)/L^2 := by
        apply (le_div_iff₀ (pow_pos hL0 _)).2
        calc
          _  ≤  (n:ℝ)^(4999/10000:ℝ)*(n:ℝ)^(1/10000:ℝ) :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
          _ = _ := by rw [←Real.rpow_add hn0,Real.sqrt_eq_rpow]; norm_num
      _ = (2*U)*L^2/2 := by unfold U; field_simp
      _ = (U/2)*L^2*2 := by ring
      _  ≤  (K:ℝ)*L^2*2 := by gcongr
      _  ≤  _ := by nlinarith only [mul_nonneg hK0 (sq_nonneg L)]
  · rw [hH]
    calc
      _  ≤  (256*U)*L^2 := by gcongr
      _ = Real.sqrt (n:ℝ)*(256/L^2) := by unfold U; field_simp
      _  ≤  Real.sqrt (n:ℝ)*1 := mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hL0 _)).2 h2Pow) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_one,Real.sqrt_eq_rpow]

end GoldbachOuterHigh

namespace GoldbachOuterHigh

open Finset Filter Goldbach GoldbachTwistedMellin
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contour_cap_of_window {n X T : ℝ} (hn : 257  ≤  n) (hX : 0  ≤  X)
    (hXn : X  ≤  n) (hT : T  ≤  (2*X)^8+1) : T  ≤  n^9 := by
  have hn1 : 1  ≤  n := by linarith only [hn]
  have h8 : 1  ≤  n^8 := one_le_pow₀ hn1
  have hX8 := pow_le_pow_left₀ hX hXn 8
  calc
    _  ≤  (2*X)^8+1 := hT
    _  ≤  256*n^8+1 := by
      rw [mul_pow]
      norm_num
      linarith only [hX8]
    _  ≤  257*n^8 := by linarith only [h8]
    _  ≤  n^9 := by
      calc
        _ ≤ n*n^8 := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = n^9 := by rw [←pow_succ']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_frozen_width_contour_energy_eventually {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let bLog := Nat.log 2 (n+2)
      let H : ℕ := 256*⌊Real.sqrt (n:ℝ)/(bLog:ℝ)^4⌋₊*bLog^2
      let Q := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      ∀ (X a b : ℝ), (n:ℝ)/(Real.log n)^100  ≤  X →
      X  ≤  n → X  ≤  a → a+1  ≤  b → b+1  ≤  2*X →
      ∀ (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
      (∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → r ≤ Q → χ.IsPrimitive →
        (1/2:ℝ)  ≤  σ r χ ∧ T r χ  ≤  (2*X)^8+1) →
      (∑ q∈Icc 1 Q, levelHighEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ))) (highContourZeros n H σ T) q)  ≤
        ε*X/(1+Real.log n)^m := by
  filter_upwards [high_contour_unit_energy_eventually hε m,outer_height_power_eventually,
    power_scale_X_eventually,eventually_ge_atTop (257:ℕ)] with n hEnergy hHeight hXpow hn
  intro bLog H Q X a b hX hXn hXa hab hb σ T hσT
  have hnR : (257:ℝ)  ≤  n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith only [hnR]
  have hX0 : 0<X := (Real.rpow_pos_of_pos hn0 _).trans_le (hXpow X hX)
  have hQ : 1  ≤  Q := Nat.le_floor (Real.one_le_rpow (by linarith only [hnR]) (by norm_num))
  exact hEnergy X a b H Q hX hXn hXa hab hb hHeight.1 hHeight.2 hQ
    (Nat.floor_le (Real.rpow_nonneg hn0.le _)) σ T (fun r χ hr hQ hp => by
      exact ⟨(hσT r χ hr hQ hp).1,
        contour_cap_of_window hnR hX0.le hXn (hσT r χ hr hQ hp).2⟩)

end GoldbachOuterHigh


namespace GoldbachOuterFar

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterHigh
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def squaredScale (n : ℝ) : ℝ := n^(9999/5000:ℝ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def heightBox (d : ℝ) : ℝ := 5011/10000-d
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def farCutoff (n : ℝ) : ℝ := 1-20*Real.log (Real.log n)/Real.log n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem heightBox_geometry {d : ℝ} (hd : 0  ≤  d) (hd' : d  ≤  1667/5000) :
    0  ≤  heightBox d ∧ heightBox d  ≤  901/100 ∧
      5009/10000  ≤  d+heightBox d ∧
      2*d+heightBox d+1/10000  ≤  4173/5000 := by
  unfold heightBox
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lower_strip_box_exponent {d σ : ℝ} (hd : 0  ≤  d) (hd' : d  ≤  1667/5000)
    (hσ : (1/2:ℝ)  ≤  σ) (hσ' : σ  ≤  999/1000) :
    (2*d+heightBox d+1/10000)*highDensitySlope d (heightBox d) σ  ≤
      (9999/5000:ℝ)*(1-1/1000)*(1-σ) := by
  have hU := (heightBox_geometry hd hd').2.2.2
  have hS : 0  ≤  1-σ := by linarith
  have hε : (1/1000000:ℝ)  ≤  (1/1000)*(1-σ) := by linarith
  have hU0 : 0  ≤  2*d+heightBox d+1/10000 :=
    by linarith only [hd,(heightBox_geometry hd hd').1]
  unfold highDensitySlope
  split_ifs with hlo hmid hrect
  · have h := mul_le_mul_of_nonneg_right hU (show 0  ≤  (1:ℝ)+1/1000000 by norm_num)
    linarith only [h,hlo]
  · have h := mul_le_mul_of_nonneg_right hU (mul_nonneg (by norm_num : (0:ℝ) ≤ 47/20) hS)
    linarith only [h,hS]
  · calc
      _  ≤  (4173/5000:ℝ)*((119/50:ℝ)*(1-σ)+1/1000000) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
      _  ≤  (4173/5000:ℝ)*((2381/1000:ℝ)*(1-σ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hε]) (by norm_num)
      _  ≤  _ := by linarith only [hS]
  · have hdsmall : d < 8/25 := by
      by_contra! hh
      exact hrect ⟨hh,by unfold heightBox; linarith only [hh]⟩
    have hG : 2*d+heightBox d+1/10000  ≤  2053/2500 := by unfold heightBox; linarith only [hdsmall]
    calc
      _  ≤  (2053/2500:ℝ)*((12/5:ℝ)*(1-σ)+1/1000000) :=
        mul_le_mul_of_nonneg_right hG (by positivity)
      _  ≤  (2053/2500:ℝ)*((2401/1000:ℝ)*(1-σ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hε]) (by norm_num)
      _  ≤  _ := by linarith only [hS]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_strip_box_exponent {d σ : ℝ} (hd : 0  ≤  d) (hd' : d  ≤  1667/5000)
    (hσ : σ  ≤  1) :
    (2*d+heightBox d+1/10000)*((203/100:ℝ)*(1-σ))  ≤
      (9999/5000:ℝ)*(1-3/20)*(1-σ) := by
  have hU := (heightBox_geometry hd hd').2.2.2
  have hS : 0  ≤  1-σ := sub_nonneg.mpr hσ
  have h := mul_le_mul_of_nonneg_right hU (mul_nonneg (by norm_num : (0:ℝ) ≤ 203/100) hS)
  linarith only [h,hS]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem low_nonprincipal_box_mass :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ (n d σ : ℝ), 1<n → 2*gW.d6  ≤  n^(1/10000:ℝ) →
      0  ≤  d → d  ≤  1667/5000 → (1/2:ℝ) ≤ σ → σ ≤ 1 →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ ⌊n^d⌋₊ →
        χ.IsPrimitive → χ≠1 → ∀ z∈F r χ,
        σ ≤ z.re ∧ |z.im| ≤ n^(heightBox d) ∧ regularizedL χ z=0) →
      (σ ≤ 999/1000 → (∑ i∈selectedNonprincipal ⌊n^d⌋₊ F,order i)  ≤
        A*(1+Real.log n)^13*(squaredScale n)^((1-1/1000)*(1-σ))) ∧
      (999/1000 ≤ σ → (∑ i∈selectedNonprincipal ⌊n^d⌋₊ F,order i)  ≤
        B*(squaredScale n)^((1-3/20)*(1-σ))) := by
  obtain ⟨A,hA,hLower⟩ := high_nonprincipal_box_count
  obtain ⟨B,hB,hNear⟩ := nonprincipal_selected_near
  refine ⟨A,B,hA,hB,?_⟩
  intro n d σ hn hPad hd hd' hσ hσ' F hF
  let t := heightBox d
  obtain ⟨ht,ht',hDT,_⟩ := heightBox_geometry hd hd'
  obtain ⟨hQ,hT,_,hScale,_,_,_⟩ := box_scale_geometry hn hd hd' ht ht' hDT hPad
  have hn0 := zero_lt_one.trans hn
  have hL : 0 ≤ 1+Real.log n := by linarith only [Real.log_nonneg hn.le]
  have hBase {a b : ℝ} (h : a  ≤  (9999/5000:ℝ)*b) : n^a  ≤  (squaredScale n)^b := by
    unfold squaredScale
    rw [←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le h
  refine ⟨?_,?_⟩
  · intro hσm
    exact (hLower n d t σ hn hPad hd hd' ht ht' hDT hσ hσ' F hF).trans
      (mul_le_mul_of_nonneg_left (hBase (by simpa only [mul_assoc] using lower_strip_box_exponent hd hd' hσ hσm)) (by positivity))
  · intro hσm
    refine (hNear _ hQ hT hσm hσ' F hF).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB.le
    have hα : 0 ≤ (203/100:ℝ)*(1-σ) := mul_nonneg (by norm_num) (sub_nonneg.mpr hσ')
    calc
      _  ≤  (n^(2*d+t+1/10000))^((203/100:ℝ)*(1-σ)) :=
        Real.rpow_le_rpow (by positivity) hScale hα
      _  ≤  _ := by
        rw [←Real.rpow_mul hn0.le]
        exact hBase (by simpa only [mul_assoc] using near_strip_box_exponent hd hd' hσ')

end GoldbachOuterFar

namespace GoldbachOuterFar

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterHigh
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem normalized_square_weight {n X s : ℝ} (hn : 1<n)
    (hX : n^(9999/10000:ℝ)  ≤  X) (hs : s  ≤  1) :
    X^(2*s-2)  ≤  (squaredScale n)^(s-1) := by
  have hn0 := zero_lt_one.trans hn
  have hPow := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos hn0 (9999/10000)) hX (show 2*s-2 ≤ 0 by linarith)
  refine hPow.trans_eq ?_
  unfold squaredScale
  rw [←Real.rpow_mul hn0.le,←Real.rpow_mul hn0.le]
  congr 1
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem far_near_rpow_le {n : ℝ} (hn : 1<n) (hL : 1 ≤ Real.log n) :
    (squaredScale n)^((3/20:ℝ)*(farCutoff n-1))  ≤  (Real.log n)^(-(59/10:ℝ)) := by
  have hn0 := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hLL := Real.log_nonneg hL
  unfold squaredScale
  rw [←Real.rpow_mul hn0.le,Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hl]
  apply Real.exp_le_exp.mpr
  have he : Real.log n*((9999/5000:ℝ)*((3/20:ℝ)*(farCutoff n-1))) =
      -(29997/5000:ℝ)*Real.log (Real.log n) := by
    unfold farCutoff
    field_simp [hl.ne']
    <;> ring
  rw [he]
  linarith only [hLL]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem far_ordinate_geometry {n H d r y : ℝ}
    (hn : 1<n) (hH : H ≤ n^(1/2:ℝ)) (hr : n^(d-1/100000) ≤ r)
    (hy : y ≤ n^(1/1000:ℝ)*H/r) : y ≤ n^(heightBox d) := by
  have hn0 := zero_lt_one.trans hn
  have hr0 := Real.rpow_pos_of_pos hn0 (d-1/100000)
  calc
    _  ≤  n^(1/1000:ℝ)*H/r := hy
    _  ≤  n^(1/1000:ℝ)*n^(1/2:ℝ)/r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by positivity)) (hr0.trans_le hr).le
    _  ≤  n^(1/1000:ℝ)*n^(1/2:ℝ)/n^(d-1/100000) :=
      div_le_div_of_nonneg_left (by positivity) hr0 hr
    _ = n^((1/1000:ℝ)+(1/2:ℝ)-(d-1/100000)) := by
      rw [←Real.rpow_add hn0,←Real.rpow_sub hn0]
    _  ≤  _ := Real.rpow_le_rpow_of_exponent_le hn.le (by unfold heightBox; linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sum_single_grid_le {ι : Type*} (S : Finset ι) (k : ι → ℕ) (w : ι → ℝ)
    (N : ℕ) (V : ℝ) (hK : ∀ i ∈ S, k i∈range N)
    (hW : ∀ j, (∑ i ∈ S.filter (fun i => k i=j),w i) ≤ V) :
    (∑ i ∈ S,w i) ≤ (N:ℝ)*V := by
  rw [←sum_fiberwise_of_maps_to hK w]
  calc
    _ ≤ ∑ _j∈range N,V := sum_le_sum (fun j _=>hW j)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem low_far_nonprincipal_weighted :
    ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ (n X H : ℝ) (P : ℕ),
      1<n → 1 ≤ Real.log n → 2*gW.d6 ≤ n^(1/10000:ℝ) → n^(9999/10000:ℝ) ≤ X →
      H ≤ n^(1/2:ℝ) → (P:ℝ) ≤ n^(1/3:ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ P →
        χ.IsPrimitive → χ≠1 → ∀ z∈F r χ,
        (1/2:ℝ) ≤ z.re ∧ z.re ≤ farCutoff n ∧ |z.im| ≤ n^(1/1000:ℝ)*H/r ∧ regularizedL χ z=0) →
      (∑ i∈selectedNonprincipal P F,order i*X^(2*i.2.re-2))  ≤
        A*(1+Real.log n)^13*n^(-(1/1000000:ℝ))+B*(Real.log n)^(-(59/10:ℝ)) := by
  obtain ⟨A,B,hA,hB,hCount⟩ := low_nonprincipal_box_mass
  refine ⟨40000*(A/(1/1000)),40000*(B/(3/20)),by positivity,by positivity,?_⟩
  intro n X H P hn hL hPad hX hH hP F hF
  let S := selectedNonprincipal P F
  let y (i : ZeroTag P) : ℝ := ((i.1.1.val+1:ℕ):ℝ)
  let k (i : ZeroTag P) := powerBin n (y i)
  let β (i : ZeroTag P) := i.2.re
  let L := 1+Real.log n
  let N := squaredScale n
  have hn0 := zero_lt_one.trans hn
  have hN : 1<N := Real.one_lt_rpow hn (by norm_num)
  have hL0 : 0<L := by dsimp [L]; linarith only [hL]
  have hb : farCutoff n ≤ 1 := by
    unfold farCutoff
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (Real.log_nonneg hL)) (Real.log_pos hn).le
    linarith only [h]
  have hY (i : ZeroTag P) : 1 ≤ y i ∧ y i ≤ n^(1/3:ℝ) :=
    ⟨Nat.cast_le.mpr (Nat.succ_pos _),(Nat.cast_le.mpr i.1.1.isLt).trans hP⟩
  have hBin (i : ZeroTag P) := powerBin_geometry hn (hY i).1 (hY i).2
  have hK (i : ZeroTag P) (_hi : i∈S) : k i∈range 40000 := by
    have h := (hBin i).2.1
    dsimp only [powerExponent] at h
    exact mem_range.mpr (Nat.cast_lt.mp (show (k i:ℝ)<40000 by dsimp only [k]; linarith only [h]))
  have hData (i : ZeroTag P) (hi : i∈S) :
      (1/2:ℝ) ≤ β i ∧ β i ≤ farCutoff n ∧ |i.2.im| ≤ n^(1/1000:ℝ)*H/y i ∧ regularizedL i.1.2 i.2=0 := by
    obtain ⟨hm,hz⟩ := mem_sigma.mp hi
    obtain ⟨hp,hne⟩ := mem_nonprincipalFamily.mp hm
    exact hF _ i.1.2 i.1.1.isLt hp hne _ hz
  let P0 := (A/(1/1000))*L^13*n^(-(1/1000000:ℝ))
  let P1 := (B/(3/20))*(Real.log n)^(-(59/10:ℝ))
  have hP0 : 0 ≤ P0 := by dsimp [P0]; positivity
  have hP1 : 0 ≤ P1 := by dsimp [P1]; positivity
  have hBox (j : ℕ) :
      (∑ i ∈ S.filter (fun i => k i=j),order i*X^(2*β i-2))  ≤  P0+P1 := by
    let U := S.filter (fun i => k i=j)
    let d := powerExponent j
    by_cases hNe : U.Nonempty
    · obtain ⟨i,hi⟩ := hNe
      have hGeo (i : ZeroTag P) (hi : i∈U) :
          0 ≤ d ∧ d ≤ 1667/5000 ∧ y i ≤ n^d ∧ |i.2.im| ≤ n^(heightBox d) := by
        obtain ⟨hiS,he⟩ := mem_filter.mp hi
        have hB := hBin i
        change 0 ≤ powerExponent (k i) ∧ powerExponent (k i) ≤ 1/3+1/100000 ∧
          n^(powerExponent (k i)-1/100000) ≤ y i ∧ y i ≤ n^powerExponent (k i) at hB
        rw [he] at hB
        exact ⟨hB.1,hB.2.1.trans (by norm_num),hB.2.2.2,
          far_ordinate_geometry hn hH hB.2.2.1 (hData i hiS).2.2.1⟩
      have hd := (hGeo i hi).1
      have hd' := (hGeo i hi).2.1
      have hDensity (V : Finset (ZeroTag P)) (hV : V⊆U) (σ : ℝ)
          (hσ : (1/2:ℝ) ≤ σ) (hσ' : σ ≤ 1) :
          (σ ≤ 999/1000 → aY.Iz.density V β order σ  ≤
            A*L^13*N^((1-1/1000)*(1-σ))) ∧
          (999/1000 ≤ σ → aY.Iz.density V β order σ  ≤
            B*N^((1-3/20)*(1-σ))) := by
        let W := V.filter (fun i => σ ≤ β i)
        have hW (i : ZeroTag P) (hi : i∈W) : i∈U := hV (mem_filter.mp hi).1
        have hsub : W⊆selectedNonprincipal P F := fun i hi => (mem_filter.mp (hW i hi)).1
        have hw (i : ZeroTag P) (hi : i∈W) :
            i.1.1.val+1 ≤ ⌊n^d⌋₊ ∧ σ ≤ i.2.re ∧ |i.2.im| ≤ n^(heightBox d) :=
          ⟨Nat.le_floor (hGeo i (hW i hi)).2.2.1,(mem_filter.mp hi).2,(hGeo i (hW i hi)).2.2.2⟩
        have hz (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hr : r ≤ P)
            (hp : χ.IsPrimitive) (hne : χ≠1) (z : ℂ) (hz : z∈F r χ) :=
          (hF r χ hr hp hne z hz).2.2.2
        unfold aY.Iz.density
        rw [←sum_filter]
        exact ⟨fun hm => tagged_nonprincipal_box_count F hsub hw hz
          (fun G hG => (hCount n d σ hn hPad hd hd' hσ hσ' G hG).1 hm),
          fun hm => tagged_nonprincipal_box_count F hsub hw hz
          (fun G hG => (hCount n d σ hn hPad hd hd' hσ hσ' G hG).2 hm)⟩
      let U0 := U.filter (fun i => β i ≤ 999/1000)
      let U1 := U.filter (fun i => ¬β i ≤ 999/1000)
      have hSw (V : Finset (ZeroTag P)) (hV : V⊆U) :
          (∑ i∈V,order i*X^(2*β i-2))  ≤  ∑ i∈V,order i*N^(β i-1) := by
        apply sum_le_sum
        intro i hi
        have hR := (hData i (mem_filter.mp (hV hi)).1).2.1.trans hb
        exact mul_le_mul_of_nonneg_left (normalized_square_weight hn hX hR) (Nat.cast_nonneg _)
      have hU0 : (∑ i∈U0,order i*X^(2*β i-2)) ≤ P0 := by
        have hh := aY.Iz.ND U0 β order (X:=N) (a:=1/2) (b:=999/1000) (δ:=1/1000)
          (C:=A*L^13) hN (by norm_num) (by positivity) (by norm_num) (by norm_num)
          (fun _ _ => Nat.cast_nonneg _) (fun j hj => by
              obtain ⟨hjU,hjR⟩ := mem_filter.mp hj
              exact ⟨(hData j (mem_filter.mp hjU).1).1,hjR⟩)
          (fun σ hσ => (hDensity U0 (filter_subset ..) σ hσ.1
            (hσ.2.trans (by norm_num))).1 hσ.2)
        refine ((hSw U0 (filter_subset ..)).trans hh).trans ?_
        have hpow : N^((1/1000:ℝ)*((999/1000:ℝ)-1))  ≤  n^(-(1/1000000:ℝ)) := by
          dsimp [N,squaredScale]
          rw [←Real.rpow_mul hn0.le]
          exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
        calc
          _  ≤  (A*L^13/(1/1000))*n^(-(1/1000000:ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = P0 := by unfold P0; ring
      have hU1 : (∑ i∈U1,order i*X^(2*β i-2)) ≤ P1 := by
        by_cases hne : U1.Nonempty
        · obtain ⟨j,hj⟩ := hne
          have ha : (999/1000:ℝ) ≤ farCutoff n :=
            (le_of_not_ge (mem_filter.mp hj).2).trans (hData j (mem_filter.mp (mem_filter.mp hj).1).1).2.1
          have hh := aY.Iz.ND U1 β order (X:=N) (a:=999/1000) (b:=farCutoff n) (δ:=3/20)
            (C:=B) hN ha hB.le (by norm_num) (by norm_num)
            (fun _ _ => Nat.cast_nonneg _) (fun j hj =>
              ⟨le_of_not_ge (mem_filter.mp hj).2,(hData j (mem_filter.mp (mem_filter.mp hj).1).1).2.1⟩)
            (fun σ hσ => (hDensity U1 (filter_subset ..) σ
              ((by norm_num : (1/2:ℝ) ≤ 999/1000).trans hσ.1)
              (hσ.2.trans hb)).2 hσ.1)
          exact ((hSw U1 (filter_subset ..)).trans hh).trans
            (mul_le_mul_of_nonneg_left (far_near_rpow_le hn hL) (by positivity))
        · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
          exact hP1
      change (∑ i∈U,order i*X^(2*β i-2)) ≤ _
      rw [←sum_filter_add_sum_filter_not U (fun i => β i ≤ 999/1000)]
      exact add_le_add hU0 hU1
    · rw [show S.filter (fun i=>k i=j)=U from rfl,not_nonempty_iff_eq_empty.mp hNe,sum_empty]
      exact add_nonneg hP0 hP1
  change (∑ i∈S,order i*X^(2*β i-2)) ≤ _
  exact (sum_single_grid_le S k (fun i => order i*X^(2*β i-2)) 40000 (P0+P1) hK hBox).trans_eq
    (by unfold P0 P1 L; ring)

end GoldbachOuterFar

namespace GoldbachOuterFar

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterHigh
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem regularized_zeta_gap_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ z : ℂ, (1/2:ℝ)  ≤  z.re → |z.im|  ≤  (n:ℝ)^2 →
        regularizedL (1:DirichletCharacter ℂ 1) z=0 → z.re  ≤  1-V1l.V2j 100 n := by
  obtain ⟨N,hN⟩ := aY.aOq 100
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hNat.eventually_ge_atTop N] with n hn
  intro z hRe hIm hZero
  have hZ : z∈Vx.V59 :=
    (GoldbachRectDensity.principal_order_eq_zeta_order hZero).resolve_right (by linarith only [hRe])
  have hne : z≠1 := fun he => regularizedL_ne_zero_at_one
    (1:DirichletCharacter ℂ 1) (he ▸ hZero)
  have hM := (regularizedL_analyticOrderNatAt_pos_iff (1:DirichletCharacter ℂ 1) z).2 hZero
  rw [GoldbachRectDensity.principal_zero_multiplicity_eq hne] at hM
  let tag : Vx.V1o := ⟨(z,0),hZ,hM⟩
  exact hN n hn tag hIm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem low_principal_density :
    ∃ C : ℝ,0<C ∧ ∀ (n σ : ℝ), 1<n → 2  ≤  n^(5011/10000:ℝ) →
      (1/2:ℝ)  ≤  σ → σ  ≤  1 → ∀ S : Finset ℂ,
      (∀ z∈S, σ  ≤  z.re ∧ |z.im|  ≤  n^(5011/10000:ℝ) ∧ regularizedL (1:DirichletCharacter ℂ 1) z=0) →
      (∑ z∈S,(analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z:ℝ))  ≤
        C*(1+Real.log n)^13*(squaredScale n)^((1-1/10)*(1-σ)) := by
  obtain ⟨C,hC,hC'⟩ := regularized_principal_finite_count_three
  let D := 39 / Real.log (14/13)
  have hD : 0<D := by
    unfold D
    exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨C+D,by positivity,?_⟩
  intro n σ hn hT hσ hσ' S hS
  let T := n^(5011/10000:ℝ)
  let L := 1+Real.log n
  let e := (1-1/10:ℝ)*(1-σ)
  have hn0 := zero_lt_one.trans hn
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_nonneg hn.le]
  have hL0 := zero_le_one.trans hL
  have hLog : Real.log T ≤ L := by
    unfold T L
    rw [Real.log_rpow hn0]
    linarith only [Real.log_nonneg hn.le]
  have hBase0 : 0 ≤ squaredScale n := by unfold squaredScale; positivity
  have hE0 : 0 ≤ (squaredScale n)^e := Real.rpow_nonneg hBase0 _
  have hLog0 := Real.log_nonneg (show 1 ≤ T by linarith)
  have hPow (a : ℝ) (ha : (5011/10000:ℝ)*a  ≤  (9999/5000:ℝ)*e) :
      T^a ≤ (squaredScale n)^e := by
    unfold T squaredScale
    rw [←Real.rpow_mul hn0.le,←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le ha
  by_cases hs : σ ≤ 17/25
  · have hT' : T ≤ (squaredScale n)^e := by
      simpa only [Real.rpow_one] using hPow 1 (by unfold e; linarith only [hs])
    have hLog' := hLog.trans (le_self_pow₀ hL (by decide : (13:ℕ)≠0))
    calc
      _  ≤  D*T*Real.log T := regularized_principal_finite_count_total hT hσ S hS
      _  ≤  D*(squaredScale n)^e*L^13 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT' hD.le) hLog' hLog0 (mul_nonneg hD.le hE0)
      _ = (D*L^13)*(squaredScale n)^e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (pow_nonneg hL0 _)) hE0
  · have hT' : T^(3*(1-σ)) ≤ (squaredScale n)^e :=
      hPow _ (by unfold e; linarith only [hσ'])
    calc
      _  ≤  C*T^(3*(1-σ))*(Real.log T)^13 := hC' hT hσ hσ' S hS
      _  ≤  C*(squaredScale n)^e*L^13 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT' hC.le)
          (pow_le_pow_left₀ hLog0 hLog 13) (by positivity) (mul_nonneg hC.le hE0)
      _ = (C*L^13)*(squaredScale n)^e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (pow_nonneg hL0 _)) hE0

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem low_far_principal_weighted :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, (n:ℝ)^(9999/10000:ℝ)  ≤  X →
      ∀ S : Finset ℂ,
      (∀ z∈S, (1/2:ℝ)  ≤  z.re ∧ |z.im|  ≤  (n:ℝ)^(5011/10000:ℝ) ∧ regularizedL (1:DirichletCharacter ℂ 1) z=0) →
      (∑ z∈S,(analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z:ℝ)*X^(2*z.re-2))  ≤
        C*(1+Real.log n)^13*(Real.log n)^(-(60:ℝ)) := by
  obtain ⟨C,hC,hCount⟩ := low_principal_density
  refine ⟨C/(1/10),by positivity,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLlog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1
  have hT2 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5011/10000)).comp hNat).eventually_ge_atTop 2
  filter_upwards [regularized_zeta_gap_eventually,eventually_ge_atTop (2:ℕ),hLlog,hT2]
    with n hGap hn hL hT X hX S hS
  change 1 ≤ Real.log (n:ℝ) at hL
  change 2 ≤ (n:ℝ)^(5011/10000:ℝ) at hT
  let N := squaredScale n
  let L := 1+Real.log (n:ℝ)
  let g := V1l.V2j 100 (n:ℝ)
  let b := 1-g
  let m (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL (1:DirichletCharacter ℂ 1)) z
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 := zero_lt_one.trans hn1
  have hLg := Real.log_pos hn1
  have hL0 : 0<L := by unfold L; linarith only [hL]
  have hG : 0 ≤ g := by
    unfold g V1l.V2j
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hL)) hLg.le
  have hb : b ≤ 1 := by dsimp [b]; linarith only [hG]
  have hZ (z : ℂ) (hz : z∈S) : z.re ≤ b := by
    obtain ⟨hlo,hhi,hzero⟩ := hS z hz
    have hcap : (n:ℝ)^(5011/10000:ℝ) ≤ (n:ℝ)^2 := by
      rw [←Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
    exact hGap z hlo (hhi.trans hcap) hzero
  have hN : 1<N := Real.one_lt_rpow hn1 (by norm_num)
  have hPow : N^((1/10:ℝ)*(b-1)) ≤ (Real.log n)^(-(60:ℝ)) := by
    unfold N squaredScale
    rw [←Real.rpow_mul hn0.le,Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hLg]
    apply Real.exp_le_exp.mpr
    have he : Real.log (n:ℝ)*((9999/5000:ℝ)*((1/10:ℝ)*(b-1))) =
        -(1709829/25000:ℝ)*Real.log (Real.log n) := by
      unfold b g V1l.V2j
      push_cast
      field_simp [hLg.ne']
      <;> ring
    rw [he]
    linarith only [Real.log_nonneg hL]
  by_cases hne : S.Nonempty
  · obtain ⟨z,hz⟩ := hne
    have ha := (hS z hz).1.trans (hZ z hz)
    have hSum := aY.Iz.ND S Complex.re m (X:=N) (a:=1/2) (b:=b) (δ:=1/10)
      (C:=C*L^13) hN ha (by positivity) (by norm_num) (by norm_num)
      (fun _ _ => Nat.cast_nonneg _) (fun j hj => ⟨(hS j hj).1,hZ j hj⟩)
      (fun σ hσ => by
        unfold aY.Iz.density
        rw [←sum_filter]
        exact hCount n σ hn1 hT hσ.1 (hσ.2.trans hb) _ (fun j hj =>
          ⟨(mem_filter.mp hj).2,(hS j (mem_filter.mp hj).1).2⟩))
    calc
      _  ≤  ∑ z∈S,m z*N^(z.re-1) := by
        apply sum_le_sum
        intro z hz
        exact mul_le_mul_of_nonneg_left (normalized_square_weight hn1 hX ((hZ z hz).trans hb))
          (Nat.cast_nonneg _)
      _  ≤  _ := hSum
      _  ≤  ((C*L^13)/(1/10))*(Real.log n)^(-(60:ℝ)) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity

end GoldbachOuterFar

namespace GoldbachOuterFar

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterHigh Asymptotics
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem polylog_power_eventually (m : ℕ) {δ C ε : ℝ} (hδ : 0<δ) (hC : 0<C) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, C*(1+Real.log (n:ℝ))^m*(n:ℝ)^(-δ) ≤ ε := by
  let c := ε/(C*2^m)
  have hc : 0<c := by dsimp [c]; positivity
  have hL := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [log_rpow_eventually_le m hδ hc,hL,eventually_ge_atTop (2:ℕ)] with n hpow hl hn
  change 1 ≤ Real.log (n:ℝ) at hl
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hLlog : 0 ≤ Real.log (n:ℝ) := by linarith only [hl]
  have hV : (1+Real.log (n:ℝ))^m ≤  2^m*(Real.log (n:ℝ))^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hLlog]) (by linarith only [hl]) _
  calc
    _  ≤  C*(2^m*(Real.log (n:ℝ))^m)*(n:ℝ)^(-δ) := by gcongr
    _  ≤  C*(2^m*(c*(n:ℝ)^δ))*(n:ℝ)^(-δ) := by gcongr
    _ = (C*2^m*c)*((n:ℝ)^δ*(n:ℝ)^(-δ)) := by ring
    _ = _ := by
      rw [←Real.rpow_add hn0,add_neg_cancel,Real.rpow_zero,mul_one]
      dsimp [c]
      field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_decay_eventually (m : ℕ) {k C ε : ℝ} (hk : (m:ℝ)<k)
    (hC : 0<C) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, C*(1+Real.log (n:ℝ))^m*(Real.log n)^(-k) ≤ ε := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hk)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop
      (C*2^m/ε)
  have hL := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [h,hL] with n hB hL
  change 1 ≤ Real.log (n:ℝ) at hL
  change C*2^m/ε ≤ (Real.log (n:ℝ))^(k-(m:ℝ)) at hB
  let l := Real.log (n:ℝ)
  have hl : 0<l := zero_lt_one.trans_le hL
  have hV : (1+l)^m ≤ 2^m*l^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hL]) _
  change C*(1+l)^m*l^(-k) ≤ ε
  calc
    _  ≤  C*(2^m*l^m)*l^(-k) := by gcongr
    _ = (C*2^m)*(l^m*l^(-k)) := by ring
    _ = (C*2^m)/l^(k-(m:ℝ)) := by
      rw [←Real.rpow_natCast l m,←Real.rpow_add hl,
        show (m:ℝ)+(-k)=-(k-(m:ℝ)) by ring,Real.rpow_neg hl.le,div_eq_mul_inv]
    _  ≤  ε := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).2
      exact (div_le_iff₀ hε).1 hB |>.trans_eq (mul_comm ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def farDiagonal
    (X : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
  if hr : r≠0 then
    let _ : NeZero r := ⟨hr⟩
    ∑ z∈F r χ,(analyticOrderNatAt (regularizedL χ) z:ℝ)*X^(2*z.re-2)
  else 0

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem low_far_mass_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X H : ℝ) (P : ℕ),
      (n:ℝ)^(9999/10000:ℝ) ≤ X → H ≤ (n:ℝ)^(1/2:ℝ) → 1 ≤ P → (P:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ P → χ.IsPrimitive →
        ∀ z∈F r χ, (1/2:ℝ) ≤ z.re ∧ z.re ≤ farCutoff n ∧
          |z.im| ≤ (n:ℝ)^(1/1000:ℝ)*H/r ∧ regularizedL χ z=0) →
      (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive), farDiagonal X F r χ)  ≤  ε/(1+Real.log n)^5 := by
  obtain ⟨A,B,hA,hB,hNP⟩ := low_far_nonprincipal_weighted
  obtain ⟨C,hC,hPr⟩ := low_far_principal_weighted
  have hL := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [height_and_pad_eventually,hPr,hL,
    polylog_power_eventually 18 (show 0<(1/1000000:ℝ) by norm_num) hA (show 0<ε/3 by positivity),
    log_decay_eventually 5 (show ((5:ℕ):ℝ)<59/10 by norm_num) hB (show 0<ε/3 by positivity),
    log_decay_eventually 18 (show ((18:ℕ):ℝ)<60 by norm_num) hC (show 0<ε/3 by positivity)]
    with n hp hPr hL hA' hB' hC' X H P hX hH hP hPn F hF
  obtain ⟨hn,hPad,_⟩ := hp
  change 1 ≤ Real.log (n:ℝ) at hL
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 := zero_lt_one.trans hn1
  let L := 1+Real.log (n:ℝ)
  have hL0 : 0<L := by unfold L; linarith only [hL]
  let w (r : ℕ) (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    if hr : r≠0 then
      let _ : NeZero r := ⟨hr⟩
      (analyticOrderNatAt (regularizedL χ) z:ℝ)*X^(2*z.re-2)
    else 0
  have he (r : ℕ) (hr : r∈Icc 1 P) (χ : DirichletCharacter ℂ r) :
      farDiagonal X F r χ=∑ z∈F r χ,w r χ z := by
    have h : r≠0 := (show 0<r from (mem_Icc.mp hr).1).ne'
    simp only [farDiagonal,w,dite_eq_left h]
  have hEq :
      (∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive),farDiagonal X F r χ) =
      ∑ i∈selected P F,w (i.1.1.val+1) i.1.2 i.2 := by
    rw [tagged_sum_reindex P F w]
    exact sum_congr rfl (fun r hr=>sum_congr rfl (fun χ _=>he r hr χ))
  have hNP' := hNP n X H P hn1 hL hPad hX hH hPn F (fun r _ χ hr hp _ z hz => hF r χ hr hp z hz)
  have hP' := hPr X hX (F 1 1) (fun z hz => by
    obtain ⟨hl,_,ht,he⟩ := hF 1 1 hP DirichletCharacter.conductor_one z hz
    have hr₁ : (n:ℝ)^(0-1/100000:ℝ) ≤ (1:ℝ) := calc
      _ ≤ (n:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
      _ = _ := Real.rpow_zero _
    have h' : |z.im| ≤ (n:ℝ)^(heightBox 0) :=
      far_ordinate_geometry hn1 hH hr₁ (by simpa only [Nat.cast_one] using ht)
    exact ⟨hl,by simpa only [heightBox,sub_zero] using h',he⟩)
  rw [hEq,selected_weight_split P hP F w]
  have hBound :
      (∑ i∈selectedNonprincipal P F,w (i.1.1.val+1) i.1.2 i.2)+∑ z∈F 1 1,w 1 1 z  ≤
        A*L^13*(n:ℝ)^(-(1/1000000:ℝ))+B*(Real.log n)^(-(59/10:ℝ))+
          C*L^13*(Real.log n)^(-(60:ℝ)) := by
    simpa only [w,order,dite_eq_left (Nat.succ_ne_zero _),L] using add_le_add hNP' hP'
  refine hBound.trans ?_
  apply (le_div_iff₀ (pow_pos hL0 _)).2
  have hSum := add_le_add (add_le_add hA' hB') hC'
  have hm : L^13*L^5=L^18 := by rw [←pow_add]
  calc
    _ = A*L^18*(n:ℝ)^(-(1/1000000:ℝ))+B*L^5*(Real.log n)^(-(59/10:ℝ))+
          C*L^18*(Real.log n)^(-(60:ℝ)) := by rw [←hm]; ring
    _  ≤  _ := by
      change _  ≤  ε
      linarith only [hSum]

end GoldbachOuterFar

section
section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform ComplexInnerProductSpace ComplexConjugate

namespace GoldbachZeroStrip

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem inverse_square_sum_le (J : Finset ℕ) :
    (∑ k ∈ J, (1 : ℝ) / (1 + (k : ℝ)^2)) ≤ 4 := by
  have htel (n : ℕ) :
      (∑ k ∈ range n, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) =
        1 - 1 / ((n : ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [sum_range_succ, h]
      push_cast
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      have he : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [he]
      field_simp
      ring
  let N := J.sup id + 1
  have hsubset : J ⊆ range N := by
    intro k hk
    have hle : k ≤ J.sup id := Finset.le_sup (f := id) hk
    exact mem_range.mpr (Nat.lt_succ_of_le hle)
  have hpos (k : ℕ) : (0 : ℝ) ≤ 1 / (((k : ℝ)+1)*((k : ℝ)+2)) := by positivity
  calc
    _ ≤ ∑ k ∈ J, 4 * ((1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
      apply sum_le_sum
      intro k hk
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
    _ = 4 * ∑ k ∈ J, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) := by rw [mul_sum]
    _ ≤ 4 * ∑ k ∈ range N, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hpos k)) (by norm_num)
    _ ≤ _ := by rw [htel]; nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ)+1) by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- A unit-window count controls the row sum of a quadratically decaying kernel. -/
theorem inverse_square_row_le {ι : Type*} (S : Finset ι) (height : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hunit : ∀ y : ℝ, ((S.filter (fun i => y ≤ height i ∧ height i ≤ y + 1)).card : ℝ) ≤ B)
    (a : ℝ) :
    (∑ j ∈ S, (1 : ℝ) / (1 + (height j - a)^2)) ≤ 8*B := by
  classical
  let bucket (j : ι) : ℕ := ⌊|height j - a|⌋₊
  let I := S.image bucket
  have hmaps : (S : Set ι).MapsTo bucket I := by
    intro j hj
    exact mem_image_of_mem _ hj
  have hbucket (j : ι) : (bucket j : ℝ) ≤ |height j - a| ∧
      |height j - a| < (bucket j : ℝ) + 1 :=
    ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcard (k : ℕ) : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ 2*B := by
    let l := S.filter (fun j => a - k - 1 ≤ height j ∧ height j ≤ a - k - 1 + 1)
    let r := S.filter (fun j => a + k ≤ height j ∧ height j ≤ a + k + 1)
    have hsub : S.filter (fun j => bucket j = k) ⊆ l ∪ r := by
      intro j hj
      obtain ⟨hjs, he⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := hbucket j
      rw [he] at hlo hhi
      apply mem_union.mpr
      by_cases h : a ≤ height j
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        exact Or.inr (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hlo hhi
        exact Or.inl (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
    have hl : (l.card : ℝ) ≤ B := hunit (a-k-1)
    have hr : (r.card : ℝ) ≤ B := hunit (a+k)
    have hsum : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ (l.card : ℝ) + r.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le l r)
    linarith
  calc
    _ = ∑ k ∈ I, ∑ j ∈ S.filter (fun j => bucket j = k),
        (1 : ℝ) / (1 + (height j - a)^2) := (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ I, (2*B) * ((1 : ℝ) / (1 + (k : ℝ)^2)) := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ _j ∈ S.filter (fun j => bucket j = k), (1 : ℝ) / (1 + (k : ℝ)^2) := by
          apply sum_le_sum
          intro j hj
          have he := (mem_filter.mp hj).2
          have hb := (hbucket j).1
          rw [he] at hb
          have hp : (k : ℝ) ^ 2 ≤ (height j - a)^2 := by
            simpa only [sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (height j - a)] : -|height j - a| ≤ (k : ℝ)) hb)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ((S.filter (fun j => bucket j = k)).card : ℝ) *
            ((1 : ℝ) / (1 + (k : ℝ)^2)) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard k) (by positivity)
    _ = (2*B) * ∑ k ∈ I, (1 : ℝ) / (1+(k : ℝ)^2) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (inverse_square_sum_le I) (show 0 ≤ 2*B by positivity)
      nlinarith


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem re_inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (g : V) : (inner ℂ g g).re = ‖g‖ ^ 2 := by
  change RCLike.re (inner ℂ g g) = _
  rw [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_norm_sq (f : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) = ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  let g := f.toLp 2 (volume : Measure ℝ)
  change _ = ‖g‖ ^ 2
  rw [← re_inner_self, L2.inner_def]
  change _ = RCLike.re (∫ x, inner ℂ (g x) (g x))
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  change _ = (inner ℂ (g x) (g x)).re
  rw [show g x = f x from hx, re_inner_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The Fourier energy of a finite sum is controlled by the pairwise inner products. -/
theorem fourier_energy_le {ι : Type*} (S : Finset ι) (f : ι → 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, ‖∑ j ∈ S, (𝓕 (f j)) ξ‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S,
        ‖inner ℂ ((f i).toLp 2 (volume : Measure ℝ)) ((f j).toLp 2 (volume : Measure ℝ))‖ := by
  let F : 𝓢(ℝ, ℂ) := ∑ i ∈ S, f i
  have hF (ξ : ℝ) : (𝓕 F) ξ = ∑ j ∈ S, (𝓕 (f j)) ξ := by
    dsimp only [F]
    rw [FourierTransform.fourier_sum, sum_apply]
  simp_rw [← hF]
  rw [schwartz_norm_sq, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  have hL : F.toLp 2 (volume : Measure ℝ) =
      ∑ i ∈ S, (f i).toLp 2 (volume : Measure ℝ) := by
    simpa only [F, L, SchwartzMap.toLpCLM_apply] using map_sum L f S
  rw [hL]
  let g (i : ι) := (f i).toLp 2 (volume : Measure ℝ)
  change ‖∑ i ∈ S, g i‖ ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, ‖inner ℂ (g i) (g j)‖
  rw [← re_inner_self, sum_inner]
  simp only [inner_sum, Complex.re_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => Complex.re_le_norm _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem inner_toLp_eq_integral (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (f.toLp 2 (volume : Measure ℝ)) (g.toLp 2 (volume : Measure ℝ)) =
      ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 (volume : Measure ℝ), g.coeFn_toLp 2 (volume : Measure ℝ)] with x hf hg
  rw [hf, hg]
  exact RCLike.inner_apply' _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The Gram integral of two weighted complex powers is a Fourier coefficient
of their common weight in logarithmic coordinates. -/
theorem log_power_gram {X : ℝ} (w : ℝ → ℝ)
    (z₁ z₂ : ℂ) (f₁ f₂ : 𝓢(ℝ, ℂ))
    (hzero : ∀ x ≤ 0, f₁ x = 0)
    (hf₁ : ∀ x > 0, f₁ x =
      (w (Real.log x - Real.log X) : ℂ) * Complex.exp ((z₁ - 1) * (Real.log x : ℂ)))
    (hf₂ : ∀ x > 0, f₂ x =
      (w (Real.log x - Real.log X) : ℂ) * Complex.exp ((z₂ - 1) * (Real.log x : ℂ))) :
    inner ℂ (f₁.toLp 2 (volume : Measure ℝ)) (f₂.toLp 2 (volume : Measure ℝ)) =
      Complex.exp ((conj z₁ + z₂ - 1) * (Real.log X : ℂ)) *
        (𝓕 (fun y : ℝ => (((w y)^2 * Real.exp ((z₁.re + z₂.re - 1) * y) : ℝ) : ℂ)))
          ((z₁.im - z₂.im)/(2*Real.pi)) := by
  let g (x : ℝ) := conj (f₁ x) * f₂ x
  let H (y : ℝ) := Real.exp y • g (Real.exp y)
  rw [inner_toLp_eq_integral]
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi 0) (fun x hx => by simp [g, hzero x (le_of_not_gt hx)])]
  rw [← integral_comp_exp]
  change (∫ y, H y) = _
  rw [← integral_add_right_eq_self H (Real.log X), Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have harg : y + Real.log X - Real.log X = y := by ring
  have hxy : 0 < Real.exp (y + Real.log X) := Real.exp_pos _
  simp only [H, g, hf₁ _ hxy, hf₂ _ hxy, Real.log_exp, harg, Complex.real_smul,
    Complex.ofReal_exp, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul]
  have hphase : -2 * Real.pi * inner ℝ y ((z₁.im-z₂.im)/(2*Real.pi)) =
      (z₂.im - z₁.im) * y := by
    change -2 * Real.pi * (((z₁.im-z₂.im)/(2*Real.pi)) * y) = _
    field_simp [Real.pi_ne_zero]
    ring
  have hExp : ((y + Real.log X : ℝ) : ℂ) +
      (conj z₁ - 1) * ((y + Real.log X : ℝ) : ℂ) +
      (z₂ - 1) * ((y + Real.log X : ℝ) : ℂ) =
    (conj z₁ + z₂ - 1) * (Real.log X : ℂ) +
      (((z₁.re + z₂.re - 1) * y : ℝ) : ℂ) +
      ((-2 * Real.pi * inner ℝ y ((z₁.im-z₂.im)/(2*Real.pi)) : ℝ) : ℂ) * Complex.I := by
    rw [hphase]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.conj_re]
      ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
        Complex.conj_im]
      ring
  have hExp' := congrArg Complex.exp hExp
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add] at hExp'
  simp only [Complex.ofReal_mul] at hExp'
  linear_combination ((w y : ℂ)^2) * hExp'

end GoldbachZeroStrip

open MeasureTheory Set

namespace GoldbachZeroStrip

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def expWeight (g : ℝ → ℂ) (c : ℝ) (x : ℝ) :=
  Real.exp (c*x) • g x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem deriv_expWeight {g : ℝ → ℂ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    deriv (expWeight g c) x = Real.exp (c*x) • (c • g x + deriv g x) := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (c*x)) (Real.exp (c*x)*c) x := by
    exact (Real.hasDerivAt_exp (c*x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)
  change deriv ((fun y : ℝ => Real.exp (c*y)) • g) x = _
  simpa only [smul_add, mul_smul, add_comm] using (he.smul hg.hasDerivAt).deriv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem two_deriv (g : ℝ → ℂ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ)=1+1 by decide, iteratedDeriv_succ, show (1 : ℕ)=0+1 by decide,
    iteratedDeriv_succ, iteratedDeriv_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem deriv_two_expWeight {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (c x : ℝ) :
    iteratedDeriv 2 (expWeight g c) x =
      Real.exp (c*x) • (c^2 • g x + (2*c) • deriv g x + iteratedDeriv 2 g x) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hd₁ : deriv (expWeight g c) = expWeight (fun z => c • g z + deriv g z) c :=
    funext fun z => deriv_expWeight (hdiff z) c
  have hd₂ : HasDerivAt (fun z => c • g z + deriv g z)
      (c • deriv g x + deriv (deriv g) x) x :=
    (hdiff x).hasDerivAt.const_smul c |>.add (hdiff' x).hasDerivAt
  rw [two_deriv, hd₁, deriv_expWeight hd₂.differentiableAt, hd₂.deriv, two_deriv]
  congr 1
  rw [smul_add, smul_smul, pow_two, show 2*c=c+c by ring, add_smul]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem compact_iteratedDeriv {g : ℝ → ℂ} (h : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) := by
  induction k with
  | zero => exact h
  | succ k hk =>
      rw [iteratedDeriv_succ]
      exact hk.deriv

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Compact logarithmic weights have a common derivative-integral budget
after multiplying by (e^{cx}), uniformly for (|c|≤1). -/
theorem uniform_log_weight_budget {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {D : ℝ} (hs : tsupport g ⊆ Icc (-D) D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℝ, |c| ≤ 1 →
      let p := fun x : ℝ => Real.exp (c*x) • g x
      ContDiff ℝ 2 p ∧ (∀ k ≤ 2, Integrable (iteratedDeriv k p)) ∧
      (∫ y, ‖p y‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ y, ‖iteratedDeriv 2 p y‖ ≤ A := by
  have hgc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hgi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k g) :=
    (hg.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
      (compact_iteratedDeriv hgc k)
  let G (x : ℝ) := ‖g x‖ + 2 * ‖deriv g x‖ + ‖iteratedDeriv 2 g x‖
  have hg₂ : Integrable (iteratedDeriv 2 g) := hgi 2 le_rfl
  have hg₁ : Integrable (deriv g) := by simpa [iteratedDeriv_succ] using hgi 1 (by decide)
  have hg₀ : Integrable g := hgi 0 (by decide)
  have hGpos (x : ℝ) : 0 ≤ G x := by dsimp [G]; positivity
  have hGi : Integrable G := by
    exact (hg₀.norm.add (hg₁.norm.const_mul 2)).add hg₂.norm
  let A := (∫ x, Real.exp D * G x) + (4 * Real.pi ^ 2)⁻¹ * (∫ x, Real.exp D * G x)
  have hIpos : 0 ≤ ∫ x, Real.exp D * G x :=
    integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (hGpos x)
  refine ⟨A, by unfold A; positivity, fun c hc => ?_⟩
  change ContDiff ℝ 2 (expWeight g c) ∧
    (∀ k ≤ 2, Integrable (iteratedDeriv k (expWeight g c))) ∧
    (∫ y, ‖expWeight g c y‖) +
      (4 * Real.pi ^ 2)⁻¹ * ∫ y, ‖iteratedDeriv 2 (expWeight g c) y‖ ≤ A
  have hpc : HasCompactSupport (expWeight g c) := by
    change HasCompactSupport ((fun y : ℝ => Real.exp (c*y)) • g)
    exact hgc.smul_left
  have hpd : ContDiff ℝ 2 (expWeight g c) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul hg
  have hpi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k (expWeight g c)) :=
    (hpd.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
      (compact_iteratedDeriv hpc k)
  refine ⟨hpd, hpi, ?_⟩
  have hexp (x : ℝ) (hx : x ∈ tsupport g) : Real.exp (c*x) ≤ Real.exp D := by
    have hxabs : |x| ≤ D := abs_le.mpr (hs hx)
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x])
  have h0 (x : ℝ) : ‖expWeight g c x‖ ≤ Real.exp D * G x := by
    rw [expWeight, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    by_cases hx : x ∈ tsupport g
    · have hbase : ‖g x‖ ≤ G x := by
        dsimp [G]
        linarith [norm_nonneg (deriv g x), norm_nonneg (iteratedDeriv 2 g x)]
      exact mul_le_mul (hexp x hx) hbase (norm_nonneg _) (Real.exp_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) (hGpos x)
  have h2 (x : ℝ) : ‖iteratedDeriv 2 (expWeight g c) x‖ ≤ Real.exp D * G x := by
    rw [deriv_two_expWeight hg, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    by_cases hx : x ∈ tsupport g
    · apply mul_le_mul (hexp x hx) _ (norm_nonneg _) (Real.exp_nonneg _)
      calc
        _ ≤ ‖c^2 • g x‖ + ‖(2*c) • deriv g x‖ + ‖iteratedDeriv 2 g x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ G x := by
          unfold G
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg
            (by norm_num : (0:ℝ) ≤ 2)]
          apply add_le_add (add_le_add ?_ ?_) le_rfl
          · simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) (abs_nonneg c) hc) (norm_nonneg (g x))
          · exact mul_le_mul_of_nonneg_right (by linarith : 2*|c| ≤ 2) (norm_nonneg (deriv g x))
    · have hz₀ := image_eq_zero_of_notMem_tsupport hx
      have hx₁ : x ∉ tsupport (deriv g) := fun h => hx (tsupport_deriv_subset h)
      have hz₁ := image_eq_zero_of_notMem_tsupport hx₁
      have hz₂ := deriv_of_notMem_tsupport hx₁
      rw [hz₀, hz₁, two_deriv, hz₂]
      simp only [smul_zero, add_zero, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) (hGpos x)
  have hp₀ : Integrable (expWeight g c) := hpi 0 (by decide)
  have hp₂ : Integrable (iteratedDeriv 2 (expWeight g c)) := hpi 2 le_rfl
  have hBg : Integrable (fun x => Real.exp D * G x) := hGi.const_mul _
  exact add_le_add (integral_mono hp₀.norm hBg h0)
    (mul_le_mul_of_nonneg_left (integral_mono hp₂.norm hBg h2) (by positivity))

end GoldbachZeroStrip

open Set Filter
open scoped SchwartzMap ContDiff

namespace GoldbachZeroStrip

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- A logarithmic cutoff extended by zero to the nonpositive reals. -/
noncomputable def weightedPower (X : ℝ) (w : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (w (Real.log x - Real.log X) : ℂ) *
    Complex.exp ((z-1) * (Real.log x : ℂ)) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weightedPower_compact {X D : ℝ} (hX : 0 < X) {w : ℝ → ℝ} (z : ℂ)
    (hs : tsupport w ⊆ Icc (-D) D) :
    HasCompactSupport (weightedPower X w z) := by
  have hsub : Function.support (weightedPower X w z) ⊆
      Icc (X * Real.exp (-D)) (X * Real.exp D) := by
    intro x hx
    have hne := Function.mem_support.mp hx
    have hxpos : 0 < x := by
      by_contra! h
      simp [weightedPower, h] at hne
    have hw : w (Real.log x - Real.log X) ≠ 0 := by
      intro h
      simp [weightedPower, hxpos, h] at hne
    obtain ⟨hlo, hhi⟩ := hs (subset_tsupport _ (Function.mem_support.mpr hw))
    have h₁ : 0 < X*Real.exp (-D) := by positivity
    have h₂ : 0 < X*Real.exp D := by positivity
    refine ⟨(Real.log_le_log_iff h₁ hxpos).mp ?_, (Real.log_le_log_iff hxpos h₂).mp ?_⟩
    · rw [Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    · rw [Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_Icc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weightedPower_smooth {X D : ℝ} (hX : 0 < X) {w : ℝ → ℝ} (z : ℂ)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Icc (-D) D) :
    ContDiff ℝ ∞ (weightedPower X w z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hxpos : 0 < x
  · have hL : ContDiffAt ℝ ∞ Real.log x := Real.contDiffAt_log.mpr hxpos.ne'
    have hW : ContDiffAt ℝ ∞ (fun y : ℝ => w (Real.log y - Real.log X)) x :=
      hw.contDiffAt.comp x (hL.sub contDiffAt_const)
    have hW' : ContDiffAt ℝ ∞ (fun y : ℝ => (w (Real.log y - Real.log X) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hW
    have hL' : ContDiffAt ℝ ∞ (fun y : ℝ => (Real.log y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hL
    have hComplexExp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
    have hExp : ContDiffAt ℝ ∞ Complex.exp ((z-1)*(Real.log x : ℂ)) :=
      hComplexExp.restrict_scalars ℝ |>.contDiffAt
    have hlocal := hW'.mul (hExp.comp x (contDiffAt_const.mul hL'))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxpos] with y hy
    simp [weightedPower, mem_Ioi.mp hy]
  · have hsmall : x < X * Real.exp (-D) :=
      (le_of_not_gt hxpos).trans_lt (by positivity)
    have hz : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℂ)) x := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hsmall] with y hy
    by_cases hypos : 0 < y
    · have h₁ : 0 < X * Real.exp (-D) := by positivity
      have hlog := (Real.log_lt_log_iff hypos h₁).mpr (mem_Iio.mp hy)
      rw [Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hnot : Real.log y - Real.log X ∉ tsupport w := by
        intro h
        have := (hs h).1
        linarith
      simp [weightedPower, hypos, image_eq_zero_of_notMem_tsupport hnot]
    · simp [weightedPower, hypos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The truncated complex power is represented by a Schwartz function. -/
noncomputable def weightedPowerSchwartz {X D : ℝ} (hX : 0 < X) {w : ℝ → ℝ} (z : ℂ)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Icc (-D) D) :
    𝓢(ℝ, ℂ) :=
  (weightedPower_compact hX z hs).toSchwartzMap (weightedPower_smooth hX z hw hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
@[simp] theorem weightedPowerSchwartz_apply {X D : ℝ} (hX : 0 < X) {w : ℝ → ℝ} (z : ℂ)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Icc (-D) D) (x : ℝ) :
    weightedPowerSchwartz hX z hw hs x = weightedPower X w z x := rfl

end GoldbachZeroStrip


end

namespace GoldbachZeroStrip

open Finset MeasureTheory Set
open scoped SchwartzMap FourierTransform ComplexInnerProductSpace ComplexConjugate ContDiff

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem kernel_amplitude_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (k : ι → ι → ℝ)
    (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ k i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, k i j = k j i) :
    (∑ i ∈ S, ∑ j ∈ S, k i j * (a i * a j)) ≤
      ∑ i ∈ S, (∑ j ∈ S, k i j) * (a i)^2 := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S, k i j * (a j)^2) =
      ∑ i ∈ S, ∑ j ∈ S, k i j * (a i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (k i j * (a i)^2 + k i j * (a j)^2) / 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have h := mul_nonneg (hk i hi j hj) (sq_nonneg (a i - a j))
      linarith only [show 0 ≤ k i j * (a i)^2 + k i j * (a j)^2 -
        2 * (k i j * (a i * a j)) from by convert h using 1; ring]
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [← sum_mul]
      ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weighted_gram_row_bound {ι : Type*} (S : Finset ι) (height a : ι → ℝ)
    (f : ι → 𝓢(ℝ, ℂ)) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hunit : ∀ y : ℝ, ((S.filter (fun i => y ≤ height i ∧ height i ≤ y + 1)).card : ℝ) ≤ B)
    (hgram : ∀ i ∈ S, ∀ j ∈ S,
      ‖inner ℂ ((f i).toLp 2 (volume : Measure ℝ)) ((f j).toLp 2 (volume : Measure ℝ))‖ ≤
        (A / (1 + (height j - height i)^2)) * (a i * a j)) :
    (∫ ξ : ℝ, ‖∑ j ∈ S, (𝓕 (f j)) ξ‖ ^ 2) ≤ (A * (8 * B)) * ∑ j ∈ S, (a j)^2 := by
  let k (i j : ι) : ℝ := A / (1 + (height j - height i)^2)
  have hrow (i : ι) : (∑ j ∈ S, k i j) ≤ A * (8*B) := by
    calc
      _ = A * (∑ j ∈ S, 1 / (1 + (height j - height i)^2)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        exact div_eq_mul_one_div _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_square_row_le S height hB hunit (height i)) hA
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, k i j * (a i * a j) :=
      (fourier_energy_le S f).trans (sum_le_sum (fun i hi => sum_le_sum (fun j hj => hgram i hi j hj)))
    _ ≤ ∑ i ∈ S, (∑ j ∈ S, k i j) * (a i)^2 :=
      kernel_amplitude_le S a k (fun i _ j _ => by dsimp only [k]; positivity)
        (fun i _ j _ => by dsimp only [k]; congr 2; ring)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem compact_weighted_zero_energy {D : ℝ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Icc (-D) D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ι : Type} (S : Finset ι) (z : ι → ℂ) (c : ι → ℂ)
      {X B : ℝ} (hX : 1 ≤ X), 0 ≤ B →
      (∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1) →
      (∀ y : ℝ, ((S.filter (fun j => y ≤ -(z j).im/(2*Real.pi) ∧
        -(z j).im/(2*Real.pi) ≤ y + 1)).card : ℝ) ≤ B) →
      (∫ ξ : ℝ, ‖∑ j ∈ S, c j * (𝓕 (weightedPowerSchwartz
        (show 0 < X by linarith) (z j) hw hs)) ξ‖ ^ 2) ≤
        (A * (8*B)) * (∑ j ∈ S, ‖c j‖^2 * X^(2*(z j).re - 1)) := by
  let g (y : ℝ) := (w y : ℂ)^2
  have hw₂ : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hg : ContDiff ℝ 2 g := (Complex.ofRealCLM.contDiff.comp hw₂).pow 2
  have hgS : tsupport g ⊆ Icc (-D) D :=
    (closure_mono (show Function.support g ⊆ Function.support w from fun x hx =>
      Function.mem_support.mpr fun h => (Function.mem_support.mp hx) (by simp [g,h]))).trans hs
  obtain ⟨A,hA,budget⟩ := uniform_log_weight_budget hg hgS
  refine ⟨A,hA,?_⟩
  intro ι S z c X B hX hB hz hunit
  have hXp : 0 < X := by linarith
  let height (j : ι) := -(z j).im/(2*Real.pi)
  let amp (j : ι) := ‖c j‖ * X^((z j).re - 1/2)
  let f (j : ι) := weightedPowerSchwartz hXp (z j) hw hs
  let F (j : ι) := c j • f j
  have hLp (j : ι) : (F j).toLp 2 (volume : Measure ℝ) =
      c j • (f j).toLp 2 (volume : Measure ℝ) := by
    simpa only [F, SchwartzMap.toLpCLM_apply] using
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)) (c j) (f j)
  have hrow := weighted_gram_row_bound S height amp F hB hA hunit ?_
  · have he (j : ι) : (amp j)^2 = ‖c j‖^2 * X^(2*(z j).re - 1) := by
      dsimp only [amp]
      rw [mul_pow, ← Real.rpow_mul_natCast hXp.le]
      congr 2
      push_cast
      ring
    simpa only [F, f, FourierTransform.fourier_smul, smul_apply, smul_eq_mul, he] using hrow
  · intro i hi j hj
    let σ := (z i).re + (z j).re - 1
    let p (y : ℝ) := Real.exp (σ*y) • g y
    have hσ : |σ| ≤ 1 := by dsimp only [σ]; exact abs_le.mpr ⟨by linarith [(hz i hi).1, (hz j hj).1], by linarith [(hz i hi).2, (hz j hj).2]⟩
    obtain ⟨hd, hI, hb⟩ := budget σ hσ
    have heq : (fun y : ℝ => (((w y)^2 * Real.exp (σ*y) : ℝ) : ℂ)) = p := by
      funext y
      simp only [p,g, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      exact mul_comm ..
    have hθ : ((z i).im - (z j).im)/(2*Real.pi) = height j - height i := by
      dsimp only [height]
      ring
    have hgij := log_power_gram (X := X) w (z i) (z j) (f i) (f j)
      (fun x hx => by simp [f, weightedPower, not_lt_of_ge hx])
      (fun x hx => by simp [f, weightedPower, hx])
      (fun x hx => by simp [f, weightedPower, hx])
    rw [show ((z i).re + (z j).re - 1) = σ from rfl, heq, hθ] at hgij
    have hFourier := (Real.one_add_sq_mul_norm_fourier_le hd hI (height j-height i)).trans hb
    have hp : ‖(𝓕 p) (height j-height i)‖ ≤ A/(1+(height j-height i)^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rwa [mul_comm]
    have hNorm : ‖Complex.exp ((conj (z i) + z j - 1) * (Real.log X : ℂ))‖ =
        X^((z i).re-1/2) * X^((z j).re-1/2) := by
      rw [Complex.norm_exp, ← Real.rpow_add hXp, Real.rpow_def_of_pos hXp]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re]
      ring
    rw [hLp, hLp, inner_smul_left, inner_smul_right, hgij]
    simp only [norm_mul, RCLike.norm_conj, hNorm]
    have h := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ ‖c i‖ * (‖c j‖ * (X ^ ((z i).re - 1 / 2) * X ^ ((z j).re - 1 / 2))))
    convert h using 1 <;> try dsimp only [amp]
    all_goals ring

end GoldbachZeroStrip
end

namespace GoldbachSharpWindowGram
open Set MeasureTheory Filter Complex
open scoped SchwartzMap FourierTransform ContDiff Topology ComplexInnerProductSpace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem compactBand_DCT {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {K : Set ℝ} (hK : IsCompact K) {f : ℕ → ℝ → G} {F : ℝ → G}
    {M : ℝ} (hc : ∀ n, Continuous (f n)) (hb : ∀ n x, ‖f n x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫ x in K, f n x) atTop (𝓝 (∫ x in K, F x)) :=
  tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hc n).aestronglyMeasurable)
    (integrableOn_const hK.measure_lt_top.ne)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_fourier_time_energy (g : 𝓢(ℝ, ℂ)) :
    (∫ ξ, ‖(𝓕 g) ξ‖^2) = ∫ x, ‖g x‖^2 :=
  SchwartzMap.integral_norm_sq_fourier g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_angular_band (g : 𝓢(ℝ, ℂ)) (R : ℝ) :
    (∫ β in Icc (-R) R, ‖(𝓕 g) (-(β/(2*Real.pi)))‖^2) ≤ 2*Real.pi*(∫ x, ‖g x‖^2) := by
  let a : ℝ := -(1/(2*Real.pi))
  let F (ξ : ℝ) : ℝ := ‖(𝓕 g) ξ‖^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr (by positivity)).ne'
  have haInv : |a⁻¹| = 2*Real.pi := by
    simp only [a,inv_neg,inv_div,div_one,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have hI : Integrable F := (memLp_two_iff_integrable_sq_norm
    (𝓕 g : 𝓢(ℝ,ℂ)).continuous.aestronglyMeasurable).mp ((𝓕 g : 𝓢(ℝ,ℂ)).memLp 2)
  have hE (β : ℝ) : -(β/(2*Real.pi))=a*β := by unfold a; ring
  simp_rw [hE]
  calc
    _ ≤ ∫ β, F (a*β) := setIntegral_le_integral (hI.comp_mul_left' ha) (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := by
      rw [Measure.integral_comp_mul_left F a,haInv,smul_eq_mul]
      exact congrArg (fun z => 2*Real.pi*z) (schwartz_fourier_time_energy g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem compactSchwartzApprox {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : 0 < B) (hfzero : ∀ x, B < |x| → f x=0) :
    ∃ (K : Set ℝ) (G : ℕ → 𝓢(ℝ,ℂ)) (C : ℝ), IsCompact K ∧
      (∀ x, x ∉ K → f x=0) ∧ (∀ n x, x ∉ K → G n x=0) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x))) ∧
      (∀ n x, ‖G n x‖ ≤ C) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨B,B+1,hB,by linarith⟩
  let K : Set ℝ := Metric.closedBall 0 (B+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hφz (x : ℝ) (hx : x∉K) : φ x=0 := by
    apply φ.zero_of_le_dist
    have hh := not_le.mp (show ¬dist x 0≤B+1 from hx)
    exact hh.le
  have hfz (x : ℝ) (hx : x∉K) : f x=0 := by
    apply hfzero
    have hh := not_le.mp (show ¬dist x 0≤B+1 from hx)
    rw [Real.dist_eq,sub_zero] at hh
    linarith only [hh]
  have hfcomp : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun x hx => not_imp_comm.mp (hfz x) hx) hK.isClosed
  let e (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₁ (n : ℕ) : e n ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [e,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  choose g hgd hg using fun n =>
    (hfcomp.uniformContinuous_of_continuous hf).exists_contDiff_dist_le (hep n)
  have hφf (x : ℝ) : φ x • f x = f x := by
    by_cases hx : |x|≤B
    · have hφ : φ x=1 := φ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
      rw [hφ,one_smul]
    · rw [hfzero _ (not_le.mp hx),smul_zero]
  let G (n : ℕ) : 𝓢(ℝ,ℂ) :=
    (φ.hasCompactSupport.smul_right (f':=g n)).toSchwartzMap (φ.contDiff.smul (hgd n))
  have hGz (n : ℕ) (x : ℝ) (hx : x∉K) : G n x=0 := by
    change φ x • g n x=0
    rw [hφz x hx,zero_smul]
  have hGdist (n : ℕ) (x : ℝ) : dist (G n x) (f x) ≤ e n := by
    change dist (φ x • g n x) (f x) ≤ e n
    nth_rw 1 [←hφf x]
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (by simpa [dist_eq_norm] using (hg n x).le)
  have hGc (x : ℝ) : Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    exact eventually_atTop.mp (Filter.Eventually.mono ((tendsto_order.1 hlim).2 ε hε)
      (fun n hn => (hGdist n x).trans_lt hn))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let C := max A 0
  have hC : 0≤C := le_max_right _ _
  have hfn (x : ℝ) : ‖f x‖ ≤ C := by
    by_cases hx : x∈K
    · exact (hA x hx).trans (le_max_left _ _)
    · rw [hfz x hx,norm_zero]
      exact hC
  have hGn (n : ℕ) (x : ℝ) : ‖G n x‖ ≤ C+1 := by
    have h := norm_add_le (G n x-f x) (f x)
    rw [sub_add_cancel,←dist_eq_norm] at h
    exact (h.trans (add_le_add ((hGdist n x).trans (he₁ n)) (hfn x))).trans_eq (add_comm _ _)
  exact ⟨K,G,C+1,hK,hfz,hGz,hGc,hGn⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_sq_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) :
    Tendsto (fun n => ∫ x, ‖G n x‖^2) atTop (𝓝 (∫ x, ‖f x‖^2)) := by
  have h := compactBand_DCT (G:=ℝ) hK (F:=fun x => ‖f x‖^2) (f:=fun n x => ‖G n x‖^2)
    (M:=C^2) (fun n => (G n).continuous.norm.pow 2)
    (fun n x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hGn n x) 2)
    (fun x => (hGc x).norm.pow 2)
  have hSetG (n : ℕ) : (∫ x in K, ‖G n x‖^2) = ∫ x, ‖G n x‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  have hSetF : (∫ x in K, ‖f x‖^2) = ∫ x, ‖f x‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hfz x hx])
  simpa only [hSetG,hSetF] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_fourier_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) (ξ : ℝ) :
    Tendsto (fun n => (𝓕 (G n)) ξ) atTop (𝓝 ((𝓕 f) ξ)) := by
  let χ : ℝ → ℂ := fun x => Complex.exp (((-2*Real.pi*inner ℝ x ξ:ℝ):ℂ)*Complex.I)
  have hχ : Continuous χ := by unfold χ; fun_prop
  have hχn (x : ℝ) : ‖χ x‖=1 := Complex.norm_exp_ofReal_mul_I _
  have h := compactBand_DCT (G:=ℂ) hK (F:=fun x => χ x*f x) (f:=fun n x => χ x*G n x)
    (M:=C) (fun n => hχ.mul (G n).continuous)
    (fun n x => by rw [norm_mul,hχn,one_mul]; exact hGn n x)
    (fun x => (hGc x).const_mul (χ x))
  have hSetG (n : ℕ) : (∫ x in K, χ x * G n x) = ∫ x, χ x * G n x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  have hSetF : (∫ x in K, χ x*f x) = ∫ x, χ x*f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hfz x hx])
  simp only [SchwartzMap.fourier_coe,Real.fourier_eq',smul_eq_mul]
  simpa only [hSetG,hSetF,χ] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_fourier_uniform_bound {K : Set ℝ} (hK : IsCompact K)
    {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hGz : ∀ n x, x ∉ K → G n x=0) (hGn : ∀ n x, ‖G n x‖ ≤ C)
    (n : ℕ) (ξ : ℝ) : ‖(𝓕 (G n)) ξ‖ ≤ (volume.real K)*C := by
  rw [SchwartzMap.fourier_coe]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hZG : (∫ x in K, ‖G n x‖) = ∫ x, ‖G n x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  rw [←hZG]
  have hOn : IntegrableOn (fun _ : ℝ => C) K volume := integrableOn_const hK.measure_lt_top.ne
  refine (setIntegral_mono_on (G n).integrable.norm.integrableOn hOn
    hK.isClosed.measurableSet (fun x _ => hGn n x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem schwartz_frequency_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) (R : ℝ) :
    Tendsto (fun n => ∫ β in Icc (-R) R, ‖(𝓕 (G n)) (-(β/(2*Real.pi)))‖^2)
      atTop (𝓝 (∫ β in Icc (-R) R, ‖(𝓕 f) (-(β/(2*Real.pi)))‖^2)) := by
  let ξ (β : ℝ) : ℝ := -(β/(2*Real.pi))
  let u (n : ℕ) (β : ℝ) : ℝ := ‖(𝓕 (G n)) (ξ β)‖^2
  let w (β : ℝ) : ℝ := ‖(𝓕 f) (ξ β)‖^2
  have hξ : Continuous ξ := (continuous_id.div_const _).neg
  have hu (n : ℕ) : Continuous (u n) := ((𝓕 (G n) : 𝓢(ℝ,ℂ)).continuous.comp hξ).norm.pow _
  have huw (β : ℝ) : Tendsto (fun n => u n β) atTop (𝓝 (w β)) := by
    exact (schwartz_fourier_tendsto hK hfz hGz hGc hGn (ξ β)).norm.pow _
  have hcu (n : ℕ) (β : ℝ) : ‖u n β‖ ≤ ((volume.real K)*C)^2 := by
    have hN : ‖(𝓕 (G n)) (ξ β)‖ ≤ (volume.real K)*C :=
      schwartz_fourier_uniform_bound hK hGz hGn n (ξ β)
    change |‖(𝓕 (G n)) (ξ β)‖ ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hN _
  exact compactBand_DCT (G:=ℝ) (isCompact_Icc : IsCompact (Icc (-R) R)) hu hcu huw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem continuous_angular_band {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : 0 < B) (hfzero : ∀ x, B < |x| → f x=0) (R : ℝ) :
    (∫ β in Icc (-R) R, ‖(𝓕 f) (-(β/(2*Real.pi)))‖^2) ≤ 2*Real.pi*(∫ x, ‖f x‖^2) := by
  obtain ⟨K,G,C,hK,hfz,hGz,hGc,hGn⟩ := compactSchwartzApprox hf hB hfzero
  exact le_of_tendsto_of_tendsto' (schwartz_frequency_tendsto hK hfz hGz hGc hGn R)
    ((schwartz_sq_tendsto hK hfz hGz hGc hGn).const_mul (2*Real.pi))
    (fun n => schwartz_angular_band (G n) R)

open Finset GoldbachTwistedMellin GoldbachZeroStrip
open scoped Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def sharpGramCutoff : ContDiffBump (0:ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpGramCutoff_support : tsupport (sharpGramCutoff : ℝ → ℝ) ⊆ Set.Icc (-2:ℝ) 2 := by
  rw [sharpGramCutoff.tsupport_eq]
  intro x hx
  have h : |x|≤2 := by simpa [sharpGramCutoff,Real.dist_eq] using hx
  exact abs_le.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpGramCutoff_eq_one {X x : ℝ} (hX : 0<X) (hx : X≤x) (h₂ : x≤2*X) :
    sharpGramCutoff (Real.log x-Real.log X)=1 := by
  have hp := hX.trans_le hx
  have h₀ := Real.log_le_log hX hx
  have h₁ := Real.log_le_log hp h₂
  rw [Real.log_mul (by norm_num) hX.ne'] at h₁
  apply sharpGramCutoff.one_of_mem_closedBall
  change dist (Real.log x-Real.log X) 0≤1
  rw [Real.dist_eq,sub_zero]
  exact abs_le.mpr ⟨by linarith only [h₀],by linarith only [h₁,Real.log_two_lt_d9]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpTaper_bounds (a b x : ℝ) : 0≤taper a b x ∧ taper a b x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def sharpTimeSum {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    (a b x : ℝ) : ℂ := (taper a b x:ℂ)*(∑ j∈S,c j*(x:ℂ)^((z j)-1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpTime_zero {ι : Type*} (S : Finset ι) (z c : ι→ℂ) {a b x : ℝ}
    (hx : x∉Set.Ioc a (b+1)) : sharpTimeSum S z c a b x=0 := by
  unfold sharpTimeSum
  have he : taper a b x=0 := by
    by_cases ha : x≤a
    · exact taper_left ha
    · apply taper_right
      exact le_of_lt (lt_of_not_ge fun hb => hx ⟨lt_of_not_ge ha,hb⟩)
  simp [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpTime_continuous {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) : Continuous (sharpTimeSum S z c a b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0<x
  · unfold sharpTimeSum
    refine ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousAt).mul ?_
    apply ContinuousOn.continuousAt (s:=Set.Ioi 0) _ (Ioi_mem_nhds hx)
    apply continuousOn_finsetSum
    intro j _ u hu
    exact (((differentiableAt_id.ofReal_cpow_const (z j-1) hu.ne').continuousAt).const_mul _).continuousWithinAt
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show x<a by linarith)] with u hu
    exact sharpTime_zero S z c (fun h => (not_lt_of_ge (le_of_lt hu)) h.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpTime_fourier {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    {a b : ℝ} (ha : 0<a) (hab : a+1≤b) (β : ℝ) :
    (𝓕 (sharpTimeSum S z c a b)) (-(β/(2*Real.pi))) =
      ∑ j∈S,c j*transform a b β (z j) := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioc a (b+1))
    (fun x hx => by simp [sharpTime_zero S z c hx]),
    ←intervalIntegral.integral_of_le (show a≤b+1 by linarith)]
  simp_rw [transform_eq_taper_integral ha hab,←intervalIntegral.integral_const_mul]
  have hI (j : ι) : IntervalIntegrable
      (fun x => c j*((taper a b x:ℂ)*density β (z j) x)) volume a (b+1) := by
    have hh : ContinuousOn (fun x => density β (z j) x) (Set.Icc a (b+1)) := by
      intro x hx
      exact (continuousAt_density β (z j) (ha.trans_le hx.1)).continuousWithinAt
    exact ((continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn.mul hh))).intervalIntegrable_of_Icc (by linarith)
  rw [←intervalIntegral.integral_finsetSum (fun j _ => hI j)]
  apply intervalIntegral.integral_congr
  intro x hx
  have hphase : -2*Real.pi*inner ℝ x (-(β/(2*Real.pi))) = β*x := by
    change -2*Real.pi*((-(β/(2*Real.pi)))*x)=β*x
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [hphase]
  unfold sharpTimeSum
  rw [←mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold GoldbachTwistedMellin.density GoldbachTwistedMellin.phase
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- An arbitrary exact integer trapezoid in a dyadic block has a uniform
Mellin energy bound from the unit-height zero count. -/
theorem sharpWindowMellin_energy :
    ∃ A : ℝ, 0≤A ∧ ∀ {ι : Type} (S : Finset ι) (z c : ι→ℂ)
      {X a b R B : ℝ}, 1≤X → X≤a → a+1≤b → b+1≤2*X → 0≤B →
      (∀ j∈S, 0≤(z j).re ∧ (z j).re≤1) →
      (∀ u : ℝ, ((S.filter (fun j => u≤ -(z j).im/(2*Real.pi) ∧
         -(z j).im/(2*Real.pi)≤u+1)).card:ℝ)≤B) →
      (∫ β in Set.Icc (-R) R, ‖∑ j∈S,c j*transform a b β (z j)‖^2) ≤
        A*B*(∑ j∈S,‖c j‖^2*X^(2*(z j).re-1)) := by
  have hω : ContDiff ℝ ∞ (sharpGramCutoff : ℝ→ℝ) := sharpGramCutoff.contDiff
  obtain ⟨A,hA,hgram⟩ := compact_weighted_zero_energy hω sharpGramCutoff_support
  refine ⟨2*Real.pi*A*8,by positivity,?_⟩
  intro ι S z c X a b R B hX ha hab hb hB hz hu
  have hXp : 0<X := zero_lt_one.trans_le hX
  let G : 𝓢(ℝ,ℂ) := ∑ j∈S, c j • weightedPowerSchwartz hXp (z j) hω sharpGramCutoff_support
  let f := sharpTimeSum S z c a b
  have hfa (x : ℝ) (hx : 2*X < |x|) : f x=0 := by
    apply sharpTime_zero S z c
    intro ht
    rw [abs_of_pos ((hXp.trans_le ha).trans ht.1)] at hx
    exact (not_lt_of_ge (ht.2.trans hb)) hx
  have hfC : Continuous f := sharpTime_continuous S z c (hXp.trans_le ha) b
  have hnorm (x : ℝ) : ‖f x‖≤‖G x‖ := by
    by_cases hx : x∈Set.Ioc a (b+1)
    · have hx₁ := ha.trans hx.1.le
      have hx₂ := hx.2.trans hb
      have hxp := hXp.trans_le hx₁
      have hG : G x = ∑ j∈S,c j*(x:ℂ)^((z j)-1) := by
        simp only [G,sum_apply,smul_apply,smul_eq_mul,weightedPowerSchwartz_apply,
          weightedPower,hxp,ite_true,sharpGramCutoff_eq_one hXp hx₁ hx₂,Complex.ofReal_one,one_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxp.ne'),←Complex.ofReal_log hxp.le,mul_comm (z j-1)]
      rw [hG]
      change ‖(taper a b x:ℂ)*(∑ j∈S,c j*(x:ℂ)^((z j)-1))‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sharpTaper_bounds a b x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (sharpTaper_bounds a b x).2
    · rw [show f x=0 from sharpTime_zero S z c hx,norm_zero]
      positivity
  have hfcompact : HasCompactSupport (fun x => ‖f x‖^2) := by
    apply (isCompact_Icc : IsCompact (Set.Icc (-(2*X)) (2*X))).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hneg
    have hx₀ := hfa x (not_le.mp (fun h => hneg (abs_le.mp h)))
    exact Function.mem_support.mp hx (by simp [hx₀])
  have hIf : Integrable (fun x => ‖f x‖^2) := (hfC.norm.pow 2).integrable_of_hasCompactSupport hfcompact
  have hIG : Integrable (fun x => ‖G x‖^2) :=
    (memLp_two_iff_integrable_sq_norm G.continuous.aestronglyMeasurable).mp (G.memLp 2)
  have htime := integral_mono hIf hIG (fun x => pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2)
  have hband := continuous_angular_band hfC (by positivity : 0<2*X) hfa R
  have hcopy : ∀ β, (𝓕 f) (-(β/(2*Real.pi))) = ∑ j∈S,c j*transform a b β (z j) :=
    sharpTime_fourier S z c (hXp.trans_le ha) hab
  simp_rw [hcopy] at hband
  have hFG (ξ : ℝ) : (𝓕 G) ξ = ∑ j∈S,c j * (𝓕 (weightedPowerSchwartz hXp (z j) hω sharpGramCutoff_support)) ξ := by
    simp only [G,FourierTransform.fourier_sum,FourierTransform.fourier_smul,sum_apply,
      smul_apply,smul_eq_mul]
  calc
    _ ≤ 2*Real.pi*(∫ x, ‖f x‖^2) := hband
    _ ≤ 2*Real.pi*(∫ x, ‖G x‖^2) := mul_le_mul_of_nonneg_left htime (by positivity)
    _ = 2*Real.pi*(∫ ξ, ‖(𝓕 G) ξ‖^2) := by rw [schwartz_fourier_time_energy]
    _ ≤ 2*Real.pi*((A*(8*B))*(∑ j∈S,‖c j‖^2*X^(2*(z j).re-1))) := by
      simp_rw [hFG]
      exact mul_le_mul_of_nonneg_left (hgram S z c hX hB hz hu) (by positivity)
    _ = _ := by ring

end GoldbachSharpWindowGram



namespace GoldbachOuterHigh

open Finset MeasureTheory Goldbach GoldbachTwistedMellin GoldbachOuterConductor
open scoped Classical Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem scaled_ordinal_occupancy {ι : Type*} (S : Finset ι) (h w : ι → ℝ)
    {B : ℝ} (hw : ∀ i ∈ S, 0≤w i)
    (hunit : ∀ t : ℝ, (∑ i∈S.filter (fun i => t≤h i ∧ h i≤t+1),w i) ≤ B)
    (y : ℝ) :
    (∑ i∈S.filter (fun i => y≤-h i/(2*Real.pi) ∧ -h i/(2*Real.pi)≤y+1),w i) ≤ 9*B := by
  let A : ℝ := -(2*Real.pi)*(y+1)
  let U := S.filter (fun i => y≤-h i/(2*Real.pi) ∧ -h i/(2*Real.pi)≤y+1)
  let k (i : ι) := ⌊h i-A⌋₊
  have hp : 0<2*Real.pi := by positivity
  have hgeom (i : ι) (hi : i∈U) : 0≤h i-A ∧ h i-A≤8 := by
    obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hi
    have hl := (div_le_iff₀ hp).mp hy₂
    have hh := (le_div_iff₀ hp).mp hy₁
    have hπ := Real.pi_lt_four
    constructor
    · dsimp [A]
      linarith only [hl]
    · dsimp [A]
      linarith only [hh, hπ]
  have hk (i : ι) (hi : i∈U) : k i∈range 9 :=
    mem_range.mpr ((Nat.floor_lt (hgeom i hi).1).mpr (by norm_num; linarith only [(hgeom i hi).2]))
  change ∑ i∈U,w i ≤ _
  rw [←sum_fiberwise_of_maps_to hk w]
  calc
    _ ≤ ∑ j∈range 9,B := by
      apply sum_le_sum
      intro j _
      have hsub : U.filter (fun i => k i=j) ⊆
          S.filter (fun i => A+j≤h i ∧ h i≤A+j+1) := by
        intro i hi
        obtain ⟨hiU,hij⟩ := mem_filter.mp hi
        have h₁ := Nat.floor_le (hgeom i hiU).1
        have h₂ := Nat.lt_floor_add_one (h i-A)
        change (⌊h i-A⌋₊ : ℕ)=j at hij
        rw [hij] at h₁ h₂
        exact mem_filter.mpr ⟨(mem_filter.mp hiU).1,by linarith only [h₁],by linarith only [h₂]⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw i (mem_filter.mp hi).1)).trans ?_
      exact hunit (A+j)
    _ = _ := by simp [nsmul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gram_residue_per_character :
    ∃ C : ℝ, 0≤C ∧ ∀ (X a b R T : ℝ) (r : ℕ) [NeZero r],
      1≤X → X≤a → a+1≤b → b+1≤2*X → 0≤R → 0≤T →
      ∀ (χ : DirichletCharacter ℂ r) (Z : Finset ℂ),
      (∀ z∈Z, 1/2≤z.re ∧ z.re≤1 ∧ |z.im|≤T) →
      bandEnergy (residue a b χ Z) R ≤
        C*logHeight r (T+2)*X*
          (∑ z∈Z,(analyticOrderNatAt (regularizedL χ) z:ℝ)*X^(2*(z.re-1))) := by
  classical
  obtain ⟨D,hD,hG⟩ := GoldbachSharpWindowGram.sharpWindowMellin_energy
  obtain ⟨B,hB,hUnit⟩ := unit_height_multiplicity_bound
  refine ⟨(2*Real.pi)⁻¹*D*(9*B),by positivity,?_⟩
  intro X a b R T r _ hX ha hab hb hR hT χ Z hZ
  let m (z : ℂ) := analyticOrderNatAt (regularizedL χ) z
  let S : Finset (Sigma fun _ : ℂ => ℕ) := Z.sigma (fun z => range (m z))
  let U := B*logHeight r (T+2)
  have hU : 0≤U := mul_nonneg hB.le (zero_le_one.trans (logHeight_ge_one r _))
  have hRealMass (y : ℝ) :
      (∑ z∈Z.filter (fun z => y≤z.im ∧ z.im≤y+1),(m z:ℝ)) ≤ U :=
    hUnit r χ r le_rfl T hT Z
      (fun z hz => ⟨(hZ z hz).1,(hZ z hz).2.1.trans (by norm_num),(hZ z hz).2.2⟩) y
  have hOcc (y : ℝ) :
      ((S.filter (fun z => y≤-z.1.im/(2*Real.pi) ∧ -z.1.im/(2*Real.pi)≤y+1)).card:ℝ) ≤ 9*U := by
    have hEq : (S.filter (fun z => y≤-z.1.im/(2*Real.pi) ∧ -z.1.im/(2*Real.pi)≤y+1)) =
        (Z.filter (fun z => y≤-z.im/(2*Real.pi) ∧ -z.im/(2*Real.pi)≤y+1)).sigma
          (fun z => range (m z)) := by
      ext i
      simp only [S,mem_sigma,mem_filter]
      tauto
    rw [hEq,card_sigma,Nat.cast_sum]
    simp only [card_range]
    exact scaled_ordinal_occupancy Z Complex.im (fun z => (m z:ℝ))
      (fun z _ => Nat.cast_nonneg (m z)) hRealMass y
  have hg := hG S (fun i => i.1) (fun _ => (1:ℂ)) (X:=X)
    (R:=(2*Real.pi)*R) (B:=9*U) hX ha hab hb (by positivity)
    (fun i hi => by
      have hz := hZ i.1 (mem_sigma.mp hi).1
      exact ⟨by linarith only [hz.1],hz.2.1⟩) hOcc
  let f (β : ℝ) := ∑ z∈Z,(m z:ℂ)*transform a b β z
  have hf (β : ℝ) : (∑ i∈S,(1:ℂ)*transform a b β i.1) = f β := by
    simp only [S,f,Finset.sum_sigma,one_mul,sum_const,card_range,nsmul_eq_mul]
  have hDg : (∑ i∈S,‖(1:ℂ)‖^2*X^(2*i.1.re-1)) =
      ∑ z∈Z,(m z:ℝ)*X^(2*z.re-1) := by
    simp only [S,Finset.sum_sigma,norm_one,one_pow,one_mul,sum_const,card_range,nsmul_eq_mul]
  simp_rw [hf,hDg] at hg
  let p : ℝ := 2*Real.pi
  have hp : 0<p := by dsimp [p]; positivity
  have hpR : 0≤p*R := mul_nonneg hp.le hR
  have hscale : bandEnergy (residue a b χ Z) R =
      p⁻¹*(∫ v in Set.Icc (-(p*R)) (p*R),‖f v‖^2) := by
    change (∫ v in Set.Icc (-R) R,‖f (p*v)‖^2) = _
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (by linarith only [hR] : -R≤R),
      ←intervalIntegral.integral_of_le (by linarith only [hpR] : -(p*R)≤p*R),
      intervalIntegral.integral_comp_mul_left (fun v => ‖f v‖^2) hp.ne',
      mul_neg,smul_eq_mul]
  have hX0 : 0<X := zero_lt_one.trans_le hX
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hp.le)).trans_eq ?_
  have hexp (z : ℂ) : X^(2*z.re-1)=X*X^(2*(z.re-1)) := by
    calc
      _ = X^(1+(2*(z.re-1))) := by congr 1; ring
      _ = X*X^(2*(z.re-1)) := by rw [Real.rpow_add hX0,Real.rpow_one]
  simp_rw [hexp]
  have hsum : (∑ z∈Z,(m z:ℝ)*(X*X^(2*(z.re-1)))) =
      X*(∑ z∈Z,(m z:ℝ)*X^(2*(z.re-1))) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  rw [hsum]
  dsimp only [p,U,m]
  ring

end GoldbachOuterHigh



namespace GoldbachOuterHigh

open Finset Filter Goldbach GoldbachTwistedMellin GoldbachOuterConductor GoldbachOuterFar
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem contour_logHeight_le {n : ℝ} (hn : 2≤n) (r : ℕ) [NeZero r]
    (hr : (r:ℝ)≤n) : logHeight r (n^9+2)≤11*(1+Real.log n) := by
  have hn0 : 0<n := by linarith only [hn]
  unfold Goldbach.logHeight
  rw [abs_of_nonneg (by positivity : 0 ≤ n^9+2)]
  have hp : 4≤n^9 := (show (4:ℝ)≤(2:ℝ)^9 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn _)
  have hg : 2*(r:ℝ)*(n^9+2+2)≤(2*n)^10 := calc
    _ ≤ (2*n)*(2*n^9) := by gcongr <;> linarith
    _ ≤ _ := by nlinarith only [show 0≤n^10 by positivity]
  have hr0 : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have hh := Real.log_le_log (by positivity : 0 < 2*(r:ℝ)*(n^9+2+2)) hg
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) hn0.ne'] at hh
  rw [show (2:ℝ)+(n^9+2)=n^9+2+2 by ring]
  have hnn := Real.log_nonneg (show 1≤n by linarith only [hn])
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh, Real.log_two_lt_d9,hnn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def farContourZeros (n H : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r≠0 then
    let _ : NeZero r := ⟨hr⟩
    (boxZeros χ (σ r χ) 2 (-T r χ) (T r χ)).filter
      (fun z => |z.im|≤n^(1/1000:ℝ)*H/r ∧ z.re<farCutoff n)
  else ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem farContourZeros_spec {n H : ℝ}
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hσ : (1/2:ℝ)≤σ r χ)
    {z : ℂ} (hz : z∈farContourZeros n H σ T r χ) :
    (1/2:ℝ)≤z.re ∧ z.re≤1 ∧ z.re≤farCutoff n ∧
     |z.im|≤n^(1/1000:ℝ)*H/r ∧ regularizedL χ z=0 := by
  simp only [farContourZeros,dite_eq_left (NeZero.ne r),mem_filter] at hz
  obtain ⟨hbox,hZero⟩ := (mem_boxZeros χ _ _ _ _ z).mp hz.1
  simp only [mem_reProdIm, Set.mem_Icc] at hbox
  exact ⟨hσ.trans hbox.1.1,le_of_not_gt (fun hh => regularizedL_ne_zero_right χ hh hZero),
    hz.2.2.le,hz.2.1,hZero⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem far_lift_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X a b H : ℝ) (P : ℕ),
      (n:ℝ)/(Real.log n)^100≤X → X≤n → X≤a → a+1≤b → b+1≤2*X →
      0<H → H≤(n:ℝ)^(1/2:ℝ) → 1≤P → (P:ℝ)≤(n:ℝ)^(1/3:ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r≤P → χ.IsPrimitive →
        ∀ z∈F r χ, (1/2:ℝ)≤z.re ∧ z.re≤1 ∧ z.re≤farCutoff n ∧
          |z.im|≤(n:ℝ)^(1/1000:ℝ)*H/r ∧ regularizedL χ z=0) →
      (∑ q∈Icc 1 P,levelHighEnergy a b (H/((q:ℝ)*(n:ℝ))) F q)≤
        ε*X/(1+Real.log n)^2 := by
  obtain ⟨A,hA,hGram⟩ := gram_residue_per_character
  let K := 1+44*A
  have hK : 0<K := by dsimp [K]; positivity
  filter_upwards [low_far_mass_eventually (div_pos hε hK),
    power_scale_X_eventually,eventually_ge_atTop (2:ℕ)] with n hMass hScale hn
  intro X a b H P hX hXn ha hab hb hH hH' hP hPn F hF
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by linarith only [hn2]
  have hn0 : (0:ℝ)<n := by linarith only [hn2]
  have hPn' : (P:ℝ)≤n := hPn.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ)≤1 by norm_num))
  have hX' := hScale X hX
  have hX1 : 1≤X := (Real.one_le_rpow hn1 (by norm_num)).trans hX'
  have ha0 : 0<a := zero_lt_one.trans_le (hX1.trans ha)
  let L := 1+Real.log (n:ℝ)
  have hL : 0<L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  let W := ∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    farDiagonal X F r χ
  let V := ∑ r∈Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    bandEnergy (highResidueAt a b F r χ) (H/((r:ℝ)*(n:ℝ)))
  have hV0 : 0≤V := sum_nonneg (fun r _ => sum_nonneg (fun χ _ => bandEnergy_nonneg ..))
  have hV : V≤(11*A*L*X)*W := by
    unfold V W
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    have hr1 := (mem_Icc.mp hr).1
    have hrP := (mem_Icc.mp hr).2
    let _ : NeZero r := ⟨(zero_lt_one.trans_le hr1).ne'⟩
    have hrn : (r:ℝ)≤n := (show (r:ℝ)≤P by exact_mod_cast hrP).trans hPn'
    have hrx : (1:ℝ)≤r := by exact_mod_cast hr1
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro χ hχ
    have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
    have hAbs (z : ℂ) (hz : z∈F r χ) : |z.im|≤(n:ℝ)^9 := by
      refine (hF r χ hrP hp z hz).2.2.2.1.trans ?_
      calc
        _ ≤ (n:ℝ)^(1/1000:ℝ)*H := div_le_self (by positivity) hrx
        _ ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ)^(1/2:ℝ) :=
          mul_le_mul_of_nonneg_left hH' (by positivity)
        _ ≤ _ := by
          rw [←Real.rpow_add hn0,←Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hG := hGram X a b (H/((r:ℝ)*(n:ℝ))) (n^9) r hX1 ha hab hb
      (by positivity) (by positivity) χ (F r χ) (fun z hz => by
        have h := hF r χ hrP hp z hz
        exact ⟨h.1,h.2.1,hAbs z hz⟩)
    rw [highResidueAt,dite_eq_left (NeZero.ne r),farDiagonal,dite_eq_left (NeZero.ne r)]
    refine hG.trans ?_
    have ht := contour_logHeight_le hn2 r hrn
    calc
      _ ≤ (A*(11*L)*X) * (∑ z∈F r χ,(analyticOrderNatAt (regularizedL χ) z:ℝ)*X^(2*(z.re-1))) := by
        gcongr
        all_goals
          first | exact ht | exact sum_nonneg (fun _ _ => by positivity) | positivity
      _ = _ := by
        simp_rw [show ∀ z : ℂ, 2*(z.re-1)=2*z.re-2 from fun z => by ring]
        ring
  have hM := hMass X H P hX' hH' hP hPn F (fun r _ χ hr hp z hz => by
    have h := hF r χ hr hp z hz
    exact ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)
  change W≤(ε/K)/L^5 at hM
  calc
    _ ≤ (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*V :=
      lifted_high_residue_energy_le hn0 ha0 hab hH P hP F
    _ ≤ (4*L^2)*V := mul_le_mul_of_nonneg_right (lift_weight_le_log hn2 hP hPn') hV0
    _ ≤ (4*L^2)*((11*A*L*X)*W) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ (4*L^2)*((11*A*L*X)*((ε/K)/L^5)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
    _ = (44*A/K)*(ε*X/L^2) := by field_simp [hL.ne',hK.ne']; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hK).mpr (by dsimp [K]; linarith))

end GoldbachOuterHigh

end

section

open Finset Filter MeasureTheory Set FourierTransform
open scoped Interval FourierTransform SchwartzMap ContDiff Convolution
noncomputable section

namespace GoldbachOuterMellin

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def box : ℝ → ℂ := (Set.Ioc 0 1).indicator fun _ => 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem box_integrable : Integrable box := by
  unfold box
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact continuous_const.integrableOn_Ioc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def boxed (g : ℝ → ℂ) : ℝ → ℂ := g ⋆[ContinuousLinearMap.mul ℂ ℂ] box

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem boxed_eq (g : ℝ → ℂ) (t : ℝ) :
    boxed g t = ∫ s in Set.Ico (t-1) t,g s := by
  unfold boxed MeasureTheory.convolution
  rw [← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    have h : t-s ∈ Set.Ioc (0:ℝ) 1 ↔ s ∈ Set.Ico (t-1) t := by
      simp only [Set.mem_Ioc,Set.mem_Ico]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases hs : s ∈ Set.Ico (t-1) t
    · rw [indicator_of_mem hs]
      simp [box,indicator_of_mem (h.mpr hs)]
    · rw [indicator_of_notMem hs]
      simp [box,indicator_of_notMem (mt h.mp hs)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def mass (g : ℝ → ℂ) (j : ℤ) : ℝ := ∫ s in Set.Ioc (j:ℝ) ((j:ℝ)+1),‖g s‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mass_nonneg (g : ℝ → ℂ) (j : ℤ) : 0 ≤ mass g j :=
  integral_nonneg (fun _ => norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem boxed_cell_le (g : ℝ → ℂ) (hg : Integrable g) {t : ℝ} {j : ℤ}
    (ht : t ∈ Set.Ioc (j:ℝ) ((j:ℝ)+1)) :
    ‖boxed g t‖ ≤ mass g (j-1)+mass g j := by
  obtain ⟨hl,hr⟩ := ht
  have hsub : Set.Ico (t-1) t ⊆ Set.Ioc ((j:ℝ)-1) ((j:ℝ)+1) := by
    intro s hs
    exact ⟨by linarith [hs.1],hs.2.le.trans hr⟩
  rw [boxed_eq]
  calc
    _ ≤ ∫ s in Set.Ico (t-1) t,‖g s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioc ((j:ℝ)-1) ((j:ℝ)+1),‖g s‖ :=
      setIntegral_mono_set hg.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallySubset
    _ = _ := by
      unfold mass
      simp only [Int.cast_sub,Int.cast_one,sub_add_cancel]
      rw [← intervalIntegral.integral_of_le (by linarith : (j:ℝ)-1≤(j:ℝ)+1),
        ← intervalIntegral.integral_of_le (by linarith : (j:ℝ)-1≤j),
        ← intervalIntegral.integral_of_le (by linarith : (j:ℝ)≤(j:ℝ)+1)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        hg.norm.intervalIntegrable hg.norm.intervalIntegrable).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem boxed_zero_outside {g : ℝ → ℂ} {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    ∀ t ∉ Set.Ioc (A:ℝ) ((B:ℝ)+1),boxed g t=0 := by
  intro t ht
  rw [boxed_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  apply hSupp
  intro h
  exact ht ⟨h.1.trans hs.2,by linarith [h.2,hs.1]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem integer_cells (A B : ℤ) :
    (⋃ j ∈ (Finset.Icc A B), Set.Ioc (j:ℝ) ((j:ℝ)+1)) = Set.Ioc (A:ℝ) ((B:ℝ)+1) := by
  ext t
  simp only [Set.mem_iUnion,Set.mem_Ioc]
  constructor
  · rintro ⟨j,hj,h1,h2⟩
    obtain ⟨hj0,hj1⟩ := Finset.mem_Icc.mp hj
    exact ⟨(by exact_mod_cast hj0 : (A:ℝ)≤j).trans_lt h1,by linarith [show (j:ℝ)≤B by exact_mod_cast hj1]⟩
  · rintro ⟨h1,h2⟩
    let j := ⌈t⌉-1
    refine ⟨j,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
    · dsimp [j]
      have ha : A < ⌈t⌉ := by
        exact_mod_cast h1.trans_le (Int.le_ceil t)
      omega
    · dsimp [j]
      have hb : ⌈t⌉ ≤ B+1 := Int.ceil_le.mpr (by push_cast; exact h2)
      omega
    · dsimp [j]
      push_cast
      linarith only [Int.ceil_lt_add_one t]
    · dsimp [j]
      push_cast
      exact (Int.le_ceil t).trans (by ring_nf; rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem integer_cells_disjoint (A B : ℤ) :
    (↑(Finset.Icc A B) : Set ℤ).PairwiseDisjoint
      (fun j => Set.Ioc (j:ℝ) ((j:ℝ)+1)) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro x hs ht
  rcases lt_or_gt_of_ne hij with h|h
  · have hi : i + 1 ≤ j := by omega
    have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hi
    exact (not_lt_of_ge (hs.2.trans h')) ht.1
  · have hj : j + 1 ≤ i := by omega
    have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hj
    exact (not_lt_of_ge (ht.2.trans h')) hs.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem boxed_norm_bound {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    ‖boxed g t‖ ≤ ∫ s,‖g s‖ := by
  rw [boxed_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem boxed_square_integrable {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun t => ‖boxed g t‖^2) := by
  have h := hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) box_integrable
  have hH : Integrable (boxed g) := h
  have hh := hH.norm.const_mul (∫ s,‖g s‖)
  apply hh.mono' (hH.norm.aestronglyMeasurable.pow 2)
  filter_upwards with t
  change |‖boxed g t‖^2| ≤ (∫ s,‖g s‖)*‖boxed g t‖
  rw [abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (boxed_norm_bound hg t) (norm_nonneg _)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem boxed_square_le {g : ℝ → ℂ} (hg : Integrable g) {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    (∫ t, ‖boxed g t‖^2) ≤ 4 * ∑ j ∈ Finset.Icc (A-1) B, (mass g j)^2 := by
  let f (t : ℝ) := ‖boxed g t‖^2
  let C (j : ℤ) := Set.Ioc (j:ℝ) ((j:ℝ)+1)
  let J := Finset.Icc A B
  let K := Finset.Icc (A-1) B
  have hf : Integrable f := boxed_square_integrable hg
  have hout : ∀ t ∉ Set.Ioc (A:ℝ) ((B:ℝ)+1), f t=0 := by
    intro t ht
    simp [f,boxed_zero_outside hSupp t ht]
  have hwhole : (∫ t,f t) = ∫ t in Set.Ioc (A:ℝ) ((B:ℝ)+1),f t := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      by_cases h : t ∈ Set.Ioc (A:ℝ) ((B:ℝ)+1)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,hout t h]
  have hint (j : ℤ) :
      (∫ t in C j,f t) ≤ 2*((mass g (j-1))^2+(mass g j)^2) := by
    let c := 2*((mass g (j-1))^2+(mass g j)^2)
    have hlocal (t : ℝ) (ht : t ∈ C j) : f t ≤ c := by
      have hnorm := boxed_cell_le g hg ht
      refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
      unfold c
      nlinarith only [sq_nonneg (mass g (j-1)-mass g j)]
    have hconst : IntegrableOn (fun _ : ℝ => c) (C j) :=
      continuous_const.integrableOn_Ioc
    calc
      _ ≤ ∫ _t in C j,c := setIntegral_mono_on hf.integrableOn hconst measurableSet_Ioc hlocal
      _ = c := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : (j:ℝ)≤(j:ℝ)+1)]
        simp [C, smul_eq_mul]
  change (∫ t,f t) ≤ _
  rw [hwhole,← integer_cells,integral_biUnion_finset J (fun j _ => measurableSet_Ioc)
    (integer_cells_disjoint A B) (fun j _ => hf.integrableOn)]
  have hJ : J ⊆ K := fun j hj => by
    obtain ⟨hj0,hj1⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,hj1⟩
  have hm : J.image (fun j => j-1) ⊆ K := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi0,hi1⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hs₁ := sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => sq_nonneg (mass g j))
  have hs₂ := sum_le_sum_of_subset_of_nonneg hm (fun j _ _ => sq_nonneg (mass g j))
  rw [sum_image (fun i _ j _ h => by omega)] at hs₂
  calc
    _ ≤ ∑ j ∈ J,2*((mass g (j-1))^2+(mass g j)^2) := sum_le_sum fun j _ => hint j
    _ ≤ _ := by
      rw [← mul_sum,Finset.sum_add_distrib]
      change _ ≤ 4*∑ j ∈ K, (mass g j)^2
      linarith only [hs₁,hs₂]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Identify the ordinary Fourier integral with the L² transform by testing
against compactly supported smooth functions. Box functions need not be smooth. -/
private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem box_re_fourier {y : ℝ} (hy : |2*Real.pi*y| ≤ 1) :
    1/2 ≤ (𝓕 box y).re := by
  have h : (𝓕 box y).re = ∫ s in (0:ℝ)..1, Real.cos (-2*Real.pi*s*y) := by
    have he : (𝓕 box y) = ∫ s in Set.Ioc (0:ℝ) 1,
        Complex.exp (((-2*Real.pi*s*y:ℝ):ℂ)*Complex.I) := by
      rw [Real.fourier_eq',←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        by_cases hs : s ∈ Set.Ioc (0:ℝ) 1
        · simp only [box,indicator_of_mem hs,smul_eq_mul,mul_one,Real.inner_apply]
          congr 2
          push_cast
          ring
        · simp only [box,indicator_of_notMem hs,smul_zero]
    rw [he,intervalIntegral.integral_of_le zero_le_one]
    have hh : IntegrableOn (fun s : ℝ => Complex.exp (((-2*Real.pi*s*y:ℝ):ℂ)*Complex.I))
        (Set.Ioc (0:ℝ) 1) volume := by
      exact (by fun_prop : Continuous
        (fun s : ℝ => Complex.exp (((-2*Real.pi*s*y:ℝ):ℂ)*Complex.I))).integrableOn_Ioc
    calc
      _ = ∫ t in Set.Ioc (0:ℝ) 1,
          RCLike.re (Complex.exp (((-2*Real.pi*t*y:ℝ):ℂ)*Complex.I)) :=
        (integral_re hh).symm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp [Complex.exp_re, RCLike.re_to_complex]
  rw [h]
  have hc : Continuous (fun t : ℝ => Real.cos (-2*Real.pi*t*y)) := by fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (f:=fun _ : ℝ => (1/2:ℝ)) (g:=fun t => Real.cos (-2*Real.pi*t*y))
    intervalIntegrable_const (hc.intervalIntegrable 0 1) (by
      intro t ht
      have harg : |-2*Real.pi*t*y| ≤ 1 := by
        have he : -2*Real.pi*t*y = -(2*Real.pi*y)*t := by ring
        rw [he,abs_mul,abs_neg,abs_of_nonneg ht.1]
        exact mul_le_one₀ hy ht.1 ht.2
      have hsq := pow_le_pow_left₀ (abs_nonneg _) harg 2
      rw [sq_abs, one_pow] at hsq
      linarith only [Real.one_sub_sq_div_two_le_cos (x := -2*Real.pi*t*y),hsq])
  simpa [intervalIntegral.integral_const] using hh

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem short_fourier_energy_le {g : ℝ → ℂ} (hg : Integrable g) {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0)
    (U : Set ℝ) (hU : MeasurableSet U) (hB : ∀ y ∈ U, |2*Real.pi*y| ≤ 1) :
    (∫ y in U, ‖𝓕 g y‖^2) ≤ 16*∑ j ∈ Finset.Icc (A-1) B, (mass g j)^2 := by
  let F (t : ℝ) := ‖𝓕 g t‖^2
  let S (t : ℝ) := ‖𝓕 (boxed g) t‖^2
  have hb : Integrable (boxed g) :=
    hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) box_integrable
  have hlp : MemLp (boxed g) 2 :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).2 (boxed_square_integrable hg)
  have hP := box_plancherel hb hlp
  have hS : Integrable S := hP.1
  have hdom (t : ℝ) (ht : t∈U) : F t ≤ 4*S t := by
    have hw : 1/2 ≤ ‖𝓕 box t‖ := (box_re_fourier (hB t ht)).trans (Complex.re_le_norm _)
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hw 2
    unfold F S boxed
    rw [Real.fourier_mul_convolution_eq hg box_integrable,norm_mul,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖𝓕 g t‖)]
  have hc : Continuous F := by
    have h := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
    exact (show Continuous (𝓕 g) from h).norm.pow 2
  have hFI : IntegrableOn F U :=
    ((hS.const_mul 4).integrableOn).mono' hc.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem hU] with t ht
        change |F t| ≤ 4 * S t
        rw [abs_of_nonneg (show 0 ≤ F t from sq_nonneg _)]
        exact hdom t ht)
  calc
    _ ≤ ∫ t in U,4*S t := setIntegral_mono_on hFI (hS.const_mul _).integrableOn hU hdom
    _ ≤ 4*(∫ t,S t) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hS (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num)
    _ ≤ _ := by
      change 4*(∫ t, ‖𝓕 (boxed g) t‖^2) ≤ _
      rw [hP.2]
      have hw := boxed_square_le hg hSupp
      linarith only [hw]

end GoldbachOuterMellin


namespace GoldbachOuterMellin

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def physicalProfile (X a : ℝ) (w : ℝ → ℂ) (g : ℝ → ℂ) : ℝ → ℂ :=
  (Set.Icc X (2*X)).indicator fun x => w x * (↑(x^a) : ℂ) *
    𝓕 g (Real.log (x/X)/(2*Real.pi))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem physicalProfile_energy {X a : ℝ} (hX : 0<X) (ha : 0 ≤ 2*a+1)
    {w g : ℝ → ℂ} (hw : Measurable w) (hw1 : ∀ x, ‖w x‖≤1)
    (hg : Integrable g) {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    Integrable (physicalProfile X a w g) ∧
    MemLp (physicalProfile X a w g) 2 ∧
    (∫ x, ‖physicalProfile X a w g x‖^2) ≤
      (32*Real.pi*(2*X)^(2*a+1))*∑ j ∈ Finset.Icc (A-1) B, (mass g j)^2 := by
  let S := Set.Icc X (2*X)
  let U := Set.Icc (0:ℝ) (Real.log 2/(2*Real.pi))
  let k := 2*Real.pi
  let φ (y : ℝ) := X*Real.exp (k*y)
  let F (x : ℝ) := w x * (↑(x^a):ℂ) * 𝓕 g (Real.log (x/X)/k)
  let W (x : ℝ) := ‖F x‖^2
  have hk : 0<k := by dsimp [k]; positivity
  have hu : 0 ≤ Real.log 2 / k := by exact div_nonneg (Real.log_nonneg (by norm_num)) hk.le
  have hgC : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hzC : ContinuousOn (fun x : ℝ => (↑(x^a):ℂ) * 𝓕 g (Real.log (x/X)/k)) S := by
    apply ContinuousOn.mul
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact continuousOn_id.rpow_const fun x hx => Or.inl (hX.trans_le hx.1).ne'
    · have hdiv : ContinuousOn (fun x : ℝ => x/X) S := (continuous_id.div_const X).continuousOn
      have hlog := (hdiv.log (fun x hx => (div_pos (hX.trans_le hx.1) hX).ne')).div_const k
      exact hgC.continuousOn.comp hlog (fun _ _ => Set.mem_univ _)
  have hF : Measurable F := by
    refine (hw.mul ?_).mul (hgC.measurable.comp
      ((Real.measurable_log.comp (measurable_id.div_const X)).div_const k))
    exact Complex.measurable_ofReal.comp (measurable_id.pow_const _)
  have hW : IntegrableOn W S := by
    have hz := (hzC.norm.pow 2).integrableOn_compact (μ:=volume) isCompact_Icc
    refine hz.mono' (hF.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W x from sq_nonneg _)]
    have he : F x = w x * ((↑(x^a):ℂ) * 𝓕 g (Real.log (x/X)/k)) := by dsimp [F]; ring
    dsimp [W]
    rw [he,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      calc
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hw1 x) (norm_nonneg _)
        _ = _ := one_mul _) 2
  have h1 : IntegrableOn F S := by
    refine (hzC.norm.integrableOn_compact isCompact_Icc).mono' hF.aestronglyMeasurable ?_
    filter_upwards with x
    calc
      ‖F x‖ = ‖w x‖ * ‖(↑(x^a):ℂ) * 𝓕 g (Real.log (x/X)/k)‖ := by
        rw [show F x = w x * ((↑(x^a):ℂ) * 𝓕 g (Real.log (x/X)/k)) by dsimp [F]; ring,norm_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hw1 x) (norm_nonneg _)).trans_eq (one_mul _)
  have hP1 : Integrable (physicalProfile X a w g) :=
    (integrable_indicator_iff measurableSet_Icc).2 h1
  have hP2 : Integrable (fun x => ‖physicalProfile X a w g x‖^2) := by
    have he : (fun x => ‖physicalProfile X a w g x‖^2) = S.indicator W := by
      funext x
      by_cases hx : x∈S
      · simp [physicalProfile,S,F,k,W,hx]
      · simp [physicalProfile,S,F,k,W,hx]
    rw [he]
    exact (integrable_indicator_iff measurableSet_Icc).2 hW
  refine ⟨hP1,(memLp_two_iff_integrable_sq_norm hP1.aestronglyMeasurable).2 hP2,?_⟩
  have hφder (y : ℝ) : HasDerivAt φ (k*φ y) y := by
    have hd := ((Real.hasDerivAt_exp (k*y)).comp y ((hasDerivAt_id y).const_mul k)).const_mul X
    convert hd using 1 <;> dsimp [φ,id] <;> ring
  have hφmono : Monotone φ := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk.le)) hX.le
  have hφ₀ : φ 0 = X := by simp [φ]
  have hφ₁ : φ (Real.log 2/k) = 2*X := by
    dsimp [φ]
    rw [show k*(Real.log 2/k)=Real.log 2 by field_simp, Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have him : φ '' U = S := by
    rw [show U = Set.Icc 0 (Real.log 2/k) by rfl]
    unfold S
    have hc : Continuous φ := by unfold φ; fun_prop
    rw [ContinuousOn.image_Icc_of_monotoneOn hu hc.continuousOn
      (hφmono.monotoneOn _), hφ₀,hφ₁]
  have hchange : (∫ x in S, W x) = ∫ y in U, (k*φ y)*W (φ y) := by
    rw [← him]
    exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun x _ => (hφder x).hasDerivWithinAt) (hφmono.monotoneOn U) W
  have hsuppInt : (∫ x, ‖physicalProfile X a w g x‖^2) = ∫ x in S,W x := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x∈S <;> simp [physicalProfile,S,F,k,W,hx]
  rw [hsuppInt,hchange]
  have hM : IntegrableOn (fun y => (k*(2*X)^(2*a+1))*‖𝓕 g y‖^2) U :=
    ((hgC.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).const_mul _
  have hdom (y : ℝ) (hy : y∈U) : (k*φ y)*W (φ y) ≤
      (k*(2*X)^(2*a+1))*‖𝓕 g y‖^2 := by
    have hφp : 0<φ y := mul_pos hX (Real.exp_pos _)
    have hφS : φ y∈S := him ▸ Set.mem_image_of_mem φ hy
    have he : Real.log (φ y/X)/k=y := by
      dsimp [φ]
      rw [show X*Real.exp (k*y)/X=Real.exp (k*y) by field_simp,
        Real.log_exp, show k*y/k=y by field_simp]
    have hpow : ‖(↑((φ y)^a):ℂ)‖^2 * φ y = (φ y)^(2*a+1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hφp.le _)]
      calc
        _ = ((φ y)^a)^(2:ℝ) * φ y := by simp
        _ = (φ y)^(a*2) * φ y := by rw [Real.rpow_mul hφp.le]
        _ = (φ y)^(a*2) * (φ y)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hφp]; congr 1; ring
    have hx : W (φ y) ≤ ‖(↑((φ y)^a):ℂ)‖^2 * ‖𝓕 g y‖^2 := by
      dsimp [W,F]
      rw [he, norm_mul, norm_mul, mul_pow, mul_pow, mul_assoc]
      simpa only [one_pow,one_mul] using (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hw1 _) 2)
        (show 0 ≤ ‖(↑((φ y)^a):ℂ)‖^2 * ‖𝓕 g y‖^2 by positivity))
    calc
      _ ≤ (k*φ y)*(‖(↑((φ y)^a):ℂ)‖^2*‖𝓕 g y‖^2) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (k*(φ y)^(2*a+1))*‖𝓕 g y‖^2 := by rw [← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hφp.le hφS.2 ha) hk.le) (sq_nonneg _)
  have hUbox : ∀ y∈U, |2*Real.pi*y|≤1 := by
    intro y hy
    change |k*y| ≤ 1
    rw [abs_of_nonneg (mul_nonneg hk.le hy.1)]
    have hy' : k*y ≤ Real.log 2 := by
      simpa [mul_comm] using (le_div_iff₀ hk).1 hy.2
    exact hy'.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))])
  have hI : IntegrableOn (fun y => (k*φ y)*W (φ y)) U := by
    refine hM.mono' ((measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).const_mul k
      |>.mul ((hF.norm.pow_const _).comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hk.le
      (mul_nonneg hX.le (Real.exp_nonneg _))) (sq_nonneg _))]
    exact hdom y hy
  calc
    _ ≤ ∫ y in U,(k*(2*X)^(2*a+1))*‖𝓕 g y‖^2 := setIntegral_mono_on hI hM measurableSet_Icc hdom
    _ = (k*(2*X)^(2*a+1))*(∫ y in U,‖𝓕 g y‖^2) := integral_const_mul ..
    _ ≤ (k*(2*X)^(2*a+1))*(16*∑ j ∈ Finset.Icc (A-1) B, (mass g j)^2) :=
      mul_le_mul_of_nonneg_left (short_fourier_energy_le hg hSupp U measurableSet_Icc hUbox)
        (mul_nonneg hk.le (Real.rpow_nonneg (by positivity) _))
    _ = _ := by dsimp [k]; ring

end GoldbachOuterMellin


namespace GoldbachOuterMellin

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def logPhase (t x : ℝ) : ℂ :=
  Complex.exp (↑(t*Real.log x)*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem logPhase_norm (t x : ℝ) : ‖logPhase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def contourKernel (w : ℝ → ℂ) (ξ t : ℝ) : ℂ :=
  𝓕 (fun x => w x * logPhase t x) ξ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def contourDensity (w g : ℝ → ℂ) (x : ℝ) : ℂ :=
  w x * (∫ t, g t * logPhase t x)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contour_mellin_fourier {w g : ℝ → ℂ} (hw : Integrable w) (hg : Integrable g)
    (ξ : ℝ) :
    (∫ t, g t * contourKernel w ξ t) = 𝓕 (contourDensity w g) ξ := by
  let E (x : ℝ) : ℂ := Complex.exp (↑(-2*Real.pi*inner ℝ x ξ)*Complex.I)
  have hE : Continuous E := by unfold E; fun_prop
  have hEn (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let K (t x : ℝ) : ℂ := g t * w x * logPhase t x * E x
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine (hg.norm.mul_prod hw.norm).mono' ?_ ?_
    · have hp : Measurable (fun tx : ℝ × ℝ => logPhase tx.1 tx.2) := by
        unfold logPhase
        fun_prop
      exact ((hg.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable.comp_snd).mul
        hp.aestronglyMeasurable).mul (hE.aestronglyMeasurable.comp_snd)
    · exact Eventually.of_forall fun p => by
        dsimp [Function.uncurry,K]
        rw [norm_mul, norm_mul, norm_mul,logPhase_norm,hEn,mul_one,mul_one]
  have hleft (t : ℝ) : g t * contourKernel w ξ t = ∫ x,K t x := by
    rw [contourKernel,Real.fourier_eq',← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [K,E]; ring
  have hright (x : ℝ) : E x * contourDensity w g x = ∫ t,K t x := by
    rw [contourDensity,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by dsimp [K]; ring
  calc
    _ = ∫ t,∫ x,K t x := integral_congr_ae (Eventually.of_forall hleft)
    _ = ∫ x,∫ t,K t x := integral_integral_swap hK
    _ = _ := by
      rw [Real.fourier_eq']
      exact integral_congr_ae (Eventually.of_forall fun x => (hright x).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def modulatedConj (X : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  conj (g t * logPhase t X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem modulatedConj_norm (X : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    ‖modulatedConj X g t‖=‖g t‖ := by
  simp [modulatedConj,norm_mul,logPhase_norm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem modulatedConj_integrable (X : ℝ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (modulatedConj X g) := by
  have hp : Continuous (fun t : ℝ => logPhase t X) := by unfold logPhase; fun_prop
  refine hg.norm.mono' ?_ (Eventually.of_forall fun t => (modulatedConj_norm X g t).le)
  exact Complex.continuous_conj.comp_aestronglyMeasurable
    (hg.aestronglyMeasurable.mul hp.aestronglyMeasurable)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem modulatedConj_mass (X : ℝ) (g : ℝ → ℂ) (j : ℤ) :
    mass (modulatedConj X g) j = mass g j := by
  simp [mass,modulatedConj_norm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem log_cartesian_transform {X x : ℝ} (hX : 0<X) (hx : 0<x) (g : ℝ → ℂ) :
    conj (𝓕 (modulatedConj X g) (Real.log (x/X)/(2*Real.pi))) =
      ∫ t,g t*logPhase t x := by
  rw [Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [smul_eq_mul,map_mul,modulatedConj, Complex.conj_conj,Real.inner_apply]
  let b := -2*Real.pi*(t*(Real.log (x/X)/(2*Real.pi)))
  have hbe : -b=t*Real.log (x/X) := by
    unfold b
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hz : conj (Complex.exp ((b:ℂ)*Complex.I)) = logPhase t (x/X) := by
    unfold logPhase
    rw [← hbe, ← Complex.exp_conj]
    apply congrArg Complex.exp
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  change conj (Complex.exp ((b:ℂ)*Complex.I)) * (g t * logPhase t X) = _
  rw [hz]
  calc
    _ = g t * (logPhase t (x/X)*logPhase t X) := by ring
    _ = _ := by
      congr 1
      unfold logPhase
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      rw [Real.log_div hx.ne' hX.ne']
      push_cast
      ring

end GoldbachOuterMellin


namespace GoldbachOuterMellin

open GoldbachTwistedMellin
open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def powerWeight (X a : ℝ) (w : ℝ → ℂ) : ℝ → ℂ :=
  (Set.Icc X (2*X)).indicator (fun x => w x * (↑(x^a):ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerWeight_integrable {X a : ℝ} (hX : 0<X) {w : ℝ → ℂ}
    (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ ≤ 1) :
    Integrable (powerWeight X a w) := by
  unfold powerWeight
  rw [integrable_indicator_iff measurableSet_Icc]
  have hp : ContinuousOn (fun x : ℝ => x^a) (Set.Icc X (2*X)) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hX.trans_le hx.1).ne'
  have h : IntegrableOn (fun x : ℝ => x^a) (Set.Icc X (2*X)) :=
    hp.integrableOn_compact isCompact_Icc
  apply h.mono' ((hw.mul (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
  change ‖w x*(↑(x^a):ℂ)‖ ≤ x^a
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (hX.trans_le hx.1).le _)]
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hw1 x)
    (Real.rpow_nonneg (hX.trans_le hx.1).le a))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contourKernel_energy {X a : ℝ} (hX : 0<X) (ha : 0 ≤ 2*a+1)
    {w g : ℝ → ℂ} (hw : Measurable w) (hw1 : ∀ x, ‖w x‖≤1)
    (hg : Integrable g) {A B : ℤ} (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    Integrable (fun ξ => ‖∫ t,g t*contourKernel (powerWeight X a w) ξ t‖^2) ∧
    (∫ ξ,‖∫ t,g t*contourKernel (powerWeight X a w) ξ t‖^2) ≤
      (32*Real.pi*(2*X)^(2*a+1))*∑ j ∈ Finset.Icc (A-1) B,(mass g j)^2 := by
  have hwbar : Measurable (fun x => conj (w x)) := Complex.continuous_conj.measurable.comp hw
  have hwbar1 (x : ℝ) : ‖conj (w x)‖≤1 := by simpa using hw1 x
  have hgbar : Integrable (modulatedConj X g) := modulatedConj_integrable X hg
  have hSuppbar (t : ℝ) (ht : t ∉ Set.Ioc (A:ℝ) (B:ℝ)) :
      modulatedConj X g t=0 := by simp [modulatedConj,hSupp _ ht]
  obtain ⟨hI,hP,hB⟩ := physicalProfile_energy hX ha hwbar hwbar1 hgbar hSuppbar
  let F := physicalProfile X a (fun x => conj (w x)) (modulatedConj X g)
  let D := contourDensity (powerWeight X a w) g
  have hDF (x : ℝ) : D x = conj (F x) := by
    by_cases hx : x ∈ Set.Icc X (2*X)
    · simp only [D,F,contourDensity,powerWeight,physicalProfile,indicator_of_mem hx,
        map_mul,Complex.conj_conj,Complex.conj_ofReal]
      rw [log_cartesian_transform hX (hX.trans_le hx.1)]
    · simp [D,F,contourDensity,powerWeight,physicalProfile,hx]
  have hDI : Integrable D := by
    have hEq : D = fun x => conj (F x) := funext hDF
    rw [hEq]
    exact hI.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hI.aestronglyMeasurable) (Eventually.of_forall fun x => (Complex.norm_conj (F x)).le)
  have hDP : MemLp D 2 := by
    apply (memLp_two_iff_integrable_sq_norm hDI.aestronglyMeasurable).2
    have hEq : (fun x => ‖D x‖^2) = fun x => ‖F x‖^2 := by
      funext x
      rw [hDF,Complex.norm_conj]
    rw [hEq]
    exact (memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable).1 hP
  simp_rw [contour_mellin_fourier (powerWeight_integrable hX hw hw1) hg]
  obtain ⟨hi,he⟩ := box_plancherel hDI hDP
  refine ⟨hi,?_⟩
  rw [he]
  simp_rw [hDF,Complex.norm_conj]
  simpa only [modulatedConj_mass] using hB

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem taperedWeight_bound (a b x : ℝ) : ‖(taper a b x:ℂ)‖ ≤ 1 := by
  have h : 0 ≤ taper a b x := le_max_left _ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem logCpow {x : ℝ} (hx : 0<x) (σ t : ℝ) :
    (x:ℂ)^(line σ t-1) = (↑(x^(σ-1)):ℂ)*logPhase t x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),← Complex.ofReal_log hx.le]
  have hpow : (x^(σ-1) : ℝ) = Real.exp (Real.log x*(σ-1)) := Real.rpow_def_of_pos hx _
  rw [hpow, Complex.ofReal_exp, logPhase, ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold line
  push_cast
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem window_transform_eq_contourKernel {X a b : ℝ}
    (hX : 0<X) (ha : X≤a) (hab : a+1≤b) (hb : b+1≤2*X)
    (ξ σ t : ℝ) :
    transform a b (-2*Real.pi*ξ) (line σ t) =
      contourKernel (powerWeight X (σ-1) (fun x => (taper a b x:ℂ))) ξ t := by
  let S := Set.Icc X (2*X)
  have hA := hX.trans_le ha
  rw [transform_eq_taper_integral hA hab,intervalIntegral.integral_of_le (by linarith),
    contourKernel,Real.fourier_eq']
  have hR : (∫ x : ℝ, Complex.exp (↑(-2*Real.pi*inner ℝ x ξ)*Complex.I) •
      (powerWeight X (σ-1) (fun x => (taper a b x:ℂ)) x*logPhase t x)) =
      ∫ x in S, (taper a b x:ℂ)*density (-2*Real.pi*ξ) (line σ t) x := by
    rw [← integral_indicator (show MeasurableSet S from measurableSet_Icc)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x∈Set.Icc X (2*X)
    · simp only [powerWeight,S,indicator_of_mem hx,smul_eq_mul,density,
        logCpow (hX.trans_le hx.1),phase,Real.inner_apply]
      have hφ : -2*Real.pi*(x*ξ)=(-2*Real.pi*ξ)*x := by ring
      rw [hφ]
      ring
    · simp only [powerWeight,S,indicator_of_notMem hx,zero_mul,smul_zero]
  rw [hR]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
  · intro x hx
    exact ⟨ha.trans hx.1.le,hx.2.trans hb⟩
  · intro x hx
    by_cases h : x ≤ a
    · simp [taper_left h]
    · have h' : b+1 ≤ x := le_of_lt (lt_of_not_ge fun hh => hx.2 ⟨lt_of_not_ge h,hh⟩)
      simp [taper_right h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem vertical_window_energy {X a b σ : ℝ} (hX : 0<X) (ha : X≤a) (hab : a+1≤b)
    (hb : b+1≤2*X) (hσ : 1/2≤σ) {g : ℝ → ℂ} (hg : Integrable g) {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    Integrable (fun ξ => ‖∫ t, g t * transform a b (-2*Real.pi*ξ) (line σ t)‖^2) ∧
    (∫ ξ, ‖∫ t, g t*transform a b (-2*Real.pi*ξ) (line σ t)‖^2) ≤
      (32*Real.pi*(2*X)^(2*σ-1))*∑ j ∈ Finset.Icc (A-1) B,(mass g j)^2 := by
  have hw : Measurable (fun x => (taper a b x:ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_taper a b)).measurable
  simp_rw [window_transform_eq_contourKernel hX ha hab hb]
  simpa only [show 2*(σ-1)+1=2*σ-1 by ring] using
    contourKernel_energy (a:=σ-1) hX (by linarith) hw (taperedWeight_bound a b) hg hSupp

end GoldbachOuterMellin



namespace GoldbachOuterMellin

open GoldbachTwistedMellin

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem vertical_angular_window_energy {X a b σ : ℝ} (hX : 0<X) (ha : X≤a)
    (hab : a+1≤b) (hb : b+1≤2*X) (hσ : 1/2≤σ) {g : ℝ → ℂ} (hg : Integrable g) {A B : ℤ}
    (hSupp : ∀ t ∉ Set.Ioc (A:ℝ) (B:ℝ),g t=0) :
    Integrable (fun β => ‖∫ t, g t * transform a b β (line σ t)‖^2) ∧
    (∫ β, ‖∫ t, g t*transform a b β (line σ t)‖^2) ≤
      (64*Real.pi^2*(2*X)^(2*σ-1))*∑ j ∈ Finset.Icc (A-1) B,(mass g j)^2 := by
  obtain ⟨hi,hB⟩ := vertical_window_energy hX ha hab hb hσ hg hSupp
  let c : ℝ := -2*Real.pi
  have hc : c≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have he (u : ℝ) : c*(c⁻¹*u)=u := by rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  let f (ξ : ℝ) := ‖∫ t,g t * transform a b (c*ξ) (line σ t)‖^2
  have hId (β : ℝ) : ‖∫ t,g t*transform a b β (line σ t)‖^2=f (c⁻¹*β) := by
    unfold f
    rw [he]
  simp_rw [hId]
  refine ⟨hi.comp_mul_left' (inv_ne_zero hc),?_⟩
  have hcabs : |c| = 2*Real.pi := by
    unfold c
    rw [show -2*Real.pi= -(2*Real.pi) by ring,abs_neg,abs_of_nonneg (by positivity)]
  rw [Measure.integral_comp_inv_mul_left,smul_eq_mul,hcabs]
  calc
    _ ≤ (2*Real.pi)*((32*Real.pi*(2*X)^(2*σ-1))*
        ∑ j ∈ Finset.Icc (A-1) B,(mass g j)^2) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def signedIndex (p : Bool × ℕ) : ℤ := if p.1 then p.2 else -(p.2:ℤ)-1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gridStart_eq_signedIndex (p : Bool × ℕ) : gridStart p = (signedIndex p:ℝ) := by
  cases p with
  | mk t j =>
    cases t <;> simp [gridStart,signedIndex] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gridIndex_eq (J : ℕ) :
    (grid (J+1)).image signedIndex = Finset.Ico (-(J:ℤ)-1) ((J:ℤ)+1) := by
  ext j
  rw [Finset.mem_image,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨t,k⟩,hp,rfl⟩
    have hk : k < J+1 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    cases t <;> simp only [signedIndex, Prod.fst, Prod.snd, Bool.false_eq_true,
      if_false,if_true] <;> omega
  · rintro ⟨hl,hr⟩
    by_cases h : 0≤j
    · have hj : (j.toNat:ℤ)=j := Int.toNat_of_nonneg h
      refine ⟨(true,j.toNat),?_,?_⟩
      · simp only [grid,Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
        omega
      · simpa [signedIndex] using hj
    · have hneg : 0≤ -j-1 := by omega
      have hj : ((-j-1).toNat:ℤ)=-j-1 := Int.toNat_of_nonneg hneg
      refine ⟨(false,(-j-1).toNat),?_,?_⟩
      · simp only [grid,Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
        omega
      · change -(((-j-1).toNat:ℕ):ℤ)-1=j
        rw [hj]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem signedIndex_injective : Function.Injective signedIndex := by
  intro ⟨e,j⟩ ⟨f,k⟩ h
  cases e <;> cases f <;>
    simp only [signedIndex, Prod.fst, Prod.snd, Bool.false_eq_true, if_true, if_false,
      Prod.mk.injEq, true_and, false_and] at h ⊢ <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mass_low_grid (J : ℕ) (G : ℝ → ℂ) :
    let A : ℤ := -(J:ℤ)-1
    let B : ℤ := (J:ℤ)+1
    let f := (Set.Ioc (A:ℝ) (B:ℝ)).indicator G
    (∑ j ∈ Finset.Icc (A-1) B,(mass f j)^2) =
      ∑ p ∈ grid (J+1),(∫ t in gridStart p..gridStart p+1, ‖G t‖)^2 := by
  dsimp only
  let A : ℤ := -(J:ℤ)-1
  let B : ℤ := (J:ℤ)+1
  let f := (Set.Ioc (A:ℝ) (B:ℝ)).indicator G
  change (∑ j ∈ Finset.Icc (A-1) B,(mass f j)^2) = _
  have hzero (j : ℤ) (hj : j ∈ Finset.Icc (A-1) B) (hn : j ∉ Finset.Ico A B) :
      (mass f j)^2=0 := by
    have hb : j = A-1 ∨ j=B := by
      have h1 := Finset.mem_Icc.mp hj
      simp only [Finset.mem_Ico,not_and_or,not_le,not_lt] at hn
      omega
    have he : mass f j=0 := by
      unfold mass
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hno : t ∉ Set.Ioc (A:ℝ) (B:ℝ) := by
        intro h1
        rcases hb with h|h
        · have hh : (j:ℝ)+1 = (A:ℝ) := by exact_mod_cast (show j+1=A by omega)
          linarith only [ht.2,h1.1,hh]
        · subst j
          exact (not_lt_of_ge h1.2) ht.1
      simp [f,hno]
    rw [he,zero_pow (by decide)]
  have hs : Finset.Ico A B ⊆ Finset.Icc (A-1) B := by
    intro j hj
    have h := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,h.2.le⟩
  rw [← Finset.sum_subset hs (fun j hj hn => hzero j hj hn)]
  rw [← gridIndex_eq J,Finset.sum_image (fun _ _ _ _ h => signedIndex_injective h)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  congr 1
  rw [mass,← gridStart_eq_signedIndex,intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hj : p.2 ≤ J := by
    have h := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    omega
  have him : t ∈ Set.Ioc (A:ℝ) (B:ℝ) := by
    have hp := Nat.cast_le (α:=ℝ).2 hj
    cases he : p.1 <;> simp only [gridStart,he,Bool.false_eq_true,ite_false,ite_true] at ht
    all_goals
      have hp0 : 0 ≤ (p.2:ℝ) := Nat.cast_nonneg _
      simp only [A,B,Set.mem_Ioc,Int.cast_sub,Int.cast_neg,Int.cast_one,
        Int.cast_natCast,Int.cast_add]
      exact ⟨by linarith only [ht.1,hp,hp0,Nat.cast_nonneg (α:=ℝ) J],
        by linarith only [ht.2,hp,hp0,Nat.cast_nonneg (α:=ℝ) J]⟩
  simp [f,him]

end GoldbachOuterMellin


namespace GoldbachOuterMellin

open GoldbachTwistedMellin

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem high_vertical_window_norm {X a b σ β T : ℝ} {M J : ℕ}
    (hX : 1≤X) (ha : X≤a) (hab : a+1≤b) (hb : b+1≤2*X)
    (hσ : 0≤σ) (hσ' : σ≤1) (hJ : 4 * |β| * X≤J)
    (hT : 0≤T) (hTM : T≤M) {G : ℝ → ℂ} (hG : ContinuousOn G (Set.Icc (-(M:ℝ)) M)) :
    ‖∫ t, (Set.Ioc (-T) T \ Set.Ioc (-((J:ℝ)+1)) ((J:ℝ)+1)).indicator G t *
      transform a b β (line σ t)‖ ≤
      (40*X^σ)*∑ p ∈ (grid M).filter (fun p => J<p.2),
        (∫ t in gridStart p..gridStart p+1, ‖G t‖)/((p.2:ℝ)+1) := by
  let H := Set.Ioc (-T) T \ Set.Ioc (-((J:ℝ)+1)) ((J:ℝ)+1)
  let K (t : ℝ) := transform a b β (line σ t)
  let f (t : ℝ) := ‖H.indicator G t*K t‖
  have hH : MeasurableSet H := measurableSet_Ioc.diff measurableSet_Ioc
  have hIncl : H ⊆ Set.Ioc (-(M:ℝ)) M := fun _ ht =>
    ⟨(neg_le_neg hTM).trans_lt ht.1.1,ht.1.2.trans hTM⟩
  have hl : Continuous (line σ) := by unfold line; fun_prop
  have hK : Continuous K :=
    (analytic_transform ((by linarith : 0<X).trans_le ha) b β).continuous.comp hl
  have hCell {p : Bool × ℕ} (hp : p ∈ grid M) :
      Set.Icc (gridStart p) (gridStart p+1) ⊆ Set.Icc (-(M:ℝ)) M := by
    intro t ht
    exact abs_le.mp ((grid_geometry hp).2 t ht).2
  have hfi (p : Bool × ℕ) (hp : p ∈ grid M) :
      IntervalIntegrable f volume (gridStart p) (gridStart p+1) := by
    have hi := ((hG.mono (hCell hp)).mul hK.continuousOn).intervalIntegrable_of_Icc
      (μ:=volume) (show gridStart p ≤ gridStart p+1 by linarith)
    have he : f = H.indicator (fun t => ‖G t*K t‖) := by
      funext t
      by_cases ht : t∈H <;> simp [f,ht]
    rw [he]
    exact ⟨hi.norm.1.indicator hH,hi.norm.2.indicator hH⟩
  have hfull : (∫ t,f t) = ∫ t in (-(M:ℝ))..(M:ℝ), f t := by
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) M]),
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Set.Ioc (-(M:ℝ)) M
    · simp [ht]
    · have hh : t∉H := fun h => ht (hIncl h)
      simp [f,ht,hh]
  have hm (p : Bool × ℕ) (hp : p ∈ grid M) :
      IntervalIntegrable (fun t => ‖G t‖) volume (gridStart p) (gridStart p+1) :=
    (hG.mono (hCell hp)).norm.intervalIntegrable_of_Icc (by linarith)
  have hsmall (p : Bool × ℕ) (hp : p.2≤J) {t : ℝ}
      (ht : t ∈ Set.Ioc (gridStart p) (gridStart p+1)) :
      t ∈ Set.Ioc (-((J:ℝ)+1)) ((J:ℝ)+1) := by
    have h' : (p.2:ℝ)≤J := by exact_mod_cast hp
    have h0 : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
    cases he : p.1 <;> simp only [gridStart,he,Bool.false_eq_true,if_false,if_true] at ht
    all_goals exact ⟨by linarith only [ht.1,h',h0,Nat.cast_nonneg (α:=ℝ) J],
      by linarith only [ht.2,h',h0,Nat.cast_nonneg (α:=ℝ) J]⟩
  have hB (p : Bool × ℕ) (hp : p ∈ grid M) (h : J<p.2) (t : ℝ)
      (ht : t∈Set.Icc (gridStart p) (gridStart p+1)) :
      f t≤ (40*X^σ/((p.2:ℝ)+1))*‖G t‖ := by
    have h0 : 0<(p.2:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
    have hn : p.2≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h)
    have ht₀ := (grid_geometry hp).2 t ht
    have hKbd := window_bin_bound hX ha hab hb hσ hσ' le_rfl ht₀.1 hJ
    have hcoef : X^σ*profile J p.2 ≤ 40*X^σ/((p.2:ℝ)+1) := by
      rw [profile,if_neg hn,if_neg h.not_ge]
      have h1 : (1:ℝ) ≤ p.2 := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt h)
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (X^σ*(20/(p.2:ℝ)))*(2*(p.2:ℝ)) := by
          apply mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
        _ = _ := by field_simp [h0.ne'] <;> ring
    by_cases hmem : t ∈ H
    · simpa only [f,indicator_of_mem hmem,norm_mul,K,mul_comm ‖G t‖] using
        mul_le_mul_of_nonneg_right (hKbd.trans hcoef) (norm_nonneg (G t))
    · simp only [f,indicator_of_notMem hmem,zero_mul,norm_zero]
      positivity
  have hEq (p : Bool × ℕ) (hp : p∈grid M) :
      ∫ t in gridStart p..gridStart p+1, f t ≤
      if J<p.2 then (40*X^σ)*
        ((∫ t in gridStart p..gridStart p+1, ‖G t‖)/((p.2:ℝ)+1)) else 0 := by
    have hle : gridStart p ≤ gridStart p+1 := by linarith
    split_ifs with h
    · have hi := intervalIntegral.integral_mono_on hle (hfi p hp)
        ((hm p hp).const_mul _) (hB p hp h)
      rw [intervalIntegral.integral_const_mul] at hi
      calc
        _ ≤ (40*X^σ/((p.2:ℝ)+1))*(∫ t in gridStart p..gridStart p+1, ‖G t‖) := hi
        _ = _ := by ring
    · have hzero : (∫ t in gridStart p..gridStart p+1, f t) = 0 := by
        rw [intervalIntegral.integral_of_le hle]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        have hnot : t∉H := fun ht' => ht'.2 (hsmall p (le_of_not_gt h) ht)
        simp [f,hnot]
      exact hzero.le
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ t,f t) ≤ _
  rw [hfull,sum_grid_integrals f hfi]
  exact (Finset.sum_le_sum hEq).trans_eq (by rw [←Finset.sum_filter]; simp only [Finset.mul_sum])

end GoldbachOuterMellin


namespace GoldbachOuterMellin

open GoldbachTwistedMellin

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem compact_indicator_integrable {S : Set ℝ} (hS : MeasurableSet S)
    {a b : ℝ} (hsub : S ⊆ Set.Icc a b) {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc a b)) :
    Integrable (S.indicator F) :=
  (integrable_indicator_iff hS).2 ((hF.integrableOn_compact isCompact_Icc).mono_set hsub)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem verticalRemainder_energy {X a b σ R T : ℝ} {M J : ℕ}
    (hX : 1≤X) (ha : X≤a) (hab : a+1≤b) (hb : b+1≤2*X)
    (hσ : 1/2≤σ) (hσ' : σ≤1) (hR : 0≤R) (hJ : 4*R*X≤J)
    (hJT : (J:ℝ)+1≤T) (hTM : T≤M) {G : ℝ → ℂ} (hG : ContinuousOn G (Set.Icc (-(M:ℝ)) M)) :
    let L := ∑ p ∈ grid (J+1),(∫ t in gridStart p..gridStart p+1, ‖G t‖)^2
    let H := ∑ p ∈ (grid M).filter (fun p => J<p.2),
      (∫ t in gridStart p..gridStart p+1,‖G t‖)/((p.2:ℝ)+1)
    IntegrableOn (fun β => ‖∫ t in (-T)..T,G t*transform a b β (line σ t)‖^2)
      (Set.Icc (-R) R) ∧
    (∫ β in Set.Icc (-R) R, ‖∫ t in (-T)..T,G t*transform a b β (line σ t)‖^2) ≤
      (128*Real.pi^2*(2*X)^(2*σ-1))*L + (6400*R*X^(2*σ))*H^2 := by
  dsimp only
  let A : ℤ := -(J:ℤ)-1
  let B : ℤ := (J:ℤ)+1
  let S := Set.Ioc (A:ℝ) (B:ℝ)
  let Tset := Set.Ioc (-T) T
  let S' := Tset \ S
  let F := S.indicator G
  let F' := S'.indicator G
  let L := ∑ p ∈ grid (J+1),(∫ t in gridStart p..gridStart p+1, ‖G t‖)^2
  let H := ∑ p ∈ (grid M).filter (fun p => J<p.2),
      (∫ t in gridStart p..gridStart p+1,‖G t‖)/((p.2:ℝ)+1)
  have hX0 := zero_lt_one.trans_le hX
  have hT : 0≤T := by linarith only [hJT,Nat.cast_nonneg (α:=ℝ) J]
  have hS : MeasurableSet S := measurableSet_Ioc
  have hS' : MeasurableSet S' := measurableSet_Ioc.diff hS
  have hST : S ⊆ Tset := by
    intro t ht
    change (A:ℝ)<t ∧ t≤(B:ℝ) at ht
    push_cast [A,B] at ht
    exact ⟨by linarith only [ht.1,hJT], by linarith only [ht.2,hJT]⟩
  have hTM' : Tset ⊆ Set.Ioc (-(M:ℝ)) M := fun _ ht =>
    ⟨(neg_le_neg hTM).trans_lt ht.1,ht.2.trans hTM⟩
  have hI : Set.Ioc (-(M:ℝ)) (M:ℝ) ⊆ Set.Icc (-(M:ℝ)) (M:ℝ) :=
    Set.Ioc_subset_Icc_self
  have hsub := hST.trans (hTM'.trans hI)
  have hsub' : S' ⊆ Set.Icc (-(M:ℝ)) M := fun _ h => hI (hTM' h.1)
  have hFi : Integrable F := compact_indicator_integrable hS hsub hG
  have hF'i : Integrable F' := compact_indicator_integrable hS' hsub' hG
  have hFS : ∀ t∉Set.Ioc (A:ℝ) (B:ℝ), F t=0 := by
    intro t ht
    exact Set.indicator_of_notMem ht G
  let C : ℤ := -(M:ℤ)
  let D : ℤ := M
  have hF'S : ∀ t∉Set.Ioc (C:ℝ) (D:ℝ), F' t=0 := by
    intro t ht
    apply Set.indicator_of_notMem _ G
    intro hc
    apply ht
    simpa only [C,D,Int.cast_neg,Int.cast_natCast] using hTM' hc.1
  obtain ⟨hLI,hLow⟩ := vertical_angular_window_energy hX0 ha hab hb hσ hFi hFS
  obtain ⟨hHI,_⟩ := vertical_angular_window_energy hX0 ha hab hb hσ hF'i hF'S
  let Lo (β : ℝ) := ∫ t,F t*transform a b β (line σ t)
  let Hi (β : ℝ) := ∫ t,F' t*transform a b β (line σ t)
  let U := Set.Icc (-R) R
  have hInt (V : Set ℝ) (hV : MeasurableSet V)
      (hVs : V ⊆ Set.Icc (-(M:ℝ)) M) (β : ℝ) :
      Integrable (fun t => V.indicator G t*transform a b β (line σ t)) := by
    have hLn : Continuous (line σ) := by unfold line; fun_prop
    have hK := (analytic_transform (hX0.trans_le ha) b β).continuous.comp hLn
    have hd : ContinuousOn (fun t => G t*transform a b β (line σ t)) _ :=
      hG.mul hK.continuousOn
    have he : (fun t => V.indicator G t*transform a b β (line σ t)) =
        V.indicator (fun t => G t*transform a b β (line σ t)) :=
      funext fun t => (Set.indicator_mul_left (i:=t) V G (fun u => transform a b β (line σ u))).symm
    rw [he]
    exact compact_indicator_integrable hV hVs hd
  have hsplit (β : ℝ) : (∫ t in (-T)..T,G t*transform a b β (line σ t)) = Lo β+Hi β := by
    dsimp only [Lo,Hi]
    rw [intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc,
      ← integral_add (hInt S hS hsub β) (hInt S' hS' hsub' β)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change Tset.indicator (fun t => G t*transform a b β (line σ t)) t =
        F t*transform a b β (line σ t)+F' t*transform a b β (line σ t)
      by_cases hc : t∈S
      · have ht := hST hc
        have hn : t∉S' := fun hh => hh.2 hc
        simp [ht,F,F',hc,hn]
      by_cases ht : t∈Tset
      · have hp : t∈S' := ⟨ht,hc⟩
        simp [ht,F,F',hc,hp]
      · have hp : t∉S' := fun hh => ht hh.1
        simp [ht,F,F',hc,hp]
  have hHbd (β : ℝ) (hβ : β∈U) : ‖Hi β‖≤ (40*X^σ)*H := by
    have hβ' := abs_le.mpr hβ
    have hJ' : 4 * |β| * X≤J :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' (by norm_num)) hX0.le).trans hJ
    unfold Hi
    simpa only [F',S',Tset,S,A,B,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast,
      Int.cast_add,neg_add,sub_eq_add_neg,H] using high_vertical_window_norm hX ha hab hb
      (by linarith) hσ' hJ' hT hTM hG
  have hAbsI : IntegrableOn (fun β => ‖Lo β+Hi β‖^2) U := by
    let Fall := Tset.indicator G
    have hFall : Integrable Fall :=
      compact_indicator_integrable measurableSet_Ioc (hTM'.trans hI) hG
    have hFallSupp (t : ℝ) (ht : t∉Set.Ioc (C:ℝ) (D:ℝ)) : Fall t=0 := by
      apply Set.indicator_of_notMem _ G
      intro hh
      apply ht
      simpa only [C,D,Int.cast_neg,Int.cast_natCast] using hTM' hh
    obtain ⟨hEnergy,_⟩ := vertical_angular_window_energy hX0 ha hab hb hσ hFall hFallSupp
    have hEq (β : ℝ) : (∫ t, Fall t*transform a b β (line σ t)) = Lo β+Hi β := by
      rw [← hsplit,intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        by_cases ht : t∈Tset
        · simp [Fall,Tset,ht]
        · simp [Fall,Tset,ht]
    simp_rw [hEq] at hEnergy
    exact hEnergy.integrableOn
  have hHiB : (∫ β in U, ‖Hi β‖^2) ≤ (2*R)*((40*X^σ)*H)^2 := by
    have he (β : ℝ) (hβ : β∈U) : ‖Hi β‖^2≤((40*X^σ)*H)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hHbd β hβ) 2
    refine (setIntegral_mono_on (show IntegrableOn (fun β => ‖Hi β‖^2) U from hHI.integrableOn)
      (integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc he).trans_eq ?_
    rw [setIntegral_const,show U=Set.Icc (-R) R by rfl,
      Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    ring
  have hLoB : (∫ β in U, ‖Lo β‖^2) ≤ (64*Real.pi^2*(2*X)^(2*σ-1))*L := by
    refine (setIntegral_le_integral (show Integrable (fun β => ‖Lo β‖^2) from hLI)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    unfold L
    rw [← mass_low_grid J G]
    exact hLow
  refine ⟨?_,?_⟩
  · simp_rw [hsplit]
    exact hAbsI
  simp_rw [hsplit]
  have hsum : (∫ β in U, ‖Lo β+Hi β‖^2) ≤ ∫ β in U,2*‖Lo β‖^2+2*‖Hi β‖^2 := by
    apply setIntegral_mono_on hAbsI ((hLI.const_mul (2:ℝ)).add (hHI.const_mul (2:ℝ))).integrableOn
      measurableSet_Icc
    intro β _
    change ‖Lo β+Hi β‖^2 ≤ 2*‖Lo β‖^2+2*‖Hi β‖^2
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Lo β) (Hi β)) 2
    refine hn.trans ?_
    nlinarith only [sq_nonneg (‖Lo β‖-‖Hi β‖)]
  rw [integral_add (hLI.const_mul (2:ℝ)).integrableOn (hHI.const_mul (2:ℝ)).integrableOn,
    integral_const_mul,integral_const_mul] at hsum
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hLoB (by norm_num))
    (mul_le_mul_of_nonneg_left hHiB (by norm_num))).trans_eq ?_)
  have hXP : (X^σ)^2 = X^(2*σ) := by rw [← Real.rpow_mul_natCast hX0.le]; congr 1; ring
  have he : (40*X^σ*H)^2 = 1600*X^(2*σ)*H^2 := by
    calc
      _ = 1600*((X^σ)^2)*H^2 := by ring
      _ = _ := by rw [hXP]
  rw [he]
  ring

end GoldbachOuterMellin


namespace GoldbachOuterSkirt

open Set Filter MeasureTheory Complex Goldbach DirichletCharacter Finset GoldbachTwistedMellin
open scoped Topology Interval Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def threeQuarterKernel (x : ℝ) := |x|^(-(3/4):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem threeQuarterKernel_nonneg (x : ℝ) : 0 ≤ threeQuarterKernel x := Real.rpow_nonneg (abs_nonneg _) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem integrable_threeQuarterKernel (a b r : ℝ) : IntervalIntegrable (fun x => threeQuarterKernel (x-r)) volume a b := by
  have hpow (u v : ℝ) : IntervalIntegrable (fun x : ℝ => x^(-(3/4):ℝ)) volume u v :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntervalIntegrable (fun x : ℝ => (x-r)^(-(3/4):ℝ)) volume a b :=
    by simpa using (hpow (a-r) (b-r)).comp_sub_right r
  have hneg : IntervalIntegrable (fun x : ℝ => (r-x)^(-(3/4):ℝ)) volume a b :=
    by simpa using (hpow (r-a) (r-b)).comp_sub_left r
  rw [intervalIntegrable_iff] at hpos hneg ⊢
  have h := Integrable.piecewise (μ:=volume.restrict (Ι a b)) (s:=Iio r) measurableSet_Iio.nullMeasurableSet
    (Integrable.integrableOn hneg) (Integrable.integrableOn hpos)
  apply h.congr
  filter_upwards with x
  by_cases hx : x < r
  · simp [Set.piecewise,hx,threeQuarterKernel,abs_of_neg (sub_neg.mpr hx),neg_sub]
  · simp [Set.piecewise,hx,threeQuarterKernel,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem integral_threeQuarterKernel_right {a b r : ℝ} (ha : r ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, threeQuarterKernel (x-r)) = 4*((b-r)^(1/4:ℝ)-(a-r)^(1/4:ℝ)) := by
  have h : (∫ x in a..b, threeQuarterKernel (x-r)) = ∫ x in a..b, (x-r)^(-(3/4):ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp [threeQuarterKernel,abs_of_nonneg (sub_nonneg.mpr (ha.trans hx.1))]
  rw [h,intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^(-(3/4):ℝ)) r,
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem integral_threeQuarterKernel_left {a b r : ℝ} (hb : b ≤ r) (hab : a ≤ b) :
    (∫ x in a..b, threeQuarterKernel (x-r)) = 4*((r-a)^(1/4:ℝ)-(r-b)^(1/4:ℝ)) := by
  have h : (∫ x in a..b, threeQuarterKernel (x-r)) = ∫ x in a..b, (r-x)^(-(3/4):ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp [threeQuarterKernel,abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hb)),neg_sub]
  rw [h,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(3/4):ℝ)) r,
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem integral_threeQuarterKernel_unit_le (a r : ℝ) :
    (∫ x in a..a+1, threeQuarterKernel (x-r)) ≤ 8 := by
  have h : a ≤ a+1 := by linarith
  have diff (x : ℝ) (hx : 0 ≤ x) : (x+1)^(1/4:ℝ)-x^(1/4:ℝ) ≤ 1 := by
    have hr := Real.rpow_add_le_add_rpow hx (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1)
    rw [Real.one_rpow] at hr
    linarith
  rcases le_total r a with ha|ha
  · rw [integral_threeQuarterKernel_right ha h,show a+1-r = (a-r)+1 by ring]
    linarith only [diff (a-r) (sub_nonneg.mpr ha)]
  rcases le_total (a+1) r with hb|hb
  · rw [integral_threeQuarterKernel_left hb h,show r-a = (r-(a+1))+1 by ring]
    linarith only [diff (r-(a+1)) (sub_nonneg.mpr hb)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_threeQuarterKernel a r r)
    (integrable_threeQuarterKernel r (a+1) r),integral_threeQuarterKernel_left le_rfl ha,
    integral_threeQuarterKernel_right le_rfl hb,sub_self,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)]
  have h1 : (r-a)^(1/4:ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow (sub_nonneg.mpr ha) (show r-a ≤ (1:ℝ) by linarith)
      (by norm_num : (0:ℝ) ≤ 1/4)
  have h2 : (a+1-r)^(1/4:ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow (sub_nonneg.mpr hb) (show a+1-r ≤ (1:ℝ) by linarith)
      (by norm_num : (0:ℝ) ≤ 1/4)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def quarterKernel (x : ℝ) := |x|^(-(1/4):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem quarterKernel_nonneg (x : ℝ) : 0 ≤ quarterKernel x :=
  Real.rpow_nonneg (abs_nonneg _) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem quarterKernel_sq (x : ℝ) : quarterKernel x ^ 2 = rootKernel x := by
  unfold quarterKernel rootKernel
  rw [← Real.rpow_mul_natCast (abs_nonneg _)]
  congr 1
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem inv_distance_le_mixed_product (s z : ℂ) (hx : s.re ≠ z.re) (hy : s.im ≠ z.im) :
    ‖s-z‖⁻¹ ≤ quarterKernel (s.re-z.re)*threeQuarterKernel (s.im-z.im) := by
  have hnx : 0 < |s.re-z.re| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hny : 0 < |s.im-z.im| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have h1 : |s.re-z.re| ≤ ‖s-z‖ := abs_re_le_norm _
  have h2 : |s.im-z.im| ≤ ‖s-z‖ := abs_im_le_norm _
  have hp := hnx.trans_le h1
  unfold quarterKernel threeQuarterKernel
  calc
    _ = ‖s-z‖^(-(1/4):ℝ)*‖s-z‖^(-(3/4):ℝ) := by
      rw [← Real.rpow_add hp,show -(1/4:ℝ) + -(3/4:ℝ) = -1 by norm_num,Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hnx h1 (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hny h2 (by norm_num))
      (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hnx.le _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def mixedPotential (Z : Finset ℂ) (σ t : ℝ) : ℝ :=
  ∑ z ∈ Z, if |t-z.im| ≤ 1 then quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mixedPotential_nonneg (Z : Finset ℂ) (σ t : ℝ) : 0 ≤ mixedPotential Z σ t :=
  Finset.sum_nonneg fun z _ => by split <;> first | exact mul_nonneg (quarterKernel_nonneg _) (threeQuarterKernel_nonneg _) | exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mixedPotential_term {Z : Finset ℂ} {z : ℂ} (hz : z ∈ Z) (σ t : ℝ) (h : |t-z.im| ≤ 1) :
    quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im) ≤ mixedPotential Z σ t := by
  classical
  let w := fun z : ℂ => if |t-z.im| ≤ 1 then quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im) else 0
  have hn (z : ℂ) (_ : z ∈ Z) : 0 ≤ w z := by dsimp [w];split <;> first | exact mul_nonneg (quarterKernel_nonneg _) (threeQuarterKernel_nonneg _) | exact le_rfl
  simpa only [w,mixedPotential,ite_eq_left h] using Finset.single_le_sum hn hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem log_control_via_mixedPotential {d : ℝ} (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ),
      1/2+d ≤ σ → σ ≤ 3/4 → |t| ≤ T →
      let Z := boxZeros χ (1/2) 2 (-T-1) (T+1)
      (∀ z ∈ Z, σ ≠ z.re) → (∀ z ∈ Z, t ≠ z.im) →
      ‖contourLog χ (line σ t)‖ ≤ A*logHeight q t*(1+mixedPotential Z σ t) := by
  obtain ⟨C,hC,bound⟩ := uniform_dirichlet_log_control
  refine ⟨C*(2+d⁻¹)+4,by positivity,?_⟩
  intro q _ χ σ t T hs hs' ht Z xr yi
  let P := mixedPotential Z σ t
  have hP : 0 ≤ P := mixedPotential_nonneg _ _ _
  let D := 1+d⁻¹+P
  have hD : 0 < D := by dsimp [D];positivity
  have sep (z : ℂ) (_ : 0 < z.re) (hz : regularizedL χ z = 0) : D⁻¹ ≤ ‖line σ t-z‖ := by
    by_cases hreal : z.re < 1/2
    · have hsep : d ≤ ‖line σ t-z‖ := (show d ≤ (line σ t-z).re by simp only [sub_re,re_line];linarith).trans (re_le_norm _)
      exact (show D⁻¹ ≤ d by simpa using inv_anti₀ (inv_pos.mpr hd) (by dsimp [D];linarith : d⁻¹ ≤ D)).trans hsep
    by_cases him : |t-z.im| ≤ 1
    · have hZ : z ∈ Z := by
        apply (mem_boxZeros χ _ _ _ _ z).mpr
        have hright : z.re ≤ 2 := by by_contra! h;exact regularizedL_ne_zero_right χ (by linarith) hz
        have htt := abs_le.mp ht
        have hii := abs_le.mp him
        exact ⟨mem_reProdIm.mpr ⟨⟨le_of_not_gt hreal,hright⟩,⟨by linarith [htt.1,hii.2],by linarith [htt.2,hii.1]⟩⟩,hz⟩
      have hdis := inv_distance_le_mixed_product (line σ t) z (by simpa using xr z hZ) (by simpa using yi z hZ)
      simp only [re_line,im_line] at hdis
      have hle := hdis.trans (mixedPotential_term hZ σ t him)
      have hp : 0 < ‖line σ t-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => xr z hZ (by simpa using congrArg Complex.re he)))
      exact (inv_le_comm₀ hD hp).mpr (by dsimp [D];linarith only [hle,inv_pos.mpr hd])
    · have hi : 1 ≤ ‖line σ t-z‖ := (le_of_not_ge him).trans (by simpa using abs_im_le_norm (line σ t-z))
      exact (show D⁻¹ ≤ 1 by simpa using inv_anti₀ zero_lt_one (by dsimp [D];linarith only [hP,inv_pos.mpr hd] : 1 ≤ D)).trans hi
  have raw := bound q χ σ t D⁻¹ ⟨by linarith,by linarith⟩ (inv_pos.mpr hD) sep
  rw [inv_inv] at raw
  have hL := logHeight_ge_one q t
  have hp := left_pole_dist hs' t
  have hf : ‖principalFlag χ‖ ≤ 1 := by by_cases h : χ=1 <;> simp [principalFlag,h]
  have hflag : ‖principalFlag χ/(line σ t-1)‖ ≤ 4 := by
    rw [norm_div];apply (div_le_iff₀ (by linarith : 0<‖line σ t-1‖)).mpr;linarith
  calc
    ‖contourLog χ (line σ t)‖ ≤ ‖logDeriv (regularizedL χ) (line σ t)‖ + ‖principalFlag χ/(line σ t-1)‖ := by
      simpa only [contourLog,norm_neg] using norm_add_le (-logDeriv (regularizedL χ) (line σ t)) (principalFlag χ/(line σ t-1))
    _ ≤ (C*(2+d⁻¹)+4)*logHeight q t*(1+P) := by
      change ‖logDeriv (regularizedL χ) (line σ t)‖ ≤ C*logHeight q t*(1+D) at raw
      have hfac : 1+D ≤ (2+d⁻¹)*(1+P) := by dsimp [D];nlinarith only [hP,mul_nonneg (inv_pos.mpr hd).le hP]
      have hh := mul_le_mul_of_nonneg_left hfac (mul_nonneg hC.le (by linarith : 0≤logHeight q t))
      nlinarith only [raw.trans hh,hflag,hL,mul_nonneg (by linarith : 0≤logHeight q t) hP]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mixedPotential_localize {Z S : Finset ℂ} (σ t : ℝ)
    (hs : ∀ z ∈ Z, |t-z.im| ≤ 1 → z ∈ S) :
    mixedPotential Z σ t ≤ ∑ z ∈ S, quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im) := by
  classical
  rw [mixedPotential,← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hs z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
    (fun z _ _ => mul_nonneg (quarterKernel_nonneg _) (threeQuarterKernel_nonneg _))


end
end GoldbachOuterSkirt

namespace GoldbachOuterSkirt

open Set Filter MeasureTheory Complex Goldbach DirichletCharacter Finset GoldbachTwistedMellin
open scoped Topology Interval Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contourLog_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ M : ℝ} (hs : 1/2 ≤ σ) (hs' : σ ≤ 3/4)
    (avoid : ∀ z ∈ boxZeros χ (1/2) 2 (-M-1) (M+1), σ ≠ z.re) :
    ContinuousOn (fun t : ℝ => contourLog χ (line σ t)) (Icc (-M) M) := by
  intro t ht
  let z := line σ t
  have hz : regularizedL χ z ≠ 0 := by
    intro hz
    have hm : z ∈ boxZeros χ (1/2) 2 (-M-1) (M+1) := by
      apply (mem_boxZeros χ _ _ _ _ z).mpr
      exact ⟨mem_reProdIm.mpr ⟨⟨by simpa [z] using hs,by dsimp [z];simp;linarith⟩,
        ⟨by dsimp [z];simp;linarith [ht.1],by dsimp [z];simp;linarith [ht.2]⟩⟩,hz⟩
    exact avoid z hm (by simp [z])
  have hF := analytic_regularizedL χ z (mem_univ _)
  have hlog : AnalyticAt ℂ (logDeriv (regularizedL χ)) z := by
    simpa only [logDeriv,Pi.div_apply] using hF.deriv.div hF hz
  have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr fun h => (by
    have he := congrArg Complex.re h
    simp [z] at he
    linarith)
  have hden : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
  have hflag : AnalyticAt ℂ (fun _ : ℂ => principalFlag χ) z := analyticAt_const
  have hc : AnalyticAt ℂ (contourLog χ) z := hlog.neg.add (hflag.div hden hz1)
  exact (ContinuousAt.comp (f := line σ) (g := contourLog χ) (x := t)
    hc.continuousAt (continuous_line σ).continuousAt).continuousWithinAt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mixedBand_integral_bound (S : Finset ℂ) (σ l H : ℝ) (hH : 0 ≤ H)
    (f : ℝ → ℝ) (hi : IntervalIntegrable f volume l (l+1))
    (hf : ∀ᵐ t ∂volume.restrict (Icc l (l+1)), f t ≤
      H*(1+∑ z ∈ S,quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im))) :
    (∫ t in l..l+1, f t) ≤ H*(1+8*∑ z ∈ S,quarterKernel (σ-z.re)) := by
  let g (z : ℂ) (t : ℝ) := quarterKernel (σ-z.re)*threeQuarterKernel (t-z.im)
  have ig (z : ℂ) : IntervalIntegrable (g z) volume l (l+1) :=
    (integrable_threeQuarterKernel l (l+1) z.im).const_mul _
  have isum : IntervalIntegrable (fun t => ∑ z ∈ S,g z t) volume l (l+1) :=
    ⟨integrable_finsetSum S (fun z _ => (ig z).1),integrable_finsetSum S (fun z _ => (ig z).2)⟩
  have hb := intervalIntegral.integral_mono_ae_restrict (by linarith : l ≤ l+1) hi
    ((intervalIntegrable_const.add isum).const_mul H) hf
  apply hb.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const isum,
    intervalIntegral.integral_const,intervalIntegral.integral_finsetSum (fun z _ => ig z),Finset.mul_sum]
  simp only [add_sub_cancel_left,one_smul]
  apply mul_le_mul_of_nonneg_left _ hH
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro z hz
  rw [show (∫ t in l..l+1, g z t) = quarterKernel (σ-z.re) *
    (∫ t in l..l+1,threeQuarterKernel (t-z.im)) from intervalIntegral.integral_const_mul ..]
  exact (mul_le_mul_of_nonneg_left (integral_threeQuarterKernel_unit_le l z.im)
    (quarterKernel_nonneg _)).trans_eq (mul_comm ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem contourLog_band_mass {A σ M l : ℝ} {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hA : 0 ≤ A) (hs : 1/2 ≤ σ) (hs' : σ ≤ 3/4)
    (hgrid : ∀ t ∈ Icc l (l+1), |t| ≤ M)
    (avoid : ∀ z ∈ boxZeros χ (1/2) 2 (-M-1) (M+1), σ ≠ z.re)
    (hlog : ∀ t : ℝ, |t| ≤ M → (∀ z ∈ boxZeros χ (1/2) 2 (-M-1) (M+1), t ≠ z.im) →
      ‖contourLog χ (line σ t)‖ ≤ A*logHeight q t*(1+mixedPotential
        (boxZeros χ (1/2) 2 (-M-1) (M+1)) σ t)) :
    (∫ t in l..l+1, ‖contourLog χ (line σ t)‖) ≤
      (A*logHeight q (M+2))*(1+8*∑ z ∈ bandZeros χ l,quarterKernel (σ-z.re)) := by
  let Z := boxZeros χ (1/2) 2 (-M-1) (M+1)
  let S := bandZeros χ l
  let F (t : ℝ) := ‖contourLog χ (line σ t)‖
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgrid l ⟨le_rfl,by linarith⟩)
  have hL := logHeight_ge_one q (M+2)
  have hcont : ContinuousOn F (Icc l (l+1)) := (contourLog_continuousOn χ hs hs' avoid).norm.mono
    (fun t ht => abs_le.mp (hgrid t ht))
  have hi : IntervalIntegrable F volume l (l+1) := hcont.intervalIntegrable_of_Icc (by linarith)
  apply mixedBand_integral_bound S σ l _ (by positivity) _ hi
  let μ := volume.restrict (Icc l (l+1))
  have hnull : μ (↑(Z.image Complex.im):Set ℝ) = 0 := (Z.image Complex.im).measure_zero μ
  filter_upwards [ae_restrict_mem measurableSet_Icc,measure_eq_zero_iff_ae_notMem.mp hnull]
    with t ht him
  have yt : ∀ z ∈ Z, t ≠ z.im := fun z hz e => him (Finset.mem_image.mpr ⟨z,hz,e.symm⟩)
  have hh := hlog t (hgrid t ht) yt
  have hl : logHeight q t ≤ logHeight q (M+2) := by
    apply logHeight_mono_abs
    rw [abs_of_nonneg (by linarith : 0 ≤ M+2)]
    linarith [hgrid t ht]
  have hloc := mixedPotential_localize (Z:=Z) (S:=S) σ t
    (fun z hz h => near_zero_in_band χ l t M ht hz h)
  have hsum := mixedPotential_nonneg Z σ t
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hA) (add_le_add_right hloc 1)
    (by linarith : 0 ≤ 1+mixedPotential Z σ t) (by positivity))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contour_averaged_unit_mass_square {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M Mbad : ℕ) (hMM : M ≤ Mbad) (w : Bool × ℕ → ℝ),
      (∀ p ∈ grid M, 0 ≤ w p) →
      ∃ σ ∈ Ioo (1/2+d) (1/2+2*d),
        (∀ z ∈ boxZeros χ (1/2) 2 (-(Mbad:ℝ)-1) ((Mbad:ℝ)+1), σ ≠ z.re) ∧
        (∑ p ∈ grid M, w p*(∫ t in gridStart p..gridStart p+1,
          ‖contourLog χ (line σ t)‖)^2) ≤
          C*(logHeight q ((M:ℝ)+2))^4*(∑ p ∈ grid M,w p) := by
  obtain ⟨A,hA,logbound⟩ := log_control_via_mixedPotential hd
  obtain ⟨K,hK,cardbound⟩ := bandZeros_card
  have hdS := Real.sqrt_pos.mpr hd
  let C := A^2*(2+128*K)*(1+16*K/Real.sqrt d)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro q _ χ M Mbad hMM w hw
  let u : ℝ := 1/2+d
  let v : ℝ := 1/2+2*d
  let L := logHeight q ((M:ℝ)+2)
  have hL : 1 ≤ L := logHeight_ge_one q _
  let Z := boxZeros χ (1/2) 2 (-(Mbad:ℝ)-1) ((Mbad:ℝ)+1)
  let Z' := boxZeros χ (1/2) 2 (-(M:ℝ)-1) ((M:ℝ)+1)
  let S := fun p : Bool × ℕ => bandZeros χ (gridStart p)
  have card (p : Bool × ℕ) (hp : p ∈ grid M) : ((S p).card:ℝ) ≤ K*L :=
    cardbound q χ (gridStart p) M (grid_geometry hp).1
  obtain ⟨σ,hσ,bad,avg⟩ := exists_cluster_average (grid M) S w hw (Z.image Complex.re)
    (by dsimp [u,v];linarith : u<v) card
  rw [show v-u=d by dsimp [u,v];ring] at avg
  have avoid (z : ℂ) (hz : z ∈ Z) : σ ≠ z.re :=
    fun he => bad (Finset.mem_image.mpr ⟨z,hz,he.symm⟩)
  have hsub : Z' ⊆ Z := by
    intro z hz
    obtain ⟨hc,hzero⟩ := (mem_boxZeros χ _ _ _ _ z).mp hz
    obtain ⟨hRe,hIm⟩ := mem_reProdIm.mp hc
    have hreal : (M:ℝ) ≤ Mbad := by exact_mod_cast hMM
    exact (mem_boxZeros χ _ _ _ _ z).mpr
      ⟨mem_reProdIm.mpr ⟨hRe,by constructor <;> linarith [hIm.1,hIm.2]⟩,hzero⟩
  have avoid' (z : ℂ) (hz : z ∈ Z') : σ ≠ z.re := avoid z (hsub hz)
  refine ⟨σ,hσ,avoid,?_⟩
  have hlo : 1/2+d ≤ σ := hσ.1.le
  have hup : σ ≤ 3/4 := by dsimp [v] at hσ; linarith [hσ.2]
  let mass (p : Bool × ℕ) := ∫ t in gridStart p..gridStart p+1, ‖contourLog χ (line σ t)‖
  let R (p : Bool × ℕ) := ∑ z ∈ S p,rootKernel (σ-z.re)
  have hlocal (p : Bool × ℕ) (hp : p ∈ grid M) :
      mass p ^ 2 ≤ (A^2*(2+128*K)*L^3)*(1+4*R p) := by
    let W := ∑ z ∈ S p,quarterKernel (σ-z.re)
    have hW : 0 ≤ W := sum_nonneg fun _ _ => quarterKernel_nonneg _
    have hR : 0 ≤ R p := sum_nonneg fun _ _ => rootKernel_nonneg _
    have hlin : mass p ≤ (A*L)*(1+8*W) :=
      contourLog_band_mass χ hA.le (by linarith) hup (fun t ht => ((grid_geometry hp).2 t ht).2)
        avoid' (fun t ht yt => logbound q χ σ t M hlo hup ht avoid' yt)
    have hmass0 : 0 ≤ mass p := intervalIntegral.integral_nonneg (by linarith)
      (fun _ _ => norm_nonneg _)
    have hCS : W^2 ≤ (K*L)*R p := by
      have h := sq_sum_le_card_mul_sum_sq (s := S p) (f := fun z => quarterKernel (σ-z.re))
      simp only [quarterKernel_sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (card p hp) hR)
    calc
      _ ≤ ((A*L)*(1+8*W))^2 := pow_le_pow_left₀ hmass0 hlin 2
      _ = (A^2*L^2)*(1+8*W)^2 := by ring
      _ ≤ (A^2*L^2)*(2+128*((K*L)*R p)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hCS,sq_nonneg (1-8*W)]
      _ ≤ (A^2*L^2)*((2+128*K)*L*(1+4*R p)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ 2*L+128*K*L*R p := by linarith
          _ ≤ _ := by
            nlinarith only [mul_nonneg (show 0 ≤ K*L by positivity) (show 0 ≤ R p by positivity),
              mul_nonneg (show 0 ≤ K*L by positivity) (show 0 ≤ (1:ℝ) by norm_num),
              mul_nonneg (show 0 ≤ L by positivity) (show 0 ≤ R p by positivity)]
      _ = _ := by ring
  have hweights : 0 ≤ ∑ p ∈ grid M,w p := sum_nonneg hw
  have hsimpl : 1+16*(K*L)/Real.sqrt d ≤ (1+16*K/Real.sqrt d)*L := by
    simp only [div_eq_mul_inv]
    nlinarith only [hL]
  have havg : (∑ p ∈ grid M,w p*(1+4*R p)) ≤
      ((1+16*K/Real.sqrt d)*L)*(∑ p ∈ grid M,w p) :=
    avg.trans (mul_le_mul_of_nonneg_right hsimpl hweights)
  change (∑ p ∈ grid M,w p*mass p^2) ≤ _
  calc
    _ ≤ ∑ p ∈ grid M,w p*((A^2*(2+128*K)*L^3)*(1+4*R p)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hlocal p hp) (hw p hp)
    _ = (A^2*(2+128*K)*L^3)*∑ p ∈ grid M,w p*(1+4*R p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq
      (by dsimp [C,L];ring)

end GoldbachOuterSkirt

namespace GoldbachOuterSkirt

open Set MeasureTheory Complex Goldbach DirichletCharacter Finset GoldbachTwistedMellin
open scoped Topology Interval Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem grid_harmonic_bound (M : ℕ) :
    (∑ p ∈ grid M, (1:ℝ)/(p.2+1)) ≤ 2*(1+Real.log ((M:ℝ)+1)) := by
  have he : (∑ j ∈ Finset.range M, (1:ℝ)/((j:ℝ)+1)) = (harmonic M:ℝ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,harmonic_succ]
      push_cast
      simp [one_div]
  rw [sum_grid_weight M (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)),he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hM : M = 0
  · subst M
    simp
  have hM0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  exact (harmonic_le_one_add_log M).trans
    (add_le_add_right (Real.log_le_log hM0 (le_add_of_nonneg_right zero_le_one)) 1)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contour_averaged_unit_mass_window {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M J : ℕ),
      ∃ σ ∈ Ioo (1/2+d) (1/2+2*d),
        (∀ z ∈ boxZeros χ (1/2) 2 (-(M:ℝ)-1) ((M:ℝ)+1), σ ≠ z.re) ∧
        let mass (p : Bool × ℕ) := ∫ t in gridStart p..gridStart p+1,
          ‖contourLog χ (line σ t)‖
        (∑ p ∈ (grid M).filter (fun p => p.2 ≤ J), mass p^2) ≤
          C*((J:ℝ)+1)*(logHeight q ((M:ℝ)+2))^4*(1+Real.log ((M:ℝ)+1)) ∧
        (∑ p ∈ (grid M).filter (fun p => J < p.2), mass p/(p.2+1))^2 ≤
          2*C*(logHeight q ((M:ℝ)+2))^4*(1+Real.log ((M:ℝ)+1))^2 := by
  obtain ⟨K,hK,hbox⟩ := contour_averaged_unit_mass_square hd hd'
  refine ⟨2*K,by positivity,?_⟩
  intro q _ χ M J
  let N : ℝ := (J:ℝ)+1
  let w (p : Bool × ℕ) : ℝ := min 1 (N/((p.2:ℝ)+1))
  let H := 1+Real.log ((M:ℝ)+1)
  let L := logHeight q ((M:ℝ)+2)
  have hn : 0 < N := by dsimp only [N]; positivity
  have hH : 0 ≤ H := by
    have h := Real.log_nonneg (show (1:ℝ) ≤ (M:ℝ)+1 by linarith only [Nat.cast_nonneg (α:=ℝ) M])
    dsimp only [H]
    linarith
  have hL : 0 ≤ L := zero_le_one.trans (logHeight_ge_one q _)
  have hw (p : Bool × ℕ) : 0 ≤ w p := le_min zero_le_one (div_nonneg hn.le (by positivity))
  obtain ⟨σ,hσ,havoid,havg⟩ := hbox q χ M M le_rfl w (fun p _ => hw p)
  let mass (p : Bool × ℕ) := ∫ t in gridStart p..gridStart p+1,
    ‖contourLog χ (line σ t)‖
  have hm (p : Bool × ℕ) : 0 ≤ mass p :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have hwsum : (∑ p ∈ grid M,w p) ≤ 2*N*H := by
    calc
      _ ≤ ∑ p ∈ grid M,N*(1:ℝ)/((p.2:ℝ)+1) :=
        sum_le_sum fun p _ => by simpa [w,mul_one] using min_le_right 1 (N/((p.2:ℝ)+1))
      _ = N*∑ p ∈ grid M, (1:ℝ)/((p.2:ℝ)+1) := by simp_rw [mul_div_assoc,mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (grid_harmonic_bound M) hn.le).trans_eq (by dsimp only [H]; ring)
  have hb : (∑ p ∈ grid M,w p*mass p^2) ≤ 2*K*N*L^4*H := by
    change _ ≤ _ at havg
    exact (havg.trans (mul_le_mul_of_nonneg_left hwsum (by positivity))).trans_eq (by ring)
  refine ⟨σ,hσ,havoid,?_⟩
  dsimp only
  change (∑ p ∈ (grid M).filter (fun p => p.2 ≤ J), mass p^2) ≤ _ ∧
    (∑ p ∈ (grid M).filter (fun p => J < p.2), mass p/(p.2+1))^2 ≤ _
  constructor
  · apply le_trans _ hb
    have hw1 (p : Bool × ℕ) (hp : p ∈ (grid M).filter (fun p => p.2 ≤ J)) :
        w p = 1 := by
      dsimp only [w,N]
      have hx : (p.2:ℝ) ≤ J := by exact_mod_cast (mem_filter.mp hp).2
      exact min_eq_left ((le_div_iff₀ (by positivity)).mpr (by simpa using add_le_add_right hx 1))
    calc
      _ = ∑ p ∈ (grid M).filter (fun p => p.2 ≤ J), w p*mass p^2 := by
        exact sum_congr rfl fun p hp => by rw [hw1 p hp,one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => mul_nonneg (hw p) (sq_nonneg _))
  · let S := (grid M).filter (fun p => J < p.2)
    let f (p : Bool × ℕ) := w p*mass p^2
    let g (p : Bool × ℕ) := 1/(N*((p.2:ℝ)+1))
    have hf (p : Bool × ℕ) (_ : p ∈ S) : 0 ≤ f p := mul_nonneg (hw _) (sq_nonneg _)
    have hg (p : Bool × ℕ) (_ : p ∈ S) : 0 ≤ g p := by dsimp only [g]; positivity
    have hkey (p : Bool × ℕ) (hp : p ∈ S) :
        Real.sqrt (f p)*Real.sqrt (g p) = mass p/((p.2:ℝ)+1) := by
      have hlt : (J:ℝ) < p.2 := by exact_mod_cast (mem_filter.mp hp).2
      have hwEq : w p = N/((p.2:ℝ)+1) := by
        apply min_eq_right
        exact (div_le_one (by positivity)).mpr (by dsimp only [N]; linarith)
      rw [← Real.sqrt_mul (hf p hp)]
      dsimp only [f,g]
      rw [hwEq]
      rw [show N/((p.2:ℝ)+1)*mass p^2*(1/(N*((p.2:ℝ)+1))) =
        (mass p/((p.2:ℝ)+1))^2 by field_simp [hn.ne'] <;> ring]
      exact Real.sqrt_sq (div_nonneg (hm p) (by positivity))
    have hcs := Real.sum_sqrt_mul_sqrt_le (f := f) (g := g) S
      (fun p => mul_nonneg (hw p) (sq_nonneg _)) (fun p => by dsimp only [g]; positivity)
    rw [sum_congr rfl hkey] at hcs
    have hf0 : 0 ≤ ∑ p ∈ S,f p := sum_nonneg hf
    have hg0 : 0 ≤ ∑ p ∈ S,g p := sum_nonneg hg
    have hs0 : 0 ≤ ∑ p ∈ S,mass p/((p.2:ℝ)+1) :=
      sum_nonneg fun p _ => div_nonneg (hm p) (by positivity)
    have hcs2 := pow_le_pow_left₀ hs0 hcs 2
    rw [mul_pow,Real.sq_sqrt hf0,Real.sq_sqrt hg0] at hcs2
    have hfs : (∑ p ∈ S,f p) ≤ 2*K*N*L^4*H :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => mul_nonneg (hw p) (sq_nonneg _))).trans hb
    have hgs : (∑ p ∈ S,g p) ≤ 2*H/N := by
      calc
        _ ≤ ∑ p ∈ grid M,g p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by dsimp only [g]; positivity)
        _ = N⁻¹*(∑ p ∈ grid M,(1:ℝ)/((p.2:ℝ)+1)) := by
          simp only [g,one_div,mul_inv,← mul_sum]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (grid_harmonic_bound M) (inv_nonneg.mpr hn.le)).trans_eq
          (by dsimp only [H]; ring)
    calc
      _ ≤ (∑ p ∈ S,f p)*(∑ p ∈ S,g p) := hcs2
      _ ≤ (2*K*N*L^4*H)*(2*H/N) := mul_le_mul hfs hgs hg0 (by positivity)
      _ = _ := by field_simp [hn.ne']; ring

end GoldbachOuterSkirt


namespace GoldbachOuterMellin

open Complex Goldbach GoldbachTwistedMellin GoldbachSmoothing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_block_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (z : ℂ) :
    Continuous (fun β : ℝ => transform a b β z) := by
  let f (β x : ℝ) := (taper a b x : ℂ) * phase β x *
    Complex.exp ((z-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((z-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), f β x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(z-1) = Complex.exp ((z-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [f,density,hmax,hcp]
  ring

end GoldbachOuterMellin


namespace GoldbachOuterMellin

open Set Filter MeasureTheory Finset Complex Goldbach GoldbachTwistedMellin GoldbachSmoothing
open scoped Interval Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def contourWindowError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ) (σ T β : ℝ) : ℂ :=
  (∑ k ∈ Finset.Ioc a b,twistedCoefficient χ k*phase β k) -
    (principalFlag χ*transform a b β 1-zeroContribution χ a b β σ T)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem continuous_contourWindowError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ) (σ T : ℝ) (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b) :
    Continuous (contourWindowError χ a b σ T) := by
  unfold contourWindowError
  apply Continuous.sub
  · exact continuous_finsetSum _ (fun k _ => (by unfold phase; fun_prop :
      Continuous (fun β : ℝ => phase β k)).const_mul _)
  apply Continuous.sub ((continuous_block_transform ha hab 1).const_mul _)
  unfold zeroContribution
  exact continuous_finsetSum _ (fun z _ => (continuous_block_transform ha hab z).const_mul _)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contourWindow_energy :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X a b : ℕ) (R : ℝ), 1≤X → X≤a → a+1≤b → b+1≤2*X → 0≤R → R≤1 →
      ∃ σ ∈ Set.Ioo (1/2+1/400) (1/2+2/400),
      ∃ T ∈ Set.Icc ((2*(X:ℝ))^8) ((2*(X:ℝ))^8+1),
        (∫ β in Set.Icc (-R) R, ‖contourWindowError χ a b σ T β‖^2) ≤
          C*(X:ℝ)^(1/100:ℝ)*(1+R*X)*(logHeight q ((2*(X:ℝ))^8+3))^6 := by
  let d : ℝ := 1/400
  have hd : 0<d := by norm_num [d]
  have hd' : d≤1/8 := by norm_num [d]
  obtain ⟨A,hA,hTgood⟩ := unconditional_horizontal_log hd
  obtain ⟨K,hK,hSgood⟩ := GoldbachOuterSkirt.contour_averaged_unit_mass_window hd hd'
  obtain ⟨D,hD,hTrunc⟩ := truncation_bound
  let Cv := (2048*Real.pi^2+51200)*K
  let Dh := 384*A+D
  refine ⟨2*Cv+4*Dh^2,by positivity,?_⟩
  intro q _ χ X a b R hX ha hab hb hR hR'
  let x : ℝ := X
  let B : ℕ := (2*X)^8
  let M := B+1
  let J := ⌈4*R*x⌉₊
  let L := logHeight q ((M:ℝ)+2)
  let U := Set.Icc (-R) R
  have h1 : 1≤x := by dsimp only [x]; exact_mod_cast hX
  have hx : 0<x := zero_lt_one.trans_le h1
  have ha' : x≤a := by dsimp only [x]; exact_mod_cast ha
  have hab' : (a:ℝ)+1≤b := by exact_mod_cast hab
  have hb' : (b:ℝ)+1≤2*x := by dsimp only [x]; exact_mod_cast hb
  have hBeq : (B:ℝ)=(2*x)^8 := by simp [B,x]
  have hMp : (M:ℝ)=(B:ℝ)+1 := by simp [M]
  have hL : 1≤L := logHeight_ge_one q _
  have hL0 := zero_lt_one.trans_le hL
  have hB : 4*x+2≤(B:ℝ) := by
    rw [hBeq,mul_pow]
    have hp₀ := pow_le_pow_right₀ h1 (by decide : (1:ℕ)≤8)
    have hp : x ≤ x^8 := by simpa only [pow_one] using hp₀
    norm_num
    linarith only [h1,hp]
  have hB2 : (2:ℝ)≤B := by linarith only [hB,h1]
  have hJ : 4*R*x≤(J:ℝ) := Nat.le_ceil ..
  have hJ' : (J:ℝ)+1≤4*(1+R*x) := by
    have hh : (J:ℝ) < 4*R*x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨T,hT,hAvoidHorizontal,hHor⟩ := hTgood q χ B hB2
  have hT0 : 0<T := by linarith [hT.1]
  have hJT : (J:ℝ)+1≤T := by
    have hRx : R*x≤x := mul_le_of_le_one_left hx.le hR'
    have hj : (J:ℝ)<4*R*x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hRx,hB,hT.1,hj]
  have hTM : T≤(M:ℝ) := hMp ▸ hT.2
  obtain ⟨σ,hσ,hAvoidVertical,hMass⟩ := hSgood q χ M J
  have hσ0 : (1:ℝ)/2≤σ := by linarith only [hσ.1,hd]
  have hσ1 : σ<1 := by linarith [hσ.2,hd']
  have hσ3q : σ≤3/4 := by linarith [hσ.2,hd']
  have hσd : (1:ℝ)/2+d≤σ := hσ.1.le
  have hTx : x^4≤T := by
    rw [hBeq] at hT
    have hp : x^4≤x^8 := pow_le_pow_right₀ h1 (by norm_num)
    exact (hp.trans (by rw [mul_pow]; nlinarith only [pow_nonneg hx.le 8])).trans hT.1
  have hT1 : 1≤T := by linarith only [hB2,hT.1]
  have hlog : 1+Real.log ((M:ℝ)+1) ≤ 2*L := by
    have hLM : Real.log ((M:ℝ)+1)≤L := by
      unfold L logHeight
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by positivity)]
      have hq : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from NeZero.pos q)
      calc
        _ ≤ 2+((M:ℝ)+2) := by linarith
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hLogH : logHeight q ((B:ℝ)+1)≤L := by
    apply logHeight_mono_abs
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    linarith only [hMp]
  let G (t : ℝ) := contourLog χ (line σ t)
  let V (β : ℝ) := ∫ t in (-T)..T, G t*transform a b β (line σ t)
  have hG : ContinuousOn G (Set.Icc (-(M:ℝ)) M) :=
    GoldbachOuterSkirt.contourLog_continuousOn χ hσ0 hσ3q hAvoidVertical
  obtain ⟨hVi,hVbd⟩ := verticalRemainder_energy h1 ha' hab' hb' hσ0 hσ1.le hR hJ hJT hTM hG
  let m (p : Bool × ℕ) := ∫ t in gridStart p..gridStart p+1, ‖G t‖
  have hlog0 : 0≤1+Real.log ((M:ℝ)+1) := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) M]))
  have hMR : 1≤1+R*x := by nlinarith only [mul_nonneg hR hx.le]
  have hMR0 : 0≤1+R*x := zero_le_one.trans hMR
  have hM0 : (grid M).filter (fun p => p.2≤J) = grid (J+1) := by
    have hjm : J+1≤M := by exact_mod_cast hJT.trans hTM
    ext p
    simp only [grid, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    omega
  have hLo : (∑ p ∈ grid (J+1),(m p)^2) ≤ 8*K*(1+R*x)*L^6 := by
    have hCoef : K*((J:ℝ)+1)*L^4*(1+Real.log ((M:ℝ)+1)) ≤ 8*K*(1+R*x)*L^6 := calc
      _ ≤ K*(4*(1+R*x))*L^4*(2*L) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hK.le) (pow_nonneg hL0.le _))
          hlog hlog0 ?_
        exact mul_nonneg (mul_nonneg hK.le (mul_nonneg (by norm_num) hMR0)) (pow_nonneg hL0.le _)
      _ = 8*K*(1+R*x)*L^5 := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (by positivity)
    exact ((by simpa only [hM0] using hMass.1 :
      (∑ p ∈ grid (J+1), (m p)^2) ≤ K*((J:ℝ)+1)*L^4*(1+Real.log ((M:ℝ)+1)))).trans hCoef
  have hHi : (∑ p ∈ (grid M).filter (fun p => J<p.2),m p/((p.2:ℝ)+1))^2 ≤ 8*K*L^6 := by
    refine hMass.2.trans ?_
    calc
      _ ≤ 2*K*L^4*(2*L)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2) (by positivity)
      _ = _ := by ring
  have hExp : 2*σ-1≤(1/100:ℝ) := by linarith only [hσ.2,show d=(1/400:ℝ) from rfl]
  have hExp1 : 2*σ≤1+(1/100:ℝ) := by linarith
  have hSmallPow : (2*x)^(2*σ-1)≤2*x^(1/100:ℝ) := by
    rw [Real.mul_rpow (show (0:ℝ)≤2 by norm_num) hx.le]
    have h2 : (2:ℝ)^(2*σ-1)≤2 := calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) (by linarith only [hσ1])
      _ = _ := Real.rpow_one _
    exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le h1 hExp)
      (Real.rpow_nonneg hx.le _) (by norm_num)
  have hLargePow : x^(2*σ)≤x*x^(1/100:ℝ) := calc
    _ ≤ x^(1+(1/100:ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hExp1
    _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
  have hV : (∫ β in U,‖V β‖^2)≤ Cv*x^(1/100:ℝ)*(1+R*x)*L^6 := by
    refine hVbd.trans ?_
    change (128*Real.pi^2*(2*x)^(2*σ-1))*(∑ p ∈ grid (J+1),(m p)^2) +
      (6400*R*x^(2*σ))*(∑ p ∈ (grid M).filter (fun p => J<p.2),m p/((p.2:ℝ)+1))^2 ≤ _
    calc
      _ ≤ (128*Real.pi^2*(2*x^(1/100:ℝ)))*(8*K*(1+R*x)*L^6) +
        (6400*R*(x*x^(1/100:ℝ)))*(8*K*L^6) := by
        apply add_le_add
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left hSmallPow (by positivity))
            hLo (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left hLargePow (mul_nonneg (by norm_num) hR))
            hHi (sq_nonneg _) (by positivity)
      _ ≤ (128*Real.pi^2*(2*x^(1/100:ℝ)))*(8*K*(1+R*x)*L^6) +
        (6400*(1+R*x)*x^(1/100:ℝ))*(8*K*L^6) := by
        refine add_le_add le_rfl ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hR₀ : R*x≤1+R*x := by linarith
        calc
          _ = (6400*(R*x))*x^(1/100:ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR₀ (by norm_num)) (Real.rpow_nonneg hx.le _)
      _ = _ := by dsimp only [Cv]; ring
  have hInt : ∀ z ∈ boxZeros χ σ 2 (-T) T, σ < z.re ∧ z.re < 2 ∧ -T < z.im ∧ z.im < T := by
    intro z hz
    obtain ⟨hzB,h0⟩ := (mem_boxZeros χ _ _ _ _ z).mp hz
    simp only [Complex.mem_reProdIm,Set.mem_Icc] at hzB
    obtain ⟨⟨hzσ,hzr⟩,hzi⟩ := hzB
    have hzM : z ∈ boxZeros χ (1/2) 2 (-(M:ℝ)-1) ((M:ℝ)+1) := by
      apply (mem_boxZeros χ _ _ _ _ z).mpr
      exact ⟨mem_reProdIm.mpr ⟨⟨hσ0.trans hzσ,hzr⟩,
        ⟨by linarith only [hzi.1,hTM],by linarith only [hzi.2,hTM]⟩⟩,h0⟩
    have hzR : z.re<2 := by
      by_contra! he
      exact regularizedL_ne_zero_right χ (by linarith) h0
    have hi : |z.im|≠T := hAvoidHorizontal z (hσ0.trans hzσ) h0
    exact ⟨lt_of_le_of_ne hzσ (hAvoidVertical z hzM),hzR,
      lt_of_le_of_ne hzi.1 (fun h => hi (by rw [← h, abs_neg, abs_of_pos hT0])),
      lt_of_le_of_ne hzi.2 (fun h => hi (by rw [h,abs_of_pos hT0]))⟩
  have hErr (β : ℝ) (hβ : β∈U) : ‖contourWindowError χ a b σ T β‖≤‖V β‖+Dh*L^2 := by
    have hβ1 : |β|≤1 := (abs_le.mpr hβ).trans hR'
    have happly (t : ℝ) (ht : |t|=T) :
        ‖∫ x in σ..2, integrand χ a b β (line x t)‖≤192*A*L^2 := by
      have h := horizontal_edge_bound χ h1 ha' hab' hb' hβ1 hd hσd hσ1 hT0 hA.le hHor ht
      have hTR : x^4/T^2≤1 := (div_le_one (by positivity)).2
        (hTx.trans (by simpa only [pow_one] using pow_le_pow_right₀ hT1 (by decide : (1:ℕ)≤2)))
      refine h.trans ?_
      have hLₙ := zero_le_one.trans (logHeight_ge_one q ((B:ℝ)+1))
      have hl := pow_le_pow_left₀ hLₙ hLogH 2
      calc
        _ = (192*A)*(x^4/T^2)*(logHeight q ((B:ℝ)+1))^2 := by ring
        _ ≤ (192*A)*1*L^2 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTR (by positivity)) hl
            (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hPlus := happly T (abs_of_pos hT0)
    have hMinus := happly (-T) (by rw [abs_neg,abs_of_pos hT0])
    have hTr := hTrunc q χ a b x β T h1 ha' hab' hb' hβ1 hT0
    have hTr' : ‖truncationRemainder χ a b β T‖≤D*L^2 := calc
      _ ≤ D*(x^4/T) := hTr.trans_eq (by ring)
      _ ≤ D*1 := mul_le_mul_of_nonneg_left ((div_le_one hT0).2 hTx) hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hD.le
    have hCoeff : 0≤1/(2*Real.pi) ∧ 1/(2*Real.pi)≤1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])⟩
    have hbox := exact_twisted_box χ h1 ha' hab' hb' hβ1 hσ1 hT0 hInt
    have hE : contourWindowError χ a b σ T β =
        contourRemainder χ a b β σ T+truncationRemainder χ a b β T := by
      unfold contourWindowError
      rw [hbox]
      abel
    have hRem : ‖contourRemainder χ a b β σ T‖≤‖V β‖+384*A*L^2 := by
      let Wm : ℂ := ∫ x in σ..2, integrand χ a b β (line x (-T))
      let Wp : ℂ := ∫ x in σ..2, integrand χ a b β (line x T)
      change ‖(1/(2*Real.pi):ℝ) • (V β + Complex.I*(Wm-Wp))‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hCoeff.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hCoeff.2).trans ((norm_add_le ..).trans ?_)
      rw [norm_mul,Complex.norm_I,one_mul]
      refine add_le_add le_rfl ((norm_sub_le Wm Wp).trans ?_)
      calc
        _ ≤ 192*A*L^2+192*A*L^2 := add_le_add hMinus hPlus
        _ = _ := by ring
    rw [hE]
    calc
      _ ≤ ‖contourRemainder χ a b β σ T‖+‖truncationRemainder χ a b β T‖ := norm_add_le ..
      _ ≤ (‖V β‖+384*A*L^2)+D*L^2 := add_le_add hRem hTr'
      _ = _ := by dsimp only [Dh]; ring
  have hErrI : IntegrableOn (fun β => ‖contourWindowError χ a b σ T β‖^2) U :=
    ((continuous_contourWindowError χ a b σ T (hx.trans_le ha') hab').norm.pow 2).integrableOn_Icc
  have h2 (β : ℝ) (hβ : β∈U) :
      ‖contourWindowError χ a b σ T β‖^2 ≤ 2*‖V β‖^2+2*(Dh*L^2)^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hErr β hβ) 2).trans ?_
    nlinarith only [sq_nonneg (‖V β‖-Dh*L^2)]
  have hI₂ : IntegrableOn (fun _ : ℝ => 2*(Dh*L^2)^2) U :=
    integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)
  have hIa : IntegrableOn (fun β => 2*‖V β‖^2) U := hVi.const_mul _
  have hEb := setIntegral_mono_on hErrI (hIa.add hI₂) measurableSet_Icc h2
  change (∫ β in U, ‖contourWindowError χ a b σ T β‖^2)≤
    ∫ β in U, 2*‖V β‖^2+2*(Dh*L^2)^2 at hEb
  rw [integral_add hIa hI₂,integral_const_mul,setIntegral_const,show U=Set.Icc (-R) R by rfl,
    Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at hEb
  refine ⟨σ,?_,T,?_,hEb.trans ?_⟩
  · simpa only [d,show (2:ℝ)*(1/400)=2/400 by ring] using hσ
  · simpa only [hBeq] using hT
  · have hLP : L^4≤L^6 := pow_le_pow_right₀ hL (by norm_num)
    have hXP : 1≤x^(1/100:ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hScl : R≤x^(1/100:ℝ)*(1+R*x) :=
      hR'.trans (one_le_mul_of_one_le_of_one_le hXP hMR)
    have hbound : (R - -R) * (2*(Dh*L^2)^2) ≤ 4*Dh^2*x^(1/100:ℝ)*(1+R*x)*L^6 := calc
      _ = (4*Dh^2)*R*L^4 := by ring
      _ ≤ (4*Dh^2)*(x^(1/100:ℝ)*(1+R*x))*L^6 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hScl (by positivity)) hLP
          (pow_nonneg hL0.le _) (by positivity)
      _ = _ := by ring
    refine (add_le_add (mul_le_mul_of_nonneg_left hV (by norm_num)) hbound).trans_eq ?_
    have hLid : L=logHeight q ((2*x)^8+3) := by unfold L; rw [hMp,hBeq]; congr 1 <;> ring
    rw [← hLid]
    ring

end GoldbachOuterMellin

end
end

section
namespace GoldbachOuterMellin

open Finset Filter MeasureTheory Set Goldbach GoldbachTwistedMellin GoldbachOuterConductor
open scoped Classical Pointwise Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem angular_rescale_energy_le (F : ℝ → ℂ) (R : ℝ) :
    bandEnergy (fun β => F ((2*Real.pi)*β)) R  ≤  bandEnergy F (2*Real.pi*R) := by
  let c := 2*Real.pi
  have hc : 0<c := mul_pos (by norm_num) Real.pi_pos
  have hinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (show 1 ≤ c by dsimp [c]; linarith only [Real.pi_gt_three])
  have he : c • Set.Icc (-R) R = Set.Icc (-(c*R)) (c*R) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',Set.mem_Icc,Set.mem_Icc]
    simp only [smul_eq_mul,←div_eq_inv_mul]
    rw [le_div_iff₀ hc,div_le_iff₀ hc]
    constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have hz := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (fun β : ℝ => ‖F β‖^2) (Set.Icc (-R) R) hc
  simp only [smul_eq_mul,Module.finrank_self,pow_one,he] at hz
  change (∫ β in Set.Icc (-R) R,‖F (c*β)‖^2)  ≤  _
  rw [hz]
  exact mul_le_of_le_one_left (bandEnergy_nonneg F (c*R)) hinv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def contourErrorAt (a b : ℕ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ → ℂ :=
  if hr : r≠0 then
    let _ : NeZero r := ⟨hr⟩
    fun t => contourWindowError χ a b (σ r χ) (T r χ) (2*Real.pi*t)
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_contourErrorAt {a b : ℕ} (ha : (0:ℝ)<a) (hab : (a:ℝ)+1 ≤ b)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :
    Continuous (contourErrorAt a b σ T r χ) := by
  by_cases hr : r≠0
  · let _ : NeZero r := ⟨hr⟩
    rw [contourErrorAt,dite_eq_left hr]
    exact (continuous_contourWindowError χ a b (σ r χ) (T r χ) ha hab).comp
      (continuous_const.mul continuous_id)
  · rw [contourErrorAt,dite_eq_right hr]
    exact continuous_const

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem contour_logarithm_le {n X : ℝ} (hn : 2 ≤ n) (hX : 1 ≤ X) (hXn : X ≤ n)
    (r : ℕ) [NeZero r] (hr : (r:ℝ) ≤ n) :
    logHeight r ((2*X)^8+3) ≤ 10*(1+Real.log n) := by
  have hN : 0<n := by linarith only [hn]
  have hM : 5 ≤ (2*n)^8 := (show (5:ℝ) ≤ (4:ℝ)^8 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hn]) _)
  have hT : 2+|(2*X)^8+3| ≤ 2*(2*n)^8 := by
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*X by linarith only [hX])
      (show 2*X ≤ 2*n by linarith only [hXn]) 8
    linarith only [h,hM]
  unfold logHeight
  have hB : 2*(r:ℝ)*(2+|(2*X)^8+3|) ≤ (2*n)^10 := calc
    _  ≤  (2*n)*(2*(2*n)^8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hT (by positivity) (by positivity)
    _ ≤ (2*n)^8 * (2*n)^2 := by
      have hn2 : 2*(2*n) ≤ (2*n)^2 := by nlinarith only [hn,sq_nonneg (2*n-4)]
      nlinarith only [mul_le_mul_of_nonneg_left hn2 (pow_nonneg (by positivity : 0 ≤ 2*n) 8)]
    _ = _ := by rw [←pow_add] <;> norm_num
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hh := Real.log_le_log (by positivity) hB
  rw [Real.log_pow,Real.log_mul (by norm_num) hN.ne'] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,Real.log_two_lt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem contour_primitive_cost (P : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      (1+D/(r:ℝ)))  ≤  (P:ℝ)*((P:ℝ)+D) := by
  have hRow (r : ℕ) (hr : r∈Finset.Icc 1 P) :
      (∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        (1+D/(r:ℝ)))  ≤  (P:ℝ)+D := by
    let _ : NeZero r := ⟨(show 0<r from (Finset.mem_Icc.mp hr).1).ne'⟩
    have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have ht : Fintype.card (DirichletCharacter ℂ r)=r.totient := by
      rw [←Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    have hCard : (((univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)).card:ℝ) ≤ r := by
      exact_mod_cast ((card_filter_le _ _).trans ((card_univ.trans ht).le.trans (Nat.totient_le r)))
    simp only [sum_const,nsmul_eq_mul]
    calc
      _  ≤  (r:ℝ)*(1+D/r) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = (r:ℝ)+D := by field_simp
      _  ≤  _ := add_le_add_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2) _
  calc
    _  ≤  ∑ _r∈Finset.Icc 1 P,((P:ℝ)+D) := sum_le_sum hRow
    _ = _ := by
      have hcard : (Finset.Icc 1 P).card = P := by simp [Nat.card_Icc]
      simp only [sum_const,hcard,nsmul_eq_mul]


end GoldbachOuterMellin
namespace GoldbachOuterMellin

open Finset Filter MeasureTheory Set Goldbach GoldbachTwistedMellin GoldbachOuterConductor
open scoped Classical Pointwise Interval

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitive_chosen_contour_energy :
    ∃ C : ℝ,0<C ∧ ∀ (n H : ℝ) (P X a b : ℕ), 2 ≤ n → 8 ≤ n^(1/2:ℝ) → 0 ≤ H →
      H ≤ n^(1/2:ℝ) → (P:ℝ) ≤ n^(1/3:ℝ) → n^(9999/10000:ℝ) ≤ (X:ℝ) → (X:ℝ) ≤ n →
      X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
      ∃ (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
        (∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r,
          σ r χ∈Set.Ioo (1/2+1/400) (1/2+2/400) ∧
          T r χ∈Set.Icc ((2*(X:ℝ))^8) ((2*(X:ℝ))^8+1)) ∧
        (∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (contourErrorAt a b σ T r χ) (H/((r:ℝ)*n)))  ≤
        C*(X:ℝ)*(1+Real.log n)^6*n^(-(1/10:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := contourWindow_energy
  refine ⟨9*C*10^6,by positivity,?_⟩
  intro n H P X a b hn hn8 hH hH' hP hXpow hXn ha hab hb
  let x : ℝ := X
  let L := 1+Real.log n
  have hn1 : 1 ≤ n := by linarith only [hn]
  have hn0 : 0<n := zero_lt_one.trans_le hn1
  have hL0 : 0 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  have hx : 1 ≤ x := (Real.one_le_rpow hn1 (by norm_num)).trans hXpow
  have hx0 := zero_lt_one.trans_le hx
  have hX : 1 ≤ X := Nat.cast_le.mp hx
  have hpN : (P:ℝ) ≤ n := hP.trans (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num)))
  have hpi : 2*Real.pi ≤ (8:ℝ) := by linarith only [Real.pi_lt_four]
  let rad (r : ℕ) := H/((r:ℝ)*n)
  let arc (r : ℕ) := 2*Real.pi*rad r
  have hRad0 (r : ℕ) (_hr : r≠0) : 0 ≤ rad r := by dsimp [rad]; positivity
  have hArc0 (r : ℕ) (hr : r≠0) : 0 ≤ arc r :=
    mul_nonneg (by positivity) (hRad0 r hr)
  have hArc (r : ℕ) (hr : r≠0) : arc r ≤ 1 := by
    have hr1 : 1 ≤ (r:ℝ) := Nat.cast_le.mpr (Nat.pos_of_ne_zero hr)
    have hr0 : 0<(r:ℝ) := zero_lt_one.trans_le hr1
    have hh : 8*n^(1/2:ℝ) ≤ n := calc
      _  ≤  (n^(1/2:ℝ))*(n^(1/2:ℝ)) := mul_le_mul_of_nonneg_right hn8 (by positivity)
      _ = _ := by rw [←Real.rpow_add hn0]; norm_num
    have hC : (2*Real.pi)*H ≤ (r:ℝ)*n :=
      (mul_le_mul hpi hH' hH (by norm_num)).trans
        (hh.trans (le_mul_of_one_le_left hn0.le hr1))
    change 2*Real.pi*(H/((r:ℝ)*n)) ≤ 1
    rw [←mul_div_assoc]
    exact (div_le_one (mul_pos hr0 hn0)).2 hC
  have hChoose (r : ℕ) (χ : DirichletCharacter ℂ r) :
      ∃ σ T : ℝ, ∀ hr : r≠0,
        let _ : NeZero r := ⟨hr⟩
        σ∈Set.Ioo (1/2+1/400) (1/2+2/400) ∧
        T∈Set.Icc ((2*x)^8) ((2*x)^8+1) ∧
        bandEnergy (contourWindowError χ a b σ T) (arc r)  ≤
          C*x^(1/100:ℝ)*(1+arc r*x)*(logHeight r ((2*x)^8+3))^6 := by
    by_cases hr : r≠0
    · let _ : NeZero r := ⟨hr⟩
      obtain ⟨σ,hs,T,hT,hE⟩ := hBound r χ X a b (arc r) hX ha hab hb (hArc0 r hr) (hArc r hr)
      exact ⟨σ,T,fun _ => ⟨hs,hT,hE⟩⟩
    · exact ⟨0,0,fun h => (hr h).elim⟩
  choose σ T hChoose using hChoose
  refine ⟨σ,T,(fun r hr χ => by
    have hr0 : r≠0 := Nat.ne_of_gt (show 0<r from hr)
    exact ⟨(hChoose r χ hr0).1,(hChoose r χ hr0).2.1⟩),?_⟩
  let K := C*10^6*x^(1/100:ℝ)*L^6
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRow (r : ℕ) (hr : r∈Finset.Icc 1 P) (χ : DirichletCharacter ℂ r) :
      bandEnergy (contourErrorAt a b σ T r χ) (rad r)  ≤  K*(1+(8*H)/(r:ℝ)) := by
    have hrN : r≠0 := (show 0<r from (Finset.mem_Icc.mp hr).1).ne'
    let _ : NeZero r := ⟨hrN⟩
    have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have hrP : (r:ℝ) ≤ n := (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans hpN
    have hlog := contour_logarithm_le hn hx hXn r hrP
    have hlogP := pow_le_pow_left₀ (zero_le_one.trans (logHeight_ge_one r _)) hlog 6
    have hR : arc r*x ≤ (8*H)/(r:ℝ) := by
      have hF : arc r*x ≤ arc r*n := mul_le_mul_of_nonneg_left hXn (hArc0 r hrN)
      refine hF.trans ?_
      have hh : arc r*n = ((2*Real.pi)*H)/(r:ℝ) := by dsimp [arc,rad]; field_simp
      rw [hh]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hH) hr0.le
    rw [contourErrorAt,dite_eq_left hrN]
    refine (angular_rescale_energy_le (contourWindowError χ a b (σ r χ) (T r χ)) (rad r)).trans ?_
    refine ((hChoose r χ hrN).2.2).trans ?_
    calc
      _  ≤  C*x^(1/100:ℝ)*(1+(8*H)/(r:ℝ))*(10*L)^6 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (add_le_add_right hR 1) (by positivity))
          hlogP (pow_nonneg (zero_le_one.trans (logHeight_ge_one r _)) _) (by positivity)
      _ = _ := by unfold K; ring
  have hP0 : 0 ≤ (P:ℝ) := Nat.cast_nonneg _
  have hPpow : (P:ℝ)*((P:ℝ)+8*H) ≤ 9*n^(5/6:ℝ) := calc
    _  ≤  n^(1/3:ℝ)*(9*n^(1/2:ℝ)) := by
      refine mul_le_mul hP ?_ (by positivity) (by positivity)
      have h₁ : (P:ℝ) ≤ n^(1/2:ℝ) := hP.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      linarith only [h₁,hH']
    _ = _ := by rw [mul_left_comm,←Real.rpow_add hn0]; norm_num
  have hPow : x^(1/100:ℝ)*n^(5/6:ℝ) ≤ x*n^(-(1/10:ℝ)) := calc
    _  ≤  n^(1/100:ℝ)*n^(5/6:ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le hXn (by norm_num)) (by positivity)
    _ = n^(253/300:ℝ) := by rw [←Real.rpow_add hn0]; norm_num
    _  ≤  n^(8999/10000:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = n^(9999/10000:ℝ)*n^(-(1/10:ℝ)) := by rw [←Real.rpow_add hn0]; norm_num
    _  ≤  _ := mul_le_mul_of_nonneg_right hXpow (by positivity)
  calc
    _  ≤  ∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        K*(1+(8*H)/(r:ℝ)) := sum_le_sum fun r hr => sum_le_sum fun χ _ => hRow r hr χ
    _ = K*(∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        (1+(8*H)/(r:ℝ))) := by simp only [mul_sum]
    _  ≤  K*((P:ℝ)*((P:ℝ)+8*H)) :=
      mul_le_mul_of_nonneg_left (contour_primitive_cost P (by positivity)) hK
    _  ≤  K*(9*n^(5/6:ℝ)) := mul_le_mul_of_nonneg_left hPpow hK
    _ = (9*C*10^6*L^6)*(x^(1/100:ℝ)*n^(5/6:ℝ)) := by unfold K; ring
    _  ≤  (9*C*10^6*L^6)*(x*n^(-(1/10:ℝ))) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by change _ = (9*C*10^6)*x*L^6*n^(-(1/10:ℝ)); ring

end GoldbachOuterMellin
namespace GoldbachOuterMellin

open Finset Filter MeasureTheory Set Goldbach GoldbachTwistedMellin GoldbachOuterConductor GoldbachOuterHigh
open scoped Classical Pointwise Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedContourError {q : ℕ} [NeZero q] (a b : ℕ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (u : (ZMod q)ˣ) (t : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, contourErrorAt a b σ T χ.conductor χ.primitiveCharacter t *
    additiveWeight (u:ZMod q) χ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_liftedContourError {q : ℕ} [NeZero q] {a b : ℕ}
    (ha : (0:ℝ)<a) (hab : (a:ℝ)+1 ≤ b)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (u : (ZMod q)ˣ) :
    Continuous (liftedContourError a b σ T u) := by
  apply continuous_finsetSum
  intro χ _
  exact (continuous_contourErrorAt ha hab σ T χ.conductor χ.primitiveCharacter).mul_const _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem unit_contour_error_energy_le {q : ℕ} [NeZero q] {a b : ℕ}
    (ha : (0:ℝ)<a) (hab : (a:ℝ)+1 ≤ b)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (R : ℝ) :
    (∑ u : (ZMod q)ˣ,bandEnergy (liftedContourError a b σ T u) R)  ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ)/q.totient*
        bandEnergy (contourErrorAt a b σ T χ.conductor χ.primitiveCharacter) R := by
  simp only [bandEnergy,←integral_const_mul]
  rw [←integral_finsetSum,←integral_finsetSum]
  · apply integral_mono
    · exact integrable_finsetSum _ (fun u _ =>
        ((continuous_liftedContourError ha hab σ T u).norm.pow 2).integrableOn_Icc)
    · exact integrable_finsetSum _ (fun χ _ =>
        (((continuous_contourErrorAt ha hab σ T χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).integrableOn_Icc)
    · intro t
      exact GoldbachOuterSkirt.outer_arc_character_energy
        (fun χ => contourErrorAt a b σ T χ.conductor χ.primitiveCharacter t)
  · intro χ _
    exact (((continuous_contourErrorAt ha hab σ T χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).integrableOn_Icc
  · intro u _
    exact ((continuous_liftedContourError ha hab σ T u).norm.pow 2).integrableOn_Icc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def contourErrorEnergy (a b : ℕ) (R : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (q : ℕ) : ℝ :=
  if hq : q≠0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ,bandEnergy (liftedContourError a b σ T u) R
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lifted_contour_error_energy_le {n H : ℝ} {a b : ℕ} (hn : 0<n)
    (ha : (0:ℝ)<a) (hab : (a:ℝ)+1 ≤ b) (hH : 0<H) (P : ℕ) (hP : 1 ≤ P)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    (∑ q∈Finset.Icc 1 P,contourErrorEnergy a b (H/((q:ℝ)*n)) σ T q)  ≤
      (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*
        (∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (contourErrorAt a b σ T r χ) (H/((r:ℝ)*n))) := by
  let Y := (P:ℝ)*n/H
  have hP0 : 0<(P:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hP)
  have hY : 0<Y := by unfold Y; positivity
  have hR (q : ℕ) (hq : 1 ≤ q) : (P:ℝ)/((q:ℝ)*Y)=H/((q:ℝ)*n) := by
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hq)
    unfold Y
    field_simp
  have hmajor := primitive_major_energy_le P Y hY (contourErrorAt a b σ T)
    (continuous_contourErrorAt ha hab σ T)
  calc
    _  ≤  ∑ q∈Finset.Icc 1 P,∑ χ : DirichletCharacter ℂ q,
        (χ.conductor:ℝ)/q.totient *
          bandEnergy (contourErrorAt a b σ T χ.conductor χ.primitiveCharacter) ((P:ℝ)/((q:ℝ)*Y)) := by
      apply sum_le_sum
      intro q hq
      let _ : NeZero q := ⟨(show 0<q from (Finset.mem_Icc.mp hq).1).ne'⟩
      rw [contourErrorEnergy,dite_eq_left (NeZero.ne q),hR q (Finset.mem_Icc.mp hq).1]
      exact unit_contour_error_energy_le ha hab σ T _
    _  ≤  (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*
        (∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (contourErrorAt a b σ T r χ) ((P:ℝ)/((r:ℝ)*Y))) := hmajor
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro r hr
      rw [hR r (Finset.mem_Icc.mp hr).1]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem chosen_contour_lifted_eventually {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : ℝ) (P X a b : ℕ),
      0<H → H ≤ (n:ℝ)^(1/2:ℝ) → 1 ≤ P → (P:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
      (n:ℝ)/(Real.log n)^100 ≤ (X:ℝ) → (X:ℝ) ≤ n →
      X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
      ∃ (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
        (∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r,
          σ r χ∈Set.Ioo (1/2+1/400) (1/2+2/400) ∧
          T r χ∈Set.Icc ((2*(X:ℝ))^8) ((2*(X:ℝ))^8+1)) ∧
        (∑ q∈Finset.Icc 1 P,contourErrorEnergy a b (H/((q:ℝ)*(n:ℝ))) σ T q)  ≤
          ε*(X:ℝ)/(1+Real.log n)^m := by
  obtain ⟨C,hC,hBound⟩ := primitive_chosen_contour_energy
  have hLarge := ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8:ℝ)
  have hSmall := high_log_power_saving_eventually (8+m) hε (show 0<4*C by positivity)
  filter_upwards [eventually_ge_atTop (2:ℕ),hLarge,hSmall,power_scale_X_eventually] with n hn hLarge hSmall hXpow
  intro H P X a b hH hH' hP hPn hX hXn ha hab hb
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith only [hnR]
  have hn0 := zero_lt_one.trans_le hn1
  have hX0 : 0<(X:ℝ) := (Real.rpow_pos_of_pos hn0 _).trans_le (hXpow X hX)
  have ha0 : (0:ℝ)<a := hX0.trans_le (Nat.cast_le.mpr ha)
  have habR : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hPn' : (P:ℝ) ≤ n := hPn.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num))
  obtain ⟨σ,T,hST,hSum⟩ := hBound n H P X a b hnR hLarge hH.le hH' hPn (hXpow X hX) hXn ha hab hb
  refine ⟨σ,T,hST,?_⟩
  let L := 1+Real.log (n:ℝ)
  let V := ∑ r∈Finset.Icc 1 P,∑ χ∈(univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    bandEnergy (contourErrorAt a b σ T r χ) (H/((r:ℝ)*(n:ℝ)))
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bandEnergy_nonneg ..
  have hL : 0<L := by unfold L; linarith only [Real.log_nonneg hn1]
  calc
    _  ≤  (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P)*V :=
      lifted_contour_error_energy_le hn0 ha0 habR hH P hP σ T
    _  ≤  (4*L^2)*V := mul_le_mul_of_nonneg_right (lift_weight_le_log hnR hP hPn') hV
    _  ≤  (4*L^2)*(C*(X:ℝ)*L^6*(n:ℝ)^(-(1/10:ℝ))) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _  ≤  (4*L^2)*(C*(X:ℝ)*L^6*(n:ℝ)^(-1/2000:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity)) (by positivity)
    _  ≤  _ := by
      change _  ≤  ε*(X:ℝ)/L^m
      apply (le_div_iff₀ (pow_pos hL _)).2
      have h := mul_le_mul_of_nonneg_right hSmall hX0.le
      change (4*C)*L^(8+m)*(n:ℝ)^(-1/2000:ℝ)*(X:ℝ) ≤ _ at h
      rw [pow_add] at h
      convert h using 1 <;> ring

end GoldbachOuterMellin
end

section

namespace GoldbachOuterGeometry

open MeasureTheory Finset Set
open scoped BigOperators Interval Topology Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def cap (n U H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1≤q ∧ q≤U ∧ a≤q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q|≤(H:ℝ)/((q:ℝ)*(n:ℝ))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Indices of reduced fractions in the closed unit interval. The two endpoints are both
present when the denominator is one. -/
def centers (U : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 U) ×ˢ (Finset.range (U+1))).filter
    (fun i => i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mem_centers {U : ℕ} {i : ℕ × ℕ} :
    i ∈ centers U ↔ 1 ≤ i.1 ∧ i.1 ≤ U ∧ i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1 := by
  simp only [centers, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, _⟩, h₃, h₄⟩
    exact ⟨h₁,h₂,h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨⟨h₁,h₂⟩, by omega⟩,h₃,h₄⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem centers_mono {Q U : ℕ} (h : Q ≤ U) : centers Q ⊆ centers U := by
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_centers.mp hi
  exact mem_centers.mpr ⟨h₁,h₂.trans h,h₃,h₄⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def radius (n H q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * (n : ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def center (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def arc (n H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ radius n H i.1}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem measurable_arc (n H : ℕ) (i : ℕ × ℕ) : MeasurableSet (arc n H i) := by
  unfold arc
  exact measurableSet_le (show Continuous (fun t : ℝ => |t - center i|) by fun_prop).measurable
    measurable_const

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem arc_eq_Icc (n H : ℕ) (i : ℕ × ℕ) :
    arc n H i = Set.Icc (center i - radius n H i.1) (center i + radius n H i.1) := by
  ext t
  change |t - center i| ≤ radius n H i.1 ↔ _
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mem_cap {n U H : ℕ} {t : ℝ} :
    t ∈ cap n U H ↔ ∃ i ∈ centers U, t ∈ arc n H i := by
  constructor
  · rintro ⟨q,a,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨(q,a),mem_centers.mpr ⟨h₁,h₂,h₃,h₄⟩,h₅⟩
  · rintro ⟨⟨q,a⟩,hi,ht⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_centers.mp hi
    exact ⟨q,a,h₁,h₂,h₃,h₄,ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem measurable_cap (n U H : ℕ) : MeasurableSet (cap n U H) := by
  have h : cap n U H = ⋃ i ∈ centers U, arc n H i := by
    ext t
    rw [mem_cap]
    simp only [Set.mem_iUnion]
    constructor <;> rintro ⟨i,hi,ht⟩ <;> exact ⟨i,hi,ht⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurable_arc n H i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem arc_mono {n R H : ℕ} (h : R ≤ H) (i : ℕ × ℕ) : arc n R i ⊆ arc n H i := by
  intro t ht
  change |t - center i| ≤ radius n R i.1 at ht
  change |t - center i| ≤ radius n H i.1
  exact ht.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem cap_mono {n Q U R H : ℕ} (hQ : Q ≤ U) (hH : R ≤ H) :
    cap n Q R ⊆ cap n U H := by
  intro t ht
  obtain ⟨i,hi,hit⟩ := mem_cap.mp ht
  exact mem_cap.mpr ⟨i,centers_mono hQ hi,arc_mono hH i hit⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem common_arc_unique {n U H : ℕ} (hbudget : 2 * H * U < n)
    {i j : ℕ × ℕ} (hi : i ∈ centers U) (hj : j ∈ centers U) {t : ℝ}
    (hti : t ∈ arc n H i) (htj : t ∈ arc n H j) : i = j := by
  obtain ⟨hi₁,hi₂,_,hi₄⟩ := mem_centers.mp hi
  obtain ⟨hj₁,hj₂,_,hj₄⟩ := mem_centers.mp hj
  obtain ⟨h₁,h₂⟩ := reduced_centers_eq_of_common_point
    hbudget hi₁ hj₁ hi₂ hj₂ hi₄ hj₄ hti htj
  exact Prod.ext h₁ h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- A wide arc clipped to the unit interval, with its narrow interval removed when appropriate. -/
noncomputable def cell (n Q H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (arc n H i \ (if i.1 ≤ Q then arc n Q i else ∅)) ∩ Set.Ioc 0 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem measurable_cell (n Q H : ℕ) (i : ℕ × ℕ) : MeasurableSet (cell n Q H i) := by
  unfold cell
  apply MeasurableSet.inter _ measurableSet_Ioc
  apply (measurable_arc n H i).diff
  split
  · exact measurable_arc n Q i
  · exact MeasurableSet.empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem cell_disjoint {n Q U H : ℕ} (hbudget : 2 * H * U < n) :
    (↑(centers U) : Set (ℕ × ℕ)).PairwiseDisjoint (cell n Q H) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  exact hij (common_arc_unique hbudget hi hj hti.1.1 htj.1.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem radius_nonnegative (n H q : ℕ) : 0 ≤ radius n H q := by
  unfold radius
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem continuous_translate {E : Type*} [TopologicalSpace E]
    {G : ℝ → E} (hG : Continuous G) (c : ℝ) : Continuous (fun t => G (t - c)) :=
  hG.comp (continuous_id.sub continuous_const)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem arc_integral (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E) :
    (∫ t in arc n H i, G (t - center i)) =
      ∫ t in (-(radius n H i.1))..(radius n H i.1), G t := by
  have hr := radius_nonnegative n H i.1
  rw [arc_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] :
      center i - radius n H i.1 ≤ center i + radius n H i.1),
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem clipped_arc_integral_closed (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E) :
    (∫ t in arc n H i ∩ Ioc 0 1, G (t - center i)) =
      ∫ t in arc n H i ∩ Icc 0 1, G (t - center i) := by
  apply setIntegral_congr_set
  have h : Ioc (0 : ℝ) 1 =ᵐ[volume] Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
  filter_upwards [h] with t ht
  simp only [mem_inter_iff, ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem clipped_arc_integral_of_interior (n H : ℕ) (i : ℕ × ℕ) (G : ℝ → E)
    (hleft : radius n H i.1 ≤ center i) (hright : center i + radius n H i.1 ≤ 1) :
    (∫ t in arc n H i ∩ Ioc 0 1, G (t - center i)) =
      ∫ t in (-(radius n H i.1))..(radius n H i.1), G t := by
  rw [clipped_arc_integral_closed, inter_eq_left.mpr, arc_integral]
  rw [arc_eq_Icc]
  exact Icc_subset_Icc (sub_nonneg.mpr hleft) hright

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem clipped_arc_integral_zero (n H : ℕ) (G : ℝ → E)
    (hr : radius n H 1 ≤ 1) :
    (∫ t in arc n H (1, 0) ∩ Ioc 0 1, G (t - center (1, 0))) =
      ∫ t in (0 : ℝ)..(radius n H 1), G t := by
  have hnonneg := radius_nonnegative n H 1
  rw [clipped_arc_integral_closed, arc_eq_Icc]
  simp only [show center (1, 0) = 0 by norm_num [center], zero_sub, zero_add, sub_zero]
  rw [Icc_inter_Icc, sup_eq_right.mpr (neg_nonpos.mpr hnonneg), inf_eq_left.mpr hr,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hnonneg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem radius_one_le {n H : ℕ} (hH : H ≤ n) : radius n H 1 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radius]
  · simpa [radius] using (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      (show (H : ℝ) ≤ n by exact_mod_cast hH)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem annulus_eq_difference {n U A B : ℕ} (hAB : A ≤ B) (hsep : 2 * B * U < n) :
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
      radius n A q < |t-center (q,a)| ∧ |t-center (q,a)| ≤ radius n B q} =
      cap n U B \ cap n U A := by
  ext t
  constructor
  · rintro ⟨q,a,hq,hqU,ha,hqa,hi,ho⟩
    have hmem : (q,a) ∈ centers U := mem_centers.mpr ⟨hq,hqU,ha,hqa⟩
    refine ⟨mem_cap.mpr ⟨(q,a),hmem,ho⟩,?_⟩
    intro h
    obtain ⟨j,hj,htj⟩ := mem_cap.mp h
    have hh := common_arc_unique hsep hmem hj ho (arc_mono hAB j htj)
    subst j
    exact (not_le_of_gt hi) htj
  · rintro ⟨hwide,hnarrow⟩
    obtain ⟨⟨q,a⟩,hi,ho⟩ := mem_cap.mp hwide
    obtain ⟨hq,hqU,ha,hqa⟩ := mem_centers.mp hi
    refine ⟨q,a,hq,hqU,ha,hqa,lt_of_not_ge ?_,ho⟩
    exact fun ht => hnarrow (mem_cap.mpr ⟨(q,a),hi,ht⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem integrate_annulus {n U A B : ℕ} (hUA : U ≤ A) (hAB : A ≤ B) (hsep : 2 * B * U < n)
    (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (cap n U B \ cap n U A).indicator F t) =
      ∑ i ∈ centers U, ∫ t in cell n A B i, F t := by
  have hCells : (⋃ i ∈ centers U, cell n A B i) = (cap n U B \ cap n U A) ∩ Set.Ioc 0 1 := by
    rw [← annulus_eq_difference hAB hsep]
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q,a⟩,hi,ht,hunit⟩
      obtain ⟨hq,hqU,ha,hqa⟩ := mem_centers.mp hi
      have hiA : q ≤ A := hqU.trans hUA
      have htn : ¬ |t-center (q,a)| ≤ radius n A q := by
        have hnot := ht.2
        rw [ite_eq_left hiA] at hnot
        exact hnot
      exact ⟨⟨q,a,hq,hqU,ha,hqa,lt_of_not_ge htn,ht.1⟩,hunit⟩
    · rintro ⟨⟨q,a,hq,hqU,ha,hqa,hi,ho⟩,hunit⟩
      have hiA : q ≤ A := hqU.trans hUA
      refine ⟨(q,a),mem_centers.mpr ⟨hq,hqU,ha,hqa⟩,⟨ho,?_⟩,hunit⟩
      rw [ite_eq_left hiA]
      exact not_le_of_gt hi
  have hm := (measurable_cap n U B).diff (measurable_cap n U A)
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume := (hF.intervalIntegrable 0 1).1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), setIntegral_indicator hm,
    Set.inter_comm (Set.Ioc (0:ℝ) 1), ← hCells]
  exact integral_biUnion_finset (centers U) (fun i _ => measurable_cell _ _ _ i)
    (cell_disjoint hsep) (fun i _ => hint.mono_set Set.inter_subset_right)


end
end GoldbachOuterGeometry
end

section

namespace GoldbachOuterGeometry

open MeasureTheory Finset Set
open scoped Interval Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def angularAnnulus (r R : ℝ) : Set ℝ :=
  Set.Icc (-R) R \ Set.Icc (-r) r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem angularAnnulus_integral {r R : ℝ} (hr : 0≤r) (hR : r≤R)
    (G : ℝ → ℂ) (hG : Continuous G) :
    (∫ β in angularAnnulus r R, G β) =
      (∫ β in -R..R,G β) - ∫ β in -r..r,G β := by
  have h₀ : -r≤r := by linarith
  have h₁ : -R≤R := by linarith
  rw [angularAnnulus,
    setIntegral_sdiff measurableSet_Icc hG.integrableOn_Icc
      (Set.Icc_subset_Icc (neg_le_neg hR) hR),
    intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₀,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signedUnitReindex {q : ℕ} [NeZero q] (F : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F a) =
    ∑ a : (ZMod q)ˣ,F (a:ZMod q).val := by
  symm
  apply Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a:ZMod q).val)
  · intro a _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (a : ZMod q)), ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ h
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) h
  · intro a ha
    obtain ⟨hR,hCop⟩ := mem_filter.mp ha
    let h : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hCop
    exact ⟨h.unit,Finset.mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (mem_range.mp hR)]⟩
  · intro a _
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem periodicAnnular_q1 (n A B : ℕ) (hA : 1≤A) (hAB : A≤B)
    (hBn : B≤n) (F : ℝ → ℂ) (hF : Continuous F) (hP : Function.Periodic F 1) :
    (∑ a ∈ (Finset.range (1+1)).filter (fun a => a.Coprime 1),
      ∫ t in cell n A B (1,a), F t) =
    ∑ a ∈ (Finset.range 1).filter (fun a => a.Coprime 1),
      ∫ β in angularAnnulus (radius n A 1) (radius n B 1), F ((a:ℝ)/1+β) := by
  have hS : (Finset.range (1+1)).filter (fun a => a.Coprime 1) = {0,1} := by decide
  have hRng : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
  have h0 (t : ℝ) : F (t-center (1,0)) = F t := by simp [center]
  have h1 (t : ℝ) : F (t-center (1,1)) = F t := by
    have h := hP (t-1)
    rw [sub_add_cancel] at h
    simpa [center] using h.symm
  rw [hS,hRng,sum_insert (by decide),sum_singleton,sum_singleton]
  have hK := cell_integral_endpoints (n:=n) hAB hBn F hF
  simp only [h0,h1,ite_eq_left hA] at hK
  have hR : radius n A 1 ≤ radius n B 1 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hAB) (by positivity)
  simpa only [Nat.cast_zero,Nat.cast_one,zero_div,zero_add,
    angularAnnulus_integral (radius_nonnegative ..) hR F hF] using hK

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem periodicAnnular_qgt1 {n A B q : ℕ} (hq : 2≤q) (hA : q≤A)
    (hAB : A≤B) (hBn : B≤n) (F : ℝ → ℂ) (hF : Continuous F) :
    (∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      ∫ t in cell n A B (q,a), F t) =
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∫ β in angularAnnulus (radius n A q) (radius n B q), F ((a:ℝ)/q+β) := by
  have hR : radius n A q ≤ radius n B q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hAB) (by positivity)
  have hS : (Finset.range (q+1)).filter (fun a => a.Coprime q) =
      (Finset.range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨ha,ha'⟩
      exact ⟨lt_of_le_of_ne ha (fun e => (by omega : q≠1)
        (by simpa [e,Nat.Coprime] using ha')),ha'⟩
    · exact fun h => ⟨h.1.le,h.2⟩
  rw [hS]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨haq,hac⟩ := mem_filter.mp ha
  let G (β : ℝ) := F ((a:ℝ)/q+β)
  have hG : Continuous G := hF.comp (continuous_const.add continuous_id)
  have he (t : ℝ) : G (t-center (q,a)) = F t := by
    change F ((a:ℝ)/q+(t-(a:ℝ)/q))=F t
    congr 1
    ring
  have hk := cell_integral_interior hAB hBn hq (Finset.mem_range.mp haq).le hac G hG
  change _ = ∫ β in angularAnnulus (radius n A q) (radius n B q), G β
  simpa only [he,ite_eq_left hA, angularAnnulus_integral (radius_nonnegative ..) hR G hG] using hk

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem periodicAnnular_unit_centers {n U A B : ℕ} (hU : 1≤U) (hUA : U≤A)
    (hAB : A≤B) (hsep : 2*B*U<n)
    (F : ℝ → ℂ) (hF : Continuous F) (hP : Function.Periodic F 1) :
    (∫ t in (0:ℝ)..1,(cap n U B \ cap n U A).indicator F t) =
      ∑ q ∈ Finset.Icc 1 U, if hz : q=0 then 0 else
        letI : NeZero q := ⟨hz⟩
        ∑ a : (ZMod q)ˣ, ∫ β in angularAnnulus (radius n A q) (radius n B q),
          F (((a:ZMod q).val:ℝ)/q+β) := by
  have hBn : B≤n := by
    have h := (Nat.le_mul_of_pos_right (2*B) hU).trans hsep.le
    omega
  rw [integrate_annulus hUA hAB hsep F hF,sum_centers_eq]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₀,hqU⟩ := Finset.mem_Icc.mp hq
  haveI : NeZero q := ⟨by omega⟩
  rw [dite_eq_right (NeZero.ne q)]
  let row (a : ℕ) := ∫ β in angularAnnulus (radius n A q) (radius n B q), F ((a:ℝ)/q+β)
  change _ = ∑ a : (ZMod q)ˣ,row (a:ZMod q).val
  rw [← signedUnitReindex row]
  dsimp only [row]
  rcases eq_or_lt_of_le hq₀ with h|h
  · subst q
    exact periodicAnnular_q1 n A B (hU.trans hUA) hAB hBn F hF hP
  · exact periodicAnnular_qgt1 h (hqU.trans hUA) hAB hBn F hF

end
end GoldbachOuterGeometry

end

section

open MeasureTheory Finset Set Filter
open scoped BigOperators

namespace GoldbachOuterGeometry
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem norm_sq_difference_le (z w : ℂ) {δ : ℝ} (hδ : 0<δ) :
    ‖z^2-w^2‖ ≤ δ*‖z‖^2+(1+δ⁻¹)*‖z-w‖^2 := by
  let a := ‖z‖
  let b := ‖z-w‖
  have hYoung : 2*a*b≤δ*a^2+b^2/δ := by
    apply le_of_mul_le_mul_left _ hδ
    have he : δ*(δ*a^2+b^2/δ) = δ^2*a^2+b^2 := by
      field_simp [hδ.ne'] <;> ring
    rw [he]
    nlinarith only [sq_nonneg (δ*a-b)]
  rw [show z^2-w^2= (2:ℂ)*z*(z-w)-(z-w)^2 by ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_pow]
  norm_num
  change 2*a*b+b^2≤δ*a^2+(1+δ⁻¹)*b^2
  calc
    _ ≤ (δ*a^2+b^2/δ)+b^2 := by linarith only [hYoung]
    _ = _ := by simp only [div_eq_mul_inv]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def labeledEnergy {ι : Type*} (S : Finset ι) (A : ι → Set ℝ)
    (F : ι → ℝ → ℂ) : ℝ :=
  ∑ i ∈ S,∫ β in A i,‖F i β‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def labeledSigned {ι : Type*} (S : Finset ι) (A : ι → Set ℝ)
    (F E : ι → ℝ → ℂ) : ℂ :=
  ∑ i ∈ S,∫ β in A i, (F i β)^2*E i β

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeled_signed_energy_transfer {ι : Type*} (S : Finset ι) (A : ι → Set ℝ)
    (F M E : ι → ℝ → ℂ) {δ : ℝ} (hδ : 0<δ)
    (hAm : ∀ i∈S, MeasurableSet (A i))
    (hA : ∀ i∈S, ∃ l r : ℝ, A i ⊆ Set.Icc l r)
    (hF : ∀ i∈S, Continuous (F i)) (hM : ∀ i∈S, Continuous (M i))
    (hE : ∀ i∈S, Continuous (E i)) (hEb : ∀ i∈S, ∀ β∈A i, ‖E i β‖≤1) :
    ‖labeledSigned S A F E-labeledSigned S A M E‖ ≤
      δ*labeledEnergy S A F + (1+δ⁻¹)*labeledEnergy S A (fun i β => F i β-M i β) := by
  unfold labeledSigned labeledEnergy
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hI : ∀ (i) (_ : i∈S) {D : ℝ → ℂ}, Continuous D → IntegrableOn D (A i) := by
    intro i hi D hD
    obtain ⟨l,r,h⟩ := hA i hi
    exact hD.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set h
  have hIR : ∀ (i) (_ : i∈S) {D : ℝ → ℝ}, Continuous D → IntegrableOn D (A i) := by
    intro i hi D hD
    obtain ⟨l,r,h⟩ := hA i hi
    exact hD.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set h
  have hRow (i : ι) (hi : i ∈ S) :
      ‖(∫ β in A i,(F i β)^2*E i β)-(∫ β in A i,(M i β)^2*E i β)‖ ≤
        δ*(∫ β in A i,‖F i β‖^2)+(1+δ⁻¹)*(∫ β in A i,‖F i β-M i β‖^2) := by
    let P (β : ℝ) := (F i β)^2*E i β
    let Q (β : ℝ) := (M i β)^2*E i β
    let R (β : ℝ) := δ*‖F i β‖^2+(1+δ⁻¹)*‖F i β-M i β‖^2
    have hP : Continuous P := ((hF i hi).pow 2).mul (hE i hi)
    have hQ : Continuous Q := ((hM i hi).pow 2).mul (hE i hi)
    have hD : Continuous (fun β => F i β-M i β) := (hF i hi).sub (hM i hi)
    have hRa : IntegrableOn (fun β => δ*‖F i β‖^2) (A i) :=
      hIR i hi (((hF i hi).norm.pow 2).const_mul _)
    have hRb : IntegrableOn (fun β => (1+δ⁻¹)*‖F i β-M i β‖^2) (A i) :=
      hIR i hi ((hD.norm.pow 2).const_mul _)
    have hm (β : ℝ) (hβ : β ∈ A i) : ‖P β-Q β‖ ≤ R β := by
      change ‖F i β^2*E i β-M i β^2*E i β‖ ≤ _
      rw [←sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hEb i hi β hβ)).trans
        (norm_sq_difference_le (F i β) (M i β) hδ)
    change ‖(∫ β in A i,P β)-(∫ β in A i,Q β)‖ ≤ _
    rw [←integral_sub (hI i hi hP) (hI i hi hQ)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (hIR i hi (hP.sub hQ).norm) (hRa.add hRb)
      (hAm i hi) hm).trans_eq ?_
    change (∫ β in A i, δ*‖F i β‖^2+(1+δ⁻¹)*‖F i β-M i β‖^2) = _
    rw [integral_add hRa hRb,integral_const_mul,integral_const_mul]
  refine (Finset.sum_le_sum hRow).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]

end
end GoldbachOuterGeometry

end

section

namespace GoldbachOuterGeometry

open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem labeledEnergy_integrableOn {ι : Type*} (S : Finset ι) (A : ι→Set ℝ)
    (hA : ∀ i∈S,∃ l r : ℝ,A i⊆Set.Icc l r)
    {i : ι} (hi : i∈S) {F : ℝ→ℝ} (hF : Continuous F) :
    IntegrableOn F (A i) := by
  obtain ⟨l,r,h⟩ := hA i hi
  exact hF.integrableOn_Icc.mono_set h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem norm_sum_sq_le {ι : Type*} (S : Finset ι) (f : ι→ℂ) :
    ‖∑ j∈S,f j‖^2≤(S.card:ℝ)*∑ j∈S,‖f j‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans (sq_sum_le_card_mul_sum_sq ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeledEnergy_finsetSum_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (A : ι→Set ℝ) (F : κ→ι→ℝ→ℂ)
    (hA : ∀ i∈S,∃ l r : ℝ,A i⊆Set.Icc l r)
    (hF : ∀ j∈T,∀ i∈S,Continuous (F j i)) :
    labeledEnergy S A (fun i β => ∑ j∈T,F j i β) ≤
      (T.card:ℝ)*∑ j∈T,labeledEnergy S A (F j) := by
  unfold labeledEnergy
  rw [sum_comm (s:=T) (t:=S),Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hIC (j : κ) (hj : j∈T) : IntegrableOn (fun β => ‖F j i β‖^2) (A i) :=
    labeledEnergy_integrableOn S A hA hi ((hF j hj i hi).norm.pow 2)
  have hD : IntegrableOn (fun β => ‖∑ j∈T,F j i β‖^2) (A i) :=
    labeledEnergy_integrableOn S A hA hi ((continuous_finsetSum _ (fun j hj => hF j hj i hi)).norm.pow 2)
  have hE : IntegrableOn (fun β => (T.card:ℝ)*∑ j∈T,‖F j i β‖^2) (A i) :=
    (integrable_finsetSum _ hIC).const_mul _
  refine (integral_mono hD hE (fun β => norm_sum_sq_le T (fun j => F j i β))).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum T hIC]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeledEnergy_add_le {ι : Type*} (S : Finset ι) (A : ι→Set ℝ) (F G : ι→ℝ→ℂ)
    (hA : ∀ i∈S,∃ l r : ℝ,A i⊆Set.Icc l r)
    (hF : ∀ i∈S,Continuous (F i)) (hG : ∀ i∈S,Continuous (G i)) :
    labeledEnergy S A (fun i β => F i β+G i β) ≤
      2*(labeledEnergy S A F+labeledEnergy S A G) := by
  unfold labeledEnergy
  rw [←sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hP : IntegrableOn (fun β => ‖F i β‖^2) (A i) :=
    labeledEnergy_integrableOn S A hA hi ((hF i hi).norm.pow 2)
  have hQ : IntegrableOn (fun β => ‖G i β‖^2) (A i) :=
    labeledEnergy_integrableOn S A hA hi ((hG i hi).norm.pow 2)
  have hS : IntegrableOn (fun β => ‖F i β+G i β‖^2) (A i) :=
    labeledEnergy_integrableOn S A hA hi (((hF i hi).add (hG i hi)).norm.pow 2)
  refine (integral_mono hS ((hP.add hQ).const_mul 2) (fun β => ?_)).trans_eq ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
    change (‖F i β‖+‖G i β‖)^2≤2*(‖F i β‖^2+‖G i β‖^2)
    nlinarith only [sq_nonneg (‖F i β‖-‖G i β‖)]
  · rw [integral_const_mul]
    change 2*(∫ β in A i,‖F i β‖^2+‖G i β‖^2)=_
    rw [integral_add hP hQ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeledEnergy_mono_set {ι : Type*} (S : Finset ι) (A B : ι→Set ℝ) (F : ι→ℝ→ℂ)
    (hB : ∀ i∈S,∃ l r : ℝ,B i⊆Set.Icc l r)
    (hAB : ∀ i∈S,A i⊆B i)
    (hF : ∀ i∈S,Continuous (F i)) :
    labeledEnergy S A F ≤ labeledEnergy S B F := by
  unfold labeledEnergy
  apply sum_le_sum
  intro i hi
  exact setIntegral_mono_set
    (labeledEnergy_integrableOn S B hB hi ((hF i hi).norm.pow 2))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (hAB i hi))

end
end GoldbachOuterGeometry

end

section

namespace GoldbachOuterSkirt

open ArithmeticFunction Finset Complex GoldbachTwistedMellin GoldbachSmoothing DirichletCharacter
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mangoldt_nonunit_mass {q N : ℕ} [NeZero q] (I : Finset ℕ)
    (hI : ∀ k ∈ I,k≤N) :
    (∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),vonMangoldt k) ≤
      (Nat.log 2 N:ℝ)*Real.log q := by
  let U := I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q))
  let S := U.filter IsPrimePow
  let j (k : ℕ) : ℕ := if h : IsPrimePow k then
    ((isPrimePow_nat_iff_bounded_log_minFac k).1 h).choose else 0
  let p (k : ℕ) := k.minFac
  let mapK (k : ℕ) := (p k,j k)
  let W (r : ℕ × ℕ) := Real.log (r.1:ℝ)
  have hData (k : ℕ) (hk : k∈S) : j k≤Nat.log 2 k ∧ 0<j k ∧ k=(p k)^(j k) := by
    have hpow := (mem_filter.mp hk).2
    simpa only [p,j,dite_eq_left hpow] using
      ((isPrimePow_nat_iff_bounded_log_minFac k).1 hpow).choose_spec
  have hP (k : ℕ) (hk : k∈S) : (p k).Prime := by
    have hp := (mem_filter.mp hk).2
    exact Nat.minFac_prime (by
      intro h
      subst k
      exact (not_isPrimePow_one : ¬IsPrimePow (1:ℕ)) hp)
  have hinj : Set.InjOn mapK S := by
    intro k hk l hl h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change p k=p l at h1
    change j k=j l at h2
    rw [(hData k hk).2.2,(hData l hl).2.2,h1,h2]
  have hS : S.image mapK ⊆ q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N) := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have h0 := mem_filter.mp (mem_filter.mp hk).1
    have hp := hP k hk
    have hj := hData k hk
    have hdiv : p k ∣ q := by
      by_contra hd
      have hc : k.Coprime q := by rw [hj.2.2]; exact (hp.coprime_pow_of_not_dvd hd).symm
      exact h0.2 ((ZMod.isUnit_iff_coprime k q).2 hc)
    exact mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv,NeZero.ne q⟩,
      Finset.mem_Icc.mpr ⟨hj.2.1,hj.1.trans (Nat.log_mono_right (hI k h0.1))⟩⟩
  have hq : (∑ r ∈ q.primeFactors, Real.log (r:ℝ)) ≤ Real.log (q:ℝ) := by
    rw [← Real.log_prod (fun r hr => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero)]
    apply Real.log_le_log (Finset.prod_pos fun r hr => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  calc
    (∑ k ∈ U,vonMangoldt k) = ∑ k ∈ S,W (mapK k) := by
      unfold S
      conv_rhs => rw [Finset.sum_filter]
      exact sum_congr rfl (fun k _ => by
        by_cases h : IsPrimePow k <;> simp [vonMangoldt_apply,h,W,mapK,p])
    _ = ∑ r ∈ S.image mapK,W r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N),W r :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun r hr _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_product.mp hr).1).pos)
    _ = (Nat.log 2 N:ℝ)*∑ r ∈ q.primeFactors,Real.log (r:ℝ) := by
      rw [Finset.sum_product]
      simp only [W,Finset.sum_const,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def outerMangoldtBlock (I : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ I,(vonMangoldt k:ℂ)*DeepThreeQuarters.geometricPhase ((k:ℝ)*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def primitiveTwistedBlock (I : Finset ℕ) (d : ℕ) (χ : DirichletCharacter ℂ d) (β : ℝ) : ℂ :=
  ∑ k ∈ I,twistedCoefficient χ k * phase (2*Real.pi*β) k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem twisted_lift_error {q N : ℕ} [NeZero q] (I : Finset ℕ)
    (hI : ∀ k ∈ I,k≤N) (χ : DirichletCharacter ℂ q) (β : ℝ) :
    ‖primitiveTwistedBlock I q χ β -
      primitiveTwistedBlock I χ.conductor χ.primitiveCharacter β‖ ≤
      (Nat.log 2 N:ℝ)*Real.log q := by
  unfold primitiveTwistedBlock
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ I,if IsUnit (k:ZMod q) then 0 else vonMangoldt k := by
      apply sum_le_sum
      intro k hk
      by_cases hu : IsUnit (k:ZMod q)
      · have hcop : Nat.Coprime k q := (ZMod.isUnit_iff_coprime k q).1 hu
        have hχ := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
        push_cast at hχ
        simp [twistedCoefficient,hu,hχ]
      · rw [ite_eq_right hu]
        have hn : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
        simp only [twistedCoefficient, Pi.mul_apply, MulChar.map_nonunit χ hu, zero_mul,
          zero_sub,norm_neg,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg hn]
        exact mul_le_of_le_one_left hn (χ.primitiveCharacter.norm_le_one _)
    _ = ∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),vonMangoldt k := by
      rw [sum_filter]
      exact sum_congr rfl (fun k _ => by split_ifs <;> simp_all)
    _ ≤ _ := mangoldt_nonunit_mass I hI

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mangoldtBlock_primitive_error {q N : ℕ} [NeZero q] (I : Finset ℕ)
    (hI : ∀ k∈I,k≤N) (a : ℕ) (β : ℝ) :
    ‖outerMangoldtBlock I ((a:ℝ)/q+β) -
      ∑ χ : DirichletCharacter ℂ q, additiveWeight (a:ZMod q) χ*
        primitiveTwistedBlock I χ.conductor χ.primitiveCharacter β‖ ≤
      (Real.sqrt q+1)*(Nat.log 2 N:ℝ)*Real.log q := by
  let w (k : ℕ) := (vonMangoldt k:ℂ)*phase (2*Real.pi*β) k
  let E := ∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),
    w k*ZMod.stdAddChar ((a:ZMod q)*(k:ZMod q))
  let F (χ : DirichletCharacter ℂ q) := primitiveTwistedBlock I q χ β
  let P (χ : DirichletCharacter ℂ q) := primitiveTwistedBlock I χ.conductor χ.primitiveCharacter β
  let u (χ : DirichletCharacter ℂ q) := additiveWeight (a:ZMod q) χ
  have hF (χ : DirichletCharacter ℂ q) : (∑ k ∈ I,w k*χ (k:ZMod q)) = F χ := by
    apply sum_congr rfl
    intro k _
    unfold w
    simp [F,primitiveTwistedBlock,twistedCoefficient]
    ring
  have hEq : outerMangoldtBlock I ((a:ℝ)/q+β) = (∑ χ : DirichletCharacter ℂ q,u χ*F χ)+E := by
    have hTr := sum_character_transfer I w (a:ZMod q)
    simp_rw [hF] at hTr
    convert hTr using 1
    apply sum_congr rfl
    intro k _
    unfold w
    rw [mul_assoc,rational_phase]
  have hE : ‖E‖≤(Nat.log 2 N:ℝ)*Real.log q := by
    refine (norm_sum_le _ _).trans ?_
    have hM := mangoldt_nonunit_mass (q:=q) I hI
    simpa only [w,norm_mul,norm_phase,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg] using hM
  rw [hEq]
  have he : (∑ χ : DirichletCharacter ℂ q,u χ*F χ)+E -
        (∑ χ : DirichletCharacter ℂ q,u χ*P χ) =
      (∑ χ : DirichletCharacter ℂ q,u χ*(F χ-P χ))+E := by
    simp only [mul_sub,sum_sub_distrib]
    abel
  change ‖(∑ χ : DirichletCharacter ℂ q,u χ*F χ)+E -
      (∑ χ : DirichletCharacter ℂ q,u χ*P χ)‖ ≤ _
  rw [he]
  have hM : 0≤(Nat.log 2 N:ℝ)*Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast NeZero.pos q))
  have hS : ‖∑ χ : DirichletCharacter ℂ q,u χ*(F χ-P χ)‖ ≤
      Real.sqrt q*((Nat.log 2 N:ℝ)*Real.log q) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q,‖u χ‖*((Nat.log 2 N:ℝ)*Real.log q) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (twisted_lift_error I hI χ β) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_norm_additiveWeight_le (a:ZMod q)) hM
  exact ((norm_add_le _ _).trans (add_le_add hS hE)).trans_eq (by ring)

end
end GoldbachOuterSkirt

end

section

namespace GoldbachOuterSkirt

open Finset MeasureTheory ArithmeticFunction
open scoped Interval BigOperators
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerMangoldtBlock_continuous (I : Finset ℕ) :
    Continuous (outerMangoldtBlock I) := by
  unfold outerMangoldtBlock DeepThreeQuarters.geometricPhase
  exact continuous_finsetSum _ fun k _ => by fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mangoldt_prefix_energy {n : ℕ} (hn : 1≤n) :
    (∫ t in (0:ℝ)..1,‖outerMangoldtBlock (Finset.range (n+1)) t‖^2) ≤
      (Real.log 4+4)*(n:ℝ)*Real.log n := by
  change (∫ t in (0:ℝ)..1,‖Qd.poly (n+1) (fun k => (vonMangoldt k:ℂ)) t‖^2) ≤ _
  rw [Qd.parseval]
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hL := Real.log_nonneg hnR
  have hbd (k : ℕ) (hk : k∈Finset.range (n+1)) : vonMangoldt k≤Real.log n := by
    by_cases h : k=0
    · simpa [h] using hL
    have hkN : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast hkN))
  have hs : (∑ k ∈ Finset.range (n+1), vonMangoldt k) = Chebyshev.psi (n:ℝ) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp [Chebyshev.psi]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1),Real.log n*vonMangoldt k := by
      apply sum_le_sum
      intro k hk
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,pow_two]
      exact mul_le_mul_of_nonneg_right (hbd k hk) vonMangoldt_nonneg
    _ = Real.log n*Chebyshev.psi (n:ℝ) := by rw [← Finset.mul_sum,hs]
    _ ≤ Real.log n*((Real.log 4+4)*(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (by positivity)) hL
    _ = _ := by ring

end
end GoldbachOuterSkirt

end

section

namespace GoldbachOuterWindow

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Descending disjoint integer blocks with overlapping linear tapers. -/
def dyadicSplit (A b : ℕ) : ℕ × Finset (ℕ × ℕ) :=
  if h : 3 ≤ A ∧ 2*A+1 < b then
    let a := (b+2)/2
    let p := dyadicSplit A a
    (p.1, insert (a,b) p.2)
  else (b, ∅)
termination_by b
decreasing_by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dyadicSplit_properties (A b : ℕ) (hA : 3 ≤ A) (hAb : A ≤ b) :
    let p := dyadicSplit A b
    A ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ 2*A+1 ∧
      (∀ i ∈ p.2, p.1 ≤ i.1 ∧ i.1+1 ≤ i.2 ∧ i.2+1 ≤ 2*i.1 ∧ i.2 ≤ b) ∧
      2^p.2.card ≤ b-2 ∧ (∑ i ∈ p.2,i.1) ≤ 2*b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [dyadicSplit]
    by_cases hb : 2*A+1 < b
    · have hstep : 3 ≤ A ∧ 2*A+1 < b := ⟨hA,hb⟩
      simp only [dif_pos hstep]
      let a := (b+2)/2
      let q := dyadicSplit A a
      have haa : A ≤ a := by dsimp [a]; omega
      have haq : a < b := by dsimp [a]; omega
      have hag : a+1 ≤ b ∧ b+1 ≤ 2*a := by dsimp [a]; omega
      have hq := ih a haq haa
      change A ≤ q.1 ∧ q.1 ≤ a ∧ q.1 ≤ 2*A+1 ∧
        (∀ i ∈ q.2,q.1 ≤ i.1 ∧ i.1+1 ≤ i.2 ∧ i.2+1 ≤ 2*i.1 ∧ i.2 ≤ a) ∧
          2^q.2.card ≤ a-2 ∧ (∑ i ∈ q.2,i.1) ≤ 2*a at hq
      obtain ⟨h₀,h₁,h₂,hI,hL,hS⟩ := hq
      have hn : (a,b) ∉ q.2 := fun h => (not_le_of_gt haq) (hI (a,b) h).2.2.2
      change A ≤ q.1 ∧ q.1 ≤ b ∧ q.1 ≤ 2*A+1 ∧
        (∀ i ∈ insert (a,b) q.2,q.1 ≤ i.1 ∧ i.1+1 ≤ i.2 ∧ i.2+1 ≤ 2*i.1 ∧ i.2 ≤ b) ∧
          2^(insert (a,b) q.2).card ≤ b-2 ∧ (∑ i ∈ insert (a,b) q.2,i.1) ≤ 2*b
      refine ⟨h₀,h₁.trans haq.le,h₂,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with he|hi
        · subst i
          exact ⟨h₁,hag.1,hag.2,le_rfl⟩
        · have hh := hI i hi
          exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.trans haq.le⟩
      · rw [card_insert_of_notMem hn,pow_succ]
        dsimp [a] at hL
        omega
      · rw [sum_insert hn]
        dsimp [a] at hS ⊢
        omega
    · have hstep : ¬(3 ≤ A ∧ 2*A+1 < b) := fun h => hb h.2
      simp only [dif_neg hstep]
      refine ⟨hAb,le_rfl,le_of_not_gt hb,?_,?_,?_⟩
      · intro i hi
        simpa only [Finset.notMem_empty] using hi
      · simp only [card_empty,pow_zero]; omega
      · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dyadicSplit_telescope {E : Type*} [AddCommMonoid E]
    (A b : ℕ) (hA : 3 ≤ A) (hAb : A ≤ b) (F : ℕ → ℕ → E)
    (hdiag : ∀ a, F a a=0)
    (hadd : ∀ {a m c}, A ≤ a → a < m → m < c → F a m+F m c=F a c) :
    ∑ i ∈ (dyadicSplit A b).2,F i.1 i.2 = F (dyadicSplit A b).1 b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [dyadicSplit]
    by_cases hb : 2*A+1 < b
    · simp only [dif_pos (show 3 ≤ A ∧ 2*A+1 < b from ⟨hA,hb⟩)]
      let a := (b+2)/2
      let p := dyadicSplit A a
      have hAa : A ≤ a := by dsimp [a]; omega
      have hab : a < b := by dsimp [a]; omega
      have hp := dyadicSplit_properties A a hA hAa
      change ∑ i ∈ insert (a,b) p.2,F i.1 i.2 = F p.1 b
      have hn : (a,b) ∉ p.2 := fun h => (not_le_of_gt hab) (hp.2.2.2.1 (a,b) h).2.2.2
      rw [sum_insert hn,ih a hab hAa]
      rcases eq_or_lt_of_le hp.2.1 with he|hle
      · rw [he,hdiag,add_zero]
      · rw [add_comm]
        exact hadd hp.1 hle hab
    · simp [dif_neg (show ¬(3 ≤ A ∧ 2*A+1 < b) from fun h => hb h.2),hdiag]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dyadicSplit_start_lt {A b : ℕ} (hA : 3 ≤ A) (hb : 2*A+1 < b) :
    (dyadicSplit A b).1 < b := by
  rw [dyadicSplit,dif_pos (show 3 ≤ A ∧ 2*A+1 < b from ⟨hA,hb⟩)]
  let a := (b+2)/2
  have hAa : A ≤ a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a]; omega
  exact (dyadicSplit_properties A a hA hAa).2.1.trans_lt hab

end GoldbachOuterWindow

end

section

namespace GoldbachOuterGeometry

open Finset Filter MeasureTheory GoldbachOuterSkirt GoldbachTwistedMellin
open scoped Interval ComplexConjugate Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
abbrev ArcLabel (P : ℕ) := Σ i : Fin P,(ZMod (i.val+1))ˣ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
abbrev ArcLabel.level {P : ℕ} (i : ArcLabel P) : ℕ := i.1.val+1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def ArcLabel.center {P : ℕ} (i : ArcLabel P) : ℝ :=
  (((i.2:ZMod i.level).val:ℝ)/(i.level:ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem label_level_bounds {P : ℕ} (i : ArcLabel P) :
    1 ≤ i.level ∧ i.level ≤ P := ⟨Nat.succ_pos _,i.1.isLt⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem label_level_neZero {P : ℕ} (i : ArcLabel P) : NeZero i.level :=
  ⟨by have h := (label_level_bounds i).1; omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def unitLevelSum {E : Type*} [AddCommMonoid E]
    (q : ℕ) (F : (ZMod q)ˣ → E) : E :=
  if hq : q=0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ,F u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sum_arcLabels {P : ℕ} {E : Type*} [AddCommMonoid E]
    (F : (q : ℕ) → (ZMod q)ˣ → E) :
    (∑ i : ArcLabel P,F i.level i.2) =
      ∑ q∈Finset.Icc 1 P,unitLevelSum q (F q) := by
  classical
  let M (q : ℕ) := unitLevelSum q (F q)
  have hc : Finset.Icc 1 P=Finset.Ico 1 (P+1) := by ext q; simp [Finset.mem_Icc,Finset.mem_Ico]
  change (∑ i : ArcLabel P,F (i.1.val+1) i.2)=_
  rw [Fintype.sum_sigma]
  have he (i : Fin P) : (∑ u : (ZMod (i.val+1))ˣ, F (i.val+1) u)=M (i.val+1) := by
    simp [M,unitLevelSum]
  simp_rw [he]
  calc
    _ = ∑ k∈Finset.range P,M (k+1) := Fin.sum_univ_eq_sum_range (fun k => M (k+1)) P
    _ = _ := by
      change _ = ∑ q∈Finset.Icc 1 P,M q
      rw [hc,Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel,Nat.add_comm 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem unit_negative_phase {q : ℕ} [NeZero q] (n : ℕ) (a : (ZMod q)ˣ) (β : ℝ) :
    DeepThreeQuarters.geometricPhase (-(n:ℝ)*(((a:ZMod q).val:ℝ)/q+β)) =
      DeepThreeQuarters.geometricPhase (-(n:ℝ)*β)*ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q)) := by
  let m : ℤ := -(n:ℤ)*((a:ZMod q).val:ℤ)
  have hm : (m:ZMod q)=-(n:ZMod q)*(a:ZMod q) := by
    simp [m,ZMod.natCast_zmod_val]
  rw [←hm,ZMod.stdAddChar_coe,DeepThreeQuarters.geometricPhase,DeepThreeQuarters.geometricPhase,←Complex.exp_add]
  congr 1
  push_cast [m]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def labelAnnulus {P : ℕ} (n A B : ℕ) (i : ArcLabel P) : Set ℝ :=
  angularAnnulus (radius n A i.level) (radius n B i.level)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def mangoldtOnLabels {P : ℕ} (I : Finset ℕ) (i : ArcLabel P) (β : ℝ) : ℂ :=
  outerMangoldtBlock I (i.center+β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def mainArcPhase {P : ℕ} (n : ℕ) (i : ArcLabel P) (β : ℝ) : ℂ :=
  DeepThreeQuarters.geometricPhase (-(n:ℝ)*(i.center+β))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mainArcPhase_eq {P : ℕ} (n : ℕ) (i : ArcLabel P) (β : ℝ) :
    mainArcPhase n i β=DeepThreeQuarters.geometricPhase (-(n:ℝ)*β)*
      ZMod.stdAddChar (-(n:ZMod i.level)*(i.2:ZMod i.level)) := by
  let _ : NeZero i.level := label_level_neZero i
  exact unit_negative_phase n i.2 β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerMangoldtBlock_periodic (I : Finset ℕ) : Function.Periodic (outerMangoldtBlock I) 1 := by
  intro t
  unfold outerMangoldtBlock DeepThreeQuarters.geometricPhase
  apply sum_congr rfl
  intro k _
  have h : Complex.exp (↑(2*Real.pi*((k:ℝ)*(t+1)))*Complex.I) =
      Complex.exp (↑(2*Real.pi*((k:ℝ)*t))*Complex.I) := by
    rw [show (2*Real.pi*((k:ℝ)*(t+1)):ℝ)=2*Real.pi*((k:ℝ)*t)+2*Real.pi*(k:ℝ) by ring,
      Complex.ofReal_add,add_mul,Complex.exp_add]
    have hOne : Complex.exp (↑(2*Real.pi*(k:ℝ))*Complex.I)=1 := by
      rw [show (↑(2*Real.pi*(k:ℝ)):ℂ)*Complex.I=k*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
        Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
    rw [hOne,mul_one]
  rw [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signed_phase_periodic (n : ℕ) :
    Function.Periodic (fun t : ℝ => DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)) 1 := by
  intro t
  change DeepThreeQuarters.geometricPhase (-(n:ℝ)*(t+1))=DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)
  unfold DeepThreeQuarters.geometricPhase
  rw [show (2*Real.pi*(-(n:ℝ)*(t+1)):ℝ)=2*Real.pi*(-(n:ℝ)*t)-2*Real.pi*(n:ℝ) by ring,
    Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  have hOne : Complex.exp (↑(2*Real.pi*(n:ℝ))*Complex.I)=1 := by
    rw [show (↑(2*Real.pi*(n:ℝ)):ℂ)*Complex.I=n*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
  rw [hOne,div_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mangoldt_annulus_eq_labels {n P A B : ℕ} (hP : 1≤P) (hPA : P≤A)
    (hAB : A≤B) (hsep : 2*B*P<n) (I : Finset ℕ) :
    (∫ t in (0:ℝ)..1,(cap n P B \ cap n P A).indicator
      (fun t => (outerMangoldtBlock I t)^2*DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)) t) =
      labeledSigned (univ:Finset (ArcLabel P)) (labelAnnulus n A B)
        (mangoldtOnLabels I) (mainArcPhase n) := by
  let F (t : ℝ) := (outerMangoldtBlock I t)^2*DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)
  have hF : Continuous F := (outerMangoldtBlock_continuous I).pow 2 |>.mul
    (by unfold DeepThreeQuarters.geometricPhase; fun_prop)
  have hp : Function.Periodic F 1 := by
    intro t
    dsimp [F]
    have h := signed_phase_periodic n t
    change DeepThreeQuarters.geometricPhase (-(n:ℝ)*(t+1))=DeepThreeQuarters.geometricPhase (-(n:ℝ)*t) at h
    rw [outerMangoldtBlock_periodic I t,h]
  rw [periodicAnnular_unit_centers hP hPA hAB hsep F hF hp]
  let R (q : ℕ) (a : (ZMod q)ˣ) := ∫ β in angularAnnulus (radius n A q) (radius n B q),
    F (((a:ZMod q).val:ℝ)/q+β)
  change _ = ∑ i : ArcLabel P,R i.level i.2
  rw [sum_arcLabels R]
  apply sum_congr rfl
  intro q hq
  have hq0 := (show 0<q from (Finset.mem_Icc.mp hq).1).ne'
  simp only [unitLevelSum,dite_eq_right hq0,R]

end
end GoldbachOuterGeometry

end

section

open Finset Filter
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

open AnalyticNumberTheory.Mertens

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem totient_inverse_factors {q : ℕ} (hq : 0 < q) :
    (q:ℝ)/(q.totient:ℝ) =
      ∏ p ∈ q.primeFactors, (1-1/(p:ℝ))⁻¹ := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hP1 : (0:ℝ) < ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    apply prod_pos
    intro p hp
    have hh : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hid : (q.totient:ℝ) * ∏ p ∈ q.primeFactors, (p:ℝ) =
      (q:ℝ) * ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    have hh := congrArg (fun x : ℕ => (x:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    rw [hh]
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  calc
    _ = ∏ p ∈ q.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
      rw [prod_div_distrib,div_eq_div_iff hφ.ne' hP1.ne']
      linarith only [hid]
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have hh : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      field_simp <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem totient_ratio_le_loglog {X : ℝ} (hX : Real.exp 200 ≤ X) {q : ℕ}
    (hq : 0 < q) (hqX : (q:ℝ) ≤ X) :
    (q:ℝ)/(q.totient:ℝ) ≤ 3*Real.exp (2/Real.log 2)*Real.log (Real.log X) := by
  have hX0 := (Real.exp_pos _).trans_le hX
  let Y := Real.log X
  have hY : 200 ≤ Y := by simpa [Y] using Real.log_le_log (Real.exp_pos (200:ℝ)) hX
  have hY1 : 1 < Y := by linarith
  let S := q.primeFactors
  let lo := S.filter (fun p : ℕ => p ≤ ⌊Y⌋₊)
  let hi := S.filter (fun p : ℕ => ¬ p ≤ ⌊Y⌋₊)
  let f (p : ℕ) : ℝ := (1-1/(p:ℝ))⁻¹
  have hf (p : ℕ) (hp : p.Prime) : 1 ≤ f p := by
    unfold f
    apply (one_le_inv₀ (primeFactor_pos hp)).mpr
    linarith only [show (0:ℝ) ≤ 1/(p:ℝ) by positivity]
  have hlo : lo ⊆ primesUpTo ⌊Y⌋₊ := by
    intro p hp
    exact mem_primesUpTo.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hlo_prod : ∏ p ∈ lo, f p ≤ 3*Real.log Y := by
    calc
      _ ≤ ∏ p ∈ primesUpTo ⌊Y⌋₊, f p :=
        prod_le_prod_of_subset_of_one_le₀ hlo
          (fun p hp => zero_le_one.trans (hf p (mem_primesUpTo.mp (hlo hp)).1))
          (fun p hp _ => hf p (mem_primesUpTo.mp hp).1)
      _ = (primeProduct ⌊Y⌋₊)⁻¹ := by rw [primeProduct,prod_inv_distrib]
      _ ≤ _ := Binary13.kD.ayy hY
  have hpow : 2^S.card ≤ q := by
    calc
      _ ≤ ∏ p ∈ S,p := pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (S.card:ℝ) ≤ Y/Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact (show (2:ℝ)^S.card ≤ (q:ℝ) by exact_mod_cast hpow).trans hqX
  have hhi_prod : ∏ p ∈ hi, f p ≤ Real.exp (2/Real.log 2) := by
    have hs (p : ℕ) (hp : p ∈ hi) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hpp (p : ℕ) (hp : p ∈ hi) : (0:ℝ)<f p := zero_lt_one.trans_le (hf p (hs p hp))
    apply (Real.log_le_log_iff (prod_pos hpp) (Real.exp_pos _)).mp
    rw [Real.log_prod (fun p hp => (hpp p hp).ne'),Real.log_exp]
    have hpt (p : ℕ) (hp : p ∈ hi) : Real.log (f p) ≤ 1/(Y-1) := by
      have hpN : ⌊Y⌋₊+1 ≤ p := Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
      have hpY : Y < (p:ℝ) := (Nat.lt_floor_add_one Y).trans_le (by exact_mod_cast hpN)
      have hp1 : (1:ℝ)<p := hY1.trans hpY
      calc
        _ ≤ f p-1 := Real.log_le_sub_one_of_pos (hpp p hp)
        _ = 1/((p:ℝ)-1) := by unfold f; field_simp <;> ring
        _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hsub : (hi.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (filter_subset _ _)
    calc
      _ ≤ ∑ p ∈ hi, 1/(Y-1) := sum_le_sum hpt
      _ = (hi.card:ℝ)/(Y-1) := by simp [div_eq_mul_inv]
      _ ≤ (Y/Real.log 2)/(Y-1) := div_le_div_of_nonneg_right (hsub.trans hcard) (by linarith)
      _ = (Y/(Y-1))/Real.log 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < Y-1)).mpr
        (by linarith)) hlog2.le
  rw [totient_inverse_factors hq]
  change (∏ p ∈ S,f p) ≤ _
  rw [← prod_filter_mul_prod_filter_not S (fun p : ℕ => p ≤ ⌊Y⌋₊) f]
  have hlo0 : 0 ≤ ∏ p ∈ lo,f p := prod_nonneg fun p hp =>
    zero_le_one.trans (hf p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
  have hhi0 : 0 ≤ ∏ p ∈ hi,f p := prod_nonneg fun p hp =>
    zero_le_one.trans (hf p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
  calc
    _ ≤ (3*Real.log Y)*Real.exp (2/Real.log 2) :=
      mul_le_mul hlo_prod hhi_prod hhi0 (hlo0.trans hlo_prod)
    _ = _ := by dsimp [Y]; ring

end GoldbachOuterSkirt

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem reduced_levels_dvd {r s d : ℕ} (hr : 0 < r)
    (hR : r ∣ d.lcm s) (hS : s ∣ d.lcm r) :
    (r/r.gcd s)*(s/r.gcd s) ∣ d := by
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hr' : g*(r/g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hs' : g*(s/g) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hc : (r/g).Coprime (s/g) := Nat.coprime_div_gcd_div_gcd hg
  have h1 : r/g ∣ d*(s/g) := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hr',← mul_left_comm,hs']
    exact hR.trans (Nat.lcm_dvd_mul _ _)
  have h2 : s/g ∣ d*(r/g) := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hs',← mul_left_comm,hr']
    exact hS.trans (Nat.lcm_dvd_mul _ _)
  exact hc.mul_dvd_of_dvd_of_dvd (hc.dvd_of_dvd_mul_right h1) (hc.symm.dvd_of_dvd_mul_right h2)

end GoldbachOuterSkirt

open Finset MeasureTheory Set Complex DirichletCharacter GoldbachTwistedMellin
open scoped BigOperators Classical ComplexConjugate

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def outerPairGauss {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar *
    gaussSum (χ*ψ) (ZMod.stdAddChar.mulShift (-(n:ZMod q)))) / (q.totient:ℂ)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerPairGauss_eq_unit_sum {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ a : (ZMod q)ˣ, additiveWeight (a:ZMod q) χ * additiveWeight (a:ZMod q) ψ *
      ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q))) = outerPairGauss χ ψ n := by
  have he : gaussSum (χ*ψ) (ZMod.stdAddChar.mulShift (-(n:ZMod q))) =
      ∑ a : (ZMod q)ˣ, (χ*ψ) (a:ZMod q) * ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q)) := by
    unfold gaussSum
    simp only [AddChar.mulShift_apply]
    symm
    apply Fintype.sum_of_injective Units.val Units.val_injective
    · intro a ha
      have hnu : ¬IsUnit a := fun ⟨b,hb⟩ => ha ⟨b,hb⟩
      simp [MulChar.map_nonunit _ hnu]
    · intro a
      rfl
  rw [outerPairGauss,he,mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [outerWeight_unit,outerWeight_unit,MulChar.mul_apply]
  ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem exact_angular_unit_pair {ι : Type*} {q : ℕ} [NeZero q]
    (n : ℕ) (S : Finset ι) (χ : ι → DirichletCharacter ℂ q)
    (F : ι → ℝ → ℂ) (hF : ∀ i, Continuous (F i)) (E : ℝ → ℂ) (hE : Continuous E)
    (A : Set ℝ) {lo hi : ℝ} (hA : A ⊆ Icc lo hi) :
    (∑ a : (ZMod q)ˣ, ∫ x in A,
      (∑ i ∈ S, additiveWeight (a:ZMod q) (χ i)*F i x)^2*
        E x*ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q))) =
      ∑ i ∈ S,∑ j ∈ S, outerPairGauss (χ i) (χ j) n*
        (∫ x in A,F i x*F j x*E x) := by
  let H (i j : ι) := ∫ x in A,F i x*F j x*E x
  let C (a : (ZMod q)ˣ) (i j : ι) :=
    additiveWeight (a:ZMod q) (χ i)*additiveWeight (a:ZMod q) (χ j)*
      ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q))
  have hcont (i j : ι) : Continuous (fun x => F i x*F j x*E x) :=
    ((hF i).mul (hF j)).mul hE
  have hI (a : (ZMod q)ˣ) (i j : ι) :
      IntegrableOn (fun x => C a i j*(F i x*F j x*E x)) A volume :=
    ((hcont i j).const_mul _).integrableOn_Icc.mono_set hA
  have hloc (a : (ZMod q)ˣ) :
      (∫ x in A,(∑ i ∈ S,additiveWeight (a:ZMod q) (χ i)*F i x)^2 *
        E x*ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q))) =
        ∑ i ∈ S,∑ j ∈ S,C a i j*H i j := by
    have hp (x : ℝ) :
        (∑ i ∈ S,additiveWeight (a:ZMod q) (χ i)*F i x)^2 *
          E x*ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q)) =
        ∑ i ∈ S,∑ j ∈ S,C a i j*(F i x*F j x*E x) := by
      rw [pow_two,Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold C
      ring
    simp_rw [hp]
    rw [integral_finsetSum S (fun i _ => integrable_finsetSum S fun j _ => hI a i j)]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum S (fun j _ => hI a i j)]
    exact sum_congr rfl (fun j _ => integral_const_mul _ _)
  simp_rw [hloc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  exact congrArg (fun z => z*H i j) (outerPairGauss_eq_unit_sum (χ i) (χ j) n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem divisor_mass_le_loglog {X : ℝ} (hX : Real.exp 200 ≤ X) (v : ℕ)
    (hvX : (v:ℝ) ≤ X) :
    (∑ f ∈ v.divisors,(f:ℝ)) ≤
      (3*Real.exp (2/Real.log 2)*Real.log (Real.log X))*(v:ℝ) := by
  let C := 3*Real.exp (2/Real.log 2)*Real.log (Real.log X)
  calc
    _ ≤ ∑ f ∈ v.divisors,C*(f.totient:ℝ) := by
      apply sum_le_sum
      intro f hf
      have hf0 := Nat.pos_of_mem_divisors hf
      have hfV : f ≤ v := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hf).2)
        (Nat.dvd_of_mem_divisors hf)
      have hfX : (f:ℝ) ≤ X := (show (f:ℝ) ≤ v by exact_mod_cast hfV).trans hvX
      exact (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.2 hf0)).mp
        (totient_ratio_le_loglog hX hf0 hfX)
    _ = _ := by
      rw [← mul_sum,← Nat.cast_sum,Nat.sum_totient]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem norm_gauss_near_loglog {X : ℝ} (hX : Real.exp 200 ≤ X) {q : ℕ} [NeZero q]
    (hqX : (q:ℝ) ≤ X) (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift (-(n:ZMod q)))‖ ≤
      (3*Real.exp (2/Real.log 2)*Real.log (Real.log X))*((q:ℝ)/Real.sqrt χ.conductor) := by
  let d := χ.conductor
  let C := 3*Real.exp (2/Real.log 2)*Real.log (Real.log X)
  have hd : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hds := χ.conductor_dvd_level
  have hsub : (n.divisors.filter (fun f => d*f∣q)) ⊆ (q/d).divisors := by
    intro f hf
    have hc := (mem_filter.mp hf).2
    have hdq : d ≤ q := Nat.le_of_dvd (NeZero.pos q) hds
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hds).mpr
      (by simpa only [mul_comm] using hc),(Nat.div_pos hdq hd).ne'⟩
  have hqdiv : ((q/d:ℕ):ℝ) ≤ X := (by exact_mod_cast Nat.div_le_self q d : ((q/d:ℕ):ℝ)≤q).trans hqX
  have h := u9.Cn.ahk (dvd_refl q) χ n hn
  rw [changeLevel_self] at h
  have he : ((q/d:ℕ):ℝ)*(d:ℝ) = (q:ℝ) := by exact_mod_cast Nat.div_mul_cancel hds
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.2 hd0
  calc
    _ ≤ ‖gaussSum χ (ZMod.stdAddChar.mulShift (n:ZMod q))‖ := u9.Cn.VZ χ (n:ZMod q)
    _ ≤ Real.sqrt d*∑ f ∈ n.divisors.filter (fun f => d*f∣q),(f:ℝ) := h
    _ ≤ Real.sqrt d*∑ f ∈ (q/d).divisors,(f:ℝ) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun f _ _ => Nat.cast_nonneg f)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt d*(C*((q/d:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (divisor_mass_le_loglog hX (q/d) hqdiv) (Real.sqrt_nonneg _)
    _ = C*((q:ℝ)/Real.sqrt d) := by
      rw [← he]
      have hsd := Real.sq_sqrt hd0.le
      field_simp [hs.ne']
      nlinarith only [congrArg (fun y : ℝ => C*((q/d:ℕ):ℝ)*y) hsd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerPairGauss_gcd_bound {X : ℝ} (hX : Real.exp 200 ≤ X)
    {q : ℕ} [NeZero q] (hqX : (q:ℝ) ≤ X)
    (χ ψ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n) :
    ‖outerPairGauss χ ψ n‖ ≤
      (3*Real.exp (2/Real.log 2)*Real.log (Real.log X))^3 * ((χ.conductor.gcd ψ.conductor:ℝ)/q) := by
  let d := (χ*ψ).conductor
  let r := χ.conductor
  let s := ψ.conductor
  let g := r.gcd s
  let C := 3*Real.exp (2/Real.log 2)*Real.log (Real.log X)
  have hd := Nat.pos_of_ne_zero (χ*ψ).conductor_ne_zero
  have har := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hR := conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹
  have hS := conductor_mul_dvd_lcm_conductor (χ*ψ) χ⁻¹
  rw [show χ*ψ*ψ⁻¹=χ by simp [mul_assoc],conductor_inv] at hR
  rw [show χ*ψ*χ⁻¹=ψ by simp [mul_comm,mul_left_comm],conductor_inv] at hS
  have hr' : g*(r/g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hs' : g*(s/g) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hle : (r/g)*(s/g) ≤ d := Nat.le_of_dvd hd (reduced_levels_dvd har hR hS)
  have hgs : (r:ℝ)*(s:ℝ) ≤ (g:ℝ)^2*d := by
    rw [← hr',← hs']
    push_cast
    have hle' : ((r/g:ℕ):ℝ)*((s/g:ℕ):ℝ) ≤ d := by exact_mod_cast hle
    nlinarith only [mul_le_mul_of_nonneg_left hle' (sq_nonneg (g:ℝ))]
  have hroot : Real.sqrt r*Real.sqrt s ≤ (g:ℝ)*Real.sqrt d := by
    have h := Real.sqrt_le_sqrt hgs
    rw [Real.sqrt_mul (Nat.cast_nonneg r),Real.sqrt_mul (sq_nonneg (g:ℝ)),
      Real.sqrt_sq (Nat.cast_nonneg g)] at h
    exact h
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdroot := Real.sqrt_pos.2 (show (0:ℝ)<d by exact_mod_cast hd)
  have hratio : (q:ℝ)/(q.totient:ℝ) ≤ C := totient_ratio_le_loglog hX (NeZero.pos q) hqX
  have hC : 0 ≤ C := (div_nonneg hq0.le hphi.le).trans hratio
  unfold outerPairGauss
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (Real.sqrt r*Real.sqrt s)*(C*((q:ℝ)/Real.sqrt d))/(q.totient:ℝ)^2 := by
      gcongr
      · simpa only [conductor_inv,r] using u9.Cn.ag4 χ⁻¹
      · simpa only [conductor_inv,s] using u9.Cn.ag4 ψ⁻¹
      · exact norm_gauss_near_loglog hX hqX _ n hn
    _ ≤ ((g:ℝ)*Real.sqrt d)*(C*((q:ℝ)/Real.sqrt d))/(q.totient:ℝ)^2 := by gcongr
    _ = C*((q:ℝ)/(q.totient:ℝ))^2*((g:ℝ)/q) := by
      field_simp [hq0.ne',hphi.ne',hdroot.ne'] <;> ring
    _ ≤ _ := by
      change _ ≤ C^3*((g:ℝ)/q)
      have hh := pow_le_pow_left₀ (div_nonneg hq0.le hphi.le) hratio 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC)
        (by positivity)).trans_eq (by ring)

end GoldbachOuterSkirt

open Finset
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem reciprocal_block_le {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (∑ j ∈ range k, (1:ℝ)/((a:ℝ)+j)) ≤ 2*(Real.log ((a:ℝ)+k)-Real.log a) := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    let x := (a:ℝ)+k
    have hx : 1 ≤ x := by
      dsimp only [x]
      have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
      exact ha1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hx1 : 0 < x+1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx0)
    rw [Real.log_div hx1.ne' hx0.ne'] at hlog
    have hdelta : (1:ℝ)/(x+1) ≤ Real.log (x+1)-Real.log x := by
      refine le_trans (le_of_eq ?_) hlog
      field_simp [hx0.ne',hx1.ne'] <;> ring
    have hstep : (1:ℝ)/x ≤ 2*(Real.log (x+1)-Real.log x) := by
      have hs := (div_le_div_iff₀ hx0 hx1).mpr (by linarith : (1:ℝ)*(x+1) ≤ 2*x)
      calc
        _ ≤ 2/(x+1) := hs
        _ = 2*(1/(x+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdelta (by norm_num)
    rw [← add_assoc]
    change _ + (1:ℝ)/x ≤ 2*(Real.log (x+1)-Real.log a)
    linarith only [ih,hstep]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem reciprocal_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, (1:ℝ)/(j:ℝ)) ≤ 2*Real.log (((b:ℝ)+1)/(a:ℝ)) := by
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  let k := b+1-a
  have hk : a+k = b+1 := by dsimp only [k]; omega
  have hs : Finset.Icc a b = (range k).image (fun j => a+j) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro hj
      exact ⟨j-a,by omega,by omega⟩
    · rintro ⟨l,hl,rfl⟩
      omega
  rw [hs,sum_image (fun x _ y _ h => Nat.add_left_cancel h),Real.log_div (by positivity) ha0.ne']
  have hk' : (a:ℝ)+k = (b:ℝ)+1 := by exact_mod_cast hk
  simpa only [Nat.cast_add,hk'] using reciprocal_block_le ha k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lift_inverse_weight_le {A B r : ℕ} (hA : 1 ≤ A) (hr : 0 < r) :
    (∑ q ∈ (Finset.Icc A B).filter (fun q => r ∣ q), (1:ℝ)/(q:ℝ)) ≤
      (2/(r:ℝ))*Real.log (1+(B:ℝ)/(A:ℝ)) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hA0 : (0:ℝ)<A := by exact_mod_cast hA
  let S := (Finset.Icc A B).filter (fun q => r ∣ q)
  let a : ℕ := max 1 ⌈(A:ℝ)/(r:ℝ)⌉₊
  let b : ℕ := B/r
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hRa : (A:ℝ)/(r:ℝ) ≤ a :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(A:ℝ)/(r:ℝ)⌉₊)
  have hb : (b:ℝ) ≤ (B:ℝ)/(r:ℝ) := by
    apply (le_div_iff₀ hr0).mpr
    exact_mod_cast Nat.div_mul_le_self B r
  have hS : S ⊆ (Finset.Icc a b).image (fun j => r*j) := by
    intro q hq
    obtain ⟨hqI,j,rfl⟩ := mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hqI
    have hj : 1 ≤ j := by
      by_contra! hn
      have hz : j = 0 := by omega
      simp [hz] at hlo
      omega
    have hAj : (A:ℝ)/(r:ℝ) ≤ j := by
      apply (div_le_iff₀ hr0).mpr
      exact_mod_cast (by simpa only [mul_comm] using hlo : A ≤ j*r)
    have hceil : a ≤ j := max_le hj (Nat.ceil_le.mpr hAj)
    have hjB : j ≤ b := by
      dsimp only [b]
      exact (Nat.le_div_iff_mul_le hr).mpr (by simpa only [mul_comm] using hhi)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hceil,hjB⟩,rfl⟩
  have hinj : Function.Injective (fun j : ℕ => r*j) :=
    fun _ _ h => mul_left_cancel₀ hr.ne' h
  have hsub : (∑ q ∈ S, (1:ℝ)/(q:ℝ)) ≤ (r:ℝ)⁻¹*∑ j ∈ Finset.Icc a b,(1:ℝ)/(j:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans_eq ?_
    rw [sum_image hinj.injOn,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by push_cast; ring
  apply hsub.trans
  by_cases hab : a ≤ b
  · have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
    have hratio : ((b:ℝ)+1)/(a:ℝ) ≤ 1+(B:ℝ)/(A:ℝ) := by
      have hm : (b:ℝ) ≤ ((B:ℝ)/(A:ℝ))*(a:ℝ) := by
        apply hb.trans
        calc
          _ = ((B:ℝ)/(A:ℝ))*((A:ℝ)/(r:ℝ)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hRa (by positivity)
      exact (div_le_iff₀ ha0).mpr (by linarith only [hm,ha1] : (b:ℝ)+1 ≤ _)
    calc
      _ ≤ (r:ℝ)⁻¹*(2*Real.log (((b:ℝ)+1)/(a:ℝ))) :=
        mul_le_mul_of_nonneg_left (reciprocal_Icc_le ha hab) (by positivity)
      _ ≤ (r:ℝ)⁻¹*(2*Real.log (1+(B:ℝ)/(A:ℝ))) := by
        gcongr
      _ = _ := by ring
  · have he : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [he,sum_empty,mul_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show (0:ℝ) ≤ (B:ℝ)/(A:ℝ) by positivity]))

end GoldbachOuterSkirt

open Finset
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lift_reduced_pair_weight_le {A B r s : ℕ} (hA : 1 ≤ A) (hr : 0 < r) (hs : 0 < s) :
    (∑ q ∈ (Finset.Icc A B).filter (fun q => r ∣ q ∧ s ∣ q), (r.gcd s:ℝ)/(q:ℝ)) ≤
      2*Real.log (1+(B:ℝ)/(A:ℝ))/(((r/r.gcd s)*(s/r.gcd s):ℕ):ℝ) := by
  let L := r.lcm s
  let g := r.gcd s
  have hL : 0 < L := Nat.lcm_pos hr hs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hs' : L/r = s/g := by
    dsimp only [L,g]
    rw [Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right r s),Nat.mul_div_cancel_left _ hr]
  have hL' : g*((r/g)*(s/g)) = L := by
    have he := Nat.mul_div_cancel' (Nat.dvd_lcm_left r s)
    change r*(L/r) = L at he
    rw [hs'] at he
    calc
      _ = (g*(r/g))*(s/g) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r s),he]
  have hfilter : (Finset.Icc A B).filter (fun q => r ∣ q ∧ s ∣ q) =
      (Finset.Icc A B).filter (fun q => L ∣ q) := by
    ext q
    simp only [mem_filter, and_congr_right_iff]
    intro hq
    exact ⟨fun h => Nat.lcm_dvd h.1 h.2,
      fun h => ⟨(Nat.dvd_lcm_left r s).trans h,(Nat.dvd_lcm_right r s).trans h⟩⟩
  have hg0 : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hfilter]
  have hsum :
    (∑ q ∈ (Finset.Icc A B).filter (fun q => L ∣ q), (g:ℝ)/(q:ℝ)) =
      (g:ℝ)*∑ q ∈ (Finset.Icc A B).filter (fun q => L ∣ q), (1:ℝ)/(q:ℝ) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change (∑ q ∈ (Finset.Icc A B).filter (fun q => L ∣ q), (g:ℝ)/(q:ℝ)) ≤ _
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left (lift_inverse_weight_le hA hL) (Nat.cast_nonneg g)).trans_eq ?_
  rw [← hL',Nat.cast_mul]
  field_simp [hg0]
  <;> ring

end GoldbachOuterSkirt

open Finset Complex
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Before any kernel estimate, regroup the exact signed sum into the two
primitive source labels and their common lifted denominators. -/
theorem outer_lifted_pair_reindex {ι κ V : Type*} [AddCommMonoid V]
    (A B : ℕ) (S : Finset ι) (W : Finset κ)
    (r : ι → ℕ) (s : κ → ℕ) (F : ℕ → ι → κ → V) :
    (∑ q ∈ Finset.Icc A B,∑ i ∈ S.filter (fun i => r i ∣ q),
      ∑ j ∈ W.filter (fun j => s j ∣ q),F q i j) =
    ∑ i ∈ S,∑ j ∈ W,∑ q ∈ (Finset.Icc A B).filter (fun q => r i ∣ q ∧ s j ∣ q),F q i j := by
  classical
  calc
    _ = ∑ q ∈ Finset.Icc A B,∑ i ∈ S,∑ j ∈ W,
        if r i ∣ q ∧ s j ∣ q then F q i j else 0 := by
      apply sum_congr rfl
      intro q _
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : r i ∣ q
      · simp [h,sum_filter]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_filter]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The signed angular rest is arbitrary for each lifted denominator. The
normalization isolates the reduced source conductor product. -/
theorem outer_lifted_pair_norm_budget {ι κ : Type*}
    {A B : ℕ} (hA : 1 ≤ A) (S : Finset ι) (W : Finset κ)
    (r : ι → ℕ) (s : κ → ℕ) (F : ℕ → ι → κ → ℂ) (G : ι → κ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hr : ∀ i ∈ S, 0 < r i) (hs : ∀ j ∈ W, 0 < s j)
    (hG : ∀ i ∈ S, ∀ j ∈ W, 0 ≤ G i j)
    (hF : ∀ q ∈ Finset.Icc A B, ∀ i ∈ S, ∀ j ∈ W, r i ∣ q → s j ∣ q →
      ‖F q i j‖ ≤ K*(((r i).gcd (s j):ℝ)/q)*G i j) :
    ‖∑ q ∈ Finset.Icc A B,∑ i ∈ S.filter (fun i => r i ∣ q),
      ∑ j ∈ W.filter (fun j => s j ∣ q),F q i j‖ ≤
      (2*K*Real.log (1+(B:ℝ)/(A:ℝ)))*
        (∑ i ∈ S,∑ j ∈ W,G i j*aY.iw.bY (r i) (s j)) := by
  rw [outer_lifted_pair_reindex]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : ι) (hi : i ∈ S) :
      ‖∑ j ∈ W,∑ q ∈ (Finset.Icc A B).filter (fun q => r i ∣ q ∧ s j ∣ q),F q i j‖ ≤
        (2*K*Real.log (1+(B:ℝ)/(A:ℝ)))*∑ j ∈ W,G i j*aY.iw.bY (r i) (s j) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    let U := (Finset.Icc A B).filter (fun q => r i ∣ q ∧ s j ∣ q)
    let m := (r i).gcd (s j)
    let z := (r i/m)*(s j/m)
    have hz : (1:ℝ) ≤ z := by
      obtain ⟨ha,hb⟩ := aY.iw.PW (r i,s j) ⟨hr i hi,hs j hj⟩
      have hz0 : 0 < z := Nat.mul_pos ha hb
      exact_mod_cast hz0
    have hz' : (z:ℝ)⁻¹ ≤ aY.iw.bY (r i) (s j) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num [aY.iw.bY,aY.iw.fq])
    calc
      _ ≤ ∑ q ∈ U,‖F q i j‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ U,K*((m:ℝ)/q)*G i j := sum_le_sum fun q hq =>
        hF q (mem_filter.mp hq).1 i hi j hj (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
      _ = (K*G i j)*(∑ q ∈ U,(m:ℝ)/q) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun q _ => by ring
      _ ≤ (K*G i j)*(2*Real.log (1+(B:ℝ)/(A:ℝ))/(z:ℝ)) :=
        mul_le_mul_of_nonneg_left (lift_reduced_pair_weight_le hA (hr i hi) (hs j hj))
          (mul_nonneg hK (hG i hi j hj))
      _ = (2*K*Real.log (1+(B:ℝ)/(A:ℝ)))*G i j*(z:ℝ)⁻¹ := by ring
      _ ≤ _ := by
        have ha0 : (0:ℝ) < A := by exact_mod_cast hA
        have hlog : 0 ≤ Real.log (1+(B:ℝ)/(A:ℝ)) :=
          Real.log_nonneg (by linarith only [div_nonneg (Nat.cast_nonneg B) ha0.le])
        exact (mul_le_mul_of_nonneg_left hz'
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hlog) (hG i hi j hj))).trans_eq (by ring)
  rw [Finset.mul_sum]
  exact sum_le_sum hi

end GoldbachOuterSkirt

open Finset MeasureTheory Set Complex DirichletCharacter GoldbachTwistedMellin
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def outerLift {q : ℕ} [NeZero q] {d : ℕ}
    (χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ q :=
  if hdq : d ∣ q then changeLevel hdq χ else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def outerLiftedAngular {ι : Type*} (q n : ℕ)
    (S : Finset ι) (r : ι → ℕ) (χ : (i : ι) → DirichletCharacter ℂ (r i))
    (F : ι → ℝ → ℂ) (E : ℝ → ℂ) (V : Set ℝ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ∑ a : (ZMod q)ˣ, ∫ x in V,
      (∑ i ∈ S.filter (fun i => r i ∣ q), additiveWeight (a:ZMod q) (outerLift (χ i))*F i x)^2*
        E x*ZMod.stdAddChar (-(n:ZMod q)*(a:ZMod q))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def outerLiftedAngularPair {ι : Type*} (q n : ℕ)
    (r : ι → ℕ) (χ : (i : ι) → DirichletCharacter ℂ (r i))
    (F : ι → ℝ → ℂ) (E : ℝ → ℂ) (V : Set ℝ) (i j : ι) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    outerPairGauss (q:=q) (outerLift (χ i)) (outerLift (χ j)) n *
      (∫ x in V,F i x*F j x*E x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerLiftedAngular_eq_pair_sum {ι : Type*} (q n : ℕ)
    (S : Finset ι) (r : ι → ℕ) (χ : (i : ι) → DirichletCharacter ℂ (r i))
    (F : ι → ℝ → ℂ) (hF : ∀ i, Continuous (F i))
    (E : ℝ → ℂ) (hE : Continuous E) (V : Set ℝ) {l u : ℝ} (hV : V ⊆ Set.Icc l u) :
    outerLiftedAngular q n S r χ F E V =
      ∑ i ∈ S.filter (fun i => r i ∣ q),∑ j ∈ S.filter (fun j => r j ∣ q),
        outerLiftedAngularPair q n r χ F E V i j := by
  by_cases hq : q = 0
  · simp [outerLiftedAngular,outerLiftedAngularPair,hq]
  letI : NeZero q := ⟨hq⟩
  simp only [outerLiftedAngular,outerLiftedAngularPair,dif_neg hq]
  exact exact_angular_unit_pair n (S.filter (fun i => r i ∣ q))
    (fun i => outerLift (χ i)) F hF E hE V hV

set_option maxHeartbeats 950000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerLiftedAngular_norm_le {ι : Type*} {X : ℝ} (hX : Real.exp 200 ≤ X)
    {A B n : ℕ} (hA : 1 ≤ A) (hBX : (B:ℝ) ≤ X) (hn : 0 < n)
    (S : Finset ι) (r : ι → ℕ) (hr : ∀ i ∈ S, 0 < r i)
    (χ : (i : ι) → DirichletCharacter ℂ (r i)) (hχ : ∀ i ∈ S, (χ i).IsPrimitive)
    (F : ℕ → ι → ℝ → ℂ) (hF : ∀ q i, Continuous (F q i))
    (E : ℕ → ℝ → ℂ) (hE : ∀ q, Continuous (E q))
    (V : ℕ → Set ℝ) (l u : ℕ → ℝ) (hV : ∀ q, V q ⊆ Set.Icc (l q) (u q))
    (D : ι → ι → ℝ) (hD : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ D i j)
    (hpair : ∀ q ∈ Finset.Icc A B, ∀ i ∈ S, ∀ j ∈ S, r i ∣ q → r j ∣ q →
      ‖∫ x in V q,F q i x*F q j x*E q x‖ ≤ D i j) :
    ‖∑ q ∈ Finset.Icc A B,outerLiftedAngular q n S r χ (F q) (E q) (V q)‖ ≤
      (2*(3*Real.exp (2/Real.log 2)*Real.log (Real.log X))^3 *
        Real.log (1+(B:ℝ)/(A:ℝ)))*
      (∑ i ∈ S,∑ j ∈ S,D i j*aY.iw.bY (r i) (r j)) := by
  let C := 3*Real.exp (2/Real.log 2)*Real.log (Real.log X)
  have hLog : 200 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos (200:ℝ)) hX
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hh := Real.log_nonneg (show (1:ℝ)≤Real.log X by linarith)
    positivity
  have hwrap (q : ℕ) : outerLiftedAngular q n S r χ (F q) (E q) (V q) =
      ∑ i ∈ S.filter (fun i => r i ∣ q),∑ j ∈ S.filter (fun j => r j ∣ q),
        outerLiftedAngularPair q n r χ (F q) (E q) (V q) i j :=
    outerLiftedAngular_eq_pair_sum q n S r χ _ (hF q) _ (hE q) _ (hV q)
  simp_rw [hwrap]
  apply outer_lifted_pair_norm_budget hA S S r r
    (fun q => outerLiftedAngularPair q n r χ (F q) (E q) (V q)) D
    (pow_nonneg hC _) hr hr hD
  intro q hq i hi j hj hdi hdj
  have h0 : 0 < q := hA.trans (Finset.mem_Icc.mp hq).1
  letI : NeZero q := ⟨h0.ne'⟩
  have hqX : (q:ℝ) ≤ X := (show (q:ℝ)≤B by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hBX
  have hc1 : (outerLift (q:=q) (χ i)).conductor = r i := by
    unfold outerLift
    rw [dif_pos hdi,conductor_changeLevel]
    exact hχ i hi
  have hc2 : (outerLift (q:=q) (χ j)).conductor = r j := by
    unfold outerLift
    rw [dif_pos hdj,conductor_changeLevel]
    exact hχ j hj
  have hGa := outerPairGauss_gcd_bound hX (q:=q) hqX (outerLift (χ i)) (outerLift (χ j)) n hn
  rw [hc1,hc2] at hGa
  simp only [outerLiftedAngularPair,dif_neg h0.ne',norm_mul]
  exact mul_le_mul hGa (hpair q hq i hi j hj hdi hdj) (norm_nonneg _) (by positivity)

end GoldbachOuterSkirt

end

section

namespace GoldbachOuterMellin

open Goldbach GoldbachTwistedMellin MeasureTheory Filter Finset Complex DirichletCharacter
open scoped Interval Classical BigOperators
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def nearWindowZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (g H : ℝ) : Finset ℂ :=
  (boxZeros χ (1/2) 2 (-H) H).filter fun z => 1-g  ≤  z.re

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def farWindowZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (g H σ T : ℝ) : Finset ℂ :=
  (boxZeros χ σ 2 (-T) T).filter fun z => z.re < 1-g ∧ |z.im| ≤ H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def highWindowZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (H σ T : ℝ) : Finset ℂ :=
  (boxZeros χ σ 2 (-T) T).filter fun z => H< |z.im|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mem_rect_real_ordinate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ H : ℝ} {z : ℂ} :
    z ∈ boxZeros χ σ 2 (-H) H ↔
      σ  ≤  z.re ∧ z.re  ≤  2 ∧ |z.im| ≤ H ∧ regularizedL χ z=0 := by
  rw [mem_boxZeros,mem_reProdIm]
  simp only [Set.mem_Icc,abs_le]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem nearWindowZeros_subset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {g H σ T : ℝ} (hσ : σ ≤ 1-g) (hHT : H ≤ T) :
    nearWindowZeros χ g H ⊆ boxZeros χ σ 2 (-T) T := by
  intro z hz
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hz
  obtain ⟨_,hre,him,hzero⟩ := mem_rect_real_ordinate.mp h₀
  exact mem_rect_real_ordinate.mpr ⟨hσ.trans h₁,hre,him.trans hHT,hzero⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem partition_window_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {g H σ T : ℝ} (hσ₀ : 1/2 ≤ σ) (hσ : σ ≤ 1-g) (hHT : H ≤ T)
    {E : Type*} [AddCommMonoid E] (f : ℂ → E) :
    (∑ z ∈ boxZeros χ σ 2 (-T) T, f z) =
      (∑ z ∈ nearWindowZeros χ g H,f z) +
        (∑ z ∈ farWindowZeros χ g H σ T,f z) +
        ∑ z ∈ highWindowZeros χ H σ T,f z := by
  let S := boxZeros χ σ 2 (-T) T
  have hN : nearWindowZeros χ g H = (S.filter (fun z => |z.im| ≤ H)).filter
      (fun z => 1-g ≤ z.re) := by
    ext z
    simp only [S,nearWindowZeros,mem_filter,mem_rect_real_ordinate]
    constructor
    · rintro ⟨⟨_,h₁,h₂,h₃⟩,h₄⟩
      exact ⟨⟨⟨hσ.trans h₄,h₁,h₂.trans hHT,h₃⟩,h₂⟩,h₄⟩
    · rintro ⟨⟨⟨h₀,h₁,_,h₃⟩,h₄⟩,h₅⟩
      exact ⟨⟨hσ₀.trans h₀,h₁,h₄,h₃⟩,h₅⟩
  have hF : farWindowZeros χ g H σ T = (S.filter (fun z => |z.im| ≤ H)).filter
      (fun z => ¬1-g ≤ z.re) := by
    ext z
    simp only [S,farWindowZeros,mem_filter,not_le]
    tauto
  have hH : highWindowZeros χ H σ T = S.filter (fun z => ¬ |z.im| ≤ H) := by
    ext z
    simp only [S,highWindowZeros,mem_filter,not_le]
  change ∑ z ∈ S,f z = _
  rw [hN,hF,hH,Finset.sum_filter_add_sum_filter_not,Finset.sum_filter_add_sum_filter_not]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem window_zero_le_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ T : ℝ} {z : ℂ} (hz : z∈boxZeros χ σ 2 (-T) T) : z.re ≤ 1 := by
  by_contra! hr
  exact regularizedL_ne_zero_right χ hr (mem_rect_real_ordinate.mp hz).2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem window_zero_formula_partition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ) (β : ℝ) {g H σ T : ℝ} (hσ₀ : 1/2 ≤ σ) (hσ : σ ≤ 1-g) (hHT : H ≤ T) :
    zeroContribution χ a b β σ T =
      (∑ z ∈ nearWindowZeros χ g H,(analyticOrderNatAt (regularizedL χ) z:ℂ)*transform a b β z) +
      (∑ z ∈ farWindowZeros χ g H σ T,(analyticOrderNatAt (regularizedL χ) z:ℂ)*transform a b β z) +
      (∑ z ∈ highWindowZeros χ H σ T,(analyticOrderNatAt (regularizedL χ) z:ℂ)*transform a b β z) :=
  partition_window_zeros χ hσ₀ hσ hHT _

end
end GoldbachOuterMellin

end

section

namespace GoldbachOuterHigh

open Finset Goldbach GoldbachTwistedMellin GoldbachOuterMellin GoldbachOuterFar
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def fixedNearContourZeros (n H : ℝ)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r ≠ 0 then
    let _ : NeZero r := ⟨hr⟩
    nearWindowZeros χ (1-farCutoff n) (n^(1/1000:ℝ)*H/r)
  else ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fixedNearContourZeros_spec {n H : ℝ} {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {z : ℂ} (hz : z ∈ fixedNearContourZeros n H r χ) :
    (1/2:ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ farCutoff n ≤ z.re ∧
      |z.im| ≤ n^(1/1000:ℝ)*H/r ∧ regularizedL χ z=0 := by
  simp only [fixedNearContourZeros,dite_eq_left (NeZero.ne r),nearWindowZeros,mem_filter,
    sub_sub_cancel] at hz
  obtain ⟨hbox,hZero⟩ := (mem_boxZeros χ _ _ _ _ z).mp hz.1
  simp only [Complex.mem_reProdIm, Set.mem_Icc] at hbox
  exact ⟨hbox.1.1,le_of_not_gt (fun hh => regularizedL_ne_zero_right χ hh hZero),
    hz.2,abs_le.mpr hbox.2,hZero⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem exact_contour_residue_split {n H : ℝ} {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (a b : ℕ) (β : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (hσ : 1/2 ≤ σ r χ) (hσ' : σ r χ ≤ farCutoff n)
    (hT : n^(1/1000:ℝ)*H/r ≤ T r χ) :
    zeroContribution χ a b (2*Real.pi*β) (σ r χ) (T r χ) =
      highResidueAt a b (fixedNearContourZeros n H) r χ β+
      highResidueAt a b (farContourZeros n H σ T) r χ β+
      highResidueAt a b (highContourZeros n H σ T) r χ β := by
  have hp := window_zero_formula_partition χ a b (2*Real.pi*β)
      (g:=1-farCutoff n) (H:=n^(1/1000:ℝ)*H/r) hσ (by rwa [sub_sub_cancel]) hT
  rw [hp]
  simp only [highResidueAt,dite_eq_left (NeZero.ne r),residue,fixedNearContourZeros,
    farContourZeros,highContourZeros,farWindowZeros,highWindowZeros,sub_sub_cancel]
  congr 2
  congr 1
  ext z
  simp only [mem_filter]
  tauto

end GoldbachOuterHigh

end

section

namespace GoldbachOuterHigh

open Finset Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterSkirt GoldbachOuterConductor
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def taggedResidueAt {P : ℕ} (a b : ℝ) (i : ZeroTag P) (β : ℝ) : ℂ :=
  (order i:ℂ)*transform a b (2*Real.pi*β) i.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem taggedResidueAt_continuous {P : ℕ} {a b : ℝ} (ha : 0<a) (hab : a+1≤b)
    (i : ZeroTag P) : Continuous (taggedResidueAt a b i) :=
  ((continuous_sharpTransform ha hab i.2).comp
    (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t))).const_mul _ |>.congr
      (fun t => by unfold taggedResidueAt; simp only [Function.comp_apply]; ring)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lift_residue_eq_selected_sum {q P : ℕ} [NeZero q] (hq : q≤P)
    (a b : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (u : (ZMod q)ˣ) (β : ℝ) :
    liftedHighResidue a b F u β =
      ∑ i∈(selected P F).filter (fun i => i.1.1.val+1∣q),
        additiveWeight (u:ZMod q) (outerLift i.1.2)*taggedResidueAt a b i β := by
  classical
  let W (r : ℕ) (ψ : DirichletCharacter ℂ r) (z : ℂ) : ℂ :=
    if hr : r≠0 then
      let _ : NeZero r := ⟨hr⟩
      additiveWeight (u:ZMod q) (outerLift ψ)*
        ((analyticOrderNatAt (regularizedL ψ) z:ℂ)*transform a b (2*Real.pi*β) z)
    else 0
  let B (r : ℕ) (ψ : DirichletCharacter ℂ r) := ∑ z∈F r ψ,W r ψ z
  have hb (r : ℕ) (hr : 0<r) (ψ : DirichletCharacter ℂ r) :
      B r ψ = highResidueAt a b F r ψ β*additiveWeight (u:ZMod q) (outerLift ψ) := by
    simp only [B,W,highResidueAt,dite_eq_left hr.ne',residue,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  have hc (χ : DirichletCharacter ℂ q) :
      outerLift (q:=q) χ.primitiveCharacter=χ := by
    rw [outerLift,dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hdiv :
      q.divisors = (Finset.Icc 1 P).filter (fun r => r∣q) := by
    ext r
    simp only [Nat.mem_divisors,mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨hr,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hr (NeZero.pos q),
        (Nat.le_of_dvd (NeZero.pos q) hr).trans hq⟩,hr⟩
    · rintro ⟨_,hr⟩
      exact ⟨hr,NeZero.ne q⟩
  let J (r : ℕ) (ψ : DirichletCharacter ℂ r) (z : ℂ) : ℂ :=
    if r∣q then W r ψ z else 0
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,B χ.conductor χ.primitiveCharacter := by
      unfold liftedHighResidue
      exact sum_congr rfl (fun χ _ => by
        rw [hb _ (Nat.pos_of_ne_zero χ.conductor_ne_zero),hc])
    _ = ∑ r∈q.divisors,∑ ψ∈(univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive),B r ψ := sum_by_conductor q B
    _ = ∑ r∈Finset.Icc 1 P,∑ ψ∈(univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive),∑ z∈F r ψ,J r ψ z := by
      rw [hdiv,Finset.sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : r∣q
      · simp [J,B,h]
      · simp [J,h]
    _ = ∑ i∈selected P F,J (i.1.1.val+1) i.1.2 i.2 :=
      (tagged_sum_reindex P F J).symm
    _ = _ := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [J,W,taggedResidueAt,order,dite_eq_left (Nat.add_one_ne_zero i.1.1.val),Complex.ofReal_natCast]

end GoldbachOuterHigh

end

section
open Finset Real OAI.Ostmann d7 aY.iw
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearExponent (σ : ℝ) : ℝ := (203/100:ℝ)*(1-σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearPairExponent (σ : ℝ) : ℝ :=
  (1+4/1000000)*nearExponent σ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_single_and_fixed_count :
  ∃C:ℝ,1≤C∧∀R T σ:ℝ,1≤R→1≤T→(999/1000:ℝ)≤σ→σ≤1→
   ∀S:Finset (PrimitiveComplexCharacter × ℂ),
   (∀i∈S,(i.1.modulus:ℝ)≤R)→(∀i∈S,|i.2.im| ≤T)→
   (∀i∈S,σ≤ i.2.re∧i.2.re≤1)→(∀i∈S,i.1.L i.2=0)→
   (∑i∈S,multiplicity i)≤C*R^(2*nearExponent σ)*T^(nearExponent σ)∧
   ∀q:ℕ,1≤q→(q:ℝ)≤R→
    (∑i∈S.filter (fun i=>i.1.modulus=q),multiplicity i)≤
     C*R^(nearExponent σ)*T^(nearExponent σ):=by
 obtain ⟨A,hA,aeV'⟩:=Binary13.rV.aiO
 obtain ⟨B,hB,hfixed'⟩:=Binary13.rV.aHI
 let C := 1+A+B
 have hC : 1≤C := by dsimp [C]; linarith
 have aeV (Q : ℕ) (hQ : 1≤Q) (T : ℝ) (hT : 1≤T) (σ : ℝ)
     (hσ : (999/1000:ℝ)≤σ) (hσ1 : σ≤1) (S : Finset (PrimitiveComplexCharacter × ℂ))
     (hmod : ∀ i ∈ S, i.1.modulus≤Q) (ht : ∀ i ∈ S, |i.2.im|≤T)
     (hβ : ∀ i ∈ S, σ ≤ i.2.re ∧ i.2.re≤1) (hz : ∀ i ∈ S, i.1.L i.2=0) :
     (∑ i∈S,multiplicity i)≤C*((Q:ℝ)^2*(T+1))^(nearExponent σ) :=
   (aeV' Q hQ T hT σ hσ hσ1 S hmod ht hβ hz).trans
     (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
 have hfixed (Q : ℕ) (hQ : 1≤Q) (T : ℝ) (hT : 1≤T) (σ : ℝ)
     (hσ : (999/1000:ℝ)≤σ) (hσ1 : σ≤1) (S : Finset (PrimitiveComplexCharacter × ℂ))
     (hmod : ∀ i ∈ S, i.1.modulus=Q) (ht : ∀ i ∈ S, |i.2.im|≤T)
     (hβ : ∀ i ∈ S, σ ≤ i.2.re ∧ i.2.re≤1) (hz : ∀ i ∈ S, i.1.L i.2=0) :
     (∑ i∈S,multiplicity i)≤C*((Q:ℝ)*(T+1))^(nearExponent σ) :=
   (hfixed' Q hQ T hT σ hσ hσ1 S hmod ht hβ hz).trans
     (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
 refine ⟨64*C,by nlinarith,?_⟩
 intro R T σ hR hT hσ hσ1 S hmod ht hβ hz
 have hR0:0<R:=zero_lt_one.trans_le hR
 have hT0:0<T:=zero_lt_one.trans_le hT
 have he0:0≤nearExponent σ:=by unfold nearExponent; linarith
 have he2:nearExponent σ≤2:=by unfold nearExponent; linarith
 let Q:ℕ:=⌈R⌉₊
 have hQ:1≤Q:=Nat.ceil_pos.mpr hR0
 have hQR:(Q:ℝ)≤2*R:=by
  have hh:=Nat.ceil_lt_add_one hR0.le
  dsimp [Q]
  linarith
 have hS:∀i∈S,i.1.modulus≤Q:=by
  intro i hi
  exact Nat.cast_le.mp ((hmod i hi).trans (Nat.le_ceil R))
 have hD:(Q:ℝ)^2*(T+1)≤8*R^2*T:=by
  have hsq:(Q:ℝ)^2≤(2*R)^2:=pow_le_pow_left₀ (by positivity) hQR 2
  have hh:=mul_le_mul hsq (show T+1≤2*T by linarith)
   (by linarith:0≤T+1) (sq_nonneg (2*R))
  nlinarith only [hh]
 constructor
 ·have hh:=aeV Q hQ T hT σ hσ hσ1 S hS ht hβ hz
  calc
   _≤C*((Q:ℝ)^2*(T+1))^(nearExponent σ):=hh
   _≤C*(8*R^2*T)^(nearExponent σ):=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hD he0) (by linarith)
   _≤C*(8^2*R^((2:ℝ)*nearExponent σ)*T^(nearExponent σ)):=
    mul_le_mul_of_nonneg_left (aY.gO.akQ (by norm_num) hR0 hT0 he2 2) (by linarith)
   _=_:=by norm_num; ring
 ·intro q hq hqR
  let F:=S.filter (fun i=>i.1.modulus=q)
  have hh:=hfixed q hq T hT σ hσ hσ1 F
   (fun i hi=>(mem_filter.mp hi).2)
   (fun i hi=>ht i (mem_filter.mp hi).1)
   (fun i hi=>hβ i (mem_filter.mp hi).1)
   (fun i hi=>hz i (mem_filter.mp hi).1)
  have hd:(q:ℝ)*(T+1)≤2*R*T:=by
   have h:=mul_le_mul hqR (show T+1≤2*T by linarith)
    (by linarith:0≤T+1) hR0.le
   nlinarith only [h]
  calc
   _≤C*((q:ℝ)*(T+1))^(nearExponent σ):=hh
   _≤C*(2*R*T)^(nearExponent σ):=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hd he0) (by linarith)
   _≤C*(2^2*R^(nearExponent σ)*T^(nearExponent σ)):=by
    have hp:=aY.gO.akQ (K:=2) (by norm_num) hR0 hT0 he2 1
    simp only [pow_one,Nat.cast_one,one_mul] at hp
    exact mul_le_mul_of_nonneg_left hp (by linarith)
   _≤_:=by
    have hpow:0≤R^(nearExponent σ)*T^(nearExponent σ):=by positivity
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem primitive_near_pair_count :
  ∃C:ℝ,1≤C∧∀R T U V σ τ:ℝ,
   1≤R→1≤T→1≤U→1≤V→
   (999/1000:ℝ)≤σ→σ≤1→(999/1000:ℝ)≤τ→τ≤1→
   ∀S W:Finset (PrimitiveComplexCharacter × ℂ),
   (∀i∈S,(i.1.modulus:ℝ)≤R)→(∀i∈S,|i.2.im| ≤T)→
   (∀i∈S,σ≤ i.2.re∧i.2.re≤1)→(∀i∈S,i.1.L i.2=0)→
   (∀j∈W,(j.1.modulus:ℝ)≤U)→(∀j∈W,|j.2.im| ≤V)→
   (∀j∈W,τ≤j.2.re∧j.2.re≤1)→(∀j∈W,j.1.L j.2=0)→
   (∑i∈S,∑j∈W,multiplicity i*multiplicity j*
    bY i.1.modulus j.1.modulus)≤
    C*R^(3*nearPairExponent σ/2)*T^(nearPairExponent σ)*
     U^(3*nearPairExponent τ/2)*V^(nearPairExponent τ):=by
 obtain ⟨A,hA,Cc⟩:=near_single_and_fixed_count
 let J:ℝ:=(mL (1/1000000))^2+1
 have hJ:1≤J:=by dsimp [J]; nlinarith [sq_nonneg (mL (1/1000000))]
 have hA4:1≤A^4:=one_le_pow₀ hA
 refine ⟨J*A^4,by nlinarith,?_⟩
 intro R T U V σ τ hR hT hU hV hσ hσ1 hτ hτ1 S W hm ht hβ hz hm' ht' hβ' hz'
 have hR0:0<R:=zero_lt_one.trans_le hR
 have hT0:0<T:=zero_lt_one.trans_le hT
 have hU0:0<U:=zero_lt_one.trans_le hU
 have hV0:0<V:=zero_lt_one.trans_le hV
 have he:0≤nearExponent σ:=by unfold nearExponent; linarith
 have hf:0≤nearExponent τ:=by unfold nearExponent; linarith
 obtain ⟨hS,hSf⟩:=Cc R T σ hR hT hσ hσ1 S hm ht hβ hz
 obtain ⟨hW,hWf⟩:=Cc U V τ hU hV hτ hτ1 W hm' ht' hβ' hz'
 have hS0:0≤∑i∈S,multiplicity i:=by
  exact sum_nonneg (fun i _=>Nat.cast_nonneg (analyticOrderNatAt i.1.L i.2))
 have hW0:0≤∑i∈W,multiplicity i:=by
  exact sum_nonneg (fun i _=>Nat.cast_nonneg (analyticOrderNatAt i.1.L i.2))
 let Mf:=A*R^(nearExponent σ)*T^(nearExponent σ)
 let Mg:=A*U^(nearExponent τ)*V^(nearExponent τ)
 have hMf:1≤Mf:=by
  dsimp only [Mf]
  have hh:=mul_le_mul
   (mul_le_mul hA (one_le_rpow hR he) zero_le_one (zero_le_one.trans hA))
   (one_le_rpow hT he) zero_le_one
   (mul_nonneg (zero_le_one.trans hA) (rpow_nonneg hR0.le _))
  simpa only [one_mul] using hh
 have hMg:1≤Mg:=by
  dsimp only [Mg]
  have hh:=mul_le_mul
   (mul_le_mul hA (one_le_rpow hU hf) zero_le_one (zero_le_one.trans hA))
   (one_le_rpow hV hf) zero_le_one
   (mul_nonneg (zero_le_one.trans hA) (rpow_nonneg hU0.le _))
  simpa only [one_mul] using hh
 have hh:=TA (by norm_num:(0:ℝ)<1/1000000)
  (by norm_num:(1/1000000:ℝ)≤1) S W
  (fun i=>i.1.modulus) (fun i=>i.1.modulus)
  (fun i=>analyticOrderNatAt i.1.L i.2) (fun i=>analyticOrderNatAt i.1.L i.2)
  (fun i _=>i.1.positive) (fun i _=>i.1.positive) Mf Mg hMf hMg
  (by
   intro q hq
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
   simpa only [nC,Nat.cast_sum,d7.multiplicity] using
    hSf i.1.modulus i.1.positive (hm i hi))
  (by
   intro q hq
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
   simpa only [nC,Nat.cast_sum,d7.multiplicity] using
    hWf i.1.modulus i.1.positive (hm' i hi))
 rw [show (1/2:ℝ)+2*(1/1000000)=1/2+2/1000000 by ring] at hh
 change (∑i∈S,∑j∈W,multiplicity i*multiplicity j*
  bY i.1.modulus j.1.modulus)≤
  J*(Mf*(∑i∈S,multiplicity i)*Mg*(∑j∈W,multiplicity j))^(1/2+2/1000000:ℝ) at hh
 have hinside:Mf*(∑i∈S,multiplicity i)*Mg*(∑j∈W,multiplicity j)≤
   Mf*(A*R^(2*nearExponent σ)*T^(nearExponent σ))*
    Mg*(A*U^(2*nearExponent τ)*V^(nearExponent τ)):=by
  gcongr
 calc
  _≤J*(Mf*(∑i∈S,multiplicity i)*Mg*(∑j∈W,multiplicity j))^(1/2+2/1000000:ℝ):=hh
  _≤J*(Mf*(A*R^(2*nearExponent σ)*T^(nearExponent σ))*
    Mg*(A*U^(2*nearExponent τ)*V^(nearExponent τ)))^(1/2+2/1000000:ℝ):=by
   exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hinside (by norm_num)) (by linarith)
  _≤J*(A^4*R^(3*nearPairExponent σ/2)*T^(nearPairExponent σ)*
    U^(3*nearPairExponent τ/2)*V^(nearPairExponent τ)):=by
   exact mul_le_mul_of_nonneg_left
    (ahD hA hR0 hT0 hU0 hV0) (by linarith)
  _=_:=by ring

end GoldbachOuterSkirt
end

section
open Finset
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def prefixLaplaceFactor (a H : ℝ) : ℝ :=
  Real.exp (a+(a-1)*(H+1))/(Real.exp (a-1)-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem prefixLaplaceFactor_pos {a H : ℝ} (ha : 1<a) :
    0 < prefixLaplaceFactor a H := by
  have h := Real.one_lt_exp_iff.mpr (sub_pos.mpr ha)
  exact div_pos (Real.exp_pos _) (sub_pos.mpr h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem laplace_prefix_le {ι : Type*} (S : Finset ι) (u c : ι → ℝ)
    {a H C : ℝ} (ha : 1 < a) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ H)
    (hcount : ∀ t ≥ 0, (∑ i ∈ S.filter (fun i => u i ≤ t),c i) ≤ C*Real.exp (a*t)) :
    (∑ i ∈ S,c i*Real.exp (-u i)) ≤ C*prefixLaplaceFactor a H := by
  classical
  let N := ⌊H⌋₊+1
  let bin (i : ι) := ⌊u i⌋₊
  let r := Real.exp (a-1)
  have hmap : (S:Set ι).MapsTo bin (range N) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hu i hi).2))
  have hloc (k : ℕ) (i : ι) (hi : i ∈ S.filter (fun i => bin i = k)) :
      (k:ℝ) ≤ u i ∧ u i ≤ (k:ℝ)+1 := by
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    have h₁ : (bin i:ℝ) ≤ u i := Nat.floor_le (hu i hi).1
    have h₂ : u i < (bin i:ℝ)+1 := Nat.lt_floor_add_one _
    simpa only [hk] using And.intro h₁ h₂.le
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (sub_pos.mpr ha)
  have hb (k : ℕ) : (∑ i ∈ S.filter (fun i => bin i = k),c i) ≤ C*Real.exp (a*((k:ℝ)+1)) := by
    have hsub : S.filter (fun i => bin i = k) ⊆ S.filter (fun i => u i ≤ (k:ℝ)+1) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(hloc k i hi).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hc i (mem_filter.mp hi).1)).trans
      (hcount _ (by positivity))
  have hN : (N:ℝ) ≤ H+1 := by simpa only [N,Nat.cast_add,Nat.cast_one] using add_le_add_left (Nat.floor_le hH) 1
  have hsum : ∑ k ∈ range N,r^k ≤ Real.exp ((a-1)*(H+1))/(r-1) := by
    rw [geom_sum_eq hr.ne']
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
    calc
      _ ≤ r^N := by linarith
      _ = Real.exp ((a-1)*(N:ℝ)) := by dsimp only [r]; rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr ha.le))
  calc
    _ = ∑ k ∈ range N,∑ i ∈ S.filter (fun i => bin i = k),c i*Real.exp (-u i) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ range N,(C*Real.exp a)*r^k := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ i ∈ S.filter (fun i => bin i = k),c i*Real.exp (-(k:ℝ)) := by
          apply sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hloc k i hi).1))
            (hc i (mem_filter.mp hi).1)
        _ = (∑ i ∈ S.filter (fun i => bin i = k),c i)*Real.exp (-(k:ℝ)) := (sum_mul ..).symm
        _ ≤ C*Real.exp (a*((k:ℝ)+1))*Real.exp (-(k:ℝ)) :=
          mul_le_mul_of_nonneg_right (hb k) (Real.exp_pos _).le
        _ = _ := by
          dsimp only [r]
          simp only [← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
          congr 2
          ring
    _ = (C*Real.exp a)*∑ k ∈ range N,r^k := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      unfold prefixLaplaceFactor
      rw [Real.exp_add]
      dsimp only [r]
      ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem double_laplace_prefix_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (c : ι → κ → ℝ)
    {a b H K C : ℝ} (ha : 1<a) (hb : 1<b) (hH : 0≤H) (hK : 0≤K) (hC : 0≤C)
    (hc : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ c i j)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ H) (hv : ∀ j ∈ T, 0 ≤ v j ∧ v j ≤ K)
    (hcount : ∀ x ≥ 0, ∀ y ≥ 0,
      (∑ i ∈ S.filter (fun i => u i ≤ x),∑ j ∈ T.filter (fun j => v j ≤ y),c i j) ≤
        C*Real.exp (a*x+b*y)) :
    (∑ i ∈ S,∑ j ∈ T,c i j*Real.exp (-u i-v j)) ≤
      C*prefixLaplaceFactor a H*prefixLaplaceFactor b K := by
  classical
  let f (j : κ) := ∑ i ∈ S,c i j*Real.exp (-u i)
  have hf (j : κ) (hj : j ∈ T) : 0 ≤ f j :=
    sum_nonneg fun i hi => mul_nonneg (hc i hi j hj) (Real.exp_pos _).le
  have hC' : 0 ≤ C*prefixLaplaceFactor a H :=
    mul_nonneg hC (prefixLaplaceFactor_pos (H:=H) ha).le
  have hcount' (y : ℝ) (hy : 0 ≤ y) :
      (∑ j ∈ T.filter (fun j => v j ≤ y),f j) ≤
        (C*prefixLaplaceFactor a H)*Real.exp (b*y) := by
    let G (i : ι) := ∑ j ∈ T.filter (fun j => v j ≤ y),c i j
    have hg (i : ι) (hi : i ∈ S) : 0 ≤ G i :=
      sum_nonneg fun j hj => hc i hi j (mem_filter.mp hj).1
    have hG (x : ℝ) (hx : 0 ≤ x) :
        (∑ i ∈ S.filter (fun i => u i ≤ x),G i) ≤
          (C*Real.exp (b*y))*Real.exp (a*x) := by
      have hh := hcount x hx y hy
      rw [Real.exp_add] at hh
      exact hh.trans_eq (by ring)
    calc
      _ = ∑ i ∈ S,G i*Real.exp (-u i) := by
        dsimp only [f,G]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_mul ..).symm
      _ ≤ (C*Real.exp (b*y))*prefixLaplaceFactor a H :=
        laplace_prefix_le S u G ha hH (by positivity) hg hu hG
      _ = _ := by ring
  have he : (∑ i ∈ S,∑ j ∈ T,c i j*Real.exp (-u i-v j)) =
      ∑ j ∈ T,f j*Real.exp (-v j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [show f j*Real.exp (-v j) = ∑ i ∈ S,c i j*Real.exp (-u i)*Real.exp (-v j)
      from sum_mul ..]
    apply sum_congr rfl
    intro i hi
    rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
  rw [he]
  exact laplace_prefix_le T v f hb hK hC' hf hv hcount'

end GoldbachOuterSkirt
end

section
open Finset Real OAI.Ostmann d7 aY.iw
open scoped BigOperators Classical

namespace GoldbachOuterSkirt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_count_factor_le {X R T a x σ : ℝ} (hX : 1 < X)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hσ : σ ≤ 1)
    (hgeo : (1+4/1000000)*(203/100:ℝ)*(3/2 * Real.log R+Real.log T) ≤ a*Real.log X)
    (hx : (1-σ)*Real.log X ≤ x) (ha : 0 ≤ a) :
    R^(3*nearPairExponent σ/2)*T^(nearPairExponent σ) ≤ Real.exp (a*x) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hR),Real.rpow_def_of_pos (zero_lt_one.trans_le hT),
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right hgeo (sub_nonneg.mpr hσ)
  have h2 := mul_le_mul_of_nonneg_left hx ha
  unfold nearPairExponent nearExponent
  linarith only [h1,h2]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weighted_primitive_near_pair_mass :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X R T U V a b H K : ℝ},
      1 < X → 1 ≤ R → 1 ≤ T → 1 ≤ U → 1 ≤ V →
      1 < a → 1 < b → 0 ≤ H → 0 ≤ K →
      H ≤ Real.log X/1000 → K ≤ Real.log X/1000 →
      (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log R+Real.log T) ≤ a*Real.log X →
      (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log U+Real.log V) ≤ b*Real.log X →
      ∀ (S W : Finset (PrimitiveComplexCharacter × ℂ)),
      (∀ i ∈ S,(i.1.modulus:ℝ) ≤ R) → (∀ i ∈ S,|i.2.im| ≤ T) →
      (∀ i ∈ S, 0 ≤ (1-i.2.re)*Real.log X ∧ (1-i.2.re)*Real.log X ≤ H) →
      (∀ i ∈ S,i.1.L i.2 = 0) →
      (∀ j ∈ W,(j.1.modulus:ℝ) ≤ U) → (∀ j ∈ W,|j.2.im| ≤ V) →
      (∀ j ∈ W, 0 ≤ (1-j.2.re)*Real.log X ∧ (1-j.2.re)*Real.log X ≤ K) →
      (∀ j ∈ W,j.1.L j.2 = 0) →
      (∑ i ∈ S,∑ j ∈ W, multiplicity i*multiplicity j*bY i.1.modulus j.1.modulus *
        Real.exp (-(1-i.2.re)*Real.log X-(1-j.2.re)*Real.log X)) ≤
          C*prefixLaplaceFactor a H*prefixLaplaceFactor b K := by
  obtain ⟨C,hC,hdensity⟩ := primitive_near_pair_count
  refine ⟨C,hC,?_⟩
  intro X R T U V a b H K hX hR hT hU hV ha hb hH hK hH' hK' hGeo hGeo'
    S W hm ht hδ hz hm' ht' hδ' hz'
  let logX := Real.log X
  have hlog := Real.log_pos hX
  let u (i : PrimitiveComplexCharacter × ℂ) := (1-i.2.re)*logX
  let v (j : PrimitiveComplexCharacter × ℂ) := (1-j.2.re)*logX
  let c (i j : PrimitiveComplexCharacter × ℂ) :=
    multiplicity i*multiplicity j*bY i.1.modulus j.1.modulus
  have hc (i : PrimitiveComplexCharacter × ℂ) (_ : i ∈ S)
      (j : PrimitiveComplexCharacter × ℂ) (_ : j ∈ W) : 0 ≤ c i j := by
    dsimp only [c]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (s8 _ _)
  have hcount (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) :
      (∑ i ∈ S.filter (fun i => u i ≤ x),∑ j ∈ W.filter (fun j => v j ≤ y),c i j) ≤
        C*Real.exp (a*x+b*y) := by
    let σ := 1-min H x/logX
    let τ := 1-min K y/logX
    have hσD : min H x/logX ≤ 1/1000 := (div_le_iff₀ hlog).mpr (by
      have hh := (min_le_left H x).trans hH'
      linarith)
    have hτD : min K y/logX ≤ 1/1000 := (div_le_iff₀ hlog).mpr (by
      have hh := (min_le_left K y).trans hK'
      linarith)
    have hσ : (999/1000:ℝ) ≤ σ := by dsimp only [σ]; linarith
    have hτ : (999/1000:ℝ) ≤ τ := by dsimp only [τ]; linarith
    have hσ1 : σ ≤ 1 := sub_le_self _ (div_nonneg (le_min hH hx) hlog.le)
    have hτ1 : τ ≤ 1 := sub_le_self _ (div_nonneg (le_min hK hy) hlog.le)
    have hβ (i : PrimitiveComplexCharacter × ℂ) (hi : i ∈ S.filter (fun i => u i ≤ x)) :
        σ ≤ i.2.re ∧ i.2.re ≤ 1 := by
      obtain ⟨hiS,hiX⟩ := mem_filter.mp hi
      have hUpper : (1-i.2.re)*logX ≤ min H x := le_min (hδ i hiS).2 hiX
      have hLower : 0 ≤ (1-i.2.re) := nonneg_of_mul_nonneg_left (hδ i hiS).1 hlog
      have hle := (le_div_iff₀ hlog).mpr hUpper
      exact ⟨by dsimp only [σ]; linarith,by linarith⟩
    have hβ' (j : PrimitiveComplexCharacter × ℂ) (hj : j ∈ W.filter (fun j => v j ≤ y)) :
        τ ≤ j.2.re ∧ j.2.re ≤ 1 := by
      obtain ⟨hjW,hjY⟩ := mem_filter.mp hj
      have hUpper : (1-j.2.re)*logX ≤ min K y := le_min (hδ' j hjW).2 hjY
      have hLower : 0 ≤ (1-j.2.re) := nonneg_of_mul_nonneg_left (hδ' j hjW).1 hlog
      have hle := (le_div_iff₀ hlog).mpr hUpper
      exact ⟨by dsimp only [τ]; linarith,by linarith⟩
    have hσX : (1-σ)*logX ≤ x := by
      have ht : (1-σ)*logX = min H x := by
        rw [show 1-σ = min H x/logX by dsimp only [σ]; ring,div_mul_cancel₀ _ hlog.ne']
      rw [ht]
      exact min_le_right _ _
    have hτX : (1-τ)*logX ≤ y := by
      have ht : (1-τ)*logX = min K y := by
        rw [show 1-τ = min K y/logX by dsimp only [τ]; ring,div_mul_cancel₀ _ hlog.ne']
      rw [ht]
      exact min_le_right _ _
    have hh := hdensity R T U V σ τ hR hT hU hV hσ hσ1 hτ hτ1
      (S.filter (fun i => u i ≤ x)) (W.filter (fun j => v j ≤ y))
      (fun i hi => hm i (mem_filter.mp hi).1) (fun i hi => ht i (mem_filter.mp hi).1)
      hβ (fun i hi => hz i (mem_filter.mp hi).1) (fun j hj => hm' j (mem_filter.mp hj).1)
      (fun j hj => ht' j (mem_filter.mp hj).1) hβ' (fun j hj => hz' j (mem_filter.mp hj).1)
    have h1 := near_count_factor_le hX hR hT hσ1 hGeo hσX (by linarith)
    have h2 := near_count_factor_le hX hU hV hτ1 hGeo' hτX (by linarith)
    refine hh.trans ?_
    rw [Real.exp_add]
    calc
      _ = C*(R^(3*nearPairExponent σ/2)*T^(nearPairExponent σ))*
          (U^(3*nearPairExponent τ/2)*V^(nearPairExponent τ)) := by ring
      _ ≤ C*Real.exp (a*x)*Real.exp (b*y) := by gcongr <;> positivity
      _ = _ := by ring
  have hsum := double_laplace_prefix_le S W u v c ha hb hH hK (by linarith) hc hδ hδ' hcount
  refine le_trans ?_ hsum
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp only [u,v,c]
  congr 2
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_pair_low_height_scale {X R T : ℝ} (hX : 1 < X) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hR' : R ≤ X^(1/3:ℝ)) (hT' : T ≤ X^(1/1000:ℝ)) :
    (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log R+Real.log T) ≤ (51/50:ℝ)*Real.log X := by
  have hX0 := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hR) hR'
  have h₂ := Real.log_le_log (zero_lt_one.trans_le hT) hT'
  rw [Real.log_rpow hX0] at h₁ h₂
  linarith only [h₁,h₂,hlog]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem prefixLaplaceFactor_logarithmic {X a c : ℝ} (hX : 1 < X) :
    prefixLaplaceFactor a (c*Real.log (Real.log X)) =
      (Real.exp (2*a-1)/(Real.exp (a-1)-1))*(Real.log X)^((a-1)*c) := by
  unfold prefixLaplaceFactor
  rw [Real.rpow_def_of_pos (Real.log_pos hX),show a+(a-1)*(c*Real.log (Real.log X)+1) =
    (2*a-1)+Real.log (Real.log X)*((a-1)*c) by ring,Real.exp_add]
  ring

end GoldbachOuterSkirt
end

section
namespace GoldbachOuterSkirt

open Finset Filter Real Goldbach GoldbachTwistedMellin GoldbachRectDensity OAI.Ostmann d7 aY.iw
open scoped BigOperators Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearTagPairMass {P : ℕ} (n : ℝ) (S W : Finset (ZeroTag P)) : ℝ :=
  ∑ i∈S,∑ j∈W,GoldbachRectDensity.order i*GoldbachRectDensity.order j*aY.iw.bY (i.1.1.val+1) (j.1.1.val+1) *
    n^(i.2.re-1)*n^(j.2.re-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weighted_near_tag_pair_mass :
    ∃ C : ℝ,1 ≤ C ∧ ∀ {n T V a b H K : ℝ} {P : ℕ},
      1<n → (P:ℝ) ≤ n^(1/3:ℝ) → 1 ≤ T → 1 ≤ V → 1<a → 1<b → 0 ≤ H → 0 ≤ K →
      H ≤ Real.log n/1000 → K ≤ Real.log n/1000 →
      (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log (n^(1/3:ℝ))+Real.log T)  ≤  a*Real.log n →
      (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log (n^(1/3:ℝ))+Real.log V)  ≤  b*Real.log n →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (S W : Finset (ZeroTag P)),
      S⊆selectedNonprincipal P F → W⊆selectedNonprincipal P F →
      (∀ i∈S, |i.2.im| ≤ T ∧
        0 ≤ (1-i.2.re)*Real.log n ∧ (1-i.2.re)*Real.log n ≤ H ∧ regularizedL i.1.2 i.2=0) →
      (∀ j∈W, |j.2.im| ≤ V ∧
        0 ≤ (1-j.2.re)*Real.log n ∧ (1-j.2.re)*Real.log n ≤ K ∧ regularizedL j.1.2 j.2=0) →
      nearTagPairMass n S W  ≤  C*prefixLaplaceFactor a H*prefixLaplaceFactor b K := by
  obtain ⟨C,hC,hW⟩ := weighted_primitive_near_pair_mass
  refine ⟨C,hC,?_⟩
  intro n T V a b H K P hn hP hT hV ha hb hH hK hH' hK' hScaleS hScaleW F S W hS hW' hGS hGW
  let Q := n^(1/3:ℝ)
  have hn0 := zero_lt_one.trans hn
  have hQ : 1 ≤ Q := Real.one_le_rpow hn.le (by norm_num)
  let fam {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) (i : U) :
      ↥(nonprincipalFamily P) := ⟨i.val.1,(mem_sigma.mp (hU i.property)).1⟩
  let f {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) (i : U) :
      PrimitiveComplexCharacter × ℂ := (familyCharacter (fam hU i),i.val.2)
  have hInj {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) :
      Function.Injective (f hU) := by
    intro i j he
    have hc := familyCharacter_injective P (congrArg Prod.fst he)
    exact Subtype.ext (Sigma.ext (congrArg Subtype.val hc) (heq_of_eq (congrArg Prod.snd he)))
  let sEmb : S ↪ (PrimitiveComplexCharacter × ℂ) := ⟨f hS,hInj hS⟩
  let wEmb : W ↪ (PrimitiveComplexCharacter × ℂ) := ⟨f hW',hInj hW'⟩
  let SS := S.attach.map sEmb
  let WW := W.attach.map wEmb
  have hm {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) (i : U) :
      ((f hU i).1.modulus:ℝ) ≤ Q := (Nat.cast_le.mpr i.val.1.1.isLt).trans hP
  have hL {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) (i : U) :
      (f hU i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (fam hU i).property).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    exact (if_neg hne).symm
  have hOrd {U : Finset (ZeroTag P)} (hU : U⊆selectedNonprincipal P F) (i : U) :
      d7.multiplicity (f hU i) = GoldbachRectDensity.order i.val := by
    dsimp only [d7.multiplicity,GoldbachRectDensity.order]
    rw [hL hU i]
  have hMS (i : PrimitiveComplexCharacter × ℂ) (hi : i∈SS) :
      (i.1.modulus:ℝ) ≤ Q ∧ |i.2.im| ≤ T ∧ 0 ≤ (1-i.2.re)*Real.log n ∧
        (1-i.2.re)*Real.log n ≤ H ∧ i.1.L i.2=0 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    have he := hGS i.val i.property
    exact ⟨hm hS i,he.1,he.2.1,he.2.2.1,by
      change (f hS i).1.L i.val.2=0
      rw [hL hS i]
      exact he.2.2.2⟩
  have hMW (i : PrimitiveComplexCharacter × ℂ) (hi : i∈WW) :
      (i.1.modulus:ℝ) ≤ Q ∧ |i.2.im| ≤ V ∧ 0 ≤ (1-i.2.re)*Real.log n ∧
        (1-i.2.re)*Real.log n ≤ K ∧ i.1.L i.2=0 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    have he := hGW i.val i.property
    exact ⟨hm hW' i,he.1,he.2.1,he.2.2.1,by change (f hW' i).1.L i.val.2=0; rw [hL hW' i]; exact he.2.2.2⟩
  have hh := hW hn hQ hT hQ hV ha hb hH hK hH' hK' hScaleS hScaleW SS WW
    (fun i hi => (hMS i hi).1) (fun i hi => (hMS i hi).2.1)
    (fun i hi => ⟨(hMS i hi).2.2.1,(hMS i hi).2.2.2.1⟩) (fun i hi => (hMS i hi).2.2.2.2)
    (fun i hi => (hMW i hi).1) (fun i hi => (hMW i hi).2.1)
    (fun i hi => ⟨(hMW i hi).2.2.1,(hMW i hi).2.2.2.1⟩) (fun i hi => (hMW i hi).2.2.2.2)
  refine le_trans ?_ hh
  apply le_of_eq
  unfold nearTagPairMass
  rw [show SS=S.attach.map sEmb from rfl,Finset.sum_map,←Finset.sum_attach (s:=S)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show WW=W.attach.map wEmb from rfl,Finset.sum_map,←Finset.sum_attach (s:=W)]
  apply Finset.sum_congr rfl
  intro j _
  change GoldbachRectDensity.order i.val*GoldbachRectDensity.order j.val*aY.iw.bY (i.val.1.1.val+1) (j.val.1.1.val+1) *
      n^(i.val.2.re-1)*n^(j.val.2.re-1) =
    d7.multiplicity (f hS i)*d7.multiplicity (f hW' j)*aY.iw.bY (i.val.1.1.val+1) (j.val.1.1.val+1) *
      Real.exp (-(1-i.val.2.re)*Real.log n-(1-j.val.2.re)*Real.log n)
  have he : -(1-i.val.2.re)*Real.log n-(1-j.val.2.re)*Real.log n =
      Real.log n*(i.val.2.re-1)+Real.log n*(j.val.2.re-1) := by ring
  rw [hOrd hS i,hOrd hW' j,Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,he,Real.exp_add]
  ring

end GoldbachOuterSkirt
end

section
namespace GoldbachOuterSkirt

open Finset Filter Real Goldbach GoldbachTwistedMellin GoldbachRectDensity GoldbachOuterFar GoldbachOuterHigh
  Asymptotics OAI.Ostmann d7 aY.iw
open scoped BigOperators Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_width_eventually :
    ∀ᶠ n : ℕ in atTop, 1<Real.log (n:ℝ) ∧
      0  ≤  20*Real.log (Real.log (n:ℝ)) ∧ 20*Real.log (Real.log (n:ℝ))  ≤  Real.log (n:ℝ)/1000 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ)<1/20000 by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop (1:ℝ)),ht.eventually hh] with n hL hD
  change 1<Real.log (n:ℝ) at hL
  have hLL := Real.log_nonneg hL.le
  change ‖(Real.log (Real.log (n:ℝ)))^(1:ℝ)‖ ≤ (1/20000:ℝ)*‖(Real.log (n:ℝ))^(1:ℝ)‖ at hD
  have hSmall : Real.log (Real.log (n:ℝ))  ≤  (1/20000:ℝ)*Real.log (n:ℝ) := by
    simpa only [Real.rpow_one,Real.norm_of_nonneg hLL,Real.norm_of_nonneg (zero_le_one.trans hL.le)] using hD
  exact ⟨hL,mul_nonneg (by norm_num) hLL,by linarith only [hSmall]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_tag_count_scale {n T v a : ℝ} (hn : 1<n)
    (hT : 1  ≤  T) (hT' : T  ≤  n^v)
    (ha : (1+4/1000000)*(203/100:ℝ)*(1/2+v)  ≤  a) :
    (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log (n^(1/3:ℝ))+Real.log T)  ≤  a*Real.log n := by
  have hn0 := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  have hh := Real.log_le_log (zero_lt_one.trans_le hT) hT'
  rw [Real.log_rpow hn0]
  rw [Real.log_rpow hn0] at hh
  have h := mul_le_mul_of_nonneg_right ha hL.le
  linarith only [hh,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def nearTagConstant (a : ℝ) : ℝ :=
  Real.exp (2*a-1)/(Real.exp (a-1)-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem nearTagConstant_pos {a : ℝ} (ha : 1<a) : 0<nearTagConstant a := by
  unfold nearTagConstant
  exact div_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr ha)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_tag_pair_mass_eventually :
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (P : ℕ), (P:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (S W : Finset (ZeroTag P)),
      S⊆selectedNonprincipal P F → W⊆selectedNonprincipal P F →
      (∀ i∈S, farCutoff n ≤ i.2.re ∧ i.2.re ≤ 1 ∧ regularizedL i.1.2 i.2=0) →
      (∀ j∈W, farCutoff n ≤ j.2.re ∧ j.2.re ≤ 1 ∧ regularizedL j.1.2 j.2=0) →
      ((∀ i∈S, |i.2.im| ≤ (Real.log n)^200) → (∀ j∈W, |j.2.im| ≤ (Real.log n)^200) →
        nearTagPairMass n S W ≤ C₀*(Real.log (n:ℝ))^(16/25:ℝ)) ∧
      ((∀ i∈S, |i.2.im| ≤ (n:ℝ)^(501/1000:ℝ)) → (∀ j∈W, |j.2.im| ≤ (n:ℝ)^(501/1000:ℝ)) →
        nearTagPairMass n S W ≤ C₁*(Real.log (n:ℝ))^80) := by
  obtain ⟨C,hC,hBound⟩ := weighted_near_tag_pair_mass
  let a₀ : ℝ := 127/125
  let a₁ : ℝ := 3
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have ha₀ : 1<a₀ := by norm_num [a₀]
  have ha₁ : 1<a₁ := by norm_num [a₁]
  refine ⟨C*(nearTagConstant a₀)^2,C*(nearTagConstant a₁)^2,
    mul_pos hC0 (pow_pos (nearTagConstant_pos ha₀) _),
    mul_pos hC0 (pow_pos (nearTagConstant_pos ha₁) _),?_⟩
  have hLg := log_rpow_eventually_le 200 (show (0:ℝ)<1/10000 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),near_width_eventually,hLg]
    with n hn hWidth hLg P hP F S W hS hW hZS hZW
  obtain ⟨hL,hH0,hH⟩ := hWidth
  let x : ℝ := n
  let L := Real.log x
  let H := 20*Real.log L
  have hn1 : 1<x := by
    change (1:ℝ)<(n:ℝ)
    exact_mod_cast (show 1<n by omega)
  have hL0 : 0<L := Real.log_pos hn1
  have hGap (z : ℂ) (hFar : farCutoff x ≤ z.re) (hRe : z.re ≤ 1) :
      0 ≤ (1-z.re)*L ∧ (1-z.re)*L ≤ H := by
    refine ⟨mul_nonneg (sub_nonneg.mpr hRe) hL0.le,?_⟩
    apply (le_div_iff₀ hL0).1
    unfold farCutoff at hFar
    change (1-z.re) ≤ 20*Real.log (Real.log x)/Real.log x
    linarith only [hFar]
  have hRaw (T a : ℝ) (hT : 1 ≤ T) (ha : 1<a)
      (hGeo : (1+4/1000000)*(203/100:ℝ)*(3/2*Real.log (x^(1/3:ℝ))+Real.log T) ≤ a*L)
      (hTS : ∀i∈S,|i.2.im| ≤ T) (hTW : ∀j∈W,|j.2.im| ≤ T) :
      nearTagPairMass x S W ≤ (C*(nearTagConstant a)^2)*L^(2*((a-1)*20)) := by
    have hh := hBound hn1 hP hT hT ha ha hH0 hH0 hH hH hGeo hGeo F S W hS hW
      (fun i hi => ⟨hTS i hi,(hGap i.2 (hZS i hi).1 (hZS i hi).2.1).1,
        (hGap i.2 (hZS i hi).1 (hZS i hi).2.1).2,(hZS i hi).2.2⟩)
      (fun j hj => ⟨hTW j hj,(hGap j.2 (hZW j hj).1 (hZW j hj).2.1).1,
        (hGap j.2 (hZW j hj).1 (hZW j hj).2.1).2,(hZW j hj).2.2⟩)
    have he : prefixLaplaceFactor a H = nearTagConstant a * L^((a-1)*20) :=
      prefixLaplaceFactor_logarithmic hn1
    refine hh.trans_eq ?_
    rw [he]
    calc
      _ = (C*(nearTagConstant a)^2)*(L^((a-1)*20)*L^((a-1)*20)) := by ring
      _ = _ := by rw [←Real.rpow_add hL0]; congr 2; ring
  constructor
  · intro hTS hTW
    have hT0 : 1 ≤ L^200 := one_le_pow₀ hL.le
    have hTP : L^200 ≤ x^(1/10000:ℝ) := by simpa only [one_mul] using hLg
    have hG := near_tag_count_scale (a:=a₀) hn1 hT0 hTP (by norm_num [a₀])
    have hh := hRaw (L^200) a₀ hT0 ha₀ hG hTS hTW
    have he : 2*((a₀-1)*20)=16/25 := by norm_num [a₀]
    rwa [he] at hh
  · intro hTS hTW
    have hT0 : 1 ≤ x^(501/1000:ℝ) := Real.one_le_rpow hn1.le (by norm_num)
    have hG := near_tag_count_scale (v:=501/1000) (a:=a₁) hn1 hT0 le_rfl (by norm_num [a₁])
    have hh := hRaw (x^(501/1000:ℝ)) a₁ hT0 ha₁ hG hTS hTW
    have he : 2*((a₁-1)*20)=80 := by norm_num [a₁]
    simpa only [he,Real.rpow_ofNat,L,x] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem principal_near_empty_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, (1/2:ℝ) ≤ z.re → farCutoff n ≤ z.re →
      |z.im| ≤ (n:ℝ)^(501/1000:ℝ) → regularizedL (1:DirichletCharacter ℂ 1) z≠0 := by
  filter_upwards [regularized_zeta_gap_eventually,near_width_eventually,eventually_ge_atTop (2:ℕ)]
    with n hP hWidth hn z hRe hFar hIm hZ
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hLp := Real.log_pos hn1
  have hLL : 0<Real.log (Real.log (n:ℝ)) := Real.log_pos hWidth.1
  have hCap : (n:ℝ)^(501/1000:ℝ) ≤ (n:ℝ)^2 := by
    rw [←Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
  have hZ' := hP z hRe (hIm.trans hCap) hZ
  have hGap : 20*Real.log (Real.log (n:ℝ))/Real.log (n:ℝ) <
      V1l.V2j 100 (n:ℝ) := by
    unfold V1l.V2j
    apply div_lt_div_of_pos_right _ hLp
    norm_num
    linarith only [hLL]
  unfold farCutoff at hFar
  linarith only [hGap,hFar,hZ']

end GoldbachOuterSkirt
end

section
namespace GoldbachOuterSkirt

open Filter Real Asymptotics GoldbachOuterFar

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_real_power_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ x s : ℝ,
      (n:ℝ)/(Real.log n)^100 ≤ x → farCutoff n ≤ s → s ≤ 1 →
      x^(s-1) ≤ 2*(n:ℝ)^(s-1) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : 0<Real.log (2:ℝ)/2000 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hO := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).bound hc
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually hO,
    ht.eventually (eventually_ge_atTop (1:ℝ))] with n hn hO hLog x s hX hS hS'
  let N : ℝ := n
  let L := Real.log N
  have hN : 0<N := Nat.cast_pos.mpr (show 0<n by omega)
  change 1 ≤ L at hLog
  have hL := zero_lt_one.trans_le hLog
  have hLL := Real.log_nonneg hLog
  have hO' : (Real.log L)^2 ≤ (Real.log (2:ℝ)/2000)*L := by
    change ‖(Real.log L)^(2:ℝ)‖ ≤ (Real.log (2:ℝ)/2000)*‖L^(1:ℝ)‖ at hO
    simpa only [Real.rpow_ofNat,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hL.le] using hO
  have hSlo : 1-s ≤ 20*Real.log L/L := by
    unfold farCutoff at hS
    dsimp only [L,N]
    linarith only [hS]
  have hPow : L^(100*(1-s)) ≤ 2 := by
    rw [Real.rpow_def_of_pos hL,←Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    calc
      _ = (100*Real.log L)*(1-s) := by ring
      _ ≤ (100*Real.log L)*(20*Real.log L/L) :=
        mul_le_mul_of_nonneg_left hSlo (mul_nonneg (by norm_num) hLL)
      _ = 2000*(Real.log L)^2/L := by ring
      _  ≤  _ := by
        apply (div_le_iff₀ hL).2
        nlinarith only [mul_le_mul_of_nonneg_left hO' (show 0 ≤ (2000:ℝ) by norm_num)]
  change x^(s-1) ≤ 2*N^(s-1)
  calc
    _  ≤  (N/L^100)^(s-1) := Real.rpow_le_rpow_of_nonpos (by positivity) hX (sub_nonpos.mpr hS')
    _ = N^(s-1)*L^(100*(1-s)) := by
      rw [Real.div_rpow hN.le (pow_nonneg hL.le _),←Real.rpow_natCast_mul hL.le,
        div_eq_mul_inv,←Real.rpow_neg hL.le]
      congr 2
      push_cast
      ring
    _  ≤  _ := (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hN.le _)).trans_eq (mul_comm ..)

end GoldbachOuterSkirt
end

section

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

namespace GoldbachOuterOscillation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The multiplier R(y) = y/(L²+y²) stays finite as the phase slope crosses zero. -/
private noncomputable def D (L y : ℝ) := L^2+y^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def R (L y : ℝ) := y / D L y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def R' (L y : ℝ) := (L^2-y^2) / (D L y)^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def J (L y : ℝ) := Real.arctan (y/L) / L
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def wave (y : ℝ) := Complex.exp ((y:ℂ)*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem D_pos {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 < D L y := by unfold D; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem R_deriv {L : ℝ} (hL : 0 < L) (y : ℝ) : HasDerivAt (R L) (R' L y) y := by
  have h := (hasDerivAt_id y).div ((hasDerivAt_const y (L^2)).add ((hasDerivAt_id y).pow 2))
    (D_pos hL y).ne'
  convert h using 1
  · rfl
  unfold R' D
  simp
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem J_deriv {L : ℝ} (hL : 0 < L) (y : ℝ) : HasDerivAt (J L) (1 / D L y) y := by
  have h := ((Real.hasDerivAt_arctan (y/L)).comp y ((hasDerivAt_id y).div_const L)).div_const L
  convert h using 1
  · rfl
  unfold D
  field_simp [hL.ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem wave_deriv (y : ℝ) :
    HasDerivAt wave (wave y * Complex.I) y := by
  simpa [wave] using! (((hasDerivAt_id (y:ℂ)).mul_const Complex.I).cexp).comp_ofReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem wave_norm (y : ℝ) : ‖wave y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem R_bound {L : ℝ} (hL : 0 < L) (y : ℝ) : |R L y| ≤ 1/L := by
  rw [R, abs_div, abs_of_pos (D_pos hL y)]
  apply (div_le_div_iff₀ (D_pos hL y) hL).mpr
  unfold D
  nlinarith only [sq_nonneg (L-|y|), sq_abs y, mul_nonneg hL.le (abs_nonneg y)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem R'_bound {L : ℝ} (hL : 0 < L) (y : ℝ) : |R' L y| ≤ 1 / D L y := by
  have hp := D_pos hL y
  rw [R', abs_div, abs_of_pos (sq_pos_of_pos hp)]
  have hab : |L^2-y^2| ≤ D L y := abs_le.mpr ⟨by dsimp [D]; nlinarith [sq_nonneg L],
    by dsimp [D]; nlinarith [sq_nonneg y]⟩
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hab hp.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem remainder {L : ℝ} (hL : 0 < L) (y : ℝ) :
    1-y*R L y = L^2 / D L y := by
  unfold R
  field_simp [(D_pos hL y).ne']
  unfold D
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def mainTerm (w f : ℝ → ℝ) (x : ℝ) : ℂ := (w x:ℂ)*wave (f x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def primitive (L : ℝ) (w f p : ℝ → ℝ) (x : ℝ) : ℂ :=
  -Complex.I*((w x * R L (p x) : ℝ):ℂ)*wave (f x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def errorTerm (L : ℝ) (w dw f p dp : ℝ → ℝ) (x : ℝ) : ℂ :=
  wave (f x) * (((w x * (1-p x*R L (p x)) : ℝ):ℂ) +
    Complex.I * ((dw x*R L (p x)+w x*R' L (p x)*dp x : ℝ):ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem primitive_deriv {L x : ℝ} (hL : 0 < L) {w dw f p dp : ℝ → ℝ}
    (hw : HasDerivAt w (dw x) x) (hf : HasDerivAt f (p x) x) (hp : HasDerivAt p (dp x) x) :
    HasDerivAt (primitive L w f p) (mainTerm w f x - errorTerm L w dw f p dp x) x := by
  have hr := (R_deriv hL (p x)).comp x hp
  have hd := (((hw.mul hr).ofReal_comp.const_mul (-Complex.I)).mul ((wave_deriv (f x)).scomp x hf))
  convert hd using 1
  · rfl
  dsimp [mainTerm, errorTerm]
  push_cast
  ring_nf
  simp [Complex.I_sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem primitive_bound {L x : ℝ} (hL : 0 < L) (w f p : ℝ → ℝ)
    (hw : |w x| ≤ 1) : ‖primitive L w f p x‖ ≤ 1/L := by
  simp only [primitive, norm_mul, norm_neg, Complex.norm_I, one_mul, wave_norm,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  simpa using mul_le_mul hw (R_bound hL (p x)) (abs_nonneg _) zero_le_one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem error_bound {L x : ℝ} (hL : 0 < L) (w dw f p dp : ℝ → ℝ)
    (hw : |w x| ≤ 1) (hcurv : L^2 ≤ 4*dp x) :
    ‖errorTerm L w dw f p dp x‖ ≤ |dw x|/L + 5 * (dp x / D L (p x)) := by
  have hd := D_pos hL (p x)
  have hp : 0 ≤ dp x := by nlinarith only [sq_nonneg L,hcurv]
  rw [errorTerm, norm_mul, wave_norm, one_mul]
  apply (norm_add_le ..).trans
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    remainder hL, abs_of_nonneg (div_nonneg (sq_nonneg L) hd.le)]
  have hfirst := mul_le_of_le_one_left (div_nonneg (sq_nonneg L) hd.le) hw
  have hsecond : |dw x*R L (p x)| ≤ |dw x|/L := by
    rw [abs_mul,div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (R_bound hL _) (abs_nonneg _)
  have hthird : |w x*R' L (p x)*dp x| ≤ dp x/D L (p x) := by
    simp only [abs_mul, abs_of_nonneg hp]
    have hs : |w x| * |R' L (p x)| ≤ 1/D L (p x) := by
      simpa using mul_le_mul hw (R'_bound hL _) (abs_nonneg _) zero_le_one
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hs hp
  have hscale := div_le_div_of_nonneg_right hcurv hd.le
  rw [mul_div_assoc] at hscale
  have htriangle := abs_add_le (dw x*R L (p x)) (w x*R' L (p x)*dp x)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- A regularized integration by parts works across a possible stationary point.
The arctangent controls the total variation of the multiplier. -/
theorem regularized {a b L V : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (w dw f p dp : ℝ → ℝ)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (dw x) x)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (dp x) x)
    (hcw : ContinuousOn dw (Icc a b)) (hcp : ContinuousOn dp (Icc a b))
    (hw1 : ∀ x ∈ Icc a b, |w x| ≤ 1) (hVariation : (∫ x in a..b, |dw x|) ≤ V)
    (hcurv : ∀ x ∈ Icc a b, L^2 ≤ 4*dp x) :
    ‖∫ x in a..b, mainTerm w f x‖ ≤ (2+V+5*Real.pi)/L := by
  have cw := HasDerivAt.continuousOn hw
  have cf := HasDerivAt.continuousOn hf
  have cp := HasDerivAt.continuousOn hp
  have cR : Continuous (R L) := continuous_iff_continuousAt.mpr fun y => (R_deriv hL y).continuousAt
  have cD : Continuous (D L) := by unfold D; fun_prop
  have cR' : Continuous (R' L) := by
    unfold R'
    exact (continuous_const.sub (continuous_id.pow 2)).div (cD.pow 2) (fun y => (sq_pos_of_pos (D_pos hL y)).ne')
  have cWave : Continuous wave := continuous_iff_continuousAt.mpr fun y => (wave_deriv y).continuousAt
  have cwav := cWave.comp_continuousOn cf
  have cr := cR.comp_continuousOn cp
  have cr' := cR'.comp_continuousOn cp
  have mainC : ContinuousOn (mainTerm w f) (Icc a b) := by unfold mainTerm; fun_prop
  have errC : ContinuousOn (errorTerm L w dw f p dp) (Icc a b) := by unfold errorTerm; fun_prop
  have mainI := mainC.intervalIntegrable_of_Icc (μ := volume) hab
  have errI := errC.intervalIntegrable_of_Icc (μ := volume) hab
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive L w f p) (f' := fun x => mainTerm w f x - errorTerm L w dw f p dp x)
    (fun x hx => by rw [uIcc_of_le hab] at hx; exact primitive_deriv hL (hw x hx) (hf x hx) (hp x hx))
    (mainI.sub errI)
  rw [intervalIntegral.integral_sub mainI errI] at identity
  let density := fun x => dp x / D L (p x)
  have denC : ContinuousOn density (Icc a b) :=
    hcp.div (cD.comp_continuousOn cp) (fun x _ => (D_pos hL (p x)).ne')
  have di := denC.intervalIntegrable_of_Icc (μ := volume) hab
  have jd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := J L ∘ p) (f' := density) (fun x hx => by
      rw [uIcc_of_le hab] at hx
      convert (J_deriv hL (p x)).comp x (hp x hx) using 1
      dsimp [density]; ring) di
  -- Integrating the positive density only costs the range of arctan, divided by L.
  have jbound : (∫ x in a..b, density x) ≤ Real.pi/L := by
    rw [jd]
    dsimp [J]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [Real.arctan_lt_pi_div_two (p b/L), Real.neg_pi_div_two_lt_arctan (p a/L)]
  have hDw := hcw.abs.intervalIntegrable_of_Icc (μ:=volume) hab
  have hDwDiv : IntervalIntegrable (fun x => |dw x|/L) volume a b := hDw.div_const _
  have errBound := intervalIntegral.norm_integral_le_of_norm_le hab
    (g := fun x => |dw x|/L + 5 * density x) (Filter.Eventually.of_forall fun x hx =>
      error_bound hL w dw f p dp (hw1 x ⟨hx.1.le,hx.2⟩) (hcurv x ⟨hx.1.le,hx.2⟩))
    (hDwDiv.add (di.const_mul _))
  rw [intervalIntegral.integral_add hDwDiv (di.const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at errBound
  have lhs : (∫ x in a..b, mainTerm w f x) =
      (primitive L w f p b - primitive L w f p a) + ∫ x in a..b, errorTerm L w dw f p dp x :=
    sub_eq_iff_eq_add.mp identity
  rw [lhs]
  apply (norm_add_le ..).trans
  have nd := norm_sub_le (primitive L w f p b) (primitive L w f p a)
  have ba := primitive_bound hL w f p (hw1 a (left_mem_Icc.mpr hab))
  have bb := primitive_bound hL w f p (hw1 b (right_mem_Icc.mpr hab))
  have hV := div_le_div_of_nonneg_right hVariation hL.le
  rw [add_div, add_div, mul_div_assoc]
  have hj := mul_le_mul_of_nonneg_left jbound (by norm_num : (0:ℝ) ≤ 5)
  rw [show (2:ℝ)/L=2*(1/L) by ring]
  linarith only [ba,bb,nd,errBound,hV,hj]

end GoldbachOuterOscillation

namespace GoldbachOuterOscillation

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem log_pair_same_sign {a b s c σ₁ σ₂ g₁ g₂ : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hx : c ≤ a) (hx' : b ≤ 1) (hy : c ≤ s-b) (hy' : s-a ≤ 1)
    (hσ₁ : σ₁ ≤ 1) (hσ₂ : σ₂ ≤ 1) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hG : 0 < g₁+g₂) :
    ‖∫ x in a..b, (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((-(g₁*Real.log x+g₂*Real.log (s-x)):ℝ) * Complex.I))‖ ≤
      (c^(σ₁-1)*c^(σ₂-1))*((4+5*Real.pi)/Real.sqrt (g₁+g₂)) := by
  let U := c^(σ₁-1)
  let V := c^(σ₂-1)
  have hU : 0 < U := Real.rpow_pos_of_pos hc _
  have hV : 0 < V := Real.rpow_pos_of_pos hc _
  let u (x : ℝ) := x^(σ₁-1)/U
  let v (x : ℝ) := (s-x)^(σ₂-1)/V
  let du (x : ℝ) := (σ₁-1)*x^(σ₁-1-1)/U
  let dv (x : ℝ) := -(σ₂-1)*(s-x)^(σ₂-1-1)/V
  let w (x : ℝ) := u x*v x
  let dw (x : ℝ) := du x*v x+u x*dv x
  let f (x : ℝ) := -(g₁*Real.log x+g₂*Real.log (s-x))
  let p (x : ℝ) := -g₁/x+g₂/(s-x)
  let dp (x : ℝ) := g₁/x^2+g₂/(s-x)^2
  have hgeom {x : ℝ} (h : x ∈ Icc a b) :
      0<x ∧ x≤1 ∧ 0<s-x ∧ s-x≤1 := by
    have hx0 := hc.trans_le (hx.trans h.1)
    have hy0 := hc.trans_le (hy.trans (sub_le_sub_left h.2 s))
    exact ⟨hx0,h.2.trans hx',hy0,(sub_le_sub_left h.1 s).trans hy'⟩
  have hu {x : ℝ} (h : x ∈ Icc a b) : 0 ≤ u x ∧ u x ≤ 1 := by
    refine ⟨by dsimp [u]; exact div_nonneg (Real.rpow_nonneg (hgeom h).1.le _) hU.le, ?_⟩
    exact (div_le_one hU).2
      (Real.rpow_le_rpow_of_nonpos hc (hx.trans h.1) (sub_nonpos.mpr hσ₁))
  have hv {x : ℝ} (h : x ∈ Icc a b) : 0 ≤ v x ∧ v x ≤ 1 := by
    refine ⟨by dsimp [v]; exact div_nonneg (Real.rpow_nonneg (hgeom h).2.2.1.le _) hV.le, ?_⟩
    exact (div_le_one hV).2
      (Real.rpow_le_rpow_of_nonpos hc (hy.trans (sub_le_sub_left h.2 s)) (sub_nonpos.mpr hσ₂))
  have hdU {x : ℝ} (h : x ∈ Icc a b) : HasDerivAt u (du x) x := by
    exact (Real.hasDerivAt_rpow_const (Or.inl (hgeom h).1.ne')).div_const U
  have hdV {x : ℝ} (h : x ∈ Icc a b) : HasDerivAt v (dv x) x := by
    have h' := ((Real.hasDerivAt_rpow_const (p:=σ₂-1) (Or.inl (hgeom h).2.2.1.ne')).comp x
      ((hasDerivAt_const x s).sub (hasDerivAt_id x))).div_const V
    convert h' using 1
    · rfl
    simp [dv]
    ring
  have hw (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt w (dw x) x := (hdU h).mul (hdV h)
  have hdu : ContinuousOn du (Icc a b) := by
    have hcP : ContinuousOn (fun x : ℝ => x^(σ₁-1-1)) (Icc a b) :=
      fun x h => (Real.hasDerivAt_rpow_const (Or.inl (hgeom h).1.ne')).continuousAt.continuousWithinAt
    exact (hcP.const_mul _).div_const _
  have hdv : ContinuousOn dv (Icc a b) := by
    have hcP : ContinuousOn (fun x : ℝ => (s-x)^(σ₂-1-1)) (Icc a b) := by
      intro x h
      exact ((Real.hasDerivAt_rpow_const (p:=σ₂-1-1) (Or.inl (hgeom h).2.2.1.ne')).comp x
        ((hasDerivAt_const x s).sub (hasDerivAt_id x))).continuousAt.continuousWithinAt
    exact (hcP.const_mul _).div_const _
  have hcU : ContinuousOn u (Icc a b) := HasDerivAt.continuousOn (fun x h => hdU h)
  have hcV : ContinuousOn v (Icc a b) := HasDerivAt.continuousOn (fun x h => hdV h)
  have hcdw : ContinuousOn dw (Icc a b) := (hdu.mul hcV).add (hcU.mul hdv)
  have hW (x : ℝ) (h : x ∈ Icc a b) : |w x| ≤ 1 := by
    have h0 := mul_nonneg (hu h).1 (hv h).1
    unfold w
    rw [abs_of_nonneg h0]
    exact mul_le_one₀ (hu h).2 (hv h).1 (hv h).2
  have hVar : (∫ x in a..b, |dw x|) ≤ 2 := by
    have idu := hdu.intervalIntegrable_of_Icc (μ:=volume) hab
    have idv := hdv.intervalIntegrable_of_Icc (μ:=volume) hab
    have hduF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=u) (f':=du) (fun x h => hdU ((uIcc_of_le hab) ▸ h)) idu
    have hdvF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=v) (f':=dv) (fun x h => hdV ((uIcc_of_le hab) ▸ h)) idv
    calc
      _ ≤ ∫ x in a..b, -du x+dv x := by
        apply intervalIntegral.integral_mono_on hab (hcdw.abs.intervalIntegrable_of_Icc hab)
          (idu.neg.add idv)
        intro x h
        have hu' : du x ≤ 0 := by
          unfold du
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr hσ₁) (Real.rpow_nonneg (hgeom h).1.le _)) hU.le
        have hv' : 0 ≤ dv x := by
          unfold dv
          exact div_nonneg (mul_nonneg (by linarith only [hσ₂])
            (Real.rpow_nonneg (hgeom h).2.2.1.le _)) hV.le
        have xU := mul_le_mul_of_nonneg_left (hv h).2 (neg_nonneg.mpr hu')
        have xV := mul_le_mul_of_nonneg_right (hu h).2 hv'
        have hsplit := abs_add_le (du x*v x) (u x*dv x)
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu' (hv h).1),
          abs_of_nonneg (mul_nonneg (hu h).1 hv')] at hsplit
        change |du x*v x+u x*dv x| ≤ -du x+dv x
        nlinarith only [hsplit,xU,xV]
      _ = -(u b-u a)+(v b-v a) := by
        rw [intervalIntegral.integral_add (f:=fun x => -du x) idu.neg idv,
          intervalIntegral.integral_neg,hduF,hdvF]
      _ ≤ _ := by
        have hA := left_mem_Icc.mpr hab
        have hB := right_mem_Icc.mpr hab
        linarith only [(hu hA).2,(hu hB).1,(hv hB).2,(hv hA).1]
  have hF (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt f (p x) x := by
    have hd := (hasDerivAt_const x s).sub (hasDerivAt_id x)
    have h1 := (Real.hasDerivAt_log (hgeom h).1.ne').const_mul g₁
    have h2 := ((Real.hasDerivAt_log (hgeom h).2.2.1.ne').comp x hd).const_mul g₂
    convert (h1.add h2).neg using 1
    · rfl
    simp [p,div_eq_mul_inv]
    ring
  have hP (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt p (dp x) x := by
    have h1 := (hasDerivAt_const x (-g₁)).div (hasDerivAt_id x) (hgeom h).1.ne'
    have h2 := (hasDerivAt_const x g₂).div ((hasDerivAt_const x s).sub
      (hasDerivAt_id x)) (hgeom h).2.2.1.ne'
    convert h1.add h2 using 1
    · rfl
    simp [dp,div_eq_mul_inv]
  have hcdp : ContinuousOn dp (Icc a b) := by
    unfold dp
    fun_prop (disch := intro x h; first | exact pow_ne_zero 2 (hgeom h).1.ne' |
      exact pow_ne_zero 2 (hgeom h).2.2.1.ne')
  have hCurv (x : ℝ) (h : x ∈ Icc a b) : (Real.sqrt (g₁+g₂))^2 ≤ 4*dp x := by
    obtain ⟨h0,h1,h2,h3⟩ := hgeom h
    have g1 : g₁ ≤ g₁/x^2 := (le_div_iff₀ (by positivity)).2
      (mul_le_of_le_one_right hg₁ (pow_le_one₀ h0.le h1))
    have g2 : g₂ ≤ g₂/(s-x)^2 := (le_div_iff₀ (by positivity)).2
      (mul_le_of_le_one_right hg₂ (pow_le_one₀ h2.le h3))
    rw [Real.sq_sqrt hG.le]
    unfold dp
    linarith only [g1,g2,hg₁,hg₂]
  have hB := regularized hab (Real.sqrt_pos.mpr hG) w dw f p dp hw hF hP hcdw hcdp hW hVar hCurv
  have hphase (x : ℝ) : (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((-(g₁*Real.log x+g₂*Real.log (s-x)):ℝ) * Complex.I)) =
        ((U*V:ℝ):ℂ)*mainTerm w f x := by
    unfold mainTerm wave w u v f
    push_cast
    field_simp [hU.ne',hV.ne']
  simp_rw [hphase]
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hU hV)]
  exact mul_le_mul_of_nonneg_left (hB.trans_eq (by ring)) (by positivity)

end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first_derivative_monotone {a b L V : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (w dw f p dp : ℝ → ℝ)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (dw x) x)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (dp x) x)
    (hdw : ContinuousOn dw (Icc a b)) (hdp : ContinuousOn dp (Icc a b))
    (hW : ∀ x∈Icc a b, |w x|≤1) (hV : (∫ x in a..b, |dw x|)≤V)
    (hP : ∀ x∈Icc a b,L≤p x)
    (hmon : (∀ x∈Icc a b,0 ≤ dp x) ∨ (∀ x∈Icc a b,dp x ≤ 0)) :
    ‖∫ x in a..b, mainTerm w f x‖ ≤ (3+V)/L := by
  let r (x : ℝ) := (p x)⁻¹
  let dr (x : ℝ) := -(dp x)/(p x)^2
  let B (x : ℝ) := -Complex.I*((w x*r x:ℝ):ℂ)*wave (f x)
  let E (x : ℝ) := -Complex.I*((dw x*r x+w x*dr x:ℝ):ℂ)*wave (f x)
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0<p x := hL.trans_le (hP x hx)
  have hr (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt r (dr x) x :=
    (hp x hx).inv (hpos x hx).ne'
  have hbnd (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ r x ∧ r x ≤ 1/L := by
    exact ⟨inv_nonneg.mpr (hpos x hx).le, by
      simpa only [one_div] using (inv_le_inv₀ (hpos x hx) hL).2 (hP x hx)⟩
  have hCdr : ContinuousOn dr (Icc a b) := by
    have hCp := HasDerivAt.continuousOn hp
    exact hdp.neg.div (hCp.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have hD (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt B (mainTerm w f x+E x) x := by
    have hd := ((((hw x hx).mul (hr x hx)).ofReal_comp.const_mul (-Complex.I)).mul
      ((wave_deriv (f x)).scomp x (hf x hx)))
    convert hd using 1
    · rfl
    have hmul : r x*p x=1 := inv_mul_cancel₀ (hpos x hx).ne'
    dsimp [mainTerm,E]
    push_cast
    have hc : (r x:ℂ)*(p x:ℂ)=1 := by exact_mod_cast hmul
    have hfinal : -Complex.I * ((w x:ℂ)*(r x:ℂ)) *
      (((p x:ℂ)*Complex.I)*wave (f x)) = (w x:ℂ)*wave (f x) := by
      calc
        _ = -(Complex.I^2)*((r x:ℂ)*(p x:ℂ))*(w x:ℂ)*wave (f x) := by ring
        _ = _ := by rw [hc, Complex.I_sq]; ring
    calc
      _ = -Complex.I * ((w x:ℂ)*(r x:ℂ)) *
          (((p x:ℂ)*Complex.I)*wave (f x)) +
          -Complex.I * ((dw x:ℂ)*(r x:ℂ)+(w x:ℂ)*(dr x:ℂ))*wave (f x) := by
        rw [hfinal]
      _ = _ := by ring
  have hB (x : ℝ) (hx : x ∈ Icc a b) : ‖B x‖ ≤ 1/L := by
    simp only [B,norm_mul,norm_neg,Complex.norm_I,one_mul,wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hbnd x hx).1]
    exact (mul_le_mul (hW x hx) (hbnd x hx).2 (hbnd x hx).1 zero_le_one).trans_eq (one_mul _)
  have hE (x : ℝ) (hx : x ∈ Icc a b) : ‖E x‖ ≤ |dw x|/L + |dr x| := by
    simp only [E,norm_mul,norm_neg,Complex.norm_I,one_mul,wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (hbnd x hx).1,div_eq_mul_inv]
    exact add_le_add (mul_le_mul_of_nonneg_left (by simpa [one_div] using (hbnd x hx).2)
      (abs_nonneg _)) (mul_le_of_le_one_left (abs_nonneg _) (hW x hx))
  have hwC := HasDerivAt.continuousOn hw
  have hfC := HasDerivAt.continuousOn hf
  have hrC := HasDerivAt.continuousOn hr
  have hWave (x : ℝ) : ContinuousAt wave x := (wave_deriv x).continuousAt
  have hWa : ContinuousOn (fun x => wave (f x)) (Icc a b) := fun x hx =>
    (hWave (f x)).comp_continuousWithinAt (hfC x hx)
  have hiF : IntervalIntegrable (mainTerm w f) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hwC).mul hWa).intervalIntegrable_of_Icc hab
  have hiE : IntervalIntegrable E volume a b := by
    have hh := (hdw.mul hrC).add (hwC.mul hCdr)
    exact ((Complex.continuous_ofReal.comp_continuousOn hh).const_mul _ |>.mul hWa).intervalIntegrable_of_Icc hab
  have hID := hCdr.intervalIntegrable_of_Icc (μ:=volume) hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=r) (f':=dr)
    (fun x hx => hr x ((uIcc_of_le hab) ▸ hx)) hID
  have hA : a∈Icc a b := left_mem_Icc.mpr hab
  have hB' : b∈Icc a b := right_mem_Icc.mpr hab
  have hVar : (∫ x in a..b, |dr x|) ≤ 1/L := by
    rcases hmon with hinc | hdec
    · have he : ∫ x in a..b, |dr x| = ∫ x in a..b, -dr x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hinc x hx)) (sq_nonneg _))
      rw [he,intervalIntegral.integral_neg,hFTC]
      linarith only [(hbnd a hA).2,(hbnd b hB').1]
    · have he : ∫ x in a..b, |dr x| = ∫ x in a..b, dr x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact abs_of_nonneg (div_nonneg (neg_nonneg.mpr (hdec x hx)) (sq_nonneg _))
      rw [he,hFTC]
      linarith only [(hbnd b hB').2,(hbnd a hA).1]
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=B)
    (fun x hx => hD x ((uIcc_of_le hab) ▸ hx)) (hiF.add hiE)
  rw [intervalIntegral.integral_add hiF hiE] at hFtc
  have hEq : ∫ x in a..b, mainTerm w f x = B b-B a-(∫ x in a..b,E x) := by
    rw [← hFtc]
    abel
  have hI := intervalIntegral.norm_integral_le_integral_norm (f:=E) (μ:=volume) hab
  have hDi := (hdw.abs.intervalIntegrable_of_Icc (μ:=volume) hab).div_const L
  have hM := intervalIntegral.integral_mono_on hab hiE.norm (hDi.add hID.abs) hE
  rw [intervalIntegral.integral_add hDi hID.abs,intervalIntegral.integral_div] at hM
  have hEE := hI.trans (hM.trans (add_le_add (div_le_div_of_nonneg_right hV hL.le) hVar))
  rw [hEq]
  have hBB := (norm_sub_le (B b) (B a)).trans (add_le_add (hB b hB') (hB a hA))
  calc
    _ ≤ ‖B b-B a‖+‖∫ x in a..b,E x‖ := norm_sub_le _ _
    _ ≤ (1/L+1/L)+(V/L+1/L) := add_le_add hBB hEE
    _ = _ := by ring

end GoldbachOuterOscillation




namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def singleLogKernel (σ g β x : ℝ) : ℂ :=
  (↑(x^(σ-1)):ℂ)*Complex.exp (↑(β*x+g*Real.log x)*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem singleLogKernel_continuousOn {a b σ g β : ℝ} (ha : 0<a) :
    ContinuousOn (singleLogKernel σ g β) (Set.Icc a b) := by
  have hx (x : ℝ) (h : x∈Set.Icc a b) : x≠0 := (ha.trans_le h.1).ne'
  have hr : ContinuousOn (fun x : ℝ => x^(σ-1)) (Set.Icc a b) :=
    continuousOn_id.rpow_const (fun x h => Or.inl (hx x h))
  have hF : ContinuousOn (fun x : ℝ => β*x+g*Real.log x) (Set.Icc a b) :=
    (continuousOn_id.const_mul β).add ((continuousOn_id.log hx).const_mul g)
  exact (Complex.continuous_ofReal.comp_continuousOn hr).mul
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hF).mul_const Complex.I))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem singleLogKernel_norm_neg {a b σ g β : ℝ} (hab : a≤b) :
    ‖∫ x in a..b,singleLogKernel σ (-g) (-β) x‖ =
      ‖∫ x in a..b,singleLogKernel σ g β x‖ := by
  have eq (x : ℝ) : singleLogKernel σ (-g) (-β) x = (starRingEnd ℂ) (singleLogKernel σ g β x) := by
    unfold singleLogKernel
    rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
    apply congrArg (fun z => (↑(x^(σ-1)):ℂ)*Complex.exp z)
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  simp_rw [intervalIntegral.integral_of_le hab,eq]
  rw [integral_conj,Complex.norm_conj]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem single_log_local {a b c σ g β : ℝ}
    (hc : 0<c) (ha : c≤a) (hab : a≤b) (hσ : σ≤1) :
    (g<0 → ‖∫ x in a..b,singleLogKernel σ g β x‖ ≤
      c^(σ-1)*((3+5*Real.pi)*b/Real.sqrt (-g))) ∧
    (∀ L : ℝ, 0<L → (∀ x∈Set.Icc a b,L≤β+g/x) →
      ‖∫ x in a..b,singleLogKernel σ g β x‖ ≤ c^(σ-1)*(4/L)) := by
  let U := c^(σ-1)
  have hU : 0<U := Real.rpow_pos_of_pos hc _
  let w (x : ℝ) := x^(σ-1)/U
  let dw (x : ℝ) := (σ-1)*x^(σ-1-1)/U
  let f (x : ℝ) := β*x+g*Real.log x
  let p (x : ℝ) := β+g/x
  let dp (x : ℝ) := -g/x^2
  have hx {x : ℝ} (h : x∈Set.Icc a b) : 0<x := hc.trans_le (ha.trans h.1)
  have hw {x : ℝ} (h : x∈Set.Icc a b) : HasDerivAt w (dw x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (hx h).ne')).div_const U
  have hfw (x : ℝ) (h : x∈Set.Icc a b) : HasDerivAt f (p x) x := by
    convert ((hasDerivAt_id x).const_mul β).add
      ((Real.hasDerivAt_log (hx h).ne').const_mul g) using 1
    · rfl
    simp [p, div_eq_mul_inv]
  have hpw (x : ℝ) (h : x∈Set.Icc a b) : HasDerivAt p (dp x) x := by
    convert (hasDerivAt_const x β).add (((hasDerivAt_id x).inv (hx h).ne').const_mul g) using 1
    · rfl
    simp [dp, div_eq_mul_inv]
  have hcw : ContinuousOn dw (Set.Icc a b) := by
    exact ((continuousOn_id.rpow_const (p:=σ-1-1)
      (fun x h => Or.inl (hx h).ne')).const_mul _).div_const _
  have hcp : ContinuousOn dp (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x h => by change x^2≠0; exact pow_ne_zero _ (hx h).ne')
  have hwPos {x : ℝ} (h : x∈Set.Icc a b) : 0≤w x :=
    div_nonneg (Real.rpow_nonneg (hx h).le _) hU.le
  have hw1 (x : ℝ) (h : x∈Set.Icc a b) : |w x|≤1 := by
    rw [abs_of_nonneg (hwPos h)]
    exact (div_le_one hU).mpr (Real.rpow_le_rpow_of_nonpos hc (ha.trans h.1) (sub_nonpos.mpr hσ))
  have hVar : (∫ x in a..b,|dw x|) ≤ 1 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=w) (f':=dw)
      (fun x h => hw ((uIcc_of_le hab) ▸ h)) (hcw.intervalIntegrable_of_Icc hab)
    have hEq : (∫ x in a..b,|dw x|) = ∫ x in a..b,-dw x := by
      apply intervalIntegral.integral_congr
      intro x h
      rw [uIcc_of_le hab] at h
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ) (Real.rpow_nonneg (hx h).le _)) hU.le)
    rw [hEq,intervalIntegral.integral_neg,hFTC]
    have hl := hw1 a (left_mem_Icc.mpr hab)
    rw [abs_of_nonneg (hwPos (left_mem_Icc.mpr hab))] at hl
    linarith only [hl,hwPos (right_mem_Icc.mpr hab)]
  have hScale : ‖∫ x in a..b,singleLogKernel σ g β x‖ =
      U*‖∫ x in a..b,mainTerm w f x‖ := by
    rw [←show ‖(U:ℂ)‖=U by simp [abs_of_pos hU], ←norm_mul,←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x h
    unfold singleLogKernel mainTerm wave
    dsimp only [f,w]
    push_cast
    have hU' : (U:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hU.ne'
    field_simp [hU']
  rw [hScale]
  constructor
  · intro hg
    let L := Real.sqrt (-g)/b
    have hb : 0<b := hc.trans_le (ha.trans hab)
    have hs := Real.sqrt_pos.mpr (neg_pos.mpr hg)
    have hL : 0<L := div_pos hs hb
    apply mul_le_mul_of_nonneg_left _ hU.le
    refine (regularized hab hL w dw f p dp (fun _ h => hw h)
      hfw hpw hcw hcp hw1 hVar ?_).trans_eq ?_
    · intro x h
      have hxe := pow_le_pow_left₀ (hx h).le h.2 2
      have hn : 0≤-g := neg_nonneg.mpr hg.le
      calc
        _ = (-g)/b^2 := by dsimp [L]; rw [div_pow,Real.sq_sqrt hn]
        _ ≤ (-g)/x^2 := div_le_div_of_nonneg_left hn (sq_pos_of_pos (hx h)) hxe
        _ ≤ 4*dp x := by dsimp [dp]; linarith only [div_nonneg hn (sq_nonneg x)]
    · dsimp [L]
      field_simp [hb.ne',hs.ne']
      <;> ring
  · intro L hL hsep
    have hm : (∀ x∈Set.Icc a b,0≤dp x) ∨ (∀ x∈Set.Icc a b,dp x≤0) := by
      rcases le_total g 0 with hg|hg
      · left
        intro x _
        exact div_nonneg (neg_nonneg.mpr hg) (sq_nonneg x)
      · right
        intro x _
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) (sq_nonneg x)
    apply mul_le_mul_of_nonneg_left _ hU.le
    simpa only [show (3:ℝ)+1=4 by norm_num] using
      first_derivative_monotone hab hL w dw f p dp (fun _ h => hw h)
        hfw hpw hcw hcp hw1 hVar hsep hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem single_log_curvature {a b c σ g β : ℝ} (hc : 0<c) (ha : c≤a) (hab : a≤b)
    (hσ : σ≤1) (hg : g≠0) :
    ‖∫ x in a..b,singleLogKernel σ g β x‖ ≤
      c^(σ-1)*((3+5*Real.pi)*b/Real.sqrt |g|) := by
  rcases lt_or_gt_of_ne hg with h|h
  · simpa only [abs_of_neg h] using (single_log_local (g:=g) (β:=β) hc ha hab hσ).1 h
  · rw [←singleLogKernel_norm_neg (a:=a) (b:=b) (σ:=σ) (g:=g) (β:=β) hab]
    simpa only [neg_neg,abs_of_pos h] using
      (single_log_local (g:=-g) (β:=-β) hc ha hab hσ).1 (neg_neg_of_pos h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem single_log_nonstationary {a b c σ g β : ℝ} (hc : 0<c) (ha : c≤a) (hab : a≤b)
    (hσ : σ≤1) (hβ : β≠0) (hsep : 2*|g|≤ |β| *a) :
    ‖∫ x in a..b,singleLogKernel σ g β x‖ ≤ c^(σ-1)*(8/|β|) := by
  have aux {B G : ℝ} (hB : 0<B) (hGa : 2*|G|≤B*a) :
      ‖∫ x in a..b,singleLogKernel σ G B x‖ ≤ c^(σ-1)*(8/B) := by
    have h := (single_log_local (g:=G) (β:=B) hc ha hab hσ).2 (B/2) (half_pos hB) (by
      intro x hx
      have hx0 := hc.trans_le (ha.trans hx.1)
      have hg := (le_div_iff₀ hx0).mpr
        ((show -(B/2)*x ≤ -|G| by nlinarith only
          [hGa,mul_le_mul_of_nonneg_left hx.1 hB.le]).trans (neg_abs_le G))
      linarith only [hg])
    convert h using 1 <;> ring
  rcases lt_or_gt_of_ne hβ with h|h
  · rw [←singleLogKernel_norm_neg (a:=a) (b:=b) (σ:=σ) (g:=g) (β:=β) hab,abs_of_neg h]
    apply aux (neg_pos.mpr h)
    simpa only [abs_neg,abs_of_neg h] using hsep
  · rw [abs_of_pos h]
    exact aux h (by simpa only [abs_of_pos h] using hsep)

end
end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_pair_opposite_sign_interval {a b s c σ₁ σ₂ g₁ g₂ : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hx : c ≤ a) (hx' : b ≤ 1) (hy : c ≤ s-b) (hy' : s-a ≤ 1)
    (hσ₁ : σ₁ ≤ 1) (hσ₂ : σ₂ ≤ 1) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hG : 0 < g₁+g₂)
    (hmon : (∀ x ∈ Icc a b, 0 ≤ -g₁/x^2+g₂/(s-x)^2) ∨
      (∀ x ∈ Icc a b, -g₁/x^2+g₂/(s-x)^2 ≤ 0)) :
    ‖∫ x in a..b, (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((g₁*Real.log x-g₂*Real.log (s-x):ℝ) * Complex.I))‖ ≤
      (c^(σ₁-1)*c^(σ₂-1))*(5/(g₁+g₂)) := by
  let U := c^(σ₁-1)
  let V := c^(σ₂-1)
  have hU : 0 < U := Real.rpow_pos_of_pos hc _
  have hV : 0 < V := Real.rpow_pos_of_pos hc _
  let u (x : ℝ) := x^(σ₁-1)/U
  let v (x : ℝ) := (s-x)^(σ₂-1)/V
  let du (x : ℝ) := (σ₁-1)*x^(σ₁-1-1)/U
  let dv (x : ℝ) := -(σ₂-1)*(s-x)^(σ₂-1-1)/V
  let w (x : ℝ) := u x*v x
  let dw (x : ℝ) := du x*v x+u x*dv x
  let f (x : ℝ) := g₁*Real.log x-g₂*Real.log (s-x)
  let p (x : ℝ) := g₁/x+g₂/(s-x)
  let dp (x : ℝ) := -g₁/x^2+g₂/(s-x)^2
  have hgeom {x : ℝ} (h : x ∈ Icc a b) :
      0<x ∧ x≤1 ∧ 0<s-x ∧ s-x≤1 := by
    have hx0 := hc.trans_le (hx.trans h.1)
    have hy0 := hc.trans_le (hy.trans (sub_le_sub_left h.2 s))
    exact ⟨hx0,h.2.trans hx',hy0,(sub_le_sub_left h.1 s).trans hy'⟩
  have hu {x : ℝ} (h : x ∈ Icc a b) : 0 ≤ u x ∧ u x ≤ 1 := by
    refine ⟨by dsimp [u]; exact div_nonneg (Real.rpow_nonneg (hgeom h).1.le _) hU.le, ?_⟩
    exact (div_le_one hU).2
      (Real.rpow_le_rpow_of_nonpos hc (hx.trans h.1) (sub_nonpos.mpr hσ₁))
  have hv {x : ℝ} (h : x ∈ Icc a b) : 0 ≤ v x ∧ v x ≤ 1 := by
    refine ⟨by dsimp [v]; exact div_nonneg (Real.rpow_nonneg (hgeom h).2.2.1.le _) hV.le, ?_⟩
    exact (div_le_one hV).2
      (Real.rpow_le_rpow_of_nonpos hc (hy.trans (sub_le_sub_left h.2 s)) (sub_nonpos.mpr hσ₂))
  have hdU {x : ℝ} (h : x ∈ Icc a b) : HasDerivAt u (du x) x := by
    exact (Real.hasDerivAt_rpow_const (Or.inl (hgeom h).1.ne')).div_const U
  have hdV {x : ℝ} (h : x ∈ Icc a b) : HasDerivAt v (dv x) x := by
    have h' := ((Real.hasDerivAt_rpow_const (p:=σ₂-1) (Or.inl (hgeom h).2.2.1.ne')).comp x
      ((hasDerivAt_const x s).sub (hasDerivAt_id x))).div_const V
    convert h' using 1
    · rfl
    simp [dv]
    ring
  have hw (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt w (dw x) x := (hdU h).mul (hdV h)
  have hdu : ContinuousOn du (Icc a b) := by
    have hcP : ContinuousOn (fun x : ℝ => x^(σ₁-1-1)) (Icc a b) :=
      fun x h => (Real.hasDerivAt_rpow_const (Or.inl (hgeom h).1.ne')).continuousAt.continuousWithinAt
    exact (hcP.const_mul _).div_const _
  have hdv : ContinuousOn dv (Icc a b) := by
    have hcP : ContinuousOn (fun x : ℝ => (s-x)^(σ₂-1-1)) (Icc a b) := by
      intro x h
      exact ((Real.hasDerivAt_rpow_const (p:=σ₂-1-1) (Or.inl (hgeom h).2.2.1.ne')).comp x
        ((hasDerivAt_const x s).sub (hasDerivAt_id x))).continuousAt.continuousWithinAt
    exact (hcP.const_mul _).div_const _
  have hcU : ContinuousOn u (Icc a b) := HasDerivAt.continuousOn (fun x h => hdU h)
  have hcV : ContinuousOn v (Icc a b) := HasDerivAt.continuousOn (fun x h => hdV h)
  have hcdw : ContinuousOn dw (Icc a b) := (hdu.mul hcV).add (hcU.mul hdv)
  have hW (x : ℝ) (h : x ∈ Icc a b) : |w x| ≤ 1 := by
    have h0 := mul_nonneg (hu h).1 (hv h).1
    unfold w
    rw [abs_of_nonneg h0]
    exact mul_le_one₀ (hu h).2 (hv h).1 (hv h).2
  have hVar : (∫ x in a..b, |dw x|) ≤ 2 := by
    have idu := hdu.intervalIntegrable_of_Icc (μ:=volume) hab
    have idv := hdv.intervalIntegrable_of_Icc (μ:=volume) hab
    have hduF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=u) (f':=du) (fun x h => hdU ((uIcc_of_le hab) ▸ h)) idu
    have hdvF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=v) (f':=dv) (fun x h => hdV ((uIcc_of_le hab) ▸ h)) idv
    calc
      _ ≤ ∫ x in a..b, -du x+dv x := by
        apply intervalIntegral.integral_mono_on hab (hcdw.abs.intervalIntegrable_of_Icc hab)
          (idu.neg.add idv)
        intro x h
        have hu' : du x ≤ 0 := by
          unfold du
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr hσ₁) (Real.rpow_nonneg (hgeom h).1.le _)) hU.le
        have hv' : 0 ≤ dv x := by
          unfold dv
          exact div_nonneg (mul_nonneg (by linarith only [hσ₂])
            (Real.rpow_nonneg (hgeom h).2.2.1.le _)) hV.le
        have xU := mul_le_mul_of_nonneg_left (hv h).2 (neg_nonneg.mpr hu')
        have xV := mul_le_mul_of_nonneg_right (hu h).2 hv'
        have hsplit := abs_add_le (du x*v x) (u x*dv x)
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu' (hv h).1),
          abs_of_nonneg (mul_nonneg (hu h).1 hv')] at hsplit
        change |du x*v x+u x*dv x| ≤ -du x+dv x
        nlinarith only [hsplit,xU,xV]
      _ = -(u b-u a)+(v b-v a) := by
        rw [intervalIntegral.integral_add (f:=fun x => -du x) idu.neg idv,
          intervalIntegral.integral_neg,hduF,hdvF]
      _ ≤ _ := by
        have hA := left_mem_Icc.mpr hab
        have hB := right_mem_Icc.mpr hab
        linarith only [(hu hA).2,(hu hB).1,(hv hB).2,(hv hA).1]
  have hF (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt f (p x) x := by
    have hd := (hasDerivAt_const x s).sub (hasDerivAt_id x)
    have h1 := (Real.hasDerivAt_log (hgeom h).1.ne').const_mul g₁
    have h2 := ((Real.hasDerivAt_log (hgeom h).2.2.1.ne').comp x hd).const_mul g₂
    convert h1.sub h2 using 1
    · rfl
    simp [p,div_eq_mul_inv]
  have hP (x : ℝ) (h : x ∈ Icc a b) : HasDerivAt p (dp x) x := by
    have h1 := (hasDerivAt_const x g₁).div (hasDerivAt_id x) (hgeom h).1.ne'
    have h2 := (hasDerivAt_const x g₂).div ((hasDerivAt_const x s).sub
      (hasDerivAt_id x)) (hgeom h).2.2.1.ne'
    convert h1.add h2 using 1
    · rfl
    simp [dp,div_eq_mul_inv]
  have hcdp : ContinuousOn dp (Icc a b) := by
    unfold dp
    fun_prop (disch := intro x h; first | exact pow_ne_zero 2 (hgeom h).1.ne' |
      exact pow_ne_zero 2 (hgeom h).2.2.1.ne')
  have hSlope (x : ℝ) (h : x ∈ Icc a b) : g₁+g₂ ≤ p x := by
    obtain ⟨h0,h1,h2,h3⟩ := hgeom h
    have he1 : g₁ ≤ g₁/x := (le_div_iff₀ h0).2 (mul_le_of_le_one_right hg₁ h1)
    have he2 : g₂ ≤ g₂/(s-x) := (le_div_iff₀ h2).2 (mul_le_of_le_one_right hg₂ h3)
    exact add_le_add he1 he2
  have hB := first_derivative_monotone hab hG w dw f p dp hw hF hP hcdw hcdp hW hVar hSlope hmon
  have hphase (x : ℝ) : (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((g₁*Real.log x-g₂*Real.log (s-x):ℝ) * Complex.I)) =
        ((U*V:ℝ):ℂ)*mainTerm w f x := by
    unfold mainTerm wave w u v f
    push_cast
    field_simp [hU.ne',hV.ne']
  simp_rw [hphase]
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hU hV)]
  exact mul_le_mul_of_nonneg_left (hB.trans_eq (by norm_num)) (by positivity)


end GoldbachOuterOscillation

namespace GoldbachOuterOscillation

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem log_pair_opposite_sign {a b s c σ₁ σ₂ g₁ g₂ : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hx : c ≤ a) (hx' : b ≤ 1) (hy : c ≤ s-b) (hy' : s-a ≤ 1)
    (hσ₁ : σ₁ ≤ 1) (hσ₂ : σ₂ ≤ 1) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hG : 0 < g₁+g₂) :
    ‖∫ x in a..b, (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((g₁*Real.log x-g₂*Real.log (s-x):ℝ) * Complex.I))‖ ≤
      (c^(σ₁-1)*c^(σ₂-1))*(10/(g₁+g₂)) := by
  let u := Real.sqrt g₁
  let v := Real.sqrt g₂
  let k := u*s/(u+v)
  let D := c^(σ₁-1)*c^(σ₂-1)
  let F (x : ℝ) := (((x^(σ₁-1)*(s-x)^(σ₂-1):ℝ):ℂ) *
      Complex.exp ((g₁*Real.log x-g₂*Real.log (s-x):ℝ) * Complex.I))
  have hu : 0≤u := Real.sqrt_nonneg _
  have hv : 0≤v := Real.sqrt_nonneg _
  have hu2 : u^2=g₁ := Real.sq_sqrt hg₁
  have hv2 : v^2=g₂ := Real.sq_sqrt hg₂
  have huv : 0<u+v := by nlinarith only [hu,hv,hu2,hv2,hG,mul_nonneg hu hv]
  have hk : k*(u+v)=u*s := div_mul_cancel₀ _ huv.ne'
  have hGeom (x : ℝ) (h : x∈Icc a b) : 0<x ∧ 0<s-x :=
    ⟨hc.trans_le (hx.trans h.1),hc.trans_le (hy.trans (sub_le_sub_left h.2 s))⟩
  have hLeft (x : ℝ) (h : x∈Icc a b) (hl : x≤k) : -g₁/x^2+g₂/(s-x)^2 ≤ 0 := by
    have he := mul_le_mul_of_nonneg_right hl huv.le
    rw [hk] at he
    have hh : v*x≤u*(s-x) := by nlinarith only [he]
    have hh2 := pow_le_pow_left₀ (mul_nonneg hv (hGeom x h).1.le) hh 2
    rw [mul_pow,mul_pow,hv2,hu2] at hh2
    have hh3 : g₂/(s-x)^2≤g₁/x^2 :=
      (div_le_div_iff₀ (sq_pos_of_pos (hGeom x h).2) (sq_pos_of_pos (hGeom x h).1)).2 hh2
    simpa only [sub_eq_add_neg,add_comm,neg_div] using sub_nonpos.mpr hh3
  have hRight (x : ℝ) (h : x∈Icc a b) (hr : k≤x) : 0 ≤ -g₁/x^2+g₂/(s-x)^2 := by
    have he := mul_le_mul_of_nonneg_right hr huv.le
    rw [hk] at he
    have hh : u*(s-x)≤v*x := by nlinarith only [he]
    have hh2 := pow_le_pow_left₀ (mul_nonneg hu (hGeom x h).2.le) hh 2
    rw [mul_pow,mul_pow,hu2,hv2] at hh2
    have hh3 : g₁/x^2≤g₂/(s-x)^2 :=
      (div_le_div_iff₀ (sq_pos_of_pos (hGeom x h).1) (sq_pos_of_pos (hGeom x h).2)).2 hh2
    simpa only [sub_eq_add_neg,add_comm,neg_div] using sub_nonneg.mpr hh3
  have hUse (l r : ℝ) (hla : a≤l) (hrb : r≤b) (hlr : l≤r)
      (hMono : r≤k ∨ k≤l) :
      ‖∫ x in l..r,F x‖ ≤ D*(5/(g₁+g₂)) := by
    apply log_pair_opposite_sign_interval hlr hc (hx.trans hla) (hrb.trans hx')
      (hy.trans (sub_le_sub_left hrb s)) ((sub_le_sub_left hla s).trans hy')
      hσ₁ hσ₂ hg₁ hg₂ hG
    rcases hMono with h | h
    · exact Or.inr fun x h' => hLeft x ⟨hla.trans h'.1,h'.2.trans hrb⟩ (h'.2.trans h)
    · exact Or.inl fun x h' => hRight x ⟨hla.trans h'.1,h'.2.trans hrb⟩ (h.trans h'.1)
  change ‖∫ x in a..b,F x‖ ≤ D*(10/(g₁+g₂))
  have hD : 0≤D := by dsimp [D]; positivity
  have hLe : D*(5/(g₁+g₂)) ≤ D*(10/(g₁+g₂)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hG.le) hD
  by_cases hka : k≤a
  · exact (hUse a b le_rfl le_rfl hab (Or.inr hka)).trans hLe
  by_cases hbk : b≤k
  · exact (hUse a b le_rfl le_rfl hab (Or.inl hbk)).trans hLe
  have hak := le_of_not_ge hka
  have hkb := le_of_not_ge hbk
  have hC : ContinuousOn F (Icc a b) := by
    have hX : ContinuousOn (fun x : ℝ => x) (Icc a b) := continuousOn_id
    have hY : ContinuousOn (fun x : ℝ => s-x) (Icc a b) := (continuous_const.sub continuous_id).continuousOn
    have hx0 (x : ℝ) (h : x ∈ Icc a b) : x≠0 := (hGeom x h).1.ne'
    have hy0 (x : ℝ) (h : x ∈ Icc a b) : s-x≠0 := (hGeom x h).2.ne'
    have hAmp := (hX.rpow_const (fun x h => Or.inl (hx0 x h)) (p:=σ₁-1)).mul
      (hY.rpow_const (fun x h => Or.inl (hy0 x h)) (p:=σ₂-1))
    have hArg := ((hX.log hx0).const_mul g₁).sub ((hY.log hy0).const_mul g₂)
    exact (Complex.continuous_ofReal.comp_continuousOn hAmp).mul
      (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hArg).mul_const Complex.I))
  have hI1 := (hC.mono (Icc_subset_Icc le_rfl hkb)).intervalIntegrable_of_Icc (μ:=volume) hak
  have hI2 := (hC.mono (Icc_subset_Icc hak le_rfl)).intervalIntegrable_of_Icc (μ:=volume) hkb
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  exact ((norm_add_le ..).trans (add_le_add (hUse a k le_rfl hkb hak (Or.inl le_rfl))
    (hUse k b hak le_rfl hkb (Or.inr le_rfl)))).trans_eq (by ring)

end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

open Set Filter MeasureTheory
open scoped Interval Convolution ComplexConjugate
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def logPairKernel (σ τ g h s x : ℝ) : ℂ :=
  (↑(x^(σ-1)*(s-x)^(τ-1)):ℂ) *
    Complex.exp (↑(g*Real.log x+h*Real.log (s-x))*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem logPair_neg (σ τ g h s x : ℝ) :
    logPairKernel σ τ (-g) (-h) s x = conj (logPairKernel σ τ g h s x) := by
  unfold logPairKernel
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  apply congrArg (fun z => (↑(x^(σ-1)*(s-x)^(τ-1)):ℂ)*Complex.exp z)
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem logPair_norm_neg {a b σ τ g h s : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b,logPairKernel σ τ (-g) (-h) s x‖ =
    ‖∫ x in a..b,logPairKernel σ τ g h s x‖ := by
  simp_rw [intervalIntegral.integral_of_le hab,logPair_neg]
  rw [integral_conj,Complex.norm_conj]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem log_pair_all_signs {a b c σ τ g h s : ℝ} (hab : a ≤ b) (hc : 0<c)
    (hx : c ≤ a) (hx' : b ≤ 1) (hy : c ≤ s-b) (hy' : s-a ≤ 1)
    (hσ : σ ≤ 1) (hτ : τ ≤ 1) (hG : 1 ≤ |g|+|h|) :
    ‖∫ x in a..b,logPairKernel σ τ g h s x‖  ≤
      (c^(σ-1)*c^(τ-1))*((20+5*Real.pi)/Real.sqrt (|g|+|h|)) := by
  let C := 20+5*Real.pi
  let A := c^(σ-1)*c^(τ-1)
  let G := |g|+|h|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hGb : 0<G := zero_lt_one.trans_le hG
  have hSqrt : 0<Real.sqrt G := Real.sqrt_pos.mpr hGb
  have hSqrtBound : Real.sqrt G ≤ G := by
    have h := Real.sqrt_le_sqrt (le_self_pow₀ hG (by decide : (2:ℕ)≠0))
    rwa [Real.sqrt_sq hGb.le] at h
  have hCompare : 10/G  ≤  C/Real.sqrt G := by
    have hC : (10:ℝ) ≤ C := by dsimp [C]; linarith [Real.pi_pos]
    exact (div_le_div_of_nonneg_left (by norm_num) hSqrt hSqrtBound).trans
      (div_le_div_of_nonneg_right hC hSqrt.le)
  have hSame {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hUV : u+v=G) :
      ‖∫ x in a..b,logPairKernel σ τ (-u) (-v) s x‖  ≤  A*(C/Real.sqrt G) := by
    have h := log_pair_same_sign hab hc hx hx' hy hy' hσ hτ hu hv (hUV ▸ hGb)
    have he (x : ℝ) : (-u)*Real.log x+(-v)*Real.log (s-x) =
        -(u*Real.log x+v*Real.log (s-x)) := by ring
    simp only [logPairKernel,he]
    refine h.trans ?_
    rw [hUV]
    apply mul_le_mul_of_nonneg_left _ hA
    apply div_le_div_of_nonneg_right _ hSqrt.le
    dsimp [C]
    linarith
  have hOpp {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hUV : u+v=G) :
      ‖∫ x in a..b,logPairKernel σ τ u (-v) s x‖  ≤  A*(C/Real.sqrt G) := by
    have h := log_pair_opposite_sign hab hc hx hx' hy hy' hσ hτ hu hv (hUV ▸ hGb)
    have he (x : ℝ) : u*Real.log x+(-v)*Real.log (s-x) =
        u*Real.log x-v*Real.log (s-x) := by ring
    simp only [logPairKernel,he]
    refine h.trans ?_
    rw [hUV]
    exact mul_le_mul_of_nonneg_left hCompare hA
  change _  ≤  A*(C/Real.sqrt G)
  by_cases hg : 0 ≤ g <;> by_cases hh : 0 ≤ h
  · rw [←logPair_norm_neg hab]
    exact hSame hg hh (by simp [G,abs_of_nonneg hg,abs_of_nonneg hh])
  · have h : h ≤ 0 := le_of_not_ge hh
    simpa only [neg_neg] using hOpp hg (neg_nonneg.mpr h) (by simp [G,abs_of_nonneg hg,abs_of_nonpos h])
  · have g' : g ≤ 0 := le_of_not_ge hg
    rw [←logPair_norm_neg hab]
    exact hOpp (neg_nonneg.mpr g') hh (by simp [G,abs_of_nonpos g',abs_of_nonneg hh])
  · have g' : g ≤ 0 := le_of_not_ge hg
    have h' : h ≤ 0 := le_of_not_ge hh
    simpa only [neg_neg] using hSame (neg_nonneg.mpr g') (neg_nonneg.mpr h')
      (by simp [G,abs_of_nonpos g',abs_of_nonpos h'])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def sharpLogMode (c σ g : ℝ) : ℝ → ℂ :=
  (Set.Icc c 1).indicator fun x => (↑(x^(σ-1)):ℂ) *
    Complex.exp (↑(g*Real.log x)*Complex.I)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_integrable {c : ℝ} (hc : 0<c) (σ g : ℝ) :
    Integrable (sharpLogMode c σ g) := by
  unfold sharpLogMode
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (show ContinuousOn (singleLogKernel σ g 0) (Set.Icc c 1) by
    exact singleLogKernel_continuousOn hc).integrableOn_compact isCompact_Icc |>.congr
      (Eventually.of_forall fun x => by simp [singleLogKernel])

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_convolution_bound {c σ τ g h : ℝ}
    (hc : 0<c) (hσ : σ ≤ 1) (hτ : τ ≤ 1) (hG : 1 ≤ |g|+|h|) (s : ℝ) :
    ‖(sharpLogMode c σ g ⋆[ContinuousLinearMap.mul ℂ ℂ] sharpLogMode c τ h) s‖  ≤
      (c^(σ-1)*c^(τ-1))*((20+5*Real.pi)/Real.sqrt (|g|+|h|)) := by
  let a := max c (s-1)
  let b := min 1 (s-c)
  have hSet (x : ℝ) : x∈Set.Icc a b ↔ x∈Set.Icc c 1 ∧ s-x∈Set.Icc c 1 := by
    simp only [a,b,Set.mem_Icc,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      exact ⟨⟨h₁,h₃⟩,⟨by linarith,by linarith⟩⟩
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      exact ⟨⟨h₁,by linarith⟩,⟨h₂,by linarith⟩⟩
  rw [MeasureTheory.convolution_def]
  have he (x : ℝ) : (ContinuousLinearMap.mul ℂ ℂ) (sharpLogMode c σ g x)
      (sharpLogMode c τ h (s-x)) = (Set.Icc a b).indicator (logPairKernel σ τ g h s) x := by
    change sharpLogMode c σ g x*sharpLogMode c τ h (s-x) =
      (Set.Icc a b).indicator (logPairKernel σ τ g h s) x
    by_cases h₁ : x∈Set.Icc c 1 <;> by_cases h₂ : s-x∈Set.Icc c 1
    · have h₃ := (hSet x).2 ⟨h₁,h₂⟩
      simp only [sharpLogMode,indicator_of_mem h₁,indicator_of_mem h₂,indicator_of_mem h₃,logPairKernel,
        Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
      ring
    · have h₃ : x∉Set.Icc a b := fun h₃ => h₂ ((hSet x).1 h₃).2
      simp [sharpLogMode,indicator_of_notMem h₂,indicator_of_notMem h₃]
    · have h₃ : x∉Set.Icc a b := fun h₃ => h₁ ((hSet x).1 h₃).1
      simp [sharpLogMode,indicator_of_notMem h₁,indicator_of_notMem h₃]
    · have h₃ : x∉Set.Icc a b := fun h₃ => h₁ ((hSet x).1 h₃).1
      simp [sharpLogMode,indicator_of_notMem h₁,indicator_of_notMem h₃]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc]
  by_cases hab : a ≤ b
  · rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
    exact log_pair_all_signs hab hc (le_max_left ..) (min_le_left ..)
      (by have h := min_le_right (1:ℝ) (s-c); dsimp only [b]; linarith)
      (by have h := le_max_right c (s-1); dsimp only [a]; linarith) hσ hτ hG
  rw [Set.Icc_eq_empty hab,MeasureTheory.setIntegral_empty,norm_zero]
  positivity

end
end GoldbachOuterOscillation


open Set MeasureTheory
open scoped Interval
noncomputable section

namespace GoldbachOuterOscillation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def smoothCapKernel (R η t : ℝ) : ℝ :=
  2*R * Real.sinc (2*Real.pi*R*t) * Real.sinc (2*Real.pi*η*R*t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem smoothCap_even (R η t : ℝ) :
    smoothCapKernel R η (-t) = smoothCapKernel R η t := by
  simp only [smoothCapKernel,mul_neg,Real.sinc_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sinc_abs_le_reciprocal_of_pos {y : ℝ} (hy : 0 < y) :
    |Real.sinc y| ≤ 1/y := by
  rw [Real.sinc_of_ne_zero hy.ne',abs_div,abs_of_pos hy]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hy.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cap_envelopes {η : ℝ} (hη : 0 < η) :
    (∀ t, |smoothCapKernel 1 η t| ≤ 2) ∧
    (∀ t, 0 < t → |smoothCapKernel 1 η t| ≤ 1/t) ∧
    (∀ t, 0 < t → |smoothCapKernel 1 η t| ≤ (1/η)*t^(-2:ℤ)) := by
  have hπ : (1:ℝ) ≤ Real.pi := (by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le
  refine ⟨?_,?_,?_⟩
  · intro t
    simp only [smoothCapKernel,mul_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (mul_le_mul (mul_le_of_le_one_right zero_le_two (Real.abs_sinc_le_one _))
      (Real.abs_sinc_le_one _) (abs_nonneg _) zero_le_two).trans_eq (mul_one _)
  · intro t ht
    simp only [smoothCapKernel,mul_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have ha := sinc_abs_le_reciprocal_of_pos (show 0<2*Real.pi*t by positivity)
    calc
      _ ≤ 2*(1/(2*Real.pi*t))*1 := by gcongr; exact Real.abs_sinc_le_one _
      _ = 1/(Real.pi*t) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le ht (le_mul_of_one_le_left ht.le hπ)
  · intro t ht
    simp only [smoothCapKernel,mul_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have ha := sinc_abs_le_reciprocal_of_pos (show 0<2*Real.pi*t by positivity)
    have hb := sinc_abs_le_reciprocal_of_pos (show 0<2*Real.pi*η*t by positivity)
    have hta : 2*(1/(2*Real.pi*t)) ≤ 1/t := by
      calc
        _ = 1/(Real.pi*t) := by field_simp
        _ ≤ _ := one_div_le_one_div_of_le ht (le_mul_of_one_le_left ht.le hπ)
    have htb : 1/(2*Real.pi*η*t) ≤ 1/(η*t) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hh : (1:ℝ) ≤ 2*Real.pi := by linarith
      simpa only [mul_assoc] using le_mul_of_one_le_left (by positivity : 0≤η*t) hh
    calc
      _ ≤ (1/t)*(1/(η*t)) := by
        exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_left ha zero_le_two) hta)
          (hb.trans htb) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast]
        field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cap_integral_pos {η M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hM : 1/η ≤ M) :
    (∫ t in (0:ℝ)..M, |smoothCapKernel 1 η t|) ≤ 3+Real.log (1/η) := by
  let F (t : ℝ) := |smoothCapKernel 1 η t|
  have hCont : Continuous F := by unfold F smoothCapKernel; fun_prop
  obtain ⟨hA,hB,hC⟩ := cap_envelopes hη
  have hηB : 1 ≤ 1/η := (one_le_div hη).2 hη1
  have hM0 : 0 < M := zero_lt_one.trans_le (hηB.trans hM)
  have h₁ : (∫ t in (0:ℝ)..1, F t) ≤ 2 := by
    have hp := intervalIntegral.integral_mono_on zero_le_one
      (hCont.intervalIntegrable (μ:=volume) 0 1) (intervalIntegrable_const (c:=2))
      (fun x _ => hA x)
    simpa using hp
  have h₂ : (∫ t in (1:ℝ)..(1/η), F t) ≤ Real.log (1/η) := by
    have hC : ContinuousOn (fun x : ℝ => 1/x) (Icc 1 (1/η)) :=
      continuousOn_const.div continuous_id.continuousOn (fun x hx => (zero_lt_one.trans_le hx.1).ne')
    have hp := intervalIntegral.integral_mono_on hηB (hCont.intervalIntegrable (μ:=volume) _ _)
      (hC.intervalIntegrable_of_Icc (μ:=volume) hηB) (fun x hx => hB x (zero_lt_one.trans_le hx.1))
    simpa only [integral_one_div_of_pos zero_lt_one (by positivity : 0<1/η),div_one] using hp
  have h₃ : (∫ t in (1/η)..M, F t) ≤ 1 := by
    have hCC : ContinuousOn (fun t : ℝ => t^(-2:ℤ)) (Icc (1/η) M) :=
      by
        simp only [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast]
        exact ((continuous_id.pow 2).continuousOn.inv₀
          (fun x hx => pow_ne_zero 2 (zero_lt_one.trans_le (hηB.trans hx.1)).ne'))
    have hi := (hCC.const_mul (1/η)).intervalIntegrable_of_Icc (μ:=volume) hM
    have hp := intervalIntegral.integral_mono_on hM (hCont.intervalIntegrable _ _) hi
      (fun x hx => hC x (zero_lt_one.trans_le (hηB.trans hx.1)))
    refine hp.trans ?_
    rw [intervalIntegral.integral_const_mul,integral_zpow (by
      right
      exact ⟨by decide,notMem_uIcc_of_lt (by positivity) hM0⟩)]
    norm_num
    have he : (1/η)* (M⁻¹-(1/η:ℝ)⁻¹)/(-1:ℝ) ≤ 1 := by
      rw [inv_div]
      field_simp [hη.ne',hM0.ne']
      linarith
    simpa only [one_div,inv_inv,mul_div_assoc] using he
  have hsum₁ := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ:=volume) 0 1) (hCont.intervalIntegrable 1 (1/η))
  have hsum₂ := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ:=volume) 0 (1/η)) (hCont.intervalIntegrable (1/η) M)
  linarith only [h₁,h₂,h₃,hsum₁,hsum₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smoothCap_integral_bound {R η M : ℝ} (hR : 0 < R) (hη : 0 < η) (hη1 : η ≤ 1)
    (hM : 1/η ≤ R*M) :
    (∫ t in -M..M, |smoothCapKernel R η t|) ≤ 6+2*Real.log (1/η) := by
  let F (x : ℝ) := |smoothCapKernel 1 η x|
  have hcont : Continuous F := by unfold F smoothCapKernel; fun_prop
  have he (t : ℝ) : |smoothCapKernel R η t| = R*F (R*t) := by
    have ha : 2*Real.pi*R*t = 2*Real.pi*(R*t) := by ring
    have hb : 2*Real.pi*η*R*t = 2*Real.pi*η*(R*t) := by ring
    simp only [F,smoothCapKernel,ha,hb,mul_one,abs_mul,abs_of_nonneg hR.le,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hR.ne',
    mul_neg,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  have hm : 0 ≤ R*M := (by positivity : 0≤1/η).trans hM
  have hmEq : (∫ t in -(R*M)..0, F t) = ∫ t in (0:ℝ)..(R*M), F t := by
    calc
      _ = ∫ t in -(R*M)..0, F (-t) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp [F,smoothCap_even]
      _ = _ := by rw [intervalIntegral.integral_comp_neg,neg_zero,neg_neg]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ:=volume) (-(R*M)) 0) (hcont.intervalIntegrable 0 (R*M))
  have hP := cap_integral_pos hη hη1 hM
  change (∫ t in 0..R*M,F t) ≤ _ at hP
  linarith only [hmEq,hsplit,hP]

end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def rotation (x : ℝ) : ℂ := Complex.exp (↑(2*Real.pi*x)*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rotation_continuous : Continuous rotation := by
  unfold rotation
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rotation_norm (x : ℝ) : ‖rotation x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rotation_add (x y : ℝ) : rotation (x+y)=rotation x*rotation y := by
  unfold rotation
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def positiveFourier (f : ℝ → ℂ) (β : ℝ) : ℂ := ∫ x,f x*rotation (β*x)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem signedPair_by_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (n : ℝ) :
    (∫ β, positiveFourier f β*positiveFourier g β*rotation (-β*n) ∂μ) =
      ∫ x : ℝ × ℝ, (f x.1*g x.2)*(∫ β, rotation (β*(x.1+x.2-n)) ∂μ)
        ∂(volume.prod volume) := by
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let p (x : ℝ × ℝ) := f x.1*g x.2
  let F (β : ℝ) (x : ℝ × ℝ) := p x*rotation (β*(x.1+x.2-n))
  have hp : Integrable p ν := hf.mul_prod hg
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine ((integrable_const (μ:=μ) (1:ℝ)).mul_prod hp.norm).mono' ?_ ?_
    · have hR : Continuous (fun q : ℝ × (ℝ × ℝ) => rotation (q.1*(q.2.1+q.2.2-n))) :=
        rotation_continuous.comp (by fun_prop)
      exact hp.aestronglyMeasurable.comp_snd.mul hR.aestronglyMeasurable
    · exact Eventually.of_forall fun a => by
        dsimp [Function.uncurry,F]
        rw [norm_mul,rotation_norm,mul_one,one_mul]
  have he (β : ℝ) :
      positiveFourier f β*positiveFourier g β*rotation (-β*n) = ∫ x,F β x ∂ν := by
    rw [positiveFourier, positiveFourier, ← integral_prod_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have h : β*(x.1+x.2-n)= β*x.1+β*x.2+(-β*n) := by ring
      simp only [F,p,h,rotation_add]
      ring
  simp_rw [he]
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only [F]; rw [integral_const_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def boxMeasure (R : ℝ) : Measure ℝ := volume.restrict (Set.Ioc (-R) R)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private instance (R : ℝ) : IsFiniteMeasure (boxMeasure R) := by
  refine ⟨?_⟩
  simp only [boxMeasure,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Real.volume_Ioc,ENNReal.ofReal_lt_top]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def sumBoxes (R η : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((boxMeasure R).prod (boxMeasure (η*R)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private instance (R η : ℝ) : IsFiniteMeasure (sumBoxes R η) := by
  unfold sumBoxes
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def smoothCapAverage (R η : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((1/(2*η*R):ℝ):ℂ) * ∫ β,f β ∂sumBoxes R η

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem box_rotation_plateau {R s : ℝ} (hR : 0 < R) :
    (∫ β, rotation (β*s) ∂boxMeasure R) =
      ((2*R*Real.sinc (2*Real.pi*R*s):ℝ):ℂ) := by
  let c := 2*Real.pi*s
  have he (t : ℝ) : rotation (t*s)=Complex.exp ((↑(c*t):ℂ)*Complex.I) := by
    unfold rotation
    congr 2
    unfold c
    ring
  unfold boxMeasure
  rw [← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [he]
  by_cases hc : c=0
  · have hz : s=0 := by
      rcases mul_eq_zero.mp hc with h|h
      · exfalso; linarith only [Real.pi_pos,h]
      · exact h
    simp [hc,hz,intervalIntegral.integral_const]
    push_cast
    ring
  change (∫ β in -R..R, (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) (c*β)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) hc,
    mul_neg,integral_exp_mul_I_eq_sinc,Complex.real_smul]
  have harg : c*R=2*Real.pi*R*s := by dsimp [c]; ring
  rw [← harg]
  push_cast
  field_simp [show (c:ℂ) ≠ 0 by exact_mod_cast hc]
  <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smoothCapAverage_rotation {R η : ℝ} (hR : 0<R) (hη : 0<η) (s : ℝ) :
    smoothCapAverage R η (fun β => rotation (β*s)) =
      (smoothCapKernel R η s:ℂ) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1+p.2) := by fun_prop
  have hc : Continuous (fun β : ℝ => rotation (β*s)) :=
    rotation_continuous.comp (continuous_id.mul_const s)
  rw [smoothCapAverage,sumBoxes,integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hi (p : ℝ × ℝ) : rotation ((p.1+p.2)*s)=rotation (p.1*s)*rotation (p.2*s) := by
    rw [add_mul,rotation_add]
  simp_rw [hi]
  let v (t : ℝ) := rotation (t*s)
  have hv := integral_prod_mul (μ:=boxMeasure R) (ν:=boxMeasure (η*R)) v v
  change (((1/(2*η*R):ℝ):ℂ) * ∫ x : ℝ × ℝ, v x.1*v x.2
    ∂((boxMeasure R).prod (boxMeasure (η*R)))) = _
  rw [hv]
  dsimp only [v]
  rw [box_rotation_plateau hR, box_rotation_plateau (mul_pos hη hR)]
  rw [smoothCapKernel]
  have harg : 2*Real.pi*(η*R)*s=2*Real.pi*η*R*s := by ring
  rw [harg]
  norm_cast
  field_simp [hR.ne',hη.ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem signed_smoothed_pair {R η n : ℝ} (hR : 0<R) (hη : 0<η)
    {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    smoothCapAverage R η (fun β => positiveFourier f β*positiveFourier g β*rotation (-β*n)) =
      ∫ x : ℝ × ℝ, f x.1*g x.2*(smoothCapKernel R η (x.1+x.2-n):ℂ)
        ∂(volume.prod volume) := by
  rw [smoothCapAverage,signedPair_by_kernel (sumBoxes R η) hf hg n,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (((1/(2*η*R):ℝ):ℂ) *
    (f x.1*g x.2*(∫ β,rotation (β*(x.1+x.2-n)) ∂sumBoxes R η))) =
    f x.1*g x.2*(smoothCapKernel R η (x.1+x.2-n):ℂ)
  rw [← smoothCapAverage_rotation hR hη]
  unfold smoothCapAverage
  ring

end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

open Set Filter MeasureTheory
open scoped Convolution
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem capKernel_norm_le {R η : ℝ} (hR : 0<R) (t : ℝ) :
    ‖(smoothCapKernel R η t:ℂ)‖ ≤ 2*R := by
  rw [Complex.norm_real,Real.norm_eq_abs,smoothCapKernel,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0≤2*R)]
  calc
    _ ≤ (2*R)*1*1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (by positivity))
        (Real.abs_sinc_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem capKernel_tail {R η t : ℝ} (hR : 0<R) (hη : 0<η) (ht : t≠0) :
    ‖(smoothCapKernel R η t:ℂ)‖ ≤ 1/(η*R*t^2) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hAt : smoothCapKernel R η t = R*smoothCapKernel 1 η (R* |t|) := by
    have he : smoothCapKernel R η t = smoothCapKernel R η |t| := by
      rcases le_or_gt 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h,smoothCap_even]
    rw [he]
    have ha : 2*Real.pi*R* |t| = 2*Real.pi*(R* |t|) := by ring
    have hb : 2*Real.pi*η*R* |t| = 2*Real.pi*η*(R* |t|) := by ring
    simp only [smoothCapKernel,mul_one,ha,hb]
    ring
  rw [hAt,abs_mul,abs_of_pos hR]
  have ht' : 0 < R* |t| := mul_pos hR (abs_pos.mpr ht)
  refine (mul_le_mul_of_nonneg_left ((cap_envelopes hη).2.2 _ ht') hR.le).trans_eq ?_
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,mul_pow,sq_abs]
  field_simp [hR.ne',hη.ne',ht]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem signed_smoothed_convolution {R η n : ℝ} (hR : 0<R) (hη : 0<η)
    {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    smoothCapAverage R η (fun β => positiveFourier f β*positiveFourier g β*rotation (-β*n)) =
      ∫ s,(f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) s*(smoothCapKernel R η (s-n):ℂ) := by
  rw [signed_smoothed_pair hR hη hf hg]
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let F (z : ℝ × ℝ) := f z.1*g z.2*(smoothCapKernel R η (z.1+z.2-n):ℂ)
  have hFc : Continuous (fun z : ℝ × ℝ => (smoothCapKernel R η (z.1+z.2-n):ℂ)) := by
    unfold smoothCapKernel
    fun_prop
  have hF : Integrable F ν := by
    have he : Integrable (fun p : ℝ × ℝ => f p.1*g p.2) ν := hf.mul_prod hg
    refine (he.norm.const_mul (2*R)).mono'
      (he.aestronglyMeasurable.mul hFc.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(f z.1*g z.2)*(smoothCapKernel R η (z.1+z.2-n):ℂ)‖ ≤ (2*R)*‖f z.1*g z.2‖
    rw [norm_mul,mul_comm (2*R)]
    exact mul_le_mul_of_nonneg_left (capKernel_norm_le hR _) (norm_nonneg _)
  let e := MeasurableEquiv.shearSubRight ℝ
  have he : MeasurePreserving e ν ν := measurePreserving_prod_sub volume volume
  have hE : Integrable (fun z => F (e z)) ν := he.integrable_comp_of_integrable hF
  have heq (z : ℝ × ℝ) : F (e z) = f z.1*g (z.2-z.1)*(smoothCapKernel R η (z.2-n):ℂ) := by
    change f z.1*g (z.2-z.1)*(smoothCapKernel R η (z.1+(z.2-z.1)-n):ℂ) = _
    rw [show z.1+(z.2-z.1)=z.2 by ring]
  change (∫ z,F z ∂ν) = _
  rw [← he.integral_comp' F,integral_prod_symm _ hE]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp_rw [heq]
    rw [integral_mul_const,MeasureTheory.convolution_def]
    rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smoothPair_off_target {R η n D : ℝ} (hR : 0<R) (hη : 0<η) (hD : 0<D)
    {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hsep : ∀ u v, f u ≠ 0 → g v ≠ 0 → D≤|u+v-n|) :
    ‖smoothCapAverage R η (fun β => positiveFourier f β*positiveFourier g β*rotation (-β*n))‖ ≤
      (1/(η*R*D^2))*(∫ x,‖f x‖)*(∫ y,‖g y‖) := by
  rw [signed_smoothed_pair hR hη hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  let c := 1/(η*R*D^2)
  have hFi : Integrable (fun uv : ℝ × ℝ => c*(‖f uv.1‖*‖g uv.2‖)) (volume.prod volume) :=
    (hf.norm.mul_prod hg.norm).const_mul _
  have hc (uv : ℝ × ℝ) : ‖f uv.1*g uv.2*(smoothCapKernel R η (uv.1+uv.2-n):ℂ)‖ ≤
      c*(‖f uv.1‖*‖g uv.2‖) := by
    by_cases h₁ : f uv.1=0
    · simp [h₁]
    by_cases h₂ : g uv.2=0
    · simp [h₂]
    have h := hsep uv.1 uv.2 h₁ h₂
    have ht : uv.1+uv.2-n≠0 := by
      intro h₀
      rw [h₀,abs_zero] at h
      exact hD.not_ge h
    have hsq := pow_le_pow_left₀ hD.le h 2
    rw [sq_abs] at hsq
    have hden := mul_le_mul_of_nonneg_left hsq (mul_nonneg hη.le hR.le)
    have hz := one_div_le_one_div_of_le (show 0<η*R*D^2 by positivity) hden
    rw [norm_mul,norm_mul,mul_comm c]
    exact mul_le_mul_of_nonneg_left ((capKernel_tail hR hη ht).trans hz) (by positivity)
  have hCk : Measurable (fun uv : ℝ × ℝ => (smoothCapKernel R η (uv.1+uv.2-n):ℂ)) := by
    unfold smoothCapKernel
    fun_prop
  have hFe : Integrable (fun uv : ℝ × ℝ =>
      ‖f uv.1*g uv.2*(smoothCapKernel R η (uv.1+uv.2-n):ℂ)‖) (volume.prod volume) := by
    refine hFi.mono' (((hf.mul_prod hg).aestronglyMeasurable.mul hCk.aestronglyMeasurable).norm) ?_
    filter_upwards with uv
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hc uv
  calc
    _ ≤ ∫ uv : ℝ × ℝ,c*(‖f uv.1‖*‖g uv.2‖) ∂(volume.prod volume) :=
      integral_mono hFe hFi hc
    _ = _ := by
      rw [integral_const_mul,integral_prod_mul (fun u : ℝ => ‖f u‖) (fun v : ℝ => ‖g v‖)]
      dsimp only [c]
      ring

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set Filter MeasureTheory
open scoped Interval Convolution
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem smoothCap_integral_all {R η M : ℝ} (hR : 0<R) (hη : 0<η)
    (hη₁ : η ≤ 1) (hM : 0 ≤ M) :
    (∫ t in -M..M, |smoothCapKernel R η t|)  ≤  6+2*Real.log (1/η) := by
  let L := max M ((1/η)/R)
  have hL : M ≤ L := le_max_left _ _
  have hcond : 1/η ≤ R*L := by
    have hh := (div_le_iff₀ hR).1 (le_max_right M ((1/η)/R))
    simpa only [mul_comm] using hh
  have hc : Continuous (fun t => |smoothCapKernel R η t|) := by unfold smoothCapKernel; fun_prop
  exact (intervalIntegral.integral_mono_interval (μ:=volume) (neg_le_neg hL) (by linarith)
    hL (Eventually.of_forall fun _ => abs_nonneg _) (hc.intervalIntegrable (-L) L)).trans
      (smoothCap_integral_bound hR hη hη₁ hcond)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharp_convolution_support {c σ τ g h : ℝ} (hc : 0<c) {s : ℝ}
    (hs : s∉Set.Icc 0 2) :
    (sharpLogMode c σ g ⋆[ContinuousLinearMap.mul ℂ ℂ] sharpLogMode c τ h) s=0 := by
  rw [MeasureTheory.convolution_def]
  have eq (x : ℝ) : (ContinuousLinearMap.mul ℂ ℂ) (sharpLogMode c σ g x)
      (sharpLogMode c τ h (s-x))=0 := by
    change sharpLogMode c σ g x*sharpLogMode c τ h (s-x)=0
    by_cases h₁ : x∈Set.Icc c 1
    · have h₂ : s-x∉Set.Icc c 1 := by
        intro h₂
        exact hs ⟨by linarith only [h₁.1,h₂.1,hc],by linarith only [h₁.2,h₂.2]⟩
      simp [sharpLogMode,indicator_of_notMem h₂]
    · simp [sharpLogMode,indicator_of_notMem h₁]
  simp_rw [eq,integral_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_smoothed_bound {c σ τ g h R η : ℝ}
    (hc : 0<c) (hσ : σ ≤ 1) (hτ : τ ≤ 1) (hG : 1 ≤ |g|+|h|) (hR : 0<R)
    (hη : 0<η) (hη₁ : η ≤ 1) :
    ‖smoothCapAverage R η (fun β => positiveFourier (sharpLogMode c σ g) β *
      positiveFourier (sharpLogMode c τ h) β*rotation (-β))‖  ≤
      (c^(σ-1)*c^(τ-1))*((20+5*Real.pi)/Real.sqrt (|g|+|h|))*(6+2*Real.log (1/η)) := by
  let F := sharpLogMode c σ g ⋆[ContinuousLinearMap.mul ℂ ℂ] sharpLogMode c τ h
  let K (x : ℝ) := smoothCapKernel R η x
  let C := (c^(σ-1)*c^(τ-1))*((20+5*Real.pi)/Real.sqrt (|g|+|h|))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hf := sharpLogMode_integrable hc σ g
  have hg := sharpLogMode_integrable hc τ h
  have hF : Integrable F := hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  have hK : Continuous K := by unfold K smoothCapKernel; fun_prop
  have hBd (s : ℝ) : ‖F s*(K (s-1):ℂ)‖  ≤  C * |K (s-1)| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (sharpLogMode_convolution_bound hc hσ hτ hG s) (abs_nonneg _)
  have hKi : IntegrableOn (fun s => C * |K (s-1)|) (Set.Icc (0:ℝ) 2) :=
    (((hK.comp ((show Continuous (fun s : ℝ => s-1) by fun_prop))).abs).const_mul C).continuousOn.integrableOn_compact isCompact_Icc
  have hProd : IntegrableOn (fun s => ‖F s*(K (s-1):ℂ)‖) (Set.Icc (0:ℝ) 2) := by
    have hKC : Continuous (fun s => (K (s-1):ℂ)) :=
      Complex.continuous_ofReal.comp (hK.comp ((show Continuous (fun s : ℝ => s-1) by fun_prop)))
    refine hKi.mono'
      ((hF.integrableOn.aestronglyMeasurable.mul hKC.aestronglyMeasurable).norm) ?_
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact hBd s
  have hconv := signed_smoothed_convolution (n:=1) hR hη hf hg
  simp only [mul_one] at hconv
  rw [hconv]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hEq : (∫ s,‖F s*(K (s-1):ℂ)‖) =
      ∫ s in Set.Icc (0:ℝ) 2,‖F s*(K (s-1):ℂ)‖ := by
    simpa only [setIntegral_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f:=fun s => ‖F s*(K (s-1):ℂ)‖)
        MeasurableSet.univ (Set.subset_univ (Set.Icc (0:ℝ) 2)) (by
          intro s hs
          have h₀ : F s=0 := sharp_convolution_support hc hs.2
          simp [h₀]))
  change (∫ s,‖F s*(K (s-1):ℂ)‖)  ≤  C*(6+2*Real.log (1/η))
  rw [hEq]
  refine (setIntegral_mono_on hProd hKi measurableSet_Icc (fun s _ => hBd s)).trans ?_
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  let g (x : ℝ) := |K x|
  change C*(∫ x in (0:ℝ)..2,g (x-1)) ≤ _
  rw [intervalIntegral.integral_comp_sub_right g]
  norm_num only [zero_sub,show (2:ℝ)-1=1 by norm_num]
  exact mul_le_mul_of_nonneg_left (smoothCap_integral_all hR hη hη₁ (show (0:ℝ) ≤ 1 by norm_num)) hC

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem single_log_angular_decay {a b c σ g β : ℝ}
    (hc : 0<c) (ha : c≤a) (hab : a≤b) (hb : b≤1)
    (hσ : σ≤1) (hβ : 1≤ |β|) :
    ‖∫ x in a..b,singleLogKernel σ g β x‖ ≤
      c^(σ-1)*((14+10*Real.pi)/Real.sqrt |β|) := by
  let R := 2 * |g|/ |β|
  let y := max a (min b R)
  let C := 3+5*Real.pi
  have hC : 0<C := by dsimp [C]; positivity
  have hβp : 0 < |β| := zero_lt_one.trans_le hβ
  have hβs : 0<Real.sqrt |β| := Real.sqrt_pos.mpr hβp
  have hU : 0≤c^(σ-1) := Real.rpow_nonneg hc.le _
  have hay : a≤y := le_max_left ..
  have hyb : y≤b := max_le hab (min_le_left ..)
  have hyc := ha.trans hay
  have hypos := hc.trans_le hyc
  have hleft :
      ‖∫ x in a..y,singleLogKernel σ g β x‖ ≤ c^(σ-1)*(2*C/Real.sqrt |β|) := by
    rcases eq_or_lt_of_le hay with hEq|hlt
    · rw [←hEq,intervalIntegral.integral_same,norm_zero]
      positivity
    have hR : y≤R := by
      have hmin : a ≤ min b R := by
        by_contra! h
        have he : y=a := max_eq_left h.le
        exact (ne_of_gt hlt) he
      exact (show y=min b R from max_eq_right hmin).le.trans (min_le_right ..)
    have hgp : 0 < |g| := by
      have hm := (le_div_iff₀ hβp).mp hR
      nlinarith only [hm,mul_pos hypos hβp]
    have hgs : 0<Real.sqrt |g| := Real.sqrt_pos.mpr hgp
    refine (single_log_curvature hc ha hay hσ (abs_pos.mp hgp)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hU
    apply (div_le_div_iff₀ hgs hβs).mpr
    have hys : y^2 * |β| ≤ 2 * |g| := by
      have ht := (le_div_iff₀ hβp).mp hR
      exact (mul_le_mul_of_nonneg_right
        (show y^2≤y by nlinarith only [mul_nonneg hypos.le (sub_nonneg.mpr (hyb.trans hb))])
        hβp.le).trans ht
    have hroot : y*Real.sqrt |β| ≤ 2*Real.sqrt |g| := by
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity : 0≤2*Real.sqrt |g|)
      calc
        _ = y^2 * |β| := by rw [mul_pow,Real.sq_sqrt hβp.le]
        _ ≤ 2 * |g| := hys
        _ ≤ (2*Real.sqrt |g|)^2 := by rw [mul_pow,Real.sq_sqrt hgp.le]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hroot hC.le]
  have hright :
      ‖∫ x in y..b,singleLogKernel σ g β x‖ ≤ c^(σ-1)*(8/Real.sqrt |β|) := by
    rcases eq_or_lt_of_le hyb with he|hlt
    · rw [he,intervalIntegral.integral_same,norm_zero]
      positivity
    have hR : R≤y := by
      have hB : ¬b ≤ R := by
        intro ht
        have he : y=b := by dsimp [y]; rw [min_eq_left ht,max_eq_right hab]
        exact (ne_of_lt hlt) he
      exact (show R=min b R from (min_eq_right (lt_of_not_ge hB).le).symm).le.trans (le_max_right ..)
    have hh := single_log_nonstationary hc hyc hyb hσ (abs_pos.mp hβp) (by simpa only [mul_comm] using (div_le_iff₀ hβp).mp hR)
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hU)
    apply div_le_div_of_nonneg_left (by norm_num) hβs
    exact (Real.sqrt_le_iff.mpr ⟨hβp.le, by nlinarith only [mul_nonneg hβp.le (sub_nonneg.mpr hβ)]⟩)
  have hci := singleLogKernel_continuousOn (b:=b) (σ:=σ) (g:=g) (β:=β) hypos
  have hcj := singleLogKernel_continuousOn (b:=y) (σ:=σ) (g:=g) (β:=β) (hc.trans_le ha)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hcj.intervalIntegrable_of_Icc hay)
    (hci.intervalIntegrable_of_Icc hyb)]
  refine (norm_add_le ..).trans ((add_le_add hleft hright).trans_eq ?_)
  dsimp only [C]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_angular {c σ g β : ℝ} (hc : 0<c) (hc₁ : c≤1)
    (hσ : σ≤1) (hβ : 1≤ |2*Real.pi*β|) :
    ‖positiveFourier (sharpLogMode c σ g) β‖ ≤
      c^(σ-1)*((14+10*Real.pi)/Real.sqrt |2*Real.pi*β|) := by
  have he : positiveFourier (sharpLogMode c σ g) β =
      ∫ x in c..1,singleLogKernel σ g (2*Real.pi*β) x := by
    unfold positiveFourier sharpLogMode
    have he(x : ℝ) : ((Set.Icc c 1).indicator (fun t => (↑(t^(σ-1)):ℂ) *
        Complex.exp (↑(g*Real.log t)*Complex.I)) x)*rotation (β*x) =
        (Set.Icc c 1).indicator (singleLogKernel σ g (2*Real.pi*β)) x := by
      by_cases hx : x∈Set.Icc c 1
      · simp only [indicator_of_mem hx]
        unfold rotation singleLogKernel
        rw [mul_assoc,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · simp [indicator_of_notMem hx]
    simp_rw [he,integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le hc₁,
      integral_Icc_eq_integral_Ioc]
  rw [he]
  exact single_log_angular_decay hc le_rfl hc₁ le_rfl hσ hβ

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set Filter MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem continuous_shifted_cap {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun v => ∫ x in (-R)..R, f (x+v)) := by
  have hc : Continuous (fun p : ℝ × ℝ => f (p.2+p.1)) :=
    hf.comp (continuous_snd.add continuous_fst)
  let g (v x : ℝ) := f (x+v)
  have hgc : Continuous (Function.uncurry g) := hc
  have hi := continuous_parametric_integral_of_continuous (μ:=volume) hgc
    (isCompact_Icc (a:=(-R)) (b:=R))
  simpa only [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    integral_Icc_eq_integral_Ioc,g] using hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem smoothCapAverage_eq_iterated {R η : ℝ} (hR : 0<R) (hη : 0<η)
    {f : ℝ → ℂ} (hf : Continuous f) :
    smoothCapAverage R η f =
      ((1/(2*η*R):ℝ):ℂ) * ∫ v in (-(η*R))..(η*R),∫ x in (-R)..R,f (x+v) := by
  let d := η*R
  have hd : 0<d := mul_pos hη hR
  let p (uv : ℝ × ℝ) := f (uv.1+uv.2)
  have hC : Continuous p := hf.comp (continuous_fst.add continuous_snd)
  have hI : Integrable p ((boxMeasure R).prod (boxMeasure d)) := by
    unfold boxMeasure
    rw [Measure.prod_restrict]
    have hh : IntegrableOn p (Set.Icc (-R) R ×ˢ Set.Icc (-d) d)
        ((volume:Measure ℝ).prod volume) :=
      hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hh.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hSum : Measurable (fun uv : ℝ × ℝ => uv.1+uv.2) := by fun_prop
  rw [smoothCapAverage,sumBoxes,integral_map hSum.aemeasurable hf.aestronglyMeasurable]
  change (((1/(2*η*R):ℝ):ℂ) * ∫ uv,p uv ∂((boxMeasure R).prod (boxMeasure d))) = _
  rw [integral_prod_symm p hI]
  simp only [boxMeasure,p,intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_of_le (by linarith : -d ≤ d),d]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem shifted_cap_difference {R v : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x in (-R)..R, f (x+v))-(∫ x in (-R)..R, f x) =
      (∫ x in R..(R+v),f x)-(∫ x in (-R)..(-R+v),f x) := by
  rw [intervalIntegral.integral_comp_add_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (-R) (-R+v)) (hf.intervalIntegrable (-R+v) (R+v))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (-R) R) (hf.intervalIntegrable R (R+v))
  apply eq_sub_of_add_eq
  calc
    _ = ((∫ x in (-R)..(-R+v), f x)+(∫ x in (-R+v)..(R+v), f x)) -
        (∫ x in (-R)..R,f x) := by abel
    _ = _ := by rw [h₁, ← h₂]; abel


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smoothCap_boundary_error {R η U : ℝ} (hR : 0<R) (hη : 0<η) (hU : 0 ≤ U)
    {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∀ x, |x-R| ≤ η*R ∨ |x+R| ≤ η*R → ‖f x‖ ≤ U) :
    ‖smoothCapAverage R η f-(∫ x in (-R)..R,f x)‖  ≤  2*(η*R)*U := by
  let d := η*R
  let c : ℝ := 1/(2*d)
  let B := ∫ x in (-R)..R,f x
  let F (v : ℝ) := ∫ x in (-R)..R, f (x+v)
  have hd : 0<d := mul_pos hη hR
  have hc : 0<c := by unfold c; positivity
  have hF : Continuous F := continuous_shifted_cap hR.le hf
  have hB : ((c:ℝ):ℂ)*(∫ _ in (-d)..d,B) = B := by
    rw [intervalIntegral.integral_const,← Complex.real_smul,smul_smul]
    have he : c*(d- -d)=1 := by
      change (1/(2*d))*(d- -d)=1
      field_simp [hd.ne']
      ring
    rw [he,one_smul]
  have edge (e v : ℝ) (hv : v∈Set.Icc (-d) d)
      (hroute : ∀ x, |x-e| ≤ d → ‖f x‖ ≤ U) :
      ‖∫ x in e..(e+v),f x‖ ≤ U * |v| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=f) (C:=U) (a:=e) (b:=e+v) (fun x hx => by
        apply hroute x
        have hh : x ∈ Set.uIcc e (e+v) := uIoc_subset_uIcc hx
        have hv₁ : -d ≤ v := hv.1
        have hv₂ : v ≤ d := hv.2
        have hl : e-d ≤ min e (e+v) := le_min (by linarith) (by linarith)
        have hr : max e (e+v) ≤ e+d := max_le (by linarith) (by linarith)
        exact abs_le.mpr ⟨by linarith only [hl.trans hh.1],by linarith only [hh.2.trans hr]⟩)
    simpa only [show e+v-e=v by ring] using hb
  have hbd' (v : ℝ) (hv : v∈Set.Icc (-d) d) : ‖F v-B‖ ≤ 2*d*U := by
    have ha := abs_le.mpr hv
    have hb₁ := edge R v hv (fun x hx => hbd x (Or.inl hx))
    have hb₂ := edge (-R) v hv (fun x hx => hbd x (Or.inr (by simpa only [sub_neg_eq_add] using hx)))
    change ‖(∫ x in (-R)..R,f (x+v))-B‖  ≤  _
    rw [show B=(∫ x in (-R)..R,f x) by rfl,shifted_cap_difference hf]
    exact (norm_sub_le ..).trans
      ((add_le_add hb₁ hb₂).trans (by nlinarith only [mul_le_mul_of_nonneg_left ha hU]))
  rw [smoothCapAverage_eq_iterated hR hη hf, show 2*η*R=2*d by dsimp [d]; ring]
  change ‖((c:ℝ):ℂ)*(∫ v in (-d)..d,F v)-B‖ ≤ 2*d*U
  rw [←hB,←mul_sub,←intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(-d)) (b:=d) (f:=fun v => F v-B) (C:=2*d*U) (fun v hv => by
      have ht := uIoc_subset_uIcc hv
      rw [uIcc_of_le (by linarith : -d ≤ d)] at ht
      exact hbd' v ht)
  refine (mul_le_mul_of_nonneg_left hi hc.le).trans_eq ?_
  rw [abs_of_nonneg (by linarith)]
  dsimp only [c]
  field_simp [hd.ne']
  <;> ring

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Finset Set Filter MeasureTheory
open scoped Interval FourierTransform
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def sharpLogWindow (a b σ g : ℝ) : ℝ → ℂ :=
  (Set.Icc a b).indicator (singleLogKernel σ g 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_eq_sharpMode (a σ g : ℝ) :
    sharpLogWindow a 1 σ g=sharpLogMode a σ g := by
  unfold sharpLogWindow sharpLogMode
  congr 1
  funext x
  simp [singleLogKernel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_integrable {a b : ℝ} (ha : 0 < a) (σ g : ℝ) :
    Integrable (sharpLogWindow a b σ g) := by
  unfold sharpLogWindow
  rw [integrable_indicator_iff measurableSet_Icc]
  have hC : ContinuousOn (singleLogKernel σ g 0) (Set.Icc a b) := singleLogKernel_continuousOn ha
  exact hC.integrableOn_compact isCompact_Icc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_fourier {a b : ℝ} (hab : a ≤ b) (σ g β : ℝ) :
    positiveFourier (sharpLogWindow a b σ g) β =
      ∫ x in a..b,singleLogKernel σ g (2*Real.pi*β) x := by
  unfold positiveFourier sharpLogWindow
  have he (x : ℝ) : (Set.Icc a b).indicator (singleLogKernel σ g 0) x * rotation (β*x) =
      (Set.Icc a b).indicator (singleLogKernel σ g (2*Real.pi*β)) x := by
    by_cases hx : x ∈ Set.Icc a b
    · simp only [indicator_of_mem hx]
      unfold singleLogKernel rotation
      rw [mul_assoc,←Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem hx]
  simp_rw [he,integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem positiveFourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (positiveFourier f) := by
  have he (β : ℝ) : positiveFourier f β = (𝓕 f) (-β) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      unfold rotation
      simp only [Real.inner_apply, smul_eq_mul]
      rw [mul_comm (f t)]
      congr 2
      push_cast
      ring
  change Continuous (fun β => positiveFourier f β)
  simp_rw [he]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp (continuous_neg : Continuous (fun x : ℝ => -x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_norm_integral {a b c σ g : ℝ}
    (hc : 0 < c) (ha : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hσ : σ ≤ 1) :
    (∫ x,‖sharpLogWindow a b σ g x‖) ≤ c^(σ-1) := by
  have he (x : ℝ) : ‖sharpLogWindow a b σ g x‖ =
      (Set.Icc a b).indicator (fun x : ℝ => x^(σ-1)) x := by
    by_cases hx : x ∈ Set.Icc a b
    · have hx0 := hc.trans_le (ha.trans hx.1)
      rw [sharpLogWindow,indicator_of_mem hx, indicator_of_mem hx, singleLogKernel,norm_mul,
        Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _),mul_one]
    · simp [sharpLogWindow,indicator_of_notMem hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hab]
  have hcX : ContinuousOn (fun x : ℝ => x^(σ-1)) (Set.Icc a b) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (hc.trans_le (ha.trans hx.1)).ne')
  calc
    _ ≤ ∫ x in a..b,c^(σ-1) := by
      apply intervalIntegral.integral_mono_on hab (hcX.intervalIntegrable_of_Icc hab) intervalIntegrable_const
      intro x hx
      exact Real.rpow_le_rpow_of_nonpos hc (ha.trans hx.1) (sub_nonpos.mpr hσ)
    _ = (b-a)*c^(σ-1) := by rw [intervalIntegral.integral_const]; rfl
    _ ≤ c^(σ-1) := mul_le_of_le_one_left (Real.rpow_nonneg hc.le _)
      (by linarith only [hc,ha,hb])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_split {a m b : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b)
    (σ g β : ℝ) :
    positiveFourier (sharpLogWindow a b σ g) β =
      positiveFourier (sharpLogWindow a m σ g) β+positiveFourier (sharpLogWindow m b σ g) β := by
  rw [sharpLogWindow_fourier (ham.trans hmb),sharpLogWindow_fourier ham,sharpLogWindow_fourier hmb]
  symm
  exact intervalIntegral.integral_add_adjacent_intervals
    ((singleLogKernel_continuousOn ha).intervalIntegrable_of_Icc ham)
    ((singleLogKernel_continuousOn (ha.trans_le ham)).intervalIntegrable_of_Icc hmb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem smoothCap_small_support {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x ∉ Set.Icc (0:ℝ) (1/4),f x=0)
    (hg0 : ∀ x ∉ Set.Icc (0:ℝ) (1/4),g x=0) :
    ‖smoothCapAverage R η (fun β => positiveFourier f β*positiveFourier g β*rotation (-β))‖ ≤
      (4/(η*R))*(∫ x,‖f x‖)*(∫ x,‖g x‖) := by
  have he := signed_smoothed_pair (n:=1) hR hη hf hg
  simp only [mul_one] at he
  rw [he]
  let μ := (volume:Measure ℝ).prod (volume:Measure ℝ)
  let K (s : ℝ) := (smoothCapKernel R η s:ℂ)
  let F (z : ℝ × ℝ) := f z.1*g z.2*K (z.1+z.2-1)
  let G (z : ℝ × ℝ) := (4/(η*R))*‖f z.1‖*‖g z.2‖
  have hG : Integrable G μ := (hf.norm.const_mul _).mul_prod hg.norm
  have hKc : Continuous (fun z : ℝ × ℝ => K (z.1+z.2-1)) := by unfold K smoothCapKernel; fun_prop
  have hMeas : AEStronglyMeasurable F μ := by
    exact (hf.mul_prod hg).aestronglyMeasurable.mul hKc.aestronglyMeasurable
  have hle (z : ℝ × ℝ) : ‖F z‖ ≤ G z := by
    by_cases hx : z.1 ∈ Set.Icc (0:ℝ) (1/4)
    · by_cases hy : z.2 ∈ Set.Icc (0:ℝ) (1/4)
      · have ht : z.1+z.2-1 ≤ -(1/2) := by linarith only [hx.2,hy.2]
        have hn : z.1+z.2-1 ≠ 0 := by linarith only [ht]
        have hp : 1/4 ≤ (z.1+z.2-1)^2 := by
          have hab : 1/2 ≤ -(z.1+z.2-1) := by linarith only [ht]
          nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hab 2]
        have hK := (capKernel_tail hR hη hn).trans
          (show 1/(η*R*(z.1+z.2-1)^2) ≤ 4/(η*R) by
            rw [show (4:ℝ)/(η*R)=1/(η*R*(1/4)) by ring]
            exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity)))
        dsimp only [F,G]
        rw [norm_mul,norm_mul]
        exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by ring)
      · simp [F,G,hg0 z.2 hy]
    · simp [F,G,hf0 z.1 hx]
  have hF : Integrable F μ := hG.mono' hMeas (Eventually.of_forall hle)
  change ‖∫ z,F z ∂μ‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hF.norm hG hle).trans_eq ?_)
  unfold G μ
  rw [integral_prod_mul (f:=fun x : ℝ => (4/(η*R))*‖f x‖) (g:=fun x : ℝ => ‖g x‖),integral_const_mul]

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def pairedAngular (f g : ℝ → ℂ) (β : ℝ) : ℂ :=
  f β*g β*rotation (-β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def capIntegral (R : ℝ) (ort : ℝ → ℂ) : ℂ :=
  ∫ β in (-R)..R,ort β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def signedAngularAnnulus (R S : ℝ) (f g : ℝ → ℂ) : ℂ :=
  capIntegral S (pairedAngular f g)-capIntegral R (pairedAngular f g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pairedAngular_continuous {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairedAngular f g) :=
  (hf.mul hg).mul (rotation_continuous.comp (continuous_neg : Continuous (fun x : ℝ => -x)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pairedAngular_norm {f g : ℝ → ℂ} (β : ℝ) :
    ‖pairedAngular f g β‖ = ‖f β‖*‖g β‖ := by simp [pairedAngular,norm_mul,rotation_norm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem smoothCap_paired_error {R η A B : ℝ} (hR : 2≤R) (hη : 0<η)
    (hη' : η≤1/2) (hA : 0≤A) (hB : 0≤B)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ β : ℝ, 1≤ |β| → ‖f β‖≤A/Real.sqrt |β|)
    (hG : ∀ β : ℝ, 1≤ |β| → ‖g β‖≤B/Real.sqrt |β|) :
    ‖smoothCapAverage R η (pairedAngular f g)-capIntegral R (pairedAngular f g)‖ ≤ 4*η*A*B := by
  have hRp : 0<R := by linarith only [hR]
  let U := 2*A*B/R
  have hU : 0≤U := by dsimp [U]; positivity
  have hb (x : ℝ) (hx : |x-R|≤η*R ∨ |x+R|≤η*R) :
      ‖pairedAngular f g x‖ ≤ U := by
    have he : η*R≤R/2 := by
      have hh := mul_le_mul_of_nonneg_right hη' hRp.le
      linarith only [hh]
    have hx' : R/2≤ |x| := by
      rcases hx with hx|hx
      · have htt := abs_add_le (R-x) x
        rw [show R-x+x=R by ring,abs_of_pos hRp,abs_sub_comm R x] at htt
        linarith only [htt, hx,he]
      · have htt := abs_add_le (x+R) (-x)
        rw [show x+R+ -x=R by ring,abs_of_pos hRp,abs_neg] at htt
        linarith only [htt,hx,he]
    have hxp : 0 < |x| := (half_pos hRp).trans_le hx'
    have hx1 : 1≤ |x| := (show 1≤R/2 by linarith only [hR]).trans hx'
    rw [pairedAngular_norm]
    calc
      _ ≤ (A/Real.sqrt |x|)*(B/Real.sqrt |x|) :=
        mul_le_mul (hF x hx1) (hG x hx1) (norm_nonneg _) (by positivity)
      _ = (A*B)/|x| := by rw [div_mul_div_comm,←pow_two,Real.sq_sqrt hxp.le]
      _ ≤ (A*B)/(R/2) := div_le_div_of_nonneg_left (by positivity) (half_pos hRp) hx'
      _ = U := by dsimp [U]; ring
  refine (smoothCap_boundary_error hRp hη hU (pairedAngular_continuous hf hg) hb).trans_eq ?_
  unfold U
  field_simp [hRp.ne']
  <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogMode_angular_simple {c σ g : ℝ} (hc : 0<c) (hc1 : c≤1) (hσ : σ≤1)
    (β : ℝ) (hβ : 1≤ |β|) :
    ‖positiveFourier (sharpLogMode c σ g) β‖ ≤ c^(σ-1)*(14+10*Real.pi)/Real.sqrt |β| := by
  have hπ : 1≤2*Real.pi := by linarith only [Real.pi_gt_three]
  have ht : |β|≤ |2*Real.pi*β| := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hπ
  refine (sharpLogMode_angular hc hc1 hσ (hβ.trans ht)).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hβ))
    (Real.sqrt_le_sqrt ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_annulus_curvature {c σ τ g h R S η : ℝ}
    (hc : 0<c) (hc1 : c≤1) (hσ : σ≤1) (hτ : τ≤1) (hΓ : 1≤ |g|+|h|)
    (hR : 2≤R) (hRS : R≤S) (hη : 0<η) (hη' : η≤1/2) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogMode c σ g))
      (positiveFourier (sharpLogMode c τ h))‖ ≤
      (c^(σ-1)*c^(τ-1))*
        (2*((20+5*Real.pi)/Real.sqrt (|g|+|h|))*(6+2*Real.log (1/η))+
          8*η*(14+10*Real.pi)^2) := by
  let f := positiveFourier (sharpLogMode c σ g)
  let k := positiveFourier (sharpLogMode c τ h)
  let A := c^(σ-1)
  let B := c^(τ-1)
  let C := 14+10*Real.pi
  let G := (20+5*Real.pi)/Real.sqrt (|g|+|h|)
  let L := 6+2*Real.log (1/η)
  have hA : 0≤A := Real.rpow_nonneg hc.le _
  have hB : 0≤B := Real.rpow_nonneg hc.le _
  have hC : 0≤C := by dsimp [C]; positivity
  have hf : Continuous f := positiveFourier_continuous (sharpLogMode_integrable hc _ _)
  have hk : Continuous k := positiveFourier_continuous (sharpLogMode_integrable hc _ _)
  have cap (U : ℝ) (hU : 2≤U) :
      ‖capIntegral U (pairedAngular f k)‖ ≤ (A*B)*G*L+4*η*(A*C)*(B*C) := by
    let P := pairedAngular f k
    have hU' : 0<U := by linarith only [hU]
    have hS : ‖smoothCapAverage U η P‖≤ (A*B)*G*L :=
      sharpLogMode_smoothed_bound hc hσ hτ hΓ hU' hη (hη'.trans (by norm_num))
    have hE := smoothCap_paired_error hU hη hη' (mul_nonneg hA hC) (mul_nonneg hB hC) hf hk
      (sharpLogMode_angular_simple hc hc1 hσ) (sharpLogMode_angular_simple hc hc1 hτ)
    have hin : capIntegral U P=smoothCapAverage U η P-
        (smoothCapAverage U η P-capIntegral U P) := by abel
    rw [hin]
    exact (norm_sub_le ..).trans (add_le_add hS hE)
  unfold signedAngularAnnulus
  refine (norm_sub_le ..).trans ((add_le_add (cap S (hR.trans hRS)) (cap R hR)).trans_eq ?_)
  dsimp only [A,B,C,G,L]
  ring

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signedAnnulus_eq_tails {R S : ℝ} (hR : 0≤R) (hRS : R≤S)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    signedAngularAnnulus R S f g =
      (∫ β in (-S)..(-R),pairedAngular f g β)+(∫ β in R..S,pairedAngular f g β) := by
  let F := pairedAngular f g
  have hF : Continuous F := pairedAngular_continuous hf hg
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) (-S) (-R)) (hF.intervalIntegrable (-R) R)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) (-S) R) (hF.intervalIntegrable R S)
  change (∫ β in (-S)..S,F β)-(∫ β in (-R)..R,F β)=_
  rw [←h₂,←h₁]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem paired_annulus_power_bound {R S C p : ℝ} (hR : 0<R) (hRS : R≤S)
    (hC : 0≤C) (hp : p < -1)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hB : ∀ β : ℝ, R≤ |β| → ‖f β‖*‖g β‖≤C*|β|^p) :
    ‖signedAngularAnnulus R S f g‖ ≤ 2*C*R^(p+1)/(-p-1) := by
  let F := pairedAngular f g
  have hF : Continuous F := pairedAngular_continuous hf hg
  have hzero : (0:ℝ) ∉ Set.uIcc R S := by
    rw [Set.uIcc_of_le hRS,Set.mem_Icc]
    exact fun h => (not_le_of_gt hR) h.1
  have hint : (∫ β in R..S,C*β^p) ≤ C*R^(p+1)/(-p-1) := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨ne_of_lt hp,hzero⟩)]
    have eqn : (S^(p+1)-R^(p+1))/(p+1)=(R^(p+1)-S^(p+1))/(-p-1) := by
      rw [show -p-1=-(p+1) by ring,div_neg,←neg_div,neg_sub]
    rw [eqn]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (hR.le.trans hRS) _)) (by linarith only [hp])) hC).trans_eq ?_
    ring
  have hcont : ContinuousOn (fun β : ℝ => C*β^p) (Set.Icc R S) := by
    have h : ContinuousOn (fun β : ℝ => β^p) (Set.Icc R S) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (hR.trans_le hx.1).ne')
    exact h.const_mul C
  have hP : ‖∫ β in R..S,F β‖≤C*R^(p+1)/(-p-1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRS).trans ?_
    refine (intervalIntegral.integral_mono_on hRS (hF.norm.intervalIntegrable _ _)
      (hcont.intervalIntegrable_of_Icc hRS) (fun β hβ => ?_)).trans ?_
    · change ‖pairedAngular f g β‖≤_
      rw [pairedAngular_norm]
      simpa only [abs_of_pos (hR.trans_le hβ.1)] using hB β (by simpa only [abs_of_pos (hR.trans_le hβ.1)] using hβ.1)
    · exact hint
  have hN : ‖∫ β in (-S)..(-R),F β‖≤C*R^(p+1)/(-p-1) := by
    rw [←intervalIntegral.integral_comp_neg F]
    have hneg := hF.comp (continuous_neg : Continuous (fun x : ℝ => -x))
    refine (intervalIntegral.norm_integral_le_integral_norm hRS).trans ?_
    refine (intervalIntegral.integral_mono_on hRS (hneg.norm.intervalIntegrable _ _)
      (hcont.intervalIntegrable_of_Icc hRS) (fun β hβ => ?_)).trans ?_
    · change ‖pairedAngular f g (-β)‖≤_
      rw [pairedAngular_norm]
      simpa only [abs_neg,abs_of_pos (hR.trans_le hβ.1)] using
        hB (-β) (by simpa only [abs_neg,abs_of_pos (hR.trans_le hβ.1)] using hβ.1)
    · exact hint
  rw [signedAnnulus_eq_tails hR.le hRS hf hg]
  exact (norm_add_le ..).trans ((add_le_add hN hP).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_fourier_angular {a b c σ g β : ℝ}
    (hc : 0<c) (ha : c≤a) (hab : a≤b) (hb : b≤1) (hσ : σ≤1)
    (hβ : 1≤ |β|) :
    ‖positiveFourier (sharpLogWindow a b σ g) β‖ ≤ c^(σ-1)*(14+10*Real.pi)/Real.sqrt |β| := by
  have hπ : 1≤2*Real.pi := by linarith only [Real.pi_gt_three]
  have ht : |β|≤ |2*Real.pi*β| := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hπ
  rw [sharpLogWindow_fourier hab]
  refine (single_log_angular_decay hc ha hab hb hσ (hβ.trans ht)).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hβ))
    (Real.sqrt_le_sqrt ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_fourier_separated {a b c σ g β : ℝ}
    (hc : 0<c) (ha : c≤a) (hab : a≤b) (hσ : σ≤1) (hβ : β≠0)
    (hsep : 2 * |g|≤ |β| *a) :
    ‖positiveFourier (sharpLogWindow a b σ g) β‖ ≤ c^(σ-1)*8/|β| := by
  have hπ : 1≤2*Real.pi := by linarith only [Real.pi_gt_three]
  have ht : |β|≤ |2*Real.pi*β| := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hπ
  rw [sharpLogWindow_fourier hab]
  refine (single_log_nonstationary hc ha hab hσ (mul_ne_zero (by positivity) hβ)
    (hsep.trans (mul_le_mul_of_nonneg_right ht (hc.le.trans ha)))).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hβ) ht

end
end GoldbachOuterOscillation




namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signedAngularAnnulus_add_left {R S : ℝ} {f g k : ℝ→ℂ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    signedAngularAnnulus R S (fun β => f β+g β) k =
      signedAngularAnnulus R S f k+signedAngularAnnulus R S g k := by
  unfold signedAngularAnnulus capIntegral
  have he : pairedAngular (fun β => f β+g β) k =
      (fun β => pairedAngular f k β+pairedAngular g k β) := by funext β; simp [pairedAngular,add_mul]
  rw [he]
  have hF := pairedAngular_continuous hf hk
  have hG := pairedAngular_continuous hg hk
  rw [intervalIntegral.integral_add (hF.intervalIntegrable (-S) S) (hG.intervalIntegrable (-S) S),
    intervalIntegral.integral_add (hF.intervalIntegrable (-R) R) (hG.intervalIntegrable (-R) R)]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signedAngularAnnulus_comm (R S : ℝ) (f g : ℝ→ℂ) :
    signedAngularAnnulus R S f g=signedAngularAnnulus R S g f := by
  have he : pairedAngular f g=pairedAngular g f := by funext β; simp [pairedAngular,mul_comm]
  simp only [signedAngularAnnulus,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem signedAngularAnnulus_add_right {R S : ℝ} {f g k : ℝ→ℂ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    signedAngularAnnulus R S f (fun β => g β+k β) =
      signedAngularAnnulus R S f g+signedAngularAnnulus R S f k := by
  rw [signedAngularAnnulus_comm R S f,
    signedAngularAnnulus_add_left hg hk hf,
    signedAngularAnnulus_comm R S g f,signedAngularAnnulus_comm R S k f]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem capIntegral_low_low {c σ τ g h R η : ℝ} (hc : 0 < c) (hc4 : c ≤ 1/4)
    (hσ : σ ≤ 1) (hτ : τ ≤ 1) (hR : 2 ≤ R) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ‖capIntegral R (pairedAngular (positiveFourier (sharpLogWindow c (1/4) σ g))
      (positiveFourier (sharpLogWindow c (1/4) τ h)))‖ ≤
      (c^(σ-1)*c^(τ-1))*(4/(η*R)+4*η*(14+10*Real.pi)^2) := by
  let f := sharpLogWindow c (1/4) σ g
  let k := sharpLogWindow c (1/4) τ h
  let F := positiveFourier f
  let G := positiveFourier k
  let A := c^(σ-1)
  let B := c^(τ-1)
  let C := 14+10*Real.pi
  have hA : 0 ≤ A := Real.rpow_nonneg hc.le _
  have hB : 0 ≤ B := Real.rpow_nonneg hc.le _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR' : 0 < R := by linarith only [hR]
  have hf := sharpLogWindow_integrable (b:=1/4) hc σ g
  have hg := sharpLogWindow_integrable (b:=1/4) hc τ h
  have hz (e v x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) (1/4)) : sharpLogWindow c (1/4) e v x=0 := by
    unfold sharpLogWindow
    have hh : x ∉ Set.Icc c (1/4) := fun h => hx ⟨hc.le.trans h.1,h.2⟩
    exact indicator_of_notMem hh _
  have hBnd := (smoothCap_small_support hR' hη hf hg (hz σ g) (hz τ h)).trans
    (mul_le_mul
      (mul_le_mul_of_nonneg_left (sharpLogWindow_norm_integral hc le_rfl hc4 (by norm_num) hσ) (by positivity))
      (sharpLogWindow_norm_integral hc le_rfl hc4 (by norm_num) hτ) (integral_nonneg fun _=>norm_nonneg _)
      (by positivity))
  have hE := smoothCap_paired_error hR hη hη' (mul_nonneg hA hC) (mul_nonneg hB hC)
    (positiveFourier_continuous hf) (positiveFourier_continuous hg)
      (fun β hβ => sharpLogWindow_fourier_angular hc le_rfl hc4 (by norm_num) hσ hβ)
      (fun β hβ => sharpLogWindow_fourier_angular hc le_rfl hc4 (by norm_num) hτ hβ)
  let D := pairedAngular F G
  have hin : capIntegral R D=smoothCapAverage R η D-
      (smoothCapAverage R η D-capIntegral R D) := by abel
  change ‖capIntegral R D‖ ≤ _
  rw [hin]
  exact (norm_sub_le ..).trans ((add_le_add hBnd hE).trans_eq (by dsimp [A,B,C]; ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpLogWindow_pair_half_decay {a b d e c σ τ g h R S : ℝ}
    (hc : 0 < c) (ha : c ≤ a) (hab : a ≤ b) (hd : c ≤ d) (hde : d ≤ e) (he : e ≤ 1)
    (hσ : σ ≤ 1) (hτ : τ ≤ 1) (hR : 2 ≤ R) (hRS : R ≤ S) (hSep : 2*|g| ≤ R*a) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogWindow a b σ g))
      (positiveFourier (sharpLogWindow d e τ h))‖ ≤
      (c^(σ-1)*c^(τ-1))*(32*(14+10*Real.pi)/Real.sqrt R) := by
  let F := positiveFourier (sharpLogWindow a b σ g)
  let G := positiveFourier (sharpLogWindow d e τ h)
  let A := c^(σ-1)
  let B := c^(τ-1)
  let C := 14+10*Real.pi
  have hA : 0 ≤ A := Real.rpow_nonneg hc.le _
  have hB : 0 ≤ B := Real.rpow_nonneg hc.le _
  have hC : 0 < C := by dsimp [C]; positivity
  have hR0 : 0 < R := by linarith only [hR]
  have hf : Continuous F := positiveFourier_continuous (sharpLogWindow_integrable (hc.trans_le ha) σ g)
  have hg : Continuous G := positiveFourier_continuous (sharpLogWindow_integrable (hc.trans_le hd) τ h)
  have hpow (x : ℝ) (hx : 0 < x) :
      x^(-(3/2:ℝ)) = 1/(x*Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hx.le,one_div]
    congr 1
    calc
      _ = x^((1:ℝ)+1/2) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
  have hBnd (β : ℝ) (hβ : R ≤ |β|) : ‖F β‖*‖G β‖ ≤ (8*A*B*C)*|β|^(-(3/2:ℝ)) := by
    have hβ0 := hR0.trans_le hβ
    have hβ1 := (show 1 ≤ R by linarith only [hR]).trans hβ
    have h₁ := sharpLogWindow_fourier_separated hc ha hab hσ (abs_pos.mp hβ0)
      (hSep.trans (mul_le_mul_of_nonneg_right hβ (hc.le.trans ha)))
    have h₂ := sharpLogWindow_fourier_angular (g:=h) hc hd hde he hτ hβ1
    calc
      _ ≤ (A*8/|β|)*(B*C/Real.sqrt |β|) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by rw [hpow _ hβ0,div_mul_div_comm]; ring
  refine (paired_annulus_power_bound hR0 hRS (show 0 ≤ 8*A*B*C by positivity)
    (show (-(3/2:ℝ)) < -1 by norm_num) hf hg hBnd).trans_eq ?_
  rw [show (-(3/2:ℝ))+1=-(1/2:ℝ) by norm_num,Real.rpow_neg hR0.le,←Real.sqrt_eq_rpow]
  dsimp [A,B,C]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_annulus_small_height {c σ τ g h R S η : ℝ}
    (hc : 0 < c) (hc4 : c ≤ 1/4) (hσ : σ ≤ 1) (hτ : τ ≤ 1)
    (hR : 2 ≤ R) (hRS : R ≤ S) (hη : 0 < η) (hη' : η ≤ 1/2) (hΓ : |g|+|h| ≤ R/8) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogMode c σ g))
      (positiveFourier (sharpLogMode c τ h))‖ ≤
      (c^(σ-1)*c^(τ-1))*
        (8/(η*R)+8*η*(14+10*Real.pi)^2+64*(14+10*Real.pi)/Real.sqrt R) := by
  let l₁ := positiveFourier (sharpLogWindow c (1/4) σ g)
  let u₁ := positiveFourier (sharpLogWindow (1/4) 1 σ g)
  let l₂ := positiveFourier (sharpLogWindow c (1/4) τ h)
  let u₂ := positiveFourier (sharpLogWindow (1/4) 1 τ h)
  let f := positiveFourier (sharpLogMode c σ g)
  let k := positiveFourier (sharpLogMode c τ h)
  have he₁ : f=(fun β => l₁ β+u₁ β) := by
    funext β
    dsimp [f,l₁,u₁]
    rw [←sharpLogWindow_eq_sharpMode]
    exact sharpLogWindow_split hc hc4 (by norm_num) σ g β
  have he₂ : k=(fun β => l₂ β+u₂ β) := by
    funext β
    dsimp [k,l₂,u₂]
    rw [←sharpLogWindow_eq_sharpMode]
    exact sharpLogWindow_split hc hc4 (by norm_num) τ h β
  have hl₁ : Continuous l₁ := positiveFourier_continuous (sharpLogWindow_integrable hc σ g)
  have hu₁ : Continuous u₁ := positiveFourier_continuous (sharpLogWindow_integrable (by norm_num) σ g)
  have hl₂ : Continuous l₂ := positiveFourier_continuous (sharpLogWindow_integrable hc τ h)
  have hu₂ : Continuous u₂ := positiveFourier_continuous (sharpLogWindow_integrable (by norm_num) τ h)
  have hk : Continuous k := positiveFourier_continuous (sharpLogMode_integrable hc τ h)
  have hR0 : 0 < R := by linarith only [hR]
  have hSep₁ : 2*|g| ≤ R*(1/4) := by linarith only [hΓ,abs_nonneg h]
  have hSep₂ : 2*|h| ≤ R*(1/4) := by linarith only [hΓ,abs_nonneg g]
  have hAB : 0 ≤ c^(σ-1)*c^(τ-1) := mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hc.le _)
  have hll : ‖signedAngularAnnulus R S l₁ l₂‖ ≤ (c^(σ-1)*c^(τ-1))*
      (8/(η*R)+8*η*(14+10*Real.pi)^2) := by
    unfold signedAngularAnnulus
    refine (norm_sub_le ..).trans ((add_le_add (capIntegral_low_low hc hc4 hσ hτ (hR.trans hRS) hη hη')
      (capIntegral_low_low hc hc4 hσ hτ hR hη hη')).trans ?_)
    have hS0 := hR0.trans_le hRS
    have hq := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) (mul_pos hη hR0)
      (mul_le_mul_of_nonneg_left hRS hη.le)
    calc
      _ ≤ (c^(σ-1)*c^(τ-1))*(4/(η*R)+4*η*(14+10*Real.pi)^2)+
          (c^(σ-1)*c^(τ-1))*(4/(η*R)+4*η*(14+10*Real.pi)^2) := by gcongr
      _ = _ := by ring
  have hlh : ‖signedAngularAnnulus R S l₁ u₂‖ ≤ (c^(σ-1)*c^(τ-1))*
      (32*(14+10*Real.pi)/Real.sqrt R) := by
    rw [signedAngularAnnulus_comm]
    rw [mul_comm (c^(σ-1))]
    exact sharpLogWindow_pair_half_decay hc hc4 (by norm_num) le_rfl hc4 (by norm_num)
      hτ hσ hR hRS hSep₂
  have hhl : ‖signedAngularAnnulus R S u₁ k‖ ≤ (c^(σ-1)*c^(τ-1))*
      (32*(14+10*Real.pi)/Real.sqrt R) := by
    dsimp [k]
    rw [←sharpLogWindow_eq_sharpMode]
    exact sharpLogWindow_pair_half_decay hc hc4 (by norm_num) le_rfl (hc4.trans (by norm_num))
      le_rfl hσ hτ hR hRS hSep₁
  change ‖signedAngularAnnulus R S f k‖ ≤ _
  have he : signedAngularAnnulus R S l₁ k = signedAngularAnnulus R S l₁ l₂+signedAngularAnnulus R S l₁ u₂ := by
    rw [he₂,signedAngularAnnulus_add_right hl₁ hl₂ hu₂]
  rw [he₁,signedAngularAnnulus_add_left hl₁ hu₁ hk,he]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hll hlh)) hhl) |>.trans_eq ?_
  ring

end
end GoldbachOuterOscillation


namespace GoldbachOuterOscillation

open Set MeasureTheory GoldbachTwistedMellin
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def normalizedZeroFactor (n : ℝ) (s : ℂ) : ℂ :=
  (↑(n^s.re):ℂ)*Complex.exp (↑(s.im*Real.log n)*Complex.I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem normalizedZeroFactor_norm {n : ℝ} (hn : 0 < n) (s : ℂ) :
    ‖normalizedZeroFactor n s‖=n^s.re := by
  rw [normalizedZeroFactor,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn.le _),mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sharpMode_physical_scaling {a n β : ℝ} (ha : 0 < a) (han : a ≤ n) (s : ℂ) :
    (∫ x in a..n,density (2*Real.pi*β) s x) =
      normalizedZeroFactor n s*positiveFourier (sharpLogMode (a/n) s.re s.im) (n*β) := by
  have hn := ha.trans_le han
  let c := a/n
  have hc : 0 < c := div_pos ha hn
  have hc1 : c ≤ 1 := (div_le_one hn).mpr han
  have hnc : n*c=a := by dsimp [c]; field_simp
  rw [←sharpLogWindow_eq_sharpMode,sharpLogWindow_fourier hc1]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc c 1) :
      density (2*Real.pi*β) s (n*x) =
        ((↑(n^(s.re-1)):ℂ)*Complex.exp (↑(s.im*Real.log n)*Complex.I))*
          singleLogKernel s.re s.im (2*Real.pi*(n*β)) x := by
    rw [uIcc_of_le hc1] at hx
    have hx0 := hc.trans_le hx.1
    rw [density_eq (mul_pos hn hx0),singleLogKernel,Real.mul_rpow hn.le hx0.le,
      Real.log_mul hn.ne' hx0.ne']
    have he : 2*Real.pi*β*(n*x)+s.im*(Real.log n+Real.log x) =
        s.im*Real.log n+(2*Real.pi*(n*β)*x+s.im*Real.log x) := by ring
    rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
    push_cast
    ring
  have hin := intervalIntegral.integral_congr (μ:=volume) hd
  rw [intervalIntegral.integral_comp_mul_left _ hn.ne',hnc,mul_one,
    intervalIntegral.integral_const_mul] at hin
  have hmul := congrArg (fun w : ℂ => (n:ℂ)*w) hin
  simp only [Complex.real_smul,Complex.ofReal_inv,←mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne'),one_mul] at hmul
  refine hmul.trans ?_
  have eqn : n*n^(s.re-1)=n^s.re := by
    rw [Real.rpow_sub_one hn.ne']
    field_simp [hn.ne']
  unfold normalizedZeroFactor
  push_cast [←eqn]
  ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tapered_sharp_mode_error {a n β : ℝ} (ha : 0 < a) (han : a+1 ≤ n)
    (s : ℂ) (hσ : s.re ≤ 1) :
    ‖transform a n (2*Real.pi*β) s -
      normalizedZeroFactor n s*positiveFourier (sharpLogMode (a/n) s.re s.im) (n*β)‖ ≤
       2*a^(s.re-1) := by
  have haN : a ≤ n := by linarith only [han]
  have hn : 0 < n := ha.trans_le haN
  let F := density (2*Real.pi*β) s
  let C := a^(s.re-1)
  have hC : 0 ≤ C := Real.rpow_nonneg ha.le _
  have hδ (e u : ℝ) (hE : a ≤ e) (hu : 0 ≤ u) :
      ‖∫ x in e..e+u,F x‖ ≤ C*u := by
    have hb (x : ℝ) (hx : x ∈ Set.uIoc e (e+u)) : ‖F x‖ ≤ C := by
      have hle : e ≤ e+u := by linarith only [hu]
      have hx := Set.uIoc_subset_uIcc hx
      rw [uIcc_of_le hle] at hx
      have hx0 := ha.trans_le (hE.trans hx.1)
      unfold F
      rw [density_eq hx0,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _),mul_one]
      exact Real.rpow_le_rpow_of_nonpos ha (hE.trans hx.1) (sub_nonpos.mpr hσ)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (C:=C) hb).trans_eq ?_
    rw [show e+u-e=u by ring,abs_of_nonneg hu]
  have hshift (u : ℝ) (hu : 0 ≤ u) :
      (∫ x in a+u..n+u,F x)-(∫ x in a..n,F x) =
        (∫ x in n..n+u,F x)-(∫ x in a..a+u,F x) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (integral_density ha (show a ≤ a+u by linarith only [hu]) (2*Real.pi*β) s)
      (integral_density (show 0 < a+u by linarith only [ha,hu]) (show a+u ≤ n+u by linarith only [haN]) (2*Real.pi*β) s)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (integral_density ha haN (2*Real.pi*β) s)
      (integral_density hn (show n ≤ n+u by linarith only [hu]) (2*Real.pi*β) s)
    change (∫ x in a..a+u,F x)+(∫ x in a+u..n+u,F x)=∫ x in a..n+u,F x at h₁
    change (∫ x in a..n,F x)+(∫ x in n..n+u,F x)=∫ x in a..n+u,F x at h₂
    have he := h₁.trans h₂.symm
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he)
  rw [←sharpMode_physical_scaling ha haN s,transform_eq_average ha han]
  let P (u : ℝ) := ∫ x in a+u..n+u,F x
  let B := ∫ x in a..n,F x
  have hI : IntervalIntegrable P volume 0 1 := by
    have hb : ContinuousOn (fun v : ℝ => ∫ x in a..v,F x) (Set.Icc a (n+1)) := by
      intro x hx
      have hD : HasDerivAt (fun v : ℝ => ∫ y in a..v,F y) (F x) x := by
        apply intervalIntegral.integral_hasDerivAt_right (integral_density ha hx.1 (2*Real.pi*β) s)
        · exact ContinuousAt.stronglyMeasurableAtFilter (s := Ioi (0:ℝ)) isOpen_Ioi
            (fun y hy => continuousAt_density (2*Real.pi*β) s hy) x (ha.trans_le hx.1)
        · exact continuousAt_density (2*Real.pi*β) s (ha.trans_le hx.1)
      exact hD.continuousAt.continuousWithinAt
    have h₁ : ContinuousOn (fun u : ℝ => ∫ x in a..a+u,F x) (Set.Icc 0 1) := by
      exact hb.comp ((continuous_const.add continuous_id).continuousOn) (fun u hu =>
        ⟨by linarith only [hu.1], by linarith only [hu.2,haN]⟩)
    have h₂ : ContinuousOn (fun u : ℝ => ∫ x in a..n+u,F x) (Set.Icc 0 1) := by
      exact hb.comp ((continuous_const.add continuous_id).continuousOn) (fun u hu =>
        ⟨by linarith only [hu.1,haN], by linarith only [hu.2]⟩)
    refine ((h₂.sub h₁).congr ?_).intervalIntegrable_of_Icc zero_le_one
    intro u hu
    have heq : (∫ x in a+u..n+u,F x) = (∫ x in a..n+u,F x)-(∫ x in a..a+u,F x) :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (integral_density ha (show a ≤ a+u by linarith only [hu.1]) (2*Real.pi*β) s)
        (integral_density (show 0 < a+u by linarith only [ha,hu.1])
          (show a+u ≤ n+u by linarith only [haN]) (2*Real.pi*β) s))
    first | exact heq | exact heq.symm
  change ‖(∫ u in (0:ℝ)..1,P u)-B‖ ≤ 2*C
  have hB : (∫ _x in (0:ℝ)..1,B)=B := by simp
  rw [←hB,←intervalIntegral.integral_sub hI intervalIntegrable_const]
  have hEstimate := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=fun u => P u-B) (C:=2*C) (fun u hu => by
      have hh := Set.uIoc_subset_uIcc hu
      rw [uIcc_of_le zero_le_one] at hh
      change ‖(∫ x in a+u..n+u,F x)-(∫ x in a..n,F x)‖ ≤ 2*C
      rw [hshift u hh.1]
      refine (norm_sub_le ..).trans ((add_le_add (hδ n u haN hh.1) (hδ a u le_rfl hh.1)).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hh.2 hC])
  simpa only [sub_zero,abs_one,mul_one] using hEstimate

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open GoldbachTwistedMellin MeasureTheory Set Filter
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem taper_concat {a b c : ℝ} (hab : a+1≤b) (hbc : b+1≤c) (x : ℝ) :
    taper a b x+taper b c x=taper a c x := by
  by_cases h : x≤b
  · rw [taper_left h,add_zero]
    have h₁ : (1:ℝ)≤b+1-x := by linarith
    have h₂ : (1:ℝ)≤c+1-x := by linarith
    simp [taper,min_eq_left h₁,min_eq_left h₂]
  by_cases h' : b+1≤x
  · rw [taper_right h',zero_add]
    have h₁ : (1:ℝ)≤x-b := by linarith
    have h₂ : (1:ℝ)≤x-a := by linarith
    simp only [taper,min_eq_right (show min (1:ℝ) (c+1-x)≤x-b from (min_le_left ..).trans h₁),
      min_eq_right (show min (1:ℝ) (c+1-x)≤x-a from (min_le_left ..).trans h₂)]
  have hbr : x∈Set.Icc b (b+1) := ⟨le_of_not_ge h,le_of_not_ge h'⟩
  have hac : x∈Set.Icc (a+1) c := ⟨hab.trans hbr.1,hbr.2.trans hbc⟩
  rw [taper_fall hab hbr,taper_rise hbc hbr,taper_flat hac]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def taperedZeroDensity (a b : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (taper a b x:ℂ)*(x:ℂ)^(s-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem taperedZeroDensity_zero {a b x : ℝ} (hx : x∉Set.Icc a (b+1)) (s : ℂ) :
    taperedZeroDensity a b s x=0 := by
  by_cases h : x≤a
  · simp [taperedZeroDensity,taper_left h]
  · have h' : b+1≤x := le_of_not_ge fun hr => hx ⟨(lt_of_not_ge h).le,hr⟩
    simp [taperedZeroDensity,taper_right h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem taperedZeroDensity_integrable {a b : ℝ} (ha : 0<a) (s : ℂ) :
    Integrable (taperedZeroDensity a b s) := by
  have hc : ContinuousOn (taperedZeroDensity a b s) (Set.Icc a (b+1)) := by
    unfold taperedZeroDensity
    apply (Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn.mul
    intro x hx
    exact (differentiableAt_id.ofReal_cpow_const (s-1) (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt
  have hE : (Set.Icc a (b+1)).indicator (taperedZeroDensity a b s) = taperedZeroDensity a b s := by
    funext x
    by_cases hx : x ∈ Set.Icc a (b+1)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,taperedZeroDensity_zero hx]
  rw [← hE]
  exact (integrable_indicator_iff measurableSet_Icc).2 hc.integrableOn_Icc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem transform_eq_positiveFourier {a b : ℝ} (ha : 0<a) (hab : a+1≤b)
    (β : ℝ) (s : ℂ) :
    transform a b (2*Real.pi*β) s = positiveFourier (taperedZeroDensity a b s) β := by
  rw [transform_eq_taper_integral ha hab,intervalIntegral.integral_of_le (by linarith)]
  have hsupport (x : ℝ) (hx : x∉Set.Ioc a (b+1)) :
      taperedZeroDensity a b s x=0 := by
    by_cases h : x≤a
    · simp [taperedZeroDensity,taper_left h]
    · have h' : b+1≤x := le_of_not_ge fun hr => hx ⟨lt_of_not_ge h,hr⟩
      simp [taperedZeroDensity,taper_right h']
  unfold positiveFourier
  let f (x : ℝ) := taperedZeroDensity a b s x * rotation (β*x)
  change _ = ∫ x,f x
  have hEq : (∫ x,f x) = ∫ x in Set.Ioc a (b+1),f x := by
    simpa only [setIntegral_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f:=f) MeasurableSet.univ
        (Set.subset_univ (Set.Ioc a (b+1))) (fun x hx => by simp [f,hsupport x hx.2]))
  rw [hEq]
  dsimp only [f]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  unfold density taperedZeroDensity phase rotation
  dsimp only
  have h : 2*Real.pi*β*x=2*Real.pi*(β*x) := by ring
  rw [h]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem transform_concat {a b c : ℝ} (ha : 0<a) (hab : a+1≤b) (hbc : b+1≤c)
    (β : ℝ) (s : ℂ) :
    transform a b (2*Real.pi*β) s+transform b c (2*Real.pi*β) s=
      transform a c (2*Real.pi*β) s := by
  have hb : 0<b := by linarith
  have hac : a+1≤c := by linarith
  rw [transform_eq_positiveFourier ha hab,transform_eq_positiveFourier hb hbc,
    transform_eq_positiveFourier ha hac]
  unfold positiveFourier
  have hμ (a b : ℝ) (ha : 0<a) :
      Integrable (fun x => taperedZeroDensity a b s x*rotation (β*x)) := by
    have hi := taperedZeroDensity_integrable (b:=b) ha s
    have hR : Continuous (fun x : ℝ => rotation (β*x)) := rotation_continuous.comp (by fun_prop)
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul hR.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by rw [norm_mul,rotation_norm,mul_one]
  rw [← integral_add (hμ a b ha) (hμ b c hb)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    unfold taperedZeroDensity
    dsimp only
    rw [← add_mul,← add_mul,← Complex.ofReal_add,taper_concat hab hbc]

end
end GoldbachOuterOscillation




namespace GoldbachOuterOscillation

open Set MeasureTheory GoldbachTwistedMellin
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def physicalPairAnnulus (n R S : ℝ) (F G : ℝ→ℂ) : ℂ :=
  let h := fun β => F β*G β*rotation (-n*β)
  (∫ β in (-S)..S,h β)-(∫ β in (-R)..R,h β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem physicalPair_scaled {n R S : ℝ} (hn : 0<n)
    (f g : ℝ→ℂ) (x y : ℂ) :
    physicalPairAnnulus n R S (fun β => x*f (n*β)) (fun β => y*g (n*β)) =
      ((n⁻¹:ℝ):ℂ)*(x*y)*signedAngularAnnulus (n*R) (n*S) f g := by
  have he (U : ℝ) :
      (∫ β in (-U)..U,x*f (n*β)*(y*g (n*β))*rotation (-n*β)) =
        ((n⁻¹:ℝ):ℂ)*(x*y)*capIntegral (n*U) (pairedAngular f g) := by
    have heq (β : ℝ) : x*f (n*β)*(y*g (n*β))*rotation (-n*β) =
        (x*y)*pairedAngular f g (n*β) := by
      rw [pairedAngular,neg_mul]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (pairedAngular f g) hn.ne',
      mul_neg,Complex.real_smul,capIntegral]
    ring
  unfold physicalPairAnnulus signedAngularAnnulus
  dsimp only
  rw [he S,he R]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem positiveFourier_norm_le {f : ℝ→ℂ} (β : ℝ) :
    ‖positiveFourier f β‖ ≤ ∫ x,‖f x‖ := by
  unfold positiveFourier
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul,rotation_norm,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem hardScaledMode_trivial {a n : ℝ} (ha : 0<a) (han : a≤n) (z : ℂ)
    (hz : z.re≤1) (β : ℝ) :
    ‖normalizedZeroFactor n z*positiveFourier (sharpLogMode (a/n) z.re z.im) (n*β)‖ ≤
      n^z.re*(a/n)^(z.re-1) := by
  have hn := ha.trans_le han
  rw [norm_mul,normalizedZeroFactor_norm hn,←sharpLogWindow_eq_sharpMode]
  exact mul_le_mul_of_nonneg_left
    ((positiveFourier_norm_le (f:=sharpLogWindow (a/n) 1 z.re z.im) (n*β)).trans
      (sharpLogWindow_norm_integral (div_pos ha hn) le_rfl ((div_le_one hn).2 han) le_rfl hz))
    (Real.rpow_nonneg hn.le _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem uniform_pair_error {R S n D : ℝ} (hR : 0≤R) (hRS : R≤S)
    {F G f g : ℝ→ℂ} (hF : Continuous F) (hG : Continuous G) (hf : Continuous f) (hg : Continuous g)
    (hE : ∀ β,‖F β*G β-f β*g β‖≤D) :
    ‖physicalPairAnnulus n R S F G-physicalPairAnnulus n R S f g‖ ≤ 4*S*D := by
  let h (β : ℝ) := (F β*G β-f β*g β)*rotation (-n*β)
  have hrot : Continuous (fun β : ℝ => rotation (-n*β)) := rotation_continuous.comp (by fun_prop)
  have hI (U : ℝ) :
      (∫ β in (-U)..U,F β*G β*rotation (-n*β))-(∫ β in (-U)..U,f β*g β*rotation (-n*β)) =
      ∫ β in (-U)..U,h β := by
    have h₁ : IntervalIntegrable (fun β => F β*G β*rotation (-n*β)) volume (-U) U :=
      ((hF.mul hG).mul hrot).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun β => f β*g β*rotation (-n*β)) volume (-U) U :=
      ((hf.mul hg).mul hrot).intervalIntegrable _ _
    rw [←intervalIntegral.integral_sub h₁ h₂]
    apply intervalIntegral.integral_congr
    intro β _
    exact (sub_mul ..).symm
  have hBd (U : ℝ) (hU : 0≤U) : ‖∫ β in (-U)..U,h β‖ ≤ 2*U*D := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=h) (C:=D) (a:=-U) (b:=U) (fun β _ => by
        unfold h
        rw [norm_mul,rotation_norm,mul_one]
        exact hE β)
    rw [abs_of_nonneg (by linarith only [hU])] at h
    exact h.trans_eq (by ring)
  unfold physicalPairAnnulus
  dsimp only
  have eqn :
      ((∫ β in (-S)..S,F β*G β*rotation (-n*β))-(∫ β in (-R)..R,F β*G β*rotation (-n*β)))-
      ((∫ β in (-S)..S,f β*g β*rotation (-n*β))-(∫ β in (-R)..R,f β*g β*rotation (-n*β))) =
      (∫ β in (-S)..S,h β)-(∫ β in (-R)..R,h β) := by rw [←hI S,←hI R]; abel
  rw [eqn]
  refine (norm_sub_le ..).trans ((add_le_add (hBd S (hR.trans hRS)) (hBd R hR)).trans ?_)
  have hD : 0≤D := (norm_nonneg _).trans (hE 0)
  nlinarith only [mul_le_mul_of_nonneg_right hRS hD]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tapered_physical_pair_bound {a n R S D : ℝ} (ha : 0<a) (han : a+1≤n)
    (hn : 1≤n) (hR : 0≤R) (hRS : R≤S) (z w : ℂ) (hz : z.re≤1) (hw : w.re≤1)
    (hA : ‖signedAngularAnnulus (n*R) (n*S)
      (positiveFourier (sharpLogMode (a/n) z.re z.im))
      (positiveFourier (sharpLogMode (a/n) w.re w.im))‖ ≤
        ((a/n)^(z.re-1)*(a/n)^(w.re-1))*D) :
    ‖physicalPairAnnulus n R S
      (fun β => transform a n (2*Real.pi*β) z)
      (fun β => transform a n (2*Real.pi*β) w)‖ ≤
        (n^(z.re-1)*n^(w.re-1))*n*((a/n)^(z.re-1)*(a/n)^(w.re-1))*(D+32*S) := by
  let f (s : ℂ) := positiveFourier (sharpLogMode (a/n) s.re s.im)
  let H (s : ℂ) (β : ℝ) := normalizedZeroFactor n s*f s (n*β)
  let T (s : ℂ) (β : ℝ) := transform a n (2*Real.pi*β) s
  let V (s : ℂ) := n^s.re*(a/n)^(s.re-1)
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hAN : a≤n := by linarith only [han]
  have hV0 (s : ℂ) : 0≤V s := by dsimp [V]; positivity
  have ht (s : ℂ) : Continuous (T s) := by
    have he : T s=positiveFourier (taperedZeroDensity a n s) := by
      funext β; exact transform_eq_positiveFourier ha han β s
    rw [he]
    exact positiveFourier_continuous (taperedZeroDensity_integrable ha s)
  have hh (s : ℂ) : Continuous (H s) :=
    ((positiveFourier_continuous (sharpLogMode_integrable (div_pos ha hn0) _ _)).comp
      (by fun_prop : Continuous (fun β : ℝ => n*β))).const_mul _
  have hHd (s : ℂ) (hs : s.re≤1) (β : ℝ) : ‖H s β‖ ≤ V s :=
    hardScaledMode_trivial ha hAN s hs β
  have hV (s : ℂ) : a^(s.re-1)=V s/n := by
    unfold V
    have he : n^(s.re-1)=n^s.re/n := Real.rpow_sub_one hn0.ne' s.re
    calc
      _ = (n*(a/n))^(s.re-1) := by congr 1; field_simp [hn0.ne']
      _ = _ := by rw [Real.mul_rpow hn0.le (div_nonneg ha.le hn0.le),he]; ring
  have hErr (s : ℂ) (hs : s.re≤1) (β : ℝ) : ‖T s β-H s β‖ ≤ 2*(V s/n) := by
    rw [←hV]
    exact tapered_sharp_mode_error ha han s hs
  have hTd (s : ℂ) (hs : s.re≤1) (β : ℝ) : ‖T s β‖ ≤ 3*V s := by
    have h := norm_add_le (T s β-H s β) (H s β)
    rw [sub_add_cancel] at h
    refine h.trans ((add_le_add (hErr s hs β) (hHd s hs β)).trans ?_)
    have hQ := div_le_self (hV0 s) hn
    linarith only [hQ]
  have hProd (β : ℝ) : ‖T z β*T w β-H z β*H w β‖ ≤ 8*(V z*V w)/n := by
    rw [show T z β*T w β-H z β*H w β =
      (T z β-H z β)*T w β+H z β*(T w β-H w β) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add
      (mul_le_mul (hErr z hz β) (hTd w hw β) (norm_nonneg _) (by positivity))
      (mul_le_mul (hHd z hz β) (hErr w hw β) (norm_nonneg _) (hV0 _))).trans_eq ?_
    ring
  have hbd := uniform_pair_error (n:=n) hR hRS (ht z) (ht w) (hh z) (hh w) hProd
  have hscaled : ‖physicalPairAnnulus n R S (H z) (H w)‖ ≤ (V z*V w)/n*D := by
    unfold H
    rw [physicalPair_scaled hn0, norm_mul,norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn0.le),normalizedZeroFactor_norm hn0,normalizedZeroFactor_norm hn0]
    refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_
    unfold V
    ring
  have hdiff := norm_add_le (physicalPairAnnulus n R S (T z) (T w)
    -physicalPairAnnulus n R S (H z) (H w)) (physicalPairAnnulus n R S (H z) (H w))
  rw [sub_add_cancel] at hdiff
  refine hdiff.trans ((add_le_add hbd hscaled).trans_eq ?_)
  unfold V
  rw [Real.rpow_sub_one hn0.ne',Real.rpow_sub_one hn0.ne']
  field_simp [hn0.ne']
  <;> ring

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sharpLogMode_annulus_separated {c σ τ g h R S : ℝ} (hc : 0<c) (hc1 : c≤1)
    (hσ : σ≤1) (hτ : τ≤1) (hR : 0<R) (hRS : R≤S) (hSep : 2*(|g|+|h|)≤R*c) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogMode c σ g))
      (positiveFourier (sharpLogMode c τ h))‖ ≤
        (c^(σ-1)*c^(τ-1))*(128/R) := by
  let f := positiveFourier (sharpLogMode c σ g)
  let k := positiveFourier (sharpLogMode c τ h)
  let A := c^(σ-1)
  let B := c^(τ-1)
  have hA : 0≤A := Real.rpow_nonneg hc.le _
  have hB : 0≤B := Real.rpow_nonneg hc.le _
  have hf : Continuous f := positiveFourier_continuous (sharpLogMode_integrable hc _ _)
  have hk : Continuous k := positiveFourier_continuous (sharpLogMode_integrable hc _ _)
  have hBnd (β : ℝ) (hβ : R≤ |β|) : ‖f β‖*‖k β‖≤(64*A*B)*|β|^(-(2:ℝ)) := by
    have hx := hR.trans_le hβ
    have hsep' := hSep.trans (mul_le_mul_of_nonneg_right hβ hc.le)
    have hd₁ : 2 * |g| ≤ |β| * c := by linarith only [hsep',abs_nonneg h]
    have hd₂ : 2 * |h| ≤ |β| * c := by linarith only [hsep',abs_nonneg g]
    have hF := sharpLogWindow_fourier_separated (g:=g) hc le_rfl hc1 hσ (abs_pos.mp hx) hd₁
    have hG := sharpLogWindow_fourier_separated (g:=h) hc le_rfl hc1 hτ (abs_pos.mp hx) hd₂
    simp only [sharpLogWindow_eq_sharpMode] at hF hG
    refine (mul_le_mul hF hG (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hx.le,Real.rpow_ofNat,div_mul_div_comm]
    ring
  refine (paired_annulus_power_bound hR hRS (show 0≤64*A*B by positivity)
    (show (-(2:ℝ))< -1 by norm_num) hf hk hBnd).trans_eq ?_
  norm_num only [neg_neg,show (-(2:ℝ))+1=-1 by norm_num,Real.rpow_neg_one,show (2:ℝ)-1=1 by norm_num,
    div_one]
  dsimp [A,B]
  ring

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem logCapCoefficient_nonneg {L : ℝ} (hL : 1≤L) : 0≤1+Real.log L := by
  linarith only [Real.log_nonneg hL]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sqrt_ge_rpow {L G p : ℝ} (hL : 0<L) (hG : L^p≤G) :
    L^(p/2)≤Real.sqrt G := by
  rw [Real.sqrt_eq_rpow,show p/2=p*(1/2) by ring,Real.rpow_mul hL.le]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) hG (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_sharp_moderate {L c σ τ g h R S : ℝ}
    (hL : 2≤L) (hc : 0<c) (hc₄ : c≤1/4) (hσ : σ≤1) (hτ : τ≤1)
    (hR : 64*L^2≤R) (hRS : R≤S) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogMode c σ g))
      (positiveFourier (sharpLogMode c τ h))‖ ≤
       (c^(σ-1)*c^(τ-1))*(100000*(1+Real.log L)/L^(3/4:ℝ)) := by
  let E := 1+Real.log L
  let A := c^(σ-1)*c^(τ-1)
  let C := 14+10*Real.pi
  let M := L^(3/4:ℝ)
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have hE : 1≤E := by dsimp [E]; linarith only [Real.log_nonneg hL1]
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hC : C≤54 := by dsimp [C]; linarith only [Real.pi_lt_four]
  have hC2 : C^2≤54^2 := pow_le_pow_left₀ hC0 hC _
  have hA : 0≤A := by dsimp [A]; positivity
  have hM : 0<M := Real.rpow_pos_of_pos hL0 _
  have hML : M≤L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (show (3/4:ℝ)≤1 by norm_num)
  have hR2 : 2≤R := (show 2≤64*L^2 by nlinarith only [hL,sq_nonneg (L-2)]).trans hR
  have hRp : 0<R := by linarith only [hR2]
  have hη : 0<L⁻¹ := inv_pos.mpr hL0
  have hη' : L⁻¹≤1/2 := by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hL
  have hlog : 0≤Real.log L := Real.log_nonneg hL1
  have hInv : 1/L≤1/M := one_div_le_one_div_of_le hM hML
  have hLtoE : 1/L≤E/M := hInv.trans (div_le_div_of_nonneg_right hE hM.le)
  have hcs : c≤1 := hc₄.trans (by norm_num)
  have hGamma0 : 0≤ |g|+|h| := by positivity
  by_cases hΓ : |g|+|h|≤L^(3/2:ℝ)
  · have hLexp : L^(3/2:ℝ)≤L^2 := by
      rw [←Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hΓ' : |g|+|h|≤R/8 := by
      nlinarith only [hΓ.trans hLexp,hR,sq_nonneg L]
    refine (sharpLogMode_annulus_small_height hc hc₄ hσ hτ hR2 hRS hη hη' hΓ').trans ?_
    change A*(8/(L⁻¹*R)+8*L⁻¹*C^2+64*C/Real.sqrt R) ≤ A*(100000*E/M)
    apply mul_le_mul_of_nonneg_left _ hA
    have hs : 8*L≤Real.sqrt R := by
      refine (Real.sqrt_le_sqrt hR).trans_eq' ?_
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hL0.le]
      norm_num
    have hpart₁ : 8/(L⁻¹*R)≤1/L := by
      apply (div_le_div_iff₀ (mul_pos hη hRp) hL0).2
      have hg : 8*L≤R/L := (le_div_iff₀ hL0).2 (by nlinarith only [hR,sq_nonneg L])
      simpa only [one_mul,div_eq_inv_mul] using hg
    have hpart₂ : 8*L⁻¹*C^2≤(8*54^2)*(1/L) := by
      calc
        _ ≤ (8*L⁻¹)*54^2 := mul_le_mul_of_nonneg_left hC2 (by positivity)
        _ = _ := by ring
    have hpart₃ : 64*C/Real.sqrt R≤(8*54)*(1/L) := calc
      _ ≤ 64*54/Real.sqrt R := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ 64*54/(8*L) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
      _ = _ := by ring
    calc
      _ ≤ (1+8*54^2+8*54)*(1/L) := by linarith only [hpart₁,hpart₂,hpart₃]
      _ ≤ (1+8*54^2+8*54)*(E/M) := mul_le_mul_of_nonneg_left hLtoE (by norm_num)
      _ ≤ 100000*E/M := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (zero_le_one.trans hE) hM.le)
  · have hΓr : L^(3/2:ℝ)≤ |g|+|h| := le_of_not_ge hΓ
    have hΓ1 : 1≤ |g|+|h| := (Real.one_le_rpow hL1 (by norm_num)).trans hΓr
    have hRoot : M≤Real.sqrt (|g|+|h|) := by
      simpa only [show (3/2:ℝ)/2=3/4 by norm_num] using sqrt_ge_rpow hL0 hΓr
    refine (sharpLogMode_annulus_curvature hc hcs hσ hτ hΓ1 hR2 hRS hη hη').trans ?_
    change A*(2*((20+5*Real.pi)/Real.sqrt (|g|+|h|))*(6+2*Real.log (1/L⁻¹))+
      8*L⁻¹*C^2) ≤ A*(100000*E/M)
    apply mul_le_mul_of_nonneg_left _ hA
    have hInvL : (1:ℝ)/L⁻¹=L := by simp [one_div]
    rw [hInvL]
    have hpart₁ : (20+5*Real.pi)/Real.sqrt (|g|+|h|)≤40/M := calc
      _ ≤ 40/Real.sqrt (|g|+|h|) := div_le_div_of_nonneg_right
        (by linarith only [Real.pi_lt_four]) (Real.sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hM hRoot
    have hpart₂ : 6+2*Real.log L≤6*E := by dsimp [E]; linarith only [hlog]
    have hpart₃ := mul_le_mul (mul_le_mul_of_nonneg_left hpart₁ (show 0≤(2:ℝ) by norm_num))
      hpart₂ (by positivity) (by positivity)
    have hpart₄ : 8*L⁻¹*C^2≤(8*54^2)*(E/M) := by
      calc
        _ ≤ (8*L⁻¹)*54^2 := mul_le_mul_of_nonneg_left hC2 (by positivity)
        _ = (8*54^2)*(1/L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLtoE (by norm_num)
    calc
      _ ≤ (480+8*54^2)*(E/M) := (add_le_add hpart₃ hpart₄).trans_eq (by ring)
      _ ≤ 100000*E/M := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (zero_le_one.trans hE) hM.le)

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_sharp_large {L c σ τ g h R S : ℝ}
    (hL : 2≤L) (hc : 0<c) (hc1 : c≤1) (hσ : σ≤1) (hτ : τ≤1)
    (hR : 2≤R) (hRS : R≤S) (hΓ : L^200≤ |g|+|h|) :
    ‖signedAngularAnnulus R S (positiveFourier (sharpLogMode c σ g))
      (positiveFourier (sharpLogMode c τ h))‖ ≤
       (c^(σ-1)*c^(τ-1))*(100000*(1+Real.log L)/L^90) := by
  let E := 1+Real.log L
  let A := c^(σ-1)*c^(τ-1)
  let C := 14+10*Real.pi
  let V := L^90
  let U := L^100
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have hE : 1≤E := by dsimp [E]; linarith only [Real.log_nonneg hL1]
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hC : C≤54 := by dsimp [C]; linarith only [Real.pi_lt_four]
  have hC2 : C^2≤54^2 := pow_le_pow_left₀ hC0 hC _
  have hA : 0≤A := by dsimp [A]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  have hVU : V≤U := pow_le_pow_right₀ hL1 (by norm_num)
  have hη : 0<V⁻¹ := inv_pos.mpr hV
  have hη' : V⁻¹≤1/2 := by
    have hV2 : 2≤V := hL.trans (le_self_pow₀ hL1 (by decide : (90:ℕ)≠0))
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hV2
  have hΓ1 : 1≤ |g|+|h| := (one_le_pow₀ hL1).trans hΓ
  have hUroot : U≤Real.sqrt (|g|+|h|) := by
    refine (sqrt_ge_rpow hL0 (show L^(200:ℝ)≤ |g|+|h| from ?_)) |>.trans_eq' ?_
    · simpa only [Real.rpow_ofNat] using hΓ
    · dsimp [U]
      rw [show (200:ℝ)/2=100 by norm_num,Real.rpow_ofNat]
  refine (sharpLogMode_annulus_curvature hc hc1 hσ hτ hΓ1 hR hRS hη hη').trans ?_
  change A*(2*((20+5*Real.pi)/Real.sqrt (|g|+|h|))*(6+2*Real.log (1/V⁻¹))+
    8*V⁻¹*C^2) ≤ A*(100000*E/V)
  apply mul_le_mul_of_nonneg_left _ hA
  rw [show (1:ℝ)/V⁻¹=V by simp [one_div],show Real.log V=90*Real.log L by dsimp [V]; rw [Real.log_pow]; norm_num]
  have hlog : 0≤Real.log L := Real.log_nonneg hL1
  have hpart₁ : (20+5*Real.pi)/Real.sqrt (|g|+|h|)≤40/V := calc
    _ ≤ 40/Real.sqrt (|g|+|h|) := div_le_div_of_nonneg_right
      (by linarith only [Real.pi_lt_four]) (Real.sqrt_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hV (hVU.trans hUroot)
  have hpart₂ : 6+2*(90*Real.log L)≤180*E := by dsimp [E]; linarith only [hlog]
  have hpart₃ := mul_le_mul (mul_le_mul_of_nonneg_left hpart₁ (show 0≤(2:ℝ) by norm_num))
    hpart₂ (by positivity) (by positivity)
  have hpart₄ : 8*V⁻¹*C^2≤(8*54^2)*(E/V) := by
    calc
      _ ≤ (8*V⁻¹)*54^2 := mul_le_mul_of_nonneg_left hC2 (by positivity)
      _ = (8*54^2)*(1/V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE hV.le) (by norm_num)
  calc
    _ ≤ (14400+8*54^2)*(E/V) := (add_le_add hpart₃ hpart₄).trans_eq (by ring)
    _ ≤ 100000*E/V := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (zero_le_one.trans hE) hV.le)

end
end GoldbachOuterOscillation



namespace GoldbachOuterOscillation

open Set MeasureTheory GoldbachTwistedMellin
open scoped Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_scale_separated {L c g h R : ℝ}
    (hL : 2≤L) (hc : 1/L^100≤c) (hR : 64*L^312≤R)
    (hg : |g|≤L^200) (hh : |h|≤L^200) :
    2*(|g|+|h|)≤R*c := by
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have hL100 : 0<L^100 := pow_pos hL0 _
  have hLP : L^200≤L^212 := pow_le_pow_right₀ hL1 (by norm_num)
  calc
    _ ≤ 4*L^200 := by linarith only [hg,hh]
    _ ≤ 64*L^212 := by
      have h₁ := mul_le_mul_of_nonneg_left hLP (show 0≤(4:ℝ) by norm_num)
      linarith only [h₁,show 0≤L^212 by positivity]
    _ = (64*L^312)*(1/L^100) := by
      rw [show (312:ℕ)=212+100 by norm_num,pow_add]
      field_simp [hL0.ne']
    _ ≤ _ := mul_le_mul hR hc (one_div_nonneg.mpr hL100.le)
      ((mul_nonneg (by norm_num : (0:ℝ)≤64) (pow_nonneg hL0.le 312)).trans hR)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_physical_pair_budget {a n L r R : ℝ} (ha : 0<a) (han : a+1≤n)
    (hn : 1≤n) (hL : 2≤L) (hr : 0≤r) (hrR : r≤R)
    (hScale : 64*L^2≤n*r) (hTaper : R≤1/L^312)
    (hc : 1/L^100≤a/n) (hc4 : a/n≤1/4)
    (z w : ℂ) (hz : z.re≤1) (hw : w.re≤1)
    (hzc : (a/n)^(z.re-1)≤2) (hwc : (a/n)^(w.re-1)≤2)
    (Ks : ℝ) (hKs : 0≤Ks)
    (hSmall : |z.im|≤L^200 → |w.im|≤L^200 →
      (‖signedAngularAnnulus (n*r) (n*R)
       (positiveFourier (sharpLogMode (a/n) z.re z.im))
       (positiveFourier (sharpLogMode (a/n) w.re w.im))‖ ≤
          ((a/n)^(z.re-1)*(a/n)^(w.re-1))*Ks)) :
    ‖physicalPairAnnulus n r R (fun β => transform a n (2*Real.pi*β) z)
        (fun β => transform a n (2*Real.pi*β) w)‖ ≤
      n*(n^(z.re-1)*n^(w.re-1))*
        ((if |z.im|≤L^200 ∧ |w.im|≤L^200 then 4*Ks+128/L^312 else 0)+
          1000000*(1+Real.log L)/L^90) := by
  let A := n*(n^(z.re-1)*n^(w.re-1))
  let c := a/n
  let e := 1+Real.log L
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hr0 : r≤R := hrR
  have hc0 : 0<c := div_pos ha hn0
  have hc1 : c≤1 := hc4.trans (by norm_num)
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have hC : 0≤c^(z.re-1)*c^(w.re-1) := by positivity
  have hC4 : c^(z.re-1)*c^(w.re-1)≤4 := by
    exact (mul_le_mul hzc hwc (Real.rpow_nonneg hc0.le _) (by norm_num)).trans_eq (by norm_num)
  have hE : 1≤e := by dsimp [e]; linarith only [Real.log_nonneg hL1]
  have hA : 0≤A := by dsimp [A]; positivity
  have hNR : n*r≤n*R := mul_le_mul_of_nonneg_left hrR hn0.le
  have hNr : 2≤n*r := (show 2≤64*L^2 by nlinarith only [hL,sq_nonneg (L-2)]).trans hScale
  have hR0 : 0≤R := hr.trans hrR
  have hLarge0 : 0≤1000000*e/L^90 := by positivity
  have applyBound (D : ℝ) (hD : 0≤D)
      (hB : ‖signedAngularAnnulus (n*r) (n*R)
        (positiveFourier (sharpLogMode c z.re z.im))
        (positiveFourier (sharpLogMode c w.re w.im))‖ ≤
          (c^(z.re-1)*c^(w.re-1))*D) :
      ‖physicalPairAnnulus n r R (fun β => transform a n (2*Real.pi*β) z)
        (fun β => transform a n (2*Real.pi*β) w)‖ ≤ A*(4*D+128/L^312) := by
    refine (tapered_physical_pair_bound ha han hn hr hrR z w hz hw hB).trans ?_
    change (n^(z.re-1)*n^(w.re-1))*n*(c^(z.re-1)*c^(w.re-1))*(D+32*R) ≤ _
    rw [mul_comm (n^(z.re-1)*n^(w.re-1)) n,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    have h32 := mul_le_mul_of_nonneg_left hTaper (show 0≤(32:ℝ) by norm_num)
    calc
      _ ≤ 4*(D+32*R) := mul_le_mul_of_nonneg_right hC4 (by positivity)
      _ ≤ _ := by linarith only [show 4*(32*(1/L^312))=128/L^312 by ring,mul_le_mul_of_nonneg_left h32 (show 0≤(4:ℝ) by norm_num)]
  by_cases hh : |z.im|≤L^200 ∧ |w.im|≤L^200
  · simp only [if_pos hh]
    exact (applyBound Ks hKs (hSmall hh.1 hh.2)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hLarge0) hA)
  · simp only [if_neg hh,zero_add]
    have hΓ : L^200≤ |z.im|+|w.im| := by
      push_neg at hh
      by_cases hz' : |z.im|≤L^200
      · linarith only [hh hz',abs_nonneg z.im]
      · linarith only [lt_of_not_ge hz',abs_nonneg w.im]
    let D := 100000*e/L^90
    have hD : 0≤D := by dsimp [D]; positivity
    have hB := near_sharp_large hL hc0 hc1 hz hw hNr hNR hΓ
    have hC' : 1/L^312≤e/L^90 :=
      (one_div_le_one_div_of_le (pow_pos hL0 _) (pow_le_pow_right₀ hL1 (by norm_num))).trans
        (div_le_div_of_nonneg_right hE (by positivity))
    refine (applyBound D hD hB).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have hJ := mul_le_mul_of_nonneg_left hC' (show 0≤(128:ℝ) by norm_num)
    change 4*D+128/L^312≤1000000*e/L^90
    calc
      _ ≤ 4*D+128*(e/L^90) := by
        have hErr : 128/L^312≤128*(e/L^90) := by simpa only [mul_one_div] using hJ
        exact add_le_add (le_refl _) hErr
      _ = 400128*(e/L^90) := by dsimp [D]; ring
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_scalar_moderate {a n L r R : ℝ} (hn : 1≤n) (ha : 0<a) (hL : 2≤L)
    (hc : a/n≤1/4) (hr : 64*L^2≤n*r) (hR : r≤R) (z w : ℂ) (hz : z.re≤1) (hw : w.re≤1) :
    ‖signedAngularAnnulus (n*r) (n*R)
       (positiveFourier (sharpLogMode (a/n) z.re z.im))
       (positiveFourier (sharpLogMode (a/n) w.re w.im))‖ ≤
          ((a/n)^(z.re-1)*(a/n)^(w.re-1))*(100000*(1+Real.log L)/L^(3/4:ℝ)) :=
  near_sharp_moderate hL (div_pos ha (zero_lt_one.trans_le hn)) hc hz hw hr
    (mul_le_mul_of_nonneg_left hR (zero_le_one.trans hn))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_scalar_below_split {a n L r R : ℝ} (hn : 1≤n) (ha : 0<a) (hL : 2≤L)
    (hc : a/n≤1/4) (hc' : 1/L^100≤a/n) (hr : 64*L^312≤n*r) (hR : r≤R)
    (z w : ℂ) (hz : z.re≤1) (hw : w.re≤1)
    (hg : |z.im|≤L^200) (hh : |w.im|≤L^200) :
    ‖signedAngularAnnulus (n*r) (n*R)
       (positiveFourier (sharpLogMode (a/n) z.re z.im))
       (positiveFourier (sharpLogMode (a/n) w.re w.im))‖ ≤
          ((a/n)^(z.re-1)*(a/n)^(w.re-1))*(2/L^312) := by
  have hL' : 0<L := by linarith only [hL]
  have hR0 : 0<n*r := (show 0<64*L^312 by positivity).trans_le hr
  have hc0 : 0<a/n := div_pos ha (zero_lt_one.trans_le hn)
  have h := sharpLogMode_annulus_separated hc0 (hc.trans (by norm_num)) hz hw hR0
    (mul_le_mul_of_nonneg_left hR (zero_le_one.trans hn))
    (near_scale_separated hL hc' hr hg hh)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤128) (show 0<64*L^312 by positivity) hr).trans_eq ?_
  ring

end
end GoldbachOuterOscillation

end
end
end

section
namespace GoldbachOuterScalesActual

open Filter GoldbachOuterHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def binaryLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def lowerWidth (n : ℕ) : ℕ := 256*cutoff n*binaryLog n^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def upperWidth (n : ℕ) : ℕ :=
  256*⌊Real.sqrt (n:ℝ)/(binaryLog n:ℝ)^4⌋₊*binaryLog n^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def splitCutoff (n : ℕ) : ℕ := ⌈(cutoff n:ℝ)/(Real.log n)^310⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_le_binaryLog_add_one (n : ℕ) (hn : 0<n) :
    Real.log n  ≤  (binaryLog n:ℝ)+1 := by
  have hpow : n < 2^(binaryLog n+1) := (Nat.le_add_right n 2).trans_lt
    (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+2))
  have hpow' : (n:ℝ)<(2:ℝ)^(binaryLog n+1) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) hpow'.le
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog.trans ((mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (by positivity)).trans_eq (mul_one _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure ScaleBounds (n : ℕ) : Prop where
  cutoff_pos : 1  ≤  cutoff n
  cutoff_le_lowerWidth : cutoff n  ≤  lowerWidth n
  widths_le : lowerWidth n  ≤  upperWidth n
  separated : 2*upperWidth n*cutoff n < n
  split_pos : 1  ≤  splitCutoff n
  split_le_cutoff : splitCutoff n  ≤  cutoff n
  cutoff_power : (cutoff n:ℝ)  ≤  (n:ℝ)^(1/3:ℝ)
  upperWidth_power : (upperWidth n:ℝ)  ≤  Real.sqrt (n:ℝ)
  lower_at_modulus : ∀ q : ℕ, 1  ≤  q → q  ≤  cutoff n →
    64*(Real.log n)^2  ≤  (lowerWidth n:ℝ)/(q:ℝ)
  upper_at_modulus : ∀ q : ℕ, 1  ≤  q → q  ≤  cutoff n →
    (upperWidth n:ℝ)/(q:ℝ)  ≤  Real.sqrt (n:ℝ)
  lower_below_split : ∀ q : ℕ, 1  ≤  q → q < splitCutoff n →
    64*(Real.log n)^312  ≤  (lowerWidth n:ℝ)/(q:ℝ)
  split_log_budget : Real.log (1+(cutoff n:ℝ)/(splitCutoff n:ℝ))  ≤
    311*Real.log (Real.log n)
  cutoff_log_budget : Real.log (1+(cutoff n:ℝ))  ≤  1+Real.log n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem eventual_scale_bounds : ∀ᶠ n : ℕ in atTop, ScaleBounds n := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (2:ℝ)
  have hPow := ((tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).comp hNat).eventually
    (eventually_gt_atTop (2:ℝ))
  have hTiny := log_rpow_eventually_le 4 (show (0:ℝ)<1/6 by norm_num)
    (show (0:ℝ)<1/256 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),hLog,hPow,hTiny,outer_height_power_eventually]
    with n hn hL hPow hTiny hB
  let x : ℝ := n
  let L := Real.log x
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let Q := splitCutoff n
  let d := binaryLog n
  let D : ℝ := d
  have hx2 : 2 ≤ x := by change (2:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hx1 : 1 ≤ x := by linarith only [hx2]
  have hx0 := zero_lt_one.trans_le hx1
  change 2 ≤ L at hL
  change (2:ℝ)<x^(1/6:ℝ) at hPow
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 := zero_lt_one.trans_le hL1
  have hd : 1 ≤ d := Nat.log_pos (by decide) (by omega)
  have hD : 1 ≤ D := by change (1:ℝ) ≤ (d:ℝ); exact_mod_cast hd
  have hD0 := zero_lt_one.trans_le hD
  have hLog2 : L/2 ≤ D := by
    have h := log_le_binaryLog_add_one n (by omega)
    change L ≤ D+1 at h
    linarith only [h,hL]
  have hBin : D ≤ 4*L := binary_log_le_four_log n hn
  have hP : 1 ≤ P := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
  have hP0 : 0<(P:ℝ) := Nat.cast_pos.mpr (show 0<P from hP)
  have hPp : (P:ℝ) ≤ x^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hPn : (P:ℝ) ≤ x := hPp.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1/3:ℝ) ≤ 1 by norm_num))
  have hPwidth : P ≤ A := by
    unfold A lowerWidth
    calc
      _  ≤  256*P := Nat.le_mul_of_pos_left P (by decide)
      _  ≤  256*P*d^2 := Nat.le_mul_of_pos_right _ (pow_pos (show 0<d from hd) _)
  have hD4 : D^4 ≤ x^(1/6:ℝ) := by
    have h := pow_le_pow_left₀ hD0.le hBin 4
    rw [mul_pow] at h
    norm_num at h
    change L^4 ≤ (1/256:ℝ)*x^(1/6:ℝ) at hTiny
    linarith only [h,hTiny]
  have hUcut : P ≤ ⌊Real.sqrt x/D^4⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (pow_pos hD0 _)).2
    calc
      _  ≤  x^(1/3:ℝ)*x^(1/6:ℝ) := mul_le_mul hPp hD4 (pow_nonneg hD0.le _) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; norm_num
  have hab : A ≤ B := by
    exact Nat.mul_le_mul_right (d^2) (Nat.mul_le_mul_left 256 hUcut)
  have hBroot : (B:ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact hB.2
  have hsep : 2*B*P<n := by
    have h : (2:ℝ)*(B:ℝ)*(P:ℝ)<x := calc
      _  ≤  2*Real.sqrt x*x^(1/3:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBroot (by norm_num)) hPp
          hP0.le (by positivity)
      _ = 2*x^(5/6:ℝ) := by
        rw [mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_add hx0]
        norm_num
      _ < x^(1/6:ℝ)*x^(5/6:ℝ) := mul_lt_mul_of_pos_right hPow (by positivity)
      _ = _ := by rw [←Real.rpow_add hx0]; norm_num
    change (2:ℝ)*(B:ℝ)*(P:ℝ)<(n:ℝ) at h
    exact_mod_cast h
  have hL310 : 1 ≤ L^310 := one_le_pow₀ hL1
  have hQ : 1 ≤ Q := Nat.ceil_pos.mpr (div_pos hP0 (pow_pos hL0 _))
  have hQ0 : 0<(Q:ℝ) := Nat.cast_pos.mpr (show 0<Q from hQ)
  have hQp : Q ≤ P := Nat.ceil_le.mpr (div_le_self hP0.le hL310)
  have hQL : (P:ℝ)/L^310 ≤ Q := Nat.le_ceil _
  have hBaseline : 64*L^2 ≤ 256*D^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ L/2) hLog2 2
    nlinarith only [h]
  have hAeq : (A:ℝ)=256*(P:ℝ)*D^2 := by
    unfold A lowerWidth P D d
    push_cast
    norm_num
  have hR (q : ℕ) (hq : 1 ≤ q) :
      (A:ℝ)/(q:ℝ) = ((P:ℝ)/(q:ℝ))*(256*D^2) := by
    rw [hAeq]
    ring
  have hAllLow (q : ℕ) (hq : 1 ≤ q) (hqP : q ≤ P) :
      64*L^2 ≤ (A:ℝ)/(q:ℝ) := by
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr (show 0<q from hq)
    have hrat : 1 ≤ (P:ℝ)/(q:ℝ) := (one_le_div hq0).mpr (Nat.cast_le.mpr hqP)
    rw [hR q hq]
    exact hBaseline.trans (le_mul_of_one_le_left (by positivity) hrat)
  have hUpper (q : ℕ) (hq : 1 ≤ q) (_hqP : q ≤ P) :
      (B:ℝ)/(q:ℝ) ≤ Real.sqrt x :=
    (div_le_self (Nat.cast_nonneg _) (Nat.cast_le.mpr hq)).trans hBroot
  have hSmall (q : ℕ) (hq : 1 ≤ q) (hqQ : q<Q) :
      64*L^312 ≤ (A:ℝ)/(q:ℝ) := by
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr (show 0<q from hq)
    have hst : (q:ℝ)<(P:ℝ)/L^310 :=
      lt_of_not_ge (fun hh => (not_le_of_gt hqQ) (Nat.ceil_le.mpr hh))
    have hrat : L^310 ≤ (P:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ hq0).2
      exact (((lt_div_iff₀ (pow_pos hL0 310)).1 hst).le).trans_eq' (mul_comm ..)
    rw [hR q hq]
    calc
      _ = L^310*(64*L^2) := by rw [mul_left_comm,←pow_add]
      _  ≤  ((P:ℝ)/(q:ℝ))*(256*D^2) :=
        mul_le_mul hrat hBaseline (by positivity) (by positivity)
  have hlogQ : Real.log (1+(P:ℝ)/(Q:ℝ)) ≤ 311*Real.log L := by
    have hratio : (P:ℝ)/(Q:ℝ) ≤ L^310 := by
      apply (div_le_iff₀ hQ0).2
      exact ((div_le_iff₀ (pow_pos hL0 310)).1 hQL).trans_eq (mul_comm ..)
    have htop : 1+(P:ℝ)/(Q:ℝ) ≤ L^311 := calc
      _  ≤  1+L^310 := add_le_add_right hratio 1
      _  ≤  2*L^310 := by linarith only [hL310]
      _  ≤  L*L^310 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by rw [←pow_succ']
    calc
      _  ≤  Real.log (L^311) := Real.log_le_log (by positivity) htop
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogP : Real.log (1+(P:ℝ)) ≤ 1+L := by
    have hp : 1+(P:ℝ) ≤ 2*x := by linarith only [hPn,hx1]
    have hh := Real.log_le_log (by positivity : 0<1+(P:ℝ)) hp
    rw [Real.log_mul (by norm_num) hx0.ne'] at hh
    linarith only [hh,Real.log_two_lt_d9]
  exact ⟨hP,hPwidth,hab,hsep,hQ,hQp,hPp,hBroot,hAllLow,hUpper,hSmall,hlogQ,hlogP⟩

end GoldbachOuterScalesActual
end

section

namespace GoldbachOuterOscillation

open Filter Set MeasureTheory Goldbach GoldbachTwistedMellin GoldbachOuterHigh GoldbachOuterFar
open GoldbachOuterGeometry (radius angularAnnulus)
open GoldbachOuterScalesActual
noncomputable section
open scoped Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearUpperPairCoeff (L : ℝ) : ℝ :=
  400000*(1+Real.log L)/L^(3/4:ℝ)+128/L^312

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearLowerPairCoeff (L : ℝ) : ℝ := 136/L^312

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def nearLargePairCoeff (L : ℝ) : ℝ := 1000000*(1+Real.log L)/L^90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_scale_log_and_radius :
    ∀ᶠ n : ℕ in atTop, 2≤Real.log (n:ℝ) ∧ (Real.log (n:ℝ))^312≤Real.sqrt (n:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,
    log_rpow_eventually_le 312 (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1 by norm_num)] with n h₀ h₁
  exact ⟨h₀,by simpa only [one_mul,Real.sqrt_eq_rpow] using h₁⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem n_scaled_radius {n q H : ℕ} (hn : 0<n) (hq : 0<q) :
    (n:ℝ)*radius n H q=(H:ℝ)/q := by
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold radius
  field_simp [hn0,hq0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real_power_normalized_of_near {n a s : ℝ} (hn : 0<n) (ha : 0<a)
    (h : a^(s-1)≤2*n^(s-1)) : (a/n)^(s-1)≤2 := by
  rw [Real.div_rpow ha.le hn.le]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).2 h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem actual_near_pair_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℝ), (n:ℝ)/(Real.log n)^100≤a →
      a≤(n:ℝ)/4 → a+1≤n → ∀ (q : ℕ), 1≤q → q≤cutoff n → ∀ z w : ℂ,
      farCutoff n≤z.re → z.re≤1 → farCutoff n≤w.re → w.re≤1 →
      let L := Real.log (n:ℝ)
      let r := radius n (lowerWidth n) q
      let R := radius n (upperWidth n) q
      let K := if q < splitCutoff n then nearLowerPairCoeff L else nearUpperPairCoeff L
      ‖physicalPairAnnulus n r R
          (fun β => transform a n (2*Real.pi*β) z)
          (fun β => transform a n (2*Real.pi*β) w)‖ ≤
        (n:ℝ)*((n:ℝ)^(z.re-1)*(n:ℝ)^(w.re-1))*
        ((if |z.im|≤L^200 ∧ |w.im|≤L^200 then K else 0)+nearLargePairCoeff L) := by
  filter_upwards [eventual_scale_bounds,near_scale_log_and_radius,
    GoldbachOuterSkirt.near_real_power_eventually,eventually_ge_atTop (2:ℕ)] with n hSc hg hA hn
  intro a ha ha' han q hq hqP z w hz hz' hw hw' L r R K
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hnN : 0<n := Nat.cast_pos.mp hn0
  have hL : 2≤L := hg.1
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have ha0 : 0<a :=
    (div_pos hn0 (pow_pos hL0 _)).trans_le ha
  have hQ : 0<q := zero_lt_one.trans_le hq
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr hQ
  have hrs : (n:ℝ)*r=(lowerWidth n:ℝ)/q := n_scaled_radius hnN hQ
  have hRs : (n:ℝ)*R=(upperWidth n:ℝ)/q := n_scaled_radius hnN hQ
  have hr : 0≤r := by unfold r radius; positivity
  have hRS : r≤R := by
    unfold r R radius
    exact div_le_div_of_nonneg_right (by exact_mod_cast hSc.widths_le) (by positivity)
  have hc : 1/L^100≤a/(n:ℝ) := by
    apply (le_div_iff₀ hn0).2
    rw [mul_comm, mul_one_div]
    exact ha
  have hc4 : a/(n:ℝ)≤1/4 := (div_le_iff₀ hn0).2 (by linarith only [ha'])
  have ht : R≤1/L^312 := by
    have h := (div_le_div_of_nonneg_right (hSc.upper_at_modulus q hq hqP) hn0.le)
    have hN := Real.sqrt_pos.mpr hn0
    have hRR : R≤1/Real.sqrt (n:ℝ) := calc
      _ = ((n:ℝ)*R)/n := by field_simp [hn0.ne']
      _ ≤ Real.sqrt (n:ℝ)/n := by rwa [hRs]
      _ = _ := by field_simp [hn0.ne',hN.ne']; exact Real.sq_sqrt hn0.le
    have hLpow : 0<L^312 := pow_pos hL0 312
    have hPowBound : L^312≤Real.sqrt (n:ℝ) := hg.2
    exact hRR.trans (one_div_le_one_div_of_le hLpow hPowBound)
  have hrc : 64*L^2≤(n:ℝ)*r := by rw [hrs]; exact hSc.lower_at_modulus q hq hqP
  have hz2 := real_power_normalized_of_near hn0 ha0 (hA a z.re ha hz hz')
  have hw2 := real_power_normalized_of_near hn0 ha0 (hA a w.re ha hw hw')
  by_cases hq' : q < splitCutoff n
  · have hrc' : 64*L^312≤(n:ℝ)*r := by rw [hrs]; exact hSc.lower_below_split q hq hq'
    have hSmall := near_physical_pair_budget ha0 han hn1 hL hr hRS hrc ht hc hc4 z w hz' hw' hz2 hw2
      (2/L^312) (by positivity) (fun hzIm hwIm =>
        near_scalar_below_split hn1 ha0 hL hc4 hc hrc' hRS z w hz' hw' hzIm hwIm)
    simpa only [K,if_pos hq',nearLowerPairCoeff, nearLargePairCoeff,
      show 4*(2/L^312)+128/L^312=136/L^312 by ring] using hSmall
  · let D := 100000*(1+Real.log L)/L^(3/4:ℝ)
    have hD : 0≤D := by dsimp [D]; exact div_nonneg (by linarith [Real.log_nonneg hL1]) (by positivity)
    have hSmall := near_physical_pair_budget ha0 han hn1 hL hr hRS hrc ht hc hc4 z w hz' hw' hz2 hw2
      D hD (fun _ _ => near_scalar_moderate hn1 ha0 hL hc4 hrc hRS z w hz' hw')
    simpa only [K,if_neg hq',nearUpperPairCoeff,nearLargePairCoeff,
      show 4*D=400000*(1+Real.log L)/L^(3/4:ℝ) by dsimp [D]; ring] using hSmall

end
end GoldbachOuterOscillation

end

section

namespace GoldbachOuterOscillation

open Filter Asymptotics
noncomputable section


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem inv_pow_to_rpow_upper {L : ℝ} (hL : 1≤L) {m : ℕ} {p : ℝ}
    (hp : p≤(m:ℝ)) : 1/L^m≤1/L^p := by
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem budget_div_pow_mul_pow (L N : ℝ) (hL : L ≠ 0) (j k : ℕ) :
    (N / L^(j+k))*L^k = N / L^j := by
  rw [pow_add, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hL)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_lower_mass_budget {L : ℝ} (hL : 2≤L) :
    (1+L)*(nearLowerPairCoeff L*L^(16/25:ℝ)) ≤ 272/L^(1/10:ℝ) := by
  have hL1 : 1≤L := by linarith only [hL]
  have h0 := zero_lt_one.trans_le hL1
  have hX : L^(16/25:ℝ)≤L^2 := by
    rw [←Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  calc
    _ ≤ (2*L)*((136/L^312)*L^2) := by
      unfold nearLowerPairCoeff
      exact mul_le_mul (by linarith only [hL]) (mul_le_mul_of_nonneg_left hX (by positivity))
        (by positivity) (by positivity)
    _ = 272*(1/L^309) := by
      let D := L^312
      have he : (2*L)*((136/D)*L^2) = (272/D)*L^3 := by ring
      change (2*L)*((136/D)*L^2) = _
      rw [he]
      change (272/L^(309+3))*L^3 = _
      rw [budget_div_pow_mul_pow L 272 h0.ne', mul_one_div]
    _ ≤ _ := by
      rw [show (272:ℝ)/L^(1/10:ℝ)=272*(1/L^(1/10:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (inv_pow_to_rpow_upper hL1 (by norm_num)) (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_upper_mass_budget {L : ℝ} (hL : 2≤L) :
    nearUpperPairCoeff L*L^(16/25:ℝ) ≤
      400128*(1+Real.log L)/L^(1/10:ℝ) := by
  let E := 1+Real.log L
  have hL1 : 1≤L := by linarith only [hL]
  have h0 := zero_lt_one.trans_le hL1
  have hE : 1≤E := by dsimp [E]; linarith only [Real.log_nonneg hL1]
  have hX : L^(16/25:ℝ)≤L^2 := by
    rw [←Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hR : L^(1/10:ℝ)≤L^(11/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have he : L^(16/25:ℝ)*L^(11/100:ℝ)=L^(3/4:ℝ) := by
    rw [←Real.rpow_add h0]
    norm_num
  unfold nearUpperPairCoeff
  change (400000*E/L^(3/4:ℝ)+128/L^312)*L^(16/25:ℝ)≤_
  calc
    _ ≤ 400000*E/L^(11/100:ℝ)+(128/L^312)*L^2 := by
      rw [add_mul,←he]
      have hw : (400000*E/(L^(16/25:ℝ)*L^(11/100:ℝ)))*L^(16/25:ℝ) =
          400000*E/L^(11/100:ℝ) := by
        field_simp [(Real.rpow_pos_of_pos h0 (16/25:ℝ)).ne', (Real.rpow_pos_of_pos h0 (11/100:ℝ)).ne']
      rw [hw]
      have hD : 0 ≤ (128:ℝ)/L^312 := div_nonneg (by norm_num) (pow_nonneg h0.le 312)
      change 400000*E/L^(11/100:ℝ)+((128:ℝ)/L^312)*L^(16/25:ℝ) ≤
        400000*E/L^(11/100:ℝ)+((128:ℝ)/L^312)*L^2
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hX hD)
    _ = 400000*E/L^(11/100:ℝ)+128*(1/L^310) := by
      change _ + (128/L^(310+2))*L^2 = _
      rw [budget_div_pow_mul_pow L 128 h0.ne', mul_one_div]
    _ ≤ 400000*E/L^(1/10:ℝ)+128*(1/L^(1/10:ℝ)) := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hR)
        (mul_le_mul_of_nonneg_left (inv_pow_to_rpow_upper hL1 (by norm_num)) (by norm_num))
    _ ≤ _ := by
      calc
        _ ≤ 400000*E/L^(1/10:ℝ)+128*(E/L^(1/10:ℝ)) := by
          have hD := Real.rpow_nonneg h0.le (1/10:ℝ)
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hE hD) (by norm_num : (0:ℝ)≤128))
        _ = _ := by dsimp [E]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem near_large_mass_identity (L : ℝ) (hL : 0<L) :
    nearLargePairCoeff L*L^80=1000000*(1+Real.log L)/L^10 := by
  unfold nearLargePairCoeff
  change (1000000*(1+Real.log L)/L^(10+80))*L^80 = _
  exact budget_div_pow_mul_pow L _ hL.ne' 10 80

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_pair_budget_eventually {C₀ C₁ ε : ℝ} (hC₀ : 0<C₀) (hC₁ : 0<C₁) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (n:ℝ)
      let K := 2*(3*Real.exp (2/Real.log 2)*Real.log L)^3
      K*((1+L)*(nearLowerPairCoeff L*(C₀*L^(16/25:ℝ))+nearLargePairCoeff L*(C₁*L^80))+
        (311*Real.log L)*(nearUpperPairCoeff L*(C₀*L^(16/25:ℝ))+nearLargePairCoeff L*(C₁*L^80))) ≤ ε := by
  let B := 2*(3*Real.exp (2/Real.log 2))^3
  let C := B*(3000000*C₁+125000000*C₀+311000000*C₁)
  have hB : 0<B := by dsimp [B]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hLn := ((Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1)
  have hdec := (isLittleO_log_rpow_rpow_atTop (5:ℝ) (show (0:ℝ)<1/10 by norm_num)).bound
    (show 0<ε/(32*C) by positivity)
  filter_upwards [ht.eventually_ge_atTop 2,hLn,ht.eventually hdec] with n hL' hLL' hO
  intro L K
  have hL : 2≤L := hL'
  have hL0 : 0<L := by linarith only [hL]
  have hL1 : 1≤L := by linarith only [hL]
  have hLL : 1≤Real.log L := hLL'
  let E := 1+Real.log L
  let s := L^(1/10:ℝ)
  have hs : 0<s := Real.rpow_pos_of_pos hL0 _
  have hE : 1≤E := by dsimp [E]; linarith only [hLL]
  have hE0 := zero_le_one.trans hE
  have hK : K≤B*E^3 := by
    have hLP : (Real.log L)^3≤E^3 := pow_le_pow_left₀ (by linarith only [hLL]) (by dsimp [E]; linarith) _
    calc
      _ = B*(Real.log L)^3 := by dsimp [K,B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLP hB.le
  have hLo : (1+L)*(nearLowerPairCoeff L*(C₀*L^(16/25:ℝ))) ≤ 272*C₀/s := by
    calc
      _ = C₀*((1+L)*(nearLowerPairCoeff L*L^(16/25:ℝ))) := by ring
      _ ≤ C₀*(272/s) := mul_le_mul_of_nonneg_left (near_lower_mass_budget hL) hC₀.le
      _ = _ := by ring
  have hHi : (311*Real.log L)*(nearUpperPairCoeff L*(C₀*L^(16/25:ℝ))) ≤
      124440000*C₀*E^2/s := by
    have hx := near_upper_mass_budget hL
    have hlogE : Real.log L≤E := by dsimp [E]; linarith
    calc
      _ = (311*Real.log L)*C₀*(nearUpperPairCoeff L*L^(16/25:ℝ)) := by ring
      _ ≤ (311*E)*C₀*(400128*E/s) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogE (by norm_num)) hC₀.le)
          hx (by unfold nearUpperPairCoeff; positivity) (by positivity)
      _ ≤ _ := by
        have hr : 0≤C₀*E^2/s := by positivity
        calc
          _ = (311*400128:ℝ)*(C₀*E^2/s) := by ring
          _ ≤ 124440000*(C₀*E^2/s) := mul_le_mul_of_nonneg_right (by norm_num) hr
          _ = _ := by ring
  have hLa : nearLargePairCoeff L*(C₁*L^80)=1000000*C₁*E/L^10 := calc
    _ = C₁*(nearLargePairCoeff L*L^80) := by ring
    _ = _ := by rw [near_large_mass_identity L hL0]; dsimp [E]; ring
  have hLLo : (1+L)*(nearLargePairCoeff L*(C₁*L^80)) ≤ 2000000*C₁*E/s := by
    rw [hLa]
    calc
      _ ≤ (2*L)*(1000000*C₁*E/L^10) :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = (2000000*C₁*E)*(1/L^9) := by
        let D := L^10
        have he : (2*L)*(1000000*C₁*E/D) = (2000000*C₁*E/D)*L := by ring
        change (2*L)*(1000000*C₁*E/D) = _
        rw [he]
        change (2000000*C₁*E/L^(9+1))*L = _
        calc
          _ = (2000000*C₁*E)/L^9 := by
            simpa only [pow_one] using budget_div_pow_mul_pow L (2000000*C₁*E) hL0.ne' 9 1
          _ = _ := by rw [mul_one_div]
      _ ≤ _ := by
        rw [show (2000000:ℝ)*C₁*E/s=(2000000*C₁*E)*(1/s) by ring]
        exact mul_le_mul_of_nonneg_left (inv_pow_to_rpow_upper hL1 (by norm_num)) (by positivity)
  have hLHi : (311*Real.log L)*(nearLargePairCoeff L*(C₁*L^80)) ≤ 311000000*C₁*E^2/s := by
    rw [hLa]
    calc
      _ ≤ (311*E)*(1000000*C₁*E/L^10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [E]; linarith) (by norm_num)) (by positivity)
      _ = (311000000*C₁*E^2)*(1/L^10) := by ring
      _ ≤ _ := by
        rw [show (311000000:ℝ)*C₁*E^2/s=(311000000*C₁*E^2)*(1/s) by ring]
        exact mul_le_mul_of_nonneg_left (inv_pow_to_rpow_upper hL1 (by norm_num)) (by positivity)
  let X := (1+L)*(nearLowerPairCoeff L*(C₀*L^(16/25:ℝ))+nearLargePairCoeff L*(C₁*L^80))+
        (311*Real.log L)*(nearUpperPairCoeff L*(C₀*L^(16/25:ℝ))+nearLargePairCoeff L*(C₁*L^80))
  have hX : 0≤X := by
    dsimp [X,nearLowerPairCoeff,nearUpperPairCoeff,nearLargePairCoeff]
    have h' : 0≤Real.log L := by linarith only [hLL]
    positivity
  have hX' : X≤(3000000*C₁+125000000*C₀+311000000*C₁)*E^2/s := by
    unfold X
    rw [mul_add,mul_add]
    have he1 : E≤E^2 := le_self_pow₀ hE (by decide : (2:ℕ)≠0)
    have hp := add_le_add (add_le_add hLo hLLo) (add_le_add hHi hLHi)
    refine hp.trans ?_
    have h₁ : 272*C₀/s≤272*C₀*E^2/s := by
      apply div_le_div_of_nonneg_right _ hs.le
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hE : 1≤E^2) (show 0≤272*C₀ by positivity)
      simpa only [mul_one] using h
    have h₂ : 2000000*C₁*E/s≤2000000*C₁*E^2/s := by gcongr
    calc
      _ ≤ 272*C₀*E^2/s+2000000*C₁*E^2/s+(124440000*C₀*E^2/s+311000000*C₁*E^2/s) := by gcongr
      _ = (2000000*C₁+124440272*C₀+311000000*C₁)*E^2/s := by ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith only [hC₀,hC₁]) (sq_nonneg _)) hs.le
  change K*X≤ε
  have hXK : K*X≤C*E^5/s := calc
    _ ≤ (B*E^3)*((3000000*C₁+125000000*C₀+311000000*C₁)*E^2/s) :=
      mul_le_mul hK hX' hX (by positivity)
    _ = _ := by dsimp [C]; ring
  refine hXK.trans ?_
  change ‖(Real.log L)^(5:ℝ)‖≤(ε/(32*C))*‖L^(1/10:ℝ)‖ at hO
  simp only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(Real.log L)^5),
    abs_of_pos (Real.rpow_pos_of_pos hL0 (1/10:ℝ))] at hO
  have hElog : E≤2*Real.log L := by dsimp [E]; linarith only [hLL]
  have hpow := pow_le_pow_left₀ hE0 hElog 5
  rw [mul_pow] at hpow
  have hSmall : E^5≤ (ε/C)*s := calc
    _ ≤ 32*(Real.log L)^5 := by simpa only [show (2:ℝ)^5=32 by norm_num] using hpow
    _ ≤ 32*((ε/(32*C))*s) := mul_le_mul_of_nonneg_left hO (by norm_num)
    _ = _ := by field_simp [hC.ne']
  apply (div_le_iff₀ hs).2
  refine (mul_le_mul_of_nonneg_left hSmall hC.le).trans_eq ?_
  field_simp [hC.ne']

end
end GoldbachOuterOscillation

end

section

namespace GoldbachOuterHigh

open Finset MeasureTheory GoldbachOuterSkirt GoldbachRectDensity GoldbachTwistedMellin
open scoped Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def nearAmplitude {P : ℕ} (n : ℝ) (i : ZeroTag P) : ℝ :=
  order i*n^(i.2.re-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem nearAmplitude_nonneg {P : ℕ} {n : ℝ} (hn : 0≤n) (i : ZeroTag P) :
    0≤nearAmplitude n i :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn _)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outerNearSigned_group_le {P A B n : ℕ} (hA : 1≤A) (hBn : (B:ℝ)≤n)
    (hn : 0<n) (hbig : Real.exp 200≤(n:ℝ))
    {a b : ℝ} (ha : 0<a) (hab : a+1≤b)
    (S : Finset (ZeroTag P)) (hS : ∀ i∈S,i.1.2.IsPrimitive)
    (p : ZeroTag P→Prop) [DecidablePred p]
    (E : ℝ→ℂ) (hE : Continuous E) (V : ℕ→Set ℝ) (l u : ℕ→ℝ)
    (hV : ∀ q,V q⊆Set.Icc (l q) (u q)) {L H : ℝ} (hL : 0≤L) (hH : 0≤H)
    (hPair : ∀ q∈Finset.Icc A B,∀ i∈S,∀ j∈S,i.1.1.val+1∣q → j.1.1.val+1∣q →
      ‖∫ x in V q,taggedResidueAt a b i x*taggedResidueAt a b j x*E x‖ ≤
        (n:ℝ)*nearAmplitude n i*nearAmplitude n j*((if p i ∧ p j then L else 0)+H)) :
    ‖∑ q∈Finset.Icc A B,outerLiftedAngular q n S (fun i => i.1.1.val+1) (fun i => i.1.2)
      (taggedResidueAt a b) E (V q)‖ ≤
      (2*(3*Real.exp (2/Real.log 2)*Real.log (Real.log (n:ℝ)))^3 *
        Real.log (1+(B:ℝ)/(A:ℝ))) *
      ((n:ℝ)*(L*nearTagPairMass n (S.filter p) (S.filter p)+H*nearTagPairMass n S S)) := by
  classical
  let w (i j : ZeroTag P) := nearAmplitude n i*nearAmplitude n j
  let K (i j : ZeroTag P) := aY.iw.bY (i.1.1.val+1) (j.1.1.val+1)
  let D (i j : ZeroTag P) := (n:ℝ)*w i j*((if p i ∧ p j then L else 0)+H)
  have hnR : (0:ℝ)≤n := Nat.cast_nonneg _
  have hD (i : ZeroTag P) (_ : i∈S) (j : ZeroTag P) (_ : j∈S) : 0≤D i j := by
    unfold D w
    exact mul_nonneg (mul_nonneg hnR (mul_nonneg (nearAmplitude_nonneg hnR i) (nearAmplitude_nonneg hnR j)))
      (add_nonneg (by split_ifs <;> positivity) hH)
  have hBound := outerLiftedAngular_norm_le hbig hA hBn hn S (fun i => i.1.1.val+1)
    (fun _ _ => Nat.succ_pos _) (fun i => i.1.2) hS
    (fun _ => taggedResidueAt a b) (fun _ i => taggedResidueAt_continuous ha hab i)
    (fun _ => E) (fun _ => hE) V l u hV D hD (by
      intro q hq i hi j hj hqi hqj
      exact (hPair q hq i hi j hj hqi hqj).trans_eq (by unfold D w; ring))
  refine hBound.trans_eq ?_
  congr 1
  change (∑ i∈S,∑ j∈S,D i j*K i j)=_
  have he (V W : Finset (ZeroTag P)) :
      (∑ i∈V,∑ j∈W,w i j*K i j)=nearTagPairMass n V W := by
    unfold nearTagPairMass
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    unfold w K nearAmplitude
    ring
  have hsmall : (∑ i∈S,∑ j∈S,if p i ∧ p j then w i j*K i j else 0) =
      nearTagPairMass n (S.filter p) (S.filter p) := by
    rw [←he,Finset.sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases hi : p i
    · simp [hi,Finset.sum_filter]
    · simp [hi]
  have hterm (i j : ZeroTag P) :
      D i j*K i j =
        (n:ℝ)*L*(if p i ∧ p j then w i j*K i j else 0)+(n:ℝ)*H*(w i j*K i j) := by
    unfold D
    split_ifs <;> ring
  simp_rw [hterm,Finset.sum_add_distrib,←Finset.mul_sum,hsmall,he]
  ring

end
end GoldbachOuterHigh

end

section

namespace GoldbachOuterHigh

open Finset Filter Set MeasureTheory Goldbach GoldbachTwistedMellin GoldbachRectDensity
open GoldbachOuterSkirt GoldbachOuterFar GoldbachOuterScalesActual GoldbachOuterOscillation
open GoldbachOuterGeometry (radius angularAnnulus angularAnnulus_integral)
open scoped Classical Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem fixed_near_height {n H : ℝ} (hn : 1 ≤ n) (hH : H ≤ Real.sqrt n)
    {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {z : ℂ}
    (hz : z ∈ fixedNearContourZeros n H r χ) : |z.im| ≤ n^(501/1000:ℝ) := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hn0 := zero_lt_one.trans_le hn
  have hmul : n^(1/1000:ℝ)*H ≤ n^(1/1000:ℝ)*Real.sqrt n :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hM : n^(1/1000:ℝ)*Real.sqrt n/r ≤ n^(501/1000:ℝ) := calc
    _ ≤ n^(1/1000:ℝ)*Real.sqrt n := div_le_self (by positivity) hr
    _ = _ := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hn0]; norm_num
  exact ((fixedNearContourZeros_spec χ hz).2.2.2.1.trans
    (div_le_div_of_nonneg_right hmul (by positivity))).trans hM

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem selected_fixed_near_nonprincipal {P : ℕ} {n H : ℝ}
    (h : fixedNearContourZeros n H 1 (1:DirichletCharacter ℂ 1)=∅) :
    selected P (fixedNearContourZeros n H)⊆selectedNonprincipal P (fixedNearContourZeros n H) := by
  intro i hi
  obtain ⟨hp,hz⟩ := mem_selected.mp hi
  refine mem_sigma.mpr ⟨mem_nonprincipalFamily.mpr ⟨hp,?_⟩,hz⟩
  intro he
  rcases i with ⟨⟨r,χ⟩,z⟩
  change χ=1 at he
  subst χ
  change (1:DirichletCharacter ℂ (r.val+1)).conductor=r.val+1 at hp
  have hr : r.val+1=1 := hp.symm.trans DirichletCharacter.conductor_one
  have hempty (k : ℕ) (hk : k=1) : fixedNearContourZeros n H k (1:DirichletCharacter ℂ k)=∅ := by
    subst k
    exact h
  change z ∈ fixedNearContourZeros n H (r.val+1) (1:DirichletCharacter ℂ (r.val+1)) at hz
  rw [hempty _ hr] at hz
  simpa using hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tagged_pair_integral_norm {P : ℕ} {n a r R : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (hR : r ≤ R) (ha : 0 < a) (han : a+1 ≤ n) (i j : ZeroTag P) :
    ‖∫ β in angularAnnulus r R,taggedResidueAt a n i β*taggedResidueAt a n j β*
      DeepThreeQuarters.geometricPhase (-n*β)‖ =
      order i*order j*
        ‖physicalPairAnnulus n r R (fun β => transform a n (2*Real.pi*β) i.2)
          (fun β => transform a n (2*Real.pi*β) j.2)‖ := by
  let E (β : ℝ) := DeepThreeQuarters.geometricPhase (-n*β)
  let F (β : ℝ) := transform a n (2*Real.pi*β) i.2
  let G (β : ℝ) := transform a n (2*Real.pi*β) j.2
  let C : ℂ := (order i:ℂ)*(order j:ℂ)
  have he (β : ℝ) : taggedResidueAt a n i β*taggedResidueAt a n j β*E β =
      C*(F β*G β*E β) := by unfold taggedResidueAt C F G; ring
  change ‖∫ β in angularAnnulus r R,taggedResidueAt a n i β*taggedResidueAt a n j β*E β‖=_
  simp_rw [he,integral_const_mul]
  have hF : Continuous F := (continuous_sharpTransform ha han _).comp (by fun_prop)
  have hG : Continuous G := (continuous_sharpTransform ha han _).comp (by fun_prop)
  have hE : Continuous E := by unfold E DeepThreeQuarters.geometricPhase; fun_prop
  have hOi : 0≤order i := Nat.cast_nonneg _
  have hOj : 0≤order j := Nat.cast_nonneg _
  have hC : ‖C‖=order i*order j := by
    simp only [C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hOi,abs_of_nonneg hOj]
  have hcont : Continuous (fun β => F β*G β*E β) := (hF.mul hG).mul hE
  rw [angularAnnulus_integral hr hR (fun β => F β*G β*E β) hcont,norm_mul,hC]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def levelFixedNearSigned (n a q : ℕ) : ℂ :=
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let S := selected P (fixedNearContourZeros n B)
  outerLiftedAngular q n S (fun i => i.1.1.val+1) (fun i => i.1.2) (taggedResidueAt a n)
    (fun β => DeepThreeQuarters.geometricPhase (-(n:ℝ)*β))
    (angularAnnulus (radius n A q) (radius n B q))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fixed_near_signed_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (n:ℝ)/(Real.log n)^100 ≤ (a:ℝ) →
      (a:ℝ) ≤ (n:ℝ)/4 → a+1 ≤ n →
      ‖∑ q ∈ Finset.Icc 1 (cutoff n),levelFixedNearSigned n a q‖ ≤ ε*(n:ℝ) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hMass⟩ := near_tag_pair_mass_eventually
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLarge := hNat.eventually_ge_atTop (Real.exp 200)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (2:ℝ)
  filter_upwards [hMass,principal_near_empty_eventually,actual_near_pair_eventually,
    eventual_scale_bounds,near_pair_budget_eventually hC₀ hC₁ hε,hLarge,hLog,eventually_ge_atTop (2:ℕ)]
    with n hMass hPr hPair hSc hLim hLarge hLog hn a ha ha4 han
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let U := splitCutoff n
  let L := Real.log (n:ℝ)
  let E (β : ℝ) := DeepThreeQuarters.geometricPhase (-(n:ℝ)*β)
  let Z := fixedNearContourZeros n (B:ℝ)
  let S := selected P Z
  let V (q : ℕ) := angularAnnulus (radius n A q) (radius n B q)
  let p (i : ZeroTag P) := |i.2.im| ≤ L^200
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hnN : 0 < n := by omega
  have hP : 1 ≤ P := hSc.cutoff_pos
  have hPn : (P:ℝ) ≤ n := hSc.cutoff_power.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num))
  have hU : 1 ≤ U := hSc.split_pos
  have hUP : U ≤ P := hSc.split_le_cutoff
  have hL : 2 ≤ L := hLog
  have hL0 : 0 < L := by linarith only [hL]
  have ha0 : (0:ℝ) < a := (div_pos hn0 (pow_pos hL0 100)).trans_le ha
  have hanR : (a:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast han
  have hE : Continuous E := by unfold E DeepThreeQuarters.geometricPhase; fun_prop
  have hV (q : ℕ) : V q⊆Set.Icc (-(radius n B q)) (radius n B q) := Set.sdiff_subset
  have hLogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
  have hZ1 : Z 1 (1:DirichletCharacter ℂ 1)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro z hz
    have hZ := fixedNearContourZeros_spec (1:DirichletCharacter ℂ 1) hz
    exact hPr z hZ.1 hZ.2.2.1 (fixed_near_height hn1 hSc.upperWidth_power _ hz) hZ.2.2.2.2
  have hSS : S⊆selectedNonprincipal P Z := selected_fixed_near_nonprincipal hZ1
  have hS (i : ZeroTag P) (hi : i ∈ S) : i.1.2.IsPrimitive := (mem_selected.mp hi).1
  have hData (i : ZeroTag P) (hi : i ∈ S) :
      farCutoff n ≤ i.2.re ∧ i.2.re ≤ 1 ∧ regularizedL i.1.2 i.2=0 := by
    obtain hh := fixedNearContourZeros_spec i.1.2 (mem_selected.mp hi).2
    exact ⟨hh.2.2.1,hh.2.1,hh.2.2.2.2⟩
  have hHeight (i : ZeroTag P) (hi : i ∈ S) : |i.2.im| ≤ (n:ℝ)^(501/1000:ℝ) :=
    fixed_near_height hn1 hSc.upperWidth_power i.1.2 (mem_selected.mp hi).2
  have hSS' : S.filter p⊆selectedNonprincipal P Z := (filter_subset _ _).trans hSS
  have hSmallMass := (hMass P hSc.cutoff_power Z (S.filter p) (S.filter p) hSS' hSS'
    (fun i hi => hData i (mem_filter.mp hi).1) (fun i hi => hData i (mem_filter.mp hi).1)).1
      (fun i hi => (mem_filter.mp hi).2) (fun i hi => (mem_filter.mp hi).2)
  have hBigMass := (hMass P hSc.cutoff_power Z S S hSS hSS hData hData).2 hHeight hHeight
  let K := 2*(3*Real.exp (2/Real.log 2)*Real.log L)^3
  let low := nearLowerPairCoeff L
  let high := nearUpperPairCoeff L
  let large := nearLargePairCoeff L
  let C := nearTagPairMass n (S.filter p) (S.filter p)
  let D := nearTagPairMass n S S
  have hlo : 0 ≤ low := by dsimp [low,nearLowerPairCoeff]; positivity
  have hhi : 0 ≤ high := by dsimp [high,nearUpperPairCoeff]; positivity
  have hlarge : 0 ≤ large := by dsimp [large,nearLargePairCoeff]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have pair (q : ℕ) (hq : 1 ≤ q) (hqP : q ≤ P) (i : ZeroTag P) (hi : i ∈ S) (j : ZeroTag P) (hj : j ∈ S) :
      ‖∫ β in V q,taggedResidueAt a n i β*taggedResidueAt a n j β*E β‖ ≤
        (n:ℝ)*nearAmplitude n i*nearAmplitude n j*
          ((if p i ∧ p j then (if q < U then low else high) else 0)+large) := by
    have hR : radius n A q ≤ radius n B q := by
      unfold radius
      exact div_le_div_of_nonneg_right (by exact_mod_cast hSc.widths_le) (by positivity)
    have hR0 : 0 ≤ radius n A q := by unfold radius; positivity
    obtain ⟨hi1,hi2,_⟩ := hData i hi
    obtain ⟨hj1,hj2,_⟩ := hData j hj
    have hh := hPair a ha ha4 hanR q hq hqP i.2 j.2 hi1 hi2 hj1 hj2
    change ‖∫ β in angularAnnulus (radius n A q) (radius n B q),
      taggedResidueAt a n i β*taggedResidueAt a n j β*DeepThreeQuarters.geometricPhase (-(n:ℝ)*β)‖ ≤ _
    rw [tagged_pair_integral_norm hn0 hR0 hR ha0 hanR]
    have hm : 0 ≤ order i*order j := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hh hm).trans_eq ?_
    change order i*order j*((n:ℝ)*((n:ℝ)^(i.2.re-1)*(n:ℝ)^(j.2.re-1))*
      ((if p i ∧ p j then (if q < U then low else high) else 0)+large))=_
    unfold nearAmplitude
    ring
  have hLP : ((U-1:ℕ):ℝ) ≤ n := (show ((U-1:ℕ):ℝ) ≤ P by exact_mod_cast (Nat.sub_le U 1).trans hUP).trans hPn
  have lower := outerNearSigned_group_le (P:=P) (A:=1) (B:=U-1) (n:=n) (by decide) hLP hnN hLarge
    ha0 hanR S hS p E hE V _ _ hV hlo hlarge (fun q hq i hi j hj _ _ => by
      obtain ⟨hq₀,hq₁⟩ := Finset.mem_Icc.mp hq
      have hqu : q < U := by omega
      simpa only [if_pos hqu] using pair q hq₀ (hqu.le.trans hUP) i hi j hj)
  have upper := outerNearSigned_group_le (P:=P) (A:=U) (B:=P) (n:=n) hU hPn hnN hLarge
    ha0 hanR S hS p E hE V _ _ hV hhi hlarge (fun q hq i hi j hj _ _ => by
      obtain ⟨hq₀,hq₁⟩ := Finset.mem_Icc.mp hq
      simpa only [if_neg (not_lt_of_ge hq₀)] using pair q (hU.trans hq₀) hq₁ i hi j hj)
  have hsplit :
      (∑ q ∈ Finset.Icc 1 P,levelFixedNearSigned n a q)=
      (∑ q ∈ Finset.Icc 1 (U-1),levelFixedNearSigned n a q) +
      ∑ q ∈ Finset.Icc U P,levelFixedNearSigned n a q := by
    have hLo : (Finset.Icc 1 P).filter (fun q => q < U) = Finset.Icc 1 (U-1) := by
      ext q; simp [Finset.mem_Icc]; omega
    have hHi : (Finset.Icc 1 P).filter (fun q => ¬q < U) = Finset.Icc U P := by
      ext q; simp [Finset.mem_Icc]; omega
    rw [←hLo,←hHi,Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  refine (norm_add_le ..).trans ((add_le_add lower upper).trans ?_)
  have hhLog : Real.log (1+((U-1:ℕ):ℝ)/(1:ℕ)) ≤ 1+L := by
    rw [Nat.cast_one,div_one]
    exact (Real.log_le_log (by positivity) (by
      have hh : ((U-1:ℕ):ℝ) ≤ P := by exact_mod_cast (Nat.sub_le U 1).trans hUP
      linarith only [hh])).trans hSc.cutoff_log_budget
  have hMass0 (V W : Finset (ZeroTag P)) : 0≤nearTagPairMass n V W := by
    unfold nearTagPairMass
    refine sum_nonneg (fun i _ => sum_nonneg (fun j _ => ?_))
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (aY.iw.s8 _ _))
      (Real.rpow_nonneg hn0.le _)) (Real.rpow_nonneg hn0.le _)
  have hWeighted (g x y : ℝ) (hg : 0≤g) (hx : 0≤x) (hxy : x≤y) :
      (K*x)*((n:ℝ)*(g*C+large*D)) ≤
        (K*y)*((n:ℝ)*(g*(C₀*L^(16/25:ℝ))+large*(C₁*L^80))) := by
    have hCD : 0≤g*C+large*D := add_nonneg (mul_nonneg hg (hMass0 _ _)) (mul_nonneg hlarge (hMass0 _ _))
    have hCDle := add_le_add (mul_le_mul_of_nonneg_left hSmallMass hg)
      (mul_le_mul_of_nonneg_left hBigMass hlarge)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hK)
      (mul_le_mul_of_nonneg_left hCDle hn0.le) (mul_nonneg hn0.le hCD) (mul_nonneg hK (hx.trans hxy))
  have hLogLo : 0≤Real.log (1+((U-1:ℕ):ℝ)/(1:ℕ)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hLogHi : 0≤Real.log (1+(P:ℝ)/(U:ℝ)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hLo := hWeighted low _ _ hlo hLogLo hhLog
  have hHi := hWeighted high _ _ hhi hLogHi hSc.split_log_budget
  refine (add_le_add hLo hHi).trans ?_
  have hBudget := mul_le_mul_of_nonneg_right hLim hn0.le
  convert hBudget using 1
  all_goals ring

end
end GoldbachOuterHigh

end

section

namespace GoldbachOuterWindow

open Filter Finset GoldbachOuterHigh
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def trimCutoff (n : ℕ) : ℕ := ⌈(n:ℝ)/(Real.log n)^100⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem trimCutoff_eventually :
    ∀ᶠ n : ℕ in atTop, 3 ≤ trimCutoff n ∧ ((2*trimCutoff n+1:ℕ):ℝ) ≤ (n:ℝ)/4 := by
  have hNt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLt := Real.tendsto_log_atTop.comp hNt
  have h3 := ((tendsto_rpow_atTop (show (0:ℝ) < 9999/10000 by norm_num)).comp hNt).eventually_ge_atTop 3
  filter_upwards [power_scale_X_eventually,h3,hLt.eventually_ge_atTop 2,
    eventually_ge_atTop (32:ℕ)] with n hX h3 hLog hn
  let a := trimCutoff n
  let L := Real.log (n:ℝ)
  have hL : 2 ≤ L := hLog
  have hL0 : 0 < L := by linarith only [hL]
  have hN : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ha : (n:ℝ)/L^100 ≤ a := Nat.le_ceil _
  have h3a : (3:ℝ) ≤ a := h3.trans (hX (a:ℝ) ha)
  refine ⟨by exact_mod_cast h3a,?_⟩
  have hu : (a:ℝ) < (n:ℝ)/L^100+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : (32:ℝ) ≤ L^100 :=
    (show (32:ℝ) ≤ (2:ℝ)^100 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hL _)
  have hD : (n:ℝ)/L^100 ≤ n/32 := div_le_div_of_nonneg_left hn0 (by norm_num) hh
  change ((2*a+1:ℕ):ℝ) ≤ _
  push_cast
  linarith only [hu,hD,hN]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure TrimGeometry (n : ℕ) where
  start : ℕ
  windows : Finset (ℕ×ℕ)
  cutoff_le : trimCutoff n ≤ start
  start_genuine : start+1 ≤ n
  start_narrow : (start:ℝ) ≤ (n:ℝ)/4
  start_small : (start:ℝ) ≤ 3*((n:ℝ)/(Real.log n)^100)
  windows_spec : ∀ i ∈ windows,
    (n:ℝ)/(Real.log n)^100 ≤ (i.1:ℝ) ∧ i.1+1 ≤ i.2 ∧ i.2+1 ≤ 2*i.1 ∧ i.2 ≤ n
  windows_size : windows.card ≤ Nat.log 2 n
  sum_scales : (∑ i ∈ windows,i.1) ≤ 2*n
  telescope : ∀ {E : Type} [AddCommMonoid E] (F : ℕ→ℕ→E),
    (∀ a,F a a=0) →
    (∀ {a m c}, trimCutoff n ≤ a → a < m → m < c → F a m+F m c=F a c) →
    (∑ i ∈ windows,F i.1 i.2)=F start n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem eventually_trimGeometry : ∀ᶠ n : ℕ in atTop, Nonempty (TrimGeometry n) := by
  have hNt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h3 := ((tendsto_rpow_atTop (show (0:ℝ)<9999/10000 by norm_num)).comp hNt).eventually_ge_atTop 3
  filter_upwards [trimCutoff_eventually,power_scale_X_eventually,h3,eventually_ge_atTop (32:ℕ)] with n hN hX h3 hn
  obtain ⟨hA,hAQ⟩ := hN
  let a := trimCutoff n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hQA : (2*a+1:ℕ) < n := by
    exact_mod_cast hAQ.trans_lt (by linarith only [hn0] : (n:ℝ)/4 < n)
  have haN : a ≤ n := by omega
  let p := dyadicSplit a n
  obtain ⟨hlo,hStartN,hHi,hWin,hCard,hSum⟩ := dyadicSplit_properties a n hA haN
  have hlt : p.1 < n := dyadicSplit_start_lt hA hQA
  have hCast : (p.1:ℝ) ≤ ((2*a+1:ℕ):ℝ) := by exact_mod_cast hHi
  have hSize : p.2.card ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (hCard.trans (Nat.sub_le _ _))
  refine ⟨⟨p.1,p.2,hlo,hlt,hCast.trans hAQ,?_,?_,hSize,hSum,?_⟩⟩
  · let Y := (n:ℝ)/(Real.log n)^100
    have hY : 3≤Y := h3.trans (hX Y le_rfl)
    have haU : (a:ℝ)<Y+1 := Nat.ceil_lt_add_one (by linarith only [hY])
    push_cast at hCast
    linarith only [hCast,haU,hY]
  · intro i hi
    obtain ⟨hStart,ht,hsharp,he⟩ := hWin i hi
    have hIA : (a:ℝ) ≤ i.1 := by exact_mod_cast hlo.trans hStart
    have hAC : (n:ℝ)/(Real.log n)^100 ≤ a := Nat.le_ceil _
    exact ⟨hAC.trans hIA,ht,hsharp,he⟩
  · intro E _ F hDiag hAdd
    exact dyadicSplit_telescope a n hA haN F hDiag hAdd

end GoldbachOuterWindow

end

section

namespace GoldbachOuterGeometry

open Set Finset Filter MeasureTheory
open GoldbachOuterSkirt (outerMangoldtBlock outerMangoldtBlock_continuous)
open scoped Classical Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem annulus_energy_le_global {n P A B : ℕ} (hP : 1≤P) (hPA : P≤A) (hAB : A≤B)
    (hsep : 2*B*P<n) (I : Finset ℕ) :
    labeledEnergy (univ : Finset (ArcLabel P)) (labelAnnulus n A B) (mangoldtOnLabels I) ≤
      ∫ t in (0:ℝ)..1,‖outerMangoldtBlock I t‖^2 := by
  let U := cap n P B \ cap n P A
  let G (t : ℝ) := ‖outerMangoldtBlock I t‖^2
  let F (t : ℝ) := (G t:ℂ)
  have hG : Continuous G := (outerMangoldtBlock_continuous I).norm.pow 2
  have hF : Continuous F := Complex.continuous_ofReal.comp hG
  have hP' : Function.Periodic F 1 :=
    (outerMangoldtBlock_periodic I).comp (fun z : ℂ => (‖z‖^2:ℝ)) |>.comp Complex.ofReal
  have hi : MeasurableSet U := (measurable_cap _ _ _).diff (measurable_cap _ _ _)
  have eqCast (t : ℝ) : U.indicator F t = ((U.indicator G t:ℝ):ℂ) := by
    by_cases ht : t∈U <;> simp [F,indicator_of_mem,indicator_of_notMem,ht]
  have hEq := periodicAnnular_unit_centers hP hPA hAB hsep F hF hP'
  change (∫ t in (0:ℝ)..1,U.indicator F t)=_ at hEq
  simp_rw [eqCast] at hEq
  rw [intervalIntegral.integral_ofReal] at hEq
  let R (q : ℕ) (u : (ZMod q)ˣ) := ∫ β in angularAnnulus (radius n A q) (radius n B q),
    G (((u:ZMod q).val:ℝ)/q+β)
  have heq :
      Complex.ofReal (labeledEnergy (univ : Finset (ArcLabel P)) (labelAnnulus n A B) (mangoldtOnLabels I)) =
      ∑ q∈Finset.Icc 1 P, if hz : q=0 then 0 else
        letI : NeZero q := ⟨hz⟩
        ∑ u : (ZMod q)ˣ,∫ β in angularAnnulus (radius n A q) (radius n B q),
          F (((u:ZMod q).val:ℝ)/q+β) := by
    change (↑(∑ i : ArcLabel P,R i.level i.2):ℂ)=_
    rw [sum_arcLabels R,Complex.ofReal_sum]
    refine sum_congr rfl (fun q hq => ?_)
    have hq0 : q≠0 := by have h := (Finset.mem_Icc.mp hq).1; omega
    let _ : NeZero q := ⟨hq0⟩
    simp only [unitLevelSum,dite_eq_right hq0,Complex.ofReal_sum,R]
    exact sum_congr rfl (fun u _ => (integral_complex_ofReal (f:=fun β => G (((u:ZMod q).val:ℝ)/q+β))).symm)
  have hVal : (∫ t in (0:ℝ)..1,U.indicator G t) =
      labeledEnergy (univ : Finset (ArcLabel P)) (labelAnnulus n A B) (mangoldtOnLabels I) :=
    Complex.ofReal_injective (hEq.trans heq.symm)
  rw [←hVal,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hG' : IntegrableOn G (Set.Ioc (0:ℝ) 1) := (hG.intervalIntegrable 0 1).1
  apply integral_mono (hG'.indicator hi) hG'
  intro x
  by_cases hx : x∈U
  · simp [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx]
    exact sq_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nearArcBounds {P : ℕ} (n A B : ℕ) :
    ∀ i∈(univ : Finset (ArcLabel P)),∃ l r : ℝ,labelAnnulus n A B i⊆Set.Icc l r := by
  intro i _
  refine ⟨-(radius n B i.level),radius n B i.level,?_⟩
  exact Set.diff_subset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nearArcMeasurable {P : ℕ} (n A B : ℕ) :
    ∀ i∈(univ : Finset (ArcLabel P)),MeasurableSet (labelAnnulus n A B i) :=
  fun _ _ => measurableSet_Icc.diff measurableSet_Icc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mangoldtOnLabels_continuous {P : ℕ} (I : Finset ℕ) (i : ArcLabel P) :
    Continuous (mangoldtOnLabels I i) :=
  (outerMangoldtBlock_continuous I).comp (continuous_const.add continuous_id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mainArcPhase_continuous {P : ℕ} (n : ℕ) (i : ArcLabel P) :
    Continuous (mainArcPhase n i) := by
  unfold mainArcPhase DeepThreeQuarters.geometricPhase
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mainArcPhase_norm {P : ℕ} (n : ℕ) (i : ArcLabel P) (β : ℝ) :
    ‖mainArcPhase n i β‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

end
end GoldbachOuterGeometry

end

section
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin GoldbachOuterSkirt
  GoldbachOuterConductor GoldbachOuterMellin GoldbachOuterHigh GoldbachOuterFar
open scoped Classical BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedPrimitiveBlock {q : ℕ} [NeZero q] (a b : ℕ)
    (u : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, additiveWeight (u:ZMod q) χ *
    primitiveTwistedBlock (Finset.Ioc a b) χ.conductor χ.primitiveCharacter β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedArithmeticError {q : ℕ} [NeZero q] (a b : ℕ)
    (u : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  outerMangoldtBlock (Finset.Ioc a b) ((((u:ZMod q).val:ℕ):ℝ)/q+β) -
    liftedPrimitiveBlock a b u β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedBlockPole {q : ℕ} [NeZero q] (a b : ℕ)
    (u : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  additiveWeight (u:ZMod q) (1 : DirichletCharacter ℂ q) *
    transform a b (2*Real.pi*β) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_liftedArithmeticError {q : ℕ} [NeZero q] (a b : ℕ)
    (u : (ZMod q)ˣ) : Continuous (liftedArithmeticError a b u) := by
  unfold liftedArithmeticError liftedPrimitiveBlock
  apply Continuous.sub ((outerMangoldtBlock_continuous _).comp (continuous_const.add continuous_id))
  apply continuous_finsetSum
  intro χ _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro k _
  unfold phase
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_liftedBlockPole {q a b : ℕ} [NeZero q] (ha : (0:ℝ)<a)
    (hab : (a:ℝ)+1≤b) (u : (ZMod q)ˣ) :
    Continuous (liftedBlockPole a b u) :=
  ((continuous_block_transform ha hab 1).comp (continuous_const.mul continuous_id)).const_mul _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem principalFlag_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    principalFlag χ.primitiveCharacter = if χ=1 then 1 else 0 := by
  have he : χ.primitiveCharacter=1 ↔ χ=1 := by
    constructor
    · intro h
      rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  simp only [principalFlag,he]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem liftedPrimitiveBlock_eq {q P a b : ℕ} [NeZero q] (hq : q≤P)
    (n H : ℝ) (u : (ZMod q)ˣ) (β : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (hST : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1≤r → r≤P → χ.IsPrimitive →
      1/2≤σ r χ ∧ σ r χ≤farCutoff n ∧ n^(1/1000:ℝ)*H/r≤T r χ) :
    liftedPrimitiveBlock a b u β - (liftedBlockPole a b u β -
      liftedHighResidue a b (fixedNearContourZeros n H) u β) =
      liftedContourError a b σ T u β -
        liftedHighResidue a b (farContourZeros n H σ T) u β -
        liftedHighResidue a b (highContourZeros n H σ T) u β := by
  have hPole : liftedBlockPole a b u β = ∑ χ : DirichletCharacter ℂ q,
      (principalFlag χ.primitiveCharacter*transform a b (2*Real.pi*β) 1)*
        additiveWeight (u:ZMod q) χ := by
    simp_rw [principalFlag_primitive,ite_mul,one_mul,zero_mul]
    rw [Fintype.sum_ite_eq']
    exact mul_comm _ _
  rw [hPole,liftedPrimitiveBlock,liftedContourError]
  simp only [liftedHighResidue,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  let r := χ.conductor
  have hr : 0<r := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)
  let _ : NeZero r := ⟨hr.ne'⟩
  have h := hST r χ.primitiveCharacter hr ((Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hq)
    χ.primitiveCharacter_isPrimitive
  have he := exact_contour_residue_split χ.primitiveCharacter a b β σ T h.1 h.2.1 h.2.2
  change _ = contourErrorAt a b σ T r χ.primitiveCharacter β * _ - _ - _
  rw [contourErrorAt,dite_eq_left hr.ne',contourWindowError,he]
  unfold primitiveTwistedBlock
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem liftedBlock_decomposition {q P a b : ℕ} [NeZero q] (hq : q≤P)
    (n H : ℝ) (u : (ZMod q)ˣ) (β : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (hST : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1≤r → r≤P → χ.IsPrimitive →
      1/2≤σ r χ ∧ σ r χ≤farCutoff n ∧ n^(1/1000:ℝ)*H/r≤T r χ) :
    outerMangoldtBlock (Finset.Ioc a b) ((((u:ZMod q).val:ℕ):ℝ)/q+β) -
      (liftedBlockPole a b u β - liftedHighResidue a b (fixedNearContourZeros n H) u β) =
      liftedArithmeticError a b u β + liftedContourError a b σ T u β +
        (-liftedHighResidue a b (farContourZeros n H σ T) u β) +
        (-liftedHighResidue a b (highContourZeros n H σ T) u β) := by
  rw [liftedArithmeticError]
  have h := liftedPrimitiveBlock_eq (a:=a) (b:=b) hq n H u β σ T hST
  linear_combination h

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory GoldbachOuterSkirt GoldbachOuterConductor GoldbachOuterHigh
open scoped Classical BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def levelArithmeticErrorEnergy (a b : ℕ) (R : ℝ) (q : ℕ) : ℝ :=
  if hq : q≠0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ, bandEnergy (liftedArithmeticError a b u) R
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem binary_log_twice_le (n : ℕ) (hn : 2≤n) :
    (Nat.log 2 (2*n):ℝ) ≤ 4*Real.log (n:ℝ) := by
  have hnR : (2:ℝ)≤n := Nat.cast_le.mpr hn
  have hp : (2:ℝ)^Nat.log 2 (2*n) ≤ (n:ℝ)^2 := by
    have hq : (2:ℝ)^Nat.log 2 (2*n) ≤ 2*(n:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show 2*n≠0 by omega)
    exact hq.trans (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-2)])
  have hp := Real.log_le_log (by positivity) hp
  rw [Real.log_pow,Real.log_pow] at hp
  have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Nat.log 2 (2*n)) : (0:ℝ)≤_)
  norm_num only [Nat.cast_ofNat] at hp
  linarith only [hp,hm]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem levelArithmeticErrorEnergy_le {n q a b : ℕ} {H : ℝ} (hn : 2≤n)
    (hq : 1≤q) (hqn : q≤n) (hb : b≤2*n) (hH : 0≤H) :
    levelArithmeticErrorEnergy a b (H/((q:ℝ)*(n:ℝ))) q ≤
      128*(q:ℝ)*H/(n:ℝ)*(1+Real.log n)^4 := by
  let _ : NeZero q := ⟨(show 0<q from hq).ne'⟩
  let R := H/((q:ℝ)*(n:ℝ))
  let L := 1+Real.log (n:ℝ)
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hq1 : (1:ℝ)≤q := Nat.cast_le.mpr hq
  have hq0 : 0<(q:ℝ) := by linarith only [hq1]
  have hR : 0≤R := by dsimp [R]; positivity
  have hL : 0≤L := by dsimp [L]; linarith only [Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (by omega : 1≤n))]
  have hlogq : Real.log q≤L := by
    have h := Real.log_le_log hq0 (Nat.cast_le.mpr hqn)
    dsimp [L]
    linarith only [h]
  have hlogb : (Nat.log 2 (2*n):ℝ)≤4*L := by
    have h := binary_log_twice_le n hn
    dsimp [L]
    linarith only [h]
  have hRoot : 1≤Real.sqrt q := Real.one_le_sqrt.mpr hq1
  have hMain (u : (ZMod q)ˣ) (β : ℝ) :
      ‖liftedArithmeticError a b u β‖≤8*Real.sqrt q*L^2 := by
    have h := mangoldtBlock_primitive_error (q:=q) (N:=2*n) (Finset.Ioc a b)
      (fun k hk => (Finset.mem_Ioc.mp hk).2.trans hb) (u:ZMod q).val β
    rw [ZMod.natCast_zmod_val] at h
    exact h.trans (calc
      _ ≤ (2*Real.sqrt q)*(4*L)*L :=
        mul_le_mul (mul_le_mul (by linarith only [hRoot]) hlogb (Nat.cast_nonneg _)
          (by positivity)) hlogq (Real.log_nonneg hq1) (by positivity)
      _ = _ := by ring)
  have hu (u : (ZMod q)ˣ) : bandEnergy (liftedArithmeticError a b u) R ≤
      (2*R)*(64*(q:ℝ)*L^4) := by
    unfold bandEnergy
    have hC : IntegrableOn (fun _ : ℝ => (64*(q:ℝ)*L^4)) (Set.Icc (-R) R) :=
      integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)
    refine (integral_mono ((continuous_liftedArithmeticError a b u).norm.pow 2).integrableOn_Icc hC
      (fun t => (pow_le_pow_left₀ (norm_nonneg _) (hMain u t) 2).trans_eq ?_)).trans_eq ?_
    · rw [mul_pow,mul_pow,Real.sq_sqrt hq0.le]
      ring
    · rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith only [hR]),smul_eq_mul]
      ring
  rw [levelArithmeticErrorEnergy,dite_eq_left (NeZero.ne q)]
  calc
    _ ≤ ∑ _u : (ZMod q)ˣ,(2*R)*(64*(q:ℝ)*L^4) := sum_le_sum fun u _ => hu u
    _ = (q.totient:ℝ)*((2*R)*(64*(q:ℝ)*L^4)) := by
      simp only [sum_const, card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ ≤ (q:ℝ)*((2*R)*(64*(q:ℝ)*L^4)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
    _ = _ := by dsimp [R,L]; field_simp; ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem arithmetic_error_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : ℝ) (P X a b : ℕ),
      0≤H → H≤(n:ℝ)^(1/2:ℝ) → (P:ℝ)≤(n:ℝ)^(1/3:ℝ) →
      (n:ℝ)/(Real.log n)^100≤(X:ℝ) → X≤n → b≤2*X →
      (∑ q∈Finset.Icc 1 P,levelArithmeticErrorEnergy a b (H/((q:ℝ)*(n:ℝ))) q) ≤
        ε*(X:ℝ)/(1+Real.log n)^2 := by
  have hSmall := high_log_power_saving_eventually 6 hε (show (0:ℝ)<128 by norm_num)
  filter_upwards [hSmall,power_scale_X_eventually,eventually_ge_atTop (2:ℕ)]
    with n hSmall hXpow hn H P X a b hH hHi hP hX hXn hb
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hPow := Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ)≤1 by norm_num)
  rw [Real.rpow_one] at hPow
  have hPnR : (P:ℝ)≤(n:ℝ) := hP.trans hPow
  have hPn : P≤n := Nat.cast_le.mp hPnR
  have hP2 : (P:ℝ)^2≤n := calc
    _ ≤ ((n:ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
    _ = (n:ℝ)^(2/3:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]; congr 1; norm_num
    _ ≤ _ := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (2/3:ℝ)≤1 by norm_num)
  have hHM : H≤(X:ℝ)*(n:ℝ)^(-1/2000:ℝ) := calc
    _ ≤ (n:ℝ)^(1/2:ℝ) := hHi
    _ ≤ (n:ℝ)^((9999/10000:ℝ)+(-1/2000:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = (n:ℝ)^(9999/10000:ℝ)*(n:ℝ)^(-1/2000:ℝ) := Real.rpow_add hn0 _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hXpow X hX) (by positivity)
  let L := 1+Real.log (n:ℝ)
  have hL : 0<L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  calc
    _ ≤ ∑ _q∈Finset.Icc 1 P,128*(P:ℝ)*H/(n:ℝ)*L^4 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp hq
      apply (levelArithmeticErrorEnergy_le hn hq1 (hqP.trans hPn)
        (hb.trans (Nat.mul_le_mul_left 2 hXn)) hH).trans
      gcongr
    _ = 128*((P:ℝ)^2/(n:ℝ))*H*L^4 := by
      have hcard : (Finset.Icc 1 P).card=P := by simp [Nat.card_Icc]
      simp only [sum_const,hcard,nsmul_eq_mul]
      ring
    _ ≤ 128*1*H*L^4 := by gcongr; exact (div_le_one hn0).2 hP2
    _ ≤ 128*1*((X:ℝ)*(n:ℝ)^(-1/2000:ℝ))*L^4 := by gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hL _)).2
      have h := mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg X : (0:ℝ)≤_)
      change 128*L^6*(n:ℝ)^(-1/2000:ℝ)*(X:ℝ)≤_ at h
      convert h using 1 <;> ring

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin GoldbachOuterSkirt
  GoldbachOuterConductor GoldbachOuterMellin GoldbachOuterHigh GoldbachOuterFar GoldbachOuterGeometry
open scoped Classical BigOperators Topology

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def blockErrorAt {q : ℕ} [NeZero q] (a b : ℕ) (n H : ℝ)
    (u : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  outerMangoldtBlock (Finset.Ioc a b) (((u:ZMod q).val:ℝ)/q+β) -
    (liftedBlockPole a b u β - liftedHighResidue a b (fixedNearContourZeros n H) u β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_blockErrorAt {q a b : ℕ} [NeZero q] (ha : (0:ℝ)<a)
    (hab : (a:ℝ)+1≤b) (n H : ℝ) (u : (ZMod q)ˣ) :
    Continuous (blockErrorAt a b n H u) := by
  exact ((outerMangoldtBlock_continuous _).comp (continuous_const.add continuous_id)).sub
    ((continuous_liftedBlockPole ha hab u).sub
      (continuous_liftedHighResidue ha hab (fixedNearContourZeros n H) u))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def levelBlockErrorEnergy (a b : ℕ) (n H R : ℝ) (q : ℕ) : ℝ :=
  if hq : q≠0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ,bandEnergy (blockErrorAt a b n H u) R
  else 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem levelBlockErrorEnergy_le {q P a b : ℕ} (hq0 : 1≤q) (hq : q≤P)
    (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b) (n H R : ℝ)
    (σ T : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (hST : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1≤r → r≤P → χ.IsPrimitive →
      1/2≤σ r χ ∧ σ r χ≤farCutoff n ∧ n^(1/1000:ℝ)*H/r≤T r χ) :
    levelBlockErrorEnergy a b n H R q ≤
      4*(levelArithmeticErrorEnergy a b R q + contourErrorEnergy a b R σ T q +
        levelHighEnergy a b R (farContourZeros n H σ T) q +
        levelHighEnergy a b R (highContourZeros n H σ T) q) := by
  let _ : NeZero q := ⟨(show 0<q from hq0).ne'⟩
  let F : Fin 4 → (ZMod q)ˣ → ℝ → ℂ :=
    ![liftedArithmeticError a b,liftedContourError a b σ T,
      fun u β => -liftedHighResidue a b (farContourZeros n H σ T) u β,
      fun u β => -liftedHighResidue a b (highContourZeros n H σ T) u β]
  let U : (ZMod q)ˣ → Set ℝ := fun _ => Set.Icc (-R) R
  have hF (i : Fin 4) (_ : i∈(Finset.univ:Finset (Fin 4)))
      (u : (ZMod q)ˣ) (_ : u∈(Finset.univ:Finset (ZMod q)ˣ)) :
      Continuous (F i u) := by
    fin_cases i
    · exact continuous_liftedArithmeticError a b u
    · exact continuous_liftedContourError ha hab σ T u
    · exact (continuous_liftedHighResidue ha hab (farContourZeros n H σ T) u).neg
    · exact (continuous_liftedHighResidue ha hab (highContourZeros n H σ T) u).neg
  have h := labeledEnergy_finsetSum_le (Finset.univ : Finset (ZMod q)ˣ)
    (Finset.univ : Finset (Fin 4)) U F (fun _ _ => ⟨-R,R,Set.Subset.rfl⟩) hF
  have hs (u : (ZMod q)ˣ) (β : ℝ) : (∑ i : Fin 4,F i u β) = blockErrorAt a b n H u β := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,F,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    rw [blockErrorAt,liftedBlock_decomposition (a:=a) (b:=b) hq n H u β σ T hST]
    abel
  simp_rw [hs] at h
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_succ,Fin.sum_univ_zero,
    F,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,labeledEnergy,U,norm_neg] at h
  rw [levelBlockErrorEnergy,levelArithmeticErrorEnergy,contourErrorEnergy,
    levelHighEnergy,levelHighEnergy]
  simp only [dite_eq_left (NeZero.ne q),bandEnergy]
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem block_farCutoff_eventually :
    ∀ᶠ n : ℕ in atTop, (3/4:ℝ)≤farCutoff n := by
  have ht : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  have h := ht.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/80 by norm_num))] with n hn
  change Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)<1/80 at hn
  unfold farCutoff
  rw [mul_div_assoc]
  linarith only [hn]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem block_error_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      let d := Nat.log 2 (n+2)
      let H : ℕ := 256*⌊Real.sqrt (n:ℝ)/(d:ℝ)^4⌋₊*d^2
      let P := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      ∀ (X a b : ℕ),
       (n:ℝ)/(Real.log n)^100≤(X:ℝ) → X≤n →
       X≤a → a+1≤b → b+1≤2*X →
       (∑ q∈Finset.Icc 1 P,levelBlockErrorEnergy a b n H ((H:ℝ)/((q:ℝ)*(n:ℝ))) q)≤
         ε*(X:ℝ)/(1+Real.log n)^2 := by
  let η := ε/16
  have hη : 0<η := by dsimp [η]; positivity
  filter_upwards [block_farCutoff_eventually, outer_height_power_eventually, power_scale_X_eventually,
    arithmetic_error_energy_eventually hη, chosen_contour_lifted_eventually hη 2,
    high_frozen_width_contour_energy_eventually hη 2, far_lift_energy_eventually hη,
    eventually_ge_atTop (2:ℕ)] with n hcut hh hXpow hAr hContour hHi hFar hn
  intro d H P X a b hX hXn ha hab hb
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hX1 : (1:ℝ)≤X := (Real.one_le_rpow hn1 (by norm_num)).trans (hXpow X hX)
  have hXnR : (X:ℝ)≤(n:ℝ) := Nat.cast_le.mpr hXn
  have haR : (X:ℝ)≤a := Nat.cast_le.mpr ha
  have ha0 : (0:ℝ)<a := zero_lt_one.trans_le (hX1.trans haR)
  have habR : (a:ℝ)+1≤b := by exact_mod_cast hab
  have hbR : (b:ℝ)+1≤2*X := by exact_mod_cast hb
  have hH0 : (0:ℝ)<H := (Real.rpow_pos_of_pos hn0 _).trans_le hh.1
  have hP1 : 1≤P := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hPp : (P:ℝ)≤(n:ℝ)^(1/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hA := hAr H P X a b hH0.le hh.2 hPp hX hXn (by omega)
  obtain ⟨σ,T,hσT,hC⟩ := hContour H P X a b hH0 hh.2 hP1 hPp hX hXnR ha hab hb
  have hσ (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1≤r) :
      (1/2:ℝ)≤σ r χ := by
    have h := (hσT r hr χ).1.1
    linarith only [h]
  have hTlow (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1≤r) :
      (n:ℝ)^(1/1000:ℝ)*(H:ℝ)/(r:ℝ)≤T r χ := by
    have hrR : (1:ℝ)≤r := Nat.cast_le.mpr hr
    calc
      _ ≤ (n:ℝ)^(1/1000:ℝ)*(H:ℝ) := div_le_self (by positivity) hrR
      _ ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hh.2 (by positivity)
      _ = (n:ℝ)^((1/1000:ℝ)+1/2) := (Real.rpow_add hn0 _ _).symm
      _ ≤ (n:ℝ)^(9999/10000:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ (X:ℝ) := hXpow X hX
      _ ≤ (X:ℝ)^8 := by simpa only [pow_one] using pow_le_pow_right₀ hX1 (show (1:ℕ)≤8 by decide)
      _ ≤ (2*(X:ℝ))^8 := by gcongr; linarith only [hX1]
      _ ≤ _ := (hσT r hr χ).2.1
  have hFull (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1≤r) (_ : r≤P) (_ : χ.IsPrimitive) :
      1/2≤σ r χ ∧ σ r χ≤farCutoff n ∧ (n:ℝ)^(1/1000:ℝ)*(H:ℝ)/(r:ℝ)≤T r χ :=
    ⟨hσ r χ hr, (hσT r hr χ).1.2.le.trans (by linarith only [hcut]),hTlow r χ hr⟩
  have hHigh := hHi X a b hX hXnR haR habR hbR σ T
    (fun r χ hr _ _ => ⟨hσ r χ hr,(hσT r hr χ).2.2⟩)
  have hF := hFar X a b H P hX hXnR haR habR hbR hH0 hh.2 hP1 hPp
    (farContourZeros n H σ T) (fun r _ χ hr _ z hz => by
      exact farContourZeros_spec σ T χ (hσ r χ (NeZero.pos r)) hz)
  calc
    _ ≤ ∑ q∈Finset.Icc 1 P,
        4*(levelArithmeticErrorEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ))) q +
          contourErrorEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ))) σ T q +
          levelHighEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ))) (farContourZeros n H σ T) q +
          levelHighEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ))) (highContourZeros n H σ T) q) :=
      sum_le_sum fun q hq => levelBlockErrorEnergy_le (Finset.mem_Icc.mp hq).1
        (Finset.mem_Icc.mp hq).2 ha0 habR n H _ σ T hFull
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      dsimp [η] at hA hC hHigh hF
      change (∑ q∈Finset.Icc 1 P, levelHighEnergy a b ((H:ℝ)/((q:ℝ)*(n:ℝ)))
        (highContourZeros n H σ T) q) ≤ _ at hHigh
      refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hC) hF) hHigh)
        (by norm_num)).trans_eq ?_
      ring

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset GoldbachTwistedMellin
open scoped Classical ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem liftedBlockPole_eq_moebius {q a b : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) (β : ℝ) :
    liftedBlockPole a b u β =
      ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ))*transform a b (2*Real.pi*β) 1 := by
  unfold liftedBlockPole
  congr 1
  rw [←GoldbachGRHWindow.additiveModel_eq_moebius _ u.isUnit,weight_expansion]
  unfold GoldbachGRHWindow.additiveModel
  congr 1
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro v hv
    have hn : ¬IsUnit v := fun ⟨u,hu⟩ => hv ⟨u,hu⟩
    simp [MulChar.map_nonunit _ hn]
  · intro v
    rw [MulChar.one_apply v.isUnit,map_one,mul_one]

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory GoldbachOuterGeometry GoldbachOuterHigh GoldbachOuterConductor
open scoped Classical BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def liftedBlockModel {P : ℕ} (a b : ℕ) (n H : ℝ) (i : ArcLabel P)
    (β : ℝ) : ℂ :=
  let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
  liftedBlockPole a b i.2 β - liftedHighResidue a b (fixedNearContourZeros n H) i.2 β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_liftedBlockModel {P a b : ℕ} (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b)
    (n H : ℝ) (i : ArcLabel P) : Continuous (liftedBlockModel a b n H i) := by
  let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
  exact (continuous_liftedBlockPole ha hab i.2).sub
    (continuous_liftedHighResidue ha hab (fixedNearContourZeros n H) i.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeled_block_error_le_band {n P a b A H : ℕ} (ha : (0:ℝ)<a)
    (hab : (a:ℝ)+1≤b) :
    labeledEnergy (Finset.univ : Finset (ArcLabel P)) (labelAnnulus n A H)
      (fun i β => mangoldtOnLabels (Finset.Ioc a b) i β - liftedBlockModel a b n H i β) ≤
    ∑ q∈Finset.Icc 1 P,levelBlockErrorEnergy a b n H (radius n H q) q := by
  let F (q : ℕ) (u : (ZMod q)ˣ) : ℝ :=
    if hq : q≠0 then
      let _ : NeZero q := ⟨hq⟩
      bandEnergy (blockErrorAt a b n H u) (radius n H q)
    else 0
  calc
    _ ≤ ∑ i : ArcLabel P,F i.level i.2 := by
      unfold labeledEnergy
      apply sum_le_sum
      intro i _
      let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
      have hc := continuous_blockErrorAt ha hab n H i.2
      have hi : i.level≠0 := NeZero.ne i.level
      simp only [F,dite_eq_left hi,bandEnergy]
      change (∫ β in labelAnnulus n A H i,‖blockErrorAt a b n H i.2 β‖^2) ≤ _
      exact setIntegral_mono_set (hc.norm.pow 2).integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hβ => hβ.1)
    _ = _ := by
      rw [sum_arcLabels F]
      apply sum_congr rfl
      intro q hq
      have hq0 := (show 0<q from (Finset.mem_Icc.mp hq).1).ne'
      simp only [F,unitLevelSum,levelBlockErrorEnergy,dite_eq_left hq0,dite_eq_right hq0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeled_block_error_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      let d := Nat.log 2 (n+2)
      let H : ℕ := 256*⌊Real.sqrt (n:ℝ)/(d:ℝ)^4⌋₊*d^2
      let P := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      ∀ (X a b A : ℕ), (n:ℝ)/(Real.log n)^100≤(X:ℝ) → X≤n →
        X≤a → a+1≤b → b+1≤2*X →
        labeledEnergy (Finset.univ : Finset (ArcLabel P)) (labelAnnulus n A H)
          (fun i β => mangoldtOnLabels (Finset.Ioc a b) i β - liftedBlockModel a b n H i β) ≤
        ε*(X:ℝ)/(1+Real.log n)^2 := by
  filter_upwards [block_error_energy_eventually hε,power_scale_X_eventually,eventually_ge_atTop (1:ℕ)]
    with n he hp hn
  intro d H P X a b A hX hXn ha hab hb
  have hn1 : (1:ℝ)≤n := Nat.cast_le.mpr hn
  have hX1 : (1:ℝ)≤X := (Real.one_le_rpow hn1 (by norm_num)).trans (hp X hX)
  have ha0 : (0:ℝ)<a := zero_lt_one.trans_le (hX1.trans (Nat.cast_le.mpr ha))
  have habR : (a:ℝ)+1≤b := by exact_mod_cast hab
  exact (labeled_block_error_le_band ha0 habR).trans (he X a b hX hXn ha hab hb)

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory GoldbachTwistedMellin GoldbachOuterMellin GoldbachOuterGeometry
open scoped Classical BigOperators Interval Topology

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem phase_integral_le {l r β : ℝ} (hβ : β ≠ 0) :
    ‖∫ x in l..r, phase β x‖ ≤ 2/|β| := by
  let c : ℂ := (β:ℂ)*Complex.I
  have hc : c≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ) Complex.I_ne_zero
  have hD (x : ℝ) : HasDerivAt (fun y => phase β y/c) (phase β x) x := by
    have h := (phase_deriv β x).div_const c
    change HasDerivAt (fun y => phase β y/c) (phase β x*c/c) x at h
    simpa only [mul_div_cancel_right₀ _ hc] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((continuous_phase β).intervalIntegrable l r)]
  refine (norm_sub_le ..).trans_eq ?_
  simp only [norm_div,norm_phase,c,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem principal_transform_norm_le {a b β : ℝ} (ha : 0<a) (hab : a+1≤b) (hβ : β≠0) :
    ‖transform a b (2*Real.pi*β) 1‖≤ |β|⁻¹ := by
  let θ := 2*Real.pi*β
  have hθ : θ≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hβ
  rw [transform_eq_average ha hab]
  simp only [density,sub_self,Complex.cpow_zero,mul_one]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (C:=2/|θ|) (fun u _ => phase_integral_le (l:=a+u) (r:=b+u) hθ)
  norm_num only [sub_zero,abs_one,mul_one] at h
  apply h.trans
  dsimp [θ]
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2*Real.pi by positivity)]
  rw [inv_eq_one_div,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith only [Real.pi_gt_three]))
    (abs_nonneg β)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem principal_transform_annulus_energy_le {a b r R : ℝ} (ha : 0<a) (hab : a+1≤b)
    (hr : 0<r) (hR : r≤R) :
    (∫ β in angularAnnulus r R,‖transform a b (2*Real.pi*β) 1‖^2) ≤ 2/r := by
  let f (β : ℝ) := ‖transform a b (2*Real.pi*β) 1‖^2
  let g (β : ℝ) := (β^2)⁻¹
  let S := Set.Icc (-R) (-r)
  let U := Set.Icc r R
  have hf : Continuous f :=
    (((continuous_block_transform ha hab 1).comp (continuous_const.mul continuous_id)).norm.pow 2)
  have hS : IsCompact S := isCompact_Icc
  have hU : IsCompact U := isCompact_Icc
  have hSU : Disjoint S U := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hr) (by linarith only [hx.2,hy.1])
  have hAnn : angularAnnulus r R ⊆ S∪U := by
    intro t ht
    obtain ⟨hOuter,hInner⟩ := ht
    by_cases hL : t < -r
    · exact Or.inl ⟨hOuter.1,hL.le⟩
    · exact Or.inr ⟨le_of_not_ge (fun h => hInner ⟨le_of_not_gt hL,h⟩),hOuter.2⟩
  have hPiece {l u : ℝ} (hlu : l≤u) (hzero : ∀ x ∈ Set.Icc l u,x≠0) :
      (∫ x in Set.Icc l u,f x) ≤ l⁻¹-u⁻¹ := by
    have hgc : ContinuousOn g (Set.Icc l u) := by
      exact (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hzero x hx))
    have hP (x : ℝ) (hx : x∈Set.Icc l u) : f x≤g x := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (principal_transform_norm_le ha hab (hzero x hx)) 2).trans_eq ?_
      simp only [g,inv_pow,sq_abs]
    refine (setIntegral_mono_on hf.integrableOn_Icc (hgc.integrableOn_compact isCompact_Icc)
      measurableSet_Icc hP).trans_eq ?_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlu]
    simp only [g,←zpow_natCast,←zpow_neg]
    have h0 : (0:ℝ)∉Set.uIcc l u := by
      rw [Set.uIcc_of_le hlu]
      exact fun hz => hzero 0 hz rfl
    rw [integral_zpow (Or.inr ⟨by norm_num,h0⟩)]
    norm_num [zpow_neg]
    ring
  have hS' := hPiece (neg_le_neg hR) (fun x hx => (show x<0 by linarith only [hx.2,hr]).ne)
  have hU' := hPiece hR (fun x hx => (hr.trans_le hx.1).ne')
  change (∫ β in angularAnnulus r R,f β)≤_
  calc
    _ ≤ ∫ β in S∪U,f β :=
      setIntegral_mono_set (hf.continuousOn.integrableOn_compact (hS.union hU))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hAnn)
    _ = (∫ β in S,f β)+(∫ β in U,f β) :=
      setIntegral_union hSU measurableSet_Icc hf.integrableOn_Icc hf.integrableOn_Icc
    _ ≤ ((-R)⁻¹-(-r)⁻¹)+(r⁻¹-R⁻¹) := add_le_add hS' hU'
    _ ≤ _ := by
      rw [inv_neg,inv_neg,div_eq_mul_inv]
      linarith only [inv_nonneg.mpr (hr.le.trans hR)]

end GoldbachOuterBlock
namespace GoldbachOuterBlock

open Finset Filter MeasureTheory GoldbachTwistedMellin GoldbachOuterGeometry GoldbachOuterSkirt
  GoldbachOuterScalesActual GoldbachOuterMellin
open scoped Classical BigOperators Topology

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def labeledBlockPole {P : ℕ} (a b : ℕ) (i : ArcLabel P) (β : ℝ) : ℂ :=
  let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
  liftedBlockPole a b i.2 β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem continuous_labeledBlockPole {P a b : ℕ} (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b)
    (i : ArcLabel P) : Continuous (labeledBlockPole a b i) := by
  let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
  exact ((continuous_block_transform ha hab 1).comp (continuous_const.mul continuous_id)).const_mul _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem principal_level_energy_le {n A B a b q : ℕ} (hn : 0<n) (hA : 0<A)
    (hAB : A≤B) (hq : 1≤q) (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b) :
    unitLevelSum q (fun u => ∫ β in angularAnnulus (radius n A q) (radius n B q),
      ‖(let _ : NeZero q := ⟨(show 0<q from hq).ne'⟩; liftedBlockPole a b u β)‖^2) ≤
      2*(n:ℝ)/(A:ℝ)*((q:ℝ)/(q.totient:ℝ)) := by
  let _ : NeZero q := ⟨(show 0<q from hq).ne'⟩
  let r := radius n A q
  let R := radius n B q
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hr : 0<r := by dsimp [r,radius]; positivity
  have hR : r≤R := div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB) (by positivity)
  have hμ : ‖(ArithmeticFunction.moebius q:ℂ)‖≤1 := by
    by_cases h : ArithmeticFunction.moebius q=0
    · simp [h]
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp h with he|he <;> simp [he]
  have hc : ‖(ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)‖^2≤1/(q.totient:ℝ)^2 := by
    rw [norm_div,Complex.norm_natCast,div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hμ 2
  have hu (u : (ZMod q)ˣ) :
      (∫ β in angularAnnulus r R,‖liftedBlockPole a b u β‖^2)≤
      (1/(q.totient:ℝ)^2)*(2/r) := by
    simp only [liftedBlockPole_eq_moebius,norm_mul,mul_pow,integral_const_mul]
    have h0 : 0≤∫ β in angularAnnulus r R,‖transform a b (2*Real.pi*β) 1‖^2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    exact mul_le_mul hc (principal_transform_annulus_energy_le ha hab hr hR) h0 (by positivity)
  rw [unitLevelSum,dite_eq_right (NeZero.ne q)]
  change (∑ u : (ZMod q)ˣ,∫ β in angularAnnulus r R,‖liftedBlockPole a b u β‖^2)≤_
  calc
    _ ≤ ∑ _u : (ZMod q)ˣ,(1/(q.totient:ℝ)^2)*(2/r) := sum_le_sum fun u _ => hu u
    _ = (q.totient:ℝ)*((1/(q.totient:ℝ)^2)*(2/r)) := by
      simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ = _ := by dsimp [r,radius]; field_simp

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeled_principal_energy_le {n A B P a b : ℕ} (hn : 0<n) (hA : 0<A)
    (hAB : A≤B) (ha : (0:ℝ)<a) (hab : (a:ℝ)+1≤b) :
    labeledEnergy (Finset.univ:Finset (ArcLabel P)) (labelAnnulus n A B)
      (labeledBlockPole a b) ≤
    (2*(n:ℝ)/(A:ℝ)) * ∑ q∈Finset.Icc 1 P, (q:ℝ)/(q.totient:ℝ) := by
  let F (q : ℕ) (u : (ZMod q)ˣ) : ℝ :=
    if hq : q≠0 then
      let _ : NeZero q := ⟨hq⟩
      ∫ β in angularAnnulus (radius n A q) (radius n B q),‖liftedBlockPole a b u β‖^2
    else 0
  have he (i : ArcLabel P) :
      (∫ β in labelAnnulus n A B i,‖labeledBlockPole a b i β‖^2) = F i.level i.2 := by
    have hq : i.level≠0 := Nat.succ_ne_zero _
    simp only [F,dite_eq_left hq]
    rfl
  unfold labeledEnergy
  simp_rw [he]
  rw [sum_arcLabels F,Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have hq1 := (Finset.mem_Icc.mp hq).1
  have hq0 : q≠0 := (show 0<q from hq1).ne'
  simpa only [F,unitLevelSum,dite_eq_right hq0,dite_eq_left hq0] using
    principal_level_energy_le hn hA hAB hq1 ha hab

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem labeled_principal_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (a b : ℕ), 0<a → a+1≤b →
      labeledEnergy (Finset.univ:Finset (ArcLabel (cutoff n)))
        (labelAnnulus n (lowerWidth n) (upperWidth n)) (labeledBlockPole a b) ≤
      ε*(n:ℝ)/(1+Real.log n) := by
  let C := 3*Real.exp (2/Real.log 2)
  have hC : 0<C := by dsimp [C]; positivity
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hBig := hCast.eventually_ge_atTop (Real.exp 200)
  have hlogSmall : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n:ℝ))/Real.log (n:ℝ) ≤ (16*ε)/C := by
    have ht : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,pow_one] using aY.QC.ajE 1 (show (0:ℝ)<1 by norm_num)
    have h := (ht.comp (Real.tendsto_log_atTop.comp hCast)).eventually
      (gt_mem_nhds (show (0:ℝ)<(16*ε)/C by positivity))
    exact h.mono fun _ hn => hn.le
  filter_upwards [eventual_scale_bounds,hBig,hlogSmall] with n hSc hBig hSmall a b ha hab
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let L := Real.log (n:ℝ)
  have hn0 : (0:ℝ)<n := (Real.exp_pos _).trans_le hBig
  have hn : 0<n := Nat.cast_pos.mp hn0
  have hA : 0<A := zero_lt_one.trans_le (hSc.cutoff_pos.trans hSc.cutoff_le_lowerWidth)
  have hA0 : (0:ℝ)<A := Nat.cast_pos.mpr hA
  have hp : (0:ℝ)<P := Nat.cast_pos.mpr (zero_lt_one.trans_le hSc.cutoff_pos)
  have hL : 200≤L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 200) hBig
  have hL0 : 0<L := by linarith only [hL]
  have hLogL : 0≤Real.log L := Real.log_nonneg (by linarith only [hL])
  have hExp := Real.exp_monotone (show (0:ℝ)≤200 by norm_num)
  rw [Real.exp_zero] at hExp
  have hn1 : (1:ℝ)≤n := hExp.trans hBig
  have hPow := Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ)≤1 by norm_num)
  rw [Real.rpow_one] at hPow
  have hPn : (P:ℝ)≤n := hSc.cutoff_power.trans hPow
  have hW : (∑ q∈Finset.Icc 1 P,(q:ℝ)/(q.totient:ℝ)) ≤ (P:ℝ)*(C*Real.log L) := by
    calc
      _ ≤ ∑ _q∈Finset.Icc 1 P,C*Real.log L := by
        apply sum_le_sum
        intro q hq
        have ⟨hq1,hqP⟩ := Finset.mem_Icc.mp hq
        exact totient_ratio_le_loglog (X:=(n:ℝ)) hBig (zero_lt_one.trans_le hq1)
          ((Nat.cast_le.mpr hqP).trans hPn)
      _ = _ := by
        have hCard : (Finset.Icc 1 P).card=P := by simp [Nat.card_Icc]
        simp only [sum_const,hCard,nsmul_eq_mul]
  have hScale : (P:ℝ)/(A:ℝ) ≤ 1/(64*L^2) := by
    apply (div_le_div_iff₀ hA0 (by positivity)).mpr
    simpa only [one_mul,mul_comm (P:ℝ)] using
      (le_div_iff₀ hp).mp (hSc.lower_at_modulus P hSc.cutoff_pos le_rfl)
  have haR : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have habR : (a:ℝ)+1≤b := by exact_mod_cast hab
  calc
    _ ≤ (2*(n:ℝ)/(A:ℝ))*∑ q∈Finset.Icc 1 P,(q:ℝ)/(q.totient:ℝ) :=
      labeled_principal_energy_le hn hA hSc.widths_le haR habR
    _ ≤ (2*(n:ℝ)/(A:ℝ))*((P:ℝ)*(C*Real.log L)) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (2*(n:ℝ)*(C*Real.log L))*((P:ℝ)/(A:ℝ)) := by ring
    _ ≤ (2*(n:ℝ)*(C*Real.log L))*(1/(64*L^2)) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = ((n:ℝ)/(2*L))*(C/16*(Real.log L/L)) := by field_simp [hL0.ne']; ring
    _ ≤ ((n:ℝ)/(2*L))*ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left hSmall (by positivity : 0≤C/16)).trans_eq ?_
      field_simp [hC.ne']
    _ ≤ _ := by
      rw [mul_comm,←mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hL])

end GoldbachOuterBlock
end

section

namespace GoldbachOuterGeometry

open Finset Filter MeasureTheory GoldbachOuterHigh GoldbachOuterSkirt
open GoldbachOuterScalesActual (cutoff lowerWidth upperWidth)
open scoped Interval Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def fixedNearOnLabels (n a : ℕ) (i : ArcLabel (cutoff n)) (β : ℝ) : ℂ :=
  let _ : NeZero i.level := label_level_neZero i
  liftedHighResidue a n (fixedNearContourZeros n (upperWidth n:ℝ)) i.2 β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fixedNearOnLabels_continuous {n a : ℕ} (ha : (0:ℝ)<a) (han : (a:ℝ)+1≤n)
    (i : ArcLabel (cutoff n)) : Continuous (fixedNearOnLabels n a i) := by
  let _ : NeZero i.level := label_level_neZero i
  exact continuous_liftedHighResidue ha han _ i.2

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_labeledSigned_eq (n a : ℕ) :
    labeledSigned (univ:Finset (ArcLabel (cutoff n))) (labelAnnulus n (lowerWidth n) (upperWidth n))
      (fixedNearOnLabels n a) (mainArcPhase n) =
      ∑ q∈Finset.Icc 1 (cutoff n),levelFixedNearSigned n a q := by
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let F := fixedNearContourZeros n (B:ℝ)
  let Z (q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
    if h : q=0 then 0 else
      let _ : NeZero q := ⟨h⟩
      ∫ β in angularAnnulus (radius n A q) (radius n B q),
        (liftedHighResidue a n F u β)^2 *
          DeepThreeQuarters.geometricPhase (-(n:ℝ)*(((u:ZMod q).val:ℝ)/q+β))
  have hE (i : ArcLabel P) : i.level≠0 := Nat.succ_ne_zero _
  calc
    _ = ∑ i : ArcLabel P,Z i.level i.2 := by
      unfold labeledSigned
      refine sum_congr rfl (fun i _ => ?_)
      simp only [Z,dite_eq_right (hE i),fixedNearOnLabels,labelAnnulus,mainArcPhase,ArcLabel.center,A,B,F]
    _ = ∑ q∈Finset.Icc 1 P,unitLevelSum q (Z q) := sum_arcLabels Z
    _ = _ := by
      refine sum_congr rfl (fun q hq => ?_)
      obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp hq
      let _ : NeZero q := ⟨(show 0<q from hq1).ne'⟩
      simp only [unitLevelSum,Z,levelFixedNearSigned,outerLiftedAngular,dite_eq_right (NeZero.ne q)]
      refine sum_congr rfl (fun u _ => ?_)
      apply setIntegral_congr_fun (measurableSet_Icc.diff measurableSet_Icc)
      intro β _
      dsimp only
      rw [unit_negative_phase n u β,lift_residue_eq_selected_sum hqP]
      ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem near_labeled_signed_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (n:ℝ)/(Real.log n)^100≤(a:ℝ) →
      (a:ℝ)≤(n:ℝ)/4 → a+1≤n →
      ‖labeledSigned (univ:Finset (ArcLabel (cutoff n))) (labelAnnulus n (lowerWidth n) (upperWidth n))
        (fixedNearOnLabels n a) (mainArcPhase n)‖≤ε*(n:ℝ) := by
  filter_upwards [fixed_near_signed_eventually hε] with n hB a ha ha' han
  rw [near_labeledSigned_eq]
  exact hB a ha ha' han

end
end GoldbachOuterGeometry

end

section

namespace GoldbachOuterWindow

open Finset Filter MeasureTheory GoldbachTwistedMellin GoldbachOuterHigh GoldbachOuterBlock
open GoldbachOuterGeometry GoldbachOuterSkirt GoldbachOuterScalesActual
open scoped Classical Interval
noncomputable section

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerMangoldt_two_Ioc {a m b : ℕ} (ham : a≤ m) (hmb : m≤b) (t : ℝ) :
    outerMangoldtBlock (Finset.Ioc a m) t+outerMangoldtBlock (Finset.Ioc m b) t =
      outerMangoldtBlock (Finset.Ioc a b) t := by
  unfold outerMangoldtBlock
  have hd : Disjoint (Finset.Ioc a m) (Finset.Ioc m b) := by
    refine Finset.disjoint_left.mpr (fun k hk h' => ?_)
    have h₁ := (Finset.mem_Ioc.mp hk).2
    have h₂ := (Finset.mem_Ioc.mp h').1
    omega
  have hu : Finset.Ioc a m∪Finset.Ioc m b=Finset.Ioc a b := by
    ext k
    simp only [mem_union,Finset.mem_Ioc]
    omega
  rw [←sum_union hd,hu]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem outerMangoldt_add_prefix {a b : ℕ} (hab : a≤b) (t : ℝ) :
    outerMangoldtBlock (Finset.range (a+1)) t+outerMangoldtBlock (Finset.Ioc a b) t =
      outerMangoldtBlock (Finset.range (b+1)) t := by
  unfold outerMangoldtBlock
  have hd : Disjoint (Finset.range (a+1)) (Finset.Ioc a b) := by
    refine Finset.disjoint_left.mpr (fun k hk h' => ?_)
    have h₁ := Finset.mem_range.mp hk
    have h₂ := (Finset.mem_Ioc.mp h').1
    omega
  have hu : Finset.range (a+1)∪Finset.Ioc a b=Finset.range (b+1) := by
    ext k
    simp only [mem_union,Finset.mem_range,Finset.mem_Ioc]
    omega
  rw [←sum_union hd,hu]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem residueAt_concat {r : ℕ} (a b c β : ℝ)
    (ha : 0<a) (hab : a+1≤b) (hbc : b+1≤c)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (χ : DirichletCharacter ℂ r) :
    highResidueAt a b F r χ β + highResidueAt b c F r χ β =
      highResidueAt a c F r χ β := by
  by_cases hr : r=0
  · simp [highResidueAt,hr]
  · simp only [highResidueAt,dite_eq_left hr,residue,←sum_add_distrib]
    refine sum_congr rfl (fun z _ => ?_)
    rw [←mul_add,GoldbachOuterOscillation.transform_concat ha hab hbc]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem lift_residue_concat {q : ℕ} [NeZero q] (a b c β : ℝ)
    (ha : 0<a) (hab : a+1≤b) (hbc : b+1≤c)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) (u : (ZMod q)ˣ) :
    liftedHighResidue a b F u β+liftedHighResidue b c F u β=
      liftedHighResidue a c F u β := by
  unfold liftedHighResidue
  rw [←sum_add_distrib]
  refine sum_congr rfl (fun χ _ => ?_)
  rw [←add_mul,residueAt_concat _ _ _ _ ha hab hbc]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem block_model_concat {P a m b : ℕ}
    (ha : (0:ℝ)<a) (ham : (a:ℝ)+1≤ m) (hmb : (m:ℝ)+1≤b)
    (n H : ℝ) (i : ArcLabel P) (β : ℝ) :
    liftedBlockModel a m n H i β+liftedBlockModel m b n H i β =
      liftedBlockModel a b n H i β := by
  let _ : NeZero i.level := ⟨Nat.succ_ne_zero _⟩
  have hr := lift_residue_concat a m b β ha ham hmb (fixedNearContourZeros n H) i.2
  have hp : liftedBlockPole a m i.2 β+liftedBlockPole m b i.2 β=liftedBlockPole a b i.2 β := by
    unfold liftedBlockPole
    rw [←mul_add,GoldbachOuterOscillation.transform_concat ha ham hmb]
  unfold liftedBlockModel
  linear_combination hp-hr

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem trim_error_eq_sum {n : ℕ} (G : TrimGeometry n)
    (hA : 0<trimCutoff n) (i : ArcLabel (cutoff n)) (β : ℝ) :
    mangoldtOnLabels (Finset.Ioc G.start n) i β - liftedBlockModel G.start n n (upperWidth n) i β =
      ∑ j∈G.windows,
        (mangoldtOnLabels (Finset.Ioc j.1 j.2) i β-liftedBlockModel j.1 j.2 n (upperWidth n) i β) := by
  let F (a b : ℕ) :=
    if a=b then (0:ℂ) else
      mangoldtOnLabels (Finset.Ioc a b) i β-liftedBlockModel a b n (upperWidth n) i β
  have ht := G.telescope F (fun a => by simp [F]) (by
    intro a m b ha hAm hMb
    have ha0 : (0:ℝ)<a := by exact_mod_cast hA.trans_le ha
    have hm : (a:ℝ)+1≤ m := by exact_mod_cast hAm
    have hb : (m:ℝ)+1≤b := by exact_mod_cast hMb
    have h₁ := outerMangoldt_two_Ioc hAm.le hMb.le (i.center+β)
    have h₂ := block_model_concat ha0 hm hb n (upperWidth n) i β
    simp only [F,ite_eq_right hAm.ne,ite_eq_right hMb.ne,ite_eq_right (hAm.trans hMb).ne,mangoldtOnLabels]
    linear_combination h₁-h₂)
  have hSummands : (∑ j∈G.windows,
      (mangoldtOnLabels (Finset.Ioc j.1 j.2) i β-liftedBlockModel j.1 j.2 n (upperWidth n) i β)) =
      ∑ j∈G.windows,F j.1 j.2 := by
    apply sum_congr rfl
    intro j hj
    have h := (G.windows_spec j hj).2.1
    unfold F
    exact (ite_eq_right (show j.1≠j.2 by omega)).symm
  have hStart : G.start≠n := (show G.start<n from G.start_genuine).ne
  have hEnd : F G.start n =
      mangoldtOnLabels (Finset.Ioc G.start n) i β-liftedBlockModel G.start n n (upperWidth n) i β :=
    ite_eq_right hStart
  rw [←hEnd]
  exact (hSummands.trans ht).symm

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem trim_error_budget_arithmetic {ε : ℝ} (hε : 0<ε) {n c : ℕ}
    {L : ℝ} (hL : 1≤L) (hC : (c:ℝ)≤4*L) (hN : 0≤(n:ℝ)) :
    (c:ℝ)*((ε/8)*(2*(n:ℝ))/L^2)≤ε*n/L := by
  have hL0 : 0<L := zero_lt_one.trans_le hL
  calc
    _ ≤ (4*L)*((ε/8)*(2*(n:ℝ))/L^2) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by field_simp [hL0.ne'] <;> ring

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem trimmed_model_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : TrimGeometry n,
      labeledEnergy (univ:Finset (ArcLabel (cutoff n))) (labelAnnulus n (lowerWidth n) (upperWidth n))
        (fun i β => mangoldtOnLabels (Finset.Ioc G.start n) i β -
          liftedBlockModel G.start n n (upperWidth n) i β) ≤ ε*(n:ℝ)/(1+Real.log n) := by
  filter_upwards [labeled_block_error_energy_eventually (show 0<ε/8 by positivity),
    trimCutoff_eventually,power_scale_X_eventually,eventually_ge_atTop (2:ℕ)] with n hE hTrim hX hn G
  let P := cutoff n
  let A := lowerWidth n
  let H := upperWidth n
  let L := 1+Real.log (n:ℝ)
  let S : Finset (ArcLabel P) := univ
  let V := labelAnnulus (P:=P) n A H
  let T (j : ℕ×ℕ) (i : ArcLabel P) (β : ℝ) :=
    mangoldtOnLabels (Finset.Ioc j.1 j.2) i β-liftedBlockModel j.1 j.2 n H i β
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hL : 1≤L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  have hL0 := zero_lt_one.trans_le hL
  have hA0 : 0<trimCutoff n := (show (0:ℕ)<3 by decide).trans_le hTrim.1
  have hT (j : ℕ×ℕ) (hj : j∈G.windows) (i : ArcLabel P) (_ : i∈S) : Continuous (T j i) := by
    have H := G.windows_spec j hj
    have hx : (0:ℝ)<j.1 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn1) _).trans_le (hX j.1 H.1)
    have hb : (j.1:ℝ)+1≤j.2 := by exact_mod_cast H.2.1
    exact (mangoldtOnLabels_continuous _ i).sub (continuous_liftedBlockModel hx hb n _ i)
  have hRewrite (i : ArcLabel P) (β : ℝ) :
      mangoldtOnLabels (Finset.Ioc G.start n) i β-liftedBlockModel G.start n n H i β =
        ∑ j∈G.windows,T j i β := trim_error_eq_sum G hA0 i β
  have hFunctions : (fun (i : ArcLabel P) (β : ℝ) =>
      mangoldtOnLabels (Finset.Ioc G.start n) i β-liftedBlockModel G.start n n H i β) =
      (fun i β => ∑ j∈G.windows,T j i β) := funext fun i => funext (hRewrite i)
  change labeledEnergy S V (fun i β =>
      mangoldtOnLabels (Finset.Ioc G.start n) i β-liftedBlockModel G.start n n H i β) ≤ ε*(n:ℝ)/L
  rw [hFunctions]
  refine (labeledEnergy_finsetSum_le S G.windows V T (nearArcBounds n A H) hT).trans ?_
  have hSmall (j : ℕ×ℕ) (hj : j∈G.windows) : labeledEnergy S V (T j)≤(ε/8)*(j.1:ℝ)/L^2 := by
    obtain ⟨hx,hab,hsharp,hbn⟩ := G.windows_spec j hj
    have hxn : j.1≤n := (show j.1≤j.2 by omega).trans hbn
    exact hE j.1 j.1 j.2 A hx hxn le_rfl hab hsharp
  have hSum : (∑ j∈G.windows,labeledEnergy S V (T j)) ≤ (ε/8)*(2*(n:ℝ))/L^2 := calc
    _ ≤ ∑ j∈G.windows,(ε/8)*(j.1:ℝ)/L^2 := sum_le_sum hSmall
    _ = (ε/8)*(∑ j∈G.windows,(j.1:ℝ))/L^2 := by rw [←sum_div,←mul_sum]
    _ ≤ _ := by
      have h : (∑ j∈G.windows,(j.1:ℝ))≤2*(n:ℝ) := by exact_mod_cast G.sum_scales
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
  have hSize : (G.windows.card:ℝ)≤4*L := by
    have hh : G.windows.card≤Nat.log 2 (n+2) := G.windows_size.trans (Nat.log_mono_right (Nat.le_add_right n 2))
    have hCast : (G.windows.card:ℝ)≤(Nat.log 2 (n+2):ℝ) := by exact_mod_cast hh
    have hB := binary_log_le_four_log n hn
    dsimp [L]
    linarith only [hCast,hB]
  exact (mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)).trans
    (trim_error_budget_arithmetic hε hL hSize (Nat.cast_nonneg _))

end
end GoldbachOuterWindow

end

section

namespace GoldbachOuterWindow

open Finset Filter MeasureTheory
open GoldbachOuterGeometry GoldbachOuterSkirt GoldbachOuterBlock GoldbachOuterScalesActual
open scoped Interval Classical
noncomputable section

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem trimmed_prefix_energy_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : TrimGeometry n,
      labeledEnergy (univ:Finset (ArcLabel (cutoff n))) (labelAnnulus n (lowerWidth n) (upperWidth n))
        (mangoldtOnLabels (Finset.range (G.start+1))) ≤ ε*(n:ℝ)/(1+Real.log n) := by
  let C := Real.log 4+4
  have hC : 0<C := by dsimp [C]; linarith only [Real.log_nonneg (show (1:ℝ)≤4 by norm_num)]
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max (1:ℝ) (6*C/ε))
  filter_upwards [hL,trimCutoff_eventually,eventual_scale_bounds,eventually_ge_atTop (2:ℕ)]
    with n hnL hA hSc hn G
  let L := Real.log (n:ℝ)
  have hL1 : 1≤L := (le_max_left ..).trans hnL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have ha1 : 1≤G.start := ((show (1:ℕ)≤3 by decide).trans hA.1).trans G.cutoff_le
  have han : G.start≤n := (Nat.le_succ _).trans G.start_genuine
  have haR : (0:ℝ)<G.start := by exact_mod_cast (show 0<G.start from ha1)
  have hanR : (G.start:ℝ)≤n := by exact_mod_cast han
  have hLogA := Real.log_le_log haR hanR
  have hLpow : L^2≤L^99 := pow_le_pow_right₀ hL1 (by norm_num)
  have hLarge : 6*C/ε≤L := (le_max_right ..).trans hnL
  refine (annulus_energy_le_global hSc.cutoff_pos hSc.cutoff_le_lowerWidth hSc.widths_le hSc.separated _).trans
    ((mangoldt_prefix_energy ha1).trans ?_)
  change C*(G.start:ℝ)*Real.log (G.start:ℝ)≤ε*n/(1+L)
  calc
    _ ≤ C*(3*((n:ℝ)/L^100))*L := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left G.start_small hC.le) hLogA
        (Real.log_nonneg (by exact_mod_cast ha1)) (by positivity)
    _ = (3*C*n)/L^99 := by
      rw [show (100:ℕ)=99+1 by norm_num,pow_add,pow_one]
      field_simp [hL0.ne'] <;> ring
    _ ≤ (3*C*n)/L^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hLpow
    _ = ((6*C)/L)*(n/(2*L)) := by ring
    _ ≤ ε*(n/(2*L)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hL0).2 ((div_le_iff₀ hε).1 hLarge |>.trans_eq (mul_comm ..))
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn0 (by positivity)
        (by linarith only [hL1])) hε.le

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outer_near_model_error_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : TrimGeometry n,
      labeledEnergy (univ:Finset (ArcLabel (cutoff n))) (labelAnnulus n (lowerWidth n) (upperWidth n))
        (fun i β => mangoldtOnLabels (Finset.range (n+1)) i β - (-fixedNearOnLabels n G.start i β)) ≤
        ε*(n:ℝ)/(1+Real.log n) := by
  have hε' : 0<ε/16 := by positivity
  filter_upwards [trimmed_model_energy_eventually hε',trimmed_prefix_energy_eventually hε',
    labeled_principal_energy_eventually hε',trimCutoff_eventually,eventually_ge_atTop (2:ℕ)]
    with n hTrim hPrefix hPole hTrimGeom hn G
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let S := (univ : Finset (ArcLabel P))
  let V := labelAnnulus (P:=P) n A B
  let a := G.start
  let L := 1+Real.log (n:ℝ)
  let F (i : ArcLabel P) (β : ℝ) :=
    mangoldtOnLabels (Finset.Ioc a n) i β-liftedBlockModel a n n B i β
  let H := mangoldtOnLabels (P:=P) (Finset.range (a+1))
  let K := labeledBlockPole (P:=P) a n
  have ha : 0<a := ((show (0:ℕ)<3 by decide).trans_le hTrimGeom.1).trans_le G.cutoff_le
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hab : (a:ℝ)+1≤n := by exact_mod_cast G.start_genuine
  have hcF (i : ArcLabel P) (_ : i∈S) : Continuous (F i) :=
    (mangoldtOnLabels_continuous _ i).sub (continuous_liftedBlockModel ha0 hab _ _ i)
  have hcH (i : ArcLabel P) (_ : i∈S) : Continuous (H i) :=
    mangoldtOnLabels_continuous _ i
  have hcK (i : ArcLabel P) (_ : i∈S) : Continuous (K i) :=
    continuous_labeledBlockPole ha0 hab i
  have he (i : ArcLabel P) (β : ℝ) :
      mangoldtOnLabels (Finset.range (n+1)) i β - -fixedNearOnLabels n a i β =
      F i β+(H i β+K i β) := by
    have h := outerMangoldt_add_prefix
      ((Nat.le_succ a).trans G.start_genuine) (i.center+β)
    change H i β + mangoldtOnLabels (Finset.Ioc a n) i β =
      mangoldtOnLabels (Finset.range (n+1)) i β at h
    have hm : liftedBlockModel a n n B i β=K i β-fixedNearOnLabels n a i β := rfl
    unfold F
    rw [hm,←h]
    ring
  have hFunctions : (fun (i : ArcLabel P) (β : ℝ) =>
      mangoldtOnLabels (Finset.range (n+1)) i β - -fixedNearOnLabels n a i β) =
      (fun i β => F i β+(H i β+K i β)) := funext fun i => funext (he i)
  change labeledEnergy S V (fun i β =>
      mangoldtOnLabels (Finset.range (n+1)) i β - -fixedNearOnLabels n a i β) ≤ ε*(n:ℝ)/L
  rw [hFunctions]
  refine (labeledEnergy_add_le S V F (fun i β => H i β+K i β) (nearArcBounds n A B)
    hcF (fun i hi => (hcH i hi).add (hcK i hi))).trans ?_
  have hSum := labeledEnergy_add_le S V H K (nearArcBounds n A B) hcH hcK
  have hT' : labeledEnergy S V F≤(ε/16)*(n:ℝ)/L := hTrim G
  have hH' : labeledEnergy S V H≤(ε/16)*(n:ℝ)/L := hPrefix G
  have hK' : labeledEnergy S V K≤(ε/16)*(n:ℝ)/L := hPole a n ha G.start_genuine
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hL : 0<L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  have hN := (show 0≤ε*(n:ℝ)/L by positivity)
  change _ ≤ ε*(n:ℝ)/L
  let p := (ε/16)*(n:ℝ)/L
  have hPair : labeledEnergy S V (fun i β => H i β+K i β)≤2*(p+p) :=
    hSum.trans (mul_le_mul_of_nonneg_left (add_le_add hH' hK') (by norm_num))
  calc
    _ ≤ 2*(p+2*(p+p)) := mul_le_mul_of_nonneg_left (add_le_add hT' hPair) (by norm_num)
    _ = (5/8)*(ε*(n:ℝ)/L) := by dsimp [p] <;> ring
    _ ≤ _ := mul_le_of_le_one_left hN (by norm_num)

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem transfer_signed_budget {ε C L n : ℝ} (hε : 0<ε) (hC : 0<C) (hL : 1≤L) (hn : 0≤n) :
    let δ := ε/(4*C*L)
    let η := ε/(4*(1+4*C/ε))
    δ*(C*n*L)+(1+δ⁻¹)*(η*n/L)≤ε*n/2 := by
  intro δ η
  have hL0 := zero_lt_one.trans_le hL
  have hE : 0<1+4*C/ε := by positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hh : δ*(C*n*L)=ε*n/4 := by dsimp [δ]; field_simp [hC.ne',hL0.ne'] <;> ring
  have hI : δ⁻¹=(4*C*L)/ε := by dsimp [δ]; rw [inv_div]
  have hJ : 1+δ⁻¹≤L*(1+4*C/ε) := by
    rw [hI]
    have he : 4*C*L/ε=L*(4*C/ε) := by ring
    rw [he,mul_add,mul_one]
    linarith only [hL]
  rw [hh]
  calc
    _ ≤ ε*n/4+(L*(1+4*C/ε))*(η*n/L) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ (show 0≤η*n/L by positivity)))
    _ = _ := by dsimp [η]; field_simp [hL0.ne',hε.ne',hE.ne'] <;> ring

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem outer_skirt_norm_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ t in (0:ℝ)..1,(cap n (cutoff n) (upperWidth n) \ cap n (cutoff n) (lowerWidth n)).indicator
        (fun t => (outerMangoldtBlock (Finset.range (n+1)) t)^2*
          DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)) t‖ ≤ ε*(n:ℝ) := by
  let C := Real.log 4+4
  let η := ε/(4*(1+4*C/ε))
  have hC : 0<C := by dsimp [C]; linarith only [Real.log_nonneg (show (1:ℝ)≤4 by norm_num)]
  have hη : 0<η := by dsimp [η]; positivity
  filter_upwards [outer_near_model_error_eventually hη,near_labeled_signed_eventually (show 0<ε/2 by positivity),
    eventually_trimGeometry,trimCutoff_eventually,eventual_scale_bounds,eventually_ge_atTop (2:ℕ)]
    with n hModel hNear hG hTrim hSc hn
  obtain ⟨G⟩ := hG
  let P := cutoff n
  let A := lowerWidth n
  let B := upperWidth n
  let a := G.start
  let S := (univ:Finset (ArcLabel P))
  let V := labelAnnulus (P:=P) n A B
  let F := mangoldtOnLabels (P:=P) (Finset.range (n+1))
  let M := fun (i : ArcLabel P) (β : ℝ) => -fixedNearOnLabels n a i β
  let E := mainArcPhase (P:=P) n
  let L := 1+Real.log (n:ℝ)
  let δ := ε/(4*C*L)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hL1 : 1≤L := by dsimp [L]; linarith only [Real.log_nonneg hn1]
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hδ : 0<δ := by dsimp [δ]; positivity
  have ha0 : (0:ℝ)<a := by
    have h : 0<trimCutoff n := (show (0:ℕ)<3 by decide).trans_le hTrim.1
    exact_mod_cast h.trans_le G.cutoff_le
  have hab : (a:ℝ)+1≤n := by exact_mod_cast G.start_genuine
  have hFc (i : ArcLabel P) (_ : i∈S) : Continuous (F i) := mangoldtOnLabels_continuous _ i
  have hMc (i : ArcLabel P) (_ : i∈S) : Continuous (M i) := (fixedNearOnLabels_continuous ha0 hab i).neg
  have hEc (i : ArcLabel P) (_ : i∈S) : Continuous (E i) := mainArcPhase_continuous n i
  have hEn (i : ArcLabel P) (_ : i∈S) (β : ℝ) (_ : β∈V i) : ‖E i β‖≤1 :=
    (mainArcPhase_norm n i β).le
  rw [mangoldt_annulus_eq_labels hSc.cutoff_pos hSc.cutoff_le_lowerWidth hSc.widths_le hSc.separated]
  change ‖labeledSigned S V F E‖≤_
  have hs := labeled_signed_energy_transfer S V F M E hδ (nearArcMeasurable n A B)
    (nearArcBounds n A B) hFc hMc hEc hEn
  have hF : labeledEnergy S V F≤C*n*L := calc
    _ ≤ _ := annulus_energy_le_global hSc.cutoff_pos hSc.cutoff_le_lowerWidth hSc.widths_le hSc.separated _
    _ ≤ C*n*Real.log n := mangoldt_prefix_energy (by omega)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
  have hM : labeledEnergy S V (fun i β => F i β-M i β)≤η*n/L := hModel G
  have hSm := (add_le_add (mul_le_mul_of_nonneg_left hF hδ.le)
    (mul_le_mul_of_nonneg_left hM (by positivity : 0≤1+δ⁻¹))).trans
      (transfer_signed_budget hε hC hL1 (Nat.cast_nonneg n))
  have hS : ‖labeledSigned S V F E-labeledSigned S V M E‖≤ε*n/2 := hs.trans hSm
  have hcast : (n:ℝ)/(Real.log n)^100≤(a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr G.cutoff_le)
  have hNear' : ‖labeledSigned S V M E‖≤(ε/2)*n := by
    have hEq : labeledSigned S V M E=
        labeledSigned S V (fixedNearOnLabels n a) E := by
      unfold labeledSigned M
      simp only [neg_sq]
    rw [hEq]
    exact hNear a hcast G.start_narrow G.start_genuine
  have hh := (norm_add_le (labeledSigned S V F E-labeledSigned S V M E)
      (labeledSigned S V M E)).trans (add_le_add hS hNear')
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by ring)

end
end GoldbachOuterWindow

end

section


open scoped Interval

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem Conjectures.Cuts.Task0932c9cf2f5aa50224940efd : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => x2 x3 x4 ^ (2 : ℕ) * x1 (-(↑x3 : ℝ) * x4); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊√(↑x6 : ℝ) / (↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x5 x7 * x4 x7; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x6 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ (↑(x7 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ)) < |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → -(x10 * (↑x13 : ℝ)) ≤ (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x9 x13).indicator (x3 x13) x16).re) := by
  dsimp only
  intro ε hε
  have h := (GoldbachOuterWindow.outer_skirt_norm_eventually hε).and
    GoldbachOuterScalesActual.eventual_scale_bounds
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N,fun n hn _ => ?_⟩
  obtain ⟨hb,hG⟩ := hN n hn
  let P := GoldbachOuterScalesActual.cutoff n
  let A := GoldbachOuterScalesActual.lowerWidth n
  let B := GoldbachOuterScalesActual.upperWidth n
  let U : Set ℝ := {t | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ a.Coprime q ∧
    GoldbachOuterGeometry.radius n A q < |t-GoldbachOuterGeometry.center (q,a)| ∧
    |t-GoldbachOuterGeometry.center (q,a)|≤GoldbachOuterGeometry.radius n B q}
  let F (t : ℝ) := (GoldbachOuterSkirt.outerMangoldtBlock (Finset.range (n+1)) t)^2*
    DeepThreeQuarters.geometricPhase (-(n:ℝ)*t)
  change -(ε*(n:ℝ)) ≤ (∫ t in (0:ℝ)..1,U.indicator F t).re
  have he : U=GoldbachOuterGeometry.cap n P B \ GoldbachOuterGeometry.cap n P A :=
    GoldbachOuterGeometry.annulus_eq_difference hG.widths_le hG.separated
  rw [he]
  let I := ∫ t in (0:ℝ)..1,
    (GoldbachOuterGeometry.cap n P B \ GoldbachOuterGeometry.cap n P A).indicator F t
  have hbound : ‖I‖≤ε*(n:ℝ) := hb
  have hre := (Complex.abs_re_le_norm I).trans hbound
  exact (abs_le.mp hre).1
end

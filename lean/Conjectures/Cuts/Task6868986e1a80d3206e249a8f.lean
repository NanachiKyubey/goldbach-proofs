import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen
import Conjectures.Goldbach.RhShortIntervalLarge

/- Primary source components: BinaryShiftThirteen, DeepThreeQuartersExceptionalZeroCriterion
   and RhShortIntervalLarge. The divisor estimate is adapted from
   FixedModulusZeroClassSquare, lines 20977 to 21062, under Apache-2.0.
   The local detector, two zero-density bands, and canonical correction are assembled below. -/

/- Source fragment: NonprincipalFlat.lean -/
section
section

open scoped BigOperators ComplexConjugate

namespace ZeroDensityConductor


noncomputable def weight {q : ℕ} [NeZero q] (a : ZMod q) (χ : DirichletCharacter ℂ q) : ℂ :=
  conj (∑ r : ZMod q, conj (ZMod.stdAddChar (a*r))*χ r) / (q.totient:ℂ)

theorem weight_norm {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ q)
    (gauss : ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor) :
    ‖weight (a : ZMod q) χ‖ ≤ Real.sqrt χ.conductor/(q.totient : ℝ) := by
  have conj_phase (r : ZMod q) :
      conj (ZMod.stdAddChar ((a : ZMod q)*r)) =
        ZMod.stdAddChar.mulShift (((-1 : (ZMod q)ˣ) * a : (ZMod q)ˣ) : ZMod q) r := by
    rw [AddChar.mulShift_apply, Units.val_mul, Units.coe_neg_one, neg_one_mul, neg_mul]
    rw [← Complex.inv_eq_conj (by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _)]
    apply inv_eq_of_mul_eq_one_right
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hsum : (∑ r : ZMod q, conj (ZMod.stdAddChar ((a : ZMod q)*r))*χ r) =
      gaussSum χ (ZMod.stdAddChar.mulShift (((-1 : (ZMod q)ˣ) * a : (ZMod q)ˣ) : ZMod q)) := by
    unfold gaussSum
    apply Finset.sum_congr rfl
    intro r _
    rw [conj_phase, mul_comm]
  rw [weight, hsum, norm_div, Complex.norm_conj, Complex.norm_natCast,
    gaussSum_mulShift_eq, norm_mul]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans gauss)
    (by positivity)

theorem normalized_weight {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ q) (G : ℝ)
    (gauss : ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor)
    (ratio : (q:ℝ)/(q.totient:ℝ) ≤ G) :
    ‖weight (a : ZMod q) χ‖ ≤ G/Real.sqrt q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hp := Real.sqrt_pos.mpr hq
  have hd : (χ.conductor:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  apply (weight_norm a χ gauss).trans
  apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd) (by positivity : (0:ℝ) ≤ q.totient)).trans
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt hq.le]
  exact ratio



def PrimitiveTag (q : ℕ) :=
  Σ d : {d : ℕ // d ∣ q}, DirichletCharacter ℂ d.val

noncomputable def tag {q : ℕ} (χ : DirichletCharacter ℂ q) : PrimitiveTag q :=
  ⟨⟨χ.conductor, χ.conductor_dvd_level⟩, χ.primitiveCharacter⟩

theorem tag_injective (q : ℕ) : Function.Injective (tag (q := q)) := by
  intro χ ψ h
  have h' := congrArg (fun p : PrimitiveTag q => DirichletCharacter.changeLevel p.1.property p.2) h
  change DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter =
    DirichletCharacter.changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter at h'
  rw [χ.changeLevel_primitiveCharacter, ψ.changeLevel_primitiveCharacter] at h'
  exact h'



theorem changeLevel_zero_order {f q : ℕ} [NeZero f] [NeZero q] (h : f ∣ q)
    (χ : DirichletCharacter ℂ f) (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    (DirichletCharacter.LFunction (DirichletCharacter.changeLevel h χ) z = 0 ↔
      DirichletCharacter.LFunction χ z = 0) ∧
    analyticOrderNatAt (DirichletCharacter.LFunction (DirichletCharacter.changeLevel h χ)) z =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) z := by
  let F (w : ℂ) := ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod f) * (p : ℂ)^(-w))
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel h χ) =
      DirichletCharacter.LFunction χ * F := by
    funext w
    exact DirichletCharacter.LFunction_changeLevel h χ (s := w) (Or.inl hχ)
  have hF : F z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpow : ‖(p:ℂ)^(-z)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_neg_of_pos hz)
    have hprod := (mul_le_of_le_one_left (norm_nonneg ((p:ℂ)^(-z))) (χ.norm_le_one (p:ZMod f))).trans_lt hpow
    intro heq
    have hh := (sub_eq_zero.mp heq).symm
    rw [← norm_mul, hh, norm_one] at hprod
    exact (lt_irrefl _ hprod)
  have hFA : AnalyticAt ℂ F z := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hc : AnalyticAt ℂ (fun w : ℂ => (p:ℂ)^(-w)) z := by
      simp_rw [Complex.cpow_def_of_ne_zero hp₀]
      fun_prop
    exact analyticAt_const.sub (analyticAt_const.mul hc)
  rw [he]
  constructor
  · exact mul_eq_zero.trans (or_iff_left hF)
  · unfold analyticOrderNatAt
    rw [analyticOrderAt_mul ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z) hFA,
      hFA.analyticOrderAt_eq_zero.mpr hF, add_zero]



theorem pair_injective {q : ℕ} {P : Type*} (lower : {χ : DirichletCharacter ℂ q // χ ≠ 1} → P)
    (recoverTag : P → Option (PrimitiveTag q))
    (hTag : ∀ χ, recoverTag (lower χ) = some (tag χ.val)) :
    Function.Injective (fun p : {χ : DirichletCharacter ℂ q // χ ≠ 1} × ℂ =>
      (lower p.1, p.2)) := by
  intro p p' h
  have hχ := congrArg (fun u : P × ℂ => recoverTag u.1) h
  simp only [hTag] at hχ
  exact Prod.ext (Subtype.ext ((tag_injective q) (Option.some.inj hχ)))
    (congrArg (fun u : P × ℂ => u.2) h)


def recoverTag {q : ℕ} {P : Type*} (level : P → ℕ)
    (character : ∀ p, DirichletCharacter ℂ (level p)) (p : P) : Option (PrimitiveTag q) :=
  if h : level p ∣ q then some ⟨⟨level p,h⟩,character p⟩ else none



theorem sum_by_conductor {ι P : Type*} [DecidableEq P] {R : Type*} [AddCommMonoid R]
    {q : ℕ} (Z : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ Z, d i ∣ q)
    (hq : q ≠ 0) (primPair : ι ↪ P) (F : P → R) :
    (∑ i ∈ Z, F (primPair i)) =
      ∑ f ∈ q.divisors, ∑ p ∈ (Z.filter (fun i => d i = f)).map primPair, F p := by
  simp only [Finset.sum_map]
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun i hi => Nat.mem_divisors.mpr ⟨hd i hi, hq⟩) _



theorem mass_from_exact_conductor {ι P : Type*} [DecidableEq P]
    {q : ℕ} (Z : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ Z, d i ∣ q)
    (hq : q ≠ 0) (primPair : ι ↪ P) (mass : ι → ℝ) (primitiveMass : P → ℝ)
    (htransport : ∀ i ∈ Z, mass i = primitiveMass (primPair i))
    (D : ℝ)
    (hcount : ∀ f ∈ q.divisors,
      (∑ p ∈ (Z.filter (fun i => d i = f)).map primPair, primitiveMass p) ≤ D) :
    (∑ i ∈ Z, mass i) ≤ (q.divisors.card : ℝ)*D := by
  calc
    _ = ∑ i ∈ Z, primitiveMass (primPair i) := Finset.sum_congr rfl htransport
    _ = ∑ f ∈ q.divisors, ∑ p ∈ (Z.filter (fun i => d i = f)).map primPair, primitiveMass p :=
      sum_by_conductor Z d hd hq primPair primitiveMass
    _ ≤ ∑ _f ∈ q.divisors, D := Finset.sum_le_sum hcount
    _ = _ := by simp [nsmul_eq_mul]


def ExactDensity {P : Type*} (modulus : P → ℕ) (L : P → ℂ → ℂ)
    (multiplicity : P × ℂ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ T : ℝ, 1 ≤ T →
    ∀ R : Finset (P × ℂ), (∀ i ∈ R, modulus i.1 = f) →
    (∀ i ∈ R, |i.2.im| ≤ T) → ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 →
    (∀ i ∈ R, σ ≤ i.2.re ∧ i.2.re ≤ 1) → (∀ i ∈ R, L i.1 i.2 = 0) →
    (∑ i ∈ R, multiplicity i) ≤ C*((f:ℝ)*(T+1))^((12/5:ℝ)*(1-σ)+η)

theorem fixed_level_density {P : Type*} [DecidableEq P] (modulus : P → ℕ)
    (L : P → ℂ → ℂ) (multiplicity : P × ℂ → ℝ)
    (density : ExactDensity modulus L multiplicity) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q → ∀ (ι : Type), ∀ Z : Finset ι, ∀ primPair : ι ↪ P × ℂ,
      ∀ mass : ι → ℝ, (∀ i ∈ Z, mass i = multiplicity (primPair i)) →
      (∀ i ∈ Z, modulus (primPair i).1 ∣ q) →
      ∀ T : ℝ, 1 ≤ T → (∀ i ∈ Z, |(primPair i).2.im| ≤ T) →
      ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 → (∀ i ∈ Z, σ ≤ (primPair i).2.re ∧ (primPair i).2.re ≤ 1) →
      (∀ i ∈ Z, L (primPair i).1 (primPair i).2 = 0) →
      (∑ i ∈ Z, mass i) ≤ (q.divisors.card:ℝ)*C*((q:ℝ)*(T+1))^((12/5:ℝ)*(1-σ)+η) := by
  obtain ⟨C, hC, hcount⟩ := density η hη
  refine ⟨C, hC, ?_⟩
  intro q hq ι Z primPair mass hmass hdiv T hT him σ hσ hσ' hre hz
  let d : ι → ℕ := fun i => modulus (primPair i).1
  rw [mul_assoc]
  apply mass_from_exact_conductor Z d hdiv hq.ne' primPair mass multiplicity hmass
  intro f hf
  have hfd := (Nat.mem_divisors.mp hf).1
  have hfp : 1 ≤ f := Nat.pos_of_dvd_of_pos hfd hq
  have hfq : (f:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hfd
  have hT' : 0 ≤ T+1 := by linarith
  let R := (Z.filter (fun i => d i = f)).map primPair
  have hR : ∀ p ∈ R, modulus p.1 = f ∧ |p.2.im| ≤ T ∧
      (σ ≤ p.2.re ∧ p.2.re ≤ 1) ∧ L p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hiZ, hid⟩ := Finset.mem_filter.mp hi
    exact ⟨hid, him i hiZ, hre i hiZ, hz i hiZ⟩
  apply (hcount f hfp T hT R (fun i hi => (hR i hi).1) (fun i hi => (hR i hi).2.1)
    σ hσ hσ' (fun i hi => (hR i hi).2.2.1) (fun i hi => (hR i hi).2.2.2)).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right hfq hT') (by nlinarith)) hC.le



end ZeroDensityConductor

end


section

open scoped BigOperators

namespace ZeroDensityBlockSum

noncomputable def densityExponent (s : ℝ) : ℝ := min 1 ((12/5 : ℝ) * (1-s))



theorem combine_counts {s A M count : ℝ}
    (coarse : count ≤ M*A) (density : count ≤ M*A^((12/5:ℝ)*(1-s))) :
    count ≤ M*A^(densityExponent s) := by
  unfold densityExponent
  by_cases h : (1:ℝ) ≤ (12/5:ℝ)*(1-s)
  · simpa only [min_eq_left h, Real.rpow_one] using coarse
  · simpa only [min_eq_right (le_of_not_ge h)] using density



theorem density_height {q V T s η : ℝ} (hq : 1 ≤ q) (hV : 1 ≤ V)
    (hT : 1 ≤ T) (hTV : T ≤ 4*V) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    (q*(T+1))^((12/5:ℝ)*(1-s)+η) ≤
      125 * (q*V)^((12/5:ℝ)*(1-s)) * (q*V)^η := by
  let d : ℝ := (12/5:ℝ)*(1-s)
  have hp : 0 < q*V := by positivity
  have hd : 0 ≤ d+η := by dsimp [d]; linarith
  have hd' : d+η ≤ 3 := by dsimp [d]; linarith
  have hbase : q*(T+1) ≤ 5*(q*V) := by
    have h := mul_le_mul_of_nonneg_left (by linarith : T+1 ≤ 5*V) (show 0 ≤ q by linarith)
    nlinarith only [h]
  calc
    _ ≤ (5*(q*V))^(d+η) := Real.rpow_le_rpow (by positivity) hbase hd
    _ = (5:ℝ)^(d+η) * ((q*V)^d * (q*V)^η) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hp.le, Real.rpow_add hp]
    _ ≤ 125 * (q*V)^d * (q*V)^η := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5) hd'
      exact hpow.trans_eq (by norm_num : (5:ℝ)^(3:ℝ) = 125)

theorem conductor_power {N B s : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hBmax : B ≤ N^(5/12 : ℝ)) (hs : s ≤ 1) :
    N^s * B^(densityExponent s) ≤ N := by
  have hNpos : 0 < N := by linarith
  have hd : 0 ≤ densityExponent s := le_min zero_le_one (by nlinarith)
  have hde : (5/12 : ℝ)*densityExponent s ≤ 1-s := by
    have h := min_le_right (1:ℝ) ((12/5 : ℝ)*(1-s))
    unfold densityExponent
    linarith
  calc
    _ ≤ N^s * (N^(5/12 : ℝ))^(densityExponent s) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hBmax hd) (by positivity)
    _ = N^(s+(5/12 : ℝ)*densityExponent s) := by
      rw [← Real.rpow_mul hNpos.le, Real.rpow_add hNpos]
    _ ≤ N := by
      have hh : s+(5/12 : ℝ)*densityExponent s ≤ 1 := by linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hh

theorem tail_power {q U T d : ℝ} (hq : 0 < q) (hU : 0 < U) (hT : U ≤ T)
    (hd : d ≤ 1) : (q*T)^d/T ≤ (q*U)^d/U := by
  have ht : 0 < T := hU.trans_le hT
  calc
    _ = q^d * T^(d-1) := by
      rw [Real.mul_rpow hq.le ht.le, Real.rpow_sub ht, Real.rpow_one, mul_div_assoc]
    _ ≤ q^d * U^(d-1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hU hT (sub_nonpos.mpr hd)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hq.le hU.le, Real.rpow_sub hU, Real.rpow_one, mul_div_assoc]



theorem cell_bound {ι : Type*} (I : Finset ι)
    (mult : ι → ℕ) (g W : ι → ℂ) (re im : ι → ℝ)
    {N q U T X s Δ G M C : ℝ} (isLow : Bool)
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hT : U ≤ T) (hX : 1 ≤ X) (hXN : X ≤ N)
    (hB : q*U ≤ N^(5/12 : ℝ)) (hs : s ≤ 1) (hΔ : 0 ≤ Δ)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbox : ∀ i ∈ I, 0 ≤ re i ∧ s ≤ re i ∧ re i ≤ s+Δ ∧
      (if isLow then |im i| ≤ 4*U else 4*U < |im i| ∧ T ≤ |im i|))
    (hGauss : ∀ i ∈ I, ‖g i‖ ≤ G / Real.sqrt q)
    (hlow : ∀ i ∈ I, |im i| ≤ 4*U → ‖W i‖ ≤ C * X^(re i)/Real.sqrt U)
    (hhigh : ∀ i ∈ I, 4*U < |im i| → ‖W i‖ ≤ C * X^(re i)/|im i|)
    (hcount : (∑ i ∈ I, (mult i : ℝ)) ≤ M * (q*(if isLow then U else T))^(densityExponent s)) :
    ‖∑ i ∈ I, g i * ((mult i : ℂ)*W i)‖ ≤ G*C*M * N^(1+Δ)/Real.sqrt (q*U) := by
  have hn : 0 < N := by linarith
  have hqp : 0 < q := by linarith
  have hup : 0 < U := by linarith
  have htp := hup.trans_le hT
  have hqp' := Real.sqrt_pos.mpr hqp
  have hup' := Real.sqrt_pos.mpr hup
  have hp := conductor_power hN (one_le_mul_of_one_le_of_one_le hq hU) hB hs
  let V := if isLow then U else T
  let den := if isLow then Real.sqrt U else T
  have hden : 0 < den := by cases isLow <;> assumption
  have hnorm : ∀ i ∈ I, ‖W i‖ ≤ C * N^(s+Δ)/den := by
    intro i hi
    obtain ⟨hr, _, hre, him⟩ := hbox i hi
    have hpow : X^(re i) ≤ N^(s+Δ) :=
      (Real.rpow_le_rpow (by linarith) hXN hr).trans
        (Real.rpow_le_rpow_of_exponent_le hN hre)
    cases isLow
    · change 4*U < |im i| ∧ T ≤ |im i| at him
      change ‖W i‖ ≤ _ / T
      exact (hhigh i hi him.1).trans
        ((div_le_div_of_nonneg_left (by positivity) htp him.2).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) htp.le))
    · exact (hlow i hi him).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hup'.le)
  have hheights : (q*V)^(densityExponent s)/den ≤ (q*U)^(densityExponent s)/Real.sqrt U := by
    cases isLow
    · change (q*T)^(densityExponent s)/T ≤ _
      apply (tail_power hqp hup hT (min_le_left ..)).trans
      exact div_le_div_of_nonneg_left (by positivity) hup'
        (Real.sqrt_le_self_iff.mpr (Or.inr hU))
    · exact le_rfl
  have hcontrib : N^(s+Δ) * (q*U)^(densityExponent s) ≤ N^(1+Δ) := by
    rw [Real.rpow_add hn s Δ, Real.rpow_add hn 1 Δ, Real.rpow_one,
      mul_right_comm (N^s)]
    exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn.le Δ)
  calc
    _ ≤ ∑ i ∈ I, ‖g i * ((mult i : ℂ)*W i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, (G/Real.sqrt q * (C*N^(s+Δ)/den)) * (mult i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, Complex.norm_natCast, ← mul_assoc, mul_right_comm ‖g i‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hGauss i hi) (hnorm i hi) (norm_nonneg _) (by positivity)) (by positivity)
    _ = (G/Real.sqrt q * (C*N^(s+Δ)/den)) * (∑ i ∈ I, (mult i : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (G/Real.sqrt q * (C*N^(s+Δ)/den)) * (M*(q*V)^(densityExponent s)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (G*C*M / Real.sqrt q) * (N^(s+Δ) * ((q*V)^(densityExponent s)/den)) := by ring
    _ ≤ (G*C*M / Real.sqrt q) * (N^(s+Δ) * ((q*U)^(densityExponent s)/Real.sqrt U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hheights (by positivity)) (by positivity)
    _ = (G*C*M / Real.sqrt q) * ((N^(s+Δ)*(q*U)^(densityExponent s))/Real.sqrt U) := by ring
    _ ≤ (G*C*M / Real.sqrt q) * (N^(1+Δ)/Real.sqrt U) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcontrib hup'.le) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hqp.le]; ring



theorem sum_cells {κ ι : Type*} (J : Finset κ) (I : κ → Finset ι)
    (mult : ι → ℕ) (g W : ι → ℂ) {K : ℝ}
    (hcell : ∀ j ∈ J, ‖∑ i ∈ I j, g i * ((mult i : ℂ)*W i)‖ ≤ K) :
    ‖∑ j ∈ J, ∑ i ∈ I j, g i * ((mult i : ℂ)*W i)‖ ≤ (J.card : ℝ)*K := by
  calc
    _ ≤ ∑ j ∈ J, ‖∑ i ∈ I j, g i * ((mult i : ℂ)*W i)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, K := Finset.sum_le_sum hcell
    _ = _ := by simp [nsmul_eq_mul]


theorem block_bound {κ ι : Type*} [DecidableEq κ] (J : Finset κ) (Z : Finset ι)
    (bin : ι → κ) (hbin : ∀ i ∈ Z, bin i ∈ J)
    (mult : ι → ℕ) (g W : ι → ℂ) (re im : ι → ℝ)
    (T s : κ → ℝ) (low : κ → Bool)
    {N q U X Δ G M C : ℝ}
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hT : ∀ j ∈ J, U ≤ T j)
    (hX : 1 ≤ X) (hXN : X ≤ N) (hB : q*U ≤ N^(5/12 : ℝ))
    (hs : ∀ j ∈ J, s j ≤ 1) (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbox : ∀ i ∈ Z, 0 ≤ re i ∧ s (bin i) ≤ re i ∧ re i ≤ s (bin i)+Δ ∧
      (if low (bin i) then |im i| ≤ 4*U else 4*U < |im i| ∧ T (bin i) ≤ |im i|))
    (hGauss : ∀ i ∈ Z, ‖g i‖ ≤ G / Real.sqrt q)
    (hlow : ∀ i ∈ Z, |im i| ≤ 4*U → ‖W i‖ ≤ C * X^(re i)/Real.sqrt U)
    (hhigh : ∀ i ∈ Z, 4*U < |im i| → ‖W i‖ ≤ C * X^(re i)/|im i|)
    (hcount : ∀ j ∈ J, (∑ i ∈ Z.filter (fun i => bin i = j), (mult i : ℝ)) ≤
      M * (q*(if low j then U else T j))^(densityExponent (s j))) :
    ‖∑ i ∈ Z, g i * ((mult i : ℂ)*W i)‖ ≤ (J.card:ℝ)*(G*C*M*N^(1+Δ)/Real.sqrt (q*U)) := by
  rw [← Finset.sum_fiberwise_of_maps_to hbin (fun i => g i * ((mult i : ℂ)*W i))]
  apply sum_cells J (fun j => Z.filter (fun i => bin i = j))
  intro j hj
  apply cell_bound _ mult g W re im (low j) hN hq hU (hT j hj) hX hXN hB
    (hs j hj) hΔ hG hM hC
  · intro i hi
    obtain ⟨hz, hb⟩ := Finset.mem_filter.mp hi
    simpa only [hb] using hbox i hz
  · exact fun i hi => hGauss i (Finset.mem_filter.mp hi).1
  · exact fun i hi => hlow i (Finset.mem_filter.mp hi).1
  · exact fun i hi => hhigh i (Finset.mem_filter.mp hi).1
  · exact hcount j hj

end ZeroDensityBlockSum

end


section

open scoped BigOperators

namespace NonprincipalHeightBins


theorem coarse {χ : Type*} [Fintype χ] (Z : Finset (χ × ℂ))
    (mass : χ → ℂ → ℝ) {q T K : ℝ} (hq : (Fintype.card χ : ℝ) ≤ q)
    (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hZ : ∀ i ∈ Z, |i.2.im| ≤ T)
    (hRe : ∀ i ∈ Z, 1/2 ≤ i.2.re ∧ i.2.re ≤ 2)
    (slice : ∀ (c : χ) (t : ℤ), |(t:ℝ)| ≤ T+1 → ∀ S : Finset ℂ,
      (∀ z ∈ S, 1/2 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im-(t:ℝ)| ≤ 1) → (∑ z ∈ S, mass c z) ≤ K) :
    (∑ i ∈ Z, mass i.1 i.2) ≤ 5*q*T*K := by
  classical
  let A := ⌈T⌉
  let J : Finset ℤ := Finset.Icc (-A) A
  let bin : χ × ℂ → χ × ℤ := fun i => (i.1, ⌊i.2.im⌋)
  have hA : (A:ℝ) ≤ T+1 := (Int.ceil_lt_add_one T).le
  have hAp : (0:ℤ) ≤ A := Int.ceil_nonneg (by linarith)
  have hbin : ∀ i ∈ Z, bin i ∈ Finset.univ.product J := by
    intro i hi
    have ha := abs_le.mp (hZ i hi)
    have hle := Int.le_ceil T
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact (Int.floor_le_floor (ha.2.trans hle)).trans (Int.floor_intCast A).le
  have hcard : (J.card : ℝ) ≤ 5*T := by
    have h := Int.card_Icc_of_le (a := -A) (b := A) (by omega)
    have h' : (J.card : ℝ) = (A:ℝ) + 1 - (-A:ℤ) := by exact_mod_cast h
    rw [h']
    push_cast
    linarith
  have hcell : ∀ j ∈ Finset.univ.product J,
      (∑ i ∈ Z.filter (fun i => bin i = j), mass i.1 i.2) ≤ K := by
    intro j hj
    let S := Z.filter (fun i => bin i = j)
    have htj : |(j.2:ℝ)| ≤ T+1 := by
      have hh := Finset.mem_Icc.mp (Finset.mem_product.mp hj).2
      have hleft : -(A:ℝ) ≤ (j.2:ℝ) := by exact_mod_cast hh.1
      have hright : (j.2:ℝ) ≤ (A:ℝ) := by exact_mod_cast hh.2
      exact (abs_le.mpr ⟨hleft, hright⟩).trans hA
    have hm (i : χ × ℂ) (hi : i ∈ S) : i.1 = j.1 ∧ ⌊i.2.im⌋ = j.2 := by
      have he := (Finset.mem_filter.mp hi).2
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    rw [Finset.sum_congr rfl (fun i hi => show mass i.1 i.2 = mass j.1 i.2 by rw [(hm i hi).1])]
    change (∑ i ∈ S, mass j.1 i.2) ≤ K
    have hinj : Set.InjOn (Prod.snd : χ × ℂ → ℂ) S :=
      fun i hi k hk h => Prod.ext ((hm i hi).1.trans (hm k hk).1.symm) h
    rw [← Finset.sum_image (f := mass j.1) hinj]
    apply slice j.1 j.2 htj
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hr := hRe i (Finset.mem_filter.mp hi).1
    refine ⟨hr.1, hr.2, ?_⟩
    have hf := Int.floor_le i.2.im
    have hfl := Int.lt_floor_add_one i.2.im
    rw [(hm i hi).2] at hf hfl
    rw [abs_of_nonneg (sub_nonneg.mpr hf)]
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hbin (fun i => mass i.1 i.2)]
  calc
    _ ≤ ∑ _j ∈ Finset.univ.product J, K := Finset.sum_le_sum hcell
    _ = ((Fintype.card χ : ℝ)*(J.card:ℝ))*K := by
      simp [Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ _ := by
      have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq
      apply mul_le_mul_of_nonneg_right _ hK
      calc
        _ ≤ q*(5*T) := mul_le_mul hq hcard (Nat.cast_nonneg _) hq0
        _ = 5*q*T := by ring



noncomputable def heightBin (U t : ℝ) : ℕ :=
  if |t| ≤ 4*U then 0 else Nat.log 2 ⌊|t|⌋₊ + 1

noncomputable def heightScale (U : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then U else (2:ℝ)^(j-1)

theorem heightBin_spec {U t : ℝ} (hU : 1 ≤ U) :
    let j := heightBin U t
    let V := heightScale U j
    U ≤ V ∧ (if j = 0 then |t| ≤ 4*U else 4*U < |t| ∧ V ≤ |t| ∧ |t| ≤ 4*V) := by
  by_cases ht : |t| ≤ 4*U
  · simp [heightBin, heightScale, ht]
  have hta := lt_of_not_ge ht
  have hF : 1 ≤ ⌊|t|⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hle := Nat.pow_log_le_self 2 (show ⌊|t|⌋₊ ≠ 0 by omega)
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) ⌊|t|⌋₊
  have htlo : (2:ℝ)^(Nat.log 2 ⌊|t|⌋₊) ≤ |t| :=
    (by exact_mod_cast hle : (2:ℝ)^(Nat.log 2 ⌊|t|⌋₊) ≤ (⌊|t|⌋₊:ℕ)).trans
      (Nat.floor_le (abs_nonneg _))
  have hthi : |t| < (2:ℝ)^(Nat.log 2 ⌊|t|⌋₊ + 1) := by
    exact_mod_cast (Nat.lt_of_floor_lt hlt)
  rw [pow_succ] at hthi
  simp only [heightBin, ht, ite_false, heightScale, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  exact ⟨by linarith, hta, htlo, by linarith⟩



noncomputable def realBin (δ r : ℝ) : ℕ := ⌊(r-1/2)/δ⌋₊

noncomputable def realBase (δ : ℝ) (k : ℕ) : ℝ := 1/2 + δ*(k:ℝ)

theorem realBin_spec {δ r : ℝ} (hδ : 0 < δ) (hr : 1/2 ≤ r) (hr' : r ≤ 1) :
    let s := realBase δ (realBin δ r)
    1/2 ≤ s ∧ s ≤ r ∧ r ≤ s+δ ∧ s ≤ 1 := by
  have h := Nat.floor_le (show 0 ≤ (r-1/2)/δ by positivity)
  have h' := Nat.lt_floor_add_one ((r-1/2)/δ)
  have lo := (le_div_iff₀ hδ).mp h
  have hi := (div_lt_iff₀ hδ).mp h'
  dsimp [realBase, realBin]
  exact ⟨by linarith [mul_nonneg hδ.le (Nat.cast_nonneg (⌊(r-1/2)/δ⌋₊))],
    by linarith, by nlinarith, by linarith⟩

theorem bin_card {ι : Type*} (Z : Finset ι) (re im : ι → ℝ) {δ U H : ℝ}
    (hδ : 0 < δ) (hH : 1 ≤ H)
    (hZ : ∀ i ∈ Z, re i ≤ 1 ∧ |im i| ≤ H) :
    (((Z.image (fun i => (realBin δ (re i), heightBin U (im i)))).card:ℕ):ℝ) ≤
      (⌊(1/2:ℝ)/δ⌋₊+1:ℕ) * (Real.log H/Real.log 2+2) := by
  let J := Z.image (fun i => (realBin δ (re i), heightBin U (im i)))
  let R := ⌊(1/2:ℝ)/δ⌋₊+1
  let T := Nat.log 2 ⌊H⌋₊+2
  have hsub : J ⊆ (Finset.range R).product (Finset.range T) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith [(hZ i hi).1]
    · unfold heightBin
      split_ifs
      · unfold T; omega
      · have h := Nat.log_mono_right (b := 2) (Nat.floor_mono (hZ i hi).2)
        unfold T
        omega
  have hnat : J.card ≤ R*T := (Finset.card_le_card hsub).trans_eq (by simp)
  have hf' : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH)
  have hf : ⌊H⌋₊ ≠ 0 := by omega
  have hp : (2:ℝ)^(Nat.log 2 ⌊H⌋₊) ≤ H :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hf : (2:ℝ)^(Nat.log 2 ⌊H⌋₊) ≤ (⌊H⌋₊:ℕ)).trans
      (Nat.floor_le (by linarith))
  have hh := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hh
  have hl : (Nat.log 2 ⌊H⌋₊:ℝ) ≤ Real.log H / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hh
  apply (show (J.card:ℝ) ≤ (R:ℝ)*T by exact_mod_cast hnat).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
  unfold T
  push_cast
  linarith

end NonprincipalHeightBins

end


section

open Filter
open scoped BigOperators

namespace DyadicCorrectionAssembly

noncomputable def U (γ X : ℝ) : ℝ := max 1 (|γ| * X)



theorem raise_window {X N γ s : ℝ} (hX : 1 ≤ X) (hXN : X ≤ N) (hs : 1/2 ≤ s) :
    X^s ≤ (Real.sqrt (U γ X)/Real.sqrt (U γ N))*N^s := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hNp : 0 < N := hXp.trans_le hXN
  have hUX : 1 ≤ U γ X := le_max_left ..
  have hUN : 1 ≤ U γ N := le_max_left ..
  have hcross : U γ N * X ≤ U γ X * N := by
    change max 1 (|γ| * N) * X ≤ U γ X * N
    rw [max_mul_of_nonneg _ _ hXp.le]
    refine max_le ?_ ?_
    · simpa only [one_mul] using hXN.trans (le_mul_of_one_le_left hNp.le hUX)
    · calc
        _ = (|γ| * X)*N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hNp.le
  have hrad : Real.sqrt X ≤ Real.sqrt (U γ X)/Real.sqrt (U γ N)*Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hcross
    rw [Real.sqrt_mul (zero_le_one.trans hUN), Real.sqrt_mul (zero_le_one.trans hUX)] at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hUN))).2 (by simpa only [mul_comm] using h)
  have hpow := Real.rpow_le_rpow hXp.le hXN (show 0 ≤ s-1/2 by linarith)
  have hsplit (x : ℝ) (hx : 0 < x) : x^s = x^(s-1/2:ℝ)*Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ = _ := hsplit X hXp
    _ ≤ N^(s-1/2:ℝ)*(Real.sqrt (U γ X)/Real.sqrt (U γ N)*Real.sqrt N) :=
      mul_le_mul hpow hrad (Real.sqrt_nonneg _) (Real.rpow_nonneg hNp.le _)
    _ = _ := by rw [hsplit N hNp]; ring

theorem between_conductors {q N β : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N) :
    let b := max q (q*N*|β|)
    b ≤ q*U (2*Real.pi*β) N ∧ q*U (2*Real.pi*β) N ≤ 8*b := by
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have he : |2*Real.pi*β| = 2*Real.pi*|β| := by rw [abs_mul,abs_of_nonneg hπ]
  have hlarge : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hsmall : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  dsimp [U]
  rw [mul_max_of_nonneg _ _ hq, mul_one, he]
  constructor
  · apply max_le_max le_rfl
    calc
      q*N*|β| ≤ (2*Real.pi)*(q*N*|β|) := le_mul_of_one_le_left (by positivity) hlarge
      _ = _ := by ring
  · apply max_le
    · exact (le_max_left q (q*N*|β|)).trans (le_mul_of_one_le_left
        (hq.trans (le_max_left ..)) (by norm_num))
    · calc
        _ = (2*Real.pi)*(q*N*|β|) := by ring
        _ ≤ 8*(q*N*|β|) := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)

theorem pad_conductor {N b v : ℝ} (hN : 0 ≤ N)
    (hb : b ≤ N^(5/12:ℝ)) (hv : v ≤ 8*b) : v ≤ (256*N)^(5/12:ℝ) := by
  have hconst : (8:ℝ) ≤ (256:ℝ)^(5/12:ℝ) := by
    have h₀ : (8:ℝ) = (256:ℝ)^(3/8:ℝ) := by
      rw [show (256:ℝ) = (2:ℝ)^(8:ℝ) by norm_num [Real.rpow_ofNat]]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [Real.rpow_ofNat]
    rw [h₀]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 256) hN]
  exact (hv.trans (mul_le_mul_of_nonneg_left hb (by norm_num))).trans
    (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hN _))



theorem normalized_block {κ ι : Type*} [DecidableEq κ]
    (J : Finset κ) (Z : Finset ι) (bin : ι → κ) (hbin : ∀ i ∈ Z, bin i ∈ J)
    (mult : ι → ℕ) (g W : ι → ℂ) (re im : ι → ℝ) (T s : κ → ℝ) (low : κ → Bool)
    {N q X β Δ G M C : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hX : 1 ≤ X) (hXN : X ≤ N)
    (hb : max q (q*N*|β|) ≤ N^(5/12:ℝ))
    (hT : ∀ j ∈ J, U (2*Real.pi*β) X ≤ T j)
    (hs : ∀ j ∈ J, s j ≤ 1) (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbox : ∀ i ∈ Z, 1/2 ≤ re i ∧ s (bin i) ≤ re i ∧ re i ≤ s (bin i)+Δ ∧
      (if low (bin i) then |im i| ≤ 4*U (2*Real.pi*β) X else
        4*U (2*Real.pi*β) X < |im i| ∧ T (bin i) ≤ |im i|))
    (hGauss : ∀ i ∈ Z, ‖g i‖ ≤ G / Real.sqrt q)
    (hlow : ∀ i ∈ Z, |im i| ≤ 4*U (2*Real.pi*β) X →
      ‖W i‖ ≤ C*X^(re i)/Real.sqrt (U (2*Real.pi*β) X))
    (hhigh : ∀ i ∈ Z, 4*U (2*Real.pi*β) X < |im i| → ‖W i‖ ≤ C*X^(re i)/|im i|)
    (hcount : ∀ j ∈ J, (∑ i ∈ Z.filter (fun i => bin i = j), (mult i : ℝ)) ≤
      M * (q*(if low j then U (2*Real.pi*β) X else T j))^(ZeroDensityBlockSum.densityExponent (s j))) :
    ‖∑ i ∈ Z, g i * ((mult i : ℂ)*W i)‖ ≤
      (J.card:ℝ)*(65536*G*C*M*N^(1+Δ)/Real.sqrt (max q (q*N*|β|))) := by
  let UX := U (2*Real.pi*β) X
  let UN := U (2*Real.pi*β) N
  let R := Real.sqrt UX / Real.sqrt UN
  let b := max q (q*N*|β|)
  have hN0 := zero_le_one.trans hN
  have hq0 := zero_le_one.trans hq
  have hUX : 1 ≤ UX := le_max_left ..
  have hUN : 1 ≤ UN := le_max_left ..
  have hUXp : 0 < Real.sqrt UX := Real.sqrt_pos.2 (zero_lt_one.trans_le hUX)
  have hUNp : 0 < Real.sqrt UN := Real.sqrt_pos.2 (zero_lt_one.trans_le hUN)
  have hR : 0 ≤ R := div_nonneg hUXp.le hUNp.le
  have hUXN : UX ≤ UN := max_le_max le_rfl (mul_le_mul_of_nonneg_left hXN (abs_nonneg _))
  have ⟨hbglob,hglob⟩ := between_conductors hq0 hN0 (β := β)
  have hpad : q*UX ≤ (256*N)^(5/12:ℝ) :=
    (mul_le_mul_of_nonneg_left hUXN hq0).trans (pad_conductor hN0 hb hglob)
  have hpadN : N ≤ 256*N := le_mul_of_one_le_left hN0 (by norm_num)
  have hw (i : ι) (hi : i ∈ Z) : C*X^(re i) ≤ (C*R)*N^(re i) :=
    (mul_le_mul_of_nonneg_left (raise_window hX hXN (hbox i hi).1) hC).trans_eq (by
      change C*(R*N^(re i)) = _
      ring)
  have hsum := ZeroDensityBlockSum.block_bound J Z bin hbin mult g W re im T s low
    (N := 256*N) (X := N) (U := UX) (C := C*R)
    (hN.trans hpadN) hq hUX hT hN hpadN hpad hs hΔ hG hM (mul_nonneg hC hR)
    (fun i hi => ⟨by linarith only [(hbox i hi).1], (hbox i hi).2⟩) hGauss
    (fun i hi ht => (hlow i hi ht).trans (div_le_div_of_nonneg_right (hw i hi) hUXp.le))
    (fun i hi ht => (hhigh i hi ht).trans (div_le_div_of_nonneg_right (hw i hi) (abs_nonneg _)))
    hcount
  have hpow : (256*N)^(1+Δ) ≤ 65536*N^(1+Δ) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 256) hN0]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0 _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 256)
      (by linarith : 1+Δ ≤ 2)).trans_eq (by norm_num [Real.rpow_ofNat])
  have hnum : 0 ≤ 65536*G*C*M*N^(1+Δ) := by positivity
  have hbpos : 0 < b := (zero_lt_one.trans_le hq).trans_le (le_max_left ..)
  calc
    _ ≤ _ := hsum
    _ = (J.card:ℝ)*(G*C*M*(256*N)^(1+Δ)/Real.sqrt (q*UN)) := by
      rw [Real.sqrt_mul hq0, Real.sqrt_mul hq0]
      dsimp only [R]
      field_simp [hUXp.ne',hUNp.ne',(Real.sqrt_pos.2 (zero_lt_one.trans_le hq)).ne']
    _ ≤ (J.card:ℝ)*(65536*G*C*M*N^(1+Δ)/Real.sqrt (q*UN)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc
        _ ≤ G*C*M*(65536*N^(1+Δ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hnum (Real.sqrt_pos.2 hbpos) (Real.sqrt_le_sqrt hbglob))
      (Nat.cast_nonneg _)

theorem absorb_prefix_log {δ : ℝ} (hδ : 0 < δ) : ∃ T : ℕ, ∀ n ≥ T,
    3*(1+Real.log (2*(n:ℝ))) ≤ 9*(n:ℝ)^δ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := ((isLittleO_log_rpow_atTop hδ).comp_tendsto ht).bound (by norm_num : (0:ℝ) < 1)
  have hone : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1
  apply eventually_atTop.mp
  filter_upwards [hl,hone,eventually_ge_atTop (1:ℕ)] with n hl hone hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hl' : Real.log (n:ℝ) ≤ (n:ℝ)^δ := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (Real.rpow_nonneg hpos.le δ),one_mul] using hl
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne']
  linarith only [hl',hone,Real.log_two_lt_d9]

end DyadicCorrectionAssembly

end


section

namespace WindowModesSmallOrdinate

open Set
open scoped Interval

noncomputable def kernel (σ γ β x : ℝ) : ℂ :=
  ((x^(σ-1):ℝ):ℂ) * Complex.exp (((β*x+γ*Real.log x:ℝ):ℂ)*Complex.I)

def PerOrdinate : Prop :=
  ∀ (X a b σ γ β : ℝ), 0 < X → X ≤ a → a ≤ b → b ≤ 2*X → 0 ≤ σ → σ ≤ 1 →
    let K := ∫ x in a..b, kernel σ γ β x
    ‖K‖ ≤ X^σ ∧
    (γ ≠ 0 → ‖K‖ ≤ X^σ * ((3+5*Real.pi)/Real.sqrt |γ|)) ∧
    ∀ H : ℝ, 0 < H → (∀ x ∈ Set.Icc a b, H ≤ |β*x+γ|) → ‖K‖ ≤ 5*b^σ/H

noncomputable def constant : ℝ := 20 + 2*(3+5*Real.pi)

theorem sharp_window (per : PerOrdinate) {X a b σ γ β : ℝ}
    (hX : 0 < X) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    let U := max 1 (|β| * X)
    let K := ∫ x in a..b, kernel σ γ β x
    (|γ| ≤ 4*U → ‖K‖ ≤ constant * X^σ / Real.sqrt U) ∧
    (4*U < |γ| → ‖K‖ ≤ 20*X^σ/|γ|) := by
  intro U K
  obtain ⟨triv, curv, sep⟩ := per X a b σ γ β hX ha hab hb hσ hσ'
  have hU : 1 ≤ U := le_max_left _ _
  have hβ : |β| * X ≤ U := le_max_right _ _
  have hUpos : 0 < U := by linarith
  have hsqrt : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUpos
  have hpow := Real.rpow_nonneg hX.le σ
  have hbpow : b^σ ≤ 2*X^σ := calc
    _ ≤ (2*X)^σ := Real.rpow_le_rpow (hX.le.trans (ha.trans hab)) hb hσ
    _ = (2:ℝ)^σ * X^σ := Real.mul_rpow (by norm_num) hX.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hσ') hpow
  have hc : 0 ≤ 3+5*Real.pi := by linarith [Real.pi_pos]
  constructor
  · intro _
    by_cases hsmall : |β| * X ≤ 1
    · have hu : U = 1 := max_eq_left hsmall
      rw [hu, Real.sqrt_one, div_one]
      exact triv.trans (by unfold constant; nlinarith [mul_nonneg hc hpow])
    by_cases hg : U/2 ≤ |γ|
    · have hgpos : 0 < |γ| := by linarith
      have hs : Real.sqrt U ≤ 2 * Real.sqrt |γ| := by
        have h := Real.sqrt_le_sqrt (show U ≤ 4 * |γ| by linarith)
        have hfour : Real.sqrt 4 = 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), hfour] at h
      have hcdiv : (3+5*Real.pi)/Real.sqrt |γ| ≤ (2*(3+5*Real.pi))/Real.sqrt U := by
        apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hgpos) hsqrt).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hs hc]
      calc
        ‖K‖ ≤ X^σ * ((3+5*Real.pi)/Real.sqrt |γ|) := curv (abs_pos.mp hgpos)
        _ ≤ X^σ * ((2*(3+5*Real.pi))/Real.sqrt U) := mul_le_mul_of_nonneg_left hcdiv hpow
        _ ≤ _ := by
          rw [← mul_div_assoc, mul_comm (X^σ)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold constant; linarith) hpow) hsqrt.le
    · have hu : U = |β| * X := max_eq_right (le_of_not_ge hsmall)
      have hsep : ∀ x ∈ Set.Icc a b, U/2 ≤ |β*x+γ| := by
        intro x hx
        have hx' := ha.trans hx.1
        have h := abs_add_le (β*x+γ) (-γ)
        rw [show β*x+γ+ -γ = β*x by ring, abs_neg, abs_mul,
          abs_of_nonneg (hX.le.trans hx')] at h
        have hl := mul_le_mul_of_nonneg_left hx' (abs_nonneg β)
        linarith only [h, hl, hu, lt_of_not_ge hg]
      have hs : Real.sqrt U ≤ U := Real.sqrt_le_self_iff.mpr (Or.inr hU)
      calc
        ‖K‖ ≤ 5*b^σ/(U/2) := sep _ (by positivity) hsep
        _ ≤ 20*X^σ/U := by
          rw [div_div_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hUpos.le
          nlinarith only [hbpow]
        _ ≤ 20*X^σ/Real.sqrt U :=
          div_le_div_of_nonneg_left (by positivity) hsqrt hs
        _ ≤ _ := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by unfold constant; linarith) hpow) hsqrt.le
  · intro hg
    have hgpos : 0 < |γ| := by linarith
    have hsep : ∀ x ∈ Set.Icc a b, |γ|/2 ≤ |β*x+γ| := by
      intro x hx
      have h := abs_add_le (β*x+γ) (-(β*x))
      rw [show β*x+γ+ -(β*x) = γ by ring, abs_neg, abs_mul,
        abs_of_nonneg (hX.le.trans (ha.trans hx.1))] at h
      have hu := mul_le_mul_of_nonneg_left (hx.2.trans hb) (abs_nonneg β)
      linarith only [h, hu, hβ, hg]
    calc
      ‖K‖ ≤ 5*b^σ/(|γ|/2) := sep _ (by positivity) hsep
      _ ≤ _ := by
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hbpow]) hgpos.le

def NormTransformLe (density : ℝ → ℂ → ℝ → ℂ)
    (transform : ℝ → ℝ → ℝ → ℂ → ℂ) : Prop :=
  ∀ {X a b D : ℝ}, 0 < X → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X → ∀ (β : ℝ) (s : ℂ),
    (∀ l r : ℝ, X ≤ l → l ≤ r → r ≤ 2*X → ‖∫ x in l..r, density β s x‖ ≤ D) →
    ‖transform a b β s‖ ≤ D

def NormWindowModes (transform : ℝ → ℝ → ℝ → ℂ → ℂ) : Prop :=
  ∀ {X a b : ℝ}, 0 < X → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
    ∀ (β : ℝ) (s : ℂ), 0 ≤ s.re → s.re ≤ 1 →
    ‖transform a b β s‖ ≤ X^s.re ∧
    (s.im ≠ 0 → ‖transform a b β s‖ ≤ X^s.re*((3+5*Real.pi)/Real.sqrt |s.im|)) ∧
    (0 < |s.im| → 4*|β| * X ≤ |s.im| → ‖transform a b β s‖ ≤ 20*X^s.re/|s.im|)

theorem tapered_window (density : ℝ → ℂ → ℝ → ℂ)
    (transform : ℝ → ℝ → ℝ → ℂ → ℂ) (per : PerOrdinate)
    (transfer : NormTransformLe density transform) (modes : NormWindowModes transform)
    (density_eq : ∀ {x : ℝ}, 0 < x → ∀ (β : ℝ) (s : ℂ),
      density β s x = kernel s.re s.im β x)
    {X a b β : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (s : ℂ) (hσ : 0 ≤ s.re) (hσ' : s.re ≤ 1) :
    let U := max 1 (|β| * X)
    (|s.im| ≤ 4*U → ‖transform a b β s‖ ≤ constant * X^s.re / Real.sqrt U) ∧
    (4*U < |s.im| → ‖transform a b β s‖ ≤ 20*X^s.re/|s.im|) := by
  intro U
  constructor
  · intro hg
    apply transfer hX ha hab hb β s
    intro l r hl hlr hr
    have he := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
      (a := l) (b := r) (f := density β s) (g := kernel s.re s.im β)
      (fun x hx => density_eq ((hX.trans_le hl).trans_le (((uIcc_of_le hlr) ▸ hx).1)) β s)
    rw [he]
    exact (sharp_window per hX hl hlr hr hσ hσ').1 hg
  · intro hg
    have hU : 1 ≤ U := le_max_left _ _
    have hβ : |β| * X ≤ U := le_max_right _ _
    exact (modes hX ha hab hb β s hσ hσ').2.2 (by linarith) (by linarith)



end WindowModesSmallOrdinate

end


section

namespace WindowModesSmallOrdinate

open scoped Interval

theorem official_sharp_window {X a b σ γ β : ℝ}
    (hX : 0 < X) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    let U := max 1 (|β| * X)
    let K := ∫ x in a..b, kernel σ γ β x
    (|γ| ≤ 4*U → ‖K‖ ≤ constant * X^σ / Real.sqrt U) ∧
    (4*U < |γ| → ‖K‖ ≤ 20*X^σ/|γ|) :=
  sharp_window GoldbachOscillation.per_ordinate hX ha hab hb hσ hσ'

theorem official_tapered_window {X a b β : ℝ}
    (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (s : ℂ) (hσ : 0 ≤ s.re) (hσ' : s.re ≤ 1) :
    let U := max 1 (|β| * X)
    (|s.im| ≤ 4*U →
      ‖GoldbachTwistedMellin.transform a b β s‖ ≤ constant * X^s.re / Real.sqrt U) ∧
    (4*U < |s.im| →
      ‖GoldbachTwistedMellin.transform a b β s‖ ≤ 20*X^s.re/|s.im|) :=
  tapered_window GoldbachTwistedMellin.density GoldbachTwistedMellin.transform
    GoldbachOscillation.per_ordinate GoldbachTwistedMellin.norm_transform_le
    GoldbachTwistedMellin.norm_window_modes GoldbachTwistedMellin.density_eq
    hX ha hab hb s hσ hσ'

end WindowModesSmallOrdinate

end


section

open OAI.Ostmann
open scoped BigOperators

namespace NonprincipalDensity

abbrev Labels (q : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ ≠ 1} × ℂ



theorem conductor_density {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Z : Finset (Labels q))
      (T σ : ℝ), 1 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      (∀ i ∈ Z, |i.2.im| ≤ T ∧ σ ≤ i.2.re ∧ i.2.re ≤ 1 ∧
        Goldbach.regularizedL i.1.val i.2 = 0) →
      (∑ i ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℝ)) ≤
        (q.divisors.card:ℝ)*C*((q:ℝ)*(T+1))^((12/5:ℝ)*(1-σ)+η) := by
  classical
  obtain ⟨C, hC, hbound⟩ := ZeroDensityConductor.fixed_level_density
    PrimitiveComplexCharacter.modulus PrimitiveComplexCharacter.L d7.multiplicity vW.ate hη
  refine ⟨C, hC, ?_⟩
  intro q _ Z T σ hT hσ hσ' hZ
  let lower : {χ : DirichletCharacter ℂ q // χ ≠ 1} → PrimitiveComplexCharacter :=
    fun χ => aZ.Wa χ.val χ.property
  let reconstruct := ZeroDensityConductor.recoverTag (q := q)
    PrimitiveComplexCharacter.modulus PrimitiveComplexCharacter.character
  have htag (χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}) :
      reconstruct (lower χ) = some (ZeroDensityConductor.tag χ.val) := by
    simp only [reconstruct, lower, ZeroDensityConductor.recoverTag, aZ.Wa,
      dite_eq_left χ.val.conductor_dvd_level, ZeroDensityConductor.tag]
  let e : Labels q ↪ PrimitiveComplexCharacter × ℂ :=
    ⟨fun i => (lower i.1, i.2), ZeroDensityConductor.pair_injective lower reconstruct htag⟩
  have transfer (i : Labels q) (hi : i ∈ Z) :
      PrimitiveComplexCharacter.L (e i).1 (e i).2 = 0 ∧
      (analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℝ) = d7.multiplicity (e i) := by
    let χ := i.1.val
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hz : 0 < i.2.re := by linarith [(hZ i hi).2.1]
    have ht := ZeroDensityConductor.changeLevel_zero_order χ.conductor_dvd_level
      χ.primitiveCharacter (aZ.agh χ i.1.property) hz
    rw [χ.changeLevel_primitiveCharacter] at ht
    have hreg : Goldbach.regularizedL χ = DirichletCharacter.LFunction χ := by
      simp [Goldbach.regularizedL, show χ ≠ 1 from i.1.property]
    have hzχ : DirichletCharacter.LFunction χ i.2 = 0 := by
      rw [← hreg]
      exact (hZ i hi).2.2.2
    refine ⟨ht.1.mp hzχ, ?_⟩
    change (analyticOrderNatAt (Goldbach.regularizedL χ) i.2 : ℝ) =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) i.2 : ℝ)
    rw [hreg, ht.2]
  exact hbound q (NeZero.pos q) (Labels q) Z e _ (fun i hi => (transfer i hi).2)
    (fun i _ => i.1.val.conductor_dvd_level) T hT (fun i hi => (hZ i hi).1)
    σ hσ hσ' (fun i hi => ⟨(hZ i hi).2.1, (hZ i hi).2.2.1⟩) (fun i hi => (transfer i hi).1)



theorem normalized_bin_count {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Z : Finset (Labels q)) (V T σ M : ℝ),
      1 ≤ V → 1 ≤ T → T ≤ 4*V → 1/2 ≤ σ → σ ≤ 1 →
      (∀ i ∈ Z, |i.2.im| ≤ T ∧ σ ≤ i.2.re ∧ i.2.re ≤ 1 ∧
        Goldbach.regularizedL i.1.val i.2 = 0) →
      (∑ i ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℝ)) ≤ M*((q:ℝ)*V) →
      125 * (q.divisors.card:ℝ) * C * ((q:ℝ)*V)^η ≤ M →
      (∑ i ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℝ)) ≤
        M*((q:ℝ)*V)^(ZeroDensityBlockSum.densityExponent σ) := by
  obtain ⟨C, hC, hbound⟩ := conductor_density hη
  refine ⟨C, hC, ?_⟩
  intro q _ Z V T σ M hV hT hTV hσ hσ' hZ hcoarse hM
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  apply ZeroDensityBlockSum.combine_counts hcoarse
  have hD := hbound q Z T σ hT hσ hσ' hZ
  have hscale := ZeroDensityBlockSum.density_height hq hV hT hTV hσ hσ' hη.le hη'
  apply hD.trans
  calc
    _ ≤ (q.divisors.card:ℝ)*C*(125*((q:ℝ)*V)^((12/5:ℝ)*(1-σ))*((q:ℝ)*V)^η) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (125 * (q.divisors.card:ℝ) * C * ((q:ℝ)*V)^η) * ((q:ℝ)*V)^((12/5:ℝ)*(1-σ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)

end NonprincipalDensity

end


section

namespace NonprincipalBlockLoss

theorem budget {N q V S D τ Dτ η : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hV : 1 ≤ V)
    (hA : q*V ≤ N^10) (hS : 0 ≤ S) (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hDτ : 0 ≤ Dτ)
    (hη : 0 < η) (htau : τ ≤ Dτ*N^η) :
    ∃ M : ℝ, 0 ≤ M ∧
      20*S*Real.log (2*q*(3+4*V)) ≤ M ∧
      125*τ*D*(q*V)^η ≤ M ∧
      M = (20*S*(Real.log 14+10/η)+125*Dτ*D)*N^(11*η) := by
  have hn : 0 < N := by linarith
  have hqv : 0 < q*V := by positivity
  have hnη : 1 ≤ N^η := Real.one_le_rpow hN hη.le
  have hp : N^η ≤ N^(11*η) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hlog : Real.log N ≤ N^η / η := Real.log_le_rpow_div hn.le hη
  have hlogA : Real.log (2*q*(3+4*V)) ≤ Real.log 14+10*Real.log N := by
    have hbase : 2*q*(3+4*V) ≤ 14*(q*V) := by
      have h := mul_le_mul_of_nonneg_left (show 3+4*V ≤ 7*V by linarith) (show 0 ≤ 2*q by linarith)
      nlinarith only [h]
    calc
      _ ≤ Real.log (14*(q*V)) := Real.log_le_log (by positivity) hbase
      _ ≤ Real.log (14*N^10) := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hA (by norm_num))
      _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hn.ne'), Real.log_pow]; norm_num
  have hlog14 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 14)
  let M0 := 20*S*(Real.log 14+10/η)+125*Dτ*D
  have hM0 : 0 ≤ M0 := by dsimp [M0]; positivity
  refine ⟨M0*N^(11*η), by positivity, ?_, ?_, rfl⟩
  · have hscale : Real.log (2*q*(3+4*V)) ≤ (Real.log 14+10/η)*N^η := by
      calc
        _ ≤ Real.log 14+10*Real.log N := hlogA
        _ ≤ Real.log 14*N^η+10*(N^η/η) := by
          linarith only [hlog, mul_le_mul_of_nonneg_left hnη hlog14]
        _ = _ := by ring
    calc
      _ ≤ (20*S*(Real.log 14+10/η))*N^η := by
        nlinarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 20*S by positivity)]
      _ ≤ (20*S*(Real.log 14+10/η))*N^(11*η) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ M0*N^(11*η) := mul_le_mul_of_nonneg_right
        (by dsimp [M0]; exact le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hpow : (q*V)^η ≤ N^(10*η) := by
      have hh := Real.rpow_le_rpow hqv.le hA hη.le
      rw [Real.rpow_mul hn.le, Real.rpow_ofNat]
      exact hh
    calc
      _ ≤ 125*(Dτ*N^η)*D*(q*V)^η := by
        nlinarith only [mul_le_mul_of_nonneg_right htau (show 0 ≤ 125*D*(q*V)^η by positivity)]
      _ ≤ 125*(Dτ*N^η)*D*N^(10*η) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (125*Dτ*D)*N^(11*η) := by
        rw [show (11:ℝ)*η = η+10*η by ring, Real.rpow_add hn]
        ring
      _ ≤ M0*N^(11*η) := mul_le_mul_of_nonneg_right
        (by dsimp [M0]; exact le_add_of_nonneg_left (by positivity)) (by positivity)

theorem absorb {N H B η δ J G C M J₀ G₀ M₀ : ℝ} (hN : 1 ≤ N) (hB : 0 < B)
    (hH : 1 ≤ H) (hHmax : H ≤ N^10) (hη : 0 < η) (hδ : δ ≤ η)
    (hJ₀ : 0 ≤ J₀) (hG₀ : 0 ≤ G₀) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hJ : J ≤ J₀*(Real.log H/Real.log 2+2))
    (hGauss : G ≤ G₀*N^η) (hMass : M ≤ M₀*N^(11*η)) :
    J*(65536*G*C*M*N^(1+δ)/Real.sqrt B) ≤
      (65536*J₀*(10/(η*Real.log 2)+2)*G₀*C*M₀)*N^(1+14*η)/Real.sqrt B := by
  have hn : 0 < N := by linarith
  have hηN : 1 ≤ N^η := Real.one_le_rpow hN hη.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN := Real.log_le_rpow_div hn.le hη
  have hlogH : Real.log H ≤ 10*Real.log N := by
    have h := Real.log_le_log (show 0 < H by linarith) hHmax
    rwa [Real.log_pow] at h
  let L := 10/(η*Real.log 2)+2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ' : J ≤ (J₀*L)*N^η := by
    apply hJ.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hJ₀
    have hdiv := div_le_div_of_nonneg_right (hlogH.trans (mul_le_mul_of_nonneg_left hlogN (by norm_num))) hlog2.le
    dsimp [L]
    rw [show 10 * (N^η/η) / Real.log 2 = 10/(η*Real.log 2)*N^η by ring] at hdiv
    linarith only [hdiv, hηN]
  have hPow : N^(1+δ) ≤ N^(1+η) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc
    _ ≤ ((J₀*L)*N^η)*(65536*G*C*M*N^(1+δ)/Real.sqrt B) :=
      mul_le_mul_of_nonneg_right hJ' (by positivity)
    _ ≤ ((J₀*L)*N^η)*(65536*(G₀*N^η)*C*(M₀*N^(11*η))*N^(1+η)/Real.sqrt B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      gcongr
    _ = _ := by
      change _ = (65536*J₀*L*G₀*C*M₀)*N^(1+14*η)/Real.sqrt B
      rw [show (1:ℝ)+14*η = η+η+11*η+(1+η) by ring]
      simp only [Real.rpow_add hn]
      ring

end NonprincipalBlockLoss

end


section

open scoped BigOperators

namespace NonprincipalArithmeticReplay

namespace GoldbachBurgessPrefix

noncomputable section



private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm


theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

end

end GoldbachBurgessPrefix

theorem height_budget {N X q β : ℝ} (hN : 256 ≤ N) (hX : 1 ≤ X) (hXN : X ≤ N)
    (hq : 1 ≤ q) (hqN : q^2 ≤ N) (hB : max q (q*N*|β|) ≤ N^(5/12:ℝ)) :
    q*max (DyadicCorrectionAssembly.U (2*Real.pi*β) X) ((2*X)^8) ≤ N^10 := by
  have hn : 1 ≤ N := by linarith
  have hn0 : 0 ≤ N := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hqN' : q ≤ N := by nlinarith only [hqN, mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hpN : N^(5/12:ℝ) ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (5/12:ℝ) ≤ 1)
  have hU : DyadicCorrectionAssembly.U (2*Real.pi*β) X ≤
      DyadicCorrectionAssembly.U (2*Real.pi*β) N := by
    unfold DyadicCorrectionAssembly.U
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left hXN (abs_nonneg _))
  rw [mul_max_of_nonneg _ _ hq0]
  apply max_le
  · calc
      _ ≤ q*DyadicCorrectionAssembly.U (2*Real.pi*β) N := mul_le_mul_of_nonneg_left hU hq0
      _ ≤ 8*max q (q*N*|β|) := (DyadicCorrectionAssembly.between_conductors hq0 hn0).2
      _ ≤ 8*N^(5/12:ℝ) := mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ 8*N := mul_le_mul_of_nonneg_left hpN (by norm_num)
      _ ≤ N^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right (show 8 ≤ N by linarith) hn0
      _ ≤ N^10 := pow_le_pow_right₀ hn (by norm_num)
  · calc
      _ ≤ N*(2*N)^8 := mul_le_mul hqN' (pow_le_pow_left₀ (by positivity) (by linarith) 8)
        (by positivity) hn0
      _ = 256*N^9 := by ring
      _ ≤ N^10 := by
        rw [show N^10 = N*N^9 by ring]
        exact mul_le_mul_of_nonneg_right hN (by positivity)

end NonprincipalArithmeticReplay

end


section

open scoped BigOperators Classical

namespace NonprincipalBlock

open NonprincipalDensity NonprincipalHeightBins
open DyadicCorrectionAssembly (U)

private def pairLabel {q : ℕ} :
    (Σ _ι : {χ : DirichletCharacter ℂ q // χ ≠ 1}, ℂ) ↪ Labels q :=
  ⟨fun i => (i.1, i.2), fun ⟨_,_⟩ ⟨_,_⟩ h => by cases h; rfl⟩


noncomputable def exceptionalLabels (q : ℕ) [NeZero q] (H : ℝ) : Finset (Labels q) := by
  classical
  exact ((Finset.univ : Finset {χ : DirichletCharacter ℂ q // χ ≠ 1}).sigma
    (fun χ => GoldbachTwistedMellin.exceptionalZeros χ.val H)).map pairLabel

theorem sum_exceptionalLabels (q : ℕ) [NeZero q] (H : ℝ) (F : Labels q → ℂ) :
    (∑ i ∈ exceptionalLabels q H, F i) =
      ∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1},
        ∑ z ∈ GoldbachTwistedMellin.exceptionalZeros χ.val H, F (χ,z) := by
  classical
  rw [exceptionalLabels, Finset.sum_map, Finset.sum_sigma] <;> rfl

theorem exceptionalLabels_box (q : ℕ) [NeZero q] (H : ℝ) (i : Labels q)
    (hi : i ∈ exceptionalLabels q H) :
    |i.2.im| ≤ H ∧ 1/2 ≤ i.2.re ∧ i.2.re ≤ 1 ∧ Goldbach.regularizedL i.1.val i.2 = 0 := by
  classical
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  have hz := (GoldbachTwistedMellin.mem_exceptionalZeros j.1.val H j.2).mp
    (Finset.mem_sigma.mp hj).2
  exact ⟨hz.2.1, hz.1.le,
    le_of_not_gt (fun h => GoldbachTwistedMellin.regularizedL_ne_zero_right j.1.val h hz.2.2), hz.2.2⟩



theorem block
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ D S : ℝ, 0 < D ∧ 0 < S ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ)
    (Z : Finset (Labels q)) (N X a b β H δ G M : ℝ),
    1 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
    1 ≤ H → 0 < δ → δ ≤ 1 → 0 ≤ M →
    max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    (∀ i ∈ Z, |i.2.im| ≤ H ∧ 1/2 ≤ i.2.re ∧ i.2.re ≤ 1 ∧
      Goldbach.regularizedL i.1.val i.2 = 0) →
    (q:ℝ)/(q.totient:ℝ) ≤ G →
    20*S*Real.log (2*(q:ℝ)*(3+4*max (U (2*Real.pi*β) X) H)) ≤ M →
    125*(q.divisors.card:ℝ)*D*((q:ℝ)*max (U (2*Real.pi*β) X) H)^η ≤ M →
    ‖∑ i ∈ Z, GoldbachTwistedMellin.additiveWeight (v : ZMod q) i.1.val *
        ((analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℂ) *
         GoldbachTwistedMellin.transform a b (2*Real.pi*β) i.2)‖ ≤
      (⌊(1/2:ℝ)/δ⌋₊+1:ℕ)*(Real.log H/Real.log 2+2) *
        (65536*G*(max 20 WindowModesSmallOrdinate.constant)*M*N^(1+δ)/
          Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|))) := by
  classical
  obtain ⟨D, hD, hnorm⟩ := normalized_bin_count hη hη'
  obtain ⟨S, hSpos, hslice⟩ := GoldbachTwistedMellin.unconditional_right_slice_count
  have hS := hSpos.le
  refine ⟨D, S, hD, hSpos, ?_⟩
  intro q _ v Z N X a b β H δ G M hN hX hXN ha hab hb hH hδ hδ' hM hB hZ hratio
    hMcoarse hMdensity
  let UX := U (2*Real.pi*β) X
  let Vmax := max UX H
  let Cw := max 20 WindowModesSmallOrdinate.constant
  let bin (i : Labels q) := (realBin δ i.2.re, heightBin UX i.2.im)
  let J := Z.image bin
  let S0 (j : ℕ × ℕ) := realBase δ j.1
  let V (j : ℕ × ℕ) := heightScale UX j.2
  let low (j : ℕ × ℕ) : Bool := decide (j.2=0)
  let mult (i : Labels q) := analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2
  let K := S * Real.log (2*(q:ℝ)*(3+4*Vmax))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hu : 1 ≤ UX := le_max_left _ _
  have hVm : 1 ≤ Vmax := hu.trans (le_max_left ..)
  have hK : 0 ≤ K := mul_nonneg hS (Real.log_nonneg (by nlinarith))
  have hCw : 0 ≤ Cw := (by norm_num : (0:ℝ) ≤ 20).trans (le_max_left ..)
  have hG : 0 ≤ G := (by positivity : 0 ≤ (q:ℝ)/(q.totient:ℝ)).trans hratio
  have hcq : (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1}:ℝ) ≤ q := by
    have hh := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun χ : DirichletCharacter ℂ q => χ ≠ 1))
    apply (by exact_mod_cast hh : (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1}:ℝ) ≤
      Fintype.card (DirichletCharacter ℂ q)).trans
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast Nat.totient_le q
  have hre (i : Labels q) (hi : i ∈ Z) :=
    realBin_spec hδ (hZ i hi).2.1 (hZ i hi).2.2.1
  have him (i : Labels q) := heightBin_spec (t := i.2.im) hu
  have heights (i : Labels q) (hi : i ∈ Z) :
      UX ≤ V (bin i) ∧ V (bin i) ≤ Vmax ∧ |i.2.im| ≤ 4*V (bin i) ∧
      (if low (bin i) then |i.2.im| ≤ 4*UX else 4*UX < |i.2.im| ∧ V (bin i) ≤ |i.2.im|) := by
    have hh := him i
    have hv : UX ≤ V (bin i) := hh.1
    by_cases h : heightBin UX i.2.im = 0
    · have hV : V (bin i) = UX := by simp [V, bin, heightScale, h]
      have hl : |i.2.im| ≤ 4*UX := by simpa only [h, ite_true] using hh.2
      refine ⟨hv, ?_, ?_, ?_⟩
      · rw [hV]; exact le_max_left ..
      · simpa only [hV] using hl
      · simpa [low, bin, h] using hl
    · have ht : 4*UX < |i.2.im| ∧ V (bin i) ≤ |i.2.im| ∧ |i.2.im| ≤ 4*V (bin i) := by
        simpa only [h, ite_false] using hh.2
      exact ⟨hv, ht.2.1.trans ((hZ i hi).1.trans (le_max_right _ _)), ht.2.2,
        by simpa [low, bin, h] using And.intro ht.1 ht.2.1⟩
  have hsum (j : ℕ × ℕ) (hj : j ∈ J) :
      (∑ i ∈ Z.filter (fun i => bin i = j), (mult i : ℝ)) ≤
        M * ((q:ℝ)*(if low j then UX else V j))^(ZeroDensityBlockSum.densityExponent (S0 j)) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    let R := Z.filter (fun k => bin k = bin i)
    have hV : 1 ≤ V (bin i) := hu.trans (heights i hi).1
    have hvmax := (heights i hi).2.1
    have hf (k : Labels q) (hk : k ∈ R) :
        |k.2.im| ≤ 4*V (bin i) ∧ S0 (bin i) ≤ k.2.re ∧ k.2.re ≤ 1 ∧
          Goldbach.regularizedL k.1.val k.2 = 0 := by
      obtain ⟨hkZ, hkbin⟩ := Finset.mem_filter.mp hk
      exact ⟨hkbin ▸ (heights k hkZ).2.2.1, hkbin ▸ (hre k hkZ).2.1,
        (hZ k hkZ).2.2.1, (hZ k hkZ).2.2.2⟩
    have hmcoarse := coarse R (fun χ z => (analyticOrderNatAt (Goldbach.regularizedL χ.val) z:ℝ))
      hcq (show 1 ≤ 4*V (bin i) by linarith) hK (fun k hk => (hf k hk).1)
      (fun k hk => by
        have hh := (Finset.mem_filter.mp hk).1
        exact ⟨(hZ k hh).2.1, (hZ k hh).2.2.1.trans (by norm_num)⟩) (by
        intro c t ht F hF
        exact (hslice q c.val t F hF).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith)) hS))
    have hc : (∑ k ∈ R, (mult k:ℝ)) ≤ M*((q:ℝ)*V (bin i)) := by
      apply hmcoarse.trans
      calc
        _ = (20*K)*((q:ℝ)*V (bin i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa only [K, Vmax, UX, mul_assoc] using hMcoarse) (by positivity)
    have hd : 125*(q.divisors.card:ℝ)*D*((q:ℝ)*V (bin i))^η ≤ M := by
      apply le_trans _ hMdensity
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hvmax (by positivity)) hη.le) (by positivity)
    have hh := hnorm q R (V (bin i)) (4*V (bin i)) (S0 (bin i)) M
      hV (by linarith) le_rfl (hre i hi).1 (hre i hi).2.2.2 hf hc hd
    by_cases hz : heightBin UX i.2.im = 0
    · simpa [R, mult, low, bin, V, heightScale, hz] using hh
    · simpa [R, mult, low, bin, hz] using hh
  have hs := DyadicCorrectionAssembly.normalized_block J Z bin (fun i hi => Finset.mem_image_of_mem _ hi)
    mult (fun i => GoldbachTwistedMellin.additiveWeight (v:ZMod q) i.1.val)
    (fun i => GoldbachTwistedMellin.transform a b (2*Real.pi*β) i.2)
    (fun i => i.2.re) (fun i => i.2.im) V S0 low hN hq hX hXN hB
    (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact (heights i hi).1)
    (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact (hre i hi).2.2.2)
    hδ.le hδ' hG hM hCw
    (fun i hi => ⟨(hZ i hi).2.1, (hre i hi).2.1, (hre i hi).2.2.1, (heights i hi).2.2.2⟩)
    (fun i _ => ZeroDensityConductor.normalized_weight v i.1.val G (u9.Cn.ag4 i.1.val) hratio)
    (fun i hi hg => ((WindowModesSmallOrdinate.official_tapered_window (by linarith) ha hab hb i.2
      (by linarith [(hZ i hi).2.1]) (hZ i hi).2.2.1).1 hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (Real.sqrt_nonneg _)))
    (fun i hi hg => ((WindowModesSmallOrdinate.official_tapered_window (by linarith) ha hab hb i.2
      (by linarith [(hZ i hi).2.1]) (hZ i hi).2.2.1).2 hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (abs_nonneg _)))
    hsum
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact bin_card Z (fun i => i.2.re) (fun i => i.2.im) hδ hH
    (fun i hi => ⟨(hZ i hi).2.2.1, (hZ i hi).1⟩)



theorem bound (divisors_small : ∀ {e : ℝ}, 0 < e →
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ)
    (N X a b β H : ℝ),
    1 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X → 1 ≤ H →
    max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    (q:ℝ)*max (U (2*Real.pi*β) X) H ≤ N^10 →
    ‖∑ i ∈ exceptionalLabels q H, GoldbachTwistedMellin.additiveWeight (v : ZMod q) i.1.val *
        ((analyticOrderNatAt (Goldbach.regularizedL i.1.val) i.2 : ℂ) *
         GoldbachTwistedMellin.transform a b (2*Real.pi*β) i.2)‖ ≤
      C*N^(1+ε)/Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|)) := by
  let η := min (ε/14) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : 14*η ≤ ε := by linarith [min_le_left (ε/14) (1:ℝ)]
  obtain ⟨D, S, hD, hS, hblock⟩ := block hη hη1
  obtain ⟨Dτ, hDτ, hτ⟩ := divisors_small hη
  let G₀ := 8+4/η
  let M₀ := 20*S*(Real.log 14+10/η)+125*Dτ*D
  let J₀ : ℝ := (⌊(1/2:ℝ)/η⌋₊+1:ℕ)
  let Cw := max 20 WindowModesSmallOrdinate.constant
  have hCw : 0 < Cw := (by norm_num : (0:ℝ) < 20).trans_le (le_max_left ..)
  have hJ₀ : 0 < J₀ := by dsimp [J₀]; positivity
  have hG₀ : 0 < G₀ := by dsimp [G₀]; positivity
  have hM₀ : 0 < M₀ := by
    dsimp [M₀]
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 14)
    positivity
  refine ⟨65536*J₀*(10/(η*Real.log 2)+2)*G₀*Cw*M₀, by positivity, ?_⟩
  intro q _ v N X a b β H hN hX hXN ha hab hb hH hB hA
  let B := max (q:ℝ) ((q:ℝ)*N*|β|)
  let V := max (U (2*Real.pi*β) X) H
  let G := G₀*N^η
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hV : 1 ≤ V := hH.trans (le_max_right ..)
  have hBpos : 0 < B := (zero_lt_one.trans_le hq).trans_le (le_max_left ..)
  have hqN : (q:ℝ) ≤ N := (le_max_left ..).trans <| hB.trans <| by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (5/12:ℝ) ≤ 1)
  have hHmax : H ≤ N^10 := calc
    _ ≤ V := le_max_right ..
    _ ≤ (q:ℝ)*V := le_mul_of_one_le_left (by positivity) hq
    _ ≤ _ := hA
  have hratio := (DeepThreeQuarters.totient_ratio_le_rpow hη q (NeZero.pos q)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqN hη.le) hG₀.le)
  have hτN := (hτ q (NeZero.ne q)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqN hη.le) hDτ.le)
  obtain ⟨M, hM, hMcoarse, hMdensity, hMexact⟩ := NonprincipalBlockLoss.budget
    hN hq hV hA hS.le hD.le (by positivity) hDτ.le hη hτN
  have h := hblock q v (exceptionalLabels q H) N X a b β H η G M
    hN hX hXN ha hab hb hH hη hη1 hM hB (exceptionalLabels_box q H) hratio hMcoarse hMdensity
  apply h.trans
  apply (NonprincipalBlockLoss.absorb hN hBpos hH hHmax hη le_rfl hJ₀.le hG₀.le hCw.le
    hM₀.le (by positivity) hM le_rfl le_rfl hMexact.le).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)) (Real.sqrt_nonneg _)


theorem canonical_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ) (N X a b β : ℝ),
    256 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
    (q:ℝ)^2 ≤ N → max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    ‖∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1},
      GoldbachTwistedMellin.additiveWeight (v : ZMod q) χ.val *
        GoldbachTwistedMellin.fixedZeroTerm χ.val a b X (2*Real.pi*β)‖ ≤
      C*N^(1+ε)/Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|)) := by
  classical
  obtain ⟨C,hC,hbound⟩ := bound NonprincipalArithmeticReplay.GoldbachBurgessPrefix.card_divisors_le_rpow hε
  refine ⟨C,hC,?_⟩
  intro q _ v N X a b β hN hX hXN ha hab hb hq hB
  let H := (2*X)^8
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hH : 1 ≤ H := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*X)
  have hA := NonprincipalArithmeticReplay.height_budget hN hX hXN hq' hq hB
  have h := hbound q v N X a b β H (by linarith) hX hXN ha hab hb hH hB hA
  rw [sum_exceptionalLabels] at h
  simpa only [GoldbachTwistedMellin.fixedZeroTerm, GoldbachTwistedMellin.heightCut, Finset.mul_sum] using h

end NonprincipalBlock

end
end

/- Source fragment: SeparatedToMultiplicity.lean -/
section
open scoped BigOperators

namespace SeparatedToMultiplicity



theorem mass_le {ι : Type*} [DecidableEq ι] (Z : Finset ι) (y : ι → ℝ)
    (mult : ι → ℕ) (M L : ℕ)
    (budget : ∀ j : ℤ, ∑ i ∈ Z.filter (fun i => ⌊y i⌋ = j), mult i ≤ M)
    (count : ∀ A ⊆ Z,
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |y i-y j|) → A.card ≤ L) :
    ∑ i ∈ Z, mult i ≤ 2*M*L := by
  classical
  let J := Z.image (fun i => ⌊y i⌋)
  have present (j : {k // k ∈ J}) : ∃ i ∈ Z, ⌊y i⌋ = j.val := Finset.mem_image.mp j.property
  let rep (j : {k // k ∈ J}) := Classical.choose (present j)
  have hrep (j : {k // k ∈ J}) : rep j ∈ Z ∧ ⌊y (rep j)⌋ = j.val :=
    Classical.choose_spec (present j)
  have hinj : Function.Injective rep := by
    intro j k h
    apply Subtype.ext
    rw [← (hrep j).2, ← (hrep k).2, h]
  have sep (j k : {u // u ∈ J}) (hjk : j ≠ k) (hpar : j.val % 2 = k.val % 2) :
      1 ≤ |y (rep j)-y (rep k)| := by
    have hd : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
    have floors (u : {v // v ∈ J}) : (u.val : ℝ) ≤ y (rep u) ∧ y (rep u) < u.val+1 := by
      rw [← (hrep u).2]
      exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    rcases lt_or_gt_of_ne hd with h|h
    · have hgap : j.val + 2 ≤ k.val := by omega
      have hgap' : (j.val : ℝ)+2 ≤ k.val := by exact_mod_cast hgap
      have hbound : 1 ≤ y (rep k) - y (rep j) := by linarith only [hgap',(floors j).2,(floors k).1]
      calc
        1 ≤ y (rep k)-y (rep j) := hbound
        _ = -(y (rep j)-y (rep k)) := (neg_sub _ _).symm
        _ ≤ _ := neg_le_abs _
    · have hgap : k.val + 2 ≤ j.val := by omega
      have hgap' : (k.val : ℝ)+2 ≤ j.val := by exact_mod_cast hgap
      have hbound : 1 ≤ y (rep j) - y (rep k) := by linarith only [hgap',(floors k).2,(floors j).1]
      exact hbound.trans (le_abs_self _)
  let E := J.attach.filter (fun j => j.val % 2 = 0)
  let O := J.attach.filter (fun j => ¬j.val % 2 = 0)
  have hcolour (A : Finset {u // u ∈ J}) (hpar : ∀ j ∈ A, ∀ k ∈ A, j.val % 2 = k.val % 2) :
      A.card ≤ L := by
    rw [← Finset.card_image_of_injective A hinj]
    apply count (A.image rep)
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact (hrep j).1
    · intro i hi j hj hij
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      exact sep u v (fun h => hij (congrArg rep h)) (hpar u hu v hv)
  have hE : E.card ≤ L := hcolour E (by
    intro j hj k hk
    exact (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have hO : O.card ≤ L := hcolour O (by
    intro j hj k hk
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    omega)
  have hcard : J.card ≤ 2*L := by
    have h := Finset.card_filter_add_card_filter_not (s := J.attach)
      (p := fun j => j.val % 2 = 0)
    rw [Finset.card_attach] at h
    change E.card + O.card = J.card at h
    omega
  have hmaps : ∀ i ∈ Z, ⌊y i⌋ ∈ J := fun i hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hmaps mult]
  calc
    _ ≤ ∑ _j ∈ J, M := Finset.sum_le_sum (fun j _ => budget j)
    _ = J.card*M := by simp
    _ ≤ (2*L)*M := Nat.mul_le_mul_right M hcard
    _ = _ := by ac_rfl


theorem cast_mass_le {ι : Type*} [DecidableEq ι] (Z : Finset ι) (y : ι → ℝ)
    (mult : ι → ℕ) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (budget : ∀ j : ℤ, ∑ i ∈ Z.filter (fun i => ⌊y i⌋ = j), (mult i : ℝ) ≤ M)
    (count : ∀ A ⊆ Z,
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |y i-y j|) → (A.card : ℝ) ≤ L) :
    ∑ i ∈ Z, (mult i : ℝ) ≤ 2*M*L := by
  have hn := mass_le Z y mult ⌊M⌋₊ ⌊L⌋₊
    (fun j => Nat.le_floor (by rw [Nat.cast_sum]; exact budget j))
    (fun A hA hsep => Nat.le_floor (count A hA hsep))
  calc
    _ ≤ 2*(⌊M⌋₊ : ℝ)*(⌊L⌋₊ : ℝ) := by
      have hr : ((∑ i ∈ Z, mult i : ℕ) : ℝ) ≤ ↑(2 * ⌊M⌋₊ * ⌊L⌋₊ : ℕ) := by exact_mod_cast hn
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using hr
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (Nat.floor_le hM) (by norm_num)) (Nat.floor_le hL)
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hM)


theorem low_mass_le {ι : Type*} [DecidableEq ι] (Z : Finset ι) (y : ι → ℝ)
    (mult : ι → ℕ) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hrange : ∀ i ∈ Z, |y i| ≤ H)
    (budget : ∀ j : ℤ, ∑ i ∈ Z.filter (fun i => ⌊y i⌋ = j), (mult i : ℝ) ≤ M) :
    ∑ i ∈ Z, (mult i : ℝ) ≤ (2*H+2)*M := by
  let J := Finset.Icc ⌊-H⌋ ⌊H⌋
  have hmaps : ∀ i ∈ Z, ⌊y i⌋ ∈ J := by
    intro i hi
    obtain ⟨hl,hu⟩ := abs_le.mp (hrange i hi)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono hl,Int.floor_mono hu⟩
  have hab : ⌊-H⌋ ≤ ⌊H⌋ := Int.floor_mono (by linarith)
  have he : (J.card : ℝ) = ((⌊H⌋ : ℤ) : ℝ)+1-((⌊-H⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le (a := ⌊-H⌋) (b := ⌊H⌋) (by omega)
  have hcard : (J.card : ℝ) ≤ 2*H+2 := by
    rw [he]
    linarith only [Int.floor_le H,Int.lt_floor_add_one (-H)]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => (mult i : ℝ))]
  calc
    _ ≤ ∑ _j ∈ J, M := Finset.sum_le_sum (fun j _ => budget j)
    _ = (J.card : ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM



theorem slab_budget_of_slice {ι : Type*} [DecidableEq ι] (Z : Finset ι) (y : ι → ℝ)
    (mult : ι → ℕ) {M H : ℝ} (hM : 0 ≤ M) (hrange : ∀ i ∈ Z, |y i| ≤ H)
    (slice : ∀ t : ℝ, |t| ≤ H+1 → ∀ Z' ⊆ Z,
      (∀ i ∈ Z', |y i-t| ≤ 1) → ∑ i ∈ Z', (mult i : ℝ) ≤ M) :
    ∀ j : ℤ, ∑ i ∈ Z.filter (fun i => ⌊y i⌋ = j), (mult i : ℝ) ≤ M := by
  intro j
  let Z' := Z.filter (fun i => ⌊y i⌋ = j)
  have hsubset : Z' ⊆ Z := Finset.filter_subset _ _
  have hfloor (i : ι) (hi : i ∈ Z') : (j:ℝ) ≤ y i ∧ y i < j+1 := by
    have hj := (Finset.mem_filter.mp hi).2
    rw [← hj]
    exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  by_cases he : Z'.Nonempty
  · obtain ⟨i,hi⟩ := he
    have hit := abs_le.mp (hrange i (hsubset hi))
    have ht : |(j:ℝ)| ≤ H+1 := abs_le.mpr ⟨by linarith only [hit.1,(hfloor i hi).2],
      by linarith only [hit.2,(hfloor i hi).1]⟩
    apply slice j ht Z' hsubset
    intro i hi
    have hf := hfloor i hi
    rw [abs_of_nonneg (sub_nonneg.mpr hf.1)]
    linarith only [hf.2]
  · have hempty : Z' = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simpa only [show Z.filter (fun i => ⌊y i⌋ = j) = ∅ from hempty, Finset.sum_empty] using hM

end SeparatedToMultiplicity
end

/- Source fragment: PrincipalDensityAssembly.lean -/
section
open Filter
open scoped BigOperators

namespace PrincipalDensityAssembly



theorem mass_from_two_bands {ι : Type*} [DecidableEq ι]
    (Z : Finset ι) (y : ι → ℝ) (mult : ι → ℕ) {T σ η C K : ℝ}
    (hT : 1 ≤ T) (_hσ : 7/12 ≤ σ) (hσ' : σ ≤ 1) (hη : 0 < η)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (budget : ∀ j : ℤ, ∑ i ∈ Z.filter (fun i => ⌊y i⌋ = j), (mult i : ℝ) ≤
      K*(1+Real.log (T+2)))
    (lower : σ ≤ 3/4 → ∀ A ⊆ Z,
      (∀ i ∈ A, Real.log (T+2) < |y i|) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |y i-y j|) →
      (A.card : ℝ) ≤ C*(T+2)^((12/5:ℝ)*(1-σ)+η/2))
    (upper : 3/4 ≤ σ → ∀ A ⊆ Z,
      (∀ i ∈ A, Real.log (T+2) < |y i|) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |y i-y j|) →
      (A.card : ℝ) ≤ C*(T+2)^((12/5:ℝ)*(1-σ)+η/2)) :
    ∑ i ∈ Z, (mult i : ℝ) ≤
      2*K*((1+1/(η/2))^2+C*(1+1/(η/2)))*(T+2)^((12/5:ℝ)*(1-σ)+η) := by
  classical
  let H := Real.log (T+2)
  let Zlo := Z.filter (fun i => |y i| ≤ H)
  let Zhi := Z.filter (fun i => ¬(|y i| ≤ H))
  let D := (12/5:ℝ)*(1-σ)
  let A := 1+1/(η/2)
  let M := K*(1+H)
  have hXp : 0 < T+2 := by linarith
  have hX1 : 1 ≤ T+2 := by linarith
  have hH : 0 ≤ H := Real.log_nonneg hX1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hlog : 1+H ≤ A*(T+2)^(η/2) := by
    have hh := Real.log_le_rpow_div hXp.le (half_pos hη)
    have hp := Real.one_le_rpow hX1 (half_pos hη).le
    change 1 + Real.log (T+2) ≤ (1+1/(η/2))*(T+2)^(η/2)
    rw [add_mul,one_mul,one_div_mul_eq_div]
    linarith
  have subset_budget (S : Finset ι) (hS : S ⊆ Z) (j : ℤ) :
      ∑ i ∈ S.filter (fun i => ⌊y i⌋ = j), (mult i : ℝ) ≤ M := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
      (fun i _ _ => Nat.cast_nonneg (mult i))).trans
    exact budget j
  have hlo : ∑ i ∈ Zlo, (mult i : ℝ) ≤ (2*H+2)*M :=
    SeparatedToMultiplicity.low_mass_le Zlo y mult hM hH
      (fun _ hi => (Finset.mem_filter.mp hi).2) (subset_budget Zlo (Finset.filter_subset _ _))
  have hhi : ∑ i ∈ Zhi, (mult i : ℝ) ≤ 2*M*(C*(T+2)^(D+η/2)) := by
    apply SeparatedToMultiplicity.cast_mass_le Zhi y mult hM (by positivity)
      (subset_budget Zhi (Finset.filter_subset _ _))
    intro S hS hsep
    have hSZ : S ⊆ Z := hS.trans (Finset.filter_subset _ _)
    have hhigh (i : ι) (hi : i ∈ S) : Real.log (T+2) < |y i| :=
      lt_of_not_ge ((Finset.mem_filter.mp (hS hi)).2)
    by_cases h : σ ≤ 3/4
    · exact lower h S hSZ hhigh hsep
    · exact upper (le_of_not_ge h) S hSZ hhigh hsep
  have hsum : (∑ i ∈ Zlo, (mult i : ℝ)) + (∑ i ∈ Zhi, (mult i : ℝ)) =
      ∑ i ∈ Z, (mult i : ℝ) := by
    exact Finset.sum_filter_add_sum_filter_not Z (fun i => |y i| ≤ H) _
  have hlo' : (2*H+2)*M ≤ 2*K*A^2*(T+2)^(D+η) := by
    have hp : (1+H)^2 ≤ (A*(T+2)^(η/2))^2 :=
      pow_le_pow_left₀ (by positivity) hlog 2
    have hx : (T+2)^η ≤ (T+2)^(D+η) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc
      _ = (2*K)*(1+H)^2 := by dsimp [M]; ring
      _ ≤ (2*K)*(A*(T+2)^(η/2))^2 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2*K*A^2)*(T+2)^η := by
        have he : ((T+2)^(η/2))^2 = (T+2)^η := by
          rw [← Real.rpow_ofNat,← Real.rpow_mul hXp.le,show η/2*2 = η by ring]
        rw [mul_pow,he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hhi' : 2*M*(C*(T+2)^(D+η/2)) ≤ 2*K*(C*A)*(T+2)^(D+η) := by
    calc
      _ = (2*K*C*(T+2)^(D+η/2))*(1+H) := by dsimp [M]; ring
      _ ≤ (2*K*C*(T+2)^(D+η/2))*(A*(T+2)^(η/2)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2*K*(C*A)*((T+2)^(D+η/2)*(T+2)^(η/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hXp,show D+η/2+η/2 = D+η by ring]
  rw [← hsum]
  exact (add_le_add (hlo.trans hlo') (hhi.trans hhi')).trans_eq (by
    change 2*K*A^2*(T+2)^(D+η)+2*K*(C*A)*(T+2)^(D+η) =
      2*K*(A^2+C*A)*(T+2)^(D+η)
    ring)



theorem principal_count_into_cell {mass M q V s : ℝ}
    (hM : 0 ≤ M) (hq : 1 ≤ q) (hV : 1 ≤ V) (he : 0 ≤ ZeroDensityBlockSum.densityExponent s)
    (h : mass ≤ M*V^(ZeroDensityBlockSum.densityExponent s)) :
    mass ≤ M*(q*V)^(ZeroDensityBlockSum.densityExponent s) := by
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith : 0 ≤ V)
    (le_mul_of_one_le_left (by linarith : 0 ≤ V) hq) he) hM)

theorem sum_principal_nonprincipal {ι : Type*} (Z : Finset ι)
    (p : ι → Prop) [DecidablePred p] (w : ι → ℝ) {A B D : ℝ}
    (principal : ∑ i ∈ Z.filter p, w i ≤ A*D)
    (nonprincipal : ∑ i ∈ Z.filter (fun i => ¬p i), w i ≤ B*D) :
    ∑ i ∈ Z, w i ≤ (A+B)*D := by
  rw [← Finset.sum_filter_add_sum_filter_not Z p w, add_mul]
  exact add_le_add principal nonprincipal

theorem principal_height {q V T σ η : ℝ} (hq : 1 ≤ q) (hV : 1 ≤ V)
    (hT : 1 ≤ T) (hTV : T ≤ 4*V) (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    (T+2)^((12/5:ℝ)*(1-σ)+η) ≤
      216 * (q*V)^((12/5:ℝ)*(1-σ)) * (q*V)^η := by
  let D := (12/5:ℝ)*(1-σ)
  have he : 0 ≤ D+η := by dsimp [D]; linarith
  have he' : D+η ≤ 3 := by dsimp [D]; linarith
  have hqV : 0 < q*V := mul_pos (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hV)
  have hb : T+2 ≤ 6*(q*V) := by
    have hVq : V ≤ q*V := le_mul_of_one_le_left (by linarith) hq
    linarith only [hVq,hTV,hV]
  calc
    _ ≤ (6*(q*V))^(D+η) := Real.rpow_le_rpow (by linarith) hb he
    _ = (6:ℝ)^(D+η)*((q*V)^D*(q*V)^η) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) hqV.le, Real.rpow_add hqV]
    _ ≤ 216*((q*V)^D*(q*V)^η) := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6) he').trans_eq
        (by norm_num [Real.rpow_ofNat])) (by positivity)
    _ = _ := by ring



theorem principal_zero_order (q : ℕ) [NeZero q] {z : ℂ}
    (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (DirichletCharacter.LFunctionTrivChar₁ q z = 0 ↔ riemannZeta z = 0) ∧
    analyticOrderNatAt (DirichletCharacter.LFunctionTrivChar₁ q) z =
      analyticOrderNatAt riemannZeta z := by
  let E (w : ℂ) := ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-w))
  let F (w : ℂ) := (w-1)*E w
  have hE : E z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpow : ‖(p:ℂ)^(-z)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos,Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_neg_of_pos hz)
    intro h
    rw [← (sub_eq_zero.mp h),norm_one] at hpow
    exact (lt_irrefl _ hpow)
  have hF : F z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hz1) hE
  have hEA : AnalyticAt ℂ E z := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    apply analyticAt_const.sub
    simp_rw [Complex.cpow_def_of_ne_zero hp₀]
    fun_prop
  have hFA : AnalyticAt ℂ F z := (analyticAt_id.sub analyticAt_const).mul hEA
  have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  have he (w : ℂ) (hw : w ≠ 1) : DirichletCharacter.LFunctionTrivChar₁ q w =
      F w * riemannZeta w := by
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hw,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw]
    dsimp [F,E]
    ring
  constructor
  · rw [he z hz1,mul_eq_zero,or_iff_right hF]
  · have hneigh : ∀ᶠ w in nhds z, w ≠ 1 :=
      isOpen_compl_singleton.eventually_mem (show z ∈ ({1} : Set ℂ)ᶜ from hz1)
    have heq : DirichletCharacter.LFunctionTrivChar₁ q =ᶠ[nhds z] F * riemannZeta :=
      hneigh.mono he
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr heq,analyticOrderAt_mul hFA hζ,
      hFA.analyticOrderAt_eq_zero.mpr hF,zero_add]



def ZetaSeparatedBand (lo hi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ (T σ : ℝ), 1 ≤ T → lo ≤ σ → σ ≤ hi →
    ∀ A : Finset ℂ,
      (∀ z ∈ A, z ≠ 1 ∧ riemannZeta z = 0 ∧ σ ≤ z.re ∧ z.re ≤ 1 ∧
        Real.log (T+2) < |z.im| ∧ |z.im| ≤ T) →
      (∀ z ∈ A, ∀ w ∈ A, z ≠ w → 1 ≤ |z.im-w.im|) →
      (A.card : ℝ) ≤ C*(T+2)^((12/5:ℝ)*(1-σ)+η)

theorem zeta_density_of_two_bands (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1)
    (unit : ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z ≠ 1 ∧ riemannZeta z = 0 ∧ 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
      ∀ j : ℤ, ∑ z ∈ Z.filter (fun z => ⌊z.im⌋ = j),
        (analyticOrderNatAt riemannZeta z : ℝ) ≤ K*(1+Real.log (T+2))) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ (T σ : ℝ), 1 ≤ T → 7/12 ≤ σ → σ ≤ 1 →
      ∀ Z : Finset ℂ,
        (∀ z ∈ Z, z ≠ 1 ∧ riemannZeta z = 0 ∧ σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
        ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) ≤
          C*(T+2)^((12/5:ℝ)*(1-σ)+η) := by
  classical
  intro η hη
  obtain ⟨L,hL,hl⟩ := lower (η/2) (half_pos hη)
  obtain ⟨R,hR,hr⟩ := upper (η/2) (half_pos hη)
  obtain ⟨K,hK,hunit⟩ := unit
  let C := max L R
  let A := 1+1/(η/2)
  have hC : 0 ≤ C := hL.trans (le_max_left ..)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨2*K*(A^2+C*A),by positivity,?_⟩
  intro T σ hT hσ hσ' Z hZ
  apply mass_from_two_bands Z Complex.im (analyticOrderNatAt riemannZeta)
    hT hσ hσ' hη hC hK
  · apply hunit T hT Z
    intro z hz
    obtain ⟨h1,h0,hre,hre',him⟩ := hZ z hz
    exact ⟨h1,h0,(by norm_num : (1:ℝ)/2 ≤ 7/12).trans (hσ.trans hre),hre',him⟩
  · intro hs S hSZ hhigh hsep
    have hgeom : ∀ z ∈ S, z ≠ 1 ∧ riemannZeta z = 0 ∧ σ ≤ z.re ∧ z.re ≤ 1 ∧
        Real.log (T+2) < |z.im| ∧ |z.im| ≤ T := by
      intro z hz
      obtain ⟨h1,h0,hre,hre',him⟩ := hZ z (hSZ hz)
      exact ⟨h1,h0,hre,hre',hhigh z hz,him⟩
    exact (hl T σ hT hσ hs S hgeom hsep).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · intro hs S hSZ hhigh hsep
    have hgeom : ∀ z ∈ S, z ≠ 1 ∧ riemannZeta z = 0 ∧ σ ≤ z.re ∧ z.re ≤ 1 ∧
        Real.log (T+2) < |z.im| ∧ |z.im| ≤ T := by
      intro z hz
      obtain ⟨h1,h0,hre,hre',him⟩ := hZ z (hSZ hz)
      exact ⟨h1,h0,hre,hre',hhigh z hz,him⟩
    exact (hr T σ hT hs hσ' S hgeom hsep).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end PrincipalDensityAssembly
end

/- Source fragment: PrincipalDensitySource.lean -/
section
open scoped BigOperators

namespace PrincipalDensityAssembly



theorem zeta_unit_budget : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → ∀ Z : Finset ℂ,
    (∀ z ∈ Z, z ≠ 1 ∧ riemannZeta z = 0 ∧ 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
    ∀ j : ℤ, ∑ z ∈ Z.filter (fun z => ⌊z.im⌋ = j),
      (analyticOrderNatAt riemannZeta z : ℝ) ≤ K*(1+Real.log (T+2)) := by
  classical
  obtain ⟨K,hK,slice⟩ := GoldbachTwistedMellin.unconditional_right_slice_count
  refine ⟨3*K,by positivity,?_⟩
  intro T hT Z hZ
  have hbudget : 0 ≤ (3*K)*(1+Real.log (T+2)) := by
    have hh : 0 ≤ Real.log (T+2) := Real.log_nonneg (by linarith)
    positivity
  apply SeparatedToMultiplicity.slab_budget_of_slice Z Complex.im
    (analyticOrderNatAt riemannZeta) hbudget (fun z hz => (hZ z hz).2.2.2.2)
  intro t ht R hR hrange
  have hgeom (z : ℂ) (hz : z ∈ R) : 1/2 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im-t| ≤ 1 :=
    ⟨(hZ z (hR hz)).2.2.1,(hZ z (hR hz)).2.2.2.1.trans (by norm_num),hrange z hz⟩
  have hsum := slice 1 (1 : DirichletCharacter ℂ 1) t R hgeom
  have hlog : Goldbach.logHeight 1 t ≤ 3*(1+Real.log (T+2)) := by
    have hpush : 2*(2+|t|) ≤ 4*(T+2) := by linarith
    calc
      _ ≤ Real.log (4*(T+2)) := by
        unfold Goldbach.logHeight
        simp only [Nat.cast_one,mul_one]
        exact Real.log_le_log (by positivity) hpush
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : T+2 ≠ 0),
          show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        have hg : 0 ≤ Real.log (T+2) := Real.log_nonneg (by linarith)
        linarith only [Real.log_two_lt_d9,hg]
  calc
    _ = ∑ z ∈ R, (analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ 1)) z : ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hh := hZ z (hR hz)
      have he := (principal_zero_order 1 (z := z) (by linarith [hh.2.2.1]) hh.1).2
      simp only [Goldbach.regularizedL, ite_true, he]
    _ ≤ _ := hsum
    _ ≤ (3*K)*(1+Real.log (T+2)) := by
      rw [mul_comm 3 K, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog hK.le



theorem principal_density_at_modulus (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ),
      1 ≤ T → 7/12 ≤ σ → σ ≤ 1 → ∀ Z : Finset ℂ,
        (∀ z ∈ Z, Goldbach.regularizedL (1:DirichletCharacter ℂ q) z = 0 ∧
          σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
        ∑ z ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) z : ℝ) ≤
          C*(T+2)^((12/5:ℝ)*(1-σ)+η) := by
  intro η hη
  obtain ⟨C,hC,hbound⟩ := zeta_density_of_two_bands lower upper zeta_unit_budget η hη
  refine ⟨C,hC,?_⟩
  intro q _ T σ hT hσ hσ' Z hZ
  have hreg : Goldbach.regularizedL (1:DirichletCharacter ℂ q) =
      DirichletCharacter.LFunctionTrivChar₁ q := by simp [Goldbach.regularizedL]
  have hpoint (z : ℂ) (hz : z ∈ Z) : z ≠ 1 ∧ riemannZeta z = 0 ∧
      analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) z =
        analyticOrderNatAt riemannZeta z := by
    have hz0 := (hZ z hz).1
    rw [hreg] at hz0
    have h1 : z ≠ 1 := fun he => DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q (he ▸ hz0)
    have he := principal_zero_order q (z := z) (by linarith [hσ,(hZ z hz).2.1]) h1
    exact ⟨h1,he.1.mp hz0,by rw [hreg,he.2]⟩
  calc
    _ = ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) := by
      exact Finset.sum_congr rfl (fun z hz => by rw [(hpoint z hz).2.2])
    _ ≤ _ := hbound T σ hT hσ hσ' Z (fun z hz => ⟨(hpoint z hz).1,(hpoint z hz).2.1,(hZ z hz).2⟩)

theorem principal_bin_count (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (Z : Finset ℂ) (V T σ M : ℝ),
      1 ≤ V → 1 ≤ T → T ≤ 4*V → 1/2 ≤ σ → σ ≤ 1 →
      (∀ z ∈ Z, Goldbach.regularizedL (1:DirichletCharacter ℂ q) z = 0 ∧
        σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
      (∑ z ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) z : ℝ)) ≤
        M*((q:ℝ)*V) →
      216*C*((q:ℝ)*V)^η ≤ M →
      (∑ z ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) z : ℝ)) ≤
        M*((q:ℝ)*V)^(ZeroDensityBlockSum.densityExponent σ) := by
  obtain ⟨C,hC,hbound⟩ := principal_density_at_modulus lower upper η hη
  refine ⟨C,hC,?_⟩
  intro q _ Z V T σ M hV hT hTV hσ hσ' hZ hcoarse hM
  by_cases hs : 7/12 ≤ σ
  · have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hheight := principal_height hq hV hT hTV hσ hσ' hη.le hη'
    apply ZeroDensityBlockSum.combine_counts hcoarse
    apply (hbound q T σ hT hs hσ' Z hZ).trans
    calc
      _ ≤ C*(216*((q:ℝ)*V)^((12/5:ℝ)*(1-σ))*((q:ℝ)*V)^η) :=
        mul_le_mul_of_nonneg_left hheight hC
      _ = (216*C*((q:ℝ)*V)^η)*((q:ℝ)*V)^((12/5:ℝ)*(1-σ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
  · have he : (1:ℝ) ≤ (12/5:ℝ)*(1-σ) := by linarith
    simpa only [ZeroDensityBlockSum.densityExponent, min_eq_left he, Real.rpow_one] using hcoarse

end PrincipalDensityAssembly
end

/- Source fragment: PrincipalBlock.lean -/
section
open scoped BigOperators

namespace PrincipalBlock

open PrincipalDensityAssembly NonprincipalHeightBins OAI.Ostmann
open DyadicCorrectionAssembly (U)



theorem block
    (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ D S : ℝ, 0 ≤ D ∧ 0 < S ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ)
    (Z : Finset (ℂ)) (N X a b β H δ G M : ℝ),
    1 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
    1 ≤ H → 0 < δ → δ ≤ 1 → 0 ≤ M →
    max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    (∀ i ∈ Z, |i.im| ≤ H ∧ 1/2 ≤ i.re ∧ i.re ≤ 1 ∧
      Goldbach.regularizedL (1:DirichletCharacter ℂ q) i = 0) →
    (q:ℝ)/(q.totient:ℝ) ≤ G →
    20*S*Real.log (2*(q:ℝ)*(3+4*max (U (2*Real.pi*β) X) H)) ≤ M →
    216*D*((q:ℝ)*max (U (2*Real.pi*β) X) H)^η ≤ M →
    ‖∑ i ∈ Z, GoldbachTwistedMellin.additiveWeight (v : ZMod q) (1:DirichletCharacter ℂ q) *
        ((analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) i : ℂ) *
         GoldbachTwistedMellin.transform a b (2*Real.pi*β) i)‖ ≤
      (⌊(1/2:ℝ)/δ⌋₊+1:ℕ)*(Real.log H/Real.log 2+2) *
        (65536*G*(max 20 WindowModesSmallOrdinate.constant)*M*N^(1+δ)/
          Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|))) := by
  classical
  obtain ⟨D, hD, hnorm⟩ := principal_bin_count lower upper hη hη'
  obtain ⟨S, hSpos, hslice⟩ := GoldbachTwistedMellin.unconditional_right_slice_count
  have hS := hSpos.le
  refine ⟨D, S, hD, hSpos, ?_⟩
  intro q _ v Z N X a b β H δ G M hN hX hXN ha hab hb hH hδ hδ' hM hB hZ hratio
    hMcoarse hMdensity
  let UX := U (2*Real.pi*β) X
  let Vmax := max UX H
  let Cw := max 20 WindowModesSmallOrdinate.constant
  let bin (i : ℂ) := (realBin δ i.re, heightBin UX i.im)
  let J := Z.image bin
  let S0 (j : ℕ × ℕ) := realBase δ j.1
  let V (j : ℕ × ℕ) := heightScale UX j.2
  let low (j : ℕ × ℕ) : Bool := decide (j.2=0)
  let mult (i : ℂ) := analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) i
  let K := S * Real.log (2*(q:ℝ)*(3+4*Vmax))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hu : 1 ≤ UX := le_max_left _ _
  have hVm : 1 ≤ Vmax := hu.trans (le_max_left ..)
  have hK : 0 ≤ K := mul_nonneg hS (Real.log_nonneg (by nlinarith))
  have hCw : 0 ≤ Cw := (by norm_num : (0:ℝ) ≤ 20).trans (le_max_left ..)
  have hG : 0 ≤ G := (by positivity : 0 ≤ (q:ℝ)/(q.totient:ℝ)).trans hratio
  have hre (i : ℂ) (hi : i ∈ Z) :=
    realBin_spec hδ (hZ i hi).2.1 (hZ i hi).2.2.1
  have him (i : ℂ) := heightBin_spec (t := i.im) hu
  have heights (i : ℂ) (hi : i ∈ Z) :
      UX ≤ V (bin i) ∧ V (bin i) ≤ Vmax ∧ |i.im| ≤ 4*V (bin i) ∧
      (if low (bin i) then |i.im| ≤ 4*UX else 4*UX < |i.im| ∧ V (bin i) ≤ |i.im|) := by
    have hh := him i
    have hv : UX ≤ V (bin i) := hh.1
    by_cases h : heightBin UX i.im = 0
    · have hV : V (bin i) = UX := by simp [V, bin, heightScale, h]
      have hl : |i.im| ≤ 4*UX := by simpa only [h, ite_true] using hh.2
      refine ⟨hv, ?_, ?_, ?_⟩
      · rw [hV]; exact le_max_left ..
      · simpa only [hV] using hl
      · simpa [low, bin, h] using hl
    · have ht : 4*UX < |i.im| ∧ V (bin i) ≤ |i.im| ∧ |i.im| ≤ 4*V (bin i) := by
        simpa only [h, ite_false] using hh.2
      exact ⟨hv, ht.2.1.trans ((hZ i hi).1.trans (le_max_right _ _)), ht.2.2,
        by simpa [low, bin, h] using And.intro ht.1 ht.2.1⟩
  have hsum (j : ℕ × ℕ) (hj : j ∈ J) :
      (∑ i ∈ Z.filter (fun i => bin i = j), (mult i : ℝ)) ≤
        M * ((q:ℝ)*(if low j then UX else V j))^(ZeroDensityBlockSum.densityExponent (S0 j)) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    let R := Z.filter (fun k => bin k = bin i)
    have hV : 1 ≤ V (bin i) := hu.trans (heights i hi).1
    have hvmax := (heights i hi).2.1
    have hf (k : ℂ) (hk : k ∈ R) :
        |k.im| ≤ 4*V (bin i) ∧ S0 (bin i) ≤ k.re ∧ k.re ≤ 1 ∧
          Goldbach.regularizedL (1:DirichletCharacter ℂ q) k = 0 := by
      obtain ⟨hkZ, hkbin⟩ := Finset.mem_filter.mp hk
      exact ⟨hkbin ▸ (heights k hkZ).2.2.1, hkbin ▸ (hre k hkZ).2.1,
        (hZ k hkZ).2.2.1, (hZ k hkZ).2.2.2⟩
    have hkbudget := SeparatedToMultiplicity.slab_budget_of_slice R Complex.im mult hK
      (fun k hk => (hf k hk).1) (by
        intro t ht F hF hlocal
        exact (hslice q (1:DirichletCharacter ℂ q) t F (fun k hk => by
          have hZk := hZ k (Finset.mem_filter.mp (hF hk)).1
          exact ⟨hZk.2.1,hZk.2.2.1.trans (by norm_num),hlocal k hk⟩)).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith)) hS))
    have hmcoarse := SeparatedToMultiplicity.low_mass_le R Complex.im mult hK
      (show 0 ≤ 4*V (bin i) by positivity) (fun k hk => (hf k hk).1) hkbudget
    have hc : (∑ k ∈ R, (mult k:ℝ)) ≤ M*((q:ℝ)*V (bin i)) := by
      apply hmcoarse.trans
      calc
        _ ≤ (20*K)*((q:ℝ)*V (bin i)) := by
          have hg : (2*(4*V (bin i))+2) ≤ 20*((q:ℝ)*V (bin i)) := by
            have hh := le_mul_of_one_le_left (show 0 ≤ V (bin i) by positivity) hq
            linarith only [hh,hV]
          exact (mul_le_mul_of_nonneg_right hg hK).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa only [K, Vmax, UX, mul_assoc] using hMcoarse) (by positivity)
    have hd : 216*D*((q:ℝ)*V (bin i))^η ≤ M := by
      apply le_trans _ hMdensity
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hvmax (by positivity)) hη.le) (by positivity)
    have hh := hnorm q R (V (bin i)) (4*V (bin i)) (S0 (bin i)) M
      hV (by linarith) le_rfl (hre i hi).1 (hre i hi).2.2.2 (fun k hk => by
        obtain ⟨ha,hb,hc,hd⟩ := hf k hk
        exact ⟨hd,hb,hc,ha⟩) hc hd
    by_cases hz : heightBin UX i.im = 0
    · simpa [R, mult, low, bin, V, heightScale, hz] using hh
    · simpa [R, mult, low, bin, hz] using hh
  have hs := DyadicCorrectionAssembly.normalized_block J Z bin (fun i hi => Finset.mem_image_of_mem _ hi)
    mult (fun i => GoldbachTwistedMellin.additiveWeight (v:ZMod q) (1:DirichletCharacter ℂ q))
    (fun i => GoldbachTwistedMellin.transform a b (2*Real.pi*β) i)
    (fun i => i.re) (fun i => i.im) V S0 low hN hq hX hXN hB
    (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact (heights i hi).1)
    (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact (hre i hi).2.2.2)
    hδ.le hδ' hG hM hCw
    (fun i hi => ⟨(hZ i hi).2.1, (hre i hi).2.1, (hre i hi).2.2.1, (heights i hi).2.2.2⟩)
    (fun _ _ => ZeroDensityConductor.normalized_weight v (1:DirichletCharacter ℂ q) G (u9.Cn.ag4 (1:DirichletCharacter ℂ q)) hratio)
    (fun i hi hg => ((WindowModesSmallOrdinate.official_tapered_window (by linarith) ha hab hb i
      (by linarith [(hZ i hi).2.1]) (hZ i hi).2.2.1).1 hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (Real.sqrt_nonneg _)))
    (fun i hi hg => ((WindowModesSmallOrdinate.official_tapered_window (by linarith) ha hab hb i
      (by linarith [(hZ i hi).2.1]) (hZ i hi).2.2.1).2 hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (abs_nonneg _)))
    hsum
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact bin_card Z (fun i => i.re) (fun i => i.im) hδ hH
    (fun i hi => ⟨(hZ i hi).2.2.1, (hZ i hi).1⟩)

theorem bound (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ)
    (N X a b β H : ℝ),
    1 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X → 1 ≤ H →
    max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    (q:ℝ)*max (U (2*Real.pi*β) X) H ≤ N^10 →
    ‖∑ i ∈ GoldbachTwistedMellin.exceptionalZeros (1:DirichletCharacter ℂ q) H, GoldbachTwistedMellin.additiveWeight (v : ZMod q) (1:DirichletCharacter ℂ q) *
        ((analyticOrderNatAt (Goldbach.regularizedL (1:DirichletCharacter ℂ q)) i : ℂ) *
         GoldbachTwistedMellin.transform a b (2*Real.pi*β) i)‖ ≤
      C*N^(1+ε)/Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|)) := by
  let η := min (ε/14) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : 14*η ≤ ε := by linarith [min_le_left (ε/14) (1:ℝ)]
  obtain ⟨D, S, hD, hS, hblock⟩ := block lower upper hη hη1
  let D' := 216*D/125
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  let G₀ := 8+4/η
  let M₀ := 20*S*(Real.log 14+10/η)+125*1*D'
  let J₀ : ℝ := (⌊(1/2:ℝ)/η⌋₊+1:ℕ)
  let Cw := max 20 WindowModesSmallOrdinate.constant
  have hCw : 0 < Cw := (by norm_num : (0:ℝ) < 20).trans_le (le_max_left ..)
  have hJ₀ : 0 < J₀ := by dsimp [J₀]; positivity
  have hG₀ : 0 < G₀ := by dsimp [G₀]; positivity
  have hM₀ : 0 < M₀ := by
    dsimp [M₀]
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 14)
    positivity
  refine ⟨65536*J₀*(10/(η*Real.log 2)+2)*G₀*Cw*M₀, by positivity, ?_⟩
  intro q _ v N X a b β H hN hX hXN ha hab hb hH hB hA
  let B := max (q:ℝ) ((q:ℝ)*N*|β|)
  let V := max (U (2*Real.pi*β) X) H
  let G := G₀*N^η
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hV : 1 ≤ V := hH.trans (le_max_right ..)
  have hBpos : 0 < B := (zero_lt_one.trans_le hq).trans_le (le_max_left ..)
  have hqN : (q:ℝ) ≤ N := (le_max_left ..).trans <| hB.trans <| by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (5/12:ℝ) ≤ 1)
  have hHmax : H ≤ N^10 := calc
    _ ≤ V := le_max_right ..
    _ ≤ (q:ℝ)*V := le_mul_of_one_le_left (by positivity) hq
    _ ≤ _ := hA
  have hratio := (DeepThreeQuarters.totient_ratio_le_rpow hη q (NeZero.pos q)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqN hη.le) hG₀.le)
  obtain ⟨M, hM, hMcoarse, hMdensity, hMexact⟩ := NonprincipalBlockLoss.budget
    (D := D') (τ := 1) (Dτ := 1) hN hq hV hA hS.le hD' zero_le_one zero_le_one hη
    (by simpa only [one_mul] using Real.one_le_rpow hN hη.le)
  have hdensity : 216*D*((q:ℝ)*V)^η ≤ M := by
    convert hMdensity using 1 <;> dsimp [D'] <;> ring
  let Z := GoldbachTwistedMellin.exceptionalZeros (1:DirichletCharacter ℂ q) H
  have hZ (z : ℂ) (hz : z ∈ Z) : |z.im| ≤ H ∧ 1/2 ≤ z.re ∧ z.re ≤ 1 ∧
      Goldbach.regularizedL (1:DirichletCharacter ℂ q) z = 0 := by
    obtain ⟨hre,him,hzero⟩ :=
      (GoldbachTwistedMellin.mem_exceptionalZeros (1:DirichletCharacter ℂ q) H z).mp hz
    exact ⟨him,hre.le,by
      by_contra! ho
      exact GoldbachTwistedMellin.regularizedL_ne_zero_right _ ho hzero,hzero⟩
  have h := hblock q v Z N X a b β H η G M
    hN hX hXN ha hab hb hH hη hη1 hM hB hZ hratio hMcoarse hdensity
  apply h.trans
  apply (NonprincipalBlockLoss.absorb hN hBpos hH hHmax hη le_rfl hJ₀.le hG₀.le hCw.le
    hM₀.le (by positivity) hM le_rfl le_rfl hMexact.le).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)) (Real.sqrt_nonneg _)


theorem canonical_bound (lower : ZetaSeparatedBand (7/12) (3/4))
    (upper : ZetaSeparatedBand (3/4) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (v : (ZMod q)ˣ) (N X a b β : ℝ),
    256 ≤ N → 1 ≤ X → X ≤ N → X ≤ a → a+1 ≤ b → b+1 ≤ 2*X →
    (q:ℝ)^2 ≤ N → max (q:ℝ) ((q:ℝ)*N*|β|) ≤ N^(5/12:ℝ) →
    ‖GoldbachTwistedMellin.additiveWeight (v : ZMod q) (1:DirichletCharacter ℂ q) *
        GoldbachTwistedMellin.fixedZeroTerm (1:DirichletCharacter ℂ q) a b X (2*Real.pi*β)‖ ≤
      C*N^(1+ε)/Real.sqrt (max (q:ℝ) ((q:ℝ)*N*|β|)) := by
  classical
  obtain ⟨C,hC,hbound⟩ := bound lower upper hε
  refine ⟨C,hC,?_⟩
  intro q _ v N X a b β hN hX hXN ha hab hb hq hB
  let H := (2*X)^8
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hH : 1 ≤ H := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*X)
  have hA := NonprincipalArithmeticReplay.height_budget hN hX hXN hq' hq hB
  have h := hbound q v N X a b β H (by linarith) hX hXN ha hab hb hH hB hA
  simpa only [GoldbachTwistedMellin.fixedZeroTerm, GoldbachTwistedMellin.heightCut, Finset.mul_sum] using h

end PrincipalBlock
end

/- Source fragment: FrozenFromCorrection.lean -/
section
open Filter
open scoped BigOperators

namespace FrozenFromCorrection

noncomputable def sumThrough (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (u k : ℂ) *
    Complex.exp (((2*Real.pi*((k : ℝ)*t) : ℝ) : ℂ) * Complex.I)

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

noncomputable def B (n q : ℕ) (β : ℝ) : ℝ := max (q : ℝ) ((q : ℝ) * n * |β|)

theorem reduced_phase (n q : ℕ) (a : ℤ) (x : ℝ) (hq : 0 < q)
    (hc : a.natAbs.Coprime q) :
    ∃ r : ℕ, r < q ∧ r.Coprime q ∧
      ∀ u : ℕ → ℝ, sumThrough n u x =
        sumThrough n u ((r : ℝ) / q + (x - (a : ℝ) / q)) := by
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  let r := (a % (q : ℤ)).toNat
  have hr : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqi.ne')
  have hrl : r < q := by
    exact_mod_cast (show (r : ℤ) < (q : ℤ) by rw [hr]; exact Int.emod_lt_of_pos _ hqi)
  have hrc : r.Coprime q := by
    change r.gcd q = 1
    have hh := Int.gcd_emod a (q : ℤ)
    rw [← hr] at hh
    exact hh.trans hc
  have hdivInt : (r : ℤ) + (q : ℤ) * (a / (q : ℤ)) = a := by
    rw [hr]
    exact Int.emod_add_mul_ediv _ _
  have hdiv : (r : ℝ) + (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdivInt
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hshift : x = ((r : ℝ) / q + (x - (a : ℝ) / q)) +
      ((a / (q : ℤ) : ℤ) : ℝ) := by
    field_simp
    linarith only [hdiv]
  refine ⟨r, hrl, hrc, fun u => ?_⟩
  unfold sumThrough
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have harg : (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((k : ℝ) * ((r : ℝ) / q + (x - (a : ℝ) / q))) : ℝ) : ℂ) * Complex.I)
      + (((k : ℤ) * (a / (q : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    conv_lhs => rw [hshift]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem prime_power_error :
    ∃ T : ℕ, ∀ n ≥ T, ∀ t : ℝ,
      ‖sumThrough n ArithmeticFunction.vonMangoldt t - sumThrough n primeWeight t‖ ≤
        (n : ℝ)^(2/3 : ℝ) := by
  let w := primeWeight
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := sumThrough
  change ∃ T : ℕ, ∀ n ≥ T, ∀ t : ℝ,
    ‖S n ArithmeticFunction.vonMangoldt t - S n w t‖ ≤ (n : ℝ)^(2/3 : ℝ)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp_tendsto ht).bound
    (by norm_num : (0:ℝ) < 1/2)
  apply eventually_atTop.mp
  filter_upwards [hlog, eventually_ge_atTop (1:ℕ)] with n hl hn
  intro t
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hl' : Real.log (n:ℝ) ≤ 1/2 * (n:ℝ)^(1/6:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn'),
      abs_of_nonneg (Real.rpow_nonneg hpos.le (1/6:ℝ))] using hl
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,primeWeight,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ = ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) *
        E ((k:ℝ)*t)‖ := by simp only [S,sumThrough,E,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) *
        E ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,E,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,primeWeight,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ 2*Real.sqrt n*Real.log n := Chebyshev.psi_sub_theta_le hn'
    _ ≤ 2*Real.sqrt n*(1/2*(n:ℝ)^(1/6:ℝ)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow]
      calc 2 * (n:ℝ)^(1/2:ℝ) * (1/2*(n:ℝ)^(1/6:ℝ)) =
               (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/6:ℝ) := by ring
           _ = _ := by rw [←Real.rpow_add hpos]; norm_num



theorem frozen_of_correction
    (model : ℕ → ℕ → ℝ → ℂ) (corr : ℕ → ℕ → ℕ → ℝ → ℂ)
    (modelError : ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ, ∀ n ≥ T, ∀ a q : ℕ,
      0 < q → a.Coprime q → (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ,
      |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      ‖sumThrough n primeWeight ((a:ℝ)/q+β) - model n q β + corr n a q β‖ ≤
        K*(n:ℝ)^(19/24:ℝ))
    (modelBound : ∀ ε : ℝ, 0 < ε → ∀ n q : ℕ, 4 ≤ n → 0 < q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      ‖model n q β‖ ≤ (8+4/ε)*(n:ℝ)^ε*((n:ℝ)/B n q β))
    (correctionBound : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
      ∀ n ≥ T, ∀ a q : ℕ, a < q → 0 < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) →
      ‖corr n a q β‖ ≤ C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β))) :
    ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ n q : ℕ, T ≤ n → 2 ≤ n →
      ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ n → a.natAbs.Coprime q →
      |x - (a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) →
      max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|) ≤ (n:ℝ)^(5/12:ℝ) →
      ‖∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Complex.exp (((2*Real.pi*(k:ℝ)*x : ℝ):ℂ)*Complex.I)‖ ≤
        (n:ℝ)^η*(n:ℝ)/Real.sqrt (max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|)) := by
  intro η hη
  let δ := η/2
  have hδ : 0 < δ := half_pos hη
  obtain ⟨K,hK,T₀,hT₀⟩ := modelError
  obtain ⟨C,hC,T₁,hT₁⟩ := correctionBound δ hδ
  obtain ⟨T₂,hT₂⟩ := prime_power_error
  let A := 8+4/δ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n : ℕ in atTop, K+C+A+2 ≤ (n:ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp ht).eventually_ge_atTop _
  have hl : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by
    have hl' := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp_tendsto ht).bound
      (by norm_num : (0:ℝ) < 1)
    filter_upwards [hl', eventually_ge_atTop (1:ℕ)] with n hn hn1
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hnr),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (2/3:ℝ)),one_mul] using hn
  obtain ⟨Tp,hTp⟩ := eventually_atTop.mp (hp.and hl)
  refine ⟨max (max T₀ T₁) (max T₂ (max Tp 4)), ?_⟩
  intro n q hT _ a x hq hqn hcop hβ hb
  have hn₀ : T₀ ≤ n := by omega
  have hn₁ : T₁ ≤ n := by omega
  have hn₂ : T₂ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  obtain ⟨hp,hl⟩ := hTp n (by omega)
  let β := x-(a:ℝ)/q
  let b := B n q β
  have hn : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqs : (q:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) hn.le).2 (by exact_mod_cast hqn)
  have hb1 : 1 ≤ b := hq1.trans (le_max_left ..)
  have hbs : Real.sqrt b ≤ (n:ℝ)^(5/24:ℝ) := by
    calc
      _ ≤ Real.sqrt ((n:ℝ)^(5/12:ℝ)) := Real.sqrt_le_sqrt hb
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]; norm_num
  let F := (n:ℝ)/Real.sqrt b
  have hF : 0 ≤ F := div_nonneg hn.le (Real.sqrt_nonneg b)
  have hF' : (n:ℝ)^(19/24:ℝ) ≤ F := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hb1))).2
    calc
      _ ≤ (n:ℝ)^(19/24:ℝ)*(n:ℝ)^(5/24:ℝ) :=
        mul_le_mul_of_nonneg_left hbs (by positivity)
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have hsmall : (n:ℝ)^(2/3:ℝ) ≤ F :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hF'
  have hp1 : 1 ≤ (n:ℝ)^δ := Real.one_le_rpow hn1 hδ.le
  have hmain : (n:ℝ)/b ≤ F := by
    apply div_le_div_of_nonneg_left hn.le (Real.sqrt_pos.2 (zero_lt_one.trans_le hb1))
    exact Real.sqrt_le_self_iff.mpr (Or.inr hb1)
  obtain ⟨r,hr,hrc,period⟩ := reduced_phase n q a x hq hcop
  let y := (r:ℝ)/q+β
  let P := sumThrough n primeWeight y
  let M := model n q β
  let Z := corr n r q β
  let L := sumThrough n ArithmeticFunction.vonMangoldt x
  let S := ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℂ) *
    Complex.exp (((2*Real.pi*(k:ℝ)*x : ℝ):ℂ)*Complex.I)
  have hS : ‖S-L‖ ≤ (n:ℝ)^(2/3:ℝ) := by
    have hterm : S - L = -((ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (((2*Real.pi*((n:ℝ)*x) : ℝ):ℂ)*Complex.I)) := by
      unfold S L sumThrough
      simp only [Finset.sum_range_succ, mul_assoc]
      abel
    rw [hterm,norm_neg,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans hl
  have hL : ‖L-P‖ ≤ (n:ℝ)^(2/3:ℝ) := by
    have hh := hT₂ n hn₂ x
    rw [period primeWeight] at hh
    exact hh
  have hP := hT₀ n hn₀ r q hq hrc hqs β hβ
  have hM := modelBound δ hδ n q hn4 hq hqs β hβ
  have hZ := hT₁ n hn₁ r q hr hq hrc hqs β hβ hb
  have hsplit : S = (S-L) + (L-P) + (P-M+Z) + M - Z := by abel
  have hbound : ‖S‖ ≤ (n:ℝ)^(2/3:ℝ) + (n:ℝ)^(2/3:ℝ) +
      K*(n:ℝ)^(19/24:ℝ) + A*(n:ℝ)^δ*((n:ℝ)/b) + C*(n:ℝ)^δ*F := by
    conv_lhs => rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hS hL)) hP)) hM)) hZ)
  have hFpow : F ≤ (n:ℝ)^δ * F := le_mul_of_one_le_left hF hp1
  change ‖S‖ ≤ (n:ℝ)^η*(n:ℝ)/Real.sqrt b
  calc
    _ ≤ _ := hbound
    _ ≤ (K+C+A+2)*((n:ℝ)^δ*F) := by
      have he := hsmall.trans hFpow
      have hm := mul_le_mul_of_nonneg_left hmain
        (mul_nonneg hA (Real.rpow_nonneg hn.le δ))
      have hk := mul_le_mul_of_nonneg_left (hF'.trans hFpow) hK
      nlinarith only [he,hm,hk]
    _ ≤ (n:ℝ)^δ*((n:ℝ)^δ*F) := mul_le_mul_of_nonneg_right hp (mul_nonneg (by positivity) hF)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hn, show δ+δ = η by dsimp [δ]; ring]
      exact mul_div_assoc _ _ _ |>.symm
theorem model_log_absorb : ∃ T : ℕ, ∀ n ≥ T,
    (n:ℝ)^(3/4+2*(1/96):ℝ) * (1+Real.log (2*(n:ℝ)))^4 ≤
      81*(n:ℝ)^(19/24:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/192)).comp_tendsto ht).bound
    (by norm_num : (0:ℝ) < 1)
  have hone : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1
  apply eventually_atTop.mp
  filter_upwards [hl,hone,eventually_ge_atTop (1:ℕ)] with n hl hone hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hlog : Real.log (n:ℝ) ≤ (n:ℝ)^(1/192:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (Real.rpow_nonneg hpos.le (1/192:ℝ)),one_mul] using hl
  have hscale : 1+Real.log (2*(n:ℝ)) ≤ 3*(n:ℝ)^(1/192:ℝ) := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne']
    linarith only [Real.log_two_lt_d9,hone,hlog]
  have hnon : 0 ≤ 1+Real.log (2*(n:ℝ)) := by
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 2*(n:ℝ) by linarith)
    linarith
  calc
    _ ≤ (n:ℝ)^(3/4+2*(1/96):ℝ) * (3*(n:ℝ)^(1/192:ℝ))^4 := by gcongr
    _ = _ := by
      have hpow : ((n:ℝ)^(1/192:ℝ))^4 = (n:ℝ)^(1/48:ℝ) := by
        rw [← Real.rpow_ofNat, ← Real.rpow_mul hpos.le]
        norm_num
      rw [mul_pow, hpow, mul_left_comm, ← Real.rpow_add hpos]
      norm_num

end FrozenFromCorrection
end

/- Source fragment: FrozenFromCanonical.lean -/
section
open scoped BigOperators

namespace FrozenFromCorrection

private noncomputable def canonical (n a q : ℕ) (β : ℝ) : ℂ :=
  if h : q = 0 then 0 else
    @GoldbachTwistedMellin.canonicalCorrection q ⟨h⟩ n (a : ZMod q) β

private theorem canonicalModelError : ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ,
    ∀ n ≥ T, ∀ a q : ℕ, 0 < q → a.Coprime q → (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ,
      |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      ‖sumThrough n primeWeight ((a:ℝ)/q+β) - DeepThreeQuarters.rationalModel n q β +
        canonical n a q β‖ ≤ K*(n:ℝ)^(19/24:ℝ) := by
  obtain ⟨K,hK,hmodel⟩ := GoldbachTwistedMellin.rational_canonical_model
    (d := 1/96) (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := model_log_absorb
  refine ⟨K*81, by positivity, max T 64, ?_⟩
  intro n hn a q hq hc hs β hβ
  letI : NeZero q := ⟨hq.ne'⟩
  have h := hmodel n (by omega) a q hc hs β hβ
  calc
    _ ≤ K*((n:ℝ)^(3/4+2*(1/96):ℝ) * (1+Real.log (2*(n:ℝ)))^4) := by
      simpa only [canonical, dif_neg hq.ne', GoldbachTwistedMellin.logScale, mul_assoc,
        sumThrough, DeepThreeQuarters.weightedSum, primeWeight, DeepThreeQuarters.primeWeight] using h
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hT n (by omega)) hK.le

private theorem canonicalModelBound (ε : ℝ) (hε : 0 < ε) (n q : ℕ) (hn : 4 ≤ n)
    (hq : 0 < q) (hs : (q:ℝ) ≤ Real.sqrt n) (β : ℝ)
    (hβ : |β| ≤ 1/((q:ℝ)*Real.sqrt n)) :
    ‖DeepThreeQuarters.rationalModel n q β‖ ≤
      (8+4/ε)*(n:ℝ)^ε*((n:ℝ)/B n q β) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact DeepThreeQuarters.rational_term_le hε hq
    (hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hn1)))
    (lt_of_lt_of_le (by exact_mod_cast hq) (le_max_left ..))
    (DeepThreeQuarters.positiveGeometricSum_mul_B_le hn hq hβ)


theorem frozen_of_canonical
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
      ∀ n ≥ T, ∀ (a q : ℕ) [NeZero q], a < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) →
      ‖GoldbachTwistedMellin.canonicalCorrection n (a : ZMod q) β‖ ≤
        C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β))) :
    ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ n q : ℕ, T ≤ n → 2 ≤ n →
      ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ n → a.natAbs.Coprime q →
      |x - (a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) →
      max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|) ≤ (n:ℝ)^(5/12:ℝ) →
      ‖∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Complex.exp (((2*Real.pi*(k:ℝ)*x : ℝ):ℂ)*Complex.I)‖ ≤
        (n:ℝ)^η*(n:ℝ)/Real.sqrt (max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|)) := by
  apply frozen_of_correction _ _ canonicalModelError canonicalModelBound
  intro δ hδ
  obtain ⟨C,hC,T,hT⟩ := h δ hδ
  refine ⟨C,hC,T,?_⟩
  intro n hn a q har hq hc hs β hβ hb
  letI : NeZero q := ⟨hq.ne'⟩
  simpa only [canonical,dif_neg hq.ne'] using hT n hn a q har hc hs β hβ hb



theorem canonical_from_blocks
    (block : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
      ∀ n ≥ T, ∀ (a q : ℕ) [NeZero q], a < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) → ∀ l r : ℕ,
      1 ≤ l → l+1 ≤ r → r+1 ≤ 2*l → r ≤ n →
      ‖∑ χ : DirichletCharacter ℂ q, GoldbachTwistedMellin.additiveWeight (a : ZMod q) χ *
          ∑ z ∈ GoldbachTwistedMellin.exceptionalZeros χ (GoldbachTwistedMellin.heightCut l),
            (analyticOrderNatAt (Goldbach.regularizedL χ) z : ℂ) *
              GoldbachTwistedMellin.transform l r (2*Real.pi*β) z‖ ≤
        C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β))) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
      ∀ n ≥ T, ∀ (a q : ℕ) [NeZero q], a < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) →
      ‖GoldbachTwistedMellin.canonicalCorrection n (a : ZMod q) β‖ ≤
        C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β)) := by
  classical
  intro δ hδ
  obtain ⟨C,hC,T,hT⟩ := block (δ/2) (half_pos hδ)
  obtain ⟨P,hP⟩ := DyadicCorrectionAssembly.absorb_prefix_log (half_pos hδ)
  refine ⟨9*C,by positivity,max 4 (max P T),?_⟩
  intro n hn a q _ ha hc hq β hβ hb
  have hn4 : 4 ≤ n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let z := fun p : ℕ × ℕ => ∑ χ : DirichletCharacter ℂ q,
    GoldbachTwistedMellin.additiveWeight (a : ZMod q) χ *
      GoldbachTwistedMellin.fixedZeroTerm χ p.1 p.2 p.1 (2*Real.pi*β)
  let F := (n:ℝ)/Real.sqrt (B n q β)
  have hF : 0 ≤ F := div_nonneg hnR.le (Real.sqrt_nonneg _)
  let D := C*(n:ℝ)^(δ/2)*F
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hnR.le _)) hF
  have hblock (p : ℕ × ℕ) (hp : p ∈ GoldbachTwistedMellin.prefixBlocks (n-2)) : ‖z p‖ ≤ D := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := GoldbachTwistedMellin.prefixBlocks_valid hp
    exact hT n (by omega) a q ha hc hq β hβ hb p.1 p.2 h₁ h₂ h₃ (by omega)
  have hsum := GoldbachTwistedMellin.dyadic_prefix_corrected (fun _ => (0 : ℂ)) z n
    (by omega) D (fun _ _ => by simpa using hD) (fun p hp => by simpa using hblock p hp)
  have hcount := (GoldbachTwistedMellin.dyadic_count_le hn4).trans (hP n (by omega))
  change ‖((GoldbachTwistedMellin.prefixBlocks (n-2)).map z).sum‖ ≤ _
  calc
    _ ≤ ((Nat.log 2 (n-2):ℝ)+1)*D := by simpa using hsum
    _ ≤ (9*(n:ℝ)^(δ/2))*D := mul_le_mul_of_nonneg_right hcount hD
    _ = _ := by
      change (9*(n:ℝ)^(δ/2))*(C*(n:ℝ)^(δ/2)*F) = 9*C*(n:ℝ)^δ*F
      calc
        _ = 9*C*((n:ℝ)^(δ/2)*(n:ℝ)^(δ/2))*F := by ring
        _ = _ := by rw [← Real.rpow_add hnR, show δ/2+δ/2 = δ by ring]

section SplitBlock

private noncomputable def blockTerm {q : ℕ} [NeZero q] (a : ℕ) (l r : ℕ)
    (β : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  GoldbachTwistedMellin.additiveWeight (a : ZMod q) χ *
    GoldbachTwistedMellin.fixedZeroTerm χ l r l (2*Real.pi*β)

private def BlockBudget (which : ∀ (q : ℕ) [NeZero q], ℕ → ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
    ∀ n ≥ T, ∀ (a q : ℕ) [NeZero q], a < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) → ∀ l r : ℕ,
      1 ≤ l → l+1 ≤ r → r+1 ≤ 2*l → r ≤ n →
      ‖which q a l r β‖ ≤ C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β))

theorem canonical_from_split_blocks
    (principal : BlockBudget (fun q _ a l r β => blockTerm (q := q) a l r β 1))
    (nonprincipal : BlockBudget (fun q _ a l r β =>
      ∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, blockTerm a l r β χ.val)) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ,
      ∀ n ≥ T, ∀ (a q : ℕ) [NeZero q], a < q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → ∀ β : ℝ, |β| ≤ 1/((q:ℝ)*Real.sqrt n) →
      B n q β ≤ (n:ℝ)^(5/12:ℝ) →
      ‖GoldbachTwistedMellin.canonicalCorrection n (a : ZMod q) β‖ ≤
        C*(n:ℝ)^δ*((n:ℝ)/Real.sqrt (B n q β)) := by
  classical
  apply canonical_from_blocks
  intro δ hδ
  obtain ⟨C₁,hC₁,T₁,hT₁⟩ := principal δ hδ
  obtain ⟨C₂,hC₂,T₂,hT₂⟩ := nonprincipal δ hδ
  refine ⟨C₁+C₂,by positivity,max T₁ T₂,?_⟩
  intro n hn a q _ ha hc hq β hβ hb l r hl hlr hr hrn
  have hp := hT₁ n (by omega) a q ha hc hq β hβ hb l r hl hlr hr hrn
  have hn' := hT₂ n (by omega) a q ha hc hq β hβ hb l r hl hlr hr hrn
  let f : DirichletCharacter ℂ q → ℂ := blockTerm a l r β
  have he : (∑ χ : DirichletCharacter ℂ q, f χ) =
      f 1 + ∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, f χ.val := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ (1:DirichletCharacter ℂ q))]
    congr 1
    have hmem : ∀ i ∈ (Finset.univ.erase (1:DirichletCharacter ℂ q)), i ≠ 1 :=
      fun i hi => (Finset.mem_erase.mp hi).1
    rw [← Finset.sum_subtype_of_mem f hmem]
    congr 1
    ext j
    simp [j.property]
  change ‖∑ χ : DirichletCharacter ℂ q, f χ‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hp hn').trans_eq (by ring))

private def FrozenGoal : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ n q : ℕ, T ≤ n → 2 ≤ n →
    ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ n → a.natAbs.Coprime q →
    |x - (a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) →
    max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|) ≤ (n:ℝ)^(5/12:ℝ) →
    ‖∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℂ) *
        Complex.exp (((2*Real.pi*(k:ℝ)*x : ℝ):ℂ)*Complex.I)‖ ≤
      (n:ℝ)^η*(n:ℝ)/Real.sqrt (max (q:ℝ) ((q:ℝ)*(n:ℝ)*|x-(a:ℝ)/q|))

theorem frozen_of_split_blocks
    (principal : BlockBudget (fun q _ a l r β => blockTerm (q := q) a l r β 1))
    (nonprincipal : BlockBudget (fun q _ a l r β =>
      ∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, blockTerm a l r β χ.val)) : FrozenGoal :=
  frozen_of_canonical (canonical_from_split_blocks principal nonprincipal)



theorem frozen_from_two_zeta_bands
    (lower : PrincipalDensityAssembly.ZetaSeparatedBand (7/12) (3/4))
    (upper : PrincipalDensityAssembly.ZetaSeparatedBand (3/4) 1) : FrozenGoal := by
  apply frozen_of_split_blocks
  · intro δ hδ
    obtain ⟨C,hC,hbound⟩ := PrincipalBlock.canonical_bound lower upper hδ
    refine ⟨C,hC.le,256,?_⟩
    intro n hn a q _ _ hc hq β _ hb l r hl hlr hr hrn
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hh := hbound q (ZMod.unitOfCoprime a hc) n l l r β
      (by exact_mod_cast hn) (by exact_mod_cast hl) (by exact_mod_cast (show l ≤ n by omega)) le_rfl
      (by exact_mod_cast hlr) (by exact_mod_cast hr)
      ((Real.le_sqrt (Nat.cast_nonneg q) hnR.le).mp hq) hb
    have hpow : (n:ℝ)^(1+δ) = (n:ℝ)^δ*n := by rw [Real.rpow_add hnR,Real.rpow_one,mul_comm]
    simpa only [blockTerm,ZMod.coe_unitOfCoprime,hpow,mul_div_assoc,mul_assoc,B] using hh
  · intro δ hδ
    obtain ⟨C,hC,hbound⟩ := NonprincipalBlock.canonical_bound hδ
    refine ⟨C,hC.le,256,?_⟩
    intro n hn a q _ _ hc hq β _ hb l r hl hlr hr hrn
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hh := hbound q (ZMod.unitOfCoprime a hc) n l l r β
      (by exact_mod_cast hn) (by exact_mod_cast hl) (by exact_mod_cast (show l ≤ n by omega)) le_rfl
      (by exact_mod_cast hlr) (by exact_mod_cast hr)
      ((Real.le_sqrt (Nat.cast_nonneg q) hnR.le).mp hq) hb
    have hpow : (n:ℝ)^(1+δ) = (n:ℝ)^δ*n := by rw [Real.rpow_add hnR,Real.rpow_one,mul_comm]
    simpa only [blockTerm,ZMod.coe_unitOfCoprime,hpow,mul_div_assoc,mul_assoc,B] using hh

end SplitBlock

end FrozenFromCorrection
end

/- Source fragment: PrincipalGaussianShift.lean -/
section
namespace PrincipalGaussianShift

open Complex MeasureTheory

noncomputable def regularNumerator (ρ Y w : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1 (ρ + w) * Complex.exp (w^2) * Y^w

noncomputable def shiftedNumerator (ρ Y z : ℂ) : ℂ :=
  dslope (regularNumerator ρ Y) 0 ((1 - ρ) + z)

noncomputable def originalIntegrand (ρ Y w : ℂ) : ℂ :=
  riemannZeta (ρ + w) * Complex.exp (w^2) * Y^w / w

theorem regularized_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hs, DirichletCharacter.LFunction_modOne_eq]

theorem regularized_one : DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1 := by
  simp [DirichletCharacter.LFunctionTrivChar₁]

theorem regularNumerator_zero (ρ Y : ℂ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) : regularNumerator ρ Y 0 = 0 := by
  simp [regularNumerator, regularized_eq hρ, hz]

theorem differentiable_regularNumerator (ρ Y : ℂ) (hY : Y ≠ 0) :
    Differentiable ℂ (regularNumerator ρ Y) := by
  exact (((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).comp
    (differentiable_id.const_add ρ)).mul
    (Complex.differentiable_exp.comp (differentiable_id.pow 2))).mul
    (differentiable_id.const_cpow (Or.inl hY))

theorem analytic_shiftedNumerator (ρ Y : ℂ) (hY : Y ≠ 0) (z : ℂ) :
    AnalyticAt ℂ (shiftedNumerator ρ Y) z := by
  exact (((differentiable_regularNumerator ρ Y hY).analyticAt ((1 - ρ) + z)).dslope 0).comp
    (analyticAt_const.add analyticAt_id)

theorem dslope_regularNumerator_eq (ρ Y w : ℂ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (hw : w ≠ 0) :
    dslope (regularNumerator ρ Y) 0 w = regularNumerator ρ Y w / w := by
  rw [dslope_of_ne _ hw, slope_def_field, regularNumerator_zero ρ Y hρ hz,
    sub_zero, sub_zero]

theorem shiftedIntegrand_eq (ρ Y z : ℂ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (h₀ : (1 - ρ) + z ≠ 0) (hp : z ≠ 0) :
    shiftedNumerator ρ Y z / z = originalIntegrand ρ Y ((1 - ρ) + z) := by
  have hs : ρ + ((1 - ρ) + z) ≠ 1 := by
    rw [show ρ + ((1 - ρ) + z) = 1 + z by ring]
    exact fun h => hp (add_left_cancel (h.trans (add_zero 1).symm))
  rw [shiftedNumerator, dslope_regularNumerator_eq _ _ _ hρ hz h₀,
    regularNumerator, regularized_eq hs, originalIntegrand]
  rw [show ρ + ((1 - ρ) + z) - 1 = z by ring]
  field_simp

theorem shiftedNumerator_zero (ρ Y : ℂ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) :
    shiftedNumerator ρ Y 0 =
      Complex.exp ((1 - ρ)^2) * Y^(1 - ρ) / (1 - ρ) := by
  rw [shiftedNumerator, add_zero, dslope_regularNumerator_eq _ _ _ hρ hz
    (sub_ne_zero.mpr hρ.symm), regularNumerator]
  rw [show ρ + (1 - ρ) = 1 by ring, regularized_one, one_mul]

noncomputable def verticalPoint (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I



theorem verticalIntegral_eq (ρ Y : ℂ) (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0)
    (c : ℝ) (hc : c ≠ 0) (hp : c ≠ (1 - ρ).re) :
    (∫ t : ℝ, originalIntegrand ρ Y (verticalPoint c t)) =
      ∫ t : ℝ, shiftedNumerator ρ Y (verticalPoint (c - (1 - ρ).re) t) /
        verticalPoint (c - (1 - ρ).re) t := by
  let p : ℂ := 1 - ρ
  change c ≠ p.re at hp
  let f (t : ℝ) : ℂ :=
    shiftedNumerator ρ Y (verticalPoint (c - p.re) t) /
      verticalPoint (c - p.re) t
  change _ = ∫ t : ℝ, f t
  calc
    _ = ∫ t : ℝ, f (t - p.im) := by
      apply integral_congr_ae
      filter_upwards [] with t
      let z := verticalPoint (c - p.re) (t - p.im)
      have he : p + z = verticalPoint c t := by
        apply Complex.ext <;> simp [z, verticalPoint]
      have h₀ : p + z ≠ 0 := by
        rw [he]
        intro h
        exact hc (by simpa [verticalPoint] using congrArg Complex.re h)
      have hzp : z ≠ 0 := by
        intro h
        exact hp (sub_eq_zero.mp (by simpa [z, verticalPoint] using congrArg Complex.re h))
      change originalIntegrand ρ Y (verticalPoint c t) = shiftedNumerator ρ Y z / z
      rw [← he]
      exact (shiftedIntegrand_eq ρ Y z hρ hz h₀ hzp).symm
    _ = _ := by simpa [sub_eq_add_neg] using integral_add_right_eq_self f (-p.im)



theorem detector_contours (ρ Y : ℂ) (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0)
    (hσ₀ : 0 < ρ.re)
    (hContour :
      (∫ t : ℝ, shiftedNumerator ρ Y (verticalPoint ρ.re t) /
          verticalPoint ρ.re t) -
      (∫ t : ℝ, shiftedNumerator ρ Y (verticalPoint (-3/2) t) /
          verticalPoint (-3/2) t) = (2 * (Real.pi : ℂ)) * shiftedNumerator ρ Y 0) :
    (∫ t : ℝ, originalIntegrand ρ Y (verticalPoint 1 t)) -
      (∫ t : ℝ, originalIntegrand ρ Y (verticalPoint (-ρ.re - 1/2) t)) =
      (2 * (Real.pi : ℂ)) * (Complex.exp ((1 - ρ)^2) * Y^(1 - ρ) / (1 - ρ)) := by
  have hp : (1 - ρ).re = 1 - ρ.re := by simp
  have hr₀ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hrp : (1 : ℝ) ≠ (1 - ρ).re := by rw [hp]; linarith
  have hl₀ : -ρ.re - 1/2 ≠ 0 := by linarith
  have hlp : -ρ.re - 1/2 ≠ (1 - ρ).re := by rw [hp]; linarith
  rw [verticalIntegral_eq ρ Y hρ hz 1 hr₀ hrp,
    verticalIntegral_eq ρ Y hρ hz (-ρ.re - 1/2) hl₀ hlp]
  rw [show 1 - (1 - ρ).re = ρ.re by rw [hp]; ring,
    show -ρ.re - 1/2 - (1 - ρ).re = -3/2 by rw [hp]; ring,
    hContour, shiftedNumerator_zero ρ Y hρ hz]

end PrincipalGaussianShift
end

/- Source fragment: PrincipalGaussianEnvelope.lean -/
section
namespace PrincipalGaussianShift

open Complex MeasureTheory Set

theorem verticalPoint_re (u t : ℝ) : (verticalPoint u t).re = u := by
  simp [verticalPoint, Complex.mul_re]

theorem verticalPoint_im (u t : ℝ) : (verticalPoint u t).im = t := by
  simp [verticalPoint, Complex.mul_im]

theorem regularized_eq_zeta₁ (s : ℂ) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = riemannZeta₁ s := by
  by_cases hs : s = 1
  · subst s
    rw [regularized_one, riemannZeta₁_one]
  · rw [regularized_eq hs, riemannZeta_eq_inv_sub_mul hs, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]



theorem shifted_gaussian_bound (ρ : ℂ) (Y K : ℝ)
    (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0) (hσ₀ : 0 < ρ.re) (hσ₁ : ρ.re ≤ 1)
    (hY : 1 ≤ Y) (hK : 0 ≤ K)
    (hGrowth : ∀ s : ℂ, -1 ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta₁ s‖ ≤ Real.exp (K * (1 + ‖s‖))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ uIcc (-3/2) ρ.re, ∀ t : ℝ,
      ‖shiftedNumerator ρ (Y : ℂ) (verticalPoint u t)‖ ≤
        C * Real.exp (-(t^2)/2) := by
  let p : ℂ := 1 - ρ
  let R : ℝ := |p.im| + 2
  let D : ℝ := K + 2 * |p.im|
  let E : ℝ := 3*K + 4 + D^2/2
  have hY₀ : 0 < Y := by linarith
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀.ne'
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hi : (-3/2 : ℝ) ≤ ρ.re := by linarith
  let f (x : ℝ × ℝ) : ℝ :=
    ‖shiftedNumerator ρ (Y : ℂ) (verticalPoint x.1 x.2)‖ *
      Real.exp (x.2^2/2)
  have hf : Continuous f := by
    have hF : Continuous (shiftedNumerator ρ (Y : ℂ)) :=
      continuous_iff_continuousAt.mpr (fun z =>
        (analytic_shiftedNumerator ρ (Y : ℂ) hYc z).continuousAt)
    exact ((hF.comp (show Continuous (fun x : ℝ × ℝ =>
      verticalPoint x.1 x.2) from by unfold verticalPoint; fun_prop)).norm).mul (by fun_prop)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc :
     IsCompact (Icc (-3/2 : ℝ) ρ.re ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
       hf.continuousOn
  refine ⟨max M (Y * Real.exp E), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro u hu t
  rw [uIcc_of_le hi] at hu
  by_cases ht : |t| ≤ R
  · have hb := hM (u,t) ⟨hu, abs_le.mp ht⟩
    rw [Real.norm_eq_abs] at hb
    have hn : 0 ≤ f (u,t) := by dsimp [f]; positivity
    rw [abs_of_nonneg hn] at hb
    have hp := mul_le_mul_of_nonneg_right
      (hb.trans (le_max_left M (Y * Real.exp E))) (Real.exp_nonneg (-(t^2)/2))
    change (_ * Real.exp (t^2/2)) * Real.exp (-(t^2)/2) ≤ _ at hp
    rw [mul_assoc, ← Real.exp_add, show t^2/2 + -(t^2)/2 = 0 by ring,
      Real.exp_zero, mul_one] at hp
    exact hp
  · let z := verticalPoint u t
    let w := p + z
    have hzre : z.re = u := verticalPoint_re u t
    have hzim : z.im = t := verticalPoint_im u t
    have hwre : w.re = 1 - ρ.re + u := by simp [w,p,hzre]
    have hwim : w.im = p.im + t := by simp [w,hzim]
    have hwheight : 1 ≤ |w.im| := by
      rw [hwim]
      have hh := abs_add_le (p.im + t) (-p.im)
      rw [show p.im + t + -p.im = t by ring, abs_neg] at hh
      have hn : |t| > |p.im| + 2 := lt_of_not_ge ht
      linarith
    have hden : 1 ≤ ‖w‖ := hwheight.trans (Complex.abs_im_le_norm w)
    have hw : w ≠ 0 := by
      intro h
      simp [h] at hden
      linarith
    have heq : ρ + w = 1 + z := by dsimp [w,p]; ring
    have hre : (1 + z).re = 1 + u := by simp [hzre]
    have him : (1 + z).im = t := by simp [hzim]
    have hT : 1 ≤ |t| := by
      have hn : |t| > |p.im| + 2 := lt_of_not_ge ht
      linarith [abs_nonneg p.im]
    have hsR : ‖1+z‖ ≤ 2 + |t| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre,him]
      have hh : |1 + u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    have hζ : ‖riemannZeta₁ (1+z)‖ ≤ Real.exp (K*(3+|t|)) :=
      (hGrowth (1+z) (by rw [hre]; linarith [hu.1]) (by rwa [him])).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hK))
    have hww : |w.re| ≤ 2 := by
      rw [hwre]
      exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsq : w.re^2 ≤ 4 := by
      have h := mul_nonneg (show 0 ≤ 2-w.re by linarith [(abs_le.mp hww).2])
        (show 0 ≤ 2+w.re by linarith [(abs_le.mp hww).1])
      nlinarith
    have hGauss : ‖Complex.exp (w^2)‖ ≤
        Real.exp (4 + 2 * |p.im| * |t| - t^2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hc : -(p.im*t) ≤ |p.im| * |t| := by
        rw [← abs_mul]
        exact neg_le_abs _
      simp only [pow_two, Complex.mul_re]
      rw [hwim]
      nlinarith [sq_nonneg p.im]
    have hpower : ‖(Y:ℂ)^w‖ ≤ Y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY₀]
      calc
        _ ≤ Y ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hY
          rw [hwre]
          linarith [hu.2]
        _ = _ := Real.rpow_one Y
    have hE : K * (3+|t|) + (4+2 * |p.im| * |t|-t^2) ≤ E - t^2/2 := by
      dsimp [E,D]
      nlinarith only [sq_nonneg (|t|-(K+2*|p.im|)), sq_abs t]
    change ‖dslope (regularNumerator ρ (Y:ℂ)) 0 w‖ ≤ _
    rw [dslope_regularNumerator_eq _ _ _ hρ hz hw, norm_div]
    calc
      _ ≤ ‖regularNumerator ρ (Y:ℂ) w‖ := div_le_self (norm_nonneg _) hden
      _ ≤ Real.exp (K*(3+|t|)) * Real.exp (4+2 * |p.im| * |t|-t^2) * Y := by
        rw [regularNumerator, heq, regularized_eq_zeta₁, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hζ hGauss (norm_nonneg _) (Real.exp_nonneg _))
          hpower (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (E-t^2/2) * Y := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE) hY₀.le
      _ = (Y*Real.exp E) * Real.exp (-(t^2)/2) := by
        rw [show E - t^2/2 = E + (-(t^2)/2) by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end PrincipalGaussianShift
end

/- Source fragment: PrincipalGaussianSjBridge.lean -/
section
namespace PrincipalGaussianShift

open Complex MeasureTheory Set


theorem principalContours (ρ : ℂ) (Y : ℝ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (hσ₀ : 0 < ρ.re) (hσ₁ : ρ.re ≤ 1) (hY : 1 ≤ Y) :
    (∫ t : ℝ, originalIntegrand ρ (Y : ℂ) (verticalPoint 1 t)) -
      (∫ t : ℝ, originalIntegrand ρ (Y : ℂ) (verticalPoint (-ρ.re - 1/2) t)) =
      (2 * (Real.pi : ℂ)) * (Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ) / (1 - ρ)) := by
  obtain ⟨K, hK, hg⟩ := GoldbachShortInterval.zeta_regular_horizontal_growth
  obtain ⟨C, _, hC⟩ := shifted_gaussian_bound ρ Y K hρ hz hσ₀ hσ₁ hY
    (zero_le_one.trans hK) hg
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact detector_contours ρ (Y : ℂ) hρ hz hσ₀
    (dK.ahg (shiftedNumerator ρ (Y : ℂ)) (-3/2) ρ.re C (by norm_num) hσ₀
      (fun z _ => analytic_shiftedNumerator ρ (Y : ℂ) hYc z) hC)


theorem principalSj (ρ : ℂ) (Y : ℝ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (hσ₀ : 0 < ρ.re) (hσ₁ : ρ.re ≤ 1) (hY : 1 ≤ Y) :
    (∑' n : ℕ,
      LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ 1) (m : ZMod 1)) ρ n *
        dK.jA ((n : ℝ)/Y)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ, originalIntegrand ρ (Y : ℂ) (verticalPoint (-ρ.re - 1/2) t)) +
      Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ) / (1 - ρ) := by
  have hRight := dK.ahB (1 : DirichletCharacter ℂ 1) ρ hσ₀ Y (by linarith)
  simp only [DirichletCharacter.LFunction_modOne_eq] at hRight
  rw [← hRight]
  change (2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, originalIntegrand ρ (Y : ℂ) (verticalPoint 1 t)) = _
  rw [eq_add_of_sub_eq (principalContours ρ Y hρ hz hσ₀ hσ₁ hY), mul_add, ← mul_assoc]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [inv_mul_cancel₀ hπ, one_mul]
  exact add_comm _ _


theorem principalVY (ρ : ℂ) (Y : ℝ) (hρ : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (hσ₀ : 7/12 ≤ ρ.re) (hσ₁ : ρ.re ≤ 1) (hY : 1 ≤ Y) :
    (∑' n : ℕ,
      LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ 1) (m : ZMod 1)) ρ n *
        dK.jA ((n : ℝ)/Y)) =
      (∑' n : ℕ,
        LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ 1) (m : ZMod 1)) (1-ρ) n *
          dK.pC (1 : DirichletCharacter ℂ 1) ρ ((n : ℝ)*Y)) +
      Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ) / (1 - ρ) := by
  rw [principalSj ρ Y hρ hz (by linarith) hσ₁ hY]
  have hd := aoq.U4 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one ρ hσ₀ hσ₁ Y (by linarith)
  simpa only [originalIntegrand, verticalPoint, aZ.dY,
    DirichletCharacter.LFunction_modOne_eq, inv_one] using
    congrArg (fun a : ℂ => a + Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ) / (1 - ρ)) hd

end PrincipalGaussianShift
end

/- Source fragment: PrincipalGaussianPole.lean -/
section
namespace PrincipalGaussianPole


theorem norm_residue (Y : ℝ) (hY : 0 < Y) (M ρ : ℂ) :
    ‖M * Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ)‖ =
      ‖M‖ * Real.exp ((1 - ρ.re)^2 - ρ.im^2) * Y^(1 - ρ.re) := by
  rw [norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hY]
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, zero_sub, neg_mul_neg]



theorem norm_residue_le (Y : ℝ) (hY : 0 < Y) (M ρ : ℂ) (L : ℝ)
    (hσ₀ : 0 ≤ ρ.re) (hσ₁ : ρ.re ≤ 1)
    (hsize : ‖M‖ * Y^(1 - ρ.re) ≤ Real.exp L) :
    ‖M * Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ)‖ ≤
      Real.exp (1 + L - ρ.im^2) := by
  rw [norm_residue Y hY]
  have hsq : (1 - ρ.re)^2 ≤ 1 := by
    nlinarith [mul_nonneg hσ₀ (sub_nonneg.mpr hσ₁)]
  have hexp := Real.exp_le_exp.mpr
    (show (1 - ρ.re)^2 - ρ.im^2 ≤ 1 - ρ.im^2 by linarith)
  calc
    _ = (‖M‖ * Y^(1 - ρ.re)) * Real.exp ((1 - ρ.re)^2 - ρ.im^2) := by ring
    _ ≤ Real.exp L * Real.exp (1 - ρ.im^2) :=
      mul_le_mul hsize hexp (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add, show L + (1 - ρ.im^2) = 1 + L - ρ.im^2 by ring]



theorem norm_detector_pole_le (Y : ℝ) (hY : 0 < Y) (M ρ : ℂ) (L : ℝ)
    (hσ₀ : 0 ≤ ρ.re) (hσ₁ : ρ.re ≤ 1) (hγ : 1 ≤ |ρ.im|)
    (hsize : ‖M‖ * Y^(1 - ρ.re) ≤ Real.exp L) :
    ‖(M * Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ)) / (1 - ρ)‖ ≤
      Real.exp (1 + L - ρ.im^2) := by
  have hdenom : 1 ≤ ‖(1 : ℂ) - ρ‖ := by
    have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h
    exact hγ.trans h
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hdenom).trans
    (norm_residue_le Y hY M ρ L hσ₀ hσ₁ hsize)

end PrincipalGaussianPole
end

/- Source fragment: PrincipalDetectorPoleBudget.lean -/
section
namespace PrincipalGaussianPole



theorem pole_le_one_over_thirty_two
    (N Y : ℝ) (M ρ : ℂ) (hN : 0 < N) (hY : 0 < Y)
    (hlog : 10 ≤ Real.log N) (hγ : Real.log N ≤ |ρ.im|)
    (hσ₀ : 0 ≤ ρ.re) (hσ₁ : ρ.re ≤ 1)
    (hsize : ‖M‖ * Y^(1 - ρ.re) ≤ N^6) :
    ‖(M * Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ)) / (1 - ρ)‖ ≤ 1/32 := by
  have hs : ‖M‖ * Y^(1 - ρ.re) ≤ Real.exp (6 * Real.log N) := by
    rw [show (6 : ℝ) * Real.log N = (↑(6 : ℕ) : ℝ) * Real.log N by norm_num,
      Real.exp_nat_mul, Real.exp_log hN]
    exact hsize
  have hγ₁ : 1 ≤ |ρ.im| := by linarith
  have hγ₂ : (Real.log N)^2 ≤ ρ.im^2 := by
    rw [← sq_abs ρ.im]
    exact pow_le_pow_left₀ (by linarith) hγ 2
  have hm := mul_nonneg (show 0 ≤ Real.log N - 10 by linarith)
    (show 0 ≤ Real.log N + 4 by linarith)
  have h : 1 + 6 * Real.log N - ρ.im^2 ≤ -31 := by nlinarith
  calc
    _ ≤ Real.exp (1 + 6 * Real.log N - ρ.im^2) :=
      norm_detector_pole_le Y hY M ρ _ hσ₀ hσ₁ hγ₁ hs
    _ ≤ Real.exp (-31) := Real.exp_le_exp.mpr h
    _ ≤ _ := by
      rw [Real.exp_neg]
      simpa only [one_div] using
        (one_div_le_one_div_of_le (show (0 : ℝ) < 32 by norm_num)
          (show (32 : ℝ) ≤ Real.exp 31 by linarith [Real.add_one_le_exp (31 : ℝ)]))

theorem detector_scale_pole_bound
    (N Y : ℝ) (M ρ : ℂ) (hN : 0 < N) (hY : 1 ≤ Y) (hYn : Y ≤ N^5)
    (hM : ‖M‖ ≤ N) (hlog : 10 ≤ Real.log N) (hγ : Real.log N ≤ |ρ.im|)
    (hσ₀ : 0 ≤ ρ.re) (hσ₁ : ρ.re ≤ 1) :
    ‖(M * Complex.exp ((1 - ρ)^2) * (Y : ℂ)^(1 - ρ)) / (1 - ρ)‖ ≤ 1/32 := by
  apply pole_le_one_over_thirty_two N Y M ρ hN (by linarith) hlog hγ hσ₀ hσ₁
  have hYpow : Y^(1 - ρ.re) ≤ Y := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hY (show 1-ρ.re ≤ 1 by linarith)
  calc
    _ ≤ N * N^5 := mul_le_mul hM (hYpow.trans hYn) (by positivity) hN.le
    _ = _ := by ring

end PrincipalGaussianPole
end

/- Source fragment: PrincipalDetectorSe.lean -/
section
namespace PrincipalGaussianShift

open Complex DirichletCharacter Finset Filter MeasureTheory OAI.Ostmann aZ dK
open scoped BigOperators Classical

noncomputable def pole (s : ℂ) (Y : ℝ) : ℂ :=
  Complex.exp ((1 - s)^2) * (Y : ℂ)^(1 - s) / (1 - s)

noncomputable def shortValue (K X : ℕ) (Y : ℝ) (s : ℂ) : ℝ :=
  ‖dK.jt (1 : DirichletCharacter ℂ 1) K X (dK.fF K X (fun m => dK.jA ((m : ℝ)/Y))) s‖

noncomputable def dualValue (K X : ℕ) (Y θ : ℝ) (s : ℂ) : ℝ :=
  (aoq.fO * Y^(1/2-θ) * (X : ℝ)^(θ-1/2)) * dK.p7 (1 : DirichletCharacter ℂ 1) K X θ s

noncomputable def detectorTails (K X J : ℕ) (Y θ : ℝ) (s : ℂ) : ℝ :=
  (dK.e5 J * ((K : ℝ)/Y)^(J : ℝ)) * (K : ℝ)^2 +
  (K : ℝ) * (dK.e5 J * Y^(J : ℝ) * (X : ℝ)^(1-s.re-(J : ℝ))) +
  (K : ℝ) * ((dK.jo J * (1+|s.im|)^(J+1) * Y^(-(J : ℝ)-s.re-1/2)) *
    (X : ℝ)^(-(J : ℝ)-1/2)) +
  2 * (aoq.fO * Y^(1/2-θ) * (X : ℝ)^(θ-1/2)) *
    (((K : ℝ)/(X : ℝ))^(θ-1/2)) * (K : ℝ)^2

theorem norm_principal_mollifier (K : ℕ) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖V1u K (1 : DirichletCharacter ℂ 1) s‖ ≤ (K : ℝ) := by
  unfold V1u
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Icc 1 K, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        norm_cast
        exact ArithmeticFunction.abs_moebius_le_one
      rw [norm_div, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      apply (div_le_div_of_nonneg_right
        (mul_le_mul (DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) _) hμ (norm_nonneg _) zero_le_one)
        (Real.rpow_nonneg (by positivity) s.re)).trans
      rw [one_mul]
      exact (div_le_one (Real.rpow_pos_of_pos (by positivity) s.re)).mpr
        (Real.one_le_rpow hnr hs)
    _ = _ := by simp [Nat.card_Icc]



theorem principalSe (s : ℂ) (h₁ : s ≠ 1) (hz : riemannZeta s = 0)
    (θ Y : ℝ) (hθ : 7/12 ≤ θ) (hθs : θ ≤ s.re) (hs : s.re ≤ 1)
    (hY : 1 ≤ Y) (hP : 1 + |s.im| ≤ Y^2)
    (K X J : ℕ) (hK : 1 ≤ K) (hX : 0 < X) (hKX : K ≤ X) (hJ : 2 ≤ J) :
    (1 : ℝ) ≤ shortValue K X Y s + dualValue K X Y θ s +
      detectorTails K X J Y θ s + ‖V1u K (1 : DirichletCharacter ℂ 1) s * pole s Y‖ := by
  have hσ : 7/12 ≤ s.re := hθ.trans hθs
  have hs₀ : 0 ≤ s.re := by linarith
  have hY₀ : 0 < Y := by linarith
  have hJ₀ : 0 < J := by omega
  let a := dK.fF K X (fun m => dK.jA ((m : ℝ)/Y))
  let low := dK.dM (1 : DirichletCharacter ℂ 1) (Icc 1 K) a s
  let short := dK.jt (1 : DirichletCharacter ℂ 1) K X a s
  let M := V1u K (1 : DirichletCharacter ℂ 1) s
  let head := ∑ n ∈ Icc 1 X, dK.iJ (1 : DirichletCharacter ℂ 1) s Y n
  let tailD := ∑' n : ℕ, dK.l4 (1 : DirichletCharacter ℂ 1) s Y (n+X+1)
  let tailU := ∑' n : ℕ, dK.iJ (1 : DirichletCharacter ℂ 1) s Y (n+X+1)
  have hd := dK.alw (1 : DirichletCharacter ℂ 1) s hs₀ Y hY₀ X J hX hJ
  have hu := aoq.aak (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    s hσ hs Y hY₀ X J hX (by omega)
  have hsplitD := dK.N5 (dK.l4 (1 : DirichletCharacter ℂ 1) s Y) X hd.1 (by simp [dK.l4])
  have hsplitU := dK.N5 (dK.iJ (1 : DirichletCharacter ℂ 1) s Y) X hu.1 (by simp [dK.iJ])
  have hVY := principalVY s Y h₁ hz hσ hs hY
  have he : (∑ n ∈ Icc 1 X, dK.l4 (1 : DirichletCharacter ℂ 1) s Y n) + tailD =
      head + tailU + pole s Y := by
    calc
      _ = ∑' n : ℕ, dK.l4 (1 : DirichletCharacter ℂ 1) s Y n := hsplitD
      _ = (∑' n : ℕ, dK.iJ (1 : DirichletCharacter ℂ 1) s Y n) + pole s Y := by
        simpa only [dK.l4,dK.iJ,inv_one,pole] using hVY
      _ = _ := congrArg (fun z : ℂ => z + pole s Y) hsplitU.symm
  have hMult := congrArg (fun z : ℂ => M*z) he
  simp only [mul_add] at hMult
  rw [dK.ajt] at hMult
  change V1u K (1 : DirichletCharacter ℂ 1) s * dK.dM (1 : DirichletCharacter ℂ 1) (Icc 1 X) (fun m => dK.jA ((m : ℝ)/Y)) s +
    M*tailD = M*head + M*tailU + M*pole s Y at hMult
  rw [dK.Ny, ← dK.Nh (1 : DirichletCharacter ℂ 1) K X hX] at hMult
  have hidentity : low + short = (M*head + M*pole s Y) + M*tailU - M*tailD := by
    change low + short + M*tailD = _ at hMult
    linear_combination hMult
  have hbase := dK.alm low short (M*head + M*pole s Y) (M*tailU) (M*tailD) hidentity
  have hheadAdd := norm_add_le (M*head) (M*pole s Y)
  have hlow := dK.ahh (1 : DirichletCharacter ℂ 1) K X J hK hKX hJ₀ s hs₀ Y hY₀
  have hhead := aoq.TU (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    θ s hθ hθs hs Y hY (by simpa using hP) K X hX hKX
  have hm : ‖M‖ ≤ (K : ℝ) := norm_principal_mollifier K s hs₀
  have hmd : ‖M*tailD‖ ≤ (K : ℝ)*(dK.e5 J*Y^(J : ℝ)*(X : ℝ)^(1-s.re-(J : ℝ))) := by
    rw [norm_mul]
    exact mul_le_mul hm hd.2 (norm_nonneg _) (Nat.cast_nonneg K)
  have hmu : ‖M*tailU‖ ≤
      (K : ℝ)*((dK.jo J*(1+|s.im|)^(J+1)*Y^(-(J : ℝ)-s.re-1/2))*
        (X : ℝ)^(-(J : ℝ)-1/2)) := by
    rw [norm_mul]
    exact mul_le_mul hm (by simpa using hu.2) (norm_nonneg _) (Nat.cast_nonneg K)
  change ‖low-1‖ ≤ _ at hlow
  change ‖M*head‖ ≤ _ at hhead
  dsimp [short, a] at hbase
  unfold shortValue dualValue detectorTails
  change (1 : ℝ) ≤ ‖short‖ + _ + _ + ‖M * pole s Y‖
  linarith



theorem principal_large_value_or_dual (s : ℂ) (h₁ : s ≠ 1) (hz : riemannZeta s = 0)
    (θ Y N : ℝ) (hθ : 7/12 ≤ θ) (hθs : θ ≤ s.re) (hs : s.re ≤ 1)
    (hY : 1 ≤ Y) (hP : 1+|s.im| ≤ Y^2)
    (K X J : ℕ) (hK : 1 ≤ K) (hX : 0 < X) (hKX : K ≤ X) (hJ : 2 ≤ J)
    (hN : 0 < N) (hlog : 10 ≤ Real.log N) (hγ : Real.log N ≤ |s.im|)
    (hKN : (K : ℝ) ≤ N) (hYN : Y ≤ N^5)
    (hTail : detectorTails K X J Y θ s ≤ 15/32) :
    (1/4 : ℝ) ≤ shortValue K X Y s ∨ (1/4 : ℝ) ≤ dualValue K X Y θ s := by
  have h := principalSe s h₁ hz θ Y hθ hθs hs hY hP K X J hK hX hKX hJ
  have hm := (norm_principal_mollifier K s (by linarith)).trans hKN
  have hp := PrincipalGaussianPole.detector_scale_pole_bound N Y (V1u K (1 : DirichletCharacter ℂ 1) s)
    s hN hY hYN hm hlog hγ (by linarith) hs
  have hp' : ‖V1u K (1 : DirichletCharacter ℂ 1) s * pole s Y‖ ≤ 1/32 := by
    simpa only [pole, mul_div_assoc, mul_assoc] using hp
  by_contra! hsmall
  linarith [hsmall.1, hsmall.2]



theorem eventually_principal_SZ (κ δ : ℝ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1/100) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∀ᶠ P : ℝ in atTop,
      ∀ (s : ℂ) (θ N : ℝ), s ≠ 1 → riemannZeta s = 0 →
      7/12 ≤ θ → θ ≤ s.re → s.re ≤ 1 → 1+|s.im| ≤ P →
      0 < N → 10 ≤ Real.log N → Real.log N ≤ |s.im| →
      (⌈P^κ⌉₊ : ℝ) ≤ N → P^(1/2:ℝ) ≤ N^5 →
      let K := ⌈P^κ⌉₊
      let X := ⌈P^(1/2+δ)⌉₊
      (1/4 : ℝ) ≤ shortValue K X (P^(1/2:ℝ)) s ∨
        (1/4 : ℝ) ≤ dualValue K X (P^(1/2:ℝ)) θ s := by
  let J : ℕ := ⌈4/δ⌉₊ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hJδ : 4 ≤ (J : ℝ)*δ := by
    have hh := Nat.le_ceil (4/δ)
    have hl := (div_le_iff₀ hδ).mp hh
    dsimp [J]
    push_cast
    nlinarith
  have hsmall : ∀ᶠ P : ℝ in atTop, aoq.w6 J * P^(-(1/100:ℝ)) < 15/32 := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/100)).const_mul (aoq.w6 J)
    have hlim : aoq.w6 J * (0:ℝ) < 15/32 := by rw [mul_zero]; norm_num
    simpa using hh.eventually (gt_mem_nhds hlim)
  filter_upwards [eventually_ge_atTop (1:ℝ), hsmall, dK.agq κ hκ.le hκ']
    with P hP herr hKY
  intro s θ N h₁ hz hθ hθs hs hsize hN hlog hγ hKN hYN K X
  let Y := P^(1/2:ℝ)
  have hKB := dK.qP P κ hP hκ.le
  have hXB := dK.qP P (1/2+δ) hP (by linarith)
  have hK : 1 ≤ K := hKB.1
  have hX : 0 < X := hXB.1
  have hY : 1 ≤ Y := Real.one_le_rpow hP (by norm_num)
  have hKX : K ≤ X := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
  have hP₁ : 1+|s.im| ≤ Y^2 := by
    simpa only [Y, dK.an2 P (show 0 ≤ P by linarith)] using hsize
  have hd₀ := aoq.TK P (K:ℝ) κ J hP (by positivity) hKB.2.2 hκ' hJ
  have hd₁ := aoq.S9 P (K:ℝ) (X:ℝ) κ δ s.re J hP (by positivity)
    hKB.2.2 hXB.2.1 hκ' hδ.le hδ' (hθ.trans hθs) hJ hJδ
  have hu₁ := aoq.Ud P (K:ℝ) (X:ℝ) (1+|s.im|) κ δ s.re J hP
    (by positivity) hKB.2.2 hXB.2.1 (by positivity) hsize hκ' hδ.le
    (hθ.trans hθs) hJ hJδ
  have hu₀ := aoq.U5 P (K:ℝ) (X:ℝ) κ θ hP
    (by exact_mod_cast (by omega : 0<K)) (by exact_mod_cast hX) hKB.2.2 hKY hκ' hθ
  have hTail : detectorTails K X J Y θ s ≤ 15/32 := by
    unfold aoq.w6 at herr
    unfold detectorTails Y
    nlinarith only [hd₀, hd₁, hu₁, hu₀, herr]
  exact principal_large_value_or_dual s h₁ hz θ Y N hθ hθs hs hY hP₁ K X J
    hK hX hKX hJ hN hlog hγ hKN hYN hTail

end PrincipalGaussianShift
end

/- Source fragment: PrincipalBlockSelection.lean -/
section
open Finset

namespace PrincipalBlockSelection



theorem select {ι α : Type*} (R : Finset ι) (J : Finset α) (hJ : J.Nonempty)
    (d w : α → ι → ℝ) (W V : ℝ) (hW : 0 ≤ W)
    (hdet : ∀ i ∈ R, (2+3*W)*J.card*V ≤
      ∑ j ∈ J, (d j i + W*w j i)) :
    ∃ j ∈ J, 2*(R.card:ℝ)*V ≤ ∑ i ∈ R, d j i ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, w j i := by
  classical
  by_contra! hh
  have hlo : (J.card:ℝ)*((2+3*W)*(R.card:ℝ)*V) ≤
      ∑ j ∈ J, ((∑ i ∈ R, d j i) + W*∑ i ∈ R, w j i) := by
    have h := sum_le_sum hdet
    rw [sum_comm] at h
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h ⊢
    convert h using 1; ring
  have hhi : (∑ j ∈ J, ((∑ i ∈ R, d j i) + W*∑ i ∈ R, w j i)) <
      ∑ _j ∈ J, ((2+3*W)*(R.card:ℝ)*V) :=
    sum_lt_sum_of_nonempty hJ (fun j hj => by nlinarith [(hh j hj).1, mul_le_mul_of_nonneg_left (hh j hj).2.le hW])
  simp only [sum_const, nsmul_eq_mul] at hhi
  exact (not_lt_of_ge hlo) hhi



theorem from_detector {ι α : Type*} (R : Finset ι) (J : Finset α) (hJ : J.Nonempty)
    (d w : α → ι → ℝ) (W V A : ℝ) (short dual : ι → ℝ)
    (hA : 0 ≤ A) (hAW : A ≤ W)
    (hshort : ∀ i ∈ R, short i ≤ ∑ j ∈ J, d j i)
    (hdual : ∀ i ∈ R, dual i ≤ ∑ j ∈ J, w j i)
    (hd : ∀ i ∈ R, 0 ≤ ∑ j ∈ J, d j i)
    (hw : ∀ i ∈ R, 0 ≤ ∑ j ∈ J, w j i)
    (hdet : ∀ i ∈ R, (1/4:ℝ) ≤ short i ∨ (1/4:ℝ) ≤ A*dual i)
    (hbudget : (2+3*W)*J.card*V ≤ 1/4) :
    ∃ j ∈ J, 2*(R.card:ℝ)*V ≤ ∑ i ∈ R, d j i ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, w j i := by
  apply select R J hJ d w W V (hA.trans hAW)
  intro i hi
  simp only [sum_add_distrib, ← mul_sum]
  apply hbudget.trans
  rcases hdet i hi with hs | hz
  · exact (hs.trans (hshort i hi)).trans
      (le_add_of_nonneg_right (mul_nonneg (hA.trans hAW) (hw i hi)))
  · exact (hz.trans ((mul_le_mul_of_nonneg_left (hdual i hi) hA).trans
      (mul_le_mul_of_nonneg_right hAW (hw i hi)))).trans
      (le_add_of_nonneg_left (hd i hi))



theorem integrated_norm_sum {α : Type*} (J : Finset α)
    (f : α → ℝ → ℂ) (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hI : ∀ j ∈ J, MeasureTheory.Integrable (fun x => ‖f j x‖ * q x))
    (hSum : MeasureTheory.Integrable (fun x => ‖∑ j ∈ J, f j x‖ * q x)) :
    (∫ x, ‖∑ j ∈ J, f j x‖ * q x) ≤
      ∑ j ∈ J, ∫ x, ‖f j x‖ * q x := by
  classical
  have hi := MeasureTheory.integrable_finsetSum J hI
  rw [← MeasureTheory.integral_finsetSum J hI]
  apply MeasureTheory.integral_mono hSum hi
  intro x
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hq x)



theorem from_polynomials {ι α : Type*} (R : Finset ι) (J : Finset α) (hJ : J.Nonempty)
    (p : α → ι → ℂ) (q : α → ι → ℝ → ℂ)
    (P : ι → ℂ) (Q : ι → ℝ → ℂ) (k : ℝ → ℝ) (hk : ∀ x, 0 ≤ k x)
    (W V A : ℝ) (hA : 0 ≤ A) (hAW : A ≤ W)
    (hp : ∀ i ∈ R, P i = ∑ j ∈ J, p j i)
    (hq : ∀ i ∈ R, ∀ x, Q i x = ∑ j ∈ J, q j i x)
    (hI : ∀ i ∈ R, ∀ j ∈ J, MeasureTheory.Integrable (fun x => ‖q j i x‖ * k x))
    (hTotal : ∀ i ∈ R, MeasureTheory.Integrable (fun x => ‖Q i x‖ * k x))
    (hdet : ∀ i ∈ R, (1/4:ℝ) ≤ ‖P i‖ ∨ (1/4:ℝ) ≤ A*(∫ x, ‖Q i x‖*k x))
    (hbudget : (2+3*W)*J.card*V ≤ 1/4) :
    ∃ j ∈ J, 2*(R.card:ℝ)*V ≤ ∑ i ∈ R, ‖p j i‖ ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, ∫ x, ‖q j i x‖*k x := by
  apply from_detector R J hJ (fun j i => ‖p j i‖)
    (fun j i => ∫ x, ‖q j i x‖ * k x) W V A (fun i => ‖P i‖)
    (fun i => ∫ x, ‖Q i x‖ * k x) hA hAW _ _ _ _ hdet hbudget
  · intro i hi
    rw [hp i hi]
    exact norm_sum_le _ _
  · intro i hi
    simp_rw [hq i hi]
    exact integrated_norm_sum J (fun j x => q j i x) k hk (hI i hi)
      (by simpa only [← hq i hi] using hTotal i hi)
  · exact fun i _ => sum_nonneg (fun _ _ => norm_nonneg _)
  · exact fun i _ => sum_nonneg (fun j _ => MeasureTheory.integral_nonneg
      (fun x => mul_nonneg (norm_nonneg _) (hk x)))



theorem eventually_quarter_budget (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (2+3*D^δ)*(Nat.ceil (D^δ):ℝ)*D^(-4*δ) ≤ 1/4 := by
  have ht : Filter.Tendsto (fun D : ℝ => 10*D^(-(2*δ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2*δ)).const_mul (10:ℝ)
  have hs := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ), hs] with D hD hsmall
  have hDp : 0 < D := by linarith
  have hpow : 1 ≤ D^δ := Real.one_le_rpow hD hδ.le
  have hceil : (Nat.ceil (D^δ):ℝ) ≤ 2*D^δ := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D^δ by positivity)]
  calc
    _ ≤ (5*D^δ)*(2*D^δ)*D^(-4*δ) := by gcongr; linarith
    _ = 10*D^(-(2*δ)) := by
      rw [show -(2*δ) = δ+δ+(-4*δ) by ring]
      simp only [Real.rpow_add hDp]
      ring
    _ ≤ _ := hsmall.le



theorem dyadic_truncated_sum {E : Type*} [AddCommMonoid E]
    (K X H : ℕ) (hcover : X ≤ 2^H) (f : ℕ → E) :
    (∑ n ∈ Ioc K (K*X), f n) =
      ∑ j ∈ range H, ∑ n ∈ Ioc (2^j*K) (2*(2^j*K)),
        if n ≤ K*X then f n else 0 := by
  let g (n : ℕ) := if n ≤ K*X then f n else 0
  have hdecomp : ∀ L : ℕ,
      (∑ n ∈ Ioc K (2^L*K), g n) =
        ∑ j ∈ range L, ∑ n ∈ Ioc (2^j*K) (2*(2^j*K)), g n := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      have hK : K ≤ 2^L*K := by nlinarith [Nat.one_le_two_pow (n:=L)]
      have hstep : 2^L*K ≤ 2*(2^L*K) := by omega
      have he : 2^(L+1)*K = 2*(2^L*K) := by rw [pow_succ]; ring
      have hd : Disjoint (Ioc K (2^L*K)) (Ioc (2^L*K) (2*(2^L*K))) := by
        apply disjoint_left.mpr
        intro n hn hm
        exact (not_lt_of_ge (mem_Ioc.mp hn).2) (mem_Ioc.mp hm).1
      rw [he, ← Ioc_union_Ioc_eq_Ioc hK hstep, sum_union hd, ih, sum_range_succ]
  have hKX : K*X ≤ 2^H*K := by simpa [mul_comm] using Nat.mul_le_mul_left K hcover
  calc
    _ = ∑ n ∈ Ioc K (K*X), g n := by
      apply sum_congr rfl
      intro n hn
      simp [g, (mem_Ioc.mp hn).2]
    _ = ∑ n ∈ Ioc K (2^H*K), g n := by
      apply sum_subset
      · exact fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hKX⟩
      · intro n hn hnot
        have hnU : ¬ n ≤ K*X := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
        simp [g, hnU]
    _ = _ := hdecomp H



theorem from_truncated_detector {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (K X H : ℕ) (hH : H ≠ 0) (hcover : X ≤ 2^H)
    (a : ℕ → ℂ) (b : ℝ → ℕ → ℂ) (k : ℝ → ℝ) (hk : ∀ x, 0 ≤ k x)
    (W V A : ℝ) (hA : 0 ≤ A) (hAW : A ≤ W) (hV : 0 < V) (hR : R.Nonempty)
    (hbudget : (2+3*W)*(H:ℝ)*V ≤ 1/4) :
    let P (i : ι) := ∑ n ∈ Ioc K (K*X), a n * (n:ℂ)^(-s i)
    let Q (i : ι) (x : ℝ) := ∑ n ∈ Ioc K (K*X), b x n * (n:ℂ)^(-s i)
    let I (j : ℕ) := Ioc (2^j*K) (2*(2^j*K))
    let p (j : ℕ) (i : ι) := ∑ n ∈ I j, if n ≤ K*X then a n * (n:ℂ)^(-s i) else 0
    let q (j : ℕ) (i : ι) (x : ℝ) :=
      ∑ n ∈ I j, if n ≤ K*X then b x n * (n:ℂ)^(-s i) else 0
    (∀ i ∈ R, (1/4:ℝ) ≤ ‖P i‖ ∨ (1/4:ℝ) ≤ A*(∫ x, ‖Q i x‖*k x)) →
    (∀ i ∈ R, ∀ j ∈ range H, MeasureTheory.Integrable (fun x => ‖q j i x‖*k x)) →
    (∀ i ∈ R, MeasureTheory.Integrable (fun x => ‖Q i x‖*k x)) →
    ∃ j ∈ range H, 2^j*K < K*X ∧ (2*(R.card:ℝ)*V ≤ ∑ i ∈ R, ‖p j i‖ ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, ∫ x, ‖q j i x‖*k x) := by
  intro P Q I p q hdet hI hTotal
  obtain ⟨j,hj,hchoice⟩ := from_polynomials R (range H) (nonempty_range_iff.mpr hH) p q P Q k hk
    W V A hA hAW
    (fun i _ => dyadic_truncated_sum K X H hcover (fun n => a n*(n:ℂ)^(-s i)))
    (fun i _ x => dyadic_truncated_sum K X H hcover (fun n => b x n*(n:ℂ)^(-s i)))
    hI hTotal hdet (by simpa using hbudget)
  refine ⟨j,hj,?_,hchoice⟩
  by_contra! h
  have hz : ∀ n ∈ I j, ¬n ≤ K*X := by
    intro n hn hle
    exact (not_lt_of_ge (hle.trans h)) (mem_Ioc.mp hn).1
  have hp (i : ι) : p j i = 0 := by
    exact sum_eq_zero (fun n hn => if_neg (hz n hn))
  have hq (i : ι) (x : ℝ) : q j i x = 0 := by
    exact sum_eq_zero (fun n hn => if_neg (hz n hn))
  have hpos : (0:ℝ) < R.card := by exact_mod_cast hR.card_pos
  rcases hchoice with hu | hv
  · simp [hp] at hu
    nlinarith [mul_pos hpos hV]
  · simp [hq] at hv
    nlinarith [mul_pos hpos hV]

end PrincipalBlockSelection
end

/- Source fragment: PrincipalSelectedBlocks.lean -/
section
open Complex Finset Filter MeasureTheory OAI.Ostmann aZ dK

namespace PrincipalSelectedBlocks



theorem principal_integrable (A : Finset ℕ) (U : ℕ) (hA : A ⊆ Icc 1 U)
    (a : ℝ → ℕ → ℂ) (hc : ∀ n, Continuous (fun v => a v n))
    (B : ℝ) (hB : 0 ≤ B) (ha : ∀ v n, ‖a v n‖ ≤ B*(n.divisors.card:ℝ))
    (s : ℂ) (hs : 0 ≤ s.re) (m : ℕ) :
    Integrable (fun v : ℝ => ‖aP (1 : DirichletCharacter ℂ 1) A (a v) s‖^m * Real.exp (-|v|)) := by
  have hcont : Continuous (fun v : ℝ => aP (1 : DirichletCharacter ℂ 1) A (a v) s) := by
    unfold aP
    apply continuous_finsetSum
    intro n _
    exact ((hc n).mul_const _).mul_const _
  apply gW.axF _ hcont (B*(U:ℝ)*(A.card:ℝ)) (by positivity) _ m
  intro v
  rw [← gW.RV]
  apply dK.SO (1 : DirichletCharacter ℂ 1) A (fun n hn => (mem_Icc.mp (hA hn)).1)
    (a v) s hs (B*(U:ℝ)) (by positivity)
  intro n hn
  have hd : (n.divisors.card:ℝ) ≤ U := by
    exact_mod_cast (Nat.card_divisors_le_self n).trans (mem_Icc.mp (hA hn)).2
  exact (ha v n).trans (mul_le_mul_of_nonneg_left hd hB)

theorem from_principal_large_value {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (K X H : ℕ) (hH : 0 < H) (hcover : X ≤ 2^H)
    (Y θ W V : ℝ) (hX : 0 < X) (hθ : 1/2 ≤ θ)
    (hs : ∀ i ∈ R, 0 ≤ (s i).re) (hV : 0 < V) (hR : R.Nonempty)
    (hA : 0 ≤ aoq.fO * Y^(1/2-θ) * (X:ℝ)^(θ-1/2))
    (hAW : aoq.fO * Y^(1/2-θ) * (X:ℝ)^(θ-1/2) ≤ W)
    (hdet : ∀ i ∈ R, (1/4:ℝ) ≤ PrincipalGaussianShift.shortValue K X Y (s i) ∨
      (1/4:ℝ) ≤ PrincipalGaussianShift.dualValue K X Y θ (s i))
    (hbudget : (2+3*W)*(H:ℝ)*V ≤ 1/4) :
    let a := dK.fF K X (fun m => dK.jA ((m:ℝ)/Y))
    let b (v : ℝ) := dK.fF K X (dK.f9 θ X v)
    let M (j : ℕ) := 2^j*K
    let p (j : ℕ) (i : ι) := aP (1 : DirichletCharacter ℂ 1) (Ioc (M j) (2*M j)) (gW.j6 (K*X) a) (s i)
    let q (j : ℕ) (i : ι) (v : ℝ) := aP (1 : DirichletCharacter ℂ 1) (Ioc (M j) (2*M j))
        (gW.j6 (K*X) (b v)) (s i)
    ∃ j ∈ range H, M j < K*X ∧ (2*(R.card:ℝ)*V ≤ ∑ i ∈ R, ‖p j i‖ ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, ∫ v : ℝ, ‖q j i v‖*Real.exp (-|v|)) := by
  intro a b M p q
  have hb (v : ℝ) (n : ℕ) : ‖b v n‖ ≤ 1*(n.divisors.card:ℝ) := by
    simpa only [one_mul] using dK.Xc K X hX θ v hθ n
  have hc (n : ℕ) : Continuous (fun v => b v n) := dK.TQ K X hX θ n
  have hI (i : ι) (hi : i ∈ R) (j : ℕ) (_ : j ∈ range H) :
      Integrable (fun v : ℝ => ‖q j i v‖ * Real.exp (-|v|)) := by
    have hsub : Ioc (M j) (2*M j) ⊆ Icc 1 (2*M j) := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega,hn₂⟩
    simpa only [pow_one] using principal_integrable _ _ hsub
      (fun v => gW.j6 (K*X) (b v)) (gW.SX _ _ hc) 1 (by norm_num)
      (fun v n => gW.JQ _ _ 1 (by norm_num) (hb v) n) (s i) (hs i hi) 1
  have hTotal (i : ι) (hi : i ∈ R) :
      Integrable (fun v : ℝ => ‖dK.jt (1 : DirichletCharacter ℂ 1) K X (b v) (s i)‖ * Real.exp (-|v|)) := by
    have hsub : Ioc K (K*X) ⊆ Icc 1 (K*X) := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega,hn₂⟩
    simpa only [pow_one, dK.jt, gW.RV] using
      principal_integrable _ _ hsub b hc 1 (by norm_num) hb (s i) (hs i hi) 1
  have hpd (i : ι) (_ : i ∈ R) : dK.jt (1 : DirichletCharacter ℂ 1) K X a (s i) = ∑ j ∈ range H, p j i :=
    gW.ag8 (1 : DirichletCharacter ℂ 1) K X H hcover a (s i)
  have hqd (i : ι) (_ : i ∈ R) (v : ℝ) :
      dK.jt (1 : DirichletCharacter ℂ 1) K X (b v) (s i) = ∑ j ∈ range H, q j i v :=
    gW.ag8 (1 : DirichletCharacter ℂ 1) K X H hcover (b v) (s i)
  have hdet' (i : ι) (hi : i ∈ R) :
      (1/4:ℝ) ≤ ‖dK.jt (1 : DirichletCharacter ℂ 1) K X a (s i)‖ ∨
      (1/4:ℝ) ≤ (aoq.fO * Y^(1/2-θ) * (X:ℝ)^(θ-1/2)) *
        (∫ v : ℝ, ‖dK.jt (1 : DirichletCharacter ℂ 1) K X (b v) (s i)‖*Real.exp (-|v|)) := by
    simpa only [PrincipalGaussianShift.shortValue, PrincipalGaussianShift.dualValue,
      dK.p7, a, b] using hdet i hi
  obtain ⟨j,hj,hsel⟩ := PrincipalBlockSelection.from_polynomials R (range H)
    (nonempty_range_iff.mpr (Nat.ne_of_gt hH)) p q
    (fun i => dK.jt (1 : DirichletCharacter ℂ 1) K X a (s i)) (fun i v => dK.jt (1 : DirichletCharacter ℂ 1) K X (b v) (s i))
    (fun v => Real.exp (-|v|)) (fun _ => by positivity)
    W V _ hA hAW hpd hqd hI hTotal hdet' (by simpa using hbudget)
  refine ⟨j,hj,?_,hsel⟩
  by_contra! h
  have hp (i : ι) : p j i = 0 := by
    exact gW.agE (1 : DirichletCharacter ℂ 1) _ _ h _ _
  have hq (i : ι) (v : ℝ) : q j i v = 0 := by
    exact gW.agE (1 : DirichletCharacter ℂ 1) _ _ h _ _
  have hpos : (0:ℝ) < R.card := by exact_mod_cast hR.card_pos
  rcases hsel with hd | hv
  · simp [hp] at hd
    nlinarith [mul_pos hpos hV]
  · simp [hq] at hv
    nlinarith [mul_pos hpos hV]



theorem eventually_sample_detector (κ δ : ℝ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1/100) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∀ᶠ D : ℝ in atTop, ∀ {ι : Type} (R : Finset ι) (s : ι → ℂ) (θ : ℝ),
      7/12 ≤ θ → 0 < D → 10 ≤ Real.log D → (⌈D^κ⌉₊:ℝ) ≤ D →
      D^(1/2:ℝ) ≤ D^5 →
      (∀ i ∈ R, s i ≠ 1 ∧ riemannZeta (s i) = 0 ∧ θ ≤ (s i).re ∧ (s i).re ≤ 1 ∧
        1+|(s i).im| ≤ D ∧ Real.log D ≤ |(s i).im|) →
      let K := ⌈D^κ⌉₊
      let X := ⌈D^(1/2+δ)⌉₊
      ∀ i ∈ R, (1/4:ℝ) ≤ PrincipalGaussianShift.shortValue K X (D^(1/2:ℝ)) (s i) ∨
        (1/4:ℝ) ≤ PrincipalGaussianShift.dualValue K X (D^(1/2:ℝ)) θ (s i) := by
  filter_upwards [PrincipalGaussianShift.eventually_principal_SZ κ δ hκ hκ' hδ hδ']
    with D hSZ
  intro ι R s θ hθ hD hlog hK hY hpts K X i hi
  obtain ⟨h₁,hz,hlo,hhi,ht,hcut⟩ := hpts i hi
  exact hSZ (s i) θ D h₁ hz hθ hlo hhi ht hD hlog hcut hK hY

end PrincipalSelectedBlocks
end

/- Source fragment: PrincipalModThreeSplit.lean -/
section
namespace PrincipalModThreeSplit

open Finset

def unitPart (n : ℕ) : ℕ := n / 3 ^ n.factorization 3

def block (A : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (A.filter (fun n => n.factorization 3 = j)).image unitPart

noncomputable def untwist (χ ab : ℕ → ℂ) (j m : ℕ) : ℂ :=
  ab (3^j*m) / χ m

theorem reconstruct (n : ℕ) : 3 ^ n.factorization 3 * unitPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 3

theorem unitPart_not_dvd {n : ℕ} (hn : n ≠ 0) : ¬ 3 ∣ unitPart n :=
  Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn

theorem block_coprime {A : Finset ℕ} (hA : ∀ n ∈ A, n ≠ 0)
    {j m : ℕ} (hm : m ∈ block A j) : ¬ 3 ∣ m := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  exact unitPart_not_dvd (hA n (mem_filter.mp hn).1)

theorem block_injective {A : Finset ℕ} {j : ℕ} :
    Set.InjOn unitPart ↑(A.filter fun n => n.factorization 3 = j) := by
  intro n hn m hm he
  have hn' := (mem_filter.mp hn).2
  have hm' := (mem_filter.mp hm).2
  calc
    n = 3^j * unitPart n := by simpa [hn'] using (reconstruct n).symm
    _ = 3^j * unitPart m := by rw [he]
    _ = m := by simpa [hm'] using reconstruct m

theorem untwist_norm (χ ab : ℕ → ℂ) {j m : ℕ} (hχ : ‖χ m‖ = 1) :
    ‖untwist χ ab j m‖ = ‖ab (3^j*m)‖ := by
  rw [untwist, norm_div, hχ, div_one]



theorem dirichletPolynomial_split (A : Finset ℕ) (L : ℕ)
    (hA : ∀ n ∈ A, 0 < n ∧ n ≤ L) (χ ab : ℕ → ℂ)
    (hχ : ∀ m, ¬ 3 ∣ m → χ m ≠ 0) (s : ℂ) :
    (∑ n ∈ A, ab n * (n : ℂ)^(-s)) =
      ∑ j ∈ range (Nat.log 3 L + 1),
        (((3^j : ℕ) : ℂ)^(-s)) *
          ∑ m ∈ block A j, untwist χ ab j m * χ m * (m : ℂ)^(-s) := by
  have hmap : ∀ n ∈ A, n.factorization 3 ∈ range (Nat.log 3 L + 1) := by
    intro n hn
    apply mem_range.mpr (Nat.lt_succ_of_le _)
    apply Nat.le_log_of_pow_le (by decide : 1 < 3)
    exact (Nat.ordProj_le 3 (hA n hn).1.ne').trans (hA n hn).2
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j _
  rw [block, sum_image (block_injective (A := A) (j := j)), mul_sum]
  apply sum_congr rfl
  intro n hn
  have hval := (mem_filter.mp hn).2
  have hrec : 3^j * unitPart n = n := by simpa [hval] using reconstruct n
  have hunit := hχ _ (unitPart_not_dvd (hA n (mem_filter.mp hn).1).1.ne')
  rw [untwist, div_mul_cancel₀ _ hunit, hrec]
  conv_lhs =>
    arg 2
    rw [← hrec, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

end PrincipalModThreeSplit
end

/- Source fragment: PrincipalScalarMeanSquare.lean -/
section
namespace PrincipalModThreeSplit

open Finset

noncomputable def energy (a : ℕ → ℂ) (n : ℕ) (θ : ℝ) : ℝ :=
  ‖a n * (n : ℂ)^(-(θ : ℂ))‖^2

theorem block_range (A : Finset ℕ) (H j : ℕ)
    (hA : ∀ n ∈ A, 0 < n ∧ n ≤ H) :
    block A j ⊆ Icc 1 H := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  have h := hA n (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨Nat.ordCompl_pos 3 h.1.ne',
    (Nat.ordCompl_le n 3).trans h.2⟩

theorem block_energy (A : Finset ℕ) (H j : ℕ) (hA : ∀ n ∈ A, 0 < n ∧ n ≤ H)
    (χ a : ℕ → ℂ) (hχ : ∀ m, ¬3 ∣ m → ‖χ m‖ = 1) (θ : ℝ) :
    ‖((3^j : ℕ) : ℂ)^(-(θ : ℂ))‖^2 *
        ∑ m ∈ block A j, energy (untwist χ a j) m θ =
      ∑ n ∈ A.filter (fun n => n.factorization 3 = j), energy a n θ := by
  rw [block, sum_image (block_injective (A := A) (j := j)), mul_sum]
  apply sum_congr rfl
  intro n hn
  have hval := (mem_filter.mp hn).2
  have hrec : 3^j * unitPart n = n := by simpa [hval] using reconstruct n
  have hu := hχ _ (unitPart_not_dvd (hA n (mem_filter.mp hn).1).1.ne')
  simp only [energy, norm_mul, untwist_norm χ a hu, hrec]
  conv_rhs =>
    arg 1
    arg 2
    rw [← hrec, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [norm_mul]
  ring

private theorem finite_cauchy {ι : Type*} (R : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ R, f i‖^2 ≤ (R.card : ℝ) * ∑ i ∈ R, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun i => ‖f i‖)



theorem partitioned_mean_square {ι κ α : Type*} [DecidableEq κ]
    (R : Finset ι) (A : Finset α) (J : Finset κ) (rank : α → κ)
    (hr : ∀ n ∈ A, rank n ∈ J) (f : ι → α → ℂ) (w : α → ℝ) (D : ℝ)
    (h : ∀ j ∈ J,
      (∑ i ∈ R, ‖∑ n ∈ A.filter (fun n => rank n = j), f i n‖^2) ≤
        D * ∑ n ∈ A.filter (fun n => rank n = j), w n) :
    (∑ i ∈ R, ‖∑ n ∈ A, f i n‖^2) ≤ (J.card : ℝ)*D*∑ n ∈ A, w n := by
  let B (j : κ) := A.filter (fun n => rank n = j)
  have hpoint (i : ι) :
      ‖∑ n ∈ A, f i n‖^2 ≤
        (J.card : ℝ)*∑ j ∈ J, ‖∑ n ∈ B j, f i n‖^2 := by
    rw [← sum_fiberwise_of_maps_to hr]
    exact finite_cauchy J _
  calc
    _ ≤ ∑ i ∈ R, (J.card : ℝ)*∑ j ∈ J, ‖∑ n ∈ B j, f i n‖^2 :=
      sum_le_sum (fun i _ => hpoint i)
    _ = (J.card : ℝ)*∑ j ∈ J, ∑ i ∈ R, ‖∑ n ∈ B j, f i n‖^2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (J.card : ℝ)*∑ j ∈ J, D*∑ n ∈ B j, w n :=
      mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = _ := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hr, mul_assoc]



theorem scalar_mean_square {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (A : Finset ℕ) (H : ℕ) (hA : ∀ n ∈ A, 0 < n ∧ n ≤ H)
    (χ a : ℕ → ℂ) (hχ : ∀ m, ¬3 ∣ m → ‖χ m‖ = 1)
    (θ D : ℝ) (hs : ∀ i ∈ R, θ ≤ (s i).re)
    (hMean : ∀ B ⊆ Icc 1 H, ∀ b : ℕ → ℂ,
      (∑ i ∈ R, ‖∑ m ∈ B, b m * χ m * (m : ℂ)^(-s i)‖^2) ≤
        D * ∑ m ∈ B, energy b m θ) :
    (∑ i ∈ R, ‖∑ n ∈ A, a n * (n : ℂ)^(-s i)‖^2) ≤
      (Nat.log 3 H + 1 : ℝ) * D * ∑ n ∈ A, energy a n θ := by
  let J := range (Nat.log 3 H + 1)
  let W (j : ℕ) (i : ι) : ℂ :=
    ∑ m ∈ block A j, untwist χ a j m * χ m * (m : ℂ)^(-s i)
  let P (j : ℕ) (i : ι) : ℂ := ((3^j : ℕ) : ℂ)^(-s i)
  let c (j : ℕ) : ℝ := ‖((3^j : ℕ) : ℂ)^(-(θ : ℂ))‖^2
  have hmap : ∀ n ∈ A, n.factorization 3 ∈ J := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 3)
      ((Nat.ordProj_le 3 (hA n hn).1.ne').trans (hA n hn).2)))
  have hnz (m : ℕ) (hm : ¬3 ∣ m) : χ m ≠ 0 := by
    intro hh
    simpa [hh] using hχ m hm
  have hweight (j : ℕ) (i : ι) (hi : i ∈ R) : ‖P j i‖^2 ≤ c j := by
    have hp : (0 : ℝ) < (3^j : ℕ) := by positivity
    have hp₁ : (1 : ℝ) ≤ (3^j : ℕ) := by exact_mod_cast (show 0 < (3^j : ℕ) by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    dsimp [P,c]
    simp only [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.neg_re, Complex.ofReal_re]
    exact
      (Real.rpow_le_rpow_of_exponent_le hp₁ (neg_le_neg (hs i hi)))
  have point (i : ι) (hi : i ∈ R) :
      ‖∑ n ∈ A, a n * (n : ℂ)^(-s i)‖^2 ≤
        (J.card : ℝ) * ∑ j ∈ J, c j * ‖W j i‖^2 := by
    rw [dirichletPolynomial_split A H hA χ a hnz (s i)]
    apply (finite_cauchy J (fun j => P j i * W j i)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro j _
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hweight j i hi) (sq_nonneg _)
  have hblocks : (∑ j ∈ J, c j * ∑ m ∈ block A j, energy (untwist χ a j) m θ) =
      ∑ n ∈ A, energy a n θ := by
    simp_rw [c, block_energy A H _ hA χ a hχ θ]
    exact sum_fiberwise_of_maps_to hmap _
  calc
    _ ≤ ∑ i ∈ R, (J.card : ℝ) * ∑ j ∈ J, c j * ‖W j i‖^2 :=
      sum_le_sum point
    _ = (J.card : ℝ) * ∑ j ∈ J, c j * ∑ i ∈ R, ‖W j i‖^2 := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ (J.card : ℝ) * ∑ j ∈ J, c j * (D * ∑ m ∈ block A j, energy (untwist χ a j) m θ) := by
      gcongr with j _
      exact hMean _ (block_range A H j hA) _
    _ = _ := by
      have hcard : (J.card : ℝ) = Nat.log 3 H + 1 := by simp [J]
      have hfactor :
          (∑ j ∈ J, c j * (D * ∑ m ∈ block A j, energy (untwist χ a j) m θ)) =
            D * ∑ j ∈ J, c j * ∑ m ∈ block A j, energy (untwist χ a j) m θ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      rw [hcard, hfactor, hblocks, mul_assoc]



theorem dyadic_to_prefix {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (H : ℕ) (χ : ℕ → ℂ) (θ D : ℝ)
    (hχ : ‖χ 1‖ ≤ 1) (hD : (R.card : ℝ) ≤ D)
    (hDyad : ∀ M : ℕ, 1 ≤ M → M ≤ H → ∀ B ⊆ Ioc M (2*M), ∀ b : ℕ → ℂ,
      (∑ i ∈ R, ‖∑ m ∈ B, b m * χ m * (m : ℂ)^(-s i)‖^2) ≤
        D * ∑ m ∈ B, energy b m θ)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 H) (a : ℕ → ℂ) :
    (∑ i ∈ R, ‖∑ m ∈ A, a m * χ m * (m : ℂ)^(-s i)‖^2) ≤
      (Nat.log 2 H + 2 : ℝ) * D * ∑ m ∈ A, energy a m θ := by
  classical
  let rank (n : ℕ) := if n = 1 then 0 else Nat.log 2 (n-1)+1
  let J := range (Nat.log 2 H+2)
  have hr : ∀ n ∈ A, rank n ∈ J := by
    intro n hn
    have hnH := (mem_Icc.mp (hA hn)).2
    have hlog : Nat.log 2 (n-1) ≤ Nat.log 2 H :=
      Nat.log_mono_right ((Nat.sub_le n 1).trans hnH)
    by_cases h : n = 1 <;> simp only [rank,J,mem_range,h,ite_true,ite_false] <;> omega
  have hb (j : ℕ) (hj : j ∈ J) :
      let B := A.filter (fun n => rank n = j)
      (∑ i ∈ R, ‖∑ m ∈ B, a m * χ m * (m : ℂ)^(-s i)‖^2) ≤
        D * ∑ m ∈ B, energy a m θ := by
    let B := A.filter (fun n => rank n = j)
    change (∑ i ∈ R, ‖∑ m ∈ B, a m * χ m * (m : ℂ)^(-s i)‖^2) ≤
      D * ∑ m ∈ B, energy a m θ
    by_cases hB : B = ∅
    · simp [hB]
    cases j with
    | zero =>
      have hsub : B ⊆ {1} := by
        intro n hn
        have h := (mem_filter.mp hn).2
        by_cases he : n = 1
        · simpa using he
        · simp [rank,he] at h
      obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr hB
      have he : n = 1 := by simpa using hsub hn
      have hsing : B = {1} := Subset.antisymm hsub
        (singleton_subset_iff.mpr (he ▸ hn))
      simp [hsing, energy, Finset.sum_const, nsmul_eq_mul]
      have hc : ‖χ 1‖^2 ≤ 1 := by nlinarith [norm_nonneg (χ 1)]
      calc
        _ ≤ (R.card : ℝ) * ‖a 1‖^2 := by
          gcongr
          simpa [mul_one] using mul_le_mul_of_nonneg_left hχ (norm_nonneg (a 1))
        _ ≤ _ := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    | succ j =>
      let M := 2^j
      have hsub : B ⊆ Ioc M (2*M) := by
        intro n hn
        obtain ⟨han, hrn⟩ := mem_filter.mp hn
        have hn1 := (mem_Icc.mp (hA han)).1
        have he : n ≠ 1 := by
          intro he
          simp [rank, he] at hrn
        have hr' : Nat.log 2 (n-1) = j := by simpa [rank, he] using hrn
        have hlo := Nat.pow_log_le_self 2 (show n-1 ≠ 0 by omega)
        have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
        rw [hr'] at hlo hhi
        rw [pow_succ, mul_comm] at hhi
        exact mem_Ioc.mpr ⟨by dsimp [M]; omega, by dsimp [M]; omega⟩
      obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr hB
      exact hDyad M (by dsimp [M]; exact Nat.succ_le_iff.mpr (by positivity))
        ((mem_Ioc.mp (hsub hn)).1.le.trans (mem_Icc.mp (hA (mem_filter.mp hn).1)).2)
        B hsub a
  simpa [J, Nat.cast_add] using
    (partitioned_mean_square R A J rank hr
      (fun i m => a m * χ m * (m : ℂ)^(-s i)) (fun m => energy a m θ) D hb)

noncomputable def highPref (C D ε r : ℝ) (M : ℕ) : ℝ :=
  C*((M:ℝ)*D)^(2*ε)*(2+(Real.log ((2*M+1:ℕ):ℝ))^2)*
    ((M:ℝ)+((M:ℝ)*D)^(1/3:ℝ)*r^(2/3:ℝ))

theorem highPref_mono (C D ε r : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) {M H : ℕ} (h : M ≤ H) :
    highPref C D ε r M ≤ highPref C D ε r H := by
  have hcast : (M:ℝ) ≤ H := by exact_mod_cast h
  have hlog : Real.log ((2*M+1:ℕ):ℝ) ≤ Real.log ((2*H+1:ℕ):ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2*M+1 ≤ 2*H+1 by omega)
  have hlog0 : 0 ≤ Real.log ((2*M+1:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M+1 by omega))
  unfold highPref
  gcongr



theorem high_scalar_from_SD {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (A : Finset ℕ) (H : ℕ) (hA : ∀ n ∈ A, 0 < n ∧ n ≤ H)
    (χ a : ℕ → ℂ) (hχ : ∀ m, ¬3 ∣ m → ‖χ m‖ = 1)
    (θ C D ε : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hs : ∀ i ∈ R, θ ≤ (s i).re)
    (hcard : (R.card : ℝ) ≤ highPref C D ε R.card H)
    (hSD : ∀ M : ℕ, 1 ≤ M → ∀ B ⊆ Ioc M (2*M), ∀ b : ℕ → ℂ,
      (∑ i ∈ R, ‖∑ m ∈ B, b m * χ m * (m : ℂ)^(-s i)‖^2) ≤
        highPref C D ε R.card M * ∑ m ∈ B, energy b m θ) :
    (∑ i ∈ R, ‖∑ n ∈ A, a n * (n : ℂ)^(-s i)‖^2) ≤
      (Nat.log 3 H + 1 : ℝ) *
        ((Nat.log 2 H + 2 : ℝ) * highPref C D ε R.card H) *
        ∑ n ∈ A, energy a n θ := by
  apply scalar_mean_square R s A H hA χ a hχ θ _ hs
  intro B hB b
  apply dyadic_to_prefix R s H χ θ _ (hχ 1 (by decide)).le hcard _ B hB b
  intro M hM hMH U hU v
  exact (hSD M hM U hU v).trans (mul_le_mul_of_nonneg_right
    (highPref_mono C D ε R.card hC hD hε (Nat.cast_nonneg _) hMH)
    (sum_nonneg (fun n _ => sq_nonneg _)))

end PrincipalModThreeSplit
end

/- Source fragment: PrincipalHighSDInstance.lean -/
section
open Complex Finset OAI.Ostmann

namespace PrincipalHighSDInstance



theorem with_SD (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (chiThree : PrimitiveComplexCharacter), chiThree.modulus = 3 →
      ∀ {ι : Type} (R : Finset ι) (β t : ι → ℝ) (T θ : ℝ), 1 ≤ T →
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i-t j|) →
      0 ≤ θ → θ ≤ 1 → (∀ i ∈ R, θ ≤ β i ∧ β i ≤ 1) →
      ∀ (A : Finset ℕ) (H : ℕ) (a : ℕ → ℂ),
      (∀ n ∈ A, 0 < n ∧ n ≤ H) →
      let D := (3:ℝ)*(T+1)
      let F := PrincipalModThreeSplit.highPref C D ε R.card H
      (R.card:ℝ) ≤ F →
      (∑ i ∈ R, ‖∑ n ∈ A, a n * (n:ℂ)^(-gW.f6 β t i)‖^2) ≤
        (Nat.log 3 H + 1 : ℝ)*((Nat.log 2 H + 2 : ℝ)*F)*
          ∑ n ∈ A, PrincipalModThreeSplit.energy a n θ := by
  obtain ⟨C0,hC0,hSD⟩ := aZ.qv.SD ε hε hε'
  let C := max 1 C0
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro chiThree hChiThree ι R β t T θ hT ht hsep hθ hθ' hβ A H a hA D F hF
  let χ : ℕ → ℂ := fun n => chiThree.character (n:ZMod chiThree.modulus)
  have hnorm (n : ℕ) (hn : ¬3 ∣ n) : ‖χ n‖ = 1 := by
    have hu : IsUnit (n:ZMod chiThree.modulus) := by
      rw [hChiThree]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3)
        (by decide : 0 < (1:ℕ))).mpr (by simpa using hn)
    simpa [χ, hu.unit_spec] using chiThree.character.unit_norm_eq_one hu.unit
  apply PrincipalModThreeSplit.high_scalar_from_SD R (gW.f6 β t) A H hA
    χ a hnorm θ C D ε (by linarith) (by dsimp [D]; positivity) hε.le
    (fun i hi => by simpa using (hβ i hi).1) hF
  intro M hM B hB b
  have hm := hSD M 3 hM (by decide) T hT B hB b R
    (fun _ => chiThree) t β (fun _ _ => hChiThree) ht
    (fun i hi j hj _ hne => hsep i hi j hj hne) θ hθ hθ' hβ
  have hbase :
      (∑ i ∈ R, ‖∑ m ∈ B, b m * χ m * (m:ℂ)^(-gW.f6 β t i)‖^2) ≤
        PrincipalModThreeSplit.highPref C0 D ε R.card M *
          ∑ m ∈ B, PrincipalModThreeSplit.energy b m θ := by
    simpa [aZ.aP, χ, gW.f6, PrincipalModThreeSplit.highPref, D,
      V6, PrincipalModThreeSplit.energy, Complex.cpow_neg, div_eq_mul_inv] using hm
  apply hbase.trans
  unfold PrincipalModThreeSplit.highPref
  have hCC : C0 ≤ C := le_max_right _ _
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  gcongr
  exact sum_nonneg (fun _ _ => sq_nonneg _)



theorem with_axg (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (chiThree : PrimitiveComplexCharacter), chiThree.modulus = 3 →
      ∀ {ι : Type} (R : Finset ι) (β t : ι → ℝ) (T θ : ℝ), 1 ≤ T →
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i-t j|) →
      0 ≤ θ → θ ≤ 1 → (∀ i ∈ R, θ ≤ β i ∧ β i ≤ 1) →
      ∀ (A : Finset ℕ) (H : ℕ) (a : ℕ → ℂ),
      1 ≤ H → (∀ n ∈ A, 0 < n ∧ n ≤ H) →
      let D := (3:ℝ)*(T+1)
      let F := C*((H:ℝ)+D)*(H:ℝ)^ε*(2+(Real.log ((H+1:ℕ):ℝ))^2)
      (∑ i ∈ R, ‖∑ n ∈ A, a n * (n:ℂ)^(-gW.f6 β t i)‖^2) ≤
        (Nat.log 3 H + 1 : ℝ)*F*∑ n ∈ A, PrincipalModThreeSplit.energy a n θ := by
  obtain ⟨C,hC,hm⟩ := pU.axg ε hε
  refine ⟨C,hC,?_⟩
  intro chiThree hChiThree ι R β t T θ hT ht hsep hθ hθ' hβ A H a hH hA D F
  let χ : ℕ → ℂ := fun n => chiThree.character (n:ZMod chiThree.modulus)
  have hnorm (n : ℕ) (hn : ¬3 ∣ n) : ‖χ n‖ = 1 := by
    have hu : IsUnit (n:ZMod chiThree.modulus) := by
      rw [hChiThree]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3)
        (by decide : 0 < (1:ℕ))).mpr (by simpa using hn)
    simpa [χ, hu.unit_spec] using chiThree.character.unit_norm_eq_one hu.unit
  apply PrincipalModThreeSplit.scalar_mean_square R (gW.f6 β t) A H hA
    χ a hnorm θ F (fun i hi => by simpa using (hβ i hi).1)
  intro U hU b
  have hh := hm H 3 hH (by decide) T hT U hU b R
    (fun _ => chiThree) t β (fun _ _ => hChiThree) ht
    (fun i hi j hj _ hne => hsep i hi j hj hne) θ hθ hθ' hβ
  simpa [aZ.aP, χ, gW.f6, D, F, V6, PrincipalModThreeSplit.energy,
    Complex.cpow_neg, div_eq_mul_inv] using hh

end PrincipalHighSDInstance
end

/- Source fragment: PrincipalPostDetectorMoment.lean -/
section
open Finset MeasureTheory

namespace PrincipalPostDetectorMoment



theorem direct_or_dual {ι : Type*} (R : Finset ι) (u : ι → ℝ) (v : ι → ℝ → ℝ)
    (hU : ∀ i ∈ R, 0 ≤ u i) (hV : ∀ i ∈ R, ∀ x, 0 ≤ v i x)
    (V C : ℝ) (hV₀ : 0 ≤ V) (hC : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m)
    (hi : ∀ i ∈ R, Integrable (fun x : ℝ => v i x * Real.exp (-|x|)))
    (him : ∀ i ∈ R, Integrable (fun x : ℝ => (v i x)^m * Real.exp (-|x|)))
    (hdirect : (∑ i ∈ R, (u i)^m) ≤ C)
    (hdual : ∀ x : ℝ, (∑ i ∈ R, (v i x)^m) ≤ C)
    (hchosen : 2*(R.card : ℝ)*V ≤ ∑ i ∈ R, u i ∨
      3*(R.card : ℝ)*V ≤ ∑ i ∈ R, ∫ x : ℝ, v i x * Real.exp (-|x|)) :
    (R.card : ℝ)*V^m ≤ 2*C := by
  rcases hchosen with hu | hv
  · exact ((gW.aW2 R u hU V hV₀ m hm hu).trans hdirect).trans (by linarith)
  · exact (gW.aBn R v hV V hV₀ m hm hi him hv).trans (gW.auT R v m him C hdual)

end PrincipalPostDetectorMoment
end

/- Source fragment: PrincipalLowBandArithmetic.lean -/
section
namespace PrincipalLowBandArithmetic

open Finset



theorem fixed_low_exponent (D Z θ : ℝ) (hD : 1 ≤ D)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 3/4)
    (hZ₀ : D^(4/5 : ℝ) ≤ Z) (hZ₁ : Z ≤ D^(6/5 : ℝ)) :
    (D+Z)*Z^(1-2*θ) ≤ 2*D^((12/5)*(1-θ)) := by
  have hDp : 0 < D := by linarith
  have hD₀ : 0 ≤ D := hDp.le
  have hZp : 0 < Z := (Real.rpow_pos_of_pos hDp _).trans_le hZ₀
  have ha : 1-2*θ ≤ 0 := by linarith
  have hb : 0 ≤ 2-2*θ := by linarith
  have hleft : D*Z^(1-2*θ) ≤ D^((12/5)*(1-θ)) := by
    calc
      _ ≤ D*(D^(4/5:ℝ))^(1-2*θ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hDp _) hZ₀ ha) hD₀
      _ = D^(1+(4/5)*(1-2*θ)) := by
        rw [← Real.rpow_mul hD₀, Real.rpow_add hDp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  have hright : Z*Z^(1-2*θ) ≤ D^((12/5)*(1-θ)) := by
    calc
      _ = Z^(2-2*θ) := by
        rw [show 2-2*θ = 1+(1-2*θ) by ring, Real.rpow_add hZp, Real.rpow_one]
      _ ≤ (D^(6/5:ℝ))^(2-2*θ) :=
        Real.rpow_le_rpow hZp.le hZ₁ hb
      _ = _ := by rw [← Real.rpow_mul hD₀]; congr 1; ring
  rw [add_mul]
  linarith


theorem rank_gap (γ : ℕ → ℝ) (N : ℕ)
    (hγ : ∀ k, k+1 < N → 1 ≤ γ (k+1)-γ k)
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) :
    (j : ℝ)-(i : ℝ) ≤ γ j-γ i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hj' : j < N := by omega
    have hn := hγ j hj
    push_cast
    linarith [ih hj']


theorem seven_rank_classes (γ : ℕ → ℝ) (N : ℕ)
    (hγ : ∀ k, k+1 < N → 1 ≤ γ (k+1)-γ k)
    (i j : ℕ) (hi : i < N) (hj : j < N) (hne : i ≠ j) (hmod : i % 7 = j % 7) :
    7 ≤ |γ i-γ j| := by
  wlog hlt : i < j generalizing i j
  · rw [abs_sub_comm]
    exact this j i hj hi hne.symm hmod.symm (by omega)
  have hi₇ : i+7 ≤ j := by omega
  have hr : (i : ℝ)+7 ≤ (j : ℝ) := by exact_mod_cast hi₇
  have h := rank_gap γ N hγ i j hlt.le hj
  have hneg : γ i-γ j ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  linarith


theorem seven_class_mean_sum {ι : Type*} (R : Finset ι) (rank : ι → ℕ)
    (f : ι → ℝ) (D : ℝ)
    (h : ∀ j ∈ range 7, (∑ i ∈ R.filter (fun i => rank i % 7 = j), f i) ≤ D) :
    (∑ i ∈ R, f i) ≤ 7*D := by
  have hm : ∀ i ∈ R, rank i % 7 ∈ range 7 := fun i _ =>
    mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [← sum_fiberwise_of_maps_to hm]
  exact (sum_le_sum h).trans_eq (by simp)



theorem power_count {ι : Type*} (R : Finset ι) (u v : ι → ℝ) (k : ℕ)
    (hU : ∀ i ∈ R, 0 ≤ u i) (hV : ∀ i ∈ R, 0 ≤ v i)
    (t : ℝ) (ht : 0 ≤ t)
    (hdet : ∀ i ∈ R, t ≤ u i ∨ t ≤ v i)
    (Fu Fv : ℝ)
    (hu : (∑ i ∈ R, (u i)^k) ≤ Fu)
    (hv : (∑ i ∈ R, (v i)^k) ≤ Fv) :
    (R.card : ℝ)*t^k ≤ Fu+Fv := by
  have hp (i : ι) (hi : i ∈ R) : t^k ≤ (u i)^k + (v i)^k := by
    rcases hdet i hi with hh | hh
    · exact (pow_le_pow_left₀ ht hh k).trans
        (le_add_of_nonneg_right (pow_nonneg (hV i hi) k))
    · exact (pow_le_pow_left₀ ht hh k).trans
        (le_add_of_nonneg_left (pow_nonneg (hU i hi) k))
  calc
    _ = ∑ _i ∈ R, t^k := by simp
    _ ≤ _ := (sum_le_sum hp).trans (by rw [sum_add_distrib]; exact add_le_add hu hv)



theorem low_band_power_count {ι : Type*} (R : Finset ι) (u v : ι → ℝ)
    (k : ℕ) (t D Z θ C : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 3/4)
    (hZ₀ : D^(4/5 : ℝ) ≤ Z) (hZ₁ : Z ≤ D^(6/5 : ℝ))
    (hU : ∀ i ∈ R, 0 ≤ u i) (hV : ∀ i ∈ R, 0 ≤ v i)
    (hdet : ∀ i ∈ R, t ≤ u i ∨ t ≤ v i)
    (hu : (∑ i ∈ R, (u i)^k) ≤ C*((D+Z)*Z^(1-2*θ)))
    (hv : (∑ i ∈ R, (v i)^k) ≤ C*((D+Z)*Z^(1-2*θ))) :
    (R.card : ℝ)*t^k ≤ 4*C*D^((12/5)*(1-θ)) := by
  have hc := power_count R u v k hU hV t ht hdet _ _ hu hv
  have hp := mul_le_mul_of_nonneg_left
    (fixed_low_exponent D Z θ hD hθ hθ' hZ₀ hZ₁) hC
  linarith

end PrincipalLowBandArithmetic
end

/- Source fragment: PrincipalHighBandArithmetic.lean -/
section
namespace PrincipalHighBandArithmetic


theorem self_bound (R A B : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : R ≤ A + B * R^(2/3:ℝ)) : R ≤ 2*A + 8*B^3 := by
  by_cases hr : R ≤ 2*A
  · exact hr.trans (by linarith [pow_nonneg hB 3])
  have hRp : 0 < R := by linarith
  have hrp : 0 < R^(2/3:ℝ) := Real.rpow_pos_of_pos hRp _
  have he : R^(1/3:ℝ)*R^(2/3:ℝ) = R := by
    rw [← Real.rpow_add hRp, show (1/3:ℝ)+(2/3:ℝ)=1 by norm_num, Real.rpow_one]
  have hroot : R^(1/3:ℝ) ≤ 2*B := by
    apply (le_of_mul_le_mul_right · hrp)
    rw [he]
    nlinarith
  have hcube := pow_le_pow_left₀ (Real.rpow_nonneg hR _) hroot 3
  rw [← Real.rpow_mul_natCast hR] at hcube
  norm_num at hcube
  nlinarith



theorem fixed_high_exponent (R D Z S θ : ℝ) (hR : 0 ≤ R) (hD : 1 ≤ D)
    (hS : 1 ≤ S) (hθ : 3/4 ≤ θ) (hθ' : θ ≤ 1)
    (hZ₀ : D^(4/5 : ℝ) ≤ Z) (hZ₁ : Z ≤ D^(6/5 : ℝ))
    (h : R ≤ S * (Z^(2-2*θ) + (Z*D)^(1/3:ℝ)*Z^(1-2*θ)*R^(2/3:ℝ))) :
    R ≤ 10*S^3*D^((12/5)*(1-θ)) := by
  have hDp : 0 < D := by linarith
  have hZp : 0 < Z := (Real.rpow_pos_of_pos hDp _).trans_le hZ₀
  have hS₀ : 0 ≤ S := by linarith
  let A := S * Z^(2-2*θ)
  let B := S * ((Z*D)^(1/3:ℝ)* Z^(1-2*θ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : R ≤ 2*A+8*B^3 := self_bound R A B hR hA hB (by
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [A,B]; ring)
  have hz : Z^(2-2*θ) ≤ D^((12/5)*(1-θ)) := by
    calc
      _ ≤ (D^(6/5:ℝ))^(2-2*θ) :=
        Real.rpow_le_rpow hZp.le hZ₁ (by linarith)
      _ = _ := by rw [← Real.rpow_mul hDp.le]; congr 1; ring
  have hA' : A ≤ S^3*D^((12/5)*(1-θ)) := by
    have hSp : S ≤ S^3 := by
      simpa using (pow_le_pow_right₀ hS (show 1 ≤ (3 : ℕ) by decide))
    exact mul_le_mul hSp hz (Real.rpow_nonneg hZp.le _) (by positivity)
  have hcore : ((Z*D)^(1/3:ℝ)*Z^(1-2*θ))^3 = D*Z^(4-6*θ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg hZp.le hDp.le),
      ← Real.rpow_mul_natCast hZp.le]
    norm_num
    rw [show (1-2*θ)*3 = 3-6*θ by ring]
    calc
      _ = D * (Z^((1:ℝ))*Z^(3-6*θ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hZp]; congr 2; ring
  have hBcube : B^3 = S^3 * (D * Z^(4-6*θ)) := by
    dsimp [B]
    rw [mul_pow, hcore]
  have hz' : D*Z^(4-6*θ) ≤ D^((12/5)*(1-θ)) := by
    calc
      _ ≤ D*(D^(4/5:ℝ))^(4-6*θ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hDp _) hZ₀ (by linarith)) hDp.le
      _ = D^(1+(4/5)*(4-6*θ)) := by
        rw [← Real.rpow_mul hDp.le, Real.rpow_add hDp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  have hB' : B^3 ≤ S^3*D^((12/5)*(1-θ)) := by
    rw [hBcube]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)
  linarith

end PrincipalHighBandArithmetic
end

/- Source fragment: PrincipalPoweredReplay.lean -/
section
open Finset

namespace PrincipalPoweredReplay



theorem powered_from_mean {ι α : Type*} (R : Finset ι) (A : Finset α)
    (p P : ι → ℂ) (w : α → ℝ) (l : ℕ) (G L Z θ ε : ℝ)
    (hG : 0 ≤ G)
    (hpow : ∀ i ∈ R, (p i)^l = P i)
    (hmean : (∑ i ∈ R, ‖P i‖^2) ≤ G * ∑ n ∈ A, w n)
    (henergy : (∑ n ∈ A, w n) ≤ L*Z^(1+2*ε-2*θ)) :
    (∑ i ∈ R, ‖p i‖^(2*l)) ≤ G*L*Z^(1+2*ε-2*θ) := by
  have heq : (∑ i ∈ R, ‖p i‖^(2*l)) = ∑ i ∈ R, ‖P i‖^2 := by
    apply sum_congr rfl
    intro i hi
    rw [← hpow i hi, norm_pow, ← pow_mul, Nat.mul_comm]
  rw [heq]
  exact hmean.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left henergy hG)

theorem absorb_kernel (D Z U W r : ℝ) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hU : 0 ≤ U) (hW : 1 ≤ W) (hr : 0 ≤ r) (h : U ≤ W*Z) :
    U+D ≤ W*(Z+D) ∧
    U+(U*D)^(1/3:ℝ)*r^(2/3:ℝ) ≤
      W*(Z+(Z*D)^(1/3:ℝ)*r^(2/3:ℝ)) := by
  have hW₀ : 0 ≤ W := by linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hW) hD]
  · have he : (U*D)^(1/3:ℝ) ≤ W*(Z*D)^(1/3:ℝ) := by
      calc
        _ ≤ (W*(Z*D))^(1/3:ℝ) := by
          apply Real.rpow_le_rpow (mul_nonneg hU hD) _ (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right h hD]
        _ = _ * _ := Real.mul_rpow hW₀ (mul_nonneg hZ hD)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq
            (Real.rpow_one W)) (Real.rpow_nonneg (mul_nonneg hZ hD) _)
    have he' := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hr (2/3:ℝ))
    linarith



theorem natural_log_loss (b U : ℕ) (hb : 1 < b) (hU : 1 ≤ U) :
    (Nat.log b U : ℝ) + 2 ≤
      (2+(Real.log (b:ℝ))⁻¹)*(2+(Real.log (U:ℝ))^2) := by
  have hbR : (1:ℝ) < b := by exact_mod_cast hb
  have hlogb := Real.log_pos hbR
  have hlogU := Real.log_natCast_nonneg U
  have hpower : (b:ℝ)^(Nat.log b U) ≤ U := by
    exact_mod_cast Nat.pow_log_le_self b (by omega : U ≠ 0)
  have hh := Real.log_le_log (show (0:ℝ) < (b:ℝ)^(Nat.log b U) by positivity) hpower
  rw [Real.log_pow] at hh
  have hj : (Nat.log b U:ℝ) ≤ (Real.log (U:ℝ))/(Real.log (b:ℝ)) :=
    (le_div_iff₀ hlogb).mpr hh
  rw [div_eq_mul_inv] at hj
  have h1 : Real.log (U:ℝ) ≤ 2+(Real.log (U:ℝ))^2 := by
    nlinarith [sq_nonneg (Real.log (U:ℝ)-1)]
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlogb.le)
  nlinarith [sq_nonneg (Real.log (U:ℝ))]

theorem floor_card_bound {ι : Type*} (R : Finset ι) (γ : ι → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hγ : ∀ i ∈ R, |γ i| ≤ D)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |γ i-γ j|) :
    (R.card:ℝ) ≤ 3*(D+1) := by
  classical
  have hfloor (i : ι) : (⌊γ i⌋:ℝ) ≤ γ i ∧ γ i < (⌊γ i⌋:ℝ)+1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hInj : Set.InjOn (fun i => ⌊γ i⌋) R := by
    intro i hi j hj heq
    by_contra hne
    change ⌊γ i⌋ = ⌊γ j⌋ at heq
    have hf := hfloor i
    rw [heq] at hf
    have h := abs_lt.mpr (show -1 < γ i-γ j ∧ γ i-γ j < 1 from
      ⟨by linarith [(hfloor j).2], by linarith [(hfloor j).1]⟩)
    exact (not_lt_of_ge (hsep i hi j hj hne)) h
  have hsub : R.image (fun i => ⌊γ i⌋) ⊆ Icc ⌊-D⌋ ⌊D⌋ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hh := abs_le.mp (hγ i hi)
    exact mem_Icc.mpr ⟨Int.floor_mono hh.1,Int.floor_mono hh.2⟩
  have hcard : R.card ≤ (Icc ⌊-D⌋ ⌊D⌋).card := by
    rw [← card_image_of_injOn hInj]
    exact card_le_card hsub
  have ha := Int.card_Icc_of_le ⌊-D⌋ ⌊D⌋ (show ⌊-D⌋ ≤ ⌊D⌋+1 from
    (Int.floor_mono (show -D ≤ D by linarith)).trans (by omega))
  have hb : ((Icc ⌊-D⌋ ⌊D⌋).card : ℝ) =
      (⌊D⌋:ℝ)+1-(⌊-D⌋:ℝ) := by exact_mod_cast ha
  apply (show (R.card:ℝ) ≤ (Icc ⌊-D⌋ ⌊D⌋).card by exact_mod_cast hcard).trans
  rw [hb]
  linarith [Int.floor_le D, Int.lt_floor_add_one (-D)]

theorem eight_floor_colors {ι : Type*} (R : Finset ι) (γ : ι → ℝ)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |γ i-γ j|)
    (i : ι) (hi : i ∈ R) (j : ι) (hj : j ∈ R) (hne : i ≠ j)
    (hmod : ⌊γ i⌋ % 8 = ⌊γ j⌋ % 8) :
    7 ≤ |γ i-γ j| := by
  wlog hlt : γ i ≤ γ j generalizing i j
  · rw [abs_sub_comm]
    exact this j hj i hi hne.symm hmod.symm (le_of_lt (lt_of_not_ge hlt))
  have hgap : 1 ≤ γ j-γ i := by simpa [abs_of_nonpos (sub_nonpos.mpr hlt),neg_sub] using hsep i hi j hj hne
  have hfi (k : ι) := Int.floor_le (γ k)
  have hfj (k : ι) := Int.lt_floor_add_one (γ k)
  have hn : ⌊γ i⌋ < ⌊γ j⌋ := by
    by_contra! h
    have hc : (⌊γ j⌋:ℝ) ≤ (⌊γ i⌋:ℝ) := by exact_mod_cast h
    linarith [hfi i,hfj j]
  have hgap' : ⌊γ i⌋+8 ≤ ⌊γ j⌋ := by omega
  have hc : (⌊γ i⌋:ℝ)+8 ≤ (⌊γ j⌋:ℝ) := by exact_mod_cast hgap'
  rw [abs_of_nonpos (sub_nonpos.mpr hlt)]
  linarith [hfi j,hfj i]

end PrincipalPoweredReplay
end

/- Source fragment: PrincipalSeparatedDensity.lean -/
section
open Complex Finset Filter MeasureTheory OAI.Ostmann aZ dK

namespace PrincipalSeparatedDensity

noncomputable def scaleKernel (high : Bool) (D Z r : ℝ) : ℝ :=
  if high then Z+(Z*D)^(1/3:ℝ)*r^(2/3:ℝ) else Z+D



theorem powered_from_scalar (J : ℕ) (B ε : ℝ) (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} (R : Finset ι) (s : ι → ℂ)
      (θ : ℝ), 1/2 ≤ θ →
      ∀ (M : ℕ), 1 ≤ M → ∀ a : ℕ → ℂ,
      (∀ n ∈ Ioc M (2*M), ‖a n‖ ≤ B*(n.divisors.card:ℝ)) →
      ∀ k ≤ J, ∀ G : ℝ, 0 ≤ G →
      (∀ U : ℕ, U = 2^(k+1)*M^(k+1) →
        ∀ A ⊆ Icc 1 U, ∀ b : ℕ → ℂ,
          (∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) A b (s i)‖^2) ≤ G*∑ n ∈ A, ‖V6 b θ n‖^2) →
      (∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) a (s i)‖^(2*(k+1))) ≤
        G*L*((M^(k+1):ℕ):ℝ)^(1+2*ε-2*θ) := by
  obtain ⟨C,hC,henergy⟩ := pU.U7 J B ε hB hε hε'
  let L : ℝ := 2^(J+1)*C^2
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro ι R s θ hθ M hM a ha k hk G hG hs
  let U := 2^(k+1)*M^(k+1)
  have hsup : gW.jK M k ⊆ Icc 1 U := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by simpa [U, mul_pow] using hh.2⟩
  have hm := hs U rfl (gW.jK M k) hsup (gW.mJ M a k)
  have hid : (∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) a (s i)‖^(2*(k+1))) =
      ∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (gW.jK M k) (gW.mJ M a k) (s i)‖^2 := by
    apply sum_congr rfl
    intro i _
    rw [← gW.ah5 (1 : DirichletCharacter ℂ 1) M hM a (s i) k, norm_pow, ← pow_mul]
    congr 1
    omega
  rw [hid]
  exact hm.trans (by
    simpa only [L,mul_assoc] using
      mul_le_mul_of_nonneg_left (henergy M hM a ha k hk θ hθ) hG)



theorem selected_power_bound {ι : Type*} (R : Finset ι) (s : ι → ℂ)
    (M k : ℕ) (hs : ∀ i ∈ R, 0 ≤ (s i).re)
    (a : ℕ → ℂ) (b : ℝ → ℕ → ℂ) (hc : ∀ n, Continuous (fun v => b v n))
    (B : ℝ) (hB : 0 ≤ B) (ha : ∀ n ∈ Ioc M (2*M), ‖a n‖ ≤ B*(n.divisors.card:ℝ))
    (hb : ∀ v n, ‖b v n‖ ≤ B*(n.divisors.card:ℝ))
    (F V : ℝ) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hpow : ∀ d : ℕ → ℂ, (∀ n ∈ Ioc M (2*M), ‖d n‖ ≤ B*(n.divisors.card:ℝ)) →
      (∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) d (s i)‖^(2*(k+1))) ≤ F)
    (hchosen : 2*(R.card:ℝ)*V ≤ ∑ i ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) a (s i)‖ ∨
      3*(R.card:ℝ)*V ≤ ∑ i ∈ R, ∫ v : ℝ,
        ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) (b v) (s i)‖*Real.exp (-|v|)) :
    (R.card:ℝ)*V^(2*(k+1)) ≤ 2*F := by
  let u (i : ι) := ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) a (s i)‖
  let w (i : ι) (v : ℝ) := ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) (b v) (s i)‖
  have hsub : Ioc M (2*M) ⊆ Icc 1 (2*M) := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  have hI (i : ι) (hi : i ∈ R) (m : ℕ) :
      Integrable (fun v : ℝ => (w i v)^m * Real.exp (-|v|)) :=
    PrincipalSelectedBlocks.principal_integrable _ _ hsub b hc B hB hb (s i) (hs i hi) m
  exact PrincipalPostDetectorMoment.direct_or_dual R u w
    (fun _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) V F hV hF _
    (by omega) (fun i hi => by simpa using hI i hi 1)
    (fun i hi => hI i hi _) (hpow a ha) (fun v => hpow (b v) (fun n _ => hb v n)) hchosen



def ScalarMeanInput (ε C D : ℝ) (R : Finset ℂ) (θ : ℝ) : Prop :=
  ∀ (U : ℕ), 1 ≤ U → (U:ℝ) ≤ (2:ℝ)^403*D^(6/5:ℝ) →
    ∀ A ⊆ Icc 1 U, ∀ a : ℕ → ℂ,
      (∑ z ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) A a z‖^2) ≤
        C*D^(2*ε)*scaleKernel (decide (3/4 ≤ θ)) D U R.card*
          ∑ n ∈ A, ‖V6 a θ n‖^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in


theorem principal_separated_density_from_scalar (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ C : ℝ, 0 < C → ∀ᶠ D : ℝ in atTop,
      ∀ (R : Finset ℂ) (θ : ℝ), 7/12 ≤ θ → θ ≤ 1 →
      (∀ z ∈ R, z ≠ 1 ∧ riemannZeta z = 0 ∧ θ ≤ z.re ∧ z.re ≤ 1 ∧
        1+|z.im| ≤ D ∧ Real.log D ≤ |z.im|) →
      ScalarMeanInput ε C D R θ →
      (R.card:ℝ) ≤ D^((12/5:ℝ)*(1-θ)+η) := by
  let ε : ℝ := min (1/8) (η/120)
  let δ : ℝ := min (1/200) (η/(96*403))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  have hεη : ε ≤ η/120 := min_le_right _ _
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/100 := (min_le_left _ _).trans (by norm_num)
  have hδη : 96*((402:ℕ)+1:ℝ)*δ ≤ η := by
    have hh : δ ≤ η/(96*403) := min_le_right _ _
    norm_num at *
    linarith
  refine ⟨ε,hε,hε₁,?_⟩
  intro C hC
  let B : ℝ := 1+dK.e5 1
  have hB : 1 ≤ B := by
    have hh := dK.vq 1 one_ne_zero
    dsimp [B]
    linarith
  obtain ⟨L,hL,hpow⟩ := powered_from_scalar 402 B ε hB hε hε₁
  let W₀ : ℝ := (2:ℝ)^403
  let C₀ := C*W₀*L
  have hC₀ : 0 < C₀ := by dsimp [C₀,W₀]; positivity
  have hSz := PrincipalSelectedBlocks.eventually_sample_detector (1/100) δ
    (by norm_num) (by norm_num) hδ hδ₁
  have hcover := gW.aiN (1/2+δ) δ (by linarith) hδ
  have hbudget := PrincipalBlockSelection.eventually_quarter_budget δ hδ
  have hlength := gW.agX (1/100) δ (by norm_num) (by norm_num) hδ hδ₁
  have hlog := gW.agO ((2:ℝ)^(402+2)) (2*C₀) (η/12)
    (one_le_pow₀ (by norm_num)) (by positivity) (by positivity)
  have hten := (tendsto_rpow_atTop (by positivity : 0 < η/4)).eventually
    (eventually_ge_atTop (10:ℝ))
  have hlogD := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))
  have hbW := (tendsto_rpow_atTop (half_pos hδ)).eventually
    (eventually_ge_atTop (aoq.fO*2^(1/2:ℝ)))
  filter_upwards [eventually_gt_atTop (1:ℝ),hSz,hcover,hbudget,hlength,
    hlog,hten,hlogD,hbW] with D hD hSz hcover hbudget hlength hlog hten hlogD hbW
  intro R θ hθ hθ₁ hpoints hscalar
  have hDp : 0 < D := by linarith
  by_cases hEmpty : R = ∅
  · simp only [hEmpty,card_empty,Nat.cast_zero]
    positivity
  have hR := nonempty_iff_ne_empty.mpr hEmpty
  let K := Nat.ceil (D^(1/100:ℝ))
  let X := Nat.ceil (D^(1/2+δ))
  let H := Nat.ceil (D^δ)
  let Y := D^(1/2:ℝ)
  let V := D^(-4*δ)
  have hK := dK.qP D (1/100) hD.le (by norm_num)
  have hX := dK.qP D (1/2+δ) hD.le (by linarith)
  have hKR : (K:ℝ) ≤ D := by
    have hXp : (1:ℝ) ≤ X := by exact_mod_cast hX.1
    have hh : (K:ℝ) ≤ (K:ℝ)*(X:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sub_nonneg.mpr hXp)]
    exact hh.trans (hlength.trans (by simpa using
      Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (3/5:ℝ) ≤ 1)))
  have hY5 : Y ≤ D^5 := by
    simpa [Y] using Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (1/2:ℝ) ≤ 5)
  have hdet := hSz R id θ hθ hDp hlogD hKR hY5 hpoints
  have hA : 0 ≤ aoq.fO*Y^(1/2-θ)*(X:ℝ)^(θ-1/2) := by
    have hf := aoq.yI
    positivity
  have hAW : aoq.fO*Y^(1/2-θ)*(X:ℝ)^(θ-1/2) ≤ D^δ := by
    have hYle : Y ≤ X := (Real.rpow_le_rpow_of_exponent_le hD.le (by linarith)).trans hX.2.1
    apply (aoq.Xj D X δ θ hD.le hYle hX.2.2 hδ.le (by linarith) hθ₁).trans
    calc
      _ ≤ D^(δ/2)*D^(δ/2) :=
        mul_le_mul_of_nonneg_right hbW (Real.rpow_nonneg hDp.le _)
      _ = D^δ := by rw [← Real.rpow_add hDp]; congr 1; ring
  have hH : 0 < H := (dK.qP D δ hD.le hδ.le).1
  have hs (z : ℂ) (hz : z ∈ R) : 0 ≤ z.re := by linarith [(hpoints z hz).2.2.1]
  obtain ⟨j,_,hjX,hchosen⟩ :=
    PrincipalSelectedBlocks.from_principal_large_value R id K X H hH hcover
      Y θ (D^δ) V hX.1 (by linarith) hs (by positivity) hR hA hAW hdet hbudget
  let M := 2^j*K
  have hKM : K ≤ M := by dsimp [M]; nlinarith [Nat.one_le_two_pow (n:=j)]
  have hM : 1 ≤ M := hK.1.trans hKM
  have hMr : 1 < (M:ℝ) :=
    (Real.one_lt_rpow hD (by norm_num : (0:ℝ) < 1/100)).trans_le
      (hK.2.1.trans (by exact_mod_cast hKM))
  have hMlo : D^((1/100:ℝ)/4) ≤ (M:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)).trans
      (hK.2.1.trans (by exact_mod_cast hKM))
  have hMhi : (M:ℝ) ≤ D^(3/5:ℝ) :=
    (show (M:ℝ) ≤ (K:ℝ)*(X:ℝ) by exact_mod_cast hjX.le).trans hlength
  obtain ⟨l,hl,hlmax,hZlo,hZhi⟩ :=
    dK.aio D M (1/100) hD hMr (by norm_num) hMlo hMhi
  norm_num at hlmax
  let k := l-1
  have hkl : k+1 = l := by dsimp [k]; omega
  have hk : k ≤ 402 := by dsimp [k]; omega
  let Z : ℝ := ((M^(k+1):ℕ):ℝ)
  have hZlo : D^(4/5:ℝ) ≤ Z := by simpa [Z,hkl] using hZlo
  have hZhi : Z ≤ D^(6/5:ℝ) := by simpa [Z,hkl] using hZhi
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    exact_mod_cast (Nat.one_le_pow (k+1) M hM)
  have hZp : 0 < Z := by linarith
  have hZ₂ : Z ≤ D^2 := by
    have hh : D^(6/5:ℝ) ≤ D^(2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)
    exact hZhi.trans (by simpa using hh)
  let high : Bool := decide (3/4 ≤ θ)
  let F := C₀*(Z*D)^(2*ε)*(2+(Real.log ((2:ℝ)^(402+2)*Z+1))^2)*
    scaleKernel high D Z R.card * Z^(1+2*ε-2*θ)
  have hkern (u : ℝ) (hu : 0 ≤ u) (huZ : u ≤ W₀*Z) :
      scaleKernel high D u R.card ≤ W₀*scaleKernel high D Z R.card := by
    have hW : 1 ≤ W₀ := by dsimp [W₀]; exact one_le_pow₀ (by norm_num)
    obtain ⟨hlo,hhi⟩ := PrincipalPoweredReplay.absorb_kernel D Z u W₀ (R.card:ℝ)
      hDp.le hZp.le hu hW (Nat.cast_nonneg _) huZ
    cases h : high
    · simpa [scaleKernel,h] using hlo
    · simpa [scaleKernel,h] using hhi
  have hF : 0 ≤ F := by
    dsimp [F,scaleKernel]
    split <;> positivity
  have hpower (d : ℕ → ℂ) (hd : ∀ n ∈ Ioc M (2*M), ‖d n‖ ≤ B*(n.divisors.card:ℝ)) :
      (∑ z ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) (Ioc M (2*M)) d z‖^(2*(k+1))) ≤ F := by
    let G := C*D^(2*ε)*W₀*scaleKernel high D Z R.card
    have hG : 0 ≤ G := by
      dsimp [G,scaleKernel]
      split <;> positivity
    have hMean : ∀ (U : ℕ), U = 2^(k+1)*M^(k+1) →
        ∀ A ⊆ Icc 1 U, ∀ c : ℕ → ℂ,
          (∑ z ∈ R, ‖aP (1 : DirichletCharacter ℂ 1) A c z‖^2) ≤ G*∑ n ∈ A, ‖V6 c θ n‖^2 := by
      intro U hU A hA c
      have hU₁ : 1 ≤ U := by rw [hU]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hUL : (U:ℝ) ≤ W₀*Z := by
        rw [hU,Nat.cast_mul,Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k+1 ≤ 403)) (by positivity)
      have hUD : (U:ℝ) ≤ W₀*D^(6/5:ℝ) :=
        hUL.trans (mul_le_mul_of_nonneg_left hZhi (by positivity))
      apply (hscalar U hU₁ hUD A hA c).trans
      have hKern := hkern U (by positivity) hUL
      dsimp [G]
      rw [mul_assoc (C*D^(2*ε)) W₀]
      gcongr
    apply (hpow R id θ (by linarith) M hM d hd k hk G hG hMean).trans
    change G*L*Z^(1+2*ε-2*θ) ≤ F
    have he : D^(2*ε) ≤ (Z*D)^(2*ε) :=
      Real.rpow_le_rpow hDp.le (by nlinarith [mul_nonneg (sub_nonneg.mpr hZ) hDp.le])
        (by positivity)
    have hlog₀ : 1 ≤ 2+(Real.log ((2:ℝ)^(402+2)*Z+1))^2 := by nlinarith [sq_nonneg (Real.log ((2:ℝ)^(402+2)*Z+1))]
    have hker : 0 ≤ scaleKernel high D Z R.card := by
      unfold scaleKernel
      split <;> positivity
    unfold F G C₀
    calc
      _ = (C*W₀*L)*D^(2*ε)*1*scaleKernel high D Z R.card*Z^(1+2*ε-2*θ) := by ring
      _ ≤ _ := by gcongr
  let a := dK.fF K X (fun m => dK.jA ((m:ℝ)/Y))
  let b (v : ℝ) := dK.fF K X (dK.f9 θ X v)
  let ac := gW.j6 (K*X) a
  let bc (v : ℝ) := gW.j6 (K*X) (b v)
  have hac : ∀ n, ‖ac n‖ ≤ B*(n.divisors.card:ℝ) :=
    gW.JQ _ _ B (by linarith) (dK.ai7 K X Y (by positivity))
  have hb (v : ℝ) (n : ℕ) : ‖b v n‖ ≤ B*(n.divisors.card:ℝ) := by
    apply (dK.Xc K X hX.1 θ v (by linarith) n).trans
    simpa using mul_le_mul_of_nonneg_right hB (show (0:ℝ) ≤ n.divisors.card by positivity)
  have hbc (v : ℝ) := gW.JQ (K*X) (b v) B (by linarith) (hb v)
  have hsel := selected_power_bound R id M k hs ac bc
    (gW.SX _ _ (dK.TQ K X hX.1 θ)) B (by linarith) (fun n _ => hac n)
    hbc F V hF (by positivity) hpower hchosen
  let S := max 1 (gW.Bz C₀ D Z ε δ 402 l)
  have hS : 1 ≤ S := le_max_left _ _
  have hSD : S ≤ D^(η/4) := max_le (Real.one_le_rpow hD.le (by positivity))
    (gW.ak3 C₀ D Z ε δ η 402 l hC₀.le hD.le hZ hZ₂ hε.le hεη hδ.le hδη (by omega) (hlog Z hZ hZ₂))
  have hc : (R.card:ℝ) ≤ (10*S^3)*D^((12/5:ℝ)*(1-θ)) := by
    by_cases hθh : 3/4 ≤ θ
    · have hm := gW.aBA (R.card:ℝ) C₀ D Z ε δ θ 402 l hDp hZp
        (by simpa [F,V,hkl,scaleKernel,high,hθh,mul_assoc] using hsel)
      apply PrincipalHighBandArithmetic.fixed_high_exponent _ D Z S θ
        (Nat.cast_nonneg _) hD.le hS hθh hθ₁ hZlo hZhi
      exact hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have hm := pU.aAj (R.card:ℝ) C₀ D Z ε δ θ 402 l hDp hZp
        (by simpa [F,V,hkl,scaleKernel,high,hθh,mul_assoc] using hsel)
      have he := pU.aAl D Z θ hD.le (by linarith) (le_of_lt (lt_of_not_ge hθh)) hZlo hZhi
      have h0 : (R.card:ℝ) ≤ 2*S*D^((12/5:ℝ)*(1-θ)) := by
        apply hm.trans
        calc
          _ ≤ S*(Z^(2-2*θ)+D*Z^(1-2*θ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ _ := by
            have hsum := mul_le_mul_of_nonneg_left (add_le_add he.1 he.2) (show 0 ≤ S by linarith)
            convert hsum using 1 <;> ring
      apply h0.trans
      have hSS : S ≤ S^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg S), sq_nonneg (S-1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ (10*S^3)*D^((12/5:ℝ)*(1-θ)) := hc
    _ ≤ (D^(η/4)*(D^(η/4))^3)*D^((12/5:ℝ)*(1-θ)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hDp.le]
      simp only [← Real.rpow_add hDp]
      congr 1
      norm_num
      ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in


theorem eventually_scalar_mean (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/4)
    (chiThree : PrimitiveComplexCharacter) (hChiThree : chiThree.modulus = 3) :
    ∃ C > (0:ℝ), ∀ᶠ D : ℝ in atTop, ∀ (R : Finset ℂ) (θ : ℝ),
      0 ≤ θ → θ ≤ 1 → (R.card:ℝ) ≤ 3*(D+1) →
      (∀ z ∈ R, θ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ D) →
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 2*Real.pi ≤ |z.im-w.im|) →
      ScalarMeanInput ε C D R θ := by
  let ν := ε/20
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨CL,hCL,hlo⟩ := PrincipalHighSDInstance.with_axg ν hν
  obtain ⟨CH,hCH,hhi⟩ := PrincipalHighSDInstance.with_SD ν hν (by dsimp [ν]; linarith)
  let C := (max 1 CL + max 1 CH)*6*(6:ℝ)^(2*ν)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  let c₂ := 2+(Real.log (2:ℝ))⁻¹
  let c₃ := 2+(Real.log (3:ℝ))⁻¹
  let c := max 1 (max c₂ c₃)
  have hc : 1 ≤ c := le_max_left _ _
  have hl := gW.agO 2 c (ε/4) (by norm_num) (by linarith) (by positivity)
  have hscale := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).eventually
    (eventually_ge_atTop ((2:ℝ)^403))
  filter_upwards [eventually_ge_atTop (1:ℝ),hl,hscale] with D hD hl hscale
  intro R θ hθ hθ₁ hcard hβ hsep U hU hUlarge A hA a
  let τ (z : ℂ) := z.im/(2*Real.pi)
  let P := (3:ℝ)*(D+1)
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hτ (z : ℂ) (hz : z ∈ R) : |τ z| ≤ D := by
    dsimp [τ]
    rw [abs_div,abs_of_pos (by linarith : 0 < 2*Real.pi)]
    apply (div_le_iff₀ (by linarith : 0 < 2*Real.pi)).mpr
    exact ((hβ z hz).2.2).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (show 0 ≤ D by linarith)])
  have hsepτ (z : ℂ) (hz : z ∈ R) (w : ℂ) (hw : w ∈ R) (hne : z ≠ w) :
      1 ≤ |τ z-τ w| := by
    dsimp [τ]
    rw [← sub_div,abs_div,abs_of_pos (by linarith : 0 < 2*Real.pi)]
    exact (le_div_iff₀ (by linarith : 0 < 2*Real.pi)).mpr (by simpa using hsep z hz w hw hne)
  have heq (z : ℂ) : gW.f6 Complex.re τ z = z := by
    apply Complex.ext
    · simp
    · rw [gW.a7D]
      dsimp [τ]
      field_simp [Real.pi_ne_zero]
  have hp : 0 < D := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hP₆ : P ≤ 6*D := by dsimp [P]; linarith
  have hU₂ : (U:ℝ) ≤ D^2 := by
    apply hUlarge.trans
    calc
      _ ≤ D^(4/5:ℝ)*D^(6/5:ℝ) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hU₁ : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hlog := hl U hU₁ hU₂
  let E := D^(ε/4)
  have hE : 1 ≤ E := Real.one_le_rpow hD (by positivity)
  have hnloss (b : ℕ) (hb : 1 < b) (hc' : 2+(Real.log (b:ℝ))⁻¹ ≤ c) :
      (Nat.log b U:ℝ)+2 ≤ E := by
    apply (PrincipalPoweredReplay.natural_log_loss b U hb hU).trans
    apply le_trans _ hlog
    have hlog₀ : Real.log (U:ℝ) ≤ Real.log (2*(U:ℝ)+1) :=
      Real.log_le_log (by positivity) (by linarith)
    gcongr
  have hl₂ := hnloss 2 (by decide) ((le_max_left c₂ c₃).trans (le_max_right _ _))
  have hl₃ := hnloss 3 (by decide) ((le_max_right c₂ c₃).trans (le_max_right _ _))
  have hg₃ : (Nat.log 3 U + 1 : ℝ) ≤ E := by linarith
  have hegy (a : ℕ → ℂ) (n : ℕ) :
      PrincipalModThreeSplit.energy a n θ = ‖V6 a θ n‖^2 := by
    simp [PrincipalModThreeSplit.energy,V6,Complex.cpow_neg,div_eq_mul_inv]
  have hχ : ∀ (B : Finset ℕ) (b : ℕ → ℂ) (z : ℂ),
      aP (1 : DirichletCharacter ℂ 1) B b z = ∑ n ∈ B, b n*(n:ℂ)^(-z) := by
    intro B b z
    unfold aP
    apply sum_congr rfl
    intro n _
    rw [show (n:ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]
  have hS₁ : 1 ≤ (6:ℝ)^(2*ν) := Real.one_le_rpow (by norm_num) (by positivity)
  have hpowL : (U:ℝ)^ν ≤ D^(2*ν) := by
    exact (Real.rpow_le_rpow (by positivity) hU₂ hν.le).trans_eq (by
      rw [← Real.rpow_natCast_mul hp.le]; norm_num)
  have hpowH : ((U:ℝ)*P)^(2*ν) ≤ (6:ℝ)^(2*ν)*D^(6*ν) := by
    calc
      _ ≤ (6*(D^3))^(2*ν) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        calc
          _ ≤ D^2*(6*D) := mul_le_mul hU₂ hP₆ hP (by positivity)
          _ = _ := by ring
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hp.le]
        have he : ((3:ℕ):ℝ)*(2*ν) = 6*ν := by push_cast; ring
        rw [he]
  have hpowFinal : E^3*D^(6*ν) ≤ D^(2*ε) := by
    dsimp [E]
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hD
    dsimp [ν]
    linarith
  have hlogH : 2+(Real.log ((2*U+1:ℕ):ℝ))^2 ≤ E := by
    push_cast
    exact (le_mul_of_one_le_left (by positivity) hc).trans hlog
  have hlogL : 2+(Real.log ((U+1:ℕ):ℝ))^2 ≤ E := by
    apply le_trans _ hlogH
    apply add_le_add_right
    apply pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show U+1 ≤ 2*U+1 by omega)
  let Q (high : Bool) := scaleKernel high P U R.card
  have hK (high : Bool) : Q high ≤ 6*scaleKernel high D U R.card := by
    cases high
    · simp [Q,scaleKernel]
      linarith
    · have ht : ((U:ℝ)*P)^(1/3:ℝ) ≤ 6*((U:ℝ)*D)^(1/3:ℝ) := by
        calc
          _ ≤ (6*((U:ℝ)*D))^(1/3:ℝ) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            nlinarith [mul_le_mul_of_nonneg_left hP₆ (Nat.cast_nonneg (α:=ℝ) U)]
          _ = _ * _ := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6)
              (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one 6)) (by positivity)
      have hterm := mul_le_mul_of_nonneg_right ht
        (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) R.card) (2/3:ℝ))
      simp only [Q,scaleKernel,ite_true]
      nlinarith
  have hAs : ∀ n ∈ A, 0 < n ∧ n ≤ U := fun n hn =>
    ⟨(mem_Icc.mp (hA hn)).1,(mem_Icc.mp (hA hn)).2⟩
  have hβ' (z : ℂ) (hz : z ∈ R) : θ ≤ z.re ∧ z.re ≤ 1 :=
    ⟨(hβ z hz).1,(hβ z hz).2.1⟩
  by_cases h : 3/4 ≤ θ
  · have hcR : (R.card:ℝ) ≤ PrincipalModThreeSplit.highPref CH P ν R.card U := by
      let r : ℝ := R.card
      have hr : 0 ≤ r := by positivity
      have hrUP : r ≤ (U:ℝ)*P := hcard.trans (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hU₁) hP])
      have hRpow : r ≤ ((U:ℝ)*P)^(1/3:ℝ)*r^(2/3:ℝ) := by
        calc
          _ = r^(1/3:ℝ)*r^(2/3:ℝ) := by rw [← Real.rpow_add' hr (by norm_num), show (1/3:ℝ)+2/3=1 by norm_num, Real.rpow_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr hrUP (by norm_num)) (Real.rpow_nonneg hr _)
      apply hRpow.trans
      have hUP : 1 ≤ (U:ℝ)*P := by
        apply one_le_mul_of_one_le_of_one_le hU₁
        dsimp [P]
        linarith
      have hpow : 1 ≤ ((U:ℝ)*P)^(2*ν) := Real.one_le_rpow hUP (by positivity)
      have hlog' : 1 ≤ 2+(Real.log ((2*U+1:ℕ):ℝ))^2 := by linarith [sq_nonneg (Real.log ((2*U+1:ℕ):ℝ))]
      unfold PrincipalModThreeSplit.highPref
      calc
        _ ≤ (U:ℝ)+((U:ℝ)*P)^(1/3:ℝ)*r^(2/3:ℝ) := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCH hpow) hlog')
    have hm := hhi chiThree hChiThree R Complex.re τ D θ hD hτ hsepτ hθ hθ₁ hβ' A U a hAs hcR
    simp only [heq, hegy, ← hχ] at hm
    apply hm.trans
    simp only [h,decide_true,PrincipalModThreeSplit.highPref]
    have hK₁ := hK true
    dsimp [Q] at hK₁

    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    calc
      _ ≤ E*(E*(CH*((6:ℝ)^(2*ν)*D^(6*ν))*E*(6*scaleKernel true D U R.card))) := by
        simp only [scaleKernel, ite_true, Bool.false_eq_true, ite_false]
        gcongr
        all_goals first | simpa [P,scaleKernel] using hK₁ | simpa [P,scaleKernel] using hK₀
      _ = (CH*6*(6:ℝ)^(2*ν))*(E^3*D^(6*ν))*scaleKernel true D U R.card := by ring
      _ ≤ _ := by
        have hh : CH ≤ max 1 CL + max 1 CH := by linarith [le_max_right (1:ℝ) CH, le_max_left (1:ℝ) CL]
        unfold C scaleKernel
        gcongr
  · have hm := hlo chiThree hChiThree R Complex.re τ D θ hD hτ hsepτ hθ hθ₁ hβ' A U a hU hAs
    simp only [heq,hegy,← hχ] at hm
    apply hm.trans
    simp only [h,decide_false]
    have hK₀ := hK false
    dsimp [Q] at hK₀
    have hpowL' : (U:ℝ)^ν ≤ (6:ℝ)^(2*ν)*D^(6*ν) := by
      calc
        _ ≤ D^(2*ν) := hpowL
        _ ≤ D^(6*ν) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hS₁
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    calc
      _ ≤ E*(CL*(6*scaleKernel false D U R.card)*((6:ℝ)^(2*ν)*D^(6*ν))*E) := by
        simp only [scaleKernel, ite_true, Bool.false_eq_true, ite_false]
        gcongr
        all_goals first | simpa [P,scaleKernel] using hK₁ | simpa [P,scaleKernel] using hK₀
      _ = (CL*6*(6:ℝ)^(2*ν))*(E^2*D^(6*ν))*scaleKernel false D U R.card := by ring
      _ ≤ _ := by
        have hh : CL ≤ max 1 CL + max 1 CH := by linarith [le_max_right (1:ℝ) CL, le_max_left (1:ℝ) CH]
        have hE' : E^2*D^(6*ν) ≤ D^(2*ε) :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE (by decide : 2 ≤ 3))
            (by positivity)).trans hpowFinal
        unfold C scaleKernel
        gcongr

theorem exists_mod_three : ∃ chiThree : PrimitiveComplexCharacter, chiThree.modulus = 3 := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3]
    decide
  letI : Nontrivial (DirichletCharacter ℂ 3) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
  refine ⟨aZ.Wa χ hχ,?_⟩
  change χ.conductor = 3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp χ.conductor_dvd_level with h | h
  · exact (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
  · exact h



theorem principal_separated_density_above_log (η : ℝ) (hη : 0 < η) :
    ∀ᶠ D : ℝ in atTop, ∀ (R : Finset ℂ) (θ : ℝ), 7/12 ≤ θ → θ ≤ 1 →
      (∀ z ∈ R, z ≠ 1 ∧ riemannZeta z = 0 ∧ θ ≤ z.re ∧ z.re ≤ 1 ∧
        1+|z.im| ≤ D ∧ Real.log D ≤ |z.im|) →
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im-w.im|) →
      (R.card:ℝ) ≤ 8*D^((12/5:ℝ)*(1-θ)+η) := by
  classical
  obtain ⟨ε,hε,hε₁,hCount⟩ := principal_separated_density_from_scalar η hη
  obtain ⟨chiThree,hChiThree⟩ := exists_mod_three
  obtain ⟨C,hC,hScalar⟩ := eventually_scalar_mean ε hε hε₁ chiThree hChiThree
  filter_upwards [eventually_ge_atTop (1:ℝ), hCount C hC, hScalar]
    with D hD hCount hScalar
  intro R θ hθ hθ₁ hpoints hSep
  let color (z : ℂ) := (⌊z.im⌋ % 8).toNat
  have hColor (z : ℂ) (_ : z ∈ R) : color z ∈ range 8 := by
    apply mem_range.mpr
    dsimp [color]
    omega
  have hBin (j : ℕ) (_ : j ∈ range 8) :
      ((R.filter (fun z => color z = j)).card:ℝ) ≤ D^((12/5:ℝ)*(1-θ)+η) := by
    let A := R.filter (fun z => color z = j)
    have hSub : A ⊆ R := filter_subset _ _
    have hAbs (z : ℂ) (hz : z ∈ A) : |z.im| ≤ D := by
      linarith [(hpoints z (hSub hz)).2.2.2.2.1]
    have hS₁ (z : ℂ) (hz : z ∈ A) (w : ℂ) (hw : w ∈ A) (hne : z ≠ w) :=
      hSep z (hSub hz) w (hSub hw) hne
    have hCard := PrincipalPoweredReplay.floor_card_bound A Complex.im D
      (by linarith) hAbs hS₁
    have hGap (z : ℂ) (hz : z ∈ A) (w : ℂ) (hw : w ∈ A) (hne : z ≠ w) :
        2*Real.pi ≤ |z.im-w.im| := by
      have hmods : ⌊z.im⌋ % 8 = ⌊w.im⌋ % 8 := by
        have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
        dsimp [color] at h
        omega
      exact (by linarith [Real.pi_lt_d2] : 2*Real.pi ≤ 7).trans
        (PrincipalPoweredReplay.eight_floor_colors A Complex.im hS₁ z hz w hw hne hmods)
    exact hCount A θ hθ hθ₁ (fun z hz => hpoints z (hSub hz))
      (hScalar A θ (by linarith) hθ₁ hCard
        (fun z hz => ⟨(hpoints z (hSub hz)).2.2.1,(hpoints z (hSub hz)).2.2.2.1,hAbs z hz⟩) hGap)
  calc
    _ = ∑ z ∈ R, (1:ℝ) := by simp
    _ = ∑ j ∈ range 8, ∑ _z ∈ R.filter (fun z => color z = j), (1:ℝ) :=
      (sum_fiberwise_of_maps_to hColor _).symm
    _ ≤ ∑ _j ∈ range 8, D^((12/5:ℝ)*(1-θ)+η) := by
      apply sum_le_sum
      intro j hj
      simpa using hBin j hj
    _ = _ := by simp



theorem principal_separated_density (η : ℝ) (hη : 0 < η) :
    ∀ᶠ D : ℝ in atTop, ∀ (R : Finset ℂ) (θ : ℝ), 7/12 ≤ θ → θ ≤ 1 →
      (∀ z ∈ R, z ≠ 1 ∧ riemannZeta z = 0 ∧ θ ≤ z.re ∧ z.re ≤ 1 ∧ 1+|z.im| ≤ D) →
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im-w.im|) →
      (R.card:ℝ) ≤ 14*D^((12/5:ℝ)*(1-θ)+η) := by
  classical
  have hLog := (isLittleO_log_rpow_atTop hη).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog,principal_separated_density_above_log η hη]
    with D hD hLog hHigh
  intro R θ hθ hθ₁ hPoints hSep
  let H := R.filter (fun z => Real.log D ≤ |z.im|)
  let L := R.filter (fun z => ¬Real.log D ≤ |z.im|)
  have hu : (H.card:ℝ) ≤ 8*D^((12/5:ℝ)*(1-θ)+η) := by
    apply hHigh H θ hθ hθ₁
    · intro z hz
      obtain ⟨hz,hH⟩ := mem_filter.mp hz
      exact ⟨(hPoints z hz).1,(hPoints z hz).2.1,(hPoints z hz).2.2.1,
        (hPoints z hz).2.2.2.1,(hPoints z hz).2.2.2.2,hH⟩
    · exact fun z hz w hw => hSep z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
  have hlog₀ := Real.log_nonneg hD
  have hl : (L.card:ℝ) ≤ 3*(Real.log D+1) :=
    PrincipalPoweredReplay.floor_card_bound L Complex.im (Real.log D) hlog₀
      (fun z hz => (lt_of_not_ge (mem_filter.mp hz).2).le)
      (fun z hz w hw => hSep z (mem_filter.mp hz).1 w (mem_filter.mp hw).1)
  have hlog : Real.log D ≤ D^η := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hlog₀,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ D) η)]
      using hLog
  have hpow : D^η ≤ D^((12/5:ℝ)*(1-θ)+η) :=
    Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  have hOne : (1:ℝ) ≤ D^η := Real.one_le_rpow hD hη.le
  have hsum : H.card + L.card = R.card := card_filter_add_card_filter_not (s := R) _
  have heq : (H.card:ℝ)+(L.card:ℝ) = R.card := by exact_mod_cast hsum
  linarith


theorem principal_separated_density_uniform (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T θ : ℝ), 1 ≤ T → 7/12 ≤ θ → θ ≤ 1 →
      ∀ (R : Finset ℂ),
      (∀ z ∈ R, z ≠ 1 ∧ riemannZeta z = 0 ∧ θ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im-w.im|) →
      (R.card:ℝ) ≤ C*(T+2)^((12/5:ℝ)*(1-θ)+η) := by
  obtain ⟨D₀,hD₀⟩ := Filter.eventually_atTop.mp (principal_separated_density η hη)
  let C := max 14 (3*(max 1 D₀+1))
  refine ⟨C, (by exact (show (0:ℝ) ≤ 14 by norm_num).trans (le_max_left _ _)), ?_⟩
  intro T θ hT hθ hθ₁ R hPts hSep
  have hT₂ : 1 ≤ T+2 := by linarith
  have hExp : 0 ≤ (12/5:ℝ)*(1-θ)+η := by nlinarith
  by_cases h : D₀ ≤ T+2
  · apply (hD₀ (T+2) h R θ hθ hθ₁ (fun z hz => ?_) hSep).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    obtain ⟨h₁,hζ,hlo,hhi,ht⟩ := hPts z hz
    exact ⟨h₁,hζ,hlo,hhi,by linarith⟩
  · have hb := PrincipalPoweredReplay.floor_card_bound R Complex.im T (by linarith)
      (fun z hz => (hPts z hz).2.2.2.2) hSep
    have hSmall : T ≤ max 1 D₀ := by linarith [le_max_right (1:ℝ) D₀, lt_of_not_ge h]
    apply hb.trans
    calc
      _ ≤ 3*(max 1 D₀+1) := by linarith
      _ ≤ C := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right ((show (0:ℝ) ≤ 14 by norm_num).trans (le_max_left _ _))
        (Real.one_le_rpow hT₂ hExp)

end PrincipalSeparatedDensity
end

namespace PrincipalSeparatedDensity

theorem lower_for_frozen : PrincipalDensityAssembly.ZetaSeparatedBand (7/12) (3/4) := by
  intro η hη
  obtain ⟨C, hC, hcount⟩ := principal_separated_density_uniform η hη
  refine ⟨C, hC, ?_⟩
  intro T σ hT hσ hσ' Z hZ hsep
  exact hcount T σ hT hσ (hσ'.trans (by norm_num)) Z
    (fun z hz => by
      obtain ⟨h1, hzero, hlo, hhi, _, ht⟩ := hZ z hz
      exact ⟨h1, hzero, hlo, hhi, ht⟩) hsep

theorem upper_for_frozen : PrincipalDensityAssembly.ZetaSeparatedBand (3/4) 1 := by
  intro η hη
  obtain ⟨C, hC, hcount⟩ := principal_separated_density_uniform η hη
  refine ⟨C, hC, ?_⟩
  intro T σ hT hσ hσ' Z hZ hsep
  exact hcount T σ hT ((by norm_num : (7/12:ℝ) ≤ 3/4).trans hσ) hσ' Z
    (fun z hz => by
      obtain ⟨h1, hzero, hlo, hhi, _, ht⟩ := hZ z hz
      exact ⟨h1, hzero, hlo, hhi, ht⟩) hsep

end PrincipalSeparatedDensity

theorem Conjectures.Cuts.Task6868986e1a80d3206e249a8f : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) :=
  FrozenFromCorrection.frozen_from_two_zeta_bands
    PrincipalSeparatedDensity.lower_for_frozen PrincipalSeparatedDensity.upper_for_frozen

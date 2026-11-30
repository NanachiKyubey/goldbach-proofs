import Mathlib

namespace WeycherSparseQuartic

namespace CubicDivisor
open Finset Filter Asymptotics
open scoped BigOperators Topology

/-- Divisor growth estimate from the verified B13 far-inner arithmetic cuts,
adapted there from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
private theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ (e : ℝ) + 1) K), one_mul, pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_envelope (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity


/-- The squared count of signed divisor choices for a cubic-size integer
is subpolynomial in the ambient interval length. -/
theorem uniform (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ D : ℤ,
      D.natAbs ≤ K*M^3 →
        (2*(D.natAbs.divisors.card:ℝ))^2 ≤ C*(M:ℝ)^ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (6/ε)
  have hk0 : 0 < (k:ℝ) := (by positivity : 0 < 6/ε).trans hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hexp : 6*(1/(k:ℝ)) ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hk
    rw [mul_one_div, div_le_iff₀ hk0]
    linarith
  let δ : ℝ := 1/(k:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,H⟩ := divisor_envelope k hkpos
  have hCp : 0 < C := by linarith
  refine ⟨(2*C*((K:ℝ)+1)^δ)^2, by positivity, ?_⟩
  intro M hM D hD
  have hMK : D.natAbs ≤ (K+1)*M^3 :=
    hD.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have h := H ((K+1)*M^3) D.natAbs hMK
  change (D.natAbs.divisors.card:ℝ) ≤ C*(((K+1)*M^3 : ℕ):ℝ)^δ at h
  push_cast at h
  rw [Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg M)] at h
  have hbase : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  calc
    (2*(D.natAbs.divisors.card:ℝ))^2 ≤
        (2*(C*(((K:ℝ)+1)^δ * (M:ℝ)^((3:ℝ)*δ))))^2 := by
          gcongr
          norm_num at h
          exact h
    _ = (2*C*((K:ℝ)+1)^δ)^2 * (M:ℝ)^(6*δ) := by
      have H2 : ((M:ℝ)^((3:ℝ)*δ))^(2:ℕ) = (M:ℝ)^(6*δ) := by
        rw [←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
        ring_nf
      linear_combination (2*C*((K:ℝ)+1)^δ)^2*H2
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) (sq_nonneg _)
end CubicDivisor

namespace QuarticGoldbachProgressions
open Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
noncomputable section

def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k:ℂ)*(2*Real.pi*Complex.I))*(t:ℂ))

theorem mode_mul (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_mean (k : ℤ) :
    (∫ t in (0:ℝ)..1, mode k t) = (if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    simp [mode]
  · have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold mode
    rw [integral_exp_mul_complex (mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))]
    simp [h, Complex.exp_int_mul_two_pi_mul_I]

theorem mode_conj (k : ℤ) (t : ℝ) : conj (mode k t) = mode (-k) t := by
  unfold mode
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring

def charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) := ∑ a ∈ A, mode (F a) x

theorem double_charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) :
    charSum A F x ^ 2 = charSum (A ×ˢ A) (fun i => F i.1 + F i.2) x := by
  unfold charSum
  rw [pow_two, sum_product]
  simp_rw [←mode_mul]
  exact sum_mul_sum ..

theorem collision_energy {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^2) =
    (((A ×ˢ A).filter fun z => F z.1 = F z.2).card : ℝ) := by
  classical
  let U := A ×ˢ A
  have point (x : ℝ) : ((‖charSum A F x‖^2 : ℝ):ℂ) =
      ∑ z ∈ U, mode (F z.1 - F z.2) x := by
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    dsimp [U,charSum]
    rw [map_sum, sum_mul_sum, sum_product]
    simp only [mode_conj,mode_mul,sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (s:=U) (fun z _ =>
    (show Continuous (mode (F z.1 - F z.2)) by unfold mode; fun_prop).intervalIntegrable ..)]
  simp_rw [mode_mean, sub_eq_zero]
  simpa only [U, Complex.ofReal_natCast] using
    (show (∑ z ∈ U, if F z.1=F z.2 then (1:ℂ) else 0) =
        (((U.filter fun z => F z.1=F z.2).card:ℕ):ℂ) by
      rw [←sum_filter]; simp)

theorem eighth_as_collisions {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    let U := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let G := fun v : (ι×ι)×(ι×ι) => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^8) =
      (((U ×ˢ U).filter fun z => G z.1=G z.2).card : ℝ) := by
  dsimp only
  refine Eq.trans ?_ (collision_energy ((A ×ˢ A) ×ˢ (A ×ˢ A))
    (fun v => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)))
  apply intervalIntegral.integral_congr
  intro x _
  have m := double_charSum (A ×ˢ A) (fun i => F i.1+F i.2) x
  rw [←double_charSum A F x] at m
  dsimp only
  rw [←m, norm_pow, norm_pow]
  ring

end
end QuarticGoldbachProgressions

namespace QuarticProgressionMoment
open Finset Polynomial
noncomputable section

def quartic (a b c d e x : ℤ) := a*x^4+b*x^3+c*x^2+d*x+e

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def linear (t : Quad) := t.1.1+t.1.2-t.2.1-t.2.2

def defect (F : ℤ → ℤ) (t : Quad) := F t.1.1+F t.1.2-F t.2.1-F t.2.2

def offsets (t : Quad) := (t.1.1-t.2.1,t.1.1-t.2.2)

def quadCoef (a b c u v : ℤ) := (4*a*u^2+6*a*u*v+4*a*v^2-3*b*(u+v)+2*c)

theorem mixed_difference (a b c d e x u v : ℤ) :
    quartic a b c d e x + quartic a b c d e (x-u-v) -
      quartic a b c d e (x-u) - quartic a b c d e (x-v) =
    u*v*(12*a*x^2+(6*b-12*a*(u+v))*x+quadCoef a b c u v) := by
  unfold quartic quadCoef
  ring

theorem defect_offsets (a b c d e : ℤ) (t : Quad) (ht : linear t=0) :
    defect (quartic a b c d e) t = (offsets t).1*(offsets t).2*
      (12*a*t.1.1^2+(6*b-12*a*((offsets t).1+(offsets t).2))*t.1.1+
        quadCoef a b c (offsets t).1 (offsets t).2) := by
  obtain ⟨⟨x,y⟩,z,w⟩ := t
  change x+y-z-w=0 at ht
  dsimp [offsets,defect]
  convert mixed_difference a b c d e x (x-z) (x-w) using 1; grind

private def signedDivisors (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k:ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k:ℤ)))

private theorem signed_mem {k l : ℤ} (dvd : k ∣ l) (hl : l ≠ 0) : k ∈ signedDivisors l.natAbs := by
  obtain ⟨y,hy⟩ := dvd
  have mem := Nat.mem_divisors.mpr ⟨(show k.natAbs ∣ l.natAbs from ⟨y.natAbs, by rw [hy,Int.natAbs_mul]⟩), Int.natAbs_ne_zero.mpr hl⟩
  by_cases hk : 0≤k
  · exact mem_union_left _ (mem_image.mpr ⟨_,mem,by rw [Int.natCast_natAbs,abs_of_nonneg hk]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,mem,by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hk),neg_neg]⟩)

private theorem signed_card (n : ℕ) : (signedDivisors n).card ≤ 2*n.divisors.card :=
  (card_union_le ..).trans ((add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

private theorem roots_two (A B C : ℤ) (hA : A ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 2 ∧ ∀ x, A*x^2+B*x+C=0 → x∈R := by
  classical
  let p : ℤ[X] := Polynomial.C A * X^2 + Polynomial.C B * X + Polynomial.C C
  have coef : p.coeff 2 = A := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have pn : p ≠ 0 := by intro h; rw [h] at coef; simp_all
  refine ⟨p.roots.toFinset,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans (by dsimp [p]; compute_degree))
  · intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots pn).2
    simpa [p,Polynomial.IsRoot] using hx

private theorem single_offsets {a b c d e l : ℤ} (ha : a≠0) (hl : l≠0)
    (Y : Finset Quad) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=l)
    (u v : ℤ) : (Y.filter fun t => offsets t=(u,v)).card ≤ 2 := by
  classical
  let Y' := Y.filter fun t => offsets t=(u,v)
  by_cases em : Y'.Nonempty
  · have eqn (t : Quad) (ht:t∈Y') :
        u*v*(12*a*t.1.1^2+(6*b-12*a*(u+v))*t.1.1+quadCoef a b c u v)=l := by
      obtain ⟨mem,off⟩ := mem_filter.mp ht
      simpa only [off] using ((defect_offsets a b c d e t (lin t mem)).symm.trans (val t mem))
    obtain ⟨z,hz⟩ := em
    have uv : u*v≠0 := by intro bad; have witness:=eqn z hz; rw [bad,zero_mul] at witness; exact hl witness.symm
    obtain ⟨R,card,contains⟩ := roots_two (u*v*(12*a)) (u*v*(6*b-12*a*(u+v))) (u*v*quadCoef a b c u v-l) (by exact mul_ne_zero uv (mul_ne_zero (by decide) ha))
    refine (card_le_card_of_injOn (fun t : Quad => t.1.1) (fun t ht => contains _ (by linarith only [eqn t ht])) ?_).trans card
    intro t ht z hz zz
    obtain ⟨⟨i,j⟩,k,m⟩:=t
    obtain ⟨⟨i',j'⟩,k',m'⟩:=z
    obtain ⟨ht,ot⟩ := mem_filter.mp ht
    obtain ⟨hz,oz⟩ := mem_filter.mp hz
    have lt := lin _ ht
    have lz := lin _ hz
    simp only [offsets,Prod.mk.injEq] at ot oz
    dsimp [linear] at lt lz
    change i=i' at zz
    simp only [Prod.mk.injEq]; omega
  · change Y'.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp em]

theorem nonzero_slice {a b c d e l : ℤ} (ha : a≠0) (hl:l≠0)
    (Y : Finset Quad) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=l) :
    Y.card ≤ 2*(2*l.natAbs.divisors.card)^2 := by
  classical
  let V := signedDivisors l.natAbs
  have map : (Y:Set Quad).MapsTo offsets (V ×ˢ V : Finset _) := by
    intro t ht
    have h := (defect_offsets a b c d e t (lin t ht)).symm.trans (val t ht)
    refine mem_product.mpr ⟨signed_mem ?_ hl,signed_mem ?_ hl⟩
    · rw [←h]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · rw [←h]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _p ∈ V ×ˢ V, 2 := sum_le_sum (fun ⟨u,v⟩ _ => single_offsets ha hl Y lin val u v)
    _ = 2*(V.card)^2 := by simp [pow_two, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (signed_card _) _)

end
end QuarticProgressionMoment


namespace QuarticProgressionMoment
open Finset Polynomial
noncomputable section

private theorem poly_roots (p : ℤ[X]) {k:ℕ} (hp:p≠0) (hd:p.natDegree≤k) :
    ∃ R : Finset ℤ, R.card ≤ k ∧ ∀ x, p.eval x=0 → x∈R := by
  classical
  exact ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hd),
    fun x h => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 h)⟩

private theorem quartic_roots (a b c d e : ℤ) (ha : a ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 4 ∧ ∀ x, quartic a b c d e x=0 → x∈R := by
  let p : ℤ[X] := C a*X^4+C b*X^3+C c*X^2+C d*X+C e
  have cf : p.coeff 4=a := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have hp : p≠0 := by intro eqn; rw [eqn] at cf; simp_all
  obtain ⟨R,cap,mem⟩ := poly_roots p hp (show p.natDegree ≤ 4 by dsimp [p]; compute_degree)
  exact ⟨R,cap,fun x eqn => mem x (by simpa [p,quartic] using eqn)⟩

private theorem cubic_roots (a b c d : ℤ) (ha : a ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 3 ∧ ∀ x, a*x^3+b*x^2+c*x+d=0 → x∈R := by
  let p : ℤ[X] := C a*X^3+C b*X^2+C c*X+C d
  have cf : p.coeff 3=a := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have hp : p≠0 := by intro eqn; rw [eqn] at cf; simp_all
  obtain ⟨R,cap,mem⟩ := poly_roots p hp (show p.natDegree ≤ 3 by dsimp [p]; compute_degree)
  exact ⟨R,cap,fun x eqn => mem x (by simpa [p] using eqn)⟩

theorem zero_slice {a b c d e : ℤ} (ha:a≠0) (A:Finset ℤ) (Y:Finset Quad)
    (sub : ∀ t∈Y, t.1∈A ×ˢ A) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=0) :
    Y.card ≤ 4*A.card^2 := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=A ×ˢ A) sub]
  calc
    _ ≤ ∑ _xy∈A ×ˢ A, 4 := by
      refine sum_le_sum fun ⟨x,y⟩ _ => ?_
      let s := x+y
      let F := quartic a b c d e
      obtain ⟨R,size,mem⟩ := quartic_roots (2*a) (-4*a*s) (6*a*s^2+3*b*s+2*c)
        (-4*a*s^3-3*b*s^2-2*c*s) (a*s^4+b*s^3+c*s^2+d*s+2*e-F x-F y) (mul_ne_zero (by decide) ha)
      have eqs (u:Quad) (hu:u∈Y.filter (fun t => t.1=(x,y))) : u.1=(x,y) ∧ u.2.2=s-u.2.1 := by
        have ⟨hy,he⟩ := mem_filter.mp hu
        have h:=lin u hy
        unfold linear at h
        rw [he] at h
        exact ⟨he,by dsimp [s]; dsimp at h; omega⟩
      refine (card_le_card_of_injOn (fun t : Quad => t.2.1) (fun t ht => ?_) ?_).trans size
      · obtain ⟨lx,rx⟩ := eqs t ht
        have h := val t (mem_filter.mp ht).1
        unfold defect at h
        rw [lx,rx] at h
        apply mem
        dsimp [F,quartic] at h ⊢
        linarith only [h]
      · intro t ht v hv eqn
        obtain ⟨l₁,r₁⟩ := eqs t ht
        obtain ⟨l₂,r₂⟩ := eqs v hv
        change t.2.1=v.2.1 at eqn
        exact Prod.ext (l₁.trans l₂.symm) (Prod.ext eqn (by rw [r₁,r₂,eqn]))
    _ = _ := by simp [pow_two]; ring

def firstDifference (F : ℤ→ℤ) (t : ℤ×ℤ) := F t.1 - F t.2

theorem nonzero_difference {a b c d e l : ℤ} (ha:a≠0) (hl:l≠0) (Y:Finset (ℤ×ℤ))
    (val : ∀ t∈Y, firstDifference (quartic a b c d e) t=l) : Y.card ≤ 3*(2*l.natAbs.divisors.card) := by
  classical
  let shift (t : ℤ×ℤ) := t.1-t.2
  let V := signedDivisors l.natAbs
  let F := quartic a b c d e
  have diff (x u:ℤ) : F x-F (x-u)=u*(4*a*x^3+(-6*a*u+3*b)*x^2+(4*a*u^2-3*b*u+2*c)*x+(-a*u^3+b*u^2-c*u+d)) := by
    dsimp [F,quartic]; ring
  have wit (t : ℤ×ℤ) (ht:t∈Y) : shift t*(4*a*t.1^3+(-6*a*shift t+3*b)*t.1^2+(4*a*(shift t)^2-3*b*shift t+2*c)*t.1+(-a*(shift t)^3+b*(shift t)^2-c*shift t+d))=l := by
    rw [←diff,show t.1-shift t=t.2 by dsimp [shift]; ring]
    exact val t ht
  have map : (Y:Set _).MapsTo shift V := by
    intro t ht
    apply signed_mem _ hl
    rw [←wit t ht]
    exact dvd_mul_right ..
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _u ∈ V, 3 := by
      refine sum_le_sum fun u hu => ?_
      let Y' := Y.filter (fun z => shift z=u)
      by_cases he : Y'.Nonempty
      · obtain ⟨z,hz⟩ := he
        have hv := wit z (mem_filter.mp hz).1
        rw [(mem_filter.mp hz).2] at hv
        have up : u≠0 := by intro bad; rw [bad,zero_mul] at hv; exact hl hv.symm
        obtain ⟨R,size,mem⟩ := cubic_roots (u*(4*a)) (u*(-6*a*u+3*b))
          (u*(4*a*u^2-3*b*u+2*c)) (u*(-a*u^3+b*u^2-c*u+d)-l) (mul_ne_zero up (mul_ne_zero (by decide) ha))
        refine (card_le_card_of_injOn (fun t : ℤ×ℤ => t.1) (fun t ht => ?_) ?_).trans size
        · have eqn := wit t (mem_filter.mp ht).1
          rw [(mem_filter.mp ht).2] at eqn
          exact mem t.1 (by linarith only [eqn])
        · intro t ht v hv eqn
          have a1 := (mem_filter.mp ht).2; have a2 := (mem_filter.mp hv).2
          dsimp [shift] at a1 a2
          change t.1=v.1 at eqn
          exact Prod.ext eqn (by omega)
      · change Y'.card ≤ 3
        simp [not_nonempty_iff_eq_empty.mp he]
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; nlinarith [signed_card l.natAbs]

theorem zero_difference {a b c d e : ℤ} (ha:a≠0) (A:Finset ℤ) (Y:Finset (ℤ×ℤ))
    (sub : ∀ t∈Y, t.1∈A) (val : ∀ t∈Y, firstDifference (quartic a b c d e) t=0) : Y.card ≤ 4*A.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=A) sub]
  calc
    _ ≤ ∑ _x∈A, 4 := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨R,size,mem⟩ := quartic_roots a b c d (e-quartic a b c d e x) ha
      refine (card_le_card_of_injOn (fun t : ℤ×ℤ => t.2) (fun t ht => ?_) ?_).trans size
      · have h := val t (mem_filter.mp ht).1
        unfold firstDifference at h
        rw [(mem_filter.mp ht).2] at h
        exact mem _ (by unfold quartic at h ⊢; linarith only [h])
      · intro t ht u hu eqn
        exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm) eqn
    _ = _ := by simp; ring
end
end QuarticProgressionMoment



namespace QuarticProgressionCount
open Finset Set
noncomputable section

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def population (A : Finset ℤ) := (A ×ˢ A) ×ˢ (A ×ˢ A)
def pairValue (F : ℤ → ℤ) (t : ℤ × ℤ) := F t.1+F t.2
def total (F : ℤ → ℤ) (t : Quad) := pairValue F t.1+pairValue F t.2
def firstLinear (t : Quad) := t.1.1+t.1.2
def defect (F : ℤ → ℤ) (t : Quad) := F t.1.1+F t.1.2-F t.2.1-F t.2.2
def linear (t : Quad) := t.1.1+t.1.2-t.2.1-t.2.2

def matchSet {α β κ : Type*} [DecidableEq κ] (A : Finset α) (B : Finset β) (f : α → κ) (g : β → κ) :=
  (A ×ˢ B).filter (fun z => f z.1 = g z.2)

theorem match_count {α β κ : Type*} [DecidableEq κ] (A : Finset α) (B : Finset β) (f : α → κ) (g : β → κ) :
    (matchSet A B f g).card = ∑ b∈B, (A.filter fun a => f a=g b).card := by
  classical
  simp only [matchSet,card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]

theorem match_by_color {α κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
    (A : Finset α) (f : α→κ) (g : α→τ) (C : Finset τ) (hC : (A:Set α).MapsTo g C) :
    (matchSet A A f f).card ≤ C.card * (matchSet A A (fun x => (f x,g x)) (fun x => (f x,g x))).card := by
  classical
  let V := A.image f
  let B (v:κ) := A.filter fun x => f x=v
  let D (v:κ) (c:τ) := (B v).filter fun x => g x=c
  have equal (v:κ) : (B v).card = ∑ c∈C, (D v c).card :=
    card_eq_sum_card_fiberwise fun x hx => hC ((mem_filter.mp hx).1)
  have grouped (s : Finset α) (T : α→ℕ) (v : κ) (const : ∀ x∈B v, T x=s.card) :
      ∑ x∈B v, T x = (B v).card*s.card := by
    calc
      _ = ∑ _x∈B v, s.card := sum_congr rfl const
      _ = _ := by simp
  have span : (A:Set α).MapsTo f V := fun x hx => mem_image_of_mem _ hx
  have lhs : (matchSet A A f f).card = ∑ v∈V, ((B v).card)^2 := by
    rw [match_count,←sum_fiberwise_of_maps_to span]
    refine sum_congr rfl fun v hv => ?_
    change (∑ x∈B v, _) = _
    rw [grouped (B v) _ v (by intro x hx; rw [(mem_filter.mp hx).2])]
    ring
  have rhs : (matchSet A A (fun x => (f x,g x)) (fun x => (f x,g x))).card =
      ∑ v∈V, ∑ c∈C, ((D v c).card)^2 := by
    rw [match_count,←sum_fiberwise_of_maps_to span]
    refine sum_congr rfl fun v hv => ?_
    have cg : ((B v):Set α).MapsTo g C := fun x hx => hC ((mem_filter.mp hx).1)
    rw [←sum_fiberwise_of_maps_to cg]
    refine sum_congr rfl fun c hc => ?_
    change (∑ x∈D v c, _)=_
    have val (x:α) (hx:x∈D v c) :
        (A.filter fun a => (f a,g a)=(f x,g x)) = D v c := by
      have ⟨bx,gx⟩ := mem_filter.mp hx
      have fx := (mem_filter.mp bx).2
      ext y
      simp [D,B,fx,gx,and_assoc]
    simp only [sum_congr rfl (fun x hx => congrArg card (val x hx)),sum_const,nsmul_eq_mul,pow_two,Nat.cast_id]
  rw [lhs,rhs,mul_sum]
  exact sum_le_sum fun v _ => by rw [equal]; exact sq_sum_le_card_mul_sum_sq ..

private def rotate (r : Quad × Quad) : Quad × Quad := ((r.1.1,r.2.1),(r.2.2,r.1.2))
private def unrotate (r : Quad × Quad) : Quad × Quad := ((r.1.1,r.2.2),(r.1.2,r.2.1))

theorem zero_slice_reindex (A : Finset ℤ) (F : ℤ→ℤ) :
    (matchSet (population A) (population A) (fun x => (total F x,firstLinear x))
      (fun x => (total F x,firstLinear x))).card =
    (matchSet ((population A).filter fun x => linear x=0) (population A) (defect F) (defect F)).card := by
  classical
  let L := matchSet (population A) (population A) (fun x => (total F x,firstLinear x))
      (fun x => (total F x,firstLinear x))
  let R := matchSet ((population A).filter fun x => linear x=0) (population A) (defect F) (defect F)
  have forward (r : Quad×Quad) : r∈L ↔ rotate r∈R := by
    simp only [L,R,matchSet,population,rotate,mem_filter,mem_product,Prod.mk.injEq,total,pairValue,linear,firstLinear,defect]
    grind
  exact card_bij' (fun r _ => rotate r) (fun r _ => unrotate r)
    (fun r h => (forward r).mp h) (fun r h => (forward (unrotate r)).mpr h) (fun _ _ => rfl) (fun _ _ => rfl)

end
end QuarticProgressionCount


namespace QuarticProgressionCount
open Finset
noncomputable section

theorem match_zero_tail {α β : Type*} (A : Finset α) (B : Finset β) (f : α→ℤ) (g : β→ℤ)
    (z h : ℕ) (zero : (A.filter fun a => f a=0).card ≤ z)
    (tail : ∀ b∈B, g b ≠ 0 → (A.filter fun a => f a=g b).card ≤ h) :
    (matchSet A B f g).card ≤ z*(B.filter fun b => g b=0).card+h*B.card := by
  classical
  rw [match_count]
  calc
    _ ≤ ∑ b∈B, ((if g b=0 then z else 0) + h) := by
      refine sum_le_sum fun b hb => ?_
      by_cases is0 : g b=0
      · simpa [is0] using zero.trans (Nat.le_add_right z h)
      · simpa [is0] using tail b hb is0
    _ = _ := by simp [sum_add_distrib, Finset.sum_ite, Nat.mul_comm]

private def diffRotate (t : Quad) : Quad := ((t.1.1,t.2.1),(t.2.2,t.1.2))
private def diffUnrotate (t : Quad) : Quad := ((t.1.1,t.2.2),(t.1.2,t.2.1))

theorem fourth_reindex (A : Finset ℤ) (F : ℤ→ℤ) :
    ((population A).filter fun y => defect F y=0).card =
      (matchSet (A ×ˢ A) (A ×ˢ A) (QuarticProgressionMoment.firstDifference F)
        (QuarticProgressionMoment.firstDifference F)).card := by
  classical
  let L := (population A).filter (fun y => defect F y=0)
  let R := matchSet (A ×ˢ A) (A ×ˢ A) (QuarticProgressionMoment.firstDifference F) (QuarticProgressionMoment.firstDifference F)
  have fwd (t : Quad) : t∈L ↔ diffRotate t∈R := by
    simp only [L,R,matchSet,population,diffRotate,defect,QuarticProgressionMoment.firstDifference]
    grind
  exact card_bij' (fun t _ => diffRotate t) (fun t _ => diffUnrotate t)
    (fun t h => (fwd t).mp h) (fun t h => (fwd (diffUnrotate t)).mpr h)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem quartic_energy (a b c d e : ℤ) (ha:a≠0) (A : Finset ℤ) (N D : ℕ)
    (box : ∀ x∈A, 0≤x ∧ x≤(N:ℤ))
    (div₁ : ∀ t∈A ×ˢ A, let j := QuarticProgressionMoment.firstDifference (QuarticProgressionMoment.quartic a b c d e) t;
      j≠0 → j.natAbs.divisors.card ≤ D)
    (div₂ : ∀ t∈population A, let j := defect (QuarticProgressionMoment.quartic a b c d e) t;
      j≠0 → j.natAbs.divisors.card ≤ D) :
    let F := QuarticProgressionMoment.quartic a b c d e
    (matchSet (population A) (population A) (total F) (total F)).card ≤
      (2*N+1)*(64+24*D+8*D^2)*A.card^4 := by
  classical
  let F := QuarticProgressionMoment.quartic a b c d e
  let U := population A
  let P := A ×ˢ A
  let E := U.filter fun t => linear t=0
  let f := QuarticProgressionMoment.firstDifference F
  have zeroDif : (P.filter fun t => f t=0).card ≤ 4*A.card :=
    QuarticProgressionMoment.zero_difference ha A _ (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)
      (fun t ht => (mem_filter.mp ht).2)
  have fourth : (U.filter fun t => defect F t=0).card ≤ (16+6*D)*A.card^2 := by
    rw [show U=population A from rfl,fourth_reindex]
    have r := match_zero_tail P P f f (4*A.card) (3*(2*D)) zeroDif (by
      intro t ht hn
      have bound := QuarticProgressionMoment.nonzero_difference ha hn (P.filter fun x => f x=f t)
        (fun x hx => (mem_filter.mp hx).2)
      exact bound.trans (by gcongr; exact div₁ t ht hn))
    apply r.trans
    calc
      _ ≤ 4*A.card*(4*A.card)+3*(2*D)*P.card := by gcongr
      _ = _ := by simp [P]; ring
  have zeroSim : (E.filter fun t => defect F t=0).card ≤ 4*A.card^2 :=
    QuarticProgressionMoment.zero_slice ha A _ (fun t ht => (mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1).1)
      (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2) (fun t ht => (mem_filter.mp ht).2)
  have all := match_zero_tail E U (defect F) (defect F) (4*A.card^2) (2*(2*D)^2) zeroSim (by
    intro t ht hn
    have h := QuarticProgressionMoment.nonzero_slice ha hn (E.filter fun x => defect F x=defect F t)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2) (fun x hx => (mem_filter.mp hx).2)
    exact h.trans (by gcongr; exact div₂ t ht hn))
  let C := Finset.Icc (0:ℤ) (2*N)
  have colors : (U : Set Quad).MapsTo firstLinear C := by
    intro t ht
    have pair := (mem_product.mp ht).1
    obtain ⟨bx,by'⟩ := mem_product.mp pair
    obtain ⟨xl,xr⟩ := box _ bx
    obtain ⟨yl,yr⟩ := box _ by'
    exact mem_Icc.mpr ⟨by dsimp [firstLinear]; omega, by dsimp [firstLinear]; omega⟩
  have cuts := match_by_color U (total F) firstLinear C colors
  rw [show U=population A from rfl,zero_slice_reindex] at cuts
  apply cuts.trans
  have cn : C.card=2*N+1 := by simp [C,Int.card_Icc]; omega
  rw [cn]
  calc
    _ ≤ (2*N+1)*(4*A.card^2*(U.filter fun t => defect F t=0).card+2*(2*D)^2*U.card) := Nat.mul_le_mul_left _ all
    _ ≤ (2*N+1)*(4*A.card^2*((16+6*D)*A.card^2)+2*(2*D)^2*U.card) := by gcongr
    _ = _ := by simp [U,population]; ring

end
end QuarticProgressionCount


namespace QuarticProgressionCount
open Finset Polynomial QuarticProgressionMoment
noncomputable section

theorem eval_four (P : ℤ[X]) (hp:P.natDegree=4) (x:ℤ) :
    P.eval x = quartic (P.coeff 4) (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  rw [Polynomial.eval_eq_sum_range' (n:=5) (by omega)]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,quartic]
  ring

private theorem poly_size (a b c d e x : ℤ) {N : ℕ} (hN : 1≤N) (hx : x.natAbs ≤ N) :
    (quartic a b c d e x).natAbs ≤ (a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs)*N^4 := by
  have p (j:ℕ) (hj:j≤4) : x.natAbs^j ≤ N^4 :=
    (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hN hj)
  have tri (k l m r s:ℤ) : (k+l+m+r+s).natAbs ≤ k.natAbs+l.natAbs+m.natAbs+r.natAbs+s.natAbs := by
    have a1:=Int.natAbs_add_le k l
    have a2:=Int.natAbs_add_le (k+l) m
    have a3:=Int.natAbs_add_le (k+l+m) r
    have a4:=Int.natAbs_add_le (k+l+m+r) s
    omega
  apply (tri _ _ _ _ _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  calc
    _ ≤ a.natAbs*N^4+b.natAbs*N^4+c.natAbs*N^4+d.natAbs*N^4+e.natAbs*N^4 := by
      gcongr
      all_goals first | exact p _ (by decide) | simpa using p 1 (by decide) | exact Nat.le_mul_of_pos_right _ (pow_pos hN _)
    _ = _ := by ring

theorem polynomial_energy (P : ℤ[X]) (hp:P.natDegree=4) (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ N:ℕ, 2≤N → ∀ A : Finset ℤ, (∀ x∈A, 0≤x ∧ x≤(N:ℤ)) →
      ((matchSet (population A) (population A) (total P.eval) (total P.eval)).card:ℝ) ≤
        C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  classical
  let a:=P.coeff 4; let b:=P.coeff 3; let c:=P.coeff 2; let d:=P.coeff 1; let e:=P.coeff 0
  let F:=quartic a b c d e
  let H:=a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs
  have ha : a≠0 := by dsimp [a]; rw [←hp,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hp)
  obtain ⟨C,C0,dist⟩ := CubicDivisor.uniform (4*H) (ε/2) (by positivity)
  refine ⟨3*(64+32*(1+C)),by positivity,?_⟩
  intro N hn A box
  have N1 : 1≤N := by omega
  have R1 : 1≤(N:ℝ) := by exact_mod_cast N1
  have Npos : 0<(N:ℝ) := zero_lt_one.trans_le R1
  let B:=4*H*N^4
  let R:=Finset.range (B+1)
  let D:=R.sup (fun v=>v.divisors.card)
  have bound {v:ℕ} (hv:v≤B) : v.divisors.card≤D := le_sup (f:=fun v:ℕ=>v.divisors.card) (mem_range.mpr (by omega))
  have fbd (x:ℤ) (hx:x∈A) : (F x).natAbs ≤ H*N^4 :=
    poly_size a b c d e x N1 (by obtain ⟨h₁,h₂⟩:=box x hx; exact_mod_cast (show (x.natAbs:ℤ)≤N by rw [Int.natCast_natAbs,abs_of_nonneg h₁]; exact h₂))
  have sub (u v:ℤ) : (u-v).natAbs ≤ u.natAbs+v.natAbs := by simpa [sub_eq_add_neg] using Int.natAbs_add_le u (-v)
  have bd₁ (z:ℤ×ℤ) (hz:z∈A ×ˢ A) : (firstDifference F z).natAbs ≤ B := by
    obtain ⟨xl,xr⟩:=mem_product.mp hz
    have e1 := fbd _ xl; have e2 := fbd _ xr
    have s:=sub (F z.1) (F z.2)
    dsimp [B,firstDifference]; rw [Nat.mul_assoc]; omega
  have bd₂ (t:QuarticProgressionCount.Quad) (ht:t∈population A) : (QuarticProgressionCount.defect F t).natAbs ≤ B := by
    obtain ⟨left,right⟩:=mem_product.mp ht
    obtain ⟨lx,ly⟩:=mem_product.mp left
    obtain ⟨rx,ry⟩:=mem_product.mp right
    have s1:=Int.natAbs_add_le (F t.1.1) (F t.1.2)
    have s2:=sub (F t.1.1+F t.1.2) (F t.2.1)
    have s3:=sub (F t.1.1+F t.1.2-F t.2.1) (F t.2.2)
    have b1:=fbd _ lx; have b2:=fbd _ ly; have b3:=fbd _ rx; have b4:=fbd _ ry
    dsimp [QuarticProgressionCount.defect,B]; rw [Nat.mul_assoc]; omega
  have E := quartic_energy a b c d e ha A N D box (fun z hz _ => bound (bd₁ z hz)) (fun t ht _ => bound (bd₂ t ht))
  have eqF : P.eval=F := funext (eval_four P hp)
  rw [eqF]
  apply (Nat.cast_le.mpr E).trans
  obtain ⟨v,hv,vD⟩ := exists_mem_eq_sup R (by simp [R]) (fun v:ℕ=>v.divisors.card)
  have vv : v≤B := Nat.lt_succ_iff.mp (mem_range.mp hv)
  have np : N^4 ≤ (N^2)^3 := by rw [←pow_mul]; exact Nat.pow_le_pow_right N1 (by decide)
  have h := dist (N^2) (by nlinarith) (v:ℤ) (by simpa [B] using vv.trans (Nat.mul_le_mul_left (4*H) np))
  have rr : ((N:ℝ)^2)^(ε/2)=(N:ℝ)^ε := by rw [←Real.rpow_natCast,←Real.rpow_mul Npos.le]; norm_num; congr 1; ring
  have D2 : (2*(D:ℝ))^2 ≤ C*(N:ℝ)^ε := by simpa only [D,vD,Int.natAbs_natCast,Nat.cast_pow,rr] using h
  have npow:=Real.one_le_rpow R1 hε.le
  have ds : 0≤(D:ℝ) := Nat.cast_nonneg _
  have s1 : (64+24*(D:ℝ)+8*(D:ℝ)^2) ≤ (64+32*(1+C))*(N:ℝ)^ε := by
    nlinarith [sq_nonneg ((D:ℝ)-1),mul_le_mul_of_nonneg_right C0.le (sub_nonneg.mpr npow)]
  push_cast
  rw [Real.rpow_add Npos,Real.rpow_one]
  calc
    _ ≤ (3*(N:ℝ))*((64+32*(1+C))*(N:ℝ)^ε)*(A.card:ℝ)^4 := by gcongr; linarith
    _ = _ := by ring
end
end QuarticProgressionCount

namespace QuarticGoldbachProgressions
open Finset MeasureTheory Polynomial QuarticProgressionCount
noncomputable section

/-- Eighth moment for every exceptional index set, using its actual cardinality. -/
theorem exceptional_eighth (P : ℤ[X]) (deg : P.natDegree=4) (η:ℝ) (eta : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∫ t in Set.Icc (0:ℝ) 1, ‖charSum A (fun i => -(2*P.eval (i:ℤ))) t‖^8) ≤
        C*(N:ℝ)^(1+η)*(A.card:ℝ)^4 := by
  let Q := Polynomial.C (-2:ℤ)*P
  have qdeg : Q.natDegree=4 := (Polynomial.natDegree_C_mul (by decide : (-2:ℤ)≠0)).trans deg
  obtain ⟨C,hC,bound⟩ := polynomial_energy Q qdeg η eta
  refine ⟨C,hC,?_⟩
  intro N hn A ha
  let B : Finset ℤ := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have bx : ∀ x∈B, 0≤x ∧ x≤(N:ℤ) := by
    intro x hx
    obtain ⟨n,hn,rx⟩ := mem_map.mp hx
    subst x
    change (0:ℤ)≤n ∧ (n:ℤ)≤N
    exact ⟨Int.natCast_nonneg n, by exact_mod_cast (mem_Icc.mp (ha hn)).2⟩
  have sum_eq (t:ℝ) : charSum A (fun i => -(2*P.eval (i:ℤ))) t = charSum B Q.eval t := by
    dsimp only [charSum,B]
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp [Q, Nat.castEmbedding_apply]
  simp_rw [sum_eq]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),eighth_as_collisions]
  let U := (B ×ˢ B) ×ˢ (B ×ˢ B)
  let f (x : (ℤ×ℤ)×(ℤ×ℤ)) := Q.eval x.1.1 + Q.eval x.1.2 + (Q.eval x.2.1 + Q.eval x.2.2)
  have eqn : ((U ×ˢ U).filter fun z => f z.1=f z.2) =
      matchSet (population B) (population B) (total Q.eval) (total Q.eval) := by
    ext x
    constructor <;> intro hx <;> exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
  change (((U ×ˢ U).filter fun z => f z.1=f z.2).card:ℝ) ≤ _
  rw [eqn]
  simpa only [B,Finset.card_map] using bound N hn B bx

end
end QuarticGoldbachProgressions

open Finset MeasureTheory

theorem sparse_eighth : ∀ (P : Polynomial ℤ), P.natDegree = 4 →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∫ t in Set.Icc (0 : ℝ) 1,
        ‖∑ n ∈ A, Complex.exp
          ((((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ))
        ≤ C * (N : ℝ) ^ (1 + η) * (A.card : ℝ) ^ (4 : ℕ) := by
  intro P deg η hη
  exact QuarticGoldbachProgressions.exceptional_eighth P deg η hη

end WeycherSparseQuartic

theorem Conjectures.Cuts.Task157a2f6b200deda9a95f7a2e : (∀ (x1 : Polynomial ℤ), x1.natDegree = (4 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, ∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x11 ∈ x8, Complex.exp (↑(-((2 : ℤ) * Polynomial.eval (↑x11) x1)) * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x10)‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ ((1 : ℝ) + x3) * ↑x8.card ^ (4 : ℕ)) := by
  exact WeycherSparseQuartic.sparse_eighth

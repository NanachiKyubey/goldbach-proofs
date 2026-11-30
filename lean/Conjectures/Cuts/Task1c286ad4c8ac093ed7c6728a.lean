import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.FactorNormalize
import Conjectures.Goldbach.UnitCrtProduct

-- A fixed wheel is chosen before sending n to infinity. Its modulus is allowed
-- to depend on the prescribed saving and the fixed factor ratio.

open Finset

namespace RoughChenWheel

-- On a fixed wheel, multiplication by the first prime merely permutes the
-- possible unit residues of the second prime. This also applies when n shares
-- prime factors with the wheel.
theorem pair_count {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]
    (n : R) [DecidablePred (fun a : Rˣ => IsUnit (n-(a:R)))]
    [DecidablePred (fun z : Rˣ × Rˣ => IsUnit (n-((z.1*z.2:Rˣ):R)))] :
    ((univ : Finset (Rˣ × Rˣ)).filter (fun (z : Rˣ × Rˣ) => IsUnit (n-((z.1*z.2:Rˣ):R)))).card =
      Fintype.card Rˣ * ((univ : Finset Rˣ).filter (fun (a : Rˣ) => IsUnit (n-(a:R)))).card := by
  classical
  let A := (univ : Finset (Rˣ × Rˣ)).filter (fun (z : Rˣ × Rˣ) => IsUnit (n-((z.1*z.2:Rˣ):R)))
  let V := (univ : Finset Rˣ).filter (fun (a : Rˣ) => IsUnit (n-(a:R)))
  let e : (Rˣ × Rˣ) ≃ (Rˣ × Rˣ) :=
    { toFun := fun z => (z.1,z.1*z.2)
      invFun := fun z => (z.1,z.1⁻¹*z.2)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  have he : A.map e.toEmbedding = univ.product V := by
    ext w
    constructor
    · intro h
      obtain ⟨u,hu,heq⟩ := mem_map.mp h
      subst w
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩⟩
    · intro h
      obtain ⟨_,hw⟩ := mem_product.mp h
      refine mem_map.mpr ⟨e.symm w,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply w⟩
      have hn := (mem_filter.mp hw).2
      simpa [e] using hn
  change A.card = Fintype.card Rˣ * V.card
  calc
    A.card = (A.map e.toEmbedding).card := (card_map _).symm
    _ = (univ.product V).card := congrArg Finset.card he
    _ = (univ : Finset Rˣ).card * V.card := card_product _ _
    _ = _ := by rw [card_univ]

-- This finite fiber-counting step allows independent, classwise PNT upper
-- bounds for both prime factors. No distribution estimate enters the identity.
theorem bounded_fibers {α β G H : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq G] [DecidableEq H] (P : Finset α) (Q : Finset β)
    (f : α → G) (g : β → H) (W : Finset (G × H)) (A B : ℕ)
    (hP : ∀ u, ((P.filter (fun p => f p=u)).card) ≤ A)
    (hQ : ∀ v, ((Q.filter (fun q => g q=v)).card) ≤ B) :
    (((P.product Q).filter (fun z => (f z.1,g z.2) ∈ W)).card) ≤ W.card*(A*B) := by
  classical
  let F := (P.product Q).filter (fun z => (f z.1,g z.2) ∈ W)
  let cells (w : G × H) := (P.filter (fun p => f p=w.1)).product (Q.filter (fun q => g q=w.2))
  have hcover : F ⊆ W.biUnion cells := by
    intro z hz
    obtain ⟨hz,hW⟩ := mem_filter.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_biUnion.mpr ⟨_,hW,mem_product.mpr ⟨mem_filter.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hq,rfl⟩⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _w ∈ W, A*B := sum_le_sum (fun w _ => by
      calc
        (cells w).card = ((P.filter (fun p => f p=w.1)).card)*((Q.filter (fun q => g q=w.2)).card) :=
          Finset.card_product _ _
        _ ≤ _ := Nat.mul_le_mul (hP _) (hQ _))
    _ = _ := by simp


end RoughChenWheel

open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens

namespace ChenBalanced

noncomputable section

def J (n : ℕ) := Icc ((n+2)/3) (2*n/3)
def V (n : ℕ) : ℝ := ((J n).card:ℝ)*n.totient/n *
    ∏ p ∈ (Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1-2/(p:ℝ))

def m (p : ℕ) : ℝ := 1-1/(p:ℝ)
def localWeight (n p : ℕ) : ℝ := if p ∣ n then m p else 1-2/(p:ℝ)
def base (p : ℕ) : ℝ := if p=2 then 1 else 1-1/((p:ℝ)-1)^2
def factor (n p : ℕ) : ℝ := if p ∣ n then (p:ℝ)/((p:ℝ)-1) else 1-1/((p:ℝ)-1)^2

private theorem local_eq (n p : ℕ) (hp : p.Prime) :
    localWeight n p = (m p)^2 * factor n p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases hd : p ∣ n <;> simp only [localWeight,m,factor,hd,ite_true,ite_false]
  all_goals field_simp
  ring

private theorem base_bounds {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    0 ≤ base p ∧ base p ≤ 1 ∧ base p ≤ factor n p := by
  by_cases h2 : p=2
  · subst p
    simp [base,factor,even_iff_two_dvd.mp hn]
    norm_num
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hsq : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hd : 1 / ((p:ℝ)-1)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hpos)).mpr hsq
  simp only [base,ite_eq_right h2,factor]
  refine ⟨by linarith, sub_le_self _ (by positivity), ?_⟩
  split_ifs
  · exact (sub_le_self _ (by positivity)).trans ((one_le_div hpos).mpr (by linarith))
  · rfl

private theorem full_local_product (n : ℕ) (hn : 7 ≤ n) (he : Even n) :
    (J n).card * (∏ p ∈ primesUpTo n, localWeight n p) ≤ V n := by
  let P := primesUpTo n
  let Q := (Icc 2 n.sqrt).filter Nat.Prime
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have htot : (n.totient:ℝ)/(n:ℝ) = ∏ p ∈ n.primeFactors, m p := by
    have h := congrArg (fun v : ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    apply (div_eq_iff hn0).2
    simpa [m,one_div,mul_comm] using h
  have hset : P.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [P,mem_filter,mem_primesUpTo,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hh,hpn⟩,hd⟩; exact ⟨hh,hd,by omega⟩
    · rintro ⟨hh,hd,hz⟩; exact ⟨⟨hh,Nat.le_of_dvd (by omega) hd⟩,hd⟩
  have splitP : (∏ p ∈ P, localWeight n p) =
       ((n.totient:ℝ)/(n:ℝ)) * ∏ p ∈ P.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)) := by
    rw [htot,←hset,←prod_filter_mul_prod_filter_not P (fun p => p ∣ n) (localWeight n)]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
  have sub : Q.filter (fun p => ¬ p ∣ n) ⊆ P.filter (fun p => ¬ p ∣ n) := by
    intro p hp
    obtain ⟨hq,hd⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp,(mem_Icc.mp hi).2.trans (Nat.sqrt_le_self _)⟩,hd⟩
  have he2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hnon (p : ℕ) (hp : p ∈ P.filter (fun r => ¬ r ∣ n)) : 0 ≤ 1-2/(p:ℝ) := by
    have hpp := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hpp.pos)).mpr (by exact_mod_cast hpp.two_le))
  have small : (∏ p ∈ P.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))) ≤
      ∏ p ∈ Q.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)) := by
    apply prod_le_prod_of_subset_of_le_one₀ sub
    · intro p hp; exact hnon p hp
    · intro p _ _; exact sub_le_self _ (by positivity)
  change (J n).card * (∏ p ∈ P, localWeight n p) ≤ _
  rw [splitP]
  calc
    _ ≤ (J n).card * (((n.totient:ℝ)/n) * ∏ p ∈ Q.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity)
    _ = V n := by unfold V; dsimp only [Q]; ring

private theorem factor_normalized_lower (n : ℕ) (S : Finset ℕ) (hn : 7 ≤ n) (he : Even n)
    (hS : S ⊆ primesUpTo n) :
    ((1/2:ℝ)*(J n).card*(primeProduct n)^2) * (∏ p ∈ S, factor n p) ≤ V n := by
  let P := primesUpTo n
  let O := P.erase 2
  have hO (p : ℕ) (hp : p ∈ O) : p.Prime ∧ 2<p := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have hh := (mem_primesUpTo.mp hp).1
    exact ⟨hh,by have := hh.two_le; omega⟩
  have h357 : ({3,5,7} : Finset ℕ) ⊆ O := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> apply mem_erase.mpr <;>
      exact ⟨by decide,mem_primesUpTo.mpr ⟨by decide,by omega⟩⟩
  have hfull : (1/2:ℝ) ≤ ∏ p ∈ P, base p := by
    have h2 : 2 ∈ P := mem_primesUpTo.mpr ⟨Nat.prime_two,by omega⟩
    rw [← mul_prod_erase P base h2]
    rw [show base 2 = 1 by norm_num [base],one_mul]
    have hh := Conjectures.Goldbach.FiniteSingularProductLower O hO h357
    have eq : (∏ p ∈ O, (if p=2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)) =
        ∏ p ∈ O, (1-1/((p:ℝ)-1)^2) :=
      prod_congr rfl (fun p hp => ite_eq_right (mem_erase.mp hp).1)
    change _ ≤ ∏ p ∈ O, (if p=2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
    rw [eq]
    linarith
  have bnd (p : ℕ) (hp : p∈P) := base_bounds he (mem_primesUpTo.mp hp).1
  have hrest : (1/2:ℝ) ≤ ∏ p ∈ P \ S, factor n p := by
    apply hfull.trans
    calc
      _ ≤ ∏ p ∈ P \ S, base p := prod_le_prod_of_subset_of_le_one₀ sdiff_subset
        (fun p hp => (bnd p hp).1) (fun p hp _ => (bnd p hp).2.1)
      _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => (bnd p (mem_sdiff.mp hp).1).1)
        (fun p hp => (bnd p (mem_sdiff.mp hp).1).2.2)
  have hgood : 0 ≤ ∏ p ∈ S, factor n p := prod_nonneg fun p hp =>
    (bnd p (hS hp)).1.trans (bnd p (hS hp)).2.2
  have hscale : (primeProduct n)^2*(∏ p ∈ P, factor n p) = ∏ p ∈ P, localWeight n p := by
    calc
      _ = (∏ p ∈ P, (m p)^2)*(∏ p ∈ P, factor n p) := by
        rw [prod_pow]; rfl
      _ = _ := (prod_mul_distrib (s:=P)).symm.trans (prod_congr rfl
        (fun p hp => (local_eq n p (mem_primesUpTo.mp hp).1).symm))
  have hprod := (mul_le_mul_of_nonneg_right hrest hgood).trans_eq (prod_sdiff hS)
  calc
    _ = ((J n).card*(primeProduct n)^2)*((1/2:ℝ)*(∏ p ∈ S, factor n p)) := by ring
    _ ≤ ((J n).card*(primeProduct n)^2)*(∏ p ∈ P, factor n p) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (J n).card*(∏ p ∈ P, localWeight n p) := by rw [mul_assoc,hscale]
    _ ≤ V n := full_local_product n hn he

def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem wheel_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p ∧ 2<p) :
    0 < modulus S := Finset.prod_pos fun p hp => (hs p hp).1.pos

private theorem crt_weights (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ 2<p) (n : ℕ) :
    (∏ p ∈ S, factor n p) * (((modulus S).totient:ℝ))^2 =
      (modulus S : ℝ) * (GoldbachUnitCRTProduct.U (modulus S) n).card ∧
    (((modulus S).totient:ℝ)) = (modulus S : ℝ) * ∏ p ∈ S, m p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [modulus,GoldbachUnitCRTProduct.U]
  | insert p S hp ih =>
    have hPS := hs p (mem_insert_self p S)
    have hS : ∀ r ∈ S, r.Prime ∧ 2<r := fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨hi,hj⟩ := ih hS
    have hd : p.Coprime (modulus S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes hPS.1 (hS r hr).1).mpr (by rintro rfl; exact hp hr)
    have hmod : modulus (insert p S) = p*modulus S := by simp [modulus,hp]
    have hpR : (2:ℝ) < p := by exact_mod_cast hPS.2
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hpm : (p:ℝ)-1 ≠ 0 := by linarith
    have hh := Conjectures.Goldbach.FactorNormalize p n hPS.1 hPS.2
    change factor n p = (p:ℝ)*(GoldbachUnitCRTProduct.U p n).card/((p:ℝ)-1)^2 at hh
    have hfac := (eq_div_iff (pow_ne_zero 2 hpm)).mp hh
    simp only [hmod,Nat.totient_mul hd,Nat.totient_prime hPS.1,
      GoldbachUnitCRTProduct.U_card_mul p (modulus S) n hPS.1.pos (wheel_pos hS) hd,
      prod_insert hp,Nat.cast_mul,Nat.cast_sub hPS.1.one_le,Nat.cast_one]
    constructor
    · calc
        _ = (factor n p*((p:ℝ)-1)^2)*((∏ r ∈ S, factor n r)*((modulus S).totient:ℝ)^2) := by ring
        _ = _ := by rw [hfac,hi]; ring
    · rw [hj]
      have hpmul : (p:ℝ)*m p = (p:ℝ)-1 := by unfold m; field_simp
      rw [←hpmul]
      ring

theorem small_odd_wheel (e : ℝ) (he : 0 < e) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 2<p) ∧
      (((modulus S).totient:ℝ)) ≤ e*(modulus S:ℝ) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let D := exp (C-mertensSecondConstant)
  have hD : 0 < D := exp_pos _
  have hlim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*D/e+1)
  obtain ⟨z,hz,hL⟩ := ((eventually_ge_atTop (3:ℕ)).and hlim).exists
  change 2*D/e+1 ≤ log (z:ℝ) at hL
  have hlog : 1 ≤ log (z:ℝ) := by linarith [div_pos (show 0<2*D by positivity) he]
  have hlog0 : 0 < log (z:ℝ) := by linarith
  have hrec := (abs_le.mp (hM z (by exact_mod_cast (show 2≤z by omega)))).1
  rw [Nat.floor_natCast] at hrec
  have hdiv : C/log (z:ℝ) ≤ C := (div_le_iff₀ hlog0).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hC.le])
  have hb : log (primeProduct z) ≤ -primeReciprocalSum z := by
    rw [log_primeProduct]
    unfold primeReciprocalSum
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro p hp
    have h := log_le_sub_one_of_pos (primeFactor_pos (mem_primesUpTo.mp hp).1)
    linarith
  have hp : primeProduct z * log (z:ℝ) ≤ D := by
    calc
      _ = exp (log (primeProduct z)+log (log (z:ℝ))) := by rw [exp_add,exp_log (primeProduct_pos _),exp_log hlog0]
      _ ≤ _ := exp_le_exp.mpr (by linarith only [hb,hdiv,hrec])
  let S := (primesUpTo z).erase 2
  have hs (p : ℕ) (pS : p∈S) : p.Prime ∧ 2<p := by
    obtain ⟨hne,hh⟩ := mem_erase.mp pS
    have hh := (mem_primesUpTo.mp hh).1
    exact ⟨hh,by have := hh.two_le; omega⟩
  refine ⟨S,hs,?_⟩
  have h2 : 2∈primesUpTo z := mem_primesUpTo.mpr ⟨Nat.prime_two,by omega⟩
  have hm := mul_prod_erase (primesUpTo z) m h2
  change m 2*(∏ p ∈ S,m p) = primeProduct z at hm
  rw [show m 2 = 1/2 by norm_num [m]] at hm
  have hbalance : (∏ p ∈ S,m p) ≤ e := by
    have hneed : 2*D ≤ e*log (z:ℝ) := by
      have ha : 2*D/e ≤ log (z:ℝ) := by linarith
      simpa [mul_comm] using (div_le_iff₀ he).mp ha
    apply le_of_mul_le_mul_right (a := log (z:ℝ)) _ hlog0
    nlinarith only [hp,hneed,congrArg (fun t:ℝ => t*log (z:ℝ)) hm]
  rw [(crt_weights S hs 0).2,mul_comm e]
  exact mul_le_mul_of_nonneg_left hbalance (Nat.cast_nonneg _)

private theorem mertens_lower : ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 3 ≤ z →
    c ≤ primeProduct z * log (z:ℝ) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let A := ∑' k : ℕ, 1/(k:ℝ)^2
  let K := mertensSecondConstant+C+2*A
  refine ⟨exp (-K),exp_pos _,?_⟩
  intro z hz
  have hzR : (3:ℝ) ≤ z := by exact_mod_cast hz
  have hL : 1 ≤ log (z:ℝ) := by
    calc 1 = log (exp 1) := (log_exp 1).symm
         _ ≤ _ := log_le_log (exp_pos _) (exp_one_lt_three.le.trans hzR)
  have hlpos : 0 < log (z:ℝ) := by linarith
  have hr := (abs_le.mp (hM z (by linarith))).2
  rw [Nat.floor_natCast] at hr
  have hdiv : C/log (z:ℝ) ≤ C := (div_le_iff₀ hlpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hL hC.le])
  have hs : (∑ p ∈ primesUpTo z, (1/(p:ℝ)^2)) ≤ A :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))).sum_le_tsum _ (fun _ _ => by positivity)
  have ht : (∑ p ∈ primesUpTo z, (-(1/(p:ℝ))-2*(1/(p:ℝ)^2))) ≤
      ∑ p ∈ primesUpTo z, log (1-1/(p:ℝ)) := by
    apply sum_le_sum
    intro p hp
    have h := (abs_le.mp (abs_log_primeFactor_add_le (mem_primesUpTo.mp hp).1)).1
    rw [show 2/(p:ℝ)^2 = 2*(1/(p:ℝ)^2) by ring] at h
    linarith only [h]
  rw [← log_primeProduct] at ht
  simp only [sum_sub_distrib,sum_neg_distrib,← mul_sum] at ht
  change -primeReciprocalSum z - 2*(∑ p ∈ primesUpTo z, 1/(p:ℝ)^2) ≤ _ at ht
  have hl : -K ≤ log (primeProduct z)+log (log (z:ℝ)) := by dsimp [K]; linarith
  calc exp (-K) ≤ exp (log (primeProduct z)+log (log (z:ℝ))) := exp_le_exp.mpr hl
       _ = _ := by rw [exp_add, exp_log (primeProduct_pos _), exp_log hlpos]

theorem weighted_floor : ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 36≤n → Even n →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → S ⊆ primesUpTo n →
      c*(n:ℝ)*(modulus S:ℝ)*(GoldbachUnitCRTProduct.U (modulus S) n).card ≤
        V n*(log (n:ℝ))^2*((modulus S).totient:ℝ)^2 := by
  obtain ⟨d,hd,hM⟩ := mertens_lower
  refine ⟨d^2/8,by positivity,?_⟩
  intro n hn he S hs hsub
  let L := log (n:ℝ)
  let M := primeProduct n
  let F := ∏ p ∈ S, factor n p
  let W := modulus S
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<n by omega))
  have hI : (n:ℝ)/4 ≤ (J n).card := by
    have h : n ≤ 4*(J n).card := by unfold J; rw [Nat.card_Icc]; omega
    have hh : (n:ℝ) ≤ 4*((J n).card:ℝ) := by exact_mod_cast h
    linarith
  have hF : 0 ≤ F := prod_nonneg (fun p hp =>
    (base_bounds he (hs p hp).1).1.trans (base_bounds he (hs p hp).1).2.2)
  have hM2 : d^2 ≤ (M*L)^2 := pow_le_pow_left₀ hd.le (hM n (by omega)) 2
  have hRaw := factor_normalized_lower n S (by omega) he hsub
  change ((1/2:ℝ)*(J n).card*M^2)*F ≤ V n at hRaw
  have hscaled : (d^2/8)*(n:ℝ)*F ≤ V n*L^2 := by
    calc
      _ ≤ (((n:ℝ)/4)/2*(M*L)^2)*F := by
        apply mul_le_mul_of_nonneg_right _ hF
        nlinarith only [mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg n)]
      _ ≤ (((1/2:ℝ)*(J n).card*M^2)*F)*L^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hI (show 0 ≤ M^2*F*L^2 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRaw (sq_nonneg _)
  have hcrt := (crt_weights S hs n).1
  change F * (W.totient:ℝ)^2 = (W:ℝ)*(GoldbachUnitCRTProduct.U W n).card at hcrt
  calc
    _ = (d^2/8)*(n:ℝ)*((W:ℝ)*(GoldbachUnitCRTProduct.U W n).card) := by ring
    _ = ((d^2/8)*(n:ℝ)*F)*(W.totient:ℝ)^2 := by rw [←hcrt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscaled (sq_nonneg _)

end
end ChenBalanced

open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens

namespace ChenBalanced

noncomputable section

def pool (W X : ℕ) := (Nat.primesLE X).filter (fun p => W < p)

def code (W p : ℕ) : (ZMod W)ˣ := by
  classical
  exact if h : IsUnit (p:ZMod W) then h.unit else 1

private theorem code_val {W p : ℕ} (hp : p.Prime) (hW : 0<W) (hw : W<p) :
    ((code W p : (ZMod W)ˣ):ZMod W) = (p:ZMod W) := by
  have hcp : p.Coprime W := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hW hw)
  have hu := (ZMod.isUnit_iff_coprime p W).mpr hcp
  simp [code,hu]

private theorem class_upper (W : ℕ) [NeZero W] :
    ∀ᶠ X : ℕ in atTop, ∀ a : (ZMod W)ˣ,
      (((pool W X).filter (fun p => code W p = a)).card : ℝ) ≤
        2*(X:ℝ)/((W.totient:ℝ)*log (X:ℝ)) := by
  classical
  apply Filter.eventually_all.mpr
  intro a
  let r := (a:ZMod W).val
  have hrZ : (r : ZMod W) = (a:ZMod W) := ZMod.natCast_zmod_val _
  have hc : r.Coprime W := (ZMod.isUnit_iff_coprime r W).mp (hrZ.symm ▸ a.isUnit)
  have hW : 0<W := Nat.pos_of_ne_zero (NeZero.ne W)
  have hφ : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hlim := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlt : (W.totient:ℝ)⁻¹ < 2/(W.totient:ℝ) := by rw [←one_div]; gcongr; norm_num
  filter_upwards [hlim.eventually_lt_const hlt,eventually_ge_atTop (2:ℕ)] with X hx hX
  have hxR : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hpX : (0:ℝ)<X := by linarith
  have hlX := log_pos hxR
  let T := (Ioc 0 X).filter (fun p => p.Prime ∧ Nat.ModEq W p r)
  change (((Ioc 0 ⌊(X:ℝ)⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq W p r)).card:ℝ) *
    log (X:ℝ)/(X:ℝ) < 2/(W.totient:ℝ) at hx
  rw [Nat.floor_natCast,div_lt_div_iff₀ hpX hφ] at hx
  have hsub : (pool W X).filter (fun p => code W p = a) ⊆ T := by
    intro p h
    obtain ⟨hp,hcode⟩ := mem_filter.mp h
    obtain ⟨hpX',hpW⟩ := mem_filter.mp hp
    obtain ⟨hpx,hpr⟩ := Nat.mem_primesLE.mp hpX'
    have eq : (p:ZMod W)=(r:ZMod W) :=
      (code_val hpr hW hpW).symm.trans ((congrArg (fun u : (ZMod W)ˣ => (u:ZMod W)) hcode).trans hrZ.symm)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,hpx⟩,hpr,(ZMod.natCast_eq_natCast_iff _ _ _).mp eq⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply (le_div_iff₀ (mul_pos hφ hlX)).mpr
  change (T.card:ℝ)*log (X:ℝ)*(W.totient:ℝ)<_ at hx
  linarith only [hx]

-- The allowed products of unit residues have exactly this population, even
-- when n is divisible by some of the wheel primes.
def allowed (W n : ℕ) [NeZero W] : Finset ((ZMod W)ˣ × (ZMod W)ˣ) := by
  classical
  exact univ.filter (fun z : (ZMod W)ˣ × (ZMod W)ˣ =>
    IsUnit ((n:ZMod W)-((z.1*z.2:(ZMod W)ˣ):ZMod W)))

private theorem allowed_card (W n : ℕ) [NeZero W] :
    (allowed W n).card = W.totient*(GoldbachUnitCRTProduct.U W n).card := by
  classical
  let VU := (univ : Finset (ZMod W)ˣ).filter
    (fun a : (ZMod W)ˣ => IsUnit ((n:ZMod W)-(a:ZMod W)))
  have bij : VU.card = (GoldbachUnitCRTProduct.good W n).card := by
    apply Finset.card_bij (fun (a : (ZMod W)ˣ) (_ : a ∈ VU) => (a:ZMod W))
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,a.isUnit,(mem_filter.mp ha).2⟩
    · intro a _ b _ h
      exact Units.ext h
    · intro t ht
      obtain ⟨_,hu,hv⟩ := mem_filter.mp ht
      exact ⟨hu.unit,mem_filter.mpr ⟨mem_univ _, by simpa only [IsUnit.unit_spec] using hv⟩, hu.unit_spec⟩
  have hh := RoughChenWheel.pair_count (n:ZMod W)
  change (allowed W n).card = Fintype.card (ZMod W)ˣ*VU.card at hh
  rw [ZMod.card_units_eq_totient,bij,←GoldbachUnitCRTProduct.card_U_eq_card_good] at hh
  exact hh

def balanced (K n : ℕ) : Finset ℕ := (J n).filter fun u =>
  u.minFac.Prime ∧ (u/u.minFac).Prime ∧ (n-u).Prime ∧ u/u.minFac ≤ K*u.minFac

private theorem geometry {K W n u : ℕ} (hK : 2≤K) (hn : 3*K*(W+1)^2+3*W+3 ≤ n)
    (hu : u ∈ balanced K n) :
    u.minFac ∈ pool W (K*n.sqrt) ∧ u/u.minFac ∈ pool W (K*n.sqrt) ∧
      (n-u).Prime ∧ W<n-u ∧ u.minFac*(u/u.minFac)=u ∧ u≤n := by
  obtain ⟨hJ,hp,hq,hcom,hbal⟩ := mem_filter.mp hu
  obtain ⟨hl,hh⟩ := mem_Icc.mp hJ
  let p := u.minFac
  let q := u/p
  have he : p*q = u := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le ⟨p,by simpa [mul_comm] using he.symm⟩
  have hUn : u ≤ n := by omega
  have hpz : p ≤ n.sqrt := Nat.le_sqrt'.mpr
    ((show p^2 ≤ u by simpa [sq,he] using Nat.mul_le_mul_left p hpq).trans hUn)
  have hn3 : n ≤ 3*u := by omega
  have hpW : W < p := by
    by_contra! h
    have hs := Nat.pow_le_pow_left (show p ≤ W+1 by omega) 2
    have hmul := Nat.mul_le_mul_left (3*K) hs
    have hqK : q ≤ K*p := hbal
    nlinarith only [hn,hn3,he,hmul,Nat.mul_le_mul_left p hqK,Nat.zero_le W]
  have hmax : n.sqrt ≤ K*n.sqrt := by
    simpa using Nat.mul_le_mul_right n.sqrt (show 1≤K by omega)
  refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz.trans hmax,hp⟩,hpW⟩,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hbal.trans (Nat.mul_le_mul_left _ hpz),hq⟩,hpW.trans_le hpq⟩,
    hcom,by omega,he,hUn⟩

private theorem wheel_upper (K W : ℕ) [NeZero W] (hK : 2≤K) :
    ∃ T : ℕ, ∀ n ≥ T, ((balanced K n).card:ℝ)*(W.totient:ℝ)^2*(log (n:ℝ))^2 ≤
      64*(K:ℝ)^2*(n:ℝ)*(W.totient:ℝ)*(GoldbachUnitCRTProduct.U W n).card := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (class_upper W)
  refine ⟨3*K*(W+1)^2+3*W+3+(M+3)^2,?_⟩
  intro n hn
  let z := n.sqrt
  let X := K*z
  let P := pool W X
  let A := ⌊2*(X:ℝ)/((W.totient:ℝ)*log (X:ℝ))⌋₊
  let B := balanced K n
  have hW := Nat.pos_of_ne_zero (NeZero.ne W)
  have hφ : (0:ℝ)< W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hg : 3*K*(W+1)^2+3*W+3≤n := by omega
  have hMz : M+3 ≤ z := Nat.le_sqrt'.mpr (by omega)
  have hz3 : 3≤z := by omega
  have hzX : z≤X := by
    dsimp [X]
    simpa using Nat.mul_le_mul_right z (show 1 ≤ K by omega)
  have hL : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have hX : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (show 1<X by omega))
  have hfib (a : (ZMod W)ˣ) : ((P.filter (fun p => code W p = a)).card) ≤ A :=
    Nat.le_floor (hM X (by omega) a)
  let Q := (P.product P).filter (fun x => (code W x.1,code W x.2) ∈ allowed W n)
  let enc (u : ℕ) := (u.minFac,u/u.minFac)
  have maps : Set.MapsTo enc (B : Set ℕ) (Q : Set _) := by
    intro u hu
    obtain ⟨hp,hq,hc,hw,hprod,hle⟩ := geometry hK hg hu
    have hp' := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have hq' := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hp,hq⟩,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change IsUnit ((n:ZMod W)-((code W u.minFac * code W (u/u.minFac) : (ZMod W)ˣ):ZMod W))
    rw [Units.val_mul, code_val hp'.2 hW (mem_filter.mp hp).2,
      code_val hq'.2 hW (mem_filter.mp hq).2, ←Nat.cast_mul,hprod,←Nat.cast_sub hle]
    exact (ZMod.isUnit_iff_coprime _ _).2 (hc.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hW hw))
  have hin : (B : Set ℕ).InjOn enc := by
    intro u _ v _ h
    have hh := congrArg (fun z : ℕ × ℕ => z.1*z.2) h
    change u.minFac*(u/u.minFac)=v.minFac*(v/v.minFac) at hh
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using hh
  have hcount := (card_le_card_of_injOn enc maps hin).trans
    (RoughChenWheel.bounded_fibers P P (code W) (code W) (allowed W n) A A hfib hfib)
  rw [allowed_card] at hcount
  have hR : (B.card:ℝ) ≤ (W.totient:ℝ)*(GoldbachUnitCRTProduct.U W n).card*((A:ℝ)*(A:ℝ)) := by
    exact_mod_cast hcount
  have haf : (A:ℝ) ≤ 2*(X:ℝ)/((W.totient:ℝ)*log (X:ℝ)) := Nat.floor_le (by positivity)
  have ha := (le_div_iff₀ (mul_pos hφ hX)).1 haf
  have hxlog : log (n:ℝ) ≤ 4 * log (X:ℝ) := by
    have hX2 : z+1 ≤ X := by
      have hh := Nat.mul_le_mul_right z hK
      dsimp only [X]
      omega
    have hnle : n ≤ X^4 :=
      (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left hX2 2).trans
        (Nat.pow_le_pow_right (by omega : 0<X) (by decide : 2≤4)))
    have hlg := log_le_log (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)
       (show (n:ℝ) ≤ (X:ℝ)^4 by exact_mod_cast hnle)
    simpa only [log_pow,Nat.cast_ofNat] using hlg
  have hA : (A:ℝ)*(W.totient:ℝ)*log (n:ℝ) ≤ 8*(K:ℝ)*(z:ℝ) := by
    change _ ≤ 2*((K*z:ℕ):ℝ) at ha
    push_cast at ha
    nlinarith only [ha,mul_le_mul_of_nonneg_left hxlog
      (show 0 ≤ (A:ℝ)*(W.totient:ℝ) by positivity)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (A:ℝ)*(W.totient:ℝ)*log (n:ℝ) by positivity) hA 2
  let U : ℝ := (GoldbachUnitCRTProduct.U W n).card
  have hU : 0≤ U := Nat.cast_nonneg _
  have hz2 : (z:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  calc
    _ ≤ ((W.totient:ℝ)*U*((A:ℝ)*(A:ℝ)))*(W.totient:ℝ)^2*(log (n:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) (sq_nonneg _)
    _ = ((W.totient:ℝ)*U)*((A:ℝ)*(W.totient:ℝ)*log (n:ℝ))^2 := by ring
    _ ≤ ((W.totient:ℝ)*U)*(8*(K:ℝ)*(z:ℝ))^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (64*(K:ℝ)^2*(W.totient:ℝ)*U)*(z:ℝ)^2 := by ring
    _ ≤ (64*(K:ℝ)^2*(W.totient:ℝ)*U)*n := mul_le_mul_of_nonneg_left hz2 (by positivity)
    _ = _ := by dsimp [U]; ring

theorem balanced_negligible (K : ℕ) (hK : 2≤K) (ε : ℝ) (he : 0<ε) :
    ∃ T : ℕ, ∀ n ≥ T, Even n → ((balanced K n).card:ℝ) ≤ ε*V n := by
  obtain ⟨c,hc,hfloor⟩ := weighted_floor
  let L := 64*(K:ℝ)^2
  have hKR : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨S,hs,hthin⟩ := small_odd_wheel (ε*c/L) (by positivity)
  let W := modulus S
  have hW : 0<W := wheel_pos hs
  let : NeZero W := ⟨hW.ne'⟩
  obtain ⟨T,hT⟩ := wheel_upper K W hK
  refine ⟨max (max 36 (S.sup id)) T,?_⟩
  intro n hn hnEven
  have hsP : S ⊆ primesUpTo n := by
    intro p hp
    exact mem_primesUpTo.mpr ⟨(hs p hp).1,(Finset.le_sup (f := id) hp).trans (by omega)⟩
  have hlow := hfloor n (by omega) hnEven S hs hsP
  let U : ℝ := (GoldbachUnitCRTProduct.U W n).card
  have hU : 0 ≤ U := Nat.cast_nonneg _
  change c*(n:ℝ)*(W:ℝ)*U ≤ V n*(log (n:ℝ))^2*(W.totient:ℝ)^2 at hlow
  have hup := hT n (by omega)
  change _ ≤ L*(n:ℝ)*(W.totient:ℝ)*U at hup
  change (W.totient:ℝ) ≤ (ε*c/L)*(W:ℝ) at hthin
  have hlimit : L*(W.totient:ℝ) ≤ ε*c*(W:ℝ) := by
    calc
      _ ≤ L*((ε*c/L)*(W:ℝ)) := mul_le_mul_of_nonneg_left hthin hL.le
      _ = _ := by field_simp
  have hc2 : L*(n:ℝ)*(W.totient:ℝ)*U ≤ ε*(c*(n:ℝ)*(W:ℝ)*U) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlimit (show 0≤(n:ℝ)*U by positivity)]
  have h := hup.trans (hc2.trans (mul_le_mul_of_nonneg_left hlow he.le))
  have hφ : (0:ℝ)<W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hlg : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  apply le_of_mul_le_mul_right (a := (W.totient:ℝ)^2*(log (n:ℝ))^2) _ (by positivity)
  nlinarith only [h]


end
end ChenBalanced

theorem Conjectures.Cuts.Task1c286ad4c8ac093ed7c6728a : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑(x1 x2).card * ↑x2.totient / ↑x2 * ∏ x3 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x3 ∣ x2, ((1 : ℝ) - (2 : ℝ) / ↑x3); ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → ↑{x11 ∈ x1 x8 | Nat.Prime x11.minFac ∧ Nat.Prime (x11 / x11.minFac) ∧ Nat.Prime (x8 - x11) ∧ x11 / x11.minFac ≤ x3 * x11.minFac}.card ≤ x5 * x2 x8) := by
  intro I V K hK ε he
  exact ChenBalanced.balanced_negligible K hK ε he

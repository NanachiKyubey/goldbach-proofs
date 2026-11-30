import Mathlib
import Conjectures.Cuts.Task6714f23562a7153bc9829e85

/-!
# Triple collisions on translated intervals

The difference of the two translated polynomials has degree exactly one below
the original degree when the sums of the offsets differ. An integer Taylor
estimate bounds the first-moment gap by the square of the width divided by
the origin. Consecutive divisor tests recover the exact equation at linear scale.

The local sixth-moment corollary uses the equal-coordinate-sum counting and
divisor estimates formalized by SaladDay in project contribution 5350.
The cubic constructions distinguish two sharp exponents for rigidity.

For a fixed cubic with positive leading coefficient, let Z count the indices
in [N,N+L] whose doubled polynomial value has no representation by two primes.
With the prime-arc estimates of Althofer, Chen, Perelli and Pintz, Section 4,
the window bound gives Z bounded by a constant times
N^(1/2+epsilon) times (1+L^2/N)^(1/3) for 1 <= L <= N.
The exponential sum at the exceptional indices has sixth moment equal to the
collision count. The scalar inequality used after applying Holder is proved
below. The prime-arc estimates come from the cited paper.
-/


namespace Conjectures.Goldbach.TripleTranslations

open Polynomial Finset

def moment (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) : ℤ :=
  ∑ i, P.eval (h + u i)

def line (u : Fin 3 → ℤ) : ℤ := ∑ i, u i

noncomputable def translated (P : Polynomial ℤ) (u v : Fin 3 → ℤ) : Polynomial ℤ :=
  (∑ i, taylor (u i) P) - ∑ i, taylor (v i) P

theorem translated_eval (P : Polynomial ℤ) (u v : Fin 3 → ℤ) (h : ℤ) :
    (translated P u v).eval h = moment P u h - moment P v h := by
  simp [translated,moment,eval_finsetSum,taylor_eval]

private theorem penultimate (P : Polynomial ℤ) (n : ℕ) (hd : P.natDegree = n+1) (x : ℤ) :
    (taylor x P).coeff n = P.coeff n + ((n+1:ℕ):ℤ)*P.leadingCoeff*x := by
  rw [taylor_coeff]
  have hn := natDegree_hasseDeriv_le P n
  rw [hd] at hn
  rw [eval_eq_sum_range' (n:=2) (by omega : (hasseDeriv n P).natDegree < 2)]
  simp [Finset.sum_range_succ,hasseDeriv_coeff,Nat.add_comm 1 n,leadingCoeff,hd,Nat.choose_succ_self_right]

theorem translated_degree (P : Polynomial ℤ) (u v : Fin 3 → ℤ) (hd : 1 ≤ P.natDegree)
    (hne : line u ≠ line v) : (translated P u v).natDegree = P.natDegree-1 ∧ translated P u v ≠ 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show P.natDegree ≠ 0 by omega)
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hd)
  have hcoeff : (translated P u v).coeff n = ((n+1:ℕ):ℤ)*P.leadingCoeff*(line u-line v) := by
    simp only [translated,coeff_sub,coeff_add,penultimate P n hn, line, Fin.sum_univ_three]
    ring
  have hnon : (translated P u v).coeff n ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (mul_ne_zero (by positivity) hlead) (sub_ne_zero.mpr hne)
  have htop : (translated P u v).coeff P.natDegree = 0 := by
    simp [translated,coeff_taylor_natDegree]
  have upper : (translated P u v).natDegree ≤ P.natDegree := by
    unfold translated
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply natDegree_sum_le_of_forall_le <;> intro i hi <;> rw [natDegree_taylor]
  have hnz : translated P u v ≠ 0 := fun h => by simp [h] at hnon
  have hlt : (translated P u v).natDegree < P.natDegree := by
    by_contra! ha
    have he := le_antisymm upper ha
    have ht := leadingCoeff_ne_zero.mpr hnz
    rw [leadingCoeff,he,htop] at ht
    exact ht rfl
  have low := le_natDegree_of_ne_zero hnon
  exact ⟨by omega,hnz⟩

theorem finite_origins (P : Polynomial ℤ) (u v : Fin 3 → ℤ) (hd : 1 ≤ P.natDegree)
    (hne : line u ≠ line v) (H : Finset ℤ) (hz : ∀ h ∈ H, moment P u h = moment P v h) :
    H.card ≤ P.natDegree-1 := by
  classical
  obtain ⟨he,hn⟩ := translated_degree P u v hd hne
  have hsub : H ⊆ (translated P u v).roots.toFinset := by
    intro h hh
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,translated_eval,hz h hh,sub_self]
  calc
    _ ≤ (translated P u v).roots.toFinset.card := card_le_card hsub
    _ ≤ (translated P u v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (translated P u v).natDegree := card_roots' _
    _ = _ := he

end Conjectures.Goldbach.TripleTranslations

namespace Conjectures.Goldbach.TripleWindows
open Polynomial Finset

private theorem first_error (n : ℕ) (h x : ℤ) (hh : 1 ≤ h) (hx : 0 ≤ x) (hx' : x ≤ h) :
    |(h+x)^(n+1)-h^(n+1)| ≤ 2^(n+1)*h^n*x := by
  have hp := pow_le_pow_left₀ (by omega : 0 ≤ h) (show h ≤ h+x by omega) (n+1)
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  clear hp
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have hprev := mul_le_mul_of_nonneg_left ih (by omega : 0 ≤ h)
    have hnext := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by omega : 0 ≤ h+x) (show h+x ≤ 2*h by omega) (n+1)) hx
    rw [mul_pow] at hnext
    calc
      (h+x)^(n+1+1)-h^(n+1+1) = h*((h+x)^(n+1)-h^(n+1))+(h+x)^(n+1)*x := by ring
      _ ≤ h*(2^(n+1)*h^n*x)+(2^(n+1)*h^(n+1))*x := add_le_add hprev hnext
      _ = _ := by ring

private theorem second_error (n : ℕ) (h x : ℤ) (hh : 1 ≤ h) (hx : 0 ≤ x) (hx' : x ≤ h) :
    |(h+x)^(n+2)-h^(n+2)-((n+2:ℕ):ℤ)*h^(n+1)*x| ≤ 2^(n+2)*h^n*x^2 := by
  induction n with
  | zero => simp only [Nat.zero_add,Nat.cast_ofNat,pow_one,pow_zero,mul_one]
            rw [show (h+x)^2-h^2-2*h*x=x^2 by ring,abs_of_nonneg (sq_nonneg _)]
            nlinarith only [sq_nonneg x]
  | succ n ih =>
    have first := first_error (n+1) h x hh hx hx'
    let E := (h+x)^(n+2)-h^(n+2)-((n+2:ℕ):ℤ)*h^(n+1)*x
    let F := (h+x)^(n+2)-h^(n+2)
    have heq : (h+x)^(n+1+2)-h^(n+1+2)-((n+1+2:ℕ):ℤ)*h^(n+1+1)*x = h*E+x*F := by
      dsimp [E,F]; ring
    change |(h+x)^(n+1+2)-h^(n+1+2)-((n+1+2:ℕ):ℤ)*h^(n+1+1)*x| ≤ _
    rw [heq]
    calc
      |h*E+x*F| ≤ |h*E|+|x*F| := abs_add_le .. 
      _ = h*|E|+x*|F| := by rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ h by omega),abs_of_nonneg hx]
      _ ≤ h*(2^(n+2)*h^n*x^2)+x*(2^(n+2)*h^(n+1)*x) := by
        have hE := mul_le_mul_of_nonneg_left ih (show 0 ≤ h by omega)
        have hF := mul_le_mul_of_nonneg_left first hx
        linarith only [hE,hF]
      _ = _ := by ring

theorem eval_linear_error (P : Polynomial ℤ) (n : ℕ) (hd : P.natDegree=n+2) :
    ∃ K : ℤ, 0 < K ∧ ∀ h L x : ℤ, 1 ≤ h → 0 ≤ x → x ≤ L → L ≤ h →
      |P.eval (h+x)-P.eval h-P.leadingCoeff*((n+2:ℕ):ℤ)*h^(n+1)*x| ≤ K*h^n*(L+1)^2 := by
  let K := |P.leadingCoeff| *2^(n+2) + ∑ i ∈ range (n+2), |P.coeff i| *2^i
  have hk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K+1,by omega,?_⟩
  intro h L x hh hx hL hLh
  have hxp : x ≤ h := hL.trans hLh
  let F := fun i : ℕ => (h+x)^i-h^i
  have lower (i : ℕ) (hi : i ∈ range (n+2)) :
      |P.coeff i * F i| ≤ (|P.coeff i| *2^i)*(h^n*(L+1)^2) := by
    cases i with
    | zero => simp [F]; positivity
    | succ j =>
      have hj : j ≤ n := by simpa using mem_range.mp hi
      have hjp : h^j ≤ h^n := pow_le_pow_right₀ hh hj
      have hl2 : x ≤ (L+1)^2 := by nlinarith only [hL,sq_nonneg L,show 0 ≤ L by omega]
      have hf := first_error j h x hh hx hxp
      calc
        _ = |P.coeff (j+1)| *|F (j+1)| := abs_mul .. 
        _ ≤ |P.coeff (j+1)| *(2^(j+1)*h^n*(L+1)^2) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hjp (by positivity)) hl2 hx (by positivity))
        _ = _ := by ring
  have hl := (Finset.abs_sum_le_sum_abs (fun i => P.coeff i*F i) (range (n+2))).trans (sum_le_sum lower)
  rw [← Finset.sum_mul] at hl
  have heq (y : ℤ) : P.eval y = (∑ i ∈ range (n+2), P.coeff i*y^i) + P.leadingCoeff*y^(n+2) := by
    rw [eval_eq_sum_range,hd,sum_range_succ,leadingCoeff,hd]
  have total : P.eval (h+x)-P.eval h-P.leadingCoeff*((n+2:ℕ):ℤ)*h^(n+1)*x =
      (∑ i ∈ range (n+2), P.coeff i*F i) +
      P.leadingCoeff*((h+x)^(n+2)-h^(n+2)-((n+2:ℕ):ℤ)*h^(n+1)*x) := by
    rw [heq, heq]; simp only [F,mul_sub,Finset.sum_sub_distrib]; ring
  have hx2 : x^2 ≤ (L+1)^2 := by gcongr; omega
  rw [total]
  calc
    _ ≤ _ := abs_add_le .. 
    _ ≤ (∑ i ∈ range (n+2), |P.coeff i| *2^i)*(h^n*(L+1)^2) +
        |P.leadingCoeff| *(2^(n+2)*h^n*(L+1)^2) := by
      rw [abs_mul]
      exact add_le_add hl (mul_le_mul_of_nonneg_left
        ((second_error n h x hh hx hxp).trans (mul_le_mul_of_nonneg_left hx2 (by positivity))) (abs_nonneg _))
    _ = K*(h^n*(L+1)^2) := by dsimp [K]; ring
    _ ≤ (K+1)*h^n*(L+1)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

theorem window_bound (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) :
    ∃ K : ℕ, 0 < K ∧ ∀ h L : ℕ, ∀ u v : Fin 3 → ℤ,
      (∀ i, 0 ≤ u i ∧ u i ≤ L) → (∀ i, 0 ≤ v i ∧ v i ≤ L) →
      (∑ i, P.eval ((h:ℤ)+u i)) = (∑ i, P.eval ((h:ℤ)+v i)) →
      (h:ℤ)*|((∑ i, u i)-(∑ i, v i))| ≤ (K:ℤ)*((L:ℤ)+1)^2 := by
  let n := P.natDegree-2
  have hdeg : P.natDegree=n+2 := by dsimp [n]; omega
  obtain ⟨B,hB,herr⟩ := eval_linear_error P n hdeg
  let K := (6*B+3).toNat
  have hK : (K:ℤ)=6*B+3 := Int.toNat_of_nonneg (by omega)
  refine ⟨K,by omega,?_⟩
  intro h L u v hu hv hs
  by_cases large : L ≤ h ∧ 0 < h
  · let slope := P.leadingCoeff*((n+2:ℕ):ℤ)*(h:ℤ)^(n+1)
    let error := fun x : ℤ => P.eval ((h:ℤ)+x)-P.eval (h:ℤ)-slope*x
    have bound (z : Fin 3 → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ L) :
        |∑ i, error (z i)| ≤ 3*(B*(h:ℤ)^n*((L:ℤ)+1)^2) := by
      have e (i : Fin 3) : |error (z i)| ≤ B*(h:ℤ)^n*((L:ℤ)+1)^2 := herr h L (z i) (by omega) (hz i).1 (hz i).2 (by omega)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by
        simp only [Fin.sum_univ_three]
        linarith [e 0,e 1,e 2])
    have eqn (z : Fin 3 → ℤ) : (∑ i, P.eval ((h:ℤ)+z i)) =
        3*P.eval (h:ℤ)+slope*(∑ i,z i)+∑ i,error (z i) := by
      simp only [Fin.sum_univ_three,error]
      ring
    have rel : slope*((∑ i,u i)-(∑ i,v i)) = (∑ i,error (v i))-(∑ i,error (u i)) := by
      rw [eqn,eqn] at hs; linarith
    have hrel : |slope*((∑ i,u i)-(∑ i,v i))| ≤ 6*(B*(h:ℤ)^n*((L:ℤ)+1)^2) := by
      rw [rel]
      exact (abs_sub _ _).trans (by linarith [bound u hu,bound v hv])
    have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hd)
    have hc : 1 ≤ |P.leadingCoeff*((n+2:ℕ):ℤ)| := by
      have hx := abs_pos.mpr (mul_ne_zero hl (by positivity : ((n+2:ℕ):ℤ) ≠ 0))
      omega
    have hhh : 0 ≤ (h:ℤ) := by positivity
    have hslope : (h:ℤ)^(n+1) ≤ |slope| := by
      dsimp [slope]
      rw [abs_mul,abs_of_nonneg (pow_nonneg hhh _)]
      exact le_mul_of_one_le_left (by positivity) hc
    rw [abs_mul] at hrel
    have low := (mul_le_mul_of_nonneg_right hslope (abs_nonneg _)).trans hrel
    have hpos : 0 < (h:ℤ)^n := pow_pos (by omega) _
    apply le_of_mul_le_mul_left (a:=(h:ℤ)^n) _ hpos
    rw [hK]
    calc
      _ = (h:ℤ)^(n+1)*|((∑ i,u i)-(∑ i,v i))| := by ring
      _ ≤ _ := low
      _ ≤ _ := by nlinarith only [mul_nonneg (le_of_lt hpos) (sq_nonneg ((L:ℤ)+1))]
  · have hu' (z : Fin 3 → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ L) :
        0 ≤ ∑ i,z i ∧ (∑ i,z i) ≤ 3*(L:ℤ) := by
      simp only [Fin.sum_univ_three]
      have a := hz 0; have b := hz 1; have c := hz 2; omega
    have hh : (h:ℤ) ≤ L+1 := by omega
    have hu0 := hu' u hu; have hv0 := hu' v hv
    have hdiff : |((∑ i,u i)-(∑ i,v i))| ≤ 3*((L:ℤ)+1) := by rw [abs_le]; omega
    calc
      _ ≤ ((L:ℤ)+1)*(3*((L:ℤ)+1)) := mul_le_mul hh hdiff (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [hK]; nlinarith only [mul_nonneg hB.le (sq_nonneg ((L:ℤ)+1))]

end Conjectures.Goldbach.TripleWindows

namespace Conjectures.Goldbach.TripleDivisors

open Polynomial Finset

def block (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => block b n * (b+n)

theorem block_shift (b : ℤ) (r : ℕ) : block b (r+1) = b*block (b+1) r := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    rw [block,ih]
    change (b*block (b+1) r)*(b+(r+1:ℕ)) = b*(block (b+1) r*((b+1)+(r:ℤ)))
    push_cast
    ring

/-- Clearing the denominators of consecutive fractions loses at most the factorial. -/
theorem block_dvd (r : ℕ) (b z : ℤ) (h : ∀ i : ℕ, i ≤ r → b+i ∣ z) :
    block b (r+1) ∣ (r.factorial:ℤ)*z := by
  induction r generalizing b with
  | zero => simpa [block] using h 0 (by omega)
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih b (fun i hi => h i (by omega))
    have hshift (i : ℕ) (hi : i ≤ r) : (b+1)+i ∣ z := by
      simpa only [Nat.cast_add,Nat.cast_one,show b+((i:ℤ)+1)=b+1+i by ring] using h (i+1) (by omega)
    obtain ⟨v,hv⟩ := ih (b+1) hshift
    refine ⟨u-v,?_⟩
    have he1 : block b (r+1+1)*u = (b+(r+1:ℕ))*((r.factorial:ℤ)*z) := by rw [hu,block]; ring
    have he2 : block b (r+1+1)*v = b*((r.factorial:ℤ)*z) := by rw [hv,block_shift b (r+1)]; ring
    rw [mul_sub,he1,he2,Nat.factorial_succ]
    push_cast
    ring

theorem eval_test (Q : Polynomial ℤ) (h b : ℤ) :
    h+b ∣ Q.eval (-b) - Q.eval h := by
  have d : -b-h ∣ Q.eval (-b) - Q.eval h := Polynomial.sub_dvd_eval_sub _ _ _
  simpa only [show -b-h = -(h+b) by ring,neg_dvd] using d

theorem tests_exact (Q : Polynomial ℤ) (r : ℕ) (h B : ℤ)
    (bound : |(r.factorial:ℤ)*Q.eval h| < block (h+B) (r+1)) :
    Q.eval h = 0 ↔ ∀ i : ℕ, i ≤ r → h+B+i ∣ Q.eval (-B-i) := by
  constructor
  · intro he i hi
    simpa only [neg_add_rev,show -(i:ℤ) + -B = -B-i by ring,he,sub_zero,←add_assoc] using eval_test Q h (B+i)
  · intro htests
    have hd (i : ℕ) (hi : i ≤ r) : h+B+i ∣ Q.eval h := by
      have het := eval_test Q h (B+i)
      rw [←add_assoc,show -(B+(i:ℤ))= -B-i by ring] at het
      have hf := htests i hi
      exact (dvd_sub_right hf).mp het
    have hdiv := block_dvd r (h+B) (Q.eval h) hd
    by_contra hne
    have nzero : (r.factorial:ℤ)*Q.eval h ≠ 0 := mul_ne_zero (by positivity) hne
    have hp : 0 < block (h+B) (r+1) := lt_of_le_of_lt (abs_nonneg _) bound
    have hv : block (h+B) (r+1) ∣ |(r.factorial:ℤ)*Q.eval h| := by
      rcases le_total 0 ((r.factorial:ℤ)*Q.eval h) with hh | hh
      · rwa [abs_of_nonneg hh]
      · simpa only [abs_of_nonpos hh,dvd_neg] using hdiv
    exact (Int.le_of_dvd (abs_pos.mpr nzero) hv).not_gt bound

theorem block_lower (B : ℤ) (r : ℕ) (hB : 0 ≤ B) : B^r ≤ block B r := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    rw [pow_succ,block]
    exact mul_le_mul ih (by omega) hB (le_trans (pow_nonneg hB _) ih)

def coeffMass (P : Polynomial ℤ) : ℤ := ∑ i ∈ range (P.natDegree+1), |P.coeff i|

theorem eval_box (P : Polynomial ℤ) (x M : ℤ) (hM : 1 ≤ M) (hx : |x| ≤ M) :
    |P.eval x| ≤ coeffMass P * M^P.natDegree := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i*x^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i| * M^P.natDegree := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ hM (by have := mem_range.mp hi; omega))) (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

theorem exact_linear_scale (P : Polynomial ℤ) (u v : Fin 3 → ℤ) (h M : ℤ)
    (hh : 0 ≤ h) (hM : 1 ≤ M)
    (threshold : (P.natDegree.factorial:ℤ)*(6*coeffMass P) < M)
    (hu : ∀ i, |h+u i| ≤ M) (hv : ∀ i, |h+v i| ≤ M) :
    (∑ i,P.eval (h+u i)) = (∑ i,P.eval (h+v i)) ↔ ∀ j : ℕ, j ≤ P.natDegree →
      h+M+j ∣ (∑ i,P.eval (-M-j+u i))-(∑ i,P.eval (-M-j+v i)) := by
  let Q : Polynomial ℤ := (∑ i,taylor (u i) P)-(∑ i,taylor (v i) P)
  have ev (x : ℤ) : Q.eval x = (∑ i,P.eval (x+u i))-(∑ i,P.eval (x+v i)) := by
    simp [Q,eval_finsetSum,taylor_eval]
  have single (z : Fin 3 → ℤ) (hz : ∀ i, |h+z i| ≤ M) :
      |∑ i,P.eval (h+z i)| ≤ 3*(coeffMass P*M^P.natDegree) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Fin.sum_univ_three]
    linarith only [eval_box P _ M hM (hz 0),eval_box P _ M hM (hz 1),eval_box P _ M hM (hz 2)]
  have hQ : |Q.eval h| ≤ 6*coeffMass P*M^P.natDegree := by
    rw [ev]
    exact (abs_sub _ _).trans (by linarith only [single u hu,single v hv])
  have fact : 0 ≤ (P.natDegree.factorial:ℤ) := by positivity
  have lg : |(P.natDegree.factorial:ℤ)*Q.eval h| < block (h+M) (P.natDegree+1) := by
    rw [abs_mul,abs_of_nonneg fact]
    calc
      _ ≤ (P.natDegree.factorial:ℤ)*(6*coeffMass P*M^P.natDegree) := mul_le_mul_of_nonneg_left hQ fact
      _ = ((P.natDegree.factorial:ℤ)*(6*coeffMass P))*M^P.natDegree := by ring
      _ < M*M^P.natDegree := mul_lt_mul_of_pos_right threshold (pow_pos (by omega) _)
      _ = M^(P.natDegree+1) := by ring
      _ ≤ (h+M)^(P.natDegree+1) := pow_le_pow_left₀ (by omega) (by omega) _
      _ ≤ _ := block_lower _ _ (by omega)
  simpa only [ev,sub_eq_zero] using tests_exact Q P.natDegree h M lg

end Conjectures.Goldbach.TripleDivisors

namespace Conjectures.Goldbach.TripleEnergy

open Finset

noncomputable section
open Classical

private theorem fiber_products {α β : Type*} [Fintype α] (F G : α → β) (S : Finset β)
    (hf : ∀ x, F x ∈ S) :
    (univ.filter (fun z : α × α => F z.1 = G z.2)).card =
      ∑ k ∈ S,(univ.filter (fun x => F x=k)).card*(univ.filter (fun x => G x=k)).card := by
  let E := univ.filter (fun z : α × α => F z.1=G z.2)
  let key := fun z : α × α => F z.1
  have he : E.filter (fun z => key z ∈ S) = E := filter_true_of_mem (fun z _ => hf z.1)
  rw [←show (E.filter (fun z => key z ∈ S)).card = E.card from congrArg card he,
    ←sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro k _
  rw [←card_product]
  apply congrArg card
  ext z
  simp only [E,key,mem_filter,mem_univ,true_and,mem_product]
  exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩

/-- Each shifted autocorrelation is dominated by the zero shift. -/
theorem shifted_le_diagonal {α β : Type*} [Fintype α] (F : α → β) (t : β → β)
    (ht : Function.Injective t) :
    (univ.filter (fun z : α × α => F z.1=t (F z.2))).card ≤
    (univ.filter (fun z : α × α => F z.1=F z.2)).card := by
  let G := fun x => t (F x)
  let S := univ.image F ∪ univ.image G
  have hF (x : α) : F x ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hG (x : α) : G x ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  let n := fun (f : α → β) (k : β) => (univ.filter (fun x => f x=k)).card
  have ident : (univ.filter (fun z : α × α => G z.1=G z.2)) =
      (univ.filter (fun z : α × α => F z.1=F z.2)) := by
    ext z; simp [G,ht.eq_iff]
  have aa := fiber_products F F S hF
  have ab := fiber_products F G S hF
  have bb := fiber_products G G S hG
  rw [ident] at bb
  change _ = ∑ k ∈ S,n F k*n F k at aa
  change _ = ∑ k ∈ S,n F k*n G k at ab
  change _ = ∑ k ∈ S,n G k*n G k at bb
  have hle : 2*(∑ k ∈ S,n F k*n G k) ≤ (∑ k ∈ S,n F k*n F k)+(∑ k ∈ S,n G k*n G k) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    simpa only [sq,mul_assoc] using two_mul_le_add_sq (n F k) (n G k)
  rw [←aa,←bb,←ab] at hle
  change (univ.filter (fun z : α × α => F z.1=G z.2)).card ≤ _
  omega

theorem bounded_gaps {α : Type*} [Fintype α] (w s : α → ℤ) (D : Finset ℤ)
    (hd : ∀ x y, w x=w y → s x-s y ∈ D) :
    (univ.filter (fun z : α × α => w z.1=w z.2)).card ≤ D.card*
    (univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card := by
  let E := univ.filter (fun z : α × α => w z.1=w z.2)
  let key := fun z : α × α => s z.1-s z.2
  let F := fun x => (w x,s x)
  have each (g : ℤ) : (E.filter (fun z => key z=g)).card ≤
      (univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card := by
    let t := fun k : ℤ × ℤ => (k.1,k.2+g)
    have ht : Function.Injective t := by
      intro a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (add_right_cancel (show a.2+g=b.2+g from h2))
    have hh := shifted_le_diagonal F t ht
    have hsource : E.filter (fun z => key z=g) = univ.filter (fun z : α × α => F z.1=t (F z.2)) := by
      ext z
      simp only [E,key,F,t,mem_filter,mem_univ,true_and,Prod.mk.injEq]
      exact and_congr_right fun _ => ⟨fun h => by omega,fun h => by omega⟩
    simpa only [hsource,F,Prod.mk.injEq] using hh
  have hE : E.filter (fun z => key z ∈ D) = E := filter_true_of_mem
    (fun z hz => hd _ _ (mem_filter.mp hz).2)
  calc
    E.card = ∑ g ∈ D,(E.filter (fun z => key z=g)).card := by
      rw [sum_card_fiberwise_eq_card_filter,hE]
    _ ≤ ∑ _g ∈ D,(univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card :=
      sum_le_sum fun g _ => each g
    _ = _ := by simp

end
end Conjectures.Goldbach.TripleEnergy

namespace Conjectures.Goldbach.TripleLocal

open Finset Classical
open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

private theorem equal_sum_energy (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => Good P A z)).card:ℝ) ≤
        C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨D,hD,hτ⟩ := tau_bound P hd ε hε
  refine ⟨2*(P.natDegree:ℝ)*D+((P.natDegree:ℝ)+1)^2,by positivity,?_⟩
  intro M hM A hA
  have sum_bound : (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card:ℝ)) ≤
      (A.card:ℝ)^3*(D*(M:ℝ)^ε) := by
    calc
      _ ≤ ∑ _k : ↥A × ↥A × ↥A,D*(M:ℝ)^ε := sum_le_sum fun k _ => hτ M hM A hA k
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,nsmul_eq_mul]
        push_cast; ring
  have hG := Nat.cast_le (α:=ℝ) |>.mpr (card_good P A hd)
  push_cast at hG
  have hMε : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have main := mul_le_mul_of_nonneg_left sum_bound (show 0 ≤ 2*(P.natDegree:ℝ) by positivity)
  have extra := mul_le_mul_of_nonneg_left hMε (show 0 ≤ ((P.natDegree:ℝ)+1)^2*(A.card:ℝ)^3 by positivity)
  linarith only [hG,main,extra]

/-- For a set in a window of width L based at h, every possible coordinate-sum difference
costs at most the energy for zero difference. This gives the full sixth-moment estimate
uniformly on all square-root windows and quantifies the loss on larger windows. -/
theorem window_energy (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) :
    ∃ K : ℕ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ h L R : ℕ, A ⊆ Icc h (h+L) →
    (K:ℤ)*((L:ℤ)+1)^2 < (h:ℤ)*((R:ℤ)+1) →
    ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => psum P A z.1=psum P A z.2)).card:ℝ)
      ≤ (2*(R:ℝ)+1)*C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨K,hK,hwin⟩ := TripleWindows.window_bound P hd
  refine ⟨K,hK,?_⟩
  intro ε hε
  obtain ⟨C,hC,hmain⟩ := equal_sum_energy P hd ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA h L R hbox hsmall
  let gap := fun (z : Fin 3 → ↥A) => (nsum A z:ℤ)
  let off := fun (z : Fin 3 → ↥A) (i : Fin 3) => ((z i:ℕ):ℤ)-h
  have hb (z : Fin 3 → ↥A) (i : Fin 3) : 0 ≤ off z i ∧ off z i ≤ L := by
    have hm := mem_Icc.mp (hbox (z i).property)
    dsimp [off]; omega
  have ps (z : Fin 3 → ↥A) : (∑ i,P.eval ((h:ℤ)+off z i))=psum P A z := by simp [psum,off]
  have lin (z : Fin 3 → ↥A) : (∑ i,off z i)=gap z-3*h := by
    simp [off,gap,nsum,Fin.sum_univ_three]
  let D := Icc (-(R:ℤ)) (R:ℤ)
  have inD (u v : Fin 3 → ↥A) (he : psum P A u=psum P A v) : gap u-gap v ∈ D := by
    have e := hwin h L _ _ (hb u) (hb v) (by rwa [ps,ps])
    rw [lin,lin,sub_sub_sub_cancel_right] at e
    have a : |gap u-gap v| < (R:ℤ)+1 := by
      by_contra! ha
      have ht := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg h)
      omega
    exact mem_Icc.mpr (by obtain ⟨hh,hj⟩ := abs_le.mp (show |gap u-gap v| ≤ (R:ℤ) by omega); omega)
  have count := TripleEnergy.bounded_gaps (psum P A) gap D inD
  have heq : (univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
      psum P A z.1=psum P A z.2 ∧ gap z.1=gap z.2)) = univ.filter (fun z => Good P A z) := by
    apply Finset.filter_congr
    intro z _
    simp only [Good,gap,Int.natCast_inj]
  rw [heq] at count
  have hc : D.card = 2*R+1 := by simp [D,Int.card_Icc]; omega
  rw [hc] at count
  have hr := Nat.cast_le (α:=ℝ) |>.mpr count
  push_cast at hr
  calc
    _ ≤ _ := hr
    _ ≤ (2*(R:ℝ)+1)*(C*(M:ℝ)^ε*(A.card:ℝ)^3) := mul_le_mul_of_nonneg_left (hmain M hM A hA) (by positivity)
    _ = _ := by ring

/-- The constant is uniform in the window, the exceptional subset, and the endpoint M. -/
theorem square_root_energy (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (B : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
    ∀ A ⊆ Icc 1 M, ∀ h L : ℕ, 0 < h → A ⊆ Icc h (h+L) → (L+1)^2 ≤ B*h →
    ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => psum P A z.1=psum P A z.2)).card:ℝ)
      ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨K,_,hm⟩ := window_energy P hd
  obtain ⟨C,hC,henergy⟩ := hm ε hε
  refine ⟨(2*((K*B:ℕ):ℝ)+1)*C,by positivity,?_⟩
  intro M hM A hA h L hh hbox bound
  apply henergy M hM A hA h L (K*B) hbox
  have hb : ((L:ℤ)+1)^2 ≤ (B:ℤ)*h := by exact_mod_cast bound
  have ht := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg K)
  push_cast
  nlinarith only [ht,show 0 < (h:ℤ) by exact_mod_cast hh]

/-- Scalar step after the minor-arc Holder inequality has been raised to the sixth power. -/
theorem exception_transfer (X Z U V W B D : ℝ) (hX : 0 < X) (hZ : 0 ≤ Z)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (holder : (Z*X)^6 ≤ U * V^4 * W)
    (prime_moments : U * V^4 ≤ B * X^6) (polynomial_moment : W ≤ D*Z^3) :
    Z^3 ≤ B*D := by
  rcases eq_or_lt_of_le hZ with hz|hz
  · rw [←hz]; simpa using mul_nonneg hB hD
  · have pos : 0 < Z^3*X^6 := by positivity
    apply le_of_mul_le_mul_right (a:=Z^3*X^6) _ pos
    calc
      _ = (Z*X)^6 := by ring
      _ ≤ _ := holder
      _ ≤ U*V^4*(D*Z^3) := mul_le_mul_of_nonneg_left polynomial_moment (mul_nonneg hU (by positivity))
      _ ≤ (B*X^6)*(D*Z^3) := mul_le_mul_of_nonneg_right prime_moments (by positivity)
      _ = _ := by ring


end Conjectures.Goldbach.TripleLocal

namespace Conjectures.Goldbach.TripleCubes

open Finset Polynomial

def powers (z : Fin 3 → ℤ) (j : ℕ) : ℤ := ∑ i,(z i)^j

def entries (z : Fin 3 → ℤ) : Multiset ℤ := z 0 ::ₘ z 1 ::ₘ z 2 ::ₘ 0

private theorem newton_three (u v : Fin 3 → ℤ) (h1 : powers u 1 = powers v 1)
    (h2 : powers u 2 = powers v 2) (h3 : powers u 3 = powers v 3) : entries u=entries v := by
  let e2 := fun (z : Fin 3 → ℤ) => z 0*z 1+z 1*z 2+z 2*z 0
  let e3 := fun (z : Fin 3 → ℤ) => z 0*z 1*z 2
  have two (z : Fin 3 → ℤ) : 2*e2 z=(powers z 1)^2-powers z 2 := by
    simp only [powers,Fin.sum_univ_three,e2,pow_one]; ring
  have three (z : Fin 3 → ℤ) : 3*e3 z=powers z 3-(powers z 1)^3+3*powers z 1*e2 z := by
    simp only [powers,Fin.sum_univ_three,e3,e2,pow_one]; ring
  have ht := two u
  rw [h1,h2,←two] at ht
  have he2 : e2 u=e2 v := by omega
  have ht' := three u
  rw [h1,h3,he2,←three] at ht'
  have he3 : e3 u=e3 v := by omega
  have ch (z : Fin 3 → ℤ) : ((entries z).map (fun a => X-C a)).prod =
      X^3-C (powers z 1)*X^2+C (e2 z)*X-C (e3 z) := by
    simp [entries,e2,e3,powers,Fin.sum_univ_three]
    ring
  rw [←roots_multiset_prod_X_sub_C (entries u),←roots_multiset_prod_X_sub_C (entries v),ch,ch,h1,he2,he3]

/-- In a sufficiently narrow interval a cubic sum determines its unordered triple. -/
theorem cube_window_unique (h L : ℤ) (hL : 0 ≤ L) (narrow : 3*L^3 < h)
    (u v : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ L) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ L)
    (eqsum : (∑ i,(h+u i)^3)=(∑ i,(h+v i)^3)) : entries u=entries v := by
  have hp : 0 < h := lt_of_le_of_lt (by positivity) narrow
  have bounds (z : Fin 3 → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ L) (j : ℕ) :
      0 ≤ powers z j ∧ powers z j ≤ 3*L^j := by
    refine ⟨sum_nonneg (fun i _ => pow_nonneg (hz i).1 _),?_⟩
    calc
      _ ≤ ∑ _i : Fin 3,L^j := sum_le_sum fun i _ => pow_le_pow_left₀ (hz i).1 (hz i).2 j
      _ = _ := by simp
  have dif (j : ℕ) : |powers u j-powers v j| ≤ 3*L^j := by
    rw [abs_le]
    have a := bounds u hu j
    have b := bounds v hv j
    omega
  have eqn : 3*h^2*(powers u 1-powers v 1)+3*h*(powers u 2-powers v 2)+
      (powers u 3-powers v 3)=0 := by
    simp only [powers,Fin.sum_univ_three,pow_one] at *
    linear_combination eqsum
  have h3 : powers u 3=powers v 3 := by
    have hd : h ∣ powers u 3-powers v 3 := ⟨-3*h*(powers u 1-powers v 1)-3*(powers u 2-powers v 2),by linear_combination eqn⟩
    by_contra hn
    have hz : 0 < |powers u 3-powers v 3| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have ha : h ∣ |powers u 3-powers v 3| := by
      rcases abs_choice (powers u 3-powers v 3) with a|a <;> rw [a]
      · exact hd
      · exact dvd_neg.mpr hd
    have := Int.le_of_dvd hz ha
    have := dif 3
    omega
  rw [h3,sub_self,add_zero] at eqn
  have hsmall : 3*L^2 < h := by
    rcases eq_or_ne L 0 with rfl | hn
    · simpa using narrow
    · exact lt_of_le_of_lt (by nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ L-1 by omega)]) narrow
  have eq2 : powers u 2-powers v 2 = -h*(powers u 1-powers v 1) := by
    have he : (3*h)*(h*(powers u 1-powers v 1)+(powers u 2-powers v 2))=0 := by linear_combination eqn
    have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
    linarith only [hz]
  have h1 : powers u 1=powers v 1 := by
    by_contra hn
    have ha : 1 ≤ |powers u 1-powers v 1| := by have := abs_pos.mpr (sub_ne_zero.mpr hn); omega
    have bound := dif 2
    rw [eq2,abs_mul,abs_neg,abs_of_pos hp] at bound
    have := mul_le_mul_of_nonneg_left ha hp.le
    linarith only [this,bound,hsmall]
  have h2 : powers u 2=powers v 2 := by rw [h1,sub_self,mul_zero] at eq2; omega
  exact newton_three u v h1 h2 h3

/-- Nonpermutation collisions with equal first moments occur at the cube-root scale. -/
theorem equal_line_examples (N : ℕ) : ∃ a b c d e f : ℤ,
    (N:ℤ) < a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ (f-a)^3 ≤ 300*a ∧
    a+d+e=b+c+f ∧ (a^2+d^2+e^2)-(b^2+c^2+f^2)=6 ∧
    a^3+d^3+e^3=b^3+c^3+f^3 := by
  let q : ℤ := (N:ℤ)+1
  let h := 18*q^3-11*q
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hq3 : q ≤ q^3 := by
    have hq2 : 1 ≤ q^2 := by nlinarith only [sq_nonneg (q-1),hq]
    nlinarith only [mul_nonneg (show 0 ≤ q by omega) (sub_nonneg.mpr hq2)]
  refine ⟨h,h+3*q-1,h+3*q+1,h+9*q-2,h+9*q+2,h+12*q,?_,by omega,by omega,by omega,by omega,by omega,?_,by ring,by ring,?_⟩
  · dsimp [h]; have hN : (N:ℤ)<q := by dsimp [q]; omega
    omega
  · calc
      _ = 1728*q^3 := by ring
      _ ≤ _ := by dsimp [h]; linarith only [hq3,hq]
  · dsimp [h]; ring

theorem six_dvd_line_gap (u v : Fin 3 → ℤ) (he : powers u 3=powers v 3) :
    6 ∣ powers u 1-powers v 1 := by
  have small : ∀ a : ZMod 6, a^3=a := by decide
  have cong (z : Fin 3 → ℤ) : (powers z 3 : ZMod 6)=(powers z 1 : ZMod 6) := by
    simp [powers,Int.cast_sum,small]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  rw [Int.cast_sub,←cong,←cong,he,sub_self]

private theorem pell_large (N : ℕ) : ∃ x y : ℤ,
    4 ≤ y ∧ (N:ℤ)<y ∧ y+1 ≤ x ∧ x ≤ 2*y ∧ x^2-3*y^2=1 := by
  induction N with
  | zero => exact ⟨7,4,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  | succ n ih =>
    obtain ⟨x,y,hy,hn,hx,hb,he⟩ := ih
    refine ⟨2*x+3*y,x+2*y,by omega,?_,by omega,by omega,?_⟩
    · push_cast; omega
    · linear_combination he

/-- Unequal first moments occur at the square-root scale with all six entries distinct. -/
theorem unequal_line_examples (N : ℕ) : ∃ a b c d e f : ℤ,
    (N:ℤ) < a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ (f-a)^2 ≤ 40*a ∧
    (b+c+e)-(a+d+f)=6 ∧ a^3+d^3+f^3=b^3+c^3+e^3 := by
  obtain ⟨x,y,hy,hN,hx,hb,he⟩ := pell_large N
  let c := 5*y-4
  let H := c^2+6*c+12
  let t := 5*x
  refine ⟨H-t,H-4,H+4,H+c,H+c+6,H+t,?_,?_,by omega,?_,by omega,?_,?_,by ring,?_⟩
  · dsimp [H,c,t]
    nlinarith only [hN,hb,hy,sq_nonneg (y-1)]
  · dsimp [t]; omega
  · dsimp [c]; omega
  · dsimp [c,t]; omega
  · dsimp [H,c,t]
    nlinarith only [he,hb,hy,sq_nonneg (y-1)]
  · dsimp [H,c,t]
    linear_combination 150*((5*y-4)^2+6*(5*y-4)+12)*he

end Conjectures.Goldbach.TripleCubes

theorem Conjectures.Cuts.Taskdd1e07a92b1a1a415a071a72 :
have x1 : Polynomial ℤ → (Fin (3 : ℕ) → ℤ) → ℤ → ℤ := fun (x1 : Polynomial ℤ) (x2 : Fin (3 : ℕ) → ℤ) (x3 : ℤ) => ∑ x4 : Fin (3 : ℕ), Polynomial.eval (x3 + x2 x4) x1; have x2 : (Fin (3 : ℕ) → ℤ) → ℤ := fun (x2 : Fin (3 : ℕ) → ℤ) => ∑ x3 : Fin (3 : ℕ), x2 x3; ∀ (x3 : Polynomial ℤ), (3 : ℕ) ≤ x3.natDegree → (∀ (x5 x6 : Fin (3 : ℕ) → ℤ), x2 x5 ≠ x2 x6 → ∀ (x8 : Finset ℤ), (∀ x9 ∈ x8, x1 x3 x5 x9 = x1 x3 x6 x9) → x8.card ≤ x3.natDegree - (1 : ℕ)) ∧ (∃ (x5 : ℕ), (0 : ℕ) < x5 ∧ ∀ (x6 x7 : ℕ) (x8 x9 : Fin (3 : ℕ) → ℤ), (∀ (x10 : Fin (3 : ℕ)), (0 : ℤ) ≤ x8 x10 ∧ x8 x10 ≤ ↑x7) → (∀ (x11 : Fin (3 : ℕ)), (0 : ℤ) ≤ x9 x11 ∧ x9 x11 ≤ ↑x7) → x1 x3 x8 ↑x6 = x1 x3 x9 ↑x6 → ↑x6 * |x2 x8 - x2 x9| ≤ ↑x5 * (↑x7 + (1 : ℤ)) ^ (2 : ℕ)) ∧ ∀ (x5 x6 : Fin (3 : ℕ) → ℤ) (x7 x8 : ℤ), x1 x3 x5 x7 = x1 x3 x6 x7 → x7 + x8 ∣ x1 x3 x5 (-x8) - x1 x3 x6 (-x8) := by
  dsimp only
  intro P hd
  refine ⟨?_,Conjectures.Goldbach.TripleWindows.window_bound P (by omega),?_⟩
  · intro u v hne H hz
    exact Conjectures.Goldbach.TripleTranslations.finite_origins P u v (by omega) hne H hz
  · intro u v h b he
    have heq : Conjectures.Goldbach.TripleTranslations.moment P u h =
        Conjectures.Goldbach.TripleTranslations.moment P v h := he
    have test := Conjectures.Goldbach.TripleDivisors.eval_test
      (Conjectures.Goldbach.TripleTranslations.translated P u v) h b
    rw [Conjectures.Goldbach.TripleTranslations.translated_eval,
      Conjectures.Goldbach.TripleTranslations.translated_eval,heq,sub_self,sub_zero] at test
    exact test

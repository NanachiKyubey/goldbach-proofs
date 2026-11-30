import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.ReflectedLowerTailDensity
import Conjectures.Goldbach.ChenG3SwitchedUpper
import Conjectures.Goldbach.MertensAbelBridge

-- Average over even sums near y cubed. The frozen normalization gives the
-- leading Buchstab constant but misses a positive term of order one over log y.
-- The one-variable lower bound counts primes and products of two distinct
-- primes. Abel summation computes the cofactor density to the required order.
-- Averaging the Euler factors controls the moving volume. A separate bound
-- counts the ordered pairs discarded because they share a prime factor.
-- The underlying classical comparison is de Bruijn's rough-number estimate
-- as sharpened by Kai Fan, Journal of Number Theory 260 (2024), Theorem 1.1.
-- The one-variable estimates used below are proved from the verified prime
-- number theorem and Euler-product inputs.

namespace ChenBalanced
open Finset
noncomputable section
def J (n : ℕ) := Icc ((n+2)/3) (2*n/3)
def m (p : ℕ) : ℝ := 1-1/(p:ℝ)
def localWeight (n p : ℕ) : ℝ := if p ∣ n then m p else 1-2/(p:ℝ)
end
end ChenBalanced

namespace ChenNormalize
open Finset ErdosStraus.PrimeEstimates.Mertens
noncomputable section
def cfac (p : ℕ) : ℝ := if 2<p then 1-1/((p:ℝ)-1)^2 else 1
def corr (n p : ℕ) : ℝ := if 2<p ∧ p∣n then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def truncatedC2 (z : ℕ) : ℝ := ∏ p ∈ primesUpTo z, cfac p
end
end ChenNormalize

section
open Real Filter Topology
namespace GoldbachBuchstabCorrection
noncomputable section

-- Buchstab's function on [2,3] is explicit. These are estimates for the
-- continuous model. Transferring them to reflected arithmetic counts requires
-- a separate error estimate.
def omega23 (u : ℝ) := (1+log (u-1))/u

theorem secant_lower (h : ℝ) (h0 : 0≤h) (h1 : h≤1/10) :
    omega23 3 + h/90 ≤ omega23 (3-h) := by
  have hd : 0<2-h := by linarith
  have ht : 0<3-h := by linarith
  have hQ := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<2) hd)
  rw [log_div (by norm_num) hd.ne'] at hQ
  have hfr : 2/(2-h)-1 ≤ (10/19:ℝ)*h := by
    rw [sub_le_iff_le_add,div_le_iff₀ hd]
    nlinarith only [h0,h1,mul_le_mul_of_nonneg_right h1 h0]
  have hlog := hQ.trans hfr
  unfold omega23
  norm_num only [show (3-1:ℝ)=2 by norm_num]
  rw [show 3-h-1=2-h by ring,le_div_iff₀ ht]
  nlinarith only [hlog,mul_le_mul_of_nonneg_right log_two_gt_d9.le h0,sq_nonneg h,h0]


end
end GoldbachBuchstabCorrection
end

section
open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens
open ChenBalanced ChenNormalize

namespace BuchstabWindowMean
noncomputable section

def oddPool (Z : ℕ) := (primesUpTo Z).filter (2 < ·)
def bump (p : ℕ) : ℝ := 1/((p:ℝ)-2)
def weight (t : Finset ℕ) := ∏ p ∈ t, bump p
def denom (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private theorem data_odd {Z p : ℕ} (hp : p∈oddPool Z) : p.Prime ∧ 2<p ∧ p≤Z := by
  obtain ⟨h,h₂⟩ := mem_filter.mp hp
  exact ⟨(mem_primesUpTo.mp h).1,h₂,(mem_primesUpTo.mp h).2⟩

private theorem denom_dvd {Z k : ℕ} (hk : 0<k) {t : Finset ℕ} (ht : t⊆oddPool Z) :
    denom t ∣ k ↔ ∀ p∈t, p∣k := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro hp
    have sub : t ⊆ k.primeFactors := fun p h => Nat.mem_primeFactors.mpr
      ⟨(data_odd (ht h)).1,hp p h,hk.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd _)

def truncatedWeight (Z k : ℕ) := ∏ p ∈ (oddPool Z).filter (· ∣ k), (1+bump p)
theorem expansion (Z k : ℕ) (hk : 0<k) :
    truncatedWeight Z k = ∑ t ∈ (oddPool Z).powerset, if denom t ∣ k then weight t else 0 := by
  classical
  unfold truncatedWeight
  rw [Finset.prod_filter]
  calc
    _ = ∏ p ∈ oddPool Z, (1+(if p∣k then bump p else 0)) := by
      apply prod_congr rfl
      intro p hp
      by_cases h : p∣k <;> simp [h,bump]
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro t ht
      by_cases h : denom t ∣ k
      · rw [ite_eq_left h]
        exact prod_congr rfl (fun p hp => ite_eq_left ((denom_dvd hk (mem_powerset.mp ht)).mp h p hp))
      · rw [ite_eq_right h]
        obtain ⟨p,hp,hpk⟩ : ∃ p∈t, ¬p∣k := by
          by_contra! hn
          exact h ((denom_dvd hk (mem_powerset.mp ht)).mpr hn)
        exact prod_eq_zero hp (ite_eq_right hpk)

private theorem multiples (L H d : ℕ) (hd : 0<d) :
    (((Ioc L (L+H)).filter (d∣ ·)).card:ℝ) ≤ (H:ℝ)/d+1 := by
  let I := (Ioc 0 L).filter (d∣ ·)
  let J := (Ioc L (L+H)).filter (d∣ ·)
  have hdis : Disjoint I J := (Ioc_disjoint_Ioc_of_le (le_refl L)).mono (filter_subset ..) (filter_subset ..)
  have hsum : I.card+J.card=(L+H)/d := by
    rw [←card_union_of_disjoint hdis]
    unfold I J
    rw [←filter_union,Ioc_union_Ioc_eq_Ioc (by omega) (by omega),Nat.Ioc_filter_dvd_card_eq_div]
  have hid : I.card=L/d := Nat.Ioc_filter_dvd_card_eq_div _ _
  have hupper := Nat.div_mul_le_self (L+H) d
  have hlower := Nat.mod_lt L hd
  have heq := Nat.mod_add_div L d
  have hnat : J.card*d ≤ H+d := by
    rw [← hsum,Nat.add_mul,hid] at hupper
    rw [Nat.mul_comm d (L/d)] at heq
    omega
  have hR : (J.card:ℝ)*(d:ℝ) ≤ (H:ℝ)+d := by exact_mod_cast hnat
  change (J.card:ℝ) ≤ _
  rw [div_add_one (by exact_mod_cast hd.ne'),le_div_iff₀ (by exact_mod_cast hd)]
  exact hR

theorem average_raw (L H Z : ℕ) :
    (∑ k ∈ Ioc L (L+H),truncatedWeight Z k) ≤
      (H:ℝ)*(∏ p ∈ oddPool Z,(1+bump p/(p:ℝ))) + ∏ p ∈ oddPool Z,(1+bump p) := by
  classical
  let F := (oddPool Z).powerset
  have hn (t : Finset ℕ) (ht : t∈F) : 0≤weight t := by
    apply prod_nonneg
    intro p hp
    have hh : (2:ℝ)<p := by exact_mod_cast (data_odd (mem_powerset.mp ht hp)).2.1
    dsimp [bump]
    positivity
  have hd (t : Finset ℕ) (ht : t∈F) : 0<denom t :=
    prod_pos fun p hp => (data_odd (mem_powerset.mp ht hp)).1.pos
  have eq (t : Finset ℕ) : (∏ p ∈ t,bump p/(p:ℝ))=weight t/(denom t:ℝ) := by
    rw [prod_div_distrib]
    simp [weight,denom]
  calc
    _ = ∑ k ∈ Ioc L (L+H), ∑ t ∈ F, if denom t ∣ k then weight t else 0 :=
      sum_congr rfl (fun k hk => expansion Z k (by have := (mem_Ioc.mp hk).1; omega))
    _ = ∑ t ∈ F, ∑ k ∈ (Ioc L (L+H)).filter (denom t ∣ ·), weight t := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ t ∈ F, ((H:ℝ)/(denom t:ℝ)+1)*weight t := by
      apply sum_le_sum
      intro t ht
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiples L H _ (hd t ht)) (hn t ht)
    _ = _ := by
      rw [prod_one_add,prod_one_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      rw [eq]
      change _ = _ + weight t
      ring

theorem finite_mean (L H Z : ℕ) :
    truncatedC2 Z*(∑ k ∈ Ioc L (L+H),truncatedWeight Z k) ≤ (H:ℝ)+1/primeProduct Z := by
  classical
  let P := oddPool Z
  have hc : truncatedC2 Z = ∏ p ∈ P, cfac p := by
    unfold truncatedC2
    apply (prod_subset (filter_subset ..) ?_).symm
    intro p hp h
    have h2 : ¬2<p := fun hh => h (mem_filter.mpr ⟨hp,hh⟩)
    simp [cfac,h2]
  have hmain : truncatedC2 Z*(∏ p ∈ P,(1+bump p/(p:ℝ))) = 1 := by
    rw [hc,← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hh := (data_odd hp).2.1
    have h : (2:ℝ)<p := by exact_mod_cast hh
    simp only [cfac,ite_eq_left hh,bump]
    field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
    ring
  have hcorr : (truncatedC2 Z*(∏ p ∈ P,(1+bump p)))*primeProduct Z ≤ 1 := by
    let A := primesUpTo Z
    have hlocal : ∀ p∈P, (cfac p*(1+bump p))*(1-1/(p:ℝ)) = 1 := by
      intro p hp
      have hh := (data_odd hp).2.1
      have h : (2:ℝ)<p := by exact_mod_cast hh
      simp only [cfac,ite_eq_left hh,bump]
      field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
      ring
    have hrest : (∏ p ∈ A.filter (fun p => ¬2<p), (1-1/(p:ℝ))) ≤ 1 := by
      apply ChenG3SwitchedUpper.prod_le_one_real
      · intro p hp
        have h := (mem_primesUpTo.mp (mem_filter.mp hp).1).1.two_le
        have hpR : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hpR |>.trans_eq (by norm_num))
      · intro p hp
        exact sub_le_self _ (by positivity)
    change _*(∏ p ∈ A,(1-1/(p:ℝ))) ≤ 1
    rw [←prod_filter_mul_prod_filter_not A (fun p=>2<p) (fun p=>1-1/(p:ℝ)),←mul_assoc,hc]
    change ((∏ p ∈ P, cfac p)*(∏ p ∈ P,(1+bump p))*(∏ p ∈ P,(1-1/(p:ℝ))))*_ ≤ 1
    rw [←prod_mul_distrib,←prod_mul_distrib,prod_eq_one hlocal,one_mul]
    exact hrest
  have hpos : 0 ≤ truncatedC2 Z := by
    rw [hc]
    apply prod_nonneg
    intro p hp
    exact (ChenG3SwitchedUpper.c2Factor_pos ⟨p,(data_odd hp).1⟩).le
  have hbd := mul_le_mul_of_nonneg_left (average_raw L H Z) hpos
  change _ ≤ truncatedC2 Z*((H:ℝ)*_+_) at hbd
  rw [mul_add,mul_left_comm,hmain,mul_one] at hbd
  exact hbd.trans (add_le_add_right ((le_div_iff₀ (primeProduct_pos Z)).mpr hcorr) _)

end
end BuchstabWindowMean
end

section
open Finset Real
open ErdosStraus.PrimeEstimates.Mertens ChenBalanced ChenNormalize BuchstabWindowMean

namespace BuchstabWindowVolume
noncomputable section

def volume (n z : ℕ) : ℝ := ((J n).card:ℝ)*n.totient/n *
  ∏ p ∈ (primesUpTo z).filter (fun p=>¬p∣n), (1-2/(p:ℝ))

private theorem omit_factors {s t : Finset ℕ} (hst : s⊆t) (f : ℕ→ℝ)
    (h : ∀ p∈t, 0≤f p ∧ f p≤1) : t.prod f ≤ s.prod f := by
  rw [←prod_sdiff (f:=f) hst]
  have he := ChenG3SwitchedUpper.prod_le_one_real (t \ s) f
    (fun p hp => (h p (mem_sdiff.mp hp).1).1) (fun p hp => (h p (mem_sdiff.mp hp).1).2)
  exact mul_le_of_le_one_left (prod_nonneg fun p hp => (h p (hst hp)).1) he

private theorem factor_bounds {p : ℕ} (hp : p.Prime) :
    0≤1-2/(p:ℝ) ∧ 1-2/(p:ℝ)≤1 := by
  have hR : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hR), sub_le_self _ (by positivity)⟩

theorem monotone_cutoff (n a b : ℕ) (hab : a≤b) : volume n b ≤ volume n a := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply omit_factors
  · intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨hh,ha⟩ := mem_primesUpTo.mp hm
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hh,ha.trans hab⟩,hd⟩
  · intro p hp
    exact factor_bounds (mem_primesUpTo.mp (mem_filter.mp hp).1).1

private theorem split_local (n p : ℕ) (he : Even n) (hp : p.Prime) :
    localWeight n p = (if p=2 then (2:ℝ) else 1)*(m p)^2*cfac p*corr n p := by
  by_cases h : p=2
  · subst p
    norm_num [localWeight,m,cfac,corr,even_iff_two_dvd.mp he]
  have h3 : 2 < p := by have := hp.two_le; omega
  have hR : (2:ℝ)<p := by exact_mod_cast h3
  have h0 : (p:ℝ)≠0 := by linarith
  have h1 : (p:ℝ)-1≠0 := by linarith
  have h2 : (p:ℝ)-2≠0 := by linarith
  by_cases hd : p∣n <;> simp [localWeight,m,cfac,corr,h,h3,hd] <;> field_simp <;> ring


theorem single (k z : ℕ) (hk : 0<k) (hz : 2≤z) :
    volume (2*k) z ≤ ((J (2*k)).card:ℝ)*2*(primeProduct z)^2*
      truncatedC2 z*truncatedWeight z k := by
  let n := 2*k
  let P := primesUpTo z
  let A := P.filter (fun p => p∣n)
  let B := P.filter (fun p => ¬p∣n)
  have hn : 0<n := by dsimp [n];omega
  have he : Even n := ⟨k,by dsimp [n];omega⟩
  have sub : A⊆n.primeFactors := by
    intro p hp
    obtain ⟨hh,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesUpTo.mp hh).1,hd,hn.ne'⟩
  have ht : (n.totient:ℝ)/n = ∏ p ∈ n.primeFactors, m p := by
    have h := congrArg (fun v:ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    apply (div_eq_iff (by exact_mod_cast hn.ne')).2
    simpa [m,one_div,mul_comm] using h
  have ht' := omit_factors sub m (fun p hp => ⟨(primeFactor_pos (Nat.prime_of_mem_primeFactors hp)).le,
    sub_le_self _ (by positivity)⟩)
  have hl : (∏ p ∈ P,localWeight n p) =
      (∏ p ∈ A,m p)*(∏ p ∈ B,(1-2/(p:ℝ))) := by
    rw [←prod_filter_mul_prod_filter_not P (fun p=>p∣n) (localWeight n)]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
  have hc : (∏ p ∈ P,corr n p) = truncatedWeight z k := by
    unfold truncatedWeight oddPool
    rw [prod_filter,prod_filter]
    apply prod_congr rfl
    intro p hp
    have hh := (mem_primesUpTo.mp hp).1
    by_cases h2 : 2<p
    · have heq : p∣n ↔ p∣k := by
        dsimp [n]
        rw [hh.dvd_mul]
        simp [Nat.not_dvd_of_pos_of_lt (by decide) h2]
      have hR : (2:ℝ)<p := by exact_mod_cast h2
      by_cases hd : p∣k
      · simp [corr,h2,heq,hd,bump]
        field_simp [show (p:ℝ)-2≠0 by linarith]
        ring
      · simp [corr,h2,heq,hd]
    · simp [corr,h2]
  have hP : (∏ p ∈ P,localWeight n p) =
      2*(primeProduct z)^2*truncatedC2 z*truncatedWeight z k := by
    have h2 : 2∈P := mem_primesUpTo.mpr ⟨Nat.prime_two,hz⟩
    have hi : (∏ p ∈ P,if p=2 then (2:ℝ) else 1)=2 := by simp [h2]
    rw [prod_congr rfl (fun p hp => split_local n p he (mem_primesUpTo.mp hp).1),
       prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,hi,prod_pow,hc]
    rfl
  have hb : 0≤∏ p ∈ B,(1-2/(p:ℝ)) := prod_nonneg (fun p hp =>
    (factor_bounds (mem_primesUpTo.mp (mem_filter.mp hp).1).1).1)
  change ((J n).card:ℝ)*n.totient/n*(∏ p ∈ B,(1-2/(p:ℝ))) ≤ _
  rw [mul_div_assoc,ht]
  calc
    _ ≤ ((J n).card:ℝ)*((∏ p ∈ A,m p)*(∏ p ∈ B,(1-2/(p:ℝ)))) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)) hb
    _ = _ := by rw [←hl,hP];ring

theorem window_upper (L H z : ℕ) (Z : ℕ→ℕ) (Jmax : ℝ) (hz : 2≤z)
    (hJ : 0≤Jmax) (hb : ∀ k∈Ioc L (L+H), z≤Z k ∧ ((J (2*k)).card:ℝ)≤Jmax) :
    (∑ k ∈ Ioc L (L+H), volume (2*k) (Z k)) ≤
      2*Jmax*(primeProduct z)^2*((H:ℝ)+1/primeProduct z) := by
  have hc : 0≤truncatedC2 z := prod_nonneg fun p hp =>
    (ChenG3SwitchedUpper.c2Factor_pos ⟨p,(mem_primesUpTo.mp hp).1⟩).le
  have each (k : ℕ) (hk : k∈Ioc L (L+H)) :
      volume (2*k) (Z k) ≤ (2*Jmax*(primeProduct z)^2*truncatedC2 z)*truncatedWeight z k := by
    have ha := (monotone_cutoff (2*k) z (Z k) (hb k hk).1).trans
      (single k z (by have := (mem_Ioc.mp hk).1;omega) hz)
    have hw : 0≤truncatedWeight z k := by
      apply prod_nonneg
      intro p hp
      have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
      unfold bump
      positivity
    have hM : 0≤2*(primeProduct z)^2*truncatedC2 z*truncatedWeight z k := by positivity
    exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_right (hb k hk).2 hM])
  have h := sum_le_sum each
  rw [←mul_sum,mul_assoc (2*Jmax*(primeProduct z)^2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (finite_mean L H z) (by positivity))

theorem cutoff_ratio (z y : ℕ) (hzy : z≤y) :
    (z:ℝ)*primeProduct z ≤ (y:ℝ)*primeProduct y := by
  apply monotone_nat_of_le_succ (f:=fun j : ℕ => (j:ℝ)*primeProduct j) _ hzy
  intro j
  by_cases hp : (j+1).Prime
  · have he : primesUpTo (j+1) = insert (j+1) (primesUpTo j) := by
      ext p
      simp only [mem_primesUpTo,mem_insert]
      constructor
      · rintro ⟨hh,hl⟩
        by_cases h : p=j+1
        · exact Or.inl h
        · exact Or.inr ⟨hh,by omega⟩
      · rintro (rfl|⟨hh,hl⟩)
        · exact ⟨hp,le_rfl⟩
        · exact ⟨hh,by omega⟩
    have hnot : j+1∉primesUpTo j := by simp
    change _ ≤ ((j+1:ℕ):ℝ)*(∏ p ∈ primesUpTo (j+1), (1-1/(p:ℝ)))
    rw [he,prod_insert hnot,Nat.cast_add_one]
    have h0 : (j:ℝ)+1≠0 := by positivity
    change (j:ℝ)*primeProduct j ≤ (j+1)*((1-1/((j:ℝ)+1))*primeProduct j)
    field_simp
    ring_nf
    exact le_rfl
  · have he : primesUpTo (j+1)=primesUpTo j := by
      ext p
      simp only [mem_primesUpTo]
      constructor
      · rintro ⟨hh,hl⟩
        exact ⟨hh,by by_contra! h;exact hp ((show p=j+1 by omega) ▸ hh)⟩
      · exact fun h => ⟨h.1,h.2.trans (by omega)⟩
    change _ ≤ ((j+1:ℕ):ℝ)*(∏ p ∈ primesUpTo (j+1),(1-1/(p:ℝ)))
    rw [he,Nat.cast_add_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (primeProduct_pos j).le

end
end BuchstabWindowVolume
end

section
open Finset Real
open ChenBalanced

namespace BuchstabWindowPairs
noncomputable section

def rough (y a b : ℕ) := (Ioc a b).filter (fun u => y<u.minFac)
def reflected (n z : ℕ) := (J n).filter (fun u => u.Coprime n ∧ z<(u*(n-u)).minFac)
def left (L U y : ℕ) := rough y (2*U/3) (4*L/3)
def right (L U y u : ℕ) := rough y (2*L-u) (2*U-u)
def pairs (L U y : ℕ) := (left L U y).sigma (right L U y)

private theorem square_tail (L X : ℕ) (hL : 1≤L) :
    (∑ d ∈ Ioc L X, 1/(d:ℝ)^2) ≤ 1/(L:ℝ) := by
  by_cases h : L≤X
  · suffices H : (∑ d ∈ Ioc L X, 1/(d:ℝ)^2) ≤ 1/(L:ℝ)-1/(X:ℝ) by
      linarith [show 0 ≤ 1/(X:ℝ) by positivity]
    induction X,h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hset : Ioc L (b+1) = insert (b+1) (Ioc L b) := by
        ext d
        simp only [mem_Ioc,mem_insert]
        omega
      rw [hset,sum_insert (by simp)]
      have hpos : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
      have hf : 1/((b:ℝ)+1)^2 ≤ 1/(b:ℝ) - 1/((b:ℝ)+1) := by
        field_simp
        nlinarith
      push_cast
      linarith only [hf,ih]
  · have he : Ioc L X = ∅ := Ioc_eq_empty_of_le (by omega)
    rw [he,sum_empty]
    positivity


private theorem rough_product (u v y : ℕ) (hy : 2≤y) (hu : y<u.minFac) (hv : y<v.minFac) :
    y<(u*v).minFac := by
  have hu1 : u≠1 := by intro h; simp [h] at hu;omega
  have hp := Nat.minFac_prime (show u*v≠1 by intro h;exact hu1 (Nat.eq_one_of_dvd_one ⟨v,h.symm⟩))
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (u*v)) with hh|hh
  · exact hu.trans_le (Nat.minFac_le_of_dvd hp.two_le hh)
  · exact hv.trans_le (Nat.minFac_le_of_dvd hp.two_le hh)

private theorem rough_odd (u y : ℕ) (hy : 2≤y) (hu : y<u.minFac) : Odd u := by
  apply Nat.odd_iff.mpr
  by_contra! hh
  have hd : 2∣u := by omega
  have h := Nat.minFac_le_of_dvd (le_refl 2) hd
  omega

private theorem geometry {u v L U y : ℕ} (hLU : L≤U) (hy : 2≤y)
    (h : (⟨u,v⟩ : Σ _ : ℕ, ℕ) ∈ pairs L U y) :
    let n := u+v
    0<u ∧ u≤2*U ∧ 0<v ∧ v≤2*U ∧ n=2*(n/2) ∧ n/2∈Ioc L U ∧
      u∈J n ∧ y<u.minFac ∧ y<v.minFac := by
  obtain ⟨ha,hb⟩ := mem_sigma.mp h
  obtain ⟨hA,hu⟩ := mem_filter.mp ha
  obtain ⟨hB,hv⟩ := mem_filter.mp hb
  obtain ⟨a₁,a₂⟩ := mem_Ioc.mp hA
  obtain ⟨b₁,b₂⟩ := mem_Ioc.mp hB
  change 2*U/3<u at a₁
  change u≤4*L/3 at a₂
  change 2*L-u<v at b₁
  change v≤2*U-u at b₂
  have he := (rough_odd u y hy hu).add_odd (rough_odd v y hy hv)
  have eq := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  change _ ∧ _ ∧ _ ∧ _ ∧ u+v=2*((u+v)/2) ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨by omega,by omega,by omega,by omega,eq.symm,mem_Ioc.mpr ⟨by omega,by omega⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩,hu,hv⟩

private theorem shared_divisors (X y : ℕ) (hy : 1≤y) (B : Finset (Σ _ : ℕ, ℕ))
    (hB : ∀ t∈B, t.1∈Ioc 0 X ∧ t.2∈Ioc 0 X ∧ ∃ p∈Ioc y X,p∣t.1 ∧ p∣t.2) :
    (B.card:ℝ) ≤ (X:ℝ)^2/y := by
  let m := fun d : ℕ => (Ioc 0 X).filter (d∣ ·)
  let box (d : ℕ) := (m d).sigma (fun _ => m d)
  have sub : B⊆(Ioc y X).biUnion box := by
    intro t ht
    obtain ⟨ha,hb,p,hp,hd,he⟩ := hB t ht
    exact mem_biUnion.mpr ⟨p,hp,mem_sigma.mpr ⟨mem_filter.mpr ⟨ha,hd⟩,mem_filter.mpr ⟨hb,he⟩⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le ..)
  have bj (d : ℕ) : (box d).card=(X/d)^2 := by
    simp [box,m,card_sigma,Nat.Ioc_filter_dvd_card_eq_div,sq]
  have bd : (B.card:ℝ)≤∑ d ∈ Ioc y X,(((X/d:ℕ):ℝ))^2 := by
    simpa only [bj,Nat.cast_sum,Nat.cast_pow] using (Nat.cast_le.mpr bound : (B.card:ℝ) ≤ _)
  have each (d : ℕ) (hd : d∈Ioc y X) : (((X/d:ℕ):ℝ))^2 ≤ (X:ℝ)^2*(1/(d:ℝ)^2) := by
    have hdp : 0<d := by have := (mem_Ioc.mp hd).1;omega
    have hm : (((X/d:ℕ):ℝ))*(d:ℝ) ≤ (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self X d
    have hh := (le_div_iff₀ (by exact_mod_cast hdp : (0:ℝ)<d)).mpr hm
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans_eq (by ring)
  have h := bd.trans (sum_le_sum each)
  rw [←mul_sum] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (square_tail y X hy) (sq_nonneg (X:ℝ)))).trans_eq (by ring)

theorem finite_transfer (L U y : ℕ) (hLU : L≤U) (hy : 2≤y) (Z : ℕ→ℕ)
    (hZ : ∀ k∈Ioc L U, Z k≤y) :
    ((pairs L U y).card:ℝ) ≤ (∑ k ∈ Ioc L U, ((reflected (2*k) (Z k)).card:ℝ))+
      (2*(U:ℝ))^2/y := by
  classical
  let A := pairs L U y
  let good := A.filter (fun t => t.1.Coprime t.2)
  let bad := A.filter (fun t => ¬t.1.Coprime t.2)
  have hbad : (bad.card:ℝ) ≤ (2*(U:ℝ))^2/y := by
    have hh := shared_divisors (2*U) y (by omega) bad
    push_cast at hh
    apply hh
    rintro ⟨u,v⟩ ht
    obtain ⟨ha,hno⟩ := mem_filter.mp ht
    obtain ⟨hu,huX,hv,hvX,_,_,_,hur,_⟩ := geometry hLU hy ha
    obtain ⟨p,hp,hpu,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
    exact ⟨mem_Ioc.mpr ⟨hu,huX⟩,mem_Ioc.mpr ⟨hv,hvX⟩,p,mem_Ioc.mpr
      ⟨hur.trans_le (Nat.minFac_le_of_dvd hp.two_le hpu),(Nat.le_of_dvd hu hpu).trans huX⟩,hpu,hpv⟩
  let target := (Ioc L U).sigma (fun k=>reflected (2*k) (Z k))
  let f (t : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨(t.1+t.2)/2,t.1⟩
  have maps : Set.MapsTo f (good:Set _) (target:Set _) := by
    rintro ⟨u,v⟩ ht
    obtain ⟨ha,hcop⟩ := mem_filter.mp ht
    obtain ⟨_,_,_,_,hn,hk,hj,hu,hv⟩ := geometry hLU hy ha
    apply mem_sigma.mpr
    refine ⟨hk,?_⟩
    change u ∈ reflected (2*((u+v)/2)) (Z ((u+v)/2))
    rw [←hn]
    apply mem_filter.mpr
    have hcp : u.Coprime (u+v) := (Nat.coprime_sub_self_right (show u≤u+v by omega)).mp
      (by simpa using hcop)
    exact ⟨hj,hcp,by simpa using (hZ _ hk).trans_lt (rough_product u v y hy hu hv)⟩
  have inj : (good:Set _).InjOn f := by
    rintro ⟨u,v⟩ ht ⟨a,b⟩ ht' he
    have hn := (geometry hLU hy (mem_filter.mp ht).1).2.2.2.2.1
    have hn' := (geometry hLU hy (mem_filter.mp ht').1).2.2.2.2.1
    have hu : u=a := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    have hk : (u+v)/2=(a+b)/2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) he
    change u+v=2*((u+v)/2) at hn
    change a+b=2*((a+b)/2) at hn'
    subst a
    have : v=b := by omega
    subst b
    rfl
  have hgood := card_le_card_of_injOn f maps inj
  have hcount : good.card+bad.card=A.card := card_filter_add_card_filter_not ..
  have hreal : (good.card:ℝ) ≤ ∑ k ∈ Ioc L U, ((reflected (2*k) (Z k)).card:ℝ) := by
    exact_mod_cast (show good.card ≤ ∑ k ∈ Ioc L U,(reflected (2*k) (Z k)).card by
      simpa only [target,card_sigma] using hgood)
  change (A.card:ℝ) ≤ _
  rw [←hcount,Nat.cast_add]
  exact add_le_add hreal hbad

end
end BuchstabWindowPairs
end

section
open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open GoldbachMertensSource

namespace BuchstabSharpMertens
noncomputable section

def primeMass (a b : ℝ) := ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p

theorem increments : ∃ C : ℝ, 0<C ∧ ∃ T : ℝ, 4≤T ∧
    ∀ a b : ℝ, T≤a → a≤b →
    |primeMass a b-(log (log b)-log (log a))| ≤ C/(log a)^2 := by
  obtain ⟨C,hC,T,hT,hθ⟩ := ChenG3SwitchedUpper.theta_sub_id_bound
  refine ⟨3*C,by positivity,max T (exp 1),by linarith [le_max_left T (exp 1)],?_⟩
  intro a b ha hab
  have ha4 : 4≤a := hT.le.trans ((le_max_left ..).trans ha)
  have hla : 1≤log a := (log_exp 1).symm.le.trans
    (log_le_log (exp_pos _) ((le_max_right ..).trans ha))
  let E := fun t : ℝ => C*t/(log t)^2
  have pos (t : ℝ) (ht : t∈Set.Icc a b) : 0<t ∧ 0<log t ∧ 1≤log t := by
    have hp : 0<a := by linarith
    have h := hla.trans (log_le_log hp ht.1)
    exact ⟨hp.trans_le ht.1,by linarith,h⟩
  have hE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp,hl,_⟩ := pos t ht
    exact ((continuousAt_const.mul continuousAt_id).div
      ((continuousAt_log hp.ne').pow 2) (pow_ne_zero _ hl.ne')).continuousWithinAt
  have hb := Conjectures.Goldbach.MertensAbelBridge a b E (by linarith) hab hE
    (fun t ht => by
      have hh := hθ t ((le_max_left ..).trans (ha.trans ht.1))
      have hi : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by ext p; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
      simpa only [Chebyshev.theta,hi] using hh)
  change |primeMass a b-(log (log b)-log (log a))| ≤ _ at hb
  let F := fun t : ℝ => E t*(log t+1)/(t^2*(log t)^2)
  let G := fun t : ℝ => 2*C/(t*(log t)^3)
  have hf : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp,hl,_⟩ := pos t ht
    exact (((hE t ht).mul ((continuousAt_log hp.ne').add_const 1).continuousWithinAt).div
      (((continuousAt_id.pow 2).mul ((continuousAt_log hp.ne').pow 2)).continuousWithinAt)
      (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hl.ne')))
  have hg : ContinuousOn G (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp,hl,_⟩ := pos t ht
    exact (continuousAt_const.div (continuousAt_id.mul ((continuousAt_log hp.ne').pow 3))
      (mul_ne_zero hp.ne' (pow_ne_zero 3 hl.ne'))).continuousWithinAt
  have hi : (∫ t in a..b,F t) ≤ ∫ t in a..b,G t := intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab) (fun t ht => by
      obtain ⟨hp,hl,hl1⟩ := pos t ht
      dsimp [F,G,E]
      field_simp
      linarith only [hl1])
  have hprim (t : ℝ) (ht : t∈Set.uIcc a b) :
      HasDerivAt (fun s : ℝ => -C/(log s)^2) (G t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp,hl,_⟩ := pos t ht
    convert (hasDerivAt_const t (-C)).div ((hasDerivAt_log hp.ne').pow 2) (pow_ne_zero _ hl.ne') using 1
    dsimp [G]
    field_simp
    ring
  have hi' : (∫ t in a..b,G t) = -C/(log b)^2-(-C/(log a)^2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hg.intervalIntegrable_of_Icc hab)
  rw [hi'] at hi
  have hbound (t : ℝ) (ht : t∈Set.Icc a b) : E t/(t*log t) ≤ C/(log a)^2 := by
    obtain ⟨hp,hl,hl1⟩ := pos t ht
    have hla' := log_le_log (by linarith : 0<a) ht.1
    have hpow := pow_le_pow_left₀ (by linarith : 0≤log a) hla' 2
    have hden : (log a)^2 ≤ (log t)^3 := hpow.trans (by
      simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hl1 (sq_nonneg (log t)))
    have heq : E t/(t*log t)=C/(log t)^3 := by dsimp [E];field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left hC.le (by positivity) hden
  have hne : 0≤C/(log b)^2 := by positivity
  change (∫ t in a..b,F t) ≤ -C/(log b)^2-(-C/(log a)^2) at hi
  change _ ≤ E b/(b*log b)+E a/(a*log a)+(∫ t in a..b,F t) at hb
  simp only [neg_div] at hi
  rw [mul_div_assoc]
  linarith only [hb,hi,hne,hbound a ⟨le_rfl,hab⟩,hbound b ⟨hab,le_rfl⟩]

theorem reciprocal_error : ∃ C : ℝ, 0<C ∧ ∃ T : ℝ, 4≤T ∧
    ∀ a ≥ T, |E₂p a| ≤ C/(log a)^2 := by
  obtain ⟨C,hC,T,hT,hinc⟩ := increments
  refine ⟨C,hC,T,hT,?_⟩
  intro a ha
  have hal : 0≤a := by linarith
  have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hl := (hlim.sub_const (E₂p a)).abs
  rw [zero_sub,abs_neg] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop a] with b hab
  have hm : primeMass a b =
      (∑ p ∈ (Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p) -
      (∑ p ∈ (Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1:ℝ)/p) := by
    have he : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [←filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [he,sum_union hd]
    dsimp only [primeMass]
    ring
  have h := hinc a b ha hab
  rw [hm] at h
  change |E₂p b-E₂p a| ≤ _
  unfold E₂p
  convert h using 2; ring

theorem product_error : ∃ D : ℝ, 0<D ∧ ∀ᶠ y : ℝ in atTop,
    |exp Real.eulerMascheroniConstant * (∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1-1/(p:ℝ))) *
      log y-1| ≤ D/(log y)^2 := by
  obtain ⟨C,hC,T,hT,hrec⟩ := reciprocal_error
  let D := 4+C
  have hd : 0<D := by dsimp [D];linarith
  refine ⟨2*D,by positivity,?_⟩
  have hsmall := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (show (0:ℝ)<1 by norm_num)
  filter_upwards [hsmall,eventually_ge_atTop T,Real.tendsto_log_atTop.eventually_ge_atTop (D+1)]
    with y hsq hy hlg
  have hy4 : 4≤y := hT.trans hy
  have hy0 : 0<y := by linarith
  have hL : 0<log y := log_pos (by linarith)
  have hs : (log y)^2 ≤ y := by simpa only [Real.rpow_two,Real.rpow_one] using hsq
  have ht := GoldbachMertensSource.sum_M_eq_summand_le' (show 2≤y by linarith)
  have htail : 4/y≤4/(log y)^2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hL) hs
  have hE : |E₃ y| ≤ D/(log y)^2 := by
    have hid : E₃ y =
        ((∑ n ∈ Ioc 0 ⌊y⌋₊, M_eq_summand n)-(M-γ))-E₂p y := by
      unfold E₃ E₂p
      have h (n : ℕ) : M_eq_summand n =
          (if n.Prime then log (1-1/(n:ℝ)) else 0)+(if n.Prime then 1/(n:ℝ) else 0) := by
        dsimp only [M_eq_summand]
        split_ifs <;> simp
      simp_rw [h]
      rw [sum_filter,sum_filter,sum_add_distrib,γ.eq_eulerMascheroni]
      ring
    rw [hid]
    exact (abs_sub _ _).trans ((add_le_add (ht.trans htail) (hrec y hy)).trans_eq (by dsimp [D];ring))
  have hone : |E₃ y| ≤ 1 := by
    apply hE.trans
    apply (div_le_one (sq_pos_of_pos hL)).mpr
    nlinarith only [hlg,hd,sq_nonneg (log y-1)]
  have hnorm : exp eulerMascheroniConstant*(∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))*log y =
      exp (E₃ y) := by
    rw [prod_one_minus_div_prime_eq (by linarith),exp_neg]
    field_simp
  rw [hnorm]
  exact (abs_exp_sub_one_le hone).trans ((mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end
end BuchstabSharpMertens
end

section
open Finset Filter Topology Real
namespace BuchstabPrimeWindow
noncomputable section

-- The Siegel--Walfisz estimate is only used at conductor one.
theorem theta_ten : ∃ C : ℝ, 0<C ∧ ∃ T : ℝ, 4≤T ∧
    ∀ x ≥ T, |Chebyshev.theta x-x| ≤ C*x/(log x)^10 := by
  obtain ⟨M,hM,T,_,hT⟩ := OAI.LargePrimeGaps.siegelWalfisz 10 1 (by norm_num) (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 11 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hsmall
  refine ⟨M+1,by linarith,max (max T S) (max 4 (exp 1)),le_trans (le_max_left ..) (le_max_right ..),?_⟩
  intro x hx
  have h4 : 4≤x := (le_max_left ..).trans ((le_max_right ..).trans hx)
  have h1 : 1≤x := by linarith
  have h0 : 0<x := by linarith
  have hl1 : 1≤log x := (log_exp 1).symm.le.trans (log_le_log (exp_pos _)
    ((le_max_right ..).trans ((le_max_right ..).trans hx)))
  have hl : 0<log x := by linarith
  have hs := hT x ((le_max_left ..).trans ((le_max_left ..).trans hx))
    1 Nat.one_pos (by simpa using hl1) (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
  have eq : OAI.LargePrimeGaps.primeCharacterError x (1 : DirichletCharacter ℂ 1) =
      ((Chebyshev.psi x-x : ℝ):ℂ) := by
    unfold OAI.LargePrimeGaps.primeCharacterError
    rw [ChenG3SwitchedUpper.primeCharacterPrefix_one]
    simp only [ite_true]
    push_cast
    ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at hs
  have hpow : (log x)^(-10:ℝ)=((log x)^10)⁻¹ := by
    rw [rpow_neg hl.le,show (10:ℝ)=(10:ℕ) by norm_num,rpow_natCast]
  rw [hpow,←div_eq_mul_inv] at hs
  have he := hS x ((le_max_right ..).trans ((le_max_left ..).trans hx))
  have hlog : (log x)^11 ≤ (1/2:ℝ)*sqrt x := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hl.le _),
      abs_of_nonneg (rpow_nonneg h0.le _),←sqrt_eq_rpow,show (11:ℝ)=(11:ℕ) by norm_num,rpow_natCast,
      abs_of_nonneg (pow_nonneg hl.le 11),abs_of_nonneg (sqrt_nonneg x)] using he
  have her : 2*sqrt x*log x ≤ x/(log x)^10 := by
    apply (le_div_iff₀ (pow_pos hl 10)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog (sqrt_nonneg x),sq_sqrt h0.le]
  calc
    _ = |(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ M*x/(log x)^10+x/(log x)^10 := add_le_add hs
      ((Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h1).trans her)
    _ = _ := by ring

def primes (a b : ℝ) := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

theorem primes_lower {a b C : ℝ} (ha : 2≤a) (hab : a≤b)
    (h₁ : |Chebyshev.theta a-a| ≤ C*a/(log a)^10)
    (h₂ : |Chebyshev.theta b-b| ≤ C*b/(log b)^10) :
    (b-a)-C*a/(log a)^10-C*b/(log b)^10 ≤ ((primes a b).card:ℝ)*log b := by
  have hs : ∑ p ∈ primes a b, log p = Chebyshev.theta b-Chebyshev.theta a := by
    unfold Chebyshev.theta primes
    have he : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [←filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [he,sum_union hd]
    ring
  have h := sum_le_sum (s:=primes a b) (fun p hp =>
    log_le_log (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
      ((Nat.le_floor_iff (by linarith : 0≤b)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2))
  rw [sum_const,nsmul_eq_mul,hs] at h
  linarith only [h,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end
end BuchstabPrimeWindow
end

section
open Finset Real Filter Topology MeasureTheory
open scoped Interval
open GoldbachMertensSource

namespace BuchstabWeightedPrimes
noncomputable section

def f (B t : ℝ) := 1/(B-log t)
def g (B t : ℝ) := 1/(t*(B-log t)^2)
def primitive (B t : ℝ) := (log (log t)-log (B-log t))/B
def weighted (B a r : ℝ) := ∑ p ∈ (Ioc ⌊a⌋₊ ⌊r⌋₊).filter Nat.Prime, (1/(p:ℝ))*f B p
def coeff (p : ℕ) : ℝ := if p.Prime then 1/(p:ℝ) else 0
def cumulative (t : ℝ) := ∑ p ∈ Icc 0 ⌊t⌋₊, coeff p

private theorem pref_id (t : ℝ) : cumulative t=log (log t)+M+E₂p t := by
  unfold cumulative E₂p
  have he : Icc 0 ⌊t⌋₊ = insert 0 (Ioc 0 ⌊t⌋₊) := by ext p;simp
  rw [he,sum_insert (by simp),sum_filter]
  simp only [coeff,Nat.not_prime_zero,ite_false,zero_add]
  ring

private theorem fder {B t : ℝ} (ht : 0<t) (hB : log t<B) :
    HasDerivAt (f B) (g B t) t := by
  have hd := (hasDerivAt_const t B).sub (hasDerivAt_log ht.ne')
  convert (hasDerivAt_const t (1:ℝ)).div hd (sub_pos.mpr hB).ne' using 1
  · rfl
  unfold g
  simp only [Pi.sub_apply,zero_sub,zero_mul,one_mul,sub_neg_eq_add,zero_add]
  field_simp


private theorem pder {B t : ℝ} (ht : 1<t) (hB : log t<B) :
    HasDerivAt (primitive B) (1/(t*log t)*f B t) t := by
  have ht0 : 0<t := by linarith
  have hl := log_pos ht
  have hB0 : 0<B := hl.trans hB
  have hlog := hasDerivAt_log ht0.ne'
  have h1 := (hasDerivAt_log hl.ne').comp t hlog
  have hd := (hasDerivAt_const t B).sub hlog
  have h2 := (hasDerivAt_log (sub_pos.mpr hB).ne').comp t hd
  convert (h1.sub h2).div_const B using 1
  · rfl
  unfold f
  field_simp
  ring

theorem lower {B a r e : ℝ} (ha : 1<a) (har : a≤r) (hr : log r<B) (_he : 0≤e)
    (hE : ∀ t ∈ Set.Icc a r, |E₂p t|≤e) :
    primitive B r-primitive B a-2*e*f B r ≤ weighted B a r := by
  have pos (t : ℝ) (ht : t∈Set.Icc a r) : 1<t ∧ 0<t ∧ 0<log t ∧ log t<B := by
    have h₁ := ha.trans_le ht.1
    have h₂ : 0<t := by linarith
    exact ⟨h₁,h₂,log_pos h₁,(log_le_log h₂ ht.2).trans_lt hr⟩
  let m := fun t : ℝ => log (log t)+M+e
  have hg : ContinuousOn (g B) (Set.Icc a r) := by
    intro t ht
    obtain ⟨_,hp,_,hl⟩ := pos t ht
    have hn := (sub_pos.mpr hl).ne'
    exact (continuousAt_const.div (continuousAt_id.mul
      ((continuousAt_const.sub (continuousAt_log hp.ne')).pow 2))
      (mul_ne_zero hp.ne' (pow_ne_zero 2 hn))).continuousWithinAt
  have hf := fun t (ht : t∈Set.Icc a r) => fder (pos t ht).2.1 (pos t ht).2.2.2
  have hder : IntegrableOn (deriv (f B)) (Set.Icc a r) :=
    (hg.congr (fun t ht => (hf t ht).deriv)).integrableOn_Icc
  have hm : ContinuousOn m (Set.Icc a r) := by
    intro t ht
    obtain ⟨_,hp,hl,_⟩ := pos t ht
    exact ((((continuousAt_log hl.ne').comp (continuousAt_log hp.ne')).add_const M).add_const e).continuousWithinAt
  have hgm := hg.mul hm
  have h1 : IntervalIntegrable (fun t => g B t*cumulative t) volume a r := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
    exact integrableOn_mul_sum_Icc (m:=0) coeff (by linarith) hg.integrableOn_Icc
  have h2 : IntervalIntegrable (fun t => g B t*m t) volume a r := hgm.intervalIntegrable_of_Icc har
  have hparts := sum_mul_eq_sub_sub_integral_mul coeff (by linarith : 0≤a) har
    (fun t ht => (hf t ht).differentiableAt) hder
  rw [←intervalIntegral.integral_of_le har] at hparts
  have heq : (∑ k ∈ Ioc ⌊a⌋₊ ⌊r⌋₊, f B k*coeff k) = weighted B a r := by
    unfold weighted
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.Prime <;> simp [coeff,h,mul_comm]
  rw [heq] at hparts
  have hint : (∫ t in a..r,deriv (f B) t*cumulative t) = ∫ t in a..r,g B t*cumulative t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le har] at ht
    change deriv (f B) t*cumulative t = g B t*cumulative t
    rw [(hf t ht).deriv]
  change weighted B a r = f B r*cumulative r-f B a*cumulative a-(∫ t in a..r,deriv (f B) t*cumulative t) at hparts
  rw [hint] at hparts
  have hmono : (∫ t in a..r,g B t*cumulative t) ≤ ∫ t in a..r,g B t*m t :=
    intervalIntegral.integral_mono_on har h1 h2 fun t ht => by
      obtain ⟨_,hp,_,hl⟩ := pos t ht
      apply mul_le_mul_of_nonneg_left
      · rw [pref_id]
        dsimp [m]
        linarith [(abs_le.mp (hE t ht)).2]
      · dsimp [g]; positivity
  have hprim (t : ℝ) (ht : t∈Set.uIcc a r) :
      HasDerivAt (fun s => m s*f B s-primitive B s) (g B t*m t) t := by
    rw [Set.uIcc_of_le har] at ht
    obtain ⟨h₁,hp,hl,hB⟩ := pos t ht
    have hmd : HasDerivAt m (1/(t*log t)) t := by
      convert ((((hasDerivAt_log hl.ne').comp t (hasDerivAt_log hp.ne')).add_const M).add_const e) using 1
      · rfl
      · simp [one_div,mul_comm]
    convert (hmd.mul (hf t ht)).sub (pder h₁ hB) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim h2] at hmono
  have pa : 0≤f B a := one_div_nonneg.mpr (sub_nonneg.mpr (pos a ⟨le_rfl,har⟩).2.2.2.le)
  have pr : 0≤f B r := one_div_nonneg.mpr (sub_nonneg.mpr hr.le)
  rw [pref_id,pref_id] at hparts
  have hA := mul_le_mul_of_nonneg_left (abs_le.mp (hE a ⟨le_rfl,har⟩)).2 pa
  have hR := mul_le_mul_of_nonneg_left (abs_le.mp (hE r ⟨har,le_rfl⟩)).1 pr
  dsimp only [m] at hmono
  nlinarith only [hparts,hmono,hA,hR]

end
end BuchstabWeightedPrimes
end

section
open Finset Real
open BuchstabPrimeWindow BuchstabWindowPairs
namespace BuchstabSemiprimeWindow
noncomputable section

theorem mem_primes {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (p : ℕ) :
    p∈primes a b ↔ p.Prime ∧ a<(p:ℝ) ∧ (p:ℝ)≤b := by
  unfold primes
  rw [mem_filter,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
  tauto

def outer (y a : ℕ) := primes (y:ℝ) (sqrt (a:ℝ))
def inner (a b r : ℕ) := primes ((a:ℝ)/r) ((b:ℝ)/r)

private theorem least {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hl : r<q) :
    (r*q).minFac = r := by
  have hm := Nat.minFac_prime (show r*q≠1 by have := hr.two_le;have := hq.two_le;nlinarith)
  have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (r*q)) with hd|hd
  · exact (Nat.prime_dvd_prime_iff_eq hm hr).mp hd
  · have := (Nat.prime_dvd_prime_iff_eq hm hq).mp hd
    omega

private theorem data {y a b r q : ℕ} (hr : r∈outer y a) (hq : q∈inner a b r) :
    r.Prime ∧ q.Prime ∧ r<q ∧ (r*q).minFac=r ∧ r*q∈rough y a b ∧ ¬(r*q).Prime := by
  obtain ⟨hrp,hyr,hrs⟩ := (mem_primes (Nat.cast_nonneg y) (sqrt_nonneg _) r).mp hr
  obtain ⟨hqp,hlo,hhi⟩ := (mem_primes (by positivity) (by positivity) q).mp hq
  have hr0 : (0:ℝ)<r := by exact_mod_cast hrp.pos
  have hs : (r:ℝ)^2≤a := (pow_le_pow_left₀ hr0.le hrs 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
  have haR := (div_lt_iff₀ hr0).mp hlo
  have hbR := (le_div_iff₀ hr0).mp hhi
  have hrq : r<q := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by simpa [sq] using hs.trans_lt haR) hr0.le : (r:ℝ)<q)
  have hleast := least hrp hqp hrq
  have h₁ : a<r*q := by exact_mod_cast (show (a:ℝ)<(r:ℝ)*q by simpa [mul_comm] using haR)
  have h₂ : r*q≤b := by exact_mod_cast (show (r:ℝ)*q≤b by simpa [mul_comm] using hbR)
  have hyy : y<r := by exact_mod_cast hyr
  have hnot : ¬(r*q).Prime := by
    intro h
    have he := h.minFac_eq
    rw [hleast] at he
    have := hrp.two_le
    have := hqp.two_le
    nlinarith
  exact ⟨hrp,hqp,hrq,hleast,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,by rwa [hleast]⟩,hnot⟩

theorem prime_and_semiprime (y a b : ℕ) (hya : y≤a) :
    (primes a b).card+(∑ r ∈ outer y a,(inner a b r).card) ≤ (rough y a b).card := by
  classical
  let D := (outer y a).sigma (inner a b)
  let f (x : Σ _ : ℕ, ℕ) := x.1*x.2
  let S := D.image f
  have hinj : (D:Set _).InjOn f := by
    rintro ⟨r,q⟩ h ⟨r',q'⟩ h' he
    obtain ⟨hr,hq⟩ := mem_sigma.mp h
    obtain ⟨hr',hq'⟩ := mem_sigma.mp h'
    obtain ⟨hp,_,_,hm,_,_⟩ := data hr hq
    have hm' := (data hr' hq').2.2.2.1
    change r*q=r'*q' at he
    have hrr := hm.symm.trans ((congrArg Nat.minFac he).trans hm')
    change r=r' at hrr
    subst r'
    have hqq := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst q'
    rfl
  have hS : ∀ u∈S, u∈rough y a b ∧ ¬u.Prime := by
    intro u hu
    obtain ⟨⟨r,q⟩,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨hr,hq⟩ := mem_sigma.mp ht
    exact (data hr hq).2.2.2.2
  have hdis : Disjoint (primes a b) S := Finset.disjoint_left.mpr (fun u hu h =>
    (hS u h).2 (mem_filter.mp hu).2)
  have sub : primes a b ∪ S ⊆ rough y a b := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨hi,hp⟩ := mem_filter.mp h
      rw [Nat.floor_natCast,Nat.floor_natCast] at hi
      exact mem_filter.mpr ⟨hi,hp.minFac_eq.symm ▸ hya.trans_lt (mem_Ioc.mp hi).1⟩
    · exact (hS u h).1
  have h := card_le_card sub
  rw [card_union_of_disjoint hdis,show S.card=D.card from card_image_of_injOn hinj] at h
  simpa only [D,card_sigma] using h

end
end BuchstabSemiprimeWindow
end

section
open Real GoldbachBuchstabCorrection
namespace BuchstabIntervalModel
noncomputable section

-- A and B are the logarithms of the two interval endpoints, Y is log y.
-- The lower semiprime count stops its outer prime at sqrt(a). The last
-- logarithm in the identity measures the resulting loss at the diagonal.
theorem lower {Y A B : ℝ} (hY : 0<Y) (ha : 2*Y≤A) (hab : A≤B)
    (hgap : B-A≤1/1000) (hlo : (29/10:ℝ)*Y≤B) (hhi : B≤3*Y-1/4) :
    omega23 3/Y+1/(500*Y^2) ≤
      1/B+((log (A/2)-log (B-A/2))-(log Y-log (B-Y)))/B := by
  have ha0 : 0<A := by linarith
  have hb0 : 0<B := by linarith
  have hby : 0<B-Y := by linarith
  have hba : 0<2*B-A := by linarith
  have h := secant_lower (3-B/Y)
    (by apply sub_nonneg.mpr;apply (div_le_iff₀ hY).mpr;linarith)
    (by have := (le_div_iff₀ hY).mpr hlo;linarith)
  rw [sub_sub_cancel] at h
  have hs : 1/(4*Y)≤3-B/Y := by
    apply (div_le_iff₀ (by positivity : 0<4*Y)).mpr
    field_simp
    linarith
  have hquot : omega23 (B/Y)/Y=(1+log ((B-Y)/Y))/B := by
    unfold omega23
    rw [show B/Y-1=(B-Y)/Y by field_simp]
    field_simp
  have boost : omega23 3/Y+1/(360*Y^2) ≤ (1+log ((B-Y)/Y))/B := by
    rw [←hquot]
    apply (le_div_iff₀ hY).mpr
    have hid : (omega23 3/Y+1/(360*Y^2))*Y=omega23 3+(1/(4*Y))/90 := by field_simp;ring
    rw [hid]
    linarith only [h,hs]
  have hlog := log_le_sub_one_of_pos (div_pos hba ha0)
  have hloss : log ((2*B-A)/A) ≤ (1/1000:ℝ)/Y := by
    apply hlog.trans
    rw [sub_le_iff_le_add,div_le_iff₀ ha0]
    have hid : ((1/1000:ℝ)/Y+1)*A = A+(A/Y)/1000 := by ring
    rw [hid]
    have hl : 2≤A/Y := (le_div_iff₀ hY).mpr ha
    linarith
  have hlog_eq : log (A/2)-log (B-A/2) = -log ((2*B-A)/A) := by
    rw [←log_div (by positivity) (by linarith),←log_inv]
    congr 1
    field_simp

  have hmain : 1/B+((log (A/2)-log (B-A/2))-(log Y-log (B-Y)))/B =
      (1+log ((B-Y)/Y))/B-log ((2*B-A)/A)/B := by
    rw [hlog_eq,log_div hby.ne' hY.ne'];ring
  rw [hmain]
  have hsmall : log ((2*B-A)/A)/B ≤ 1/(2000*Y^2) := by
    apply (div_le_iff₀ hb0).mpr
    apply hloss.trans
    field_simp
    linarith
  have hconst : 0≤1/Y^2 := by positivity
  have hiden : 1/(360*Y^2)-1/(2000*Y^2)-1/(500*Y^2) = (1/360-1/2000-1/500:ℝ)*(1/Y^2) := by ring
  have := mul_nonneg (by norm_num : (0:ℝ)≤1/360-1/2000-1/500) hconst
  linarith only [boost,hsmall,hiden,this]

end
end BuchstabIntervalModel
end

section
open Finset Real Filter Topology
open BuchstabPrimeWindow BuchstabSemiprimeWindow BuchstabWeightedPrimes BuchstabWindowPairs
open GoldbachBuchstabCorrection

namespace BuchstabLocalCount
noncomputable section

theorem prime_interval {C T y a b r : ℝ} (hC : 0<C) (hθ : ∀ t ≥ T, |Chebyshev.theta t-t|≤C*t/(log t)^10)
    (hy : 2≤y) (hT : T≤y) (hY : 0<log y) (hr : 0<r) (ha : y≤a/r) (hab : a≤b) (hb : b≤y^3) :
    (b-a)*(1/r)/(log (b/r)) - (2*C*y^3/(log y)^11)*(1/r) ≤ ((primes (a/r) (b/r)).card:ℝ) := by
  have hz : 0<y := by linarith
  let s := a/r
  let t := b/r
  have hat : s≤t := div_le_div_of_nonneg_right hab hr.le
  have ep (u : ℝ) (hu : y≤u) (hv : u*r≤y^3) :
      C*u/(log u)^10 ≤ (C*y^3/(log y)^10)/r := by
    have hlog := log_le_log hz hu
    have hl := hY.trans_le hlog
    have hpow := pow_le_pow_left₀ hY.le hlog 10
    have hu0 := hz.trans_le hu
    calc
      _ ≤ C*u/(log y)^10 := div_le_div_of_nonneg_left (mul_nonneg hC.le hu0.le) (pow_pos hY _) hpow
      _ ≤ _ := by
        apply (le_div_iff₀ hr).mpr
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (pow_pos hY _),mul_assoc]
        exact mul_le_mul_of_nonneg_left hv hC.le
  have hs := (hθ s (hT.trans ha))
  have ht := (hθ t (hT.trans (ha.trans hat)))
  have hbnd := primes_lower (hy.trans ha) hat hs ht
  have es := ep s ha (by dsimp [s];rw [div_mul_cancel₀ _ hr.ne'];exact hab.trans hb)
  have et := ep t (ha.trans hat) (by dsimp [t];rw [div_mul_cancel₀ _ hr.ne'];exact hb)
  have hl := log_le_log hz (ha.trans hat)
  have htlog : 0<log t := hY.trans_le hl
  have h2 : (t-s)-2*((C*y^3/(log y)^10)/r) ≤ ((primes s t).card:ℝ)*log t := by
    linarith only [es,et,hbnd]
  have he : 0≤2*((C*y^3/(log y)^10)/r) := by positivity
  have hdiv := div_le_div_of_nonneg_left he hY hl
  have hlow := (div_le_iff₀ htlog).mpr h2
  rw [sub_div] at hlow
  have id1 : t-s=(b-a)*(1/r) := by dsimp [s,t];ring
  have id2 : (2*((C*y^3/(log y)^10)/r))/(log y) = (2*C*y^3/(log y)^11)*(1/r) := by ring
  rw [id1] at hlow
  rw [id2] at hdiv
  change (b-a)*(1/r)/log t-_ ≤ _
  linarith only [hlow,hdiv]

theorem prime_budget (y a b : ℕ) (hy : 2≤y) (hya : y^2≤a) (hab : a≤b) (hby : b≤y^3)
    (C T : ℝ) (hC : 0<C) (hT : T≤y) (hθ : ∀ t ≥ T, |Chebyshev.theta t-t|≤C*t/(log t)^10)
    (hY : 1≤log (y:ℝ)) :
    ((b:ℝ)-(a:ℝ))*(1/log (b:ℝ) + weighted (log (b:ℝ)) y (sqrt (a:ℝ))) -
      10*C*(y:ℝ)^3/(log (y:ℝ))^10 ≤ ((rough y a b).card:ℝ) := by
  let Y := log (y:ℝ)
  let E := 2*C*(y:ℝ)^3/Y^11
  let d := (b:ℝ)-(a:ℝ)
  let F := outer y a
  have hdy : 0<Y := by dsimp [Y];linarith
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hara : (y:ℝ) ≤ sqrt (a:ℝ) := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hya)
  have hya' : y≤a := (Nat.le_self_pow (by decide) y).trans hya
  have hau : (a:ℝ)≤b := by exact_mod_cast hab
  have hb' : (b:ℝ)≤(y:ℝ)^3 := by exact_mod_cast hby
  have hx := prime_interval hC hθ (by exact_mod_cast hy) hT hdy (r:=1) (by norm_num)
    (by simpa using (show (y:ℝ)≤a by exact_mod_cast hya')) hau hb'
  have hfirst : d*(1/log (b:ℝ))-E ≤ ((primes a b).card:ℝ) := by
    simpa [d,E,Y,div_eq_mul_inv] using hx
  have each (r : ℕ) (hr : r∈F) :
      d*((1/(r:ℝ))*f (log (b:ℝ)) r)-E*(1/(r:ℝ)) ≤ ((inner a b r).card:ℝ) := by
    obtain ⟨hp,_,hs⟩ := (mem_primes (Nat.cast_nonneg _) (sqrt_nonneg _) r).mp hr
    have hr0 : (0:ℝ)<r := by exact_mod_cast hp.pos
    have har : (y:ℝ)≤(a:ℝ)/r := by
      apply (le_div_iff₀ hr0).mpr
      exact (mul_le_mul hara hs hr0.le (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
    have h := prime_interval hC hθ (by exact_mod_cast hy) hT hdy hr0 har hau hb'
    rw [Real.log_div (by exact_mod_cast (show b≠0 by omega)) hr0.ne'] at h
    dsimp only [f,d,E,Y,BuchstabSemiprimeWindow.inner]
    apply le_trans (le_of_eq ?_) h
    ring
  have hcomb := add_le_add hfirst (sum_le_sum each)
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at hcomb
  have hfin : ((primes a b).card:ℝ)+(∑ r∈F, ((inner a b r).card:ℝ)) ≤ (rough y a b).card := by
    exact_mod_cast prime_and_semiprime y a b hya'
  have hharm : (∑ r∈F,1/(r:ℝ)) ≤ 1+log (a:ℝ) := by
    have sub : F⊆Icc 1 a := by
      intro r hr
      obtain ⟨hp,_,hs⟩ := (mem_primes (Nat.cast_nonneg _) (sqrt_nonneg _) r).mp hr
      have hroot : r ≤ a.sqrt := by
        rw [←Real.nat_floor_real_sqrt_eq_nat_sqrt]
        exact (Nat.le_floor_iff (sqrt_nonneg _)).mpr hs
      exact mem_Icc.mpr ⟨hp.pos,hroot.trans (Nat.sqrt_le_self _)⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => by positivity)).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using harmonic_le_one_add_log a
  have ha0 : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have hlog := log_le_log ha0 (hau.trans hb')
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have he : 0≤E := by dsimp [E]; positivity
  have hmass : 1+(∑ r∈F,1/(r:ℝ)) ≤ 5*Y := by dsimp [Y];linarith
  have herr := mul_le_mul_of_nonneg_left hmass he
  have hid : E*(5*Y) = 10*C*(y:ℝ)^3/Y^10 := by dsimp [E];field_simp;ring
  rw [hid] at herr
  change d*(1/log (b:ℝ)+(∑ r∈F,(1/(r:ℝ))*f (log (b:ℝ)) r))-_ ≤ _
  change E*(1+_)≤10*C*(y:ℝ)^3/(log (y:ℝ))^10 at herr
  nlinarith only [herr,hcomb.trans hfin]

end
end BuchstabLocalCount
end

section
open Finset Real Filter Topology
open GoldbachMertensSource GoldbachBuchstabCorrection
open BuchstabPrimeWindow BuchstabWeightedPrimes BuchstabWindowPairs

namespace BuchstabLocalDensity
noncomputable section

-- A one-dimensional count with a strict second-order surplus, uniform in both
-- endpoints. All constants in the logarithms refer to the same cube y cubed.
theorem density : ∀ᶠ y : ℕ in atTop, ∀ a b : ℕ, a≤b → y^3≤4*a → 4*b≤3*y^3 →
    1000*(b-a)≤a → (y:ℝ)^3≤((b:ℝ)-(a:ℝ))*(log (y:ℝ))^3 →
    ((b:ℝ)-(a:ℝ))*(omega23 3/log (y:ℝ)+1/(1000*(log (y:ℝ))^2)) ≤ (rough y a b).card := by
  obtain ⟨C,hC,T,hT,hθ⟩ := theta_ten
  obtain ⟨D,hD,S,hS,hm⟩ := BuchstabSharpMertens.reciprocal_error
  have htop := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (4:ℕ),htop.eventually_ge_atTop T,htop.eventually_ge_atTop S,
    (Real.tendsto_log_atTop.comp htop).eventually_ge_atTop (100000*(1+C+D))] with y hy hyT hyS hlarge
  intro a b hab ha hb hwidth hd
  let Y := log (y:ℝ)
  let A := log (a:ℝ)
  let B := log (b:ℝ)
  let d := (b:ℝ)-(a:ℝ)
  change 100000*(1+C+D) ≤ Y at hlarge
  have hY1 : 1≤Y := by linarith
  have hY : 0<Y := by linarith
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hya : y^2≤a := by
    have h := Nat.mul_le_mul_right (y^2) hy
    nlinarith only [ha,h]
  have hby : b≤y^3 := by omega
  have ha0 : (0:ℝ)<a := by exact_mod_cast (show 0<a by nlinarith only [ha,hy,Nat.one_le_pow 3 y (by omega : 0<y)])
  have hb0 := ha0.trans_le (Nat.cast_le.mpr hab)
  have hlog4 : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have hA : 3*Y-log 4≤A := by
    have h := log_le_log (pow_pos hy0 3) (show (y:ℝ)^3≤4*(a:ℝ) by exact_mod_cast ha)
    rw [log_mul (by norm_num) ha0.ne',log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp [A,Y];linarith only [h]
  have hB : B≤3*Y-1/4 := by
    have h := log_le_log (mul_pos (by norm_num : (0:ℝ)<4) hb0) (show 4*(b:ℝ)≤3*(y:ℝ)^3 by exact_mod_cast hb)
    rw [log_mul (by norm_num) hb0.ne',log_mul (by norm_num) (pow_ne_zero _ hy0.ne'),log_pow,hlog4] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp [Y,B];linarith [log_two_gt_d9,log_three_lt_d9]
  have hA2 : 29/10*Y≤A := by linarith only [hA,hlog4,log_two_lt_d9,hlarge,hC,hD]
  have hAB : A≤B := log_le_log ha0 (Nat.cast_le.mpr hab)
  have hdelta : B-A≤1/1000 := by
    have hh' : 1000*(b:ℝ)≤1000*(a:ℝ)+a := by exact_mod_cast (show 1000*b≤1000*a+a by omega)
    have hh : 1000*((b:ℝ)-a)≤a := by linarith only [hh']
    dsimp [A,B]
    rw [← log_div hb0.ne' ha0.ne']
    apply (log_le_sub_one_of_pos (div_pos hb0 ha0)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ ha0]
    linarith only [hh]
  have hmodel := BuchstabIntervalModel.lower hY (by linarith : 2*Y≤A) hAB hdelta (hA2.trans hAB) hB
  let R := sqrt (a:ℝ)
  have hroot : (y:ℝ)≤R := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hya)
  have hlogR : log R=A/2 := Real.log_sqrt ha0.le
  have hden : Y≤B-log R := by rw [hlogR];linarith
  have hwt := BuchstabWeightedPrimes.lower (B:=B) (a:=(y:ℝ)) (r:=R) (e:=D/Y^2)
    (by exact_mod_cast (show 1<y by omega)) hroot (by linarith) (by positivity) (by
      intro t ht
      have hl : Y≤log t := log_le_log hy0 ht.1
      exact (hm t (hyS.trans ht.1)).trans (div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hY)
        (pow_le_pow_left₀ hY.le hl 2)))
  have hf : f B R ≤ 1/Y := one_div_le_one_div_of_le hY hden
  have he₁ : 2*(D/Y^2)*f B R ≤ 1/(10000*Y^2) := by
    apply (mul_le_mul_of_nonneg_left hf (by positivity : 0≤2*(D/Y^2))).trans
    field_simp
    linarith only [hlarge,hD,hC]
  have hprim : primitive B R-primitive B y =
      ((log (A/2)-log (B-A/2))-(log Y-log (B-Y)))/B := by
    dsimp only [primitive,Y];rw [hlogR];ring
  rw [hprim] at hwt
  have hmain : omega23 3/Y+1/(500*Y^2)-1/(10000*Y^2) ≤ 1/B+weighted B y R := by
    linarith only [hwt,he₁,hmodel]
  have hfin := BuchstabLocalCount.prime_budget y a b (by omega) hya hab hby C T hC hyT hθ hY1
  change d*(1/B+weighted B y R)-10*C*(y:ℝ)^3/Y^10 ≤ _ at hfin
  have hd0 : 0≤d := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  change (y:ℝ)^3 ≤ d*Y^3 at hd
  have hc' : 100000*C≤Y^5 := (show 100000*C≤Y by linarith).trans
    (by simpa using (pow_le_pow_right₀ hY1 (by decide : 1≤5)))
  have hminor : 10*C*(y:ℝ)^3/Y^10 ≤ d*(1/(10000*Y^2)) := by
    apply (div_le_div_iff_of_pos_right (pow_pos hY 10)).mpr (mul_le_mul_of_nonneg_left hd (by positivity)) |>.trans
    calc
      _ = d*(10*C/Y^7) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by field_simp; nlinarith only [hc']) hd0
  have hend : d*(omega23 3/Y+1/(1000*Y^2)) ≤ d*(omega23 3/Y+1/(500*Y^2)-1/(10000*Y^2))-d*(1/(10000*Y^2)) := by
    have hh : 0≤d*(1/Y^2) := by positivity
    apply sub_nonneg.mp
    convert (mul_nonneg (by norm_num : (0:ℝ)≤1/500-1/10000-1/10000-1/1000) hh) using 1; ring
  exact hend.trans (by linarith only [mul_le_mul_of_nonneg_left hmain hd0,hminor,hfin])

end
end BuchstabLocalDensity
end

section
open Finset Real Filter Topology
open BuchstabWindowPairs BuchstabWindowVolume ChenBalanced
open ErdosStraus.PrimeEstimates.Mertens

namespace BuchstabSlab
noncomputable section

def cutoff (n : ℕ) := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

theorem cubed (n : ℕ) : ((n:ℝ)^(1/3:ℝ))^(3:ℕ)=n := by
  rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg n)];norm_num

theorem cutoff_ge (n z : ℕ) (h : z^3≤n) : z≤cutoff n := by
  apply (Nat.le_floor_iff (rpow_nonneg (Nat.cast_nonneg n) _)).mpr
  by_contra! hh
  have he := pow_lt_pow_left₀ hh (rpow_nonneg (Nat.cast_nonneg n) _) (by decide : (3:ℕ)≠0)
  rw [cubed] at he
  exact (not_lt_of_ge (by exact_mod_cast h)) he

theorem cutoff_le (n z : ℕ) (h : n≤z^3) : cutoff n≤z := by
  have hh : (n:ℝ)^(1/3:ℝ) ≤ z := by
    by_contra! hh
    have he := pow_lt_pow_left₀ hh (Nat.cast_nonneg z) (by decide : (3:ℕ)≠0)
    rw [cubed] at he
    exact (not_lt_of_ge (by exact_mod_cast h)) he
  exact_mod_cast (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) (1/3:ℝ))).trans hh

theorem stack (y a h m : ℕ) (D : ℝ)
    (hc : ∀ i < m, (h:ℝ)*D ≤ ((rough y (a+i*h) (a+(i+1)*h)).card:ℝ)) :
    (m:ℝ)*(h:ℝ)*D ≤ ((rough y a (a+m*h)).card:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun i hi => hc i (by omega))
    have h₂ := hc m (by omega)
    have hle : a+m*h≤a+(m+1)*h := by rw [Nat.add_mul];omega
    have eq : rough y a (a+(m+1)*h) = rough y a (a+m*h) ∪ rough y (a+m*h) (a+(m+1)*h) := by
      unfold rough
      rw [←filter_union,Ioc_union_Ioc_eq_Ioc (by omega) hle]
    have hd : Disjoint (rough y a (a+m*h)) (rough y (a+m*h) (a+(m+1)*h)) :=
      (Ioc_disjoint_Ioc_of_le (le_refl (a+m*h))).mono (filter_subset ..) (filter_subset ..)
    rw [eq,card_union_of_disjoint hd]
    push_cast
    nlinarith only [h₁,h₂]

-- Write v = m q. The even targets correspond to k in (9v-3q,9v].
-- All small intervals used in the two counts have exactly 6q entries.
theorem slab_num (m q y : ℕ) (hm : 10000 ≤ m) (hq : 0<q) (hy : 2≤y)
    (hN : y^3=18*(m*q)) (D : ℝ) (hD : 0≤D)
    (hc : ∀ a b : ℕ, b=a+6*q → y^3≤4*a → 4*b≤3*y^3 →
      (6*(q:ℝ))*D ≤ ((rough y a b).card:ℝ)) :
    let v := m*q
    (6*(v:ℝ)-6*q)*(6*q)*D^2 - (18*(v:ℝ))^2/y ≤
      ∑ k ∈ Ioc (9*v-3*q) (9*v), ((reflected (2*k) (cutoff (2*k))).card:ℝ) := by
  let v := m*q
  let L := 9*v-3*q
  let U := 9*v
  have hbase : 10000*q≤v := Nat.mul_le_mul_right q hm
  have steps : (m-1)*(6*q)=6*v-6*q := by
    have he : (m-1)*q+q=v := by dsimp [v]; rw [←Nat.succ_mul,show (m-1).succ=m by omega]
    rw [show (m-1)*(6*q)=6*((m-1)*q) by ring]
    omega
  have hX : y^3=18*v := hN
  have leftPos : (6*(v:ℝ)-6*q)*D ≤ ((left L U y).card:ℝ) := by
    have hstack := stack y (6*v) (6*q) (m-1) D (fun i hi => by
      have hh := Nat.mul_le_mul_right (6*q) (show i+1 ≤ m-1 by omega)
      rw [steps] at hh
      have he : (i+1)*(6*q)=i*(6*q)+6*q := by ring
      rw [he] at hh
      push_cast
      exact hc _ _ (by omega) (by omega) (by omega))
    have sub : rough y (6*v) (6*v+(m-1)*(6*q))⊆left L U y := by
      intro u hu
      obtain ⟨hI,hu'⟩ := mem_filter.mp hu
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
      rw [steps] at hhi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [U];omega,by dsimp [L];omega⟩,hu'⟩
    have hcard : ((rough y (6*v) (6*v+(m-1)*(6*q))).card:ℝ) ≤ (left L U y).card := Nat.cast_le.mpr (card_le_card sub)
    apply (le_of_eq ?_).trans (hstack.trans hcard)
    have hh : ((m-1:ℕ):ℝ)*((6*q:ℕ):ℝ)=(6*(v:ℝ)-6*q) := by
      have hcast : ((m-1:ℕ):ℝ)*((6*q:ℕ):ℝ)+6*(q:ℝ)=6*(v:ℝ) := by exact_mod_cast (show (m-1)*(6*q)+6*q=6*v by omega)
      linarith only [hcast]
    rw [hh]
  have rightPos (u : ℕ) (hu : u∈left L U y) :
      6*(q:ℝ)*D ≤ ((right L U y u).card:ℝ) := by
    obtain ⟨hI,hu'⟩ := mem_filter.mp hu
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
    change 2*(9*v)/3<u at hlo
    change u≤4*(9*v-3*q)/3 at hhi
    apply hc
    · dsimp [U,L]; omega
    · dsimp [L]; omega
    · dsimp [U]; omega
  have hsum := sum_le_sum rightPos
  rw [sum_const,nsmul_eq_mul] at hsum
  have heq : ((pairs L U y).card:ℝ)=∑ u∈left L U y, ((right L U y u).card:ℝ) := by
    simp [pairs,card_sigma]
  rw [←heq] at hsum
  have hprod := mul_le_mul_of_nonneg_right leftPos (show 0≤6*(q:ℝ)*D by positivity)
  have hpair : (6*(v:ℝ)-6*q)*(6*q)*D^2 ≤ ((pairs L U y).card:ℝ) := by
    nlinarith only [hprod.trans hsum]
  have hu : L≤U := by dsimp [L,U];omega
  have hz (k : ℕ) (hk : k∈Ioc L U) : cutoff (2*k)≤y := by
    apply cutoff_le
    have := (mem_Ioc.mp hk).2
    dsimp [U] at this
    omega
  have htransfer := finite_transfer L U y hu hy (fun k=>cutoff (2*k)) hz
  have hUR : (U:ℝ)=9*(v:ℝ) := by dsimp [U];push_cast;rfl
  rw [hUR] at htransfer
  change (6*(v:ℝ)-6*q)*(6*q)*D^2 - (18*(v:ℝ))^2/y ≤ ∑ k ∈ Ioc L U, ((reflected (2*k) (cutoff (2*k))).card:ℝ)
  apply sub_le_iff_le_add.mpr
  convert hpair.trans htransfer using 2; ring

theorem slab_den (m q y z : ℕ) (hm : 10000 ≤ m) (hz : 2≤z)
    (_hN : y^3=18*(m*q)) (hbase : z^3≤18*(m*q)-6*q) :
    let v := m*q
    (∑ k ∈ Ioc (9*v-3*q) (9*v), volume (2*k) (cutoff (2*k))) ≤
      2*(6*(v:ℝ)+1)*(primeProduct z)^2*(3*(q:ℝ)+1/primeProduct z) := by
  let v := m*q
  let L := 9*v-3*q
  have hmq : 10000*q≤v := Nat.mul_le_mul_right q hm
  have he : L+3*q=9*v := by dsimp [L];omega
  have hb (k : ℕ) (hk : k∈Ioc L (L+3*q)) :
      z≤cutoff (2*k) ∧ ((J (2*k)).card:ℝ)≤6*(v:ℝ)+1 := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hk
    rw [he] at hh
    change z^3≤18*v-6*q at hbase
    refine ⟨cutoff_ge _ _ (by dsimp [L] at hl;omega),?_⟩
    have hcard : (J (2*k)).card ≤ 6*v+1 := by unfold J;rw [Nat.card_Icc];omega
    exact_mod_cast hcard
  have h := window_upper L (3*q) z (fun k => cutoff (2*k)) (6*(v:ℝ)+1) hz (by positivity) hb
  rw [he] at h
  push_cast at h
  exact h

end
end BuchstabSlab
end

section
open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens GoldbachBuchstabCorrection BuchstabWindowPairs
namespace BuchstabScales
noncomputable section

def y (j : ℕ) := 18*j^2*2^j
def q (j : ℕ) := 2^j*(y j)^2
def z (j : ℕ) := 6*(3*j^2-1)*2^j
def Y (j : ℕ) := log (y j:ℝ)

theorem w_bounds : (1/2:ℝ)<omega23 3 ∧ omega23 3<1 := by
  unfold omega23
  norm_num
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]

theorem scale_top : Tendsto y atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (1:ℕ)] with j hj h1
  have h := Nat.le_self_pow (by decide : 2≠0) j
  have h₂ := Nat.mul_le_mul_left (18*j^2) (show 1≤2^j by exact Nat.one_le_pow _ _ (by decide))
  dsimp [y]
  omega

theorem log_bounds (j : ℕ) (hj : 20≤j) : (j:ℝ)/2 ≤ Y j ∧ Y j ≤ 4*j := by
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hjR : 20≤(j:ℝ) := by exact_mod_cast hj
  have e : Y j=log 18+2*log j+(j:ℝ)*log 2 := by
    unfold Y y
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num
  rw [e]
  have hlog := log_nonneg (show (1:ℝ)≤j by linarith)
  have h18 := log_nonneg (show (1:ℝ)≤18 by norm_num)
  have h18' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)
  have hj' := log_le_sub_one_of_pos hj0
  constructor
  · nlinarith only [hlog,h18,mul_le_mul_of_nonneg_left log_two_gt_d9.le hj0.le,hj0]
  · nlinarith only [h18',hj',mul_le_mul_of_nonneg_left log_two_lt_d9.le hj0.le,hjR]

theorem growth : ∀ᶠ j : ℕ in atTop, (j:ℝ)^6 ≤ (y j:ℝ) := by
  have ho := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp scale_top).eventually
    ((isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1/64))
  filter_upwards [ho,eventually_ge_atTop (20:ℕ)] with j h hj
  have hl := (log_bounds j hj).1
  have hY : 0≤log (y j:ℝ) := by change 0≤Y j; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h' : (log (y j:ℝ))^6 ≤ (1/64:ℝ)*(y j:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,Real.rpow_one,show (6:ℝ)=(6:ℕ) by norm_num,rpow_natCast,
      abs_of_nonneg (pow_nonneg hY 6),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (y j))] using h
  change (Y j)^6 ≤ _ at h'
  have hpow := pow_le_pow_left₀ (show (0:ℝ)≤(j:ℝ)/2 by positivity) hl 6
  nlinarith only [hpow,h']

theorem integer_data (j : ℕ) (hj : 20≤j) :
    2≤z j ∧ z j≤y j ∧ 0<q j ∧ (y j)^3=18*(j^2*q j) ∧
      (z j)^3≤18*(j^2*q j)-6*q j ∧ j^2*y j ≤ (j^2+1)*z j ∧ (y j)^2≤q j := by
  have hpos : 1≤2^j := Nat.one_le_pow _ _ (by decide)
  have hm : 20≤j^2 := hj.trans (Nat.le_self_pow (by decide) j)
  have hdiff : 3*j^2-1+1=3*j^2 := by omega
  have he : z j+6*2^j=y j := by
    calc
      _ = 6*((3*j^2-1)+1)*2^j := by dsimp [z]; ring
      _ = _ := by rw [hdiff];dsimp [y];ring
  have hz2 : 2≤z j := by
    have h1 : 1≤3*j^2-1 := by omega
    have h2 := Nat.mul_le_mul h1 hpos
    dsimp [z]
    nlinarith only [h2]
  have hz := (Nat.le_add_right (z j) (6*2^j)).trans_eq he
  have hy0 : 0<y j := by omega
  have hn : (y j)^3=18*(j^2*q j) := by dsimp [q]; rw [pow_succ (y j) 2];nth_rw 2 [y];ring
  have hq : 0<q j := by dsimp [q];positivity
  have hprod : (z j)*(y j)^2+6*q j=(y j)^3 := by
    calc
      _ = (z j+6*2^j)*(y j)^2 := by dsimp [q];ring
      _ = _ := by rw [he];ring
  have hz3 : (z j)^3≤z j*(y j)^2 := by
    simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left (z j) (Nat.pow_le_pow_left hz 2)
  have hzlower : j^2*(6*2^j)≤z j := by
    have h := Nat.mul_le_mul_right (6*2^j) (show j^2≤3*j^2-1 by omega)
    simpa [z,mul_assoc,mul_comm,mul_left_comm] using h
  have hmz : j^2*y j≤(j^2+1)*z j := by
    rw [←he,Nat.mul_add,Nat.add_mul,one_mul]
    omega
  have hqs : (y j)^2≤q j := by
    simpa only [one_mul,q] using Nat.mul_le_mul_right ((y j)^2) hpos
  exact ⟨hz2,hz,hq,hn,by omega,hmz,hqs⟩

theorem scalar_gap (w D : ℝ) (hw : 1/2<w) : ∀ᶠ j : ℕ in atTop,
    let t := ((j:ℝ))⁻¹
    (w^2+t/100000)*(1+t^2)^4*(1+4*D*t^2)^2 <
      (1-t^2)*(w+t/4000)^2-144*t^2 := by
  let P (t : ℝ) := (4+6*t^2+4*t^4+t^6)*(1+4*D*t^2)^2+8*D+16*D^2*t^2
  let F (t : ℝ) := 2*w/4000-1/100000+t*(1/4000^2-(w+t/4000)^2-144-(w^2+t/100000)*P t)
  have h0 : 0<F 0 := by dsimp [F]; nlinarith only [hw]
  have hC : ContinuousAt F 0 := by dsimp [F,P]; fun_prop
  have ht : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(hC.tendsto.comp ht).eventually_const_lt h0,eventually_ge_atTop (1:ℕ)] with j hpos hj
  let t := (j:ℝ)⁻¹
  have hp : 0<t := by dsimp [t];exact inv_pos.mpr (by exact_mod_cast (show 0<j by omega))
  have hmul := mul_pos hp hpos
  change 0<t*F t at hmul
  apply sub_pos.mp
  convert hmul using 1; dsimp [F,P]; ring

end
end BuchstabScales
end

section
open Real
namespace BuchstabComparison
noncomputable section

theorem lower_bound (j q Y y w S : ℝ) (hj : 1≤j) (hq : 0<q) (hy : j^6≤y)
    (hY : 0<Y) (hYj : Y≤4*j) (hw : 0≤w)
    (hraw : (6*(j^2*q)-6*q)*(6*q)*(w/Y+1/(1000*Y^2))^2-(18*(j^2*q))^2/y ≤ S) :
    (1-(j⁻¹)^2)*(w+j⁻¹/4000)^2-144*(j⁻¹)^2 ≤ S*Y^2/(36*(j^2*q)*q) := by
  have hj0 : 0<j := by linarith
  have jy : 0<y := (pow_pos hj0 6).trans_le hy
  have hp : 0 < 36*(j^2*q)*q := by positivity
  let A := (6*(j^2*q)-6*q)*(6*q)*(w/Y+1/(1000*Y^2))^2-(18*(j^2*q))^2/y
  have heq : A*Y^2/(36*(j^2*q)*q) =
      (1-j⁻¹^2)*(w+1/(1000*Y))^2-9*j^2*Y^2/y := by
    dsimp [A];field_simp;ring
  have hratio : j⁻¹/4000≤1/(1000*Y) := by
    field_simp
    linarith only [hYj]
  have hi : j⁻¹≤1 := inv_le_one_of_one_le₀ hj
  have hj2 : j⁻¹^2 ≤ 1 := by simpa using pow_le_pow_left₀ (inv_pos.mpr hj0).le hi 2
  have hg := pow_le_pow_left₀ (show 0≤w+j⁻¹/4000 by positivity)
    (add_le_add_right hratio w) 2
  have herr : 9*j^2*Y^2/y ≤ 144*j⁻¹^2 := by
    calc
      _ ≤ 9*j^2*(4*j)^2/y := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hYj 2) (by positivity)) jy.le
      _ ≤ 9*j^2*(4*j)^2/j^6 := div_le_div_of_nonneg_left (by positivity) (pow_pos hj0 _) hy
      _ = _ := by field_simp;ring
  have H := sub_le_sub (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hj2)) herr
  rw [←heq] at H
  exact H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hraw (sq_nonneg _)) hp.le)

theorem upper_bound (j q Y M E w D S : ℝ) (hj : 1≤j) (hq : 0<q) (hY : 0<Y)
    (hM : 0<M) (hE : 0<E) (_hD : 0≤D) (hlo : 1/M≤3*q*j⁻¹^2)
    (hbig : 1≤6*q)
    (hprod : E*M*Y ≤ (1+j⁻¹^2)*(1+4*D*j⁻¹^2))
    (hraw : S ≤ E^2*(w^2+j⁻¹/100000)*(2*(6*(j^2*q)+1)*M^2*(3*q+1/M))) :
    S*Y^2/(36*(j^2*q)*q) ≤
      (w^2+j⁻¹/100000)*(1+j⁻¹^2)^4*(1+4*D*j⁻¹^2)^2 := by
  have hj0 : 0<j := by linarith
  have hp : 0<36*(j^2*q)*q := by positivity
  have hgeom : 6*(j^2*q)+1≤6*(j^2*q)*(1+j⁻¹^2) := by
    have he : 6*(j^2*q)*(1+j⁻¹^2)=6*(j^2*q)+6*q := by field_simp
    rw [he];linarith
  have hgeom' : 3*q+1/M ≤ 3*q*(1+j⁻¹^2) := by linarith only [hlo]
  have hmul := mul_le_mul hgeom hgeom' (by positivity) (by positivity)
  have H := mul_le_mul hmul (pow_le_pow_left₀ (show 0≤E*M*Y by positivity) hprod 2)
    (sq_nonneg (E*M*Y)) (by positivity)
  have hw : 0≤2*(w^2+j⁻¹/100000) := by positivity
  have hh := mul_le_mul_of_nonneg_left H hw
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (E^2*(w^2+j⁻¹/100000)*(2*(6*(j^2*q)+1)*M^2*(3*q+1/M)))*Y^2 :=
      mul_le_mul_of_nonneg_right hraw (sq_nonneg _)
    _ = (2*(w^2+j⁻¹/100000))*(((6*(j^2*q)+1)*(3*q+1/M))*(E*M*Y)^2) := by ring
    _ ≤ _ := hh
    _ = _ := by ring

end
end BuchstabComparison
end

section
open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens GoldbachBuchstabCorrection
open BuchstabSlab BuchstabScales BuchstabWindowPairs BuchstabWindowVolume ChenBalanced

namespace BuchstabObstruction
noncomputable section

theorem volume_pos (n z : ℕ) (hn : 12≤n) (he : Even n) : 0<volume n z := by
  have hc : 0<(J n).card := by unfold J;rw [Nat.card_Icc];omega
  have ht := Nat.totient_pos.mpr (show 0<n by omega)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold volume
  apply mul_pos (by positivity)
  apply prod_pos
  intro p hp
  obtain ⟨h,hnd⟩ := mem_filter.mp hp
  have hh := (mem_primesUpTo.mp h).1.two_le
  have h3 : 2<p := by
    by_contra! hl
    have eq : p=2 := by omega
    exact hnd (eq ▸ even_iff_two_dvd.mp he)
  have hR : (2:ℝ)<p := by exact_mod_cast h3
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hR)

-- A fixed logarithmic envelope is violated on arbitrarily late even targets.
theorem no_log_upper :
    ¬ ∃ T : ℕ, ∀ n ≥ T, Even n →
      ((reflected n (cutoff n)).card:ℝ)/volume n (cutoff n) ≤
        (exp eulerMascheroniConstant*omega23 3)^2+1/(200000*log (n:ℝ)) := by
  rintro ⟨T,hT⟩
  let E := exp eulerMascheroniConstant
  let w := omega23 3
  have he : 0<E := exp_pos _
  have he1 : 1≤E := Real.one_le_exp_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨D,hD,hprod⟩ := BuchstabSharpMertens.product_error
  have hnTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hYTop := hnTop.comp scale_top
  have facts := (scale_top.eventually BuchstabLocalDensity.density).and
    ((hYTop.eventually hprod).and ((scalar_gap w D w_bounds.1).and
    (growth.and ((scale_top.eventually_ge_atTop T).and (eventually_ge_atTop (10000:ℕ))))))
  obtain ⟨j,hloc,hM,hgap,hgrow,hyT,hj⟩ := facts.exists
  let m := j^2
  let v := m*q j
  let L := 9*v-3*q j
  let U := 9*v
  let t := (j:ℝ)⁻¹
  have hj20 : 20≤j := by omega
  obtain ⟨hz2,hzy,hq,hn,hz3,hratio,hqs⟩ := integer_data j hj20
  have hm10000 : 10000 ≤ m := hj.trans (Nat.le_self_pow (by decide) j)
  have hm1 : 1 ≤ m := by omega
  have hqR : 0<(q j:ℝ) := by exact_mod_cast hq
  have hjR : (10000:ℝ)≤j := by exact_mod_cast hj
  have hj0 : 0<(j:ℝ) := by linarith
  have ht : 0<t := inv_pos.mpr hj0
  have hYj := log_bounds j hj20
  have hY : 0<Y j := by linarith [hYj.1]
  have hy2 : 2≤y j := hz2.trans hzy
  have hyR : 0<(y j:ℝ) := by exact_mod_cast (show 0<y j by omega)
  have hv : 10000*q j≤v := Nat.mul_le_mul_right _ hm10000
  have hyq : y j≤q j := (Nat.le_self_pow (by decide) _).trans hqs
  have hNm : (y j:ℝ)^3=18*((j:ℝ)^2*(q j:ℝ)) := by exact_mod_cast hn
  have hdens : 0≤w/Y j+1/(1000*(Y j)^2) := by have hw := w_bounds.1; dsimp [w];positivity
  have hlocal (a b : ℕ) (hab : b=a+6*q j) (ha : (y j)^3≤4*a) (hb : 4*b≤3*(y j)^3) :
      6*(q j:ℝ)*(w/Y j+1/(1000*(Y j)^2))≤(rough (y j) a b).card := by
    have hab' : a≤b := by omega
    have hlen : b-a=6*q j := by omega
    have hd : (b:ℝ)-(a:ℝ)=6*(q j:ℝ) := by rw [hab];push_cast;ring
    have hwidth : 1000*(b-a)≤a := by
      change (y j)^3=18*v at hn
      rw [hlen];omega
    have hc : 3*(j:ℝ)^2 ≤ (Y j)^3 := by
      have hh := pow_le_pow_left₀ (show 0≤(j:ℝ)/2 by positivity) hYj.1 3
      nlinarith only [hh,mul_le_mul_of_nonneg_right hjR (sq_nonneg (j:ℝ))]
    have hwin : (y j:ℝ)^3≤((b:ℝ)-(a:ℝ))*(log (y j:ℝ))^3 := by
      rw [hd,hNm]
      change _ ≤ 6*(q j:ℝ)*(Y j)^3
      nlinarith only [mul_le_mul_of_nonneg_right hc hqR.le]
    have h := hloc a b hab' ha hb hwidth hwin
    rw [hd] at h
    exact h
  have hnum := slab_num m (q j) (y j) hm10000 hq hy2 hn _ hdens hlocal
  let S := ∑ k ∈ Ioc L U, ((reflected (2*k) (cutoff (2*k))).card:ℝ)
  let V := ∑ k ∈ Ioc L U, volume (2*k) (cutoff (2*k))
  change (6*(v:ℝ)-6*(q j:ℝ))*(6*(q j:ℝ))*(w/Y j+1/(1000*(Y j)^2))^2-(18*(v:ℝ))^2/(y j:ℝ)≤S at hnum
  have hvR : (v:ℝ)=(j:ℝ)^2*(q j:ℝ) := by dsimp [v,m];push_cast;rfl
  rw [hvR] at hnum
  have hw := w_bounds.1
  have hlow := BuchstabComparison.lower_bound (j:ℝ) _ _ _ _ _ (by linarith) hqR hgrow hY hYj.2
    (show 0≤w by dsimp [w];linarith) hnum
  have hden := slab_den m (q j) (y j) (z j) hm10000 hz2 hn hz3
  change V ≤ 2*(6*(v:ℝ)+1)*(primeProduct (z j))^2*(3*(q j:ℝ)+1/primeProduct (z j)) at hden
  rw [hvR] at hden
  have each (k : ℕ) (hk : k∈Ioc L U) : ((reflected (2*k) (cutoff (2*k))).card:ℝ) ≤
      E^2*(w^2+t/100000)*volume (2*k) (cutoff (2*k)) := by
    let n := 2*k
    have hlo := (mem_Ioc.mp hk).1
    change 9*v-3*q j<k at hlo
    have hny : y j≤n := by dsimp [n];omega
    have hn12 : 12≤n := by dsimp [n];omega
    have ne : Even n := ⟨k,by dsimp [n];omega⟩
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hs := hT n (hyT.trans hny) ne
    have hln := log_le_log hyR (Nat.cast_le.mpr hny)
    change Y j≤log (n:ℝ) at hln
    have hsave : 1/(200000*log (n:ℝ)) ≤ t/100000 := by
      have hnlog := hY.trans_le hln
      have hh := hYj.1.trans hln
      dsimp [t]
      field_simp
      linarith only [hh]
    have hpos := volume_pos n (cutoff n) hn12 ne
    have hE2 : 1≤E^2 := one_le_pow₀ he1
    have hrate : (E*w)^2+1/(200000*log (n:ℝ)) ≤ E^2*(w^2+t/100000) := by
      nlinarith only [hsave,mul_le_mul_of_nonneg_right hE2 (show 0≤t/100000 by positivity)]
    apply (div_le_iff₀ hpos).mp
    exact hs.trans hrate
  have hsum := sum_le_sum each
  rw [←mul_sum] at hsum
  change S ≤ E^2*(w^2+t/100000)*V at hsum
  have hmult : 0≤E^2*(w^2+t/100000) := by positivity
  have hraw := hsum.trans (mul_le_mul_of_nonneg_left hden hmult)
  have hzR : 0<(z j:ℝ) := by exact_mod_cast (show 0<z j by omega)
  have hZ := primeProduct_pos (z j)
  have hMZ : 1/primeProduct (z j) ≤ (z j:ℝ) := by
    apply (div_le_iff₀ hZ).mpr
    have hh := cutoff_ratio 1 (z j) (by omega)
    simpa [primeProduct,primesUpTo_eq_empty_of_le_one (le_refl 1)] using hh
  have hmy : j^2≤y j := by
    dsimp [y]
    have h := Nat.mul_le_mul_left (18*j^2) (Nat.one_le_pow j 2 (by decide))
    omega
  have hsmall : 1/primeProduct (z j) ≤ 3*(q j:ℝ)*t^2 := by
    apply hMZ.trans
    have hn : z j*j^2≤q j := (Nat.mul_le_mul hzy hmy).trans (by simpa [sq] using hqs)
    have hh : (z j:ℝ)*(j:ℝ)^2≤(q j:ℝ) := by exact_mod_cast hn
    dsimp [t]
    field_simp
    linarith only [hh,hqR]
  have hratioR : (j:ℝ)^2*(y j:ℝ) ≤ ((j:ℝ)^2+1)*(z j:ℝ) := by exact_mod_cast hratio
  have hyy : (y j:ℝ) ≤ (1+t^2)*(z j:ℝ) := by dsimp [t];field_simp;linarith only [hratioR]
  have hhM := cutoff_ratio (z j) (y j) hzy
  have hzz : primeProduct (z j) ≤ (1+t^2)*primeProduct (y j) := by
    apply (mul_le_mul_iff_right₀ hzR).mp
    nlinarith only [hhM,mul_le_mul_of_nonneg_right hyy (primeProduct_pos (y j)).le]
  have eqP : (Ioc 0 ⌊((y j):ℝ)⌋₊).filter Nat.Prime = primesUpTo (y j) := by
    rw [Nat.floor_natCast];ext p;simp only [mem_filter,mem_Ioc,mem_primesUpTo]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
  simp only [Function.comp_apply] at hM
  rw [eqP] at hM
  change |E*primeProduct (y j)*Y j-1| ≤ D/(Y j)^2 at hM
  have hYsq := pow_le_pow_left₀ (show 0≤(j:ℝ)/2 by positivity) hYj.1 2
  have hD' : D/(Y j)^2 ≤ 4*D*t^2 := by
    apply (div_le_div_of_nonneg_left hD.le (sq_pos_of_pos (half_pos hj0)) hYsq).trans_eq
    dsimp [t];field_simp;ring
  have hprodZ : E*primeProduct (z j)*Y j ≤ (1+t^2)*(1+4*D*t^2) := by
    have hu : E*primeProduct (y j)*Y j ≤ 1+4*D*t^2 := by linarith only [(abs_le.mp hM).2,hD']
    nlinarith only [mul_le_mul_of_nonneg_right hzz (mul_nonneg he.le hY.le),
      mul_le_mul_of_nonneg_left hu (show 0≤1+t^2 by positivity)]
  have hq1 : (1:ℝ)≤q j := by exact_mod_cast hq
  have hup := BuchstabComparison.upper_bound (j:ℝ) (q j:ℝ) (Y j) (primeProduct (z j)) E w D S
    (by linarith) hqR hY hZ he hD.le hsmall (by linarith only [hq1])
    hprodZ hraw
  exact (not_lt_of_ge (hlow.trans hup)) hgap

theorem no_rate :
    ¬ ∃ C δ : ℝ, 0<δ ∧ 0<C ∧ ∃ T : ℕ, ∀ n ≥ T, Even n →
      |((reflected n (cutoff n)).card:ℝ)/volume n (cutoff n) -
        (exp eulerMascheroniConstant*omega23 3)^2| ≤ C*(n:ℝ)^(-δ) := by
  rintro ⟨C,δ,hδ,hC,T,hT⟩
  apply no_log_upper
  have hpows := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop hδ).bound (show 0<(1:ℝ)/(200000*C) by positivity))
  obtain ⟨P,hP⟩ := eventually_atTop.mp hpows
  refine ⟨max 2 (max T P),?_⟩
  intro n hn he
  have hn1 : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hn0 := zero_lt_one.trans hn1
  have hl := log_pos hn1
  have hp := hP n (by omega)
  have hpow : log (n:ℝ) ≤ 1/(200000*C)*(n:ℝ)^δ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl.le,abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hp
  have hs : C*(n:ℝ)^(-δ) ≤ 1/(200000*log (n:ℝ)) := by
    have hr := rpow_pos_of_pos hn0 δ
    have h := (le_div_iff₀ (show 0<200000*C by positivity)).mp (by simpa [one_div,div_eq_mul_inv,mul_comm] using hpow :
      log (n:ℝ) ≤ (n:ℝ)^δ/(200000*C))
    rw [rpow_neg hn0.le]
    field_simp
    linarith only [h]
  linarith only [(abs_le.mp (hT n (by omega) he)).2,hs]

end
end BuchstabObstruction
end

theorem Conjectures.Cuts.Refute0ce3ec01c605bd20e252041d : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x8 ∧ (0 : ℝ) < x7 ∧ ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(↑(x4 x10 (x5 x10)) : ℝ) / x3 x10 (x5 x10) - x6| ≤ x7 * (↑x10 : ℝ) ^ (-x8)) := by
  classical
  intro hyp
  apply BuchstabObstruction.no_rate
  obtain ⟨C,δ,hδ,hC,T,hT⟩ := hyp
  refine ⟨C,δ,hδ,hC,T,?_⟩
  intro n hn he
  have h := hT n hn he
  have primes_eq (z : ℕ) : (Finset.Icc 2 z).filter Nat.Prime = ErdosStraus.PrimeEstimates.Mertens.primesUpTo z := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  simp only [BuchstabWindowPairs.reflected,BuchstabWindowVolume.volume,ChenBalanced.J,
    BuchstabSlab.cutoff,GoldbachBuchstabCorrection.omega23,show (3:ℝ)-1=2 by norm_num,
    primes_eq,mul_div_assoc] at h ⊢
  convert h using 1; congr!

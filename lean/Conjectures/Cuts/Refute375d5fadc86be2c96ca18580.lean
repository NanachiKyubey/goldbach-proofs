import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.ReflectedLowerTailDensity
import Conjectures.Goldbach.ChenG3SwitchedUpper

-- Average over 100 X < n ≤ 102 X. Triples of odd primes with u = r q
-- in the central interval inject into the exact representations counted by the task.
-- Chebyshev's prime number theorem is used separately for q and n-u.
-- The singular factor in the terminal volume is averaged by expanding its
-- Euler factors over subsets of odd primes and counting their multiples.
-- After multiplying by the square of log X, the respective lower and upper
-- bounds are 75/2 and 373/10 times X squared, on every sufficiently late interval.

namespace ChenBalanced
open Finset
noncomputable section
def J (n : ℕ) := Icc ((n+2)/3) (2*n/3)
def V (n : ℕ) : ℝ := ((J n).card:ℝ)*n.totient/n *
    ∏ p ∈ (Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1-2/(p:ℝ))
def m (p : ℕ) : ℝ := 1-1/(p:ℝ)
def localWeight (n p : ℕ) : ℝ := if p ∣ n then m p else 1-2/(p:ℝ)
def singularWeight (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
def roughSet (n : ℕ) := (J n).filter (fun u =>
    ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧ (n-u).Prime)
end
end ChenBalanced

open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens

namespace ChenNormalize
open ChenBalanced

noncomputable section

def cfac (p : ℕ) : ℝ := if 2<p then 1-1/((p:ℝ)-1)^2 else 1
def corr (n p : ℕ) : ℝ := if 2<p ∧ p∣n then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def large (n : ℕ) := n.primeFactors.filter (fun p => n.sqrt<p)
def remainder (n : ℕ) : ℝ := ∏ p ∈ large n, (1-2/(p:ℝ))
def truncatedC2 (z : ℕ) : ℝ := ∏ p ∈ primesUpTo z, cfac p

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

private theorem far_local (n p : ℕ) (hp : p∈large n) (hn : 4≤n) :
    m p = corr n p*(1-2/(p:ℝ)) := by
  obtain ⟨h,hg⟩ := mem_filter.mp hp
  have hz : 2≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have h2 : 2<p := by omega
  have hr : (2:ℝ)<p := by exact_mod_cast h2
  have hd := (Nat.mem_primeFactors.mp h).2.1
  have h0 : (p:ℝ)≠0 := by linarith
  have h1 : (p:ℝ)-2≠0 := by linarith
  simp [m,corr,h2,hd]
  field_simp

theorem volume_identity (n : ℕ) (hn : 4≤n) (he : Even n) :
    V n = (J n).card*2*(primeProduct n.sqrt)^2*truncatedC2 n.sqrt*
      singularWeight n*remainder n := by
  let P := primesUpTo n.sqrt
  let A := P.filter (fun p => p∣n)
  let B := P.filter (fun p => ¬p∣n)
  let E := large n
  have h0 : 0<n := by omega
  have hI : (Icc 2 n.sqrt).filter Nat.Prime = P := by
    ext p
    simp only [P,mem_filter,mem_Icc,mem_primesUpTo]
    exact ⟨fun h=>⟨h.2,h.1.2⟩, fun h=>⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  have hs : n.primeFactors.filter (fun p=>p≤n.sqrt)= A := by
    ext p
    simp only [A,P,mem_filter,mem_primesUpTo,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hh,hd,_⟩,hz⟩
      exact ⟨⟨hh,hz⟩,hd⟩
    · rintro ⟨⟨hh,hz⟩,hd⟩
      exact ⟨⟨hh,hd,by omega⟩,hz⟩
  have hf (f : ℕ → ℝ) : (∏ p ∈ n.primeFactors, f p) = (∏ p ∈ A,f p)*(∏ p ∈ E,f p) := by
    have hh := prod_filter_mul_prod_filter_not n.primeFactors (fun p=>p≤n.sqrt) f
    simpa only [hs,not_le,E,large] using hh.symm
  have ht : (n.totient:ℝ)/(n:ℝ) = (∏ p ∈ A, m p)*(∏ p ∈ E, m p) := by
    have h := congrArg (fun v:ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    rw [← hf]
    apply (div_eq_iff (by exact_mod_cast h0.ne')).2
    simpa [m,one_div,mul_comm] using h
  have hloc : (∏ p ∈ P,localWeight n p) = (∏ p ∈ A,m p)*(∏ p ∈ B,(1-2/(p:ℝ))) := by
    rw [←prod_filter_mul_prod_filter_not P (fun p=>p∣n) (localWeight n)]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
  have hP : (∏ p ∈ P,localWeight n p) = 2*(primeProduct n.sqrt)^2*truncatedC2 n.sqrt*(∏ p ∈ P,corr n p) := by
    have h2 : 2∈P := mem_primesUpTo.mpr ⟨Nat.prime_two,Nat.le_sqrt'.mpr (by omega)⟩
    have hsingle : (∏ p ∈ P, if p=2 then (2:ℝ) else 1) = 2 := by simp [h2]
    rw [prod_congr rfl (fun p hp => split_local n p he (mem_primesUpTo.mp hp).1),
      prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,hsingle,prod_pow]
    rfl
  have hE : (∏ p ∈ E,m p) = (∏ p ∈ E,corr n p)*remainder n := by
    rw [prod_congr rfl (fun p hp => far_local n p hp hn),prod_mul_distrib]; rfl
  have hcorr1 : (∏ p ∈ P,corr n p) = ∏ p ∈ A,corr n p := by
    apply (prod_subset (filter_subset _ _) ?_).symm
    intro p hp hA
    have hd : ¬p∣n := fun hd => hA (mem_filter.mpr ⟨hp,hd⟩)
    simp [corr,hd]
  have hcorr2 : (∏ p ∈ n.primeFactors,corr n p) = singularWeight n := by
    unfold singularWeight
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hR : (2:ℝ)<p → (p:ℝ)-2≠0 := by intro h; linarith
    by_cases h : 2<p
    · simp [corr,h,hd]
      field_simp [hR (by exact_mod_cast h)]
      ring
    · simp [corr,h]
  calc
    V n = (J n).card*((n.totient:ℝ)/n)*(∏ p ∈ B, (1-2/(p:ℝ))) := by
      unfold V; rw [hI]; dsimp only [B]; ring
    _ = (J n).card*(∏ p ∈ P,localWeight n p)*(∏ p ∈ E,m p) := by rw [ht,hloc]; ring
    _ = _ := by rw [hP,hE,hcorr1,←hcorr2,hf]; ring

private theorem large_card (n : ℕ) (h0 : 0<n) : (large n).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  by_contra hne
  obtain ⟨hpf,hp'⟩ := mem_filter.mp hp
  obtain ⟨hqf,hq'⟩ := mem_filter.mp hq
  have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpf)
    (Nat.prime_of_mem_primeFactors hqf)).mpr hne
  have hd := hcop.mul_dvd_of_dvd_of_dvd (Nat.mem_primeFactors.mp hpf).2.1 (Nat.mem_primeFactors.mp hqf).2.1
  have hprod := Nat.le_of_dvd h0 hd
  have hs := Nat.mul_le_mul (show n.sqrt+1≤p by omega) (show n.sqrt+1≤q by omega)
  have hlt := Nat.lt_succ_sqrt' n
  nlinarith

theorem large_remainder_bounds (n : ℕ) (hn : 4≤n) :
    1 - 2/(n.sqrt:ℝ) ≤ remainder n ∧ remainder n ≤ 1 := by
  have h := large_card n (by omega)
  have hz : 2≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
  rcases (show (large n).card=0 ∨ (large n).card=1 by omega) with h0|h1
  · have h0 := card_eq_zero.mp h0
    simp [remainder,h0,show (0:ℝ) ≤ 2/(n.sqrt:ℝ) by positivity]
  · obtain ⟨p,hp⟩ := card_eq_one.mp h1
    have hmem : p ∈ large n := hp ▸ mem_singleton_self _
    have hzp := (mem_filter.mp hmem).2
    have hdiv : (2:ℝ)/(p:ℝ) ≤ 2/(n.sqrt:ℝ) := div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast (show 0<n.sqrt by omega)) (by exact_mod_cast hzp.le)
    rw [remainder,hp,prod_singleton]
    exact ⟨by linarith,sub_le_self _ (by positivity)⟩

def twinConstant : ℝ := ∏' p : Nat.Primes, ChenG3SwitchedUpper.c2Factor p
def chenScale (n : ℕ) : ℝ := twinConstant*singularWeight n*(n:ℝ)/(log (n:ℝ))^2

theorem c2_limit : Tendsto truncatedC2 atTop (𝓝 twinConstant) := by
  classical
  let S (z : ℕ) : Finset Nat.Primes := (range (z+1)).subtype Nat.Prime
  have mem (z : ℕ) (p : Nat.Primes) : p ∈ S z ↔ (p:ℕ) ≤ z := by
    change p ∈ (range (z+1)).subtype Nat.Prime ↔ p.val ≤ z
    exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
  have hco : Tendsto S atTop atTop := Filter.tendsto_atTop_finset_of_monotone
    (fun _ _ h p hp => (mem _ _).mpr (((mem _ _).mp hp).trans h)) (fun p => ⟨p.val,(mem _ _).mpr le_rfl⟩)
  have h := (show Tendsto (fun F : Finset Nat.Primes => ∏ p ∈ F, ChenG3SwitchedUpper.c2Factor p)
    atTop (𝓝 twinConstant) from ChenG3SwitchedUpper.c2Factor_multipliable.hasProd).comp hco
  refine h.congr ?_
  intro z
  change (∏ p ∈ S z, ChenG3SwitchedUpper.c2Factor p) = ∏ p ∈ primesUpTo z, cfac p
  exact prod_bij (fun (p : Nat.Primes) _ => p.val)
    (fun p hp => mem_primesUpTo.mpr ⟨p.property,(mem _ _).mp hp⟩)
    (fun p _ q _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p,(mem_primesUpTo.mp hp).1⟩,(mem _ _).mpr (mem_primesUpTo.mp hp).2,rfl⟩)
    (fun _ _ => rfl)

private theorem sqrt_nat_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro k
  exact (eventually_ge_atTop (k^2)).mono fun _ hn => Nat.le_sqrt'.mpr hn

theorem mertens_limit :
    Tendsto (fun n : ℕ => primeProduct n.sqrt*log (n:ℝ)) atTop
      (𝓝 (2*exp (-Real.eulerMascheroniConstant))) := by
  have ho := GoldbachReflectedMertens.scaled_limit GoldbachReflectedMertens.all_prime_mertens
    (K:=1) (by norm_num)
  have h := ho.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  change log (√(n:ℝ))*GoldbachReflectedMertens.oddPrimeProduct ⌊1*√(n:ℝ)⌋₊ = _
  rw [one_mul,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  let P := primesUpTo n.sqrt
  have h2 : 2∈P := mem_primesUpTo.mpr ⟨Nat.prime_two,Nat.le_sqrt'.mpr (by omega)⟩
  have hprod := mul_prod_erase P (fun p => 1-1/(p:ℝ)) h2
  change (1-1/(2:ℝ))*GoldbachReflectedMertens.oddPrimeProduct n.sqrt = primeProduct n.sqrt at hprod
  have hlog : 2*log (√(n:ℝ)) = log (n:ℝ) := by
    calc _ = log ((√(n:ℝ))^2) := by rw [log_pow]; norm_num
         _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _)]
  rw [←hlog,←hprod]
  ring

private theorem central_limit :
    Tendsto (fun n : ℕ => ((J n).card:ℝ)/(n:ℝ)) atTop (𝓝 (1/3:ℝ)) := by
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have low := (tendsto_const_nhds (x:=(1/3:ℝ))).sub hz
  have high := (tendsto_const_nhds (x:=(1/3:ℝ))).add hz
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h : n ≤ 3*(J n).card+3 := by unfold J;rw [Nat.card_Icc];omega
    have hh : (n:ℝ) ≤ 3*((J n).card:ℝ)+3 := by exact_mod_cast h
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    change 1/3-1/(n:ℝ) ≤ _
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h : 3*(J n).card ≤ n+3 := by unfold J;rw [Nat.card_Icc];omega
    have hh : 3*((J n).card:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast h
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    change _ ≤ 1/3+1/(n:ℝ)
    field_simp
    linarith

private theorem remainder_limit : Tendsto remainder atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => (2:ℝ)/(n.sqrt:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sqrt_nat_top)
  have hlow := (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  rw [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((eventually_ge_atTop (4:ℕ)).mono fun n hn => (large_remainder_bounds n hn).1)
    ((eventually_ge_atTop (4:ℕ)).mono fun n hn => (large_remainder_bounds n hn).2)

-- The limit is along every even target. Divisors above sqrt(n) make a
-- uniformly vanishing correction, including for highly composite targets.
theorem even_normalization :
    Tendsto (fun k : ℕ => V (2*k)/chenScale (2*k)) atTop
      (𝓝 ((8/3:ℝ)*exp (-2*Real.eulerMascheroniConstant))) := by
  have hc2 : 0<twinConstant := ChenG3SwitchedUpper.c2_pos
  have hc := (c2_limit.comp sqrt_nat_top).div_const twinConstant
  rw [div_self hc2.ne'] at hc
  have h := (((central_limit.const_mul 2).mul (mertens_limit.pow 2)).mul hc).mul remainder_limit
  have hdouble : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun k hk => by omega)
  have hval : 2*(1/3:ℝ)*(2*exp (-Real.eulerMascheroniConstant))^2*1*1 =
      (8/3:ℝ)*exp (-2*Real.eulerMascheroniConstant) := by
    rw [show -2*Real.eulerMascheroniConstant = (-Real.eulerMascheroniConstant)+(-Real.eulerMascheroniConstant) by ring,exp_add]
    ring
  rw [hval] at h
  refine (h.comp hdouble).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  let n := 2*k
  have hn : 4≤n := by dsimp [n];omega
  have he : Even n := ⟨k,by dsimp [n];omega⟩
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlg : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have hs : 0<singularWeight n := by
    apply prod_pos
    intro p hp
    have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  change 2*((J n).card/(n:ℝ))*(primeProduct n.sqrt*log (n:ℝ))^2*
      (truncatedC2 n.sqrt/twinConstant)*remainder n = V n/chenScale n
  rw [volume_identity n hn he]
  unfold chenScale
  field_simp


end
end ChenNormalize

open Finset Filter Topology Real
open ErdosStraus.PrimeEstimates.Mertens

namespace ChenMean
noncomputable section

-- All prime intervals have a strict left endpoint and a closed right endpoint.
def primesBetween (a b : ℝ) : Finset ℕ := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊

theorem mem_primesBetween {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (p : ℕ) :
    p ∈ primesBetween a b ↔ p.Prime ∧ a<(p:ℝ) ∧ (p:ℝ)≤b := by
  change p ∈ (Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff ha,Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨h₁,hp⟩,h₂⟩
    exact ⟨hp,lt_of_not_ge (fun h => h₂ ⟨h,hp⟩),h₁⟩
  · rintro ⟨hp,h₁,h₂⟩
    exact ⟨⟨h₂,hp⟩,fun h => (not_le_of_gt h₁) h.1⟩

theorem theta_interval (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    Chebyshev.theta b-Chebyshev.theta a ≤ ((primesBetween a b).card:ℝ)*log b := by
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  have hsub := Nat.primesLE_mono (Nat.floor_mono hab)
  have hid := Finset.sum_sdiff (f:=fun p : ℕ => log (p:ℝ)) hsub
  change (∑ p ∈ primesBetween a b, log (p:ℝ))+_ = _ at hid
  rw [←hid,add_sub_cancel_right]
  have h := Finset.sum_le_sum (s:=primesBetween a b) (fun p hp =>
    log_le_log (Nat.cast_pos.mpr ((mem_primesBetween ha (ha.trans hab) p).mp hp).1.pos)
      ((mem_primesBetween ha (ha.trans hab) p).mp hp).2.2)
  simpa using h

theorem theta_control : ∃ T : ℝ, 1≤T ∧ ∀ y ≥ T,
    (1-1/100000:ℝ)*y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ (1+1/100000:ℝ)*y := by
  have h := Chebyshev.tendsto_theta_div_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.eventually_const_lt (by norm_num : (1-1/100000:ℝ)<1)).and
    (h.eventually_lt_const (by norm_num : (1:ℝ)<1+1/100000)))
  refine ⟨max 1 T,le_max_left ..,?_⟩
  intro y hy
  have hp : 0<y := lt_of_lt_of_le (by norm_num) ((le_max_left ..).trans hy)
  obtain ⟨hl,hh⟩ := hT y ((le_max_right ..).trans hy)
  exact ⟨((lt_div_iff₀ hp).mp hl).le,((div_lt_iff₀ hp).mp hh).le⟩

def rLo : ℝ := 167/500
def rHi : ℝ := 499/1000
def factors (x : ℝ) := primesBetween (x^rLo) (x^rHi)

theorem reciprocal_mass :
    ∀ᶠ x : ℝ in atTop, (2/5:ℝ) ≤ ∑ r ∈ factors x, 1/(r:ℝ) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hl : 0<rLo := by norm_num [rLo]
  have hh : 0<rHi := by norm_num [rHi]
  have hmain : (401/1000:ℝ)<log (rHi/rLo) := by
    have eq : rHi/rLo = (3/2:ℝ)/(501/499:ℝ) := by norm_num [rHi,rLo]
    rw [eq,log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num)]
    linarith [log_three_gt_d9,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<501/499)]
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hl).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (10000*C)] with x hx hlarge hlog
  let A := x^rLo
  let B := x^rHi
  have hab : A≤B := rpow_le_rpow_of_exponent_le hx.le (by norm_num [rLo,rHi])
  have hp : 0<x := by linarith
  have hL := log_pos hx
  have la : log A=rLo*log x := log_rpow hp _
  have lb : log B=rHi*log x := log_rpow hp _
  have lap : 0<log A := by rw [la];positivity
  have lbp : 0<log B := by rw [lb];positivity
  have hratio : log (log B)-log (log A) = log (rHi/rLo) := by
    rw [← log_div lbp.ne' lap.ne',lb,la]
    congr 1
    field_simp
  have hlow := (abs_le.mp (hM B (hlarge.trans hab))).1
  have hhigh := (abs_le.mp (hM A hlarge)).2
  have errA : C/log A≤1/2000 := by
    apply (div_le_iff₀ lap).mpr
    rw [la]
    dsimp [rLo]
    linarith
  have errB : C/log B≤1/2000 := by
    apply (div_le_iff₀ lbp).mpr
    rw [lb]
    dsimp [rHi]
    linarith
  have eqP (j : ℕ) : Nat.primesLE j = primesUpTo j := by
    ext p
    simp only [Nat.mem_primesLE,mem_primesUpTo,and_comm]
  have sub : primesUpTo ⌊A⌋₊ ⊆ primesUpTo ⌊B⌋₊ := by
    rw [←eqP,←eqP]
    exact Nat.primesLE_mono (Nat.floor_mono hab)
  have hsum : (∑ r ∈ factors x, 1/(r:ℝ)) + primeReciprocalSum ⌊A⌋₊ = primeReciprocalSum ⌊B⌋₊ := by
    dsimp only [factors,primesBetween]
    simp only [eqP]
    exact Finset.sum_sdiff sub
  linarith only [hmain,hratio,hlow,hhigh,errA,errB,hsum]

-- The conservative upper bound is strong enough to distinguish the two frozen budgets.
theorem terminal_constant_lt : (8/3:ℝ)*exp (-2*Real.eulerMascheroniConstant)<9/10 := by
  have hg := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have h31 : (11/20:ℝ)<Real.eulerMascheroniSeq 31 := by
    rw [Real.eulerMascheroniSeq]
    norm_num only [Nat.cast_ofNat]
    rw [show (32:ℝ)=2^5 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hl : (80/27:ℝ)<exp (11/10) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  have hx := exp_lt_exp.mpr (show (11/10:ℝ)<2*Real.eulerMascheroniConstant by linarith)
  rw [show -2*Real.eulerMascheroniConstant = -(2*Real.eulerMascheroniConstant) by ring,exp_neg]
  have h := hl.trans hx
  rw [←one_div,mul_one_div,div_lt_iff₀ (exp_pos _)]
  linarith

end
end ChenMean

open Finset Filter Topology Real
open ChenBalanced ChenMean

namespace ChenMean
noncomputable section

def cofactors (x : ℕ) (r : ℕ) := primesBetween (34*(x:ℝ)/r) (66*(x:ℝ)/r)
def complements (x u : ℕ) := primesBetween (100*(x:ℝ)-u) (102*(x:ℝ)-u)

-- At this scale every chosen product stays in the central interval for every
-- permissible complement. Both prime estimates are uniform over their coefficients.
theorem window_data :
    ∀ᶠ x : ℕ in atTop, 2≤x ∧
    (∀ r ∈ factors (x:ℝ), r.Prime ∧ 102*x<r^3 ∧ r^2≤x ∧ 2<r ∧
      (477/10:ℝ)*(x:ℝ)/r ≤ ((cofactors x r).card:ℝ)*log (x:ℝ)) ∧
    (∀ u : ℕ, 34*x≤u → u≤66*x →
      (197/100:ℝ)*(x:ℝ) ≤ ((complements x u).card:ℝ)*log (x:ℝ)) := by
  obtain ⟨T,hT1,hT⟩ := theta_control
  have hX := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlg := Real.tendsto_log_atTop.comp hX
  have hcu := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/500)).comp hX
  have hs := Real.tendsto_sqrt_atTop.comp hX
  filter_upwards [eventually_ge_atTop (10:ℕ),hX.eventually_ge_atTop T,
    hlg.eventually_ge_atTop (300*log 102),hcu.eventually_ge_atTop 102,
    hs.eventually_ge_atTop T] with x hx hXT hL hpow hsT
  have hxR : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hx0 : (0:ℝ)<x := by linarith
  have hl := log_pos hxR
  change 300*log 102 ≤ log (x:ℝ) at hL
  change 102 ≤ (x:ℝ)^(1/500:ℝ) at hpow
  change T≤√(x:ℝ) at hsT
  refine ⟨by omega,?_,?_⟩
  · intro r hr
    obtain ⟨hrp,hlo,hhi⟩ := (mem_primesBetween (rpow_nonneg hx0.le _) (rpow_nonneg hx0.le _) r).mp hr
    have hr0 : (0:ℝ)<r := by exact_mod_cast hrp.pos
    have cube : 102*(x:ℝ)<(r:ℝ)^3 := by
      calc
        _ ≤ (x:ℝ)^(1/500:ℝ)*(x:ℝ) := mul_le_mul_of_nonneg_right hpow hx0.le
        _ = ((x:ℝ)^rLo)^3 := by
          rw [←rpow_natCast,←rpow_mul hx0.le,show rLo*(3:ℕ) = 1/500+1 by norm_num [rLo],
              rpow_add hx0,rpow_one]
        _ < _ := pow_lt_pow_left₀ hlo (rpow_nonneg hx0.le _) (by decide)
    have cubeN : 102*x < r^3 := by exact_mod_cast cube
    have low : 2<r := by
      by_contra! h
      have := Nat.pow_le_pow_left h 3
      omega
    have hrs : (r:ℝ) ≤ √(x:ℝ) := hhi.trans
      ((rpow_le_rpow_of_exponent_le hxR.le (by norm_num [rHi] : rHi≤1/2)).trans_eq (sqrt_eq_rpow _).symm)
    have hsq : r^2≤x := by
      exact_mod_cast (pow_le_pow_left₀ hr0.le hrs 2).trans_eq (sq_sqrt hx0.le)
    let y := (x:ℝ)/(r:ℝ)
    have hy : 0<y := div_pos hx0 hr0
    have hys : √(x:ℝ)≤y := by
      apply (le_div_iff₀ hr0).mpr
      exact (mul_le_mul_of_nonneg_left hrs (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
    have hA : T≤34*y := by linarith [hsT.trans hys]
    have hB : T≤66*y := by linarith
    have main := theta_interval (34*y) (66*y) (by positivity) (by linarith)
    have hu := (hT _ hA).2
    have hd := (hT _ hB).1
    have logCap : log (66*y) ≤ (67/100:ℝ)*log x := by
      have hrlog : rLo*log x ≤ log r := (log_rpow hx0 rLo).symm.le.trans
        (log_le_log (rpow_pos_of_pos hx0 _) hlo.le)
      rw [log_mul (by norm_num) hy.ne',show log y=log x-log r from log_div hx0.ne' hr0.ne']
      have hc := log_le_log (by norm_num : (0:ℝ)<66) (by norm_num : (66:ℝ)≤102)
      dsimp [rLo] at hrlog
      linarith
    have eq : primesBetween (34*y) (66*y) = cofactors x r := by
      unfold cofactors
      congr 1 <;> dsimp [y] <;> ring
    rw [eq] at main
    have hh := mul_le_mul_of_nonneg_left logCap (Nat.cast_nonneg (cofactors x r).card)
    refine ⟨hrp,cubeN,hsq,low,?_⟩
    rw [mul_div_assoc]
    change (477/10:ℝ)*y ≤ _
    nlinarith only [main,hh,hu,hd,hy]
  · intro u hul huh
    have hulR : 34*(x:ℝ)≤u := by exact_mod_cast hul
    have huhR : (u:ℝ)≤66*x := by exact_mod_cast huh
    let A := 100*(x:ℝ)-(u:ℝ)
    let B := 102*(x:ℝ)-(u:ℝ)
    have hA : T≤A := by dsimp [A]; linarith
    have hB : A≤B := by dsimp [A,B]; linarith
    have hA0 : 0≤A := by linarith
    have main := theta_interval A B hA0 hB
    have hu := (hT A hA).2
    have hd := (hT B (hA.trans hB)).1
    have logCap : log B ≤ (101/100:ℝ)*log x := by
      have h := log_le_log (show 0<B by linarith) (show B≤102*(x:ℝ) by exact sub_le_self _ (Nat.cast_nonneg _))
      rw [log_mul (by norm_num) hx0.ne'] at h
      linarith [log_pos (by norm_num : (1:ℝ)<102)]
    change _ ≤ ((complements x u).card:ℝ)*log B at main
    have hh := mul_le_mul_of_nonneg_left logCap (Nat.cast_nonneg (complements x u).card)
    dsimp [A,B] at hu hd main
    nlinarith only [main,hh,hu,hd,hulR,huhR,hx0]

end
end ChenMean

open Finset Filter Topology Real
open ChenBalanced

namespace ChenMean
noncomputable section

-- This is the exact prime-complement filter from the frozen two-fifths task.
def counted (n : ℕ) := (roughSet n).filter fun u =>
  ⌊(n:ℝ)^(3/8:ℝ)⌋₊ < (n-u).minFac

def triples (x : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (factors (x:ℝ)).sigma fun r => (cofactors x r).sigma fun q => complements x (r*q)

private theorem factor_bounds {x r q : ℕ} (hx : 0<x) (hr : r.Prime) (hrx : r^2≤x)
    (hq : q∈cofactors x r) : q.Prime ∧ 34*x<r*q ∧ r*q≤66*x ∧ r<q := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr.pos
  obtain ⟨hqp,hlo,hhi⟩ := (mem_primesBetween (by positivity) (by positivity) q).mp hq
  have h₁ := (div_lt_iff₀ hr0).mp hlo
  have h₂ := (le_div_iff₀ hr0).mp hhi
  have h1 : 34*x < r*q := by simpa [mul_comm] using (show 34*x<q*r by exact_mod_cast h₁)
  have h2 : r*q ≤ 66*x := by simpa [mul_comm] using (show q*r≤66*x by exact_mod_cast h₂)
  refine ⟨hqp,h1,h2,?_⟩
  by_contra! h
  have hh := Nat.mul_le_mul_left r h
  rw [←sq] at hh
  omega

private theorem least_factor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hrq : r<q) :
    (r*q).minFac = r := by
  have hm := Nat.minFac_prime (show r*q≠1 by have := hr.two_le;have := hq.two_le;nlinarith)
  have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (r*q)) with hd|hd
  · exact (Nat.prime_dvd_prime_iff_eq hm hr).mp hd
  · have := (Nat.prime_dvd_prime_iff_eq hm hq).mp hd
    omega

private theorem triple_data {x r q p : ℕ} (hx : 2≤x)
    (hr : r.Prime) (hr3 : 102*x<r^3) (hrx : r^2≤x) (hr2 : 2<r)
    (hq : q∈cofactors x r) (hp : p∈complements x (r*q)) :
    let n := p+r*q
    n = 2*(n/2) ∧ n/2∈Ioc (50*x) (51*x) ∧ r*q∈counted n ∧ (r*q).minFac=r := by
  obtain ⟨hqp,hlo,hhi,hrq⟩ := factor_bounds (by omega) hr hrx hq
  have hhiR : ((r*q:ℕ):ℝ)≤66*(x:ℝ) := by exact_mod_cast hhi
  have hx0 : (0:ℝ)≤x := Nat.cast_nonneg _
  obtain ⟨hpp,hp₁,hp₂⟩ := (mem_primesBetween (show 0≤100*(x:ℝ)-(r*q:ℕ) by linarith)
    (show 0≤102*(x:ℝ)-(r*q:ℕ) by linarith) p).mp hp
  let n := p+r*q
  have nlo : 100*x<n := by
    exact_mod_cast (show 100*(x:ℝ)<(p:ℝ)+(r*q:ℕ) by linarith)
  have nhi : n≤102*x := by
    exact_mod_cast (show (p:ℝ)+(r*q:ℕ)≤102*(x:ℝ) by linarith)
  have hp2 : 2<p := by dsimp [n] at nlo;omega
  have oddp {a : ℕ} (ha : a.Prime) (hh : 2<a) : Odd a :=
    ha.eq_two_or_odd'.resolve_left (by omega)
  have he : Even n := (oddp hpp hp2).add_odd ((oddp hr hr2).mul (oddp hqp (hr2.trans hrq)))
  have hn := even_iff_two_dvd.mp he
  have heq : n = 2*(n/2) := (Nat.mul_div_cancel' hn).symm
  have hmin := least_factor hr hqp hrq
  have hnr : (n:ℝ)^(1/3:ℝ)<(r:ℝ) := by
    by_contra! h
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg r) h 3
    have hcube : ((n:ℝ)^(1/3:ℝ))^(3:ℕ) = n := by
      rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg n)]; norm_num
    rw [hcube] at hh
    have hc : (n:ℝ)<(r:ℝ)^3 := by exact_mod_cast (nhi.trans_lt hr3)
    linarith
  have hcom : n-r*q=p := by dsimp [n];omega
  have hs : (n:ℝ)^(3/8:ℝ)<(p:ℝ) := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    have hsq : n<p^2 := by dsimp [n] at nlo nhi ⊢; nlinarith only [hhi,nlo,hp2,hx]
    have hsr : √(n:ℝ)<p := (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hsq)
    exact (rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/8:ℝ)≤1/2)).trans_lt ((sqrt_eq_rpow _).symm ▸ hsr)
  refine ⟨heq,mem_Ioc.mpr ⟨by omega,by omega⟩,?_,hmin⟩
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_,?_,?_⟩,?_⟩
  · rw [hmin]
    exact (Nat.floor_lt (rpow_nonneg (Nat.cast_nonneg n) _)).mpr hnr
  · simpa only [hmin] using hr
  · simpa only [hmin,Nat.mul_div_cancel_left _ hr.pos] using hqp
  · simpa using hpp
  · change ⌊(n:ℝ)^(3/8:ℝ)⌋₊ < (n-r*q).minFac
    rw [hcom,hpp.minFac_eq]
    exact (Nat.floor_lt (rpow_nonneg (Nat.cast_nonneg n) _)).mpr hs

theorem triple_count (x : ℕ) (hx : 2≤x)
    (hR : ∀ r∈factors (x:ℝ), r.Prime ∧ 102*x<r^3 ∧ r^2≤x ∧ 2<r) :
    (triples x).card ≤ ∑ k ∈ Ioc (50*x) (51*x), (counted (2*k)).card := by
  classical
  let D := (Ioc (50*x) (51*x)).sigma fun k => counted (2*k)
  let f (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨(t.2.2+t.1*t.2.1)/2,t.1*t.2.1⟩
  have data {r q p : ℕ} (h : (⟨r,⟨q,p⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ triples x) := by
    obtain ⟨h₁,hrest⟩ := mem_sigma.mp h
    obtain ⟨h₂,h₃⟩ := mem_sigma.mp hrest
    obtain ⟨hrp,hr3,hrx,hr2⟩ := hR r h₁
    exact triple_data hx hrp hr3 hrx hr2 h₂ h₃
  have maps : Set.MapsTo f (triples x : Set _) (D : Set _) := by
    rintro ⟨r,q,p⟩ hw
    obtain ⟨hn,hk,hu,_⟩ := data hw
    apply mem_sigma.mpr
    refine ⟨hk,?_⟩
    change r*q ∈ counted (2*((p+r*q)/2))
    rwa [←hn]
  have inj : (triples x : Set _).InjOn f := by
    rintro ⟨r,q,p⟩ h ⟨s,w,l⟩ h' eq
    obtain ⟨hna,_,_,hm⟩ := data h
    obtain ⟨hnb,_,_,hm'⟩ := data h'
    have ueq : r*q=s*w := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    have keq : (p+r*q)/2=(l+s*w)/2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) eq
    have rr : r=s := hm.symm.trans ((congrArg Nat.minFac ueq).trans hm')
    subst s
    have hpos := (hR r (mem_sigma.mp h).1).1.pos
    have qq := Nat.eq_of_mul_eq_mul_left hpos ueq
    subst w
    change p+r*q = 2*((p+r*q)/2) at hna
    change l+r*q = 2*((l+r*q)/2) at hnb
    have : p=l := by omega
    subst l
    rfl
  simpa only [D,card_sigma] using card_le_card_of_injOn f maps inj

theorem numerator_lower : ∀ᶠ x : ℕ in atTop,
    (75/2:ℝ)*(x:ℝ)^2 ≤ (∑ k ∈ Ioc (50*x) (51*x), ((counted (2*k)).card:ℝ))*(log (x:ℝ))^2 := by
  filter_upwards [window_data,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually reciprocal_mass] with x hw hmass
  obtain ⟨hx,hR,hP⟩ := hw
  have hX : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hL : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have finite := triple_count x hx (fun r hr => ⟨(hR r hr).1,(hR r hr).2.1,(hR r hr).2.2.1,(hR r hr).2.2.2.1⟩)
  have hc : ((triples x).card:ℝ) ≤ ∑ k ∈ Ioc (50*x) (51*x), ((counted (2*k)).card:ℝ) := by exact_mod_cast finite
  let R := factors (x:ℝ)
  have count_eq : ((triples x).card:ℝ) =
      ∑ r ∈ R, ∑ q ∈ cofactors x r, ((complements x (r*q)).card:ℝ) := by
    simp [triples,R,card_sigma]
  have one (r : ℕ) (hr : r∈R) :
      (197/100:ℝ)*(477/10)*(x:ℝ)^2*(1/(r:ℝ)) ≤
      (∑ q ∈ cofactors x r, ((complements x (r*q)).card:ℝ))*(log (x:ℝ))^2 := by
    obtain ⟨hp,_,hsq,_,hcq⟩ := hR r hr
    have h := Finset.sum_le_sum (s:=cofactors x r) (fun q hq => hP (r*q)
      (factor_bounds (by omega) hp hsq hq).2.1.le (factor_bounds (by omega) hp hsq hq).2.2.1)
    rw [sum_const,nsmul_eq_mul,←sum_mul] at h
    have hh := mul_le_mul_of_nonneg_right h hL.le
    have hh' := mul_le_mul_of_nonneg_left hcq (show 0≤(197/100:ℝ)*(x:ℝ) by positivity)
    calc
      _ = ((197/100:ℝ)*(x:ℝ))*((477/10:ℝ)*(x:ℝ)/r) := by ring
      _ ≤ _ := hh'
      _ = (((cofactors x r).card:ℝ)*((197/100:ℝ)*(x:ℝ)))*log (x:ℝ) := by ring
      _ ≤ (∑ q ∈ cofactors x r, ((complements x (r*q)).card:ℝ))*(log (x:ℝ))^2 := by
        convert hh using 1; ring
  have hsum := Finset.sum_le_sum (s:=R) one
  rw [←mul_sum,←sum_mul,←count_eq] at hsum
  have hm := mul_le_mul_of_nonneg_left hmass (show 0≤(197/100:ℝ)*(477/10)*(x:ℝ)^2 by positivity)
  change _ ≤ (197/100:ℝ)*(477/10)*(x:ℝ)^2*(∑ r ∈ R, 1/(r:ℝ)) at hm
  have hbound := hm.trans (hsum.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
  nlinarith only [hbound,sq_nonneg (x:ℝ)]

end
end ChenMean

open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens
open ChenBalanced ChenNormalize

namespace ChenSingularMean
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

theorem expansion (Z k : ℕ) (hk : 0<k) (hZ : 2*k≤Z) :
    singularWeight (2*k) = ∑ t ∈ (oddPool Z).powerset, if denom t ∣ k then weight t else 0 := by
  classical
  have eqS : (2*k).primeFactors.filter (2 < ·) = (oddPool Z).filter (· ∣ k) := by
    ext p
    constructor
    · intro h
      obtain ⟨hpf,h₂⟩ := mem_filter.mp h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
      have hk2 := Nat.pos_of_mem_primeFactors hpf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp,(Nat.le_of_dvd (by omega) hd).trans hZ⟩,h₂⟩,
        (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) h₂)⟩
    · intro h
      obtain ⟨ho,hd⟩ := mem_filter.mp h
      obtain ⟨hp,h₂,_⟩ := data_odd ho
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hd 2,by positivity⟩,h₂⟩
  unfold singularWeight
  rw [eqS,Finset.prod_filter]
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

theorem average_raw (L H Z : ℕ) (hZ : 2*(L+H)≤Z) :
    (∑ k ∈ Ioc L (L+H),singularWeight (2*k)) ≤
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
      sum_congr rfl (fun k hk => expansion Z k (by have := (mem_Ioc.mp hk).1; omega)
        (by have := (mem_Ioc.mp hk).2;omega))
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

theorem finite_mean (L H Z : ℕ) (hZ : 2*(L+H)≤Z) :
    truncatedC2 Z*(∑ k ∈ Ioc L (L+H),singularWeight (2*k)) ≤ (H:ℝ)+1/primeProduct Z := by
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
  have hbd := mul_le_mul_of_nonneg_left (average_raw L H Z hZ) hpos
  change _ ≤ truncatedC2 Z*((H:ℝ)*_+_) at hbd
  rw [mul_add,mul_left_comm,hmain,mul_one] at hbd
  exact hbd.trans (add_le_add_right ((le_div_iff₀ (primeProduct_pos Z)).mpr hcorr) _)

end
end ChenSingularMean

open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens
open ChenBalanced ChenNormalize ChenSingularMean

namespace ChenMean
noncomputable section

private theorem to102 : Tendsto (fun x : ℕ => 102*x) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  exact (eventually_ge_atTop m).mono fun x hx => by omega

private theorem inverse_small :
    ∀ᶠ x : ℕ in atTop, 1/primeProduct (102*x) ≤ (x:ℝ)/1000 := by
  let c := exp (-Real.eulerMascheroniConstant)
  have cp : 0<c := exp_pos _
  have hpow : Tendsto (fun x : ℕ => (102*x)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [to102.eventually_ge_atTop m] with x hx
    exact hx.trans (Nat.le_self_pow (by decide) _)
  have hl := (mertens_limit.comp hpow).eventually_const_lt (show c<2*exp (-Real.eulerMascheroniConstant) by dsimp [c];linarith)
  have log0 : Tendsto (fun y : ℝ => log y/y) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hy := (log0.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp to102)).eventually_lt_const
    (show 0<c/204000 by positivity)
  filter_upwards [hl,hy,eventually_ge_atTop (2:ℕ)] with x h hlog hx
  let z := 102*x
  have hz : (0:ℝ)<z := by exact_mod_cast (show 0<z by dsimp [z];omega)
  have hp := primeProduct_pos z
  change c < primeProduct (z^2).sqrt*log (((z^2:ℕ):ℝ)) at h
  rw [Nat.sqrt_eq',Nat.cast_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  change log (z:ℝ)/(z:ℝ) < c/204000 at hlog
  have h1 := (div_lt_iff₀ hz).mp hlog
  have zval : (z:ℝ)=102*(x:ℝ) := by dsimp [z];push_cast;rfl
  rw [zval] at h1
  have hcap : 2*log (z:ℝ) ≤ c*(x:ℝ)/1000 := by rw [zval];linarith only [h1]
  apply (div_le_iff₀ hp).mpr
  apply (mul_le_mul_iff_right₀ cp).mp
  nlinarith only [h,mul_le_mul_of_nonneg_left hcap hp.le]

theorem mean_singular :
    ∀ᶠ x : ℕ in atTop, twinConstant*(∑ k ∈ Ioc (50*x) (51*x),singularWeight (2*k)) ≤ (101/100:ℝ)*x := by
  have hc : 0<twinConstant := ChenG3SwitchedUpper.c2_pos
  have ht := c2_limit.comp to102
  have hquot := (tendsto_const_nhds (x:=twinConstant)).div ht hc.ne'
  have hquot' : Tendsto (fun x : ℕ => twinConstant/truncatedC2 (102*x)) atTop (𝓝 (1:ℝ)) := by
    rw [div_self hc.ne'] at hquot
    exact hquot.congr (fun x => rfl)
  filter_upwards [hquot'.eventually_lt_const (by norm_num : (1:ℝ)<1001/1000),ht.eventually_const_lt hc,
    inverse_small] with x hq hp hsmall
  let z := 102*x
  change 0<truncatedC2 z at hp
  let S := ∑ k ∈ Ioc (50*x) (51*x),singularWeight (2*k)
  have h := finite_mean (50*x) x z (by dsimp [z];omega)
  rw [show 50*x+x=51*x by omega] at h
  change truncatedC2 z*S ≤ (x:ℝ)+1/primeProduct z at h
  have h1 := h.trans (add_le_add_right hsmall _)
  have hh := mul_le_mul_of_nonneg_left h1 (div_nonneg hc.le hp.le)
  have hid : twinConstant/truncatedC2 z*(truncatedC2 z*S) = twinConstant*S := by field_simp
  rw [hid] at hh
  have hx : 0≤(x:ℝ)+(x:ℝ)/1000 := by positivity
  have h2 := mul_le_mul_of_nonneg_right hq.le hx
  change twinConstant*S ≤ _
  linarith only [hh.trans h2,(Nat.cast_nonneg x : (0:ℝ)≤x)]

private theorem sing_pos (n : ℕ) : 0<singularWeight n := by
  apply prod_pos
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  positivity

theorem denominator_upper :
    ∀ᶠ x : ℕ in atTop, (2/5:ℝ)*(∑ k ∈ Ioc (50*x) (51*x), V (2*k))*(log (x:ℝ))^2 ≤
      (373/10:ℝ)*(x:ℝ)^2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (even_normalization.eventually_lt_const terminal_constant_lt)
  filter_upwards [mean_singular,eventually_ge_atTop (max 2 T)] with x hmean hx
  have hc : 0<twinConstant := ChenG3SwitchedUpper.c2_pos
  have hxR : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hL := log_pos hxR
  have each (k : ℕ) (hk : k ∈ Ioc (50*x) (51*x)) :
      (2/5:ℝ)*V (2*k)*(log (x:ℝ))^2 ≤ ((2/5:ℝ)*(9/10)*102*(x:ℝ))*(twinConstant*singularWeight (2*k)) := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hk
    let n := 2*k
    have hT' := hT k (by omega)
    have hnR : (x:ℝ)≤n := by exact_mod_cast (show x≤n by dsimp [n];omega)
    have hn0 : (0:ℝ)<n := (zero_lt_one.trans hxR).trans_le hnR
    have hlg := log_le_log (lt_trans (by norm_num) hxR) hnR
    have hnl : 0<log (n:ℝ) := hL.trans_le hlg
    have hs := sing_pos n
    have hnr : (n:ℝ)≤102*x := by exact_mod_cast (show n≤102*x by dsimp [n];omega)
    have hsc : 0<chenScale n := by unfold chenScale;positivity
    have hV := ((div_lt_iff₀ hsc).mp hT').le
    have hlog2 := pow_le_pow_left₀ hL.le hlg 2
    have h1 := mul_le_mul_of_nonneg_right hV (sq_nonneg (log (x:ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hlog2 (show 0≤(9/10:ℝ)*chenScale n by positivity)
    have hid : (9/10:ℝ)*chenScale n*(log (n:ℝ))^2 = (9/10:ℝ)*twinConstant*singularWeight n*(n:ℝ) := by
      unfold chenScale
      field_simp
    change (2/5:ℝ)*V n*(log (x:ℝ))^2 ≤ _
    rw [hid] at h2
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hnr (show 0≤(9/10:ℝ)*twinConstant*singularWeight n by positivity)]
  have h := Finset.sum_le_sum each
  simp only [←sum_mul,←mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left hmean (show 0≤(2/5:ℝ)*(9/10)*102*(x:ℝ) by positivity)
  nlinarith only [h.trans hh,sq_nonneg (x:ℝ)]

end
end ChenMean

theorem Conjectures.Cuts.Refute375d5fadc86be2c96ca18580 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ x1 x2 | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x3.minFac ∧ Nat.Prime x3.minFac ∧ Nat.Prime (x3 / x3.minFac)}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x3.sqrt) with ¬x4 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x4 : ℝ)); ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (↑{x8 ∈ x2 x5 | Nat.Prime (x5 - x8) ∧ ⌊(↑x5 : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (x5 - x8).minFac}.card : ℝ) ≤ (2 / 5 : ℝ) * x3 x5) := by
  classical
  intro hypothesis
  obtain ⟨T,hT⟩ := hypothesis
  obtain ⟨x,hnum,hden,hx⟩ := (ChenMean.numerator_lower.and
    (ChenMean.denominator_upper.and (Filter.eventually_ge_atTop (max 2 T)))).exists
  have each (k : ℕ) (hk : k ∈ Finset.Ioc (50*x) (51*x)) :
      ((ChenMean.counted (2*k)).card:ℝ) ≤ (2/5:ℝ)*ChenBalanced.V (2*k) := by
    have hlo := (Finset.mem_Ioc.mp hk).1
    have he : Even (2*k) := ⟨k,by omega⟩
    have h := hT (2*k) (by omega) he
    simpa only [ChenMean.counted,ChenBalanced.roughSet,ChenBalanced.J,ChenBalanced.V,
      Finset.filter_filter,and_assoc] using h
  have hsum := Finset.sum_le_sum each
  rw [←Finset.mul_sum] at hsum
  have h := hnum.trans ((mul_le_mul_of_nonneg_right hsum (sq_nonneg (Real.log (x:ℝ)))).trans hden)
  have hp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  nlinarith only [h,sq_pos_of_pos hp]

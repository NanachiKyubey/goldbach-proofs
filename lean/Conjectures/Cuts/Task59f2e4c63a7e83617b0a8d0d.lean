import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

open Finset OAI.Problem337

namespace BalancedBandProof

noncomputable section

theorem rowRootCount (N q d : ℕ) [NeZero d] (hq : q.Coprime d) :
    (univ.filter (fun x : ZMod d => x*((N : ZMod d) - q*x) = 0)).card =
      goldbachSieveRootCount N d := by
  classical
  rw [goldbachSieveRootCount_eq_filter_card]
  let u := ZMod.unitOfCoprime q hq
  apply card_equiv u.mulLeft
  intro x
  simp only [mem_filter, mem_univ, true_and]
  change x*((N : ZMod d) - q*x) = 0 ↔
    ((u : ZMod d)*x)*((N : ZMod d) - (u : ZMod d)*x) = 0
  have hu : (u : ZMod d) = q := ZMod.coe_unitOfCoprime q hq
  rw [← hu, mul_assoc, Units.mul_right_eq_zero]

theorem rowDiscrepancy (N q a L d : ℕ) [NeZero d] (hq : q.Coprime d)
    (hrange : ∀ r ∈ Ico a (a+L), q*r ≤ N) :
    |(((Ico a (a+L)).filter (fun r => d ∣ r*(N-q*r))).card : ℝ) -
      goldbachSieveDensity N d * (L : ℝ)| ≤ goldbachSieveRootCount N d := by
  classical
  let root := fun x : ZMod d => x*((N : ZMod d) - q*x) = 0
  have congruence : (Ico a (a+L)).filter (fun r => d ∣ r*(N-q*r)) =
      (Ico a (a+L)).filter (fun r : ℕ => root (r : ZMod d)) := by
    apply filter_congr
    intro r hr
    dsimp only [root]
    rw [← Nat.cast_mul q r, ← Nat.cast_sub (hrange r hr),
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have h := zmod_predicate_Ico_discrepancy d root a L
  have roots : (univ.filter root).card = goldbachSieveRootCount N d := rowRootCount N q d hq
  rw [roots] at h
  rw [congruence, goldbachSieveDensity_apply]
  rw [show (goldbachSieveRootCount N d : ℝ) / d * L =
      (L : ℝ) * goldbachSieveRootCount N d / d by ring]
  exact h

def intervalSieve (N q a L P : ℕ) (he : 2 ∣ N) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Ico a (a+L)) (fun r => r*(N-q*r)) P hP
    (goldbachSieveDensity N) (goldbachSieveDensity_isMultiplicative N)
    (fun p hp _ => goldbachSieveDensity_prime_pos N p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one N p hp (fun _ => he))

theorem siftedRow (N q a L P z : ℕ) (he : 2 ∣ N) (hP : Squarefree P)
    (hqP : q.Coprime P) (hz : 1 ≤ z) (hrange : ∀ r ∈ Ico a (a+L), q*r ≤ N) :
    (((Ico a (a+L)).filter (fun r => P.Coprime (r*(N-q*r)))).card : ℝ) ≤
      (L : ℝ) / GoldbachSelberg.denominator N P z + (z : ℝ)^2 * (1+Real.log z)^4 := by
  classical
  let s := intervalSieve N q a L P he hP
  have herr (d e : ℕ) (hd : d ∈ P.divisors) (hd' : e ∈ P.divisors) :
      |s.rem (d.lcm e)| ≤ (2:ℝ)^d.primeFactors.card * (2:ℝ)^e.primeFactors.card := by
    let : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    let : NeZero e := ⟨(Nat.pos_of_mem_divisors hd').ne'⟩
    let : NeZero (d.lcm e) := ⟨Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
    have hdiv := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd')
    have remBound := rowDiscrepancy N q a L (d.lcm e) (hqP.of_dvd_right hdiv) hrange
    change |(intervalSieve N q a L P he hP).rem (d.lcm e)| ≤ _
    unfold intervalSieve
    rw [PrimePairSieve.imageSieve_rem]
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
    calc
      _ ≤ (goldbachSieveRootCount N (d.lcm e) : ℝ) := remBound
      _ ≤ (goldbachSieveRootCount N d : ℝ) * (goldbachSieveRootCount N e : ℝ) := by
        exact_mod_cast goldbachSieveRootCount_lcm_le N d e
      _ ≤ _ := by
        exact_mod_cast Nat.mul_le_mul
          (goldbachSieveRootCount_le_two_pow N d (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)))
          (goldbachSieveRootCount_le_two_pow N e (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd')))
  have hb := SelbergOptimal.siftedSum_le_log_error s hz (fun d hd e he' => herr d e hd he')
  have total : s.totalMass = (L : ℝ) := by
    change (((Ico a (a+L)).card : ℕ) : ℝ) = L
    simp
  have norm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator N P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d hd
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hs : s.siftedSum = (((Ico a (a+L)).filter (fun r => P.Coprime (r*(N-q*r)))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rwa [hs,total,norm] at hb

def balanced (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N).product (range N)).filter (fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
    N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)

def outer (N : ℕ) : Finset ℕ :=
  (range N).filter (fun q => q.Prime ∧ N < q^3 ∧ 3*(q*q) < 2*N)

def rowStart (N q : ℕ) := max q (N/(3*q)+1)

def rowLength (N q : ℕ) := (2*N-1)/(3*q)+1 - rowStart N q

def row (N q : ℕ) := Ico (rowStart N q) (rowStart N q + rowLength N q)

def rowPrimes (N q : ℕ) := (row N q).filter (fun r => r.Prime ∧ (N-q*r).Prime)

theorem mem_row {N q r : ℕ} (hN : 0 < N) (hq : 0 < q) :
    r ∈ row N q ↔ q ≤ r ∧ N < 3*(q*r) ∧ 3*(q*r) < 2*N := by
  have hd : 0 < 3*q := by positivity
  have hlo : N/(3*q) < r ↔ N < 3*(q*r) := by
    rw [Nat.div_lt_iff_lt_mul hd]
    rw [show r*(3*q) = 3*(q*r) by ring]
  have hhi : r ≤ (2*N-1)/(3*q) ↔ 3*(q*r) < 2*N := by
    rw [Nat.le_div_iff_mul_le hd, show r*(3*q) = 3*(q*r) by ring]
    omega
  rw [← hlo, ← hhi]
  simp only [row, mem_Ico, rowStart, rowLength]
  omega

private theorem row_primes_bound (N y z : ℕ) (hN : 0<N) (he : 2 ∣ N) (hz : 1≤z)
    (hsize : y^3 ≤ N) (hsmall : 3*y ≤ N) (q : ℕ) (hqO : q ∈ outer N) :
    ((rowPrimes N q).card : ℝ) ≤ (rowLength N q : ℝ)/GoldbachSelberg.denominator N (primorial y) z +
      (z : ℝ)^2*(1+Real.log z)^4 := by
  classical
  have avoid {p : ℕ} (hp : p.Prime) (hlt : y < p) : p.Coprime (primorial y) :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlt) (hp.dvd_primorial_iff.mp h))
  obtain ⟨_,hq,hcube,_⟩ := mem_filter.mp hqO
  have hyq : y < q := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 3).trans hsize)) hcube
  have bound := siftedRow N q (rowStart N q) (rowLength N q) (primorial y) z he
    (squarefree_primorial y) (avoid hq hyq) hz (by
      intro r hr
      have high := ((mem_row hN hq.pos).mp hr).2.2
      omega)
  refine (Nat.cast_le.mpr (card_le_card (s := rowPrimes N q) (t :=
    (row N q).filter (fun r => (primorial y).Coprime (r*(N-q*r)))) ?_)).trans bound
  intro r hr
  obtain ⟨hI,hrp,hpp⟩ := mem_filter.mp hr
  obtain ⟨hqr,_,hhi⟩ := (mem_row hN hq.pos).mp hI
  have hyp : y < N-q*r := by omega
  exact mem_filter.mpr ⟨hI,Nat.coprime_mul_iff_right.mpr
    ⟨(avoid hrp (hyq.trans_le hqr)).symm,(avoid hpp hyp).symm⟩⟩

theorem outer_count (N : ℕ) : (outer N).card ≤ N.sqrt := calc
  _ ≤ (Icc 1 N.sqrt).card := by
    apply card_le_card
    intro q hq
    obtain ⟨_,hp,_,hs⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨hp.one_le,Nat.le_sqrt.mpr (by omega)⟩
  _ = _ := by simp

def rowError (N z : ℕ) : ℝ :=
  ((outer N).card : ℝ) * ((z : ℝ)^2 * (1+Real.log z)^4)

open Filter

theorem error_small_power (t κ : ℝ) (ht : t<1/4) (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ, 1 ≤ z → (z:ℝ) ≤ (N:ℝ)^t →
      rowError N z * (Real.log N)^2 ≤ κ*(N : ℝ) := by
  let v := 1-(1/2+2*t)
  have hv : 0<v := by dsimp [v]; linarith
  have smallLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 6 hv).bound (show 0 < κ/16 by positivity))
  have logLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [smallLog,logLarge,eventually_ge_atTop (2 : ℕ)] with N hlogBound hlogOne htwo
  intro z hz hzBound
  have hN : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  change (1 : ℝ) ≤ Real.log N at hlogOne
  change ‖Real.log (N : ℝ) ^ ((6 : ℕ) : ℝ)‖ ≤ κ/16 * ‖(N : ℝ)^v‖ at hlogBound
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) 6),
    abs_of_nonneg (Real.rpow_nonneg hN.le _)] at hlogBound
  have countSq : (outer N).card^2 ≤ N :=
    (Nat.pow_le_pow_left (outer_count N) 2).trans (Nat.sqrt_le' N)
  have hcount : ((outer N).card : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hN.le (by norm_num : (0:ℝ)<2)).mpr
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast countSq
  have hzpow : (z : ℝ)^2 ≤ (N : ℝ)^(2*t) := calc
    _ ≤ ((N:ℝ)^t)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hzBound 2
    _ = _ := by rw [pow_two,← Real.rpow_add hN,two_mul]
  have hzN : (z:ℝ) ≤ N := hzBound.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (show t ≤ 1 by linarith))
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog := Real.log_le_log hzpos hzN
  have hlog4 : (1+Real.log z)^4 ≤ (2*Real.log N)^4 :=
    pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg z]) (by linarith only [hlog,hlogOne]) 4
  calc
    rowError N z * (Real.log N)^2 ≤
        (N : ℝ)^(1/2 : ℝ) * ((N : ℝ)^(2*t) * (2*Real.log N)^4) * (Real.log N)^2 := by
      unfold rowError
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcount (mul_le_mul hzpow hlog4 (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = (16*((N : ℝ)^(1/2 : ℝ) * (N : ℝ)^(2*t))) * (Real.log N)^6 := by ring
    _ ≤ (16*((N : ℝ)^(1/2 : ℝ) * (N : ℝ)^(2*t))) * (κ/16 * (N : ℝ)^v) :=
      mul_le_mul_of_nonneg_left hlogBound (by positivity)
    _ = κ * ((N : ℝ)^(1/2 : ℝ) * (N : ℝ)^(2*t) * (N : ℝ)^v) := by ring
    _ = κ*(N : ℝ) := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN, show 1/2+2*t+v = 1 by dsimp [v]; ring,
        Real.rpow_one]

private theorem root_bound {z N k : ℕ} (hk : 0<k) (h : z^k ≤ N) :
    (z:ℝ) ≤ (N:ℝ)^(1/(k:ℝ)) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (show (0:ℝ)<k by exact_mod_cast hk)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem error_small (κ : ℝ) (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ, 1 ≤ z → z^8 ≤ N →
      rowError N z * (Real.log N)^2 ≤ κ*(N:ℝ) := by
  filter_upwards [error_small_power (1/8) κ (by norm_num) hκ] with N h
  exact fun z hz h8 => h z hz (root_bound (by decide) h8)

theorem rowLength_bound {N q : ℕ} (hq : 0 < q) :
    (rowLength N q : ℝ) ≤ (N : ℝ)/3*(1/(q : ℝ)) + 1 := by
  let d := 3*q
  have hd : 0 < d := by dsimp [d]; positivity
  have hnat : rowLength N q * d ≤ N + d := by
    by_cases h : rowStart N q ≤ (2*N-1)/d+1
    · have hsum : rowLength N q + rowStart N q = (2*N-1)/d+1 :=
        Nat.sub_add_cancel h
      have hmul := congrArg (fun x : ℕ => x*d) hsum
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      have htop := Nat.div_mul_le_self (2*N-1) d
      have hbottom := (Nat.lt_mul_div_succ N hd).trans_le
        (Nat.mul_le_mul_left d (le_max_right q (N/d+1)))
      change N < d*rowStart N q at hbottom
      rw [Nat.mul_comm d] at hbottom
      omega
    · have hzero : rowLength N q = 0 := by
        change (2*N-1)/d+1-rowStart N q = 0
        exact Nat.sub_eq_zero_of_le (by omega)
      simp [hzero]
  change rowLength N q * (3*q) ≤ N + 3*q at hnat
  have hcast : (rowLength N q : ℝ)*(3*(q : ℝ)) ≤ (N : ℝ)+3*q := by exact_mod_cast hnat
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ ((N : ℝ)+3*q)/(3*q) := (le_div_iff₀ (by positivity)).mpr hcast
    _ = _ := by field_simp

theorem outer_subset_strip (N : ℕ) : outer N ⊆ GoldbachLateDensity.strip N := by
  open ErdosStraus.PrimeEstimates.Mertens in
    intro q hq
    obtain ⟨_,hp,hcube,hs⟩ := mem_filter.mp hq
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_primesUpTo.mpr ⟨hp,?_⟩,?_⟩
    · change q ≤ ⌊(N:ℝ)^(1/2:ℝ)⌋₊
      rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
      exact Nat.le_sqrt.mpr (by omega)
    · intro hlow
      have hqR := (Nat.cast_le.mpr (mem_primesUpTo.mp hlow).2).trans
        (Nat.floor_le (show 0 ≤ GoldbachLateDensity.low N by
          unfold GoldbachLateDensity.low; positivity))
      change (q:ℝ) ≤ (N:ℝ)^(1/3:ℝ) at hqR
      rw [one_div] at hqR
      have hpow := (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg q) (Nat.cast_nonneg N)
        (by norm_num : (0:ℝ)<3)).mp hqR
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hpow
      exact (not_le_of_gt hcube) (by exact_mod_cast hpow)

open ErdosStraus.PrimeEstimates.Mertens
open scoped Topology

private def coreRows (N : ℕ) (b : ℝ) : Finset ℕ :=
  primesUpTo ⌊(N:ℝ)^b⌋₊ \ primesUpTo ⌊(N:ℝ)^(1/3:ℝ)⌋₊

private theorem mertens_remainder_limit :
    Tendsto (fun x : ℝ => primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant))
      atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := mertensSecond
  have hlim : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℝ),hlim ε hε] with x hx he
  rw [Real.dist_eq,sub_zero] at he ⊢
  exact (hK x hx).trans_lt ((le_abs_self _).trans_lt he)

private theorem core_mass_limit (b : ℝ) (hb : 1/3 < b) :
    Tendsto (fun N : ℕ => GoldbachLateDensity.mass (coreRows N b)) atTop (𝓝 (Real.log (3*b))) := by
  have hbp : 0 < b := by linarith
  have natLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := mertens_remainder_limit.comp ((tendsto_rpow_atTop hbp).comp natLim)
  have hl := mertens_remainder_limit.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp natLim)
  have lim := (hu.sub hl).add (tendsto_const_nhds (x := Real.log (3*b)) (f := (atTop : Filter ℕ)))
  simp only [sub_zero,zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  have h : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
  have hp : (0:ℝ)<N := by linarith
  have hlog := Real.log_pos h
  have subset : primesUpTo ⌊(N:ℝ)^(1/3:ℝ)⌋₊ ⊆ primesUpTo ⌊(N:ℝ)^b⌋₊ := by
    intro p ht
    obtain ⟨pp,hle⟩ := mem_primesUpTo.mp ht
    exact mem_primesUpTo.mpr ⟨pp,hle.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h.le hb.le))⟩
  have massEq : GoldbachLateDensity.mass (coreRows N b) =
      primeReciprocalSum ⌊(N:ℝ)^b⌋₊ - primeReciprocalSum ⌊(N:ℝ)^(1/3:ℝ)⌋₊ :=
    eq_sub_of_add_eq (Finset.sum_sdiff subset)
  have logEq : Real.log (Real.log ((N:ℝ)^b)) - Real.log (Real.log ((N:ℝ)^(1/3:ℝ))) =
      Real.log (3*b) := by
    rw [Real.log_rpow hp,Real.log_rpow hp,← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  change (_ - (_ + mertensSecondConstant)) - (_ - (_ + mertensSecondConstant)) +
    Real.log (3*b) = GoldbachLateDensity.mass (coreRows N b)
  rw [massEq,← logEq]
  dsimp only [Function.comp_apply]
  ring

private theorem three_mul_le_cube {z : ℕ} (hz : 2≤z) : 3*z ≤ z^3 := by
  have h : 3 ≤ z^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hz 2)
  simpa only [pow_succ z 2] using Nat.mul_le_mul_right z h

private theorem outer_sublinear (a : ℝ) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ((outer N).card:ℝ) ≤ a*(N:ℝ) := by
  have logLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [logLarge,error_small a ha,eventually_ge_atTop (1:ℕ)] with N hl h hN
  change (1:ℝ) ≤ Real.log N at hl
  have hs := h 1 le_rfl (by simpa only [one_pow] using hN)
  simp only [rowError, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one] at hs
  have hsq : (1:ℝ)≤(Real.log N)^2 := by nlinarith only [hl,sq_nonneg (Real.log (N:ℝ)-1)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hsq).trans hs

private theorem small_level_denominator :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ y : ℕ, 2≤y ∧ y^64≤N ∧
      (Real.log (N:ℝ))^2 ≤ 16384*CentralSelberg.singular N*GoldbachSelberg.denominator N (primorial y) (y^8) := by
  have lim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop (2:ℕ)] with N hN64 hN
  intro he
  let y := ⌊(N:ℝ)^(1/64:ℝ)⌋₊
  have hpos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hy : 2≤y := Nat.le_floor (by exact_mod_cast hN64)
  have y64 : y^64 ≤ N := by
    have h : (y:ℝ) ≤ (N:ℝ)^(1/64:ℝ) := Nat.floor_le (by positivity)
    rw [one_div] at h
    have ht := (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hpos.le (by norm_num : (0:ℝ)<64)).mp h
    rw [show (64:ℝ) = ((64:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
    exact_mod_cast ht
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos (1/64:ℝ)) (Nat.lt_floor_add_one ((N:ℝ)^(1/64:ℝ))).le
  rw [Real.log_rpow hpos] at hlog
  have hl : Real.log N ≤ 64 * Real.log ((y:ℝ)+1) := by
    change (1/64:ℝ)*Real.log N ≤ Real.log ((y:ℝ)+1) at hlog
    linarith
  have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hl 2
  have euler := CentralSelberg.euler_mass N y he.two_dvd (by omega)
  have keep := CentralSelberg.retained N y he.two_dvd hy
  change (Real.log ((y:ℝ)+1))^2 ≤ 2*CentralSelberg.singular N*CentralSelberg.mass N y at euler
  have g0 := (show (0:ℝ)≤1 by norm_num).trans (CentralSelberg.singular_one_le N)
  exact ⟨y,hy,y64,by nlinarith only [hsq,euler,mul_le_mul_of_nonneg_left keep g0]⟩

def bandRows (N : ℕ) (a b : ℝ) : Finset ℕ := (outer N).filter
  (fun q : ℕ => (N:ℝ)^a < (q:ℝ) ∧ (q:ℝ) ≤ (N:ℝ)^b)

def bandPairs (N : ℕ) (a b : ℝ) := (balanced N).filter
  (fun t => (N:ℝ)^a < (t.1:ℝ) ∧ (t.1:ℝ) ≤ (N:ℝ)^b)

private theorem band_harmonic (a b η : ℝ) (ha : 1/3<a) (hab : a<b) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ bandRows N a b, 1/(q:ℝ)) ≤ Real.log (b/a)+η := by
  classical
  have ap : 0<a := by linarith
  have bp : 0<b := ap.trans hab
  have lim := (core_mass_limit b (ha.trans hab)).sub (core_mass_limit a ha)
  have logDiff : Real.log (3*b)-Real.log (3*a) = Real.log (b/a) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [logDiff] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show Real.log (b/a)<Real.log (b/a)+η by linarith)),
    eventually_ge_atTop (2:ℕ)] with N hd hN
  have hbase : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have hpos := le_trans (show (0:ℝ)≤1 by norm_num) hbase
  have hsub : coreRows N a ⊆ coreRows N b := by
    intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hp,hle⟩ := mem_primesUpTo.mp h1
    exact Finset.mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hp,hle.trans
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hbase hab.le))⟩,h2⟩
  have hband : bandRows N a b ⊆ coreRows N b \ coreRows N a := by
    intro q hq
    obtain ⟨hq,hl,hh⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp hq).2.1
    have hlow := (Finset.mem_sdiff.mp (outer_subset_strip N hq)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hp,Nat.le_floor hh⟩,hlow⟩,?_⟩
    intro hit
    have below := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hit).1).2
    exact (not_le_of_gt hl) ((Nat.cast_le.mpr below).trans (Nat.floor_le (Real.rpow_nonneg hpos a)))
  have hm : (∑ q ∈ coreRows N b \ coreRows N a, 1/(q:ℝ)) =
      GoldbachLateDensity.mass (coreRows N b) - GoldbachLateDensity.mass (coreRows N a) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  change GoldbachLateDensity.mass (coreRows N b)-GoldbachLateDensity.mass (coreRows N a) <
    Real.log (b/a)+η at hd
  exact (Finset.sum_le_sum_of_subset_of_nonneg hband (by intros; positivity)).trans (hm.le.trans hd.le)

private theorem band_count_le_rows (N : ℕ) (hN : 0<N) (a b : ℝ) :
    (bandPairs N a b).card ≤ ∑ q ∈ bandRows N a b, (rowPrimes N q).card := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => (⟨t.1,t.2⟩ : Σ _q : ℕ, ℕ))
  · rintro ⟨q,r⟩ ht
    obtain ⟨ht,hcut⟩ := mem_filter.mp ht
    obtain ⟨hrange,hq,hr,ho,hcube,hl,hh,hp⟩ := mem_filter.mp ht
    have houter : q ∈ outer N := mem_filter.mpr ⟨(mem_product.mp hrange).1,hq,hcube,
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left q ho)).trans_lt hh⟩
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨houter,hcut⟩,
      mem_filter.mpr ⟨(mem_row hN hq.pos).mpr ⟨ho,hl,hh⟩,hr,hp⟩⟩
  · intro s _ t _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun x : Σ _q : ℕ, ℕ => x.2) h)

theorem fixed_band_bound (a b ε : ℝ) (ha : 1/3<a) (hab : a<b) (hε : 0<ε) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((bandPairs N a b).card:ℝ)*(Real.log N)^2 ≤
        ((16384/3)*Real.log (b/a)+ε)*(N:ℝ)*CentralSelberg.singular N := by
  classical
  let η := ε/(2*16384)
  have ηp : 0<η := by dsimp [η]; positivity
  apply eventually_atTop.mp
  filter_upwards [band_harmonic a b η ha hab ηp,outer_sublinear (η/3) (by positivity),
    small_level_denominator,error_small (ε/2) (by positivity),eventually_ge_atTop (2:ℕ)]
    with N hmass hcount hscale herror hN
  intro he
  obtain ⟨y,hy,hy64,hDen⟩ := hscale he
  let R := bandRows N a b
  let z := y^8
  let V := ∑ q ∈ R, (rowLength N q:ℝ)
  let D := GoldbachSelberg.denominator N (primorial y) z
  let G := CentralSelberg.singular N
  let L := (Real.log (N:ℝ))^2
  have hz : 1≤z := Nat.one_le_pow _ _ (by omega)
  have hz8 : z^8 ≤ N := by change (y^8)^8 ≤ N; rw [← pow_mul]; exact hy64
  have hy3 := (Nat.pow_le_pow_right (by omega : 0<y) (by decide : 3≤64)).trans hy64
  have sub : R ⊆ outer N := Finset.filter_subset _ _
  have v0 : 0≤V := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have dp : 0<D := GoldbachSelberg.denominator_pos _ _ he.two_dvd (squarefree_primorial y) hz
  have g1 : 1≤G := CentralSelberg.singular_one_le N
  have g0 : 0≤G := by linarith
  have l0 : 0≤L := sq_nonneg _
  have rc : (R.card:ℝ) ≤ (η/3)*N := (Nat.cast_le.mpr (card_le_card sub)).trans hcount
  have vol : V ≤ (N:ℝ)*(Real.log (b/a)/3+η) := calc
    _ ≤ ∑ q ∈ R, ((N:ℝ)/3*(1/(q:ℝ))+1) :=
      sum_le_sum (fun q hq => rowLength_bound (mem_filter.mp (sub hq)).2.1.pos)
    _ = (N:ℝ)/3 * (∑ q ∈ R, 1/(q:ℝ)) + (R.card:ℝ) := by
      rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ (N:ℝ)/3*(Real.log (b/a)+η) + η/3*N := by
      change (∑ q ∈ R, 1/(q:ℝ)) ≤ Real.log (b/a)+η at hmass
      linarith only [rc,mul_le_mul_of_nonneg_left hmass (show 0≤(N:ℝ)/3 by positivity)]
    _ ≤ _ := by nlinarith only [mul_nonneg ηp.le (Nat.cast_nonneg (α:=ℝ) N)]
  have sieve : ((bandPairs N a b).card:ℝ) ≤ V/D+rowError N z := calc
    _ ≤ ∑ q ∈ R, ((rowPrimes N q).card:ℝ) := by
      exact_mod_cast band_count_le_rows N (by omega) a b
    _ ≤ ∑ q ∈ R, ((rowLength N q:ℝ)/D+(z:ℝ)^2*(1+Real.log z)^4) := by
      apply sum_le_sum
      intro q hq
      exact row_primes_bound N y z (by omega) he.two_dvd hz hy3 ((three_mul_le_cube hy).trans hy3) q (sub hq)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
      have hrc : (R.card:ℝ) ≤ (outer N).card := Nat.cast_le.mpr (card_le_card sub)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrc
        (show (0:ℝ)≤(z:ℝ)^2*(1+Real.log z)^4 by positivity))
  change L ≤ 16384*G*D at hDen
  have main : V/D*L ≤ ((16384/3)*Real.log (b/a)+ε/2)*(N:ℝ)*G := calc
    _ ≤ V/D*(16384*G*D) := mul_le_mul_of_nonneg_left hDen (div_nonneg v0 dp.le)
    _ = 16384*G*V := by field_simp [dp.ne']
    _ ≤ 16384*G*((N:ℝ)*(Real.log (b/a)/3+η)) := mul_le_mul_of_nonneg_left vol (by positivity)
    _ = _ := by dsimp [η]; ring
  have err : rowError N z*L ≤ ε/2*(N:ℝ)*G :=
    (herror z hz hz8).trans (le_mul_of_one_le_right (by positivity) g1)
  change ((bandPairs N a b).card:ℝ)*L ≤ _*(N:ℝ)*G
  nlinarith only [mul_le_mul_of_nonneg_right sieve l0, main, err]

end

end BalancedBandProof

theorem Conjectures.Cuts.Task59f2e4c63a7e83617b0a8d0d : (have x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range x1).product (Finset.range x1) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ≤ x2.2 ∧ x1 < x2.1 ^ (3 : ℕ) ∧ x1 < (3 : ℕ) * (x2.1 * x2.2) ∧ (3 : ℕ) * (x2.1 * x2.2) < (2 : ℕ) * x1 ∧ Nat.Prime (x1 - x2.1 * x2.2)}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∏ x3 ∈ x2.primeFactors with (2 : ℕ) < x3, ((1 : ℝ) + (1 : ℝ) / ((↑x3 : ℝ) - (2 : ℝ))); ∀ (x3 x4 x5 : ℝ), (1 / 3 : ℝ) < x3 → x3 < x4 → (0 : ℝ) < x5 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, Even x10 → (↑{x13 ∈ x1 x10 | (↑x10 : ℝ) ^ x3 < (↑x13.1 : ℝ) ∧ (↑x13.1 : ℝ) ≤ (↑x10 : ℝ) ^ x4}.card : ℝ) * Real.log (↑x10 : ℝ) ^ (2 : ℕ) ≤ ((16384 / 3 : ℝ) * Real.log (x4 / x3) + x5) * (↑x10 : ℝ) * x2 x10) := by
  exact BalancedBandProof.fixed_band_bound

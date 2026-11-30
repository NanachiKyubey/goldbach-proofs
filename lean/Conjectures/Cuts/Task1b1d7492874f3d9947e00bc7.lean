import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

open Finset OAI.Problem337

namespace BalancedEndpointProof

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

private theorem factor_coprime {N q r : ℕ} (hq : q.Prime) (hr : 2 ≤ r)
    (hhi : 3*(q*r) < 2*N) (hp : (N-q*r).Prime) : q.Coprime N := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have hle : q*r ≤ N := by omega
  have hdiv : q ∣ N-q*r := Nat.dvd_sub hd (dvd_mul_right q r)
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
  have hprod : 2*q ≤ q*r := by
    simpa only [Nat.mul_comm q 2] using Nat.mul_le_mul_left q hr
  have hsum := Nat.sub_add_cancel hle
  omega

theorem balanced_coprime {N q r : ℕ} (ht : (q,r) ∈ balanced N) : (q*r).Coprime N := by
  obtain ⟨_,hq,hr,_,_,_,hhi,hp⟩ := mem_filter.mp ht
  change 3*(q*r) < 2*N at hhi
  change (N-q*r).Prime at hp
  have hqN := factor_coprime hq hr.two_le hhi hp
  have hrN := factor_coprime hr hq.two_le (by simpa only [Nat.mul_comm r q] using hhi)
    (by simpa only [Nat.mul_comm r q] using hp)
  exact Nat.coprime_mul_iff_left.mpr ⟨hqN,hrN⟩

def distinct (N : ℕ) := (balanced N).filter (fun t => t.1 < t.2 ∧ (t.1*t.2).Coprime N)

theorem diagonal_outer_bound (N : ℕ) :
    (balanced N).card ≤ (distinct N).card + (outer N).card := by
  classical
  let B := (balanced N).filter (fun t => ¬(t.1 < t.2 ∧ (t.1*t.2).Coprime N))
  have diag (t : ℕ × ℕ) (ht : t ∈ B) : t.1 = t.2 ∧ t.1 ∈ outer N := by
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨hb,hq,_,ho,hc,_,hh,_⟩ := mem_filter.mp ht
    have cop := balanced_coprime ht
    have same : t.1 = t.2 := by
      by_contra hne
      exact hn ⟨lt_of_le_of_ne ho hne,cop⟩
    exact ⟨same,mem_filter.mpr ⟨(mem_product.mp hb).1,hq,hc,by simpa only [same] using hh⟩⟩
  have hb : B.card ≤ (outer N).card := by
    apply card_le_card_of_injOn Prod.fst (fun t ht => (diag t ht).2)
    intro s hs t ht hst
    exact Prod.ext hst ((diag s hs).1.symm.trans (hst.trans (diag t ht).1))
  have parts := card_filter_add_card_filter_not (s := balanced N)
    (p := fun t => t.1 < t.2 ∧ (t.1*t.2).Coprime N)
  change (distinct N).card + B.card = (balanced N).card at parts
  rw [← parts]
  exact Nat.add_le_add_left hb _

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

private theorem core_properties (b : ℝ) (hb : b < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ coreRows N b, q ∈ outer N ∧ 3*(q*q) ≤ N := by
  have hdiff : 0 < 1-(b+b) := by linarith
  have hlim := (tendsto_rpow_atTop hdiff).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually (eventually_ge_atTop (3:ℝ)),eventually_ge_atTop (2:ℕ)] with N hg hN
  have hpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  change 3 ≤ (N:ℝ)^(1-(b+b)) at hg
  intro q hq
  obtain ⟨high,low⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqprime,hqh⟩ := mem_primesUpTo.mp high
  have cube : N < q^3 := by
    have lf : ⌊(N:ℝ)^(1/3:ℝ)⌋₊ < q :=
      Nat.lt_of_not_ge (fun hle => low (mem_primesUpTo.mpr ⟨hqprime,hle⟩))
    have hlt := Nat.lt_of_floor_lt lf
    by_contra! h
    have hqle : (q:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
      rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg q) hpos.le (by norm_num : (0:ℝ)<3)).mpr
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact_mod_cast h
    exact (not_lt_of_ge hqle) hlt
  have qhigh := (Nat.cast_le.mpr hqh).trans (Nat.floor_le (Real.rpow_nonneg hpos.le b))
  have geo : 3*(q*q) ≤ N := by
    have qq : (q:ℝ)*q ≤ (N:ℝ)^b * (N:ℝ)^b :=
      mul_le_mul qhigh qhigh (Nat.cast_nonneg _) (Real.rpow_nonneg hpos.le b)
    rw [← Real.rpow_add hpos] at qq
    have val : (3:ℝ)*((q:ℝ)*q) ≤ (N:ℝ) := calc
      _ ≤ (N:ℝ)^(1-(b+b)) * (N:ℝ)^(b+b) :=
        mul_le_mul hg qq (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one]
    exact_mod_cast val
  have qq : q ≤ q*q := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hqprime.one_le
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by have := hqprime.pos; omega),hqprime,cube,by omega⟩,geo⟩

private theorem three_mul_le_cube {z : ℕ} (hz : 2≤z) : 3*z ≤ z^3 := by
  have h : 3 ≤ z^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hz 2)
  simpa only [pow_succ z 2] using Nat.mul_le_mul_right z h

def cubeEdge (N : ℕ) (b : ℝ) :=
  (balanced N).filter (fun t => (t.1:ℝ) ≤ (N:ℝ)^b)

private theorem edge_le_rows (N : ℕ) (hN : 0<N) (b : ℝ) :
    (cubeEdge N b).card ≤ ∑ q ∈ coreRows N b, (rowPrimes N q).card := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => (⟨t.1,t.2⟩ : Σ _q : ℕ, ℕ))
  · rintro ⟨q,r⟩ ht
    obtain ⟨ht,hcut⟩ := mem_filter.mp ht
    obtain ⟨hpr,hq,hr,ho,hcube,hl,hh,hp⟩ := mem_filter.mp ht
    change 3*(q*r)<2*N at hh
    have hout : q ∈ outer N := mem_filter.mpr ⟨(mem_product.mp hpr).1,hq,hcube,
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left q ho)).trans_lt hh⟩
    have notLow := (Finset.mem_sdiff.mp (outer_subset_strip N hout)).2
    exact mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hq,Nat.le_floor hcut⟩,notLow⟩,
      mem_filter.mpr ⟨(mem_row hN hq.pos).mpr ⟨ho,hl,hh⟩,hr,hp⟩⟩
  · intro s _ t _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun x : Σ _q : ℕ, ℕ => x.2) h)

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

private theorem narrow_volume (a : ℝ) (ha : 0<a) :
    ∃ b : ℝ, 1/3 < b ∧ b < 1/2 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ coreRows N b, (rowLength N q:ℝ)) ≤ a*(N:ℝ) := by
  let u := min (a/2) (Real.log (3/2:ℝ)/2)
  have hlog : 0<Real.log (3/2:ℝ) := Real.log_pos (by norm_num)
  have hu : 0<u := lt_min (by positivity) (by positivity)
  have hua : u < a := (min_le_left _ _).trans_lt (by linarith)
  have hul : u < Real.log (3/2:ℝ) := (min_le_right _ _).trans_lt (by linarith)
  let b := Real.exp u/3
  have hlo : 1/3 < b := by have h := Real.one_lt_exp_iff.mpr hu; dsimp [b]; linarith
  have hhi : b < 1/2 := by
    have h := Real.exp_lt_exp.mpr hul
    rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at h
    dsimp [b]; linarith
  have lim := core_mass_limit b hlo
  rw [show 3*b = Real.exp u by dsimp [b]; ring,Real.log_exp] at lim
  refine ⟨b,hlo,hhi,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds hua),core_properties b hhi,
    outer_sublinear (a/3) (by positivity)] with N hm hcore ho
  have sub : coreRows N b ⊆ outer N := fun q hq => (hcore q hq).1
  have hc : ((coreRows N b).card:ℝ) ≤ a/3*N := (Nat.cast_le.mpr (card_le_card sub)).trans ho
  change GoldbachLateDensity.mass (coreRows N b) < a at hm
  calc
    _ ≤ ∑ q ∈ coreRows N b, ((N:ℝ)/3*(1/(q:ℝ))+1) :=
      Finset.sum_le_sum (fun q hq => rowLength_bound (mem_filter.mp (sub hq)).2.1.pos)
    _ = (N:ℝ)/3*GoldbachLateDensity.mass (coreRows N b) + ((coreRows N b).card:ℝ) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [GoldbachLateDensity.mass]
    _ ≤ (N:ℝ)/3*a + a/3*N := add_le_add (mul_le_mul_of_nonneg_left hm.le (by positivity)) hc
    _ ≤ _ := by nlinarith only [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) N)]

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

private theorem edge_normalized (ε : ℝ) (hε : 0<ε) :
    ∃ b : ℝ, 1/3<b ∧ b<1/2 ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((cubeEdge N b).card:ℝ)*(Real.log N)^2 ≤ ε*(N:ℝ)*CentralSelberg.singular N := by
  classical
  let a := ε/(2*16384)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨b,hlo,hhi,hvol⟩ := narrow_volume a ha
  refine ⟨b,hlo,hhi,eventually_atTop.mp ?_⟩
  filter_upwards [hvol,core_properties b hhi,small_level_denominator,
    error_small (ε/2) (by positivity),eventually_ge_atTop (2:ℕ)] with N hv hcore hscale herror hN
  intro he
  obtain ⟨y,hy,hy64,hDen⟩ := hscale he
  let z := y^8
  let D := GoldbachSelberg.denominator N (primorial y) z
  let G := CentralSelberg.singular N
  let V := ∑ q ∈ coreRows N b, (rowLength N q:ℝ)
  let L := (Real.log (N:ℝ))^2
  change L ≤ 16384*G*D at hDen
  change V ≤ a*(N:ℝ) at hv
  have hz : 1≤z := Nat.one_le_pow _ _ (by omega)
  have hz8 : z^8 ≤ N := by change (y^8)^8 ≤ N; rw [← pow_mul]; exact hy64
  have hy3 := (Nat.pow_le_pow_right (by omega : 0<y) (by decide : 3≤64)).trans hy64
  have denPos : 0<D := GoldbachSelberg.denominator_pos _ _ he.two_dvd (squarefree_primorial y) hz
  have lnon : 0≤L := sq_nonneg _
  have volPos : 0≤V := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have g1 : 1≤G := CentralSelberg.singular_one_le N
  have g0 : 0≤G := by linarith
  have sub : coreRows N b ⊆ outer N := fun q hq => (hcore q hq).1
  have finite : ((cubeEdge N b).card:ℝ) ≤ V/D + rowError N z := calc
    _ ≤ ∑ q ∈ coreRows N b, ((rowPrimes N q).card:ℝ) := by
      exact_mod_cast edge_le_rows N (by omega) b
    _ ≤ ∑ q ∈ coreRows N b, ((rowLength N q:ℝ)/D + (z:ℝ)^2*(1+Real.log z)^4) := by
      apply Finset.sum_le_sum
      intro q hq
      exact row_primes_bound N y z (by omega) he.two_dvd hz hy3 ((three_mul_le_cube hy).trans hy3) q (sub hq)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul]
      have count : ((coreRows N b).card:ℝ) ≤ (outer N).card := Nat.cast_le.mpr (card_le_card sub)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right count
        (show (0:ℝ) ≤ (z:ℝ)^2*(1+Real.log z)^4 by positivity))
  have main : V/D*L ≤ ε/2*(N:ℝ)*G := calc
    _ ≤ V/D*(16384*G*D) := mul_le_mul_of_nonneg_left hDen (div_nonneg volPos denPos.le)
    _ = 16384*G*V := by field_simp [denPos.ne']
    _ ≤ 16384*G*(a*(N:ℝ)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by dsimp [a]; ring
  have err : rowError N z * L ≤ ε/2*(N:ℝ)*G :=
    (herror z hz hz8).trans (le_mul_of_one_le_right (by positivity) g1)
  change ((cubeEdge N b).card:ℝ)*L ≤ ε*(N:ℝ)*G
  nlinarith only [mul_le_mul_of_nonneg_right finite lnon, main, err]

private theorem all_exceptions (ε : ℝ) (hε : 0<ε) :
    ∃ b : ℝ, 1/3<b ∧ b<1/2 ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      (((balanced N).filter (fun t => ¬(t.1<t.2 ∧ (t.1*t.2).Coprime N ∧
        (N:ℝ)^b ≤ (t.1:ℝ)))).card:ℝ) * (Real.log N)^2 ≤ ε*(N:ℝ)*CentralSelberg.singular N := by
  classical
  obtain ⟨b,hlo,hhi,Te,hexc⟩ := edge_normalized (ε/2) (by positivity)
  obtain ⟨Td,hd⟩ := eventually_atTop.mp (error_small (ε/2) (by positivity))
  refine ⟨b,hlo,hhi,max 1 (max Te Td),?_⟩
  intro N hN he
  let pred := fun t : ℕ × ℕ => t.1<t.2 ∧ (t.1*t.2).Coprime N ∧ (N:ℝ)^b ≤ (t.1:ℝ)
  let I := (balanced N).filter pred
  let X := (balanced N).filter (fun t => ¬pred t)
  have sub : distinct N ⊆ cubeEdge N b ∪ I := by
    intro t ht
    obtain ⟨hB,hord,hcop⟩ := mem_filter.mp ht
    by_cases h : (N:ℝ)^b ≤ (t.1:ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hB,hord,hcop,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hB,(lt_of_not_ge h).le⟩)
  have cover := (diagonal_outer_bound N).trans (Nat.add_le_add_right
    ((card_le_card sub).trans (card_union_le _ _)) _)
  have part : I.card + X.card = (balanced N).card :=
    Finset.card_filter_add_card_filter_not (s:=balanced N) pred
  have count : (X.card:ℝ) ≤ ((cubeEdge N b).card:ℝ) + ((outer N).card:ℝ) :=
    by exact_mod_cast (show X.card ≤ (cubeEdge N b).card + (outer N).card by omega)
  have hT := (le_max_right 1 (max Te Td)).trans hN
  have edge := hexc N ((le_max_left _ _).trans hT) he
  have h1 : 1≤N := (le_max_left _ _).trans hN
  have diag := hd N ((le_max_right _ _).trans hT) 1 le_rfl (by simpa only [one_pow] using h1)
  simp only [rowError,Nat.cast_one,Real.log_one,add_zero,one_pow,mul_one] at diag
  have diagonal := diag.trans (le_mul_of_one_le_right
    (show 0≤ε/2*(N:ℝ) by positivity) (CentralSelberg.singular_one_le N))
  change (X.card:ℝ) * (Real.log N)^2 ≤ ε*(N:ℝ)*CentralSelberg.singular N
  nlinarith only [mul_le_mul_of_nonneg_right count (sq_nonneg (Real.log (N:ℝ))),edge,diagonal]

end

end BalancedEndpointProof

theorem Conjectures.Cuts.Task1b1d7492874f3d9947e00bc7 : (have x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range x1).product (Finset.range x1) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ≤ x2.2 ∧ x1 < x2.1 ^ (3 : ℕ) ∧ x1 < (3 : ℕ) * (x2.1 * x2.2) ∧ (3 : ℕ) * (x2.1 * x2.2) < (2 : ℕ) * x1 ∧ Nat.Prime (x1 - x2.1 * x2.2)}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∏ x3 ∈ x2.primeFactors with (2 : ℕ) < x3, ((1 : ℝ) + (1 : ℝ) / ((↑x3 : ℝ) - (2 : ℝ))); let x3 : ℕ → ℝ → ℕ × ℕ → Prop := fun (x3 : ℕ) (x4 : ℝ) (x5 : ℕ × ℕ) => x5.1 < x5.2 ∧ (x5.1 * x5.2).Coprime x3 ∧ (↑x3 : ℝ) ^ x4 ≤ (↑x5.1 : ℝ); ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (1 / 3 : ℝ) < x6 ∧ x6 < (1 / 2 : ℝ) ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → (↑{x11 ∈ x1 x8 | ¬x3 x8 x6 x11}.card : ℝ) * Real.log (↑x8 : ℝ) ^ (2 : ℕ) ≤ x4 * (↑x8 : ℝ) * x2 x8) := by
  exact BalancedEndpointProof.all_exceptions

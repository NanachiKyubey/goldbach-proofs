import Mathlib
import Conjectures.QuadraticPrimes.LeventCosineOrthogonality
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands

/-!
Refutation of L-quadratic-primes-cut-eda2b98592c1a19703b061ba.

Write `P n` for the primes in `(n, 2n]` and `M n = {m < 2n : m^2 + 1 < 2n}`.  The inner cosine
sum is a Ramanujan sum: for a prime `p`,
`∑_{1 ≤ j < p} cos(2π j k / p) = (p if p ∣ k else 0) - 1`.  Hence

    x4 n = -|P n| * |M n| + ∑_{p ∈ P n} ∑_{m ∈ M n, p ∣ m^2+1} p .

If `p ∈ (n, 2n]`, `m ∈ M n` and `p ∣ m^2 + 1`, then `p ≤ m^2 + 1 < 2n < 2p`, so `m^2 + 1 = p`:
the correction is at most `2n * #{m : m^2 + 1 ∈ P n}`.  Every such `m` is even, `m = 2k` with
`4k^2 + 1 = m^2 + 1` prime, and `k` lies in `[x/2, x]` with `x = ⌊√n⌋`; so the count is bounded by
the finite Selberg upper sieve for the values `4k^2 + 1` (`rough_log_upper`, adapted from the
fleet proof of L-quadratic-primes-cut-ab248dbdc9415c90656e2e9d and from
`Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieve` /
`Conjectures.QuadraticPrimes.FirstFactorEdgeBands`):
`#{k ∈ (x/2, x] : x^(2/5) < minFac (4k^2+1)} · log x ≤ C x`, i.e. `O(√n / log n)`.
Chebyshev's `θ` form of the prime number theorem gives `|P n| ≥ n / (4 log (2n))` and
`|M n| ≥ √n`, so `x4 n ≤ -x3 n + O(n^{3/2} / log n)` while `x3 n ≫ n^{3/2} / log n`.
For a large enough constant `x5` the claimed inequality `- (1 - x5) * x3 n ≤ x4 n` therefore
fails for every `n > 10^6` (the finitely many `n` below the thresholds are covered by the trivial
bound `x4 n ≤ -x3 n + 2n |M n|` and Bertrand's postulate).
-/

namespace RefuteEda2b98592c1a19703b061ba

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux
open OAI.Problem337 Finset
noncomputable section

/-! ### The finite Selberg upper sieve for `4t^2 + 1` (adapted, see header) -/

theorem direct_upper (N y z : ℕ) (hz : 1 ≤ z) :
    (((range N).filter fun t => (wheel y).Coprime (value 1 0 t)).card : ℝ) ≤
      N / GoldbachSelberg.denominator 2 (wheel y) z + (z : ℝ)^2 * (1+Real.log z)^4 := by
  let s := PrimePairSieve.imageSieve (range N) (value 1 0) (wheel y)
    (wheel_sq y) (goldbachSieveDensity 2) (goldbachSieveDensity_isMultiplicative 2)
    (fun q hq _ => goldbachSieveDensity_prime_pos _ _ hq)
    (fun q hq _ => goldbachSieveDensity_prime_lt_one _ _ hq (fun _ => dvd_refl _))
  have hP := wheel_sq y
  have hf := wheel_factors y
  have hrem (d : ℕ) [NeZero d] (hd : d ∣ wheel y) :
      |s.rem d| ≤ goldbachSieveRootCount 2 d := by
    have sub := Nat.primeFactors_mono hd hP.ne_zero
    rw [hf] at sub
    have hc : Nat.Coprime 1 d := Nat.coprime_one_left d
    have H := affine_discrepancy N 1 0 d (hP.squarefree_of_dvd hd)
      (fun q hq => (mem_split (sub hq)).2.2) hc
    dsimp only [s]
    rw [PrimePairSieve.imageSieve_rem, card_range, goldbachSieveDensity_apply]
    convert H using 2 <;> ring
  have hh := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    letI : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    letI : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    letI : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have ha' : a ∣ wheel y := Nat.dvd_of_mem_divisors ha
    have hb' : b ∣ wheel y := Nat.dvd_of_mem_divisors hb
    apply (hrem _ (Nat.lcm_dvd ha' hb')).trans
    exact_mod_cast (goldbachSieveRootCount_lcm_le 2 a b).trans (Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow 2 a (hP.squarefree_of_dvd ha'))
      (goldbachSieveRootCount_le_two_pow 2 b (hP.squarefree_of_dvd hb'))))
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator 2 (wheel y) z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hnorm] at hh
  dsimp only [s] at hh
  rw [PrimePairSieve.imageSieve_siftedSum] at hh
  simpa only [PrimePairSieve.imageSieve, card_range] using hh

open Filter in
theorem rough_log_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (((Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) *
        Real.log (x:ℝ) ≤ C * (x:ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 CentralSelberg.scales
  have logEventually := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨L,hL⟩ := eventually_atTop.1 logEventually
  let A := eulerConstant
  have hA : 0 < A := eulerConstant_pos
  refine ⟨2*(96*A+18), by positivity, max 100 (max M L), ?_⟩
  intro x hx
  have hxM : M ≤ x := (le_max_left M L).trans ((le_max_right 100 _).trans hx)
  have hxL : L ≤ x := (le_max_right M L).trans ((le_max_right 100 _).trans hx)
  have hx100 : 100 ≤ x := (le_max_left 100 _).trans hx
  have hx0 : 0 < x := by omega
  have hx1 : 1 < x := by omega
  let n := x + 1
  have hnM : M ≤ n := by omega
  have hnL : L ≤ n := by omega
  have hlog1 : 1 ≤ Real.log (n:ℝ) := hL n hnL
  have hlogx0 : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hlogxn : Real.log (x:ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by exact_mod_cast hx0) (by exact_mod_cast (show x ≤ n by omega))
  obtain ⟨y,hy,hny,herr⟩ := hM n hnM
  let z := y^8
  let E := (z:ℝ)^2*(1+Real.log z)^4
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega : 0<y)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE18 : E*(Real.log (n:ℝ))^2 ≤ 18*(n:ℝ) := by
    have hstep : E*(Real.log (n:ℝ))^2 ≤ (E + 2*(y:ℝ))*(Real.log (n:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    dsimp only [E, z] at hstep
    exact hstep.trans herr
  have hy16 : (y:ℝ)^16 ≤ 18*(n:ℝ) := by
    have hh : (y:ℝ)^16 ≤ E := by
      dsimp only [E, z]
      have hlogz : 0 ≤ Real.log ((y^8:ℕ):ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow 8 y (by omega : 0 < y))
      calc (y:ℝ)^16 = ((y^8:ℕ):ℝ)^2 := by push_cast; ring
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _)
          (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+Real.log ((y^8:ℕ):ℝ)))
    calc (y:ℝ)^16 ≤ E := hh
      _ ≤ E*(Real.log (n:ℝ))^2 :=
        le_mul_of_one_le_right hE (by nlinarith [hlog1])
      _ ≤ 18*(n:ℝ) := hE18
  have hy5 : y^5 ≤ x^2 := by
    have h1 : (y:ℝ)^5 ≤ (y:ℝ)^16 :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
    have h3 : (18:ℝ)*(n:ℝ) ≤ (x:ℝ)^2 := by
      dsimp only [n]; push_cast
      have hx100' : (100:ℝ) ≤ x := by exact_mod_cast hx100
      nlinarith
    exact_mod_cast (h1.trans (hy16.trans h3))
  have hyz0 : y ≤ Nat.nthRoot 5 (x^2) := by
    by_contra! h
    have h' : x^2 < y^5 := (Nat.nthRoot_lt_iff (by decide : (5:ℕ) ≠ 0)).mp h
    omega
  let D := GoldbachSelberg.denominator 2 (wheel y) z
  have hD : 0 < D := GoldbachSelberg.denominator_pos 2 _ (dvd_refl _) (wheel_sq y) hz
  have hDA : (2/3:ℝ)*Real.log ((y:ℝ)+1) ≤ A*(2*D) := by
    have h1 : (2/3:ℝ)*Real.log ((y:ℝ)+1) ≤ A*splitMass 2 y := euler_lower y
    have h2 : splitMass 2 y ≤ 2*D := by
      dsimp only [D, z]
      exact split_retained 2 y (dvd_refl _) hy
    linarith [mul_le_mul_of_nonneg_left h2 hA.le]
  have hlogxD : Real.log (x:ℝ) ≤ 96*A*D := by
    have h3 : Real.log ((y:ℝ)+1) ≤ 3*A*D := by linarith
    linarith
  have hmain : ((n:ℝ)/D)*Real.log (x:ℝ) ≤ 96*A*(n:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hlogxD (show 0 ≤ (n:ℝ)/D by positivity)
    have hD0 : D ≠ 0 := hD.ne'
    convert H using 1
    field_simp
  have herr' : E*Real.log (x:ℝ) ≤ 18*(n:ℝ) := by
    calc E*Real.log (x:ℝ) ≤ E*Real.log (n:ℝ) := mul_le_mul_of_nonneg_left hlogxn hE
      _ ≤ E*(Real.log (n:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hlog1] : Real.log (n:ℝ) ≤ (Real.log (n:ℝ))^2) hE
      _ ≤ 18*(n:ℝ) := hE18
  let T := (Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)
  have sub : T ⊆ (range n).filter (fun t => (wheel y).Coprime (value 1 0 t)) := by
    intro k hk
    obtain ⟨hkI, hfac⟩ := Finset.mem_filter.mp hk
    have hkI' := Finset.mem_Ioc.mp hkI
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp only [n]; omega), ?_⟩
    unfold wheel
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    apply (mem_split hq).1.coprime_iff_not_dvd.mpr
    intro hd
    have Hq := Nat.minFac_le_of_dvd (mem_split hq).1.two_le hd
    have hv' : value 1 0 k = 4*k^2+1 := by unfold value; ring
    rw [hv'] at Hq
    have hqle : q ≤ y := (mem_split hq).2.1
    omega
  have hcard : (T.card : ℝ) ≤ (n:ℝ)/D + E := by
    have H : (((range n).filter fun t => (wheel y).Coprime (value 1 0 t)).card : ℝ) ≤
        (n:ℝ)/D + E := by
      dsimp only [D, E, z]
      exact direct_upper n y (y^8) hz
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans H
  have hmid : (T.card : ℝ)*Real.log (x:ℝ) ≤ (96*A+18)*(n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcard hlogx0.le
    have h2 : ((n:ℝ)/D + E)*Real.log (x:ℝ) =
        ((n:ℝ)/D)*Real.log (x:ℝ) + E*Real.log (x:ℝ) := by ring
    have h3 : 96*A*(n:ℝ) + 18*(n:ℝ) = (96*A+18)*(n:ℝ) := by ring
    linarith
  have hx1' : (1:ℝ) ≤ x := by exact_mod_cast hx1.le
  have hn2 : (n:ℝ) ≤ 2*(x:ℝ) := by
    dsimp only [n]; push_cast
    linarith
  calc (T.card : ℝ)*Real.log (x:ℝ) ≤ (96*A+18)*(n:ℝ) := hmid
    _ ≤ (96*A+18)*(2*(x:ℝ)) := mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = 2*(96*A+18)*(x:ℝ) := by ring

/-! ### The statement's sets -/

def PN (n : ℕ) : Finset ℕ := Finset.filter Nat.Prime (Finset.Ioc n (2*n))
def MN (n : ℕ) : Finset ℕ := (Finset.range (2*n)).filter (fun m => m^2+1 < 2*n)
def three (n : ℕ) : ℝ := ((PN n).card : ℝ) * ((MN n).card : ℝ)
def four (n : ℕ) : ℝ := ∑ p ∈ PN n, ∑ m ∈ MN n,
  ∑ j ∈ (Finset.range p).erase 0, Real.cos (2*Real.pi*(j:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ))
def WN (n : ℕ) : Finset ℕ := (MN n).filter (fun m => m^2+1 ∈ PN n)
def SN (n : ℕ) : Finset ℕ := (Finset.Ioc ((Nat.sqrt n)/2) (Nat.sqrt n)).filter
  (fun k => Nat.nthRoot 5 ((Nat.sqrt n)^2) < (4*k^2+1).minFac)

/-! ### The Ramanujan sum -/

lemma inner_sum (p m : ℕ) (hp : Nat.Prime p) :
    (∑ j ∈ (Finset.range p).erase 0, Real.cos (2*Real.pi*(j:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ)))
      = (if p ∣ m^2+1 then (p:ℝ) else 0) - 1 := by
  have h0 : (0:ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hsum : (∑ j ∈ (Finset.range p).erase 0, Real.cos (2*Real.pi*(j:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ)))
      + Real.cos (2*Real.pi*(0:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ)) =
      ∑ j ∈ Finset.range p, Real.cos (2*Real.pi*(j:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ)) :=
    Finset.sum_erase_add _ _ h0
  have hz : Real.cos (2*Real.pi*(0:ℝ)*((m^2+1:ℕ):ℝ)/(p:ℝ)) = 1 := by simp
  rw [hz, add_comm] at hsum
  have horth := Conjectures.QuadraticPrimes.LeventCosineOrthogonality p (m^2+1) 0 hp.pos
  dsimp only at horth
  have hcast : ((m^2+1 : ℕ) : ℝ) - (0:ℕ) = ((m^2+1 : ℕ) : ℝ) := by simp
  rw [hcast] at horth
  rw [horth] at hsum
  have hite : (if (m^2+1) % p = 0 % p then (p:ℝ) else 0) = (if p ∣ m^2+1 then (p:ℝ) else 0) := by
    simp only [Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
    rfl
  rw [hite] at hsum
  linarith

/-! ### The correction term is at most `2n * |W n|` -/

lemma four_le (n : ℕ) :
    four n ≤ -three n + (2*(n:ℝ)) * ((WN n).card : ℝ) := by
  have h1 : four n = ∑ p ∈ PN n, ∑ m ∈ MN n, ((if p ∣ m^2+1 then (p:ℝ) else 0) - 1) := by
    unfold four
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m _ => ?_
    exact inner_sum p m (Finset.mem_filter.mp hp).2
  have h2 : (∑ p ∈ PN n, ∑ m ∈ MN n, ((if p ∣ m^2+1 then (p:ℝ) else 0) - 1))
      = (∑ p ∈ PN n, ∑ m ∈ MN n, (if p ∣ m^2+1 then (p:ℝ) else 0)) - three n := by
    unfold three
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : (∑ p ∈ PN n, ∑ m ∈ MN n, (if p ∣ m^2+1 then (p:ℝ) else 0))
      ≤ ∑ m ∈ MN n, (if m^2+1 ∈ PN n then (2*(n:ℝ)) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmM : m^2+1 < 2*n := (Finset.mem_filter.mp hm).2
    have hQ : (∑ p ∈ PN n, (if p ∣ m^2+1 then (p:ℝ) else 0))
        = ∑ p ∈ (PN n).filter (fun p => p ∣ m^2+1), (p:ℝ) := by
      rw [← Finset.sum_filter]
    rw [hQ]
    have hsub : (PN n).filter (fun p => p ∣ m^2+1) ⊆ {m^2+1} := by
      intro p hp
      obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hpP
      obtain ⟨hlo, _⟩ := Finset.mem_Ioc.mp hpI
      obtain ⟨_, hmM⟩ := Finset.mem_filter.mp hm
      have hle : p ≤ m^2+1 := Nat.le_of_dvd (Nat.succ_pos _) hd
      have hlt : m^2+1 < 2*p := by omega
      have heq : m^2+1 = p := by
        obtain ⟨c, hc⟩ := hd
        have hlt2 : p * c < p * 2 := by omega
        have hc2 : c < 2 := Nat.lt_of_mul_lt_mul_left hlt2
        have hc0 : 0 < c := by
          by_contra h0
          have hz : c = 0 := by omega
          rw [hz] at hc
          omega
        have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        exact hc
      exact Finset.mem_singleton.mpr heq.symm
    rcases Finset.subset_singleton_iff.mp hsub with hQe | hQs
    · rw [hQe, Finset.sum_empty]
      split_ifs <;> norm_num
    · rw [hQs, Finset.sum_singleton]
      have hmem : m^2+1 ∈ PN n := by
        have hq : m^2+1 ∈ (PN n).filter (fun p => p ∣ m^2+1) := by
          rw [hQs]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp hq).1
      rw [if_pos hmem]
      exact_mod_cast (by omega : m^2+1 ≤ 2*n)
  have h4 : (∑ m ∈ MN n, (if m^2+1 ∈ PN n then (2*(n:ℝ)) else 0))
      = (2*(n:ℝ)) * ((WN n).card : ℝ) := by
    have hstep : ∀ m : ℕ, (if m^2+1 ∈ PN n then (2*(n:ℝ)) else 0)
        = (2*(n:ℝ)) * (if m^2+1 ∈ PN n then (1:ℝ) else 0) := by
      intro m; split_ifs <;> ring
    simp_rw [hstep, ← Finset.mul_sum, Finset.sum_boole]
    rfl
  rw [h4] at h3
  rw [h1, h2]
  linarith

/-! ### The counting lemma: `|W n|` is bounded by the sifted set -/

lemma mem_WN_even {n m : ℕ} (hn : 2 ≤ n) (hm : m ∈ WN n) : m % 2 = 0 := by
  obtain ⟨_, hP⟩ := Finset.mem_filter.mp hm
  have hprime : Nat.Prime (m^2+1) := (Finset.mem_filter.mp hP).2
  have hlo : n < m^2+1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1).1
  have hne2 : m^2+1 ≠ 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, m = 2*k+1 := ⟨m/2, by omega⟩
    have hEven : Even (m^2+1) := ⟨2*k^2+2*k+1, by rw [hk]; ring⟩
    have htwo : m^2+1 = 2 := (Nat.Prime.even_iff hprime).mp hEven
    omega

lemma WN_card_le (n : ℕ) (hn : 2 ≤ n) : (WN n).card ≤ (SN n).card + 1 := by
  set x := Nat.sqrt n
  have hx2 : x*x ≤ n := Nat.sqrt_le n
  have hx2' : n < (x+1)*(x+1) := Nat.lt_succ_sqrt n
  have hnth : Nat.nthRoot 5 (x^2) < n := by
    by_contra h
    have hle : n ≤ Nat.nthRoot 5 (x^2) := by omega
    have h5 : n^5 ≤ (Nat.nthRoot 5 (x^2))^5 := Nat.pow_le_pow_left hle 5
    have h6 : (Nat.nthRoot 5 (x^2))^5 ≤ x^2 := Nat.pow_nthRoot_le (Or.inl (by decide))
    have h7 : n^5 ≤ x^2 := le_trans h5 h6
    have h7' : n^5 ≤ n := le_trans h7 (by rw [sq]; exact hx2)
    have h8 : n < n^5 := by
      have : n^1 < n^5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      simpa using this
    omega
  have hinj : Set.InjOn (fun m : ℕ => m/2) (WN n : Set ℕ) := by
    intro m hm m' hm' heq
    dsimp only at heq
    have hm2 := mem_WN_even hn hm
    have hm2' := mem_WN_even hn hm'
    have h1 : m / 2 * 2 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm2)
    have h2 : m' / 2 * 2 = m' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm2')
    omega
  have hsub : (WN n).image (fun m => m/2) ⊆ insert (x/2) (SN n) := by
    intro kk hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hmM, hP⟩ := Finset.mem_filter.mp hm
    have hprime : Nat.Prime (m^2+1) := (Finset.mem_filter.mp hP).2
    have hlo : n < m^2+1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1).1
    have hmM' : m^2+1 < 2*n := (Finset.mem_filter.mp hmM).2
    have hme := mem_WN_even hn hm
    set k := m/2
    have hk2 : k*2 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hme)
    have hval : 4*(k*k)+1 = m^2+1 := by rw [← hk2]; ring
    have hval' : 4*k^2+1 = m^2+1 := by rw [sq]; exact hval
    have hmin : (4*k^2+1).minFac = m^2+1 := by rw [hval']; exact Nat.Prime.minFac_eq hprime
    have hfil : Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac := by rw [hmin]; omega
    have hkle : k ≤ x := by
      by_contra hgt
      have h1 : x+1 ≤ k := by omega
      have h2 : (x+1)*(x+1) ≤ k*k := Nat.mul_le_mul h1 h1
      have h3 : k*k < n := by
        have h4 : 4*(k*k)+1 < 2*n := by rw [hval]; exact hmM'
        omega
      omega
    have hkge : x/2 ≤ k := by
      have h2k : x ≤ 2*k := by
        by_contra hgt
        have h1 : 2*k+1 ≤ x := by omega
        have h2 : (2*k+1)*(2*k+1) ≤ x*x := Nat.mul_le_mul h1 h1
        have h3 : x*x ≤ 4*(k*k) := by
          have h4 : n < 4*(k*k)+1 := by rw [hval]; exact hlo
          omega
        have h4 : 4*(k*k) < (2*k+1)*(2*k+1) := by
          have : (2*k+1)*(2*k+1) = 4*(k*k) + 4*k + 1 := by ring
          omega
        omega
      omega
    by_cases hkeq : k = x/2
    · exact Finset.mem_insert.mpr (Or.inl hkeq)
    · apply Finset.mem_insert.mpr (Or.inr _)
      show k ∈ (Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hkle⟩, hfil⟩
  calc (WN n).card = ((WN n).image (fun m => m/2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (insert (x/2) (SN n)).card := Finset.card_le_card hsub
    _ ≤ (SN n).card + 1 := Finset.card_insert_le _ _

/-! ### Primes in `(n, 2n]` from the prime number theorem -/

lemma theta_diff_sum (n : ℕ) :
    Chebyshev.theta ((2*n : ℕ) : ℝ) - Chebyshev.theta ((n : ℕ) : ℝ) = ∑ p ∈ PN n, Real.log (p:ℝ) := by
  have h1 : Chebyshev.theta ((n : ℕ) : ℝ) = ∑ p ∈ n.primesLE, Real.log (p:ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log n
  have h2 : Chebyshev.theta ((2*n : ℕ) : ℝ) = ∑ p ∈ (2*n).primesLE, Real.log (p:ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log (2*n)
  rw [h1, h2, Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range]
  have hunion : (Finset.range (2*n+1)).filter Nat.Prime
      = ((Finset.range (n+1)).filter Nat.Prime) ∪ PN n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, PN, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p < n+1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hdisj : Disjoint ((Finset.range (n+1)).filter Nat.Prime) (PN n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range, PN, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

lemma theta_lb : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n:ℝ)/4 ≤ Chebyshev.theta ((2*n : ℕ) : ℝ) - Chebyshev.theta ((n : ℕ) : ℝ) := by
  have ev : ∀ᶠ x : ℝ in Filter.atTop,
      (3/4:ℝ) < Chebyshev.theta x / x ∧ Chebyshev.theta x / x < 5/4 := by
    have h := Chebyshev.tendsto_theta_div_atTop.eventually
      (Ioo_mem_nhds (a := 3/4) (b := 5/4) (x := 1) (by norm_num) (by norm_num))
    filter_upwards [h] with x hx
    exact hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max ⌈N⌉₊ 1, fun n hn => ?_⟩
  have hnN : (N:ℝ) ≤ (n:ℝ) := by
    have h1 : ⌈N⌉₊ ≤ n := (le_max_left _ _).trans hn
    have h2 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    exact h2.trans (by exact_mod_cast h1)
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h1 := (hN (n:ℝ) hnN).2
  have h2 := (hN (2*(n:ℝ)) (by linarith)).1
  have ha : (3/4:ℝ)*(2*(n:ℝ)) < Chebyshev.theta (2*(n:ℝ)) :=
    (lt_div_iff₀ (by positivity : (0:ℝ) < 2*(n:ℝ))).mp h2
  have hb : Chebyshev.theta (n:ℝ) < (5/4:ℝ)*(n:ℝ) := (div_lt_iff₀ hnpos).mp h1
  have hc : ((2*n : ℕ) : ℝ) = 2*(n:ℝ) := by push_cast; ring
  rw [hc]
  linarith

lemma card_mul_log (n : ℕ) :
    (∑ p ∈ PN n, Real.log (p:ℝ)) ≤ ((PN n).card : ℝ) * Real.log (2*(n:ℝ)) := by
  have hle : ∀ p ∈ PN n, Real.log (p:ℝ) ≤ Real.log (2*(n:ℝ)) := by
    intro p hp
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpI.2)
  calc (∑ p ∈ PN n, Real.log (p:ℝ)) ≤ ∑ _p ∈ PN n, Real.log (2*(n:ℝ)) := Finset.sum_le_sum hle
    _ = ((PN n).card : ℝ) * Real.log (2*(n:ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma MN_card_ge (n : ℕ) (hn : 2 ≤ n) : (Nat.sqrt n : ℝ) ≤ ((MN n).card : ℝ) := by
  set x := Nat.sqrt n
  have hx2 : x*x ≤ n := Nat.sqrt_le n
  have hxn : x ≤ n := Nat.sqrt_le_self n
  have hsub : Finset.range (x+1) ⊆ MN n := by
    intro m hm
    have hm1 : m ≤ x := by have := Finset.mem_range.mp hm; omega
    have hsq : m^2 ≤ x^2 := by rw [sq, sq]; exact Nat.mul_le_mul hm1 hm1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hx2' : x^2 ≤ n := by rw [sq]; exact hx2
    omega
  have hcard : (x+1) ≤ (MN n).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  exact_mod_cast (by omega : x ≤ (MN n).card)

lemma log_two_mul_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (2*(n:ℝ)) ≤ 2 * Real.log ((Nat.sqrt n : ℕ) : ℝ) + 3 := by
  set x := Nat.sqrt n
  have hx2' : n < (x+1)*(x+1) := Nat.lt_succ_sqrt n
  have hxpos : (0:ℝ) < (x:ℝ) := by
    have : 0 < x := by
      by_contra h0
      have : x = 0 := by omega
      rw [this] at hx2'
      omega
    exact_mod_cast this
  have h1 : Real.log (2*(n:ℝ)) = Real.log 2 + Real.log (n:ℝ) :=
    Real.log_mul (by norm_num) (by positivity : (n:ℝ) ≠ 0)
  have h2 : Real.log 2 ≤ 1 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (by norm_num)
  have h3 : Real.log (n:ℝ) ≤ Real.log (((x+1 : ℕ) : ℝ)^2) := by
    refine Real.log_le_log (by positivity) ?_
    have h4 : (n:ℝ) ≤ ((x+1:ℕ):ℝ)*((x+1:ℕ):ℝ) := by exact_mod_cast (le_of_lt hx2')
    have h5 : ((x+1:ℕ):ℝ)^2 = ((x+1:ℕ):ℝ)*((x+1:ℕ):ℝ) := by ring
    linarith
  have h4 : Real.log (((x+1 : ℕ) : ℝ)^2) = 2 * Real.log ((x+1 : ℕ) : ℝ) := Real.log_pow _ _
  have hx1 : (x:ℝ) + 1 = ((x+1 : ℕ) : ℝ) := by push_cast; ring
  have h5' : Real.log ((x:ℝ)+1) ≤ Real.log (x:ℝ) + 1 := by
    have h6 : Real.log ((x:ℝ)+1) = Real.log (x:ℝ) + Real.log (((x:ℝ)+1)/(x:ℝ)) := by
      rw [← Real.log_mul hxpos.ne' (by positivity)]
      congr 1
      field_simp
    have h7 : Real.log (((x:ℝ)+1)/(x:ℝ)) ≤ ((x:ℝ)+1)/(x:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h8 : ((x:ℝ)+1)/(x:ℝ) - 1 = 1/(x:ℝ) := by field_simp; ring
    have h9 : 1/(x:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hxpos]
      have : (1:ℝ) ≤ x := by
        have : 1 ≤ x := by
          by_contra h0
          have : x = 0 := by omega
          rw [this] at hx2'
          omega
        exact_mod_cast this
      linarith
    linarith
  have h5 : Real.log ((x+1 : ℕ) : ℝ) ≤ Real.log (x:ℝ) + 1 := by
    rw [← hx1]; exact h5'
  linarith

/-! ### Assembly -/

theorem main : ∃ x5 : ℝ, 0 < x5 ∧ ∀ n : ℕ, 1000000 < n → four n < (x5 - 1) * three n := by
  obtain ⟨Cs, hCs, Ns, hNs⟩ := rough_log_upper
  obtain ⟨Np, hNp⟩ := theta_lb
  set T : ℕ := max (max Np ((Ns+1)*(Ns+1))) 1000001
  set x5 : ℝ := max (2*(T:ℝ) + 2) (43 + 16*Cs)
  have hx5pos : 0 < x5 := by
    have : (0:ℝ) ≤ 2*(T:ℝ) + 2 := by positivity
    linarith [le_max_left (2*(T:ℝ)+2) (43+16*Cs)]
  refine ⟨x5, hx5pos, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  by_cases hT : n ≤ T
  · -- the finitely many `n` below the thresholds: the trivial bound
    have hfour := four_le n
    have hW : (WN n).card ≤ (MN n).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hP1 : 1 ≤ (PN n).card := by
      obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp⟩⟩
    have hM1 : 0 < (MN n).card := by
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      show 1^2+1 < 2*n
      omega
    have hx5 : (2*(n:ℝ)) < x5 := by
      have h1 : (n:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT
      have h2 : (2*(T:ℝ)+2) ≤ x5 := le_max_left _ _
      linarith
    have hkey : (2*(n:ℝ)) * ((WN n).card : ℝ) < x5 * three n := by
      have a : ((WN n).card : ℝ) ≤ ((MN n).card : ℝ) := by exact_mod_cast hW
      have b : (1:ℝ) ≤ ((PN n).card : ℝ) := by exact_mod_cast hP1
      have c : (0:ℝ) ≤ ((MN n).card : ℝ) := by exact_mod_cast (Nat.zero_le _)
      have d : (0:ℝ) < ((MN n).card : ℝ) := by exact_mod_cast hM1
      have e : (2*(n:ℝ)) * ((MN n).card : ℝ) < (x5 * ((PN n).card : ℝ)) * ((MN n).card : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ d
        nlinarith
      calc (2*(n:ℝ)) * ((WN n).card : ℝ)
          ≤ (2*(n:ℝ)) * ((MN n).card : ℝ) := mul_le_mul_of_nonneg_left a (by positivity)
        _ < (x5 * ((PN n).card : ℝ)) * ((MN n).card : ℝ) := e
        _ = x5 * three n := by unfold three; ring
    linarith
  · -- the asymptotic range
    have hnT : T < n := Nat.lt_of_not_le hT
    have hnNp : Np ≤ n := (le_max_left Np _).trans ((le_max_left _ _).trans (le_of_lt hnT))
    have hnsq : (Ns+1)*(Ns+1) ≤ n :=
      (le_max_right Np _).trans ((le_max_left _ _).trans (le_of_lt hnT))
    have hn1M : 1000001 ≤ n := (le_max_right _ _).trans (le_of_lt hnT)
    set x := Nat.sqrt n
    have hx2 : x*x ≤ n := Nat.sqrt_le n
    have hx2' : n < (x+1)*(x+1) := Nat.lt_succ_sqrt n
    have hxNs : Ns ≤ x := by
      by_contra h
      have h1 : x+1 ≤ Ns := by omega
      have h2 : (x+1)*(x+1) ≤ (Ns+1)*(Ns+1) :=
        Nat.mul_le_mul (by omega : x+1 ≤ Ns+1) (by omega : x+1 ≤ Ns+1)
      omega
    have hx1000 : 1000 ≤ x := by
      by_contra h
      have h1 : (x+1)*(x+1) ≤ 1000*1000 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hxpos : (0:ℝ) < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hx1 : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hWcard : (WN n).card ≤ (SN n).card + 1 := WN_card_le n hn2
    have hSlog : ((SN n).card : ℝ) * Real.log (x:ℝ) ≤ Cs * (x:ℝ) := hNs x hxNs
    have hθ := hNp n hnNp
    have hsum := theta_diff_sum n
    have hcard := card_mul_log n
    have hPN : (n:ℝ)/4 ≤ ((PN n).card : ℝ) * Real.log (2*(n:ℝ)) := by linarith
    have hM : (x:ℝ) ≤ ((MN n).card : ℝ) := MN_card_ge n hn2
    have hlog := log_two_mul_le n hn2
    have hlogx : Real.log (x:ℝ) ≤ (x:ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hxpos) (by linarith)
    have hS : ((SN n).card : ℝ) ≤ (x:ℝ) := by
      have h1 : (SN n).card ≤ (Finset.Ioc (x/2) x).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Ioc (x/2) x).card ≤ x := by rw [Nat.card_Ioc]; omega
      exact_mod_cast (le_trans h1 h2)
    have hL : 8 * Real.log (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) ≤ (42 + 16*Cs) * (x:ℝ) := by
      have hp1 : (0:ℝ) ≤ 1 + ((SN n).card : ℝ) := by positivity
      calc 8 * Real.log (2*(n:ℝ)) * (1 + ((SN n).card : ℝ))
          ≤ 8 * (2*Real.log (x:ℝ) + 3) * (1 + ((SN n).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hp1
        _ = 16 * Real.log (x:ℝ) + 16 * (((SN n).card : ℝ) * Real.log (x:ℝ))
              + 24 + 24 * ((SN n).card : ℝ) := by ring
        _ ≤ 16 * (x:ℝ) + 16 * (Cs * (x:ℝ)) + 24 + 24 * (x:ℝ) := by linarith
        _ = (40 + 16*Cs) * (x:ℝ) + 24 := by ring
        _ ≤ (42 + 16*Cs) * (x:ℝ) := by
            have : (24:ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast (by omega : 24 ≤ 2*x)
            linarith
    have hx5' : (42 + 16*Cs) * (x:ℝ) < x5 * (x:ℝ) := by
      refine mul_lt_mul_of_pos_right ?_ hxpos
      linarith [le_max_right (2*(T:ℝ)+2) (43+16*Cs)]
    have hL' : 8 * Real.log (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) < x5 * (x:ℝ) :=
      lt_of_le_of_lt hL hx5'
    have hmul : (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) * (4*Real.log (2*(n:ℝ)))
        < x5 * (n:ℝ) * (x:ℝ) := by
      calc (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) * (4*Real.log (2*(n:ℝ)))
          = (n:ℝ) * (8 * Real.log (2*(n:ℝ)) * (1 + ((SN n).card : ℝ))) := by ring
        _ < (n:ℝ) * (x5 * (x:ℝ)) := mul_lt_mul_of_pos_left hL' (by positivity)
        _ = x5 * (n:ℝ) * (x:ℝ) := by ring
    have hstep : x5 * (n:ℝ) * (x:ℝ) ≤ (x5 * ((PN n).card : ℝ) * (x:ℝ)) * (4*Real.log (2*(n:ℝ))) := by
      have h1 : (n:ℝ) ≤ 4 * ((PN n).card : ℝ) * Real.log (2*(n:ℝ)) := by linarith
      have h2 : (0:ℝ) ≤ x5 * (x:ℝ) := by positivity
      calc x5 * (n:ℝ) * (x:ℝ) = (x5 * (x:ℝ)) * (n:ℝ) := by ring
        _ ≤ (x5 * (x:ℝ)) * (4 * ((PN n).card : ℝ) * Real.log (2*(n:ℝ))) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = (x5 * ((PN n).card : ℝ) * (x:ℝ)) * (4*Real.log (2*(n:ℝ))) := by ring
    have hcomb : (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) * (4*Real.log (2*(n:ℝ)))
        < (x5 * ((PN n).card : ℝ) * (x:ℝ)) * (4*Real.log (2*(n:ℝ))) := lt_of_lt_of_le hmul hstep
    have hLpos : (0:ℝ) < 4*Real.log (2*(n:ℝ)) := by
      have hn1 : (1:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
      have : (0:ℝ) < Real.log (2*(n:ℝ)) := Real.log_pos (by linarith)
      linarith
    have hsmall : (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) < x5 * ((PN n).card : ℝ) * (x:ℝ) :=
      lt_of_mul_lt_mul_right hcomb hLpos.le
    have hkey : (2*(n:ℝ)) * ((WN n).card : ℝ) < x5 * three n := by
      have a : ((WN n).card : ℝ) ≤ 1 + ((SN n).card : ℝ) := by
        have : ((WN n).card : ℝ) ≤ ((SN n).card : ℝ) + 1 := by exact_mod_cast hWcard
        linarith
      have b : (2*(n:ℝ)) * ((WN n).card : ℝ) ≤ (2*(n:ℝ)) * (1 + ((SN n).card : ℝ)) :=
        mul_le_mul_of_nonneg_left a (by positivity)
      have c : x5 * ((PN n).card : ℝ) * (x:ℝ) ≤ x5 * ((PN n).card : ℝ) * ((MN n).card : ℝ) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      unfold three
      linarith
    have hfour := four_le n
    linarith

theorem refutation :
    ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1));
       have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2};
       have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card;
       have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5);
       ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ x7 ≤ (1000000 : ℕ), ∃ (x9 : ℕ), x7 < x9 ∧ -((1 : ℝ) - x5) * x3 x9 ≤ x4 x9) := by
  intro h
  obtain ⟨x5, hx5, hmain⟩ := main
  have h := h x5 hx5 1000000 (le_refl _)
  obtain ⟨x9, hx9, hineq⟩ := h
  have hlt := hmain x9 (by omega)
  have hineq' : -(1 - x5) * three x9 ≤ four x9 := by
    dsimp only at hineq
    exact hineq
  have heq : -(1 - x5) * three x9 = (x5 - 1) * three x9 := by ring
  linarith

end

end RefuteEda2b98592c1a19703b061ba

open RefuteEda2b98592c1a19703b061ba in
theorem Conjectures.Cuts.Refutef7def2661954809380a5bde7 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5); ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ x7 ≤ (1000000 : ℕ), ∃ (x9 : ℕ), x7 < x9 ∧ -((1 : ℝ) - x5) * x3 x9 ≤ x4 x9) := by
  first
  | exact RefuteEda2b98592c1a19703b061ba.refutation
  | exact RefuteEda2b98592c1a19703b061ba.main
  | exact RefuteEda2b98592c1a19703b061ba.log_two_mul_le
  | exact RefuteEda2b98592c1a19703b061ba.MN_card_ge
  | exact RefuteEda2b98592c1a19703b061ba.card_mul_log
  | exact RefuteEda2b98592c1a19703b061ba.theta_lb
  | exact RefuteEda2b98592c1a19703b061ba.theta_diff_sum
  | exact RefuteEda2b98592c1a19703b061ba.WN_card_le
  | exact RefuteEda2b98592c1a19703b061ba.mem_WN_even
  | exact RefuteEda2b98592c1a19703b061ba.four_le
  | exact RefuteEda2b98592c1a19703b061ba.inner_sum
  | exact RefuteEda2b98592c1a19703b061ba.rough_log_upper

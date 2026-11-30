import Mathlib
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven
import Conjectures.Goldbach.PandingEndpointBound

/-!
# Blueprint for `Conjectures.Cuts.Taskb75b545d7940d82a39a60d3e`

Short-interval sifting lower bound (route `farey-inverse-sieve`).

The target says: there are `c > 0` and `N₀` such that for every even `N ≥ N₀` and every window
`[A, A+H]` with `2A ≤ N`, `A+H ≤ N`, `N^(817/1000) ≤ H` and (`A = 0` or `N^(697/800) ≤ H`), the
number of primes `p ∈ [A, A+H]` whose complement `N-p` is `≥ 2` and has no prime factor `q` with
`q^10 ≤ N` is at least `c · C₀ · D(N) · H / (log N)²`.

The proof is a dimension-one Rosser lower-bound sieve (level `D = N^(11/50)`, cutoff
`z = D^(5/11) ≥ N^(1/10)`) applied to the sequence `N - p`, `p ∈ [A', A'+H']` prime, in the
sub-window `A' = max A ((H+1)/2)`, `H' = H/2`.  Its only analytic input is a pointwise
short-interval Bombieri–Vinogradov at level `X^(3/10)` for windows `X^(87125/100000) ≤ 2H`,
which is exactly the window exponent `697/800 = 87125/100000` of the statement.

Helpers
* `uniform_character_transport` : the non-principal character part of the retuned BV (level `3/10`,
  window exponent `87125/100000`); the corpus only has `5/32` with window exponent `2/3`.
* `exceptional_cost`            : the cost of the exceptional (Landau–Page) character.
* `short_bv`                    : the two previous helpers give the retuned BV with saving `log^5`.
* `sieve_sifted_lower`          : the Rosser lower sieve + BV gives a lower bound for the number of
  sieved primes of the sub-window (`c · D(N) · H / (log N)²`).
* `rough_transfer`              : sieved primes of the sub-window are rough primes of the window, up
  to `O(log N)` exceptions, which the main term absorbs.
* `C0_le_one`                   : `C₀ ≤ 1` (proved here), used to insert the twin-prime constant.
-/

/-! ### Shared definitions -/

/-- The Goldbach singular-series factor `D(N) = ∏_{q | N, q > 2} (q-1)/(q-2)`. -/
noncomputable def Taskb75b545d7940d82a39a60d3e_Dprod (N : ℕ) : ℝ :=
  ∏ q ∈ N.primeFactors with 2 < q, ((q : ℝ) - 1) / ((q : ℝ) - 2)

/-- The sieving primes: odd primes `q < z` that do not divide `N`. -/
def Taskb75b545d7940d82a39a60d3e_sievePrimes (N z : ℕ) : Finset ℕ :=
  ((Finset.Ico 3 z).filter Nat.Prime).filter (fun q => ¬ q ∣ N)

/-- The product of the sieving primes. -/
def Taskb75b545d7940d82a39a60d3e_primorial (N z : ℕ) : ℕ :=
  ∏ q ∈ Taskb75b545d7940d82a39a60d3e_sievePrimes N z, q

/-- The level of distribution `D = ⌊N^(11/50)⌋ + 1`. -/
noncomputable def Taskb75b545d7940d82a39a60d3e_level (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (11 / 50 : ℝ)⌋₊ + 1

/-- The sieving cutoff `z = ⌈D^(5/11)⌉ ≥ N^(1/10)`. -/
noncomputable def Taskb75b545d7940d82a39a60d3e_cut (N : ℕ) : ℕ :=
  ⌈(Taskb75b545d7940d82a39a60d3e_level N : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊

/-- The sieved primes of the window `(A, A+H]`: `p` prime with `N - p` coprime to the primorial. -/
noncomputable def Taskb75b545d7940d82a39a60d3e_sifted (N A H : ℕ) : Finset ℕ :=
  ((Finset.Ioc A (A + H)).filter (fun p => Nat.Prime p)).filter
    (fun p => (N - p).Coprime
      (Taskb75b545d7940d82a39a60d3e_primorial N (Taskb75b545d7940d82a39a60d3e_cut N)))

theorem Taskb75b545d7940d82a39a60d3e_Dprod_nonneg (N : ℕ) :
    0 ≤ Taskb75b545d7940d82a39a60d3e_Dprod N := by
  apply Finset.prod_nonneg
  intro q hq
  have hq2 : 2 < q := (Finset.mem_filter.mp hq).2
  have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  exact div_nonneg (by linarith) (by linarith)

/-! ### Helpers -/

-- @helper Taskb75b545d7940d82a39a60d3e_uniform_character_transport
section Taskb75b545d7940d82a39a60d3e_uniform_character_transport_aux_sec
namespace Taskb75b545d7940d82a39a60d3e_uniform_character_transport_aux

open Complex Finset Filter MeasureTheory OAI.Ostmann V1e V6i V7e
open GoldbachCentralSeven GoldbachCentralSeven.Density
open scoped BigOperators Interval Classical
open scoped Topology

/-! ### Retuned damping -/

noncomputable def dampθ (X T : ℝ) : ℝ := min 1 (X^(12875/100000:ℝ)/T)

lemma dampθ_nonneg {X T : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) : 0 ≤ dampθ X T :=
  le_min zero_le_one (div_nonneg (Real.rpow_nonneg hX _) hT)

lemma damped_powerθ {X T A e : ℝ} (hX : 0 < X) (hT : 0 < T) (hA : 0 ≤ A)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    dampθ X T * (A*T)^e ≤ (A*X^(12875/100000:ℝ))^e := by
  let D := X^(12875/100000:ℝ)
  have hD : 0 < D := Real.rpow_pos_of_pos hX _
  by_cases h : T ≤ D
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
      (min_le_left _ _)).trans (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left h hA) he)
  have hu : 1 ≤ T/D := (one_le_div hD).mpr (le_of_not_ge h)
  have hid : A*T = (A*D)*(T/D) := by field_simp
  have hp := Real.rpow_le_self_of_one_le hu he1
  calc
    _ ≤ (D/T)*(A*T)^e := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = (D/T)*((A*D)^e*(T/D)^e) := by rw [hid,Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (D/T)*((A*D)^e*(T/D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by change _ = (A*D)^e; field_simp

/-! ### Retuned increment -/

theorem increment_minθ {X u H T : ℝ} {ρ : ℂ} (hX : 2 ≤ X)
    (hu : X/2 ≤ u) (hu' : u ≤ 2*X) (hH : 0 ≤ H) (hH' : H ≤ X)
    (hHscale : X^(87125/100000:ℝ) ≤ 2*H) (hT : 2 ≤ T)
    (hγ : T=2 ∨ T/2 ≤ |ρ.im|) (hβ : 0 < ρ.re) (hβ' : ρ.re ≤ 1) :
    ‖Ve u H ρ‖ ≤ 24*H*(min 1 (X^(12875/100000:ℝ)/T)*X^(ρ.re-1)) := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hw := Real.rpow_nonneg hx.le (ρ.re-1)
  have hlow := GoldbachOC103.fixed_increment_weight_bound X u H ρ hX hu hH hβ hβ'
  by_cases h : 1 ≤ X^(12875/100000:ℝ)/T
  · rw [min_eq_left h, one_mul]
    exact hlow.trans (by nlinarith only [mul_nonneg hH hw])
  rw [min_eq_right (le_of_not_ge h)]
  rcases hγ with rfl|hγ
  · have hg := Real.one_le_rpow (show 1 ≤ X by linarith) (by norm_num : 0 ≤ (12875/100000:ℝ))
    have hsmall : (1/2:ℝ)*(H*X^(ρ.re-1)) ≤ (X^(12875/100000:ℝ)/2)*(H*X^(ρ.re-1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hH hw)
    exact hlow.trans (by nlinarith only [hsmall, mul_nonneg hH hw])
  · have hi := GoldbachCentralSeven.Kernel.increment_height hX hu hu' hH hH' ht hγ hβ.le hβ'
    apply hi.trans
    have hid : X^ρ.re = X^(87125/100000:ℝ)*X^(12875/100000:ℝ)*X^(ρ.re-1) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
    rw [hid]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHscale
      (Real.rpow_nonneg hx.le (12875/100000:ℝ))) hw
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ 12*(2*H*X^(12875/100000:ℝ)*X^(ρ.re-1)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by field_simp
                  ring

/-! ### Retuned exponent inequalities -/

theorem medium_strip_marginθ {r t σ : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 3/10) (ht : t ≤ 12875/100000+1/1024)
    (hσlo : 1/2 ≤ σ) (hσhi : σ ≤ 7/8) :
    GoldbachCentralSeven.Density.exponent r t σ ≤ -(1/1024) := by
  let u := 1-σ
  have hu : (1:ℝ)/8 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ (1:ℝ)/2 := by dsimp [u]; linarith
  have h0 : 0 ≤ u := by linarith
  have hid := GoldbachCentralSeven.Density.exponent_identity r t u h0
  rw [show 1-u = σ by dsimp [u]; ring] at hid
  apply le_of_mul_le_mul_right (a := 1+u) _ (by linarith)
  rw [hid]
  have ht' : 3*t-1 ≤ 3*(12875/100000+1/1024)-1 := by linarith
  have htprod := mul_le_mul_of_nonneg_right ht' h0
  by_cases hsign : 5*u-1 ≤ 0
  · have hrprod := mul_nonpos_of_nonneg_of_nonpos hr0 hsign
    nlinarith only [hrprod, htprod, hu, hu', mul_nonneg h0 (sub_nonneg.mpr hu)]
  · have hrprod := mul_le_mul_of_nonneg_right hr (le_of_not_ge hsign)
    nlinarith only [hrprod, htprod, hu', sq_nonneg (u-9/20)]

theorem individual_small_conductorθ {u r t : ℝ} (hu : 0 ≤ u) (hr : r ≤ u/256)
    (ht : t ≤ 12875/100000+1/1024) :
    7*r+((23/8:ℝ)*t-1)*u ≤ -u/128 := by
  have h := mul_le_mul_of_nonneg_right ht hu
  nlinarith only [h,hr,hu]

theorem mixed_larger_conductorθ {u r t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/8)
    (hr : u/256 ≤ r) (ht : t ≤ 12875/100000+1/1024) :
    GoldbachCentralSeven.Density.exponent r t (1-u) ≤ -u/1152 := by
  apply le_of_mul_le_mul_right (a := 1+u) _ (by linarith)
  rw [GoldbachCentralSeven.Density.exponent_identity _ _ _ hu]
  have h1 := mul_le_mul_of_nonpos_right hr (show 5*u-1 ≤ 0 by linarith)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 3*t-1 ≤ 3*(12875/100000+1/1024)-1) hu
  nlinarith only [h1,h2,hu,sq_nonneg u]

theorem hybrid_near_one_exponentθ {σ r t : ℝ} (hσ : 7/8 ≤ σ) (hσ' : σ ≤ 1)
    (ht : t ≤ 12875/100000+1/1024) :
    min (7*r+((23/8:ℝ)*t-1)*(1-σ)) (GoldbachCentralSeven.Density.exponent r t σ) ≤
      -(1-σ)/1152 := by
  have hu : 0 ≤ 1-σ := by linarith
  have hu' : 1-σ ≤ 1/8 := by linarith
  by_cases hr : r ≤ (1-σ)/256
  · exact (min_le_left ..).trans
      ((individual_small_conductorθ hu hr ht).trans (by linarith))
  · exact (min_le_right ..).trans (by
      simpa only [sub_sub_cancel] using
        mixed_larger_conductorθ hu hu' (le_of_not_ge hr) ht)


/-! ### Retuned weighted bins -/

theorem weighted_binθ {ι : Type*} (F : Finset ι) (R : ι → Finset ℕ)
    (β : ι → ℕ → ℝ) (q : ι → ℕ) (Q : ℕ) {X r T σ w C : ℝ}
    (hX : 1 < X) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 3/10)
    (hT : 2 ≤ T) (hT' : T ≤ X^2) (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 1)
    (hQpos : 1 ≤ Q) (hQu : (Q:ℝ) ≤ X^r) (hQl : X^r ≤ 2*(Q:ℝ))
    (hq : ∀ j ∈ F, Q ≤ 2*q j)
    (hcount : (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ)) ≤
      C*((Q:ℝ)^2*T)^(3*(1-σ)/(2-σ))*(Real.log ((Q:ℝ)*T))^13) :
    (∑ j ∈ F, ∑ i ∈ (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w),
      dampθ X T * X^(β j i-1)/(q j:ℝ)) ≤
      4*C*X^(exponent r (12875/100000) σ + w)*(3*Real.log X)^13 := by
  have hx : 0 < X := by linarith
  let e := 3*(1-σ)/(2-σ)
  have he : 0 ≤ e := div_nonneg (by linarith) (by linarith)
  have he1 : e ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2-σ)).mpr (by linarith)
  have hbase : 0 < X^r := Real.rpow_pos_of_pos hx _
  have hQ1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQpos
  have hL : 0 ≤ Real.log ((Q:ℝ)*T) := Real.log_nonneg (by nlinarith)
  have hQX : (Q:ℝ) ≤ X := hQu.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le (by linarith : r ≤ 1))
  have hLog : Real.log ((Q:ℝ)*T) ≤ 3*Real.log X := by
    calc
      _ ≤ Real.log (X^3) := Real.log_le_log (by positivity) (by
        calc
          (Q:ℝ)*T ≤ X*X^2 := mul_le_mul hQX hT' (by linarith) hx.le
          _ = X^3 := by ring)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hd := dampθ_nonneg hx.le (by linarith : 0 ≤ T)
  have hp : dampθ X T * ((Q:ℝ)^2*T)^e ≤ X^((2*r+12875/100000)*e) := by
    refine (damped_powerθ hx (by linarith) (sq_nonneg _) he he1).trans ?_
    rw [Real.rpow_mul hx.le,Real.rpow_add hx,mul_comm (2:ℝ) r,Real.rpow_mul hx.le,Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hQu 2) (by positivity)) he
  have hcnt : dampθ X T * (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ)) ≤
      C*X^((2*r+12875/100000)*e)*(3*Real.log X)^13 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount hd
      _ = C * (dampθ X T * ((Q:ℝ)^2*T)^e) * (Real.log ((Q:ℝ)*T))^13 := by dsimp [e]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp hC)
        (pow_le_pow_left₀ hL hLog 13) (pow_nonneg hL _) (by positivity)
  let K := 4*X^(σ+w-1-r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk (j : ι) (hj : j ∈ F) (i : ℕ) (hi : β j i ≤ σ+w) : X^(β j i-1)/(q j:ℝ) ≤ K := by
    have hq' : (Q:ℝ) ≤ 2*(q j:ℝ) := by exact_mod_cast hq j hj
    have hqpos : 0 < (q j:ℝ) := by linarith
    have hratio : X^r ≤ 4*(q j:ℝ) := by linarith
    have ha := Real.rpow_le_rpow_of_exponent_le hX.le (sub_le_sub_right hi 1)
    apply (div_le_iff₀ hqpos).mpr
    refine ha.trans ?_
    dsimp [K]
    rw [Real.rpow_sub hx (σ+w-1) r, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hbase]
    nlinarith only [mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx.le (σ+w-1))]
  calc
    _ ≤ ∑ j ∈ F, (dampθ X T*K)*(((R j).filter (fun i => σ ≤ β j i)).card : ℝ) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _i ∈ (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w), dampθ X T*K := by
          apply sum_le_sum
          intro i hi
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hk j hj i (mem_filter.mp hi).2.2) hd
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [mul_comm (dampθ X T*K)]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hd hK)
          exact_mod_cast card_le_card
            (show (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w) ⊆
                (R j).filter (fun i => σ ≤ β j i) from fun i hi =>
              mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
    _ = K * (dampθ X T * (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ))) := by
      rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcnt hK
    _ = _ := by
      have hh : exponent r (12875/100000) σ+w =
          σ+w-1-r+(2*r+12875/100000)*e := by dsimp [exponent,e]; ring
      rw [hh,Real.rpow_add hx]
      dsimp [K]; ring

theorem individual_weighted_binθ {ι : Type*} (F : Finset ι) (R : ι → Finset ℕ)
    (β : ι → ℕ → ℝ) (q : ι → ℕ) (Q : ℕ) {X r T σ w C : ℝ}
    (hX : 1 < X) (hL : 1 ≤ Real.log X) (hC : 0 ≤ C)
    (hT : 2 ≤ T) (hT' : T ≤ X^2) (hσ : 7/8 ≤ σ) (hσ' : σ ≤ 1)
    (hQpos : 1 ≤ Q) (hQu : (Q:ℝ) ≤ X^r) (hQl : X^r ≤ 2*(Q:ℝ))
    (hq : ∀ j ∈ F, Q ≤ 2*q j)
    (hcount : (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ)) ≤
      C*(Q:ℝ)^8*T^((23/8:ℝ)*(1-σ))*(Real.log T)^11) :
    (∑ j ∈ F, ∑ i ∈ (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w),
      dampθ X T * X^(β j i-1)/(q j:ℝ)) ≤
      4*C*X^(7*r+((23/8:ℝ)*(12875/100000)-1)*(1-σ)+w)*(3*Real.log X)^13 := by
  have hx := zero_lt_one.trans hX
  have hbase := Real.rpow_pos_of_pos hx r
  have hQ1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQpos
  let e := (23/8:ℝ)*(1-σ)
  have he : 0 ≤ e := by dsimp [e]; nlinarith
  have he' : e ≤ 1 := by dsimp [e]; nlinarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogTX : Real.log T ≤ 3*Real.log X := by
    have hh := Real.log_le_log (by linarith : 0<T) hT'
    rw [Real.log_pow] at hh; norm_num at hh; linarith
  have hLogs : (Real.log T)^11 ≤ (3*Real.log X)^13 :=
    (pow_le_pow_left₀ hlogT hlogTX 11).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 3*Real.log X) (by decide))
  have hd := dampθ_nonneg hx.le (by linarith : 0 ≤ T)
  have hp : dampθ X T*T^e ≤ X^((12875/100000:ℝ)*e) := by
    simpa only [one_mul, Real.rpow_mul hx.le] using
      damped_powerθ hx (by linarith) zero_le_one he he'
  have hmod : (Q:ℝ)^8 ≤ X^(8*r) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQu 8
    rw [mul_comm (8:ℝ) r, Real.rpow_mul hx.le, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    exact hh
  have hcnt : dampθ X T * (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ)) ≤
      C*X^(8*r+(12875/100000:ℝ)*e)*(3*Real.log X)^13 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount hd
      _ = C*((Q:ℝ)^8 * (dampθ X T*T^e))*(Real.log T)^11 := by dsimp [e]; ring
      _ ≤ C*(X^(8*r)*X^((12875/100000:ℝ)*e))*(3*Real.log X)^13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hmod hp (by positivity)
          (by positivity)) hC) hLogs (pow_nonneg hlogT _) (by positivity)
      _ = _ := by rw [Real.rpow_add hx]
  let K := 4*X^(σ+w-1-r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk (j : ι) (hj : j ∈ F) (i : ℕ) (hi : β j i ≤ σ+w) : X^(β j i-1)/(q j:ℝ) ≤ K := by
    have hq' : (Q:ℝ) ≤ 2*(q j:ℝ) := by exact_mod_cast hq j hj
    have hqpos : 0 < (q j:ℝ) := by linarith
    have hratio : X^r ≤ 4*(q j:ℝ) := by linarith
    have ha := Real.rpow_le_rpow_of_exponent_le hX.le (sub_le_sub_right hi 1)
    apply (div_le_iff₀ hqpos).mpr
    refine ha.trans ?_
    dsimp [K]
    rw [Real.rpow_sub hx (σ+w-1) r, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hbase]
    nlinarith only [mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx.le (σ+w-1))]
  calc
    _ ≤ ∑ j ∈ F, (dampθ X T*K)*(((R j).filter (fun i => σ ≤ β j i)).card : ℝ) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _i ∈ (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w), dampθ X T*K := by
          apply sum_le_sum
          intro i hi
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hk j hj i (mem_filter.mp hi).2.2) hd
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [mul_comm (dampθ X T*K)]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hd hK)
          exact_mod_cast card_le_card
            (show (R j).filter (fun i => σ ≤ β j i ∧ β j i ≤ σ+w) ⊆
                (R j).filter (fun i => σ ≤ β j i) from fun i hi =>
              mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
    _ = K * (dampθ X T * (∑ j ∈ F, (((R j).filter (fun i => σ ≤ β j i)).card : ℝ))) := by
      rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcnt hK
    _ = _ := by
      have hh : 7*r+((23/8:ℝ)*(12875/100000)-1)*(1-σ)+w =
          σ+w-1-r+(8*r+(12875/100000)*e) := by dsimp [e]; ring
      rw [hh,Real.rpow_add hx (σ+w-1-r) (8*r+(12875/100000)*e)]
      dsimp [K]; ring

private theorem individual_jointθ {r σ : ℝ} (hσ : σ ≤ 1) (hr : r ≤ (1-σ)/256) :
    7*r+((23/8:ℝ)*(12875/100000)-1)*(1-σ) ≤ -r/16-(1-σ)/2048 := by linarith

private theorem mixed_jointθ {r σ : ℝ} (hσ : 7/8 ≤ σ) (hσ' : σ ≤ 1) (hr : (1-σ)/256 ≤ r) :
    exponent r (12875/100000) σ ≤ -r/16-(1-σ)/2048 := by
  let u := 1-σ
  have hu : 0 ≤ u := by dsimp [u];linarith
  have hu' : u ≤ 1/8 := by dsimp [u];linarith
  have hmul := mul_le_mul_of_nonpos_right
    (show u/256 ≤ r from hr) (show 5*u-1+(1+u)/16 ≤ 0 by linarith)
  have hi := exponent_identity r (12875/100000) u hu
  rw [show 1-u=σ by dsimp [u];ring] at hi
  change exponent r (12875/100000) σ ≤ -r/16-u/2048
  apply le_of_mul_le_mul_right (a := 1+u) _ (by linarith)
  rw [hi]
  nlinarith only [hmul,hu,sq_nonneg u]

theorem hybrid_actual_binθ {K T₀ : ℝ} (hK : 0 < K)
    (hs : GoldbachCentralSeven.Jensen.UniformSliceInput K T₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₁ : ℝ, ∀ (X r T σ w : ℝ) (Q : ℕ) (F : Finset PrimitiveComplexCharacter),
      1 < X → 1 ≤ Real.log X → 0 ≤ r → r ≤ 3/10 → T₁ ≤ T → T ≤ X^2 →
      7/8 ≤ σ → σ ≤ 1 → 1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, ∑ i ∈ ((V1 χ).V14 T).filter (fun i =>
          σ ≤ ((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re ≤ σ+w),
          dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
        C*X^(-r/16-(1-σ)/2048+w)*(3*Real.log X)^13 := by
  obtain ⟨A, hA, U, hInd⟩ := GoldbachCentralSeven.Jensen.uniform_character_density_of_slices hK hs
  obtain ⟨B, hB, hMix⟩ := V1f0
  refine ⟨4*(A+B), by positivity, max 2 U, ?_⟩
  intro X r T σ w Q F hX hL hr hr' hT hTX hσ hσ' hQ hQu hQl hF
  have ht := (le_max_left 2 U).trans hT
  have hβ : 1/2 ≤ σ := by linarith
  have hLs : 0 ≤ (3*Real.log X)^13 := by positivity
  by_cases hsmall : r ≤ (1-σ)/256
  · have hcard : (F.card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast V14i F Q (fun χ hχ => (hF χ hχ).1)
    have hcnt :
        (∑ χ ∈ F, ((V1 χ).count σ T:ℝ)) ≤ A*(Q:ℝ)^8*T^((23/8:ℝ)*(1-σ))*(Real.log T)^11 := by
      calc
        _ ≤ ∑ _χ ∈ F, A*(Q:ℝ)^6*T^((23/8:ℝ)*(1-σ))*(Real.log T)^11 := by
          refine sum_le_sum fun χ hχ =>
            (hInd χ T σ ((le_max_right 2 U).trans hT) hβ hσ').trans ?_
          have hc : (χ.modulus:ℝ) ≤ Q := by exact_mod_cast (hF χ hχ).1
          have hl := Real.log_nonneg (by linarith : 1 ≤ T)
          gcongr
        _ = (F.card:ℝ)*(A*(Q:ℝ)^6*T^((23/8:ℝ)*(1-σ))*(Real.log T)^11) := by simp
        _ ≤ (Q:ℝ)^2*(A*(Q:ℝ)^6*T^((23/8:ℝ)*(1-σ))*(Real.log T)^11) := by
          have hl := Real.log_nonneg (by linarith : 1 ≤ T)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    refine (individual_weighted_binθ F (fun χ => (V1 χ).V14 T) (fun χ i => ((V1 χ).zeros i).re)
      PrimitiveComplexCharacter.modulus Q hX hL hA.le ht hTX hσ hσ' hQ hQu hQl
      (fun χ hχ => (hF χ hχ).2) hcnt (w := w)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hLs
    apply mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hX.le
      (add_le_add (individual_jointθ hσ' hsmall) le_rfl)) <;> positivity
  · refine (weighted_binθ F (fun χ => (V1 χ).V14 T) (fun χ i => ((V1 χ).zeros i).re)
      PrimitiveComplexCharacter.modulus Q hX hB.le hr hr' ht hTX hβ hσ' hQ hQu hQl
      (fun χ hχ => (hF χ hχ).2) (hMix Q hQ T σ ht hβ hσ' F (fun χ hχ => (hF χ hχ).1))
      (w := w)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hLs
    apply mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hX.le
      (add_le_add (mixed_jointθ hσ hσ' (le_of_not_ge hsmall)) le_rfl)) <;> positivity

/-! ### Retuned height strips -/

theorem actual_low_all_heightsθ :
    ∃ C : ℝ, 0 < C ∧ ∀ (X r T : ℝ) (Q : ℕ) (F : Finset PrimitiveComplexCharacter),
      2 ≤ X → 0 ≤ r → r ≤ 3/10 → 2 ≤ T → T ≤ X^2 →
      1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, ∑ i ∈ ((V1 χ).V14 T).filter (fun i => ((V1 χ).zeros i).re ≤ 1/2),
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          C*X^(-(1/96:ℝ))*Real.log X := by
  let K := 32 / Real.log (14/13:ℝ)
  have hK : 0 < K := div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨16*K,by positivity,?_⟩
  intro X r T Q F hX hr hr' ht ht' hQ hQu hQl hF
  have hx : 1 < X := by linarith
  have hp : 0 < X := by linarith
  have hl := Real.log_pos hx
  have hD := dampθ_nonneg hp.le (by linarith : 0 ≤ T)
  have hqr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQX : (Q:ℝ) ≤ X := hQu.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : r ≤ 1))
  have hlog : Real.log ((Q:ℝ)*(T+2)) ≤ 4*Real.log X := by
    calc
      _ ≤ Real.log (X^4) := Real.log_le_log (by positivity) (by
        calc
          (Q:ℝ)*(T+2) ≤ X*(X^2+2) := mul_le_mul hQX (by linarith) (by linarith) hp.le
          _ ≤ X*(X^3) := by gcongr; nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)]
          _ = X^4 := by ring)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hcnt := V15e K hK.le (fun χ U hU => (V1 χ).Vd8 (V52 χ) U hU)
    Q hQ T (by linarith) F (fun χ hχ => (hF χ hχ).1)
  let W := dampθ X T * X^(-(1/2:ℝ)) * 2/(Q:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hrow (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      (∑ i ∈ ((V1 χ).V14 T).filter (fun i => ((V1 χ).zeros i).re ≤ 1/2),
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          W*((V1 χ).count 0 T:ℝ) := by
    rw [ComplexZeroEnumeration.Vgd]
    calc
      _ ≤ ∑ _i ∈ ((V1 χ).V14 T).filter (fun i => ((V1 χ).zeros i).re ≤ 1/2), W := by
        apply sum_le_sum
        intro i hi
        have hq : (Q:ℝ) ≤ 2*(χ.modulus:ℝ) := by exact_mod_cast (hF χ hχ).2
        have hqpos : 0 < (χ.modulus:ℝ) := by exact_mod_cast χ.positive
        have hpow := Real.rpow_le_rpow_of_exponent_le hx.le
          (show ((V1 χ).zeros i).re-1 ≤ -(1/2:ℝ) by linarith [(mem_filter.mp hi).2])
        dsimp [W]
        apply (div_le_div_iff₀ hqpos (by positivity : 0 < (Q:ℝ))).mpr
        calc
          _ ≤ (dampθ X T*X^(-(1/2:ℝ)))*Q := by gcongr
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hq
              (mul_nonneg hD (Real.rpow_nonneg hp.le (-(1/2:ℝ))))
            linarith
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_comm W]; gcongr
        exact filter_subset _ _
  have hdamp : dampθ X T*(T+1) ≤ 2*X^(12875/100000:ℝ) := by
    dsimp [dampθ]
    calc
      _ ≤ X^(12875/100000:ℝ)/T*(T+1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ ≤ X^(12875/100000:ℝ)/T*(2*T) := by gcongr; linarith
      _ = _ := by field_simp
  have hpow : X^(-(1/2:ℝ))*(Q:ℝ)*X^(12875/100000:ℝ) ≤ X^(-(1/96:ℝ)) := by
    calc
      _ ≤ X^(-(1/2:ℝ))*X^r*X^(12875/100000:ℝ) := by gcongr
      _ = X^(-(1/2:ℝ)+r+12875/100000) := by rw [Real.rpow_add hp, Real.rpow_add hp]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  calc
    _ ≤ ∑ χ ∈ F, W*((V1 χ).count 0 T:ℝ) := sum_le_sum hrow
    _ = W*(∑ χ ∈ F, ((V1 χ).count 0 T:ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcnt hW
    _ = (2*K)*(X^(-(1/2:ℝ))*(Q:ℝ))*(dampθ X T*(T+1))*Real.log ((Q:ℝ)*(T+2)) := by
      dsimp [W]; field_simp <;> ring
    _ ≤ (2*K)*(X^(-(1/2:ℝ))*(Q:ℝ))*(2*X^(12875/100000:ℝ))*(4*Real.log X) := by
      have hpos : 0 ≤ Real.log ((Q:ℝ)*(T+2)) := Real.log_nonneg (by nlinarith)
      gcongr
    _ = (16*K)*(X^(-(1/2:ℝ))*(Q:ℝ)*X^(12875/100000:ℝ))*Real.log X := by ring
    _ ≤ _ := by gcongr

theorem actual_middle_all_heightsθ :
    ∃ C : ℝ, 0 < C ∧ ∀ (X r T : ℝ) (Q : ℕ) (F : Finset PrimitiveComplexCharacter),
      1 < X → 0 ≤ r → r ≤ 3/10 → 2 ≤ T → T ≤ X^2 →
      1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, ∑ i ∈ ((V1 χ).V14 T).filter (fun i =>
        1/2 ≤ ((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re ≤ 7/8),
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          C*(1+Real.log X)*X^(-(1/1024:ℝ))*(3*Real.log X)^13 := by
  obtain ⟨K,hK,hden⟩ := V1f0
  refine ⟨Real.exp 1*(4*K),by positivity,?_⟩
  intro X r T Q F hx hr hr' ht ht' hQ hQu hQl hF
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  apply combine_strip (C:=4*K) _ _ _ _ hx (by positivity) (by norm_num) (by norm_num)
    (fun χ i => div_nonneg (mul_nonneg (dampθ_nonneg hp.le (by linarith)) (by positivity))
      (Nat.cast_nonneg _))
  intro σ hs hs'
  have h := weighted_binθ F (fun χ => (V1 χ).V14 T) (fun χ i => ((V1 χ).zeros i).re)
    PrimitiveComplexCharacter.modulus Q (w:=1/Real.log X) hx hK.le hr hr' ht ht' hs (by linarith)
    hQ hQu hQl (fun χ hχ => (hF χ hχ).2) (hden Q hQ T σ ht hs (by linarith) F
      (fun χ hχ => (hF χ hχ).1))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx.le (by
      have he := medium_strip_marginθ (t:=(12875/100000:ℝ)) hr hr' (by norm_num) hs hs'
      linarith)) (by positivity)) (by positivity))

theorem actual_near_one_all_heightsθ {K T₀ : ℝ} (hK : 0 < K)
    (hs : GoldbachCentralSeven.Jensen.UniformSliceInput K T₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₁ : ℝ, ∀ (X r T δ : ℝ) (Q : ℕ)
      (F : Finset PrimitiveComplexCharacter), 1 < X → 1 ≤ Real.log X →
      0 ≤ r → r ≤ 3/10 → T₁ ≤ T → T ≤ X^2 → 0 ≤ δ → δ ≤ 1/8 →
      1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, ∑ i ∈ ((V1 χ).V14 T).filter (fun i =>
        7/8 ≤ ((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re ≤ 1-δ),
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          C*(1+Real.log X)*X^(-r/16-δ/2048)*(3*Real.log X)^13 := by
  obtain ⟨A,hA,U,hb⟩ := hybrid_actual_binθ hK hs
  refine ⟨Real.exp 1*A,by positivity,max 2 U,?_⟩
  intro X r T δ Q F hx hl hr hr' ht ht' hd hd' hQ hQu hQl hF
  have hp := zero_lt_one.trans hx
  have ht0 : 0 ≤ T := by linarith [(le_max_left 2 U).trans ht]
  have hlog := Real.log_pos hx
  apply combine_strip (C:=A) _ _ _ _ hx hA.le (by linarith) (by linarith)
    (fun χ i => div_nonneg (mul_nonneg (dampθ_nonneg hp.le ht0) (by positivity)) (Nat.cast_nonneg _))
  intro σ hσlo hσhi
  refine (hb X r T σ (1/Real.log X) Q F hx hl hr hr' ((le_max_right _ _).trans ht)
    ht' hσlo (by linarith) hQ hQu hQl hF).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) hA.le) (by positivity)

theorem complete_damped_budgetθ :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ (X r T δ : ℝ) (Q : ℕ) (F : Finset PrimitiveComplexCharacter),
      2 ≤ X → 1 ≤ Real.log X → 0 ≤ r → r ≤ 3/10 → T₀ ≤ T → T ≤ X^2 →
      0 ≤ δ → δ ≤ 1/8 → 1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∀ χ ∈ F, ∀ i ∈ (V1 χ).V14 T, ((V1 χ).zeros i).re ≤ 1-δ) →
      (∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 T,
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          C*(Real.log X)^14*(X^(-(1/1024:ℝ)) + X^(-r/16-δ/2048)) := by
  obtain ⟨K,Ts,hK,hsl⟩ := GoldbachCentralSeven.Jensen.uniform_twisted_slices
  obtain ⟨Cl,hCl,hlow⟩ := actual_low_all_heightsθ
  obtain ⟨Cm,hCm,hmid⟩ := actual_middle_all_heightsθ
  obtain ⟨Ch,hCh,U,htop⟩ := actual_near_one_all_heightsθ hK hsl
  let C := Cl+2*3^13*(Cm+Ch)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,max 2 U,le_max_left _ _,?_⟩
  intro X r T δ Q F hx hl hr hr' ht ht' hd hd' hQ hQu hQl hF hcut
  have hx' : 1 < X := by linarith
  have hp : 0 < X := by linarith
  have ht2 := (le_max_left 2 U).trans ht
  let β (χ : PrimitiveComplexCharacter) (i : ℕ) := ((V1 χ).zeros i).re
  let R (χ : PrimitiveComplexCharacter) := (V1 χ).V14 T
  let m (χ : PrimitiveComplexCharacter) (i : ℕ) := dampθ X T*X^(β χ i-1)/(χ.modulus:ℝ)
  have hn (χ i) : 0 ≤ m χ i :=
    div_nonneg (mul_nonneg (dampθ_nonneg hp.le (by linarith)) (Real.rpow_nonneg hp.le _))
      (Nat.cast_nonneg _)
  have hrow (χ) (hχ : χ ∈ F) :
      (∑ i ∈ R χ, m χ i) ≤
      (∑ i ∈ (R χ).filter (fun i => β χ i ≤ 1/2), m χ i) +
      (∑ i ∈ (R χ).filter (fun i => 1/2 ≤ β χ i ∧ β χ i ≤ 7/8), m χ i) +
      (∑ i ∈ (R χ).filter (fun i => 7/8 ≤ β χ i ∧ β χ i ≤ 1-δ), m χ i) := by
    simp only [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hh : β χ i ≤ 1-δ := hcut χ hχ i hi
    have p := hn χ i
    split <;> split <;> split <;> grind
  have h := sum_le_sum hrow
  simp only [sum_add_distrib] at h
  have h1 := hlow X r T Q F hx hr hr' ht2 ht' hQ hQu hQl hF
  have h2 := hmid X r T Q F hx' hr hr' ht2 ht' hQ hQu hQl hF
  have h3 := htop X r T δ Q F hx' hl hr hr' ((le_max_right _ _).trans ht) ht'
    hd hd' hQ hQu hQl hF
  have h123 := h.trans (add_le_add (add_le_add h1 h2) h3)
  have hl0 : 0 < Real.log X := by linarith
  have hlpow : Real.log X ≤ (Real.log X)^14 := by
    simpa using pow_le_pow_right₀ hl (by norm_num : 1 ≤ 14)
  have hlowpow : X^(-(1/96:ℝ)) ≤ X^(-(1/1024:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
  have hmix : (1+Real.log X)*(3*Real.log X)^13 ≤ 2*3^13*(Real.log X)^14 := by
    calc
      _ ≤ (2*Real.log X)*(3*Real.log X)^13 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hleft := mul_le_mul (mul_le_mul_of_nonneg_left hlowpow hCl.le) hlpow hl0.le (by positivity)
  have hmid' := mul_le_mul_of_nonneg_left hmix
    (mul_nonneg hCm.le (Real.rpow_pos_of_pos hp (-(1/1024:ℝ))).le)
  have htop' := mul_le_mul_of_nonneg_left hmix
    (mul_nonneg hCh.le (Real.rpow_pos_of_pos hp (-r/16-δ/2048)).le)
  refine h123.trans ?_
  dsimp [C]
  nlinarith only [hleft,hmid',htop',
    mul_nonneg (mul_nonneg hCl.le (pow_nonneg hl0.le 14))
      (Real.rpow_pos_of_pos hp (-r/16-δ/2048)).le,
    mul_nonneg (mul_nonneg hCm.le (pow_nonneg hl0.le 14))
      (Real.rpow_pos_of_pos hp (-r/16-δ/2048)).le,
    mul_nonneg (mul_nonneg hCh.le (pow_nonneg hl0.le 14))
      (Real.rpow_pos_of_pos hp (-(1/1024:ℝ))).le]

private lemma exp_log_budgetθ {X : ℝ} (hx : 1 < X) (P : ℕ) :
    X^((P:ℝ)*Real.log (Real.log X)/Real.log X) = (Real.log X)^P := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [← Real.rpow_natCast (Real.log X) P, Real.rpow_def_of_pos hp,
    Real.rpow_def_of_pos hl]
  congr 1
  field_simp

theorem uniform_band_log_budgetθ (hgap : LowConductorLogGap) (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (r T : ℝ) (Q : ℕ) (F : Finset PrimitiveComplexCharacter),
      0 ≤ r → r ≤ 3/10 → 2 ≤ T → T ≤ X^2 →
      1 ≤ Q → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 T,
        dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤ ((Real.log X)^A)⁻¹ := by
  obtain ⟨C,hC,T₀,hT₀,hc⟩ := complete_damped_budgetθ
  let P := A+15
  obtain ⟨Y,hY⟩ := hgap P (16*P)
  have hlim : Tendsto (fun X : ℝ => Real.log (Real.log X)/Real.log X)
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ X : ℝ in atTop, 2048*((P:ℝ)*Real.log (Real.log X)/Real.log X) ≤ 1/8 := by
    have hh := (tendsto_const_nhds (x:=(2048:ℝ)*(P:ℝ))).mul hlim
    have hv := hh.eventually (gt_mem_nhds (show (2048:ℝ)*(P:ℝ)*0 < 1/8 by norm_num))
    filter_upwards [hv] with X h
    change 2048*(P:ℝ)*(Real.log (Real.log X)/Real.log X) < (1/8:ℝ) at h
    convert h.le using 1 <;> ring
  have hpower := (isLittleO_log_rpow_rpow_atTop (P:ℝ) (by norm_num : 0 < (1/1024:ℝ))).bound
      (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop Y, eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2*C)),
    (tendsto_rpow_atTop (by norm_num : 0 < (12875/100000:ℝ))).eventually_ge_atTop T₀,
    hsmall,hpower] with X hXY hX hXL hV hsmall hpower
  intro r T Q F hr hr' ht ht' hQ hQu hQl hF
  have hx : 1 < X := by linarith
  have hp := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hL1 := (le_max_left (1:ℝ) (2*C)).trans hXL
  have hLC := (le_max_right (1:ℝ) (2*C)).trans hXL
  let z := (P:ℝ)*Real.log (Real.log X)/Real.log X
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL1)) hL.le
  have hzX : X^z = (Real.log X)^P := exp_log_budgetθ hx P
  have hzInv : X^(-z) = ((Real.log X)^P)⁻¹ := by rw [Real.rpow_neg hp.le,hzX]
  have hplain : X^(-(1/1024:ℝ)) ≤ ((Real.log X)^P)⁻¹ := by
    change ‖Real.log X^(P:ℝ)‖ ≤ 1*‖X^(1/1024:ℝ)‖ at hpower
    rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos hL _),one_mul,
      Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)] at hpower
    rw [Real.rpow_neg hp.le]
    exact inv_anti₀ (pow_pos hL _) hpower
  let U := max T₀ T
  have hU2 : U ≤ X^2 := max_le (hV.trans (by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (12875/100000:ℝ)≤2))) ht'
  have hco : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1/8 ∧ X^(-r/16-δ/2048) ≤ ((Real.log X)^P)⁻¹ ∧
      ∀ χ ∈ F, ∀ i ∈ (V1 χ).V14 U, ((V1 χ).zeros i).re ≤ 1-δ := by
    by_cases hlarge : 16*z ≤ r
    · refine ⟨0,le_rfl,by norm_num,?_,?_⟩
      · rw [← hzInv]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      · intro χ _ i _
        exact (by simpa using ((V1 χ).in_strip i).2.le)
    · refine ⟨2048*z,by positivity,hsmall,?_,?_⟩
      · rw [← hzInv]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      · intro χ hχ i hi
        have hmod : (χ.modulus:ℝ) ≤ (Real.log X)^(16*P) := by
          have hpow16 := exp_log_budgetθ hx (16*P)
          rw [← hpow16]
          have hχQ : (χ.modulus:ℝ) ≤ Q := by exact_mod_cast (hF χ hχ).1
          refine hχQ.trans (hQu.trans (Real.rpow_le_rpow_of_exponent_le hx.le ?_))
          have h' := le_of_not_ge hlarge
          dsimp [z] at h'
          push_cast
          convert h' using 1 <;> ring
        have hg := hY X hXY χ hmod i (((V1 χ).V2r U i).mp hi |>.trans hU2)
        rw [← hzInv] at hg
        have := (Real.rpow_le_rpow_left_iff hx).mp hg
        linarith
  obtain ⟨δ,hd,hd',hpay,hcut⟩ := hco
  have hbound := hc X r U δ Q F hX hL1 hr hr' (le_max_left _ _) hU2 hd hd'
    hQ hQu hQl hF hcut
  have hdeq : dampθ X T = dampθ X U := by
    by_cases hs : T₀ ≤ T
    · simp [U,max_eq_right hs]
    · have h₀ : 0 < T₀ := by linarith
      have h₁ : 0 < T := by linarith
      have hle : T ≤ T₀ := le_of_not_ge hs
      simp only [U,max_eq_left hle,dampθ,min_eq_left ((one_le_div h₁).mpr (hle.trans hV)),
        min_eq_left ((one_le_div h₀).mpr hV)]
  rw [hdeq]
  have hUi : 0 ≤ dampθ X U := dampθ_nonneg hp.le (by dsimp [U]; linarith [le_max_right T₀ T])
  calc
    _ ≤ ∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 U, dampθ X U*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ) := by
      apply sum_le_sum
      intro χ hχ
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact ((V1 χ).V2r U i).mpr ((((V1 χ).V2r T i).mp hi).trans (le_max_right _ _))
      · intro i _ _
        exact div_nonneg (mul_nonneg hUi (by positivity)) (Nat.cast_nonneg _)
    _ ≤ _ := hbound
    _ ≤ C*(Real.log X)^14*(((Real.log X)^P)⁻¹+((Real.log X)^P)⁻¹) := by gcongr
    _ ≤ _ := by
      change C*(Real.log X)^14*(((Real.log X)^(A+15))⁻¹+((Real.log X)^(A+15))⁻¹) ≤ _
      rw [pow_add]
      field_simp
      linarith only [hLC]

/-! ### Retuned short character error and height budget -/

theorem actual_short_character_errorθ :
    ∃ D : ℝ, 0 < D ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (X y δ U : ℝ) (h : ℕ),
      4 ≤ X → y ∈ Set.Icc X (2*X) → (h:ℝ) ≤ X → X^(87125/100000:ℝ) ≤ 2*h →
      1 ≤ δ → δ ≤ X/2 → 2 ≤ U → (Q:ℝ) ≤ X →
      ∀ (F : Finset PrimitiveComplexCharacter) (height : PrimitiveComplexCharacter → ℕ → ℝ),
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∀ χ ∈ F, ∀ i ∈ (V1 χ).V14 U, 2 ≤ height χ i ∧
        (height χ i = 2 ∨ height χ i / 2 ≤ |((V1 χ).zeros i).im|)) →
      (∑ χ ∈ F, ‖V4q χ h y‖/(χ.modulus:ℝ)) ≤
        D*(δ*Real.log X+Real.sqrt X*Real.log X/δ+
           X^2*Real.log ((Q:ℝ)*U)/(δ*U))*(∑ χ ∈ F, 1/(χ.modulus:ℝ)) +
        24*(h:ℝ)*∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 U,
          min 1 (X^(12875/100000:ℝ)/height χ i)*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ) := by
  obtain ⟨D,hD,hformula⟩ := TH8000PolynomialFormula.polynomial_formula_sharp_tail
  refine ⟨D,hD,?_⟩
  intro Q hQ X y δ U h hX hy hh hscale hδ hδX hU hQX F height hF hheight
  let A := D*(δ*Real.log X+Real.sqrt X*Real.log X/δ+X^2*Real.log ((Q:ℝ)*U)/(δ*U))
  let z := fun (χ : PrimitiveComplexCharacter) i => (V1 χ).zeros i
  let w := fun χ i => min 1 (X^(12875/100000:ℝ)/height χ i)*X^((z χ i).re-1)
  have hδp : 0 < δ := by linarith
  have hsm (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      ‖V3q (fun u => ∑ i ∈ (V1 χ).V14 U, Ve u h (z χ i)) δ y‖ ≤
        24*(h:ℝ)*(∑ i ∈ (V1 χ).V14 U, w χ i) := by
    let B := 24*(h:ℝ)*(∑ i ∈ (V1 χ).V14 U, w χ i)
    have hbd : ∀ u ∈ Set.uIoc (y-δ) y, ‖∑ i ∈ (V1 χ).V14 U, Ve u h (z χ i)‖ ≤ B := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith : y-δ ≤ y)] at hu
      apply (norm_sum_le _ _).trans
      dsimp only [B];rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact increment_minθ (by linarith) (by linarith [hu.1,hy.1]) (hu.2.trans hy.2)
        (Nat.cast_nonneg h) hh hscale (hheight χ hχ i hi).1 (hheight χ hχ i hi).2
        ((V1 χ).in_strip i).1 ((V1 χ).in_strip i).2.le
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hi' : ‖∫ u in y-δ..y, ∑ i ∈ (V1 χ).V14 U, Ve u h (z χ i)‖ ≤ B*δ := by
      simpa only [sub_sub_cancel, abs_of_nonneg hδp.le, mul_comm] using hi
    rw [V3q,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hδp.le]
    exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq (by dsimp [B];field_simp)
  change _ ≤ A*(∑ χ ∈ F, 1/(χ.modulus:ℝ)) +
    24*(h:ℝ)*(∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 U, w χ i/(χ.modulus:ℝ))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro χ hχ
  have he := hformula Q hQ X y δ U h hX hy hh hδ hδX hU hQX χ (hF χ hχ)
  have hb := hsm χ hχ
  let S := V3q (fun u => ∑ i ∈ (V1 χ).V14 U, Ve u h (z χ i)) δ y
  change ‖V4q χ h y + S‖ ≤ A at he
  change ‖S‖ ≤ _ at hb
  have hsum : ‖V4q χ h y‖ ≤ A + 24*(h:ℝ)*(∑ i ∈ (V1 χ).V14 U, w χ i) := by
    have ht := norm_sub_le (V4q χ h y + S) S
    rw [add_sub_cancel_right] at ht
    exact ht.trans (add_le_add he hb)
  have ht := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg χ.modulus)
  rw [← sum_div]
  exact ht.trans_eq (by ring)

noncomputable def HeightBudgetAtθ (X : ℝ) (B : ℕ) (F : Finset PrimitiveComplexCharacter) : Prop :=
  ∀ T : ℝ, 2 ≤ T → T ≤ X^2 →
    (∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 T, dampθ X T*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
      ((Real.log X)^B)⁻¹

private theorem top_geθ (j : ℕ) : 2 ≤ Kernel.top j := by
  rw [Kernel.top,pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]

theorem height_assignmentθ {U v : ℝ} (_hU : 2 ≤ U) (hv : 0 ≤ v) (hvU : v ≤ U) :
    Kernel.index v ∈ range (Kernel.index U+1) ∧ v ≤ Kernel.top (Kernel.index v) ∧
      (Kernel.top (Kernel.index v)=2 ∨ Kernel.top (Kernel.index v)/2 ≤ v) := by
  let n := max 1 ⌊v⌋₊
  have hn : 0 < n := by dsimp [n];omega
  have hm : n ≤ max 1 ⌊U⌋₊ := max_le_max_left 1 (Nat.floor_mono hvU)
  have hJ := Nat.log_mono_right (b:=2) hm
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le hJ), ?_, ?_⟩
  · have hn' := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have hv' := Nat.lt_floor_add_one v
    have hc : (⌊v⌋₊:ℝ)+1 ≤ ((2:ℕ)^(Nat.log 2 n+1):ℕ) := by exact_mod_cast
      (show ⌊v⌋₊+1 ≤ (2:ℕ)^(Nat.log 2 n+1) by dsimp [n] at *;omega)
    exact hv'.le.trans (by simpa [Kernel.top,Kernel.index,n] using hc)
  · by_cases hj : Kernel.index v=0
    · left;simp [hj,Kernel.top]
    · right
      have hn1 : 1 < n := by
        by_contra! h
        have he : n=1 := by omega
        apply hj
        change Nat.log 2 n=0;rw [he];decide
      have hfloor : n=⌊v⌋₊ := by dsimp [n] at *;omega
      have hp : (2:ℝ)^(Kernel.index v) ≤ (⌊v⌋₊:ℝ) := by
        exact_mod_cast (show (2:ℕ)^(Kernel.index v) ≤ ⌊v⌋₊ by
          exact (Nat.pow_log_le_self 2 hn.ne').trans_eq hfloor)
      rw [Kernel.top,pow_succ]
      have hle := hp.trans (Nat.floor_le hv)
      linarith

private theorem grid_maxθ {X U : ℝ} (hU : 2 ≤ U) (hX : 2*U ≤ X^2) :
    ∀ j ∈ range (Kernel.index U+1), Kernel.top j ≤ X^2 := by
  intro j hj
  have hJ : j ≤ Kernel.index U := by have := mem_range.mp hj; omega
  have hfloor : 1 ≤ ⌊U⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num;linarith)
  have hh : (2:ℕ)^(Kernel.index U) ≤ ⌊U⌋₊ := by
    simpa [Kernel.index,max_eq_right hfloor] using Nat.pow_log_le_self 2 (by omega : ⌊U⌋₊ ≠ 0)
  have hp : (2:ℝ)^j ≤ (⌊U⌋₊:ℝ) := by exact_mod_cast
    ((Nat.pow_le_pow_right (by decide : 0<2) hJ).trans hh)
  rw [Kernel.top,pow_succ]
  linarith [hp.trans (Nat.floor_le (by linarith : 0 ≤ U))]

private theorem grid_cardθ {X U : ℝ} (_hX : 1 < X) (hL : 1 ≤ Real.log X)
    (hU : 2 ≤ U) (hUX : 2*U ≤ X^2) : ((Kernel.index U+1:ℕ):ℝ) ≤ 5*Real.log X := by
  have htop := grid_maxθ hU hUX (Kernel.index U) (by simp)
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Kernel.index U+1)) htop
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have h2 := Real.log_two_gt_d9
  have hmul := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith)
    (Nat.cast_nonneg (Kernel.index U+1))
  push_cast at *
  linarith

theorem height_sumθ {X U : ℝ} (hx : 1 < X) (hl : 1 ≤ Real.log X) (hU : 2 ≤ U)
    (hUX : 2*U ≤ X^2) (F : Finset PrimitiveComplexCharacter) (B : ℕ)
    (hbudget : HeightBudgetAtθ X B F) :
    (∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 U, dampθ X (Kernel.top (Kernel.index |((V1 χ).zeros i).im|)) *
        X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)) ≤
          (5*Real.log X)*((Real.log X)^B)⁻¹ := by
  let G := range (Kernel.index U+1)
  let c := fun (χ : PrimitiveComplexCharacter) i => Kernel.index |((V1 χ).zeros i).im|
  let w := fun (χ : PrimitiveComplexCharacter) i j =>
    dampθ X (Kernel.top j)*X^(((V1 χ).zeros i).re-1)/(χ.modulus:ℝ)
  have wpos (χ : PrimitiveComplexCharacter) (i j : ℕ) : 0 ≤ w χ i j := by
    have hd : 0 ≤ dampθ X (Kernel.top j) :=
      le_min zero_le_one (by dsimp [Kernel.top];positivity)
    dsimp [w];positivity
  have hw (χ : PrimitiveComplexCharacter) :
      (∑ i ∈ (V1 χ).V14 U, w χ i (c χ i)) ≤
        ∑ j ∈ G, ∑ i ∈ (V1 χ).V14 (Kernel.top j), w χ i j := by
    calc
      _ = ∑ j ∈ G, ∑ i ∈ ((V1 χ).V14 U).filter (fun i => c χ i=j), w χ i (c χ i) :=
        (sum_fiberwise_of_maps_to (fun i hi => (height_assignmentθ hU (abs_nonneg _)
          (((V1 χ).V2r U i).mp hi)).1) _).symm
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        calc
          _ = ∑ i ∈ ((V1 χ).V14 U).filter (fun i => c χ i=j), w χ i j :=
            sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => wpos χ i j)
            intro i hi
            obtain ⟨hi, h⟩ := mem_filter.mp hi
            rw [←h]
            exact ((V1 χ).V2r _ i).mpr
              ((height_assignmentθ hU (abs_nonneg _) (((V1 χ).V2r U i).mp hi)).2.1)
  calc
    _ ≤ ∑ χ ∈ F, ∑ j ∈ G, ∑ i ∈ (V1 χ).V14 (Kernel.top j), w χ i j :=
      sum_le_sum (fun χ _ => hw χ)
    _ = ∑ j ∈ G, ∑ χ ∈ F, ∑ i ∈ (V1 χ).V14 (Kernel.top j), w χ i j := sum_comm
    _ ≤ ∑ _j ∈ G, ((Real.log X)^B)⁻¹ :=
      sum_le_sum (fun j hj => hbudget (Kernel.top j) (top_geθ _)
        (grid_maxθ hU hUX j hj))
    _ = ((Kernel.index U+1:ℕ):ℝ)*((Real.log X)^B)⁻¹ := by simp [G]
    _ ≤ _ := mul_le_mul_of_nonneg_right (grid_cardθ hx hl hU hUX) (by positivity)

private theorem sum_inv_conductorθ (F : Finset PrimitiveComplexCharacter) {Q : ℕ} (hQ : 1 ≤ Q)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) :
    (∑ χ ∈ F, 1/(χ.modulus:ℝ)) ≤ 2*(Q:ℝ) := by
  have hc : (F.card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast V14i F Q (fun χ hχ => (hF χ hχ).1)
  have hqp : (0:ℝ)<Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ _χ ∈ F, 2/(Q:ℝ) := by
      apply sum_le_sum;intro χ hχ
      apply (div_le_div_iff₀ (by exact_mod_cast χ.positive) hqp).mpr
      simpa only [one_mul] using
        (show (Q:ℝ) ≤ 2*(χ.modulus:ℝ) by exact_mod_cast (hF χ hχ).2)
    _ ≤ (Q:ℝ)^2*(2/(Q:ℝ)) := by simp only [sum_const,nsmul_eq_mul];gcongr
    _ = _ := by field_simp

theorem character_sum_of_height_budgetθ (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (Q : ℕ) (F : Finset PrimitiveComplexCharacter) (h : ℕ) (y : ℝ),
      1 ≤ Q → (Q:ℝ) ≤ X^(3/10:ℝ) → (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      y ∈ Set.Icc X (2*X) → (h:ℝ) ≤ X → X^(87125/100000:ℝ) ≤ 2*h →
      HeightBudgetAtθ X (A+2) F → (∑ χ ∈ F, ‖V4q χ h y‖/(χ.modulus:ℝ)) ≤ h/(Real.log X)^A := by
  obtain ⟨D,hD,he⟩ := actual_short_character_errorθ
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ)
    (show 0 < (1/6:ℝ) by norm_num)).bound (show 0 < 1/(112*D) by positivity)
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually_ge_atTop 240,
    eventually_ge_atTop (8:ℝ)] with X hsm hL hX
  intro Q F h y hQ hcut hF hy hh hscale hbudget
  have hx : 1 < X := by linarith
  have hxp := zero_lt_one.trans hx
  let ℓ := Real.log X
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ];linarith
  have hℓp : 0 < ℓ := by linarith
  let s := X^(1/3:ℝ)
  let U := X^2/4
  have hs : 1 ≤ s := Real.one_le_rpow hx.le (by norm_num)
  have hsp : 0 < s := by linarith
  have hU : 2 ≤ U := by dsimp [U];nlinarith
  have hUX : 2*U ≤ X^2 := by dsimp [U];nlinarith
  have hqpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hqX : (Q:ℝ) ≤ X := hcut.trans (by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx.le
      (show (3/10:ℝ) ≤ 1 by norm_num)))
  have hsHalf : s ≤ X/2 := by
    have hpow : X^(2/3:ℝ) ≥ 2 := by
      have h := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤8) hX (by norm_num : 0≤(2/3:ℝ))
      have h8 : (8:ℝ)^(2/3:ℝ) = 4 := by
        rw [show (8:ℝ)=2^3 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
        norm_num
      linarith
    have hxsum : s*X^(2/3:ℝ)=X := by dsimp [s];rw [← Real.rpow_add hxp];norm_num
    linarith [mul_le_mul_of_nonneg_left hpow hsp.le]
  have hmod : s*(Q:ℝ) ≤ X^(19/30:ℝ) := by
    calc
      _ ≤ s*X^(3/10:ℝ) := mul_le_mul_of_nonneg_left hcut hsp.le
      _ = X^(1/3+3/10:ℝ) := (Real.rpow_add hxp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hδ : Real.sqrt X/s ≤ s := by
    dsimp [s];rw [Real.sqrt_eq_rpow,←Real.rpow_sub hxp]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hlog : Real.log ((Q:ℝ)*U) ≤ 3*ℓ := by
    have h' : (Q:ℝ)*U ≤ X^3 := by
      calc
        _ ≤ X*X^2 := mul_le_mul hqX (by linarith) (by linarith) hxp.le
        _ = _ := by ring
    simpa only [ℓ,Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (mul_pos hqpos (by linarith)) h'
  have htail : X^2*Real.log ((Q:ℝ)*U)/(s*U) ≤ 12*s*ℓ := by
    calc
      _ = 4*(Real.log ((Q:ℝ)*U)/s) := by dsimp [U];field_simp
      _ ≤ 4*((3*ℓ)/s) := by gcongr
      _ ≤ 12*s*ℓ := by
        have h := div_le_self (by positivity : 0 ≤ 3*ℓ) hs
        nlinarith [mul_le_mul_of_nonneg_right hs hℓp.le]
  have hrem : D*(s*ℓ+Real.sqrt X*ℓ/s+X^2*Real.log ((Q:ℝ)*U)/(s*U))*
        (∑ χ ∈ F, 1/(χ.modulus:ℝ)) ≤ 28*D*X^(19/30:ℝ)*ℓ := by
    have hmid := mul_le_mul_of_nonneg_right hδ hℓp.le
    have hrem0 : s*ℓ+Real.sqrt X*ℓ/s+X^2*Real.log ((Q:ℝ)*U)/(s*U) ≤ 14*s*ℓ := by
      rw [mul_div_right_comm];linarith
    calc
      _ ≤ (D*(14*s*ℓ))*(2*(Q:ℝ)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hrem0 hD.le) (sum_inv_conductorθ F hQ hF)
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 28*D*ℓ*(s*Q) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmod (by positivity : 0 ≤ 28*D*ℓ)]
  have hLpow : 0 < ℓ^A := pow_pos hℓp A
  have hmain : 28*D*X^(19/30:ℝ)*ℓ ≤ (h:ℝ)/(2*ℓ^A) := by
    change ‖Real.log X ^ ((A+1:ℕ):ℝ)‖ ≤ 1/(112*D)*‖X^(1/6:ℝ)‖ at hsm
    rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hℓp.le _),
      abs_of_pos (Real.rpow_pos_of_pos hxp _)] at hsm
    have hb : 112*D*ℓ^(A+1) ≤ X^(1/6:ℝ) := by
      have hbound := mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ 112*D)
      convert hbound using 1
      field_simp
    have hprod := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hxp.le (19/30:ℝ))
    rw [← Real.rpow_add hxp, show (19/30:ℝ)+1/6 = 4/5 by norm_num, pow_succ] at hprod
    have hscale' : (X:ℝ)^(4/5:ℝ) ≤ 2*(h:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx.le
        (by norm_num : (4/5:ℝ) ≤ 87125/100000)).trans hscale
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hprod,hscale']
  let height := fun (χ : PrimitiveComplexCharacter) i =>
    Kernel.top (Kernel.index |((V1 χ).zeros i).im|)
  have hb := he Q hQ X y s U h (by linarith) hy hh hscale hs hsHalf hU hqX F height
    (fun χ hχ => (hF χ hχ).1) (by
      intro χ hχ i hi
      have hz := height_assignmentθ hU (abs_nonneg _) (((V1 χ).V2r U i).mp hi)
      exact ⟨top_geθ _,hz.2.2⟩)
  have hsums := height_sumθ hx hℓ hU hUX F (A+2) hbudget
  apply hb.trans
  change _ ≤ h/ℓ^A
  have hzero := mul_le_mul_of_nonneg_left hsums (by positivity : 0 ≤ 24*(h:ℝ))
  have hcheap : 24*(h:ℝ)*((5*ℓ)*(ℓ^(A+2))⁻¹) ≤ h/(2*ℓ^A) := by
    change 240 ≤ ℓ at hL
    rw [pow_add, ←div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hL
      (by positivity : 0 ≤ (h:ℝ)*ℓ^A*ℓ)]
  refine (add_le_add (hrem.trans hmain) (hzero.trans hcheap)).trans_eq ?_
  ring

/-! ### Retuned conductor bands and the final theorem -/

private theorem natlog_two_leθ {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n:ℝ) ≤ Real.log n/Real.log 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) (by
    exact_mod_cast h : (2:ℝ)^(Nat.log 2 n) ≤ n)
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hh

private lemma char_nonnegθ (X H d : ℕ) : 0 ≤ characterMass X H d :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem sum_conductor_bandsθ (D : ℕ) {X W : ℝ} (hX : 1 < X) (hD : 1 ≤ D)
    (hlevel : (D:ℝ) ≤ X^(3/10:ℝ)) (g : PrimitiveComplexCharacter → ℝ)
    (hg : ∀ χ, 0 ≤ g χ)
    (hbound : ∀ (Q : ℕ) (r : ℝ) (F : Finset PrimitiveComplexCharacter),
      1 ≤ Q → 0 ≤ r → r ≤ 3/10 → (Q:ℝ) ≤ X^r → X^r ≤ 2*(Q:ℝ) →
      (∀ χ ∈ F, χ.modulus ≤ Q ∧ Q ≤ 2*χ.modulus) →
      (∑ χ ∈ F, g χ/(χ.modulus:ℝ)) ≤ W) :
    (∑ d ∈ Icc 1 D, (∑ χ ∈ PrimitiveTransfer.primitiveAt d, g χ)/(d:ℝ)) ≤
      ((Nat.log 2 D:ℝ)+1)*W := by
  classical
  let J := range (Nat.log 2 D+1)
  let P (j : ℕ) := (PrimitiveTransfer.pool D).filter (fun χ => Nat.log 2 χ.modulus = j)
  have eq : (∑ χ ∈ PrimitiveTransfer.pool D, g χ/(χ.modulus:ℝ)) =
      ∑ j ∈ J, ∑ χ ∈ P j, g χ/(χ.modulus:ℝ) := by
    symm
    apply sum_fiberwise_of_maps_to
    intro χ hχ
    exact mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (PrimitiveTransfer.mem_pool.mp hχ)))
  rw [PrimitiveTransfer.conductor_sum_as_pool,eq]
  calc
    _ ≤ ∑ _j ∈ J, W := by
      apply sum_le_sum
      intro j hj
      let Q := min D (2^(j+1))
      have hQ : 1 ≤ Q := le_min hD (Nat.one_le_pow _ _ (by norm_num))
      have hqr : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
      have hq0 : 0 < (Q:ℝ) := by linarith
      have hl := Real.log_pos hX
      let r := Real.log Q/Real.log X
      have hr : 0 ≤ r := div_nonneg (Real.log_nonneg hqr) hl.le
      have he : X^r = (Q:ℝ) := by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans hX)]
        dsimp [r]
        rw [show Real.log X * (Real.log Q / Real.log X) = Real.log Q by field_simp,
          Real.exp_log hq0]
      have hQX : (Q:ℝ) ≤ X^(3/10:ℝ) :=
        (by exact_mod_cast min_le_left D (2^(j+1)) : (Q:ℝ) ≤ D).trans hlevel
      have hr' : r ≤ 3/10 := (Real.rpow_le_rpow_left_iff hX).mp (he ▸ hQX)
      apply hbound Q r _ hQ hr hr' he.ge (by rw [he]; linarith)
      intro χ hχ
      obtain ⟨hχD,hj'⟩ := mem_filter.mp hχ
      have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) χ.modulus
      have hs := Nat.pow_log_le_self 2 χ.positive.ne'
      rw [hj'] at hh hs
      refine ⟨le_min (PrimitiveTransfer.mem_pool.mp hχD) hh.le,?_⟩
      exact (min_le_right _ _).trans (by rw [pow_succ]; omega)
    _ = _ := by simp [J]

theorem uniform_characterTransportθ (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H D : ℕ, 1 ≤ D → (D:ℝ) ≤ (X:ℝ)^(3/10:ℝ) →
      H ≤ X → (X:ℝ)^(87125/100000:ℝ) ≤ 2*H →
      (∑ d ∈ Icc 1 D, characterMass X H d/(d:ℝ)) ≤
        ((Nat.log 2 D:ℝ)+1)*(H/(Real.log X)^A) := by
  have hbase := uniform_band_log_budgetθ TH8000LowConductors.arbitrary_log_saving (A+2)
  have hw := character_sum_of_height_budgetθ A
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_natCast_atTop_atTop.eventually hbase,
    tendsto_natCast_atTop_atTop.eventually hw] with X hx hzero hwin
  intro H D hD hl hd hh
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  apply sum_conductor_bandsθ D hx' hD hl _ (fun _ => norm_nonneg _)
  intro Q r F hQ hr hr' hQu hQl hF
  have hlevel := hQu.trans (Real.rpow_le_rpow_of_exponent_le hx'.le hr')
  apply hwin Q F H (X:ℝ) hQ hlevel hF
    ⟨le_rfl,by linarith⟩ (by exact_mod_cast hd) hh
  intro T ht ht'
  exact hzero r T Q F hr hr' ht ht' hQ hQu hQl hF

end Taskb75b545d7940d82a39a60d3e_uniform_character_transport_aux
end Taskb75b545d7940d82a39a60d3e_uniform_character_transport_aux_sec

theorem Taskb75b545d7940d82a39a60d3e_uniform_character_transport (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H D : ℕ, 1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ (3 / 10 : ℝ) →
      H ≤ X → (X : ℝ) ^ (87125 / 100000 : ℝ) ≤ 2 * (H : ℝ) →
      (∑ d ∈ Finset.Icc 1 D,
        GoldbachCentralSeven.characterMass X H d / (d : ℝ)) ≤
        ((Nat.log 2 D : ℝ) + 1) * ((H : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  exact Taskb75b545d7940d82a39a60d3e_uniform_character_transport_aux.uniform_characterTransportθ A
-- @end Taskb75b545d7940d82a39a60d3e_uniform_character_transport

-- @helper Taskb75b545d7940d82a39a60d3e_exceptional_cost
private theorem Taskb75b545d7940d82a39a60d3e_exceptional_cost_aux_natlog_two_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n:ℝ) ≤ Real.log n/Real.log 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) (by
    exact_mod_cast h : (2:ℝ)^(Nat.log 2 n) ≤ n)
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hh

theorem Taskb75b545d7940d82a39a60d3e_exceptional_cost (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D H : ℕ, 1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ (3 / 10 : ℝ) →
      H ≤ X → (X : ℝ) ^ (87125 / 100000 : ℝ) ≤ 2 * (H : ℝ) →
      (D : ℝ) * (Nat.log 2 (X + H) : ℝ) * Real.log (D : ℝ) ≤
        (H : ℝ) / (2 * (Real.log (X : ℝ)) ^ A) := by
  have hsave := (isLittleO_log_rpow_rpow_atTop ((A+2:ℕ):ℝ)
    (by norm_num : 0 < (1/2:ℝ))).bound (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually hsave] with X hx hpow
  intro D H hD hl hHX hH
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx' : (1:ℝ) < X := by linarith
  have hL := Real.log_pos hx'
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have hDX := hl.trans (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num : (3/10:ℝ) ≤ 1))
  have hLD := Real.log_le_log hDpos hDX
  have hL0 := Real.log_natCast_nonneg D
  have hT : (Nat.log 2 (X+H):ℝ) ≤ 4*Real.log X := by
    apply (Taskb75b545d7940d82a39a60d3e_exceptional_cost_aux_natlog_two_le (by omega : 1≤X+H)).trans
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    have hxy : (0:ℝ) < (X+H:ℕ) := by exact_mod_cast (show 0 < X+H by omega)
    have hu : ((X+H:ℕ):ℝ) ≤ (X:ℝ)^2 := by
      push_cast
      have hHx : (H:ℝ) ≤ X := by exact_mod_cast hHX
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (sub_nonneg.mpr hx2)]
    have hh := Real.log_le_log hxy hu
    rw [Real.log_pow] at hh
    have hl2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc
      _ ≤ 2*Real.log X := by simpa only [Nat.cast_ofNat] using hh
      _ = 4*Real.log X*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl2 (by positivity)
  change ‖Real.log (X:ℝ)^((A+2:ℕ):ℝ)‖ ≤ 1/16*‖(X:ℝ)^(1/2:ℝ)‖ at hpow
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos hL _),
    Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx') _)] at hpow
  have hd' : (D:ℝ) ≤ (X:ℝ)^(3/10:ℝ) := hl
  have htarget : 8*(D:ℝ)*(Real.log X)^(A+2) ≤ H := by
    have hh := mul_le_mul hd' hpow (pow_nonneg hL.le _) (by positivity)
    have hid : (X:ℝ)^(3/10:ℝ)*(X:ℝ)^(1/2:ℝ) = (X:ℝ)^(4/5:ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans hx')]; congr 1; norm_num
    rw [show (X:ℝ)^(3/10:ℝ)*(1/16*(X:ℝ)^(1/2:ℝ)) =
      (1/16)*((X:ℝ)^(3/10:ℝ)*(X:ℝ)^(1/2:ℝ)) by ring,hid] at hh
    have h45 : (X:ℝ)^(4/5:ℝ) ≤ 2*(H:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx'.le
        (by norm_num : (4/5:ℝ) ≤ 87125/100000)).trans hH
    linarith
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hT hDpos.le) hLD hL0 (by positivity)) ?_
  apply (le_div_iff₀ (by positivity : 0 < 2*(Real.log X)^A)).mpr
  convert htarget using 1
  rw [pow_add]; ring
-- @end Taskb75b545d7940d82a39a60d3e_exceptional_cost

-- @helper Taskb75b545d7940d82a39a60d3e_short_bv
private theorem Taskb75b545d7940d82a39a60d3e_short_bv_aux_natlog_two_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hh := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 n)) (by
    exact_mod_cast h : (2 : ℝ) ^ (Nat.log 2 n) ≤ n)
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hh

private lemma Taskb75b545d7940d82a39a60d3e_short_bv_aux_char_nonneg (X H d : ℕ) :
    0 ≤ GoldbachCentralSeven.characterMass X H d :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem Taskb75b545d7940d82a39a60d3e_short_bv :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D H : ℕ, (D : ℝ) ≤ (X : ℝ) ^ (3 / 10 : ℝ) → H ≤ X →
      (X : ℝ) ^ (87125 / 100000 : ℝ) ≤ 2 * (H : ℝ) →
      (∑ q ∈ Finset.Icc 1 D,
        (GoldbachCentralSeven.psiWorst X H q (GoldbachCentralSeven.fullPsiMass X H) : ℝ)) ≤
        (H : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  filter_upwards [Taskb75b545d7940d82a39a60d3e_uniform_character_transport 10,
    Taskb75b545d7940d82a39a60d3e_exceptional_cost 5,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (8 : ℝ),
    Filter.eventually_ge_atTop (2 : ℕ)] with X hc hbad hXL hx
  intro D H hlevel hh hH
  change 8 ≤ Real.log (X : ℝ) at hXL
  have hlog : 0 < Real.log X := by linarith
  by_cases hD : D = 0
  · subst D; simp; positivity
  have hD1 : 1 ≤ D := by omega
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hDX := hlevel.trans (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num : (3 / 10 : ℝ) ≤ 1))
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast hD1
  have hLD := Real.log_le_log hDpos hDX
  have hld := Real.log_natCast_nonneg D
  have hrow := hc H D hD1 hlevel hh hH
  have hsum := GoldbachCentralSeven.Conductors.totient_divisor_transport
    (GoldbachCentralSeven.characterMass X H)
    (Taskb75b545d7940d82a39a60d3e_short_bv_aux_char_nonneg X H) D hD1
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh1 : 1 + Real.log D / Real.log 2 ≤ 3 * Real.log X := by
    have hL : Real.log D / Real.log 2 ≤ 2 * Real.log X := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg hlog.le (sub_nonneg.mpr hl2)]
    linarith
  have hh2 : (harmonic D : ℝ) ≤ 2 * Real.log X := by linarith [harmonic_le_one_add_log D]
  have hh3 : (Nat.log 2 D : ℝ) + 1 ≤ 3 * Real.log X := by
    linarith [Taskb75b545d7940d82a39a60d3e_short_bv_aux_natlog_two_le hD1]
  have khpos : 0 ≤ 1 + Real.log D / Real.log 2 := by positivity
  have hhp : 0 ≤ (harmonic D : ℝ) := by unfold harmonic; positivity
  have hmid : (∑ q ∈ Finset.Icc 1 D,
      (∑ d ∈ q.divisors, GoldbachCentralSeven.characterMass X H d) / (q.totient : ℝ)) ≤
      (H : ℝ) / (2 * (Real.log X) ^ 5) := by
    apply hsum.trans
    calc
      _ ≤ ((3 * Real.log X) * (2 * Real.log X)) * ((3 * Real.log X) * (H / (Real.log X) ^ 10)) := by
        apply mul_le_mul (mul_le_mul hh1 hh2 hhp (by positivity))
          (hrow.trans (mul_le_mul_of_nonneg_right hh3 (by positivity)))
          (Finset.sum_nonneg fun d _ =>
            div_nonneg (Taskb75b545d7940d82a39a60d3e_short_bv_aux_char_nonneg ..)
              (Nat.cast_nonneg _)) (by positivity)
      _ ≤ _ := by
        have hp : (36 : ℝ) ≤ (Real.log X) ^ 2 := by nlinarith [sq_nonneg (Real.log X - 8)]
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) H)]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 D,
        ((∑ d ∈ q.divisors, GoldbachCentralSeven.characterMass X H d) / (q.totient : ℝ) +
          (Nat.log 2 (X + H) : ℝ) * Real.log q) :=
      Finset.sum_le_sum fun q hq =>
        GoldbachCentralSeven.psiWorst_primitive_bound (Finset.mem_Icc.mp hq).1 X H
    _ ≤ (H : ℝ) / (2 * (Real.log X) ^ 5) +
        (D : ℝ) * (Nat.log 2 (X + H) : ℝ) * Real.log D := by
      rw [Finset.sum_add_distrib]
      apply add_le_add hmid
      calc
        _ ≤ ∑ _q ∈ Finset.Icc 1 D, (Nat.log 2 (X + H) : ℝ) * Real.log D := by
          apply Finset.sum_le_sum
          intro q hq
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
            (by exact_mod_cast (Finset.mem_Icc.mp hq).2)
        _ = _ := by simp; ring
    _ ≤ _ := by
      have h := hbad D H hD1 hlevel hh hH
      calc
        _ ≤ (H : ℝ) / (2 * (Real.log X) ^ 5) + H / (2 * (Real.log X) ^ 5) := add_le_add le_rfl h
        _ = _ := by ring
-- @end Taskb75b545d7940d82a39a60d3e_short_bv

-- @helper Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower
namespace Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower_aux

section

open Finset Filter Real
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth
open GoldbachCentralSeven

/-! ### Target constants -/

noncomputable def C0 : ℝ :=
  ∏' (p : ℕ), if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def Dprod (N : ℕ) : ℝ :=
  ∏ q ∈ N.primeFactors with 2 < q, ((q : ℝ) - 1) / ((q : ℝ) - 2)

/-! ### The window sequence and the sieving primes -/

def winPrimes (A H : ℕ) : Finset ℕ := (Ioc A (A + H)).filter (fun p => p.Prime)

lemma mem_winPrimes {A H p : ℕ} :
    p ∈ winPrimes A H ↔ A < p ∧ p ≤ A + H ∧ p.Prime := by
  simp [winPrimes, mem_Ioc, and_assoc]

def winSievePrimes (N z : ℕ) : Finset ℕ :=
  ((Ico 3 z).filter Nat.Prime).filter (fun q => ¬ q ∣ N)

lemma mem_winSievePrimes {N z q : ℕ} :
    q ∈ winSievePrimes N z ↔ 3 ≤ q ∧ q < z ∧ q.Prime ∧ ¬ q ∣ N := by
  simp [winSievePrimes, mem_Ico, and_assoc]

noncomputable def winPrimorial (N z : ℕ) : ℕ := ∏ q ∈ winSievePrimes N z, q

lemma winPrimorial_squarefree (N z : ℕ) : Squarefree (winPrimorial N z) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_winSievePrimes.mp hp).2.2.1
        (mem_winSievePrimes.mp hq).2.2.1).mpr hpq)
  · intro p hp
    exact (mem_winSievePrimes.mp hp).2.2.1.squarefree

lemma winPrimorial_factors (N z : ℕ) :
    (winPrimorial N z).primeFactors = winSievePrimes N z := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_winSievePrimes.mp hmem).2.2.1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(mem_winSievePrimes.mp hq).2.2.1, Finset.dvd_prod_of_mem _ hq,
      (winPrimorial_squarefree N z).ne_zero⟩

noncomputable def winV (N z : ℕ) : ℝ :=
  ∏ q ∈ winSievePrimes N z, (1 - 1 / ((q : ℝ) - 1))

noncomputable def winLevel (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (11 / 50 : ℝ)⌋₊ + 1

noncomputable def winCut (N : ℕ) : ℕ := ⌈(winLevel N : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊

/-! ### The bounding sieve -/

noncomputable def winSieve (N A H z : ℕ) : BoundingSieve where
  support := (winPrimes A H).image (fun p => N - p)
  prodPrimes := winPrimorial N z
  prodPrimes_squarefree := winPrimorial_squarefree N z
  weights m := Real.log ((N - m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := fullPsiMass A H
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ winSievePrimes N z := by
      rw [← winPrimorial_factors N z]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (winPrimorial_squarefree N z).ne_zero⟩
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_winSievePrimes.mp hm).1
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma winReflect_injective (N A H : ℕ) (hAH : A + H ≤ N) :
    Set.InjOn (fun p => N - p) (winPrimes A H) := by
  intro p hp q hq heq
  dsimp at heq
  have hpN : p ≤ N := (mem_winPrimes.mp hp).2.1 |>.trans hAH
  have hqN : q ≤ N := (mem_winPrimes.mp hq).2.1 |>.trans hAH
  omega

lemma winSieve_multSum (N A H z d : ℕ) (hAH : A + H ≤ N) :
    (winSieve N A H z).multSum d = thetaWindow A H d (N % d) := by
  change (∑ m ∈ (winPrimes A H).image (fun p => N - p),
      if d ∣ m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (winReflect_injective N A H hAH)]
  unfold thetaWindow shortAPPrimes winPrimes
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN : p ≤ N := (mem_Ioc.mp hp).2.trans hAH
  have hmod : p % d = N % d ↔ d ∣ N - p := Nat.modEq_iff_dvd' hpN
  by_cases hprime : p.Prime
  · by_cases hdiv : d ∣ N - p
    · have h1 : p % d = N % d := hmod.mpr hdiv
      simp [hdiv, hprime, h1, Nat.sub_sub_self hpN]
    · have h1 : ¬ p % d = N % d := fun h => hdiv (hmod.mp h)
      simp [hdiv, hprime, h1]
  · simp [hprime]

lemma winSieve_rem (N A H z d : ℕ) (hAH : A + H ≤ N) :
    (winSieve N A H z).rem d =
      thetaWindow A H d (N % d) - fullPsiMass A H / (d.totient : ℝ) := by
  rw [BoundingSieve.rem, winSieve_multSum N A H z d hAH]
  change _ - ((d.totient : ℝ))⁻¹ * fullPsiMass A H = _
  rw [div_eq_mul_inv]
  ring

lemma winSieve_siftedSum (N A H z : ℕ) (hAH : A + H ≤ N) :
    (winSieve N A H z).siftedSum =
      ∑ p ∈ (winPrimes A H).filter (fun p => (N - p).Coprime (winPrimorial N z)),
        Real.log (p : ℝ) := by
  change (∑ m ∈ (winPrimes A H).image (fun p => N - p),
    if (winPrimorial N z).Coprime m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (winReflect_injective N A H hAH)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN : p ≤ N := (mem_winPrimes.mp hp).2.1.trans hAH
  simp only [Nat.coprime_comm]
  by_cases hcop : (N - p).Coprime (winPrimorial N z)
  · simp [hcop, Nat.sub_sub_self hpN]
  · simp [hcop]

lemma winSieve_suzukiVProduct (N A H z : ℕ) :
    suzukiVProduct (winSieve N A H z) (z : ℝ) = winV N z := by
  change (∏ p ∈ (winPrimorial N z).primeFactors.filter (fun p : ℕ => (p : ℝ) < (z : ℝ)),
      (1 - progressionDensity p)) = _
  rw [winPrimorial_factors]
  have hfilter : (winSievePrimes N z).filter (fun p : ℕ => (p : ℝ) < (z : ℝ)) =
      winSievePrimes N z := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hlt : p < z := (mem_winSievePrimes.mp hp).2.1
    exact_mod_cast hlt
  rw [hfilter]
  unfold winV
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [progressionDensity_prime (mem_winSievePrimes.mp hp).2.2.1]

lemma winSieve_supportedBelow (N A H z : ℕ) :
    suzukiSupportedBelow (winSieve N A H z) z = winSievePrimes N z := by
  change (winPrimorial N z).primeFactors.filter (fun q => q < z) = _
  rw [winPrimorial_factors]
  exact Finset.filter_eq_self.mpr (fun p hp => (mem_winSievePrimes.mp hp).2.1)

lemma winSieve_mainSum (N A H z D : ℕ) :
    (winSieve N A H z).mainSum (lowerRosserWeight (winPrimorial N z) D) =
      lowerRosserSetDensitySum (winSieve N A H z).nu D (winSievePrimes N z) := by
  have h := mainSum_lowerRosserWeight_eq_setDensitySum (winSieve N A H z) D
  have h2 : (winSieve N A H z).prodPrimes.primeFactors = winSievePrimes N z :=
    winPrimorial_factors N z
  rwa [h2] at h

lemma winSieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N A H z : ℕ,
      HasDimensionOneLocalProductBound (winSieve N A H z) K := by
  obtain ⟨J, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro N A H z a b ha hab
  let B := (winPrimorial N z).primeFactors.filter
    (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  have hprime : ∀ q ∈ B, q.Prime ∧ 2 < q := by
    intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    rw [winPrimorial_factors] at hm
    obtain ⟨h3, _, hpr, _⟩ := mem_winSievePrimes.mp hm
    exact ⟨hpr, by omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hbound B hprime a b ha hab (fun _ hq => (Finset.mem_filter.mp hq).2)
    _ ≤ _ := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith)
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

lemma winSieve_finite_lower (N A H z D : ℕ) {k : ℝ}
    (hD : ∀ p ∈ (winPrimorial N z).primeFactors, p < D)
    (hmain : k * winV N z ≤
      (winSieve N A H z).mainSum (lowerRosserWeight (winPrimorial N z) D)) :
    k * (winSieve N A H z).totalMass * winV N z -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ winPrimorial N z),
        |(winSieve N A H z).rem d|) ≤
      (winSieve N A H z).siftedSum := by
  let S := winSieve N A H z
  let P := winPrimorial N z
  let w := lowerRosserWeight P D
  have hcert := lowerRosserWeight_certificate (winPrimorial_squarefree N z)
    (winPrimorial_squarefree N z).ne_zero hD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hsub : P.divisors.filter (fun d => d < D) ⊆ (Icc 1 D).filter (fun d => d ∣ P) := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hlt.le⟩,
      Nat.dvd_of_mem_divisors hdv⟩
  have herr : lowerErrSum S D w ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        sum_le_sum fun d _ =>
          mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmass : 0 ≤ S.totalMass := by
    change 0 ≤ fullPsiMass A H
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hlow := mul_le_mul_of_nonneg_left hmain hmass
  exact (sub_le_sub (by simpa only [mul_left_comm k, mul_assoc] using hlow) herr).trans hfinite


/-! ### Level arithmetic -/

lemma winLevel_ge (N : ℕ) : (N : ℝ) ^ (11 / 50 : ℝ) ≤ (winLevel N : ℝ) := by
  unfold winLevel
  exact_mod_cast (Nat.lt_floor_add_one ((N : ℝ) ^ (11 / 50 : ℝ))).le

lemma winLevel_le (N : ℕ) : (winLevel N : ℝ) ≤ (N : ℝ) ^ (11 / 50 : ℝ) + 1 := by
  unfold winLevel
  have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (11 / 50 : ℝ))
  push_cast
  linarith

lemma winCut_ge (N : ℕ) : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (winCut N : ℝ) := by
  unfold winCut
  have h := Real.rpow_le_rpow (by positivity) (winLevel_ge N)
    (by norm_num : (0 : ℝ) ≤ 1 / (11 / 5))
  have h2 : ((N : ℝ) ^ (11 / 50 : ℝ)) ^ (1 / (11 / 5 : ℝ)) = (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  rw [h2] at h
  exact h.trans (Nat.le_ceil _)

lemma ceil_tenth_le_winCut (N : ℕ) : ⌈(N : ℝ) ^ (1 / 10 : ℝ)⌉₊ ≤ winCut N :=
  Nat.ceil_le.mpr (winCut_ge N)

lemma winCut_le_winLevel (N : ℕ) (hD : 1 ≤ (winLevel N : ℝ)) :
    winCut N ≤ winLevel N := by
  unfold winCut
  refine Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hD
    (by norm_num : (1 / (11 / 5) : ℝ) ≤ 1)).trans ?_)
  rw [Real.rpow_one]

/-! ### The product over the sieving primes, with the D(N) factor -/

lemma winV_eq (N z : ℕ) :
    winV N z =
      (∏ q ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1))) *
      ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
  have hunion : (Ico 3 z).filter Nat.Prime =
      winSievePrimes N z ∪ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N) := by
    ext q
    by_cases h : q ∣ N <;> simp [winSievePrimes, h]
  have hdisj : Disjoint (winSievePrimes N z)
      (((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (mem_winSievePrimes.mp hq1).2.2.2 (mem_filter.mp hq2).2
  have hprod : (∏ q ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1))) =
      winV N z * ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        (1 - 1 / ((q : ℝ) - 1)) := by
    have hL : (∏ q ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1))) =
        ∏ q ∈ winSievePrimes N z ∪ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
          (1 - 1 / ((q : ℝ) - 1)) := by
      rw [← hunion]
    rw [hL, Finset.prod_union hdisj]
    rfl
  have hpos : 0 < ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
      (1 - 1 / ((q : ℝ) - 1)) := by
    refine Finset.prod_pos fun q hq => ?_
    have h3 : (3 : ℝ) ≤ q := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hle : 1 / ((q : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hinv : (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
      (1 - 1 / ((q : ℝ) - 1)))⁻¹ =
      ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h3 : (3 : ℝ) ≤ q := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
    calc (1 - 1 / ((q : ℝ) - 1))⁻¹ = (((q : ℝ) - 2) / ((q : ℝ) - 1))⁻¹ := by
          congr 1
          field_simp [hq1]
          ring
      _ = ((q : ℝ) - 1) / ((q : ℝ) - 2) := inv_div _ _
  calc winV N z =
      (winV N z * ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        (1 - 1 / ((q : ℝ) - 1))) *
      (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        (1 - 1 / ((q : ℝ) - 1)))⁻¹ := by
        have h : (winV N z * ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
            (1 - 1 / ((q : ℝ) - 1))) *
            (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
              (1 - 1 / ((q : ℝ) - 1)))⁻¹ =
            winV N z * ((∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
              (1 - 1 / ((q : ℝ) - 1))) *
              (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
                (1 - 1 / ((q : ℝ) - 1)))⁻¹) := by ring
        rw [h, mul_inv_cancel₀ hpos.ne', mul_one]
    _ = (∏ q ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1))) *
        (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
          (1 - 1 / ((q : ℝ) - 1)))⁻¹ := by rw [hprod]
    _ = _ := by rw [hinv]

lemma one_le_Dprod (N : ℕ) : 1 ≤ Dprod N := by
  unfold Dprod
  have h1 : (1 : ℝ) = ∏ _q ∈ N.primeFactors.filter (fun q => 2 < q), (1 : ℝ) := by
    simp
  rw [h1]
  refine Finset.prod_le_prod₀ (fun q hq => by norm_num) (fun q hq => ?_)
  have h3 : (3 : ℝ) ≤ q := by
    have : 2 < q := (mem_filter.mp hq).2
    exact_mod_cast (by omega : 3 ≤ q)
  rw [one_le_div (by linarith)]
  linarith

lemma card_large_factors_le (N z : ℕ) (hN2 : 2 ≤ N) (hz : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ)) :
    ((N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q)).card : ℝ) ≤ 10 := by
  set T := N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q) with hT
  have hmem : ∀ q : ℕ, q ∈ T ↔ q ∈ N.primeFactors ∧ (2 < q ∧ z ≤ q) := by
    intro q; rw [hT]; exact mem_filter
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have h1 : (z : ℝ) ^ T.card ≤ ∏ q ∈ T, (q : ℝ) := by
    calc (z : ℝ) ^ T.card = ∏ _q ∈ T, (z : ℝ) := by simp [Finset.prod_const]
      _ ≤ ∏ q ∈ T, (q : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => hz0) (fun q hq => by
          exact_mod_cast ((hmem q).mp hq).2.2)
  have hsub : T ⊆ N.primeFactors := fun q hq => ((hmem q).mp hq).1
  have hN0 : 0 < N := by omega
  have hdvd : (∏ q ∈ T, q) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd N)
  have h2 : (∏ q ∈ T, (q : ℝ)) ≤ (N : ℝ) := by
    have h2' : (∏ q ∈ T, q) ≤ N := Nat.le_of_dvd hN0 hdvd
    have hcast : (∏ q ∈ T, (q : ℝ)) = ((∏ q ∈ T, q : ℕ) : ℝ) :=
      (Finset.prod_natCast T (fun q => q)).symm
    rw [hcast]
    exact_mod_cast h2'
  have h3 : (T.card : ℝ) * Real.log (z : ℝ) ≤ Real.log (N : ℝ) := by
    have hpos : 0 < ∏ q ∈ T, (q : ℝ) :=
      Finset.prod_pos fun q hq => by
        have := (Nat.prime_of_mem_primeFactors ((hmem q).mp hq).1).two_le
        exact_mod_cast (by omega : 0 < q)
    have hzpos : 0 < (z : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hN0) _) hz
    have hzpow : 0 < (z : ℝ) ^ T.card := pow_pos hzpos _
    have h4 := Real.log_le_log hzpow (h1.trans h2)
    rwa [Real.log_pow] at h4
  have h5 : (1 / 10 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
    have h6 := Real.log_le_log (by positivity) hz
    rw [Real.log_rpow (by positivity)] at h6
    exact h6
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have h6 : (T.card : ℝ) * ((1 / 10 : ℝ) * Real.log (N : ℝ)) ≤
      (T.card : ℝ) * Real.log (z : ℝ) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h7 : (T.card : ℝ) * ((1 / 10 : ℝ) * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := h6.trans h3
  have h8 : (T.card : ℝ) * (1 / 10 : ℝ) ≤ 1 := by
    have h7' : (T.card : ℝ) * (1 / 10 : ℝ) * Real.log (N : ℝ) ≤ 1 * Real.log (N : ℝ) := by
      have : (T.card : ℝ) * (1 / 10 : ℝ) * Real.log (N : ℝ) =
          (T.card : ℝ) * ((1 / 10 : ℝ) * Real.log (N : ℝ)) := by ring
      linarith
    exact le_of_mul_le_mul_right h7' hlogpos
  linarith

lemma prod_large_factors_le_two (N z : ℕ) (hN2 : 2 ≤ N) (hz42 : 42 ≤ z)
    (hz : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ)) :
    (∏ q ∈ (N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q)),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)) ≤ 2 := by
  set T := N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q) with hT
  have hmem : ∀ q : ℕ, q ∈ T ↔ q ∈ N.primeFactors ∧ (2 < q ∧ z ≤ q) := by
    intro q; rw [hT]; exact mem_filter
  have hfac : ∀ q ∈ T, ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤ 1 + 1 / 40 := by
    intro q hq
    have hzq : (42 : ℝ) ≤ q := by
      have : 42 ≤ q := hz42.trans ((hmem q).mp hq).2.2
      exact_mod_cast this
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h1 : (∏ q ∈ T, ((q : ℝ) - 1) / ((q : ℝ) - 2)) ≤ ∏ _q ∈ T, (1 + 1 / 40 : ℝ) :=
    Finset.prod_le_prod₀ (fun q hq => by
      have : (3 : ℝ) ≤ q := by
        have : 2 < q := ((hmem q).mp hq).2.1
        exact_mod_cast (by omega : 3 ≤ q)
      have : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      exact div_nonneg (by linarith) (by linarith)) hfac
  rw [Finset.prod_const] at h1
  have hcard : (T.card : ℝ) ≤ 10 := card_large_factors_le N z hN2 hz
  have h2 : (1 + 1 / 40 : ℝ) ^ T.card ≤ (1 + 1 / 40 : ℝ) ^ (10 : ℕ) := by
    have : (T.card : ℕ) ≤ 10 := by exact_mod_cast hcard
    exact pow_le_pow_right₀ (by norm_num) this
  have h3 : (1 + 1 / 40 : ℝ) ^ (10 : ℕ) ≤ 2 := by norm_num
  exact h1.trans (h2.trans h3)

lemma Dprod_split (N z : ℕ) (hN : N ≠ 0) :
    Dprod N =
      (∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
        ((q : ℝ) - 1) / ((q : ℝ) - 2)) *
      ∏ q ∈ (N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q)),
        ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
  change (∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q : ℝ) - 1) / ((q : ℝ) - 2)) = _
  have hunion : N.primeFactors.filter (fun q => 2 < q) =
      ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N) ∪
        N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q) := by
    ext q
    simp only [mem_filter, mem_Ico, Nat.mem_primeFactors, mem_union]
    constructor
    · rintro ⟨⟨hqpr, hqdvd, _⟩, hq2⟩
      by_cases hqz : q < z
      · exact Or.inl ⟨⟨⟨by omega, hqz⟩, hqpr⟩, hqdvd⟩
      · exact Or.inr ⟨⟨hqpr, hqdvd, hN⟩, hq2, le_of_not_gt hqz⟩
    · rintro (⟨⟨⟨hq3, hqz⟩, hqpr⟩, hqdvd⟩ | ⟨⟨hqpr, hqdvd, _⟩, hq2, hqz⟩)
      · exact ⟨⟨hqpr, hqdvd, hN⟩, by omega⟩
      · exact ⟨⟨hqpr, hqdvd, hN⟩, hq2⟩
  have hdisj : Disjoint (((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N))
      (N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hlt : q < z := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq1).1).1).2
    have hge : z ≤ q := (mem_filter.mp hq2).2.2
    omega
  rw [hunion, Finset.prod_union hdisj]

lemma winV_lower (cm : ℝ) (hcm : 0 < cm) (z₀ : ℕ)
    (hmert : ∀ z : ℕ, z₀ ≤ z →
      cm / Real.log (z : ℝ) ≤
        ∏ q ∈ (Finset.Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)))
    (N z : ℕ) (hN2 : 2 ≤ N) (hz42 : 42 ≤ z)
    (hzN : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ)) (hz₀ : z₀ ≤ z) :
    (cm / 2) * Dprod N / Real.log (z : ℝ) ≤ winV N z := by
  have hP : cm / Real.log (z : ℝ) ≤
      ∏ q ∈ (Finset.Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) := hmert z hz₀
  have hPpos : 0 < ∏ q ∈ (Finset.Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) := by
    refine Finset.prod_pos fun q hq => ?_
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
    have hle : 1 / ((q : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hSNnonneg : 0 ≤ ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
      ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    refine Finset.prod_nonneg fun q hq => ?_
    have h3 : (3 : ℝ) ≤ q := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    exact div_nonneg (by linarith) (by linarith)
  have hT : (∏ q ∈ (N.primeFactors.filter (fun q => 2 < q ∧ z ≤ q)),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)) ≤ 2 := prod_large_factors_le_two N z hN2 hz42 hzN
  have hSN : Dprod N / 2 ≤ ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
      ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    have hsplit := Dprod_split N z (by omega)
    rw [hsplit]
    nlinarith
  calc (cm / 2) * Dprod N / Real.log (z : ℝ)
      = (cm / Real.log (z : ℝ)) * (Dprod N / 2) := by ring
    _ ≤ (∏ q ∈ (Finset.Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1))) *
        ∏ q ∈ ((Ico 3 z).filter Nat.Prime).filter (fun q => q ∣ N),
          ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
        mul_le_mul hP hSN (div_nonneg (by linarith [one_le_Dprod N]) (by norm_num)) hPpos.le
    _ = winV N z := (winV_eq N z).symm

/-! ### Mertens for the odd primes -/

lemma mertens_odd_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
      c / Real.log (z : ℝ) ≤
        ∏ q ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) := by
  have hL : 0 < pan_C2 * Real.exp (-Real.eulerMascheroniConstant) :=
    mul_pos pan_C2_pos (Real.exp_pos _)
  refine ⟨pan_C2 * Real.exp (-Real.eulerMascheroniConstant), hL, ?_⟩
  have ht := pan_V_full_mul_log_tendsto.eventually
    (Ioi_mem_nhds (by linarith :
      pan_C2 * Real.exp (-Real.eulerMascheroniConstant) <
        2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)))
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp ht
  refine ⟨max z₀ 3, fun z hz => ?_⟩
  have h1 := hz₀ z (le_of_max_le_left hz)
  have hz3 : 3 ≤ z := le_of_max_le_right hz
  have hlogpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have h2 : pan_C2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) ≤
      pan_V_full z := by
    rw [div_le_iff₀ hlogpos]
    exact h1.le
  exact h2

/-! ### The master theorem -/

lemma psi_sub_theta_mono {x y : ℝ} (hxy : x ≤ y) :
    Chebyshev.psi x - Chebyshev.theta x ≤ Chebyshev.psi y - Chebyshev.theta y := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    have h1 := (Finset.mem_filter.mp ht).1
    have h2 := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp h1).1, le_trans (Finset.mem_Ioc.mp h1).2 (Nat.floor_mono hxy)⟩, h2⟩
  · intro t _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

lemma coprime_mod_of_dvd (N z d : ℕ) (hd : d ∣ winPrimorial N z) :
    (N % d).Coprime d := by
  have hNP : N.Coprime (winPrimorial N z) := by
    unfold winPrimorial
    refine (Nat.coprime_prod_right_iff).mpr fun q hq => ?_
    have hq' := mem_winSievePrimes.mp hq
    exact ((hq'.2.2.1.coprime_iff_not_dvd).mpr hq'.2.2.2).symm
  have h1 : IsRelPrime N (winPrimorial N z) := (Nat.coprime_iff_isRelPrime).mp hNP
  have h2 : IsRelPrime N d := by
    intro x hxN hxd
    exact h1 hxN (hxd.trans hd)
  have h3 : IsRelPrime (N % d) d := by
    intro x hx1 hx2
    refine h2 ?_ hx2
    have hN : N % d + d * (N / d) = N := Nat.mod_add_div N d
    rw [← hN]
    exact hx1.add (hx2.mul_right _)
  exact (Nat.coprime_iff_isRelPrime).mpr h3

lemma winSieve_rem_abs (N A H z d : ℕ) (hAH : A + H ≤ N) (hH : H ≤ A) (hd1 : 1 ≤ d)
    (hd : d ∣ winPrimorial N z) :
    |(winSieve N A H z).rem d| ≤
      (psiWorst A H d (fullPsiMass A H) : ℝ) +
        (Chebyshev.psi ((2 * A : ℕ) : ℝ) - Chebyshev.theta ((2 * A : ℕ) : ℝ)) := by
  rw [winSieve_rem N A H z d hAH]
  have hp := powers_in_class (X := A) (H := H) (q := d) (a := N % d) hH
  have hw := psi_error_le_worst (X := A) (H := H) (q := d) (a := N % d) (fullPsiMass A H)
    (Nat.mod_lt N (by omega)) (coprime_mod_of_dvd N z d hd)
  have h1 : |thetaWindow A H d (N % d) - fullPsiMass A H / (d.totient : ℝ)| ≤
      |thetaWindow A H d (N % d) - psiWindow A H d (N % d)| +
        |psiWindow A H d (N % d) - fullPsiMass A H / (d.totient : ℝ)| := abs_sub_le _ _ _
  have h2 : |thetaWindow A H d (N % d) - psiWindow A H d (N % d)| ≤
      Chebyshev.psi ((2 * A : ℕ) : ℝ) - Chebyshev.theta ((2 * A : ℕ) : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg hp.1]
    have hcast : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
    rw [hcast]
    exact hp.2
  linarith

lemma eventually_pow_log_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^k ≤ C * (N:ℝ)^δ := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have hcomp : Tendsto (fun N : ℕ => Real.log ((N:ℝ)^δ) ^ k / (N:ℝ)^δ) atTop (nhds 0) :=
    ht.comp ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev := hcomp.eventually (Iio_mem_nhds (by positivity : 0 < C * δ ^ k))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log ((N:ℝ)^δ) = δ * Real.log (N:ℝ) := Real.log_rpow hN0 δ
  rw [hlog] at hN
  have hNδ : 0 < (N:ℝ)^δ := Real.rpow_pos_of_pos hN0 δ
  rw [div_lt_iff₀ hNδ] at hN
  have hδk : 0 < δ ^ k := pow_pos hδ k
  have hN' : δ ^ k * (Real.log (N:ℝ)) ^ k < C * δ ^ k * (N:ℝ) ^ δ := by
    have h := hN
    rw [mul_pow] at h
    linarith
  have hstep : δ ^ k * (Real.log (N:ℝ)) ^ k ≤ δ ^ k * (C * (N:ℝ) ^ δ) := by linarith
  exact le_of_mul_le_mul_left hstep hδk

set_option maxHeartbeats 4000000 in
theorem window_lower_of_bv
    (hbv : ∀ᶠ X : ℕ in atTop, ∀ D H : ℕ, (D:ℝ) ≤ (X:ℝ)^(3/10:ℝ) → H ≤ X →
      (X:ℝ)^(87125/100000:ℝ) ≤ 2*(H:ℝ) →
      (∑ q ∈ Finset.Icc 1 D, (psiWorst X H q (fullPsiMass X H):ℝ)) ≤ (H:ℝ)/(Real.log (X:ℝ))^5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ A H : ℕ, Even N → 2 * A ≤ N → A + H ≤ N →
      (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → (A = 0 ∨ (N:ℝ)^(697/800:ℝ) ≤ (H:ℝ)) →
      c * Dprod N * (H:ℝ) / (Real.log (N:ℝ))^2 ≤
        (((winPrimes (max A ((H + 1) / 2)) (H / 2)).filter
          (fun p => (N - p).Coprime (winPrimorial N (winCut N)))).card : ℝ) := by
  obtain ⟨K, hK2, hK⟩ := winSieve_local
  obtain ⟨κ, hκ, D₀, hros⟩ := RoughFifthSieve.fixedLowerDensity hK2
  obtain ⟨cm, hcm, z₀, hmert⟩ := mertens_odd_lower
  obtain ⟨P, hP⟩ := TH8000Zeta.principal_window_mass
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbv
  let c : ℝ := κ * cm / 200
  have hc : 0 < c := by positivity
  have hEv1 : ∀ᶠ N : ℕ in atTop, 100 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 100
  have hEv2 : ∀ᶠ N : ℕ in atTop, N₁ ≤ N := eventually_ge_atTop N₁
  have hEv3 : ∀ᶠ N : ℕ in atTop, P ≤ (N:ℝ)^(817/1000:ℝ) / 4 := by
    have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 817/1000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * P)
    filter_upwards [h] with N hN
    have hN' : 4 * P ≤ (N:ℝ)^(817/1000:ℝ) := hN
    linarith
  have hEv4 : ∀ᶠ N : ℕ in atTop, 2 ^ (8/5 : ℝ) ≤ (N:ℝ)^(251/10000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 251/10000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 ^ (8/5 : ℝ))
  have hEv5 : ∀ᶠ N : ℕ in atTop, max 42 (max (z₀:ℝ) 2) ≤ (N:ℝ)^(1/10:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 42 (max (z₀:ℝ) 2))
  have hEv6 : ∀ᶠ N : ℕ in atTop, (D₀:ℝ) ≤ (N:ℝ)^(11/50:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/50)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (D₀:ℝ)
  have hEv7 : ∀ᶠ N : ℕ in atTop, max 1 (1 / (c * (4/5:ℝ)^5)) ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have hEv8 := eventually_pow_log_le 2 (97/1000) (by norm_num) (5*c/4) (by positivity)
  have hEv9 := eventually_pow_log_le 3 (817/1000) (by norm_num) (4*c) (by positivity)
  have hEv10 : ∀ᶠ N : ℕ in atTop, (N₁:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) / 4 := by
    have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 817/1000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * (N₁:ℝ))
    filter_upwards [h] with N hN
    have hN' : 4 * (N₁:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) := hN
    linarith
  refine ⟨40 * c, by positivity, ?_⟩
  filter_upwards [hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, hEv8, hEv9, hEv10] with
    N hlogN hN₁N hPN hlevN hzN hDN hlogc hpl2 hpl3 hN₁R
  intro A H he h2A hAH hH817 hdisj
  have hNne : N ≠ 0 := by
    intro h0
    rw [h0] at hlogN
    simp at hlogN
    linarith
  have hNpos : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hNne
  have hlogNpos : 0 < Real.log (N:ℝ) := by linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hH1 : 1 ≤ H := by
    have h1 : (1:ℝ) ≤ (H:ℝ) := (Real.one_le_rpow hN1 (by norm_num)).trans hH817
    exact_mod_cast h1
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH1
  have hz42R : (42:ℝ) ≤ (N:ℝ)^(1/10:ℝ) := le_trans (le_max_left _ _) hzN
  have hz0R : (z₀:ℝ) ≤ (N:ℝ)^(1/10:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hzN
  have hz2R : (2:ℝ) ≤ (N:ℝ)^(1/10:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hzN
  have hH4 : 4 ≤ H := by
    have h2 : (N:ℝ)^(1/10:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact_mod_cast (by linarith : (4:ℝ) ≤ (H:ℝ))
  have hH4R : (4:ℝ) ≤ H := by exact_mod_cast hH4
  -- the sub-window
  have hAs_ge : (H + 1) / 2 ≤ max A ((H + 1) / 2) := le_max_right _ _
  have hA_ge : A ≤ max A ((H + 1) / 2) := le_max_left _ _
  have hHsAs : H / 2 ≤ max A ((H + 1) / 2) := by omega
  have hsumAH : max A ((H + 1) / 2) + H / 2 ≤ A + H := by
    have h1 : max A ((H + 1) / 2) ≤ A + (H + 1) / 2 := max_le (by omega) (by omega)
    omega
  -- the window position, for the BV hypothesis
  have hAs817 : (N:ℝ)^(817/1000:ℝ) / 4 ≤ ((max A ((H + 1) / 2) : ℕ) : ℝ) := by
    calc (N:ℝ)^(817/1000:ℝ) / 4 ≤ (H:ℝ) / 4 := by linarith
      _ ≤ (((H + 1) / 2 : ℕ) : ℝ) := by
        have hq : ((H + 1) / 2 : ℕ) * 2 ≥ H := by omega
        have hq' : ((((H + 1) / 2 : ℕ) : ℝ)) * 2 ≥ (H:ℝ) := by exact_mod_cast hq
        have hq1 : (1:ℝ) ≤ (((H + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ (H + 1) / 2)
        linarith
      _ ≤ _ := Nat.cast_le.mpr hAs_ge
  have hlogAs : (4/5 : ℝ) * Real.log (N:ℝ) ≤ Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ) := by
    have h2 := Real.log_le_log (by positivity) hAs817
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h2
    have hlog4 : Real.log 4 < 1.4 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      have h5 := Real.log_two_lt_d9
      linarith
    linarith
  have hlogAspos : 0 < Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ) := by linarith
  have hbvX : ((max A ((H + 1) / 2) : ℕ) : ℝ)^(87125/100000:ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) := by
    by_cases hA : A ≤ (H + 1) / 2
    · have hAsH : max A ((H + 1) / 2) ≤ H := by omega
      have hHe : (H:ℝ)^(87125/100000:ℝ) ≤ (H:ℝ) / 2 := by
        have h1 : (2:ℝ) ≤ (H:ℝ)^(12875/100000:ℝ) := by
          calc (2:ℝ) ≤ (N:ℝ)^(1/10:ℝ) := hz2R
            _ ≤ ((N:ℝ)^(817/1000:ℝ))^(12875/100000:ℝ) := by
                rw [← Real.rpow_mul hNpos.le]
                exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ ≤ (H:ℝ)^(12875/100000:ℝ) :=
                Real.rpow_le_rpow (by positivity) hH817 (by norm_num)
        have h2 : (H:ℝ) = (H:ℝ)^(87125/100000:ℝ) * (H:ℝ)^(12875/100000:ℝ) := by
          rw [← Real.rpow_add hHpos]
          norm_num
        nlinarith
      have h2Hs : (H:ℝ)/2 ≤ 2 * ((H / 2 : ℕ) : ℝ) := by
        have hq : H - 1 ≤ 2 * (H / 2) := by omega
        have hq' : (H:ℝ) - 1 ≤ 2 * ((H / 2 : ℕ) : ℝ) := by exact_mod_cast hq
        linarith
      calc ((max A ((H + 1) / 2) : ℕ) : ℝ)^(87125/100000:ℝ)
          ≤ (H:ℝ)^(87125/100000:ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAsH) (by norm_num)
        _ ≤ (H:ℝ)/2 := hHe
        _ ≤ 2 * ((H / 2 : ℕ) : ℝ) := h2Hs
    · have hAs : max A ((H + 1) / 2) = A := max_eq_left (by omega)
      have hApos : 0 < A := by omega
      have hH697 : (N:ℝ)^(697/800:ℝ) ≤ (H:ℝ) := hdisj.resolve_left (by omega)
      have hAsN : ((max A ((H + 1) / 2) : ℕ) : ℝ) ≤ (N:ℝ)/2 := by
        have h2As : 2 * max A ((H + 1) / 2) ≤ N := by omega
        have h2As' : (2:ℝ) * ((max A ((H + 1) / 2) : ℕ) : ℝ) ≤ (N:ℝ) := by
          exact_mod_cast h2As
        linarith
      have h2e : (4/3 : ℝ) ≤ 2 ^ (87125/100000 : ℝ) := by
        have h1 : (4/3:ℝ) ≤ 2 ^ (1/2 : ℝ) := by
          have hsq : ((2:ℝ) ^ (1/2 : ℝ)) ^ (2:ℕ) = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hsq2 : ((4/3:ℝ))^2 ≤ ((2:ℝ) ^ (1/2 : ℝ)) ^ (2:ℕ) := by
            rw [hsq]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1/2:ℝ)]
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have hstep : ((N:ℝ)/2)^(87125/100000:ℝ) ≤ (3/4) * (N:ℝ)^(87125/100000:ℝ) := by
        rw [Real.div_rpow hNpos.le (by norm_num)]
        rw [div_le_iff₀ (by positivity)]
        have h1 : (1:ℝ) ≤ (3/4) * 2 ^ (87125/100000 : ℝ) := by linarith
        have h2 : (N:ℝ)^(87125/100000:ℝ) * 1 ≤
            (N:ℝ)^(87125/100000:ℝ) * ((3/4) * 2 ^ (87125/100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have h2Hs : (3/4:ℝ) * (H:ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) := by
        have hq : H - 1 ≤ 2 * (H / 2) := by omega
        have hq' : (H:ℝ) - 1 ≤ 2 * ((H / 2 : ℕ) : ℝ) := by exact_mod_cast hq
        linarith
      calc ((max A ((H + 1) / 2) : ℕ) : ℝ)^(87125/100000:ℝ)
          ≤ ((N:ℝ)/2)^(87125/100000:ℝ) :=
            Real.rpow_le_rpow (by positivity) hAsN (by norm_num)
        _ ≤ (3/4) * (N:ℝ)^(87125/100000:ℝ) := hstep
        _ ≤ (3/4) * (N:ℝ)^(697/800:ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num)
        _ ≤ (3/4) * (H:ℝ) := mul_le_mul_of_nonneg_left hH697 (by norm_num)
        _ ≤ 2 * ((H / 2 : ℕ) : ℝ) := h2Hs
  -- the level of distribution
  have hlevD : (winLevel N : ℝ) ≤ 2 * (N:ℝ)^(11/50:ℝ) := by
    have h1 : (winLevel N : ℝ) ≤ (N:ℝ)^(11/50:ℝ) + 1 := winLevel_le N
    have h2 : (1:ℝ) ≤ (N:ℝ)^(11/50:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith
  have hlev1 : (1:ℝ) ≤ (winLevel N : ℝ) := by
    unfold winLevel
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌊(N:ℝ)^(11/50:ℝ)⌋₊]
  have hlevel : (winLevel N : ℝ) ≤ ((max A ((H + 1) / 2) : ℕ) : ℝ)^(3/10:ℝ) := by
    have h5 : 2 * (N:ℝ)^(11/50:ℝ) ≤ ((N:ℝ)^(817/1000:ℝ)/4)^(3/10:ℝ) := by
      have h4 : ((N:ℝ)^(817/1000:ℝ)/4)^(3/10:ℝ) = (N:ℝ)^(2451/10000:ℝ) / 2^(3/5:ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by positivity)]
        have h42 : (4:ℝ)^(3/10:ℝ) = 2^(3/5:ℝ) := by
          rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num),
            show ((2:ℕ):ℝ) * (3/10:ℝ) = 3/5 by norm_num]
        rw [h42]
        norm_num
      rw [h4, le_div_iff₀ (by positivity)]
      have hkey : (N:ℝ)^(11/50:ℝ) * 2 ^ (8/5 : ℝ) ≤ (N:ℝ)^(2451/10000:ℝ) := by
        calc (N:ℝ)^(11/50:ℝ) * 2 ^ (8/5 : ℝ)
            ≤ (N:ℝ)^(11/50:ℝ) * (N:ℝ)^(251/10000:ℝ) :=
              mul_le_mul_of_nonneg_left hlevN (by positivity)
          _ = (N:ℝ)^(2451/10000:ℝ) := by
              rw [← Real.rpow_add hNpos,
                show (11/50:ℝ) + 251/10000 = 2451/10000 by norm_num]
      have heq : 2 * (N:ℝ)^(11/50:ℝ) * 2^(3/5:ℝ) = (N:ℝ)^(11/50:ℝ) * 2 ^ (8/5 : ℝ) := by
        have h1 : (2:ℝ) * 2^(3/5:ℝ) = 2 ^ (8/5 : ℝ) := by
          have h2 : (2:ℝ)^(1:ℝ) * 2^(3/5:ℝ) = 2^(8/5:ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
              show (1:ℝ) + 3/5 = 8/5 by norm_num]
          rwa [Real.rpow_one] at h2
        calc 2 * (N:ℝ)^(11/50:ℝ) * 2^(3/5:ℝ)
            = (N:ℝ)^(11/50:ℝ) * ((2:ℝ) * 2^(3/5:ℝ)) := by ring
          _ = (N:ℝ)^(11/50:ℝ) * 2 ^ (8/5 : ℝ) := by rw [h1]
      linarith
    exact (hlevD.trans h5).trans (Real.rpow_le_rpow (by positivity) hAs817 (by norm_num))
  -- the sieving cut
  have hz42 : 42 ≤ winCut N := by exact_mod_cast (le_trans hz42R (winCut_ge N))
  have hz₀ : z₀ ≤ winCut N := by exact_mod_cast (le_trans hz0R (winCut_ge N))
  have hz2 : 2 ≤ winCut N := by exact_mod_cast (le_trans hz2R (winCut_ge N))
  have hD₀ : D₀ ≤ winLevel N := by exact_mod_cast (le_trans hDN (winLevel_ge N))
  have hcutD : winCut N ≤ winLevel N := winCut_le_winLevel N hlev1
  have hlogz : Real.log (winCut N : ℝ) ≤ (1/5) * Real.log (N:ℝ) := by
    have h1 : (winCut N : ℝ) ≤ (winLevel N : ℝ)^(1/(11/5:ℝ)) + 1 := by
      unfold winCut
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hzle : (winCut N : ℝ) ≤ 2 * (N:ℝ)^(1/10:ℝ) + 1 := by
      calc (winCut N : ℝ) ≤ (winLevel N : ℝ)^(1/(11/5:ℝ)) + 1 := h1
        _ ≤ (2 * (N:ℝ)^(11/50:ℝ))^(1/(11/5:ℝ)) + 1 := by
            have h3 : (winLevel N : ℝ)^(1/(11/5:ℝ)) ≤
                (2 * (N:ℝ)^(11/50:ℝ))^(1/(11/5:ℝ)) :=
              Real.rpow_le_rpow (by linarith) hlevD (by norm_num)
            linarith
        _ = 2^(1/(11/5:ℝ)) * (N:ℝ)^(1/10:ℝ) + 1 := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ 2 * (N:ℝ)^(1/10:ℝ) + 1 := by
            have h2 : (2:ℝ)^(1/(11/5:ℝ)) ≤ (2:ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2
            have h3 : (2:ℝ)^(1/(11/5:ℝ)) * (N:ℝ)^(1/10:ℝ) ≤ 2 * (N:ℝ)^(1/10:ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
            linarith
    have h2 : (winCut N : ℝ) ≤ 3 * (N:ℝ)^(1/10:ℝ) := by
      have h3 : (1:ℝ) ≤ (N:ℝ)^(1/10:ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    calc Real.log (winCut N : ℝ) ≤ Real.log (3 * (N:ℝ)^(1/10:ℝ)) :=
          Real.log_le_log (by positivity) h2
      _ = Real.log 3 + (1/10) * Real.log (N:ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos]
      _ ≤ (1/5) * Real.log (N:ℝ) := by
          have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
          linarith
  have hlogzpos : 0 < Real.log (winCut N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < winCut N))
  -- the main term
  have hM : (H:ℝ)/6 ≤ fullPsiMass (max A ((H + 1) / 2)) (H / 2) := by
    have h23 : (((max A ((H + 1) / 2) : ℕ) : ℝ))^(2/3:ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) := by
      calc (((max A ((H + 1) / 2) : ℕ) : ℝ))^(2/3:ℝ)
          ≤ (((max A ((H + 1) / 2) : ℕ) : ℝ))^(87125/100000:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by
              exact_mod_cast (by omega : 1 ≤ max A ((H + 1) / 2))) (by norm_num)
        _ ≤ 2 * ((H / 2 : ℕ) : ℝ) := hbvX
    have hmass := hP ((max A ((H + 1) / 2) : ℕ) : ℝ) (by linarith [hAs817, hPN])
      (H / 2) (by exact_mod_cast hHsAs) h23
    have hHs : (H:ℝ)/3 ≤ ((H / 2 : ℕ) : ℝ) := by
      have hq : H - 1 ≤ 2 * (H / 2) := by omega
      have hq' : (H:ℝ) - 1 ≤ 2 * ((H / 2 : ℕ) : ℝ) := by exact_mod_cast hq
      linarith
    have hfloor : (⌊((max A ((H + 1) / 2) : ℕ) : ℝ)⌋₊ : ℕ) = max A ((H + 1) / 2) :=
      Nat.floor_natCast _
    rw [hfloor] at hmass
    unfold fullPsiMass
    linarith
  have hV : (cm / 2) * Dprod N / Real.log (winCut N : ℝ) ≤ winV N (winCut N) :=
    winV_lower cm hcm z₀ hmert N (winCut N) (by omega) hz42 (winCut_ge N) hz₀
  have hV' : 5 * cm / 2 * Dprod N / Real.log (N:ℝ) ≤ winV N (winCut N) := by
    have hpos : 0 < (cm / 2) * Dprod N := by
      have h1 := one_le_Dprod N
      positivity
    calc 5 * cm / 2 * Dprod N / Real.log (N:ℝ)
        = (cm / 2) * Dprod N / ((1/5) * Real.log (N:ℝ)) := by ring
      _ ≤ (cm / 2) * Dprod N / Real.log (winCut N : ℝ) :=
          div_le_div_of_nonneg_left hpos.le hlogzpos hlogz
      _ ≤ winV N (winCut N) := hV
  have hmassnn : 0 ≤ fullPsiMass (max A ((H + 1) / 2)) (H / 2) := by
    unfold fullPsiMass
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hDnn : 0 ≤ Dprod N := le_trans zero_le_one (one_le_Dprod N)
  have hmain : 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) ≤
      κ * fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) := by
    have h1 : (H:ℝ)/6 * (5 * cm / 2 * Dprod N / Real.log (N:ℝ)) ≤
        fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) := by
      have hA : 0 ≤ 5 * cm / 2 * Dprod N / Real.log (N:ℝ) :=
        div_nonneg (mul_nonneg (by positivity) hDnn) (le_of_lt hlogNpos)
      exact mul_le_mul hM hV' hA hmassnn
    have h2 : 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) ≤
        κ * ((H:ℝ)/6 * (5 * cm / 2 * Dprod N / Real.log (N:ℝ))) := by
      have hpos : 0 ≤ κ * cm * Dprod N * (H:ℝ) / Real.log (N:ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hκ) (le_of_lt hcm)) hDnn)
          (Nat.cast_nonneg H)) (le_of_lt hlogNpos)
      have heq : 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) =
          (2/5) * (κ * cm * Dprod N * (H:ℝ) / Real.log (N:ℝ)) := by
        dsimp [c]; ring
      have heq2 : κ * ((H:ℝ)/6 * (5 * cm / 2 * Dprod N / Real.log (N:ℝ))) =
          (5/12) * (κ * cm * Dprod N * (H:ℝ) / Real.log (N:ℝ)) := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos
    have h3 : κ * ((H:ℝ)/6 * (5 * cm / 2 * Dprod N / Real.log (N:ℝ))) ≤
        κ * fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) := by
      calc κ * ((H:ℝ)/6 * (5 * cm / 2 * Dprod N / Real.log (N:ℝ)))
          ≤ κ * (fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hκ)
        _ = κ * fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) := by ring
    exact h2.trans h3
  -- the Rosser lower bound
  have hzcut : winCut N = ⌈(winLevel N : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ := rfl
  have hrosser : κ * winV N (winCut N) ≤
      (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).mainSum
        (lowerRosserWeight (winPrimorial N (winCut N)) (winLevel N)) := by
    have h := hros (winLevel N) hD₀ (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N))
      (hK N (max A ((H + 1) / 2)) (H / 2) (winCut N)) (by
        rw [← hzcut]; exact hz2)
    dsimp only at h
    rw [← hzcut] at h
    rw [winSieve_suzukiVProduct, winSieve_supportedBelow] at h
    rwa [winSieve_mainSum]
  have hDsieve : ∀ p ∈ (winPrimorial N (winCut N)).primeFactors, p < winLevel N := by
    intro p hp
    rw [winPrimorial_factors] at hp
    have h1 : p < winCut N := (mem_winSievePrimes.mp hp).2.1
    omega
  have hlow := winSieve_finite_lower N (max A ((H + 1) / 2)) (H / 2) (winCut N) (winLevel N)
    hDsieve hrosser
  have htotal : (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).totalMass =
      fullPsiMass (max A ((H + 1) / 2)) (H / 2) := rfl
  rw [htotal] at hlow
  -- the error terms
  have hcheb : Chebyshev.psi ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) -
      Chebyshev.theta ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) ≤
      8 * (N:ℝ)^(1/2:ℝ) * Real.log (N:ℝ) := by
    have hmono : ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) ≤ 2 * (N:ℝ) := by
      have h1 : max A ((H + 1) / 2) ≤ N := by omega
      have h2 : ((max A ((H + 1) / 2) : ℕ) : ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr h1
      have h3 : ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) =
          2 * ((max A ((H + 1) / 2) : ℕ) : ℝ) := by push_cast; ring
      calc ((2 * max A ((H + 1) / 2) : ℕ) : ℝ)
          = 2 * ((max A ((H + 1) / 2) : ℕ) : ℝ) := h3
        _ ≤ 2 * (N:ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h1 : Chebyshev.psi ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) -
        Chebyshev.theta ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) ≤
        Chebyshev.psi (2 * (N:ℝ)) - Chebyshev.theta (2 * (N:ℝ)) := by
      exact psi_sub_theta_mono hmono
    have h2 := Chebyshev.psi_sub_theta_le (x := 2 * (N:ℝ)) (by linarith)
    have h3 : Real.log (2 * (N:ℝ)) ≤ 2 * Real.log (N:ℝ) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have h4 := Real.log_two_lt_d9
      linarith
    have h4 : Real.sqrt (2 * (N:ℝ)) ≤ 2 * (N:ℝ)^(1/2:ℝ) := by
      have h5 : (2:ℝ)^(1/2:ℝ) ≤ (2:ℝ)^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h5
      have h6 : (2:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/2:ℝ) ≤ 2 * (N:ℝ)^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hNpos.le _)
      calc Real.sqrt (2 * (N:ℝ)) = (2 * (N:ℝ))^(1/2:ℝ) := by rw [Real.sqrt_eq_rpow]
        _ = (2:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/2:ℝ) := Real.mul_rpow (by norm_num) hNpos.le
        _ ≤ 2 * (N:ℝ)^(1/2:ℝ) := h6
    calc _ ≤ 2 * Real.sqrt (2 * (N:ℝ)) * Real.log (2 * (N:ℝ)) := h1.trans h2
      _ ≤ 2 * (2 * (N:ℝ)^(1/2:ℝ)) * (2 * Real.log (N:ℝ)) := by
          have hA : 2 * Real.sqrt (2 * (N:ℝ)) ≤ 2 * (2 * (N:ℝ)^(1/2:ℝ)) :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
          have hC : 0 ≤ Real.log (2 * (N:ℝ)) := Real.log_nonneg (by linarith)
          have hD : 0 ≤ 2 * (2 * (N:ℝ)^(1/2:ℝ)) :=
            mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _))
          exact mul_le_mul hA h3 hC hD
      _ = 8 * (N:ℝ)^(1/2:ℝ) * Real.log (N:ℝ) := by ring
  have hDcheb : (winLevel N : ℝ) * (Chebyshev.psi ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) -
      Chebyshev.theta ((2 * max A ((H + 1) / 2) : ℕ) : ℝ)) ≤
      16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) := by
    have hnonneg : 0 ≤ Chebyshev.psi ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) -
        Chebyshev.theta ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi _)
    calc _ ≤ (2 * (N:ℝ)^(11/50:ℝ)) * (8 * (N:ℝ)^(1/2:ℝ) * Real.log (N:ℝ)) :=
          mul_le_mul hlevD hcheb hnonneg (by positivity)
      _ = 16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) := by
          have h1 : (N:ℝ)^(11/50:ℝ) * (N:ℝ)^(1/2:ℝ) = (N:ℝ)^(36/50:ℝ) := by
            rw [← Real.rpow_add hNpos, show (11/50:ℝ) + 1/2 = 36/50 by norm_num]
          calc 2 * (N:ℝ)^(11/50:ℝ) * (8 * (N:ℝ)^(1/2:ℝ) * Real.log (N:ℝ))
              = 16 * ((N:ℝ)^(11/50:ℝ) * (N:ℝ)^(1/2:ℝ)) * Real.log (N:ℝ) := by ring
            _ = 16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) := by rw [h1]
  have hbvsum : (∑ q ∈ Icc 1 (winLevel N),
      (psiWorst (max A ((H + 1) / 2)) (H / 2) q (fullPsiMass (max A ((H + 1) / 2)) (H / 2)) : ℝ)) ≤
      ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 :=
    hN₁ (max A ((H + 1) / 2)) (by exact_mod_cast le_trans hN₁R hAs817)
      (winLevel N) (H / 2) hlevel hHsAs hbvX
  have herr : (∑ d ∈ (Icc 1 (winLevel N)).filter (fun d => d ∣ winPrimorial N (winCut N)),
      |(winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).rem d|) ≤
      ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
        16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) := by
    set E := (Icc 1 (winLevel N)).filter (fun d => d ∣ winPrimorial N (winCut N))
    set C := Chebyshev.psi ((2 * max A ((H + 1) / 2) : ℕ) : ℝ) -
      Chebyshev.theta ((2 * max A ((H + 1) / 2) : ℕ) : ℝ)
    have h1 : (∑ d ∈ E, |(winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).rem d|) ≤
        ∑ d ∈ E, ((psiWorst (max A ((H + 1) / 2)) (H / 2) d
            (fullPsiMass (max A ((H + 1) / 2)) (H / 2)) : ℝ) + C) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
      exact winSieve_rem_abs N (max A ((H + 1) / 2)) (H / 2) (winCut N) d
        (hsumAH.trans hAH) hHsAs hd1 (mem_filter.mp hd).2
    rw [Finset.sum_add_distrib] at h1
    have h2 : (∑ d ∈ E, (psiWorst (max A ((H + 1) / 2)) (H / 2) d
        (fullPsiMass (max A ((H + 1) / 2)) (H / 2)) : ℝ)) ≤
        ∑ q ∈ Icc 1 (winLevel N), (psiWorst (max A ((H + 1) / 2)) (H / 2) q
          (fullPsiMass (max A ((H + 1) / 2)) (H / 2)) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => NNReal.coe_nonneg _)
    have h3 : (∑ _d ∈ E, C) ≤ (winLevel N : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : E.card ≤ winLevel N := by
        calc E.card ≤ (Icc 1 (winLevel N)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = winLevel N := by simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    calc _ ≤ (∑ d ∈ E, (psiWorst (max A ((H + 1) / 2)) (H / 2) d
            (fullPsiMass (max A ((H + 1) / 2)) (H / 2)) : ℝ)) + ∑ _d ∈ E, C := h1
      _ ≤ ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
          (winLevel N : ℝ) * C := add_le_add (h2.trans hbvsum) h3
      _ ≤ _ := by linarith [hDcheb]
  have hsift : 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) -
      (((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
        16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ)) ≤
      (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).siftedSum := by
    calc 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) -
          (((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
            16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ))
        ≤ κ * fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) -
          (((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
            16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ)) :=
          sub_le_sub_right hmain _
      _ ≤ κ * fullPsiMass (max A ((H + 1) / 2)) (H / 2) * winV N (winCut N) -
          ∑ d ∈ (Icc 1 (winLevel N)).filter (fun d => d ∣ winPrimorial N (winCut N)),
            |(winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).rem d| :=
          sub_le_sub_left herr _
      _ ≤ (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).siftedSum := hlow
  -- the error terms against the main term
  have hD1 : 1 ≤ Dprod N := one_le_Dprod N
  have hE1 : ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 ≤
      20 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) := by
    have hkey : 1 / (20 * c * (4/5:ℝ)^5) ≤ Dprod N * (Real.log (N:ℝ))^4 := by
      have hX : max 1 (1 / (c * (4/5:ℝ)^5)) ≤ Real.log (N:ℝ) := hlogc
      have hX1 : 1 / (c * (4/5:ℝ)^5) ≤ Real.log (N:ℝ) := le_trans (le_max_right _ _) hX
      have hX2 : 1 ≤ Real.log (N:ℝ) := le_trans (le_max_left _ _) hX
      have h1 : 1 / (20 * c * (4/5:ℝ)^5) ≤ 1 / (c * (4/5:ℝ)^5) := by
        have h2 : c * (4/5:ℝ)^5 ≤ 20 * c * (4/5:ℝ)^5 := by
          nlinarith [show 0 < c * (4/5:ℝ)^5 by positivity]
        exact one_div_le_one_div_of_le (by positivity) h2
      have h2 : 1 / (c * (4/5:ℝ)^5) ≤ (Real.log (N:ℝ))^4 := by
        calc 1 / (c * (4/5:ℝ)^5) ≤ Real.log (N:ℝ) := hX1
          _ ≤ (Real.log (N:ℝ))^4 := by
              simpa using pow_le_pow_right₀ hX2 (by norm_num : (1:ℕ) ≤ 4)
      calc 1 / (20 * c * (4/5:ℝ)^5) ≤ (Real.log (N:ℝ))^4 := h1.trans h2
        _ ≤ Dprod N * (Real.log (N:ℝ))^4 := le_mul_of_one_le_left (by positivity) hD1
    have hpow : ((4/5:ℝ) * Real.log (N:ℝ))^5 ≤
        (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) hlogAs 5
    have hHsH : ((H / 2 : ℕ) : ℝ) ≤ (H:ℝ) := by exact_mod_cast Nat.div_le_self H 2
    have hL5 : 0 < (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 := pow_pos hlogAspos 5
    have hpos5 : 0 < ((4/5:ℝ) * Real.log (N:ℝ))^5 := by positivity
    have hstep : ((H / 2 : ℕ) : ℝ) * Real.log (N:ℝ) /
        (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 ≤
        (H:ℝ) * Real.log (N:ℝ) / ((4/5:ℝ) * Real.log (N:ℝ))^5 := by
      calc ((H / 2 : ℕ) : ℝ) * Real.log (N:ℝ) /
            (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5
          ≤ (H:ℝ) * Real.log (N:ℝ) /
            (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hHsH (le_of_lt hlogNpos)) hL5.le
        _ ≤ (H:ℝ) * Real.log (N:ℝ) / ((4/5:ℝ) * Real.log (N:ℝ))^5 :=
            div_le_div_of_nonneg_left (by positivity) hpos5 hpow
    have hstep2 : (H:ℝ) * Real.log (N:ℝ) / ((4/5:ℝ) * Real.log (N:ℝ))^5 =
        (H:ℝ) * (1 / ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4)) := by
      rw [mul_pow]
      have hne : (Real.log (N:ℝ)) ≠ 0 := ne_of_gt hlogNpos
      have h45 : ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4) ≠ 0 := by positivity
      field_simp [hne, h45] <;> ring
    have hstep3 : 1 / ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4) ≤ 20 * c * Dprod N := by
      have hB : 0 < (Real.log (N:ℝ))^4 := pow_pos hlogNpos 4
      have hA : 0 < (4/5:ℝ)^5 := by positivity
      have hpos1 : 0 < 20 * c * (4/5:ℝ)^5 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hkey hpos1.le
      have hL : 20 * c * (4/5:ℝ)^5 * (1 / (20 * c * (4/5:ℝ)^5)) = 1 := by
        field_simp [hpos1.ne']
      rw [hL] at hmul
      have hmul' : 1 ≤ 20 * c * Dprod N * ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4) := by
        calc 1 ≤ 20 * c * (4/5:ℝ)^5 * (Dprod N * (Real.log (N:ℝ))^4) := hmul
          _ = 20 * c * Dprod N * ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4) := by ring
      rw [div_le_iff₀ (mul_pos hA hB)]
      exact hmul'
    have hfin : ((H / 2 : ℕ) : ℝ) * Real.log (N:ℝ) ≤ 20 * c * Dprod N * (H:ℝ) *
        (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 := by
      have hfin0 : ((H / 2 : ℕ) : ℝ) * Real.log (N:ℝ) /
          (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 ≤ 20 * c * Dprod N * (H:ℝ) := by
        calc ((H / 2 : ℕ) : ℝ) * Real.log (N:ℝ) /
              (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5
            ≤ (H:ℝ) * Real.log (N:ℝ) / ((4/5:ℝ) * Real.log (N:ℝ))^5 := hstep
          _ = (H:ℝ) * (1 / ((4/5:ℝ)^5 * (Real.log (N:ℝ))^4)) := hstep2
          _ ≤ (H:ℝ) * (20 * c * Dprod N) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
          _ = 20 * c * Dprod N * (H:ℝ) := by ring
      rw [div_le_iff₀ hL5] at hfin0
      linarith [hfin0]
    rw [div_le_div_iff₀ hL5 hlogNpos]
    exact hfin
  have hE2 : 16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) ≤ 20 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) := by
    have h1 : (Real.log (N:ℝ))^2 ≤ 5*c/4 * (N:ℝ)^(97/1000:ℝ) := hpl2
    have h2 : (N:ℝ)^(36/50:ℝ) * (N:ℝ)^(97/1000:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h3 : 16 * (N:ℝ)^(36/50:ℝ) * (Real.log (N:ℝ))^2 ≤
        16 * (N:ℝ)^(36/50:ℝ) * (5*c/4 * (N:ℝ)^(97/1000:ℝ)) := by gcongr
    have h4 : 16 * (N:ℝ)^(36/50:ℝ) * (5*c/4 * (N:ℝ)^(97/1000:ℝ)) ≤
        20 * c * (N:ℝ)^(817/1000:ℝ) := by
      have heq : 16 * (N:ℝ)^(36/50:ℝ) * (5*c/4 * (N:ℝ)^(97/1000:ℝ)) =
          20 * c * ((N:ℝ)^(36/50:ℝ) * (N:ℝ)^(97/1000:ℝ)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : (N:ℝ)^(817/1000:ℝ) ≤ Dprod N * (H:ℝ) :=
      hH817.trans (le_mul_of_one_le_left (by positivity) hD1)
    have h6 : 16 * (N:ℝ)^(36/50:ℝ) * (Real.log (N:ℝ))^2 ≤ 20 * c * Dprod N * (H:ℝ) := by
      have h7 : 20 * c * (N:ℝ)^(817/1000:ℝ) ≤ 20 * c * (Dprod N * (H:ℝ)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    rw [le_div_iff₀ hlogNpos]
    have h8 : 16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) * Real.log (N:ℝ) =
        16 * (N:ℝ)^(36/50:ℝ) * (Real.log (N:ℝ))^2 := by ring
    linarith
  have hsift' : 40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) ≤
      (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).siftedSum := by
    have hsum : ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
        16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ) ≤
        40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) := by
      calc ((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
            16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ)
          ≤ 20 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) +
            20 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) := add_le_add hE1 hE2
        _ = 40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) := by ring
    calc 40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ)
        = 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) -
            (40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ)) := by ring
      _ ≤ 80 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) -
          (((H / 2 : ℕ) : ℝ) / (Real.log ((max A ((H + 1) / 2) : ℕ) : ℝ))^5 +
            16 * (N:ℝ)^(36/50:ℝ) * Real.log (N:ℝ)) := sub_le_sub_left hsum _
      _ ≤ (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).siftedSum := hsift
  -- unweighting
  set S := (winPrimes (max A ((H + 1) / 2)) (H / 2)).filter
    (fun p => (N - p).Coprime (winPrimorial N (winCut N)))
  have hsumS := winSieve_siftedSum N (max A ((H + 1) / 2)) (H / 2) (winCut N) (hsumAH.trans hAH)
  have hle : (winSieve N (max A ((H + 1) / 2)) (H / 2) (winCut N)).siftedSum ≤
      (S.card : ℝ) * Real.log (N:ℝ) := by
    rw [hsumS]
    calc ∑ p ∈ S, Real.log (p:ℝ) ≤ ∑ _p ∈ S, Real.log (N:ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (mem_winPrimes.mp (mem_filter.mp hp).1).2.2
          have hpN : p ≤ N := (mem_winPrimes.mp (mem_filter.mp hp).1).2.1.trans (hsumAH.trans hAH)
          exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpN)
      _ = (S.card : ℝ) * Real.log (N:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcardS : 40 * c * Dprod N * (H:ℝ) / (Real.log (N:ℝ))^2 ≤ (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (hsift'.trans hle) hlogNpos.le
    have hgoal : 40 * c * Dprod N * (H:ℝ) ≤ (S.card : ℝ) * (Real.log (N:ℝ))^2 := by
      have e1 : 40 * c * Dprod N * (H:ℝ) / Real.log (N:ℝ) * Real.log (N:ℝ) =
          40 * c * Dprod N * (H:ℝ) := by field_simp
      have e2 : (S.card : ℝ) * Real.log (N:ℝ) * Real.log (N:ℝ) =
          (S.card : ℝ) * (Real.log (N:ℝ))^2 := by ring
      linarith
    rwa [div_le_iff₀ (pow_pos hlogNpos 2)]
  exact hcardS

end

end Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower_aux

theorem Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower
    (hbv : ∀ᶠ X : ℕ in Filter.atTop, ∀ D H : ℕ, (D : ℝ) ≤ (X : ℝ) ^ (3 / 10 : ℝ) → H ≤ X →
      (X : ℝ) ^ (87125 / 100000 : ℝ) ≤ 2 * (H : ℝ) →
      (∑ q ∈ Finset.Icc 1 D,
        (GoldbachCentralSeven.psiWorst X H q (GoldbachCentralSeven.fullPsiMass X H) : ℝ)) ≤
        (H : ℝ) / (Real.log (X : ℝ)) ^ 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ A H : ℕ, Even N → 2 * A ≤ N → A + H ≤ N →
      (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) → (A = 0 ∨ (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ)) →
      c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ((Taskb75b545d7940d82a39a60d3e_sifted N (max A ((H + 1) / 2)) (H / 2)).card : ℝ) := by
  obtain ⟨c, hc, h⟩ :=
    Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower_aux.window_lower_of_bv hbv
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with N hN
  intro A H hEven h2A hAH hH hdisj
  exact hN A H hEven h2A hAH hH hdisj
-- @end Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower

-- @helper Taskb75b545d7940d82a39a60d3e_rough_transfer
lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_cut_ge (N : ℕ) :
    (N : ℝ) ^ (1 / 10 : ℝ) ≤ (Taskb75b545d7940d82a39a60d3e_cut N : ℝ) := by
  unfold Taskb75b545d7940d82a39a60d3e_cut Taskb75b545d7940d82a39a60d3e_level
  have hlev : (N : ℝ) ^ (11 / 50 : ℝ) ≤
      ((⌊(N : ℝ) ^ (11 / 50 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one ((N : ℝ) ^ (11 / 50 : ℝ))).le
  have h := Real.rpow_le_rpow (by positivity) hlev (by norm_num : (0 : ℝ) ≤ 1 / (11 / 5))
  have h2 : ((N : ℝ) ^ (11 / 50 : ℝ)) ^ (1 / (11 / 5 : ℝ)) = (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  rw [h2] at h
  exact h.trans (Nat.le_ceil _)

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_ceil_tenth_le (N : ℕ) :
    ⌈(N : ℝ) ^ (1 / 10 : ℝ)⌉₊ ≤ Taskb75b545d7940d82a39a60d3e_cut N :=
  Nat.ceil_le.mpr (Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_cut_ge N)

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_one_le_Dprod (N : ℕ) :
    1 ≤ Taskb75b545d7940d82a39a60d3e_Dprod N := by
  unfold Taskb75b545d7940d82a39a60d3e_Dprod
  have h1 : (1 : ℝ) = ∏ _q ∈ N.primeFactors.filter (fun q => 2 < q), (1 : ℝ) := by simp
  rw [h1]
  refine Finset.prod_le_prod₀ (fun q hq => by norm_num) (fun q hq => ?_)
  have h3 : (3 : ℝ) ≤ q := by
    have : 2 < q := (Finset.mem_filter.mp hq).2
    exact_mod_cast (by omega : 3 ≤ q)
  rw [one_le_div (by linarith)]
  linarith

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_card_primeFactors_le (N : ℕ) (hN0 : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : (2 : ℝ) ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, (q : ℝ) := by
    calc (2 : ℝ) ^ N.primeFactors.card = ∏ _q ∈ N.primeFactors, (2 : ℝ) := by
          simp [Finset.prod_const]
      _ ≤ ∏ q ∈ N.primeFactors, (q : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun q hq => by
          have := (Nat.prime_of_mem_primeFactors hq).two_le
          exact_mod_cast this)
  have h2 : (∏ q ∈ N.primeFactors, (q : ℝ)) ≤ (N : ℝ) := by
    rw [← Finset.prod_natCast]
    exact_mod_cast (Nat.le_of_dvd hN0 (Nat.prod_primeFactors_dvd N))
  have h3 := Real.log_le_log (by positivity) (h1.trans h2)
  rw [Real.log_pow] at h3
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h4 : (N.primeFactors.card : ℝ) * (1 / 2 : ℝ) ≤
      (N.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h5 : (N.primeFactors.card : ℝ) * (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := h4.trans h3
  linarith

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_sifted_subset (N A H : ℕ) (he : Even N)
    (hAH : A + H ≤ N) :
    Taskb75b545d7940d82a39a60d3e_sifted N A H ⊆
      ((Finset.Icc A (A + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
          ∀ q ∈ (N - p).primeFactors, N < q ^ 10)) ∪
      insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
        (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)))) := by
  intro p hp
  unfold Taskb75b545d7940d82a39a60d3e_sifted at hp
  rw [Finset.mem_filter, Finset.mem_filter] at hp
  obtain ⟨hp1, hcop⟩ := hp
  obtain ⟨hp2, hpr⟩ := hp1
  have hA : A < p := (Finset.mem_Ioc.mp hp2).1
  have hpAH : p ≤ A + H := (Finset.mem_Ioc.mp hp2).2
  have hpN : p ≤ N := hpAH.trans hAH
  by_cases h2 : 2 ≤ N - p
  · by_cases hrough : ∀ q ∈ (N - p).primeFactors, N < q ^ 10
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hA.le, hpAH⟩, And.intro hpr (And.intro h2 hrough)⟩))
    · refine Finset.mem_union.mpr (Or.inr ?_)
      have hex : ∃ q ∈ (N - p).primeFactors, q ^ 10 ≤ N := by
        by_contra hcon
        exact hrough fun q hq => by
          by_contra hq'
          exact hcon ⟨q, hq, by omega⟩
      obtain ⟨q, hqmem, hqN⟩ := hex
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hqdvd : q ∣ N - p := Nat.dvd_of_mem_primeFactors hqmem
      have hpexc : q < Taskb75b545d7940d82a39a60d3e_cut N → q ∣ N →
          p ∈ insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
            (fun r => r < Taskb75b545d7940d82a39a60d3e_cut N)))) := by
        intro hqlt hqdvdN
        have hqp : q ∣ p := by
          have h := Nat.dvd_sub hqdvdN hqdvd
          rwa [Nat.sub_sub_self hpN] at h
        have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hqprime hpr).mp hqp).symm
        have hmem : p ∈ N.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by omega⟩
          simpa [hpeq] using hqdvdN
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hmem, by omega⟩)))
      have hpeq2 : q = 2 →
          p ∈ insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
            (fun r => r < Taskb75b545d7940d82a39a60d3e_cut N)))) := by
        intro hq2
        have h2dvd : 2 ∣ N - p := by simpa [hq2] using hqdvd
        have h2p : 2 ∣ p := by
          have h := Nat.dvd_sub (even_iff_two_dvd.mp he) h2dvd
          rwa [Nat.sub_sub_self hpN] at h
        have hp2 : p = 2 := by
          rcases (Nat.dvd_prime hpr).mp h2p with h | h
          · omega
          · exact h.symm
        subst hp2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      by_cases hsmall : (q : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ)
      · have hqlt : q < Taskb75b545d7940d82a39a60d3e_cut N := by
          have hlt2 : q < ⌈(N : ℝ) ^ (1 / 10 : ℝ)⌉₊ := (Nat.lt_ceil).mpr hsmall
          have := Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_ceil_tenth_le N
          omega
        by_cases hq2 : q = 2
        · exact hpeq2 hq2
        · have hq3 : 3 ≤ q := by have := hqprime.two_le; omega
          by_cases hqdvdN : q ∣ N
          · exact hpexc hqlt hqdvdN
          · exfalso
            have hmem' : q ∈ Taskb75b545d7940d82a39a60d3e_sievePrimes N
                (Taskb75b545d7940d82a39a60d3e_cut N) := by
              refine Finset.mem_filter.mpr ⟨?_, hqdvdN⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq3, hqlt⟩, hqprime⟩
            have hdivP : q ∣ Taskb75b545d7940d82a39a60d3e_primorial N
                (Taskb75b545d7940d82a39a60d3e_cut N) := Finset.dvd_prod_of_mem _ hmem'
            have hq1 : q ∣ 1 := by
              have hg := Nat.dvd_gcd hqdvd hdivP
              rwa [hcop] at hg
            exact hqprime.ne_one (Nat.dvd_one.mp hq1)
      · have hqge : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (q : ℝ) := le_of_not_gt hsmall
        have hq10R : (q : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hqN
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hNle : (N : ℝ) ≤ (q : ℝ) ^ 10 := by
          calc (N : ℝ) = ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
                norm_num
            _ ≤ (q : ℝ) ^ (10 : ℕ) :=
                pow_le_pow_left₀ (Real.rpow_nonneg hN0 _) hqge 10
        have hqpow : q ^ 10 = N := by
          have hq10R' : q ^ 10 ≤ N := by exact_mod_cast hq10R
          have hNle' : N ≤ q ^ 10 := by exact_mod_cast hNle
          omega
        have hqdvdN : q ∣ N := by
          rw [← hqpow]
          exact dvd_pow_self q (by norm_num : (10 : ℕ) ≠ 0)
        have hqp : q ∣ p := by
          have h := Nat.dvd_sub hqdvdN hqdvd
          rwa [Nat.sub_sub_self hpN] at h
        by_cases hq2 : q = 2
        · exact hpeq2 hq2
        · exfalso
          have h2N : 2 ∣ N := even_iff_two_dvd.mp he
          have h2q10 : 2 ∣ q ^ 10 := by rw [hqpow]; exact h2N
          have h2q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2q10
          rcases (Nat.dvd_prime hqprime).mp h2q with h | h
          · omega
          · exact hq2 h.symm
  · refine Finset.mem_union.mpr (Or.inr ?_)
    have : p = N - 1 ∨ p = N := by omega
    rcases this with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_card_exc (N : ℕ) (hN0 : 0 < N) :
    ((insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
        (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))))).card : ℝ) ≤
      3 + 2 * Real.log (N : ℝ) := by
  have h1 : (insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
        (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))))).card ≤
      3 + (N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)).card := by
    have := Finset.card_insert_le N (insert (N - 1) (insert 2
      (N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))))
    have := Finset.card_insert_le (N - 1) (insert 2
      (N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)))
    have := Finset.card_insert_le 2
      (N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))
    omega
  have h2 : (N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)).card ≤
      N.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_card_primeFactors_le N hN0
  have h1' : ((insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
        (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))))).card : ℝ) ≤
      3 + ((N.primeFactors.filter (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)).card : ℝ) := by
    exact_mod_cast h1
  have h2' : (((N.primeFactors.filter
        (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N)).card : ℕ) : ℝ) ≤
      (N.primeFactors.card : ℝ) := by exact_mod_cast h2
  linarith

lemma Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_pow_log_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ 3 ≤ (c / 10) * (N : ℝ) ^ (817 / 1000 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (by norm_num : (0 : ℝ) < 817 / 1000)).def (by linarith : 0 < c / 10)
  have hcomp : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ (c / 10) * ‖(N : ℝ) ^ (817 / 1000 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [hcomp, Filter.eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h3 : Real.log (N : ℝ) ^ (3 : ℝ) = Real.log (N : ℝ) ^ (3 : ℕ) :=
    Real.rpow_natCast _ 3
  rw [h3, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) 3),
    Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at hN
  exact hN

theorem Taskb75b545d7940d82a39a60d3e_rough_transfer (c : ℝ) (hc : 0 < c)
    (hlow : ∀ᶠ N : ℕ in Filter.atTop, ∀ A H : ℕ, Even N → 2 * A ≤ N → A + H ≤ N →
      (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) → (A = 0 ∨ (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ)) →
      c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ((Taskb75b545d7940d82a39a60d3e_sifted N (max A ((H + 1) / 2)) (H / 2)).card : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ A H : ℕ, Even N → 2 * A ≤ N → A + H ≤ N →
      (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) → (A = 0 ∨ (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ)) →
      c' * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        (((Finset.Icc A (A + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
          ∀ q ∈ (N - p).primeFactors, N < q ^ 10)).card : ℝ) := by
  refine ⟨c / 2, by linarith, ?_⟩
  have hpl := Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_pow_log_le c hc
  have hlog1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hlow, hpl, hlog1] with N hN hplN hlogN
  intro A H hEven h2A hAH hH hdisj
  have hA' : A ≤ max A ((H + 1) / 2) := le_max_left _ _
  have hsum : max A ((H + 1) / 2) + H / 2 ≤ A + H := by
    have h1 : (H + 1) / 2 + H / 2 = H := by omega
    have h2 : max A ((H + 1) / 2) ≤ A + (H + 1) / 2 := by
      rw [max_le_iff]; constructor <;> omega
    omega
  have hsub := Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_sifted_subset N
    (max A ((H + 1) / 2)) (H / 2) hEven (hsum.trans hAH)
  set Rsub := (Finset.Icc (max A ((H + 1) / 2)) (max A ((H + 1) / 2) + H / 2)).filter
    (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧ ∀ q ∈ (N - p).primeFactors, N < q ^ 10)
  set Eset := insert N (insert (N - 1) (insert 2 (N.primeFactors.filter
    (fun q => q < Taskb75b545d7940d82a39a60d3e_cut N))))
  have hcard1 : (Taskb75b545d7940d82a39a60d3e_sifted N (max A ((H + 1) / 2)) (H / 2)).card ≤
      Rsub.card + Eset.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Rsub Eset
    omega
  have hRsub : Rsub ⊆ (Finset.Icc A (A + H)).filter
      (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧ ∀ q ∈ (N - p).primeFactors, N < q ^ 10) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hI := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hA' hI.1, hI.2.trans hsum⟩, hp'.2⟩
  have hcardR : (Rsub.card : ℝ) ≤
      (((Finset.Icc A (A + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
        ∀ q ∈ (N - p).primeFactors, N < q ^ 10)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hRsub
  have hNpos : 0 < N := by
    by_contra h0
    have hz : N = 0 := by omega
    have hbad : (1 : ℝ) ≤ Real.log ((0 : ℕ) : ℝ) := by rw [← hz]; exact hlogN
    rw [Nat.cast_zero, Real.log_zero] at hbad
    linarith
  have hcardE : (Eset.card : ℝ) ≤ 3 + 2 * Real.log (N : ℝ) :=
    Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_card_exc N hNpos
  have hD1 : 1 ≤ Taskb75b545d7940d82a39a60d3e_Dprod N :=
    Taskb75b545d7940d82a39a60d3e_rough_transfer_aux_one_le_Dprod N
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hE3 : 3 + 2 * Real.log (N : ℝ) ≤
      (c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) / 2 := by
    have h1 : (3 + 2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
        5 * (Real.log (N : ℝ)) ^ 3 := by nlinarith
    have h2 : 5 * (Real.log (N : ℝ)) ^ 3 ≤ 5 * ((c / 10) * (N : ℝ) ^ (817 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hplN (by norm_num)
    have h3 : (N : ℝ) ^ (817 / 1000 : ℝ) ≤
        Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) :=
      hH.trans (le_mul_of_one_le_left (by positivity) hD1)
    have h4 : 5 * ((c / 10) * (N : ℝ) ^ (817 / 1000 : ℝ)) ≤
        c / 2 * (Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ)) := by
      have : (c / 2) * (N : ℝ) ^ (817 / 1000 : ℝ) ≤
          c / 2 * (Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    have hkey2 : (c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) / 2 =
        c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
          (2 * (Real.log (N : ℝ)) ^ 2) := by ring
    rw [hkey2, le_div_iff₀ (by positivity)]
    have h6 : (3 + 2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
        c / 2 * (Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ)) := by linarith
    have h7 : (3 + 2 * Real.log (N : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) ≤
        c * (Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ)) := by linarith
    linarith
  have hmain := hN A H hEven h2A hAH hH hdisj
  have hcard1' : ((Taskb75b545d7940d82a39a60d3e_sifted N (max A ((H + 1) / 2)) (H / 2)).card : ℝ) ≤
      (Rsub.card : ℝ) + (Eset.card : ℝ) := by exact_mod_cast hcard1
  have hkey : c / 2 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 =
      (c * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) / 2 := by ring
  rw [hkey]
  linarith
-- @end Taskb75b545d7940d82a39a60d3e_rough_transfer

-- @helper Taskb75b545d7940d82a39a60d3e_C0_le_one
theorem Taskb75b545d7940d82a39a60d3e_C0_le_one :
    (∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) ≤ 1 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ (2 : ℕ) < p then
      (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)
  change (∏' p, f p) ≤ 1
  have hle : ∀ p : ℕ, f p ≤ 1 := by
    intro p
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ (2 : ℕ) := by positivity
    unfold f
    split_ifs <;> linarith
  have hnn : ∀ p : ℕ, 0 ≤ f p := by
    intro p
    unfold f
    split_ifs with h
    · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ (2 : ℕ) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · norm_num
  refine tprod_le_of_prod_le' le_rfl ?_
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hP : (0 : ℝ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x _ => hnn x)
    calc f a * ∏ x ∈ s, f x ≤ 1 * ∏ x ∈ s, f x :=
        mul_le_mul_of_nonneg_right (hle a) hP
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ih zero_le_one
      _ = 1 := mul_one 1
-- @end Taskb75b545d7940d82a39a60d3e_C0_le_one

/-! ### Main theorem -/

theorem Conjectures.Cuts.Taskb75b545d7940d82a39a60d3e :
    have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) ∨ (↑x4 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x6 : ℝ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ) := by
  intro x1
  have hx1 : x1 ≤ 1 := Taskb75b545d7940d82a39a60d3e_C0_le_one
  obtain ⟨c, hc, hlow⟩ :=
    Taskb75b545d7940d82a39a60d3e_sieve_sifted_lower
      Taskb75b545d7940d82a39a60d3e_short_bv
  obtain ⟨c', hc', hfin⟩ := Taskb75b545d7940d82a39a60d3e_rough_transfer c hc hlow
  refine ⟨c', hc', ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfin
  refine ⟨N₀, ?_⟩
  intro N A H hN hEven h2A hAH hH hdisj
  intro x13 x14
  have hmain := hN₀ N hN A H hEven h2A hAH hH hdisj
  have hD : 0 ≤ Taskb75b545d7940d82a39a60d3e_Dprod N :=
    Taskb75b545d7940d82a39a60d3e_Dprod_nonneg N
  change c' * x1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
      Real.log (N : ℝ) ^ (2 : ℕ) ≤
    (((Finset.Icc A (A + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
      ∀ q ∈ (N - p).primeFactors, N < q ^ 10)).card : ℝ)
  have h1 : c' * x1 ≤ c' * 1 := mul_le_mul_of_nonneg_left hx1 hc'.le
  have h2 : c' * x1 * Taskb75b545d7940d82a39a60d3e_Dprod N ≤
      c' * 1 * Taskb75b545d7940d82a39a60d3e_Dprod N :=
    mul_le_mul_of_nonneg_right h1 hD
  have h3 : c' * x1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) ≤
      c' * 1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg H)
  have h4 : c' * x1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
      Real.log (N : ℝ) ^ (2 : ℕ) ≤
      c' * 1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
      Real.log (N : ℝ) ^ (2 : ℕ) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  calc c' * x1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
        Real.log (N : ℝ) ^ (2 : ℕ)
      ≤ c' * 1 * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
        Real.log (N : ℝ) ^ (2 : ℕ) := h4
    _ = c' * Taskb75b545d7940d82a39a60d3e_Dprod N * (H : ℝ) /
        Real.log (N : ℝ) ^ (2 : ℕ) := by ring
    _ ≤ (((Finset.Icc A (A + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
        ∀ q ∈ (N - p).primeFactors, N < q ^ 10)).card : ℝ) := hmain

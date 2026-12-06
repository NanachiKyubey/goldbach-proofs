import Goldbach.Linnik4PairsAuxClass
import Goldbach.Linnik4PairsAuxOrder
import Goldbach.LinnikConstantsAuxSingular
import Goldbach.HeathBrownAuxDivisors
import Goldbach.LinnikPairsAuxSelberg

/-!
# Module 4P · class-restricted centring at the cutoff `Q₂ X = ⌊x^β⌋`, `β = 4999/10000`

`R3 X c t = Σ_{k ≤ N - c, k ≡ t (3)} f₂(k) f₂(k + c)`. Everything below is stated for the
frozen cutoff `R = Q₂ X` only (the finite-`R` estimates of `Linnik4PairsAuxClass` carry the
explicit errors `W₁(R)² + W₁(R) √x L²`, which are `o(N)` exactly because `β < 1/2`).

* `T3_approx`: `|T Q c - (2/3) 𝔖(3c)| (Q+1)^{1/4} ≤ M d(3c)` for all `Q` (iteration of
  `sing Q (3c) = T Q c + T (Q/3) c / 2` against `singular_uniform_bound`);
* `offdiag_bound`: `R3 X c t ≤ (3 + η) N · 2C₂ localMass3 c + η N`, uniformly in
  `0 < c ≤ 2^ℓ` even and admissible `t` (`PairBound3 8`, GRH class sums at modulus `3d`);
* `diag_bound`: `R3 X 0 t ≤ (N/2)(1 - β + η) log N`.
-/

namespace Goldbach

open Filter Finset Linnik Linnik4 ModelCount LinnikPairs
open scoped Classical Topology

noncomputable section

namespace Linnik4Pairs

local notation "Λv" => ArithmeticFunction.vonMangoldt

def f2r (X n : ℕ) : ℝ := Λv n - modelR (Q₂ X) n

def R3 (X c t : ℕ) : ℝ := ∑ k ∈ cls3 (Y X - c) t, f2r X k * f2r X (k + c)

lemma R3_expand (X c t : ℕ) : R3 X c t =
    ∑ k ∈ cls3 (Y X - c) t, Λv k * Λv (k + c) -
      ∑ k ∈ cls3 (Y X - c) t, Λv k * modelR (Q₂ X) (k + c) -
      ∑ k ∈ cls3 (Y X - c) t, modelR (Q₂ X) k * Λv (k + c) +
      ∑ k ∈ cls3 (Y X - c) t, modelR (Q₂ X) k * modelR (Q₂ X) (k + c) := by
  unfold R3 f2r
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ## Elementary facts -/

lemma hWeight_le_one (d : ℕ) : hWeight d ≤ 1 := by
  unfold hWeight
  by_cases he : eligible d
  · rw [if_pos he]
    refine prod_le_one (fun p hp => ?_) (fun p hp => ?_)
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg zero_le_one (by linarith)
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : p ≠ 2 := fun h2 => by
        have := Nat.dvd_of_mem_primeFactors hp
        rw [h2] at this
        exact (Nat.not_even_iff_odd.mpr he.1) (even_iff_two_dvd.mpr this)
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp'.two_le; omega)
      rw [div_le_one (by linarith)]
      linarith
  · rw [if_neg he]; norm_num

lemma localMass_le_card (n : ℕ) : localMass n ≤ (n.divisors.card : ℝ) := by
  unfold localMass
  calc _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => hWeight_le_one d
    _ = _ := by simp

lemma quarter_pow {y : ℝ} (hy : 0 ≤ y) : (y ^ (1/4 : ℝ)) ^ 4 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

lemma le_of_pow4_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).mp h

lemma T3_zero (c : ℕ) : T3 0 c = 0 := by simp [T3]

/-- `|T Q c - (2/3) 𝔖(3c)| · (Q + 1)^{1/4} ≤ M d(3c)`. -/
theorem T3_approx (twin : lk_twin) : ∃ M : ℝ, 0 < M ∧ ∀ c Q : ℕ, 0 < c → Even c →
    |T3 Q c - 2 / 3 * series (3 * c)| * ((Q : ℝ) + 1) ^ (1/4 : ℝ) ≤
      M * ((3 * c).divisors.card : ℝ) := by
  obtain ⟨K, hK, hsing⟩ := singular_uniform_bound twin
  refine ⟨max 2 (8 * K), by positivity, fun c Q hc he => ?_⟩
  set M := max 2 (8 * K) with hM
  set d : ℝ := ((3 * c).divisors.card : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set S := series (3 * c) with hS
  have hS0 : 0 ≤ S := series_nonneg _
  have hSd : S ≤ 2 * d := by
    have h3 : 0 < 3 * c ∧ Even (3 * c) := ⟨by omega, he.mul_left 3⟩
    rw [hS, series, if_pos h3]
    have := localMass_le_card (3 * c)
    have hl := localMass_nonneg (3 * c)
    nlinarith [twin.2.2.1, C₂_nonneg]
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · rw [T3_zero]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      have : (2 : ℝ) ≤ M := le_max_left _ _
      nlinarith
    · have hQ3 := ih (Q / 3) (by omega)
      have hsT : singularTrunc Q (3 * c) = T3 Q c + T3 (Q / 3) c / 2 := by
        rw [← GeneralTargets.sing_eq_singularTrunc, sing_three]
      have hr := hsing (3 * c) Q (by omega) (he.mul_left 3) hQ
      rw [← hd, ← hS] at hr
      set u := ((Q : ℝ) + 1) ^ (1/4 : ℝ) with hu
      set u3 := (((Q / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) with hu3
      set q4 := (Q : ℝ) ^ (1/4 : ℝ) with hq4
      have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hq4p : 0 < q4 := Real.rpow_pos_of_pos (by linarith) _
      have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
      have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
      have hu_le : u ≤ 2 * q4 := by
        refine le_of_pow4_le hu0 (by positivity) ?_
        rw [mul_pow, hu, hq4, quarter_pow (by positivity), quarter_pow (by positivity)]
        linarith
      have hu3_le : u ≤ 3 / 2 * u3 := by
        refine le_of_pow4_le hu0 (by positivity) ?_
        rw [mul_pow, hu, hu3, quarter_pow (by positivity), quarter_pow (by positivity)]
        have h3 : (Q : ℝ) ≤ 3 * ((Q / 3 : ℕ) : ℝ) + 2 := by
          have : Q ≤ 3 * (Q / 3) + 2 := by omega
          exact_mod_cast this
        nlinarith
      have hrq : |singularTrunc Q (3 * c) - S| * q4 ≤ K * d :=
        (le_div_iff₀ hq4p).mp hr
      have key : T3 Q c - 2 / 3 * S =
          (singularTrunc Q (3 * c) - S) - (T3 (Q / 3) c - 2 / 3 * S) / 2 := by
        rw [hsT]; ring
      have h8K : 8 * K ≤ M := le_max_right _ _
      calc
        |T3 Q c - 2 / 3 * S| * u
            ≤ (|singularTrunc Q (3 * c) - S| + |T3 (Q / 3) c - 2 / 3 * S| / 2) * u := by
          rw [key]
          refine mul_le_mul_of_nonneg_right ?_ hu0
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_two]
        _ = |singularTrunc Q (3 * c) - S| * u + |T3 (Q / 3) c - 2 / 3 * S| * u / 2 := by ring
        _ ≤ |singularTrunc Q (3 * c) - S| * (2 * q4) +
              |T3 (Q / 3) c - 2 / 3 * S| * (3 / 2 * u3) / 2 := by
          gcongr
        _ = 2 * (|singularTrunc Q (3 * c) - S| * q4) +
              3 / 4 * (|T3 (Q / 3) c - 2 / 3 * S| * u3) := by ring
        _ ≤ 2 * (K * d) + 3 / 4 * (M * d) := by gcongr
        _ ≤ M * d := by nlinarith

/-! ## The cutoff `Q₂` -/

lemma beta4_pos : (0 : ℝ) < beta4 := by norm_num [beta4]

lemma Q₂_le (X : ℕ) : (Q₂ X : ℝ) ≤ x X ^ beta4 :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma lt_Q₂_add_one (X : ℕ) : x X ^ beta4 < (Q₂ X : ℝ) + 1 := Nat.lt_floor_add_one _

lemma one_le_rpow_beta {X : ℕ} (hX : 1 ≤ X) : 1 ≤ x X ^ beta4 :=
  Real.one_le_rpow (PowerSavingShell.one_le_x hX) beta4_pos.le

lemma Q₂_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ Q₂ X :=
  Nat.le_floor (by exact_mod_cast one_le_rpow_beta hX)

lemma Q₂_atTop : Tendsto Q₂ atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop beta4_pos).comp tendsto_natCast_atTop_atTop)

lemma rpow_beta_le_sqrt {X : ℕ} (hX : 1 ≤ X) : x X ^ beta4 ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (PowerSavingShell.one_le_x hX) (by norm_num [beta4])

lemma eventually_three_Q₂ : ∀ᶠ X : ℕ in atTop, 3 * Q₂ X ≤ X := by
  filter_upwards [eventually_ge_atTop 9] with X hX
  have hx : (9 : ℝ) ≤ x X := by change (9 : ℝ) ≤ (X : ℝ); exact_mod_cast hX
  have hs : Real.sqrt (x X) * 3 ≤ x X := by
    have h3 : (3 : ℝ) ≤ Real.sqrt (x X) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ x X by linarith)
    nlinarith
  have h := (Q₂_le X).trans (rpow_beta_le_sqrt (by omega))
  have : ((3 * Q₂ X : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; change _ ≤ x X; linarith
  exact_mod_cast this

lemma weightTotal_Q₂ {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₂ X) ≤ 3 * x X ^ beta4 * L X ^ 2 := by
  have hR := Q₂_pos hX
  have hW := (ps_model_weights_of (Q₂ X) hR).2
  have hlog : 1 + Real.log (Q₂ X) ≤ L X := PowerSavingShell.one_add_log_le_L (by omega) (by
    have := (Q₂_le X).trans (rpow_beta_le_sqrt hX)
    have h2 : Real.sqrt (x X) ≤ x X := by
      rw [Real.sqrt_le_left (by linarith [PowerSavingShell.one_le_x hX])]; nlinarith [PowerSavingShell.one_le_x hX]
    linarith [PowerSavingShell.one_le_x hX])
  have hl0 : 0 ≤ 1 + Real.log (Q₂ X) := by
    have := Real.log_natCast_nonneg (Q₂ X); linarith
  calc weightTotal (Q₂ X) ≤ (Q₂ X : ℝ) * weightBound (Q₂ X) := hW
    _ ≤ x X ^ beta4 * (3 * L X ^ 2) := by
      apply mul_le_mul (Q₂_le X) _ (by unfold weightBound; positivity)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold weightBound
      gcongr
    _ = _ := by ring

lemma weightTotal_nonneg (R : ℕ) : 0 ≤ weightTotal R :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- `K x^{0.9999} L⁴ ≤ η x` eventually. -/
lemma budget (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, K * x X ^ (9999 / 10000 : ℝ) * L X ^ 4 ≤ η * x X := by
  obtain ⟨X₀, h₀, hBudget⟩ := ps_log_budget_of (K / η) (1 / 10000) 4 (by norm_num)
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hx : 0 < x X := zero_lt_one.trans_le (PowerSavingShell.one_le_x (by omega))
  have hfactor : K * L X ^ 4 ≤ η * x X ^ (1 / 10000 : ℝ) := by
    rw [mul_comm η]
    apply (div_le_iff₀ hη).1
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (zero_le_one.trans (PowerSavingGap.one_le_L X)) _)).trans (hBudget X hX)
  calc
    _ = K * L X ^ 4 * x X ^ (9999 / 10000 : ℝ) := by ring
    _ ≤ (η * x X ^ (1 / 10000 : ℝ)) * x X ^ (9999 / 10000 : ℝ) := by gcongr
    _ = η * x X := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num

/-- The divisor function against `(Q₂/3 + 1)^{1/4}`. -/
lemma divisor_small (M : ℝ) {η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℕ, 0 < c → c ≤ Y X →
      M * ((3 * c).divisors.card : ℝ) ≤ η * ((((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  let B : ℝ := 729 * 6 * A * (M / η) ^ 24
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B]
    with X hX hXB
  intro c hc hcY
  have hx1 := PowerSavingShell.one_le_x hX
  set d : ℝ := ((3 * c).divisors.card : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set u3 := (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
  have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
  -- `u3⁴ ≥ x^β / 3`
  have hu4 : x X ^ beta4 / 3 ≤ u3 ^ 4 := by
    rw [quarter_pow (by positivity)]
    have h3 : (Q₂ X : ℝ) ≤ 3 * ((Q₂ X / 3 : ℕ) : ℝ) + 2 := by
      have : Q₂ X ≤ 3 * (Q₂ X / 3) + 2 := by omega
      exact_mod_cast this
    have := lt_Q₂_add_one X
    linarith
  -- `d²⁴ ≤ 6 A x`
  have hd24 : d ^ 24 ≤ 6 * A * x X := by
    have h := hdiv (3 * c) (by omega)
    have hc' : ((3 * c : ℕ) : ℝ) ≤ 6 * x X := by
      have : 3 * c ≤ 6 * X := by unfold Y at hcY; omega
      have h' : ((3 * c : ℕ) : ℝ) ≤ ((6 * X : ℕ) : ℝ) := by exact_mod_cast this
      simpa [x] using h'
    nlinarith
  -- `x^{6β} ≥ x²`
  have hx6 : x X ^ 2 ≤ (x X ^ beta4) ^ 6 := by
    rw [← Real.rpow_natCast (x X ^ beta4), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (x X)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hxB : B ≤ x X := hXB
  -- `(M d)^4 ≤ (η u3)^4`
  have h6 : (M * d) ^ 24 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
    have hη24 : 0 < η ^ 24 := by positivity
    have e1 : (M * d) ^ 24 = M ^ 24 * d ^ 24 := by ring
    have e2 : (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 = η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by ring
    rw [e1, e2]
    have hMη : M ^ 24 = η ^ 24 * (M / η) ^ 24 := by field_simp
    have hB' : 729 * 6 * A * (M / η) ^ 24 ≤ x X := hxB
    have hx0 : 0 ≤ x X := by linarith
    calc M ^ 24 * d ^ 24 ≤ M ^ 24 * (6 * A * x X) := by gcongr
      _ = η ^ 24 * (6 * A * (M / η) ^ 24 * x X) := by rw [hMη]; ring
      _ ≤ η ^ 24 * (x X * x X / 729) := by
        apply mul_le_mul_of_nonneg_left _ hη24.le
        nlinarith
      _ ≤ η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by
        have : x X * x X = x X ^ 2 := by ring
        rw [this, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hη24.le
        linarith
  have h4 : (M * d) ^ 4 ≤ (η * u3) ^ 4 := by
    have hpos : 0 ≤ η ^ 4 * (x X ^ beta4 / 3) := by positivity
    have h' : (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := by
      have h6' : ((M * d) ^ 4) ^ 6 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
        rw [← pow_mul]; exact h6
      exact (pow_le_pow_iff_left₀ (pow_nonneg (by positivity) 4) hpos
        (by norm_num : (6 : ℕ) ≠ 0)).mp h6'
    calc (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := h'
      _ ≤ η ^ 4 * u3 ^ 4 := by gcongr
      _ = (η * u3) ^ 4 := by ring
  exact le_of_pow4_le (by positivity) (by positivity) h4

/-! ## Class-restricted prime pairs -/

lemma lam_lam_class (harith : lk_arithmetic) {C : ℝ} (PB : PairBound3 C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h t : ℕ, 0 < h → h < N → Even h → (t = 1 ∨ t = 2) → (t + h) % 3 ≠ 0 →
      ∑ k ∈ cls3 (N - h) t, Λv k * Λv (k + h) ≤
        (C / 2 + ε) * N * (2 * C₂ * localMass3 h) + 4 * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := PB (2 * ε) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro h t hh hlt he ht hth
  let S := cls3 (N - h) t
  let good : ℕ → Prop := fun m => m.Prime ∧ (m + h).Prime
  let a : ℕ → ℝ := fun m => Λv m * Λv (m + h)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hn : ∀ m ∈ S, 0 < m ∧ m ≤ N ∧ 0 < m + h ∧ m + h ≤ N := by
    intro m hm
    have := mem_Icc.mp (mem_filter.mp hm).1
    omega
  have hcard : (S.filter good).card = jtPairs3 N h t := by
    unfold jtPairs3
    congr 1
    ext p
    simp only [S, good, cls3, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, hpt⟩, hpp, hph⟩; exact ⟨⟨hp1, by omega⟩, hpt, hpp, hph, by omega⟩
    · rintro ⟨⟨hp1, _⟩, hpt, hpp, hph, hpN⟩; exact ⟨⟨⟨hp1, by omega⟩, hpt⟩, hpp, hph⟩
  have hgood : (∑ m ∈ S.filter good, a m) ≤ (jtPairs3 N h t : ℝ) * Real.log N ^ 2 := by
    rw [← hcard]
    calc
      _ ≤ ∑ _m ∈ S.filter good, Real.log N * Real.log N := by
        apply sum_le_sum
        intro m hm
        have ⟨hmS, _⟩ := mem_filter.mp hm
        have ⟨hm₁, hmN, hm₂, hmhN⟩ := hn m hmS
        apply mul_le_mul
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₁) (Nat.cast_le.mpr hmN))
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₂) (Nat.cast_le.mpr hmhN))
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact hlog.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  have hrest : (∑ m ∈ S.filter (fun m => ¬good m), a m) ≤
      4 * Real.sqrt N * Real.log N ^ 2 := by
    apply Exc.pair_sum_le (by omega : 1 ≤ N) _ (fun m => m + h)
    · exact fun m hm => ⟨(hn m (mem_filter.mp hm).1).1, (hn m (mem_filter.mp hm).1).2.1⟩
    · exact fun m hm => (hn m (mem_filter.mp hm).1).2.2
    · intro m _ k _ hmk
      exact Nat.add_right_cancel hmk
    · exact fun m hm => (mem_filter.mp hm).2
  have hprime : (jtPairs3 N h t : ℝ) * Real.log N ^ 2 ≤
      (C / 2 + ε) * N * (2 * C₂ * localMass3 h) := by
    calc
      _ ≤ ((C + 2 * ε) * C₂ * (N : ℝ) / Real.log N ^ 2 * shiftFactor3 h) *
          Real.log N ^ 2 := mul_le_mul_of_nonneg_right (hN₀ N hN h t hh hlt he ht hth) (sq_nonneg _)
      _ = _ := by
        rw [shiftFactor3_eq harith hh he]
        field_simp [hlog.ne']
        try ring
  change (∑ m ∈ S, a m) ≤ _
  rw [← sum_filter_add_sum_filter_not S good a]
  exact add_le_add (hgood.trans hprime) hrest

/-- `Σ_{k ≤ N, k ≡ t (3)} Λ(k)² ≤ log N (N/2 + C √x L²)`. -/
lemma lam_sq_class (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧ ∀ X t : ℕ, 3 ≤ X → t < 3 →
    t % 3 ≠ 0 → ∑ k ∈ cls3 (Y X - 0) t, Λv k * Λv (k + 0) ≤
      Real.log (Y X) * ((Y X : ℝ) / 2 + C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X t hX ht3 ht => ?_⟩
  have hset : cls3 (Y X - 0) t = (Ioc 0 (Y X)).filter (fun k => k ≡ t [MOD 3]) := by
    ext k
    simp only [cls3, mem_filter, mem_Icc, mem_Ioc, mod3_iff ht3, Nat.sub_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  have hp := hprime X 3 t 0 (Y X) hX (by norm_num) (by omega) (Nat.zero_le _) le_rfl
  have hdens : dens 3 t = ((1 / 2 : ℝ) : ℂ) := by
    unfold dens
    rw [if_pos (coprime_three_of ht), Nat.totient_prime Nat.prime_three]
    push_cast; ring
  have hcc : ((Y X - 0 : ℕ) : ℂ) * dens 3 t = (((Y X : ℝ) * (1 / 2) : ℝ) : ℂ) := by
    rw [hdens, Nat.sub_zero]; push_cast; ring
  rw [hcc] at hp
  have hsum := (abs_le.mp ((abs_re_sub_le _ _).trans hp)).2
  rw [re_classSum, ← hset] at hsum
  have hlogN : 0 ≤ Real.log (Y X) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ k ∈ cls3 (Y X - 0) t, Real.log (Y X) * Λv k := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_Icc.mp (mem_filter.mp hk).1
      rw [add_zero, mul_comm]
      apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
    _ = Real.log (Y X) * ∑ k ∈ cls3 (Y X - 0) t, Λv k := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hlogN
      linarith

end Linnik4Pairs
end
end Goldbach

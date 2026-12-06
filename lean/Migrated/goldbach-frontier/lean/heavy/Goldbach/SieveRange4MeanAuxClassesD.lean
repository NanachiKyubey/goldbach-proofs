import Goldbach.SieveRange4MeanAuxClassesC
import Batteries.Tactic.OpenPrivate

/-! The nonprincipal twists of the physical weight and the uniform class estimate. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

-- the eligibility `d ^ 1001 ≤ n ^ 572` has large literal exponents
set_option exponentiation.threshold 2048

namespace SieveRange4Mean

open SieveRangeMean (phi_eq_one_iff)
open SieveRangeGap (cutoff_cast_le log_X_le_L)

open private norm_prime_interval recip_sqrt_sum_le from Goldbach.SieveRangeGapAuxClasses

lemma phi_zero_or_one (z n : ℕ) : srPhi z n = 0 ∨ srPhi z n = 1 := by
  unfold srPhi
  split_ifs <;> simp

/-- A crude size bound for the weight, independent of the table certificates: `|sr4Num| ≤ 2 ^ 24`
holds by the 24-bit digit definition. -/
lemma weight_abs_le_crude {X n : ℕ} (hX : 16 ≤ X) :
    |sr4W X n| ≤ 120000 * Real.log (x X) := by
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  by_cases hn : n ∈ srI X
  · have hn0 : n ≠ 0 := by
      have := (mem_Ioc.mp hn).1
      omega
    rw [weight_eq (by omega) hn]
    rcases phi_zero_or_one (sr2Z X sr4Theta) n with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, abs_zero]
      positivity
    · rw [h1, mul_one, abs_mul, abs_of_nonneg hlog, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hlog
      have hk := omega_le_six (by omega) hn h1
      have hR : (rootCount X n : ℝ) ≤ 6 := by exact_mod_cast (rootCount_le X n hn0).trans hk
      have hS : (squareCount n : ℝ) ≤ 6 := by exact_mod_cast (squareCount_le n hn0).trans hk
      have hR0 : (0 : ℝ) ≤ rootCount X n := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ squareCount n := Nat.cast_nonneg _
      have hA : |numSum n n| ≤ 64 * 2 ^ 24 := by
        have hcard : ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572)).card : ℝ) ≤
            64 := by
          have hsub : n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572) ⊆
              n.divisors.filter Squarefree := by
            intro d hd
            exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
          exact le_trans (by exact_mod_cast card_le_card hsub)
            (card_squarefree_divisors_le (by omega) hn h1)
        unfold numSum
        calc _ ≤ ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
              |(sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
              (2 : ℝ) ^ 24 := sum_le_sum fun d _ => sr4Num_abs_le _
          _ = ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572)).card : ℝ) *
              2 ^ 24 := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 64 * 2 ^ 24 := mul_le_mul_of_nonneg_right hcard (by positivity)
      have hA' := abs_le.mp hA
      rw [abs_le]
      constructor <;> nlinarith
  · rw [show sr4W X n = 0 from if_neg hn, abs_zero]
    positivity

lemma support_of_ne {X j : ℕ} (h : sr4W X j ≠ 0) : srPhi (sr2Z X sr4Theta) j = 1 := by
  by_contra hphi
  apply h
  unfold sr4W
  split_ifs
  · rw [phi_eq_zero_of_ne hphi]
    ring
  · rfl

lemma z_two_le {X : ℕ} (hX : 2 ≤ X) : 2 ≤ sr2Z X sr4Theta := by
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have h1 : 1 < x X ^ sr4Theta := Real.one_lt_rpow hx (by norm_num [sr4Theta])
  have : 1 < sr2Z X sr4Theta := by
    unfold sr2Z
    exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- One prime fibre: boundedly many prime intervals and one repeated top prime. -/
lemma fibre_bound {X u d : ℕ} (hX : 16 ≤ X) {C : ℝ} (hC : 0 ≤ C) (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hu : u ∈ cofactors4 X) :
    ‖∑ q ∈ primeFiber4 X u, sr4WC sr4W X (u * q) * χ (↑(u * q) : ZMod d)‖ ≤
      7146 * (120000 * Real.log (x X)) * (2 * C * Real.sqrt (x X / u) * L X ^ 3) +
        120000 * Real.log (x X) := by
  have hu0 : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hrough := (mem_filter.mp hu).2
  set B := 120000 * Real.log (x X) with hB
  set P := 2 * C * Real.sqrt (x X / u) * L X ^ 3 with hP
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hB0 : 0 ≤ B := by positivity
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hP0 : 0 ≤ P := by positivity
  have hterm : ∀ q, ‖sr4WC sr4W X (u * q) * χ (↑(u * q) : ZMod d)‖ ≤ B := by
    intro q
    rw [norm_mul, sr4WC, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
      (weight_abs_le_crude hX)
  rw [← sum_filter_add_sum_filter_not (primeFiber4 X u) (fun q => topPrime u < q)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the strict part
    set F₁ := (primeFiber4 X u).filter (fun q => topPrime u < q) with hF₁
    by_cases hne : F₁.Nonempty
    · obtain ⟨q₁, hq₁⟩ := hne
      have hq₁f := (mem_filter.mp hq₁).1
      obtain ⟨hp₁, hI₁, hZ₁, -⟩ := (mem_primeFiber4 hu0).mp hq₁f
      have hω : u.primeFactors.card ≤ 6 := by
        have h6 := omega_le_six (by omega) hI₁ (phi_mul_prime' hrough hp₁ hZ₁)
        refine le_trans (card_le_card ?_) h6
        exact Nat.primeFactors_mono (dvd_mul_right u q₁) (Nat.mul_pos hu0 hp₁.pos).ne'
      have hZ2 := z_two_le (X := X) (by omega)
      have hmaps : ∀ q ∈ F₁, score X u q ∈ range 7146 := by
        intro q hq
        obtain ⟨hp, -, -, -⟩ := (mem_primeFiber4 hu0).mp (mem_filter.mp hq).1
        exact mem_range.mpr (score_lt hu0 hp.two_le hω)
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ range 7146, ‖∑ q ∈ F₁.filter (fun q => score X u q = s),
            sr4WC sr4W X (u * q) * χ (↑(u * q) : ZMod d)‖
          ≤ ∑ _s ∈ range 7146, B * P := by
            refine sum_le_sum fun s _ => ?_
            set lo' := max (primeFiberLo4 X u) (topPrime u) with hlo'
            have hmono : ∀ q q', lo' < q → q ≤ q' → score X u q ≤ score X u q' := by
              intro q q' hq hqq
              have : sr2Z X sr4Theta - 1 ≤ lo' := by
                simp only [hlo', primeFiberLo4]
                omega
              exact score_mono hu0 (by omega) hqq
            obtain ⟨a, b, hb, hab⟩ := level_interval (σ := score X u) (lo := lo')
              (hi := X / 2 / u) hmono s
            have hset : F₁.filter (fun q => score X u q = s) = (Ioc a b).filter Nat.Prime := by
              rw [← hab]
              ext q
              simp only [hF₁, primeFiber4, mem_filter, mem_Ioc, hlo', max_lt_iff]
              constructor
              · rintro ⟨⟨⟨⟨h1, h2⟩, hp⟩, htop⟩, hs⟩
                exact ⟨⟨⟨⟨h1, htop⟩, h2⟩, hs⟩, hp⟩
              · rintro ⟨⟨⟨⟨h1, htop⟩, h2⟩, hs⟩, hp⟩
                exact ⟨⟨⟨⟨h1, h2⟩, hp⟩, htop⟩, hs⟩
            rw [hset]
            by_cases hne' : ((Ioc a b).filter Nat.Prime).Nonempty
            · obtain ⟨q₀, hq₀⟩ := hne'
              have hq₀F : q₀ ∈ F₁.filter (fun q => score X u q = s) := by rwa [hset]
              have hconst : ∀ q ∈ (Ioc a b).filter Nat.Prime,
                  sr4WC sr4W X (u * q) * χ (↑(u * q) : ZMod d) =
                    (sr4W X (u * q₀) : ℂ) * χ (u : ZMod d) * χ (q : ZMod d) := by
                intro q hq
                have hqF : q ∈ F₁.filter (fun q => score X u q = s) := by rwa [hset]
                obtain ⟨hqF₁, hqs⟩ := mem_filter.mp hqF
                obtain ⟨hq₀F₁, hq₀s⟩ := mem_filter.mp hq₀F
                obtain ⟨hqfib, hqtop⟩ := mem_filter.mp hqF₁
                obtain ⟨hq₀fib, hq₀top⟩ := mem_filter.mp hq₀F₁
                have hp := ((mem_primeFiber4 hu0).mp hqfib).1
                have hp₀ := ((mem_primeFiber4 hu0).mp hq₀fib).1
                have hW : sr4W X (u * q) = sr4W X (u * q₀) := by
                  rcases le_total q q₀ with hle | hle
                  · exact weight_level_eq hu hqfib hq₀fib hqtop hq₀top
                      (sameCells_of_score hu0 hp.two_le hle (hqs.trans hq₀s.symm))
                  · exact weight_level_eq hu hqfib hq₀fib hqtop hq₀top (sameCells_symm
                      (sameCells_of_score hu0 hp₀.two_le hle (hq₀s.trans hqs.symm)))
                rw [sr4WC, hW, Nat.cast_mul, map_mul]
                ring
              rw [sum_congr rfl hconst, ← mul_sum, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs]
              refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
                (weight_abs_le_crude hX)) ?_ (norm_nonneg _) hB0
              exact norm_prime_interval hC χ hprefix hu0 hb
            · rw [not_nonempty_iff_eq_empty.mp hne', sum_empty, norm_zero]
              positivity
        _ = 7146 * B * P := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      positivity
  · -- at most one repeated top prime
    have hcard : ((primeFiber4 X u).filter (fun q => ¬ topPrime u < q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨haf, hat⟩ := mem_filter.mp ha
      obtain ⟨hbf, hbt⟩ := mem_filter.mp hb
      have ha' := ((mem_primeFiber4 hu0).mp haf).2.2.2
      have hb' := ((mem_primeFiber4 hu0).mp hbf).2.2.2
      omega
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _q ∈ (primeFiber4 X u).filter (fun q => ¬ topPrime u < q), B :=
          sum_le_sum fun q _ => hterm q
      _ = ((primeFiber4 X u).filter (fun q => ¬ topPrime u < q)).card * B := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
      _ = B := one_mul B

lemma cofactor_limit_le {X : ℕ} (hX : 0 < X) :
    (cofactorLimit4 X : ℝ) ≤ x X ^ (1 - sr4Theta) := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hz : 0 < x X ^ sr4Theta := Real.rpow_pos_of_pos hx _
  have hceil : x X ^ sr4Theta ≤ (sr2Z X sr4Theta : ℝ) := Nat.le_ceil _
  have hmul : cofactorLimit4 X * sr2Z X sr4Theta ≤ X :=
    (Nat.div_mul_le_self (X / 2) (sr2Z X sr4Theta)).trans (Nat.div_le_self X 2)
  calc (cofactorLimit4 X : ℝ) ≤ x X / (sr2Z X sr4Theta : ℝ) :=
        (le_div_iff₀ (hz.trans_le hceil)).mpr (by unfold x; exact_mod_cast hmul)
    _ ≤ x X / x X ^ sr4Theta := div_le_div_of_nonneg_left hx.le hz hceil
    _ = x X ^ (1 : ℝ) / x X ^ sr4Theta := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx _ _).symm

/-- The nonprincipal twists save `x^(θ/2)` up to logarithms. -/
lemma norm_twist4 {X d : ℕ} (hX : 16 ≤ X) {C : ℝ} (hC : 0 < C) (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3) :
    ‖∑ j ∈ srI X, sr4WC sr4W X j * χ (j : ZMod d)‖ ≤
      (7146 * 120000 * 4 * C + 120000) * L X ^ 4 * x X ^ (1 - sr4Theta / 2) := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hL1 : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hlogL := log_X_le_L (X := X) (by omega)
  set V := cofactorLimit4 X with hV
  have hVx := cofactor_limit_le (X := X) (by omega)
  have hsqV : Real.sqrt (V : ℝ) ≤ x X ^ ((1 - sr4Theta) / 2) := by
    refine (Real.sqrt_le_sqrt hVx).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [twist_by_largest4 (by omega) χ fun j hj => support_of_ne hj]
  have hcard : ((cofactors4 X).card : ℝ) ≤ V := by
    have : (cofactors4 X).card ≤ V := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc, hV]
      omega
    exact_mod_cast this
  calc ‖∑ u ∈ cofactors4 X, ∑ q ∈ primeFiber4 X u,
        sr4WC sr4W X (u * q) * χ (↑(u * q) : ZMod d)‖
      ≤ ∑ u ∈ cofactors4 X, (7146 * (120000 * Real.log (x X)) *
          (2 * C * Real.sqrt (x X / u) * L X ^ 3) + 120000 * Real.log (x X)) :=
        (norm_sum_le _ _).trans (sum_le_sum fun u hu => fibre_bound hX hC.le χ hprefix hu)
    _ = 7146 * 120000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
          (∑ u ∈ cofactors4 X, (Real.sqrt (u : ℝ))⁻¹) +
        120000 * Real.log (x X) * (cofactors4 X).card := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        congr 1
        · refine sum_congr rfl fun u _ => ?_
          rw [Real.sqrt_div hx.le, div_eq_mul_inv]
          ring
        · ring
    _ ≤ 7146 * 120000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
          (2 * x X ^ ((1 - sr4Theta) / 2)) + 120000 * Real.log (x X) * x X ^ (1 - sr4Theta) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (∑ u ∈ cofactors4 X, (Real.sqrt (u : ℝ))⁻¹)
              ≤ ∑ u ∈ Icc 1 V, (Real.sqrt (u : ℝ))⁻¹ :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
            _ ≤ 2 * Real.sqrt V := recip_sqrt_sum_le V
            _ ≤ 2 * x X ^ ((1 - sr4Theta) / 2) := by linarith
        · exact mul_le_mul_of_nonneg_left (hcard.trans hVx) (by positivity)
    _ ≤ (7146 * 120000 * 4 * C + 120000) * L X ^ 4 * x X ^ (1 - sr4Theta / 2) := by
        have hsplit : Real.sqrt (x X) * x X ^ ((1 - sr4Theta) / 2) = x X ^ (1 - sr4Theta / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
          congr 1
          ring
        have hpow : x X ^ (1 - sr4Theta) ≤ x X ^ (1 - sr4Theta / 2) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [sr4Theta])
        have hp0 : 0 ≤ x X ^ (1 - sr4Theta / 2) := by positivity
        have hL3 : L X ^ 3 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have hL4 : L X ≤ L X ^ 4 := by
          calc L X = L X ^ 1 := (pow_one _).symm
            _ ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have e1 : 7146 * 120000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
            (2 * x X ^ ((1 - sr4Theta) / 2)) =
            7146 * 120000 * 4 * C * (Real.log (x X) * L X ^ 3) * x X ^ (1 - sr4Theta / 2) := by
          rw [← hsplit]
          ring
        rw [e1]
        have h1 : Real.log (x X) * L X ^ 3 ≤ L X ^ 4 := by
          calc Real.log (x X) * L X ^ 3 ≤ L X * L X ^ 3 :=
                mul_le_mul_of_nonneg_right hlogL (by positivity)
            _ = L X ^ 4 := by ring
        have h2 : Real.log (x X) * x X ^ (1 - sr4Theta) ≤ L X ^ 4 * x X ^ (1 - sr4Theta / 2) :=
          mul_le_mul (hlogL.trans hL4) hpow (by positivity) (by positivity)
        have h3 : C * (Real.log (x X) * L X ^ 3) * x X ^ (1 - sr4Theta / 2) ≤
            C * L X ^ 4 * x X ^ (1 - sr4Theta / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) hp0
        nlinarith

lemma coprime_of_rough4 {X j d : ℕ} (hd : 0 < d) (hdz : d < sr2Z X sr4Theta)
    (hrough : srPhi (sr2Z X sr4Theta) j = 1) : j.Coprime d := by
  obtain ⟨hj, hrough⟩ := phi_eq_one_iff.mp hrough
  apply (Nat.disjoint_primeFactors hj.ne' hd.ne').mp
  exact disjoint_left.mpr fun q hq hqd =>
    (not_le_of_gt (hdz.trans_le (hrough q hq))) (Nat.le_of_mem_primeFactors hqd)

lemma nu_eq4 (p : SRParams4) : srNu p.primeSide = 1 / 30 := by
  norm_num [srNu, SRParams4.primeSide, SRParams2.primeSide]

lemma cutoff_lt_z4 {X : ℕ} (hX : 1 < X) (p : SRParams4) :
    srR₀ X p.primeSide < sr2Z X sr4Theta := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hν : srNu p.primeSide < sr4Theta := by
    rw [nu_eq4]
    norm_num [sr4Theta]
  exact Nat.cast_lt.mp ((cutoff_cast_le X p.primeSide).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hν).trans_le (Nat.le_ceil (x X ^ sr4Theta))))

end SieveRange4Mean

open SieveRange4Mean

/-- The physical weight is equidistributed in residue classes through `X^(1/30)`. -/
theorem sr4_classes_of : sr4_classes := by
  intro H p
  obtain ⟨C, hC, hprefix⟩ := sr_prime_character_of H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of (7146 * 120000 * 4 * C + 120000)
    (srEps p.primeSide) 4 (SieveRangeGap.eps_pos p.primeSide)
  refine ⟨max 16 Xl, by omega, ?_⟩
  intro X hX d b hd hdR
  have hX16 : 16 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have : NeZero d := ⟨by omega⟩
  have hdX := hdR.trans (SieveRangeGap.cutoff_le_X (by omega) p.primeSide)
  have hdZ := hdR.trans_lt (cutoff_lt_z4 (by omega) p)
  let E := (7146 * 120000 * 4 * C + 120000) * L X ^ 4 * x X ^ (1 - sr4Theta / 2)
  have hclass := class_error_of_twists4 (X := X) (b := b) (E := E) (by positivity)
    (fun j hj => coprime_of_rough4 hd hdZ (support_of_ne hj))
    (fun χ hχ => norm_twist4 hX16 hC χ (hprefix X (by omega) d hdX χ hχ))
  have hbudget := hlog X (by omega)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 7146 * 120000 * 4 * C + 120000)] at hbudget
  calc _ ≤ E := hclass
    _ ≤ x X ^ srEps p.primeSide * x X ^ (1 - sr4Theta / 2) :=
      mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add hx]

end
end Goldbach

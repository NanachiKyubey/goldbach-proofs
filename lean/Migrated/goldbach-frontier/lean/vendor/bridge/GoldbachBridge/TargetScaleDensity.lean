import GoldbachBridge.GoldbachDensityExtraction
import GoldbachBridge.OddMultiplierMoment
import GoldbachBridge.RankSevenPower

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Even targets in a scale interval where the statistic attains a fraction
of the positive central Goldbach scale of that target. -/
noncomputable def scaleRichTargets (A X : ℕ) (F : ℕ → ℝ) (θ : ℝ) : Finset ℕ :=
  ((Ioc X (A*X)).filter Even).filter fun Y =>
    0 < goldbachCentralScale Y ∧ θ*goldbachCentralScale Y ≤ F Y

private theorem scale_normalized_upper {A X Y : ℕ} (hx : 1 < X) (hxy : X < Y)
    (hy : Y ≤ A*X) (he : Even Y) :
    goldbachCentralScale Y*((Real.log X)^2/X) ≤ (2*(A:ℝ))*oddPrimeMultiplier Y := by
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hy' : (0:ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hL := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hlog := Real.log_le_log hx' (Nat.cast_le.mpr hxy.le : (X:ℝ) ≤ Y)
  have hLY : 0 < Real.log Y := hL.trans_le hlog
  have hs := pow_le_pow_left₀ hL.le hlog 2
  have hc : (central Y).card ≤ Y := by
    calc
      _ ≤ (Icc 1 Y).card := card_le_card (by
        intro n hn
        obtain ⟨hr,hl,hh⟩ := mem_filter.mp hn
        rw [mem_range] at hr
        exact mem_Icc.mpr ⟨by omega,by omega⟩)
      _ = _ := by simp
  have hc' : ((central Y).card:ℝ) ≤ (A:ℝ)*X := by exact_mod_cast hc.trans hy
  obtain ⟨_,h₀,h₁⟩ := twin_prime_product_bounds
  have ht : 0 ≤ twinPrimeProduct := by linarith
  have hw := zero_le_one.trans (one_le_oddPrimeMultiplier Y)
  have htop : 2*twinPrimeProduct*oddPrimeMultiplier Y*(central Y).card ≤
      2*1*oddPrimeMultiplier Y*((A:ℝ)*X) := by gcongr
  rw [goldbachCentralScale, if_pos he, div_mul_div_comm,
    div_le_iff₀ (mul_pos (sq_pos_of_pos hLY) hx')]
  calc
    _ ≤ (2*1*oddPrimeMultiplier Y*((A:ℝ)*X))*(Real.log Y)^2 :=
      mul_le_mul htop hs (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- An upper bound at each target's own singular series and a lower count in
every large interval together yield a fixed positive density of rich targets. -/
theorem goldbach_scale_density_bound {A : ℕ} {B D L₀ : ℝ} (F : ℕ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hu : ∀ Y : ℕ, L₀ ≤ Real.log Y → Even Y → F Y ≤ B*goldbachCentralScale Y)
    (hmean : ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (X:ℝ)^2 ≤
      (∑ Y ∈ (Ioc X (A*X)).filter Even, F Y)*(D*(Real.log X)^2)) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((1/D)^2/(32*A*(B*(2*A))^2))*X ≤
        ((scaleRichTargets A X F ((1/D/(4*A))/(2*A))).card:ℝ) := by
  let a : ℝ := A
  let η := 1/D
  let b := B*(2*a)
  have ha : 0 < a := Nat.cast_pos.mpr hA
  have hη : 0 < η := by dsimp [η]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let θ := (η/(4*a))/(2*a)
  let κ := η^2/(32*a*b^2)
  obtain ⟨T,hT⟩ := hmean
  refine ⟨max (max T 2) ⌈Real.exp L₀⌉₊,?_⟩
  intro X hX
  have hT' : T ≤ X := (le_max_left T 2).trans ((le_max_left _ _).trans hX)
  have hx : 1 < X := (le_max_right T 2).trans ((le_max_left _ _).trans hX)
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hL₀ : L₀ ≤ Real.log X := (Real.le_log_iff_exp_le hx').mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX)))
  let S := (Ioc X (A*X)).filter Even
  let R := (Real.log X)^2/(X:ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hlogY {Y : ℕ} (hy : Y ∈ S) : L₀ ≤ Real.log Y :=
    hL₀.trans (Real.log_le_log hx' (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hy).1).1.le))
  have hcap {Y : ℕ} (hy : Y ∈ S) : goldbachCentralScale Y*R ≤ (2*a)*oddPrimeMultiplier Y :=
    scale_normalized_upper hx (mem_Ioc.mp (mem_filter.mp hy).1).1
      (mem_Ioc.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2
  have hbnd (Y : ℕ) (hy : Y ∈ S) : F Y*R ≤ b*oddPrimeMultiplier Y := by
    calc
      _ ≤ (B*goldbachCentralScale Y)*R :=
        mul_le_mul_of_nonneg_right (hu Y (hlogY hy) (mem_filter.mp hy).2) hR.le
      _ = B*(goldbachCentralScale Y*R) := mul_assoc ..
      _ ≤ B*((2*a)*oddPrimeMultiplier Y) := mul_le_mul_of_nonneg_left (hcap hy) hB.le
      _ = _ := (mul_assoc ..).symm
  have havg : η*X ≤ ∑ Y ∈ S, F Y*R := by
    rw [← sum_mul]
    dsimp only [η,R]
    rw [mul_div_assoc', le_div_iff₀ hx', one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith only [hT X hT']
  have sub : S ⊆ Icc 1 (A*X) := by
    intro Y hy
    obtain ⟨hl,hh⟩ := mem_Ioc.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by omega,hh⟩
  have h := target_density_from_mean (A := a) S (fun Y => F Y*R)
    (by omega) ha hb hη sub (by simp [a]) hbnd havg (oddPrimeMultiplier_sq_sum_le _)
  calc
    κ*X = η^2*X/(32*a*b^2) := by dsimp [κ]; ring
    _ ≤ _ := h
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (by
      intro Y hy
      obtain ⟨hy,hm,hpos⟩ := mem_filter.mp hy
      have hfpos : 0 < F Y := pos_of_mul_pos_left hpos hR.le
      have hposH : 0 < goldbachCentralScale Y :=
        pos_of_mul_pos_right (hfpos.trans_le (hu Y (hlogY hy) (mem_filter.mp hy).2)) hB.le
      refine mem_filter.mpr ⟨hy,hposH, (mul_le_mul_iff_left₀ hR).mp ?_⟩
      calc
        θ*goldbachCentralScale Y*R = θ*(goldbachCentralScale Y*R) := mul_assoc ..
        _ ≤ θ*((2*a)*oddPrimeMultiplier Y) :=
          mul_le_mul_of_nonneg_left (hcap hy) (by dsimp [θ]; positivity)
        _ = (η/(4*a))*oddPrimeMultiplier Y := by dsimp [θ]; field_simp
        _ ≤ _ := hm))

/-- Existence form of the explicit density estimate. Both fractions are
strictly positive for positive interval, upper-bound and mean constants. -/
theorem goldbach_scale_density_from_mean {A : ℕ} {B D L₀ : ℝ} (F : ℕ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hu : ∀ Y : ℕ, L₀ ≤ Real.log Y → Even Y → F Y ≤ B*goldbachCentralScale Y)
    (hmean : ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (X:ℝ)^2 ≤
      (∑ Y ∈ (Ioc X (A*X)).filter Even, F Y)*(D*(Real.log X)^2)) :
    ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((scaleRichTargets A X F θ).card:ℝ) :=
  ⟨_, by positivity, _, by positivity, goldbach_scale_density_bound F hA hB hD hu hmean⟩

/-- On a positive proportion of targets in every large scale interval, the
positive seven-prime contribution attains a fixed fraction of the true scale. -/
theorem rank_seven_positive_target_density :
    ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((scaleRichTargets 49152 X rankSevenPositiveMass θ).card:ℝ) := by
  apply goldbach_scale_density_from_mean (B := 128*doubleRoughConstant (10^8))
    (D := 5000*176688^6) (L₀ := 4*10^8) _ (by norm_num)
    (by norm_num [doubleRoughConstant]) (by norm_num)
    (fun _ hl he => rank_seven_positive_mass_upper hl he)
  obtain ⟨T,hT⟩ := adverse_summands_aggregate
  refine ⟨max T ⌈Real.exp 4⌉₊,?_⟩
  intro X hX
  have hlarge := (Nat.le_ceil (Real.exp 4)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
  have hx : (0:ℝ) < X := (Real.exp_pos _).trans_le hlarge
  have hL := (Real.le_log_iff_exp_le hx).mpr hlarge
  let S := (Ioc X (49152*X)).filter Even
  have hsum : (∑ Y ∈ S, ((adversePrimeSummands Y).card:ℝ)) ≤
      (∑ Y ∈ S, rankSevenPositiveMass Y)*1250 := by
    rw [sum_mul]
    apply sum_le_sum
    intro Y hy
    have hlog := hL.trans (Real.log_le_log hx
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hy).1).1.le : (X:ℝ) ≤ Y))
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 1250)).mp (adverse_summands_le_positive_mass hlog)
  calc
    _ ≤ _ := hT X ((le_max_left _ _).trans hX)
    _ ≤ ((∑ Y ∈ S, rankSevenPositiveMass Y)*1250)*(4*176688^6*(Real.log X)^2) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by dsimp only [S]; ring

/-- A fixed positive power on the crossing side can be removed while preserving
positive target density for the contribution outside it. -/
theorem rank_seven_outside_fixed_power_density :
    ∃ δ > (0:ℝ), ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((scaleRichTargets 49152 X
        (fun Y => rankSevenMassOn Y {m | ¬ InRankSevenPowerCrossing δ m}) θ).card:ℝ) := by
  obtain ⟨c,hc,κ,hκ,T,hT⟩ := rank_seven_positive_target_density
  let C := doubleRoughConstant (10^8)
  have hC : 0 < C := by norm_num [C,doubleRoughConstant]
  let δ := c/(64*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,c/2,by positivity,κ,hκ,max T ⌈Real.exp (4*(10^8:ℝ))⌉₊,?_⟩
  intro X hX
  apply (hT X ((le_max_left _ _).trans hX)).trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro Y hy
  obtain ⟨hy,hscale,hfull⟩ := mem_filter.mp hy
  have hXY := (mem_Ioc.mp (mem_filter.mp hy).1).1
  have hlarge := (Nat.le_ceil (Real.exp (4*(10^8:ℝ)))).trans
    (Nat.cast_le.mpr (((le_max_right _ _).trans hX).trans hXY.le))
  have hL := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlarge)).mpr hlarge
  have small := rank_seven_power_upper hL (mem_filter.mp hy).2 hδ.le
  have price : 32*δ*doubleRoughConstant (10^8) = c/2 := by
    change 32*(c/(64*C))*C=c/2
    field_simp
    ring
  rw [price] at small
  have part := rank_seven_mass_partition Y {m | InRankSevenPowerCrossing δ m}
  change rankSevenMassOn Y {m | InRankSevenPowerCrossing δ m} +
    rankSevenMassOn Y {m | ¬ InRankSevenPowerCrossing δ m} = rankSevenPositiveMass Y at part
  exact mem_filter.mpr ⟨hy,hscale,by linarith only [small,hfull,part]⟩

end GoldbachBridge.RoughReflection

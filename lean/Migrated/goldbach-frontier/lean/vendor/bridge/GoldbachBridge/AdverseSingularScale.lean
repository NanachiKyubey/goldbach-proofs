import GoldbachBridge.AdversePrimeDensity
import GoldbachBridge.OddPrimeMultiplier

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical Topology

/-- Each factor of the universal Euler product in the even-target Goldbach singular series. -/
noncomputable def twinPrimeLocal (p : {q : ℕ // Nat.Prime q ∧ 2 < q}) : ℝ :=
  1 - 1/((p.val:ℝ)-1)^2

noncomputable def twinPrimeProduct : ℝ := ∏' p, twinPrimeLocal p

/-- The Euler product converges and lies between one half and one. These bounds
ensure that the singular-series normalization used below is strictly positive. -/
theorem twin_prime_product_bounds :
    HasProd twinPrimeLocal twinPrimeProduct ∧ 1/2 ≤ twinPrimeProduct ∧ twinPrimeProduct ≤ 1 := by
  let F := fun s : Finset {q : ℕ // Nat.Prime q ∧ 2 < q} => ∏ q ∈ s, twinPrimeLocal q
  have localBounds (q) : 0 ≤ twinPrimeLocal q ∧ twinPrimeLocal q ≤ 1 := by
    have h : (2:ℝ) < q.val := by exact_mod_cast q.property.2
    have hsq : 1 ≤ ((q.val:ℝ)-1)^2 := by nlinarith [sq_nonneg ((q.val:ℝ)-2)]
    unfold twinPrimeLocal
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
    · exact sub_le_self _ (by positivity)
  have bounded (s) : 1/2 ≤ F s := by
    let g (p : ℕ) : ℝ := 1+1/((p:ℝ)*((p:ℝ)-2))
    let vals := s.map (Function.Embedding.subtype (fun p : ℕ => Nat.Prime p ∧ 2 < p))
    have good (p) (hp : p ∈ vals) : 2 < p := by
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact q.property.2
    have hg : ∏ p ∈ vals, g p ≤ 2 := finite_odd_local_product_le_two vals good
    have hprod : F s * (∏ p ∈ vals, g p) = 1 := by
      rw [show F s = ∏ q ∈ s, twinPrimeLocal q from rfl, prod_map, ← prod_mul_distrib]
      apply prod_eq_one
      intro p _
      exact progression_local_mean (by exact_mod_cast p.property.2 : (2:ℝ) < p.val)
    have hpos : 0 ≤ F s := prod_nonneg fun p _ => (localBounds p).1
    linarith [mul_le_mul_of_nonneg_left hg hpos]
  have anti : Antitone F := prod_anti_set_of_le_one (fun q => (localBounds q).1)
    (fun q => (localBounds q).2)
  have hb : BddBelow (Set.range F) := ⟨1/2, Set.forall_mem_range.mpr bounded⟩
  have hprod : HasProd twinPrimeLocal (⨅ s, F s) := tendsto_atTop_ciInf anti hb
  have heq : twinPrimeProduct = ⨅ s, F s := hprod.tprod_eq
  rw [heq]
  exact ⟨hprod,le_ciInf bounded,(ciInf_le hb ∅).trans (by simp [F])⟩

/-- The paper's central-third normalization on even targets, with the local
factor at two and the full Euler product over odd primes. -/
noncomputable def goldbachCentralScale (Y : ℕ) : ℝ :=
  if Even Y then
    2*twinPrimeProduct*oddPrimeMultiplier Y*(central Y).card/(Real.log Y)^2
  else 0

/-- An admissible fraction of the normalized main scale in the selected target. -/
noncomputable def adverseScaleFraction : ℝ :=
  1 / (98304 * (196608*2*176688^6*1250))

/-- At every sufficiently large scale a single even target has a positive,
explicit fraction of its own singular-series scale in positive rank-seven mass. -/
theorem adverse_mass_at_goldbach_scale :
    0 < adverseScaleFraction ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ Y : ℕ, X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧ 0 < goldbachCentralScale Y ∧
        adverseScaleFraction * goldbachCentralScale Y ≤ rankSevenPositiveMass Y := by
  let C := (196608:ℝ)*2*176688^6*1250
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T,h⟩ := adverse_summands_with_target_weight oddPrimeMultiplier (K := 2)
    (by norm_num) (fun n => zero_lt_one.trans_le (one_le_oddPrimeMultiplier n)) oddPrimeMultiplier_sum_le
  refine ⟨by norm_num [adverseScaleFraction],max T ⌈Real.exp 4⌉₊,?_⟩
  intro X hX
  obtain ⟨Y,hXY,hYX,he,hcount⟩ := h X ((le_max_left _ _).trans hX)
  have hXbig := (Nat.le_ceil (Real.exp 4)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
  have hx : (0:ℝ) < X := (Real.exp_pos _).trans_le hXbig
  have hL : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hx).mpr hXbig
  have hL' := Real.log_le_log hx (by exact_mod_cast hXY.le : (X:ℝ) ≤ Y)
  have hpos : (0:ℝ) < oddPrimeMultiplier Y := zero_lt_one.trans_le (one_le_oddPrimeMultiplier _)
  have hcountPos : 0 < (adversePrimeSummands Y).card := by
    apply (Nat.cast_pos (α := ℝ)).mp
    exact (mul_pos hpos (by positivity)).trans_le hcount
  obtain ⟨p,hp⟩ := card_pos.mp hcountPos
  have hcentralPos : 0 < (central Y).card := card_pos.mpr ⟨p,(mem_filter.mp hp).1⟩
  have hcard : (central Y).card ≤ Y := by
    calc
      _ ≤ (Icc 1 Y).card := card_le_card (by
        intro n hn
        obtain ⟨hr,hn⟩ := mem_filter.mp hn
        rw [mem_range] at hr
        exact mem_Icc.mpr (by omega))
      _ = _ := by simp
  obtain ⟨_,htwin,htwin'⟩ := twin_prime_product_bounds
  have hTwinPos : 0 < twinPrimeProduct := by linarith
  have hLY : 0 < Real.log Y := by linarith
  have hM := adverse_summands_le_positive_mass (hL.trans hL')
  have hMpos : 0 ≤ rankSevenPositiveMass Y := (by positivity : (0:ℝ) ≤ (adversePrimeSummands Y).card/1250).trans hM
  have hCX : 0 < (196608:ℝ)*2*176688^6*(Real.log X)^2 := by positivity
  rw [← mul_div_assoc] at hcount
  have countLower := (div_le_iff₀ hCX).mp hcount
  have massLower : oddPrimeMultiplier Y * X ≤ C*(Real.log X)^2*rankSevenPositiveMass Y := by
    have hM' := (div_le_iff₀ (by norm_num : (0:ℝ)<1250)).mp hM
    dsimp [C]
    nlinarith only [countLower, mul_le_mul_of_nonneg_right hM' hCX.le]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log X) hL' 2
  have htop : 2*twinPrimeProduct*oddPrimeMultiplier Y*(central Y).card ≤
      98304*(oddPrimeMultiplier Y*X) := by
    have h₁ : (2:ℝ)*twinPrimeProduct*oddPrimeMultiplier Y*(central Y).card ≤
        2*1*oddPrimeMultiplier Y*Y := by gcongr
    have h₂ : (Y:ℝ) ≤ 49152*X := by exact_mod_cast hYX
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hpos.le]
  refine ⟨Y,hXY,hYX,he,?_,?_⟩
  · rw [goldbachCentralScale, if_pos he]
    positivity
  · change (1/(98304*C))*goldbachCentralScale Y ≤ _
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity), goldbachCentralScale, if_pos he,
      div_le_iff₀ (sq_pos_of_pos hLY)]
    nlinarith only [htop, massLower, mul_le_mul_of_nonneg_right hsq (mul_nonneg hC.le hMpos)]

/-- Uniform little-o of the paper's positive singular-series scale, through the
even targets, is false for the actual positive part of the seventh rank. -/
theorem rank_seven_positive_not_uniformly_negligible :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Y : ℕ, N < Y → Even Y →
      rankSevenPositiveMass Y ≤ ε * goldbachCentralScale Y) := by
  intro small
  obtain ⟨hc,X₀,h⟩ := adverse_mass_at_goldbach_scale
  obtain ⟨N,hs⟩ := small (adverseScaleFraction/2) (by linarith)
  obtain ⟨Y,hY,_,he,hpos,hlow⟩ := h (max X₀ N) (le_max_left _ _)
  have hup := hs Y ((le_max_right _ _).trans_lt hY) he
  nlinarith [mul_pos hc hpos]

end GoldbachBridge.RoughReflection

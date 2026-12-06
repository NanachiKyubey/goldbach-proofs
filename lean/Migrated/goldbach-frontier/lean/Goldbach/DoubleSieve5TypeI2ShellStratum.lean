import Goldbach.DoubleSieve5TypeI2ShellMellin
import Goldbach.DoubleSieve5TypeI2ShellPrincipal
import Goldbach.DoubleSieve5TypeI2ShellTwists

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5LocalFourier
open scoped Classical

noncomputable section

private theorem uncut_variation_le {X : ℕ} {b : TwoSmoothBox} {K U : ℝ}
    (hb : FixedBox X b K) (hU : 0 ≤ U)
    (hc : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ U) (d v : DivisorTriple)
    (hd : 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2) {h : ℕ} (χ : DirichletCharacter ℂ h) :
    (∑ n ∈ productSupport X b d v, ‖twistedCoefficient X b d v χ n‖) ≤
      8 * (K * x X) * U * L X ^ 2 := by
  have hpow {D : ℝ} {a c : ℕ} {s : Set ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
      ((maskedAtoms X a c D s).card : ℝ) ≤ 2 * D := by
    exact (maskedAtoms_card_le X a c hD ha s).trans
      (mul_le_mul_of_nonneg_left (div_le_self hD (by exact_mod_cast ha)) (by norm_num))
  have hcnt : ((uncutAtoms X b d v).card : ℝ) ≤ 8 * (K * x X) := by
    have hshort : 0 ≤ b.short := zero_le_one.trans hb.1
    have hleft : 0 ≤ b.left := zero_le_one.trans hb.2.1
    have hright : 0 ≤ b.right := zero_le_one.trans hb.2.2.1
    rw [uncutAtoms, card_product, card_product, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    calc
      _ ≤ (2 * b.short) * (2 * b.left) * (2 * b.right) :=
        mul_le_mul (mul_le_mul (hpow hshort hd.1) (hpow hleft hd.2.1) (Nat.cast_nonneg _)
          (by positivity)) (hpow hright hd.2.2) (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (b.short * b.left * b.right) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.2.2.2.2.1 (by norm_num)
  have hw {D : ℝ} {a c j : ℕ} {s : Set ℝ} (hj : j ∈ maskedAtoms X a c D s) (f : Bool) :
      ‖smooth f j‖ ≤ L X := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1
    exact smooth_weight_le X f (by exact_mod_cast hl) (by unfold x; exact_mod_cast hr)
  have hweights (j : ℕ × ℕ × ℕ) (hj : j ∈ uncutAtoms X b d v) :
      ‖atomWeight b j * χ (dividedUnit h d j : ZMod h)‖ ≤ U * L X ^ 2 := by
    obtain ⟨hn, hu, hw'⟩ := by simpa only [uncutAtoms, mem_product] using hj
    simp only [atomWeight, norm_mul]
    have hL := (norm_nonneg _).trans (hw hu b.leftLog)
    calc
      _ ≤ U * L X * L X * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul (hc _ (mem_filter.mp hn).1) (hw hu _)
          (norm_nonneg _) hU) (hw hw' _) (norm_nonneg _) (by positivity))
          (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ productSupport X b d v,
        ∑ j ∈ (uncutAtoms X b d v).filter (fun j => tripleProduct j = n),
          ‖atomWeight b j * χ (dividedUnit h d j : ZMod h)‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ j ∈ uncutAtoms X b d v, ‖atomWeight b j * χ (dividedUnit h d j : ZMod h)‖ :=
      sum_fiberwise_of_maps_to (g := tripleProduct) (fun j hj => mem_image.mpr ⟨j, hj, rfl⟩) _
    _ ≤ ∑ _j ∈ uncutAtoms X b d v, U * L X ^ 2 := sum_le_sum hweights
    _ = ((uncutAtoms X b d v).card : ℝ) * (U * L X ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcnt (by positivity)).trans_eq (by ring)

/-- The GRH projected L² bound on a prescribed divisor stratum whose masks already
force unit residuals modulo its reduced modulus. -/
theorem reduced_stratum_projectedL2 (H : DirichletLZerosOnLine) (K ε : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q h : ℕ) [NeZero q] [NeZero h] (d v : DivisorTriple),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        d ∈ activeTriples b q → v ∈ divisorTriples q →
        h = q / q.gcd (tripleProduct d) → h ∣ v.1 ∧ h ∣ v.2.1 ∧ h ∣ v.2.2 →
        (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ∑ a : (ZMod q)ˣ, ‖project (chart (maskedBox X b d v) β) a‖ ^ 2) ≤
          C * q * (x X / (tripleProduct d : ℕ)) * deltaQ X q * x X ^ ε := by
  let η := min (ε / 12) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε / 12 := min_le_left _ _
  obtain ⟨A, hA, hatom⟩ := hf η hη
  obtain ⟨B, hB, hsmooth⟩ := smooth_atomic_twist H η hη
  obtain ⟨C, hC, hproj⟩ := maskedBox_projected_of_mellin 3 (ε / 2) (by norm_num) (by positivity)
  obtain ⟨N, _, hlog⟩ := ps_log_budget_of (8 * K * A) 1 2 one_pos
  let M := 1 + Real.sqrt (8 * K) + A * B ^ 2 * Real.sqrt K
  have hM : 0 < M := by dsimp [M]; positivity
  have hMlow : Real.sqrt (8 * K) ≤ M := by
    dsimp [M]
    have H : 0 ≤ A * B ^ 2 * Real.sqrt K := by positivity
    linarith only [H]
  have hMhigh : A * B ^ 2 * Real.sqrt K ≤ M := by
    dsimp [M]
    linarith only [Real.sqrt_nonneg (8 * K)]
  refine ⟨C * M ^ 2, by positivity, max N 32, by omega,
    fun X hX b q h _ _ d v hb hfix hq hd hv hh hvm => ?_⟩
  have hX₀ : 32 ≤ X := by omega
  have hX₃ : 3 ≤ X := by omega
  have hx : 32 ≤ x X := by unfold x; exact_mod_cast hX₀
  have hp : 0 < x X := by linarith
  have hx1 : 1 ≤ x X := by linarith
  have hq₀ : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hqX : q ≤ X := q_le_X (by omega) hq
  have hp4 : (X : ℝ) ≤ x X ^ (4 : ℕ) := by
    change x X ≤ _
    simpa using pow_le_pow_right₀ hx1 (show 1 ≤ (4 : ℕ) by decide)
  have hp4' {j : ℕ} (hj : j ∣ q) : (j : ℝ) ≤ x X ^ (4 : ℕ) :=
    (Nat.cast_le.mpr ((Nat.le_of_dvd hq₀ hj).trans hqX)).trans hp4
  have hD₀ := (mem_filter.mp hd).2
  have hdq := mem_divisorTriples.mp (mem_filter.mp hd).1
  have hvq := mem_divisorTriples.mp hv
  have hd₀ : 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 :=
    ⟨Nat.pos_of_dvd_of_pos hdq.1 hq₀, Nat.pos_of_dvd_of_pos hdq.2.1 hq₀,
      Nat.pos_of_dvd_of_pos hdq.2.2 hq₀⟩
  have hv₀ : 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 :=
    ⟨Nat.pos_of_dvd_of_pos hvq.1 hq₀, Nat.pos_of_dvd_of_pos hvq.2.1 hq₀,
      Nat.pos_of_dvd_of_pos hvq.2.2 hq₀⟩
  let D := tripleProduct d
  have hDp : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hd₀.1 hd₀.2.1) hd₀.2.2)
  have hhq : h ∣ q := by rw [hh]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hhQ : h ≤ Q X := (Nat.le_of_dvd hq₀ hhq).trans hq
  have hs := Real.sqrt_pos.mpr hp
  have hΔ₀ : 0 < deltaQ X q := by unfold deltaQ; positivity
  have hΔ : deltaQ X q ≤ 1 := by
    have hn : 2 ≤ Real.sqrt (x X) := by
      have H := Real.sqrt_le_sqrt (show 4 ≤ x X by linarith)
      norm_num at H
      exact H
    unfold deltaQ
    exact (div_le_one (by positivity)).mpr <| hn.trans
      (le_mul_of_one_le_left hs.le (Nat.one_le_cast.mpr hq₀))
  have hprod : (D : ℝ) ≤ 8 * K * x X := calc
    _ ≤ (2 * b.short) * (2 * b.left) * (2 * b.right) := by
      dsimp [D, tripleProduct]
      push_cast
      have hS : 0 ≤ b.short := zero_le_one.trans hfix.1
      have hL' : 0 ≤ b.left := zero_le_one.trans hfix.2.1
      exact mul_le_mul (mul_le_mul hD₀.1 hD₀.2.1 (Nat.cast_nonneg _) (by positivity))
        hD₀.2.2 (Nat.cast_nonneg _) (by positivity)
    _ = 8 * (b.short * b.left * b.right) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfix.2.2.2.2.1 (by norm_num)).trans_eq (by ring)
  have hlow : 1 / (8 * K) ≤ x X / D :=
    (div_le_div_iff₀ (by positivity) hDp).2 (by rwa [one_mul, mul_comm (x X)])
  let V := M * Real.sqrt (x X / D) * x X ^ (3 * η)
  have hV : x X ^ (-(3 : ℝ)) ≤ V := calc
    _ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : -(3 : ℝ) ≤ 0)
    _ = Real.sqrt (8 * K) * Real.sqrt (1 / (8 * K)) := by
      rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity), Real.sqrt_one]
    _ ≤ M * Real.sqrt (x X / D) :=
      mul_le_mul hMlow (Real.sqrt_le_sqrt hlow) (Real.sqrt_nonneg _) (by positivity)
    _ ≤ V := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by positivity))
  have ⟨hs₀, hl₀, hr₀, _, hscale, ⟨ln, rn, hn⟩, ⟨lu, ru, hu⟩, ⟨lw, rw', hw⟩, l, r, hlo, hhi, hcut⟩ := hfix
  by_cases hlr : l ≤ r
  swap
  · have he : Set.Ioc l r = ∅ := Set.Ioc_eq_empty (fun h => hlr h.le)
    simp [maskedBox, boxSumWith, hcut, he, chart, project] <;> positivity
  have htwist : ∀ χ : DirichletCharacter ℂ h, χ ≠ 1 →
      (∑ n ∈ productSupport X b d v, ‖twistedCoefficient X b d v χ n‖) ≤ x X ^ (3 : ℝ) ∧
      ∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) →
        ‖∑ n ∈ productSupport X b d v, twistedCoefficient X b d v χ n *
          DS5Plan.mellin ((n : ℝ) / x X) t‖ ≤ V := by
    intro χ hχ
    constructor
    · have hH : (8 * K * A) * L X ^ 2 ≤ x X := by
        simpa [abs_of_pos (by positivity : 0 < 8 * K * A)] using hlog X (by omega)
      calc
        _ ≤ 8 * (K * x X) * (A * x X ^ η) * L X ^ 2 :=
          uncut_variation_le hfix (by positivity) (hatom X b hX₃ hb).1 d v hd₀ χ
        _ = (8 * K * A * L X ^ 2) * (x X * x X ^ η) := by ring
        _ ≤ x X * (x X * x X ^ η) := mul_le_mul_of_nonneg_right hH (by positivity)
        _ = x X ^ (1 + (1 + η)) := by nth_rw 1 2 [← Real.rpow_one (x X)]; rw [← Real.rpow_add hp, ← Real.rpow_add hp]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    · intro t ht
      have hS₀ := (hatom X b hX₃ hb).2 h χ d.1 v.1 ln rn t hhQ hχ hd₀.1 hv₀.1
        ((Nat.le_of_dvd hq₀ hvq.1).trans (hqX.trans (by unfold Y; omega))) ht
      have hS : ‖∑ n ∈ maskedAtoms X d.1 v.1 b.short b.nCut,
          b.c n * χ ((n / d.1 : ℕ) : ZMod h) * DS5Plan.mellin ((n : ℝ) / b.short) t‖ ≤
          A * Real.sqrt (b.short / d.1) * x X ^ η := by
        have he : maskedAtoms X d.1 v.1 b.short b.nCut = (dyad X b.short).filter (fun n : ℕ =>
            d.1 ∣ n ∧ (n / d.1).Coprime v.1 ∧ ln < (n : ℝ) ∧ (n : ℝ) ≤ rn) := by
          ext n
          simp only [maskedAtoms, hn, mem_filter, Set.mem_Ioc]
          tauto
        rwa [he]
      have hu' := hsmooth X h d.2.1 v.2.1 χ b.left lu ru b.leftLog t hX₃ hχ
        (hp4' hhq) hd₀.2.1 hv₀.2.1 (hp4' hdq.2.1) (hp4' hvq.2.1) hl₀ hD₀.2.1 ht
      have hw' := hsmooth X h d.2.2 v.2.2 χ b.right lw rw' b.rightLog t hX₃ hχ
        (hp4' hhq) hd₀.2.2 hv₀.2.2 (hp4' hdq.2.2) (hp4' hvq.2.2) hr₀ hD₀.2.2 ht
      rw [uncut_mellin_factor X b d v χ t hp (by linarith) (by linarith) (by linarith) hvm,
        norm_mul, norm_mul, norm_mul, show ‖DS5Plan.mellin (b.short * b.left * b.right / x X) t‖ = 1
          from ModelMajor.norm_e _, one_mul, hu, hw]
      simp_rw [mul_assoc] at hS ⊢
      have hroot : Real.sqrt (b.short / d.1) * Real.sqrt (b.left / d.2.1) *
          Real.sqrt (b.right / d.2.2) ≤ Real.sqrt K * Real.sqrt (x X / D) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        rw [div_mul_div_comm, div_mul_div_comm]
        change b.short * b.left * b.right / ((d.1 : ℝ) * d.2.1 * d.2.2) ≤ _
        have he : (D : ℝ) = (d.1 : ℝ) * d.2.1 * d.2.2 := by simp [D, tripleProduct]
        rw [← he, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hscale hDp.le
      calc
        _ ≤ (A * Real.sqrt (b.short / d.1) * x X ^ η) *
            ((B * Real.sqrt (b.left / d.2.1) * x X ^ η) * (B * Real.sqrt (b.right / d.2.2) * x X ^ η)) := by
          refine mul_le_mul (by simpa only [mul_assoc] using hS)
            (mul_le_mul hu' hw' (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = A * B ^ 2 * (Real.sqrt (b.short / d.1) * Real.sqrt (b.left / d.2.1) *
            Real.sqrt (b.right / d.2.2)) * x X ^ (3 * η) := by
          rw [show 3 * η = η + η + η by ring, Real.rpow_add hp, Real.rpow_add hp]
          ring
        _ ≤ A * B ^ 2 * (Real.sqrt K * Real.sqrt (x X / D)) * x X ^ (3 * η) := by gcongr
        _ = (A * B ^ 2 * Real.sqrt K) * Real.sqrt (x X / D) * x X ^ (3 * η) := by ring
        _ ≤ V := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMhigh (Real.sqrt_nonneg _)) (by positivity)
  have hP := hproj X q h b d v l r V hX₀ hh hhq hvm hcut hlo hhi hlr hV hΔ₀ hΔ htwist
  calc
    _ ≤ C * q * V ^ 2 * x X ^ (ε / 2) * deltaQ X q := hP
    _ = C * M ^ 2 * q * (x X / D) * deltaQ X q * x X ^ (6 * η + ε / 2) := by
      dsimp [V]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hp.le, Real.rpow_add hp]
      have he : 3 * η * (2 : ℕ) = 6 * η := by norm_num; ring
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)

end

end Goldbach.DoubleSieve5TypeI2Shell

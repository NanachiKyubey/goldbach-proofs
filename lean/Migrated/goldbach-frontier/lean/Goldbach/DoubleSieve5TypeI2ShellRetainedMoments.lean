import Goldbach.DoubleSieve5TypeI2ShellTopMoment
import Goldbach.DoubleSieve5TypeI2ShellUnitCharts
import Goldbach.DoubleSieve5TypeI2ShellLarge

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical ContDiff

noncomputable section

abbrev ShellDivisorTuple := DivisorTriple × (ℕ × ℕ)

def smallDivisorTuples (X q : ℕ) (r : ℝ) : Finset ShellDivisorTuple :=
  (divisorTriples q ×ˢ (q.divisors ×ˢ q.divisors)).filter fun i =>
    i.2.1 ∣ q / i.1.2.1 ∧ i.2.2 ∣ q / i.1.2.2 ∧
      (i.1.1 * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 : ℝ) < x X ^ r

theorem smallDivisorTuples_card (X q : ℕ) (r : ℝ) :
    (smallDivisorTuples X q r).card ≤ q.divisors.card ^ 5 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, card_divisorTriples]
  ring

def retainedPoissonChart {q : ℕ} [NeZero q] (X : ℕ) (b : TwoSmoothBox) (r : ℝ)
    (W : ShellDivisorTuple → ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ i ∈ smallDivisorTuples X q r, ((srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)) *
    project (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (W i)) a

/-- The full-unit moment remains valid after summing the Möbius terms
with small divisor product. -/
theorem retained_poisson_fourth {r K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (Derv : ℕ → ℝ) (hr : 0 < r) (hr' : r < 1 / 400) (hK : 1 ≤ K)
    (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (W : ShellDivisorTuple → ℕ → ℝ → ℝ → ℂ),
        b ∈ family X → FixedBox X b K → RetainedSides X b r →
        x X ^ (1 / 2 - r) < (q : ℝ) → q ≤ Q X →
        (∀ i ∈ smallDivisorTuples X q r, ∀ n,
          ContDiff ℝ ∞ (fun uv : ℝ × ℝ => W i n uv.1 uv.2)) →
        (∀ i ∈ smallDivisorTuples X q r, ∀ n u v,
          u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W i n u v = 0) →
        (∀ i ∈ smallDivisorTuples X q r, ∀ n j (uv : ℝ × ℝ),
          ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => W i n z.1 z.2) uv‖ ≤
            Derv j * x X ^ (11 * r * j) * L X ^ 2) →
        (∑ a : (ZMod q)ˣ, ‖retainedPoissonChart X b r W a‖ ^ 4) ≤
          C * q * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X)) := by
  obtain ⟨C, hC, X₁, _, h₁⟩ := ds5_top_fourth_smooth r K (ε / 2) family Derv hr hr' hK (by positivity) hf
  obtain ⟨X₂, _, h₂⟩ := sr_divisor_budget_of (ε / 40) (by positivity)
  refine ⟨C, hC, max 3 (max X₁ X₂), by omega, ?_⟩
  intro X hX b q _ W hfamily hb hside hq hqQ hW hcompact hder
  let I := smallDivisorTuples X q r
  let Φ (i : ShellDivisorTuple) (a : (ZMod q)ˣ) :=
    project (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (W i)) a
  let ψ (i : ShellDivisorTuple) (a : (ZMod q)ˣ) :=
    ((srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)) * Φ i a
  let M := C * (q : ℝ) * x X ^ (2 + 180 * r + ε / 2) * (1 + b.short ^ 4 / Real.sqrt (x X))
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hs (i : ShellDivisorTuple) (hi : i ∈ I) : (∑ a : (ZMod q)ˣ, ‖ψ i a‖ ^ 4) ≤ M := by
    obtain ⟨hpair, ht₁, ht₂, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hd₀, hd₁, hd₂⟩ := mem_divisorTriples.mp (Finset.mem_product.mp hpair).1
    have hc (t : ℕ) : ‖(srMu t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact SieveRangePieces.abs_mu_le_one t
    have hψ (a : (ZMod q)ˣ) : ‖ψ i a‖ ≤ ‖Φ i a‖ := by
      dsimp only [ψ]
      rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_mul (hc _) (hc _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hψ a) 4).trans
      (h₁ X (by omega) b q i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (W i) hfamily hb hq hqQ
        hd₀ hd₁ hd₂ ht₁ ht₂ hp hside.1 hside.2.1 hside.2.2 (hW i hi) (hcompact i hi) (hder i hi))
  have hcard : (I.card : ℝ) ≤ x X ^ (ε / 8) := calc
    _ ≤ (q.divisors.card : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast smallDivisorTuples_card X q r
    _ ≤ (x X ^ (ε / 40)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (h₂ X (by omega) q (NeZero.pos q)
        ((q_le_X (by omega) hqQ).trans (by omega))) _
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; push_cast; congr 1; ring
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, (I.card : ℝ) ^ 3 * ∑ i ∈ I, ‖ψ i a‖ ^ 4 :=
      Finset.sum_le_sum fun a _ => norm_sum_fourth_le I (fun i => ψ i a)
    _ ≤ (I.card : ℝ) ^ 3 * ∑ _i ∈ I, M := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) (by positivity)
    _ = (I.card : ℝ) ^ 4 * M := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (x X ^ (ε / 8)) ^ (4 : ℕ) * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 4) hM
    _ = _ := by
      have he : (x X ^ (ε / 8)) ^ (4 : ℕ) * x X ^ (2 + 180 * r + ε / 2) =
          x X ^ (2 + 180 * r + ε) := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        push_cast
        congr 1
        ring
      unfold M
      rw [show (x X ^ (ε / 8)) ^ (4 : ℕ) *
          (C * (q : ℝ) * x X ^ (2 + 180 * r + ε / 2) * (1 + b.short ^ 4 / Real.sqrt (x X))) =
          C * (q : ℝ) * ((x X ^ (ε / 8)) ^ (4 : ℕ) * x X ^ (2 + 180 * r + ε / 2)) *
            (1 + b.short ^ 4 / Real.sqrt (x X)) by ring, he]

/-- A full-unit moment of size q times M costs at most 12 M after
integrating the assigned chart restrictions. -/
theorem assigned_full_unit_fourth_le {X : ℕ} {R M : ℝ} {U : wideCentres X → Set ℝ}
    (hX : 1 ≤ X) (hM : 0 ≤ M) (hc : ∀ i, U i ⊆ wideCell X R i.val)
    {T : ℕ → ℕ → ℝ → ℂ} (hT : ∀ q a, Continuous (T q a))
    (hFourth : ∀ q ∈ Icc 1 (Q X), ∀ β ∈ wideOffset X q,
      (∑ a ∈ reducedNumerators q, ‖T q a β‖ ^ 4) ≤ q * M) :
    (∑ i : wideCentres X, ∫ α in U i, ‖T i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 4) ≤ 12 * M := by
  refine (assigned_unit_moment_le (f := fun q a β => ‖T q a β‖ ^ (4 : ℕ)) hc
    (fun q a => (hT q a).norm.pow 4) (fun _ _ _ => pow_nonneg (norm_nonneg _) 4)).trans ?_
  have hbound (q : ℕ) (hq : q ∈ Icc 1 (Q X)) :
      (∫ β in wideOffset X q, ∑ a ∈ reducedNumerators q, ‖T q a β‖ ^ (4 : ℕ)) ≤
        M * ((q : ℝ) * (2 * deltaQ X q)) := by
    have hi : IntegrableOn (fun β => ∑ a ∈ reducedNumerators q, ‖T q a β‖ ^ (4 : ℕ)) (wideOffset X q) :=
      (continuous_finsetSum _ fun a _ => (hT q a).norm.pow _).integrableOn_Icc
    unfold wideOffset at *
    have hΔ : 0 ≤ deltaQ X q := by unfold deltaQ; positivity
    calc
      _ ≤ ∫ β in Set.Icc (-deltaQ X q) (deltaQ X q), (q : ℝ) * M :=
        setIntegral_mono_on hi continuous_const.integrableOn_Icc measurableSet_Icc (hFourth q hq)
      _ = _ := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hΔ]),
          smul_eq_mul]
        ring
  calc
    _ ≤ 3 * ∑ q ∈ Icc 1 (Q X), M * ((q : ℝ) * (2 * deltaQ X q)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by norm_num)
    _ = 3 * M * ∑ q ∈ Icc 1 (Q X), (q : ℝ) * (2 * deltaQ X q) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (wide_arc_length_sum hX) (by positivity)).trans_eq (by ring)

end

end Goldbach.DoubleSieve5TypeI2Shell

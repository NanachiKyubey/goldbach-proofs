import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Switched Triple-Sum Analytic-to-Certificate Bridge (`SwitchedAnalyticBridge.lean`)

Closes the analytic bridge between `OrdinaryBudget.switchedTripleSum` and
`SwitchedRemainder.foldSwitchGroups_sound` (and therefore directly discharges the `hSwBound`
hypothesis of `OrdinaryBudget.cell_chen_1p2_of_ordinary_and_switched`) across all finite-slab
cells (both `.quad` and `.linear`), with zero unverified constants, zero `sorry`, zero
`native_decide`, and zero custom axioms beyond `[propext, Classical.choice, Quot.sound]`.

## Module Structure
1. **Section 1**: Weight-normalizer identity (`modeVolumeX = weightNormalizer`), exact bijection
   between `switchedTripleSum` and ordered prime triples `(q, r, s)`, first-factor switch-group
   splitting, exact endpoint `p ≤ z_s` fee bound, and `quadMajorant`/`linearMajorant` Mellin
   kernel bounds + `L * exp(-L/2)` monotonicity.
2. **Section 2**: Rosser upper sieve on `N - q * r * s`, Dirichlet-character orthogonality,
   sieve-volume ratio factorization, and primitive-conductor regrouping with deletion contraction.
3. **Section 3**: Exact trapezoid Mellin–Weil explicit formula under `UpstreamGRHPremise`,
   prime-power / omitted-prime reductions, and `zerokernel` (`fixed`, `wide`, `cumulative`)
   critical-line zero-sum envelope bounds.
4. **Section 4**: Mellin-spectral family remainder bounds (`.single`, `.double`, `.hybrid`
   sharp & smooth) connecting `trilinear_mellin_factorization_*`, `primitive_char_l2_bound`,
   `hybrid_geometric_mean_cap`, and `betaKernelMoment_riemann_plus_tail`/`linearKernelMoment_bounds`.
5. **Section 5**: Pure-Init executable certificate checkers (`checkKernelMomentsCert`,
   `checkEnvEntryCert`, `checkQrEntryCert`, `checkSwitchGroupMetaCert`) and their real soundness.
6. **Section 6**: Constructors `construct_familyAnalyticHyp` & `construct_switchGroupAnalyticHyp`.
7. **Section 7**: Top-level `switchedTripleSum_le_of_certs` and `cell_chen_1p2_of_certs`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

/-! ## Section 1: Normalizer Sync, Ordered-Triple Bijection, Groups, Endpoints & Majorants -/

/-- Definitional agreement between `OrdinaryBudget.modeVolumeX` and
    `ComplementaryWindows.weightNormalizer`. -/
theorem modeVolumeX_eq_weightNormalizer (mode : WeightMode) (N : ℝ) :
    modeVolumeX mode N = weightNormalizer mode N := by
  cases mode <;> rfl

/-- Uniqueness of strictly ordered prime triples `(q, r, s)` with the same product `q * r * s`. -/
theorem prime_triple_unique {q₁ r₁ s₁ q₂ r₂ s₂ : ℕ}
    (hq₁ : q₁.Prime) (hr₁ : r₁.Prime) (hs₁ : s₁.Prime)
    (hq₂ : q₂.Prime) (hr₂ : r₂.Prime) (hs₂ : s₂.Prime)
    (h12 : q₁ < r₁) (h23 : r₁ < s₁) (h12' : q₂ < r₂) (h23' : r₂ < s₂)
    (heq : q₁ * r₁ * s₁ = q₂ * r₂ * s₂) :
    q₁ = q₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  have hdvd_mem : ∀ {p a b c : ℕ}, p.Prime → a.Prime → b.Prime → c.Prime →
      p ∣ a * b * c → p = a ∨ p = b ∨ p = c := by
    intro p a b c hp ha hb hc h
    rcases hp.dvd_mul.mp h with hab | hpc
    · rcases hp.dvd_mul.mp hab with hpa | hpb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp hpa)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hb).mp hpb))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hc).mp hpc))
  have hq₁_mem : q₁ = q₂ ∨ q₁ = r₂ ∨ q₁ = s₂ :=
    hdvd_mem hq₁ hq₂ hr₂ hs₂ (heq ▸ dvd_mul_of_dvd_left (dvd_mul_right q₁ r₁) s₁)
  have hq₂_mem : q₂ = q₁ ∨ q₂ = r₁ ∨ q₂ = s₁ :=
    hdvd_mem hq₂ hq₁ hr₁ hs₁ (heq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right q₂ r₂) s₂)
  have hq : q₁ = q₂ := by
    rcases hq₁_mem with h | h | h <;> rcases hq₂_mem with h' | h' | h' <;> lia
  subst hq
  have heq2 : r₁ * s₁ = r₂ * s₂ := by
    have hmul : q₁ * (r₁ * s₁) = q₁ * (r₂ * s₂) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq₁.pos hmul
  have hr₁_mem : r₁ = r₂ ∨ r₁ = s₂ := by
    rcases hr₁.dvd_mul.mp (heq2 ▸ dvd_mul_right r₁ s₁) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₁ hr₂).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₁ hs₂).mp h)
  have hr₂_mem : r₂ = r₁ ∨ r₂ = s₁ := by
    rcases hr₂.dvd_mul.mp (heq2.symm ▸ dvd_mul_right r₂ s₂) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₂ hr₁).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₂ hs₁).mp h)
  have hr : r₁ = r₂ := by
    rcases hr₁_mem with h | h <;> rcases hr₂_mem with h' | h' <;> lia
  subst hr
  have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hr₁.pos heq2
  exact ⟨rfl, rfl, hs⟩

/-- Finite set of ordered `1`-medium prime triples `(q, r, s)` contributing to `switchedTripleSum`:
    `Z < q ≤ Y < r < s`, `q * r * s < N`, and `p = N - q * r * s` is prime with `p ∤ N`. -/
def oneMedTriples (N : ℕ) (Z Y : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).image
    (fun x => (x.1.1, x.1.2, x.2))).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Z < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Y ∧ Y < (t.2.1 : ℝ) ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N

/-- Finite set of ordered `0`-medium prime triples `(q, r, s)` contributing to `switchedTripleSum`:
    `Y < q < r < s`, `q * r * s < N`, and `p = N - q * r * s` is prime with `p ∤ N`. -/
def zeroMedTriples (N : ℕ) (Y : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).image
    (fun x => (x.1.1, x.1.2, x.2))).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Y < (t.1 : ℝ) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N

lemma mem_oneMedTriples_iff {N : ℕ} {Z Y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ oneMedTriples N Z Y ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Z < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Y ∧ Y < (t.2.1 : ℝ) ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N := by
  unfold oneMedTriples
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hq, hr, hs, _, _, _, _, _, _, _, hprod, _, _⟩
  have h1 : t.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right t.1 hr.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h2 : t.2.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left t.2.1 hq.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h3 : t.2.2 < N :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hq.pos hr.pos)) hprod
  exact Finset.mem_image.mpr ⟨((t.1, t.2.1), t.2.2),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩,
      Finset.mem_range.mpr h3⟩, rfl⟩

lemma mem_zeroMedTriples_iff {N : ℕ} {Y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ zeroMedTriples N Y ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Y < (t.1 : ℝ) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N := by
  unfold zeroMedTriples
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hq, hr, hs, _, _, _, _, _, _, hprod, _, _⟩
  have h1 : t.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right t.1 hr.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h2 : t.2.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left t.2.1 hq.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h3 : t.2.2 < N :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hq.pos hr.pos)) hprod
  exact Finset.mem_image.mpr ⟨((t.1, t.2.1), t.2.2),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩,
      Finset.mem_range.mpr h3⟩, rfl⟩

lemma oneMedTriples_disjoint_zeroMedTriples (N : ℕ) (Z Y : ℝ) :
    Disjoint (oneMedTriples N Z Y) (zeroMedTriples N Y) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  have hle : (t.1 : ℝ) ≤ Y := (mem_oneMedTriples_iff.mp h1).2.2.2.2.2.2.2.1
  have hgt : Y < (t.1 : ℝ) := (mem_zeroMedTriples_iff.mp h2).2.2.2.2.2.2.1
  linarith

private lemma not_dvd_of_prime_dvd_sub {N p q : ℕ} (hpN : p < N) (hp : p.Prime)
    (hpnd : ¬ p ∣ N) (hq : q.Prime) (hqd : q ∣ N - p) : ¬ q ∣ N := by
  intro hqN
  have hqp : q ∣ p := by
    have hsub : N - (N - p) = p := Nat.sub_sub_self hpN.le
    rw [← hsub]
    exact Nat.dvd_sub hqN hqd
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  exact hpnd (heq ▸ hqN)

/-- Exact bijection rewriting `OrdinaryBudget.switchedTripleSum` as a sum over ordered prime
    triples `(q, r, s) ∈ oneMedTriples N Z Y` (weight `1/2`) and `zeroMedTriples N Y` (weight `1`). -/
theorem switchedTripleSum_eq_triple_sum (mode : WeightMode) (N : ℕ) {Z Y : ℝ} (hZY : Z ≤ Y) :
    switchedTripleSum mode N Z Y =
      (1 / 2 : ℝ) * ∑ t ∈ oneMedTriples N Z Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
      ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) := by
  unfold switchedTripleSum
  congr 1
  · congr 1
    symm
    refine Finset.sum_nbij (fun t => N - t.1 * t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases mem_oneMedTriples_iff.mp ht with
        ⟨hq, hr, hs, _, _, _, hZq, hqY, hYr, hrs, hprod, hp_pr, hp_nd⟩
      have hpos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
      rw [Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by lia, hp_pr, hp_nd, ?_⟩, ?_⟩
      · intro l hl hlZ hld
        have hsub : N - (N - t.1 * t.2.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := Nat.sub_sub_self hprod.le
        rw [hsub] at hld
        rcases hl.dvd_mul.mp hld with hab | hls
        · rcases hl.dvd_mul.mp hab with hlq | hlr
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq; subst heq; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr; subst heq; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hl hs).mp hls; subst heq
          have : (t.2.1 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hrs
          linarith
      · refine ⟨t.1, t.2.1, t.2.2, hq, hr, hs, hZq, hqY, hYr, hrs, Nat.sub_sub_self hprod.le⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases mem_oneMedTriples_iff.mp ht₁ with ⟨hq₁, hr₁, hs₁, _, _, _, _, hqY₁, hYr₁, hrs₁, hprod₁, _, _⟩
      rcases mem_oneMedTriples_iff.mp ht₂ with ⟨hq₂, hr₂, hs₂, _, _, _, _, hqY₂, hYr₂, hrs₂, hprod₂, _, _⟩
      have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₁ hYr₁)
      have hqr₂ : t₂.1 < t₂.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₂ hYr₂)
      have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by lia
      rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, hp_pr, hp_nd, _⟩, ⟨q, r, s, hq, hr, hs, hZq, hqY, hYr, hrs, hNp⟩⟩
      have hprod : q * r * s < N := by
        have hp_pos : 0 < p := hp_pr.pos
        lia
      have hsub : N - q * r * s = p := by lia
      have hq_nd : ¬ q ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hq (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_right q r) s)
      have hr_nd : ¬ r ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hr (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_left r q) s)
      have hs_nd : ¬ s ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hs (hNp ▸ dvd_mul_left s (q * r))
      refine ⟨(q, r, s), Finset.mem_coe.mpr (mem_oneMedTriples_iff.mpr ?_), hsub⟩
      exact ⟨hq, hr, hs, hq_nd, hr_nd, hs_nd, hZq, hqY, hYr, hrs, hprod, hsub ▸ hp_pr, hsub ▸ hp_nd⟩
  · symm
    refine Finset.sum_nbij (fun t => N - t.1 * t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases mem_zeroMedTriples_iff.mp ht with
        ⟨hq, hr, hs, _, _, _, hYq, hqr, hrs, hprod, hp_pr, hp_nd⟩
      have hpos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
      rw [Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by lia, hp_pr, hp_nd, ?_⟩, ?_⟩
      · intro l hl hlZ hld
        have hsub : N - (N - t.1 * t.2.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := Nat.sub_sub_self hprod.le
        rw [hsub] at hld
        have hqrR : (t.1 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hqr
        have hrsR : (t.2.1 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hrs
        rcases hl.dvd_mul.mp hld with hab | hls
        · rcases hl.dvd_mul.mp hab with hlq | hlr
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq; subst heq; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr; subst heq; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hl hs).mp hls; subst heq; linarith
      · refine ⟨t.1, t.2.1, t.2.2, hq, hr, hs, hYq, hqr, hrs, Nat.sub_sub_self hprod.le⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases mem_zeroMedTriples_iff.mp ht₁ with ⟨hq₁, hr₁, hs₁, _, _, _, _, hqr₁, hrs₁, hprod₁, _, _⟩
      rcases mem_zeroMedTriples_iff.mp ht₂ with ⟨hq₂, hr₂, hs₂, _, _, _, _, hqr₂, hrs₂, hprod₂, _, _⟩
      have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by lia
      rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, hp_pr, hp_nd, _⟩, ⟨q, r, s, hq, hr, hs, hYq, hqr, hrs, hNp⟩⟩
      have hprod : q * r * s < N := by
        have hp_pos : 0 < p := hp_pr.pos
        lia
      have hsub : N - q * r * s = p := by lia
      have hq_nd : ¬ q ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hq (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_right q r) s)
      have hr_nd : ¬ r ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hr (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_left r q) s)
      have hs_nd : ¬ s ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hs (hNp ▸ dvd_mul_left s (q * r))
      refine ⟨(q, r, s), Finset.mem_coe.mpr (mem_zeroMedTriples_iff.mpr ?_), hsub⟩
      exact ⟨hq, hr, hs, hq_nd, hr_nd, hs_nd, hYq, hqr, hrs, hprod, hsub ▸ hp_pr, hsub ▸ hp_nd⟩

/-- Sub-collection of `1`-medium triples whose first factor `q` lies in `(Qlo, Qhi]`. -/
def oneMedTriplesIn (N : ℕ) (Z Y Qlo Qhi : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (oneMedTriples N Z Y).filter fun t => Qlo < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Qhi

/-- Exact switched triple sum assigned to a single first-factor group `(Qlo, Qhi, incZero)`. -/
def groupTripleSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ oneMedTriplesIn N Z Y Qlo Qhi, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0

/-- Endpoint portion (`N - q * r * s ≤ z_s`) of a group's switched triple sum. -/
def groupEndpointSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then
    ∑ t ∈ (zeroMedTriples N Y).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)
  else 0

/-- Sieved portion (`zs < N - q * r * s`) of a group's switched triple sum. -/
def groupSievedSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then
    ∑ t ∈ (zeroMedTriples N Y).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)
  else 0

theorem groupTripleSum_eq_endpoint_add_sieved (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ)
    (incZero : Bool) :
    groupTripleSum mode N Z Y Qlo Qhi incZero =
      groupEndpointSum mode N Z Y Qlo Qhi zs incZero +
      groupSievedSum mode N Z Y Qlo Qhi zs incZero := by
  have hsplit : ∀ (S : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℝ),
      ∑ t ∈ S, f t =
        (∑ t ∈ S.filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs), f t) +
        (∑ t ∈ S.filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)), f t) := by
    intro S f
    have hcomp := Finset.sum_filter_add_sum_filter_not S
      (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs) f
    rw [← hcomp]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, not_le]
  unfold groupTripleSum groupEndpointSum groupSievedSum
  rw [hsplit (oneMedTriplesIn N Z Y Qlo Qhi)]
  cases incZero
  · simp; ring
  · simp only [↓reduceIte]
    rw [hsplit (zeroMedTriples N Y)]
    ring

/-- **Part 1A (`switchedTripleSum_le_sum_groups`)**:
    Whenever a list of switch groups `(qLo, qHi, incZero)` covers every `1`-medium triple
    and covers `0`-medium triples (some `g` has `incZero = true` whenever `zeroMedTriples N Y`
    is nonempty), `switchedTripleSum` is bounded by the sum of `groupTripleSum` across the groups. -/
theorem switchedTripleSum_le_sum_groups {α : Type*} (mode : WeightMode) (N : ℕ) {Z Y : ℝ}
    (hZY : Z ≤ Y) (gs : List α)
    (qLo qHi : α → ℝ) (incZero : α → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N Z Y, ∃ g ∈ gs, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N Y).Nonempty → ∃ g ∈ gs, incZero g = true) :
    switchedTripleSum mode N Z Y ≤
      (gs.map (fun g => groupTripleSum mode N Z Y (qLo g) (qHi g) (incZero g))).sum := by
  rw [switchedTripleSum_eq_triple_sum mode N hZY]
  have hterm_nn : ∀ t : ℕ × ℕ × ℕ, t.1 * t.2.1 * t.2.2 < N → (N - t.1 * t.2.1 * t.2.2).Prime →
      0 ≤ primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) := fun t _ hp =>
    primeShiftWeight_nonneg mode hp.one_lt.le (Nat.sub_le N _)
  have h1 :
      ∑ t ∈ oneMedTriples N Z Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
        (gs.map (fun g => ∑ t ∈ oneMedTriplesIn N Z Y (qLo g) (qHi g),
          primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
    have haux : ∀ (l : List α) (S : Finset (ℕ × ℕ × ℕ)),
        (∀ t ∈ S, 0 ≤ primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) →
        (∀ t ∈ S, ∃ g ∈ l, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g) →
        ∑ t ∈ S, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
          (l.map (fun g => ∑ t ∈ S.filter (fun t => qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g),
            primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
      intro l
      induction l with
      | nil =>
        intro S _ hcov
        have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
          obtain ⟨_, hg, _⟩ := hcov t ht; simp at hg
        simp [hS]
      | cons g rest ih =>
        intro S hnn hcov
        simp only [List.map_cons, List.sum_cons]
        let S1 := S.filter (fun t => qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
        let S2 := S.filter (fun t => ¬ (qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g))
        have hsplit : ∑ t ∈ S, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) =
            (∑ t ∈ S1, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) +
            (∑ t ∈ S2, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) :=
          (Finset.sum_filter_add_sum_filter_not S _ _).symm
        rw [hsplit]
        refine add_le_add le_rfl ?_
        have hS2_le := ih S2 (fun t ht => hnn t (Finset.mem_filter.mp ht).1) (fun t ht => by
          obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
          obtain ⟨g', hg', hbounds⟩ := hcov t htS
          rcases List.mem_cons.mp hg' with rfl | hg'_rest
          · exact absurd hbounds hnot
          · exact ⟨g', hg'_rest, hbounds⟩)
        refine hS2_le.trans ?_
        have hmono : ∀ l' : List α,
            (l'.map (fun g' => ∑ t ∈ S2.filter (fun t => qLo g' < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g'),
              primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum ≤
            (l'.map (fun g' => ∑ t ∈ S.filter (fun t => qLo g' < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g'),
              primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
          intro l'
          induction l' with
          | nil => simp
          | cons g' tl iht =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ iht
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t ht _ => hnn t (Finset.mem_filter.mp ht).1)
            intro t ht
            simp only [S2, Finset.mem_filter] at ht ⊢
            exact ⟨ht.1.1, ht.2⟩
        exact hmono rest
    exact haux gs (oneMedTriples N Z Y)
      (fun t ht => by
        have h := mem_oneMedTriples_iff.mp ht
        exact hterm_nn t h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1)
      hCoverOne
  have h2 :
      ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
        (gs.map (fun g => if incZero g then
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
    by_cases hne : (zeroMedTriples N Y).Nonempty
    · obtain ⟨g₀, hg₀, hinc⟩ := hCoverZero hne
      have hsum_nn : 0 ≤ ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) :=
        Finset.sum_nonneg fun t ht => by
          have h := mem_zeroMedTriples_iff.mp ht
          exact hterm_nn t h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
      have hle : ∀ l : List α, g₀ ∈ l →
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
            (l.map (fun g => if incZero g then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have htl_nn : 0 ≤ (tl.map (fun g' => if incZero g' then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
              split_ifs <;> linarith
          rcases List.mem_cons.mp hl with rfl | htl
          · simp only [hinc, ↓reduceIte]; linarith
          · have hg_nn : 0 ≤ (if incZero g then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0) := by
              split_ifs <;> linarith
            linarith [ih htl]
      exact hle gs hg₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
        simp
  have hsum_eq :
      (gs.map (fun g => groupTripleSum mode N Z Y (qLo g) (qHi g) (incZero g))).sum =
        (1 / 2 : ℝ) * (gs.map (fun g => ∑ t ∈ oneMedTriplesIn N Z Y (qLo g) (qHi g),
          primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum +
        (gs.map (fun g => if incZero g then
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
    clear hCoverOne hCoverZero h1 h2
    induction gs with
    | nil => simp
    | cons g tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold groupTripleSum
      ring
  rw [hsum_eq]
  linarith

/-- **Part 1B — Exact Endpoint Fee Bound (`groupEndpointSum_le`)**:
    For any even `N` with `a ≤ Real.log N ≤ b`, `0 < v ≤ sieveVolume N Z`, and `zs = Real.exp logZs`:
    - For `.quad`: `groupEndpointSum ≤ ((6 * b / v) * exp (2 * (logZs - a))) * (weightNormalizer .quad N * sieveVolume N Z)`.
    - For `.linear`: `groupEndpointSum ≤ ((2 * b / v) * exp (logZs - a)) * (weightNormalizer .linear N * sieveVolume N Z)`.
    Matches `verify_42p83_to_661.py` line 1720 bit-for-bit! -/
theorem groupEndpointSum_le (mode : WeightMode) {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    {Z Y Qlo Qhi logZs a b v : ℝ} (incZero : Bool)
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N Z) :
    let zs := Real.exp logZs
    let endCoeff : ℝ := match mode with
      | .quad => (6 * b / v) * Real.exp (2 * (logZs - a))
      | .linear => (2 * b / v) * Real.exp (logZs - a)
    groupEndpointSum mode N Z Y Qlo Qhi zs incZero ≤
      endCoeff * (weightNormalizer mode (N : ℝ) * sieveVolume N Z) := by
  intro zs endCoeff
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hzs_pos : 0 < zs := Real.exp_pos logZs
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hb_nn : 0 ≤ b := le_trans (Real.log_nonneg (by exact_mod_cast hN_pos)) hhi
  have hexpa_le_N : Real.exp a ≤ (N : ℝ) := by
    have := Real.exp_le_exp.mpr hlo
    rwa [Real.exp_log hNR] at this
  let Pend : Finset ℕ := (Finset.Icc 1 (Nat.floor zs)).filter (fun p => p.Prime ∧ p < N)
  let S1 : Finset (ℕ × ℕ × ℕ) :=
    (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs)
  let S0 : Finset (ℕ × ℕ × ℕ) :=
    (zeroMedTriples N Y).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs)
  -- Map `t ↦ N - q*r*s` injects `S1 ∪ S0` into `Pend`
  let φ : ℕ × ℕ × ℕ → ℕ := fun t => N - t.1 * t.2.1 * t.2.2
  have hS1_img : S1.image φ ⊆ Pend := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht1, hle⟩ := Finset.mem_filter.mp ht
    have hm := mem_oneMedTriples_iff.mp (Finset.mem_filter.mp ht1).1
    have hp_pr : (φ t).Prime := hm.2.2.2.2.2.2.2.2.2.2.2.1
    have hprod : t.1 * t.2.1 * t.2.2 < N := hm.2.2.2.2.2.2.2.2.2.2.1
    have hq_pos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos hm.1.pos hm.2.1.pos) hm.2.2.1.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, Nat.le_floor hle⟩,
      hp_pr, by dsimp [φ]; lia⟩
  have hS0_img : S0.image φ ⊆ Pend := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht0, hle⟩ := Finset.mem_filter.mp ht
    have hm := mem_zeroMedTriples_iff.mp ht0
    have hp_pr : (φ t).Prime := hm.2.2.2.2.2.2.2.2.2.2.1
    have hprod : t.1 * t.2.1 * t.2.2 < N := hm.2.2.2.2.2.2.2.2.2.1
    have hq_pos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos hm.1.pos hm.2.1.pos) hm.2.2.1.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, Nat.le_floor hle⟩,
      hp_pr, by dsimp [φ]; lia⟩
  have hS1_inj : Set.InjOn φ S1 := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hqY₁, hYr₁, hrs₁, hp1, _, _⟩
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, _, hqY₂, hYr₂, hrs₂, hp2, _, _⟩
    have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₁ hYr₁)
    have hqr₂ : t₂.1 < t₂.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₂ hYr₂)
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, e2, e3⟩
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hS0_inj : Set.InjOn φ S0 := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₁).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hqr₁, hrs₁, hp1, _, _⟩
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₂).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, _, hqr₂, hrs₂, hp2, _, _⟩
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, e2, e3⟩
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hdisj_img : Disjoint (S1.image φ) (S0.image φ) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp0 => ?_
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hp0
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hleY, hYr₁, hrs₁, hp1', _, _⟩
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₂).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, hgtY, hqr₂, hrs₂, hp2', _, _⟩
    have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hleY hYr₁)
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, _, _⟩
    rw [e1] at hleY; linarith
  have hPend_nn : ∀ p ∈ Pend, 0 ≤ primeShiftWeight mode N p := fun p hp => by
    obtain ⟨_, hpr, hpN⟩ := Finset.mem_filter.mp hp
    exact primeShiftWeight_nonneg mode hpr.one_lt.le hpN.le
  -- Bound `groupEndpointSum ≤ ∑ p ∈ Pend, primeShiftWeight mode N p`
  have hstep1 : groupEndpointSum mode N Z Y Qlo Qhi zs incZero ≤
      ∑ p ∈ Pend, primeShiftWeight mode N p := by
    unfold groupEndpointSum
    have hsum1 : ∑ t ∈ S1, primeShiftWeight mode N (φ t) =
        ∑ p ∈ S1.image φ, primeShiftWeight mode N p :=
      (Finset.sum_image (fun x hx y hy h => hS1_inj hx hy h)).symm
    have hsum0 : ∑ t ∈ S0, primeShiftWeight mode N (φ t) =
        ∑ p ∈ S0.image φ, primeShiftWeight mode N p :=
      (Finset.sum_image (fun x hx y hy h => hS0_inj hx hy h)).symm
    have hsum1_nn : 0 ≤ ∑ p ∈ S1.image φ, primeShiftWeight mode N p :=
      Finset.sum_nonneg fun p hp => hPend_nn p (hS1_img hp)
    have hsum0_nn : 0 ≤ ∑ p ∈ S0.image φ, primeShiftWeight mode N p :=
      Finset.sum_nonneg fun p hp => hPend_nn p (hS0_img hp)
    have hunion_le :
        (∑ p ∈ S1.image φ, primeShiftWeight mode N p) +
        (∑ p ∈ S0.image φ, primeShiftWeight mode N p) ≤
        ∑ p ∈ Pend, primeShiftWeight mode N p := by
      rw [← Finset.sum_union hdisj_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS1_img hS0_img)
        (fun p hp _ => hPend_nn p hp)
    change (1 / 2 : ℝ) * ∑ t ∈ S1, primeShiftWeight mode N (φ t) +
        (if incZero then ∑ t ∈ S0, primeShiftWeight mode N (φ t) else 0) ≤ _
    rw [hsum1, hsum0]
    cases incZero
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
    · simp only [↓reduceIte]
      linarith
  -- Bound cardinality `(Pend.card : ℝ) ≤ zs`
  have hcard_le : (Pend.card : ℝ) ≤ zs := by
    have hsub : Pend ⊆ Finset.Icc 1 (Nat.floor zs) := Finset.filter_subset _ _
    have hc : Pend.card ≤ Nat.floor zs := by
      have := Finset.card_le_card hsub
      simpa using this
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hzs_pos.le)
  -- Pointwise bound on `primeShiftWeight mode N p` for `p ∈ Pend`
  cases mode with
  | quad =>
    have hpt : ∀ p ∈ Pend, primeShiftWeight .quad N p ≤ b * (zs / (N : ℝ)) := by
      intro p hp
      obtain ⟨hIcc, hpr, hpN⟩ := Finset.mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
      have hp_le_zs : (p : ℝ) ≤ zs :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hzs_pos.le)
      have hlog_le : Real.log (p : ℝ) ≤ b :=
        (Real.log_le_log (by linarith) (by exact_mod_cast hpN.le)).trans hhi
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hw_le : modeWeight .quad ((p : ℝ) / (N : ℝ)) ≤ zs / (N : ℝ) := by
        dsimp [modeWeight]
        have hdiv_nn : 0 ≤ (p : ℝ) / (N : ℝ) := div_nonneg (by linarith) hNR.le
        have h1 : (p : ℝ) / (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) ≤ (p : ℝ) / (N : ℝ) := by
          nlinarith
        exact h1.trans (div_le_div_of_nonneg_right hp_le_zs hNR.le)
      unfold primeShiftWeight
      exact mul_le_mul hlog_le hw_le
        (modeWeight_nonneg .quad (div_nonneg (by linarith) hNR.le)
          ((div_le_one hNR).mpr (by exact_mod_cast hpN.le)))
        hb_nn
    have hsum_le : ∑ p ∈ Pend, primeShiftWeight .quad N p ≤ b * zs ^ 2 / (N : ℝ) := by
      calc ∑ p ∈ Pend, primeShiftWeight .quad N p
          ≤ ∑ _p ∈ Pend, (b * (zs / (N : ℝ))) := Finset.sum_le_sum hpt
        _ = (Pend.card : ℝ) * (b * (zs / (N : ℝ))) := by simp
        _ ≤ zs * (b * (zs / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = b * zs ^ 2 / (N : ℝ) := by ring
    refine hstep1.trans (hsum_le.trans ?_)
    dsimp [endCoeff, weightNormalizer]
    have hsq_exp : Real.exp (2 * (logZs - a)) = zs ^ 2 / Real.exp a ^ 2 := by
      rw [mul_sub, Real.exp_sub,
        show (2 : ℝ) * logZs = ((2 : ℕ) : ℝ) * logZs by norm_num,
        show (2 : ℝ) * a = ((2 : ℕ) : ℝ) * a by norm_num,
        Real.exp_nat_mul, Real.exp_nat_mul]
    rw [hsq_exp]
    have h1 : 1 / (N : ℝ) ≤ (N : ℝ) / Real.exp a ^ 2 := by
      rw [div_le_div_iff₀ hNR (pow_pos (Real.exp_pos a) 2)]
      nlinarith [hexpa_le_N, Real.exp_pos a]
    have h2 : (1 : ℝ) ≤ sieveVolume N Z / v := (one_le_div hv_pos).mpr hv
    have hrew : ((6 * b / v) * (zs ^ 2 / Real.exp a ^ 2)) * ((N : ℝ) / 6 * sieveVolume N Z) =
        (b * zs ^ 2) * ((N : ℝ) / Real.exp a ^ 2) * (sieveVolume N Z / v) := by
      field_simp [hv_pos.ne', (Real.exp_pos a).ne']
    rw [hrew]
    calc b * zs ^ 2 / (N : ℝ)
        = (b * zs ^ 2) * (1 / (N : ℝ)) * 1 := by ring
      _ ≤ (b * zs ^ 2) * ((N : ℝ) / Real.exp a ^ 2) * (sieveVolume N Z / v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one (by positivity)
  | linear =>
    have hpt : ∀ p ∈ Pend, primeShiftWeight .linear N p ≤ b := by
      intro p hp
      obtain ⟨_, hpr, hpN⟩ := Finset.mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
      have hlog_le : Real.log (p : ℝ) ≤ b :=
        (Real.log_le_log (by linarith) (by exact_mod_cast hpN.le)).trans hhi
      have hw_le : modeWeight .linear ((p : ℝ) / (N : ℝ)) ≤ 1 := by
        dsimp [modeWeight]; linarith [div_nonneg (show (0 : ℝ) ≤ (p : ℝ) by linarith) hNR.le]
      unfold primeShiftWeight
      exact (mul_le_mul hlog_le hw_le
        (modeWeight_nonneg .linear (div_nonneg (by linarith) hNR.le)
          ((div_le_one hNR).mpr (by exact_mod_cast hpN.le)))
        hb_nn).trans_eq (mul_one b)
    have hsum_le : ∑ p ∈ Pend, primeShiftWeight .linear N p ≤ b * zs := by
      calc ∑ p ∈ Pend, primeShiftWeight .linear N p
          ≤ ∑ _p ∈ Pend, b := Finset.sum_le_sum hpt
        _ = (Pend.card : ℝ) * b := by simp
        _ ≤ zs * b := mul_le_mul_of_nonneg_right hcard_le hb_nn
        _ = b * zs := mul_comm _ _
    refine hstep1.trans (hsum_le.trans ?_)
    dsimp [endCoeff, weightNormalizer]
    rw [Real.exp_sub]
    have h1 : (1 : ℝ) ≤ (N : ℝ) / Real.exp a := (one_le_div (Real.exp_pos a)).mpr hexpa_le_N
    have h2 : (1 : ℝ) ≤ sieveVolume N Z / v := (one_le_div hv_pos).mpr hv
    have hrew : ((2 * b / v) * (zs / Real.exp a)) * ((N : ℝ) / 2 * sieveVolume N Z) =
        (b * zs) * ((N : ℝ) / Real.exp a) * (sieveVolume N Z / v) := by
      field_simp [hv_pos.ne', (Real.exp_pos a).ne']
    rw [hrew]
    calc b * zs
        = (b * zs) * 1 * 1 := by ring
      _ ≤ (b * zs) * ((N : ℝ) / Real.exp a) * (sieveVolume N Z / v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one (by positivity)

/-! ### Part 1C: Exact Majorant-to-Mellin-Kernel Bridges & `swNorm` Monotonicity -/

/-- Exact real-part identity linking `ComplementaryWindows.quadMajorant` to
    `MellinSpectral.quadMajorantKernelC` on `(0, 1]`. -/
theorem quadMajorant_eq_L_mul_re_kernel (J : ℕ) {L x : ℝ} (hL : 0 < L) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    quadMajorant J L x = L * (quadMajorantKernelC J L x).re := by
  have hx_mem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hcpow_nat : ∀ k : ℕ, ((x : ℂ) ^ ((k : ℕ) : ℂ)) = ((x ^ k : ℝ) : ℂ) := fun k => by
    rw [Complex.cpow_natCast, Complex.ofReal_pow]
  have hker_eq :
      quadMajorantKernelC J L x =
        (((x * (1 - x) - (1 / L) * ∑ j ∈ Finset.Icc 1 J,
            (1 / (j : ℝ)) * (x ^ (j + 1) - x ^ (j + 2)) : ℝ) : ℂ)) := by
    unfold quadMajorantKernelC
    rw [quadKernelC_eq_of_pos hx0]
    simp only [hx1, ↓reduceIte, Set.indicator_of_mem hx_mem]
    have hsum_cast :
        ∑ j ∈ Finset.Icc 1 J,
          (1 / (j : ℂ)) * ((x : ℂ) ^ ((j + 1 : ℕ) : ℂ) - (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) =
        ((∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * (x ^ (j + 1) - x ^ (j + 2)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℂ)) by push_cast; rfl,
          show ((j : ℂ) + 2) = (((j + 2 : ℕ) : ℂ)) by push_cast; rfl,
          hcpow_nat (j + 1), hcpow_nat (j + 2)]
      push_cast; ring
    rw [hsum_cast]
    push_cast; ring
  rw [hker_eq, Complex.ofReal_re]
  unfold quadMajorant
  have hterm : ∑ j ∈ Finset.Icc 1 J, 1 / (j : ℝ) * (x ^ (j + 1) - x ^ (j + 2)) =
      x * (1 - x) * ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_succ]; ring
  rw [hterm]
  field_simp [hL.ne']

/-- Pointwise dominance of `ComplementaryWindows.linearMajorant` by a nonnegative linear combination
    of scaled `MellinSpectral.logSmoothLinearKernelC` kernels. -/
theorem linearMajorant_le_sum_re_logSmooth (K : ℕ) {N m L Δ : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hΔ : 0 < Δ) (hL : 0 < L) (hK : (K : ℝ) * Real.log 2 ≤ L) :
    linearMajorant K L (m / N) ≤
      L * ∑ i ∈ Finset.range (K + 1),
        linearProfileCoeff K L i * linearProfileScale i *
          (logSmoothLinearKernelC Δ (m / (linearProfileScale i * N))).re := by
  unfold linearMajorant
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hL.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (linearProfileCoeff_nonneg hL hK i)
  have hci_pos : 0 < linearProfileScale i := linearProfileScale_pos i
  set u : ℝ := m / (linearProfileScale i * N)
  have hu_pos : 0 < u := div_pos hm (mul_pos hci_pos hN)
  have hu_re : (logSmoothLinearKernelC Δ u).re =
      if u ≤ 1 then u else if u ≤ Real.exp Δ then u * (1 - Real.log u / Δ) else 0 := by
    unfold logSmoothLinearKernelC
    simp only [hu_pos, ↓reduceIte]
    split_ifs <;> simp
  rw [hu_re]
  by_cases hle : m / N ≤ linearProfileScale i
  · have hu1 : u ≤ 1 := by
      dsimp [u]
      rw [div_le_one (mul_pos hci_pos hN)]
      exact (div_le_iff₀ hN).mp hle
    simp only [hle, hu1, ↓reduceIte]
    dsimp [u]
    field_simp [hci_pos.ne', hN.ne']
    exact le_rfl
  · have hu1 : ¬ u ≤ 1 := by
      intro h1
      apply hle
      rw [div_le_iff₀ hN]
      exact (div_le_one (mul_pos hci_pos hN)).mp h1
    simp only [hle, hu1, ↓reduceIte]
    split_ifs with hu2
    · have hlog_le : Real.log u ≤ Δ := by
        have := Real.log_le_log hu_pos hu2
        rwa [Real.log_exp] at this
      have hdiv_le : Real.log u / Δ ≤ 1 := (div_le_one hΔ).mpr hlog_le
      exact mul_nonneg hci_pos.le (mul_nonneg hu_pos.le (by linarith))
    · simp

/-- Direct `primeShiftWeight` upper bound via `MellinSpectral.quadMajorantKernelC` for `.quad`. -/
theorem primeShiftWeight_le_quad_kernel (J : ℕ) {N m : ℕ}
    (hm_pos : 0 < m) (hmN : m < N) (hN2 : 2 ≤ N) :
    primeShiftWeight .quad N (N - m) ≤
      Real.log (N : ℝ) * (quadMajorantKernelC J (Real.log (N : ℝ)) ((m : ℝ) / (N : ℝ))).re := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  unfold primeShiftWeight
  rw [hcast]
  change Real.log ((N : ℝ) - (m : ℝ)) * quadWeight (((N : ℝ) - (m : ℝ)) / (N : ℝ)) ≤ _
  have hmaj := quadMajorant_bounds_log_mul_weight J hmR hmNR
  rw [quadMajorant_eq_L_mul_re_kernel J hL_pos (div_pos hmR hNR) ((div_le_one hNR).mpr hmNR.le)] at hmaj
  exact hmaj

/-- Direct `primeShiftWeight` upper bound via `MellinSpectral.logSmoothLinearKernelC` for `.linear`. -/
theorem primeShiftWeight_le_linear_kernel (K : ℕ) {N m : ℕ} {Δ : ℝ}
    (hm_pos : 0 < m) (hmN : m < N) (hN2 : 2 ≤ N) (hΔ : 0 < Δ)
    (hK : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    primeShiftWeight .linear N (N - m) ≤
      Real.log (N : ℝ) * ∑ i ∈ Finset.range (K + 1),
        linearProfileCoeff K (Real.log (N : ℝ)) i * linearProfileScale i *
          (logSmoothLinearKernelC Δ ((m : ℝ) / (linearProfileScale i * (N : ℝ)))).re := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  unfold primeShiftWeight
  rw [hcast]
  change Real.log ((N : ℝ) - (m : ℝ)) * linearWeight (((N : ℝ) - (m : ℝ)) / (N : ℝ)) ≤ _
  exact (linearMajorant_bounds_log_mul_weight K hmR hmNR le_rfl hL_pos).trans
    (linearMajorant_le_sum_re_logSmooth K hmR hNR hΔ hL_pos hK)

/-- `L ↦ L * exp (-L / 2)` is antitone on `[2, ∞)`. Used to upper-bound `log N / √N ≤ a * exp(-a/2)`
    matching `swNormSci` in `export_lean_certs.py`! -/
theorem log_mul_exp_neg_half_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-y / 2) ≤ x * Real.exp (-x / 2) := by
  have hdiff : 0 ≤ (y - x) / 2 := by linarith
  have hexp := Real.add_one_le_exp ((y - x) / 2)
  have hmul : y ≤ x * Real.exp ((y - x) / 2) := by
    calc y = x + (y - x) := by ring
      _ ≤ x + x * ((y - x) / 2) := by nlinarith
      _ = x * ((y - x) / 2 + 1) := by ring
      _ ≤ x * Real.exp ((y - x) / 2) := mul_le_mul_of_nonneg_left hexp (by linarith)
  have hpos := Real.exp_pos (-y / 2)
  calc y * Real.exp (-y / 2)
      ≤ (x * Real.exp ((y - x) / 2)) * Real.exp (-y / 2) :=
        mul_le_mul_of_nonneg_right hmul hpos.le
    _ = x * (Real.exp ((y - x) / 2) * Real.exp (-y / 2)) := by ring
    _ = x * Real.exp ((y - x) / 2 + -y / 2) := by rw [Real.exp_add]
    _ = x * Real.exp (-x / 2) := by ring_nf

/-- Monotonicity of `MellinSpectral.betaLogMellinBound L J` in `L` for `J ≤ 4` and `harmonicSum J ≤ L₁ ≤ L₂`. -/
theorem betaLogMellinBound_mono_L {J : ℕ} (hJ : J ≤ 4) {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hHL : harmonicSum J ≤ L₁) (hL : L₁ ≤ L₂) :
    betaLogMellinBound L₁ J ≤ betaLogMellinBound L₂ J := by
  unfold betaLogMellinBound
  simp only [hJ, ↓reduceIte]
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  set C : ℝ := ∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  have hH_nn : 0 ≤ harmonicSum J := by
    unfold harmonicSum; exact Finset.sum_nonneg fun j _ => by positivity
  -- Need `(1 - H/(2 L₂)) / L₂ ≤ (1 - H/(2 L₁)) / L₁`
  have hkey : (1 - harmonicSum J / (2 * L₂)) / L₂ ≤ (1 - harmonicSum J / (2 * L₁)) / L₁ := by
    have hrew1 : (1 - harmonicSum J / (2 * L₁)) / L₁ = 1 / L₁ - harmonicSum J / (2 * L₁ ^ 2) := by
      field_simp [hL₁.ne']
    have hrew2 : (1 - harmonicSum J / (2 * L₂)) / L₂ = 1 / L₂ - harmonicSum J / (2 * L₂ ^ 2) := by
      field_simp [hL₂.ne']
    rw [hrew1, hrew2]
    have hdiff :
        (1 / L₁ - harmonicSum J / (2 * L₁ ^ 2)) - (1 / L₂ - harmonicSum J / (2 * L₂ ^ 2)) =
        (L₂ - L₁) / (2 * L₁ ^ 2 * L₂ ^ 2) * (2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂)) := by
      field_simp [hL₁.ne', hL₂.ne']
      ring
    have hpos_fac : 0 ≤ 2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂) := by
      nlinarith
    have hnn : 0 ≤ (L₂ - L₁) / (2 * L₁ ^ 2 * L₂ ^ 2) * (2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂)) :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) hpos_fac
    linarith
  have hmul := mul_le_mul_of_nonneg_right hkey hC_nn
  have h1 : (1 - harmonicSum J / (2 * L₂)) * C / L₂ = (1 - harmonicSum J / (2 * L₂)) / L₂ * C := by ring
  have h2 : (1 - harmonicSum J / (2 * L₁)) * C / L₁ = (1 - harmonicSum J / (2 * L₁)) / L₁ * C := by ring
  linarith

/-- Monotonicity of the linear Mellin profile scale `∑_{i=0}^K c_i * coeff_i(L)` in `L` and
    under replacing `Real.log 2` by any lower bound `l2Lo ≤ Real.log 2`. -/
theorem linearMellinScale_le_of_bounds (K : ℕ) {L₁ L₂ l2Lo : ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (_hl2_nn : 0 ≤ l2Lo) (hl2 : l2Lo ≤ Real.log 2) :
    ∑ i ∈ Finset.range (K + 1), linearProfileCoeff K L₁ i * linearProfileScale i ≤
      (1 - (K : ℝ) * (l2Lo / L₂)) * 1 +
        ∑ i ∈ Finset.Icc 1 K, (l2Lo / L₂) * (1 - (1 / 2 : ℝ) ^ i) := by
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  have hrew : ∀ (α : ℝ),
      (1 - (K : ℝ) * α) * 1 + ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i) =
        1 - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
    intro α
    have hsum1 : ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i) =
        (K : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
      have hcard : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by simp
      calc ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i)
          = ∑ i ∈ Finset.Icc 1 K, (α - α * (1 / 2 : ℝ) ^ i) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ _i ∈ Finset.Icc 1 K, α) - ∑ i ∈ Finset.Icc 1 K, α * (1 / 2 : ℝ) ^ i :=
            Finset.sum_sub_distrib _ _
        _ = (K : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    linarith
  have hlhs_eq :
      ∑ i ∈ Finset.range (K + 1), linearProfileCoeff K L₁ i * linearProfileScale i =
        (1 - (K : ℝ) * (Real.log 2 / L₁)) * 1 +
          ∑ i ∈ Finset.Icc 1 K, (Real.log 2 / L₁) * (1 - (1 / 2 : ℝ) ^ i) := by
    rw [Finset.sum_range_succ']
    have h0 : linearProfileCoeff K L₁ 0 * linearProfileScale 0 = (1 - (K : ℝ) * (Real.log 2 / L₁)) * 1 := by
      simp [linearProfileCoeff, linearProfileScale]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
    · intro i₁ _ i₂ _ h; lia
    · intro j hj
      obtain ⟨h1, hK⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
    · intro i _
      simp [linearProfileCoeff, linearProfileScale]
  rw [hlhs_eq, hrew (Real.log 2 / L₁), hrew (l2Lo / L₂)]
  have hgeom_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hdiv : l2Lo / L₂ ≤ Real.log 2 / L₁ := by
    calc l2Lo / L₂ ≤ Real.log 2 / L₂ := div_le_div_of_nonneg_right hl2 hL₂.le
      _ ≤ Real.log 2 / L₁ := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hL₁ hL
  linarith [mul_le_mul_of_nonneg_right hdiv hgeom_nn]

/-! ## Section 2: Sieve-Volume Ratio, Rosser Upper Sieve & Primitive-Conductor Regrouping -/

/-- Exact factorization of `sieveVolume N zs` over `Z ≤ zs` into `sieveVolume N Z` times the
    local survival product over primes in `(Z, zs]` not dividing `N`. -/
theorem sieveVolume_eq_mul_mid {N : ℕ} {Z zs : ℝ} (hZ0 : 0 ≤ Z) (hZzs : Z ≤ zs) :
    sieveVolume N zs =
      sieveVolume N Z *
        ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ)),
          (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  unfold sieveVolume
  have hfl : Nat.floor Z ≤ Nat.floor zs := Nat.floor_mono hZzs
  have hdisj : Disjoint
      ((Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
      ((Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ))) := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hp1 : p ≤ Nat.floor Z := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)
    have hp2 : Z < (p : ℝ) := (Finset.mem_filter.mp h2).2.2.2
    have hle : (p : ℝ) ≤ Z := (Nat.cast_le.mpr hp1).trans (Nat.floor_le hZ0)
    linarith
  have hunion :
      (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
      (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) ∪
      (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hpr, hnd⟩
      by_cases hle : (p : ℝ) ≤ Z
      · left; exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hle), hpr, hnd⟩
      · right; exact ⟨hlt, hpr, hnd, not_le.mp hle⟩
    · rintro (⟨hlt, hpr, hnd⟩ | ⟨hlt, hpr, hnd, _⟩)
      · exact ⟨by lia, hpr, hnd⟩
      · exact ⟨hlt, hpr, hnd⟩
  rw [hunion, Finset.prod_union hdisj]

/-- Exact split of `sieveVolume N zs / sieveVolume N Z` into the all-odd-prime survival product on
    `(Z, zs]` times the `missing_factor` compensation `∏_{p ∈ (Z, zs], p ∣ N} (p - 1) / (p - 2)`. -/
theorem sieveVolume_ratio_split {N : ℕ} (heven : Even N) {Z zs : ℝ} (hZ2 : 2 ≤ Z) (hZzs : Z ≤ zs) :
    sieveVolume N zs / sieveVolume N Z =
      (∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
        (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  rw [sieveVolume_eq_mul_mid (by linarith) hZzs, mul_div_cancel_left₀ _ hVN_pos.ne']
  set S_all := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ))
  set S_nd := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ))
  set S_d := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hdisj : Disjoint S_nd S_d := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.2.1
  have hunion : S_all = S_nd ∪ S_d := by
    ext p
    simp only [S_all, S_nd, S_d, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hpr, hp3, hZp⟩
      by_cases hd : p ∣ N
      · exact Or.inr ⟨hlt, hpr, hp3, hd, hZp⟩
      · exact Or.inl ⟨hlt, hpr, hd, hZp⟩
    · rintro (⟨hlt, hpr, _, hZp⟩ | ⟨hlt, hpr, hp3, _, hZp⟩)
      · have hp3 : 3 ≤ p := by
          have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hZ2 hZp
          have : 2 < p := by exact_mod_cast this
          lia
        exact ⟨hlt, hpr, hp3, hZp⟩
      · exact ⟨hlt, hpr, hp3, hZp⟩
  rw [hunion, Finset.prod_union hdisj, mul_assoc]
  have hcancel :
      (∏ p ∈ S_d, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_d, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hcancel, mul_one]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Analytic `missing_factor` upper bound matching `verify_42p83_to_661.py` lines 1104–1106:
    for `Z = exp zlog > 2` and `N ≥ 1` with `Real.log N ≤ b`,
    `∏_{p ∈ (Z, zs], p prime, p ∣ N} (p - 1)/(p - 2) ≤ exp ((b / zlog) * exp(-zlog) / (1 - 2 * exp(-zlog)))`. -/
theorem missing_factor_analytic_bound {N : ℕ} (hN_pos : 0 < N) {zlog zs b : ℝ}
    (hzlog : Real.log 2 < zlog) (hlogN : Real.log (N : ℝ) ≤ b) :
    let Z := Real.exp zlog
    ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
    Real.exp ((b / zlog) * (Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)))) := by
  intro Z
  set S := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hzlog_pos : 0 < zlog := lt_trans (Real.log_pos one_lt_two) hzlog
  have hZ_gt2 : (2 : ℝ) < Z := by
    dsimp [Z]; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr hzlog
  have h2sz : 2 * Real.exp (-zlog) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos zlog)]
    exact hZ_gt2
  have hZ_sub2_pos : 0 < Z - 2 := by linarith
  -- Bound cardinality `(S.card : ℝ) ≤ b / zlog` since `∏_{p ∈ S} p ∣ N` and every `p ∈ S` has `Z < p`.
  have hprod_dvd : (∏ p ∈ S, p) ∣ N := by
    have hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q := fun p hp q hq hne =>
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hne
    have haux : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p) ∣ N := by
      intro T hTS
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        rw [Finset.prod_insert hpT]
        have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
        have hT_sub : T ⊆ S := fun q hq => hTS (Finset.mem_insert_of_mem hq)
        have hcop_p : Nat.Coprime p (∏ q ∈ T, q) :=
          Nat.Coprime.prod_right fun q hq => hcop p hpS q (hT_sub hq) (fun heq => hpT (heq ▸ hq))
        exact hcop_p.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.2.1 (ih hT_sub)
    exact haux S (Finset.Subset.refl S)
  have hprod_le_N : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
  have hZ_pow_le : Z ^ S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const (s := S) (b := Z)]
    gcongr with p hp
    exact (Finset.mem_filter.mp hp).2.2.2.2.le
  have hcard_le : (S.card : ℝ) ≤ b / zlog := by
    rw [le_div_iff₀ hzlog_pos]
    have hlog := Real.log_le_log (pow_pos (Real.exp_pos zlog) S.card) (hZ_pow_le.trans hprod_le_N)
    rw [Real.log_pow, Real.log_exp] at hlog
    linarith
  -- Pointwise bound `(p - 1) / (p - 2) = 1 + 1 / (p - 2) ≤ exp (1 / (Z - 2))`
  have hfac_eq : 1 / (Z - 2) = Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)) := by
    dsimp [Z]
    rw [Real.exp_neg]
    have hexp_ne : Real.exp zlog ≠ 0 := (Real.exp_pos zlog).ne'
    have hden_ne : 1 - 2 * (Real.exp zlog)⁻¹ ≠ 0 := by
      have := h2sz; rw [Real.exp_neg] at this; linarith
    field_simp [hexp_ne, hZ_sub2_pos.ne', hden_ne]
  have hpt : ∀ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (1 / (Z - 2)) := by
    intro p hp
    have hZp : Z < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2.2
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    have hrew : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
      field_simp [hp2_pos.ne']; ring
    rw [hrew]
    have hinv : 1 / ((p : ℝ) - 2) ≤ 1 / (Z - 2) := one_div_le_one_div_of_le hZ_sub2_pos (by linarith)
    linarith [Real.add_one_le_exp (1 / (Z - 2))]
  calc ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ S, Real.exp (1 / (Z - 2)) :=
        prod_le_prod_real S
          (fun p hp => by
            have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            exact div_nonneg (by linarith) (by linarith))
          (fun p hp => hpt p hp)
    _ = Real.exp ((S.card : ℝ) * (1 / (Z - 2))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((b / zlog) * (1 / (Z - 2))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    _ = Real.exp ((b / zlog) * (Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)))) := by rw [hfac_eq]

/-! ### Part 2B: Subset-Indexed Rosser Weights & Upper Sieve Inequality -/

/-- Exact signed Rosser divisor weight `λ^±(D)` indexed by subsets `D ⊆ (primes.map Prod.fst).toFinset`. -/
def rosserSubsetWeight : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → ℝ
  | _, _, [], D => if D = ∅ then 1 else 0
  | false, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap ∧ 3 * cost < cap then
        -rosserSubsetWeight true (cap - cost) rest (D.erase p)
      else 0
    else
      rosserSubsetWeight false cap rest D
  | true, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap then
        -rosserSubsetWeight false (cap - cost) rest (D.erase p)
      else 0
    else
      rosserSubsetWeight true cap rest D

/-- Exact identity expressing `OrdinaryBudget.rosserDivisorSum` as a finite sum over `E.powerset`
    weighted by `rosserSubsetWeight`. -/
theorem rosserDivisorSum_eq_sum_powerset (f : ℕ → ℝ) (side : Bool) (cap : ℕ)
    (primes : List (ℕ × ℕ)) (hnodup : (primes.map Prod.fst).Nodup) :
    rosserDivisorSum f side cap primes =
      ∑ D ∈ (primes.map Prod.fst).toFinset.powerset,
        rosserSubsetWeight side cap primes D * f (∏ p ∈ D, p) := by
  induction primes generalizing f side cap with
  | nil =>
    simp [rosserDivisorSum, rosserSubsetWeight]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_not_mem, hnodup_rest⟩ := hnodup
    set E := (rest.map Prod.fst).toFinset
    have hpE : p ∉ E := by simpa [E] using hp_not_mem
    have htoFin : (((p, cost) :: rest).map Prod.fst).toFinset = insert p E := by
      simp [E]
    rw [htoFin, Finset.powerset_insert]
    have hdisj : Disjoint E.powerset (E.powerset.image (insert p)) := by
      refine Finset.disjoint_left.mpr fun D h1 h2 => ?_
      obtain ⟨D', _, rfl⟩ := Finset.mem_image.mp h2
      exact hpE ((Finset.mem_powerset.mp h1) (Finset.mem_insert_self p D'))
    have hinj : Set.InjOn (insert p) (E.powerset : Set (Finset ℕ)) := by
      intro D₁ h₁ D₂ h₂ heq
      have h1 : p ∉ D₁ := fun h => hpE ((Finset.mem_powerset.mp (Finset.mem_coe.mp h₁)) h)
      have h2 : p ∉ D₂ := fun h => hpE ((Finset.mem_powerset.mp (Finset.mem_coe.mp h₂)) h)
      have := congrArg (fun s : Finset ℕ => s.erase p) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
    have h1 : ∀ D ∈ E.powerset, p ∉ D := fun D hD h => hpE ((Finset.mem_powerset.mp hD) h)
    have h2 : ∀ D ∈ E.powerset, (insert p D).erase p = D := fun D hD =>
      Finset.erase_insert (h1 D hD)
    have hprod_ins : ∀ D ∈ E.powerset, (∏ q ∈ insert p D, q) = p * (∏ q ∈ D, q) := fun D hD =>
      Finset.prod_insert (h1 D hD)
    cases side with
    | false =>
      simp only [rosserDivisorSum]
      have hpart1 :
          ∑ D ∈ E.powerset, rosserSubsetWeight false cap ((p, cost) :: rest) D * f (∏ q ∈ D, q) =
          rosserDivisorSum f false cap rest := by
        rw [ih f false cap hnodup_rest]
        refine Finset.sum_congr rfl fun D hD => ?_
        simp only [rosserSubsetWeight, h1 D hD, ↓reduceIte]
      have hpart2 :
          ∑ D ∈ E.powerset,
            rosserSubsetWeight false cap ((p, cost) :: rest) (insert p D) * f (∏ q ∈ insert p D, q) =
          -(if cost ≤ cap ∧ 3 * cost < cap then
              rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest else 0) := by
        split_ifs with hcond
        · rw [ih (fun d => f (p * d)) true (cap - cost) hnodup_rest, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, and_self, ↓reduceIte,
            h2 D hD, hprod_ins D hD]
          ring
        · simp only [neg_zero]
          refine Finset.sum_eq_zero fun D _ => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte, zero_mul]
      rw [hpart1, hpart2]; ring
    | true =>
      simp only [rosserDivisorSum]
      have hpart1 :
          ∑ D ∈ E.powerset, rosserSubsetWeight true cap ((p, cost) :: rest) D * f (∏ q ∈ D, q) =
          rosserDivisorSum f true cap rest := by
        rw [ih f true cap hnodup_rest]
        refine Finset.sum_congr rfl fun D hD => ?_
        simp only [rosserSubsetWeight, h1 D hD, ↓reduceIte]
      have hpart2 :
          ∑ D ∈ E.powerset,
            rosserSubsetWeight true cap ((p, cost) :: rest) (insert p D) * f (∏ q ∈ insert p D, q) =
          -(if cost ≤ cap then
              rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest else 0) := by
        split_ifs with hcond
        · rw [ih (fun d => f (p * d)) false (cap - cost) hnodup_rest, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte,
            h2 D hD, hprod_ins D hD]
          ring
        · simp only [neg_zero]
          refine Finset.sum_eq_zero fun D _ => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte, zero_mul]
      rw [hpart1, hpart2]; ring

/-- **Upper-Sieve Rosser Majorization (`rosser_upper_indicator_le`)**:
    For any prime `p = N - m` with `zs < p` and any cost-sorted list `primesNq` of distinct primes
    `≤ zs`, the subset-indexed Rosser upper sieve evaluates to at least `1`. -/
theorem rosser_upper_indicator_le {N m cap : ℕ} {zs : ℝ}
    (hp : (N - m).Prime) (hp_gt : zs < ((N - m : ℕ) : ℝ))
    {primesNq : List (ℕ × ℕ)} (hsorted : SortedCosts primesNq)
    (hpr : ∀ q ∈ primesNq, q.1.Prime) (hnodup : (primesNq.map Prod.fst).Nodup)
    (hle : ∀ q ∈ primesNq, (q.1 : ℝ) ≤ zs) :
    (1 : ℝ) ≤ ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
      rosserSubsetWeight false cap primesNq D *
        (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) := by
  rw [← rosserDivisorSum_eq_sum_powerset (fun d => if d ∣ N - m then (1 : ℝ) else 0) false cap primesNq hnodup]
  have hS_empty : ∀ q ∈ primesNq, q.1 ∈ (∅ : Finset ℕ) ↔ q.1 ∣ N - m := by
    intro q hq
    simp only [Finset.notMem_empty, false_iff]
    intro hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq (hpr q hq) hp).mp hdvd
    have h1 := hle q hq
    rw [heq] at h1
    linarith
  have heval := rosserDivisorSum_eval_eq_rosserWeight primesNq hpr hnodup (N - m) ∅ hS_empty
    false cap 1 (one_dvd _) (fun _ _ => Nat.coprime_one_right _)
  simp only [one_mul] at heval
  rw [heval]
  have hsand := (rosser_sandwich primesNq hsorted ∅).1 cap
  have hind : unsievedIndicator primesNq ∅ = 1 := by simp [unsievedIndicator]
  rw [hind] at hsand
  exact_mod_cast hsand

/-- Exact principal-term evaluation for the subset-indexed Rosser upper sieve on `primesNq`,
    directly linking to `RosserBinDP.rosserExpectedGap` and `sieveVolume`. -/
theorem rosser_principal_sum_le {N q cap : ℕ} {zs : ℝ} (heven : Even N)
    (hq_prime : q.Prime) (hq_nd : ¬ q ∣ N) (hq3 : 3 ≤ q)
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hpr : ∀ l ∈ allPrimes, l.1.Prime ∧ 3 ≤ l.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ zs ↔ r ∈ allPrimes.map Prod.fst))
    (_hcap : maxPrimeCost allPrimes ≤ cap) :
    let primesNq := allPrimes.filter (fun l => decide (¬ l.1 ∣ N ∧ l.1 ≠ q))
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
      rosserSubsetWeight false cap primesNq D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) ≤
      (sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1)) *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
  intro primesNq gAll
  have hsub : primesNq.Sublist allPrimes := List.filter_sublist
  have hnodupNq : (primesNq.map Prod.fst).Nodup := hnodup.sublist (hsub.map Prod.fst)
  have hprNq : ∀ l ∈ primesNq, l.1.Prime ∧ 3 ≤ l.1 := fun l hl => hpr l (List.mem_of_mem_filter hl)
  have hf_eq :
      ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
        rosserSubsetWeight false cap primesNq D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) =
      rosserDivisorSum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) false cap primesNq := by
    rw [rosserDivisorSum_eq_sum_powerset _ false cap primesNq hnodupNq]
    refine Finset.sum_congr rfl fun D _ => by ring
  rw [hf_eq]
  have hmult :
      rosserDivisorSum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) false cap primesNq =
      (∏ l ∈ primesNq.map Prod.fst |>.toFinset, (1 - gAll l)) *
        (1 + (rosserExpectedGap gAll primesNq).1 cap) := by
    have hprod_eq : (primesNq.map fun q => 1 - gAll q.1).prod =
        ∏ l ∈ (primesNq.map Prod.fst).toFinset, (1 - gAll l) := by
      have h1 : (primesNq.map fun q => 1 - gAll q.1) = (primesNq.map Prod.fst).map (fun l => 1 - gAll l) := by
        rw [List.map_map]; rfl
      rw [h1, ← List.prod_toFinset _ hnodupNq]
    rw [← hprod_eq]
    have hrec := rosserDivisorSum_mult_eq_expectedGap gAll primesNq
      (sortedCosts_filter hsorted).1
      (fun l hl => (hprNq l hl).1) hnodupNq
      (fun l hl => by
        have h3 : (3 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (hprNq l hl).2
        dsimp [gAll]
        exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩)
      (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) 1
      (fun _ _ => Nat.coprime_one_right _)
      (fun l hl d hcop => by
        rw [Nat.totient_mul hcop, Nat.totient_prime (hprNq l hl).1]
        push_cast
        have h1 : 1 ≤ l.1 := (hprNq l hl).1.one_lt.le
        rw [Nat.cast_sub h1, Nat.cast_one]
        dsimp [gAll]
        rw [one_div, one_div, one_div, ← mul_inv, mul_sub_right_distrib, one_mul])
    simpa only [one_mul, Nat.totient_one, Nat.cast_one, div_one] using hrec.1 cap
  rw [hmult]
  -- Compare `∏_{l ∈ primesNq} (1 - 1/(l-1))` with `sieveVolume N zs * (if q ≤ zs then (q-1)/(q-2) else 1)`
  have hvol_eq :
      (∏ l ∈ (primesNq.map Prod.fst).toFinset, (1 - gAll l)) =
      sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
    set S_N := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    have hset_eq : (primesNq.map Prod.fst).toFinset = S_N.erase q := by
      ext r
      simp only [primesNq, S_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨p, cost⟩, ⟨hmem, hnd, hne⟩, rfl⟩
        have hpr_p := (hpr (p, cost) hmem).1
        have hle_zs : (p : ℝ) ≤ zs := (hcover p hpr_p hnd).mpr (List.mem_map.mpr ⟨(p, cost), hmem, rfl⟩)
        exact ⟨hne, Nat.lt_succ_iff.mpr (Nat.le_floor hle_zs), hpr_p, hnd⟩
      · rintro ⟨hne, hlt, hpr_r, hnd⟩
        have hle_zs : (r : ℝ) ≤ zs := by
          have hz_nn : 0 ≤ zs := by
            by_contra hneg
            have hfl0 : Nat.floor zs = 0 := Nat.floor_eq_zero.mpr (lt_of_lt_of_le (not_le.mp hneg) zero_le_one)
            rw [hfl0] at hlt
            have := hpr_r.two_le; lia
          exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le hz_nn)
        obtain ⟨x, hx, hxr⟩ := List.mem_map.mp ((hcover r hpr_r hnd).mp hle_zs)
        exact ⟨x, ⟨hx, hxr.symm ▸ hnd, hxr.symm ▸ hne⟩, hxr⟩
    rw [hset_eq]
    unfold sieveVolume
    change (∏ l ∈ S_N.erase q, (1 - 1 / ((l : ℝ) - 1))) =
      (∏ l ∈ S_N, (1 - 1 / ((l : ℝ) - 1))) *
        (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1)
    by_cases hq_le : (q : ℝ) ≤ zs
    · have hq_mem : q ∈ S_N := by
        simp only [S_N, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hq_le), hq_prime, hq_nd⟩
      simp only [hq_le, ↓reduceIte]
      rw [← Finset.mul_prod_erase S_N _ hq_mem]
      have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    · have hq_not_mem : q ∉ S_N := by
        intro hm
        have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        have hle : q ≤ Nat.floor zs := Nat.lt_succ_iff.mp hlt
        have hz_nn : 0 ≤ zs := by
          by_contra hneg
          have hfl0 : Nat.floor zs = 0 := Nat.floor_eq_zero.mpr (lt_of_lt_of_le (not_le.mp hneg) zero_le_one)
          have := hq_prime.two_le; lia
        exact hq_le ((Nat.cast_le.mpr hle).trans (Nat.floor_le hz_nn))
      simp only [hq_le, ↓reduceIte, mul_one, Finset.erase_eq_of_notMem hq_not_mem]
  rw [hvol_eq]
  -- Monotonicity of `rosserExpectedGap` under deleting `p ∣ N` and `q`
  have hdel_gap : (rosserExpectedGap gAll primesNq).1 cap ≤ (rosserExpectedGap gAll allPrimes).1 cap := by
    have hfilt := rosserExpectedGap_deletion_eq_filter gAll (fun p => decide (¬ p ∣ N ∧ p ≠ q)) allPrimes
    have hmono := rosserExpectedGap_le_one_and_deletion_mono
      (g₁ := fun p => if decide (¬ p ∣ N ∧ p ≠ q) then gAll p else 0)
      (g₂ := gAll) allPrimes hsorted
      (fun l hl => by
        have h3 : (3 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (hpr l hl).2
        have hpos_g : 0 ≤ 1 / ((l.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have hlt_g : 1 / ((l.1 : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        dsimp [gAll]
        split_ifs
        · exact ⟨Or.inr rfl, hpos_g, hlt_g⟩
        · exact ⟨Or.inl rfl, hpos_g, hlt_g⟩)
    have h1 := hmono.1 cap
    change (rosserExpectedGap (fun p => if decide (¬ p ∣ N ∧ p ≠ q) then gAll p else 0) allPrimes).1 cap ≤ _ at h1
    rw [hfilt] at h1
    exact h1
  have hvol_nn : 0 ≤ sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
    have hVN := (sieveVolume_pos_of_even heven zs).le
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    split_ifs
    · exact mul_nonneg hVN (div_nonneg (by linarith) (by linarith))
    · exact mul_nonneg hVN zero_le_one
  exact mul_le_mul_of_nonneg_left (by linarith) hvol_nn

/-! ### Part 2C: Dirichlet-Character Orthogonality & Exact Primitive-Conductor Regrouping -/

/-- Exact Dirichlet-character orthogonality identity splitting `1_{d ∣ N - m}` into principal (`χ = 1`)
    and nonprincipal (`χ ≠ 1`) characters modulo `d`, for `m ≤ N` with `gcd(N, d) = gcd(m, d) = 1`. -/
theorem indicator_dvd_sub_eq_char_sum {d N m : ℕ} [NeZero d] (hmN : m ≤ N)
    (hcopN : Nat.Coprime N d) (hcopM : Nat.Coprime m d) :
    (if d ∣ N - m then (1 : ℂ) else 0) =
      (1 / (Nat.totient d : ℂ)) *
        (1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
               χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) := by
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (NeZero.pos d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  have hN_unit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN
  have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcopM
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hN_unit (m : ZMod d)
  have hsplit :
      (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) =
      1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
    have h1 : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (m : ZMod d) = 1 := by
      have hN_inv_unit : IsUnit ((N : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hN_unit
        rw [← hu, ZMod.inv_coe_unit]
        exact u⁻¹.isUnit
      rw [MulChar.one_apply hN_inv_unit, MulChar.one_apply hm_unit, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)), h1]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp
  rw [← hsplit, horth]
  have hdvd_iff : d ∣ N - m ↔ (N : ZMod d) = (m : ZMod d) := by
    rw [← Nat.modEq_iff_dvd' hmN, ← ZMod.natCast_eq_natCast_iff, eq_comm]
  by_cases h : d ∣ N - m
  · have heq : (N : ZMod d) = (m : ZMod d) := hdvd_iff.mp h
    simp only [h, heq, ↓reduceIte, one_div, inv_mul_cancel₀ hphi_ne]
  · have hne : (N : ZMod d) ≠ (m : ZMod d) := fun heq => h (hdvd_iff.mpr heq)
    simp only [h, hne, ↓reduceIte, mul_zero]

private lemma prod_primes_pos {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) : 0 < ∏ ℓ ∈ D, ℓ :=
  Finset.prod_pos fun ℓ hℓ => (hD ℓ hℓ).pos

private lemma coprime_prod_primes_of_not_dvd {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) {n : ℕ}
    (hnd : ∀ ℓ ∈ D, ¬ ℓ ∣ n) : Nat.Coprime n (∏ ℓ ∈ D, ℓ) :=
  Nat.Coprime.prod_right fun ℓ hℓ => ((hD ℓ hℓ).coprime_iff_not_dvd.mpr (hnd ℓ hℓ)).symm

private lemma prod_dvd_prod_of_subset {U D : Finset ℕ} (hUD : U ⊆ D) :
    (∏ ℓ ∈ U, ℓ) ∣ (∏ ℓ ∈ D, ℓ) :=
  Finset.prod_dvd_prod_of_subset U D id hUD

private lemma divisor_eq_prod_filter_of_primes {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) {u : ℕ}
    (hu_dvd : u ∣ ∏ ℓ ∈ D, ℓ) : u = ∏ ℓ ∈ D.filter (fun ℓ => ℓ ∣ u), ℓ := by
  induction D using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty] at hu_dvd ⊢
    exact Nat.dvd_one.mp hu_dvd
  | @insert p s hps ih =>
    have hp : p.Prime := hD p (Finset.mem_insert_self p s)
    have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hD ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop_ps : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp (hs ℓ hℓ)).mpr (fun heq => hps (heq ▸ hℓ))
    rw [Finset.prod_insert hps] at hu_dvd
    by_cases hpu : p ∣ u
    · obtain ⟨v, rfl⟩ := hpu
      have hv_dvd : v ∣ ∏ ℓ ∈ s, ℓ := (mul_dvd_mul_iff_left hp.ne_zero).mp hu_dvd
      have hnpv : ¬ p ∣ v := fun h => by
        have hps_dvd : p ∣ ∏ ℓ ∈ s, ℓ := dvd_trans h hv_dvd
        have hp1 : p ∣ 1 := hcop_ps.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hps_dvd
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hfilt : (insert p s).filter (fun ℓ => ℓ ∣ p * v) =
          insert p (s.filter (fun ℓ => ℓ ∣ v)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hℓs, hℓd⟩
          · exact Or.inl rfl
          · right
            refine ⟨hℓs, ?_⟩
            have hcop_l : Nat.Coprime ℓ p :=
              (Nat.coprime_primes (hs ℓ hℓs) hp).mpr (fun heq => hps (heq ▸ hℓs))
            exact hcop_l.dvd_of_dvd_mul_left hℓd
        · rintro (rfl | ⟨hℓs, hℓv⟩)
          · exact ⟨Or.inl rfl, dvd_mul_right _ v⟩
          · exact ⟨Or.inr hℓs, dvd_mul_of_dvd_right hℓv _⟩
      rw [hfilt, Finset.prod_insert (fun h => hps (Finset.mem_filter.mp h).1)]
      congr 1
      exact ih hs hv_dvd
    · have hu_s : u ∣ ∏ ℓ ∈ s, ℓ := (hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left hu_dvd
      have hfilt : (insert p s).filter (fun ℓ => ℓ ∣ u) = s.filter (fun ℓ => ℓ ∣ u) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hℓs, hℓu⟩
          · exact absurd hℓu hpu
          · exact ⟨hℓs, hℓu⟩
        · rintro ⟨hℓs, hℓu⟩
          exact ⟨Or.inr hℓs, hℓu⟩
      rw [hfilt]
      exact ih hs hu_s

/-- **Exact Primitive-Conductor Regrouping (`primitive_conductor_regrouping`)**:
    On any finite set `E` of distinct primes coprime to `N` and `m` (`m ≤ N`), summing
    `w D * 1_{(∏ D) ∣ N - m}` over `D ∈ E.powerset` splits EXACTLY into:
    - the principal term `∑_{D ⊆ E} w D / φ(∏ D)`, PLUS
    - the signed primitive-conductor sum over nonempty `U ⊆ E` with exact coefficient
      `FoldedHead.upperConductorCoeff (fun D => w D / φ(∏ D)) E U`! -/
theorem primitive_conductor_regrouping (E : Finset ℕ) (hE : ∀ ℓ ∈ E, ℓ.Prime)
    (w : Finset ℕ → ℝ) {N m : ℕ} (hmN : m ≤ N)
    (hcopN : ∀ ℓ ∈ E, ¬ ℓ ∣ N) (hcopM : ∀ ℓ ∈ E, ¬ ℓ ∣ m) :
    ((∑ D ∈ E.powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ E.powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ U ∈ E.powerset.filter Finset.Nonempty,
        (upperConductorCoeff (fun D => w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) E U : ℂ) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
            ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
  let coeff : Finset ℕ → ℝ := fun D => w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)
  -- Step 1: Apply character orthogonality termwise for each `D ∈ E.powerset`
  have hstep1 :
      ((∑ D ∈ E.powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ E.powerset, coeff D : ℝ) : ℂ) +
      ∑ D ∈ E.powerset, (coeff D : ℂ) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
          χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDE : D ⊆ E := Finset.mem_powerset.mp hD
    have hD_pr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => hE ℓ (hDE hℓ)
    have : NeZero (∏ ℓ ∈ D, ℓ) := ⟨(prod_primes_pos hD_pr).ne'⟩
    have horth := indicator_dvd_sub_eq_char_sum (d := ∏ ℓ ∈ D, ℓ) hmN
      (coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopN ℓ (hDE hℓ)))
      (coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopM ℓ (hDE hℓ)))
    have hcast_ite : ((if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0 : ℝ) : ℂ) =
        if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℂ) else 0 := by split_ifs <;> simp
    rw [hcast_ite, horth]
    dsimp [coeff]
    push_cast
    ring
  rw [hstep1]
  congr 1
  -- Step 2: For each `D ⊆ E`, partition nonprincipal `χ mod (∏ D)` by `U = D.filter (· ∣ χ.conductor)`
  have hinner : ∀ D ∈ E.powerset,
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
        χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ)) =
      ∑ U ∈ D.powerset.filter Finset.Nonempty,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
          ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
    intro D hD
    have hDE : D ⊆ E := Finset.mem_powerset.mp hD
    have hD_pr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => hE ℓ (hDE hℓ)
    set d := ∏ ℓ ∈ D, ℓ
    have : NeZero d := ⟨(prod_primes_pos hD_pr).ne'⟩
    have hcopN_d : Nat.Coprime N d := coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopN ℓ (hDE hℓ))
    have hcopM_d : Nat.Coprime m d := coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopM ℓ (hDE hℓ))
    -- Fiber sum over `U ∈ D.powerset.filter Nonempty`
    have hfib :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
        ∑ U ∈ D.powerset.filter Finset.Nonempty,
          ∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).filter
              (fun χ => D.filter (fun ℓ => ℓ ∣ χ.conductor) = U),
            χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d =>
        D.filter (fun ℓ => ℓ ∣ χ.conductor)) ?_ _
      intro χ hχ
      have hχ_ne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hc1 : χ.conductor = 1 := by
        have := divisor_eq_prod_filter_of_primes hD_pr χ.conductor_dvd_level
        rw [hempty, Finset.prod_empty] at this
        exact this
      exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1)
    rw [hfib]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUD : U ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hU_ne : U.Nonempty := (Finset.mem_filter.mp hU).2
    have hU_pr : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ => hD_pr ℓ (hUD hℓ)
    have hu_dvd : (∏ ℓ ∈ U, ℓ) ∣ d := prod_dvd_prod_of_subset hUD
    have hu_gt1 : 1 < ∏ ℓ ∈ U, ℓ := by
      obtain ⟨p₀, hp₀⟩ := hU_ne
      have hp₀_gt1 : 1 < p₀ := (hU_pr p₀ hp₀).one_lt
      have hrest_pos : 0 < ∏ ℓ ∈ U.erase p₀, ℓ :=
        prod_primes_pos fun ℓ hℓ => hU_pr ℓ (Finset.mem_of_mem_erase hℓ)
      have hprod_eq : p₀ * ∏ ℓ ∈ U.erase p₀, ℓ = ∏ ℓ ∈ U, ℓ := Finset.mul_prod_erase U (fun ℓ => ℓ) hp₀
      have hle : p₀ ≤ ∏ ℓ ∈ U, ℓ := hprod_eq ▸ Nat.le_mul_of_pos_right p₀ hrest_pos
      lia
    -- Bijection `ψ ↦ ψ.changeLevel hu_dvd` from primitive chars mod `∏ U` to fiber over `U`
    symm
    refine Finset.sum_nbij (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => DirichletCharacter.changeLevel hu_dvd ψ)
      ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hprim : ψ.conductor = ∏ ℓ ∈ U, ℓ := (Finset.mem_filter.mp hψ).2
      have hcond : (DirichletCharacter.changeLevel hu_dvd ψ).conductor = ∏ ℓ ∈ U, ℓ := by
        rw [DirichletCharacter.conductor_changeLevel ψ hu_dvd, hprim]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun h1 => ?_⟩, ?_⟩
      · have h1c : (DirichletCharacter.changeLevel hu_dvd ψ).conductor = 1 :=
          DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
        lia
      · rw [hcond]
        ext ℓ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hℓD, hℓu⟩
          have hℓ_pr := hD_pr ℓ hℓD
          by_contra hnot
          have hcop_lu : Nat.Coprime ℓ (∏ q ∈ U, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hℓ_pr (hU_pr q hq)).mpr (fun heq => hnot (heq ▸ hq))
          have hℓ1 : ℓ ∣ 1 := hcop_lu.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl ℓ) hℓu
          exact hℓ_pr.ne_one (Nat.dvd_one.mp hℓ1)
        · intro hℓU
          exact ⟨hUD hℓU, Finset.dvd_prod_of_mem _ hℓU⟩
    · intro ψ₁ _ ψ₂ _ heq
      exact DirichletCharacter.changeLevel_injective hu_dvd heq
    · intro χ hχ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hχ
      obtain ⟨⟨_, _⟩, hfilt_eq⟩ := hχ
      have hcond_eq : χ.conductor = ∏ ℓ ∈ U, ℓ := by
        have := divisor_eq_prod_filter_of_primes hD_pr χ.conductor_dvd_level
        rw [hfilt_eq] at this
        exact this
      have hcast_prim : ∃ ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ),
          ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hu_dvd ψ = χ := by
        have hstep : ∀ {c : ℕ} (hc : c = ∏ ℓ ∈ U, ℓ) (hcd : c ∣ d)
            (ψ₀ : DirichletCharacter ℂ c), ψ₀.IsPrimitive →
            DirichletCharacter.changeLevel hcd ψ₀ = χ →
            ∃ ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ),
              ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hu_dvd ψ = χ := by
          intro c hc hcd ψ₀ hpr₀ heq₀
          subst hc
          exact ⟨ψ₀, hpr₀, heq₀⟩
        exact hstep hcond_eq χ.conductor_dvd_level χ.primitiveCharacter
          χ.primitiveCharacter_isPrimitive χ.changeLevel_primitiveCharacter
      obtain ⟨ψ, hψ_pr, hψ_eq⟩ := hcast_prim
      exact ⟨ψ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_pr⟩), hψ_eq⟩
    · intro ψ _
      have hN_u : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN_d
      have hN_u' : IsUnit (N : ZMod (∏ ℓ ∈ U, ℓ)) := (ZMod.isUnit_iff_coprime N (∏ ℓ ∈ U, ℓ)).mpr
        (coprime_prod_primes_of_not_dvd hU_pr (fun ℓ hℓ => hcopN ℓ (hDE (hUD hℓ))))
      have hcl_N : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d) = ψ (N : ZMod (∏ ℓ ∈ U, ℓ)) := by
        obtain ⟨v, hv⟩ := hN_u
        rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hu_dvd v, hv, ZMod.cast_natCast hu_dvd]
      have hN_inv : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d)⁻¹ =
          ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ := by
        have hinv1 : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d)⁻¹ =
            ((DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d))⁻¹ := by
          obtain ⟨v, hv⟩ := hN_u
          rw [← hv, ZMod.inv_coe_unit]
          exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        have hinv2 : ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ = (ψ (N : ZMod (∏ ℓ ∈ U, ℓ)))⁻¹ := by
          obtain ⟨v, hv⟩ := hN_u'
          rw [← hv, ZMod.inv_coe_unit]
          exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        rw [hinv1, hinv2, hcl_N]
      have hm_eq : (DirichletCharacter.changeLevel hu_dvd ψ) (m : ZMod d) = ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime m d).mpr hcopM_d
        rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hu_dvd v, hv, ZMod.cast_natCast hu_dvd]
      rw [hN_inv, hm_eq]
  -- Step 3: Swap summation order `∑_{D ⊆ E} ∑_{U ⊆ D, U ≠ ∅}` → `∑_{U ⊆ E, U ≠ ∅} ∑_{U ⊆ D ⊆ E}`
  calc ∑ D ∈ E.powerset, (coeff D : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
            χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ))
      = ∑ D ∈ E.powerset, (coeff D : ℂ) *
          ∑ U ∈ D.powerset.filter Finset.Nonempty,
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) :=
        Finset.sum_congr rfl fun D hD => by rw [hinner D hD]
    _ = ∑ D ∈ E.powerset, ∑ U ∈ E.powerset.filter Finset.Nonempty,
          (if U ⊆ D then (coeff D : ℂ) else 0) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [Finset.mul_sum]
        have hsub_pow : D.powerset.filter Finset.Nonempty =
            (E.powerset.filter Finset.Nonempty).filter (fun U => U ⊆ D) := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨hUD, hne⟩ => ⟨⟨hUD.trans (Finset.mem_powerset.mp hD), hne⟩, hUD⟩,
            fun ⟨⟨_, hne⟩, hUD⟩ => ⟨hUD, hne⟩⟩
        rw [hsub_pow, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
    _ = ∑ U ∈ E.powerset.filter Finset.Nonempty,
          (upperConductorCoeff coeff E U : ℂ) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        unfold upperConductorCoeff
        push_cast
        refine Finset.sum_congr rfl fun D _ => by split_ifs <;> simp

/-! ## Section 3: Trapezoid Prime-Sum Reduction, Explicit Formula under GRH & `zerokernel` Bounds -/

/-! ### Part 3A: Omitted-Prime & Prime-Power Reduction (`norm_trapezoidPrimeSum_sub_psi_le`) -/

/-- Smoothed character-twisted prime sum over primes `p ∤ N` in the support of `trapezoidWindow`. -/
def trapezoidPrimeSum (a b wLo wHi : ℝ) (N : ℕ) {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (b + wHi)))).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    ((trapezoidWindow a b wLo wHi (Real.log (p : ℝ)) : ℝ) : ℂ) *
      ψ (p : ZMod f) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

/-- Smoothed character-twisted prime-power (`Λ(n)/log n`) sum on `[2, ⌊exp(b + wHi)⌋]`. -/
def trapezoidPsiSum (a b wLo wHi : ℝ) {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp (b + wHi))),
    (((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

/-- Exact `higher_prime_power_fee(lo)` formula matching `verify_42p83_to_661.py` lines 1408–1420. -/
def higherPrimePowerFeeReal (lo : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (3 : ℕ) 24,
    let half : ℝ := (k : ℝ) / 2
    let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
    (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)) +
  (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) /
    (25 * (1 - Real.exp (-Real.log 2 / 2)))

private lemma sum_Icc_rpow_neg_le_integral {m₀ M : ℕ} {α : ℝ} (hm₀ : 1 ≤ m₀) (hα : 1 < α) :
    ∑ m ∈ Finset.Icc m₀ M, ((m : ℝ) ^ (-α)) ≤
      (m₀ : ℝ) ^ (-α) + (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
  by_cases hle : m₀ ≤ M
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-α) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmono : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ x ^ (-α) := by
        intro x hx
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2 (by linarith)
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
      have hle_int := intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const hint (fun x hx => hmono x (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hx))
      simpa [intervalIntegral.integral_const] using hle_int
    -- Split off `m = m₀` and bound `∑_{m = m₀+1}^M m^(-α)` by `∫_{m₀}^M x^(-α) dx`
    have hsplit : ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-α) =
        (m₀ : ℝ) ^ (-α) + ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) := by
      have hm₀_mem : m₀ ∈ Finset.Icc m₀ M := Finset.mem_Icc.mpr ⟨le_rfl, hle⟩
      rw [← Finset.add_sum_erase _ _ hm₀_mem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; lia
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have hsum_int :
        ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) ≤
          ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
      have hrew : ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) =
          ∑ k ∈ Finset.range (M - m₀), (((m₀ + k) + 1 : ℕ) : ℝ) ^ (-α) := by
        refine Finset.sum_nbij (fun m => m - (m₀ + 1)) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by lia)
        · intro a ha b hb h
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨m₀ + k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩), by lia⟩
        · intro m hm
          rw [Finset.mem_Icc] at hm
          congr 1; exact_mod_cast (by lia : m = m₀ + (m - (m₀ + 1)) + 1)
      rw [hrew]
      have htel :
          ∑ k ∈ Finset.range (M - m₀), ∫ x in ((m₀ + k : ℕ) : ℝ)..(((m₀ + k) + 1 : ℕ) : ℝ), x ^ (-α) =
            ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
        have h1 : ∀ n : ℕ,
            ∑ k ∈ Finset.range n, ∫ x in ((m₀ + k : ℕ) : ℝ)..(((m₀ + k) + 1 : ℕ) : ℝ), x ^ (-α) =
              ∫ x in (m₀ : ℝ)..((m₀ + n : ℕ) : ℝ), x ^ (-α) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have ha_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
            have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (m₀ : ℝ) ((m₀ + n : ℕ) : ℝ) := by
              refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right m₀ n)] at hx
              exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
            have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume ((m₀ + n : ℕ) : ℝ) (((m₀ + n) + 1 : ℕ) : ℝ) := by
              refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
              have hb_pos : (0 : ℝ) < ((m₀ + n : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < m₀ + n)
              exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hb_pos hx.1).ne')).continuousWithinAt
            rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
            push_cast
            rw [add_assoc]
        have := h1 (M - m₀)
        have hadd : m₀ + (M - m₀) = M := by lia
        rwa [hadd] at this
      rw [← htel]
      exact Finset.sum_le_sum fun k _ => hstep (m₀ + k) (by lia)
    -- Evaluate `∫_{m₀}^M x^(-α) dx = (m₀^(1-α) - M^(1-α)) / (α - 1) ≤ m₀^(1-α) / (α - 1)`
    have hval : ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) =
        ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm₀ hle)
      have h0_nmem : (0 : ℝ) ∉ Set.uIcc (m₀ : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hle), Set.mem_Icc]
        rintro ⟨h1, _⟩; linarith
      have heval := integral_rpow (a := (m₀ : ℝ)) (b := (M : ℝ)) (r := -α) (Or.inr ⟨by linarith, h0_nmem⟩)
      rw [show -α + 1 = 1 - α by ring] at heval
      exact heval
    refine hsum_int.trans ?_
    rw [hval]
    have hM_nn : 0 ≤ (M : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg M) _
    have hrew : ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) =
        ((m₀ : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (α - 1) := by
      field_simp [(show (1 : ℝ) - α ≠ 0 by linarith), (show α - 1 ≠ 0 by linarith)]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have hemp : Finset.Icc m₀ M = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
    positivity

/-- **Part 3A — Complete Omitted-Prime & Prime-Power Reduction (`norm_trapezoidPrimeSum_sub_psi_le`)**:
    Bounds `‖trapezoidPrimeSum - trapezoidPsiSum‖` by:
    - Omitted primes `p ∣ N`: `b * exp(-lo / 2) / lo`,
    - Prime squares `p^2`: `(1/2) * ∑_{p prime, lo/2 ≤ log p ≤ hi/2} 1 / p`,
    - Higher prime powers `p^k` (`k ≥ 3`): `higherPrimePowerFeeReal lo`! -/
theorem norm_trapezoidPrimeSum_sub_psi_le {a b wLo wHi bCell : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 1 ≤ a - wLo) (hab : a ≤ b)
    {N : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ bCell)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) +
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      higherPrimePowerFeeReal lo := by
  intro lo hi
  set M : ℕ := Nat.floor (Real.exp hi)
  have hlo_pos : 0 < lo := by linarith
  have hhi_ge_lo : lo ≤ hi := by dsimp [lo, hi]; linarith
  let term : ℕ → ℂ := fun n =>
    (((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
  -- For primes `p`, `Λ p / log p = 1`, so `trapezoidPrimeSum` equals `∑_{p ∈ Icc 2 M, p prime, p ∤ N} term p`
  have hprime_eq :
      trapezoidPrimeSum a b wLo wHi N ψ t =
      ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p := by
    unfold trapezoidPrimeSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
    dsimp [term]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
  -- Difference splits into omitted primes (`p.Prime ∧ p ∣ N`) + non-prime prime powers (`IsPrimePow n ∧ ¬ n.Prime`)
  have hdiff_eq :
      trapezoidPsiSum a b wLo wHi ψ t - trapezoidPrimeSum a b wLo wHi N ψ t =
      (∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p) +
      (∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n) := by
    rw [hprime_eq]
    unfold trapezoidPsiSum
    change (∑ n ∈ Finset.Icc 2 M, term n) - ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p = _
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 M) (fun n => n.Prime) term).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 M).filter Nat.Prime) (fun p => ¬ p ∣ N) term).symm
    have hf1 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
      ext p; simp [and_assoc]
    have hf2 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N) := by
      ext p; simp [and_assoc]
    rw [hf1, hf2] at hsplit2
    rw [hsplit1, hsplit2]; ring
  rw [norm_sub_rev, hdiff_eq]
  -- Helper norm bound on `term n`
  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn_pos : 0 < n := by lia
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < n))
    have hfac_nn : 0 ≤ (Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring
  -- Part 1: Omitted primes `p ∣ N`
  have homit :
      ‖∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p‖ ≤
        bCell * (Real.exp (-lo / 2) / lo) := by
    set S_om := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N ∧ lo < Real.log (p : ℝ))
    have hsum_eq :
        ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p =
        ∑ p ∈ S_om, term p := by
      symm
      refine Finset.sum_subset (fun p hp => by
        simp only [S_om, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩) fun p hp hnot => ?_
      have hle : Real.log (p : ℝ) ≤ lo := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, not_le.mp hgt⟩)
      dsimp [term]
      rw [trapezoidWindow_eq_zero_of_le hle]
      simp
    rw [hsum_eq]
    have hprod_dvd : (∏ p ∈ S_om, p) ∣ N := by
      have haux : ∀ T : Finset ℕ, T ⊆ S_om → (∏ p ∈ T, p) ∣ N := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT]
          have hpS := hT (Finset.mem_insert_self p T)
          have hT' : T ⊆ S_om := fun q hq => hT (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (Finset.mem_filter.mp hpS).2.1
                (Finset.mem_filter.mp (hT' hq)).2.1).mpr (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.1 (ih hT')
      exact haux S_om (Finset.Subset.refl _)
    have hcard_om : (S_om.card : ℝ) ≤ bCell / lo := by
      rw [le_div_iff₀ hlo_pos]
      have hprod_le : ((∏ p ∈ S_om, p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
      have hexp_le : (Real.exp lo) ^ S_om.card ≤ ((∏ p ∈ S_om, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, ← Finset.prod_const (s := S_om) (b := Real.exp lo)]
        refine prod_le_prod_real S_om (fun _ _ => (Real.exp_pos lo).le) fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2.2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos
        have := Real.exp_le_exp.mpr hlt.le
        rwa [Real.exp_log hp_pos] at this
      have hlog := Real.log_le_log (pow_pos (Real.exp_pos lo) S_om.card) (hexp_le.trans hprod_le)
      rw [Real.log_pow, Real.log_exp] at hlog
      linarith
    calc ‖∑ p ∈ S_om, term p‖
        ≤ ∑ p ∈ S_om, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_om, Real.exp (-lo / 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hlog_gt := (Finset.mem_filter.mp hp).2.2.2
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
          refine (hterm_norm p hp_pr.two_le).trans ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
          have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log (p : ℝ))
          have hp_rpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-lo / 2) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
            rw [Real.rpow_def_of_pos hp_pos]
            exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) hw1).trans hp_rpow
      _ = (S_om.card : ℝ) * Real.exp (-lo / 2) := by simp
      _ ≤ (bCell / lo) * Real.exp (-lo / 2) := mul_le_mul_of_nonneg_right hcard_om (Real.exp_pos _).le
      _ = bCell * (Real.exp (-lo / 2) / lo) := by ring
  -- Part 2: Non-prime prime powers `p^k` (`k ≥ 2`)
  -- Split `(Icc 2 M).filter (¬ Prime)` into `k = 2` (squares) and `k ≥ 3` (higher powers)
  have hpp :
      ‖∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n‖ ≤
        (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
              (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo := by
    let S_pp : Finset ℕ := (Finset.Icc 2 M).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧ lo < Real.log (n : ℝ))
    have hsum_pp :
        ∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n = ∑ n ∈ S_pp, term n := by
      symm
      refine Finset.sum_subset (fun n hn => by
        simp only [S_pp, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2.1⟩) fun n hn hnot => ?_
      obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
      by_cases hpp_n : IsPrimePow n
      · have hle : Real.log (n : ℝ) ≤ lo := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨hnI, hpp_n, hnp, not_le.mp hgt⟩)
        dsimp [term]
        rw [trapezoidWindow_eq_zero_of_le hle]; simp
      · dsimp [term]
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp_n]; simp
    rw [hsum_pp]
    -- Every `n ∈ S_pp` is uniquely `p ^ k` with `p = n.minFac` prime, `2 ≤ k`, `2 ≤ p ≤ M`, `k ≤ M`
    let Kmax : ℕ := max 24 M
    let pairSet : Finset (ℕ × ℕ) :=
      (Finset.Icc 2 M ×ˢ Finset.Icc 2 Kmax).filter fun pk =>
        pk.1.Prime ∧ pk.1 ^ pk.2 ∈ S_pp
    have hbij : ∑ n ∈ S_pp, ‖term n‖ = ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ := by
      symm
      refine Finset.sum_nbij (fun pk => pk.1 ^ pk.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro pk hpk; exact (Finset.mem_filter.mp hpk).2.2
      · intro pk₁ h₁ pk₂ h₂ heq
        dsimp only at heq
        have hp₁ := (Finset.mem_filter.mp h₁).2.1
        have hp₂ := (Finset.mem_filter.mp h₂).2.1
        have hk₁ : 1 ≤ pk₁.2 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).1; lia
        have hk₂ : 1 ≤ pk₂.2 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).1; lia
        have hp_eq : pk₁.1 = pk₂.1 := by
          have hdvd : pk₁.1 ∣ pk₂.1 ^ pk₂.2 := heq ▸ dvd_pow_self pk₁.1 (by lia)
          exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
        have hk_eq : pk₁.2 = pk₂.2 := by
          rw [hp_eq] at heq
          exact Nat.pow_right_injective hp₂.two_le heq
        exact Prod.ext hp_eq hk_eq
      · intro n hn
        obtain ⟨hnI, hpp_n, hnp, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp_n
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by lia
          subst hk1; rw [pow_one] at hpk; exact hnp (hpk ▸ hp_pr)
        have hpM : p ≤ M := by
          have : p ≤ p ^ k := Nat.le_self_pow (by lia) p
          have hleM := (Finset.mem_Icc.mp hnI).2
          lia
        have hkM : k ≤ Kmax := by
          have h2k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          have hpk_ge : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          have hleM := (Finset.mem_Icc.mp hnI).2
          have : k ≤ M := by lia
          exact le_trans this (le_max_right 24 M)
        refine ⟨(p, k), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hpM⟩, Finset.mem_Icc.mpr ⟨hk2, hkM⟩⟩, hp_pr, ?_⟩), hpk⟩
        rwa [hpk]
    -- Split `pairSet` into `k = 2` and `3 ≤ k`
    have hsplit_k :
        ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ =
        (∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖) +
        (∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖) := by
      have h := (Finset.sum_filter_add_sum_filter_not pairSet (fun pk => pk.2 = 2) (fun pk => ‖term (pk.1 ^ pk.2)‖)).symm
      rw [h]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext pk
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hpk, hne⟩ => ⟨hpk, ?_⟩, fun ⟨hpk, hge⟩ => ⟨hpk, by lia⟩⟩
      have hk2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpk).1).2).1
      lia
    -- Bound each prime-power term `‖term (p ^ k)‖ ≤ (1 / k) * p ^ (-(k / 2))`
    have hpk_bound : ∀ p k : ℕ, p.Prime → 2 ≤ k →
        ‖term (p ^ k)‖ ≤ (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) := by
      intro p k hp hk
      have hpk_ge2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by lia) p)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlogpk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlam : Λ (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) = 1 / (k : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by lia),
          ArithmeticFunction.vonMangoldt_apply_prime hp, hlogpk]
        field_simp [hlogp_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
      have hrpow : ((p ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-((k : ℝ) / 2)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p)]
        congr 1; ring
      refine (hterm_norm (p ^ k) hpk_ge2).trans ?_
      rw [hlam, hrpow]
      have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log ((p ^ k : ℕ) : ℝ))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) hw1))
        (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    -- Bound `k = 2` sum
    have hsq_le :
        ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖ ≤
          (1 / 2 : ℝ) *
            ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
                (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      let P2 : Finset ℕ := (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
        (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ))
      have hinj2 : Set.InjOn Prod.fst ((pairSet.filter (fun pk => pk.2 = 2)) : Set (ℕ × ℕ)) := by
        intro x hx y hy h
        have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        exact Prod.ext h (hx2.trans hy2.symm)
      have himg2 : (pairSet.filter (fun pk => pk.2 = 2)).image Prod.fst ⊆ P2 := by
        intro p hp
        obtain ⟨⟨p', k'⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hpair, hk2⟩ := Finset.mem_filter.mp hmem
        dsimp at hk2; subst hk2
        obtain ⟨_, hp_pr, hS⟩ := Finset.mem_filter.mp hpair
        obtain ⟨hnI, _, _, hlog_gt⟩ := Finset.mem_filter.mp hS
        have hp_le_M : p' ^ 2 ≤ M := (Finset.mem_Icc.mp hnI).2
        have hp2_le_exp : ((p' : ℝ) ^ 2) ≤ Real.exp hi := by
          have : ((p' ^ 2 : ℕ) : ℝ) ≤ Real.exp hi :=
            (Nat.cast_le.mpr hp_le_M).trans (Nat.floor_le (Real.exp_pos hi).le)
          simpa [Nat.cast_pow] using this
        have hp_le_exp_half : (p' : ℝ) ≤ Real.exp (hi / 2) := by
          have hsq : Real.exp (hi / 2) ^ 2 = Real.exp hi := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          nlinarith [Real.exp_pos (hi / 2), Nat.cast_nonneg (α := ℝ) p']
        have hlog_ge : lo / 2 ≤ Real.log (p' : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow] at hlog_gt
          push_cast at hlog_gt; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, Nat.le_floor hp_le_exp_half⟩,
          hp_pr, hlog_ge⟩
      calc ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖
          ≤ ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / 2 : ℝ) * ((1 : ℝ) / (pk.1 : ℝ)) := by
            refine Finset.sum_le_sum fun pk hpk => ?_
            obtain ⟨hpair, hk2⟩ := Finset.mem_filter.mp hpk
            have hp_pr := (Finset.mem_filter.mp hpair).2.1
            rw [hk2]
            refine (hpk_bound pk.1 2 hp_pr le_rfl).trans_eq ?_
            have hexp : -(((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) := by norm_num
            rw [hexp, Real.rpow_neg_one, one_div]
            push_cast; ring
        _ = ∑ p ∈ (pairSet.filter (fun pk => pk.2 = 2)).image Prod.fst, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            (Finset.sum_image (f := fun p : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)))
              (fun x hx y hy h => hinj2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)).symm
        _ ≤ ∑ p ∈ P2, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg2 (fun _ _ _ => by positivity)
    -- Bound `k ≥ 3` sum by `higherPrimePowerFeeReal lo`
    have hhi_le :
        ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
          higherPrimePowerFeeReal lo := by
      -- Bound per fixed `k ∈ [3, Kmax]`
      have hper_k : ∀ k ∈ Finset.Icc 3 Kmax,
          ∑ p ∈ (Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp),
              (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) ≤
            let half : ℝ := (k : ℝ) / 2
            let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
            (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ) := by
        intro k hk
        dsimp only
        set half : ℝ := (k : ℝ) / 2
        set start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hhalf : 1 < half := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          dsimp [half]; linarith
        set m₀ : ℕ := Nat.ceil (Real.exp start)
        have hstart_ge2 : Real.log 2 ≤ start := le_max_right _ _
        have hexp_start_ge2 : (2 : ℝ) ≤ Real.exp start := by
          have := Real.exp_le_exp.mpr hstart_ge2
          rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        have hm₀_ge2 : 2 ≤ m₀ := by
          have : (2 : ℝ) ≤ (m₀ : ℝ) := hexp_start_ge2.trans (Nat.le_ceil _)
          exact_mod_cast this
        have hm₀_ge_exp : Real.exp start ≤ (m₀ : ℝ) := Nat.le_ceil _
        have hsub_m : (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ^ k ∈ S_pp) ⊆ Finset.Icc m₀ M := by
          intro p hp
          obtain ⟨hpI, hp_pr, hS⟩ := Finset.mem_filter.mp hp
          have hlog_gt := (Finset.mem_filter.mp hS).2.2.2
          rw [Nat.cast_pow, Real.log_pow] at hlog_gt
          have hlogp_ge1 : lo / (k : ℝ) ≤ Real.log (p : ℝ) := by
            rw [div_le_iff₀ (by exact_mod_cast (by lia : 0 < k))]; linarith
          have hlogp_ge2 : Real.log 2 ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hp_pr.two_le)
          have hstart_le : start ≤ Real.log (p : ℝ) := max_le hlogp_ge1 hlogp_ge2
          have hexp_le : Real.exp start ≤ (p : ℝ) := by
            have := Real.exp_le_exp.mpr hstart_le
            rwa [Real.exp_log (Nat.cast_pos.mpr hp_pr.pos)] at this
          exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hexp_le, (Finset.mem_Icc.mp hpI).2⟩
        rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ^ k ∈ S_pp), (p : ℝ) ^ (-half) ≤
            ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-half) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 := sum_Icc_rpow_neg_le_integral (M := M) (α := half) (by lia : 1 ≤ m₀) hhalf
        have hr1 : (m₀ : ℝ) ^ (-half) ≤ Real.exp (-half * start) := by
          have := Real.rpow_le_rpow_of_nonpos (Real.exp_pos start) hm₀_ge_exp (by linarith : -half ≤ 0)
          rwa [← Real.exp_mul, mul_comm start (-half)] at this
        have hr2 : (m₀ : ℝ) ^ (1 - half) ≤ Real.exp ((1 - half) * start) := by
          have := Real.rpow_le_rpow_of_nonpos (Real.exp_pos start) hm₀_ge_exp (by linarith : 1 - half ≤ 0)
          rwa [← Real.exp_mul, mul_comm start (1 - half)] at this
        exact h1.trans (h2.trans (add_le_add hr1 (div_le_div_of_nonneg_right hr2 (by linarith))))
      -- Group `pairSet.filter (3 ≤ ·.2)` by `k ∈ Icc 3 Kmax`
      have hgroup :
          ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
            ∑ k ∈ Finset.Icc 3 Kmax,
              let half : ℝ := (k : ℝ) / 2
              let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
              (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ) := by
        have hle1 :
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), (1 / (pk.2 : ℝ)) * (pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)) :=
          Finset.sum_le_sum fun pk hpk => by
            obtain ⟨hpair, hk3⟩ := Finset.mem_filter.mp hpk
            exact hpk_bound pk.1 pk.2 (Finset.mem_filter.mp hpair).2.1 (by lia)
        have hswap :
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), (1 / (pk.2 : ℝ)) * (pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)) =
            ∑ k ∈ Finset.Icc 3 Kmax,
              ∑ p ∈ (Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp),
                (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) := by
          have hset : pairSet.filter (fun pk => 3 ≤ pk.2) =
              (Finset.Icc 3 Kmax).biUnion (fun k =>
                ((Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp)).map
                  ⟨fun p => (p, k), fun _ _ h => (Prod.mk.inj h).1⟩) := by
            ext ⟨p, k⟩
            simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_biUnion, Finset.mem_map]
            constructor
            · rintro ⟨⟨⟨⟨hp2, hpM⟩, ⟨_, hkK⟩⟩, hp_pr, hS⟩, hk3⟩
              exact ⟨k, ⟨hk3, hkK⟩, p, ⟨⟨hp2, hpM⟩, hp_pr, hS⟩, rfl⟩
            · rintro ⟨k', ⟨hk3, hkK⟩, p', ⟨⟨hp2, hpM⟩, hp_pr, hS⟩, hmk⟩
              rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
              exact ⟨⟨⟨⟨hp2, hpM⟩, ⟨by lia, hkK⟩⟩, hp_pr, hS⟩, hk3⟩
          rw [hset, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_map]; rfl
          · intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
            exact hne (Prod.mk.inj h2').2.symm
        exact hle1.trans (hswap ▸ Finset.sum_le_sum hper_k)
      -- Split `Icc 3 Kmax` into `Icc 3 24` and `Icc 25 Kmax`, bounding the tail geometrically
      have hK24 : 24 ≤ Kmax := le_max_left 24 M
      have hsplit24 :
          (Finset.Icc 3 Kmax) = Finset.Icc 3 24 ∪ Finset.Icc 25 Kmax := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; lia
      have hdisj24 : Disjoint (Finset.Icc 3 24) (Finset.Icc 25 Kmax) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; lia
      refine hgroup.trans ?_
      rw [hsplit24, Finset.sum_union hdisj24]
      unfold higherPrimePowerFeeReal
      refine add_le_add le_rfl ?_
      -- Geometric bound for `k ≥ 25`: each term `≤ C_tail * (exp(-log 2 / 2))^(k - 25)`
      set r : ℝ := Real.exp (-Real.log 2 / 2)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := by
        dsimp [r]; rw [Real.exp_lt_one_iff]
        have := Real.log_pos one_lt_two; linarith
      have hterm25 : ∀ k ∈ Finset.Icc 25 Kmax,
          (let half : ℝ := (k : ℝ) / 2
           let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
           (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)) ≤
          ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) *
            r ^ (k - 25) := by
        intro k hk
        have hk25 : 25 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk25R : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk25
        set half : ℝ := (k : ℝ) / 2
        set start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
        have hst : Real.log 2 ≤ start := le_max_right _ _
        have hhalf25 : (25 : ℝ) / 2 ≤ half := by dsimp [half]; linarith
        have he1 : Real.exp (-half * start) ≤ Real.exp (-half * Real.log 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have he2 : Real.exp ((1 - half) * start) ≤ Real.exp ((1 - half) * Real.log 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have he2_eq : Real.exp ((1 - half) * Real.log 2) = 2 * Real.exp (-half * Real.log 2) := by
          rw [show (1 - half) * Real.log 2 = Real.log 2 + (-half * Real.log 2) by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        have hpow_eq : Real.exp (-half * Real.log 2) = Real.exp (-((25 : ℝ) / 2) * Real.log 2) * r ^ (k - 25) := by
          dsimp [r, half]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          have hsub : ((k - 25 : ℕ) : ℝ) = (k : ℝ) - 25 := Nat.cast_sub hk25
          rw [hsub]; ring
        have hdiv_half : 2 / (half - 1) ≤ 2 / ((25 : ℝ) / 2 - 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have hnum : Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1) ≤
            (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2) := by
          calc Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)
              ≤ Real.exp (-half * Real.log 2) + (2 * Real.exp (-half * Real.log 2)) / (half - 1) :=
                add_le_add he1 (div_le_div_of_nonneg_right (he2.trans_eq he2_eq) (by linarith))
            _ = (1 + 2 / (half - 1)) * Real.exp (-half * Real.log 2) := by ring
            _ ≤ (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        calc (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)
            ≤ ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2)) / 25 :=
              div_le_div₀ (by positivity) hnum (by norm_num) hk25R
          _ = ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * r ^ (k - 25) := by
              rw [hpow_eq]; ring
      have hgeom : ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) ≤ 1 / (1 - r) := by
        by_cases h25 : 25 ≤ Kmax
        · have hrew : ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) =
              ∑ j ∈ Finset.range (Kmax - 25 + 1), r ^ j := by
            refine Finset.sum_nbij (fun k => k - 25) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by lia)
            · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
            · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
              exact ⟨j + 25, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩), by lia⟩
          rw [hrew, geom_sum_eq hr_lt1.ne]
          have h1 : (r ^ (Kmax - 25 + 1) - 1) / (r - 1) = (1 - r ^ (Kmax - 25 + 1)) / (1 - r) := by
            have hne1 : r - 1 ≠ 0 := by linarith
            have hne2 : (1 : ℝ) - r ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (Kmax - 25 + 1)]) (by linarith)
        · have hemp : Finset.Icc 25 Kmax = ∅ := Finset.Icc_eq_empty h25
          rw [hemp, Finset.sum_empty]
          exact div_nonneg zero_le_one (by linarith)
      calc ∑ k ∈ Finset.Icc 25 Kmax,
              (let half : ℝ := (k : ℝ) / 2
               let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
               (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 25 Kmax,
              ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * r ^ (k - 25) :=
            Finset.sum_le_sum hterm25
        _ = ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) *
              ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) := by rw [← Finset.mul_sum]
        _ ≤ ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / (25 * (1 - r)) := by
            have hne2 : (1 : ℝ) - r ≠ 0 := by linarith
            field_simp [hne2]
        _ = (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) /
              (25 * (1 - Real.exp (-Real.log 2 / 2))) := rfl
    exact (norm_sum_le _ _).trans (by rw [hbij, hsplit_k]; exact add_le_add hsq_le hhi_le)
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Part 3C: `zerokernel` Critical-Line Zero-Sum Envelope Bounds (`fixed`, `wide`, `cumulative`) -/

/-- Exact antitone real Fourier-decay envelope for `MellinSpectral.trapezoidFourier` at distance `ξ ≥ 0`,
    matching `envelope_at` in `verify_42p83_to_661.py` lines 1359–1366. -/
def trapezoidFourierEnvelope (a b wLo wHi ξ : ℝ) : ℝ :=
  let zero := windowIntegral a b wLo wHi
  if ξ ≤ 0 then zero
  else
    let lo := a - wLo
    let hi := b + wHi
    let first := (2 / a) / ξ
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := (jumps + variation) / ξ ^ 2
    let pieces :=
      (min (1 / a) ((2 / (wLo * lo)) / ξ) +
       min (1 / b) ((2 * hi / (wHi * b ^ 2)) / ξ) +
       min (1 / a - 1 / b) ((2 / a ^ 2) / ξ)) / ξ
    min (min zero (min first second)) pieces

/-- Every `‖trapezoidFourier a b wLo wHi ξ‖` is bounded by `trapezoidFourierEnvelope a b wLo wHi |ξ|`. -/
theorem norm_trapezoidFourier_le_envelope {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ trapezoidFourierEnvelope a b wLo wHi |ξ| := by
  unfold trapezoidFourierEnvelope
  by_cases h0 : ξ = 0
  · subst h0
    simp only [abs_zero, le_refl, ↓reduceIte]
    exact norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0
  · have habs_pos : 0 < |ξ| := abs_pos.mpr h0
    simp only [not_le.mpr habs_pos, ↓reduceIte]
    have h0' := norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab ξ
    have h1' := norm_trapezoidFourier_le_first hwLo hwHi hlo hab h0
    have h2' := norm_trapezoidFourier_le_second hwLo hwHi hlo hab h0
    have h3' := norm_trapezoidFourier_le_pieces hwLo hwHi hlo hab h0
    rw [← sq_abs ξ] at h2'
    exact le_min (le_min h0' (le_min h1' h2')) h3'

/-- `trapezoidFourierEnvelope` is nonnegative on `ℝ`. -/
theorem trapezoidFourierEnvelope_nonneg {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    0 ≤ trapezoidFourierEnvelope a b wLo wHi ξ := by
  by_cases h0 : ξ ≤ 0
  · unfold trapezoidFourierEnvelope
    simp only [h0, ↓reduceIte]
    exact (norm_nonneg _).trans (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0)
  · have hpos : 0 < ξ := not_le.mp h0
    have heq : |ξ| = ξ := abs_of_pos hpos
    rw [← heq]
    exact (norm_nonneg _).trans (norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab ξ)

/-- `trapezoidFourierEnvelope` is antitone on `[0, ∞)` (enabling both bin-left-endpoint bounds and
    cumulative Abel summation by parts). -/
theorem trapezoidFourierEnvelope_antitone {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) :
    trapezoidFourierEnvelope a b wLo wHi y ≤ trapezoidFourierEnvelope a b wLo wHi x := by
  by_cases hx0 : x ≤ 0
  · unfold trapezoidFourierEnvelope
    simp only [hx0, ↓reduceIte]
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte]; exact le_rfl
    · simp only [hy0, ↓reduceIte]
      exact (min_le_left _ _).trans (min_le_left _ _)
  · have hx_pos : 0 < x := not_le.mp hx0
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    unfold trapezoidFourierEnvelope
    simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, ↓reduceIte]
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have hvar_nn : 0 ≤
        ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
        ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
          (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) := by
      have h1 : 1 / a ^ 2 ≤ 1 / (a - wLo) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
      have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 :=
        one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
      have h3 : 1 / (b + wHi) ^ 2 ≤ 1 / b ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
      have hA : 0 ≤ (1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi := by positivity
      have hB : 0 ≤ (a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo :=
        div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
      have hC : 0 ≤ (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi :=
        div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
      linarith
    have hfirst : (2 / a) / y ≤ (2 / a) / x :=
      div_le_div_of_nonneg_left (by positivity) hx_pos hxy
    have hsecond :
        (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / y ^ 2 ≤
        (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / x ^ 2 :=
      div_le_div_of_nonneg_left hvar_nn (pow_pos hx_pos 2) (pow_le_pow_left₀ hx_pos.le hxy 2)
    have hp1 : min (1 / a) ((2 / (wLo * (a - wLo))) / y) ≤ min (1 / a) ((2 / (wLo * (a - wLo))) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp2 : min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) ≤
        min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp3 : min (1 / a - 1 / b) ((2 / a ^ 2) / y) ≤ min (1 / a - 1 / b) ((2 / a ^ 2) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp_nn : 0 ≤ min (1 / a) ((2 / (wLo * (a - wLo))) / y) +
        min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) +
        min (1 / a - 1 / b) ((2 / a ^ 2) / y) := by
      have h1 : 0 ≤ 1 / a - 1 / b := sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos hab)
      exact add_nonneg (add_nonneg (le_min (by positivity) (by positivity))
        (le_min (by positivity) (by positivity))) (le_min h1 (by positivity))
    have hpieces :
        (min (1 / a) ((2 / (wLo * (a - wLo))) / y) +
         min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) +
         min (1 / a - 1 / b) ((2 / a ^ 2) / y)) / y ≤
        (min (1 / a) ((2 / (wLo * (a - wLo))) / x) +
         min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / x) +
         min (1 / a - 1 / b) ((2 / a ^ 2) / x)) / x :=
      div_le_div₀ (by linarith) (by linarith) hx_pos hxy
    exact min_le_min (min_le_min le_rfl (min_le_min hfirst hsecond)) hpieces

/-- Best interval zero-count pair `(coeff, shiftLog)` on a bin of width `span` at centre distance
    `centre ≥ 0` under GRH Poisson density (`zero_interval_count`, lines 1299–1308 of
    `verify_42p83_to_661.py`). -/
def ValidZeroIntervalCoeff (α span centre coeff shiftLog : ℝ) : Prop :=
  ((α ^ 2 + (span / 2) ^ 2) / (2 * α) ≤ coeff ∧ Real.log (1 + centre / 4) ≤ shiftLog) ∨
  ∃ E : ℝ, 0 < E ∧ 0 < (314 / 100 : ℝ) - α / E - α / (span + E) ∧
    (span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E))) ≤ coeff ∧
    Real.log (1 + (centre + span / 2 + E) / 4) ≤ shiftLog

/-- Soundness of `ValidZeroIntervalCoeff` on any symmetric or one-sided interval of width `span`
    centered at `t ± centre` (both signs simultaneously!). -/
theorem zeroCount_le_of_validIntervalCoeff
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α span centre coeff shiftLog : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hspan : 0 ≤ span) (hcentre : 0 ≤ centre)
    (hval : ValidZeroIntervalCoeff α span centre coeff shiftLog)
    (t : ℝ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      (t + sgn * centre) - span / 2 ≤ ρ.im ∧ ρ.im ≤ (t + sgn * centre) + span / 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) := by
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hbase_nn : 0 ≤ Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) :=
    add_nonneg (add_nonneg (Real.log_nonneg hf1) (clampedGAlpha_nonneg α))
      (Real.log_nonneg (by linarith [abs_nonneg t]))
  have hshift_c : |sgn * centre| = centre := by
    rw [abs_mul, abs_of_nonneg hcentre]
    rcases hsgn with rfl | rfl <;> simp
  rcases hval with ⟨hc, hs⟩ | ⟨E, hE, hker, hc, hs⟩
  · have hpt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2 (t + sgn * centre) hspan S hS
    have hlog := log_four_add_shift_le t (sgn * centre)
    rw [hshift_c] at hlog
    have hfac_nn : 0 ≤ (α ^ 2 + (span / 2) ^ 2) / (2 * α) := by positivity
    have hsh_nn : 0 ≤ shiftLog := (Real.log_nonneg (by linarith)).trans hs
    refine hpt.trans ?_
    calc ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + sgn * centre|))
        ≤ ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ ≤ coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
  · have harc := zeroIntervalCount_arctan hGRH ψ hprim hψ hα1 hα2 (t + sgn * centre) hspan hE hker S hS
    have hlog : Real.log (4 + |t + sgn * centre| + span / 2 + E) ≤
        Real.log (4 + |t|) + Real.log (1 + (centre + span / 2 + E) / 4) := by
      have h1 : 4 + |t + sgn * centre| + span / 2 + E ≤
          (4 + |t|) * (1 + (centre + span / 2 + E) / 4) := by
        have htri : |t + sgn * centre| ≤ |t| + centre := by
          calc |t + sgn * centre| ≤ |t| + |sgn * centre| := abs_add_le _ _
            _ = |t| + centre := by rw [hshift_c]
        nlinarith [abs_nonneg t]
      have hpos1 : 0 < 4 + |t + sgn * centre| + span / 2 + E := by linarith [abs_nonneg (t + sgn * centre)]
      have hpos2 : 0 < 4 + |t| := by linarith [abs_nonneg t]
      have hpos3 : 0 < 1 + (centre + span / 2 + E) / 4 := by linarith
      exact (Real.log_le_log hpos1 h1).trans_eq (Real.log_mul hpos2.ne' hpos3.ne')
    have hfac_nn : 0 ≤ (span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E))) :=
      div_nonneg (by linarith) (by linarith)
    have hsh_nn : 0 ≤ shiftLog := (Real.log_nonneg (by linarith)).trans hs
    refine harc.trans ?_
    calc ((span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E)))) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + sgn * centre| + span / 2 + E))
        ≤ ((span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E)))) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ ≤ coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_right hc (by linarith)

/-- **Part 3C-1 — Fixed/Wide Bin Zero-Sum Bound (`trapezoidZeroSum_le_of_binPartition`)**:
    Given a central radius `r > 0` and a finite list of outer bins `(lo_k, hi_k, coeff_k, shift_k)`
    covering `[r, E + w]` (with `E ≥ 1`, `w > 0`), bounds the finite critical-line zero sum
    `∑ ρ ∈ S, m_ρ * ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖` under `hGRH` by the exact
    `zerokernel` `"fixed"` / `"wide"` formula! -/
theorem trapezoidZeroSum_le_of_binPartition
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {a b wLo wHi α r E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hE : 1 ≤ E) (hw : 0 < w)
    (bins : List (ℝ × ℝ × ℝ × ℝ))
    (hbins_valid : ∀ b4 ∈ bins,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2)
    (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1)
    (t : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let A := windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum +
      tailScale / E
    let B :=
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
      A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B := by
  intro lo hi jumps variation second factor tailScale A B
  set L : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hL_nn : 0 ≤ L := add_nonneg (add_nonneg (Real.log_nonneg hf1) (clampedGAlpha_nonneg α))
    (Real.log_nonneg (by linarith [abs_nonneg t]))
  -- Split `S` into central `|ρ.im - t| ≤ r`, middle `r < |ρ.im - t| < E + w`, and tail `E + w ≤ |ρ.im - t|`
  let S_cen := S.filter (fun ρ => |ρ.im - t| ≤ r)
  let S_mid := S.filter (fun ρ => r < |ρ.im - t| ∧ |ρ.im - t| < E + w)
  let S_tail := S.filter (fun ρ => E + w ≤ |ρ.im - t|)
  let g : ℂ → ℝ := fun ρ =>
    (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
  have hpart : ∑ ρ ∈ S, g ρ ≤ (∑ ρ ∈ S_cen, g ρ) + (∑ ρ ∈ S_mid, g ρ) + (∑ ρ ∈ S_tail, g ρ) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im - t| ≤ r) g).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r))
      (fun ρ => |ρ.im - t| < E + w) g).symm
    have hm_eq : (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r)).filter (fun ρ => |ρ.im - t| < E + w) = S_mid := by
      ext ρ; simp [S_mid, not_le, and_assoc]
    have ht_eq : (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r)).filter (fun ρ => ¬ |ρ.im - t| < E + w) ⊆ S_tail := by
      intro ρ hρ; simp only [S_tail, Finset.mem_filter, not_lt] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩
    rw [h1, h2, hm_eq]
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := g) ht_eq
      (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    linarith
  -- 1. Central bin `|ρ.im - t| ≤ r`
  have hcen : ∑ ρ ∈ S_cen, g ρ ≤ (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L := by
    have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2 t (by linarith : 0 ≤ 2 * r) S_cen
      (fun ρ hρ => by
        obtain ⟨hρS, habs⟩ := Finset.mem_filter.mp hρ
        have hlr := abs_le.mp habs
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, by linarith, by linarith⟩)
    rw [show 2 * r / 2 = r by ring] at hcnt
    have hwin_nn : 0 ≤ windowIntegral a b wLo wHi :=
      (norm_nonneg _).trans (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0)
    calc ∑ ρ ∈ S_cen, g ρ
        ≤ ∑ ρ ∈ S_cen, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            windowIntegral a b wLo wHi :=
          Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
            (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab _) (Nat.cast_nonneg _)
      _ = windowIntegral a b wLo wHi * ∑ ρ ∈ S_cen, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ windowIntegral a b wLo wHi * (((α ^ 2 + r ^ 2) / (2 * α)) * L) :=
          mul_le_mul_of_nonneg_left hcnt hwin_nn
      _ = (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L := by ring
  -- 2. Tail `E + w ≤ |ρ.im - t|` via `MellinSpectral.wideZeroBin_tail_bound`
  have hsec_nn : 0 ≤ second := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have h1 : 1 / a ^ 2 ≤ 1 / lo ^ 2 := one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
    have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
    have h3 : 1 / hi ^ 2 ≤ 1 / b ^ 2 := one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
    have hA : 0 ≤ jumps := by dsimp [jumps]; positivity
    have hB : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
    have hC : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
    dsimp [second, variation]; linarith
  have htail : ∑ ρ ∈ S_tail, g ρ ≤
      (tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
    have hwb := wideZeroBin_tail_bound hGRH ψ hprim hψ hα1 hα2 hE hw hsec_nn t S_tail
      (fun ρ hρ => by
        obtain ⟨hρS, hge⟩ := Finset.mem_filter.mp hρ
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, hge⟩)
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hwb
    have hge := (Finset.mem_filter.mp hρ).2
    have hne : ρ.im - t ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; linarith
    exact mul_le_mul_of_nonneg_left
      (norm_trapezoidFourier_le_second hwLo hwHi hlo hab hne) (Nat.cast_nonneg _)
  -- 3. Middle bins `r < |ρ.im - t| < E + w`
  have hmid : ∑ ρ ∈ S_mid, g ρ ≤
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum := by
    -- Each bin `b4 = (lo_k, hi_k, coeff_k, shift_k)` bounds the zeros with `lo_k ≤ |ρ.im - t| ≤ hi_k`
    have hbin_bd : ∀ b4 ∈ bins,
        ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ ≤
          (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2) := by
      intro b4 hb4
      obtain ⟨hb_lo, hb_le, hval⟩ := hbins_valid b4 hb4
      let S_bin := S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1)
      let S_pos := S_bin.filter (fun ρ => 0 ≤ ρ.im - t)
      let S_neg := S_bin.filter (fun ρ => ¬ 0 ≤ ρ.im - t)
      have hsp := (Finset.sum_filter_add_sum_filter_not S_bin (fun ρ => 0 ≤ ρ.im - t) g).symm
      rw [hsp]
      have henv_nn := trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab b4.1
      have hcnt_pos : ∑ ρ ∈ S_pos, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          b4.2.2.1 * (L + b4.2.2.2) :=
        zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) (by linarith) hval
          t 1 (Or.inl rfl) S_pos fun ρ hρ => by
            obtain ⟨hbin, hpos⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hmid_m, h1, h2⟩ := Finset.mem_filter.mp hbin
            rw [abs_of_nonneg hpos] at h1 h2
            exact ⟨(hS ρ (Finset.mem_filter.mp hmid_m).1).1, (hS ρ (Finset.mem_filter.mp hmid_m).1).2,
              by linarith, by linarith⟩
      have hcnt_neg : ∑ ρ ∈ S_neg, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          b4.2.2.1 * (L + b4.2.2.2) :=
        zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) (by linarith) hval
          t (-1) (Or.inr rfl) S_neg fun ρ hρ => by
            obtain ⟨hbin, hneg⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hmid_m, h1, h2⟩ := Finset.mem_filter.mp hbin
            rw [abs_of_neg (not_le.mp hneg)] at h1 h2
            exact ⟨(hS ρ (Finset.mem_filter.mp hmid_m).1).1, (hS ρ (Finset.mem_filter.mp hmid_m).1).2,
              by linarith, by linarith⟩
      have hbound_side : ∀ T : Finset ℂ, T ⊆ S_bin →
          ∑ ρ ∈ T, g ρ ≤ trapezoidFourierEnvelope a b wLo wHi b4.1 *
            ∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        intro T hT
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have h1 : b4.1 ≤ |ρ.im - t| := (Finset.mem_filter.mp (hT hρ)).2.1
        have henv := (norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab (ρ.im - t)).trans
          (trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab hb_lo h1)
        rw [mul_comm (trapezoidFourierEnvelope a b wLo wHi b4.1)]
        exact mul_le_mul_of_nonneg_left henv (Nat.cast_nonneg _)
      have hp_le := (hbound_side S_pos (Finset.filter_subset _ _)).trans
        (mul_le_mul_of_nonneg_left hcnt_pos henv_nn)
      have hn_le := (hbound_side S_neg (Finset.filter_subset _ _)).trans
        (mul_le_mul_of_nonneg_left hcnt_neg henv_nn)
      linarith
    -- Cover `S_mid` by the bins list
    have hcov_sum :
        ∑ ρ ∈ S_mid, g ρ ≤
          (bins.map fun b4 => ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum := by
      have haux : ∀ (l : List (ℝ × ℝ × ℝ × ℝ)) (T : Finset ℂ),
          (∀ ρ ∈ T, ∃ b4 ∈ l, b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1) →
          ∑ ρ ∈ T, g ρ ≤
            (l.map fun b4 => ∑ ρ ∈ T.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum := by
        intro l
        induction l with
        | nil =>
          intro T hcov
          have hT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ => by
            obtain ⟨_, hb, _⟩ := hcov ρ hρ; simp at hb
          simp [hT]
        | cons b4 rest ih =>
          intro T hcov
          simp only [List.map_cons, List.sum_cons]
          let T1 := T.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1)
          let T2 := T.filter (fun ρ => ¬ (b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1))
          rw [← Finset.sum_filter_add_sum_filter_not T (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1) g]
          refine add_le_add le_rfl ?_
          have hT2 := ih T2 fun ρ hρ => by
            obtain ⟨hρT, hnot⟩ := Finset.mem_filter.mp hρ
            obtain ⟨b4', hb4', hbounds⟩ := hcov ρ hρT
            rcases List.mem_cons.mp hb4' with rfl | hrest
            · exact absurd hbounds hnot
            · exact ⟨b4', hrest, hbounds⟩
          refine hT2.trans ?_
          clear hT2 ih hcov
          induction rest with
          | nil => simp
          | cons b5 tl iht =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => by
              simp only [T2, Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩)
              (fun _ _ _ => by dsimp [g]; positivity)) iht
      exact haux bins S_mid fun ρ hρ =>
        hbins_cover |ρ.im - t| (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2
    have hlist_le :
        (bins.map fun b4 => ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum ≤
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2)).sum := by
      clear hcov_sum hbins_cover
      induction bins with
      | nil => simp
      | cons b4 tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hbin_bd b4 (by simp))
          (ih (fun b5 hb5 => hbins_valid b5 (List.mem_cons_of_mem _ hb5))
            (fun b5 hb5 => hbin_bd b5 (List.mem_cons_of_mem _ hb5)))
    have hlist_split :
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2)).sum =
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum := by
      clear hlist_le hcov_sum hbin_bd hbins_valid hbins_cover
      induction bins with
      | nil => simp
      | cons b4 tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hcov_sum.trans (hlist_le.trans_eq hlist_split)
  have htot :
      (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L +
      ((bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
       (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum) +
      ((tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))) =
      A * L + B := by
    dsimp [A, B]; ring
  linarith

/-- **Part 3C-2 — Cumulative Abel-Summation Zero-Sum Bound (`trapezoidZeroSum_le_of_cumulativeBins`)**:
    Given an increasing list of cumulative radii `0 = r_0 < r_1 < ... < r_M = E + w` (matching
    `zerokernel(..., mode="cumulative")`, lines 1317–1323 & 1368–1374 of `verify_42p83_to_661.py`),
    applies exact Abel summation by parts with `trapezoidFourierEnvelope_antitone` and bounds
    the finite critical-line zero sum under `hGRH`! -/
theorem trapezoidZeroSum_le_of_cumulativeBins
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {a b wLo wHi α E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hE : 1 ≤ E) (hw : 0 < w)
    (n : ℕ) (hn : 1 ≤ n)
    (edges : Fin (n + 1) → ℝ)
    (hedge0 : edges 0 = 0)
    (hedge_mono : Monotone edges)
    (hedge_end : E + w ≤ edges (Fin.last n))
    (coeff shift : Fin n → ℝ)
    (hvalid : ∀ i : Fin n,
      ValidZeroIntervalCoeff α (2 * edges i.succ) 0 (coeff i) (shift i))
    (t : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let h_val : Fin (n + 1) → ℝ := fun j =>
      if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edges j) else 0
    let A := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) + tailScale / E
    let B := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
      A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B := by
  intro lo hi jumps variation second factor tailScale h_val A B
  set L : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  let g : ℂ → ℝ := fun ρ =>
    (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
  let S_in := S.filter (fun ρ => |ρ.im - t| < E + w)
  let S_tail := S.filter (fun ρ => E + w ≤ |ρ.im - t|)
  have hpart : ∑ ρ ∈ S, g ρ = (∑ ρ ∈ S_in, g ρ) + (∑ ρ ∈ S_tail, g ρ) := by
    have h := (Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im - t| < E + w) g).symm
    rw [h]; congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ρ; simp only [S_tail, Finset.mem_filter, not_lt]
  -- Nonnegativity of `h_val i.castSucc - h_val i.succ`
  have hdiff_nn : ∀ i : Fin n, 0 ≤ h_val i.castSucc - h_val i.succ := by
    intro i
    dsimp only [h_val]
    have hi_lt : (i.castSucc : ℕ) < n := i.isLt
    simp only [hi_lt, ↓reduceIte]
    by_cases hsucc : (i.succ : ℕ) < n
    · simp only [hsucc, ↓reduceIte]
      have h0 : 0 ≤ edges i.castSucc := by
        rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
      have hle : edges i.castSucc ≤ edges i.succ := hedge_mono (Fin.le_of_lt i.castSucc_lt_succ)
      linarith [trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab h0 hle]
    · simp only [hsucc, ↓reduceIte, sub_zero]
      exact trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab (edges i.castSucc)
  -- Pointwise Abel telescoping for every `ρ ∈ S_in`:
  -- `‖trapezoidFourier(ρ.im - t)‖ ≤ ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * 1_{|ρ.im - t| ≤ edges i.succ}`
  have hpt_abel : ∀ ρ ∈ S_in,
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
        ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
          (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
    intro ρ hρ
    have hlt_end : |ρ.im - t| < edges (Fin.last n) := lt_of_lt_of_le (Finset.mem_filter.mp hρ).2 hedge_end
    -- Find first `i₀ : Fin n` with `|ρ.im - t| ≤ edges i₀.succ`
    have hex : ∃ k : ℕ, ∃ hk : k < n, |ρ.im - t| ≤ edges ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
      ⟨n - 1, by lia, by
        have hlast : (⟨n - 1 + 1, Nat.succ_lt_succ (by lia : n - 1 < n)⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp; lia
        rw [hlast]; exact hlt_end.le⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    obtain ⟨hk₀_lt, hk₀_le⟩ := hk₀_spec
    let i₀ : Fin n := ⟨k₀, hk₀_lt⟩
    -- `edges i₀.castSucc ≤ |ρ.im - t|`
    have hge_prev : edges i₀.castSucc ≤ |ρ.im - t| := by
      by_cases hk0 : k₀ = 0
      · have : i₀.castSucc = 0 := by ext; simp [i₀, hk0]
        rw [this, hedge0]; exact abs_nonneg _
      · have hprev_lt : k₀ - 1 < k₀ := by lia
        have hnot := Nat.find_min hex hprev_lt
        push Not at hnot
        have h1 := hnot (by lia)
        have heq : (⟨k₀ - 1 + 1, Nat.succ_lt_succ (by lia : k₀ - 1 < n)⟩ : Fin (n + 1)) = i₀.castSucc := by
          ext; simp [i₀]; lia
        rw [heq] at h1
        exact h1.le
    -- Telescoping sum from `i₀` to `n - 1` equals `h_val i₀.castSucc - h_val (Fin.last n) = h_val i₀.castSucc`
    have hge_h : h_val i₀.castSucc ≤
        ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
          (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
      have htel :
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
            (h_val i.castSucc - h_val i.succ) = h_val i₀.castSucc := by
        let Hseq : ℕ → ℝ := fun j => if hj : k₀ + j < n + 1 then h_val ⟨k₀ + j, hj⟩ else 0
        have hrew :
            ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ) =
            ∑ m ∈ Finset.range (n - k₀), (Hseq m - Hseq (m + 1)) := by
          refine Finset.sum_nbij (fun i => i.val - k₀) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := i.isLt; lia)
          · intro a ha b hb h
            have ha' : k₀ ≤ a.val := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' : k₀ ≤ b.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            ext; lia
          · intro m hm
            have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
            exact ⟨⟨k₀ + m, by lia⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₀]⟩),
              by simp⟩
          · intro i hi
            have hi' : k₀ ≤ i.val := (Finset.mem_filter.mp hi).2
            have h1 : k₀ + (i.val - k₀) < n + 1 := by have := i.isLt; lia
            have h2 : k₀ + (i.val - k₀ + 1) < n + 1 := by have := i.isLt; lia
            dsimp [Hseq]
            simp only [h1, h2, ↓reduceDIte]
            have he1 : (⟨k₀ + (i.val - k₀), h1⟩ : Fin (n + 1)) = i.castSucc := by ext; simp; lia
            have he2 : (⟨k₀ + (i.val - k₀ + 1), h2⟩ : Fin (n + 1)) = i.succ := by ext; simp; lia
            rw [he1, he2]
        rw [hrew]
        have hsum_neg :
            ∑ m ∈ Finset.range (n - k₀), (Hseq m - Hseq (m + 1)) =
            -(∑ m ∈ Finset.range (n - k₀), (Hseq (m + 1) - Hseq m)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hsum_neg, Finset.sum_range_sub Hseq (n - k₀)]
        have h2 : k₀ + (n - k₀) < n + 1 := by lia
        have h1 : k₀ < n + 1 := by lia
        dsimp [Hseq]
        simp only [h2, h1, ↓reduceDIte]
        have hlast_z : h_val ⟨k₀ + (n - k₀), h2⟩ = 0 := by
          dsimp [h_val]; have hnot : ¬ (k₀ + (n - k₀) < n) := by lia
          simp [hnot]
        have hfirst_eq : (⟨k₀, h1⟩ : Fin (n + 1)) = i₀.castSucc := by ext; simp [i₀]
        rw [hlast_z, hfirst_eq]; ring
      rw [← htel]
      calc ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ)
          = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ) *
                (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_ge : i₀ ≤ i := (Finset.mem_filter.mp hi).2
            have hle_i : |ρ.im - t| ≤ edges i.succ := hk₀_le.trans (hedge_mono (Fin.succ_le_succ_iff.mpr hi_ge))
            simp [hle_i]
        _ ≤ ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
              (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (hdiff_nn i) (by split_ifs <;> linarith))
    have h0_prev : 0 ≤ edges i₀.castSucc := by rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
    have hhi₀ : h_val i₀.castSucc = trapezoidFourierEnvelope a b wLo wHi (edges i₀.castSucc) := by
      dsimp [h_val]; simp [i₀.isLt]
    calc ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
        ≤ trapezoidFourierEnvelope a b wLo wHi |ρ.im - t| :=
          norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab (ρ.im - t)
      _ ≤ trapezoidFourierEnvelope a b wLo wHi (edges i₀.castSucc) :=
          trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab h0_prev hge_prev
      _ = h_val i₀.castSucc := hhi₀.symm
      _ ≤ _ := hge_h
  -- Swap sum over `ρ ∈ S_in` and `i : Fin n`, applying `zeroCount_le_of_validIntervalCoeff` at `centre = 0`
  have hin : ∑ ρ ∈ S_in, g ρ ≤
      (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
      (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) := by
    calc ∑ ρ ∈ S_in, g ρ
        ≤ ∑ ρ ∈ S_in, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
              (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt_abel ρ hρ) (Nat.cast_nonneg _)
      _ = ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
            ∑ ρ ∈ S_in.filter (fun ρ => |ρ.im - t| ≤ edges i.succ),
              (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      _ ≤ ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * (coeff i * (L + shift i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hdiff_nn i)
          have h0_succ : 0 ≤ edges i.succ := by rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
          exact zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) le_rfl
            (hvalid i) t 1 (Or.inl rfl) (S_in.filter (fun ρ => |ρ.im - t| ≤ edges i.succ))
            fun ρ hρ => by
              obtain ⟨hρin, habs⟩ := Finset.mem_filter.mp hρ
              have hρS := (Finset.mem_filter.mp hρin).1
              have hlr := abs_le.mp habs
              exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, by linarith, by linarith⟩
      _ = (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
          (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- Tail bound via `wideZeroBin_tail_bound`
  have hsec_nn : 0 ≤ second := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have h1 : 1 / a ^ 2 ≤ 1 / lo ^ 2 := one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
    have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
    have h3 : 1 / hi ^ 2 ≤ 1 / b ^ 2 := one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
    have hA : 0 ≤ jumps := by dsimp [jumps]; positivity
    have hB : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
    have hC : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
    dsimp [second, variation]; linarith
  have htail : ∑ ρ ∈ S_tail, g ρ ≤
      (tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
    have hwb := wideZeroBin_tail_bound hGRH ψ hprim hψ hα1 hα2 hE hw hsec_nn t S_tail
      (fun ρ hρ => by
        obtain ⟨hρS, hge⟩ := Finset.mem_filter.mp hρ
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, hge⟩)
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hwb
    have hge := (Finset.mem_filter.mp hρ).2
    have hne : ρ.im - t ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; linarith
    exact mul_le_mul_of_nonneg_left
      (norm_trapezoidFourier_le_second hwLo hwHi hlo hab hne) (Nat.cast_nonneg _)
  have htot :
      ((∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
       (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i)) +
      ((tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))) =
      A * L + B := by
    dsimp [A, B]; ring
  rw [hpart]; linarith

/-! ### Part 3B: Exact Trapezoid Mellin–Weil Explicit Formula under GRH -/

/-- Entire Laplace–Mellin transform of `trapezoidWindow a b wLo wHi u / u` on `[a - wLo, b + wHi]`:
    `trapezoidLaplace a b wLo wHi z = ∫_{a - wLo}^{b + wHi} (w(u) / u) * exp(z * u) du`. -/
def trapezoidLaplace (a b wLo wHi : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (a - wLo)..(b + wHi),
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))

theorem trapezoidLaplace_I_mul (a b wLo wHi ξ : ℝ) :
    trapezoidLaplace a b wLo wHi (I * (ξ : ℂ)) = trapezoidFourier a b wLo wHi ξ := rfl

/-- 0th-order complex strip bound on `trapezoidLaplace`:
    `‖trapezoidLaplace a b wLo wHi z‖ ≤ windowIntegral a b wLo wHi * exp (max (z.re * lo) (z.re * hi))`. -/
theorem norm_trapezoidLaplace_le_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (z : ℂ) :
    ‖trapezoidLaplace a b wLo wHi z‖ ≤
      windowIntegral a b wLo wHi * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
  have hle : a - wLo ≤ b + wHi := by linarith
  have hint_win : IntervalIntegrable (fun u : ℝ => trapezoidWindow a b wLo wHi u / u) volume (a - wLo) (b + wHi) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    linarith [hu.1]
  have hbound : ∀ u ∈ Set.Ioc (a - wLo) (b + wHi),
      ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
        (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans hlo hu.1
    have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
      div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
    by_cases hzr : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left hu.2 hzr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hu.1.le (le_of_not_ge hzr)).trans (le_max_left _ _)
  have hcont_w : ContinuousOn (fun u : ℝ => trapezoidWindow a b wLo wHi u / u)
      (Set.uIcc (a - wLo) (b + wHi)) :=
    (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
      rw [Set.uIcc_of_le hle] at hu; linarith [hu.1]
  have hcont_int : ContinuousOn
      (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
      (Set.uIcc (a - wLo) (b + wHi)) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont_w).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))))
      volume (a - wLo) (b + wHi) := hint_win.mul_const _
  calc ‖trapezoidLaplace a b wLo wHi z‖
      ≤ ∫ u in (a - wLo)..(b + wHi),
          ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ u in (a - wLo)..(b + wHi),
          (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
        refine intervalIntegral.integral_mono_on hle hcont_int.norm.intervalIntegrable hint_rhs fun u hu => ?_
        by_cases hu_eq : u = a - wLo
        · subst hu_eq; simp [trapezoidWindow_eq_zero_of_le le_rfl]
        · exact hbound u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_eq), hu.2⟩
    _ = (∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u) *
          Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) :=
        intervalIntegral.integral_mul_const _ _
    _ = windowIntegral a b wLo wHi * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
        rw [integral_trapezoidWindow_div_eq hwLo hwHi hlo hab]

/-- Complex integration by parts against `exp (z * u)` for `z ≠ 0`. -/
private lemma ibp_exp_complex {p q : ℝ} (_hpq : p ≤ q) {z : ℂ} (hz : z ≠ 0)
    (f f' : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.uIcc p q, HasDerivAt f (f' u) u)
    (hcont' : ContinuousOn f' (Set.uIcc p q)) :
    ∫ u in p..q, (f u : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((f q : ℂ) * Complex.exp (z * (q : ℂ)) - (f p : ℂ) * Complex.exp (z * (p : ℂ))) -
        ∫ u in p..q, (f' u : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
  have hprod : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => (f t : ℂ) * Complex.exp (z * (t : ℂ)))
        ((f' u : ℂ) * Complex.exp (z * (u : ℂ)) +
          z * ((f u : ℂ) * Complex.exp (z * (u : ℂ)))) u := by
    intro u hu
    have hfC : HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' u : ℂ) u := (hderiv u hu).ofReal_comp
    have hzu : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)))
        (Complex.exp (z * (u : ℂ)) * z) u := hzu.cexp
    refine (hfC.fun_mul hexp).congr_deriv ?_
    ring
  have hcont_f : ContinuousOn (fun t : ℝ => (f t : ℂ)) (Set.uIcc p q) :=
    Complex.continuous_ofReal.comp_continuousOn (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
  have hcont_f' : ContinuousOn (fun t : ℝ => (f' t : ℂ)) (Set.uIcc p q) :=
    Complex.continuous_ofReal.comp_continuousOn hcont'
  have hcont_exp : ContinuousOn (fun t : ℝ => Complex.exp (z * (t : ℂ))) (Set.uIcc p q) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hi1 : IntervalIntegrable (fun u : ℝ => (f' u : ℂ) * Complex.exp (z * (u : ℂ))) volume p q :=
    (hcont_f'.mul hcont_exp).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) volume p q :=
    (hcont_f.mul hcont_exp).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add (hi2.const_mul z))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul z), intervalIntegral.integral_const_mul] at hftc
  have hsolve : z * ∫ u in p..q, (f u : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((f q : ℂ) * Complex.exp (z * (q : ℂ)) - (f p : ℂ) * Complex.exp (z * (p : ℂ))) -
        ∫ u in p..q, (f' u : ℂ) * Complex.exp (z * (u : ℂ)) := by
    linear_combination hftc
  exact eq_div_of_mul_eq hz (by rw [mul_comm]; exact hsolve)

private lemma trapezoidLaplace_ibp_one {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {z : ℂ} (hz : z ≠ 0) :
    trapezoidLaplace a b wLo wHi z =
      -((∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) +
        (∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) +
        (∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))) / z := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hle1 : a - wLo ≤ a := by linarith
  have hle3 : b ≤ b + wHi := by linarith
  have hcont_int : ∀ p q : ℝ, a - wLo ≤ p → p ≤ q →
      IntervalIntegrable
        (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
        volume p q := fun p q hp hpq => by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
        rw [Set.uIcc_of_le hpq] at hu; dsimp only [id]; linarith [hu.1])).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).intervalIntegrable
  unfold trapezoidLaplace
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_int (a - wLo) a le_rfl hle1)
      (hcont_int a (b + wHi) hle1 (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont_int a b hle1 hab)
      (hcont_int b (b + wHi) (by linarith) hle3)]
  -- Piece 1: `[a - wLo, a]`
  have hP1 : ∫ u in (a - wLo)..a,
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((1 / a : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in (a - wLo)..a,
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in (a - wLo)..a, (((u - (a - wLo)) / (wLo * u) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle1] at hu
      rw [trapezoidWindow_eq_left_ramp hwLo hab hu.1 hu.2]; congr 2; ring
    rw [hcongr]
    have hibp := ibp_exp_complex hle1 hz (fun u => (u - (a - wLo)) / (wLo * u))
      (fun u => (a - wLo) / (wLo * u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := ((hasDerivAt_id u).sub_const (a - wLo)).fun_div
          ((hasDerivAt_id u).const_mul wLo) (mul_ne_zero hwLo.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).continuousWithinAt)
    rw [hibp]
    have ha_val : (a - (a - wLo)) / (wLo * a) = 1 / a := by field_simp [hwLo.ne', ha_pos.ne']; ring
    have hlo_val : (a - wLo - (a - wLo)) / (wLo * (a - wLo)) = 0 := by simp
    rw [ha_val, hlo_val, Complex.ofReal_zero, zero_mul, sub_zero]
  -- Piece 2: `[a, b]`
  have hP2 : ∫ u in a..b,
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((1 / b : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) - ((1 / a : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) -
        ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in a..b,
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in a..b, ((1 / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      rw [trapezoidWindow_eq_one_of_mem_Icc hwLo hu.1 hu.2]
    rw [hcongr]
    exact ibp_exp_complex hab hz (fun u => 1 / u) (fun u => -(1 / u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        simpa [one_div] using hasDerivAt_inv hu0)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).neg.continuousWithinAt)
  -- Piece 3: `[b, b + wHi]`
  have hP3 : ∫ u in b..(b + wHi),
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (-(((1 / b : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) -
        ∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in b..(b + wHi),
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in b..(b + wHi), (((b + wHi - u) / (wHi * u) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle3] at hu
      rw [trapezoidWindow_eq_right_ramp hwLo hwHi hab hu.1 hu.2]; congr 2; ring
    rw [hcongr]
    have hibp := ibp_exp_complex hle3 hz (fun u => (b + wHi - u) / (wHi * u))
      (fun u => -((b + wHi) / (wHi * u ^ 2)))
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := ((hasDerivAt_const u (b + wHi)).fun_sub (hasDerivAt_id u)).fun_div
          ((hasDerivAt_id u).const_mul wHi) (mul_ne_zero hwHi.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).neg.continuousWithinAt)
    rw [hibp]
    have hb_val : (b + wHi - b) / (wHi * b) = 1 / b := by field_simp [hwHi.ne', hb_pos.ne']; ring
    have hhi_val : (b + wHi - (b + wHi)) / (wHi * (b + wHi)) = 0 := by simp
    rw [hb_val, hhi_val, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hP1, hP2, hP3]; ring

private lemma integral_inv_cube_Icc_sw {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (2 : ℝ) / u ^ 3 = 1 / p ^ 2 - 1 / q ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t ^ 2)) ((2 : ℝ) / u ^ 3) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    have h := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    refine h.neg.congr_deriv ?_
    field_simp [hu0]; ring
  have hint : IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u ^ 3) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 3)
      (pow_ne_zero 3 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

/-- 2nd-order complex strip decay bound for `trapezoidLaplace`:
    `‖trapezoidLaplace a b wLo wHi z‖ ≤ (jumps + variation) * exp (max (z.re * lo) (z.re * hi)) / ‖z‖ ^ 2`. -/
theorem norm_trapezoidLaplace_le_inv_sq {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {z : ℂ} (hz : z ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    ‖trapezoidLaplace a b wLo wHi z‖ ≤
      (jumps + variation) * Real.exp (max (z.re * lo) (z.re * hi)) / ‖z‖ ^ 2 := by
  intro lo hi jumps variation
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  set E : ℝ := Real.exp (max (z.re * lo) (z.re * hi))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_le : ∀ u : ℝ, lo ≤ u → u ≤ hi → ‖Complex.exp (z * (u : ℂ))‖ ≤ E := by
    intro u h1 h2
    rw [Complex.norm_exp]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    by_cases hzr : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left h2 hzr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h1 (le_of_not_ge hzr)).trans (le_max_left _ _)
  have hI1 : ∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) -
        ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hibp := ibp_exp_complex (by dsimp [lo]; linarith : lo ≤ a) hz
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := (hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))
        refine hd.congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
    have hlo_simp : lo / (wLo * lo ^ 2) = 1 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    simpa [hlo_simp] using hibp
  have hI2 : ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
        ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    exact ibp_exp_complex hab hz (fun u => -(1 / u ^ 2)) (fun u => 2 / u ^ 3)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        have hd := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
        refine hd.neg.congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).continuousWithinAt)
  have hI3 : ∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
        ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) -
        ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hibp := ibp_exp_complex (by dsimp [hi]; linarith : b ≤ hi) hz
      (fun u => -(hi / (wHi * u ^ 2))) (fun u => 2 * hi / (wHi * u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := (hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))
        refine hd.neg.congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).continuousWithinAt)
    have hhi_simp : -(hi / (wHi * hi ^ 2)) = -(1 / (wHi * hi)) := by field_simp [hwHi.ne', hhi_pos.ne']
    simpa [hhi_simp] using hibp
  have hjump_a : lo / (wLo * a ^ 2) + 1 / a ^ 2 = 1 / (wLo * a) := by
    dsimp [lo]; field_simp [hwLo.ne', ha_pos.ne']; ring
  have hjump_b : -(1 / b ^ 2) + hi / (wHi * b ^ 2) = 1 / (wHi * b) := by
    dsimp [hi]; field_simp [hwHi.ne', hb_pos.ne']; ring
  have htot := trapezoidLaplace_ibp_one hwLo hwHi hlo hab hz
  rw [htot, hI1, hI2, hI3]
  set J1 : ℂ := ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  set J2 : ℂ := ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  set J3 : ℂ := ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  have hcomb :
      -(((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) - J1) / z +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) - J2) / z +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) - J3) / z) / z =
      -(((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ)) +
        ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
        ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) - J1 - J2 - J3) / z ^ 2 := by
    have hca : (((lo / (wLo * a ^ 2) : ℝ) : ℂ) - ((-(1 / a ^ 2) : ℝ) : ℂ)) = ((1 / (wLo * a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_a]
    have hcb : (((-(1 / b ^ 2) : ℝ) : ℂ) - ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ)) = ((1 / (wHi * b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_b]
    have hdiv' : ∀ A B C : ℂ, -(A / z + B / z + C / z) / z = -(A + B + C) / z ^ 2 := fun A B C => by
      field_simp [hz]
    have hneg_hi : (((-(1 / (wHi * hi)) : ℝ) : ℂ)) = -((1 / (wHi * hi) : ℝ) : ℂ) := Complex.ofReal_neg _
    have hnum :
        ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) - J1) +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) - J2) +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) - J3) =
        ((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ)) +
          ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) - J1 - J2 - J3 := by
      rw [← hca, ← hcb, hneg_hi]
      ring
    rw [hdiv', hnum]
  rw [hcomb, norm_div, norm_neg, norm_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ‖z‖)
  -- Helper to bound `∫_p^q (c / u^3) * exp(z * u)`
  have hvar_piece : ∀ {p q c : ℝ}, lo ≤ p → p ≤ q → q ≤ hi → 0 ≤ c →
      ‖∫ u in p..q, ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
        c * (1 / p ^ 2 - 1 / q ^ 2) * E := by
    intro p q c hp hpq hq hc
    have hp_pos : 0 < p := lt_of_lt_of_le hlo hp
    have hcont_c : ContinuousOn (fun u : ℝ => ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
        (Set.uIcc p q) := by
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      intro u hu; rw [Set.uIcc_of_le hpq] at hu
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (lt_of_lt_of_le hp_pos hu.1).ne'))).continuousWithinAt
    have hcont_r : ContinuousOn (fun u : ℝ => (c * E) * (2 / u ^ 3)) (Set.uIcc p q) := by
      intro u hu; rw [Set.uIcc_of_le hpq] at hu
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (lt_of_lt_of_le hp_pos hu.1).ne'))).continuousWithinAt
    calc ‖∫ u in p..q, ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖
        ≤ ∫ u in p..q, ‖((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpq
      _ ≤ ∫ u in p..q, (c * E) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_mono_on hpq hcont_c.norm.intervalIntegrable
            hcont_r.intervalIntegrable fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hp_pos hu.1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have he := hexp_le u (hp.trans hu.1) (hu.2.trans hq)
          have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ c * (2 / u ^ 3) by positivity)
          linarith
      _ = (c * E) * (∫ u in p..q, (2 : ℝ) / u ^ 3) := intervalIntegral.integral_const_mul _ _
      _ = c * (1 / p ^ 2 - 1 / q ^ 2) * E := by rw [integral_inv_cube_Icc_sw hp_pos hpq]; ring
  have hJ1 : ‖((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))‖ ≤ (1 / (wLo * a)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le a (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)) (by positivity)
  have hJ2 : ‖((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))‖ ≤ (1 / (wLo * lo)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le lo le_rfl (by dsimp [lo, hi]; linarith)) (by positivity)
  have hJ3 : ‖((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))‖ ≤ (1 / (wHi * b)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le b (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)) (by positivity)
  have hJ4 : ‖((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ))‖ ≤ (1 / (wHi * hi)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le hi (by dsimp [lo, hi]; linarith) le_rfl) (by positivity)
  have hV1 : ‖∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) * E := by
    have hneg : (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        -(∫ u in lo..a, (((lo / wLo) * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← neg_mul, ← Complex.ofReal_neg]; congr 2; ring
    rw [hneg, norm_neg]
    exact hvar_piece le_rfl (by dsimp [lo]; linarith) (by dsimp [hi]; linarith) (by positivity)
  have hV2 : ‖∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      1 * (1 / a ^ 2 - 1 / b ^ 2) * E := by
    have hrew : (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        ∫ u in a..b, ((1 * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => by simp
    rw [hrew]
    exact hvar_piece (by dsimp [lo]; linarith) hab (by dsimp [hi]; linarith) zero_le_one
  have hV3 : ‖∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) * E := by
    have hrew : (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        ∫ u in b..hi, (((hi / wHi) * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 2; ring
    rw [hrew]
    exact hvar_piece (by dsimp [lo]; linarith) (by dsimp [hi]; linarith) le_rfl (by positivity)
  have htri : ∀ x1 x2 x3 x4 x5 x6 x7 : ℂ,
      ‖x1 - x2 + x3 - x4 - x5 - x6 - x7‖ ≤
        ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := fun x1 x2 x3 x4 x5 x6 x7 => by
    calc ‖x1 - x2 + x3 - x4 - x5 - x6 - x7‖
        ≤ ‖x1 - x2 + x3 - x4 - x5 - x6‖ + ‖x7‖ := norm_sub_le _ _
      _ ≤ ‖x1 - x2 + x3 - x4 - x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3 - x4 - x5) x6]
      _ ≤ ‖x1 - x2 + x3 - x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3 - x4) x5]
      _ ≤ ‖x1 - x2 + x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3) x4]
      _ ≤ ‖x1 - x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_add_le (x1 - x2) x3]
      _ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le x1 x2]
  have halg :
      (1 / (wLo * a)) * E + (1 / (wLo * lo)) * E + (1 / (wHi * b)) * E + (1 / (wHi * hi)) * E +
        (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) * E + 1 * (1 / a ^ 2 - 1 / b ^ 2) * E +
        (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) * E =
      (jumps + variation) * E := by
    dsimp [jumps, variation]; ring
  exact (htri _ _ _ _ _ _ _).trans (by linarith [hJ1, hJ2, hJ3, hJ4, hV1, hV2, hV3, halg])

/-- `trapezoidLaplace a b wLo wHi` is an entire function of `z : ℂ`. -/
theorem differentiable_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    Differentiable ℂ (trapezoidLaplace a b wLo wHi) := by
  intro z₀
  have hle : a - wLo ≤ b + wHi := by linarith
  have hhi_pos : 0 < b + wHi := by linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (a - wLo) (b + wHi))
  let F : ℂ → ℝ → ℂ := fun z u =>
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z u =>
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * ((u : ℂ) * Complex.exp (z * (u : ℂ)))
  let C : ℝ := (1 / (a - wLo)) * (b + wHi) * Real.exp ((‖z₀‖ + 1) * (b + wHi))
  have hcont_w : ContinuousOn (fun u : ℝ => trapezoidWindow a b wLo wHi u / u)
      (Set.Icc (a - wLo) (b + wHi)) :=
    (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
      linarith [hu.1]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ := Eventually.of_forall fun z => by
    have hc : ContinuousOn (F z) (Set.Ioc (a - wLo) (b + wHi)) :=
      ((Complex.continuous_ofReal.comp_continuousOn (hcont_w.mono Set.Ioc_subset_Icc_self)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) μ := by
    have hc : ContinuousOn (F z₀) (Set.Icc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_w).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hc : ContinuousOn (F' z₀) (Set.Ioc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn (hcont_w.mono Set.Ioc_subset_Icc_self)).mul
        (Complex.continuous_ofReal.continuousOn.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu z hz => ?_
    have hu_pos : 0 < u := lt_trans hlo hu.1
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := norm_sub_le (z - z₀) (-z₀)
      simpa using (norm_add_le (z - z₀) z₀).trans (by linarith)
    have hw_le : trapezoidWindow a b wLo wHi u / u ≤ 1 / (a - wLo) := by
      calc trapezoidWindow a b wLo wHi u / u
          ≤ 1 / u := div_le_div_of_nonneg_right (trapezoidWindow_le_one _ _ _ _ _) hu_pos.le
        _ ≤ 1 / (a - wLo) := one_div_le_one_div_of_le hlo hu.1.le
    have hre_le : (z * (u : ℂ)).re ≤ (‖z₀‖ + 1) * (b + wHi) := by
      have h1 : (z * (u : ℂ)).re = z.re * u := by simp
      rw [h1]
      have h2 : z.re ≤ ‖z₀‖ + 1 := (Complex.re_le_norm z).trans hz_norm
      calc z.re * u ≤ (‖z₀‖ + 1) * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
        _ ≤ (‖z₀‖ + 1) * (b + wHi) := mul_le_mul_of_nonneg_left hu.2 (by positivity)
    dsimp [F', C]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le),
      Real.norm_of_nonneg hu_pos.le, Complex.norm_exp]
    have hmul1 : (trapezoidWindow a b wLo wHi u / u) * u ≤ (1 / (a - wLo)) * (b + wHi) :=
      mul_le_mul hw_le hu.2 hu_pos.le (by positivity)
    have hexp_b : Real.exp (z * (u : ℂ)).re ≤ Real.exp ((‖z₀‖ + 1) * (b + wHi)) :=
      Real.exp_le_exp.mpr hre_le
    calc (trapezoidWindow a b wLo wHi u / u) * (u * Real.exp (z * (u : ℂ)).re)
        = ((trapezoidWindow a b wLo wHi u / u) * u) * Real.exp (z * (u : ℂ)).re := by ring
      _ ≤ ((1 / (a - wLo)) * (b + wHi)) * Real.exp ((‖z₀‖ + 1) * (b + wHi)) :=
          mul_le_mul hmul1 hexp_b (Real.exp_pos _).le (by positivity)
  have hbound_int : Integrable (fun _ : ℝ => C) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w u) (F' z u) z :=
    Eventually.of_forall fun u z _ => by
      dsimp [F, F']
      have hmul : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (u : ℂ)
      have hexp : HasDerivAt (fun w : ℂ => Complex.exp (w * (u : ℂ)))
          (Complex.exp (z * (u : ℂ)) * (u : ℂ)) z := hmul.cexp
      refine (hexp.const_mul _).congr_deriv ?_; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : (fun z => ∫ u, F z u ∂μ) = trapezoidLaplace a b wLo wHi := by
    ext z; unfold trapezoidLaplace
    rw [intervalIntegral.integral_of_le hle]
  rw [heq] at hd
  exact hd.differentiableAt

/-- Compactly supported multiplicative Mellin kernel on `(0, ∞)` whose Mellin transform equals
    `trapezoidLaplace a b wLo wHi (s - (1/2 + t * I))`. -/
def trapezoidMellinKernel (a b wLo wHi t : ℝ) (r : ℝ) : ℂ :=
  if 1 < r then
    ((trapezoidWindow a b wLo wHi (Real.log r) / Real.log r : ℝ) : ℂ) *
      (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
  else 0

private lemma trapezoidMellinKernel_eq_zero_of_le {a b wLo wHi t r : ℝ}
    (hr : r ≤ Real.exp (a - wLo)) :
    trapezoidMellinKernel a b wLo wHi t r = 0 := by
  unfold trapezoidMellinKernel
  split_ifs with h1
  · have hlog : Real.log r ≤ a - wLo := by
      have := Real.log_le_log (lt_trans zero_lt_one h1) hr
      rwa [Real.log_exp] at this
    rw [trapezoidWindow_eq_zero_of_le hlog, zero_div, Complex.ofReal_zero, zero_mul]
  · rfl

private lemma trapezoidMellinKernel_eq_zero_of_ge {a b wLo wHi t r : ℝ}
    (hwHi : 0 < wHi) (hr : Real.exp (b + wHi) ≤ r) :
    trapezoidMellinKernel a b wLo wHi t r = 0 := by
  unfold trapezoidMellinKernel
  split_ifs with h1
  · have hlog : b + wHi ≤ Real.log r := by
      have := Real.log_le_log (Real.exp_pos _) hr
      rwa [Real.log_exp] at this
    rw [trapezoidWindow_eq_zero_of_ge hwHi hlog, zero_div, Complex.ofReal_zero, zero_mul]
  · rfl

private lemma continuousAt_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ w) r := by
  have hev : (fun x : ℝ => (x : ℂ) ^ w) =ᶠ[𝓝 r] fun x : ℝ => Complex.exp ((Real.log x : ℂ) * w) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
      ← Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
  refine ContinuousAt.congr ?_ hev.symm
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hr.ne')).mul continuousAt_const)

private lemma continuous_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) :
    Continuous (trapezoidMellinKernel a b wLo wHi t) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have hexp_gt1 : (1 : ℝ) < Real.exp (a - wLo) := Real.one_lt_exp_iff.mpr hlo
  rcases lt_or_ge r₀ (Real.exp (a - wLo)) with hlt | hge
  · have hev : trapezoidMellinKernel a b wLo wHi t =ᶠ[𝓝 r₀] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact trapezoidMellinKernel_eq_zero_of_le hr.le
    exact continuousAt_const.congr hev.symm
  · have hr₀_gt1 : 1 < r₀ := lt_of_lt_of_le hexp_gt1 hge
    have hev : trapezoidMellinKernel a b wLo wHi t =ᶠ[𝓝 r₀]
        fun r => ((trapezoidWindow a b wLo wHi (Real.log r) / Real.log r : ℝ) : ℂ) *
          (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      filter_upwards [Ioi_mem_nhds hr₀_gt1] with r hr
      have hr1 : 1 < r := Set.mem_Ioi.mp hr
      unfold trapezoidMellinKernel; simp only [hr1, ↓reduceIte]
    refine ContinuousAt.congr ?_ hev.symm
    have hlog_ne : Real.log r₀ ≠ 0 := (Real.log_pos hr₀_gt1).ne'
    have hc1 : ContinuousAt (fun r : ℝ => trapezoidWindow a b wLo wHi (Real.log r) / Real.log r) r₀ :=
      ((continuous_trapezoidWindow hwLo hwHi).continuousAt.comp
        (Real.continuousAt_log (lt_trans zero_lt_one hr₀_gt1).ne')).div
        (Real.continuousAt_log (lt_trans zero_lt_one hr₀_gt1).ne') hlog_ne
    have hc2 := continuousAt_ofReal_cpow_of_pos (lt_trans zero_lt_one hr₀_gt1) (-((1 / 2 : ℂ) + (t : ℂ) * I))
    exact (Complex.continuous_ofReal.continuousAt.comp hc1).mul hc2

private lemma cpow_ofReal_exp (u : ℝ) (w : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ w = Complex.exp (w * (u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]

/-- Exact Mellin transform identity:
    `mellin (trapezoidMellinKernel a b wLo wHi t) s = trapezoidLaplace a b wLo wHi (s - (1/2 + t * I))`. -/
theorem mellin_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (s : ℂ) :
    mellin (trapezoidMellinKernel a b wLo wHi t) s =
      trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hle : a - wLo ≤ b + wHi := by linarith
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ (s - 1) • trapezoidMellinKernel a b wLo wHi t r
  have hsupp : ∫ r in Set.Ioi (0 : ℝ), g r = ∫ r in Set.Ioc (Real.exp (a - wLo)) (Real.exp (b + wHi)), g r := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun r hr => lt_trans (Real.exp_pos _) hr.1) ?_
    refine Eventually.of_forall fun r hr => ?_
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
    rcases hr.2 with h1 | h2
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_le h1, mul_zero]
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_ge hwHi h2.le, mul_zero]
  have himg : Real.exp '' Set.Ioc (a - wLo) (b + wHi) =
      Set.Ioc (Real.exp (a - wLo)) (Real.exp (b + wHi)) := by
    ext r; constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hr_pos : 0 < r := lt_trans (Real.exp_pos _) h1
      refine ⟨Real.log r, ⟨?_, ?_⟩, Real.exp_log hr_pos⟩
      · have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      · have := Real.log_le_log hr_pos h2; rwa [Real.log_exp] at this
  unfold mellin
  change ∫ r in Set.Ioi (0 : ℝ), g r = _
  rw [hsupp, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g]
  unfold trapezoidLaplace
  rw [intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu_pos : 0 < u := lt_trans hlo hu.1
  have hexp_u_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
  rw [abs_of_pos (Real.exp_pos u)]
  dsimp [g, trapezoidMellinKernel]
  simp only [hexp_u_gt1, ↓reduceIte, Real.log_exp]
  rw [cpow_ofReal_exp u (s - 1), cpow_ofReal_exp u (-((1 / 2 : ℂ) + (t : ℂ) * I)), Complex.ofReal_exp u]
  calc Complex.exp (u : ℂ) *
        (Complex.exp ((s - 1) * (u : ℂ)) *
          (((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))))
      = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          (Complex.exp (u : ℂ) * Complex.exp ((s - 1) * (u : ℂ)) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
    _ = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp ((s - ((1 / 2 : ℂ) + (t : ℂ) * I)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2; ring

private lemma mellinConvergent_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (s : ℂ) :
    MellinConvergent (trapezoidMellinKernel a b wLo wHi t) s := by
  have hle : a - wLo ≤ b + wHi := by linarith
  unfold MellinConvergent
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ (s - 1) • trapezoidMellinKernel a b wLo wHi t r
  change IntegrableOn g (Set.Ioi 0) volume
  have hcont_g : ContinuousOn g (Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr.1
    exact ((continuousAt_ofReal_cpow_of_pos hr_pos (s - 1)).smul
      (continuous_trapezoidMellinKernel hwLo hwHi hlo).continuousAt).continuousWithinAt
  have hint_Icc : IntegrableOn g (Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) volume :=
    hcont_g.integrableOn_Icc
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ) \ Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)), g r = 0 := by
    intro r hr
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Icc, not_and_or, not_le] at hr
    rcases hr.2 with h1 | h2
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_le h1.le, mul_zero]
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_ge hwHi h2.le, mul_zero]
  have hsub : Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)) ⊆ Set.Ioi (0 : ℝ) :=
    fun r hr => lt_of_lt_of_le (Real.exp_pos _) hr.1
  have hunion : Set.Ioi (0 : ℝ) =
      Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)) ∪
        (Set.Ioi (0 : ℝ) \ Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) :=
    (Set.union_sdiff_cancel hsub).symm
  rw [hunion]
  refine hint_Icc.union ?_
  rw [integrableOn_congr_fun hzero (measurableSet_Ioi.diff measurableSet_Icc)]
  exact integrableOn_zero

/-- Uniform quadratic vertical-line domination for `trapezoidLaplace` on any vertical line `Re(s) = σ`. -/
private lemma norm_trapezoidLaplace_vertical_le {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        C / (1 + (y - t) ^ 2) := by
  let lo := a - wLo
  let hi := b + wHi
  let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
  let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
    hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
  let E := Real.exp (max ((σ - 1 / 2) * lo) ((σ - 1 / 2) * hi))
  let C : ℝ := 2 * (windowIntegral a b wLo wHi + jumps + variation) * E
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  have hwin_nn : 0 ≤ windowIntegral a b wLo wHi := windowIntegral_nonneg hwLo hwHi hlo hab
  have hjumps_nn : 0 ≤ jumps := by dsimp [jumps]; positivity
  have hvar_nn : 0 ≤ variation := by
    have h1 : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo)
      (pow_le_pow_left₀ hlo.le (by linarith) 2))
    have h2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
      (pow_le_pow_left₀ ha_pos.le hab 2))
    have h3 : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hb_pos)
      (pow_le_pow_left₀ hb_pos.le (by linarith) 2))
    positivity
  have hC_nn : 0 ≤ C := by dsimp [C, E]; positivity
  refine ⟨C, hC_nn, fun y => ?_⟩
  set z : ℂ := ((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hz_re : z.re = σ - 1 / 2 := by dsimp [z]; simp
  have hz_im : z.im = y - t := by dsimp [z]; simp
  have h0 := norm_trapezoidLaplace_le_zero hwLo hwHi hlo hab z
  rw [hz_re] at h0
  by_cases hyt : |y - t| ≤ 1
  · have hden : 1 + (y - t) ^ 2 ≤ 2 := by
      have hsq : (y - t) ^ 2 ≤ 1 := by nlinarith [sq_abs (y - t), abs_nonneg (y - t), hyt]
      linarith
    have hE_pos : 0 < E := Real.exp_pos _
    have hC_ge : 2 * (windowIntegral a b wLo wHi * E) ≤ C := by
      dsimp [C]; nlinarith
    refine h0.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hwin_nn hE_pos.le]
  · push Not at hyt
    have hne : z ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      rw [hz_im, Complex.zero_im] at this
      rw [this, abs_zero] at hyt; linarith
    have h2 := norm_trapezoidLaplace_le_inv_sq hwLo hwHi hlo hab hne
    rw [hz_re] at h2
    have hnsq : (y - t) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h1 : |y - t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
      nlinarith [sq_abs (y - t), norm_nonneg z]
    have h2sq : 1 + (y - t) ^ 2 ≤ 2 * (y - t) ^ 2 := by
      have : 1 < (y - t) ^ 2 := by nlinarith [sq_abs (y - t), abs_nonneg (y - t), hyt]
      linarith
    have hden_le : 1 + (y - t) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by linarith
    have hE_pos : 0 < E := Real.exp_pos _
    have hC_ge : 2 * ((jumps + variation) * E) ≤ C := by
      dsimp [C]; nlinarith
    refine h2.trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)]
    have hnn : 0 ≤ (jumps + variation) * E := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden_le hnn]

private lemma integrable_inv_one_add_sq_shift (t : ℝ) :
    Integrable (fun y : ℝ => 1 / (1 + (y - t) ^ 2)) volume := by
  simpa [one_div] using (integrable_inv_one_add_sq.comp_sub_right t)

private lemma integrable_trapezoidLaplace_vertical {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ =>
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  obtain ⟨C, hC_nn, hbd⟩ := norm_trapezoidLaplace_vertical_le hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ =>
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))
  refine ((integrable_inv_one_add_sq_shift t).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa [div_eq_mul_inv] using hbd y

/-- Exact Mellin inversion of `trapezoidLaplace` on any vertical line `Re(s) = σ` and any `x > 0`. -/
theorem trapezoidLaplace_mellin_inv {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
        trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      trapezoidMellinKernel a b wLo wHi t x := by
  have hm := mellinInv_mellin_eq σ (trapezoidMellinKernel a b wLo wHi t) hx
    (mellinConvergent_trapezoidMellinKernel hwLo hwHi hlo hab _)
    (by
      change Integrable (fun y : ℝ => mellin (trapezoidMellinKernel a b wLo wHi t) ((σ : ℂ) + (y : ℂ) * I)) volume
      have heq : (fun y : ℝ => mellin (trapezoidMellinKernel a b wLo wHi t) ((σ : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
        funext fun y => mellin_trapezoidMellinKernel hwLo hwHi hlo hab _
      rw [heq]
      exact integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t)
    (continuous_trapezoidMellinKernel hwLo hwHi hlo).continuousAt
  rw [← hm, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, mellin_trapezoidMellinKernel hwLo hwHi hlo hab]

/-- Consequence 1: `∫ y : ℝ, H (σ + y * I) = 0` on every vertical line `Re(s) = σ`. -/
private lemma integral_trapezoidLaplace_vertical_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    ∫ y : ℝ, trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  have h := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t zero_lt_one
  have h0 : trapezoidMellinKernel a b wLo wHi t 1 = 0 :=
    trapezoidMellinKernel_eq_zero_of_le (Real.one_le_exp hlo.le)
  rw [h0] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (mul_eq_zero.mp h).resolve_left hne

open scoped LSeries.notation in
/-- Consequence 2: exact vertical Mellin integral representation of `trapezoidPsiSum` at `σ = 3/2`. -/
theorem trapezoidPsiSum_eq_vertical_integral {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    trapezoidPsiSum a b wLo wHi ψ t =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hs32 : ∀ y : ℝ, ((3 / 2 : ℂ) + (y : ℂ) * I) = sLine y := fun y => by
    dsimp [sLine]; norm_num
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  let F : ℕ → ℝ → ℂ := fun n y => LSeries.term (↗ψ * ↗Λ) (sLine y) n * H y
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y =
        (ψ (n : ZMod f) * (Λ n : ℂ)) * trapezoidMellinKernel a b wLo wHi t n := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab (3 / 2) t (Nat.cast_pos.mpr hn_pos)
    have hrew : ∫ y : ℝ, F n y =
        (ψ (n : ZMod f) * (Λ n : ℂ)) *
          ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
            trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp [F, H, sLine]
      rw [LSeries.term_of_ne_zero hn_pos.ne', Pi.mul_apply,
        Complex.cpow_neg, div_eq_mul_inv]
      norm_num; ring
    rw [hrew]
    calc (1 / (2 * (Real.pi : ℂ))) *
          ((ψ (n : ZMod f) * (Λ n : ℂ)) *
            ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
              trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)))
        = (ψ (n : ZMod f) * (Λ n : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
                trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) := by ring
      _ = (ψ (n : ZMod f) * (Λ n : ℂ)) * trapezoidMellinKernel a b wLo wHi t n := by rw [hinv]
  have hsum_F : ∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≠ ⊤ := by
    have hle_n : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≤
        ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [F, LSeries.term]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        dsimp [F]
        rw [← ofReal_norm, ← ofReal_norm, norm_mul,
          LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hn_pos]
        have hsre : (sLine y).re = 3 / 2 := by dsimp [sLine]; simp
        rw [hsre]
        have hψ1 : ‖ψ (n : ZMod f)‖ ≤ 1 := by
          simpa using DirichletCharacter.norm_le_one ψ (n : ZMod f)
        have hbd : ‖ψ (n : ZMod f)‖ * (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ ≤
            (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ := by
          have h1 : ‖ψ (n : ZMod f)‖ * (Λ n : ℝ) ≤ (Λ n : ℝ) := by
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (by positivity)) (norm_nonneg _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hbd
    have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
      refine h.norm.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        norm_num
    have htsum_le : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_n
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hH_int.2.ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_dom]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simpa [F, LSeries.term] using aestronglyMeasurable_const
    · have hc1 : Continuous (fun y : ℝ => LSeries.term (↗ψ * ↗Λ) (sLine y) n) := by
        have hrew : (fun y : ℝ => LSeries.term (↗ψ * ↗Λ) (sLine y) n) =
            fun y => (ψ (n : ZMod f) * (Λ n : ℂ)) / ((n : ℂ) ^ (sLine y)) := by
          ext y; simp [LSeries.term_of_ne_zero hn0]
        rw [hrew]
        refine continuous_const.div ?_ (fun y => by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; exact Complex.exp_ne_zero _)
        have hcpow_eq : (fun y : ℝ => (n : ℂ) ^ (sLine y)) =
            fun y => Complex.exp (Complex.log (n : ℂ) * sLine y) :=
          funext fun y => Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0) (sLine y)
        rw [hcpow_eq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      exact (hc1.mul ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))).aestronglyMeasurable
  have hswap := MeasureTheory.integral_tsum hmeas_F hsum_F
  -- Evaluate `∑' n, F n y = (-L'/L(3/2 + y*I, ψ)) * H y`
  have hpt_sum : ∀ y : ℝ, ∑' n : ℕ, F n y =
      (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * H y := by
    intro y
    have hre1 : 1 < (sLine y).re := by dsimp [sLine]; simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hre1
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ hre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hre1] at hL
    have hts : ∑' n : ℕ, F n y = (LSeries (↗ψ * ↗Λ) (sLine y)) * H y := by
      dsimp [F, LSeries]; exact tsum_mul_right
    rw [hts, hL, ← hs32 y, neg_div]
  have hRHS_eq : (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * H y =
      ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    symm
    rw [tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y => hpt_sum y)
  rw [hRHS_eq]
  -- Reduce the `tsum` over `ℕ` to `Finset.Icc 2 ⌊exp(b + wHi)⌋`
  rw [tsum_eq_sum (s := Finset.Icc 2 (Nat.floor (Real.exp (b + wHi))))]
  · unfold trapezoidPsiSum
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : 1 ≤ n := by lia
    have hgt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 < n)
    rw [hterm n hn1]
    unfold trapezoidMellinKernel
    simp only [hgt1, ↓reduceIte, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [F, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hterm n hn1]
      rcases lt_or_ge n 2 with hn_lt2 | hn_ge2
      · have hne1 : n = 1 := by lia
        subst hne1
        simp only [Nat.cast_one]
        rw [trapezoidMellinKernel_eq_zero_of_le (Real.one_le_exp hlo.le), mul_zero]
      · have hgt : Nat.floor (Real.exp (b + wHi)) < n := by
          by_contra hle_fl
          exact hn (Finset.mem_Icc.mpr ⟨hn_ge2, le_of_not_gt hle_fl⟩)
        have hge_exp : Real.exp (b + wHi) ≤ (n : ℝ) := (Nat.lt_of_floor_lt hgt).le
        rw [trapezoidMellinKernel_eq_zero_of_ge hwHi hge_exp, mul_zero]

open scoped LSeries.notation in
/-- Consequence 3: on `Re(s) = -1/2`, `∫ y, (L'/L(3/2 - y*I, ψ⁻¹)) * H(-1/2 + y*I) = 0`. -/
private lemma integral_logDeriv_LFunction_inv_neg_half_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) - (y : ℂ) * I
  have hs32 : ∀ y : ℝ, ((3 / 2 : ℂ) - (y : ℂ) * I) = sLine y := fun y => by dsimp [sLine]; norm_num
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  let F : ℕ → ℝ → ℂ := fun n y => -(LSeries.term (↗(ψ⁻¹) * ↗Λ) (sLine y) n) * H y
  have hterm_zero : ∀ n : ℕ, ∫ y : ℝ, F n y = 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [F, LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hx_pos : 0 < ((n : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
      have hx_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos)
      have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab (-1 / 2) t hx_pos
      have h0 : trapezoidMellinKernel a b wLo wHi t (n : ℝ)⁻¹ = 0 :=
        trapezoidMellinKernel_eq_zero_of_le (hx_le1.trans (Real.one_le_exp hlo.le))
      rw [h0] at hinv
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hint0 : ∫ y : ℝ, (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
          trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 :=
        (mul_eq_zero.mp hinv).resolve_left hne
      have hcpow_id : ∀ y : ℝ, ((n : ℂ) ^ (sLine y))⁻¹ =
          ((n : ℂ) ^ (1 : ℂ))⁻¹ * (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
        intro y
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hposR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
          Complex.cpow_def_of_ne_zero (inv_ne_zero hnC),
          ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.ofReal_log hposR.le, ← Complex.ofReal_log hx_pos.le,
          Real.log_inv, Complex.ofReal_neg, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; dsimp [sLine]; norm_num; ring
      have hrew : ∫ y : ℝ, F n y =
          (-(ψ⁻¹ (n : ZMod f) * (Λ n : ℂ)) * ((n : ℂ) ^ (1 : ℂ))⁻¹) *
            ∫ y : ℝ, (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
              trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp [F, H]
        rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, div_eq_mul_inv, hcpow_id y]
        norm_num; ring
      rw [hrew, hint0, mul_zero]
  have hsum_F : ∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≠ ⊤ := by
    have hle_n : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≤
        ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [F, LSeries.term]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        dsimp [F]
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_neg,
          LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hn_pos]
        have hsre : (sLine y).re = 3 / 2 := by dsimp [sLine]; simp
        rw [hsre]
        have hψ1 : ‖ψ⁻¹ (n : ZMod f)‖ ≤ 1 := by
          simpa using DirichletCharacter.norm_le_one ψ⁻¹ (n : ZMod f)
        have hbd : ‖ψ⁻¹ (n : ZMod f)‖ * (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ ≤
            (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ := by
          have h1 : ‖ψ⁻¹ (n : ZMod f)‖ * (Λ n : ℝ) ≤ (Λ n : ℝ) := by
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (by positivity)) (norm_nonneg _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hbd
    have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
      refine h.norm.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        norm_num
    have htsum_le : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_n
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hH_int.2.ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_dom]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simpa [F, LSeries.term] using aestronglyMeasurable_const
    · have hc1 : Continuous (fun y : ℝ => -(LSeries.term (↗(ψ⁻¹) * ↗Λ) (sLine y) n)) := by
        have hrew : (fun y : ℝ => -(LSeries.term (↗(ψ⁻¹) * ↗Λ) (sLine y) n)) =
            fun y => -(ψ⁻¹ (n : ZMod f) * (Λ n : ℂ)) / ((n : ℂ) ^ (sLine y)) := by
          ext y; simp [LSeries.term_of_ne_zero hn0, neg_div]
        rw [hrew]
        refine continuous_const.div ?_ (fun y => by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; exact Complex.exp_ne_zero _)
        have hcpow_eq : (fun y : ℝ => (n : ℂ) ^ (sLine y)) =
            fun y => Complex.exp (Complex.log (n : ℂ) * sLine y) :=
          funext fun y => Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0) (sLine y)
        rw [hcpow_eq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)))
      exact (hc1.mul ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))).aestronglyMeasurable
  have hswap := MeasureTheory.integral_tsum hmeas_F hsum_F
  have hpt_sum : ∀ y : ℝ, ∑' n : ℕ, F n y =
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y := by
    intro y
    have hre1 : 1 < (sLine y).re := by dsimp [sLine]; simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ⁻¹ hre1
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ⁻¹ hre1] at hL
    have hts : ∑' n : ℕ, F n y = (-(LSeries (↗(ψ⁻¹) * ↗Λ) (sLine y))) * H y := by
      dsimp [F, LSeries]
      rw [← tsum_neg, ← tsum_mul_right]
    rw [hts, hL, neg_div, neg_neg, ← hs32 y]
  calc ∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y
      = ∫ y : ℝ, ∑' n : ℕ, F n y :=
          integral_congr_ae (Eventually.of_forall fun y => (hpt_sum y).symm)
    _ = ∑' n : ℕ, ∫ y : ℝ, F n y := hswap
    _ = 0 := by simp [hterm_zero]

/-- Elementary Laplace transform `∫_{v > 0} exp (-c * v) dv = 1 / c` for `0 < c.re`. -/
private lemma integral_exp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-c * (v : ℂ)) = 1 / c := by
  have hc_ne : c ≠ 0 := Complex.ne_zero_of_re_pos hc
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-c * (x : ℂ)) / c) (Complex.exp (-c * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => -c * (x : ℂ)) (-c) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-c * (x : ℂ)))
        (Complex.exp (-c * (v : ℂ)) * (-c)) v := h1.cexp
    refine ((h2.neg).div_const c).congr_deriv ?_
    field_simp [hc_ne]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-c * (x : ℂ)) / c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-Complex.exp (-c * (x : ℂ)) / c‖) =
        fun x : ℝ => Real.exp (-c.re * x) / ‖c‖ := by
      ext x
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-c * (x : ℂ)).re = -c.re * x := by simp
      rw [hre]
    rw [hnorm]
    have hlin : Tendsto (fun x : ℝ => -c.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const ‖c‖
  have hint : IntegrableOn (fun v : ℝ => Complex.exp (-c * (v : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (-c.re * v)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    refine hdom.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [Complex.norm_exp, show (-c * (v : ℂ)).re = -c.re * v by simp]
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]; simp; ring

/-- Exact pole integral on the right line:
    `(1 / (2π)) ∫ y, (c + y * I)⁻¹ * H(σ + y * I) = ∫_{lo}^{hi} (w(u)/u) * exp(-(c - σ + 1/2) * u - I*t*u) du`. -/
private lemma integral_inv_add_I_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {c : ℝ} (hc : 0 < c) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ *
        trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∫ u in (a - wLo)..(b + wHi),
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((c - σ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t
  have hpt : ∀ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y := by
    intro y
    rw [integral_mul_const, integral_exp_neg_mul_Ioi (by simp [hc]), one_div]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℝ => H p.1) :=
        ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).comp
          continuous_fst
      exact hc1.mul hc2
    have hdom : Integrable (fun p : ℝ × ℝ => ‖H p.1‖ * Real.exp (-c * p.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hH_int.norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp,
      show (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)).re = -c * p.2 by simp, mul_comm]
  have hswap : ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y := by
    calc ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y
        = ∫ y : ℝ, ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y :=
          MeasureTheory.integral_integral_swap hprod_int
  rw [hswap, ← integral_const_mul]
  have hinner : ∀ v : ℝ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
      Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) * trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
    intro v
    have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t (Real.exp_pos v)
    have hfac : ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
        Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
          ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [cpow_ofReal_exp v (-((σ : ℂ) + (y : ℂ) * I)), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac]
    calc (1 / (2 * (Real.pi : ℂ))) *
          (Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
            ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y)
        = Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y) := by ring
      _ = Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) * trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
          rw [hinv]
  have heq_Ioi : ∫ v in Set.Ioi (0 : ℝ),
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v _ => hinner v
  rw [heq_Ioi]
  have hle : a - wLo ≤ b + wHi := by linarith
  have hred : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) =
      ∫ v in Set.Ioc (a - wLo) (b + wHi), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun v hv => lt_trans hlo hv.1) ?_
    refine Eventually.of_forall fun v hv => ?_
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    rcases hv.2 with h1 | h2
    · rw [trapezoidMellinKernel_eq_zero_of_le (Real.exp_le_exp.mpr h1), mul_zero]
    · rw [trapezoidMellinKernel_eq_zero_of_ge hwHi (Real.exp_le_exp.mpr h2.le), mul_zero]
  rw [hred, ← intervalIntegral.integral_of_le hle]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hle] at hu
  have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
  have hexp_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
  unfold trapezoidMellinKernel
  simp only [hexp_gt1, ↓reduceIte, Real.log_exp]
  rw [cpow_ofReal_exp u (-((1 / 2 : ℂ) + (t : ℂ) * I))]
  calc Complex.exp (-((c - σ : ℝ) : ℂ) * (u : ℂ)) *
        (((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ)))
      = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          (Complex.exp (-((c - σ : ℝ) : ℂ) * (u : ℂ)) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
    _ = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((c - σ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact vanishing pole integral on the left line:
    `∫ y, (c - y * I)⁻¹ * H(σ + y * I) = 0` for every `c > 0`, `σ : ℝ`. -/
private lemma integral_inv_sub_I_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ *
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t
  have hpt : ∀ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y := by
    intro y
    rw [integral_mul_const, integral_exp_neg_mul_Ioi (by simp [hc]), one_div]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℝ => H p.1) :=
        ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).comp
          continuous_fst
      exact hc1.mul hc2
    have hdom : Integrable (fun p : ℝ × ℝ => ‖H p.1‖ * Real.exp (-c * p.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hH_int.norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp,
      show (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)).re = -c * p.2 by simp, mul_comm]
  have hswap : ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y := by
    calc ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y
        = ∫ y : ℝ, ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y :=
          MeasureTheory.integral_integral_swap hprod_int
  rw [hswap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hv_pos : 0 < v := hv
  have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t (Real.exp_pos (-v))
  have h0 : trapezoidMellinKernel a b wLo wHi t (Real.exp (-v)) = 0 :=
    trapezoidMellinKernel_eq_zero_of_le (Real.exp_le_exp.mpr (by linarith))
  rw [h0] at hinv
  have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hint0 : ∫ y : ℝ, ((Real.exp (-v) : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y = 0 :=
    (mul_eq_zero.mp hinv).resolve_left hne
  have hfac : ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y =
      Complex.exp (-((c + σ : ℝ) : ℂ) * (v : ℂ)) *
        ∫ y : ℝ, ((Real.exp (-v) : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [cpow_ofReal_exp (-v) (-((σ : ℂ) + (y : ℂ) * I)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, hint0, mul_zero]

/-- Elementary AM-GM bound on `digammaTerm k z` when `3/4 ≤ z.re ≤ 5/4`:
    `‖digammaTerm k z‖ ≤ 4 * Real.sqrt (1 + 2 * |z.im|) / ((k + 1 : ℝ) ^ (3 / 2 : ℝ))`. -/
private lemma norm_digammaTerm_le_amgm {z : ℂ} (hz1 : 3 / 4 ≤ z.re) (hz2 : z.re ≤ 5 / 4) (k : ℕ) :
    ‖digammaTerm k z‖ ≤ 4 * Real.sqrt (1 + 2 * |z.im|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hz_pos : 0 < z.re := by linarith
  rw [digammaTerm_eq_div hz_pos, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1y_pos : (0 : ℝ) < 1 + 2 * |z.im| := by positivity
  have hnum : ‖z - 1‖ ≤ 1 + 2 * |z.im| := by
    have hre : |(z - 1).re| ≤ 1 / 4 := by simp [abs_le]; constructor <;> linarith
    have him : |(z - 1).im| = |z.im| := by simp
    have htri := Complex.norm_le_abs_re_add_abs_im (z - 1)
    linarith
  have hden1 : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hden2 : (1 / 4 : ℝ) * (1 + 2 * |z.im|) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (3 / 4 : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have him : |z.im| ≤ ‖z + (k : ℂ)‖ := by
      have : (z + (k : ℂ)).im = z.im := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    have hre_n : (3 / 4 : ℝ) ≤ ‖z + (k : ℂ)‖ := hre.trans (Complex.re_le_norm _)
    linarith
  have hsq : (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) ^ 2 ≤ ‖z + (k : ℂ)‖ ^ 2 := by
    have hmul : ((3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((1 / 4 : ℝ) * (1 + 2 * |z.im|)) ≤ ‖z + (k : ℂ)‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hden1 hden2 (by positivity) (norm_nonneg _)
    have hsq_eq : (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) ^ 2 =
        (1 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + 2 * |z.im|) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt h1y_pos.le]; ring
    rw [hsq_eq]; nlinarith
  have hzk_ge : 1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|) ≤ ‖z + (k : ℂ)‖ := by
    nlinarith [norm_nonneg (z + (k : ℂ)), Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ), Real.sqrt_nonneg (1 + 2 * |z.im|)]
  have hpow32 : ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
  have hprod_ge : (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|) ≤
      ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_left hzk_ge hk_pos.le
    calc (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|)
        = ((k + 1 : ℕ) : ℝ) * (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) := by
          rw [← hpow32]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := this
  have hzk_pos : 0 < ‖z + (k : ℂ)‖ := lt_of_lt_of_le (by positivity) hden1
  calc ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖)
      ≤ (1 + 2 * |z.im|) / ((1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|)) :=
        div_le_div₀ h1y_pos.le hnum (by positivity) hprod_ge
    _ = 4 * Real.sqrt (1 + 2 * |z.im|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        have hsr : Real.sqrt (1 + 2 * |z.im|) ≠ 0 := (Real.sqrt_pos.mpr h1y_pos).ne'
        have hp_ne : (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        field_simp [hsr, hp_ne]
        rw [Real.sq_sqrt h1y_pos.le]

private lemma integrable_sqrt_one_add_abs_div_sq (t : ℝ) :
    Integrable (fun y : ℝ => Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) volume := by
  have h1 : Integrable (fun u : ℝ => (Real.sqrt (1 + |t|) + Real.sqrt |u|) / (1 + u ^ 2)) volume := by
    have ha : Integrable (fun u : ℝ => Real.sqrt (1 + |t|) * (1 + u ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    have hb : Integrable (fun u : ℝ => Real.sqrt |u| / (1 + u ^ 2)) volume := by
      have hsub : Integrable (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) volume := by
        have hpos : IntegrableOn (fun u : ℝ => (1 + u) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) volume := by
          have h := integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
          have hind : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr h
          have hsh := hind.comp_add_left (1 : ℝ)
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine hsh.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : 0 < u
          · have h1u : (1 : ℝ) < 1 + u := by linarith
            simp [Set.indicator, Set.mem_Ioi, hu, h1u]
          · have h1u : ¬ ((1 : ℝ) < 1 + u) := by linarith
            simp [Set.indicator, Set.mem_Ioi, hu, h1u]
        have hneg : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(3 / 2 : ℝ))) (Set.Iic 0) volume := by
          have hind : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ => (1 + x) ^ (-(3 / 2 : ℝ)))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hpos
          have hcomp := hind.comp_neg
          rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
          refine hcomp.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : u < 0
          · have hnu : 0 < -u := neg_pos.mpr hu
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hnu, sub_eq_add_neg]
          · have hnu : ¬ (0 < -u) := by linarith
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hnu]
        have hIoi : IntegrableOn (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) volume :=
          hpos.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
        have hIic : IntegrableOn (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) (Set.Iic 0) volume :=
          hneg.congr_fun (fun u hu => by rw [abs_of_nonpos hu]; ring_nf) measurableSet_Iic
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hIic.union hIoi
      have hcont : Continuous (fun u : ℝ => Real.sqrt |u| / (1 + u ^ 2)) :=
        (Real.continuous_sqrt.comp continuous_abs).div
          (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity)
      refine (hsub.const_mul 2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1u : 0 < 1 + |u| := by positivity
      have hsq : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
      have hsr : Real.sqrt |u| ≤ (1 + |u|) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (abs_nonneg u) (by linarith) (by norm_num)
      have hmul : (1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2 = (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + |u|) 2, ← Real.rpow_sub h1u]; norm_num
      calc Real.sqrt |u| / (1 + u ^ 2)
          ≤ (1 + |u|) ^ (1 / 2 : ℝ) / ((1 + |u|) ^ 2 / 2) :=
            div_le_div₀ (Real.rpow_nonneg h1u.le _) hsr (by positivity) (by linarith)
        _ = 2 * ((1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2) := by field_simp
        _ = 2 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by rw [hmul]
    exact (ha.add hb).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
  have hcomp := h1.comp_sub_right t
  have hcont : Continuous (fun y : ℝ => Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_abs)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) (fun y => by positivity)
  refine hcomp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htri : 1 + |y| ≤ (1 + |t|) + |y - t| := by
    have := abs_add_le (y - t) t; simp only [sub_add_cancel] at this; linarith
  have hsq : (Real.sqrt (1 + |y|)) ^ 2 ≤ (Real.sqrt (1 + |t|) + Real.sqrt |y - t|) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
    nlinarith [Real.sqrt_nonneg (1 + |t|), Real.sqrt_nonneg |y - t|]
  nlinarith [Real.sqrt_nonneg (1 + |y|), Real.sqrt_nonneg (1 + |t|), Real.sqrt_nonneg |y - t|]

private lemma integrable_sqrt_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ => Real.sqrt (1 + |y|) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) volume := by
  obtain ⟨C, hC_nn, hbd⟩ := norm_trapezoidLaplace_vertical_le hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ => Real.sqrt (1 + |y|) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_abs)).mul
      ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).norm
  refine ((integrable_sqrt_one_add_abs_div_sq t).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.sqrt (1 + |y|) *
        ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ Real.sqrt (1 + |y|) * (C / (1 + (y - t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd y) (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) := by ring

/-- Consequence 4: on `Re(s) = -1/2`, the left gamma-factor integral vanishes identically! -/
private lemma integral_logDeriv_gammaFactor_left_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hH_zero : ∫ y : ℝ, H y = 0 := by
    have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (-1 / 2) t
    simpa [H, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h
  let aψ : ℝ := if ψ⁻¹ (-1) = 1 then 0 else 1
  let zArg : ℝ → ℂ := fun y => (((3 / 2 : ℂ) - (y : ℂ) * I) + (aψ : ℂ)) / 2
  have hz_re : ∀ y : ℝ, (zArg y).re = (3 / 2 + aψ) / 2 := fun y => by
    dsimp [zArg]; norm_num
  have hz_im : ∀ y : ℝ, (zArg y).im = -y / 2 := fun y => by
    dsimp [zArg]; norm_num
  have haψ_bd : 0 ≤ aψ ∧ aψ ≤ 1 := by dsimp [aψ]; split_ifs <;> norm_num
  have hz_pos : ∀ y : ℝ, 0 < (zArg y).re := fun y => by rw [hz_re y]; linarith [haψ_bd.1]
  have hpt : ∀ y : ℝ,
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y =
      ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
      ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
    intro y
    have hre : 0 < ((3 / 2 : ℂ) - (y : ℂ) * I).re := by norm_num
    rw [logDeriv_gammaFactor_eq ψ⁻¹ hre]
    have harg : (if ψ⁻¹ (-1) = 1 then ((3 / 2 : ℂ) - (y : ℂ) * I) / 2
        else (((3 / 2 : ℂ) - (y : ℂ) * I) + 1) / 2) = zArg y := by
      dsimp [zArg, aψ]; split_ifs <;> simp
    have hdg : (if ψ⁻¹ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((3 / 2 : ℂ) - (y : ℂ) * I) / 2)
        else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((3 / 2 : ℂ) - (y : ℂ) * I) + 1) / 2)) =
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (zArg y) := by
      split_ifs with h <;> simp [zArg, aψ, h]
    rw [hdg, digamma_eq_digammaSeries (hz_pos y), digammaSeries]
    have hsum_k := summable_digammaTerm (hz_pos y)
    have hts : (1 / 2 : ℂ) * (∑' k : ℕ, digammaTerm k (zArg y)) * H y =
        ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    linear_combination hts
  let F : ℕ → ℝ → ℂ := fun k y => (1 / 2 : ℂ) * digammaTerm k (zArg y) * H y
  have hsqrt_int : Integrable (fun y : ℝ => Real.sqrt (1 + |y|) * ‖H y‖) volume := by
    have h := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hsum_F : ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≠ ⊤ := by
    have hle_k : ∀ k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≤
        ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      dsimp [F]
      rw [← ofReal_norm, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have ham := norm_digammaTerm_le_amgm (z := zArg y) (by rw [hz_re]; linarith [haψ_bd.1])
        (by rw [hz_re]; linarith [haψ_bd.2]) k
      have h2im : 2 * |(zArg y).im| = |y| := by
        rw [hz_im, abs_div, abs_neg, abs_two]; ring
      rw [h2im] at ham
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right ham (norm_nonneg (H y))
      have h2 : (1 / 2 : ℝ) * (4 * Real.sqrt (1 + |y|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖) =
          2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (Real.sqrt (1 + |y|) * ‖H y‖) := by ring
      linarith
    have hsum_p : Summable (fun k : ℕ => 2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).comp_injective Nat.succ_injective
      simpa [Function.comp_def, div_eq_mul_inv] using h.mul_left 2
    have htsum_le : (∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ) ≤
        (∑' k : ℕ, ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_k
    have h2_ne : ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hsqrt_int.2).ne
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ h2_ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_p]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k => by
    have hz_cont : Continuous zArg :=
      (((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).div_const 2)
    have hdt_cont : Continuous (fun y : ℝ => digammaTerm k (zArg y)) := by
      unfold digammaTerm
      refine continuous_const.sub ((hz_cont.add continuous_const).inv₀ fun y => ?_)
      exact Complex.ne_zero_of_re_pos (by simp; linarith [hz_pos y, Nat.cast_nonneg (α := ℝ) k])
    have hH_cont : Continuous H :=
      (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    exact ((continuous_const.mul hdt_cont).mul hH_cont).aestronglyMeasurable
  have hterm_zero : ∀ k : ℕ, ∫ y : ℝ, F k y = 0 := by
    intro k
    set c : ℝ := 2 * (k : ℝ) + aψ + 3 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k, haψ_bd.1]
    have hsplit : ∀ y : ℝ, F k y =
        (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y := by
      intro y
      dsimp [F, digammaTerm, zArg, c]
      have hzk : (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
          ((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) / 2 - (y : ℂ) * I / 2 := by push_cast; ring
      have hinv2 : (1 / 2 : ℂ) * (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹ =
          (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ := by
        have hne : (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I) ≠ 0 :=
          Complex.ne_zero_of_re_pos (by simp; linarith [hc_pos])
        have h2 : (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
            (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I) / 2 := by push_cast; ring
        rw [h2, inv_div]; field_simp [hne]
      calc (1 / 2 : ℂ) * ((((k + 1 : ℕ) : ℂ))⁻¹ - (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y
          = ((1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ))⁻¹) * H y -
              ((1 / 2 : ℂ) * (((3 / 2 : ℂ) - (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y := by ring
        _ = (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y -
              (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * H y := by rw [hinv2]; ring
    have hi1 : Integrable (fun y : ℝ => (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) volume :=
      hH_int.const_mul _
    have hi2 : Integrable (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) volume := by
      have hcont : Continuous (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) := by
        have h1 : Continuous (fun y : ℝ => ((c : ℂ) - (y : ℂ) * I)⁻¹) :=
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun y =>
            Complex.ne_zero_of_re_pos (by simp [hc_pos])
        have h2 : Continuous H :=
          (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        exact h1.mul h2
      refine (hH_int.norm.const_mul (1 / c)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_inv]
      have hge : c ≤ ‖(c : ℂ) - (y : ℂ) * I‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) - (y : ℂ) * I)
      exact mul_le_mul_of_nonneg_right
        (by rw [one_div]; exact inv_anti₀ hc_pos hge) (norm_nonneg _)
    calc ∫ y : ℝ, F k y
        = ∫ y : ℝ, ((1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) :=
          integral_congr_ae (Eventually.of_forall hsplit)
      _ = (∫ y : ℝ, (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) -
            (∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y) := integral_sub hi1 hi2
      _ = 0 := by
          rw [integral_const_mul, hH_zero, mul_zero, zero_sub, neg_eq_zero]
          have h := integral_inv_sub_I_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t hc_pos
          simpa [H, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h
  have hsum_int : Integrable (fun y : ℝ => ∑' k : ℕ, F k y) volume := by
    have hmeas_tsum : AEStronglyMeasurable (fun y : ℝ => ∑' k : ℕ, F k y) volume :=
      AEStronglyMeasurable.tsum hmeas_F
    refine ⟨hmeas_tsum, ?_⟩
    have hpt_le : ∀ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ ≤ ∑' k : ℕ, ‖F k y‖ₑ := fun y => eNorm_tsum_le_tsum_eNorm
    calc ∫⁻ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ
        ≤ ∫⁻ y : ℝ, ∑' k : ℕ, ‖F k y‖ₑ := lintegral_mono hpt_le
      _ = ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ := lintegral_tsum fun k => (hmeas_F k).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum_F
  calc ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y
      = ∫ y : ℝ, ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y +
          ∑' k : ℕ, F k y) := integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ y : ℝ, (-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
          (∫ y : ℝ, ∑' k : ℕ, F k y) := integral_add (hH_int.const_mul _) hsum_int
    _ = 0 := by
        rw [integral_const_mul, hH_zero, mul_zero, zero_add,
          MeasureTheory.integral_tsum hmeas_F hsum_F]
        simp [hterm_zero]

/-- Consequence 5: exact archimedean/trivial-zero bound on the right gamma-factor integral:
    `‖(1/(2π)) ∫ y, (Γ_ψ'/Γ_ψ)(3/2 + y*I) * H(3/2 + y*I)‖ ≤ windowIntegral * exp(-lo/2) / (1 - exp(-2*lo))`. -/
private lemma norm_integral_logDeriv_gammaFactor_right_le {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hH_zero : ∫ y : ℝ, H y = 0 := by
    have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (3 / 2) t
    simpa [H, show (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) by norm_num] using h
  let aψ : ℝ := if ψ (-1) = 1 then 0 else 1
  let zArg : ℝ → ℂ := fun y => (((3 / 2 : ℂ) + (y : ℂ) * I) + (aψ : ℂ)) / 2
  have hz_re : ∀ y : ℝ, (zArg y).re = (3 / 2 + aψ) / 2 := fun y => by dsimp [zArg]; norm_num
  have hz_im : ∀ y : ℝ, (zArg y).im = y / 2 := fun y => by dsimp [zArg]; norm_num
  have haψ_bd : 0 ≤ aψ ∧ aψ ≤ 1 := by dsimp [aψ]; split_ifs <;> norm_num
  have hz_pos : ∀ y : ℝ, 0 < (zArg y).re := fun y => by rw [hz_re y]; linarith [haψ_bd.1]
  have hpt : ∀ y : ℝ,
      (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
      ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
      ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
    intro y
    have hre : 0 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by norm_num
    rw [logDeriv_gammaFactor_eq ψ hre]
    have hdg : (if ψ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((3 / 2 : ℂ) + (y : ℂ) * I) / 2)
        else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((3 / 2 : ℂ) + (y : ℂ) * I) + 1) / 2)) =
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (zArg y) := by
      split_ifs with h <;> simp [zArg, aψ, h]
    rw [hdg, digamma_eq_digammaSeries (hz_pos y), digammaSeries]
    have hts : (1 / 2 : ℂ) * (∑' k : ℕ, digammaTerm k (zArg y)) * H y =
        ∑' k : ℕ, ((1 / 2 : ℂ) * digammaTerm k (zArg y) * H y) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    linear_combination hts
  let F : ℕ → ℝ → ℂ := fun k y => (1 / 2 : ℂ) * digammaTerm k (zArg y) * H y
  have hsqrt_int : Integrable (fun y : ℝ => Real.sqrt (1 + |y|) * ‖H y‖) volume := by
    have h := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  have hsum_F : ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≠ ⊤ := by
    have hle_k : ∀ k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ ≤
        ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      dsimp [F]
      rw [← ofReal_norm, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have ham := norm_digammaTerm_le_amgm (z := zArg y) (by rw [hz_re]; linarith [haψ_bd.1])
        (by rw [hz_re]; linarith [haψ_bd.2]) k
      have h2im : 2 * |(zArg y).im| = |y| := by
        rw [hz_im, abs_div, abs_two]; ring
      rw [h2im] at ham
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right ham (norm_nonneg (H y))
      have h2 : (1 / 2 : ℝ) * (4 * Real.sqrt (1 + |y|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖) =
          2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (Real.sqrt (1 + |y|) * ‖H y‖) := by ring
      linarith
    have hsum_p : Summable (fun k : ℕ => 2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).comp_injective Nat.succ_injective
      simpa [Function.comp_def, div_eq_mul_inv] using h.mul_left 2
    have htsum_le : (∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ) ≤
        (∑' k : ℕ, ENNReal.ofReal (2 / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_k
    have h2_ne : ∫⁻ y : ℝ, ENNReal.ofReal (Real.sqrt (1 + |y|) * ‖H y‖) ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hsqrt_int.2).ne
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ h2_ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_p]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k => by
    have hz_cont : Continuous zArg :=
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).div_const 2)
    have hdt_cont : Continuous (fun y : ℝ => digammaTerm k (zArg y)) := by
      unfold digammaTerm
      refine continuous_const.sub ((hz_cont.add continuous_const).inv₀ fun y => ?_)
      exact Complex.ne_zero_of_re_pos (by simp; linarith [hz_pos y, Nat.cast_nonneg (α := ℝ) k])
    have hH_cont : Continuous H :=
      (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    exact ((continuous_const.mul hdt_cont).mul hH_cont).aestronglyMeasurable
  have hterm_val : ∀ k : ℕ,
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y =
        -(∫ u in (a - wLo)..(b + wHi),
            ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))) := by
    intro k
    set c : ℝ := 2 * (k : ℝ) + aψ + 3 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k, haψ_bd.1]
    have hsplit : ∀ y : ℝ, F k y =
        (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y := by
      intro y
      dsimp [F, digammaTerm, zArg, c]
      have hinv2 : (1 / 2 : ℂ) * (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹ =
          (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
        have hne : (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
          Complex.ne_zero_of_re_pos (by simp; linarith [hc_pos])
        have h2 : (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ)) =
            (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by push_cast; ring
        rw [h2, inv_div]; field_simp [hne]
      calc (1 / 2 : ℂ) * ((((k + 1 : ℕ) : ℂ))⁻¹ - (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y
          = ((1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ))⁻¹) * H y -
              ((1 / 2 : ℂ) * (((3 / 2 : ℂ) + (y : ℂ) * I + (aψ : ℂ)) / 2 + (k : ℂ))⁻¹) * H y := by ring
        _ = (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y -
              (((2 * (k : ℝ) + aψ + 3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ * H y := by rw [hinv2]; ring
    have hi1 : Integrable (fun y : ℝ => (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) volume :=
      hH_int.const_mul _
    have hi2 : Integrable (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) volume := by
      have hcont : Continuous (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
        have h1 : Continuous (fun y : ℝ => ((c : ℂ) + (y : ℂ) * I)⁻¹) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun y =>
            Complex.ne_zero_of_re_pos (by simp [hc_pos])
        have h2 : Continuous H :=
          (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        exact h1.mul h2
      refine (hH_int.norm.const_mul (1 / c)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_inv]
      have hge : c ≤ ‖(c : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) + (y : ℂ) * I)
      exact mul_le_mul_of_nonneg_right
        (by rw [one_div]; exact inv_anti₀ hc_pos hge) (norm_nonneg _)
    have hsub_eq : ∫ y : ℝ, F k y = -(∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
      calc ∫ y : ℝ, F k y
          = ∫ y : ℝ, ((1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y - ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) :=
            integral_congr_ae (Eventually.of_forall hsplit)
        _ = (∫ y : ℝ, (1 / (2 * ((k + 1 : ℕ) : ℂ))) * H y) -
              (∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := integral_sub hi1 hi2
        _ = -(∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y) := by
            rw [integral_const_mul, hH_zero, mul_zero, zero_sub]
    rw [hsub_eq, mul_neg]
    congr 1
    have h := integral_inv_add_I_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t hc_pos
    have hc_sub : c - 3 / 2 + 1 / 2 = 2 * (k : ℝ) + aψ + 1 / 2 := by dsimp [c]; ring
    rw [hc_sub] at h
    simpa [H, show (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) by norm_num] using h
  have hterm_norm : ∀ k : ℕ,
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖ ≤
        windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k := by
    intro k
    rw [hterm_val k, norm_neg]
    have hle : a - wLo ≤ b + wHi := by linarith
    have hint_win : IntervalIntegrable (fun u : ℝ => trapezoidWindow a b wLo wHi u / u) volume (a - wLo) (b + wHi) :=
      ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
        rw [Set.uIcc_of_le hle] at hu; dsimp only [id]; linarith [hu.1]).intervalIntegrable
    have hcont_c : ContinuousOn
        (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)))
        (Set.uIcc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
          rw [Set.uIcc_of_le hle] at hu; dsimp only [id]; linarith [hu.1])).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).sub
            (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hexp_eq : Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k =
        Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ‖∫ u in (a - wLo)..(b + wHi),
            ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))‖
        ≤ ∫ u in (a - wLo)..(b + wHi),
            ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
              Complex.exp (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ u in (a - wLo)..(b + wHi),
            (trapezoidWindow a b wLo wHi u / u) * Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := by
          refine intervalIntegral.integral_mono_on hle hcont_c.norm.intervalIntegrable
            (hint_win.mul_const _) fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
          have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
            div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
          have hre : (-((2 * (k : ℝ) + aψ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)).re =
              -(2 * (k : ℝ) + aψ + 1 / 2) * u := by simp
          rw [hre]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [haψ_bd.1, hu.1]
      _ = (∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u) *
            Real.exp (-(2 * (k : ℝ) + 1 / 2) * (a - wLo)) := intervalIntegral.integral_mul_const _ _
      _ = windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k := by
          rw [integral_trapezoidWindow_div_eq hwLo hwHi hlo hab, ← hexp_eq]; ring
  have hsum_int : Integrable (fun y : ℝ => ∑' k : ℕ, F k y) volume := by
    have hmeas_tsum : AEStronglyMeasurable (fun y : ℝ => ∑' k : ℕ, F k y) volume :=
      AEStronglyMeasurable.tsum hmeas_F
    refine ⟨hmeas_tsum, ?_⟩
    have hpt_le : ∀ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ ≤ ∑' k : ℕ, ‖F k y‖ₑ := fun y => eNorm_tsum_le_tsum_eNorm
    calc ∫⁻ y : ℝ, ‖∑' k : ℕ, F k y‖ₑ
        ≤ ∫⁻ y : ℝ, ∑' k : ℕ, ‖F k y‖ₑ := lintegral_mono hpt_le
      _ = ∑' k : ℕ, ∫⁻ y : ℝ, ‖F k y‖ₑ := lintegral_tsum fun k => (hmeas_F k).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum_F
  have hrew : (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
      ∑' k : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y := by
    have hint_eq : ∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * H y =
        ∑' k : ℕ, ∫ y : ℝ, F k y := by
      calc _ = ∫ y : ℝ, ((-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y +
              ∑' k : ℕ, F k y) := integral_congr_ae (Eventually.of_forall hpt)
        _ = (∫ y : ℝ, (-(Real.log Real.pi : ℂ) / 2 - (Real.eulerMascheroniConstant : ℂ) / 2) * H y) +
              (∫ y : ℝ, ∑' k : ℕ, F k y) := integral_add (hH_int.const_mul _) hsum_int
        _ = ∑' k : ℕ, ∫ y : ℝ, F k y := by
            rw [integral_const_mul, hH_zero, mul_zero, zero_add,
              MeasureTheory.integral_tsum hmeas_F hsum_F]
    rw [hint_eq, ← tsum_mul_left]
  rw [hrew]
  have hr_lt1 : Real.exp (-2 * (a - wLo)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom : Summable (fun k : ℕ =>
      windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left _
  have hsum_norm : Summable (fun k : ℕ => ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hsum_geom
  calc ‖∑' k : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖
      ≤ ∑' k : ℕ, ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F k y‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (Real.exp (-2 * (a - wLo))) ^ k :=
        hsum_norm.tsum_le_tsum hterm_norm hsum_geom
    _ = windowIntegral a b wLo wHi * Real.exp (-(a - wLo) / 2) * (1 - Real.exp (-2 * (a - wLo)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1]
    _ = windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
        ring

/-- Logarithmic-growth horizontal shift height for `completedLFunction ψ` across `x ∈ [-1/2, 3/2]`,
    obtained directly from `RightHalfPlaneLandau.exists_good_shift_height_LFunction` +
    `OrdinaryProgression.logDeriv_LFunction_inv_eq_conj` + `norm_logDeriv_gammaFactor_le_log`. -/
private lemma exists_good_shift_height_completedLFunction_log {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
  have hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine :=
    CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s h1 h2 h0 => hPrimLine f ψ hprim s h1 h2 h0
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : 2 ≤ M)
  obtain ⟨T', hT1, hT2, hgood⟩ := SmoothExplicitFormula.exists_good_shift_height_LFunction ψ hψ hLine hM2
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  set Lmax : ℝ := Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hLmax_ge6 : 6 ≤ Lmax := by
    have h680 : Real.exp 6 ≤ 680 * ((M : ℝ) + 3) := by
      have he1 := Real.exp_one_lt_d9
      have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he6]
      have hp : (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
      norm_num at hp; linarith
    have hl2 : 6 ≤ Real.log (680 * ((M : ℝ) + 3)) := (Real.le_log_iff_exp_le (by positivity)).mpr h680
    dsimp [Lmax]; linarith
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  have hs_ne0 : DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    intro hc0
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, hLz⟩
    have hx_eq : x = 1 / 2 := by simpa [s] using hhalf
    exact (hgood x y (by linarith) hx2 hy).1 hLz
  refine ⟨hs_ne0, ?_⟩
  have hnorm_s : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      6 + (5 / 2 : ℝ) * Real.log (2 + ‖(u : ℂ) + (y : ℂ) * I‖) ≤ 10 * Lmax := by
    intro u hu1 hu2
    have hns : 2 + ‖(u : ℂ) + (y : ℂ) * I‖ ≤ 680 * ((M : ℝ) + 3) := by
      have htri := Complex.norm_le_abs_re_add_abs_im ((u : ℂ) + (y : ℂ) * I)
      have hre : |((u : ℂ) + (y : ℂ) * I).re| = u := by simp [abs_of_pos (by linarith : 0 < u)]
      have him : |((u : ℂ) + (y : ℂ) * I).im| = T' := by simp [hy_abs]
      rw [hre, him] at htri
      linarith [hT2, hM2]
    have hlog := Real.log_le_log (by positivity) hns
    have hle_L : Real.log (680 * ((M : ℝ) + 3)) ≤ Lmax := by dsimp [Lmax]; linarith
    linarith
  rcases le_or_gt (1 / 2 : ℝ) x with hxhalf | hxhalf
  · obtain ⟨hL_ne, hL_bd⟩ := hgood x y (by linarith) hx2 hy
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by dsimp [s]; simp; linarith) hL_ne]
    have hg_bd := (norm_logDeriv_gammaFactor_le_log ψ (s := s) (by dsimp [s]; simp; linarith)).trans
      (hnorm_s x hxhalf hx2)
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
    nlinarith
  · -- `x < 1/2`: reflect `1 - s = (1 - x) - y * I`, conjugate to `(1 - x) + y * I` for `ψ`!
    have h1x_lo : 1 / 2 ≤ 1 - x := by linarith
    have h1x_hi : 1 - x ≤ 3 / 2 := by linarith
    have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
      dsimp [s]; push_cast; ring
    have hconj_1s : starRingEnd ℂ (1 - s) = ((1 - x : ℝ) : ℂ) + (y : ℂ) * I := by
      rw [h1s_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    obtain ⟨hL_ne_conj, hL_bd_conj⟩ := hgood (1 - x) y (by linarith) h1x_hi hy
    have hL_inv_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 := by
      rw [LFunction_inv_eq_conj ψ hψ (1 - s), hconj_1s]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hL_ne_conj
    have hL_inv_bd : ‖deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) /
        DirichletCharacter.LFunction ψ⁻¹ (1 - s)‖ ≤ 3000 * Lmax ^ 2 := by
      rw [logDeriv_LFunction_inv_eq_conj ψ hψ (1 - s), hconj_1s, Complex.norm_conj]
      exact hL_bd_conj
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hs_ne0
    rw [← norm_neg, hfe, completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ)
      (by rw [h1s_eq]; simp; linarith) hL_inv_ne]
    have hg_bd : ‖deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) /
        DirichletCharacter.gammaFactor ψ⁻¹ (1 - s)‖ ≤ 10 * Lmax := by
      have h1 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - s) (by rw [h1s_eq]; simp; linarith)
      have hne_norm : ‖1 - s‖ = ‖((1 - x : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        rw [← hconj_1s, Complex.norm_conj]
      rw [hne_norm] at h1
      exact h1.trans (hnorm_s (1 - x) h1x_lo h1x_hi)
    have htri1 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have htri2 := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have hlf : ‖(Real.log (f : ℝ) : ℂ)‖ ≤ Lmax := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
      dsimp [Lmax]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 680 * ((M : ℝ) + 3) by linarith)]
    nlinarith

private lemma tendsto_log_sq_div_sub_sq_zero (c₁ c₂ : ℝ) :
    Tendsto (fun M : ℕ => (c₁ + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - c₂) ^ 2)
      atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun M : ℕ => Real.log (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have harg : Tendsto (fun M : ℕ => 680 * ((M : ℝ) + 3)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun M : ℕ => (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) atTop (𝓝 680) := by
      have hev : (fun M : ℕ => (680 * ((M : ℝ) + 3)) / ((M : ℝ) - c₂)) =ᶠ[atTop]
          fun M : ℕ => (680 * (1 + 3 / (M : ℝ))) / (1 - c₂ / (M : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        field_simp [hM0]
      refine Tendsto.congr' hev.symm ?_
      have h3 : Tendsto (fun M : ℕ => 3 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc : Tendsto (fun M : ℕ => c₂ / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun M : ℕ => 680 * (1 + 3 / (M : ℝ))) atTop (𝓝 (680 * (1 + 0))) :=
        (tendsto_const_nhds.add h3).const_mul (680 : ℝ)
      rw [add_zero, mul_one] at hnum
      have hden : Tendsto (fun M : ℕ => 1 - c₂ / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hc
      rw [sub_zero] at hden
      have hdiv : Tendsto (fun M : ℕ => (680 * (1 + 3 / (M : ℝ))) / (1 - c₂ / (M : ℝ))) atTop (𝓝 (680 / 1)) :=
        hnum.div hden one_ne_zero
      simpa using hdiv
    have hprod := (h1.comp harg).mul hratio
    simp only [zero_mul, Function.comp_def] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hpos : 680 * ((M : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hpos]
  have hc1_div : Tendsto (fun M : ℕ => c₁ / ((M : ℝ) - c₂)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum : Tendsto (fun M : ℕ => (c₁ + Real.log (680 * ((M : ℝ) + 3))) / ((M : ℝ) - c₂)) atTop (𝓝 0) := by
    simpa [add_div] using hc1_div.add hlog_div
  simpa [div_pow] using hsum.pow 2

private lemma integrable_log_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ => Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) volume := by
  have hsqrt := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ => Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
    ((continuous_const.add
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm).log
        (fun y => (by positivity : (0 : ℝ) < 2 + ‖(σ : ℂ) + (y : ℂ) * I‖).ne')).mul
      ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).norm
  let C : ℝ := 2 + 2 * Real.sqrt (2 + |σ|)
  refine (hsqrt.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hlog_nn : 0 ≤ Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) :=
    Real.log_nonneg (by linarith [norm_nonneg ((σ : ℂ) + (y : ℂ) * I)])
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (norm_nonneg _))]
  have hlog_le : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ C * Real.sqrt (1 + |y|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im ((σ : ℂ) + (y : ℂ) * I)
    have hre : |((σ : ℂ) + (y : ℂ) * I).re| = |σ| := by simp
    have him : |((σ : ℂ) + (y : ℂ) * I).im| = |y| := by simp
    rw [hre, him] at htri
    have h1 : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ 2 * Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) := by
      have hpos : 0 < 2 + ‖(σ : ℂ) + (y : ℂ) * I‖ := by positivity
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have hlog_sq : Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) =
          2 * Real.log (Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖)) := by
        rw [Real.log_sqrt hpos.le]; ring
      linarith
    have h2 : Real.sqrt (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) ≤ Real.sqrt (2 + |σ|) + Real.sqrt (1 + |y|) := by
      have hsq : 2 + ‖(σ : ℂ) + (y : ℂ) * I‖ ≤ (Real.sqrt (2 + |σ|) + Real.sqrt (1 + |y|)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (2 + |σ|), Real.sqrt_nonneg (1 + |y|)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsr1 : 1 ≤ Real.sqrt (1 + |y|) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
    dsimp [C]; nlinarith [Real.sqrt_nonneg (2 + |σ|)]
  calc Real.log (2 + ‖(σ : ℂ) + (y : ℂ) * I‖) *
        ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ (C * Real.sqrt (1 + |y|)) *
          ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ :=
        mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _)
    _ = C * (Real.sqrt (1 + |y|) *
          ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) := by ring

private lemma differentiableOn_gammaFactor_re_pos {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} := by
  have hGammaR : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gammaℝ w := fun w hw => by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma (w / 2) fun m => by
        intro heq; have hre := congrArg Complex.re heq
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp w (differentiableAt_id.div_const 2)
    exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun z => Gammaℝ_def z)
  rcases ψ.even_or_odd with hψe | hψo
  · have hfun : DirichletCharacter.gammaFactor ψ = Gammaℝ := funext hψe.gammaFactor_def
    rw [hfun]
    exact fun z hz => (hGammaR z hz).differentiableWithinAt
  · have hfun : DirichletCharacter.gammaFactor ψ = fun z => Gammaℝ (z + 1) := funext hψo.gammaFactor_def
    rw [hfun]
    intro z hz
    have h1 : 0 < (z + 1).re := by simp; linarith [show (0 : ℝ) < z.re from hz]
    exact ((hGammaR (z + 1) h1).comp z (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt

private lemma integrable_completedLogDeriv_mul_H_right
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hL_bd : ∀ y : ℝ,
      ‖-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
        26 + (5 / 2 : ℝ) * Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
    intro y
    set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
    have hsre : 3 / 2 ≤ s.re := by dsimp [s]; norm_num
    have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := hGRH f ψ s (by linarith) (Or.inl hψ)
    rw [norm_neg, completedLFunction_logDeriv_eq_right' ψ hψ (by linarith) hL_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ hsre
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (by linarith : 1 / 2 ≤ s.re)
    have hs_eq : s = ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [s]; norm_num
    rw [← hs_eq]
    exact (norm_add_le _ _).trans (by linarith)
  have hcont : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hC_ne : ∀ y : ℝ, DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine _).mp hc0).1; norm_num at h
    have hC_diff : Differentiable ℂ (DirichletCharacter.completedLFunction ψ) :=
      DirichletCharacter.differentiable_completedLFunction hψ
    have hd_cont : Continuous (deriv (DirichletCharacter.completedLFunction ψ)) :=
      continuousOn_univ.mp (hC_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
    have hline : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (((hd_cont.comp hline).div (hC_diff.continuous.comp hline) hC_ne).neg).mul
      (hHc_diff.continuous.comp hline)
  have hH_norm : Integrable (fun y : ℝ => ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t).norm.congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hlog_int : Integrable (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
      ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_log_mul_trapezoidLaplace hwLo hwHi hlo hab (3 / 2) t).congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  refine ((hH_norm.const_mul 26).add (hlog_int.const_mul (5 / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul]
  have := mul_le_mul_of_nonneg_right (hL_bd y) (norm_nonneg (Hc ((3 / 2 : ℂ) + (y : ℂ) * I)))
  linarith

private lemma integrable_completedLogDeriv_mul_H_left
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hL_bd : ∀ y : ℝ,
      ‖-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
        (Real.log (f : ℝ) + 26) + (5 / 2 : ℝ) * Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
    intro y
    set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
    have hc_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0).1; dsimp [s] at h; norm_num at h
    rw [completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hc_ne]
    have h1s : 1 - s = (3 / 2 : ℂ) - (y : ℂ) * I := by dsimp [s]; ring
    have h1s_re : 3 / 2 ≤ (1 - s).re := by rw [h1s]; norm_num
    have hL_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
      hGRH f ψ⁻¹ (1 - s) (by linarith) (Or.inl (inv_ne_one.mpr hψ))
    rw [completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ) (by linarith) hL_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ⁻¹ h1s_re
    have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (by linarith : 1 / 2 ≤ (1 - s).re)
    have hnorm_eq : ‖1 - s‖ = ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
      have hconj : starRingEnd ℂ (1 - s) = ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
        rw [h1s, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        simp only [map_div₀, map_ofNat]; push_cast; ring
      rw [← hconj, Complex.norm_conj]
    rw [hnorm_eq] at h2
    have htri1 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have htri2 := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    have hlf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
    linarith
  have hcont : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hC_ne : ∀ y : ℝ, DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine _).mp hc0).1; norm_num at h
    have hC_diff : Differentiable ℂ (DirichletCharacter.completedLFunction ψ) :=
      DirichletCharacter.differentiable_completedLFunction hψ
    have hd_cont : Continuous (deriv (DirichletCharacter.completedLFunction ψ)) :=
      continuousOn_univ.mp (hC_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
    have hline : Continuous (fun y : ℝ => (-1 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (((hd_cont.comp hline).div (hC_diff.continuous.comp hline) hC_ne).neg).mul
      (hHc_diff.continuous.comp hline)
  have hH_norm : Integrable (fun y : ℝ => ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
    (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).norm.congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hlog_int : Integrable (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
      ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume := by
    have hsqrt := integrable_sqrt_mul_trapezoidLaplace hwLo hwHi hlo hab (-1 / 2) t
    have hc : Continuous (fun y : ℝ => Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) *
        ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) :=
      ((continuous_const.add
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm).log
          (fun y => (by positivity : (0 : ℝ) < 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖).ne')).mul
        ((hHc_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm)
    let C : ℝ := 2 + 2 * Real.sqrt (7 / 2)
    refine (hsqrt.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hlog_nn : 0 ≤ Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)])
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (norm_nonneg _))]
    have htri := Complex.norm_le_abs_re_add_abs_im (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
    have hre : |(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re| = 3 / 2 := by simp; norm_num
    have him : |(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im| = |y| := by simp
    rw [hre, him] at htri
    have h1 : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤
        2 * Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) := by
      have hpos : 0 < 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by positivity
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have hlog_sq : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) =
          2 * Real.log (Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖)) := by
        rw [Real.log_sqrt hpos.le]; ring
      linarith
    have h2 : Real.sqrt (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤ Real.sqrt (7 / 2) + Real.sqrt (1 + |y|) := by
      have hsq : 2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ ≤ (Real.sqrt (7 / 2) + Real.sqrt (1 + |y|)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (7 / 2), Real.sqrt_nonneg (1 + |y|)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsr1 : 1 ≤ Real.sqrt (1 + |y|) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
    have hlog_le : Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) ≤ C * Real.sqrt (1 + |y|) := by
      dsimp [C]; nlinarith [Real.sqrt_nonneg (7 / 2)]
    have hHc_eq : ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ =
        ‖trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by
      dsimp [Hc]; norm_num
    rw [← hHc_eq]
    calc Real.log (2 + ‖((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
        ≤ (C * Real.sqrt (1 + |y|)) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _)
      _ = C * (Real.sqrt (1 + |y|) * ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) := by ring
  refine ((hH_norm.const_mul (Real.log (f : ℝ) + 26)).add (hlog_int.const_mul (5 / 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul]
  have := mul_le_mul_of_nonneg_right (hL_bd y) (norm_nonneg (Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)))
  linarith

private lemma integral_completedLogDeriv_mul_H_left_eq_zero
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    ∫ y : ℝ,
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((-1 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  have hF_left_int := integrable_completedLogDeriv_mul_H_left hGRH hwLo hwHi hlo hab ψ hprim hψ t
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hsplit : ∀ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) := by
    intro y
    set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
    have hc_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun hc0 => by
      have h := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0).1
      dsimp [s] at h; norm_num at h
    have h1s : 1 - s = (3 / 2 : ℂ) - (y : ℂ) * I := by dsimp [s]; ring
    have hL_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
      hGRH f ψ⁻¹ (1 - s) (by rw [h1s]; norm_num) (Or.inl (inv_ne_one.mpr hψ))
    dsimp [F]
    rw [completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hc_ne,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ (inv_ne_one.mpr hψ) (by rw [h1s]; norm_num) hL_ne, h1s]
    ring
  have hi1 : Integrable (fun y : ℝ => (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume :=
    ((integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).const_mul (Real.log (f : ℝ) : ℂ)).congr
      (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
  have hi2 : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have hH_norm : Integrable (fun y : ℝ => ‖Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
      (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t).norm.congr
        (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
    have hcont : Continuous (fun y : ℝ =>
        (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
      have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ⁻¹) :=
        DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hψ)
      have hd_cont : Continuous (deriv (DirichletCharacter.LFunction ψ⁻¹)) :=
        continuousOn_univ.mp (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
      have hline1 : Continuous (fun y : ℝ => (3 / 2 : ℂ) - (y : ℂ) * I) :=
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
      have hline2 : Continuous (fun y : ℝ => (-1 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ((hd_cont.comp hline1).div (hL_diff.continuous.comp hline1) fun y =>
        hGRH f ψ⁻¹ _ (by norm_num) (Or.inl (inv_ne_one.mpr hψ))).mul
        (hHc_diff.continuous.comp hline2)
    refine (hH_norm.const_mul 20).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_logDeriv_LFunction_three_halves_le ψ⁻¹ (by norm_num)) (norm_nonneg _)
  have hi3 : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have heq : (fun y : ℝ =>
        (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
        Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => F ((-1 / 2 : ℂ) + (y : ℂ) * I) -
          ((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
            (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
      ext y; linear_combination -(hsplit y)
    rw [heq]; exact hF_left_int.sub (hi1.add hi2)
  change ∫ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I) = 0
  calc ∫ y : ℝ, F ((-1 / 2 : ℂ) + (y : ℂ) * I)
      = ∫ y : ℝ, (((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
          (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) :=
        integral_congr_ae (Eventually.of_forall hsplit)
    _ = (∫ y : ℝ, ((Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) +
          (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I))) +
          (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
          Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := integral_add (hi1.add hi2) hi3
    _ = ((∫ y : ℝ, (Real.log (f : ℝ) : ℂ) * Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          (∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I))) +
          (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
            Hc ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by rw [integral_add hi1 hi2]
    _ = 0 := by
        rw [integral_const_mul,
          show ∫ y : ℝ, Hc ((-1 / 2 : ℂ) + (y : ℂ) * I) = 0 by
            have h := integral_trapezoidLaplace_vertical_eq_zero hwLo hwHi hlo hab (-1 / 2) t
            simpa [Hc, show (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) by norm_num] using h,
          integral_logDeriv_LFunction_inv_neg_half_eq_zero hwLo hwHi hlo hab ψ t,
          integral_logDeriv_gammaFactor_left_eq_zero hwLo hwHi hlo hab ψ t]
        simp

private lemma norm_horizontal_completedLogDeriv_mul_H_le
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ)
    {M : ℕ} {y : ℝ} (hy_abs : (M : ℝ) ≤ |y|) (hMt : |t| < (M : ℝ))
    (hL_hor : ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let Ehor := Real.exp (max (-lo) hi)
    let BL := 3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
    let BH := (jumps + variation) * Ehor / ((M : ℝ) - |t|) ^ 2
    ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      2 * (BL * BH) := by
  intro lo hi jumps variation Ehor BL BH
  have hyt_pos : 0 < (M : ℝ) - |t| := by linarith
  have hyt_le : (M : ℝ) - |t| ≤ |y - t| := by
    have := abs_sub_abs_le_abs_sub y t; linarith
  have hjv_nn : 0 ≤ jumps + variation := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < hi := by dsimp [hi]; linarith
    have h1 : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo)
      (pow_le_pow_left₀ hlo.le (by linarith) 2))
    have h2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
      (pow_le_pow_left₀ ha_pos.le hab 2))
    have h3 : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hb_pos)
      (pow_le_pow_left₀ hb_pos.le (by linarith) 2))
    dsimp [jumps, variation]; positivity
  have hpt_bd : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2 : ℝ),
      ‖(-(deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      BL * BH := by
    intro x hx
    have hxI := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by norm_num)] at hxI
    have hL : ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤ BL :=
      hL_hor x hxI.1 hxI.2
    set z : ℂ := ((x : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)
    have hz_re : z.re = x - 1 / 2 := by dsimp [z]; simp
    have hz_im : z.im = y - t := by dsimp [z]; simp
    have hz_ne : z ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rw [hz_im, Complex.zero_im] at this
      rw [this, abs_zero] at hyt_le; linarith
    have hH := norm_trapezoidLaplace_le_inv_sq hwLo hwHi hlo hab hz_ne
    have hhi_pos : 0 < hi := by dsimp [hi]; linarith
    have hmax_le : max (z.re * lo) (z.re * hi) ≤ max (-lo) hi := by
      rw [hz_re]
      have hle1 : x - 1 / 2 ≤ 1 := by linarith [hxI.2]
      refine max_le ?_ ?_
      · exact (mul_le_mul_of_nonneg_right hle1 hlo.le).trans (by linarith [le_max_right (-lo) hi])
      · exact (mul_le_mul_of_nonneg_right hle1 hhi_pos.le).trans (by linarith [le_max_right (-lo) hi])
    have hE_le : Real.exp (max (z.re * lo) (z.re * hi)) ≤ Ehor := Real.exp_le_exp.mpr hmax_le
    have hnz_ge : ((M : ℝ) - |t|) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h1 : |y - t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
      nlinarith [sq_abs (y - t), hyt_le, norm_nonneg z]
    have hH_le : ‖trapezoidLaplace a b wLo wHi z‖ ≤ BH := by
      dsimp only [BH]
      exact hH.trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hE_le hjv_nn) (sq_pos_of_pos hyt_pos) hnz_ge)
    rw [norm_mul, norm_neg]
    exact mul_le_mul hL hH_le (norm_nonneg _) (by dsimp only [BL]; positivity)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
  have hlen : |(3 / 2 : ℝ) - (-1 / 2 : ℝ)| = 2 := by norm_num
  linarith

private lemma norm_integral_completedLogDeriv_mul_H_right_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t ZBound : ℝ)
    (hZ : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤ ZBound) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (-(deriv (DirichletCharacter.completedLFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ZBound := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hF_right_int := integrable_completedLogDeriv_mul_H_right hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_left_int := integrable_completedLogDeriv_mul_H_left hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_left_zero := integral_completedLogDeriv_mul_H_left_eq_zero hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hgood : ∀ M : ℕ, 4 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_completedLFunction_log ψ hprim hψ hGRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  let lo := a - wLo
  let hi := b + wHi
  let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
  let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
    hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
  let Ehor : ℝ := Real.exp (max (-lo) hi)
  let Chor : ℝ := (2 / Real.pi) * (3010 * ((jumps + variation) * Ehor))
  let lhsSeq : ℕ → ℝ := fun M =>
    ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, F ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, F ((-1 / 2 : ℂ) + (y : ℂ) * I))‖
  let rhsSeq : ℕ → ℝ := fun M =>
    ZBound + Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2)
  have htend_lhs : Tendsto lhsSeq atTop
      (𝓝 ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have ht1 : Tendsto (fun M : ℕ =>
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, F ((3 / 2 : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral hF_right_int hTseq_bot hTseq_top).const_mul _
    have ht2 : Tendsto (fun M : ℕ =>
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, F ((-1 / 2 : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 0) := by
      have h := (intervalIntegral_tendsto_integral hF_left_int hTseq_bot hTseq_top).const_mul
        (1 / (2 * (Real.pi : ℂ)))
      rwa [hF_left_zero, mul_zero] at h
    simpa [lhsSeq] using (ht1.sub ht2).norm
  have htend_rhs : Tendsto rhsSeq atTop (𝓝 ZBound) := by
    have h0 := (tendsto_log_sq_div_sub_sq_zero (Real.log (f : ℝ)) |t|).const_mul Chor
    simpa [rhsSeq, mul_zero, add_zero] using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil |t| + 2))] with M hM_big
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM_big
  have hMt : |t| + 1 < (M : ℝ) := by
    have h1 : Nat.ceil |t| + 2 ≤ M := le_trans (le_max_right _ _) hM_big
    have h2 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have h3 : (Nat.ceil |t| : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = Tseq M ∨ y = -Tseq M) →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM4, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM4)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity) hTM1
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨Metric.closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => -1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    have hfl_mem : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · have : (-(M : ℤ) - 1 : ℝ) ≤ ρ.im := by push_cast; linarith
        exact Int.le_floor.mpr (by exact_mod_cast this)
      · have hlt : ρ.im < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
        have hfl_lt : Int.floor ρ.im < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
        lia
    have hball : ρ ∈ Metric.closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hfl1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
      have hfl2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
      have hre : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -3 / 2 := by
        simp [hhalf]; ring
      have him : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re,
          Complex.im_ofNat, zero_add]
        rw [abs_le]; constructor <;> linarith
      have hnsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre]
        have hsq_im : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          nlinarith [sq_abs (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im,
            abs_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im, him]
        nlinarith
      nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl_mem, hZ_strip_mem _ ρ hball hLz⟩
  let m : ℂ → ℕ := analyticOrderNatAt (DirichletCharacter.LFunction ψ)
  let res : ℂ → ℂ := fun p => -((m p : ℂ) * Hc p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hc0
    rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, _⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hyeq1]
      rw [hs_bot] at hh; exact hh hc0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' hx1 hx2 (Or.inl rfl)).1
        have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
          apply Complex.ext <;> simp [hyeq2]
        rw [hs_top] at hh; exact hh hc0
      · exact hsS ((hS_iff s).mpr ⟨by linarith, by linarith, hylt1, hylt2, hc0⟩)
  have hF_diff : DifferentiableOn ℂ F
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := by
    intro s hs
    have hne0 := hrect_ne0 s hs
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) s :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul
      (hHc_diff s)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, F s = res p / (s - p) + g s := by
    intro p hp
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine p).mp
      ((hS_iff p).mp hp).2.2.2.2 with ⟨hhalf, _⟩
    have hp_re : 0 < p.re := by linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
    have hgamma_ne : DirichletCharacter.gammaFactor ψ p ≠ 0 := by
      rcases ψ.even_or_odd with hψe | hψo
      · rw [hψe.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hp_re
      · rw [hψo.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
      (differentiableOn_gammaFactor_re_pos ψ).analyticOnNhd hopen
    have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
      intro hev
      have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt 0).isPreconnected hp_re hev
        (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
      have hlow := SmoothExplicitFormula.quarter_le_norm_LFunction_two_add_im ψ 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlow
      rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
    obtain ⟨g₀, hg₀, hldL⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
    have hg_an : AnalyticAt ℂ
        (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
      (hanG p hp_re).deriv.div (hanG p hp_re) hgamma_ne
    have hldC : ∀ᶠ s in 𝓝[≠] p,
        deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
          (m p : ℂ) / (s - p) + (g₀ s +
            deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
      filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with s hs hs_pos
      rw [completedLFunction_logDeriv_eq_right' ψ hψ hs_pos hs.1, hs.2, add_assoc]
    have han_Hc : AnalyticAt ℂ Hc p :=
      hHc_diff.differentiableOn.analyticOnNhd isOpen_univ p (Set.mem_univ p)
    exact SmoothExplicitFormula.neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) han_Hc hldC
  have hres_eq := SmoothExplicitFormula.residue_rectangle_simple_poles F (-1 / 2) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hF_diff hpoles
  have hshift := SmoothExplicitFormula.contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' F
    (∑ p ∈ S_zeros, res p) hres_eq
  have hc_m12 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc_32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc_m12, hc_32] at hshift
  have hdiff_eq :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F ((-1 / 2 : ℂ) + (y : ℂ) * I)) =
      (∑ p ∈ S_zeros, res p) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I))) := by
    linear_combination hshift
  have hres_bd : ‖∑ p ∈ S_zeros, res p‖ ≤ ZBound := by
    have hcrit_S : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ =>
      (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_iff ρ).mp hρ).2.2.2.2
    calc ‖∑ p ∈ S_zeros, res p‖
        ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
      _ = ∑ p ∈ S_zeros, (m p : ℝ) * ‖trapezoidFourier a b wLo wHi (p.im - t)‖ := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hhalf := (hcrit_S p hp).1
          have harg : p - ((1 / 2 : ℂ) + (t : ℂ) * I) = I * ((p.im - t : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hhalf]
          dsimp [res, Hc]
          rw [norm_neg, norm_mul, Complex.norm_natCast, harg, trapezoidLaplace_I_mul]
      _ ≤ ZBound := hZ S_zeros hcrit_S
  set BL : ℝ := 3010 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
  set BH : ℝ := (jumps + variation) * Ehor / ((M : ℝ) - |t|) ^ 2
  have hhor_bd : ∀ y : ℝ, (y = T' ∨ y = -T') →
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 * (BL * BH) := by
    intro y hy
    have hy_abs : (M : ℝ) ≤ |y| := by
      rcases hy with rfl | rfl
      · rw [abs_of_pos hT'_pos]; exact hTM1
      · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
    exact norm_horizontal_completedLogDeriv_mul_H_le hwLo hwHi hlo hab ψ t hy_abs
      (by linarith) (fun x hx1 hx2 => (hTM_hor x y hx1 hx2 hy).2)
  have hhor_tot :
      ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I)))‖ ≤
        Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2) := by
    have hcoeff : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hcoeff]
    have hsub := (norm_sub_le _ _).trans (add_le_add (hhor_bd (-T') (Or.inr rfl)) (hhor_bd T' (Or.inl rfl)))
    calc (1 / (2 * Real.pi)) *
          ‖(∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), F ((x : ℂ) + (T' : ℂ) * I))‖
        ≤ (1 / (2 * Real.pi)) * (2 * (BL * BH) + 2 * (BL * BH)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = Chor * ((Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 / ((M : ℝ) - |t|) ^ 2) := by
          dsimp only [Chor, BL, BH]; ring
  dsimp [lhsSeq, rhsSeq]
  rw [hdiff_eq]
  exact (norm_add_le _ _).trans (add_le_add hres_bd hhor_tot)

/-- **Exact Trapezoid Mellin–Weil Explicit Formula Bound under GRH**:
    For any primitive nonprincipal character `ψ` mod `f`, any trapezoid window `[a - wLo, b + wHi] ⊂ (0, ∞)`,
    and any uniform upper bound `ZBound` on finite critical-line zero sums
    `∑ ρ ∈ S, m_ρ * ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖`,
    we have `‖trapezoidPsiSum a b wLo wHi ψ t‖ ≤ ZBound + windowIntegral * exp(-lo/2) / (1 - exp(-2*lo))`. -/
theorem norm_trapezoidPsiSum_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t ZBound : ℝ)
    (hZ : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤ ZBound) :
    ‖trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      ZBound + windowIntegral a b wLo wHi * (Real.exp (-(a - wLo) / 2) / (1 - Real.exp (-2 * (a - wLo)))) := by
  let Hc : ℂ → ℂ := fun s => trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hHc_diff : Differentiable ℂ Hc :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).comp (differentiable_id.sub (differentiable_const _))
  let F : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s)) * Hc s
  have hF_right_int := integrable_completedLogDeriv_mul_H_right hGRH hwLo hwHi hlo hab ψ hprim hψ t
  have hF_right_bd := norm_integral_completedLogDeriv_mul_H_right_le hGRH hwLo hwHi hlo hab ψ hprim hψ t ZBound hZ
  have hsplit_right : ∀ y : ℝ,
      (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) =
      F ((3 / 2 : ℂ) + (y : ℂ) * I) +
        (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) := by
    intro y
    set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
    have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 :=
      hGRH f ψ s (by dsimp [s]; norm_num) (Or.inl hψ)
    have hcd := completedLFunction_logDeriv_eq_right' ψ hψ (by dsimp [s]; norm_num) hL_ne
    dsimp [F]; linear_combination Hc s * hcd
  have hG_right_int : Integrable (fun y : ℝ =>
      (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
      Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have hH_norm : Integrable (fun y : ℝ => ‖Hc ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume :=
      (integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t).norm.congr
        (Eventually.of_forall fun y => by dsimp [Hc]; norm_num)
    have hL_int : Integrable (fun y : ℝ =>
        (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) volume := by
      have hcont : Continuous (fun y : ℝ =>
          (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
        have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
          DirichletCharacter.differentiable_LFunction hψ
        have hd_cont : Continuous (deriv (DirichletCharacter.LFunction ψ)) :=
          continuousOn_univ.mp (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
        have hline : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (((hd_cont.comp hline).div (hL_diff.continuous.comp hline) fun y =>
          hGRH f ψ _ (by norm_num) (Or.inl hψ)).neg).mul
          (hHc_diff.continuous.comp hline)
      refine (hH_norm.const_mul 20).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right
        (norm_logDeriv_LFunction_three_halves_le ψ (by norm_num)) (norm_nonneg _)
    have heq : (fun y : ℝ =>
        (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
        Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I) - F ((3 / 2 : ℂ) + (y : ℂ) * I) := by
      ext y; linear_combination -(hsplit_right y)
    rw [heq]; exact hL_int.sub hF_right_int
  have hpsi_eq : trapezoidPsiSum a b wLo wHi ψ t =
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    rw [trapezoidPsiSum_eq_vertical_integral hwLo hwHi hlo hab ψ t]
    have hcongr : ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I) =
        (∫ y : ℝ, F ((3 / 2 : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ, (deriv (DirichletCharacter.gammaFactor ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.gammaFactor ψ ((3 / 2 : ℂ) + (y : ℂ) * I)) *
          Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      rw [← integral_add hF_right_int hG_right_int]
      exact integral_congr_ae (Eventually.of_forall hsplit_right)
    change (1 / (2 * (Real.pi : ℂ))) *
      (∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * Hc ((3 / 2 : ℂ) + (y : ℂ) * I)) = _
    rw [hcongr, mul_add]
  rw [hpsi_eq]
  exact (norm_add_le _ _).trans
    (add_le_add hF_right_bd (norm_integral_logDeriv_gammaFactor_right_le hwLo hwHi hlo hab ψ t))

/-! ### Part 3D: Combined Trapezoid Character-Twisted Prime Sum Envelope (`trapezoid_primeSum_envelope_of_grh`) -/

/-- **Combined GRH Prime-Sum Envelope (Bin-Partition `fixed`/`wide` Mode)**:
    Combines Part 3A (omitted-prime + prime-power reduction), Part 3B (exact trapezoid Mellin–Weil
    explicit formula under GRH), and Part 3C (`zerokernel` bin-partition zero-sum bound) into the
    exact `c + s * log f + f_coeff * log (4 + |t|)` linear envelope stored in `EnvTab`! -/
theorem trapezoid_primeSum_envelope_of_binPartition
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi α r E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hE : 1 ≤ E) (hw : 0 < w)
    (bins : List (ℝ × ℝ × ℝ × ℝ))
    (hbins_valid : ∀ b4 ∈ bins,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2)
    (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1)
    {N : ℕ} (hN_pos : 0 < N) {B : ℝ} (hNB : Real.log (N : ℝ) ≤ B)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let A := windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum +
      tailScale / E
    let B₀ :=
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    let trivial := windowIntegral a b wLo wHi * (Real.exp (-lo / 2) / (1 - Real.exp (-2 * lo)))
    let powers := (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo
    let omitPerLog := Real.exp (-lo / 2) / lo
    let gAlpha := clampedGAlpha α
    ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) +
      A * Real.log (4 + |t|) := by
  intro lo hi jumps variation second factor tailScale A B₀ trivial powers omitPerLog gAlpha
  have hlo : 0 < a - wLo := by linarith
  have hlo1 : 1 ≤ a - wLo := by linarith
  have hpsi := norm_trapezoidPsiSum_le_of_grh hGRH hwLo hwHi hlo hab ψ hprim hψ t
    (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀)
    (fun S hS => trapezoidZeroSum_le_of_binPartition hGRH ψ hprim hψ hwLo hwHi hlo hab hα1 hα2
      hr hE hw bins hbins_valid hbins_cover t S hS)
  have hdiff := norm_trapezoidPrimeSum_sub_psi_le hwLo hwHi hlo1 hab hN_pos hNB ψ t
  have hpow_eq :
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)) =
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpI => and_congr_right fun hp => ?_
    exact Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
  have hdiff' : ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      B * omitPerLog + powers := by
    dsimp only [lo, hi] at hpow_eq
    dsimp only [omitPerLog, powers, lo, hi]
    rw [← hpow_eq]
    simpa only [add_assoc] using hdiff
  have htri : ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      ‖trapezoidPsiSum a b wLo wHi ψ t‖ +
        ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b wLo wHi ψ t)
      (trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t)
    simpa [add_sub_cancel] using h
  have hf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_omit_nn : 0 ≤ omitPerLog := by dsimp [omitPerLog]; positivity
  have halg :
      (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀ + trivial) +
      (B * omitPerLog + powers) ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
    dsimp [gAlpha]; nlinarith [mul_nonneg h_omit_nn hf_nn]
  linarith [htri, hpsi, hdiff', halg]

/-- **Combined GRH Prime-Sum Envelope (Cumulative Abel-Summation Mode)**:
    Same linear envelope `c + s * log f + f_coeff * log (4 + |t|)` using `trapezoidZeroSum_le_of_cumulativeBins`. -/
theorem trapezoid_primeSum_envelope_of_cumulativeBins
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b wLo wHi α E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo8 : 8 ≤ a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hE : 1 ≤ E) (hw : 0 < w)
    (n : ℕ) (hn : 1 ≤ n)
    (edges : Fin (n + 1) → ℝ)
    (hedge0 : edges 0 = 0)
    (hedge_mono : Monotone edges)
    (hedge_end : E + w ≤ edges (Fin.last n))
    (coeff shift : Fin n → ℝ)
    (hvalid : ∀ i : Fin n,
      ValidZeroIntervalCoeff α (2 * edges i.succ) 0 (coeff i) (shift i))
    {N : ℕ} (hN_pos : 0 < N) {B : ℝ} (hNB : Real.log (N : ℝ) ≤ B)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let h_val : Fin (n + 1) → ℝ := fun j =>
      if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edges j) else 0
    let A := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) + tailScale / E
    let B₀ := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    let trivial := windowIntegral a b wLo wHi * (Real.exp (-lo / 2) / (1 - Real.exp (-2 * lo)))
    let powers := (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo
    let omitPerLog := Real.exp (-lo / 2) / lo
    let gAlpha := clampedGAlpha α
    ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) +
      A * Real.log (4 + |t|) := by
  intro lo hi jumps variation second factor tailScale h_val A B₀ trivial powers omitPerLog gAlpha
  have hlo : 0 < a - wLo := by linarith
  have hlo1 : 1 ≤ a - wLo := by linarith
  have hpsi := norm_trapezoidPsiSum_le_of_grh hGRH hwLo hwHi hlo hab ψ hprim hψ t
    (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀)
    (fun S hS => trapezoidZeroSum_le_of_cumulativeBins hGRH ψ hprim hψ hwLo hwHi hlo hab hα1 hα2
      hE hw n hn edges hedge0 hedge_mono hedge_end coeff shift hvalid t S hS)
  have hdiff := norm_trapezoidPrimeSum_sub_psi_le hwLo hwHi hlo1 hab hN_pos hNB ψ t
  have hpow_eq :
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)) =
      (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpI => and_congr_right fun hp => ?_
    exact Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
  have hdiff' : ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      B * omitPerLog + powers := by
    dsimp only [lo, hi] at hpow_eq
    dsimp only [omitPerLog, powers, lo, hi]
    rw [← hpow_eq]
    simpa only [add_assoc] using hdiff
  have htri : ‖trapezoidPrimeSum a b wLo wHi N ψ t‖ ≤
      ‖trapezoidPsiSum a b wLo wHi ψ t‖ +
        ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b wLo wHi ψ t)
      (trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t)
    simpa [add_sub_cancel] using h
  have hf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_omit_nn : 0 ≤ omitPerLog := by dsimp [omitPerLog]; positivity
  have halg :
      (A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B₀ + trivial) +
      (B * omitPerLog + powers) ≤
      (gAlpha * A + B₀ + trivial + powers + B * omitPerLog) +
      (A + omitPerLog) * Real.log (f : ℝ) + A * Real.log (4 + |t|) := by
    dsimp [gAlpha]; nlinarith [mul_nonneg h_omit_nn hf_nn]
  linarith [htri, hpsi, hdiff', halg]

/-! ## Section 4: Mellin-Spectral Family Remainder Bounds & Mixed Conductor Orthogonality -/

/-! ### Part 4A: Even Integrals, CRT Character Factorization & Mixed `L²` Orthogonality -/

/-- For an integrable even function `g : ℝ → ℝ`, `∫ t : ℝ, g t = 2 * ∫ t in Ioi 0, g t`. -/
theorem integral_even_real_eq_two_mul_Ioi {g : ℝ → ℝ} (_hg_int : Integrable g)
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have habs : (fun t : ℝ => g |t|) = g := funext fun t => by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven t]
  conv_lhs => rw [← habs]
  exact integral_comp_abs

/-- External CRT product of Dirichlet characters `χ₁ mod m` and `χ₂ mod n` at level `m * n`. -/
def coprimeDirichletCharMul {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ (m * n) :=
  DirichletCharacter.changeLevel (dvd_mul_right m n) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left n m) χ₂

private lemma zmod_ringHom_unique {k : ℕ} [NeZero k] {R : Type*} [Semiring R]
    (f g : ZMod k →+* R) : f = g := by
  ext x
  have hx : ((x.val : ℕ) : ZMod k) = x := ZMod.natCast_zmod_val x
  rw [← hx, map_natCast, map_natCast]

private lemma chineseRemainder_fst {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop z).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) z := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have heq : (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_right m n) (ZMod m) := zmod_ringHom_unique _ _
  exact congrArg (fun φ => φ z) heq

private lemma chineseRemainder_snd {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop z).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) z := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have heq : (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_left n m) (ZMod n) := zmod_ringHom_unique _ _
  exact congrArg (fun φ => φ z) heq

private def crtUnitLeft {m n : ℕ} (hcop : Nat.Coprime m n) : (ZMod m)ˣ →* (ZMod (m * n))ˣ :=
  (Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inl (ZMod m)ˣ (ZMod n)ˣ))

private def crtUnitRight {m n : ℕ} (hcop : Nat.Coprime m n) : (ZMod n)ˣ →* (ZMod (m * n))ˣ :=
  (Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr (ZMod m)ˣ (ZMod n)ˣ))

private lemma crtUnitLeft_cast_left {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (x : (ZMod m)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom (crtUnitLeft hcop x) = x := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_right m n) (ZMod m)
    ((ZMod.chineseRemainder hcop).symm ((x : ZMod m), (1 : ZMod n))) = (x : ZMod m)
  rw [← chineseRemainder_fst hcop, RingEquiv.apply_symm_apply]

private lemma crtUnitLeft_cast_right {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (x : (ZMod m)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom (crtUnitLeft hcop x) = 1 := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_left n m) (ZMod n)
    ((ZMod.chineseRemainder hcop).symm ((x : ZMod m), (1 : ZMod n))) = (1 : ZMod n)
  rw [← chineseRemainder_snd hcop, RingEquiv.apply_symm_apply]

private lemma crtUnitRight_cast_left {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (y : (ZMod n)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom (crtUnitRight hcop y) = 1 := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_right m n) (ZMod m)
    ((ZMod.chineseRemainder hcop).symm ((1 : ZMod m), (y : ZMod n))) = (1 : ZMod m)
  rw [← chineseRemainder_fst hcop, RingEquiv.apply_symm_apply]

private lemma crtUnitRight_cast_right {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (y : (ZMod n)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom (crtUnitRight hcop y) = y := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_left n m) (ZMod n)
    ((ZMod.chineseRemainder hcop).symm ((1 : ZMod m), (y : ZMod n))) = (y : ZMod n)
  rw [← chineseRemainder_snd hcop, RingEquiv.apply_symm_apply]

private lemma crtUnit_mul_decomp {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : (ZMod (m * n))ˣ) :
    crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z) *
    crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z) = z := by
  apply Units.ext
  apply (ZMod.chineseRemainder hcop).injective
  rw [Units.val_mul, map_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul, chineseRemainder_fst hcop]
    have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m)
        (crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z)).val =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) z.val :=
      congrArg Units.val (crtUnitLeft_cast_left hcop
        (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z))
    have h2 : ZMod.castHom (dvd_mul_right m n) (ZMod m)
        (crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z)).val = 1 :=
      congrArg Units.val (crtUnitRight_cast_left hcop
        (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z))
    rw [h1, h2, mul_one]
  · simp only [Prod.snd_mul, chineseRemainder_snd hcop]
    have h1 : ZMod.castHom (dvd_mul_left n m) (ZMod n)
        (crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z)).val = 1 :=
      congrArg Units.val (crtUnitLeft_cast_right hcop
        (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z))
    have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n)
        (crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z)).val =
        ZMod.castHom (dvd_mul_left n m) (ZMod n) z.val :=
      congrArg Units.val (crtUnitRight_cast_right hcop
        (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z))
    rw [h1, h2, one_mul]

/-- Left/right CRT projections of a Dirichlet character mod `m * n` (`Nat.Coprime m n`). -/
def coprimeDirichletCharLeft {m n : ℕ} (hcop : Nat.Coprime m n)
    (ψ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (crtUnitLeft hcop))

def coprimeDirichletCharRight {m n : ℕ} (hcop : Nat.Coprime m n)
    (ψ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ n :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (crtUnitRight hcop))

/-- Exact evaluation of `coprimeDirichletCharMul` on any `a : ℕ` coprime to `m * n`. -/
theorem coprimeDirichletCharMul_eval_nat {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    {a : ℕ} (ha : Nat.Coprime a (m * n)) :
    coprimeDirichletCharMul χ₁ χ₂ (a : ZMod (m * n)) = χ₁ (a : ZMod m) * χ₂ (a : ZMod n) := by
  unfold coprimeDirichletCharMul
  simp only [MulChar.mul_apply]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a (m * n)).mpr ha
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right m n) u,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left n m) u,
    hu, ZMod.cast_natCast (dvd_mul_right m n), ZMod.cast_natCast (dvd_mul_left n m)]

/-- Exact evaluation of `coprimeDirichletCharMul` on any unit `u : (ZMod (m * n))ˣ`. -/
theorem coprimeDirichletCharMul_eval_unit {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) (u : (ZMod (m * n))ˣ) :
    coprimeDirichletCharMul χ₁ χ₂ u.val =
      χ₁ (ZMod.castHom (dvd_mul_right m n) (ZMod m) u.val) *
      χ₂ (ZMod.castHom (dvd_mul_left n m) (ZMod n) u.val) := by
  unfold coprimeDirichletCharMul
  simp only [MulChar.mul_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right m n) u,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left n m) u,
    ZMod.castHom_apply]

/-- CRT bijection `DirichletCharacter ℂ m × DirichletCharacter ℂ n ≃ DirichletCharacter ℂ (m * n)`. -/
def coprimeDirichletCharEquiv {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    DirichletCharacter ℂ m × DirichletCharacter ℂ n ≃ DirichletCharacter ℂ (m * n) where
  toFun p := coprimeDirichletCharMul p.1 p.2
  invFun ψ := (coprimeDirichletCharLeft hcop ψ, coprimeDirichletCharRight hcop ψ)
  left_inv p := by
    rcases p with ⟨χ₁, χ₂⟩
    refine Prod.ext ?_ ?_
    · ext x
      change coprimeDirichletCharLeft hcop (coprimeDirichletCharMul χ₁ χ₂) x.val = χ₁ x.val
      unfold coprimeDirichletCharLeft
      rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply,
        MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, coprimeDirichletCharMul_eval_unit]
      have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) (crtUnitLeft hcop x).val = x.val :=
        congrArg Units.val (crtUnitLeft_cast_left hcop x)
      have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) (crtUnitLeft hcop x).val = 1 :=
        congrArg Units.val (crtUnitLeft_cast_right hcop x)
      rw [h1, h2, map_one, mul_one]
    · ext y
      change coprimeDirichletCharRight hcop (coprimeDirichletCharMul χ₁ χ₂) y.val = χ₂ y.val
      unfold coprimeDirichletCharRight
      rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply,
        MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, coprimeDirichletCharMul_eval_unit]
      have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) (crtUnitRight hcop y).val = 1 :=
        congrArg Units.val (crtUnitRight_cast_left hcop y)
      have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) (crtUnitRight hcop y).val = y.val :=
        congrArg Units.val (crtUnitRight_cast_right hcop y)
      rw [h1, h2, map_one, one_mul]
  right_inv ψ := by
    ext z
    change coprimeDirichletCharMul (coprimeDirichletCharLeft hcop ψ)
      (coprimeDirichletCharRight hcop ψ) z.val = ψ z.val
    rw [coprimeDirichletCharMul_eval_unit]
    set z1 : (ZMod m)ˣ := Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z
    set z2 : (ZMod n)ˣ := Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z
    have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) z.val = z1.val := rfl
    have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) z.val = z2.val := rfl
    rw [h1, h2]
    unfold coprimeDirichletCharLeft coprimeDirichletCharRight
    rw [MulChar.ofUnitHom_eq, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe,
      MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, MulChar.coe_equivToUnitHom,
      ← map_mul, ← Units.val_mul, crtUnit_mul_decomp hcop z]

/-- Multiplicativity of conductor under CRT product:
    `(coprimeDirichletCharMul χ₁ χ₂).conductor = χ₁.conductor * χ₂.conductor`. -/
theorem coprimeDirichletCharMul_conductor {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    (coprimeDirichletCharMul χ₁ χ₂).conductor = χ₁.conductor * χ₂.conductor := by
  have hmn : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  set ψ := coprimeDirichletCharMul χ₁ χ₂
  have hcop_c : Nat.Coprime χ₁.conductor χ₂.conductor :=
    hcop.coprime_dvd_left χ₁.conductor_dvd_level |>.coprime_dvd_right χ₂.conductor_dvd_level
  have hdvd1 : ψ.conductor ∣ χ₁.conductor * χ₂.conductor := by
    have h1 := DirichletCharacter.conductor_mul_dvd_lcm_conductor
      (DirichletCharacter.changeLevel (dvd_mul_right m n) χ₁)
      (DirichletCharacter.changeLevel (dvd_mul_left n m) χ₂)
    rw [DirichletCharacter.conductor_changeLevel χ₁ (dvd_mul_right m n),
      DirichletCharacter.conductor_changeLevel χ₂ (dvd_mul_left n m),
      hcop_c.lcm_eq_mul] at h1
    exact h1
  have hdvd2 : χ₁.conductor * χ₂.conductor ∣ ψ.conductor := by
    set c := ψ.conductor
    set c₁ := Nat.gcd c m
    set c₂ := Nat.gcd c n
    have hc_dvd : c ∣ m * n := ψ.conductor_dvd_level
    have hc_eq : c = c₁ * c₂ := by
      have hg : Nat.gcd c (m * n) = c := Nat.gcd_eq_left hc_dvd
      rw [← hg, hcop.gcd_mul]
    have hc1_dvd : c₁ ∣ m := Nat.gcd_dvd_right c m
    have hc2_dvd : c₂ ∣ n := Nat.gcd_dvd_right c n
    have hcop_c12 : Nat.Coprime c₁ c₂ :=
      hcop.coprime_dvd_left hc1_dvd |>.coprime_dvd_right hc2_dvd
    have hc_ne : c ≠ 0 := by
      intro hc0
      have := (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp hc0
      exact NeZero.ne (m * n) this
    have hc1_ne : NeZero c₁ := ⟨fun h => hc_ne (by rw [hc_eq, h, zero_mul])⟩
    have hc2_ne : NeZero c₂ := ⟨fun h => hc_ne (by rw [hc_eq, h, mul_zero])⟩
    -- Cast `ψ.primitiveCharacter` to modulus `c₁ * c₂` and split by CRT
    have hsplit : ∃ (ψ₁ : DirichletCharacter ℂ c₁) (ψ₂ : DirichletCharacter ℂ c₂),
        DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
          (coprimeDirichletCharMul ψ₁ ψ₂) = ψ := by
      have hcast : ∀ {d : ℕ} (hd : d = c₁ * c₂) (hdmn : d ∣ m * n) (ψ₀ : DirichletCharacter ℂ d),
          DirichletCharacter.changeLevel hdmn ψ₀ = ψ →
          ∃ (ψ₁ : DirichletCharacter ℂ c₁) (ψ₂ : DirichletCharacter ℂ c₂),
            DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
              (coprimeDirichletCharMul ψ₁ ψ₂) = ψ := by
        intro d hd hdmn ψ₀ hψ₀
        subst hd
        refine ⟨coprimeDirichletCharLeft hcop_c12 ψ₀, coprimeDirichletCharRight hcop_c12 ψ₀, ?_⟩
        have heq := (coprimeDirichletCharEquiv hcop_c12).right_inv ψ₀
        change coprimeDirichletCharMul (coprimeDirichletCharLeft hcop_c12 ψ₀)
          (coprimeDirichletCharRight hcop_c12 ψ₀) = ψ₀ at heq
        rw [heq]; exact hψ₀
      exact hcast hc_eq hc_dvd ψ.primitiveCharacter ψ.changeLevel_primitiveCharacter
    obtain ⟨ψ₁, ψ₂, hψ_eq⟩ := hsplit
    have hcl_mul :
        DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
          (coprimeDirichletCharMul ψ₁ ψ₂) =
        coprimeDirichletCharMul
          (DirichletCharacter.changeLevel hc1_dvd ψ₁)
          (DirichletCharacter.changeLevel hc2_dvd ψ₂) := by
      unfold coprimeDirichletCharMul
      rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
        ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
    have hmul_eq :
        coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
          (DirichletCharacter.changeLevel hc2_dvd ψ₂) = coprimeDirichletCharMul χ₁ χ₂ :=
      hcl_mul.symm.trans hψ_eq
    have hχ₁_eq : DirichletCharacter.changeLevel hc1_dvd ψ₁ = χ₁ := by
      have h := congrArg (coprimeDirichletCharLeft hcop) hmul_eq
      have hl1 : coprimeDirichletCharLeft hcop
          (coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
            (DirichletCharacter.changeLevel hc2_dvd ψ₂)) =
          DirichletCharacter.changeLevel hc1_dvd ψ₁ :=
        congrArg Prod.fst ((coprimeDirichletCharEquiv hcop).left_inv
          (DirichletCharacter.changeLevel hc1_dvd ψ₁, DirichletCharacter.changeLevel hc2_dvd ψ₂))
      have hl2 : coprimeDirichletCharLeft hcop (coprimeDirichletCharMul χ₁ χ₂) = χ₁ :=
        congrArg Prod.fst ((coprimeDirichletCharEquiv hcop).left_inv (χ₁, χ₂))
      exact hl1.symm.trans (h.trans hl2)
    have hχ₂_eq : DirichletCharacter.changeLevel hc2_dvd ψ₂ = χ₂ := by
      have h := congrArg (coprimeDirichletCharRight hcop) hmul_eq
      have hr1 : coprimeDirichletCharRight hcop
          (coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
            (DirichletCharacter.changeLevel hc2_dvd ψ₂)) =
          DirichletCharacter.changeLevel hc2_dvd ψ₂ :=
        congrArg Prod.snd ((coprimeDirichletCharEquiv hcop).left_inv
          (DirichletCharacter.changeLevel hc1_dvd ψ₁, DirichletCharacter.changeLevel hc2_dvd ψ₂))
      have hr2 : coprimeDirichletCharRight hcop (coprimeDirichletCharMul χ₁ χ₂) = χ₂ :=
        congrArg Prod.snd ((coprimeDirichletCharEquiv hcop).left_inv (χ₁, χ₂))
      exact hr1.symm.trans (h.trans hr2)
    have h1 : χ₁.conductor ∣ c₁ := by
      rw [← hχ₁_eq, DirichletCharacter.conductor_changeLevel]; exact ψ₁.conductor_dvd_level
    have h2 : χ₂.conductor ∣ c₂ := by
      rw [← hχ₂_eq, DirichletCharacter.conductor_changeLevel]; exact ψ₂.conductor_dvd_level
    rw [hc_eq]
    exact Nat.mul_dvd_mul h1 h2
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Primitivity equivalence under CRT product for coprime nonzero moduli `m, n`. -/
theorem coprimeDirichletCharMul_isPrimitive_iff {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    (coprimeDirichletCharMul χ₁ χ₂).IsPrimitive ↔ χ₁.IsPrimitive ∧ χ₂.IsPrimitive := by
  simp only [DirichletCharacter.isPrimitive_def, coprimeDirichletCharMul_conductor hcop]
  constructor
  · intro heq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h1 : χ₁.conductor ≤ m := Nat.le_of_dvd hm_pos χ₁.conductor_dvd_level
    have h2 : χ₂.conductor ≤ n := Nat.le_of_dvd hn_pos χ₂.conductor_dvd_level
    have h1_pos : 0 < χ₁.conductor := by
      by_contra h0; have : χ₁.conductor = 0 := by lia
      rw [this, zero_mul] at heq; exact Nat.mul_ne_zero hm_pos.ne' hn_pos.ne' heq.symm
    have h2_pos : 0 < χ₂.conductor := by
      by_contra h0; have : χ₂.conductor = 0 := by lia
      rw [this, mul_zero] at heq; exact Nat.mul_ne_zero hm_pos.ne' hn_pos.ne' heq.symm
    constructor
    · by_contra hne
      have hlt : χ₁.conductor < m := lt_of_le_of_ne h1 hne
      have : χ₁.conductor * χ₂.conductor < m * n :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt h2_pos) (Nat.mul_le_mul_left m h2)
      lia
    · by_contra hne
      have hlt : χ₂.conductor < n := lt_of_le_of_ne h2 hne
      have : χ₁.conductor * χ₂.conductor < m * n :=
        lt_of_le_of_lt (Nat.mul_le_mul_right χ₂.conductor h1) (Nat.mul_lt_mul_of_pos_left hlt hm_pos)
      lia
  · rintro ⟨h1, h2⟩; rw [h1, h2]

private lemma zmod_eq_iff_dvd_natAbs {ℓ p q : ℕ} :
    (p : ZMod ℓ) = (q : ZMod ℓ) ↔ ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
  rw [← Int.natCast_dvd]
  have h1 : ((p : ZMod ℓ) = (q : ZMod ℓ)) ↔ (((p : ℤ) - (q : ℤ) : ℤ) : ZMod ℓ) = 0 := by
    push_cast; rw [sub_eq_zero]
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Exact Squarefree Primitive-Character Orthogonality (`sum_primitive_char_prod_primes`)**:
    For any finite set `U` of distinct primes and `p, q` coprime to `∏ ℓ ∈ U, ℓ`:
    `∑*_{ψ mod ∏ U} ψ(p) * star (ψ(q)) = ∏ ℓ ∈ U, (if ℓ ∣ |p - q| then (ℓ - 2) else -1)`. -/
theorem sum_primitive_char_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime)
    {p q : ℕ} (hp : Nat.Coprime p (∏ ℓ ∈ U, ℓ)) (hq : Nat.Coprime q (∏ ℓ ∈ U, ℓ)) :
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive),
        ψ (p : ZMod (∏ ℓ ∈ U, ℓ)) * star (ψ (q : ZMod (∏ ℓ ∈ U, ℓ))) =
      ∏ ℓ ∈ U, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1) := by
  induction U using Finset.induction_on with
  | empty =>
    change ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
        ψ (p : ZMod 1) * star (ψ (q : ZMod 1)) = 1
    have h1 : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim ψ 1
      · rintro rfl
        rw [DirichletCharacter.isPrimitive_def]
        exact DirichletCharacter.conductor_one
    rw [h1, Finset.sum_singleton]
    have hu_p : IsUnit (p : ZMod 1) := (ZMod.isUnit_iff_coprime p 1).mpr (Nat.coprime_one_right p)
    have hu_q : IsUnit (q : ZMod 1) := (ZMod.isUnit_iff_coprime q 1).mpr (Nat.coprime_one_right q)
    rw [MulChar.one_apply hu_p, MulChar.one_apply hu_q]; simp
  | @insert ℓ s hℓs ih =>
    have hℓ_pr : ℓ.Prime := hU ℓ (Finset.mem_insert_self ℓ s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
    have hcop_ℓs : Nat.Coprime ℓ (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hℓ_pr (hs_pr r hr)).mpr (fun heq => hℓs (heq ▸ hr))
    have hprod_eq : ∏ r ∈ insert ℓ s, r = ℓ * ∏ r ∈ s, r := Finset.prod_insert hℓs
    have hℓ_ne : NeZero ℓ := ⟨hℓ_pr.ne_zero⟩
    have hs_ne : NeZero (∏ r ∈ s, r) := ⟨(prod_primes_pos hs_pr).ne'⟩
    have hFact : Fact ℓ.Prime := ⟨hℓ_pr⟩
    rw [hprod_eq] at hp hq
    have hp_ℓ : Nat.Coprime p ℓ := hp.coprime_dvd_right (dvd_mul_right ℓ _)
    have hp_s : Nat.Coprime p (∏ r ∈ s, r) := hp.coprime_dvd_right (dvd_mul_left _ ℓ)
    have hq_ℓ : Nat.Coprime q ℓ := hq.coprime_dvd_right (dvd_mul_right ℓ _)
    have hq_s : Nat.Coprime q (∏ r ∈ s, r) := hq.coprime_dvd_right (dvd_mul_left _ ℓ)
    -- Rewrite the LHS sum along `hprod_eq`
    have hrew : ∀ {m : ℕ} (hm : m = ℓ * ∏ r ∈ s, r),
        (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (·.IsPrimitive),
            ψ (p : ZMod m) * star (ψ (q : ZMod m))) =
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (ℓ * ∏ r ∈ s, r))).filter (·.IsPrimitive),
            ψ (p : ZMod (ℓ * ∏ r ∈ s, r)) * star (ψ (q : ZMod (ℓ * ∏ r ∈ s, r))) := by
      rintro m rfl; rfl
    rw [hrew hprod_eq, Finset.prod_insert hℓs]
    -- Bijection `Prim(ℓ) × Prim(∏ s) ≃ Prim(ℓ * ∏ s)` via `coprimeDirichletCharMul`
    set Pℓ := (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (·.IsPrimitive)
    set Ps := (Finset.univ : Finset (DirichletCharacter ℂ (∏ r ∈ s, r))).filter (·.IsPrimitive)
    set Pprod := (Finset.univ : Finset (DirichletCharacter ℂ (ℓ * ∏ r ∈ s, r))).filter (·.IsPrimitive)
    have hbij :
        ∑ ψ ∈ Pprod, ψ (p : ZMod (ℓ * ∏ r ∈ s, r)) * star (ψ (q : ZMod (ℓ * ∏ r ∈ s, r))) =
        ∑ pair ∈ Pℓ ×ˢ Ps,
          (pair.1 (p : ZMod ℓ) * star (pair.1 (q : ZMod ℓ))) *
          (pair.2 (p : ZMod (∏ r ∈ s, r)) * star (pair.2 (q : ZMod (∏ r ∈ s, r)))) := by
      symm
      refine Finset.sum_nbij (fun pair : DirichletCharacter ℂ ℓ × DirichletCharacter ℂ (∏ r ∈ s, r) =>
          coprimeDirichletCharMul pair.1 pair.2) ?_ ?_ ?_ ?_
      · intro pair hpair
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpair
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (coprimeDirichletCharMul_isPrimitive_iff hcop_ℓs pair.1 pair.2).mpr
            ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩
      · intro a _ b _ heq
        exact (coprimeDirichletCharEquiv hcop_ℓs).injective heq
      · intro ψ hψ
        have hψ_pr : ψ.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_coe.mp hψ)).2
        set pre := (coprimeDirichletCharEquiv hcop_ℓs).symm ψ
        have heq : coprimeDirichletCharMul pre.1 pre.2 = ψ :=
          (coprimeDirichletCharEquiv hcop_ℓs).apply_symm_apply ψ
        have hpr12 : pre.1.IsPrimitive ∧ pre.2.IsPrimitive :=
          (coprimeDirichletCharMul_isPrimitive_iff hcop_ℓs pre.1 pre.2).mp (heq ▸ hψ_pr)
        exact ⟨pre, Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr12.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr12.2⟩⟩), heq⟩
      · intro pair _
        rw [coprimeDirichletCharMul_eval_nat pair.1 pair.2 hp,
          coprimeDirichletCharMul_eval_nat pair.1 pair.2 hq, star_mul']
        ring
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    · obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p ℓ).mpr hp_ℓ
      obtain ⟨uq, huq⟩ := (ZMod.isUnit_iff_coprime q ℓ).mpr hq_ℓ
      have hsum_ℓ := sum_primitive_char_prime (ℓ := ℓ) up uq
      have hiff : up = uq ↔ ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
        rw [← Units.val_inj, hup, huq, zmod_eq_iff_dvd_natAbs]
      simp only [hup, huq] at hsum_ℓ
      simpa only [hiff] using hsum_ℓ
    · exact ih hs_pr hp_s hq_s

/-- Exact cardinality of primitive Dirichlet characters modulo squarefree `∏ ℓ ∈ U, ℓ`:
    `φ*(∏ U) = ∏ ℓ ∈ U, (ℓ - 2)`. -/
theorem card_primitive_char_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive)).card : ℝ) =
      ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := by
  have h1 := sum_primitive_char_prod_primes U hU (p := 1) (q := 1) (Nat.coprime_one_left _) (Nat.coprime_one_left _)
  have hlhs :
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive),
          ψ (1 : ZMod (∏ ℓ ∈ U, ℓ)) * star (ψ (1 : ZMod (∏ ℓ ∈ U, ℓ))) =
      ((((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive)).card : ℝ) : ℂ) := by
    simp
  have hrhs :
      (∏ ℓ ∈ U, (if ℓ ∣ Int.natAbs ((1 : ℤ) - (1 : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) =
      ((∏ ℓ ∈ U, ((ℓ : ℝ) - 2) : ℝ) : ℂ) := by
    simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte]
    push_cast
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have h2 : 2 ≤ ℓ := (hU ℓ hℓ).two_le
    rw [Nat.cast_sub h2, Nat.cast_ofNat]
  simp only [Nat.cast_one] at h1
  rw [hlhs, hrhs] at h1
  exact Complex.ofReal_injective h1

/-- Effective diagonal factor: `primDiagFactor U` when `prim = true`, else `1`. -/
def effDiagFactor (prim : Bool) (U : Finset ℕ) : ℝ :=
  if prim then primDiagFactor U else 1

/-- Effective spacing factor: `primSpaceFactor U` when `prim = true`, else `1 / ∏ U`. -/
def effSpaceFactor (prim : Bool) (U : Finset ℕ) : ℝ :=
  if prim then primSpaceFactor U else 1 / (∏ ℓ ∈ U, (ℓ : ℝ))

/-- Effective interpolated conductor weight on `U` (`primInterpWeight` when `prim = true`,
    `φ(∏ U) * (∏ U)^(-σ)` when `prim = false`). -/
def effInterpWeight (prim : Bool) (σ : ℝ) (U : Finset ℕ) : ℝ :=
  (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (effDiagFactor prim U) ^ (1 - σ) * (effSpaceFactor prim U) ^ σ

theorem effDiagFactor_nonneg (prim : Bool) {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effDiagFactor prim U := by
  cases prim
  · simp [effDiagFactor]
  · exact primDiagFactor_nonneg hU

theorem effSpaceFactor_nonneg (prim : Bool) {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effSpaceFactor prim U := by
  cases prim
  · simp only [effSpaceFactor, Bool.false_eq_true, ↓reduceIte]
    exact div_nonneg zero_le_one (Finset.prod_nonneg fun ℓ hℓ => Nat.cast_nonneg ℓ)
  · exact primSpaceFactor_nonneg hU

theorem effInterpWeight_nonneg (prim : Bool) {σ : ℝ} {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effInterpWeight prim σ U := by
  unfold effInterpWeight
  have h1 : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := Finset.prod_nonneg fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
    linarith
  exact mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg (effDiagFactor_nonneg prim hU) _))
    (Real.rpow_nonneg (effSpaceFactor_nonneg prim hU) _)

theorem effInterpWeight_true_eq (σ : ℝ) (U : Finset ℕ) :
    effInterpWeight true σ U = primInterpWeight σ U := rfl

theorem effInterpWeight_false_eq {σ : ℝ} {U : Finset ℕ} :
    effInterpWeight false σ U = (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U, (ℓ : ℝ)) ^ (-σ) := by
  unfold effInterpWeight effDiagFactor effSpaceFactor
  simp only [Bool.false_eq_true, ↓reduceIte, Real.one_rpow, mul_one, one_div]
  rw [Real.inv_rpow (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ), Real.rpow_neg
    (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]

/-- Unified deletion contraction for BOTH `prim = true` (`primInterpWeight`) and `prim = false`
    (`φ(u) * u^(-σ)`), for all `σ ∈ [0, 1]` and any deleted subset `R ⊆ E` of odd primes `≥ 3`! -/
theorem effInterpWeight_deletion_contraction (prim : Bool) (coeff : Finset ℕ → ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - 1 / ((p : ℝ) - 1))) *
        nontrivialConductorSum (upperConductorCoeff coeff (E \ R)) (effInterpWeight prim σ) (E \ R) ≤
      nontrivialConductorSum (upperConductorCoeff coeff E) (effInterpWeight prim σ) E := by
  cases prim with
  | true => exact primInterpWeight_deletion_contraction coeff hσ0 hσ1 hE hR
  | false =>
    refine iterate_folded_deletions coeff (effInterpWeight false σ) (fun p => 1 - 1 / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
    · intro p hp
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
    · intro u hu; exact effInterpWeight_nonneg false fun p hp => hE p (hu hp)
    · intro p hpE u hu
      have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
      have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hpE
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [effInterpWeight_false_eq, effInterpWeight_false_eq,
        Finset.prod_insert hpU, Finset.prod_insert hpU,
        Real.mul_rpow hp_pos.le (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]
      have hfac_ge : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (-σ) := by
        have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
          have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp [h1']; ring]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp_pos]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
      calc (1 - 1 / ((p : ℝ) - 1)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ))
          ≤ (((p : ℝ) - 1) * (p : ℝ) ^ (-σ)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right hfac_ge (by
              have := effInterpWeight_nonneg false (σ := σ) huE
              rwa [effInterpWeight_false_eq] at this)
        _ = ((p : ℝ) - 1) * (∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * ((p : ℝ) ^ (-σ) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) := by ring

/-- Same deletion contraction for `fullConductorSum` (needed when `D_tail ≠ ∅`). -/
theorem effInterpWeight_full_deletion_contraction (prim : Bool) (coeff : Finset ℕ → ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - 1 / ((p : ℝ) - 1))) *
        fullConductorSum (upperConductorCoeff coeff (E \ R)) (effInterpWeight prim σ) (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) (effInterpWeight prim σ) E := by
  refine iterate_fullConductorSum_deletions coeff (effInterpWeight prim σ)
    (fun p => 1 - 1 / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
  · intro p hp
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
  · intro u hu; exact effInterpWeight_nonneg prim fun p hp => hE p (hu hp)
  · intro p hpE u hu
    have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
    have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
    cases prim with
    | true =>
      rw [effInterpWeight_true_eq, effInterpWeight_true_eq, primInterpWeight_insert (hE p hpE) huE hpU]
      exact mul_le_mul_of_nonneg_right (primitive_moment_real_step (hE p hpE) hσ0 hσ1)
        (primInterpWeight_nonneg huE)
    | false =>
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hpE
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [effInterpWeight_false_eq, effInterpWeight_false_eq,
        Finset.prod_insert hpU, Finset.prod_insert hpU,
        Real.mul_rpow hp_pos.le (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]
      have hfac_ge : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (-σ) := by
        have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
          have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp [h1']; ring]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp_pos]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
      calc (1 - 1 / ((p : ℝ) - 1)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ))
          ≤ (((p : ℝ) - 1) * (p : ℝ) ^ (-σ)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right hfac_ge (by
              have := effInterpWeight_nonneg false (σ := σ) huE
              rwa [effInterpWeight_false_eq] at this)
        _ = ((p : ℝ) - 1) * (∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * ((p : ℝ) ^ (-σ) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) := by ring

/-- Weighted character-twisted prime Dirichlet polynomial `∑_{p ∈ P} w(p) * χ(p) * p^(-1/2 - it)`. -/
def primeCharSum (P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ :=
  ∑ p ∈ P, ((w p : ℝ) : ℂ) * χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

private lemma norm_prime_cpow_neg_half (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ = 1 / Real.sqrt (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
  have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
  rw [hre, Real.rpow_neg hpR.le, ← Real.sqrt_eq_rpow, one_div]

private lemma sum_all_char_mul_star {d : ℕ} [NeZero d] {p q : ℕ}
    (hp : Nat.Coprime p d) (hq : Nat.Coprime q d) :
    ∑ χ : DirichletCharacter ℂ d, χ (p : ZMod d) * star (χ (q : ZMod d)) =
      if d ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d : ℂ) else 0 := by
  obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p d).mpr hp
  obtain ⟨uq, huq⟩ := (ZMod.isUnit_iff_coprime q d).mpr hq
  have hmul : ∀ χ : DirichletCharacter ℂ d,
      χ (p : ZMod d) * star (χ (q : ZMod d)) = χ (uq.val)⁻¹ * χ (p : ZMod d) := by
    intro χ
    rw [mul_comm, ← huq]
    congr 1
    have hunit : ‖χ uq.val‖ = 1 := χ.unit_norm_eq_one uq
    have hmul_s : χ uq.val * star (χ uq.val) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
    have hmul_i : χ uq.val * χ (uq.val)⁻¹ = 1 := by
      rw [← map_mul, ZMod.inv_coe_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hne0 : χ uq.val ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_s; exact zero_ne_one hmul_s
    exact mul_left_cancel₀ hne0 (hmul_s.trans hmul_i.symm)
  simp_rw [hmul]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit uq) (p : ZMod d), huq]
  have hiff : (q : ZMod d) = (p : ZMod d) ↔ d ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
    rw [eq_comm, zmod_eq_iff_dvd_natAbs]
  simp only [hiff]

private lemma totient_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (Nat.totient (∏ ℓ ∈ U, ℓ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert ℓ s hℓs ih =>
    have hℓ_pr : ℓ.Prime := hU ℓ (Finset.mem_insert_self ℓ s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime ℓ (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hℓ_pr (hs_pr r hr)).mpr (fun heq => hℓs (heq ▸ hr))
    rw [Finset.prod_insert hℓs, Finset.prod_insert hℓs, Nat.totient_mul hcop,
      Nat.totient_prime hℓ_pr, Nat.cast_mul, ih hs_pr, Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one]

/-- **Unified Mixed Head/Tail `L²` Orthogonality Bound (`mixed_char_l2_bound`)**:
    For disjoint sets `U_h` (head primes `≥ 3`, summed over primitive characters when `prim = true`
    or all/primitive characters when `prim = false`) and `D_t` (tail primes `≥ 3`, summed over ALL
    characters mod `d_t = ∏ D_t`), any prime set `P` disjoint from `U_h ∪ D_t`, and any `2g`-spacing
    bounds `(M_diag, M_off)`:
    `(1 / (φ(u_h) * φ(d_t))) * ∑*_{ψ_h mod u_h} ∑_{χ_t mod d_t} ‖S_P(Φ(ψ_h, χ_t), t)‖²`
    `≤ effDiagFactor prim U_h * M_diag + (effSpaceFactor prim U_h / d_t) * M_off`! -/
theorem mixed_char_l2_bound (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (P : Finset ℕ) (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ P, 0 ≤ a p)
    (M_diag M_off : ℝ) (hMd_nn : 0 ≤ M_diag) (hMo_nn : 0 ≤ M_off)
    (hdiag : ∑ p ∈ P, a p ^ 2 / (p : ℝ) ≤ M_diag)
    (hoff : ∀ G ∈ U_h.powerset,
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ))))
    (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
    avg ≤ effDiagFactor prim U_h * M_diag + (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off ∧
    Real.sqrt avg ≤
      Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off := by
  intro u_h d_t avg
  have hu_ne : NeZero u_h := ⟨(prod_primes_pos hUh_pr).ne'⟩
  have hd_ne : NeZero d_t := ⟨(prod_primes_pos hDt_pr).ne'⟩
  have hdt_pos : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr (prod_primes_pos hDt_pr)
  have hphi_u_pos : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
    linarith
  have hphi_d_pos : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  have htot_u : (Nat.totient u_h : ℝ) = ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := totient_prod_primes U_h hUh_pr
  have htot_d : (Nat.totient d_t : ℝ) = ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := totient_prod_primes D_t hDt_pr
  have hcop_ud : Nat.Coprime u_h d_t :=
    Nat.Coprime.prod_left fun ℓ₁ h₁ => Nat.Coprime.prod_right fun ℓ₂ h₂ =>
      (Nat.coprime_primes (hUh_pr ℓ₁ h₁) (hDt_pr ℓ₂ h₂)).mpr
        (fun heq => Finset.disjoint_left.mp hdisj h₁ (heq ▸ h₂))
  have havg_nn : 0 ≤ avg := by
    dsimp [avg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Rewrite `‖primeCharSum‖^2` using `Complex.mul_conj` and swap sums!
  have hP_cop_u : ∀ p ∈ P, Nat.Coprime p u_h := fun p hp =>
    (hP_cop p hp).coprime_dvd_right (dvd_mul_right u_h d_t)
  have hP_cop_d : ∀ p ∈ P, Nat.Coprime p d_t := fun p hp =>
    (hP_cop p hp).coprime_dvd_right (dvd_mul_left d_t u_h)
  have hexpand_sq : ∀ (ψ_h : DirichletCharacter ℂ u_h) (χ_t : DirichletCharacter ℂ d_t),
      ((‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P,
          (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
            star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
          (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
          (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
    intro ψ_h χ_t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    unfold primeCharSum
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [coprimeDirichletCharMul_eval_nat ψ_h χ_t (hP_cop p hp),
      coprimeDirichletCharMul_eval_nat ψ_h χ_t (hP_cop q hq)]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hmain : avg ≤ effDiagFactor prim U_h * M_diag + (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off := by
    cases prim with
    | true =>
      -- Exact primitive orthogonality on `U_h` × full orthogonality on `D_t`
      have hsumC :
          ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ P, ∑ q ∈ P,
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
            (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0) := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hexpand_sq]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) (t := P)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfac :
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
                (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
                (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) =
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
            (∑ χ_t : DirichletCharacter ℂ d_t,
              χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, sum_primitive_char_prod_primes U_h hUh_pr (hP_cop_u p hp) (hP_cop_u q hq),
          sum_all_char_mul_star (hP_cop_d p hp) (hP_cop_d q hq)]
      have hS_nn : 0 ≤ ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ d_t,
            ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_le :
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
            ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                  ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0))) := by
        have hnorm_eq :
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 =
            ‖((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
        rw [hnorm_eq, hsumC]
        calc ‖∑ p ∈ P, ∑ q ∈ P, _‖
            ≤ ∑ p ∈ P, ∑ q ∈ P,
                ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
                ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
                  ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                    (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                      ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0))) := by
              rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hsplit_q :
                  ∑ q ∈ P,
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ =
                  ‖(((a p * a p : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    star ((p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                  (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                  (if d_t ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ +
                  ∑ q ∈ P.filter (fun q => q ≠ p),
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ := by
                rw [← Finset.add_sum_erase _ _ hp]
                congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext q; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
              rw [hsplit_q]
              congr 1
              · simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 p hp)),
                  norm_star, norm_prime_cpow_neg_half p (hP_pos p hp) t, norm_prod,
                  Complex.norm_natCast, htot_d]
                have hsq_p : (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) = 1 / (p : ℝ) := by
                  rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg p)]
                have hprod_u : (∏ ℓ ∈ U_h, ((ℓ - 2 : ℕ) : ℝ)) = ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) :=
                  Finset.prod_congr rfl fun ℓ hℓ => by rw [Nat.cast_sub (by have := hUh3 ℓ hℓ; lia), Nat.cast_ofNat]
                rw [hprod_u]
                calc a p * a p * (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) *
                        (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))
                    = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) *
                        (a p * a p * ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)))) := by ring
                  _ = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (a p ^ 2 / (p : ℝ)) := by
                        rw [hsq_p]; ring
              · rw [Finset.mul_sum, Finset.sum_filter (p := fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  Finset.sum_filter (p := fun q => q ≠ p)]
                refine Finset.sum_congr rfl fun q hq => ?_
                by_cases hne : q ≠ p
                · by_cases hd : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))
                  · have hqne : (q ≠ p) ↔ True := iff_true_intro hne
                    have hqhd : (d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) ↔ True := iff_true_intro hd
                    simp only [hqne, hqhd, and_self, ↓reduceIte, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 q hq)), norm_star,
                      norm_prime_cpow_neg_half p (hP_pos p hp) t,
                      norm_prime_cpow_neg_half q (hP_pos q hq) t, norm_prod,
                      Complex.norm_natCast, htot_d]
                    have hnorm_u :
                        ∏ ℓ ∈ U_h, ‖if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1‖ =
                        ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                      Finset.prod_congr rfl fun ℓ hℓ => norm_prime_primitive_orthog (hUh3 ℓ hℓ) _
                    rw [hnorm_u, Real.sqrt_mul (Nat.cast_nonneg p)]
                    ring
                  · simp [hne, hd]
                · simp [hne]
      -- Expand `∏ ℓ ∈ U_h, (1 + (ℓ - 3) * 1_{ℓ | |p-q|})` and apply `hoff`!
      have hoff_tot :
          ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
              ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) ≤
          ((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by
        have hexp :
            ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
              (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) =
            ∑ G ∈ U_h.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
          calc _ = ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                ∑ G ∈ U_h.powerset, (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                  ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [prod_one_add_dvd_eq_sum_powerset U_h hUh_pr, Finset.mul_sum]
            _ = ∑ p ∈ P, ∑ G ∈ U_h.powerset,
                  ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                    (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                      ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ G ∈ U_h.powerset, ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                    ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun G hG => ?_
                have hcop_Gd : Nat.Coprime (∏ ℓ ∈ G, ℓ) d_t :=
                  hcop_ud.coprime_dvd_left (prod_dvd_prod_of_subset (Finset.mem_powerset.mp hG))
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hmul_dvd : ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ↔
                    d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) :=
                  ⟨fun h => ⟨dvd_of_mul_left_dvd h, dvd_of_mul_right_dvd h⟩,
                   fun ⟨hd, hG'⟩ => hcop_Gd.mul_dvd_of_dvd_of_dvd hG' hd⟩
                by_cases h1 : q ≠ p <;> by_cases h2 : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  by_cases h3 : (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  simp [h1, h2, h3, hmul_dvd]
                ring
        rw [hexp, ← sum_powerset_primSpace_eq U_h (fun ℓ hℓ => (hUh_pr ℓ hℓ).pos),
          Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_le_sum fun G hG => ?_
        have hG3 : ∀ ℓ ∈ G, 0 ≤ (ℓ : ℝ) - 3 := fun ℓ hℓ => by
          have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ ((Finset.mem_powerset.mp hG) hℓ)
          linarith
        have hcast_d : (∏ ℓ ∈ D_t, (ℓ : ℝ)) = (d_t : ℝ) := by dsimp [d_t]; rw [Nat.cast_prod]
        have hG_bd := hoff G hG
        rw [hcast_d] at hG_bd
        calc (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
                ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))
            ≤ (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (d_t : ℝ))) :=
              mul_le_mul_of_nonneg_left hG_bd (Finset.prod_nonneg hG3)
          _ = ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) / (∏ ℓ ∈ G, (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by ring
      have hdiag_fac : (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) = primDiagFactor U_h := by
        unfold primDiagFactor; rw [Finset.prod_div_distrib]
      have hspace_fac : (∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) = primSpaceFactor U_h := by
        unfold primSpaceFactor; rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun ℓ _ => div_div _ _ _
      have hD_nn : 0 ≤ ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) := Finset.prod_nonneg fun ℓ hℓ => by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
        linarith
      dsimp only [avg, effDiagFactor, effSpaceFactor]
      simp only [↓reduceIte]
      calc (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) * _
          ≤ (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
              ((∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
                ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * M_diag +
                  ((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (d_t : ℝ)) * M_off)) :=
            mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdiag hD_nn) hoff_tot) hphi_d_pos.le)) (by positivity)
        _ = ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) * M_diag +
              (((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) / (d_t : ℝ)) * M_off := by
            field_simp [hphi_u_pos.ne', hphi_d_pos.ne', hdt_pos.ne']
        _ = primDiagFactor U_h * M_diag + (primSpaceFactor U_h / (d_t : ℝ)) * M_off := by
            rw [hdiag_fac, hspace_fac]
    | false =>
      -- Enlarge `Prim(u_h) ⊆ AllChars(u_h)` and apply full orthogonality on `u_h * d_t`!
      have henlarge :
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          ∑ ψ_h : DirichletCharacter ℂ u_h,
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_allC :
          ((∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ P, ∑ q ∈ P,
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
            (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0) := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hexpand_sq]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ u_h))) (t := P)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfac :
            ∑ χ_t : DirichletCharacter ℂ d_t, ∑ ψ_h : DirichletCharacter ℂ u_h,
              (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
              (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
              (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) =
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∑ ψ_h : DirichletCharacter ℂ u_h, ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
            (∑ χ_t : DirichletCharacter ℂ d_t, χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, sum_all_char_mul_star (hP_cop_u p hp) (hP_cop_u q hq),
          sum_all_char_mul_star (hP_cop_d p hp) (hP_cop_d q hq)]
      have hSall_nn : 0 ≤ ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hall_le :
          ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
            ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
            ((∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) := by
        have hnorm_eq :
            ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 =
            ‖((∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hSall_nn]
        rw [hnorm_eq, hsum_allC]
        calc ‖∑ p ∈ P, ∑ q ∈ P, _‖
            ≤ ∑ p ∈ P, ∑ q ∈ P,
                ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ = _ := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hsplit_q :
                  ∑ q ∈ P, ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ =
                  ‖(((a p * a p : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    star ((p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                  (if u_h ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                  (if d_t ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ +
                  ∑ q ∈ P.filter (fun q => q ≠ p),
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ := by
                rw [← Finset.add_sum_erase _ _ hp]
                congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext q; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
              rw [hsplit_q]
              congr 1
              · simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 p hp)),
                  norm_star, norm_prime_cpow_neg_half p (hP_pos p hp) t, Complex.norm_natCast,
                  htot_u, htot_d]
                have hsq_p : (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) = 1 / (p : ℝ) := by
                  rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg p)]
                calc a p * a p * (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) *
                        (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))
                    = ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
                        (a p * a p * ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)))) := by ring
                  _ = _ := by rw [hsq_p]; ring
              · rw [Finset.mul_sum, Finset.sum_filter (p := fun q => q ≠ p ∧ (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  Finset.sum_filter (p := fun q => q ≠ p)]
                refine Finset.sum_congr rfl fun q hq => ?_
                have hmul_dvd : (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ↔
                    u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) :=
                  ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
                   fun ⟨h1, h2⟩ => hcop_ud.mul_dvd_of_dvd_of_dvd h1 h2⟩
                by_cases hne : q ≠ p <;> by_cases h1 : u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  by_cases h2 : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))
                · have hqne : (q ≠ p) ↔ True := iff_true_intro hne
                  simp only [hqne, h1, h2, hmul_dvd, and_self, ↓reduceIte, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 q hq)), norm_star,
                    norm_prime_cpow_neg_half p (hP_pos p hp) t,
                    norm_prime_cpow_neg_half q (hP_pos q hq) t, Complex.norm_natCast,
                    htot_u, htot_d]
                  rw [Real.sqrt_mul (Nat.cast_nonneg p)]
                  ring
                all_goals simp [hne, h1, h2, hmul_dvd]
      have hoff_U := hoff U_h (Finset.mem_powerset.mpr (Finset.Subset.refl U_h))
      have hcast_d : (∏ ℓ ∈ D_t, (ℓ : ℝ)) = (d_t : ℝ) := by dsimp [d_t]; rw [Nat.cast_prod]
      rw [hcast_d] at hoff_U
      dsimp only [avg, effDiagFactor, effSpaceFactor]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hprod_uh_pos : (0 : ℝ) < ∏ ℓ ∈ U_h, (ℓ : ℝ) :=
        Finset.prod_pos fun ℓ hℓ => Nat.cast_pos.mpr (hUh_pr ℓ hℓ).pos
      calc (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) * _
          ≤ (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
              (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
                (M_diag + M_off / ((∏ ℓ ∈ U_h, (ℓ : ℝ)) * (d_t : ℝ)))) :=
            mul_le_mul_of_nonneg_left (henlarge.trans (hall_le.trans
              (mul_le_mul_of_nonneg_left (add_le_add hdiag hoff_U) (mul_nonneg hphi_u_pos.le hphi_d_pos.le))))
              (by positivity)
        _ = M_diag + (1 / (∏ ℓ ∈ U_h, (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by
            field_simp [hphi_u_pos.ne', hphi_d_pos.ne', hdt_pos.ne', hprod_uh_pos.ne']
  refine ⟨hmain, ?_⟩
  have hD_nn := effDiagFactor_nonneg prim hUh3
  have hC_nn := effSpaceFactor_nonneg prim hUh3
  have hrhs_nn : 0 ≤ Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, hmain.trans ?_⟩
  have hsq1 : (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag) ^ 2 = effDiagFactor prim U_h * M_diag := by
    rw [mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt hMd_nn]
  have hsq2 : (Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) ^ 2 =
      (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hC_nn hdt_pos.le), Real.sq_sqrt hMo_nn]
  have hcross : 0 ≤ (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag) *
      (Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) := by positivity
  nlinarith

/-- **Mixed Head/Tail `L¹` Bound (`mixed_char_l1_bound`)**:
    Applying Cauchy–Schwarz to `∑*_{ψ_h mod u_h} ∑_{χ_t mod d_t} ‖S_Q(Φ(ψ_h, χ_t), t)‖` and dividing by
    `φ(d_t)` yields `effInterpWeight prim 0 U_h * √M_diag + effInterpWeight prim (1/2) U_h * d_t^(-1/2) * √M_off`! -/
theorem mixed_char_l1_bound (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (P : Finset ℕ) (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ P, 0 ≤ a p)
    (M_diag M_off : ℝ) (hMd_nn : 0 ≤ M_diag) (hMo_nn : 0 ≤ M_off)
    (hdiag : ∑ p ∈ P, a p ^ 2 / (p : ℝ) ≤ M_diag)
    (hoff : ∀ G ∈ U_h.powerset,
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ))))
    (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      effInterpWeight prim 0 U_h * Real.sqrt M_diag +
      effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt M_off := by
  intro u_h d_t
  have hu_ne : NeZero u_h := ⟨(prod_primes_pos hUh_pr).ne'⟩
  have hd_ne : NeZero d_t := ⟨(prod_primes_pos hDt_pr).ne'⟩
  have hdt_pos : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr (prod_primes_pos hDt_pr)
  have hphi_u_pos : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
    linarith
  have hphi_d_pos : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  set S_idx := ((Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) ×ˢ
    (Finset.univ : Finset (DirichletCharacter ℂ d_t))
  have hcard_dt : ((Finset.univ : Finset (DirichletCharacter ℂ d_t)).card : ℝ) = ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := by
    have h1 : Fintype.card (DirichletCharacter ℂ d_t) = Nat.totient d_t := by
      obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units (R := ℂ) (n := d_t)
      rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
    rw [Finset.card_univ, h1, totient_prod_primes D_t hDt_pr]
  have hcard_S : (S_idx.card : ℝ) = (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) := by
    rw [Finset.card_product, Nat.cast_mul, card_primitive_char_prod_primes U_h hUh_pr, hcard_dt]
  have hcard_le : (S_idx.card : ℝ) ≤ (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * effDiagFactor prim U_h * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) := by
    rw [hcard_S]
    cases prim with
    | true =>
      dsimp [effDiagFactor, primDiagFactor]
      rw [Finset.prod_div_distrib]
      have : (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) =
          ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) := mul_div_cancel₀ _ hphi_u_pos.ne'
      rw [this]
    | false =>
      dsimp [effDiagFactor]; rw [mul_one]
      refine mul_le_mul_of_nonneg_right ?_ hphi_d_pos.le
      exact prod_le_prod_real U_h
        (fun ℓ hℓ => by
          have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
          linarith)
        (fun ℓ _ => by linarith)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_idx (fun _ => (1 : ℝ))
    (fun pair => ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_nn : 0 ≤ ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq_sum_eq :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 =
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := Finset.sum_product ..
  have hsum_eq :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ =
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ := Finset.sum_product ..
  have hl2 := (mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj P hP_pos hP_cop a ha0
    M_diag M_off hMd_nn hMo_nn hdiag hoff t).2
  set avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
    ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
      ∑ χ_t : DirichletCharacter ℂ d_t,
        ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
  have havg_nn : 0 ≤ avg := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_eq_mul :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 =
      ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg := by
    rw [hsq_sum_eq]; dsimp [avg]; field_simp [hphi_u_pos.ne', hphi_d_pos.ne']
  have hsum_le_sqrt :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ≤
      ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * Real.sqrt (effDiagFactor prim U_h) *
        Real.sqrt avg := by
    have hD_nn := effDiagFactor_nonneg prim hUh3
    have hrhs_nn : 0 ≤ ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
        Real.sqrt (effDiagFactor prim U_h) * Real.sqrt avg := by positivity
    rw [← sq_le_sq₀ hsum_nn hrhs_nn]
    refine hcs.trans ?_
    rw [hsq_eq_mul]
    have hprod_le :
        (S_idx.card : ℝ) * (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg) ≤
        ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * effDiagFactor prim U_h * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
          (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    refine hprod_le.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt havg_nn]; ring
  rw [← hsum_eq]
  have hD_nn := effDiagFactor_nonneg prim hUh3
  have hC_nn := effSpaceFactor_nonneg prim hUh3
  calc (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖
      ≤ (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
          (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * Real.sqrt (effDiagFactor prim U_h) *
            Real.sqrt avg) := mul_le_mul_of_nonneg_left hsum_le_sqrt (by positivity)
    _ = (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * Real.sqrt (effDiagFactor prim U_h) * Real.sqrt avg := by
          field_simp [hphi_d_pos.ne']
    _ ≤ (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * Real.sqrt (effDiagFactor prim U_h) *
          (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
            Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = effInterpWeight prim 0 U_h * Real.sqrt M_diag +
          effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt M_off := by
          unfold effInterpWeight
          rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow (effDiagFactor prim U_h),
            ← Real.sqrt_eq_rpow (effSpaceFactor prim U_h),
            Real.sqrt_div hC_nn, Real.rpow_neg hdt_pos.le, ← Real.sqrt_eq_rpow (d_t : ℝ),
            mul_add]
          congr 1
          · rw [← mul_assoc, mul_assoc (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)), Real.mul_self_sqrt hD_nn]
          · rw [div_eq_mul_inv]; ring

/-! ### Part 4B: Tail/Head Rosser Split & Mixed Nonprincipal Mellin Factorization -/

/-- Exact Rosser-admissibility evaluation of a subset `D_tail` along a prefix `tailPrimes` of a
    cost-sorted prime list: returns `some (nextSide, remCap, sign)` when admissible, `none` otherwise. -/
def rosserTailEval : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → Option (Bool × ℕ × ℝ)
  | side, cap, [], _ => some (side, cap, 1)
  | false, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap ∧ 3 * cost < cap then
        match rosserTailEval true (cap - cost) rest (D.erase p) with
        | none => none
        | some (s', k', sgn) => some (s', k', -sgn)
      else none
    else rosserTailEval false cap rest D
  | true, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap then
        match rosserTailEval false (cap - cost) rest (D.erase p) with
        | none => none
        | some (s', k', sgn) => some (s', k', -sgn)
      else none
    else rosserTailEval true cap rest D

theorem rosserTailEval_spec {side : Bool} {cap : ℕ} {tailPrimes : List (ℕ × ℕ)} {D : Finset ℕ}
    {s' : Bool} {k' : ℕ} {sgn : ℝ}
    (h : rosserTailEval side cap tailPrimes D = some (s', k', sgn)) :
    k' ≤ cap ∧ |sgn| = 1 := by
  induction tailPrimes generalizing side cap D s' k' sgn with
  | nil =>
    simp only [rosserTailEval, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side with
    | false =>
      simp only [rosserTailEval] at h
      by_cases hp : p ∈ D
      · simp only [hp, ↓reduceIte] at h
        by_cases hc : cost ≤ cap ∧ 3 * cost < cap
        · simp only [hc, and_self, ↓reduceIte] at h
          cases hrec : rosserTailEval true (cap - cost) rest (D.erase p) with
          | none => simp [hrec] at h
          | some tr =>
            rcases tr with ⟨s1, k1, sg1⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hk, hsg⟩ := ih hrec
            exact ⟨hk.trans (Nat.sub_le cap cost), by rwa [abs_neg]⟩
        · simp [hc] at h
      · simp only [hp, ↓reduceIte] at h
        exact ih h
    | true =>
      simp only [rosserTailEval] at h
      by_cases hp : p ∈ D
      · simp only [hp, ↓reduceIte] at h
        by_cases hc : cost ≤ cap
        · simp only [hc, ↓reduceIte] at h
          cases hrec : rosserTailEval false (cap - cost) rest (D.erase p) with
          | none => simp [hrec] at h
          | some tr =>
            rcases tr with ⟨s1, k1, sg1⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hk, hsg⟩ := ih hrec
            exact ⟨hk.trans (Nat.sub_le cap cost), by rwa [abs_neg]⟩
        · simp [hc] at h
      · simp only [hp, ↓reduceIte] at h
        exact ih h

/-- Exact factorization of `rosserSubsetWeight` across `tailPrimes ++ headPrimes` when their
    prime sets are disjoint. -/
theorem rosserSubsetWeight_append_split (side : Bool) (cap : ℕ)
    (tailPrimes headPrimes : List (ℕ × ℕ))
    (hdisj : ∀ a ∈ tailPrimes, ∀ b ∈ headPrimes, a.1 ≠ b.1)
    {D_t D_h : Finset ℕ}
    (hDt : D_t ⊆ (tailPrimes.map Prod.fst).toFinset)
    (hDh : D_h ⊆ (headPrimes.map Prod.fst).toFinset) :
    rosserSubsetWeight side cap (tailPrimes ++ headPrimes) (D_t ∪ D_h) =
      match rosserTailEval side cap tailPrimes D_t with
      | none => 0
      | some (s', k', sgn) => sgn * rosserSubsetWeight s' k' headPrimes D_h := by
  induction tailPrimes generalizing side cap D_t with
  | nil =>
    have hDt0 : D_t = ∅ := Finset.subset_empty.mp (by simpa using hDt)
    subst hDt0
    simp [rosserTailEval]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    have hdisj_r : ∀ a ∈ rest, ∀ b ∈ headPrimes, a.1 ≠ b.1 :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb
    have hp_not_Dh : p ∉ D_h := fun hm => by
      obtain ⟨b, hb, hbp⟩ := List.mem_map.mp (List.mem_toFinset.mp (hDh hm))
      exact hdisj (p, cost) (by simp) b hb hbp.symm
    have hmem_iff : p ∈ D_t ∪ D_h ↔ p ∈ D_t := by
      simp [Finset.mem_union, hp_not_Dh]
    have herase_union : (D_t ∪ D_h).erase p = D_t.erase p ∪ D_h := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · exact Or.inl ⟨hne, h1⟩
        · exact Or.inr h2
      · rintro (⟨hne, h1⟩ | h2)
        · exact ⟨hne, Or.inl h1⟩
        · exact ⟨fun h => hp_not_Dh (h ▸ h2), Or.inr h2⟩
    have hsub_erase : D_t.erase p ⊆ (rest.map Prod.fst).toFinset := by
      intro x hx
      obtain ⟨hne, hxDt⟩ := Finset.mem_erase.mp hx
      have hmem := hDt hxDt
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hne
    have hsub_not : p ∉ D_t → D_t ⊆ (rest.map Prod.fst).toFinset := fun hpnt x hx => by
      have hmem := hDt hx
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left (fun h => hpnt (h ▸ hx))
    cases side with
    | false =>
      simp only [List.cons_append, rosserSubsetWeight, rosserTailEval, hmem_iff]
      by_cases hp : p ∈ D_t
      · simp only [hp, ↓reduceIte]
        by_cases hc : cost ≤ cap ∧ 3 * cost < cap
        · simp only [hc, and_self, ↓reduceIte, herase_union]
          rw [ih true (cap - cost) hdisj_r hsub_erase]
          cases rosserTailEval true (cap - cost) rest (D_t.erase p) with
          | none => simp
          | some tr => rcases tr with ⟨s', k', sgn⟩; simp
        · simp [hc]
      · simp only [hp, ↓reduceIte]
        exact ih false cap hdisj_r (hsub_not hp)
    | true =>
      simp only [List.cons_append, rosserSubsetWeight, rosserTailEval, hmem_iff]
      by_cases hp : p ∈ D_t
      · simp only [hp, ↓reduceIte]
        by_cases hc : cost ≤ cap
        · simp only [hc, ↓reduceIte, herase_union]
          rw [ih false (cap - cost) hdisj_r hsub_erase]
          cases rosserTailEval false (cap - cost) rest (D_t.erase p) with
          | none => simp
          | some tr => rcases tr with ⟨s', k', sgn⟩; simp
        · simp [hc]
      · simp only [hp, ↓reduceIte]
        exact ih true cap hdisj_r (hsub_not hp)

/-- Deleting any prime `q ∉ D` from `primes` leaves `rosserSubsetWeight side cap primes D` invariant! -/
theorem rosserSubsetWeight_filter_not_mem (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ))
    {D : Finset ℕ} {q : ℕ} (hq : q ∉ D) :
    rosserSubsetWeight side cap (primes.filter (fun l => decide (l.1 ≠ q))) D =
      rosserSubsetWeight side cap primes D := by
  induction primes generalizing side cap D with
  | nil => simp [rosserSubsetWeight]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases side <;> simp only [rosserSubsetWeight, hq, ↓reduceIte] <;> exact ih _ _ hq
    · simp only [List.filter_cons, ne_eq, hpq, not_false_eq_true, decide_true, ↓reduceIte]
      cases side with
      | false =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih true (cap - cost) (fun h => hq (Finset.mem_of_mem_erase h))]
        · rfl
        · exact ih false cap hq
      | true =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih false (cap - cost) (fun h => hq (Finset.mem_of_mem_erase h))]
        · rfl
        · exact ih true cap hq

/-- **Exact Mixed Tail/Head Character Regrouping Identity (`mixed_tail_head_regrouping`)**:
    Given disjoint prime sets `E_t` (unfolded tail) and `E_h` (folded head), both coprime to `N`,
    and any `m = q * r * s ≤ N` where `m` is coprime to `E_h` and coprime to every prime in `E_t`
    except possibly `q`:
    `∑_{D ⊆ E_t ∪ E_h} w(D) * 1_{(∏ D) ∣ N - m}` equals:
    - Principal term `∑_{D ⊆ (E_t ∪ E_h) \ {q}} w(D) / φ(∏ D)`, PLUS
    - Nonprincipal mixed sum over `D_t ⊆ E_t` and `U_h ⊆ E_h`, weighted by
      `upperConductorCoeff (fun D_h => w(D_t ∪ D_h) / φ(∏ D_h)) E_h U_h / φ(∏ D_t)`
      times `∑*_{ψ_h mod ∏ U_h} ∑_{χ_t mod ∏ D_t, (U_h ≠ ∅ ∨ χ_t ≠ 1)} Φ(ψ_h, χ_t)(N)⁻¹ * Φ(ψ_h, χ_t)(m)`!
    Crucially, if `q ∈ D_t`, every term on both sides vanishes automatically (`χ_t(m) = 0`)! -/
theorem mixed_tail_head_regrouping
    (E_t E_h : Finset ℕ)
    (hEt_pr : ∀ ℓ ∈ E_t, ℓ.Prime) (hEh_pr : ∀ ℓ ∈ E_h, ℓ.Prime)
    (hdisj : Disjoint E_t E_h)
    (w : Finset ℕ → ℝ) {N q r s : ℕ}
    (hq_pr : q.Prime) (hmN : q * r * s ≤ N)
    (hcopN_t : ∀ ℓ ∈ E_t, ¬ ℓ ∣ N) (hcopN_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ N)
    (hcop_qh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ q)
    (hcop_rt : ∀ ℓ ∈ E_t, ¬ ℓ ∣ r) (hcop_rh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ r)
    (hcop_st : ∀ ℓ ∈ E_t, ¬ ℓ ∣ s) (hcop_sh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ s) :
    let m := q * r * s
    ((∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ ((E_t ∪ E_h).erase q).powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ D_t ∈ E_t.powerset, ∑ U_h ∈ E_h.powerset,
        ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
            (Nat.totient (∏ ℓ ∈ D_t, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
  intro m
  -- Bijection `(D_t, D_h) ↦ D_t ∪ D_h` from `E_t.powerset ×ˢ E_h.powerset` to `(E_t ∪ E_h).powerset`
  have hpow_union :
      ∀ (f : Finset ℕ → ℂ),
        ∑ D ∈ (E_t ∪ E_h).powerset, f D =
        ∑ D_t ∈ E_t.powerset, ∑ D_h ∈ E_h.powerset, f (D_t ∪ D_h) := by
    intro f
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h1)
        (Finset.mem_powerset.mp h2))
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨h1t, h1h⟩ := Finset.mem_product.mp hp1
      obtain ⟨h2t, h2h⟩ := Finset.mem_product.mp hp2
      have h1t' := Finset.mem_powerset.mp h1t
      have h1h' := Finset.mem_powerset.mp h1h
      have h2t' := Finset.mem_powerset.mp h2t
      have h2h' := Finset.mem_powerset.mp h2h
      dsimp only at heq
      refine Prod.ext ?_ ?_
      · ext x; constructor <;> intro hx
        · have hx' : x ∈ p2.1 ∪ p2.2 := by rw [← heq]; exact Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (h2h' h) (Finset.disjoint_left.mp hdisj (h1t' hx))
        · have hx' : x ∈ p1.1 ∪ p1.2 := by rw [heq]; exact Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (h1h' h) (Finset.disjoint_left.mp hdisj (h2t' hx))
      · ext x; constructor <;> intro hx
        · have hx' : x ∈ p2.1 ∪ p2.2 := by rw [← heq]; exact Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (h1h' hx) (Finset.disjoint_left.mp hdisj (h2t' h))
          · exact h
        · have hx' : x ∈ p1.1 ∪ p1.2 := by rw [heq]; exact Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (h2h' hx) (Finset.disjoint_left.mp hdisj (h1t' h))
          · exact h
    · intro D hD
      have hDE : D ⊆ E_t ∪ E_h := Finset.mem_powerset.mp (Finset.mem_coe.mp hD)
      refine ⟨(D ∩ E_t, D ∩ E_h), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩), ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hDE hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
  have hq_not_Eh : q ∉ E_h := fun h => hcop_qh q h (dvd_refl q)
  have herase_eq : (E_t ∪ E_h).erase q = E_t.erase q ∪ E_h := by
    ext x; simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr h2
    · rintro (⟨hne, h1⟩ | h2)
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨fun h => hq_not_Eh (h ▸ h2), Or.inr h2⟩
  -- For any fixed `D_t ∈ E_t.powerset`, evaluate the `D_h ∈ E_h.powerset` sum!
  have hinner_Dt : ∀ D_t ∈ E_t.powerset,
      ((∑ D_h ∈ E_h.powerset,
          w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (if q ∉ D_t then
        ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ)
       else 0) +
      ∑ U_h ∈ E_h.powerset,
        ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
            (Nat.totient (∏ ℓ ∈ D_t, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
    intro D_t hDt
    have hDtE : D_t ⊆ E_t := Finset.mem_powerset.mp hDt
    have hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime := fun ℓ hℓ => hEt_pr ℓ (hDtE hℓ)
    set d_t := ∏ ℓ ∈ D_t, ℓ
    have hdt_pos : 0 < d_t := prod_primes_pos hDt_pr
    have hdt_ne : NeZero d_t := ⟨hdt_pos.ne'⟩
    by_cases hq_mem : q ∈ D_t
    · -- Case `q ∈ D_t`: EVERY term on BOTH LHS and RHS is `0`!
      have hq_dvd_dt : q ∣ d_t := Finset.dvd_prod_of_mem _ hq_mem
      have hq_dvd_m : q ∣ m := dvd_mul_of_dvd_left (dvd_mul_right q r) s
      have hq_nd_N : ¬ q ∣ N := hcopN_t q (hDtE hq_mem)
      have hlhs0 :
          ∑ D_h ∈ E_h.powerset,
            w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun D_h _ => ?_
        have hnot : ¬ (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m := fun hdvd => by
          have hq_dvd_sub : q ∣ N - m :=
            (Finset.dvd_prod_of_mem _ (Finset.mem_union_left D_h hq_mem)).trans hdvd
          have hq_dvd_N : q ∣ N := by
            have := Nat.dvd_add hq_dvd_sub hq_dvd_m
            rwa [Nat.sub_add_cancel hmN] at this
          exact hq_nd_N hq_dvd_N
        simp [hnot]
      have hrhs0 :
          ∑ U_h ∈ E_h.powerset,
            ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
                (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                  else Finset.univ),
                  coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                    coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) = 0 := by
        refine Finset.sum_eq_zero fun U_h _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun ψ_h _ => Finset.sum_eq_zero fun χ_t _ => ?_
        have hnot_u : ¬ IsUnit (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hq_dvd_1 : q ∣ 1 :=
            hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_m (dvd_mul_of_dvd_right hq_dvd_dt _)
          exact hq_pr.ne_one (Nat.dvd_one.mp hq_dvd_1)
        rw [MulChar.map_nonunit _ hnot_u, mul_zero]
      change ((∑ D_h ∈ E_h.powerset,
          w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
        (if q ∉ D_t then _ else 0) +
        ∑ U_h ∈ E_h.powerset,
          ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
              (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))
      rw [hlhs0, hrhs0, ite_eq_right (fun h => absurd hq_mem h)]
      simp
    · -- Case `q ∉ D_t`: `m` is coprime to `d_t` AND to `∏ E_h`!
      simp only [hq_mem, not_false_eq_true, ↓reduceIte]
      have hcopM_t : ∀ ℓ ∈ D_t, ¬ ℓ ∣ m := fun ℓ hℓ hdvd => by
        have hℓ_pr := hDt_pr ℓ hℓ
        rcases hℓ_pr.dvd_mul.mp hdvd with hqr | hs'
        · rcases hℓ_pr.dvd_mul.mp hqr with hq' | hr'
          · exact hq_mem (((Nat.prime_dvd_prime_iff_eq hℓ_pr hq_pr).mp hq') ▸ hℓ)
          · exact hcop_rt ℓ (hDtE hℓ) hr'
        · exact hcop_st ℓ (hDtE hℓ) hs'
      have hcopM_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ m := fun ℓ hℓ hdvd => by
        have hℓ_pr := hEh_pr ℓ hℓ
        rcases hℓ_pr.dvd_mul.mp hdvd with hqr | hs'
        · rcases hℓ_pr.dvd_mul.mp hqr with hq' | hr'
          · exact hcop_qh ℓ hℓ hq'
          · exact hcop_rh ℓ hℓ hr'
        · exact hcop_sh ℓ hℓ hs'
      have hcopN_dt : Nat.Coprime N d_t := coprime_prod_primes_of_not_dvd hDt_pr (fun ℓ hℓ => hcopN_t ℓ (hDtE hℓ))
      have hcopM_dt : Nat.Coprime m d_t := coprime_prod_primes_of_not_dvd hDt_pr hcopM_t
      have hdisj_Dh : ∀ D_h ∈ E_h.powerset, Disjoint D_t D_h := fun D_h hDh =>
        hdisj.mono hDtE (Finset.mem_powerset.mp hDh)
      have hcop_Dh : ∀ D_h ∈ E_h.powerset, Nat.Coprime d_t (∏ ℓ ∈ D_h, ℓ) := fun D_h hDh =>
        Nat.Coprime.prod_left fun ℓ₁ h₁ => Nat.Coprime.prod_right fun ℓ₂ h₂ =>
          (Nat.coprime_primes (hDt_pr ℓ₁ h₁) (hEh_pr ℓ₂ ((Finset.mem_powerset.mp hDh) h₂))).mpr
            (fun heq => Finset.disjoint_left.mp (hdisj_Dh D_h hDh) h₁ (heq ▸ h₂))
      -- Factor `1_{∏ (D_t ∪ D_h) ∣ N - m} = 1_{d_t ∣ N - m} * 1_{∏ D_h ∣ N - m}`
      have hlhs_fac :
          ((∑ D_h ∈ E_h.powerset,
              w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
          (if d_t ∣ N - m then (1 : ℂ) else 0) *
            ((∑ D_h ∈ E_h.powerset,
                w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        rw [Finset.prod_union (hdisj_Dh D_h hDh)]
        have hdvd_iff : (d_t * ∏ ℓ ∈ D_h, ℓ) ∣ N - m ↔ d_t ∣ N - m ∧ (∏ ℓ ∈ D_h, ℓ) ∣ N - m :=
          ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
           fun ⟨h1, h2⟩ => (hcop_Dh D_h hDh).mul_dvd_of_dvd_of_dvd h1 h2⟩
        change (w (D_t ∪ D_h) : ℂ) * (if (d_t * ∏ ℓ ∈ D_h, ℓ) ∣ N - m then 1 else 0) =
          (if d_t ∣ N - m then 1 else 0) * ((w (D_t ∪ D_h) : ℂ) * (if (∏ ℓ ∈ D_h, ℓ) ∣ N - m then 1 else 0))
        by_cases h1 : d_t ∣ N - m <;> by_cases h2 : (∏ ℓ ∈ D_h, ℓ) ∣ N - m <;>
          simp [hdvd_iff, h1, h2]
      rw [hlhs_fac]
      -- Expand `1_{d_t ∣ N - m}` via `indicator_dvd_sub_eq_char_sum` and `E_h` via `primitive_conductor_regrouping`!
      have hind_dt :
          (if d_t ∣ N - m then (1 : ℂ) else 0) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            (1 + ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
              χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)) := by
        have h := indicator_dvd_sub_eq_char_sum (d := d_t) hmN hcopN_dt hcopM_dt
        have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ d_t)).filter (· ≠ 1) =
            Finset.univ.erase 1 := by ext χ; simp [Finset.mem_erase]
        rw [hfilt] at h
        change (if d_t ∣ N - q * r * s then (1 : ℂ) else 0) = _
        rw [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have hall_dt :
          1 + ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
            χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t) =
          ∑ χ_t : DirichletCharacter ℂ d_t, χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d_t))]
        have h1N : IsUnit ((N : ZMod d_t)⁻¹) := by
          obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
          rw [← hu, ZMod.inv_coe_unit]; exact Units.isUnit u⁻¹
        have h1m : IsUnit (m : ZMod d_t) := (ZMod.isUnit_iff_coprime m d_t).mpr hcopM_dt
        rw [MulChar.one_apply h1N, MulChar.one_apply h1m, one_mul]
      have hreg := primitive_conductor_regrouping E_h hEh_pr (fun D_h => w (D_t ∪ D_h)) hmN hcopN_h hcopM_h
      rw [hind_dt, hreg]
      set S_t_nonprinc : ℂ :=
        ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
          χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)
      set S_t_all : ℂ :=
        ∑ χ_t : DirichletCharacter ℂ d_t, χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)
      set P_h : ℝ := ∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)
      set coeff_h : Finset ℕ → ℝ := fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)
      -- Split RHS `∑ U_h ∈ E_h.powerset` into `U_h = ∅` and `U_h ∈ E_h.powerset.filter Nonempty`
      have hsplit_Uh :
          ∑ U_h ∈ E_h.powerset,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                  else Finset.univ),
                  coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                    coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) =
          ((P_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * S_t_nonprinc +
          ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ))) * S_t_all) := by
        have h0_mem : (∅ : Finset ℕ) ∈ E_h.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1
        · -- `U_h = ∅` term
          have huc0 : upperConductorCoeff coeff_h E_h ∅ = P_h := by
            unfold upperConductorCoeff
            simp [P_h, coeff_h]
          have hP1 : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
            ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun _ => Subsingleton.elim ψ 1, fun h => by
              rw [h, DirichletCharacter.isPrimitive_def]; exact DirichletCharacter.conductor_one⟩
          change ((upperConductorCoeff coeff_h E_h ∅ / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if (∅ : Finset ℕ) = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod (1 * d_t))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t (m : ZMod (1 * d_t)) = _
          rw [huc0, hP1, Finset.sum_singleton]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          have hcl : ∀ (a : ℕ) (ha : Nat.Coprime a d_t),
              coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (a : ZMod (1 * d_t)) = χ_t (a : ZMod d_t) := by
            intro a ha
            rw [coprimeDirichletCharMul_eval_nat 1 χ_t (by simpa using ha),
              MulChar.one_apply ((ZMod.isUnit_iff_coprime a 1).mpr (Nat.coprime_one_right a)), one_mul]
          have hN_inv : coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t))⁻¹ =
              χ_t (N : ZMod d_t)⁻¹ := by
            obtain ⟨u1, hu1⟩ := (ZMod.isUnit_iff_coprime N (1 * d_t)).mpr (by simpa using hcopN_dt)
            obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
            have hinv1 : coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t))⁻¹ =
                (coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t)))⁻¹ := by
              rw [← hu1, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hinv2 : χ_t (N : ZMod d_t)⁻¹ = (χ_t (N : ZMod d_t))⁻¹ := by
              rw [← hu2, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            rw [hinv1, hinv2, hcl N hcopN_dt]
          rw [hN_inv, hcl m hcopM_dt]
        · -- `U_h ≠ ∅` terms
          have herase_eq' : E_h.powerset.erase ∅ = E_h.powerset.filter Finset.Nonempty := by
            ext U; simp [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty, and_comm]
          rw [herase_eq']
          refine Finset.sum_congr rfl fun U_h hUh => ?_
          have hUhE : U_h ⊆ E_h := Finset.mem_powerset.mp (Finset.mem_filter.mp hUh).1
          have hUh_ne : U_h ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp hUh).2
          have hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime := fun ℓ hℓ => hEh_pr ℓ (hUhE hℓ)
          have hcopN_uh : Nat.Coprime N (∏ ℓ ∈ U_h, ℓ) :=
            coprime_prod_primes_of_not_dvd hUh_pr (fun ℓ hℓ => hcopN_h ℓ (hUhE hℓ))
          have hcopM_uh : Nat.Coprime m (∏ ℓ ∈ U_h, ℓ) :=
            coprime_prod_primes_of_not_dvd hUh_pr (fun ℓ hℓ => hcopM_h ℓ (hUhE hℓ))
          simp only [hUh_ne, ↓reduceIte]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ψ_h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          have hN_cop : Nat.Coprime N ((∏ ℓ ∈ U_h, ℓ) * d_t) := hcopN_uh.mul_right hcopN_dt
          have hm_cop : Nat.Coprime m ((∏ ℓ ∈ U_h, ℓ) * d_t) := hcopM_uh.mul_right hcopM_dt
          have hN_inv :
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ =
              ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * χ_t (N : ZMod d_t)⁻¹ := by
            obtain ⟨u0, hu0⟩ := (ZMod.isUnit_iff_coprime N ((∏ ℓ ∈ U_h, ℓ) * d_t)).mpr hN_cop
            obtain ⟨u1, hu1⟩ := (ZMod.isUnit_iff_coprime N (∏ ℓ ∈ U_h, ℓ)).mpr hcopN_uh
            obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
            have hi0 : coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ =
                (coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)))⁻¹ := by
              rw [← hu0, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hi1 : ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ = (ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ)))⁻¹ := by
              rw [← hu1, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hi2 : χ_t (N : ZMod d_t)⁻¹ = (χ_t (N : ZMod d_t))⁻¹ := by
              rw [← hu2, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            rw [hi0, hi1, hi2, coprimeDirichletCharMul_eval_nat ψ_h χ_t hN_cop, mul_inv]
          rw [hN_inv, coprimeDirichletCharMul_eval_nat ψ_h χ_t hm_cop]
          ring
      have hprinc_eq :
          ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (P_h : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        dsimp [P_h]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        rw [Finset.prod_union (hdisj_Dh D_h hDh), Nat.totient_mul (hcop_Dh D_h hDh), Nat.cast_mul]
        ring
      rw [hsplit_Uh, hprinc_eq]
      have hdt_cast : ∀ x : ℝ, ((x / (Nat.totient d_t : ℝ) : ℝ) : ℂ) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (x : ℂ) := fun x => by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have hfactor_sum :
          ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ))) * S_t_all) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * S_t_all *
            ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
              (upperConductorCoeff coeff_h E_h U_h : ℂ) *
                ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U_h _ => by
          rw [hdt_cast (upperConductorCoeff coeff_h E_h U_h)]; ring
      rw [hfactor_sum, hdt_cast P_h]
      have hall_eq : 1 + S_t_nonprinc = S_t_all := hall_dt
      change ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (1 + S_t_nonprinc) * ((P_h : ℂ) + _) = _
      rw [← hall_eq]; ring
  -- Now sum `hinner_Dt` over `D_t ∈ E_t.powerset`!
  have hL :
      ((∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∑ D_t ∈ E_t.powerset,
        ((∑ D_h ∈ E_h.powerset,
            w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    exact hpow_union (fun D => ((w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ))
  have hP :
      ((∑ D ∈ ((E_t ∪ E_h).erase q).powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) =
      ∑ D_t ∈ E_t.powerset,
        (if q ∉ D_t then
          ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ)
        else 0) := by
    rw [herase_eq]
    have hdisj' : Disjoint (E_t.erase q) E_h := hdisj.mono_left (Finset.erase_subset q E_t)
    have hpow_er :
        ∑ D ∈ (E_t.erase q ∪ E_h).powerset, ((w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) =
        ∑ D_t ∈ (E_t.erase q).powerset, ∑ D_h ∈ E_h.powerset,
          ((w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ) := by
      have hpow_sub : (E_t.erase q ∪ E_h).powerset =
          ((E_t.erase q).powerset ×ˢ E_h.powerset).image (fun p => p.1 ∪ p.2) := by
        ext D; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
        constructor
        · intro hD
          refine ⟨(D ∩ E_t.erase q, D ∩ E_h), ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
          ext x; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hx => (Finset.mem_union.mp (hD hx)).elim
            (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact Finset.union_subset_union ha hb
      rw [hpow_sub, Finset.sum_image]
      · exact Finset.sum_product' (s := (E_t.erase q).powerset) (t := E_h.powerset)
          (f := fun D_t D_h => ((w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ))
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        obtain ⟨h1t, h1h⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1)
        obtain ⟨h2t, h2h⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2)
        have h1t' := Finset.mem_powerset.mp h1t; have h1h' := Finset.mem_powerset.mp h1h
        have h2t' := Finset.mem_powerset.mp h2t; have h2h' := Finset.mem_powerset.mp h2h
        refine Prod.ext ?_ ?_
        · ext x; constructor <;> intro hx
          · rcases Finset.mem_union.mp (by rw [← heq]; exact Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact absurd (h2h' h) (Finset.disjoint_left.mp hdisj' (h1t' hx))
          · rcases Finset.mem_union.mp (by rw [heq]; exact Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact absurd (h1h' h) (Finset.disjoint_left.mp hdisj' (h2t' hx))
        · ext x; constructor <;> intro hx
          · rcases Finset.mem_union.mp (by rw [← heq]; exact Finset.mem_union_right _ hx) with h | h
            · exact absurd (h1h' hx) (Finset.disjoint_left.mp hdisj' (h2t' h))
            · exact h
          · rcases Finset.mem_union.mp (by rw [heq]; exact Finset.mem_union_right _ hx) with h | h
            · exact absurd (h2h' hx) (Finset.disjoint_left.mp hdisj' (h1t' h))
            · exact h
    rw [Complex.ofReal_sum, hpow_er]
    have hfilt_er : (E_t.erase q).powerset = E_t.powerset.filter (fun D_t => q ∉ D_t) := by
      ext D_t; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_erase]
    rw [hfilt_er, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D_t _ => ?_
    split_ifs <;> simp [Complex.ofReal_sum]
  rw [hL, hP, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hinner_Dt

end
end BuchstabSwitchingK2.FiniteSlabs

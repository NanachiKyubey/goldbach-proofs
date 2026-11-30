import Mathlib
import Conjectures.Goldbach.ArcDisjoint
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.PacketTotientHarmonicBudget

open MeasureTheory Set
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

def radius (N Q q : ℕ) : ℝ := (Q : ℝ) / ((q : ℝ) * N)

def arc (N Q q a : ℕ) : Set ℝ :=
  Icc ((a : ℝ) / q - radius N Q q) ((a : ℝ) / q + radius N Q q)

theorem mem_arc_iff {N Q q a : ℕ} {t : ℝ} :
    t ∈ arc N Q q a ↔ |t - (a : ℝ) / q| ≤ radius N Q q := by
  rw [arc, mem_Icc, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

def cell (N Q q a : ℕ) (R : Set ℝ) : Set ℝ := Ioc 0 1 ∩ (arc N Q q a ∩ R)

noncomputable def energy (N Q : ℕ) (R : Set ℝ) (F : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
    ∫ t in cell N Q q a R, ‖F q a t‖ ^ 2

private theorem cell_measurable {N Q q a : ℕ} {R : Set ℝ} (hR : MeasurableSet R) :
    MeasurableSet (cell N Q q a R) :=
  measurableSet_Ioc.inter (measurableSet_Icc.inter hR)

theorem energy_eq_intervalIntegral {N Q : ℕ} {R : Set ℝ} (hR : MeasurableSet R)
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) :
    energy N Q R F = ∫ t in (0 : ℝ)..1,
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        (arc N Q q a ∩ R).indicator (fun x => ‖F q a x‖ ^ 2) t := by
  let g (q a : ℕ) (t : ℝ) := (arc N Q q a ∩ R).indicator (fun x => ‖F q a x‖ ^ 2) t
  have hcell (q a : ℕ) : MeasurableSet (arc N Q q a ∩ R) := measurableSet_Icc.inter hR
  have hInt (q a : ℕ) : Integrable (g q a) (volume.restrict (Ioc 0 1)) :=
    (((hF q a).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
      (hcell q a)
  have hEq (q a : ℕ) : (∫ t in Ioc (0 : ℝ) 1, g q a t) =
      ∫ t in cell N Q q a R, ‖F q a t‖ ^ 2 := by
    dsimp only [g, cell]
    rw [integral_indicator (hcell q a), Measure.restrict_restrict (hcell q a), inter_comm]
  rw [intervalIntegral.integral_of_le zero_le_one, energy]
  change _ = ∫ t in Ioc (0 : ℝ) 1,
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), g q a t
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ => hInt q a)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ (fun a _ => hInt q a)]
  exact Finset.sum_congr rfl fun a _ => (hEq q a).symm

private theorem cell_sq_bound {N Q q a : ℕ} {R : Set ℝ} (hR : MeasurableSet R)
    {F : ℝ → ℂ} (hF : Continuous F) {B : ℝ} (hFbound : ∀ t, ‖F t‖ ≤ B) :
    (∫ t in cell N Q q a R, ‖F t‖ ^ 2) ≤ 2 * radius N Q q * B ^ 2 := by
  have hr : 0 ≤ radius N Q q := by unfold radius; positivity
  have hSub : cell N Q q a R ⊆ arc N Q q a := fun _ ht => ht.2.1
  have hFinite : volume (arc N Q q a) ≠ ⊤ := by unfold arc; simp [Real.volume_Icc]
  have hConst : IntegrableOn (fun _ : ℝ => B ^ 2) (cell N Q q a R) :=
    integrableOn_const (ne_top_of_le_ne_top hFinite (measure_mono hSub))
  have hInt : IntegrableOn (fun t => ‖F t‖ ^ 2) (cell N Q q a R) :=
    (hF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hSub
  have hvol : volume.real (arc N Q q a) = 2 * radius N Q q := by
    unfold arc
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  calc
    _ ≤ ∫ _ in cell N Q q a R, B ^ 2 :=
      setIntegral_mono_on hInt hConst (cell_measurable hR) fun t _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hFbound t) _
    _ = (volume.real (cell N Q q a R)) * B ^ 2 := by simp
    _ ≤ _ := hvol ▸ mul_le_mul_of_nonneg_right (measureReal_mono hSub hFinite) (sq_nonneg B)

/-- Pointwise perturbations incur at most their squared size times the total arc length. -/
theorem energy_le_of_uniform_bound {N Q : ℕ} (hN : 0 < N) {R : Set ℝ} (hR : MeasurableSet R)
    {F : ℕ → ℕ → ℝ → ℂ} (hF : ∀ q a, Continuous (F q a))
    {B : ℝ} (hFbound : ∀ q a t, ‖F q a t‖ ≤ B) :
    energy N Q R F ≤ (4 * (Q : ℝ) ^ 2 / N) * B ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold energy
  trans ∑ _q ∈ Finset.Icc 1 Q, (4 * (Q : ℝ) / N) * B ^ 2
  · apply Finset.sum_le_sum
    intro q hq
    have hqN : (1 : ℕ) ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    let S := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
    have hCard : (S.card : ℝ) ≤ 2 * (q : ℝ) := by
      have h := Finset.card_filter_le (s := Finset.range (q + 1)) (fun a => a.Coprime q)
      rw [Finset.card_range] at h
      change S.card ≤ q + 1 at h
      exact_mod_cast (show S.card ≤ 2 * q by omega)
    have hr : 0 ≤ radius N Q q := by unfold radius; positivity
    calc
      _ ≤ ∑ _a ∈ S, 2 * radius N Q q * B ^ 2 :=
        Finset.sum_le_sum fun a _ => cell_sq_bound hR (hF q a) (hFbound q a)
      _ = (S.card : ℝ) * (2 * radius N Q q * B ^ 2) := by simp
      _ ≤ (2 * (q : ℝ)) * (2 * radius N Q q * B ^ 2) :=
        mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by unfold radius; field_simp; ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hCard : ((Finset.Icc (1 : ℕ) Q).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show (Finset.Icc (1 : ℕ) Q).card ≤ Q by rw [Nat.card_Icc]; omega)
    exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

theorem energy_add_le {N Q : ℕ} {R : Set ℝ} (hR : MeasurableSet R) {F G : ℕ → ℕ → ℝ → ℂ}
    (hF : ∀ q a, Continuous (F q a)) (hG : ∀ q a, Continuous (G q a)) :
    energy N Q R (fun q a t => F q a t + G q a t) ≤
      2 * energy N Q R F + 2 * energy N Q R G := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  apply Finset.sum_le_sum
  intro a _
  let S := cell N Q q a R
  have hs : S ⊆ arc N Q q a := fun _ ht => ht.2.1
  have hsq (H : ℝ → ℂ) (hH : Continuous H) : IntegrableOn (fun t => ‖H t‖ ^ 2) S :=
    (hH.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hs
  have hFi := hsq _ (hF q a)
  have hGi := hsq _ (hG q a)
  have hi := hsq _ ((hF q a).add (hG q a))
  change (∫ t in S, ‖F q a t + G q a t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in S, 2 * ‖F q a t‖ ^ 2 + 2 * ‖G q a t‖ ^ 2 := by
      apply setIntegral_mono_on hi ((hFi.const_mul 2).add (hGi.const_mul 2)) (cell_measurable hR)
      intro t _
      change ‖F q a t + G q a t‖ ^ 2 ≤ 2 * ‖F q a t‖ ^ 2 + 2 * ‖G q a t‖ ^ 2
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F q a t) (G q a t)) 2
      nlinarith [sq_nonneg (‖F q a t‖ - ‖G q a t‖)]
    _ = _ := by rw [integral_add (hFi.const_mul 2) (hGi.const_mul 2), integral_const_mul, integral_const_mul]

noncomputable def trigSum (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), (f m : ℂ) *
    Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)

theorem trigSum_continuous (N : ℕ) (f : ℕ → ℝ) : Continuous (trigSum N f) := by
  unfold trigSum
  apply continuous_finsetSum _
  intro m _
  fun_prop

theorem norm_trigSum_sub_le (N : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    ‖trigSum N f t - trigSum N g t‖ ≤ ∑ m ∈ Finset.range (N + 1), |f m - g m| := by
  unfold trigSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp [Complex.norm_exp, Complex.mul_re]

theorem energy_trigSum_sub_bound {N Q : ℕ} (hN : 0 < N) {R : Set ℝ} (hR : MeasurableSet R)
    (f g : ℕ → ℝ) :
    energy N Q R (fun _ _ t => trigSum N f t - trigSum N g t) ≤
      (4 * (Q : ℝ) ^ 2 / N) * (∑ m ∈ Finset.range (N + 1), |f m - g m|) ^ 2 :=
  energy_le_of_uniform_bound hN hR
    (fun _ _ => (trigSum_continuous N f).sub (trigSum_continuous N g))
    (fun _ _ => norm_trigSum_sub_le N f g)

noncomputable def primeLog (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

theorem primePower_mass (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), |ArithmeticFunction.vonMangoldt m - primeLog m|) =
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
  classical
  have hnonneg (m : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt m - primeLog m := by
    by_cases hm : m.Prime
    · simp [primeLog, hm, ArithmeticFunction.vonMangoldt_apply_prime hm]
    · simp [primeLog, hm]
  have hRange : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  simp_rw [abs_of_nonneg (hnonneg _)]
  rw [hRange, Finset.sum_insert (by simp [Finset.mem_Ioc]), Finset.sum_sub_distrib,
    Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  simp [primeLog]

theorem primePower_energy {N Q : ℕ} (hN : 0 < N) {R : Set ℝ} (hR : MeasurableSet R) :
    energy N Q R (fun _ _ t =>
      trigSum N ArithmeticFunction.vonMangoldt t - trigSum N primeLog t) ≤
      (4 * (Q : ℝ) ^ 2 / N) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ^ 2 := by
  rw [← primePower_mass N]
  exact energy_trigSum_sub_bound hN hR _ _

def packetLength (N : ℕ) : ℕ := max 1 (Nat.log 2 N / 2)

noncomputable def resonance (N : ℕ) : Set ℝ :=
  {t | (1 / 2 : ℝ) < (∑ k ∈ Finset.range (packetLength N),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (k + 1) * t)) / (packetLength N : ℝ)}

theorem measurable_resonance (N : ℕ) : MeasurableSet (resonance N) := by
  have h : Continuous (fun t : ℝ => (∑ k ∈ Finset.range (packetLength N),
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (k + 1) * t)) / (packetLength N : ℝ)) := by
    apply Continuous.div_const
    apply continuous_finsetSum _
    intro k _
    fun_prop
  exact (isOpen_lt continuous_const h).measurableSet

def denominatorCap (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊

def poleModel (N q a : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) *
    trigSum N (fun _ => 1) (t - (a : ℝ) / q)

theorem poleModel_continuous (N q a : ℕ) : Continuous (poleModel N q a) := by
  have hshift : Continuous (fun t : ℝ => t - (a : ℝ) / q) := continuous_id.sub continuous_const
  have htrig : Continuous (trigSum N (fun _ => 1)) := trigSum_continuous N _
  exact continuous_const.mul (htrig.comp hshift)

/-- Removing prime powers costs only the uniform short-arc perturbation. -/
theorem primePower_transfer {N Q : ℕ} (hN : 0 < N) {R : Set ℝ} (hR : MeasurableSet R)
    (H : ℕ → ℕ → ℝ → ℂ) (hH : ∀ q a, Continuous (H q a)) :
    energy N Q R (fun q a t => trigSum N ArithmeticFunction.vonMangoldt t - H q a t) ≤
      2 * energy N Q R (fun q a t => trigSum N primeLog t - H q a t) +
        (8 * (Q : ℝ) ^ 2 / N) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ^ 2 := by
  let F (q a : ℕ) (t : ℝ) : ℂ := trigSum N primeLog t - H q a t
  let G (_ _ : ℕ) (t : ℝ) : ℂ := trigSum N ArithmeticFunction.vonMangoldt t - trigSum N primeLog t
  have hF (q a : ℕ) : Continuous (F q a) := (trigSum_continuous N primeLog).sub (hH q a)
  have hG (q a : ℕ) : Continuous (G q a) :=
    (trigSum_continuous N ArithmeticFunction.vonMangoldt).sub (trigSum_continuous N primeLog)
  have he : (fun q a t => trigSum N ArithmeticFunction.vonMangoldt t - H q a t) =
      fun q a t => F q a t + G q a t := by
    funext q a t
    dsimp only [F, G]
    rw [add_comm, sub_add_sub_cancel]
  have hP : energy N Q R G ≤
      (4 * (Q : ℝ) ^ 2 / N) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ^ 2 :=
    primePower_energy hN hR
  have hE := congrArg (energy N Q R) he
  change _ ≤ 2 * energy N Q R F +
    (8 * (Q : ℝ) ^ 2 / N) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ^ 2
  rw [hE]
  refine (energy_add_le hR hF hG).trans ?_
  apply add_le_add_right
  have hP2 := mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ 2 by norm_num)
  have hcoeff : (2 : ℝ) * (4 * (Q : ℝ) ^ 2 / N) = 8 * (Q : ℝ) ^ 2 / N := by ring
  rwa [← mul_assoc (2 : ℝ), hcoeff] at hP2

theorem frozen_primePower_transfer (N : ℕ) (hN : 0 < N) :
    let Q := denominatorCap N
    energy N Q (resonance N) (fun q a t =>
        trigSum N ArithmeticFunction.vonMangoldt t - poleModel N q a t) ≤
      2 * energy N Q (resonance N) (fun q a t => trigSum N primeLog t - poleModel N q a t) +
        (8 * (Q : ℝ) ^ 2 / N) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ^ 2 :=
  primePower_transfer (Q := denominatorCap N) hN (measurable_resonance N) _ (poleModel_continuous N)

end
end GoldbachResonantMajorArc

namespace GoldbachResonantMajorArc

open Filter

def sharpBlock (L N k : ℕ) : Finset ℕ :=
  Finset.Ico (max (L + 1) (2 ^ k)) (min (N + 1) (2 ^ (k + 1)))

theorem mem_sharpBlock {L N k n : ℕ} :
    n ∈ sharpBlock L N k ↔ L < n ∧ n ≤ N ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  simp only [sharpBlock, Finset.mem_Ico, max_le_iff, lt_min_iff]
  omega

theorem block_eq_log {L N k n : ℕ} (hn : n ∈ sharpBlock L N k) :
    Nat.log 2 n = k := by
  obtain ⟨_, _, hl, hu⟩ := mem_sharpBlock.mp hn
  exact Nat.log_eq_of_pow_le_of_lt_pow hl hu

theorem log_block_index {L N n : ℕ} (hL : L < n) (hN : n ≤ N) :
    Nat.log 2 n ∈ Finset.range (Nat.log 2 N + 1) ∧ n ∈ sharpBlock L N (Nat.log 2 n) := by
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hN)),
    mem_sharpBlock.mpr ⟨hL, hN, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) n⟩⟩

theorem sharp_block_indicator_sum (L N n : ℕ) :
    (∑ k ∈ Finset.range (Nat.log 2 N + 1), if n ∈ sharpBlock L N k then (1 : ℂ) else 0) =
      if L < n ∧ n ≤ N then 1 else 0 := by
  by_cases h : L < n ∧ n ≤ N
  · obtain ⟨hk, hn⟩ := log_block_index h.1 h.2
    rw [Finset.sum_eq_single (Nat.log 2 n)]
    · simp [h, hn]
    · intro k _ hk'
      exact ite_eq_right (fun hn' => hk' (block_eq_log hn').symm) ..
    · intro h'
      exact (h' hk).elim
  · simp only [ite_eq_right h]
    exact Finset.sum_eq_zero (fun k _ =>
      by have hne : n ∉ sharpBlock L N k := fun hn => h ⟨(mem_sharpBlock.mp hn).1, (mem_sharpBlock.mp hn).2.1⟩
         simp only [ite_eq_right hne])

def sharpScale (k : ℕ) : ℕ := 4 * 2 ^ k

theorem sharpScale_pos (k : ℕ) : 0 < sharpScale k := by
  unfold sharpScale
  positivity

theorem sharpBlock_ratio {L N k n : ℕ} (hn : n ∈ sharpBlock L N k) :
    (n : ℝ) / sharpScale k ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
  obtain ⟨_, _, hlow, hhigh⟩ := mem_sharpBlock.mp hn
  have hs : 0 < (sharpScale k : ℝ) := by exact_mod_cast sharpScale_pos k
  have hl : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hlow
  have hh : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhigh
  rw [pow_succ] at hh
  constructor
  · apply (le_div_iff₀ hs).2
    simp only [sharpScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  · apply (div_le_iff₀ hs).2
    simp only [sharpScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith

theorem sharpScale_range {N k n : ℕ} (hn : n ∈ sharpBlock ⌊(N : ℝ) ^ (999 / 1000 : ℝ)⌋₊ N k) :
    (N : ℝ) ^ (999 / 1000 : ℝ) / 16 ≤ (sharpScale k : ℝ) ∧
      (sharpScale k : ℝ) ≤ 4 * (N : ℝ) + 4 := by
  obtain ⟨hlo, hnN, hpow, hpow'⟩ := mem_sharpBlock.mp hn
  have hx : 0 ≤ (N : ℝ) ^ (999 / 1000 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hnlo : (N : ℝ) ^ (999 / 1000 : ℝ) < n :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hlo))
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hl : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hpow
  have hh : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hpow'
  rw [pow_succ] at hh
  simp only [sharpScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith

theorem different_reduced_cross_product {a b q r : ℕ} (hq : 0 < q)
    (ha : a.Coprime q) (hb : b.Coprime r) (h : (q, a) ≠ (r, b)) : a * r ≠ b * q := by
  intro he
  have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by
    rw [he, Nat.mul_comm b q]
    exact dvd_mul_right q b)
  have hrq : r ∣ q := hb.symm.dvd_of_dvd_mul_left (by
    rw [← he, Nat.mul_comm a r]
    exact dvd_mul_right r a)
  have hqr' := Nat.dvd_antisymm hqr hrq
  subst r
  exact h (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq he))

theorem cutoff_square_eventually :
    ∀ᶠ N : ℕ in atTop, 2 * ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊ ^ 2 < N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop (2 : ℝ), eventually_ge_atTop (1 : ℕ)] with N hpow hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfloor : (⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hsq := pow_le_pow_left₀ (by positivity) hfloor 2
  have hpowerEq : ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 7 : ℝ) = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    norm_num
  have hs : 0 < ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 := by positivity
  have hstrict : 2 * ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 < N := by
    change (2 : ℝ) < (N : ℝ) ^ (3 / 7 : ℝ) at hpow
    calc
      _ = ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 * 2 := mul_comm _ _
      _ < ((N : ℝ) ^ (2 / 7 : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 7 : ℝ) :=
        mul_lt_mul_of_pos_left hpow hs
      _ = _ := hpowerEq
  exact_mod_cast (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hstrict

theorem norm_weighted_sum_sq_le {ι : Type*} (s : Finset ι) (c f : ι → ℂ) :
    ‖∑ i ∈ s, c i * f i‖ ^ 2 ≤
      (∑ i ∈ s, ‖c i‖) * ∑ i ∈ s, ‖c i‖ * ‖f i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, c i * f i‖ ≤ ∑ i ∈ s, ‖c i‖ * ‖f i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => c i * f i)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => norm_nonneg (c i)) (fun i _ => by positivity)
  intro i _
  rw [mul_pow]
  exact le_of_eq (by ring)

noncomputable def sharpPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem sharpPhase_add (x y : ℝ) : sharpPhase (x + y) = sharpPhase x * sharpPhase y := by
  unfold sharpPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem modulation_sends_to_translation (s : Finset ℕ) (w : ℕ → ℂ) (x h : ℝ) :
    (∑ n ∈ s, (w n * sharpPhase (n * h)) * sharpPhase (n * x)) =
      ∑ n ∈ s, w n * sharpPhase (n * (x + h)) := by
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_add, sharpPhase_add]
  ring

end GoldbachResonantMajorArc

namespace GoldbachResonantMajorArc

/-- Unnormalized Parseval for synthesis by the standard character on a residue grid. -/
theorem finite_fourier_parseval {m : ℕ} [NeZero m] (a : ZMod m → ℂ) :
    (∑ b : ZMod m, ‖∑ i : ZMod m, a i * ZMod.stdAddChar (b * i)‖ ^ 2) =
      (m : ℝ) * ∑ i : ZMod m, ‖a i‖ ^ 2 := by
  classical
  let χ : AddChar (ZMod m) ℂ := ZMod.stdAddChar
  have hstar (t : ZMod m) : (starRingEnd ℂ) (χ t) = χ (-t) := by
    simpa only [AddChar.inv_apply] using
      (AddChar.starComp_apply (φ := χ) (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos m) t)
  have hterm (b : ZMod m) :
      (∑ i : ZMod m, a i * χ (b * i)) * (starRingEnd ℂ) (∑ j : ZMod m, a j * χ (b * j)) =
        ∑ i : ZMod m, ∑ j : ZMod m, (a i * (starRingEnd ℂ) (a j)) * χ (b * (i - j)) := by
    simp only [map_sum, map_mul, hstar]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj']
  change (∑ b : ZMod m, (∑ i : ZMod m, a i * χ (b * i)) *
      (starRingEnd ℂ) (∑ j : ZMod m, a j * χ (b * j))) =
    (m : ℂ) * ∑ i : ZMod m, a i * (starRingEnd ℂ) (a i)
  simp only [hterm]
  calc
    (∑ b : ZMod m, ∑ i : ZMod m, ∑ j : ZMod m,
        (a i * (starRingEnd ℂ) (a j)) * χ (b * (i - j))) =
        ∑ i : ZMod m, ∑ b : ZMod m, ∑ j : ZMod m,
          (a i * (starRingEnd ℂ) (a j)) * χ (b * (i - j)) := Finset.sum_comm
    _ = (m : ℂ) * ∑ i : ZMod m, a i * (starRingEnd ℂ) (a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      have horth (j : ZMod m) :
          (∑ b : ZMod m, χ (b * (i - j))) = if i = j then (m : ℂ) else 0 := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
        by_cases hj : i = j <;> simp [hj, sub_eq_zero, ZMod.card]
      simp only [horth]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

/-- Away from the constant mode, a discrete interval's Fourier coefficients have harmonic decay. -/
theorem norm_geometric_interval_le {a b : ℕ} (hab : a ≤ b) {x : ℝ}
    (hx : 0 < |x|) (hxhalf : |x| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ico a b, Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) ^ n‖ ≤
      1 / (2 * |x|) := by
  let z := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have harg : (2 * Real.pi * x : ℝ) / 2 = Real.pi * x := by ring
  have hsin : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have h := Real.mul_le_sin (x := Real.pi * |x|) (by positivity)
      (by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hsinabs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    rcases le_total 0 x with h | h
    · have hsin' := hsin
      rw [abs_of_nonneg h] at hsin'
      rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      have hp : 0 ≤ -Real.sin (Real.pi * x) := by
        rw [← Real.sin_neg, ← mul_neg, ← abs_of_nonpos h]
        linarith
      rw [abs_of_nonpos (neg_nonneg.mp hp)]
  have hchord : 4 * |x| ≤ ‖z - 1‖ := by
    dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, abs_mul, hsinabs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hprod :
      ‖∑ n ∈ Finset.Ico a b, z ^ n‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_Ico_mul z hab]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow, hz])
  have hscaled := (mul_le_mul_of_nonneg_left hchord (norm_nonneg _)).trans hprod
  exact (le_div_iff₀ (by positivity : 0 < 2 * |x|)).2 (by linarith)

noncomputable def gridFourierCoeff {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (j : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ZMod.dft f j

theorem grid_fourier_inversion {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (b : ZMod m) :
    (∑ j : ZMod m, gridFourierCoeff f j * ZMod.stdAddChar (b * j)) = f b := by
  have h := ZMod.invDFT_apply (ZMod.dft f) b
  rw [LinearEquiv.symm_apply_apply] at h
  simp only [gridFourierCoeff, mul_assoc, ← Finset.mul_sum]
  rw [h]
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

noncomputable def gridLowModes {m : ℕ} [NeZero m]
    (f : ZMod m → ℂ) (J : ℕ) (b : ZMod m) : ℂ :=
  ∑ j : ZMod m with j.valMinAbs.natAbs ≤ J, gridFourierCoeff f j * ZMod.stdAddChar (b * j)

theorem grid_low_modes_squared_error {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (J : ℕ) :
    (∑ b : ZMod m, ‖f b - gridLowModes f J b‖ ^ 2) =
      (m : ℝ) * ∑ j : ZMod m with J < j.valMinAbs.natAbs, ‖gridFourierCoeff f j‖ ^ 2 := by
  classical
  let a (j : ZMod m) := if j.valMinAbs.natAbs ≤ J then (0 : ℂ) else gridFourierCoeff f j
  have he (b : ZMod m) :
      f b - gridLowModes f J b = ∑ j : ZMod m, a j * ZMod.stdAddChar (b * j) := by
    rw [← grid_fourier_inversion f b, gridLowModes, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by by_cases hj : j.valMinAbs.natAbs ≤ J <;> simp [a, hj])
  simp only [he, finite_fourier_parseval, Finset.sum_filter, a]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by by_cases hj : j.valMinAbs.natAbs ≤ J <;> simp [hj])

def gridInterval {m : ℕ} (a b : ℕ) (x : ZMod m) : ℂ :=
  if x.val ∈ Finset.Ico a b then 1 else 0

theorem sum_grid_eq_range {α : Type*} [AddCommMonoid α] {m : ℕ} [NeZero m] (f : ZMod m → α) :
    ∑ j : ZMod m, f j = ∑ n ∈ Finset.range m, f (n : ZMod m) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : ZMod m ≃ Fin m :=
    ⟨fun z => ⟨z.val, z.val_lt⟩, fun i => (i.val : ZMod m), ZMod.natCast_zmod_val,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  exact Fintype.sum_equiv e _ _ (fun j => by simp [e])

theorem grid_interval_coefficient_eq {m : ℕ} [NeZero m] {a b : ℕ} (hb : b ≤ m) (j : ZMod m) :
    gridFourierCoeff (gridInterval a b) j =
      (m : ℂ)⁻¹ * ∑ n ∈ Finset.Ico a b, ZMod.stdAddChar (-((n : ZMod m) * j)) := by
  classical
  rw [gridFourierCoeff, ZMod.dft_apply, sum_grid_eq_range]
  congr 1
  have hs : (Finset.range m).filter (fun n => n ∈ Finset.Ico a b) = Finset.Ico a b := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← hs, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  simp only [gridInterval, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn), smul_eq_mul]
  by_cases h : n ∈ Finset.Ico a b <;> simp [h]

theorem grid_interval_coeff_zero_le {m : ℕ} [NeZero m] {a b : ℕ} (hb : b ≤ m) :
    ‖gridFourierCoeff (gridInterval a b) (0 : ZMod m)‖ ≤ 1 := by
  rw [grid_interval_coefficient_eq hb]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
    Nat.smul_one_eq_cast, norm_mul, norm_inv, Complex.norm_natCast]
  have h : (Finset.Ico a b).card ≤ m := by rw [Nat.card_Ico]; omega
  have h' : ((Finset.Ico a b).card : ℝ) ≤ m := by exact_mod_cast h
  exact (inv_mul_le_iff₀ (by exact_mod_cast NeZero.pos m)).2 (by simpa using h')

theorem grid_interval_coeff_nonzero_le {m : ℕ} [NeZero m] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ m) {j : ZMod m} (hj : j ≠ 0) :
    ‖gridFourierCoeff (gridInterval a b) j‖ ≤ 1 / (2 * (j.valMinAbs.natAbs : ℝ)) := by
  let x : ℝ := -(j.valMinAbs : ℝ) / m
  let z := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hne : j.valMinAbs ≠ 0 := by
    intro ht
    exact hj (by simpa only [ht, Int.cast_zero] using (j.coe_valMinAbs).symm)
  have hpos : 0 < (j.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hne
  have hAbs : |x| = (j.valMinAbs.natAbs : ℝ) / m := by
    unfold x
    rw [abs_div, abs_neg, abs_of_pos hm, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hx : 0 < |x| := by rw [hAbs]; positivity
  have hxhalf : |x| ≤ 1 / 2 := by
    rw [hAbs]
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).1 j.natAbs_valMinAbs_le
    have h' : (j.valMinAbs.natAbs : ℝ) * 2 ≤ m := by exact_mod_cast h
    apply (div_le_iff₀ hm).2
    linarith
  have hchar : ZMod.stdAddChar (-j) = z := by
    rw [← j.coe_valMinAbs, ← Int.cast_neg, ZMod.stdAddChar_coe]
    dsimp only [z, x]
    congr 1
    push_cast
    ring
  have he (n : ℕ) : ZMod.stdAddChar (-((n : ZMod m) * j)) = z ^ n := by
    rw [← hchar, ← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul]
  rw [grid_interval_coefficient_eq hb]
  simp_rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ)⁻¹ * (1 / (2 * |x|)) :=
      mul_le_mul_of_nonneg_left (norm_geometric_interval_le hab hx hxhalf) (by positivity)
    _ = _ := by rw [hAbs]; field_simp

private theorem grid_signed_weight_sum_le {m : ℕ} (S : Finset (ZMod m)) (T : Finset ℕ)
    (w : ℕ → ℝ) (hT : ∀ j ∈ S, j.valMinAbs.natAbs ∈ T)
    (hw : ∀ k ∈ T, 0 ≤ w k) :
    (∑ j ∈ S, w j.valMinAbs.natAbs) ≤ 2 * ∑ k ∈ T, w k := by
  classical
  let A (k : ℕ) := S.filter (fun j => j.valMinAbs.natAbs = k)
  have hcard (k : ℕ) : (A k).card ≤ 2 := by
    by_cases he : (A k).Nonempty
    · obtain ⟨j, hj⟩ := he
      have hs : A k ⊆ {j, -j} := by
        intro i hi
        have hf := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp hf
      refine (Finset.card_le_card hs).trans ?_
      exact (Finset.card_insert_le j {-j}).trans_eq (by simp)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hp (k : ℕ) : (∑ j ∈ A k, w j.valMinAbs.natAbs) = (A k).card * w k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
  calc
    _ = ∑ k ∈ T, ∑ j ∈ A k, w j.valMinAbs.natAbs :=
      (Finset.sum_fiberwise_of_maps_to hT _).symm
    _ ≤ ∑ k ∈ T, 2 * w k := Finset.sum_le_sum (fun k hk => by
      rw [hp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) (hw k hk))
    _ = _ := (Finset.mul_sum ..).symm

theorem grid_interval_cutoff_l1 {m : ℕ} [NeZero m] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ m) (J : ℕ) :
    (∑ j : ZMod m with j.valMinAbs.natAbs ≤ J, ‖gridFourierCoeff (gridInterval a b) j‖) ≤
      4 + 2 * Real.log (J : ℝ) := by
  classical
  let S := (Finset.univ : Finset (ZMod m)).filter (fun j => j.valMinAbs.natAbs ≤ J)
  let T := insert 0 (Finset.Icc 1 J)
  let w (k : ℕ) : ℝ := if k = 0 then 1 else (k : ℝ)⁻¹
  have hT (j : ZMod m) (hj : j ∈ S) : j.valMinAbs.natAbs ∈ T := by
    have h := (Finset.mem_filter.mp hj).2
    simp only [T, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hw (k : ℕ) : 0 ≤ w k := by
    dsimp only [w]
    split <;> positivity
  have hterm (j : ZMod m) : ‖gridFourierCoeff (gridInterval a b) j‖ ≤ w j.valMinAbs.natAbs := by
    by_cases hj : j = 0
    · subst j
      simpa [w, ZMod.valMinAbs_def_pos] using grid_interval_coeff_zero_le (m := m) (a := a) hb
    · have hp : j.valMinAbs.natAbs ≠ 0 := fun h => by
        have hz : j.valMinAbs = 0 := Int.natAbs_eq_zero.mp h
        exact hj (by simpa [hz] using j.coe_valMinAbs.symm)
      have hk : 0 < (j.valMinAbs.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      refine (grid_interval_coeff_nonzero_le hab hb hj).trans ?_
      dsimp only [w]
      rw [ite_eq_right hp, ← one_div]
      exact one_div_le_one_div_of_le hk (by linarith)
  have hsum : (∑ k ∈ T, w k) ≤ 2 + Real.log (J : ℝ) := by
    have hzero : 0 ∉ Finset.Icc 1 J := by simp
    have hh := harmonic_le_one_add_log J
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    dsimp only [T]
    rw [Finset.sum_insert hzero]
    simp only [w, ite_true]
    have he : (∑ i ∈ Finset.Icc 1 J, if i = 0 then (1 : ℝ) else (i : ℝ)⁻¹) =
        ∑ i ∈ Finset.Icc 1 J, (i : ℝ)⁻¹ := by
      exact Finset.sum_congr rfl (fun i hi => ite_eq_right (by
        have h := (Finset.mem_Icc.mp hi).1
        omega))
    rw [he]
    linarith
  have h := (Finset.sum_le_sum (fun j (_ : j ∈ S) => hterm j)).trans
    (grid_signed_weight_sum_le S T w hT fun k _ => hw k)
  linarith

theorem grid_interval_cutoff_error {m : ℕ} [NeZero m] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ m) {J : ℕ} (hJ : 0 < J) :
    (∑ b' : ZMod m, ‖gridInterval a b b' - gridLowModes (gridInterval a b) J b'‖ ^ 2) ≤
      2 * (m : ℝ) / J := by
  classical
  rw [grid_low_modes_squared_error]
  let S := (Finset.univ : Finset (ZMod m)).filter (fun j => J < j.valMinAbs.natAbs)
  let T := Finset.Ioc J (max J (m / 2))
  let w (k : ℕ) : ℝ := ((k : ℝ) ^ 2)⁻¹
  have hT (j : ZMod m) (hj : j ∈ S) : j.valMinAbs.natAbs ∈ T :=
    Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hj).2, j.natAbs_valMinAbs_le.trans (le_max_right _ _)⟩
  have hcoef (j : ZMod m) (hj : j ∈ S) :
      ‖gridFourierCoeff (gridInterval a b) j‖ ^ 2 ≤ w j.valMinAbs.natAbs := by
    have hpos := hJ.trans ((Finset.mem_filter.mp hj).2)
    have hposR : 0 < (j.valMinAbs.natAbs : ℝ) := by exact_mod_cast hpos
    have hne : j ≠ 0 := by
      intro h
      subst j
      simp [ZMod.valMinAbs_def_pos] at hpos
    have hpoint := (grid_interval_coeff_nonzero_le hab hb hne).trans
      (one_div_le_one_div_of_le hposR (by linarith : (j.valMinAbs.natAbs : ℝ) ≤ 2 * j.valMinAbs.natAbs))
    simpa only [w, one_div, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hpoint 2
  have hsum := (Finset.sum_le_sum hcoef).trans
    (grid_signed_weight_sum_le S T w hT (fun _ _ => by positivity))
  have hh : (∑ k ∈ T, w k) ≤ (J : ℝ)⁻¹ :=
    (sum_Ioc_inv_sq_le_sub hJ.ne' (le_max_left J (m / 2))).trans (sub_le_self _ (by positivity))
  have ht := mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)))
    (Nat.cast_nonneg (α := ℝ) m)
  simpa only [S, div_eq_mul_inv, mul_left_comm, mul_assoc] using ht

end GoldbachResonantMajorArc

open Finset MeasureTheory Set Function
open B13BilateralVaughanReductionProof
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

def sharpPolynomial (D : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (D + 1), c n * sharpPhase ((n : ℝ) * t)

private theorem phase_eq_mode (n : ℕ) (t : ℝ) :
    sharpPhase ((n : ℝ) * t) = DyadicMixedB4Fourier.mode (n : ℤ) t := by
  unfold sharpPhase DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency
  congr 1
  push_cast
  ring

theorem sharpPolynomial_continuous (D : ℕ) (c : ℕ → ℂ) :
    Continuous (sharpPolynomial D c) := by
  exact continuous_finsetSum _ (fun n _ => by unfold sharpPhase; fun_prop)

theorem sharpPolynomial_periodic (D : ℕ) (c : ℕ → ℂ) :
    Function.Periodic (sharpPolynomial D c) 1 := by
  intro t
  change (∑ n ∈ Finset.range (D + 1), c n * sharpPhase ((n : ℝ) * (t+1))) =
    ∑ n ∈ Finset.range (D + 1), c n * sharpPhase ((n : ℝ) * t)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [phase_eq_mode, phase_eq_mode]
  exact congrArg (c n * ·) (DyadicMixedB4Fourier.periodic_mode (n : ℤ) t)

theorem sharpPolynomial_parseval (D : ℕ) (c : ℕ → ℂ) (a : ℝ) :
    (∫ t in a..a+1, ‖sharpPolynomial D c t‖ ^ 2) =
      ∑ n ∈ Finset.range (D+1), ‖c n‖ ^ 2 := by
  have hperiodic : Function.Periodic (fun t => ‖sharpPolynomial D c t‖ ^ 2) 1 :=
    fun t => congrArg (fun z : ℂ => ‖z‖ ^ 2) (sharpPolynomial_periodic D c t)
  rw [hperiodic.intervalIntegral_add_eq a 0, zero_add]
  simpa only [sharpPolynomial, phase_eq_mode] using DyadicMixedB4Fourier.parseval_real (D + 1) c

private def cellIndices (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma (fun q => (Finset.range (q+1)).filter (fun a => a.Coprime q))

theorem sharp_cells_disjoint {N Q : ℕ} (hN : 2 * Q ^ 2 < N) (R : Set ℝ) :
    (cellIndices Q : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (fun i => cell N Q i.1 i.2 R) := by
  intro i hi j hj hij
  rcases i with ⟨q,a⟩
  rcases j with ⟨r,b⟩
  obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hr, hb⟩ := Finset.mem_sigma.mp hj
  have hpair : (q,a) ≠ (r,b) := by
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
    exact hij rfl
  have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have hcross := different_reduced_cross_product hqpos (Finset.mem_filter.mp ha).2
    (Finset.mem_filter.mp hb).2 hpair
  change Disjoint (cell N Q q a R) (cell N Q r b R)
  rw [Set.disjoint_left]
  intro t ht ht'
  have hf := Conjectures.Goldbach.ArcDisjoint a b q r Q N t hqpos hrpos
    (Finset.mem_Icc.mp hq).2 (Finset.mem_Icc.mp hr).2 hN hcross
    (mem_arc_iff.mp ht.2.1)
  exact (not_lt_of_ge (mem_arc_iff.mp ht'.2.1)) hf

theorem sharp_polynomial_energy_le {N Q D : ℕ} (hN : 2 * Q ^ 2 < N)
    {R : Set ℝ} (hR : MeasurableSet R) (c : ℕ → ℂ) :
    energy N Q R (fun _ _ t => sharpPolynomial D c t) ≤
      ∑ n ∈ Finset.range (D+1), ‖c n‖ ^ 2 := by
  let f (t : ℝ) := ‖sharpPolynomial D c t‖ ^ 2
  let A (i : Σ _ : ℕ, ℕ) := cell N Q i.1 i.2 R
  have hmeas (i : Σ _ : ℕ, ℕ) : MeasurableSet (A i) :=
    measurableSet_Ioc.inter (measurableSet_Icc.inter hR)
  have hi : IntegrableOn f (Ioc 0 1) :=
    ((sharpPolynomial_continuous D c).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub (i : Σ _ : ℕ, ℕ) : A i ⊆ Ioc 0 1 := inter_subset_left
  have huni : (⋃ i ∈ cellIndices Q, A i) ⊆ Ioc 0 1 :=
    Set.iUnion₂_subset (fun i _ => hsub i)
  have henergy : energy N Q R (fun _ _ t => sharpPolynomial D c t) =
      ∑ i ∈ cellIndices Q, ∫ t in A i, f t := by
    simp only [energy, cellIndices, Finset.sum_sigma, A, f]
  rw [henergy]
  rw [← integral_biUnion_finset (s := A) (cellIndices Q) (fun i _ => hmeas i)
    (sharp_cells_disjoint hN R) (fun i _ => hi.mono_set (hsub i))]
  calc
    _ ≤ ∫ t in Ioc 0 1, f t :=
      setIntegral_mono_set (s := ⋃ i ∈ cellIndices Q, A i) hi
        (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ (fun _ hx => huni hx))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one, ← zero_add (1 : ℝ)]
      exact sharpPolynomial_parseval D c 0

theorem narrow_cell_radius_lt_half {N Q q : ℕ} (hN : 2 * Q ^ 2 < N) (hq : 0 < q) (hqQ : q ≤ Q) :
    radius N Q q < 1 / 2 := by
  have hQ : 1 ≤ Q := hq.trans_le hqQ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqN : (N : ℝ) ≤ q*N := by nlinarith
  have hQN : 2 * Q < N := by nlinarith
  unfold radius
  apply (div_lt_iff₀ (by positivity)).2
  have h : (2 : ℝ) * Q < N := by exact_mod_cast hQN
  linarith

theorem sharp_shifted_polynomial_cell_le {N Q D q a : ℕ} (hN : 2 * Q ^ 2 < N) (hq : 0 < q)
    (hqQ : q ≤ Q) (R : Set ℝ) (c : ℕ → ℂ) :
    (∫ t in cell N Q q a R, ‖sharpPolynomial D c (t - (a : ℝ) / q)‖ ^ 2) ≤
      ∑ n ∈ Finset.range (D+1), ‖c n‖ ^ 2 := by
  let x : ℝ := (a : ℝ) / q
  let f (t : ℝ) := ‖sharpPolynomial D c t‖ ^ 2
  have hc : Continuous f := (sharpPolynomial_continuous D c).norm.pow 2
  have hsub : cell N Q q a R ⊆ Ioc (x - 1 / 2) (x + 1 / 2) := by
    intro t ht
    have hr := narrow_cell_radius_lt_half hN hq hqQ
    have h := abs_le.mp (mem_arc_iff.mp ht.2.1)
    change x - (1 / 2 : ℝ) < t ∧ t ≤ x + (1 / 2 : ℝ)
    change -radius N Q q ≤ t - x ∧ t - x ≤ radius N Q q at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hInt : IntegrableOn (fun t => f (t - x)) (Ioc (x - 1 / 2) (x + 1 / 2)) :=
    (hc.comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ t in Ioc (x - 1 / 2) (x + 1 / 2), f (t - x) :=
      setIntegral_mono_set (s := cell N Q q a R) hInt
        (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ (fun _ hx => hsub hx))
    _ = ∫ t in (-(1/2) : ℝ)..(-(1/2) : ℝ)+1, f t := by
      rw [← intervalIntegral.integral_of_le (by linarith : x - (1/2 : ℝ) ≤ x + 1/2),
        intervalIntegral.integral_comp_sub_right]
      congr 2 <;> ring
    _ = _ := sharpPolynomial_parseval D c (-(1/2))

def poleCoefficient (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)

theorem poleCoefficient_norm_le (q : ℕ) :
    ‖poleCoefficient q‖ ≤ 1 / (q.totient : ℝ) := by
  unfold poleCoefficient
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast, ← Int.cast_abs]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q))
    (by positivity)

theorem sharp_pole_energy_le {N Q D : ℕ} (hN : 2 * Q ^ 2 < N) (R : Set ℝ) (c : ℕ → ℂ) :
    energy N Q R (fun q a t => poleCoefficient q * sharpPolynomial D c (t - (a : ℝ) / q)) ≤
      2 * (Real.exp (Real.pi ^ 2) * (1 + Real.log Q)) *
        ∑ n ∈ Finset.range (D+1), ‖c n‖ ^ 2 := by
  let m := ∑ n ∈ Finset.range (D+1), ‖c n‖ ^ 2
  have hm : 0 ≤ m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) :
      (∫ t in cell N Q q a R, ‖poleCoefficient q * sharpPolynomial D c (t - (a : ℝ) / q)‖ ^ 2) ≤
        (1 / (q.totient : ℝ)) ^ 2 * m := by
    simp only [norm_mul, mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (sharp_shifted_polynomial_cell_le hN (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 R c)
      (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (poleCoefficient_norm_le q) 2) hm
  have hden (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        ∫ t in cell N Q q a R, ‖poleCoefficient q * sharpPolynomial D c (t - (a : ℝ) / q)‖ ^ 2) ≤
        2 * ((q : ℝ) / (q.totient : ℝ)^2) * m := by
    have hcount := Finset.card_filter_le (s := Finset.range (q+1)) (fun a => a.Coprime q)
    rw [Finset.card_range] at hcount
    have hc : (((Finset.range (q+1)).filter (fun a => a.Coprime q)).card : ℝ) ≤ 2 * q := by
      exact_mod_cast hcount.trans (by have hq1 := (Finset.mem_Icc.mp hq).1; omega)
    refine (Finset.sum_le_sum (fun a _ => hterm q hq a)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (2 * (q : ℝ)) * ((1 / (q.totient : ℝ)) ^ 2 * m) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) hm)
      _ = _ := by rw [div_pow, one_pow]; ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, 2 * ((q : ℝ) / (q.totient : ℝ)^2) * m :=
      Finset.sum_le_sum hden
    _ = 2 * (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / (q.totient : ℝ)^2) * m := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Conjectures.Goldbach.PacketTotientHarmonicBudget Q) (by norm_num))
        hm

def sharpResidual (D : ℕ) (r : ℕ → ℂ) (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) : ℂ :=
  sharpPolynomial D (fun n => r n * (c n : ℂ)) t -
    poleCoefficient q * sharpPolynomial D r (t - (a : ℝ) / q)

theorem sharpResidual_continuous (D : ℕ) (r : ℕ → ℂ) (c : ℕ → ℝ) (q a : ℕ) :
    Continuous (sharpResidual D r c q a) := by
  unfold sharpResidual
  exact (sharpPolynomial_continuous D _).sub
    (continuous_const.mul ((sharpPolynomial_continuous D _).comp (continuous_id.sub continuous_const)))

theorem sharp_residual_energy_le {N Q D : ℕ} (hN : 2 * Q ^ 2 < N)
    {R : Set ℝ} (hR : MeasurableSet R) (r : ℕ → ℂ) (c : ℕ → ℝ)
    {K : ℝ} (hK : ∀ n ≤ D, |c n| ≤ K) :
    energy N Q R (sharpResidual D r c) ≤
      (2*K^2 + 4*(Real.exp (Real.pi^2) * (1 + Real.log Q))) *
        ∑ n ∈ Finset.range (D+1), ‖r n‖ ^ 2 := by
  let F (_ _ : ℕ) (t : ℝ) := sharpPolynomial D (fun n => r n * (c n : ℂ)) t
  let G (q a : ℕ) (t : ℝ) := poleCoefficient q * sharpPolynomial D r (t - (a : ℝ) / q)
  have hF (q a : ℕ) : Continuous (F q a) := sharpPolynomial_continuous D _
  have hG (q a : ℕ) : Continuous (G q a) :=
    continuous_const.mul ((sharpPolynomial_continuous D _).comp (continuous_id.sub continuous_const))
  have hfBound : energy N Q R F ≤ K^2 * ∑ n ∈ Finset.range (D+1), ‖r n‖ ^ 2 := by
    refine (sharp_polynomial_energy_le hN hR (fun n => r n * (c n : ℂ))).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm (K ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hK n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) 2)
      (sq_nonneg _)
  have hgBound := sharp_pole_energy_le (D := D) hN R r
  have hGinv : energy N Q R (fun q a => -G q a) = energy N Q R G := by simp [energy]
  have h1 : sharpResidual D r c = fun q a t => F q a t + -G q a t := by
    funext q a t
    exact sub_eq_add_neg _ _
  rw [h1]
  refine (energy_add_le hR hF (fun q a => (hG q a).neg)).trans ?_
  rw [hGinv]
  calc
    _ ≤ 2 * (K^2 * ∑ n ∈ Finset.range (D+1), ‖r n‖ ^ 2) +
        2 * (2 * (Real.exp (Real.pi ^ 2) * (1 + Real.log Q)) *
          ∑ n ∈ Finset.range (D+1), ‖r n‖ ^ 2) :=
      by
        exact add_le_add (mul_le_mul_of_nonneg_left hfBound (by norm_num))
          (mul_le_mul_of_nonneg_left hgBound (by norm_num))
    _ = _ := by ring

theorem energy_weighted_sum_le {ι : Type*} {N Q : ℕ} {R : Set ℝ}
    (S : Finset ι) (c : ι → ℂ) (F : ι → ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ i ∈ S, ∀ q a, Continuous (F i q a)) :
    energy N Q R (fun q a t => ∑ i ∈ S, c i * F i q a t) ≤
      (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * energy N Q R (F i) := by
  let M := ∑ i ∈ S, ‖c i‖
  let C (q a : ℕ) := cell N Q q a R
  let B (i : ι) (q a : ℕ) (t : ℝ) := ‖c i‖ * ‖F i q a t‖ ^ 2
  have hC (q a : ℕ) : C q a ⊆ Icc 0 1 := inter_subset_left.trans Ioc_subset_Icc_self
  have hInt {q a : ℕ} {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (C q a) :=
    hf.integrableOn_Icc.mono_set (hC q a)
  have hB (i : ι) (hi : i ∈ S) (q a : ℕ) : Continuous (B i q a) :=
    continuous_const.mul ((hF i hi q a).norm.pow 2)
  have hsingle (q a : ℕ) :
      (∫ t in C q a, ‖∑ i ∈ S, c i * F i q a t‖ ^ 2) ≤
        M * ∑ i ∈ S, ‖c i‖ * ∫ t in C q a, ‖F i q a t‖ ^ 2 := by
    have hLeft : Continuous (fun t : ℝ => ‖∑ i ∈ S, c i * F i q a t‖ ^ 2) :=
      (continuous_finsetSum S (fun i hi => continuous_const.mul (hF i hi q a))).norm.pow 2
    have hRight : Continuous (fun t : ℝ => M * ∑ i ∈ S, B i q a t) :=
      continuous_const.mul (continuous_finsetSum S (fun i hi => hB i hi q a))
    calc
      _ ≤ ∫ t in C q a, M * ∑ i ∈ S, B i q a t :=
        integral_mono (hInt hLeft) (hInt hRight) (fun t => norm_weighted_sum_sq_le S c (fun i => F i q a t))
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum]
        · congr 1
          exact Finset.sum_congr rfl (fun i _ => integral_const_mul ..)
        · intro i hi
          exact hInt (hB i hi q a)
  have hsum :
      (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        M * ∑ i ∈ S, ‖c i‖ * ∫ t in C q a, ‖F i q a t‖ ^ 2) =
        M * ∑ i ∈ S, ‖c i‖ * energy N Q R (F i) := by
    simp only [energy, C, Finset.mul_sum]
    conv_lhs =>
      arg 2
      intro q
      rw [Finset.sum_comm]
    exact Finset.sum_comm
  exact (Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun a _ => hsingle q a))).trans_eq hsum

theorem energy_sum_le {ι : Type*} {N Q : ℕ} {R : Set ℝ}
    (S : Finset ι) (F : ι → ℕ → ℕ → ℝ → ℂ) (hF : ∀ i ∈ S, ∀ q a, Continuous (F i q a)) :
    energy N Q R (fun q a t => ∑ i ∈ S, F i q a t) ≤
      (S.card : ℝ) * ∑ i ∈ S, energy N Q R (F i) := by
  simpa only [norm_one, one_mul, Finset.sum_const, Nat.smul_one_eq_cast] using
    energy_weighted_sum_le (N := N) (Q := Q) (R := R) S (fun _ => 1) F hF

theorem sharpResidual_weighted_sum {ι : Type*} (D : ℕ) (S : Finset ι)
    (a : ι → ℂ) (r : ι → ℕ → ℂ) (c : ℕ → ℝ) (q p : ℕ) (t : ℝ) :
    sharpResidual D (fun n => ∑ i ∈ S, a i * r i n) c q p t =
      ∑ i ∈ S, a i * sharpResidual D (r i) c q p t := by
  have step (v : ℕ → ℂ) (x : ℝ) :
      sharpPolynomial D (fun n => (∑ i ∈ S, a i * r i n) * v n) x =
        ∑ i ∈ S, a i * sharpPolynomial D (fun n => r i n * v n) x := by
    simp only [sharpPolynomial, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun n _ => ?_))
    ring
  have hStep := step (fun _ => 1) (t - (p : ℝ) / q)
  simp only [mul_one] at hStep
  unfold sharpResidual
  rw [step _ _, hStep]
  simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

end
end GoldbachResonantMajorArc

open Finset Set
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

def sharpWindow (w : ℝ → ℝ) (Y n : ℕ) : ℂ := w ((n : ℝ) / Y)

theorem sharpWindow_zero {w : ℝ → ℝ} (hw : Function.support w ⊆ Set.Ioo 0 1)
    {Y n : ℕ} (hY : 0 < Y) (hn : Y ≤ n) : sharpWindow w Y n = 0 := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hn' : (Y : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ (n : ℝ) / Y := (le_div_iff₀ hY').2 (by simpa using hn')
  have hz : w ((n : ℝ) / Y) = 0 := by
    by_contra h
    exact (not_lt_of_ge hr) (hw h).2
  simp only [sharpWindow, hz, Complex.ofReal_zero]

theorem sharpWindow_norm_le {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (Y n : ℕ) :
    ‖sharpWindow w Y n‖ ≤ 1 := by
  unfold sharpWindow
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
  exact (hw _).2

theorem sharp_grid_interval_match {w : ℝ → ℝ} (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hf : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), w t = 1) (L N k n : ℕ) :
    sharpWindow w (sharpScale k) n *
      gridInterval (max (L+1) (2^k)) (min (N+1) (2^(k+1))) (n : ZMod (sharpScale k)) =
      if n ∈ sharpBlock L N k then 1 else 0 := by
  have hY := sharpScale_pos k
  have hblock : n ∈ sharpBlock L N k → n < sharpScale k := by
    intro hn
    have hlt := (mem_sharpBlock.mp hn).2.2.2
    unfold sharpScale
    rw [pow_succ] at hlt
    omega
  by_cases hn : n < sharpScale k
  · unfold gridInterval
    rw [ZMod.val_natCast_of_lt hn]
    change sharpWindow w (sharpScale k) n * (if n ∈ sharpBlock L N k then 1 else 0) = _
    by_cases hi : n ∈ sharpBlock L N k
    · simp [hi, sharpWindow, hf _ (sharpBlock_ratio hi)]
    · simp [hi]
  · have ho : n ∉ sharpBlock L N k := fun hi => hn (hblock hi)
    simp only [sharpWindow_zero hs hY (le_of_not_gt hn), zero_mul, ite_eq_right ho]

theorem sharp_weight_partition {L N : ℕ} (hLN : L ≤ N) (n : ℕ) :
    (if n ≤ N then (1 : ℂ) else 0) =
      (if n ≤ L then 1 else 0) +
        ∑ k ∈ Finset.range (Nat.log 2 N + 1), if n ∈ sharpBlock L N k then 1 else 0 := by
  rw [sharp_block_indicator_sum]
  by_cases hL : n ≤ L
  · simp [hL, hL.trans hLN, not_lt_of_ge hL]
  · by_cases hN : n ≤ N <;> simp [hL, hN, Nat.lt_of_not_ge hL]

theorem stdAddChar_nat_mul_eq_phase {Y : ℕ} [NeZero Y] (j : ZMod Y) (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod Y) * j) =
      sharpPhase ((n : ℝ) * ((j.valMinAbs : ℝ) / Y)) := by
  rw [← j.coe_valMinAbs, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold sharpPhase
  congr 1
  push_cast
  ring

def blockTail {Y : ℕ} [NeZero Y] (w : ℝ → ℝ)
    (f : ZMod Y → ℂ) (J n : ℕ) : ℂ :=
  sharpWindow w Y n * (f n - gridLowModes f J n)

theorem blockTail_mass_le {Y D : ℕ} [NeZero Y] (hYD : Y ≤ D+1)
    {w : ℝ → ℝ} (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (f : ZMod Y → ℂ) (J : ℕ) :
    (∑ n ∈ Finset.range (D+1), ‖blockTail w f J n‖ ^ 2) ≤
      ∑ n : ZMod Y, ‖f n - gridLowModes f J n‖ ^ 2 := by
  have hz (n : ℕ) (hn : n ∉ Finset.range Y) : blockTail w f J n = 0 := by
    unfold blockTail
    rw [sharpWindow_zero hs (NeZero.pos Y) (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))),
      zero_mul]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hYD)
      (fun n _ hn => by simp only [hz n hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]),
    sum_grid_eq_range]
  refine Finset.sum_le_sum (fun n _ => ?_)
  unfold blockTail
  rw [norm_mul]
  have hp := mul_le_mul_of_nonneg_right (sharpWindow_norm_le hw Y n)
    (norm_nonneg (f n - gridLowModes f J n))
  simp only [one_mul] at hp
  exact pow_le_pow_left₀ (by positivity) hp 2

theorem truncated_block_expansion {Y : ℕ} [NeZero Y] (w : ℝ → ℝ) (f : ZMod Y → ℂ) (J n : ℕ) :
    sharpWindow w Y n * f n =
      blockTail w f J n +
        ∑ j : ZMod Y with j.valMinAbs.natAbs ≤ J,
          gridFourierCoeff f j * (sharpWindow w Y n *
            sharpPhase ((n : ℝ) * ((j.valMinAbs : ℝ) / Y))) := by
  unfold blockTail gridLowModes
  simp only [mul_sub, Finset.mul_sum]
  simp only [sub_add_eq_add_sub]
  have hSum : (∑ j : ZMod Y with j.valMinAbs.natAbs ≤ J,
      sharpWindow w Y n * (gridFourierCoeff f j * ZMod.stdAddChar ((n : ZMod Y) * j))) =
       ∑ j : ZMod Y with j.valMinAbs.natAbs ≤ J,
          gridFourierCoeff f j * (sharpWindow w Y n *
            sharpPhase ((n : ℝ) * ((j.valMinAbs : ℝ) / Y))) := by
    exact Finset.sum_congr rfl (fun j _ => by rw [stdAddChar_nat_mul_eq_phase]; ring)
  rw [hSum]
  ring

end
end GoldbachResonantMajorArc

open Filter Asymptotics
open scoped Topology

namespace GoldbachResonantMajorArc

theorem log_add_one_le_small_power_eventually :
    ∀ᶠ x : ℝ in atTop, 1 + Real.log x ≤ x ^ (1 / 12000 : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12000)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12000)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with x hlog hpow hx
  change (2 : ℝ) ≤ x ^ (1 / 12000 : ℝ) at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hlog
  linarith [le_abs_self (Real.log x)]

theorem sharp_log_power_budget (A B C : ℝ) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 6 +
        B * (N : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤
        (N : ℝ) / (C * (1 + Real.log (N : ℝ)) ^ 2) := by
  have hNat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (2*C*A)
  have hBpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2000)).comp hNat).eventually_ge_atTop (2*C*B)
  filter_upwards [hlog, hBpow, hNat.eventually log_add_one_le_small_power_eventually,
    eventually_ge_atTop (1 : ℕ)] with N ha hb hsmall hN
  let x : ℝ := N
  let L : ℝ := 1 + Real.log x
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hLp : 0 < L := by linarith
  have hCp : 0 < 2 * C := by positivity
  have hAL : 2*C*A ≤ L^4 := by
    have hAL' : 2*C*A ≤ L := by
      change 2*C*A ≤ Real.log x at ha
      dsimp [L]
      linarith
    exact hAL'.trans (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (4 : ℕ)))
  have hL6 : L ^ 6 ≤ x ^ (1 / 2000 : ℝ) := by
    calc
      _ ≤ (x ^ (1 / 12000 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ hLp.le hsmall _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
  have haTerm : A*x/L^6 ≤ x/(2*C*L^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh := mul_le_mul_of_nonneg_right hAL (show 0 ≤ x * L^2 by positivity)
    convert hh using 1 <;> ring
  have hbTerm : B*x^(999/1000 : ℝ)*L^4 ≤ x/(2*C*L^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*C*L^2)).2
    change 2*C*B ≤ x^(1/2000 : ℝ) at hb
    calc
      _ = (2*C*B) * L^6 * x^(999/1000 : ℝ) := by ring
      _ ≤ x^(1/2000 : ℝ) * x^(1/2000 : ℝ) * x^(999/1000 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hb hL6 (by positivity) (by positivity)) (by positivity)
      _ = x := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  exact (add_le_add haTerm hbTerm).trans_eq (by field_simp; ring)

theorem floor_rpow_le_nat {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≤ 1) :
    ⌊(N : ℝ)^s⌋₊ ≤ N := by
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (N : ℝ)^s ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnr hs
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans h₁

theorem binary_log_card_bound {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hPow : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (zero_lt_one.trans_le hN).ne'
  have h := Real.log_le_log (by positivity) hPow
  rw [Real.log_pow] at h
  have ht : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hMul := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)
  linarith

theorem enlarged_log_bound {N : ℕ} (hN : 1 ≤ N) :
    1 + Real.log ((4 * N + 4 : ℕ) : ℝ) ≤ 4 * (1 + Real.log (N : ℝ)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0 : ℝ) < N := by linarith
  have hD : ((4 * N + 4 : ℕ) : ℝ) ≤ 8 * (N : ℝ) := by push_cast; linarith
  have h := Real.log_le_log (by positivity) hD
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hx.ne'] at h
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  linarith [Real.log_nonneg hN']

theorem floor_cutoff_div_bound {N : ℕ} (hN : 1 ≤ N)
    (hpow : 2 ≤ (N : ℝ) ^ (1 / 500 : ℝ)) :
    let J := ⌊(N : ℝ) ^ (1 / 500 : ℝ)⌋₊
    0 < J ∧ (N : ℝ) / J ≤ 2 * (N : ℝ) ^ (999 / 1000 : ℝ) := by
  intro J
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hx := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 500 : ℝ))
  change (N : ℝ) ^ (1 / 500 : ℝ) < (J : ℝ) + 1 at hx
  have hJr : (0 : ℝ) < J := by linarith
  have hJ : 0 < J := by exact_mod_cast hJr
  refine ⟨hJ, (div_le_iff₀ hJr).2 ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow' : (N : ℝ) ^ (1 / 1000 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hj : (N : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 * (J : ℝ) := by linarith
  calc
    (N : ℝ) = (N : ℝ) ^ (999 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    _ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) * (2 * (J : ℝ)) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by ring

end GoldbachResonantMajorArc

open MeasureTheory Set Filter
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

theorem sharpResidual_congr {D : ℕ} {r s : ℕ → ℂ} (h : ∀ n ≤ D, r n = s n)
    (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) :
    sharpResidual D r c q a t = sharpResidual D s c q a t := by
  have hp (d : ℕ → ℂ) (z : ℝ) :
      sharpPolynomial D (fun n => r n * d n) z =
        sharpPolynomial D (fun n => s n * d n) z := by
    unfold sharpPolynomial
    exact Finset.sum_congr rfl (fun n hn => by
      simp only [h n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))])
  have h1 := hp (fun _ => 1) (t - (a : ℝ) / q)
  simp only [mul_one] at h1
  unfold sharpResidual
  rw [hp _ _, h1]

theorem sharpResidual_cut_degree {D d : ℕ} {r : ℕ → ℂ} (hD : d ≤ D)
    (hr : ∀ n > d, r n = 0) (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) :
    sharpResidual D r c q a t = sharpResidual d r c q a t := by
  have hp (v : ℕ → ℂ) (z : ℝ) :
      sharpPolynomial D (fun n => r n * v n) z =
        sharpPolynomial d (fun n => r n * v n) z := by
    unfold sharpPolynomial
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun n _ hn => ?_)).symm
    have hd : d < n := by
      by_contra hle
      exact hn (Finset.mem_range.mpr (by omega))
    simp only [hr n hd, zero_mul]
  have h1 := hp (fun _ => 1) (t - (a : ℝ) / q)
  simp only [mul_one] at h1
  unfold sharpResidual
  rw [hp _ _, h1]

theorem sharpResidual_add (D : ℕ) (r s : ℕ → ℂ) (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) :
    sharpResidual D (fun n => r n + s n) c q a t =
      sharpResidual D r c q a t + sharpResidual D s c q a t := by
  have hp (v : ℕ → ℂ) (z : ℝ) :
      sharpPolynomial D (fun n => (r n + s n) * v n) z =
        sharpPolynomial D (fun n => r n * v n) z +
          sharpPolynomial D (fun n => s n * v n) z := by
    simp only [sharpPolynomial, add_mul, Finset.sum_add_distrib]
  have h1 := hp (fun _ => 1) (t - (a : ℝ) / q)
  simp only [mul_one] at h1
  unfold sharpResidual
  rw [hp _ _, h1]
  ring

theorem sharpResidual_modulate (D : ℕ) (r : ℕ → ℂ) (c : ℕ → ℝ) (q a : ℕ) (t h : ℝ) :
    sharpResidual D (fun n => r n * sharpPhase ((n : ℝ) * h)) c q a t =
      sharpResidual D r c q a (t + h) := by
  have hp (v : ℕ → ℂ) (z : ℝ) :
      sharpPolynomial D (fun n => (r n * sharpPhase ((n : ℝ) * h)) * v n) z =
        sharpPolynomial D (fun n => r n * v n) (z + h) := by
    unfold sharpPolynomial
    rw [← modulation_sends_to_translation]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h1 := hp (fun _ => 1) (t - (a : ℝ) / q)
  simp only [mul_one] at h1
  unfold sharpResidual
  rw [hp _ _, h1]
  have hphase : t - (a : ℝ) / q + h = t + h - (a : ℝ) / q := by ring
  rw [hphase]

theorem sharpResidual_finset_sum {ι : Type*} (D : ℕ) (S : Finset ι) (r : ι → ℕ → ℂ)
    (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) :
    sharpResidual D (fun n => ∑ i ∈ S, r i n) c q a t =
      ∑ i ∈ S, sharpResidual D (r i) c q a t := by
  simpa only [one_mul] using
    sharpResidual_weighted_sum D S (fun _ => 1) r c q a t

theorem modulated_window_reduction {Y D : ℕ} (hYD : Y ≤ D)
    {w : ℝ → ℝ} (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hY : 0 < Y) (c : ℕ → ℝ) (q a : ℕ) (t h : ℝ) :
    sharpResidual D (fun n => sharpWindow w Y n * sharpPhase ((n : ℝ) * h)) c q a t =
      sharpResidual Y (sharpWindow w Y) c q a (t + h) := by
  rw [sharpResidual_modulate]
  exact sharpResidual_cut_degree hYD
    (fun n hn => sharpWindow_zero hs hY (Nat.le_of_lt hn)) _ _ _ _

theorem sharpResidual_block_decomposition {N D : ℕ} (L : ℕ) (hLN : L ≤ N) (c : ℕ → ℝ)
    (q a : ℕ) (t : ℝ) :
    sharpResidual D (fun n => if n ≤ N then 1 else 0) c q a t =
      sharpResidual D (fun n => if n ≤ L then 1 else 0) c q a t +
        ∑ k ∈ Finset.range (Nat.log 2 N + 1),
          sharpResidual D (fun n => if n ∈ sharpBlock L N k then 1 else 0) c q a t := by
  rw [sharpResidual_congr (fun n _ => sharp_weight_partition hLN n),
    sharpResidual_add, sharpResidual_finset_sum]

theorem sharpResidual_eq_trigSum (N : ℕ) (c : ℕ → ℝ) (q a : ℕ) (t : ℝ) :
    sharpResidual N (fun _ => 1) c q a t = trigSum N c t - poleModel N q a t := by
  unfold sharpResidual sharpPolynomial poleCoefficient sharpPhase poleModel
  simp only [trigSum, one_mul, Complex.ofReal_one]

def shiftedWindowEnergy (N Q Y : ℕ) (R : Set ℝ) (w : ℝ → ℝ) (c : ℕ → ℝ) (j : ℤ) : ℝ :=
  energy N Q R (fun q a t => sharpResidual Y (sharpWindow w Y) c q a (t + (j : ℝ) / Y))

theorem early_coefficients_mass {D L : ℕ} (h : L ≤ D) :
    (∑ n ∈ Finset.range (D+1), ‖if n ≤ L then (1 : ℂ) else 0‖ ^ 2) = L + 1 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : L + 1 ≤ D + 1))]
  · have he : ∀ i ∈ Finset.range (L+1), ‖if i ≤ L then (1 : ℂ) else 0‖ ^ 2 = 1 := by
      intro i hi
      simp [Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl he]
    simp
  · intro n _ hn
    have hnot : ¬n ≤ L := fun h' => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h'))
    simp [hnot]

theorem block_residual_energy_le {N Q D L k J : ℕ} (hN : 2 * Q ^ 2 < N) (hQ : 1 ≤ Q)
    {R : Set ℝ} (hR : MeasurableSet R) (c : ℕ → ℝ) {K : ℝ} (hc : ∀ n ≤ D, |c n| ≤ K)
    {w : ℝ → ℝ} (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hf : ∀ t ∈ Set.Icc (1/8 : ℝ) (7/8), w t = 1) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hJ : 0 < J) (hYD : sharpScale k ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hshift : ∀ j : ℤ, j.natAbs ≤ J → shiftedWindowEnergy N Q (sharpScale k) R w c j ≤ B) :
    energy N Q R (sharpResidual D (fun n => if n ∈ sharpBlock L N k then 1 else 0) c) ≤
      2 * ((2*K^2 + 4*(Real.exp (Real.pi^2) * (1 + Real.log Q))) * (2 * (sharpScale k : ℝ) / J)) +
        2 * ((4 + 2 * Real.log (J : ℝ)) ^ 2 * B) := by
  let Y := sharpScale k
  letI : NeZero Y := ⟨(sharpScale_pos k).ne'⟩
  let u := max (L+1) (2^k)
  let v := min (N+1) (2^(k+1))
  let f : ZMod Y → ℂ := gridInterval u v
  let m := fun n => if n ∈ sharpBlock L N k then (1 : ℂ) else 0
  let T := (Finset.univ : Finset (ZMod Y)).filter (fun j => j.valMinAbs.natAbs ≤ J)
  let d (j : ZMod Y) : ℂ := gridFourierCoeff f j
  let g (j : ZMod Y) (n : ℕ) : ℂ :=
    sharpWindow w Y n * sharpPhase ((n : ℝ) * ((j.valMinAbs : ℝ) / Y))
  let tail := blockTail w f J
  let F := sharpResidual D tail c
  let G (q a : ℕ) (t : ℝ) := ∑ j ∈ T, d j * sharpResidual D (g j) c q a t
  have htail (n : ℕ) : m n = tail n + ∑ j ∈ T, d j * g j n :=
    (sharp_grid_interval_match hs hf L N k n).symm.trans (truncated_block_expansion w f J n)
  have hdecomp : sharpResidual D m c = fun q a t => F q a t + G q a t := by
    funext q a t
    rw [sharpResidual_congr (fun n _ => htail n), sharpResidual_add, sharpResidual_weighted_sum]
  have hYpos : 0 < Y := sharpScale_pos _
  have hvY : v ≤ Y := by
    unfold v Y sharpScale
    have hv := min_le_right (N+1) (2^(k+1))
    rw [pow_succ] at hv
    omega
  have hQlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hconst : 0 ≤ 2*K^2 + 4*(Real.exp (Real.pi^2) * (1 + Real.log Q)) := by positivity
  by_cases huv : u ≤ v
  · have htailMass : (∑ n ∈ Finset.range (D+1), ‖tail n‖^2) ≤ 2*(Y:ℝ)/J :=
      (blockTail_mass_le (Nat.le_succ_of_le hYD) hs hw f J).trans (grid_interval_cutoff_error huv hvY hJ)
    have hTailBound : energy N Q R F ≤
        (2*K^2 + 4*(Real.exp (Real.pi^2) * (1 + Real.log Q))) * (2*(Y:ℝ)/J) :=
      (sharp_residual_energy_le hN hR tail c hc).trans (mul_le_mul_of_nonneg_left htailMass hconst)
    have hSmooth (j : ZMod Y) (hj : j ∈ T) :
        energy N Q R (sharpResidual D (g j) c) ≤ B := by
      have hE : sharpResidual D (g j) c = fun q a t =>
          sharpResidual Y (sharpWindow w Y) c q a (t + (j.valMinAbs : ℝ) / Y) := by
        funext q a t
        exact modulated_window_reduction hYD hs hYpos c q a t _
      rw [hE]
      exact hshift j.valMinAbs (Finset.mem_filter.mp hj).2
    have hd := grid_interval_cutoff_l1 huv hvY J
    have hD0 : 0 ≤ ∑ j ∈ T, ‖d j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hLowBound : energy N Q R G ≤ (4 + 2*Real.log (J : ℝ))^2 * B := by
      refine (energy_weighted_sum_le T d (fun j => sharpResidual D (g j) c)
        (fun j _ q a => sharpResidual_continuous D (g j) c q a)).trans ?_
      calc
        _ ≤ (∑ j ∈ T, ‖d j‖) * ∑ j ∈ T, ‖d j‖ * B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj =>
            mul_le_mul_of_nonneg_left (hSmooth j hj) (norm_nonneg _))) hD0
        _ = (∑ j ∈ T, ‖d j‖)^2 * B := by
          have hb : (∑ j ∈ T, ‖d j‖ * B) = (∑ j ∈ T, ‖d j‖) * B :=
            (Finset.sum_mul T (fun j => ‖d j‖) B).symm
          rw [hb]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hd 2) hB
    change energy N Q R (sharpResidual D m c) ≤ _
    rw [hdecomp]
    refine (energy_add_le hR (sharpResidual_continuous D tail c)
      (fun q a => continuous_finsetSum T (fun j _ =>
        continuous_const.mul (sharpResidual_continuous D (g j) c q a)))).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hTailBound (by norm_num))
      (mul_le_mul_of_nonneg_left hLowBound (by norm_num))
  · have hm (n : ℕ) : m n = 0 := by
      have hno : n ∉ sharpBlock L N k := by
        intro hn
        obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hn
        exact huv (hl.trans hh.le)
      simp [m, hno]
    have hz : sharpResidual D m c = fun _ _ _ => 0 := by
      funext q a t
      simp only [sharpResidual, sharpPolynomial, hm, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
    change energy N Q R (sharpResidual D m c) ≤ _
    rw [hz]
    simp only [energy, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, Finset.sum_const_zero]
    positivity

end
end GoldbachResonantMajorArc

open Set MeasureTheory Filter
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

def sharpLog (N : ℕ) : ℝ := 1 + Real.log (N : ℝ)
def earlyCut (N : ℕ) : ℕ := ⌊(N : ℝ)^(999/1000 : ℝ)⌋₊
def modeCut (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/500 : ℝ)⌋₊
def cutoffConstant : ℝ := 32 + 4 * Real.exp (Real.pi ^ 2)

theorem arc_eq_abs_set (N Q q a : ℕ) :
    arc N Q q a = {t : ℝ | |t - (a : ℝ) / q| ≤ radius N Q q} :=
  Set.ext (fun _ => mem_arc_iff)

end
end GoldbachResonantMajorArc

open Set MeasureTheory Filter

namespace GoldbachResonantMajorArc

noncomputable section

def denominatorCells (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range (D.sup id + 1)).filter (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

theorem mem_denominatorCells {D : Finset ℕ} {q a : ℕ} :
    (q,a) ∈ denominatorCells D ↔ q ∈ D ∧ a ≤ q ∧ a.Coprime q := by
  simp only [denominatorCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hq, _⟩, ha, hc⟩
    exact ⟨hq,ha,hc⟩
  · rintro ⟨hq,ha,hc⟩
    exact ⟨⟨hq,ha.trans (Finset.le_sup (f := id) hq)⟩,ha,hc⟩

def denominatorRegion (N Q : ℕ) (R : Set ℝ) (D : Finset ℕ) : Set ℝ :=
  R ∩ ⋃ i ∈ denominatorCells D, arc N Q i.1 i.2

theorem measurable_denominatorRegion (N Q : ℕ) {R : Set ℝ} (hR : MeasurableSet R) (D : Finset ℕ) :
    MeasurableSet (denominatorRegion N Q R D) :=
  hR.inter ((denominatorCells D).measurableSet_biUnion (fun _ _ => measurableSet_Icc))

theorem denominatorRegion_inter_arc {N Q q a : ℕ} (hN : 2*Q^2 < N) {R : Set ℝ}
    {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 Q) (hq : q ∈ Finset.Icc 1 Q) (ha : a.Coprime q) :
    arc N Q q a ∩ denominatorRegion N Q R D =
      if q ∈ D ∧ a ≤ q then arc N Q q a ∩ R else ∅ := by
  classical
  by_cases hqa : q ∈ D ∧ a ≤ q
  · rw [ite_eq_left hqa]
    refine Set.Subset.antisymm (fun _ h => ⟨h.1,h.2.1⟩) ?_
    intro t ht
    refine ⟨ht.1,ht.2,Set.mem_iUnion.mpr ⟨(q,a),Set.mem_iUnion.mpr ⟨?_,ht.1⟩⟩⟩
    exact mem_denominatorCells.mpr ⟨hqa.1,hqa.2,ha⟩
  · rw [ite_eq_right hqa, Set.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht.2.2
    obtain ⟨hi, hit⟩ := Set.mem_iUnion.mp hi
    rcases i with ⟨r,b⟩
    obtain ⟨hrD,hb,hbc⟩ := mem_denominatorCells.mp hi
    have hne : (q,a) ≠ (r,b) := by
      rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hqa ⟨hrD,hb⟩
    have hr := hD hrD
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
    have hcross := different_reduced_cross_product hq0 ha hbc hne
    have hd := Conjectures.Goldbach.ArcDisjoint a b q r Q N t hq0 hr0
      (Finset.mem_Icc.mp hq).2 (Finset.mem_Icc.mp hr).2 hN hcross (mem_arc_iff.mp ht.1)
    exact (not_lt_of_ge (mem_arc_iff.mp hit)) hd

theorem denominatorRegion_energy {N Q : ℕ} (hN : 2*Q^2 < N) {R : Set ℝ} (hR : MeasurableSet R)
    {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 Q) (F : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a, Continuous (F q a)) :
    energy N Q (denominatorRegion N Q R D) F = ∫ t in (0 : ℝ)..1,
      ∑ q ∈ D, ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (arc N Q q a ∩ R).indicator (fun x => ‖F q a x‖^2) t := by
  classical
  rw [energy_eq_intervalIntegral (measurable_denominatorRegion N Q hR D) F hF]
  apply intervalIntegral.integral_congr
  intro t _
  let f (q : ℕ) : ℝ := ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
    (arc N Q q a ∩ denominatorRegion N Q R D).indicator (fun x => ‖F q a x‖^2) t
  change (∑ q ∈ Finset.Icc 1 Q, f q) = _
  refine (Finset.sum_subset (f := f) hD ?_).symm.trans ?_
  · intro q hq hn
    change (∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      (arc N Q q a ∩ denominatorRegion N Q R D).indicator (fun x => ‖F q a x‖^2) t) = 0
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨_,ac⟩ := Finset.mem_filter.mp ha
    rw [denominatorRegion_inter_arc hN hD hq ac, ite_eq_right (fun h => hn h.1),
      Set.indicator_empty]
  · refine Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun a ha => ?_))
    obtain ⟨ar,ac⟩ := Finset.mem_filter.mp ha
    rw [denominatorRegion_inter_arc hN hD (hD hq) ac,
      ite_eq_left ⟨hq,Nat.le_of_lt_succ (Finset.mem_range.mp ar)⟩]

end
end GoldbachResonantMajorArc

open Set MeasureTheory Filter
open scoped BigOperators

namespace GoldbachResonantMajorArc

noncomputable section

def regionPrimeEnergy (N : ℕ) (R : Set ℝ) : ℝ :=
  energy N (denominatorCap N) R
    (fun q a t => trigSum N primeLog t - poleModel N q a t)

def regionMangoldtEnergy (N : ℕ) (R : Set ℝ) : ℝ :=
  energy N (denominatorCap N) R
    (fun q a t => trigSum N ArithmeticFunction.vonMangoldt t - poleModel N q a t)

def regionShiftedWindowBudget (N : ℕ) (R : Set ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ Y : ℕ, (N : ℝ) ^ (999/1000 : ℝ) / 16 ≤ (Y : ℝ) → Y ≤ 4*N+4 →
    ∀ j : ℤ, j.natAbs ≤ modeCut N →
      shiftedWindowEnergy N (denominatorCap N) Y R w primeLog j ≤
        (N : ℝ) / (sharpLog N)^10

theorem region_prime_energy_of_shifted_bound {N : ℕ} (hN : 1 ≤ N)
    (hcap : 2 * denominatorCap N ^ 2 < N) (hJpow : 2 ≤ (N : ℝ) ^ (1/500 : ℝ))
    {R : Set ℝ} (hR : MeasurableSet R)
    {w : ℝ → ℝ} (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hf : ∀ t ∈ Set.Icc (1/8 : ℝ) (7/8), w t = 1) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hsmooth : regionShiftedWindowBudget N R w) :
    regionPrimeEnergy N R ≤ 256 * (N : ℝ) / (sharpLog N)^6 +
      (516 * cutoffConstant) * (N : ℝ)^(999/1000 : ℝ) * (sharpLog N)^4 := by
  let Q := denominatorCap N
  let J := modeCut N
  let E := earlyCut N
  let D := 4*N+4
  let ℓ := sharpLog N
  let X := (N : ℝ) ^ (999/1000 : ℝ)
  let K := 4 * ℓ
  let S := Finset.range (Nat.log 2 N + 1)
  let H (k : ℕ) := sharpResidual D (fun n => if n ∈ sharpBlock E N k then 1 else 0) primeLog
  let early := sharpResidual D (fun n => if n ≤ E then 1 else 0) primeLog
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : 1 ≤ X := Real.one_le_rpow hNr (by norm_num)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hNr (by norm_num : (0 : ℝ) ≤ 2/7))
  have hQn : Q ≤ N := floor_rpow_le_nat hN (by norm_num)
  have hEn : E ≤ N := floor_rpow_le_nat hN (by norm_num)
  have hDn : N ≤ D := by dsimp [D]; omega
  have hJ : 0 < J := (floor_cutoff_div_bound hN hJpow).1
  have hjX : (N : ℝ) / J ≤ 2 * X := (floor_cutoff_div_bound hN hJpow).2
  have hJn : J ≤ N := floor_rpow_le_nat hN (by norm_num)
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ, sharpLog]; linarith [Real.log_nonneg hNr]
  have hℓp : 0 < ℓ := by linarith
  have hB : 0 ≤ (N : ℝ) / ℓ^10 := by positivity
  have hC0 : 0 ≤ cutoffConstant := by unfold cutoffConstant; positivity
  have hlogq : 1 + Real.log (Q : ℝ) ≤ ℓ := by
    exact add_le_add_right (Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hQ1))
      (by exact_mod_cast hQn)) 1
  have hcost :
      2*K^2 + 4*(Real.exp (Real.pi^2) * (1 + Real.log Q)) ≤ cutoffConstant * ℓ^2 := by
    have he : ℓ ≤ ℓ^2 := by nlinarith [mul_nonneg (show 0 ≤ ℓ by positivity) (sub_nonneg.mpr hℓ)]
    have hl := mul_le_mul_of_nonneg_left (hlogq.trans he) (by positivity : 0 ≤ 4*Real.exp (Real.pi^2))
    dsimp only [K, cutoffConstant]
    linarith
  have hK (n : ℕ) (hn : n ≤ D) : |primeLog n| ≤ K := by
    by_cases hn' : n.Prime
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'.one_le
      rw [primeLog, ite_eq_left hn', abs_of_nonneg (Real.log_nonneg h1)]
      have hlog := Real.log_le_log (by linarith : (0 : ℝ) < n) (by exact_mod_cast hn : (n : ℝ) ≤ D)
      have hDlog := enlarged_log_bound hN
      change 1 + Real.log (D : ℝ) ≤ K at hDlog
      linarith
    · simp only [primeLog, ite_eq_right hn', abs_zero]
      positivity
  have hLowCoeff : 4 + 2*Real.log (J : ℝ) ≤ 4*ℓ := by
    have hJlog := Real.log_le_log (by exact_mod_cast hJ : (0 : ℝ) < J) (by exact_mod_cast hJn : (J : ℝ) ≤ N)
    dsimp [ℓ, sharpLog]
    linarith [Real.log_nonneg hNr]
  have hcard : (S.card : ℝ) ≤ 2*ℓ := by
    simpa only [S, Finset.card_range, Nat.cast_add, Nat.cast_one, ℓ, sharpLog] using binary_log_card_bound hN
  have hblock (k : ℕ) :
      energy N Q R (H k) ≤ 64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8 := by
    have hposBound : 0 ≤ 64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8 := by positivity
    by_cases hb : (sharpBlock E N k).Nonempty
    · obtain ⟨n, hn⟩ := hb
      have ⟨hYl, hYu⟩ := sharpScale_range hn
      have hYD : sharpScale k ≤ D := by exact_mod_cast hYu
      have hsh (j : ℤ) (hj : j.natAbs ≤ J) :=
        hsmooth (sharpScale k) hYl hYD j hj
      have h := block_residual_energy_le (L := E) (k := k) hcap hQ1 hR primeLog hK hs hf hw hJ hYD hB hsh
      have hY : (sharpScale k : ℝ) ≤ 8*(N : ℝ) := by linarith
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
      have htail : 2*(sharpScale k : ℝ)/J ≤ 32*X := by
        calc
          _ ≤ (2*(8*(N : ℝ)))/J :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) hJ0.le
          _ = 16*((N : ℝ)/J) := by ring
          _ ≤ _ := by linarith
      have hconst' : 0 ≤ 4 + 2*Real.log (J : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast hJ : (1 : ℝ) ≤ J)]
      have h₁ := mul_le_mul hcost htail (by positivity : 0 ≤ 2*(sharpScale k : ℝ)/J)
        (by positivity : 0 ≤ cutoffConstant*ℓ^2)
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hconst' hLowCoeff 2) hB
      have heq : (4*ℓ)^2 * ((N : ℝ)/ℓ^10) = 16*(N : ℝ)/ℓ^8 := by
        field_simp
        ring
      rw [heq] at h₂
      change energy N Q R (H k) ≤ _
      refine h.trans ?_
      exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_eq (by ring)
    · have hz (n : ℕ) : n ∉ sharpBlock E N k := fun hn => hb ⟨n, hn⟩
      have hf0 : H k = fun _ _ _ => 0 := by
        funext q a t
        simp [H, hz, sharpResidual, sharpPolynomial]
      simpa [hf0, energy] using hposBound
  have hblocks : energy N Q R (fun q a t => ∑ k ∈ S, H k q a t) ≤
      256*cutoffConstant*X*ℓ^4 + 128*(N : ℝ)/ℓ^6 := by
    refine (energy_sum_le S H (fun k _ q a => sharpResidual_continuous D _ primeLog q a)).trans ?_
    have hspos : 0 ≤ 64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8 := by positivity
    calc
      _ ≤ (S.card : ℝ) * ∑ _k ∈ S, (64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hblock k)) (by positivity)
      _ = (S.card : ℝ)^2 * (64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (2*ℓ)^2 * (64*cutoffConstant*X*ℓ^2 + 32*(N : ℝ)/ℓ^8) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2) hspos
      _ = _ := by field_simp; ring
  have hearly : energy N Q R early ≤ 2*cutoffConstant*X*ℓ^4 := by
    have hmass : (E : ℝ) + 1 ≤ 2*X := by
      have hf := Nat.floor_le (show 0 ≤ X by linarith)
      change (E : ℝ) ≤ X at hf
      linarith
    have hL2 : ℓ^2 ≤ ℓ^4 := pow_le_pow_right₀ hℓ (by decide)
    have h0 : 0 ≤ (E : ℝ) + 1 := by positivity
    refine (sharp_residual_energy_le hcap hR _ primeLog hK).trans ?_
    rw [early_coefficients_mass (hEn.trans hDn)]
    calc
      _ ≤ (cutoffConstant*ℓ^2)*(2*X) :=
        mul_le_mul hcost hmass h0 (by positivity)
      _ ≤ (cutoffConstant*ℓ^4)*(2*X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 hC0) (by positivity)
      _ = _ := by ring
  let all := sharpResidual D (fun n => if n ≤ N then 1 else 0) primeLog
  have hdecomp : all = fun q a t => early q a t + ∑ k ∈ S, H k q a t := by
    funext q a t
    exact sharpResidual_block_decomposition E hEn primeLog q a t
  have hmatch : all = fun q a t => trigSum N primeLog t - poleModel N q a t := by
    funext q a t
    have hzero (n : ℕ) (hn : n > N) : (if n ≤ N then (1 : ℂ) else 0) = 0 :=
      ite_eq_right (not_le_of_gt hn)
    refine (sharpResidual_cut_degree hDn hzero primeLog q a t).trans ?_
    refine (sharpResidual_congr (fun n hn => ite_eq_left hn) primeLog q a t).trans ?_
    exact sharpResidual_eq_trigSum N primeLog q a t
  have hprime : regionPrimeEnergy N R = energy N Q R all := by rw [hmatch]; rfl
  rw [hprime, hdecomp]
  refine (energy_add_le hR (sharpResidual_continuous D _ primeLog)
    (fun q a => continuous_finsetSum S (fun k _ => sharpResidual_continuous D _ primeLog q a))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hearly (by norm_num))
    (mul_le_mul_of_nonneg_left hblocks (by norm_num))).trans_eq (by
      change _ = 256 * (N : ℝ) / ℓ^6 + (516 * cutoffConstant) * X * ℓ^4
      ring)

theorem region_mangoldt_energy_eventual {w : ℝ → ℝ}
    (hs : Function.support w ⊆ Set.Ioo 0 1)
    (hf : ∀ t ∈ Set.Icc (1/8 : ℝ) (7/8), w t = 1) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ R : Set ℝ, MeasurableSet R → regionShiftedWindowBudget N R w →
      regionMangoldtEnergy N R ≤ (N : ℝ)/(C*(sharpLog N)^2) := by
  obtain ⟨M, hM⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B := 1032*cutoffConstant + 8*M^2
  have hB : 0 ≤ B := by dsimp [B, cutoffConstant]; positivity
  have hJevent := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), cutoff_square_eventually, hJevent,
    sharp_log_power_budget 512 B C (by norm_num) hB hC] with N hN hcap hJ hbudget
  intro R hR hshift
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hNnat : 0 < N := zero_lt_one.trans_le hN
  have hprime := region_prime_energy_of_shifted_bound hN hcap hJ hR hs hf hw hshift
  have htrans : regionMangoldtEnergy N R ≤ 2*regionPrimeEnergy N R +
      (8 * (denominatorCap N : ℝ)^2 / N) *
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))^2 :=
    primePower_transfer (Q := denominatorCap N) hNnat hR _ (poleModel_continuous N)
  have hm : 0 ≤ Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have hsq : (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))^2 ≤ M^2 * N := by
    have h := pow_le_pow_left₀ hm (hM (N : ℝ)) 2
    rwa [mul_pow, Real.sq_sqrt hNpos.le] at h
  have hQ : (denominatorCap N : ℝ) ≤ (N : ℝ) ^ (2/7 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hQs : (denominatorCap N : ℝ)^2 ≤ (N : ℝ)^(999/1000 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hQ 2).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hℓ : 1 ≤ sharpLog N := by unfold sharpLog; linarith [Real.log_nonneg hNr]
  have hℓ4 : 1 ≤ sharpLog N ^ 4 := one_le_pow₀ hℓ
  have hpowers :
      (8 * (denominatorCap N : ℝ)^2 / N) *
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))^2 ≤
      8*M^2 * (N : ℝ)^(999/1000 : ℝ) * (sharpLog N)^4 := by
    calc
      _ ≤ (8 * (denominatorCap N : ℝ)^2 / N) * (M^2*N) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8*M^2*(denominatorCap N : ℝ)^2 := by field_simp
      _ ≤ 8*M^2*(N : ℝ)^(999/1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hQs (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hℓ4
  refine (htrans.trans (add_le_add (mul_le_mul_of_nonneg_left hprime (by norm_num)) hpowers)).trans ?_
  convert hbudget using 1
  · dsimp only [B, sharpLog]
    ring
  · rfl

end
end GoldbachResonantMajorArc

open Filter Set MeasureTheory

namespace GoldbachResonantMajorArc

noncomputable section

def smallOddDenominators (N M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (denominatorCap N)).filter
    (fun q => q / 2^(q.factorization 2) ≤ (Nat.log 2 (N+2))^M)

def smallOddRegion (N M : ℕ) : Set ℝ :=
  denominatorRegion N (denominatorCap N) (resonance N) (smallOddDenominators N M)

theorem measurable_smallOddRegion (N M : ℕ) : MeasurableSet (smallOddRegion N M) :=
  measurable_denominatorRegion N _ (measurable_resonance N) _

theorem frozen_small_odd_of_smooth_region
    (hSm : ∃ w : ℝ → ℝ,
      Function.support w ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (1/8 : ℝ) (7/8), w t = 1) ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, regionShiftedWindowBudget N (smallOddRegion N M) w) :
  ∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ));       have x6 : ℕ := ⌊(↑x3 : ℝ) ^ (2 / 7 : ℝ)⌋₊;       have x7 : Set ℝ := {x7 : ℝ | (1 / 2 : ℝ) < (∑ x8 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / (↑x5 : ℝ)};       have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);       ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x6 with x10 / (2 : ℕ) ^ (x10.factorization : ℕ → ℕ) (2 : ℕ) ≤ Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ x1, ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x6 : ℝ) / ((↑x10 : ℝ) * (↑x3 : ℝ))} ∩ x7).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ)) x12 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (1 : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ))‖ ^ (2 : ℕ)) x9 ≤ (↑x3 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x3 : ℝ)) ^ (2 : ℕ)) := by
  intro M
  obtain ⟨w,hs,hf,hBounds,hSmooth⟩ := hSm
  have hc := region_mangoldt_energy_eventual hs hf hBounds (C := 3200000) (by norm_num)
  have hevent : ∀ᶠ N : ℕ in atTop,
      2 * denominatorCap N ^ 2 < N ∧
      regionMangoldtEnergy N (smallOddRegion N M) ≤ (N : ℝ)/(3200000*(sharpLog N)^2) := by
    filter_upwards [cutoff_square_eventually, hSmooth M, hc] with N hcap hN hTransfer
    exact ⟨hcap, hTransfer _ (measurable_smallOddRegion N M) hN⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hevent
  refine ⟨X,?_⟩
  intro N hN
  obtain ⟨hcap,hSharp⟩ := hX N hN
  have hsub : smallOddDenominators N M ⊆ Finset.Icc 1 (denominatorCap N) := Finset.filter_subset _ _
  have hcont (q a : ℕ) : Continuous
      (fun t => trigSum N ArithmeticFunction.vonMangoldt t - poleModel N q a t) :=
    (trigSum_continuous N _).sub (poleModel_continuous N q a)
  unfold regionMangoldtEnergy smallOddRegion at hSharp
  rw [denominatorRegion_energy hcap (measurable_resonance N) hsub _ hcont] at hSharp
  simpa only [smallOddDenominators, arc_eq_abs_set, radius, denominatorCap, resonance,
    packetLength, trigSum, poleModel, sharpLog, one_mul, Complex.ofReal_one] using hSharp

end
end GoldbachResonantMajorArc

open GoldbachResonantMajorArc Filter Set MeasureTheory

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Task0895ab97f10e62c9db23a046 :
  have x1 : ℕ → ℕ → ℕ → ℤ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun (x1 x2 x3 : ℕ) (x4 : ℤ) (x5 x6 : ℕ → ℝ) =>   have x7 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ));   have x8 : ℕ := ⌊(↑x1 : ℝ) ^ (2 / 7 : ℝ)⌋₊;   have x9 : (ℕ → ℂ) → ℝ → ℂ := fun (x9 : ℕ → ℂ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)), x9 x11 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I);   ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x11 ∈ Finset.Icc (1 : ℕ) x8 with x11 / (2 : ℕ) ^ (x11.factorization : ℕ → ℕ) (2 : ℕ) ≤ Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ x2, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, ({x13 : ℝ | |x13 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑x8 : ℝ) / ((↑x11 : ℝ) * (↑x1 : ℝ))} ∩ {x13 : ℝ | (1 / 2 : ℝ) < (∑ x14 ∈ Finset.range x7, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x14 + (1 : ℕ)) * x13)) / (↑x7 : ℝ)}).indicator (fun (x13 : ℝ) => ‖x9 (fun (x14 : ℕ) => (↑(x5 x14 * x6 x14) : ℂ)) (x13 + (↑x4 : ℝ) / (↑x3 : ℝ)) - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℂ) / (↑x11.totient : ℂ) * x9 (fun (x14 : ℕ) => (↑(x5 x14) : ℂ)) (x13 - (↑x12 : ℝ) / (↑x11 : ℝ) + (↑x4 : ℝ) / (↑x3 : ℝ))‖ ^ (2 : ℕ)) x10; ∀ (x2 : ℝ → ℝ), Function.support x2 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) → (∀ x4 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), x2 x4 = (1 : ℝ)) → (∀ (x5 : ℝ), (0 : ℝ) ≤ x2 x5 ∧ x2 x5 ≤ (1 : ℝ)) → ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∀ (x8 : ℕ), ∃ (x9 : ℕ), ∀ x10 ≥ x9, (∀ (x12 : ℕ), (↑x10 : ℝ) ^ (999 / 1000 : ℝ) / (16 : ℝ) ≤ (↑x12 : ℝ) → x12 ≤ (4 : ℕ) * x10 + (4 : ℕ) → ∀ (x15 : ℤ), x15.natAbs ≤ ⌊(↑x10 : ℝ) ^ (1 / 500 : ℝ)⌋₊ → (x1 x10 x8 x12 x15 (fun (x17 : ℕ) => x2 ((↑x17 : ℝ) / (↑x12 : ℝ))) fun (x17 : ℕ) => if Nat.Prime x17 then Real.log (↑x17 : ℝ) else (0 : ℝ)) ≤ (↑x10 : ℝ) / ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (10 : ℕ)) → x1 x10 x8 x10 (0 : ℤ) (fun (x13 : ℕ) => (1 : ℝ)) (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) ≤ (↑x10 : ℝ) / (x6 * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ)) := by
  intro E w hs hflat hBounds C hC M
  have hc := region_mangoldt_energy_eventual hs hflat hBounds hC
  have hevt : ∀ᶠ N : ℕ in atTop, 2 * denominatorCap N^2 < N ∧
      (regionShiftedWindowBudget N (smallOddRegion N M) w →
        regionMangoldtEnergy N (smallOddRegion N M) ≤ (N : ℝ)/(C*(sharpLog N)^2)) := by
    filter_upwards [cutoff_square_eventually, hc] with N hcap hh
    exact ⟨hcap,hh _ (measurable_smallOddRegion N M)⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hevt
  refine ⟨X,?_⟩
  intro N hN hSm
  obtain ⟨hcap,hTransfer⟩ := hX N hN
  have hsub : smallOddDenominators N M ⊆ Finset.Icc 1 (denominatorCap N) := Finset.filter_subset _ _
  have shift : regionShiftedWindowBudget N (smallOddRegion N M) w := by
    intro Y hYlo hYup j hj
    have hcont (q a : ℕ) : Continuous
        (fun t => sharpResidual Y (sharpWindow w Y) primeLog q a (t + (j : ℝ)/Y)) :=
      (sharpResidual_continuous Y _ _ _ _).comp (continuous_id.add continuous_const)
    unfold shiftedWindowEnergy smallOddRegion
    rw [denominatorRegion_energy (Q := denominatorCap N) hcap (measurable_resonance N) hsub _ hcont]
    simpa only [E, smallOddDenominators, arc_eq_abs_set, radius, denominatorCap, resonance, packetLength, primeLog,
      sharpResidual, sharpPolynomial, poleCoefficient, sharpWindow, sharpPhase,
      Complex.ofReal_mul, add_sub_right_comm, sharpLog] using hSm Y hYlo hYup j hj
  have hSharp := hTransfer shift
  have hcont (q a : ℕ) : Continuous
      (fun t => trigSum N ArithmeticFunction.vonMangoldt t - poleModel N q a t) :=
    (trigSum_continuous N _).sub (poleModel_continuous N q a)
  unfold regionMangoldtEnergy smallOddRegion at hSharp
  rw [denominatorRegion_energy (Q := denominatorCap N) hcap (measurable_resonance N) hsub _ hcont] at hSharp
  simpa only [E, smallOddDenominators, arc_eq_abs_set, radius, denominatorCap, resonance,
    packetLength, trigSum, poleModel, sharpLog, Int.cast_zero, zero_div, add_zero, one_mul,
    Complex.ofReal_one] using hSharp

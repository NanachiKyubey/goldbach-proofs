import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve3GapAuxModel
import Goldbach.DoubleSieve3SignsClassesD

/-! Uniform class estimates from bounded variation along each largest-prime fibre. -/

namespace Goldbach.DS5Mean

open Finset DS5Plan Ds3Signs
open SieveRangeMean (phi_eq_one_iff)

noncomputable section

def cofactors (X z : ℕ) : Finset ℕ :=
  (Icc 1 (Y X / z)).filter fun u => srPhi z u = 1

def primeFibreLo (z lo u : ℕ) : ℕ :=
  max (lo / u) (max (z - 1) (topPrime u - 1))

def primeFibre (z lo hi u : ℕ) : Finset ℕ :=
  (Ioc (primeFibreLo z lo u) (hi / u)).filter Nat.Prime

lemma mem_primeFibre {z lo hi u q : ℕ} (hu : 0 < u) :
    q ∈ primeFibre z lo hi u ↔
      q.Prime ∧ u * q ∈ Ioc lo hi ∧ z ≤ q ∧ topPrime u ≤ q := by
  simp only [primeFibre, primeFibreLo, mem_filter, mem_Ioc, max_lt_iff,
    Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu, Nat.mul_comm q u]
  constructor
  · rintro ⟨⟨⟨hlo, hz, hl⟩, hhi⟩, hp⟩
    have hq := hp.pos
    exact ⟨hp, ⟨hlo, hhi⟩, by omega, by omega⟩
  · rintro ⟨hp, ⟨hlo, hhi⟩, hz, hl⟩
    have hq := hp.pos
    exact ⟨⟨⟨hlo, by omega, by omega⟩, hhi⟩, hp⟩

/-- Regroup the twisted weight by the cofactor after removing one largest prime. -/
lemma twist_by_largest {W : DSWeight} {X lo hi z : ℕ} (hz : 0 < z) (hhi : hi ≤ Y X)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hsupport : ∀ j, W X j ≠ 0 → 1 < j ∧ srPhi z j = 1) :
    (∑ j ∈ Ioc lo hi, dsWC W X j * χ (j : ZMod d)) =
      ∑ u ∈ cofactors X z, ∑ q ∈ primeFibre z lo hi u,
        dsWC W X (u * q) * χ (↑(u * q) : ZMod d) := by
  have hrestrict : (∑ j ∈ Ioc lo hi, dsWC W X j * χ (j : ZMod d)) =
      ∑ j ∈ (Ioc lo hi).filter (fun j => 1 < j ∧ srPhi z j = 1),
        dsWC W X j * χ (j : ZMod d) := by
    refine (sum_subset (filter_subset _ _) (fun j hj hn => ?_)).symm
    have hz : W X j = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj, hsupport j h⟩)
    simp [dsWC, hz]
  rw [hrestrict, sum_sigma']
  have hfactor {j : ℕ} (hj : 1 < j) : topPrime j ∈ j.primeFactors := by
    exact topPrime_mem (Nat.nonempty_primeFactors.mpr (by omega))
  refine sum_nbij' (fun j => (⟨j / topPrime j, topPrime j⟩ : Σ _ : ℕ, ℕ))
    (fun b => b.1 * b.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hi, hj1, hrough⟩ := mem_filter.mp hj
    have hq := hfactor hj1
    have hqj := Nat.dvd_of_mem_primeFactors hq
    have hqz := (phi_eq_one_iff.mp hrough).2 _ hq
    have he := Nat.div_mul_cancel hqj
    have hu := phi_of_dvd' (Nat.div_dvd_of_dvd hqj) hrough
    have hu₀ := (phi_eq_one_iff.mp hu).1
    have hlarge : topPrime (j / topPrime j) ≤ topPrime j := by
      apply Finset.sup_le
      intro r hr
      exact le_topPrime (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqj)
        (phi_eq_one_iff.mp hrough).1.ne' hr)
    have hsize : j / topPrime j ≤ Y X / z := by
      apply (Nat.le_div_iff_mul_le hz).mpr
      calc
        _ ≤ j / topPrime j * topPrime j := Nat.mul_le_mul_left _ hqz
        _ = j := he
        _ ≤ Y X := (mem_Ioc.mp hi).2.trans hhi
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀, hsize⟩, hu⟩,
      (mem_primeFibre hu₀).mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hqz, hlarge⟩⟩
    simpa only [he] using hi
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hrough := (mem_filter.mp hu).2
    obtain ⟨hp, hi, hz, _⟩ := (mem_primeFibre (phi_eq_one_iff.mp hrough).1).mp hq
    exact mem_filter.mpr ⟨hi, by have := hp.two_le; have := (phi_eq_one_iff.mp hrough).1; nlinarith,
      phi_mul_prime' hrough hp hz⟩
  · intro j hj
    exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).2.1))
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
    obtain ⟨hp, _, _, hlarge⟩ := (mem_primeFibre hu₀).mp hq
    rw [topPrime_mul_prime hu₀ hp hlarge, Nat.mul_div_cancel _ hp.pos]
  · intro j hj
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).2.1))]

/-- The class error is controlled by the nonprincipal twists. -/
lemma class_error_of_twists {W : DSWeight} {X lo hi d b : ℕ} [NeZero d] {E : ℝ}
    (hE : 0 ≤ E)
    (hunit : ∀ j, W X j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ Ioc lo hi, dsWC W X j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (dsWC W X) lo hi d b -
        (dsMassIv W X lo hi : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ Ioc lo hi, dsWC W X j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) =
        (d.totient : ℂ) * classSum (dsWC W X) lo hi d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (Ioc lo hi).filter (fun j => j ≡ b [MOD d]),
        dsWC W X j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (dsWC W X j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) *
            dsWC W X j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (dsMassIv W X lo hi : ℂ) := by
      unfold S dsMassIv
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : W X j = 0
      · simp [dsWC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((dsMassIv W X lo hi : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (dsWC W X) lo hi d b -
        (dsMassIv W X lo hi : ℂ) * dens d b) =
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ := by
      rw [mul_sub, ← hclass, ← hTone, ← sum_erase_add univ T (mem_univ 1), add_sub_cancel_right]
    have hcard : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hnorm : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ‖ ≤ (d.totient : ℝ) * E := by
      calc
        _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), E := by
          apply (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
          change ‖χ ((b : ZMod d)⁻¹) * S χ‖ ≤ E
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (htwist χ (mem_erase.mp hχ).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          rw [← hcard]
          exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    rw [← herr, norm_mul, Complex.norm_natCast] at hnorm
    exact le_of_mul_le_mul_left hnorm hφ
  · rw [dens, if_neg hb, mul_zero, sub_zero, classSum]
    have hz : (∑ j ∈ (Ioc lo hi).filter (fun j => j ≡ b [MOD d]),
        dsWC W X j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : W X j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [dsWC, hj₀]
    rwa [hz, norm_zero]


/-- Prime sums over an interval below `2X / u`, from the GRH prefix bound. -/
lemma norm_prime_interval {X u d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hu : 0 < u) {lo hi : ℕ} (hhi : hi ≤ Y X / u) :
    ‖∑ q ∈ (Ioc lo hi).filter Nat.Prime, χ (q : ZMod d)‖ ≤
      2 * C * Real.sqrt ((Y X : ℝ) / u) * L X ^ 3 := by
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hpref (y : ℕ) (hy : y ≤ Y X / u) :
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt ((Y X : ℝ) / u) * L X ^ 3 := by
    rcases Nat.eq_zero_or_pos y with rfl | hy₀
    · simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), filter_empty, sum_empty, norm_zero]
      positivity
    · have hyY : y ≤ Y X := hy.trans (Nat.div_le_self _ _)
      have hmul : y * u ≤ Y X := (Nat.le_div_iff_mul_le hu).mp hy
      have hy' : (y : ℝ) ≤ (Y X : ℝ) / (u : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr (by exact_mod_cast hmul)
      exact (hprefix y hy₀ hyY).trans (by gcongr)
  by_cases hlo : lo ≤ hi
  · rw [prime_interval_sub_prefix χ hlo]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hpref hi hhi) (hpref lo (hlo.trans hhi))).trans_eq (by ring))
  · have hempty : Ioc lo hi = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      exact hlo ((mem_Ioc.mp hn).1.le.trans (mem_Ioc.mp hn).2)
    rw [hempty, filter_empty, sum_empty, norm_zero]
    positivity

/-- A bounded signed extension from the primes on each largest-prime fibre. The extension
may use the continuous marked score at composite inputs of the varying coordinate. -/
def FibreRegular (W : DSWeight) (t : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ sr2Eventually fun X =>
    ∀ lo hi u : ℕ, hi ≤ Y X → u ∈ cofactors X (sr2Z (Y X) t) →
      let lo' := primeFibreLo (sr2Z (Y X) t) lo u
      let hi' := hi / u
      lo' ≤ hi' → ∃ f : ℕ → ℝ,
        (∀ q ∈ primeFibre (sr2Z (Y X) t) lo hi u, f q = W X (u * q)) ∧
        |f hi'| + ∑ q ∈ Ico lo' hi', |f (q + 1) - f q| ≤ B * L X

private theorem weighted_fibre_bound {W : DSWeight} {X lo hi z u d : ℕ} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hu : 0 < u) (hhi : hi ≤ Y X) (χ : DirichletCharacter ℂ d)
    (hpre : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hreg : primeFibreLo z lo u ≤ hi / u → ∃ f : ℕ → ℝ,
      (∀ q ∈ primeFibre z lo hi u, f q = W X (u * q)) ∧
      |f (hi / u)| + ∑ q ∈ Ico (primeFibreLo z lo u) (hi / u), |f (q + 1) - f q| ≤ B * L X) :
    ‖∑ q ∈ primeFibre z lo hi u, dsWC W X (u * q) * χ (↑(u * q) : ZMod d)‖ ≤
      2 * C * B * L X ^ 4 * Real.sqrt ((Y X : ℝ) / u) := by
  let a := primeFibreLo z lo u
  let b := hi / u
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  by_cases hab : a ≤ b
  · obtain ⟨f, hf, hvar⟩ := hreg hab
    let A (q : ℕ) := if q.Prime then χ (q : ZMod d) else 0
    have hprefix (y : ℕ) (_ : a ≤ y) (hy : y ≤ b) :
        ‖∑ q ∈ Ioc a y, A q‖ ≤ 2 * C * Real.sqrt ((Y X : ℝ) / u) * L X ^ 3 := by
      change ‖∑ q ∈ Ioc a y, (if q.Prime then χ (q : ZMod d) else 0)‖ ≤ _
      rw [← sum_filter]
      exact norm_prime_interval hC χ hpre hu (hy.trans (Nat.div_le_div_right hhi))
    have heq : (∑ q ∈ primeFibre z lo hi u, dsWC W X (u * q) * χ (↑(u * q) : ZMod d)) =
        χ (u : ZMod d) * ∑ q ∈ Ioc a b, A q * (f q : ℂ) := by
      have hsum : (∑ q ∈ Ioc a b, A q * (f q : ℂ)) =
          ∑ q ∈ primeFibre z lo hi u, χ (q : ZMod d) * (f q : ℂ) := by
        rw [primeFibre, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        simp only [A]
        split_ifs <;> simp
      rw [hsum, mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [Nat.cast_mul, map_mul, hf q hq, dsWC]
      ring
    have hb := DoubleSieve3Gap.abel_bound A f hab hprefix
    rw [heq, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb.trans ?_)
    calc _ ≤ (2 * C * Real.sqrt ((Y X : ℝ) / u) * L X ^ 3) * (B * L X) :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = _ := by ring
  · have he : Ioc a b = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hab)
    change ‖∑ q ∈ (Ioc a b).filter Nat.Prime, _‖ ≤ _
    rw [he, filter_empty, sum_empty, norm_zero]
    positivity

theorem primeSide_nu (p : Params) : srNu p.primeSide = 1 / 30 := by
  norm_num [srNu, Params.primeSide]

private theorem cutoff_lt_rough {X : ℕ} (hX : 1 < X) {t : ℝ} (ht : 1 / 30 < t) (p : Params) :
    srR₀ X p.primeSide < sr2Z (Y X) t := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hXY : x X ≤ x (Y X) := by unfold x Y; exact_mod_cast (by omega : X ≤ 2 * X)
  apply (Nat.cast_lt (α := ℝ)).mp
  calc (srR₀ X p.primeSide : ℝ) ≤ x X ^ (1 / 30 : ℝ) := by
          simpa [primeSide_nu] using SieveRangeGap.cutoff_cast_le X p.primeSide
    _ < x X ^ t := Real.rpow_lt_rpow_of_exponent_lt hx ht
    _ ≤ x (Y X) ^ t := Real.rpow_le_rpow (Nat.cast_nonneg X) hXY (by linarith)
    _ ≤ (sr2Z (Y X) t : ℝ) := Nat.le_ceil _

/-- Largest-prime reindexing and character orthogonality give the class error once the
signed coefficients on each fibre have bounded variation. -/
theorem classEstimate_of_fibre {W : DSWeight} {t : ℝ} (ht : 1 / 30 < t)
    (hsupport : ∀ X j, W X j ≠ 0 → 1 < j ∧ srPhi (sr2Z (Y X) t) j = 1)
    (hregular : FibreRegular W t) : classEstimate W t := by
  intro H p ε hε
  obtain ⟨B, hB, X₀, hX₀, hreg⟩ := hregular
  obtain ⟨C, hC, hpre⟩ := sr_prime_character_of H
  obtain ⟨X₁, _, hlog⟩ := ps_log_budget_of (8 * C * B) ε 4 hε
  refine ⟨max X₀ X₁, hX₀.trans (le_max_left ..), ?_⟩
  intro X hX d b lo hi hd hd' _ hhi
  have hX₃ : 3 ≤ X := hX₀.trans ((le_max_left ..).trans hX)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hdX := hd'.trans (SieveRangeGap.cutoff_le_X (by omega) p.primeSide)
  let z := sr2Z (Y X) t
  have hdz : d < z := hd'.trans_lt (cutoff_lt_rough (by omega) ht p)
  have hz : 0 < z := by omega
  have hinj (j : ℕ) (hj : W X j ≠ 0) : j.Coprime d := by
    obtain ⟨hj₀, hfac⟩ := phi_eq_one_iff.mp (hsupport X j hj).2
    apply (Nat.disjoint_primeFactors hj₀.ne' (by omega : d ≠ 0)).mp
    exact disjoint_left.mpr fun q hq hqd =>
      (not_le_of_gt (hdz.trans_le (hfac q hq))) (Nat.le_of_mem_primeFactors hqd)
  let V := Y X / z
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hzt : x X ^ t ≤ (z : ℝ) := by
    have hXY : x X ≤ x (Y X) := by
      change (X : ℝ) ≤ (Y X : ℝ)
      exact_mod_cast (by unfold Y; omega : X ≤ Y X)
    exact (Real.rpow_le_rpow hx.le hXY (by linarith)).trans (Nat.le_ceil _)
  have hV : (V : ℝ) ≤ (Y X : ℝ) / x X ^ t := by
    have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz
    exact ((le_div_iff₀ hzR).mpr (by exact_mod_cast Nat.div_mul_le_self (Y X) z)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx _) hzt)
  have hroots : Real.sqrt (Y X : ℝ) * Real.sqrt (V : ℝ) ≤ 2 * x X ^ (1 - t / 2) := by
    calc _ ≤ Real.sqrt (Y X : ℝ) * Real.sqrt ((Y X : ℝ) / x X ^ t) := by gcongr
      _ = _ := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), ← mul_div_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _),
          hY, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, mul_div_assoc]
        congr 1
        calc x X / x X ^ (t * (1 / 2)) = x X ^ (1 : ℝ) / x X ^ (t * (1 / 2)) := by rw [Real.rpow_one]
          _ = x X ^ (1 - t / 2) := by rw [← Real.rpow_sub hx]; congr 1; ring
  let E := (8 * C * B) * L X ^ 4 * x X ^ (1 - t / 2)
  have inst : NeZero d := ⟨by omega⟩
  have hclass := class_error_of_twists (W := W) (b := b) (lo := lo) (hi := hi)
    (E := E) (by dsimp [E]; positivity) hinj (fun χ hχ => by
      rw [twist_by_largest hz hhi χ (hsupport X)]
      calc _ ≤ ∑ u ∈ cofactors X z, 2 * C * B * L X ^ 4 * Real.sqrt ((Y X : ℝ) / u) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
            exact weighted_fibre_bound hB.le hC.le (mem_Icc.mp (mem_filter.mp hu).1).1 hhi χ
              (hpre X hX₃ d hdX χ hχ) (hreg X ((le_max_left ..).trans hX) lo hi u hhi hu)
        _ = (2 * C * B * L X ^ 4 * Real.sqrt (Y X : ℝ)) *
              ∑ u ∈ cofactors X z, (Real.sqrt (u : ℝ))⁻¹ := by
            rw [mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
            ring
        _ ≤ (2 * C * B * L X ^ 4 * Real.sqrt (Y X : ℝ)) * (2 * Real.sqrt (V : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
              (recip_sqrt_sum_le V)
        _ = (4 * C * B * L X ^ 4) * (Real.sqrt (Y X : ℝ) * Real.sqrt (V : ℝ)) := by ring
        _ ≤ (4 * C * B * L X ^ 4) * (2 * x X ^ (1 - t / 2)) := by gcongr
        _ = E := by dsimp [E]; ring)
  have hbudget := hlog X ((le_max_right ..).trans hX)
  rw [abs_of_pos (show 0 < 8 * C * B by positivity)] at hbudget
  calc _ ≤ E := hclass
    _ ≤ x X ^ ε * x X ^ (1 - t / 2) := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem weight_rough (g : Layout) (τ : Table) (I : ℕ → Finset ℕ) (X j : ℕ) :
    weight g τ I X j ≠ 0 → 1 < j ∧ srPhi (sr2Z (Y X) g.cutoff) j = 1 := by
  unfold weight supportedScore
  split_ifs with _ h <;> simp_all

theorem augmented_rough (Qp : Table) (X j : ℕ) :
    augmented Qp X j ≠ 0 → 1 < j ∧ srPhi (sr2Z (Y X) leftLayout.cutoff) j = 1 := by
  intro h
  by_cases hQ : weight leftLayout Qp leftExtended X j = 0
  · have hc : properCover X j ≠ 0 := by simpa [augmented, hQ] using h
    unfold properCover at hc
    split_ifs at hc with hg
    · exact ⟨hg.2.1, hg.2.2.2⟩
    · exact (hc rfl).elim
  · exact weight_rough _ _ _ _ _ hQ

end

end Goldbach.DS5Mean

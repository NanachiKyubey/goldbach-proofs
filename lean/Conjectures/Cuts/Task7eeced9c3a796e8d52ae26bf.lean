import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

namespace Conjectures.Cuts.Task7eeced9c3a796e8d52ae26bf_aux

open Finset Filter MeasureTheory Complex
open GoldbachSmoothWindow GoldbachPrincipalSeries
open GoldbachPolynomialMinor205 (series wave scale)
open GoldbachMovingWindows (primeLog primeLog_energy)
open GoldbachWeightedException
  (cutoff chosen_cutoff_bounds primeWeight primeSeries integrand
   majorCoefficient minorCoefficient primeSeries_eq_block major_eq_indicator)
open GoldbachWeightedMajorResidual
  (signedModelCoefficient shortNearArcCorrection continuous_shortNearArcCorrection
   short_near_model_remainder_log_saving signed_coefficient_error_le_eventually)
open GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology ComplexConjugate Classical

noncomputable section

/-! ### Part 1: Elementary quadratic congruence count `6 r^2 + 4 ≡ 0 (mod q)` -/

private def quadResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => q ∣ 6 * r ^ 2 + 4)

private lemma nat_pow_two_ge_succ (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private lemma quadResidues_prime_pow_le {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (quadResidues (p ^ e)).card ≤ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he1 : e = 1
    · subst he1
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    · by_cases he2 : e = 2
      · subst he2
        have : quadResidues (2 ^ 2) ⊆ {0, 2} := by
          intro r hr
          simp only [quadResidues, Finset.mem_filter, Finset.mem_range] at hr
          rcases hr with ⟨hrlt, hrdvd⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          interval_cases r <;> simp_all
        exact (Finset.card_le_card this).trans (by decide)
      · have h3 : 3 ≤ e := by omega
        have h8 : 8 ∣ 2 ^ e := by
          have := Nat.pow_dvd_pow 2 h3
          simpa using this
        have hempty : quadResidues (2 ^ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have hd : 8 ∣ 6 * r ^ 2 + 4 := h8.trans (Finset.mem_filter.mp hr).2
          have hdiv := Nat.div_add_mod r 2
          rcases Nat.mod_two_eq_zero_or_one r with hmod2 | hmod2
          · have h1 : 6 * r ^ 2 + 4 = 8 * (3 * (r / 2) ^ 2) + 4 := by nlinarith
            rw [h1] at hd; omega
          · have h1 : 6 * r ^ 2 + 4 = 8 * (3 * (r / 2) ^ 2 + 3 * (r / 2) + 1) + 2 := by nlinarith
            rw [h1] at hd; omega
        simp [hempty]
  · by_cases hp3 : p = 3
    · subst hp3
      have h3 : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
      have hempty : quadResidues (3 ^ e) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hd : 3 ∣ 6 * r ^ 2 + 4 := h3.trans (Finset.mem_filter.mp hr).2
        omega
      simp [hempty]
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_contra h
        have : p = 4 := by omega
        subst this
        exact absurd hp (by decide)
      by_cases hne : (quadResidues (p ^ e)).Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        have hr₀_lt : r₀ < p ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr₀).1
        have hr₀_dvd : p ^ e ∣ 6 * r₀ ^ 2 + 4 := (Finset.mem_filter.mp hr₀).2
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hsub : quadResidues (p ^ e) ⊆ {r₀, p ^ e - r₀} := by
          intro r hr
          have hr_lt : r < p ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          have hr_dvd : p ^ e ∣ 6 * r ^ 2 + 4 := (Finset.mem_filter.mp hr).2
          have hp_not_dvd_6 : ¬ p ∣ 6 := by
            intro h
            have hle := Nat.le_of_dvd (by decide) h
            have h56 : p = 5 ∨ p = 6 := by omega
            rcases h56 with rfl | rfl
            · exact absurd h (by decide)
            · exact absurd hp (by decide)
          have hcop6 : (p ^ e).Coprime 6 := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_6).pow_left e
          have hpair : ∀ a b : ℕ, a ≤ b → a < p ^ e → b < p ^ e →
              p ^ e ∣ 6 * a ^ 2 + 4 → p ^ e ∣ 6 * b ^ 2 + 4 → b = a ∨ a + b = p ^ e := by
            intro a b hab ha hb hda hdb
            have hsub_dvd : p ^ e ∣ (6 * b ^ 2 + 4) - (6 * a ^ 2 + 4) :=
              Nat.dvd_sub hdb hda
            have hdiff : (6 * b ^ 2 + 4) - (6 * a ^ 2 + 4) = 6 * ((b - a) * (b + a)) := by
              have hsq : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
                zify [hab, Nat.pow_le_pow_left hab 2]
                ring
              omega
            rw [hdiff] at hsub_dvd
            have hprod : p ^ e ∣ (b - a) * (b + a) := hcop6.dvd_of_dvd_mul_left hsub_dvd
            have hnotboth : ¬ (p ∣ (b - a) ∧ p ∣ (b + a)) := by
              rintro ⟨h1, h2⟩
              have hsum : p ∣ (b - a) + (b + a) := dvd_add h1 h2
              have h2b : (b - a) + (b + a) = 2 * b := by omega
              rw [h2b] at hsum
              have hpb : p ∣ b := (hp.dvd_mul.mp hsum).resolve_left (by
                intro h2
                have := Nat.le_of_dvd (by decide) h2
                omega)
              have hp6b : p ∣ 6 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) 6
              have hp4 : p ∣ 4 := (Nat.dvd_add_right hp6b).mp (hp_dvd_pe.trans hdb)
              have := Nat.le_of_dvd (by decide) hp4
              omega
            by_cases h1 : p ∣ (b - a)
            · have h2 : ¬ p ∣ (b + a) := fun h => hnotboth ⟨h1, h⟩
              have hcop : (p ^ e).Coprime (b + a) := (hp.coprime_iff_not_dvd.mpr h2).pow_left e
              have hdba : p ^ e ∣ b - a := hcop.dvd_of_dvd_mul_right hprod
              have h0 : b - a = 0 := by
                by_contra hne0
                have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdba
                omega
              left; omega
            · have hcop : (p ^ e).Coprime (b - a) := (hp.coprime_iff_not_dvd.mpr h1).pow_left e
              have hdba : p ^ e ∣ b + a := hcop.dvd_of_dvd_mul_left hprod
              have hpos : 0 < b + a := by
                by_contra h0
                have hb0 : b = 0 := by omega
                subst hb0
                have hp4 : p ∣ 4 := by simpa using hp_dvd_pe.trans hdb
                have := Nat.le_of_dvd (by decide) hp4
                omega
              obtain ⟨k, hk⟩ := hdba
              have hk1 : k = 1 := by
                have hkpos : 1 ≤ k := by
                  by_contra hk0
                  have : k = 0 := by omega
                  subst this; simp at hk; omega
                have hklt : k < 2 := by nlinarith
                omega
              rw [hk1, mul_one] at hk
              right; omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases le_total r₀ r with hle | hle
          · rcases hpair r₀ r hle hr₀_lt hr_lt hr₀_dvd hr_dvd with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          · rcases hpair r r₀ hle hr_lt hr₀_lt hr_dvd hr₀_dvd with h | h
            · exact Or.inl h.symm
            · exact Or.inr (by omega)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp

private lemma quadResidues_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (quadResidues (a * b)).card ≤ (quadResidues a).card * (quadResidues b).card := by
  let f : ℕ → ℕ × ℕ := fun r => (r % a, r % b)
  let T : Finset (ℕ × ℕ) := quadResidues a ×ˢ quadResidues b
  have hmap : Set.MapsTo f (quadResidues (a * b) : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro r hr
    have hr_dvd : a * b ∣ 6 * r ^ 2 + 4 := (Finset.mem_filter.mp hr).2
    have hdiv_mod : ∀ d : ℕ, 0 < d → d ∣ 6 * r ^ 2 + 4 → r % d ∈ quadResidues d := by
      intro d hd hdd
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd), ?_⟩
      have hmod : (6 * (r % d) ^ 2 + 4) % d = (6 * r ^ 2 + 4) % d := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
      exact hdd
    exact Finset.mem_product.mpr ⟨hdiv_mod a ha ((dvd_mul_right a b).trans hr_dvd),
      hdiv_mod b hb ((dvd_mul_left b a).trans hr_dvd)⟩
  have hinj : Set.InjOn f (quadResidues (a * b) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 : r₂ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have ha_eq : r₁ ≡ r₂ [MOD a] := congrArg Prod.fst heq
    have hb_eq : r₁ ≡ r₂ [MOD b] := congrArg Prod.snd heq
    have hab_eq : r₁ ≡ r₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha_eq, hb_eq⟩
    exact (Nat.ModEq.eq_of_lt_of_lt hab_eq h1 h2)
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans_eq (Finset.card_product _ _)

private lemma quadResidues_card_le : ∀ q : ℕ, 0 < q →
    (quadResidues q).card ≤ 2 ^ q.primeFactors.card := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases hq1 : q = 1
    · subst hq1
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    · let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      let e := q.factorization p
      have he : 1 ≤ e := Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hq.ne' hpdvd)
      let a := p ^ e
      have ha_dvd : a ∣ q := Nat.ordProj_dvd q p
      let b := q / a
      have ha_pos : 0 < a := pow_pos hp.pos e
      have hq_eq : a * b = q := Nat.mul_div_cancel' ha_dvd
      have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hq_eq.symm ▸ hq)
      have hp_not_dvd_b : ¬ p ∣ b := by
        intro hpb
        have hpe1 : p ^ (e + 1) ∣ q := by
          rw [pow_succ, ← hq_eq]
          exact Nat.mul_dvd_mul_left a hpb
        have hle := (hp.pow_dvd_iff_le_factorization hq.ne').mp hpe1
        omega
      have hcop : a.Coprime b := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_b).pow_left e
      have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
      have hb_lt : b < q := by nlinarith
      have hpf_eq : q.primeFactors = insert p b.primeFactors := by
        rw [← hq_eq, Nat.primeFactors_mul ha_pos.ne' hb_pos.ne',
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_mem : p ∉ b.primeFactors := by
        rw [Nat.mem_primeFactors]
        intro h
        exact hp_not_dvd_b h.2.1
      have hcard_pf : q.primeFactors.card = b.primeFactors.card + 1 := by
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem]
      calc
        (quadResidues q).card = (quadResidues (a * b)).card := by rw [hq_eq]
        _ ≤ (quadResidues a).card * (quadResidues b).card := quadResidues_mul ha_pos hb_pos hcop
        _ ≤ 2 * 2 ^ b.primeFactors.card :=
          Nat.mul_le_mul (quadResidues_prime_pow_le hp he) (ih b hb_lt hb_pos)
        _ = 2 ^ q.primeFactors.card := by rw [hcard_pf, pow_succ']

private lemma quad_dvd_count_le {q M : ℕ} (hq : 0 < q) :
    (((Finset.range (M + 1)).filter (fun k => q ∣ 6 * k ^ 2 + 4)).card : ℝ) ≤
      (2 ^ q.primeFactors.card : ℝ) * ((M : ℝ) / (q : ℝ) + 1) := by
  let S := (Finset.range (M + 1)).filter (fun k => q ∣ 6 * k ^ 2 + 4)
  let T : Finset (ℕ × ℕ) := quadResidues q ×ˢ Finset.range (M / q + 1)
  let f : ℕ → ℕ × ℕ := fun k => (k % q, k / q)
  have hmap : Set.MapsTo f (S : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro k hk
    have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hkd : q ∣ 6 * k ^ 2 + 4 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hq), ?_⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkM))⟩
    have hmod : (6 * (k % q) ^ 2 + 4) % q = (6 * k ^ 2 + 4) % q := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact hkd
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    have h1 : k₁ % q = k₂ % q := congrArg Prod.fst heq
    have h2 : k₁ / q = k₂ / q := congrArg Prod.snd heq
    have h1' := Nat.div_add_mod k₁ q
    have h2' := Nat.div_add_mod k₂ q
    rw [h1, h2] at h1'
    omega
  have hcard : S.card ≤ (quadResidues q).card * (M / q + 1) := by
    simpa [T, Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
  have hcardR : (S.card : ℝ) ≤ (2 ^ q.primeFactors.card : ℝ) * (((M / q : ℕ) : ℝ) + 1) := by
    have h1 : (S.card : ℝ) ≤ ((quadResidues q).card : ℝ) * (((M / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard
    have h2 : ((quadResidues q).card : ℝ) ≤ (2 ^ q.primeFactors.card : ℝ) := by
      exact_mod_cast quadResidues_card_le q hq
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hqR).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
  exact hcardR.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity))

/-! ### Part 2: Elementary divisor bound `d(n) ≤ C * n^(1/100)` -/

private lemma prime_pow_divisor_factor_bound {p e : ℕ} (hp : p.Prime) :
    ((e + 1 : ℕ) : ℝ) ≤
      (if p < 2 ^ 100 then (100 : ℝ) else 1) * ((p ^ e : ℕ) : ℝ) ^ (1 / 100 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
  have hpow : ((p ^ e : ℕ) : ℝ) ^ (1 / 100 : ℝ) = (p : ℝ) ^ ((e : ℝ) / 100) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    congr 1; ring
  rw [hpow]
  split_ifs with hsmall
  · let m := e / 100
    have he_le : e + 1 ≤ 100 * (m + 1) := by omega
    have hm_le : (m : ℝ) ≤ (e : ℝ) / 100 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
      exact_mod_cast Nat.div_mul_le_self e 100
    have h2m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_pow_two_ge_succ m
    calc
      ((e + 1 : ℕ) : ℝ) ≤ 100 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast he_le
      _ ≤ 100 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h2m (by norm_num)
      _ = 100 * (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ 100 * (2 : ℝ) ^ ((e : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le) (by norm_num)
      _ ≤ 100 * (p : ℝ) ^ ((e : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hp2 (by positivity)) (by norm_num)
  · rw [one_mul]
    have hbig : (2 ^ 100 : ℕ) ≤ p := Nat.le_of_not_lt hsmall
    have hbigR : (2 : ℝ) ^ (100 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hbig
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 100 : ℝ) := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (p : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hbigR (by norm_num)
    have h2e : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast nat_pow_two_ge_succ e
    calc
      ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := h2e
      _ ≤ ((p : ℝ) ^ (1 / 100 : ℝ)) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
      _ = (p : ℝ) ^ ((e : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
        congr 1; ring

private lemma finset_prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hga

private lemma divisor_card_rpow_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ (1 / 100 : ℝ) := by
  refine ⟨(100 : ℝ) ^ (2 ^ 100 : ℕ), by positivity, ?_⟩
  intro d hd
  have hd0 : d ≠ 0 := by omega
  have hcard : (d.divisors.card : ℝ) =
      ∏ p ∈ d.primeFactors, ((d.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hd0]
    push_cast
    rfl
  have hprod_d : (∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ)) = (d : ℝ) := by
    have hfac := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    exact_mod_cast hfac
  have hprod_rpow : (∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ) ^ (1 / 100 : ℝ)) =
      (d : ℝ) ^ (1 / 100 : ℝ) := by
    rw [← finset_prod_rpow' _ _ _ (fun p _ => Nat.cast_nonneg _), hprod_d]
  have hsmall_card : (d.primeFactors.filter (fun p => p < 2 ^ 100)).card ≤ 2 ^ 100 := by
    have hsub : d.primeFactors.filter (fun p => p < 2 ^ 100) ⊆ Finset.range (2 ^ 100) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hconst_prod :
      (∏ p ∈ d.primeFactors, (if p < 2 ^ 100 then (100 : ℝ) else 1)) ≤
        (100 : ℝ) ^ (2 ^ 100 : ℕ) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) hsmall_card
  rw [hcard]
  calc
    ∏ p ∈ d.primeFactors, ((d.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ d.primeFactors,
          ((if p < 2 ^ 100 then (100 : ℝ) else 1) *
            ((p ^ d.factorization p : ℕ) : ℝ) ^ (1 / 100 : ℝ)) := by
        refine finset_prod_le_prod_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _) ?_
        intro p hp
        exact prime_pow_divisor_factor_bound (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ d.primeFactors, (if p < 2 ^ 100 then (100 : ℝ) else 1)) *
          (∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ) ^ (1 / 100 : ℝ)) :=
        Finset.prod_mul_distrib
    _ = (∏ p ∈ d.primeFactors, (if p < 2 ^ 100 then (100 : ℝ) else 1)) *
          (d : ℝ) ^ (1 / 100 : ℝ) := by rw [hprod_rpow]
    _ ≤ (100 : ℝ) ^ (2 ^ 100 : ℕ) * (d : ℝ) ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hconst_prod (by positivity)

private lemma two_pow_primeFactors_le_divisors (q : ℕ) (hq : 0 < q) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq.ne']
  calc
    2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (q.factorization p + 1) := by
      refine Finset.prod_le_prod ?_
      intro p hp
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq.ne'
        (Nat.dvd_of_mem_primeFactors hp)
      omega

/-! ### Part 3: Fourth moment of quadratic exponential sum & elementary Cauchy-Schwarz -/

private def quadWave (E : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ E, wave (-((6 * k ^ 2 + 4 : ℕ) : ℝ) * t)

private lemma continuous_quadWave (E : Finset ℕ) : Continuous (quadWave E) := by
  unfold quadWave wave
  fun_prop

private lemma quadWave_fourth_moment_eq_energy {E : Finset ℕ} {X : ℕ}
    (hE : ∀ k ∈ E, k ^ 2 ≤ X) :
    (∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4) =
      ((((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
        (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) := by
  let u : ℕ → ℝ := fun j => (((E ×ˢ E).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = j)).card : ℝ)
  let G : ℝ → ℂ := fun t => ∑ j ∈ Finset.range (2 * X + 1), (u j : ℂ) * wave ((j : ℝ) * t)
  have hpoint : ∀ t : ℝ, ‖quadWave E t‖ ^ 4 = ‖G (6 * t)‖ ^ 2 := by
    intro t
    have hconj : conj (quadWave E t) = ∑ k ∈ E, wave (((6 * k ^ 2 + 4 : ℕ) : ℝ) * t) := by
      unfold quadWave wave
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hsq : (conj (quadWave E t)) ^ 2 = wave (8 * t) * G (6 * t) := by
      rw [hconj, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hmap : ∀ p ∈ E ×ˢ E, p.1 ^ 2 + p.2 ^ 2 ∈ Finset.range (2 * X + 1) := by
        intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_range.mpr (by have := hE p.1 h1; have := hE p.2 h2; omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ p ∈ (E ×ˢ E).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = j),
          wave (((6 * p.1 ^ 2 + 4 : ℕ) : ℝ) * t) * wave (((6 * p.2 ^ 2 + 4 : ℕ) : ℝ) * t) =
            wave (8 * t) * wave ((j : ℝ) * (6 * t)) := by
        intro p hp
        have hj : p.1 ^ 2 + p.2 ^ 2 = j := (Finset.mem_filter.mp hp).2
        unfold wave
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hjC : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = (j : ℂ) := by exact_mod_cast hj
        push_cast
        linear_combination (12 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) * hjC
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      dsimp only [u]
      push_cast
      ring
    have hnorm8 : ‖wave (8 * t)‖ = 1 := by
      unfold wave
      exact Complex.norm_exp_ofReal_mul_I _
    calc
      ‖quadWave E t‖ ^ 4 = (‖conj (quadWave E t)‖ ^ 2) ^ 2 := by rw [Complex.norm_conj]; ring
      _ = ‖(conj (quadWave E t)) ^ 2‖ ^ 2 := by rw [norm_pow]
      _ = ‖wave (8 * t) * G (6 * t)‖ ^ 2 := by rw [hsq]
      _ = ‖G (6 * t)‖ ^ 2 := by rw [norm_mul, hnorm8, one_mul]
  let w : ℕ → ℝ := fun k => if k % 6 = 0 then u (k / 6) else 0
  have hG_eq : ∀ t : ℝ, G (6 * t) = ∑ k ∈ Finset.range (12 * X + 1), (w k : ℂ) * wave ((k : ℝ) * t) := by
    intro t
    have hsub : (Finset.range (2 * X + 1)).image (fun j => 6 * j) ⊆ Finset.range (12 * X + 1) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : (6 * j) % 6 = 0 := by omega
      have hd : (6 * j) / 6 = j := by omega
      simp only [w, hm, ite_true, hd]
      congr 2
      push_cast
      ring
    · intro k hk hnot
      have hmod : k % 6 ≠ 0 := by
        intro hm
        apply hnot
        refine Finset.mem_image.mpr ⟨k / 6, Finset.mem_range.mpr ?_, by omega⟩
        have := Finset.mem_range.mp hk
        omega
      simp [w, hmod]
  have hparseval : (∫ t in (0 : ℝ)..1, ‖G (6 * t)‖ ^ 2) =
      ∑ k ∈ Finset.range (12 * X + 1), (w k) ^ 2 := by
    have hcp := Conjectures.Goldbach.ContinuousParseval (12 * X) w
    dsimp only at hcp
    convert hcp using 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hG_eq t]
    rfl
  have hsum_w : (∑ k ∈ Finset.range (12 * X + 1), (w k) ^ 2) =
      ∑ j ∈ Finset.range (2 * X + 1), (u j) ^ 2 := by
    have hsub : (Finset.range (2 * X + 1)).image (fun j => 6 * j) ⊆ Finset.range (12 * X + 1) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : (6 * j) % 6 = 0 := by omega
      have hd : (6 * j) / 6 = j := by omega
      simp [w, hm, hd]
    · intro k hk hnot
      have hmod : k % 6 ≠ 0 := by
        intro hm
        apply hnot
        refine Finset.mem_image.mpr ⟨k / 6, Finset.mem_range.mpr ?_, by omega⟩
        have := Finset.mem_range.mp hk
        omega
      simp [w, hmod]
  have hsum_card : (∑ j ∈ Finset.range (2 * X + 1), (u j) ^ 2) =
      ((((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
        (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) := by
    have hnat : (∑ j ∈ Finset.range (2 * X + 1),
        ((E ×ˢ E).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = j)).card ^ 2) =
        (((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
          (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card := by
      let Q := ((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
        (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)
      have hmap : Set.MapsTo (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2) (Q : Set _)
          (Finset.range (2 * X + 1) : Set ℕ) := by
        intro q hq
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
        have h1' := hE q.1.1 h1
        have h2' := hE q.1.2 h2
        exact Finset.mem_range.mpr (by dsimp only; omega)
      change _ = Q.card
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨p₁, p₂⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
      · rintro ⟨⟨⟨h1, h3⟩, heq⟩, h2⟩
        exact ⟨⟨h1, h2⟩, ⟨h3, heq.symm.trans h2⟩⟩
    simpa only [u, Nat.cast_sum, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ℝ)) hnat
  calc
    (∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4) = ∫ t in (0 : ℝ)..1, ‖G (6 * t)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => hpoint t
    _ = ∑ k ∈ Finset.range (12 * X + 1), (w k) ^ 2 := hparseval
    _ = ∑ j ∈ Finset.range (2 * X + 1), (u j) ^ 2 := hsum_w
    _ = _ := hsum_card

private lemma quad_fourth_energy_le {E : Finset ℕ} {X : ℕ} {C : ℝ}
    (hX : 1 ≤ X) (hC : 0 < C)
    (hdiv : ∀ d : ℕ, 1 ≤ d → (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ (1 / 100 : ℝ))
    (hE : ∀ k ∈ E, k ^ 2 ≤ X) :
    ((((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
      (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) ≤
      (1 + 2 * C) * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
  let Q := ((E ×ˢ E) ×ˢ (E ×ˢ E)).filter
    (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)
  let Qdiag := Q.filter (fun q => q.1.1 = q.2.1)
  let Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  let Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  have hcover : Q ⊆ Qdiag ∪ Qgt ∪ Qlt := by
    intro q hq
    simp only [Finset.mem_union, Qdiag, Qgt, Qlt, Finset.mem_filter]
    rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
    · exact Or.inr ⟨hq, h⟩
    · exact Or.inl (Or.inl ⟨hq, h⟩)
    · exact Or.inl (Or.inr ⟨hq, h⟩)
  have hdiag : (Qdiag.card : ℝ) ≤ (E.card : ℝ) ^ 2 := by
    let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun q => (q.1.1, q.1.2)
    let EE : Finset (ℕ × ℕ) := E ×ˢ E
    have hmap : Set.MapsTo f (Qdiag : Set _) (EE : Set (ℕ × ℕ)) := by
      intro q hq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
    have hinj : Set.InjOn f (Qdiag : Set _) := by
      intro q₁ h1 q₂ h2 heq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have he1 : q₁.1.1 ^ 2 + q₁.1.2 ^ 2 = q₁.2.1 ^ 2 + q₁.2.2 ^ 2 := (Finset.mem_filter.mp h1'.1).2
      have he2 : q₂.1.1 ^ 2 + q₂.1.2 ^ 2 = q₂.2.1 ^ 2 + q₂.2.2 ^ 2 := (Finset.mem_filter.mp h2'.1).2
      have ha : q₁.1.1 = q₂.1.1 := congrArg Prod.fst heq
      have hb : q₁.1.2 = q₂.1.2 := congrArg Prod.snd heq
      have hc1 : q₁.1.1 = q₁.2.1 := h1'.2
      have hc2 : q₂.1.1 = q₂.2.1 := h2'.2
      have hd1 : q₁.1.2 = q₁.2.2 := by
        have : q₁.1.2 ^ 2 = q₁.2.2 ^ 2 := by rw [hc1] at he1; omega
        nlinarith
      have hd2 : q₂.1.2 = q₂.2.2 := by
        have : q₂.1.2 ^ 2 = q₂.2.2 ^ 2 := by rw [hc2] at he2; omega
        nlinarith
      ext <;> omega
    have := Finset.card_le_card_of_injOn f hmap hinj
    rw [show EE.card = E.card * E.card from Finset.card_product E E, ← sq] at this
    exact_mod_cast this
  have hoff : ∀ S : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      (∀ q ∈ S, q ∈ Q ∧ q.2.1 < q.1.1) →
      (S.card : ℝ) ≤ C * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
    intro S hS
    let EE : Finset (ℕ × ℕ) := E ×ˢ E
    let key : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun q => (q.1.2, q.2.2)
    have hmap_key : Set.MapsTo key (S : Set _) (EE : Set (ℕ × ℕ)) := by
      intro q hq
      have hm := (Finset.mem_filter.mp (hS q hq).1).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp hm).1).2,
        (Finset.mem_product.mp (Finset.mem_product.mp hm).2).2⟩
    have hfiber : ∀ p ∈ EE,
        ((S.filter (fun q => key q = p)).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 100 : ℝ) := by
      intro p hp
      by_cases hlt : p.1 < p.2
      · let D := p.2 ^ 2 - p.1 ^ 2
        have hD1 : 1 ≤ D := by
          have : p.1 ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        have hDX : D ≤ X := by
          have := hE p.2 (Finset.mem_product.mp hp).2
          omega
        let g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun q => q.1.1 - q.2.1
        have hmap_g : Set.MapsTo g ((S.filter (fun q => key q = p)) : Set _) D.divisors := by
          intro q hq
          obtain ⟨hqS, hkey⟩ := Finset.mem_filter.mp hq
          have hqQ := (hS q hqS).1
          have hgt := (hS q hqS).2
          have heq : q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 := (Finset.mem_filter.mp hqQ).2
          dsimp only [key] at hkey
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hkey
          have hprod : (q.1.1 - q.2.1) * (q.1.1 + q.2.1) = D := by
            have h1 : q.1.1 ^ 2 - q.2.1 ^ 2 = D := by
              dsimp [D]; rw [← hp1, ← hp2]; omega
            have h2 : (q.1.1 - q.2.1) * (q.1.1 + q.2.1) = q.1.1 ^ 2 - q.2.1 ^ 2 := by
              zify [hgt.le, Nat.pow_le_pow_left hgt.le 2]; ring
            omega
          exact Nat.mem_divisors.mpr ⟨⟨q.1.1 + q.2.1, hprod.symm⟩, by omega⟩
        have hinj_g : Set.InjOn g ((S.filter (fun q => key q = p)) : Set _) := by
          intro q₁ h1 q₂ h2 hgeq
          obtain ⟨h1S, hk1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2S, hk2⟩ := Finset.mem_filter.mp h2
          have hgt1 := (hS q₁ h1S).2
          have hgt2 := (hS q₂ h2S).2
          have he1 : q₁.1.1 ^ 2 + q₁.1.2 ^ 2 = q₁.2.1 ^ 2 + q₁.2.2 ^ 2 :=
            (Finset.mem_filter.mp (hS q₁ h1S).1).2
          have he2 : q₂.1.1 ^ 2 + q₂.1.2 ^ 2 = q₂.2.1 ^ 2 + q₂.2.2 ^ 2 :=
            (Finset.mem_filter.mp (hS q₂ h2S).1).2
          dsimp only [key] at hk1 hk2
          obtain ⟨hp1₁, hp2₁⟩ := Prod.mk.inj hk1
          obtain ⟨hp1₂, hp2₂⟩ := Prod.mk.inj hk2
          dsimp only [g] at hgeq
          have hprod1 : (q₁.1.1 - q₁.2.1) * (q₁.1.1 + q₁.2.1) = D := by
            have h1' : q₁.1.1 ^ 2 - q₁.2.1 ^ 2 = D := by dsimp [D]; rw [← hp1₁, ← hp2₁]; omega
            have h2' : (q₁.1.1 - q₁.2.1) * (q₁.1.1 + q₁.2.1) = q₁.1.1 ^ 2 - q₁.2.1 ^ 2 := by
              zify [hgt1.le, Nat.pow_le_pow_left hgt1.le 2]; ring
            omega
          have hprod2 : (q₂.1.1 - q₂.2.1) * (q₂.1.1 + q₂.2.1) = D := by
            have h1' : q₂.1.1 ^ 2 - q₂.2.1 ^ 2 = D := by dsimp [D]; rw [← hp1₂, ← hp2₂]; omega
            have h2' : (q₂.1.1 - q₂.2.1) * (q₂.1.1 + q₂.2.1) = q₂.1.1 ^ 2 - q₂.2.1 ^ 2 := by
              zify [hgt2.le, Nat.pow_le_pow_left hgt2.le 2]; ring
            omega
          have hu_pos : 0 < q₁.1.1 - q₁.2.1 := by omega
          have hsum_eq : q₁.1.1 + q₁.2.1 = q₂.1.1 + q₂.2.1 := by
            apply Nat.eq_of_mul_eq_mul_left hu_pos
            rw [hprod1, ← hprod2, hgeq]
          ext <;> omega
        have hfc : ((S.filter (fun q => key q = p)).card : ℝ) ≤ (D.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card_of_injOn g hmap_g hinj_g
        exact hfc.trans ((hdiv D hD1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg D) (by exact_mod_cast hDX) (by norm_num)) hC.le))
      · have hempty : S.filter (fun q => key q = p) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨hqS, hkey⟩ := Finset.mem_filter.mp hq
          have hgt := (hS q hqS).2
          have heq : q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 :=
            (Finset.mem_filter.mp (hS q hqS).1).2
          dsimp only [key] at hkey
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hkey
          have hsq : q.2.1 ^ 2 < q.1.1 ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
          have hsq2 : p.1 ^ 2 < p.2 ^ 2 := by rw [← hp1, ← hp2]; omega
          have : p.1 < p.2 := by nlinarith
          exact hlt this
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
    calc
      (S.card : ℝ) = ∑ p ∈ EE, ((S.filter (fun q => key q = p)).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap_key
      _ ≤ ∑ _p ∈ EE, (C * (X : ℝ) ^ (1 / 100 : ℝ)) := Finset.sum_le_sum hfiber
      _ = C * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
        simp [EE, Finset.card_product]; ring
  have hgt_bound : (Qgt.card : ℝ) ≤ C * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) :=
    hoff Qgt (fun q hq => Finset.mem_filter.mp hq)
  have hlt_bound : (Qlt.card : ℝ) ≤ C * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
    let swap : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) := fun q => (q.2, q.1)
    have hmap : Set.MapsTo swap (Qlt : Set _) Qgt := by
      intro q hq
      obtain ⟨hqQ, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, heq.symm⟩, hlt⟩
    have hinj : Set.InjOn swap (Qlt : Set _) := fun q₁ _ q₂ _ h => by
      rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [swap, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    have hle : (Qlt.card : ℝ) ≤ (Qgt.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn swap hmap hinj
    exact hle.trans hgt_bound
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have htot : (Q.card : ℝ) ≤ (Qdiag.card : ℝ) + (Qgt.card : ℝ) + (Qlt.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiag' : (Qdiag.card : ℝ) ≤ (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) :=
    hdiag.trans (by nlinarith [sq_nonneg (E.card : ℝ)])
  linarith only [htot, hdiag', hgt_bound, hlt_bound]

private lemma intervalIntegral_cauchy_schwarz {u v : ℝ → ℝ}
    (hu2 : IntervalIntegrable (fun t => (u t) ^ 2) volume 0 1)
    (hv2 : IntervalIntegrable (fun t => (v t) ^ 2) volume 0 1)
    (huv : IntervalIntegrable (fun t => u t * v t) volume 0 1) :
    (∫ t in (0 : ℝ)..1, u t * v t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (u t) ^ 2) * (∫ t in (0 : ℝ)..1, (v t) ^ 2) := by
  set a := ∫ t in (0 : ℝ)..1, (u t) ^ 2
  set b := ∫ t in (0 : ℝ)..1, u t * v t
  set c := ∫ t in (0 : ℝ)..1, (v t) ^ 2
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * a - 2 * r * b + c := by
    intro r
    have h1 : IntervalIntegrable (fun t => r ^ 2 * (u t) ^ 2) volume 0 1 := hu2.const_mul _
    have h2 : IntervalIntegrable (fun t => 2 * r * (u t * v t)) volume 0 1 := huv.const_mul _
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (r * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
    have hexp : (fun t => (r * u t - v t) ^ 2) =
        fun t => (r ^ 2 * (u t) ^ 2 - 2 * r * (u t * v t)) + (v t) ^ 2 := by
      funext t; ring
    rw [hexp, intervalIntegral.integral_add (h1.sub h2) hv2,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
  have ha0 : 0 ≤ a := intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hb0
      have h := hquad ((c + 1) / (2 * b))
      rw [ha, mul_zero, zero_sub] at h
      have hcalc : -(2 * ((c + 1) / (2 * b)) * b) + c = -1 := by field_simp [hb0]; ring
      linarith
    rw [ha, hb]; norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have h := hquad (b / a)
    have hcalc : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
      field_simp [hapos.ne']; ring
    rw [hcalc] at h
    have : b ^ 2 / a ≤ c := by linarith
    exact ((div_le_iff₀ hapos).mp this).trans_eq (mul_comm c a)

private lemma minor_holder_fourth {A : Set ℝ} (hA : MeasurableSet A)
    {S F : ℝ → ℝ} (hSc : Continuous S) (hFc : Continuous F)
    (hS0 : ∀ t, 0 ≤ S t) (hF0 : ∀ t, 0 ≤ F t)
    {U : ℝ} (_hU : 0 ≤ U) (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → S t ≤ U) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * F t) t) ^ 4 ≤
      U ^ 2 * (∫ t in (0 : ℝ)..1, (S t) ^ 2) ^ 3 * (∫ t in (0 : ℝ)..1, (F t) ^ 4) := by
  have hint_ind : ∀ {g : ℝ → ℝ}, Continuous g →
      IntervalIntegrable (A.indicator g) volume 0 1 := fun hg =>
    ⟨(hg.intervalIntegrable 0 1).1.indicator hA, (hg.intervalIntegrable 0 1).2.indicator hA⟩
  have hind_sq : ∀ (g : ℝ → ℝ) (t : ℝ), (A.indicator g t) ^ 2 = A.indicator (fun x => (g x) ^ 2) t := by
    intro g t; by_cases ht : t ∈ A <;> simp [ht]
  have hind_mul : ∀ (g h : ℝ → ℝ) (t : ℝ),
      A.indicator g t * A.indicator h t = A.indicator (fun x => g x * h x) t := by
    intro g h t; by_cases ht : t ∈ A <;> simp [ht]
  have hcs1 : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * F t) t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t) *
        (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * (F t) ^ 2) t) := by
    have h := intervalIntegral_cauchy_schwarz (u := A.indicator S)
      (v := A.indicator (fun t => S t * F t))
      (by simp_rw [hind_sq]; exact hint_ind (by fun_prop))
      (by simp_rw [hind_sq, mul_pow]; exact hint_ind (by fun_prop))
      (by
        have heq : (fun t => A.indicator S t * A.indicator (fun x => S x * F x) t) =
            A.indicator (fun t => (S t) ^ 2 * F t) := by
          funext t; rw [hind_mul]; by_cases ht : t ∈ A <;> simp [ht, sq, mul_assoc]
        rw [heq]; exact hint_ind (by fun_prop))
    convert h using 1
    · congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hind_mul]; by_cases ht : t ∈ A <;> simp [ht, sq, mul_assoc]
    · congr 1
      · refine intervalIntegral.integral_congr fun t _ => (hind_sq S t).symm
      · refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hind_sq]; by_cases ht : t ∈ A <;> simp [ht, mul_pow]
  have hcs2 : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * (F t) ^ 2) t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 4) t) *
        (∫ t in (0 : ℝ)..1, A.indicator (fun t => (F t) ^ 4) t) := by
    have h := intervalIntegral_cauchy_schwarz
      (u := A.indicator (fun t => (S t) ^ 2))
      (v := A.indicator (fun t => (F t) ^ 2))
      (by
        simp_rw [hind_sq, show ∀ t, ((S t) ^ 2) ^ 2 = (S t) ^ 4 by intro t; ring]
        exact hint_ind (by fun_prop))
      (by
        simp_rw [hind_sq, show ∀ t, ((F t) ^ 2) ^ 2 = (F t) ^ 4 by intro t; ring]
        exact hint_ind (by fun_prop))
      (by simp_rw [hind_mul]; exact hint_ind (by fun_prop))
    convert h using 1
    · congr 1; refine intervalIntegral.integral_congr fun t _ => (hind_mul _ _ t).symm
    · congr 1
      · refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hind_sq]; by_cases ht : t ∈ A <;> simp [ht]; ring
      · refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hind_sq]; by_cases ht : t ∈ A <;> simp [ht]; ring
  have hS2_le : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t) ≤
      ∫ t in (0 : ℝ)..1, (S t) ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num) (hint_ind (by fun_prop))
      ((by fun_prop : Continuous fun t => (S t) ^ 2).intervalIntegrable 0 1) fun t _ => by
        by_cases ht : t ∈ A <;> simp [ht, sq_nonneg]
  have hS4_le : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 4) t) ≤
      U ^ 2 * ∫ t in (0 : ℝ)..1, (S t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_ind (by fun_prop))
      ((by fun_prop : Continuous fun t => U ^ 2 * (S t) ^ 2).intervalIntegrable 0 1) fun t ht => ?_
    by_cases hta : t ∈ A
    · simp only [Set.indicator_of_mem hta]
      have h1 := pow_le_pow_left₀ (hS0 t) (hsup t ht hta) 2
      have : (S t) ^ 4 = (S t) ^ 2 * (S t) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · simp only [Set.indicator_of_notMem hta]
      positivity
  have hF4_le : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (F t) ^ 4) t) ≤
      ∫ t in (0 : ℝ)..1, (F t) ^ 4 :=
    intervalIntegral.integral_mono_on (by norm_num) (hint_ind (by fun_prop))
      ((by fun_prop : Continuous fun t => (F t) ^ 4).intervalIntegrable 0 1) fun t _ => by
        by_cases ht : t ∈ A <;> simp [ht, pow_nonneg (hF0 t)]
  have hnonneg_S2A : 0 ≤ ∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
      by_cases ht : t ∈ A <;> simp [ht, sq_nonneg]
  have hnonneg_S4A : 0 ≤ ∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 4) t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
      by_cases ht : t ∈ A <;> simp [ht, pow_nonneg (hS0 t)]
  have hnonneg_F4A : 0 ≤ ∫ t in (0 : ℝ)..1, A.indicator (fun t => (F t) ^ 4) t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
      by_cases ht : t ∈ A <;> simp [ht, pow_nonneg (hF0 t)]
  have hnonneg_S2 : 0 ≤ ∫ t in (0 : ℝ)..1, (S t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hnonneg_F4 : 0 ≤ ∫ t in (0 : ℝ)..1, (F t) ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => pow_nonneg (hF0 t) 4
  have hpow4 : (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * F t) t) ^ 4 =
      ((∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * F t) t) ^ 2) ^ 2 := by ring
  rw [hpow4]
  calc
    ((∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * F t) t) ^ 2) ^ 2
      ≤ ((∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t) *
          (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * (F t) ^ 2) t)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t) ^ 2 *
          (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2 * (F t) ^ 2) t) ^ 2 := mul_pow _ _ 2
    _ ≤ (∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 2) t) ^ 2 *
          ((∫ t in (0 : ℝ)..1, A.indicator (fun t => (S t) ^ 4) t) *
            (∫ t in (0 : ℝ)..1, A.indicator (fun t => (F t) ^ 4) t)) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ ≤ (∫ t in (0 : ℝ)..1, (S t) ^ 2) ^ 2 *
          ((U ^ 2 * ∫ t in (0 : ℝ)..1, (S t) ^ 2) * (∫ t in (0 : ℝ)..1, (F t) ^ 4)) := by
        refine mul_le_mul (pow_le_pow_left₀ hnonneg_S2A hS2_le 2)
          (mul_le_mul hS4_le hF4_le hnonneg_F4A (by positivity))
          (mul_nonneg hnonneg_S4A hnonneg_F4A) (sq_nonneg _)
    _ = U ^ 2 * (∫ t in (0 : ℝ)..1, (S t) ^ 2) ^ 3 * (∫ t in (0 : ℝ)..1, (F t) ^ 4) := by ring

/-! ### Part 4: Mod-6 prime sum cancellation and smooth weight variation -/

private def noFiveModSixPair (m : ℕ) : Prop :=
  ¬ ({x3 ∈ Finset.range m |
      Nat.Prime (6 * x3 + 5) ∧ Nat.Prime (6 * (m - 1 - x3) + 5)}).Nonempty

private lemma prime_mod_six_of_gt_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3d : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  omega

private lemma no_large_prime_pair_of_noFiveModSixPair {m i j : ℕ}
    (hno : noFiveModSixPair m) (h3i : 3 < i) (h3j : 3 < j)
    (hi : i.Prime) (hj : j.Prime) (hsum : i + j = 6 * m + 4) : False := by
  have hi6 := prime_mod_six_of_gt_three hi h3i
  have hj6 := prime_mod_six_of_gt_three hj h3j
  have hi5 : i % 6 = 5 := by omega
  have hj5 : j % 6 = 5 := by omega
  let r := i / 6
  have hir : 6 * r + 5 = i := by omega
  have hrm : r < m := by omega
  have hjr : 6 * (m - 1 - r) + 5 = j := by omega
  apply hno
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, ?_, ?_⟩⟩
  · rwa [hir]
  · rwa [hjr]

private lemma weight_abelVariation_bound [GoldbachMajorCutoff] :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
      GoldbachNarrowMajor.abelVariation X (2 * X - 1)
        (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ D := by
  obtain ⟨M, hM, hderiv⟩ := GoldbachSmoothWindow.weight_derivative_bound 1
  refine ⟨1 + 2 * M, by positivity, ?_⟩
  intro X hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hw : ∀ k : ℕ, 0 ≤ scaledWeight (X : ℝ) (k : ℝ) ∧ scaledWeight (X : ℝ) (k : ℝ) ≤ 1 :=
    fun k => GoldbachSmoothWindow.weight_range ((k : ℝ) / (X : ℝ))
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (GoldbachSmoothWindow.weight_smooth (n := 1)).differentiable (by norm_num) t)
        (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ y)
  have hstep (j : ℕ) :
      ‖(scaledWeight (X : ℝ) (j : ℝ) : ℂ) - (scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) : ℂ)‖ ≤
        M / (X : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast; rw [← sub_div]; ring
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  unfold GoldbachNarrowMajor.abelVariation
  have hfirst : ‖(scaledWeight (X : ℝ) ((2 * X - 1 : ℕ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  have hcard : (Finset.Ioc X (2 * X - 1 - 1)).card ≤ 2 * X := by
    rw [Nat.card_Ioc]; omega
  have hsum : (∑ j ∈ Finset.Ioc X (2 * X - 1 - 1),
      ‖(scaledWeight (X : ℝ) (j : ℝ) : ℂ) - (scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) : ℂ)‖) ≤
      2 * M := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioc X (2 * X - 1 - 1), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hstep j
      _ = ((Finset.Ioc X (2 * X - 1 - 1)).card : ℝ) * (M / (X : ℝ)) := by simp
      _ ≤ ((2 * X : ℕ) : ℝ) * (M / (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * M := by push_cast; field_simp [hXR.ne']
  linarith

private lemma primeWeight_energy_le [GoldbachMajorCutoff] (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k) ^ 2) fun k _ => ?_).trans
    (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := GoldbachSmoothWindow.weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

private lemma scale_sq_budget {n P : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ)) :
    (scale n P) ^ 2 ≤ 6 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hsq : (scale n P) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) / (P : ℝ) + (n : ℝ) ^ (3 / 5 : ℝ))) := by
    let u := (n : ℝ) / Real.sqrt (P : ℝ)
    let v := (n : ℝ) ^ (4 / 5 : ℝ)
    have hu : u ^ 2 = (n : ℝ) * ((n : ℝ) / (P : ℝ)) := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt hP0.le]; ring
    have hv : v ^ 2 = (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by
      dsimp [v]
      rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_one_add' hn0.le (by norm_num)]
      norm_num
    change (u + v) ^ 2 ≤ _
    calc (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith only [sq_nonneg (u - v)]
      _ = _ := by rw [hu, hv]; ring
  have hq : (n : ℝ) / (P : ℝ) ≤ 2 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    apply (div_le_iff₀ hP0).mpr
    have h := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hn0.le (797 / 1000 : ℝ))
    rw [← Real.rpow_add hn0, show (797 / 1000 : ℝ) + 203 / 1000 = 1 by norm_num, Real.rpow_one] at h
    linarith only [h]
  have hterms : (n : ℝ) / (P : ℝ) + (n : ℝ) ^ (3 / 5 : ℝ) ≤ 3 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    linarith only [hq, Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 / 5 : ℝ) ≤ 797 / 1000)]
  calc
    (scale n P) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) / (P : ℝ) + (n : ℝ) ^ (3 / 5 : ℝ))) := hsq
    _ ≤ 2 * ((n : ℝ) * (3 * (n : ℝ) ^ (797 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterms hn0.le) (by norm_num)
    _ = 6 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ) := by ring

private lemma coefficients_cancel_of_noFiveModSixPair [GoldbachMajorCutoff]
    {X m : ℕ} (hX : 4 ≤ X) (hno : noFiveModSixPair m) :
    majorCoefficient X (6 * m + 4) + minorCoefficient X (6 * m + 4) = 0 := by
  have hX0 : 0 < X := by omega
  have hpairs : ∀ i j : ℕ, i + j = 6 * m + 4 → primeWeight X i * primeWeight X j = 0 := by
    intro i j hsum
    by_cases hiX : i ≤ X
    · simp [primeWeight, GoldbachWeightedException.support hX0 (Or.inl hiX)]
    · by_cases hjX : j ≤ X
      · simp [primeWeight, GoldbachWeightedException.support hX0 (Or.inl hjX)]
      · by_cases hip : i.Prime
        · by_cases hjp : j.Prime
          · exact (no_large_prime_pair_of_noFiveModSixPair hno (by omega) (by omega) hip hjp hsum).elim
          · simp [primeWeight, primeLog, hjp]
        · simp [primeWeight, primeLog, hip]
  have hz : (∫ t in (0 : ℝ)..1, integrand X (6 * m + 4) t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) (6 * m + 4) (4 * X) hpairs
  have hmeas : MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
    GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)
  have hcont : Continuous (integrand X (6 * m + 4)) := by
    unfold integrand primeSeries series wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split hmeas
    (hcont.intervalIntegrable 0 1)).trans hz

/-! ### Part 5: Explicit major-arc floor outside the divisor-class exception set `B X` -/

private lemma norm_sub_triangle' (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
private lemma explicit_major_floor_outside [GoldbachMajorCutoff] {θ η L : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hSharp : FixedModulusClassBound θ)
    (hη : 0 < η) (hL : 0 ≤ L) (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ ≤
        ((1 - θ) / 40) * (X : ℝ) * globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) →
        c * (X : ℝ) ≤ (majorCoefficient X m).re := by
  let ε := (1 - θ) / 40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K, H, hK, hH, hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A, hA, hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H := H) hK
  obtain ⟨T, hT, hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s, hs, hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K := K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  let c₀ := ((1 - θ) / 8) * s
  have hc₀ : 0 < c₀ := mul_pos (by linarith only [hθ₁]) hs
  refine ⟨H, c₀ / 2, hH, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped, hSupport, hFull, hCompact, hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0 : ℝ) < 16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le,
    signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc₀]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP herr m hm he hMod
  obtain ⟨hm₁, hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4 * X := by omega
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hLeft : (5 / 2 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
    have h' : (5 : ℝ) * (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m : ℝ) ≤ (7 / 2 : ℝ) * (X : ℝ) := by
    have h' : (2 : ℝ) * (m : ℝ) ≤ 7 * (X : ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ ≤
      ε * (X : ℝ) * S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A * (X : ℝ) * S * (X : ℝ) ^ (-(η / 16)) ≤ ε * (X : ℝ) * S
    calc
      _ = (A * (X : ℝ) ^ (-(η / 16))) * ((X : ℝ) * S) := by ring
      _ ≤ ε * ((X : ℝ) * S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m - compactFullCoefficient X m L T K H‖ ≤
      5 * ε * (X : ℝ) * S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m - shortSmoothCoefficient X m‖ +
        ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ +
        ‖cappedSmoothCoefficient X m L - supportedSmoothCoefficient X m L K H‖ +
        ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ +
        ‖supportedFullCoefficient X m L K H - compactFullCoefficient X m L T K H‖ := by
          have h₁ := norm_sub_triangle' (shortSignedCoefficient X m)
            (supportedFullCoefficient X m L K H) (compactFullCoefficient X m L T K H)
          have h₂ := norm_sub_triangle' (shortSignedCoefficient X m)
            (supportedSmoothCoefficient X m L K H) (supportedFullCoefficient X m L K H)
          have h₃ := norm_sub_triangle' (shortSignedCoefficient X m)
            (cappedSmoothCoefficient X m L) (supportedSmoothCoefficient X m L K H)
          have h₄ := norm_sub_triangle' (shortSignedCoefficient X m)
            (shortSmoothCoefficient X m) (cappedSmoothCoefficient X m L)
          linarith only [h₁, h₂, h₃, h₄]
      _ ≤ _ := by linarith only [a₁, a₂, a₃, a₄, a₅,
        show (1 - θ) / 40 * (X : ℝ) * S = ε * (X : ℝ) * S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re - 5 * ε * (X : ℝ) * S ≤
      (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m - compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m - compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr, hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  have hshort_floor : c₀ * (X : ℝ) ≤ (shortSignedCoefficient X m).re := by
    calc
      c₀ * (X : ℝ) = ((1 - θ) / 8) * (X : ℝ) * s := by dsimp [c₀]; ring
      _ ≤ ((1 - θ) / 8) * (X : ℝ) * S :=
        mul_le_mul_of_nonneg_left (hSing m hm0 he).le
          (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le)
      _ ≤ (shortSignedCoefficient X m).re := by
        have hr : ((1 - θ) / 8) * (X : ℝ) * S = (1 - θ) * ((X : ℝ) / 4) * S - 5 * ε * (X : ℝ) * S := by
          dsimp only [ε]; ring
        linarith only [hFloor, hRe, hr]
  have hshort_eq : shortSignedCoefficient X m =
      signedModelCoefficient shortNearArcCorrection X m := rfl
  have hd := herr m
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  simp only [Complex.sub_re] at hreal
  rw [hshort_eq] at hshort_floor
  linarith only [hshort_floor, hd, hreal]

/-! ### Part 6: Counting square exceptions in `B X` and outside `B X` -/

private lemma quad_bad_classModulus_count_le [GoldbachMajorCutoff] {H : ℕ} (hH : 0 < H) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.range (Nat.sqrt X + 1)).filter (fun k =>
        (X : ℝ) ^ (81 / 400 : ℝ) <
          (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (41 / 100 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := divisor_card_rpow_bound
  let C : ℝ := (2 : ℝ) ^ N * Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (4 : ℕ)] with X hNX hX4
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < (X : ℝ) := zero_lt_one.trans_le hX1
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let S := cappedGlobalModes X L
  let W := S.powerset
  let Z := (Finset.range (Nat.sqrt X + 1)).filter (fun k =>
    (X : ℝ) ^ (81 / 400 : ℝ) < (classModulus S globalLevel H (6 * k ^ 2 + 4) : ℝ))
  let key : ℕ → Finset GlobalMode := fun k => divisorClass S globalLevel H (6 * k ^ 2 + 4)
  have hmap : Set.MapsTo key (Z : Set ℕ) W := fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hfiber : ∀ A ∈ W,
      ((Z.filter (fun k => key k = A)).card : ℝ) ≤
        Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) * (X : ℝ) ^ (41 / 100 : ℝ) := by
    intro A _
    let q := A.lcm globalLevel
    by_cases hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ)
    · have hq0 : 0 < q := by
        exact_mod_cast (Real.rpow_pos_of_pos hX0 (81 / 400 : ℝ)).trans hq
      let g := Nat.gcd q H
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right q hH
      let q' := q / g
      have hqg : q' * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q H)
      have hq'0 : 0 < q' := Nat.pos_of_mul_pos_right (hqg.symm ▸ hq0)
      have hcop_qH : q'.Coprime (H / g) := by
        simpa only [q', g] using Nat.coprime_div_gcd_div_gcd hg0
      have hsub_dvd : ∀ k ∈ Z.filter (fun k => key k = A), q' ∣ 6 * k ^ 2 + 4 := by
        intro k hk
        obtain ⟨_, hEq⟩ := Finset.mem_filter.mp hk
        have hd := classModulus_dvd S globalLevel H (6 * k ^ 2 + 4)
        change (key k).lcm globalLevel ∣ H * (6 * k ^ 2 + 4) at hd
        rw [hEq] at hd
        change q ∣ H * (6 * k ^ 2 + 4) at hd
        have hHmul : H = (H / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right q H)).symm
        rw [← hqg, hHmul, mul_assoc, mul_comm g _, ← mul_assoc] at hd
        have hd' : q' ∣ (H / g) * (6 * k ^ 2 + 4) := (mul_dvd_mul_iff_right hg0.ne').mp hd
        exact hcop_qH.dvd_of_dvd_mul_left hd'
      by_cases hq'big : 6 * X + 4 < q'
      · have hempty : Z.filter (fun k => key k = A) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          have hkZ := (Finset.mem_filter.mp hk).1
          have hkle : k ≤ Nat.sqrt X := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hkZ).1)
          have hksq : k ^ 2 ≤ X := by simpa [sq] using Nat.mul_le_mul hkle hkle |>.trans (Nat.sqrt_le X)
          have hle := Nat.le_of_dvd (by omega) (hsub_dvd k hk)
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hq'le : q' ≤ 6 * X + 4 := Nat.le_of_not_lt hq'big
        have hq'le7 : (q' : ℝ) ≤ 7 * (X : ℝ) := by
          have : q' ≤ 7 * X := by omega
          exact_mod_cast this
        have hsub : Z.filter (fun k => key k = A) ⊆
            (Finset.range (Nat.sqrt X + 1)).filter (fun k => q' ∣ 6 * k ^ 2 + 4) := by
          intro k hk
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1, hsub_dvd k hk⟩
        have hq'lb : (X : ℝ) ^ (81 / 400 : ℝ) / (H : ℝ) < (q' : ℝ) := by
          rw [div_lt_iff₀ hHR]
          have hgH : (g : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.gcd_le_right q hH
          have hqgR : (q' : ℝ) * (g : ℝ) = (q : ℝ) := by exact_mod_cast hqg
          calc
            (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ) := hq
            _ = (q' : ℝ) * (g : ℝ) := hqgR.symm
            _ ≤ (q' : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_left hgH (Nat.cast_nonneg _)
        have hq'R0 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'0
        have hsqrt_le : ((Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.le_sqrt (Nat.cast_nonneg _) hX0.le).mpr (by exact_mod_cast Nat.sqrt_le' X)
        have hratio : ((Nat.sqrt X : ℕ) : ℝ) / (q' : ℝ) + 1 ≤
            ((H : ℝ) + 1) * (X : ℝ) ^ (119 / 400 : ℝ) := by
          have h1 : ((Nat.sqrt X : ℕ) : ℝ) / (q' : ℝ) ≤ (H : ℝ) * (X : ℝ) ^ (119 / 400 : ℝ) := by
            calc
              ((Nat.sqrt X : ℕ) : ℝ) / (q' : ℝ)
                ≤ (X : ℝ) ^ (1 / 2 : ℝ) / ((X : ℝ) ^ (81 / 400 : ℝ) / (H : ℝ)) :=
                  div_le_div₀ (by positivity) hsqrt_le (by positivity) hq'lb.le
              _ = (H : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (81 / 400 : ℝ)) := by
                  rw [div_div_eq_mul_div, mul_comm ((X : ℝ) ^ (1 / 2 : ℝ)) (H : ℝ), mul_div_assoc]
              _ = (H : ℝ) * (X : ℝ) ^ (119 / 400 : ℝ) := by
                  rw [← Real.rpow_sub hX0]; norm_num
          have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (119 / 400 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
          linarith only [h1, h2]
        have htwopow : (2 ^ q'.primeFactors.card : ℝ) ≤ Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
          have h1 : (2 ^ q'.primeFactors.card : ℝ) ≤ (q'.divisors.card : ℝ) := by
            exact_mod_cast two_pow_primeFactors_le_divisors q' hq'0
          calc
            (2 ^ q'.primeFactors.card : ℝ) ≤ (q'.divisors.card : ℝ) := h1
            _ ≤ Cdiv * (q' : ℝ) ^ (1 / 100 : ℝ) := hdiv q' hq'0
            _ ≤ Cdiv * (7 * (X : ℝ)) ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'le7 (by norm_num)) hCdiv.le
            _ = Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hX0.le]; ring
        have hexp_le : (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (119 / 400 : ℝ) ≤ (X : ℝ) ^ (41 / 100 : ℝ) := by
          rw [← Real.rpow_add hX0]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc
          ((Z.filter (fun k => key k = A)).card : ℝ)
            ≤ (((Finset.range (Nat.sqrt X + 1)).filter (fun k => q' ∣ 6 * k ^ 2 + 4)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ (2 ^ q'.primeFactors.card : ℝ) * (((Nat.sqrt X : ℕ) : ℝ) / (q' : ℝ) + 1) :=
              quad_dvd_count_le hq'0
          _ ≤ (Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) *
                (((H : ℝ) + 1) * (X : ℝ) ^ (119 / 400 : ℝ)) :=
              mul_le_mul htwopow hratio (by positivity) (by positivity)
          _ = Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) *
                ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (119 / 400 : ℝ)) := by ring
          _ ≤ Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) * (X : ℝ) ^ (41 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · have hempty : Z.filter (fun k => key k = A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        obtain ⟨hkZ, hEq⟩ := Finset.mem_filter.mp hk
        have hM : (X : ℝ) ^ (81 / 400 : ℝ) < (((key k).lcm globalLevel : ℕ) : ℝ) :=
          (Finset.mem_filter.mp hkZ).2
        rw [hEq] at hM
        exact hq hM
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hWcard : (W.card : ℝ) ≤ (2 : ℝ) ^ N := by
    have : (W.card : ℝ) = (2 : ℝ) ^ S.card := by simp [W, Finset.card_powerset]
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) hNX
  calc
    (Z.card : ℝ) = ∑ A ∈ W, ((Z.filter (fun k => key k = A)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _A ∈ W, (Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) * (X : ℝ) ^ (41 / 100 : ℝ)) :=
      Finset.sum_le_sum hfiber
    _ = (W.card : ℝ) * (Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) * (X : ℝ) ^ (41 / 100 : ℝ)) := by
      simp
    _ ≤ (2 : ℝ) ^ N * (Cdiv * (7 : ℝ) ^ (1 / 100 : ℝ) * ((H : ℝ) + 1) * (X : ℝ) ^ (41 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hWcard (by positivity)
    _ = C * (X : ℝ) ^ (41 / 100 : ℝ) := by dsimp [C]; ring

set_option maxHeartbeats 2500000 in
private lemma quad_good_minor_count_le [GoldbachMajorCutoff] {H : ℕ} {L c : ℝ}
    (hc : 0 < c)
    (hfloor : ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
      (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) →
      c * (X : ℝ) ≤ (majorCoefficient X m).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.range (Nat.sqrt X + 1)).filter (fun k =>
        6 * k ^ 2 + 4 ∈ GoldbachCenterWindows.centralWindow X ∧
        (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) ∧
        noFiveModSixPair (k ^ 2))).card : ℝ) ≤
        C * (X : ℝ) ^ (41 / 100 : ℝ) := by
  obtain ⟨D, hD, hvar⟩ := weight_abelVariation_bound
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := divisor_card_rpow_bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  let K : ℝ := (D * 100000) ^ 2 * 6 * (4 : ℝ) ^ (1797 / 1000 : ℝ) *
    (Real.log 4 * 4) ^ 3 * (1 + 2 * Cdiv) * (3 : ℝ) ^ 11 / c ^ 4
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, ?_⟩
  have hlog_small := ((isLittleO_log_rpow_rpow_atTop (11 : ℝ)
    (by norm_num : (0 : ℝ) < 13 / 1000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hfloor, hlog_small, eventually_ge_atTop (max N₀ (2 ^ 200))] with X hmaj hlog hX
  let n := 4 * X
  let P := cutoff X
  let E := (Finset.range (Nat.sqrt X + 1)).filter (fun k =>
    6 * k ^ 2 + 4 ∈ GoldbachCenterWindows.centralWindow X ∧
    (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ) ≤
      (X : ℝ) ^ (81 / 400 : ℝ) ∧
    noFiveModSixPair (k ^ 2))
  change (E.card : ℝ) ≤ Real.sqrt K * (X : ℝ) ^ (41 / 100 : ℝ)
  by_cases hE0 : E.card = 0
  · rw [hE0, Nat.cast_zero]; positivity
  have hXbig : 2 ^ 200 ≤ X := (le_max_right N₀ (2 ^ 200)).trans hX
  have hX4 : 4 ≤ X := (by norm_num : 4 ≤ 2 ^ (200 : ℕ)).trans hXbig
  have hX0 : 0 < X := by omega
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX0
  have hn : 2 ^ 200 ≤ n := hXbig.trans (by dsimp [n]; omega)
  have hn0 : 0 < n := by dsimp [n]; omega
  have hnN : N₀ ≤ n := ((le_max_left N₀ (2 ^ 200)).trans hX).trans (by dsimp [n]; omega)
  have hnX : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  obtain ⟨hP, _, _, hPn, _⟩ := chosen_cutoff_bounds (X := X) hn
  have hPN : P ≤ n := by omega
  have hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ) := GoldbachMajorCutoff.lower X hn
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by dsimp [B, scale]; positivity
  let A := (GoldbachNarrowMajor.arcs n P)ᶜ
  have hA : MeasurableSet A := (GoldbachEstermann.measurable_block_arcs P n).compl
  have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖primeSeries X t‖ ≤ D * B := by
    intro t ht hnot
    rw [primeSeries_eq_block hX0]
    have hab : X < 2 * X - 1 := by omega
    have h := hN₀ n hnN P hP hPN t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
      (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
    exact h.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB)
  have hE_sq : ∀ k ∈ E, k ^ 2 ≤ X := by
    intro k hk
    have hle : k ≤ Nat.sqrt X := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    simpa [sq] using (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le X)
  have hterm : ∀ k ∈ E, c * (X : ℝ) ≤ -(minorCoefficient X (6 * k ^ 2 + 4)).re := by
    intro k hk
    obtain ⟨_, hcen, hmod, hno⟩ := Finset.mem_filter.mp hk
    have hev : Even (6 * k ^ 2 + 4) := ⟨3 * k ^ 2 + 2, by ring⟩
    have hm1 := hmaj (6 * k ^ 2 + 4) hcen hev hmod
    have hcan := congrArg Complex.re (coefficients_cancel_of_noFiveModSixPair hX4 hno)
    simp only [Complex.add_re, Complex.zero_re] at hcan
    linarith only [hm1, hcan]
  have hint_k : ∀ k ∈ E, IntervalIntegrable
      (A.indicator (integrand X (6 * k ^ 2 + 4))) volume 0 1 := by
    intro k _
    have hc_k : Continuous (integrand X (6 * k ^ 2 + 4)) := by
      unfold integrand primeSeries series wave; fun_prop
    exact ⟨(hc_k.intervalIntegrable 0 1).1.indicator hA,
      (hc_k.intervalIntegrable 0 1).2.indicator hA⟩
  have hsum_eq : (∑ k ∈ E, minorCoefficient X (6 * k ^ 2 + 4)) =
      ∫ t in (0 : ℝ)..1, A.indicator (fun t => (primeSeries X t) ^ 2 * quadWave E t) t := by
    unfold minorCoefficient
    rw [← intervalIntegral.integral_finsetSum hint_k]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ A
    · simp only [Set.indicator_of_mem ht, integrand, quadWave, Finset.mul_sum]
    · simp [Set.indicator_of_notMem ht]
  have hnorm_sum : (E.card : ℝ) * (c * (X : ℝ)) ≤
      ∫ t in (0 : ℝ)..1, A.indicator (fun t => ‖primeSeries X t‖ ^ 2 * ‖quadWave E t‖) t := by
    have h1 : (E.card : ℝ) * (c * (X : ℝ)) ≤ ‖∑ k ∈ E, minorCoefficient X (6 * k ^ 2 + 4)‖ := calc
      (E.card : ℝ) * (c * (X : ℝ)) = ∑ _k ∈ E, (c * (X : ℝ)) := by simp
      _ ≤ ∑ k ∈ E, -(minorCoefficient X (6 * k ^ 2 + 4)).re := Finset.sum_le_sum hterm
      _ = -((∑ k ∈ E, minorCoefficient X (6 * k ^ 2 + 4)).re) := by
        rw [Finset.sum_neg_distrib, Complex.re_sum]
      _ ≤ ‖∑ k ∈ E, minorCoefficient X (6 * k ^ 2 + 4)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [hsum_eq] at h1
    refine h1.trans ?_
    calc
      ‖∫ t in (0 : ℝ)..1, A.indicator (fun t => (primeSeries X t) ^ 2 * quadWave E t) t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖A.indicator (fun t => (primeSeries X t) ^ 2 * quadWave E t) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ t in (0 : ℝ)..1, A.indicator (fun t => ‖primeSeries X t‖ ^ 2 * ‖quadWave E t‖) t := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          by_cases ht : t ∈ A
          · simp [Set.indicator_of_mem ht, norm_pow]
          · simp [Set.indicator_of_notMem ht]
  have hcontS : Continuous (fun t => ‖primeSeries X t‖) := by
    unfold primeSeries series wave; fun_prop
  have hcontF : Continuous (fun t => ‖quadWave E t‖) := (continuous_quadWave E).norm
  have hholder := minor_holder_fourth hA hcontS hcontF
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (mul_nonneg hD.le hB) hsup
  have hfourth : ((E.card : ℝ) * (c * (X : ℝ))) ^ 4 ≤
      (D * B) ^ 2 * (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ^ 3 *
        (∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4) :=
    (pow_le_pow_left₀ (by positivity) hnorm_sum 4).trans hholder
  have hS2 : (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := by
    have hcp := Conjectures.Goldbach.ContinuousParseval (4 * X) (primeWeight X)
    dsimp only at hcp
    have heq : (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) =
        ∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2 := hcp
    rw [heq]
    exact primeWeight_energy_le X
  have hF4 : (∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4) ≤
      (1 + 2 * Cdiv) * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
    rw [quadWave_fourth_moment_eq_energy hE_sq]
    exact quad_fourth_energy_le hX0 hCdiv hdiv hE_sq
  have hDB2 : (D * B) ^ 2 ≤
      (D * 100000) ^ 2 * 6 * Real.log (n : ℝ) ^ 8 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    have hsc := scale_sq_budget hn0 hP hcut
    calc
      (D * B) ^ 2 = (D * 100000) ^ 2 * Real.log (n : ℝ) ^ 8 * (scale n P) ^ 2 := by
        dsimp [B]; ring
      _ ≤ (D * 100000) ^ 2 * Real.log (n : ℝ) ^ 8 * (6 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = _ := by ring
  have hlogn_le : Real.log (n : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    rw [hnX, Real.log_mul (by norm_num) hXR.ne']
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [hlog4]
    have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2]
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hS2_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hF4_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => pow_nonneg (norm_nonneg _) 4)
  have hcomb : ((E.card : ℝ) * (c * (X : ℝ))) ^ 4 ≤
      (K * Real.log (X : ℝ) ^ 11 * (X : ℝ) ^ (807 / 1000 : ℝ)) *
        ((E.card : ℝ) ^ 2 * (c * (X : ℝ)) ^ 4) := by
    have hrhs : (D * B) ^ 2 * (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ^ 3 *
        (∫ t in (0 : ℝ)..1, ‖quadWave E t‖ ^ 4) ≤
        ((D * 100000) ^ 2 * 6 * Real.log (n : ℝ) ^ 8 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
        (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) ^ 3 *
        ((1 + 2 * Cdiv) * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ)) := by
      refine mul_le_mul (mul_le_mul hDB2 (pow_le_pow_left₀ hS2_nonneg hS2 3)
        (pow_nonneg hS2_nonneg 3) (by positivity)) hF4 hF4_nonneg (by positivity)
    refine hfourth.trans (hrhs.trans ?_)
    have hlog11 : Real.log (n : ℝ) ^ 11 ≤ (3 : ℝ) ^ 11 * Real.log (X : ℝ) ^ 11 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogn0 hlogn_le 11
    have hnrpow : (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ) =
        (4 : ℝ) ^ (1797 / 1000 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (797 / 1000 : ℝ)) := by
      rw [hnX, Real.mul_rpow (by norm_num) hXR.le]
      have h4p : (4 : ℝ) * (4 : ℝ) ^ (797 / 1000 : ℝ) = (4 : ℝ) ^ (1797 / 1000 : ℝ) := by
        rw [← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num
      calc
        (4 : ℝ) * (X : ℝ) * ((4 : ℝ) ^ (797 / 1000 : ℝ) * (X : ℝ) ^ (797 / 1000 : ℝ))
          = ((4 : ℝ) * (4 : ℝ) ^ (797 / 1000 : ℝ)) * ((X : ℝ) * (X : ℝ) ^ (797 / 1000 : ℝ)) := by ring
        _ = (4 : ℝ) ^ (1797 / 1000 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (797 / 1000 : ℝ)) := by rw [h4p]
    have hXexp : (X : ℝ) ^ (797 / 1000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) = (X : ℝ) ^ (807 / 1000 : ℝ) := by
      rw [← Real.rpow_add hXR]; norm_num
    calc
      ((D * 100000) ^ 2 * 6 * Real.log (n : ℝ) ^ 8 * (n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
          (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) ^ 3 *
          ((1 + 2 * Cdiv) * (E.card : ℝ) ^ 2 * (X : ℝ) ^ (1 / 100 : ℝ))
        = (D * 100000) ^ 2 * 6 * ((n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
            (Real.log 4 * (n : ℝ)) ^ 3 * (1 + 2 * Cdiv) * (E.card : ℝ) ^ 2 *
            (X : ℝ) ^ (1 / 100 : ℝ) * Real.log (n : ℝ) ^ 11 := by ring
      _ ≤ (D * 100000) ^ 2 * 6 * ((n : ℝ) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
            (Real.log 4 * (n : ℝ)) ^ 3 * (1 + 2 * Cdiv) * (E.card : ℝ) ^ 2 *
            (X : ℝ) ^ (1 / 100 : ℝ) * ((3 : ℝ) ^ 11 * Real.log (X : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_left hlog11 (by positivity)
      _ = (K * Real.log (X : ℝ) ^ 11 * ((X : ℝ) ^ (797 / 1000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ))) *
            ((E.card : ℝ) ^ 2 * (c * (X : ℝ)) ^ 4) := by
          rw [hnrpow, hnX]
          dsimp [K]
          field_simp [hc.ne']
      _ = _ := by rw [hXexp]
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE0)
  have hcancel_pos : 0 < (E.card : ℝ) ^ 2 * (c * (X : ℝ)) ^ 4 := by positivity
  have hE2 : (E.card : ℝ) ^ 2 ≤ K * Real.log (X : ℝ) ^ 11 * (X : ℝ) ^ (807 / 1000 : ℝ) := by
    apply le_of_mul_le_mul_right _ hcancel_pos
    calc
      (E.card : ℝ) ^ 2 * ((E.card : ℝ) ^ 2 * (c * (X : ℝ)) ^ 4)
        = ((E.card : ℝ) * (c * (X : ℝ))) ^ 4 := by ring
      _ ≤ _ := hcomb
  have hlog' : Real.log (X : ℝ) ^ 11 ≤ (X : ℝ) ^ (13 / 1000 : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs, Real.rpow_ofNat,
      abs_of_nonneg (Real.rpow_nonneg hXR.le _), abs_of_nonneg (pow_nonneg hlogX0 _), one_mul]
      using hlog
  have hE2' : (E.card : ℝ) ^ 2 ≤ (Real.sqrt K * (X : ℝ) ^ (41 / 100 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK.le, ← Real.rpow_mul_natCast hXR.le,
      show (41 / 100 : ℝ) * (2 : ℕ) = 820 / 1000 by norm_num]
    calc
      (E.card : ℝ) ^ 2 ≤ K * Real.log (X : ℝ) ^ 11 * (X : ℝ) ^ (807 / 1000 : ℝ) := hE2
      _ ≤ K * (X : ℝ) ^ (13 / 1000 : ℝ) * (X : ℝ) ^ (807 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hK.le) (by positivity)
      _ = K * (X : ℝ) ^ (820 / 1000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hXR]; norm_num
  have hrhs0 : 0 ≤ Real.sqrt K * (X : ℝ) ^ (41 / 100 : ℝ) := by positivity
  by_contra hlt
  push Not at hlt
  have hlt2 : (Real.sqrt K * (X : ℝ) ^ (41 / 100 : ℝ)) ^ 2 < (E.card : ℝ) ^ 2 := by
    nlinarith
  linarith

/-! ### Part 7: Assembly into central window, dyadic blocks, and final bound -/

private lemma dummyCutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := ((4 * X : ℕ) : ℝ)
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ); exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩ <;> linarith only [hfloor, hm, h1]

private def dummyCutoff : GoldbachMajorCutoff where
  value X := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  lower X hX := (dummyCutoff_bounds X hX).1
  principalLower X hX := (dummyCutoff_bounds X hX).2.1
  upper X hX := (dummyCutoff_bounds X hX).2.2

private def badQuadTarget (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ m = 6 * k ^ 2 + 4 ∧ noFiveModSixPair (k ^ 2)

private lemma centralWindow_badQuad_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      (((GoldbachCenterWindows.centralWindow X).filter badQuadTarget).card : ℝ) ≤
        C * (X : ℝ) ^ (41 / 100 : ℝ) := by
  obtain ⟨θ, hθ, hθ₁, hClass⟩ := GoldbachSignedPairs.fixedModulusClassBound_via_public_square
  have hε : 0 < (1 - θ) / 40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L, hL, hLBound⟩ := @GoldbachSignedPairs.exists_uniform_gap_cap dummyCutoff _ hε
  obtain ⟨Ccut, η, hη, hSep⟩ := @GoldbachSignedPairs.exists_majorCutoff_separated dummyCutoff L
  let _ : GoldbachMajorCutoff := Ccut
  have hCap := hLBound.mono (fun X h => h Ccut)
  obtain ⟨H, c, hH, hc, hFloor⟩ := explicit_major_floor_outside hθ hθ₁ hClass hη hL hSep hCap
  obtain ⟨C₁, hC₁, hbad⟩ := quad_bad_classModulus_count_le hH L
  obtain ⟨C₂, hC₂, hgood⟩ := quad_good_minor_count_le hc hFloor
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  rw [← eventually_atTop]
  filter_upwards [hbad, hgood] with X h1 h2
  let Zbad := (Finset.range (Nat.sqrt X + 1)).filter (fun k =>
    (X : ℝ) ^ (81 / 400 : ℝ) <
      (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ))
  let Zgood := (Finset.range (Nat.sqrt X + 1)).filter (fun k =>
    6 * k ^ 2 + 4 ∈ GoldbachCenterWindows.centralWindow X ∧
    (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ) ≤
      (X : ℝ) ^ (81 / 400 : ℝ) ∧
    noFiveModSixPair (k ^ 2))
  have hsub : (GoldbachCenterWindows.centralWindow X).filter badQuadTarget ⊆
      (Zbad ∪ Zgood).image (fun k => 6 * k ^ 2 + 4) := by
    intro m hm
    obtain ⟨hcen, k, hk1, rfl, hno⟩ := Finset.mem_filter.mp hm
    have h2m := (GoldbachCenterWindows.mem_centralWindow.mp hcen).2
    have hksq : k ^ 2 ≤ X := by omega
    have hk_mem : k ∈ Finset.range (Nat.sqrt X + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by simpa [sq] using hksq)))
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    rw [Finset.mem_union]
    by_cases hgt : (X : ℝ) ^ (81 / 400 : ℝ) <
        (classModulus (cappedGlobalModes X L) globalLevel H (6 * k ^ 2 + 4) : ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk_mem, hgt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk_mem, hcen, le_of_not_gt hgt, hno⟩)
  have hcard : (((GoldbachCenterWindows.centralWindow X).filter badQuadTarget).card : ℝ) ≤
      (Zbad.card : ℝ) + (Zgood.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_union_le _ _))
  linarith only [hcard, h1, h2]

private lemma sum_geom_rpow_le {r : ℝ} (hr : 1 < r) (J : ℕ) :
    (∑ j ∈ Finset.range J, r ^ j) ≤ r ^ J / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := by linarith
  have hpos : 0 < r - 1 := by linarith
  have hid : (r - 1) * (∑ j ∈ Finset.range J, r ^ j) = r ^ J - 1 := by
    simpa [mul_comm] using geom_sum_mul r J
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

set_option maxHeartbeats 1000000 in
private lemma badQuadTarget_prefix_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (((Finset.Icc 1 (6 * Y ^ 2 + 4)).filter badQuadTarget).card : ℝ) ≤
        C * (Y : ℝ) ^ (41 / 50 : ℝ) := by
  obtain ⟨Cw, hCw, Nw, hwin⟩ := centralWindow_badQuad_bound
  let Z₀ := max 100 (3 * Nw + 1)
  have hZ₀_pos : 0 < Z₀ := by omega
  have hZ₀_ge : 100 ≤ Z₀ := le_max_left _ _
  have hdyad : ∀ Z ≥ Z₀,
      (((Finset.Icc Z (2 * Z)).filter badQuadTarget).card : ℝ) ≤
        (3 * Cw) * (Z : ℝ) ^ (41 / 100 : ℝ) :=
    @GoldbachCenterWindows.dyadic_count_of_central_bound dummyCutoff
      badQuadTarget _ _ _ hCw.le (by norm_num) Nw hwin
  let r : ℝ := (2 : ℝ) ^ (41 / 100 : ℝ)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  let C : ℝ := (Z₀ : ℝ) + (3 * Cw) * (r / (r - 1)) * (7 : ℝ) ^ (41 / 100 : ℝ)
  have hC : 0 < C := by
    have : 0 < r - 1 := by linarith
    dsimp [C]; positivity
  refine ⟨C, hC, max 2 Z₀, ?_⟩
  intro Y hY
  have hY2 : 2 ≤ Y := (le_max_left 2 Z₀).trans hY
  have hYZ : Z₀ ≤ Y := (le_max_right 2 Z₀).trans hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hY0 : (0 : ℝ) < (Y : ℝ) := zero_lt_one.trans_le hY1
  have htop_ge : Z₀ ≤ 6 * Y ^ 2 + 4 := by nlinarith
  let M := (6 * Y ^ 2 + 4) / Z₀
  have hM1 : 1 ≤ M := Nat.div_pos htop_ge hZ₀_pos
  let J := Nat.log 2 M + 1
  have hcover : (Finset.Icc 1 (6 * Y ^ 2 + 4)).filter badQuadTarget ⊆
      Finset.range Z₀ ∪
        (Finset.range J).biUnion (fun j =>
          (Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget) := by
    intro m hm
    obtain ⟨hmI, hbad⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmhi⟩ := Finset.mem_Icc.mp hmI
    rw [Finset.mem_union]
    by_cases hlt : m < Z₀
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · right
      have hmZ : Z₀ ≤ m := Nat.le_of_not_lt hlt
      let q := m / Z₀
      have hq1 : 1 ≤ q := Nat.div_pos hmZ hZ₀_pos
      have hqM : q ≤ M := Nat.div_le_div_right hmhi
      let j := Nat.log 2 q
      have hjJ : j < J := Nat.lt_succ_of_le (Nat.log_mono_right hqM)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hbad⟩⟩
      · have h1 : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
        exact (Nat.mul_le_mul_left Z₀ h1).trans (Nat.mul_div_le m Z₀)
      · have h2 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) q
        have h3 : q + 1 ≤ 2 ^ (j + 1) := h2
        have h4 : m < Z₀ * (q + 1) := Nat.lt_mul_div_succ m hZ₀_pos
        have h5 : Z₀ * 2 ^ (j + 1) = 2 * (Z₀ * 2 ^ j) := by ring
        nlinarith
  have hcard : (((Finset.Icc 1 (6 * Y ^ 2 + 4)).filter badQuadTarget).card : ℝ) ≤
      (Z₀ : ℝ) + ∑ j ∈ Finset.range J,
        (((Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget).card : ℝ) := by
    have h1 : ((Finset.Icc 1 (6 * Y ^ 2 + 4)).filter badQuadTarget).card ≤
        Z₀ + ∑ j ∈ Finset.range J,
          ((Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget).card := by
      refine (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_range]
      exact Nat.add_le_add_left Finset.card_biUnion_le _
    exact_mod_cast h1
  have hsum_dyad : (∑ j ∈ Finset.range J,
      (((Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget).card : ℝ)) ≤
      (3 * Cw) * (r / (r - 1)) * (7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) := by
    have hterm : ∀ j ∈ Finset.range J,
        (((Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget).card : ℝ) ≤
          ((3 * Cw) * (Z₀ : ℝ) ^ (41 / 100 : ℝ)) * r ^ j := by
      intro j _
      have hge : Z₀ ≤ Z₀ * 2 ^ j := Nat.le_mul_of_pos_right Z₀ (by positivity)
      refine (hdyad (Z₀ * 2 ^ j) hge).trans_eq ?_
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg Z₀) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        mul_comm (j : ℝ) (41 / 100 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      dsimp [r]
      ring
    have hgeom := sum_geom_rpow_le hr1 J
    have hrJ : r ^ J = r * r ^ (Nat.log 2 M) := by dsimp [J]; rw [pow_succ']
    have hpowM : r ^ (Nat.log 2 M) ≤ (M : ℝ) ^ (41 / 100 : ℝ) := by
      have h1 : (2 ^ Nat.log 2 M : ℕ) ≤ M := Nat.pow_log_le_self 2 (by omega)
      have h1R : ((2 : ℝ) ^ (Nat.log 2 M)) ≤ (M : ℝ) := by exact_mod_cast h1
      calc
        r ^ (Nat.log 2 M) = ((2 : ℝ) ^ (Nat.log 2 M)) ^ (41 / 100 : ℝ) := by
          dsimp [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (M : ℝ) ^ (41 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h1R (by norm_num)
    have hZ0M : (Z₀ : ℝ) ^ (41 / 100 : ℝ) * (M : ℝ) ^ (41 / 100 : ℝ) ≤
        (7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg Z₀) (Nat.cast_nonneg M)]
      have hZM : Z₀ * M ≤ 7 * Y ^ 2 := by
        have h1 : Z₀ * M ≤ 6 * Y ^ 2 + 4 := Nat.mul_div_le (6 * Y ^ 2 + 4) Z₀
        nlinarith
      have hZMR : (Z₀ : ℝ) * (M : ℝ) ≤ 7 * (Y : ℝ) ^ 2 := by exact_mod_cast hZM
      calc
        ((Z₀ : ℝ) * (M : ℝ)) ^ (41 / 100 : ℝ) ≤ (7 * (Y : ℝ) ^ 2) ^ (41 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hZMR (by norm_num)
        _ = (7 : ℝ) ^ (41 / 100 : ℝ) * ((Y : ℝ) ^ (2 : ℕ)) ^ (41 / 100 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) := by
          rw [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul hY0.le]
          norm_num
    have hrsub : 0 < r - 1 := by linarith
    calc
      (∑ j ∈ Finset.range J,
          (((Finset.Icc (Z₀ * 2 ^ j) (2 * (Z₀ * 2 ^ j))).filter badQuadTarget).card : ℝ))
        ≤ ∑ j ∈ Finset.range J, ((3 * Cw) * (Z₀ : ℝ) ^ (41 / 100 : ℝ)) * r ^ j :=
          Finset.sum_le_sum hterm
      _ = ((3 * Cw) * (Z₀ : ℝ) ^ (41 / 100 : ℝ)) * ∑ j ∈ Finset.range J, r ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ ((3 * Cw) * (Z₀ : ℝ) ^ (41 / 100 : ℝ)) * (r ^ J / (r - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (3 * Cw) * (r / (r - 1)) * ((Z₀ : ℝ) ^ (41 / 100 : ℝ) * r ^ (Nat.log 2 M)) := by
          rw [hrJ]; ring
      _ ≤ (3 * Cw) * (r / (r - 1)) * ((Z₀ : ℝ) ^ (41 / 100 : ℝ) * (M : ℝ) ^ (41 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowM (by positivity)) (by positivity)
      _ ≤ (3 * Cw) * (r / (r - 1)) * ((7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ0M (by positivity)
      _ = _ := by ring
  have hZ0_rpow : (Z₀ : ℝ) ≤ (Z₀ : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) := by
    have h1 := Real.one_le_rpow hY1 (show (0 : ℝ) ≤ 41 / 50 by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) Z₀]
  calc
    (((Finset.Icc 1 (6 * Y ^ 2 + 4)).filter badQuadTarget).card : ℝ)
      ≤ (Z₀ : ℝ) + (3 * Cw) * (r / (r - 1)) * (7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) :=
        hcard.trans (add_le_add le_rfl hsum_dyad)
    _ ≤ (Z₀ : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) +
        (3 * Cw) * (r / (r - 1)) * (7 : ℝ) ^ (41 / 100 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) :=
        (add_le_add hZ0_rpow le_rfl)
    _ = C * (Y : ℝ) ^ (41 / 50 : ℝ) := by dsimp [C]; ring

end
end Conjectures.Cuts.Task7eeced9c3a796e8d52ae26bf_aux

theorem Conjectures.Cuts.Task7eeced9c3a796e8d52ae26bf :
    let x2 : ℕ → Prop := fun (x2 : ℕ) => ¬((x2 = (1 : ℕ) ∨ (3 : ℕ) ∣ x2) ∧ Nat.Prime ((6 : ℕ) * x2 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 + (1 : ℕ))) ∧ ¬{x3 ∈ Finset.range x2 | Nat.Prime ((6 : ℕ) * x3 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc (1 : ℕ) (x5 ^ (2 : ℕ)) | x7.sqrt ^ (2 : ℕ) = x7 ∧ x2 x7}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3) := by
  classical
  dsimp only
  obtain ⟨C, hC, Y₀, hpref⟩ := Conjectures.Cuts.Task7eeced9c3a796e8d52ae26bf_aux.badQuadTarget_prefix_bound
  have hlim : Filter.Tendsto (fun Y : ℕ => (Y : ℝ) ^ (2 / 25 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 25)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop C)
  refine ⟨1 / 10, by norm_num, by norm_num, max (max Y₀ Y₁) 1, ?_⟩
  intro Y hY
  have hYY₀ : Y₀ ≤ Y := (le_max_left Y₀ Y₁).trans ((le_max_left _ 1).trans hY)
  have hYY₁ : Y₁ ≤ Y := (le_max_right Y₀ Y₁).trans ((le_max_left _ 1).trans hY)
  have hY1 : 1 ≤ Y := (le_max_right _ 1).trans hY
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let S := {x7 ∈ Finset.Icc 1 (Y ^ 2) |
    x7.sqrt ^ 2 = x7 ∧
    ¬((x7 = 1 ∨ 3 ∣ x7) ∧ Nat.Prime (6 * x7 + 1) ∧ Nat.Prime (2 * x7 + 1)) ∧
    ¬{x3 ∈ Finset.range x7 |
      Nat.Prime (6 * x3 + 5) ∧ Nat.Prime (6 * (x7 - 1 - x3) + 5)}.Nonempty}
  let T := (Finset.Icc 1 (6 * Y ^ 2 + 4)).filter
    Conjectures.Cuts.Task7eeced9c3a796e8d52ae26bf_aux.badQuadTarget
  have hmap : Set.MapsTo (fun m : ℕ => 6 * m + 4) (S : Set ℕ) T := by
    intro m hm
    obtain ⟨hmI, hsq, _, hno⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmY2⟩ := Finset.mem_Icc.mp hmI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    refine ⟨m.sqrt, ?_, ?_, ?_⟩
    · by_contra h0
      have : m.sqrt = 0 := by omega
      rw [this] at hsq; norm_num at hsq; omega
    · dsimp only; rw [hsq]
    · rw [hsq]; exact hno
  have hinj : Set.InjOn (fun m : ℕ => 6 * m + 4) (S : Set ℕ) := by
    intro a _ b _ heq
    dsimp only at heq
    omega
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun m => 6 * m + 4) hmap hinj
  have hC_le : C ≤ (Y : ℝ) ^ (2 / 25 : ℝ) := hY₁ Y hYY₁
  calc
    (S.card : ℝ) ≤ (T.card : ℝ) := hcard
    _ ≤ C * (Y : ℝ) ^ (41 / 50 : ℝ) := hpref Y hYY₀
    _ ≤ (Y : ℝ) ^ (2 / 25 : ℝ) * (Y : ℝ) ^ (41 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hY0.le _)
    _ = (Y : ℝ) ^ ((1 : ℝ) - 1 / 10) := by
      rw [← Real.rpow_add hY0]; norm_num

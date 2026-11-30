import Mathlib
import Conjectures.Goldbach.FrontierNoSiegelZero
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.VinogradovPolylogMinorSaving

section
open Finset BigOperators Filter Topology

namespace PrimorialTail

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, (0 : ℝ) ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hgs : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma sum_Icc_telescope (g : ℕ → ℝ) (a m : ℕ) (ha : 1 ≤ a) :
    (∑ n ∈ Finset.Icc a (a + m - 1), (g (n + 1) - g n)) = g (a + m) - g a := by
  induction m with
  | zero =>
    have hE : Finset.Icc a (a + 0 - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hE]; simp
  | succ m ih =>
    have hIcc : Finset.Icc a (a + (m + 1) - 1) = insert (a + m) (Finset.Icc a (a + m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have hsucc : a + m + 1 = a + (m + 1) := by omega
    rw [hsucc]
    ring

noncomputable def primorial (y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p

lemma primorial_pos (y : ℕ) : 0 < primorial y := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma primorial_squarefree (y : ℕ) : Squarefree (primorial y) := by
  unfold primorial
  have h : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Squarefree (∏ p ∈ s, p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hprim
      rw [Finset.prod_insert ha]
      have hap : Nat.Prime a := hprim a (Finset.mem_insert_self a s)
      have hs : Squarefree (∏ p ∈ s, p) :=
        ih fun p hp => hprim p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpp : Nat.Prime p := hprim p (Finset.mem_insert_of_mem hp)
        have hne : a ≠ p := fun he => ha (he ▸ hp)
        exact hap.coprime_iff_not_dvd.mpr fun hdvd =>
          hne ((hpp.eq_one_or_self_of_dvd a hdvd).resolve_left hap.ne_one)
      exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, hs⟩
  exact h _ fun p hp => (Finset.mem_filter.mp hp).2

lemma two_dvd_primorial {y : ℕ} (hy : 2 ≤ y) : 2 ∣ primorial y := by
  unfold primorial
  refine Finset.dvd_prod_of_mem _ ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hy⟩, Nat.prime_two⟩

lemma primorial_even {y : ℕ} (hy : 2 ≤ y) : Even (primorial y) :=
  even_iff_two_dvd.mpr (two_dvd_primorial hy)

lemma theta_nat_eq_sum (y : ℕ) :
    Chebyshev.theta (y : ℝ) = ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [Chebyshev.theta]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_natCast]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩⟩

lemma primorial_le_exp_two (y : ℕ) : (primorial y : ℝ) ≤ Real.exp (2 * (y : ℝ)) := by
  have hpos : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
  rw [← Real.log_le_iff_le_exp hpos]
  unfold primorial
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)]
  rw [← theta_nat_eq_sum]
  have h1 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y)
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg y))

lemma prod_prime_div_sub_one_le (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) ≤ (y : ℝ) := by
  have hsub : (Finset.Icc 1 y).filter Nat.Prime ⊆ Finset.Icc 2 y := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨h2.two_le, (Finset.mem_Icc.mp h1).2⟩
  have hge1 : ∀ k ∈ Finset.Icc 2 y, (1 : ℝ) ≤ (k : ℝ) / ((k : ℝ) - 1) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [one_le_div (by linarith)]
    linarith
  have hprod_le :
      (∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ k ∈ Finset.Icc 2 y, (k : ℝ) / ((k : ℝ) - 1) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 2 y \ (Finset.Icc 1 y).filter Nat.Prime,
        (k : ℝ) / ((k : ℝ) - 1) :=
      one_le_prod_real _ _ fun k hk => hge1 k (Finset.mem_sdiff.mp hk).1
    have h2 : (0 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp => (zero_le_one.trans (hge1 p (hsub hp)))
    nlinarith
  refine hprod_le.trans_eq ?_
  clear hsub hge1 hprod_le
  induction y with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih (by omega)]
      have hsub : ((r + 2 : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hsub, div_mul_cancel₀ _ hr]

lemma sum_inv_totient_divisors_eq (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ d ∈ (∏ p ∈ s, p).divisors, (1 : ℝ) / (d.totient : ℝ)) =
      ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpp := hsp p hp
      have hne : a ≠ p := fun he => ha (he ▸ hp)
      exact hap.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hpp.eq_one_or_self_of_dvd a hd).resolve_left hap.ne_one)
    have hprod_pos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hsp p hp).pos
    have hbij :
        (∑ d ∈ (a * ∏ p ∈ s, p).divisors, (1 : ℝ) / (d.totient : ℝ)) =
          ∑ x ∈ a.divisors ×ˢ (∏ p ∈ s, p).divisors, (1 : ℝ) / ((x.1 * x.2).totient : ℝ) := by
      symm
      refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_
      · intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx)
          (Nat.dvd_of_mem_divisors hy), mul_ne_zero hap.ne_zero hprod_pos.ne'⟩
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
        obtain ⟨hx1, hy1⟩ := Finset.mem_product.mp h1
        obtain ⟨hx2, hy2⟩ := Finset.mem_product.mp h2
        have hx1d : x₁ ∣ a := Nat.dvd_of_mem_divisors hx1
        have hx2d : x₂ ∣ a := Nat.dvd_of_mem_divisors hx2
        have hy1d : y₁ ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_divisors hy1
        have hy2d : y₂ ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_divisors hy2
        have hc12 : Nat.Coprime x₁ y₂ := (hcop.coprime_dvd_left hx1d).coprime_dvd_right hy2d
        have hc21 : Nat.Coprime x₂ y₁ := (hcop.coprime_dvd_left hx2d).coprime_dvd_right hy1d
        have hx12 : x₁ ∣ x₂ := hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x₁ y₁)
        have hx21 : x₂ ∣ x₁ := hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right x₂ y₂)
        have hxeq : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
        have hx1pos : 0 < x₁ := Nat.pos_of_mem_divisors hx1
        have hyeq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx1pos (hxeq ▸ heq)
        exact Prod.ext hxeq hyeq
      · intro d hd
        have hdvd := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        let x := Nat.gcd d a
        let y := Nat.gcd d (∏ p ∈ s, p)
        have hxy_eq : x * y = d := by
          have h := hcop.gcd_mul d
          have hg : Nat.gcd d (a * ∏ p ∈ s, p) = d := Nat.gcd_eq_left hdvd
          rw [hg] at h
          exact h.symm
        refine ⟨(x, y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, hap.ne_zero⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d _, hprod_pos.ne'⟩⟩, hxy_eq⟩
      · intro _ _; rfl
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hbij, Finset.sum_product]
    have hmul :
        (∑ x ∈ a.divisors, ∑ y ∈ (∏ p ∈ s, p).divisors, (1 : ℝ) / ((x * y).totient : ℝ)) =
        (∑ x ∈ a.divisors, (1 : ℝ) / (x.totient : ℝ)) *
          (∑ y ∈ (∏ p ∈ s, p).divisors, (1 : ℝ) / (y.totient : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : Nat.Coprime x y :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hy)
      rw [Nat.totient_mul hxy, Nat.cast_mul]
      ring
    rw [hmul, ih hsp, hap.divisors, Finset.sum_pair hap.ne_one.symm]
    rw [Nat.totient_one, Nat.totient_prime hap]
    have ha1 : (a : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hap.two_le
      linarith
    rw [Nat.cast_sub hap.one_le, Nat.cast_one]
    field_simp [ha1]
    ring

lemma sum_inv_totient_primorial_le (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ (primorial y).divisors, (1 : ℝ) / (d.totient : ℝ)) ≤ (y : ℝ) := by
  unfold primorial
  rw [sum_inv_totient_divisors_eq _ (fun p hp => (Finset.mem_filter.mp hp).2)]
  exact prod_prime_div_sub_one_le y hy

lemma prod_prime_factorization_eq {y n : ℕ} (hn1 : 1 ≤ n) (hny : n ≤ y) :
    (∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ (n.factorization p)) = n := by
  have hn0 : n ≠ 0 := by omega
  have hfac : n.factorization.prod (fun p k => p ^ k) = n := by
    have hm_ne : n.factorization.prod (fun p k => p ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hfeq : (n.factorization.prod (fun p k => p ^ k)).factorization = n.factorization :=
      Nat.factorization_prod_pow_eq_self fun p hp => Nat.prime_of_mem_primeFactors hp
    exact Nat.factorization_inj hm_ne hn0 hfeq
  have hsupp : n.factorization.support ⊆ (Finset.Icc 1 y).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le.trans hny⟩, hp_prime⟩
  conv_rhs => rw [← hfac, Finsupp.prod]
  symm
  exact Finset.prod_subset hsupp fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

lemma harmonic_le_prod_primes (y : ℕ) :
    (∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  let P := (Finset.Icc 1 y).filter Nat.Prime
  have hstep : ∀ (n : ℕ), 1 ≤ n → n ≤ y →
      (1 : ℝ) / (n : ℝ) =
        ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ (n.factorization p)) := by
    intro n hn1 hny
    have hprod_eq : (∏ p ∈ P, p ^ (n.factorization p)) = n := prod_prime_factorization_eq hn1 hny
    have hcast : (n : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (n.factorization p)) := by
      conv_lhs => rw [← hprod_eq]
      push_cast
      rfl
    rw [hcast, Finset.prod_div_distrib, Finset.prod_const_one]
  have hgeom : ∀ p ∈ P,
      (∑ e ∈ Finset.range (y + 1), (1 : ℝ) / ((p : ℝ) ^ e)) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have hr1 : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right; linarith
    have hsum : (∑ e ∈ Finset.range (y + 1), (1 : ℝ) / ((p : ℝ) ^ e)) =
        ∑ e ∈ Finset.range (y + 1), ((p : ℝ)⁻¹) ^ e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [one_div, inv_pow]
    rw [hsum, geom_sum_eq hr1.ne]
    have hden : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hr1
    have hnum : 0 ≤ ((p : ℝ)⁻¹) ^ (y + 1) := pow_nonneg hr0 _
    have h1 : (((p : ℝ)⁻¹) ^ (y + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - ((p : ℝ)⁻¹) ^ (y + 1)) / (1 - (p : ℝ)⁻¹) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    calc
      (1 - ((p : ℝ)⁻¹) ^ (y + 1)) / (1 - (p : ℝ)⁻¹)
        ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right (by linarith) hden.le
      _ = (p : ℝ) / ((p : ℝ) - 1) := by
          field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
  have hprod_le :
      (∏ p ∈ P, ∑ e ∈ Finset.range (y + 1), (1 : ℝ) / ((p : ℝ) ^ e)) ≤
        ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) :=
    prod_le_prod_real P _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  let f : ℕ → (p : ℕ) → p ∈ P → ℕ := fun n p _ => n.factorization p
  have hmaps : ∀ n ∈ Finset.Icc 1 y,
      f n ∈ P.pi (fun _ => Finset.range (y + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have hny : n ≤ y := (Finset.mem_Icc.mp hn).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hpow : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hpp.one_lt
    dsimp [f]
    omega
  have hinj : Set.InjOn f (Finset.Icc 1 y : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Finset.mem_Icc.mp hn₁
    have h2 := Finset.mem_Icc.mp hn₂
    rw [← prod_prime_factorization_eq h1.1 h1.2, ← prod_prime_factorization_eq h2.1 h2.2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := congrFun (congrFun heq p) hp
    dsimp [f] at this
    rw [this]
  calc
    (∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 y, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f n p.1 p.2)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have h1 := Finset.mem_Icc.mp hn
        rw [hstep n h1.1 h1.2, ← Finset.prod_attach P (fun p => (1 : ℝ) / ((p : ℝ) ^ (n.factorization p)))]
    _ = ∑ g ∈ (Finset.Icc 1 y).image f, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (g p.1 p.2)) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ ∑ g ∈ P.pi (fun _ => Finset.range (y + 1)),
          ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (g p.1 p.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        intro g hg
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hg
        exact hmaps n hn

lemma log_le_harmonic (y : ℕ) (hy : 1 ≤ y) :
    Real.log (y : ℝ) ≤ ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) := by
  have h1 : ∀ k ∈ Finset.Icc 1 (y - 1),
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [← Real.log_div (by positivity) hkp.ne']
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
    refine h.trans_eq ?_
    push_cast
    field_simp [hkp.ne']
    ring
  have htel :
      (∑ k ∈ Finset.Icc 1 (y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) =
        Real.log (y : ℝ) := by
    have h := sum_Icc_telescope (fun k : ℕ => Real.log (k : ℝ)) 1 (y - 1) le_rfl
    have h1y : 1 + (y - 1) = y := by omega
    rw [h1y, Nat.cast_one, Real.log_one, sub_zero] at h
    exact h
  rw [← htel]
  calc
    (∑ k ∈ Finset.Icc 1 (y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 (y - 1), (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum h1
    _ ≤ ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.sub_le y 1)) (fun _ _ _ => by positivity)

lemma abel_sum_Ioc (S f : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    (∑ n ∈ Finset.Ioc a b, (S n - S (n - 1)) * f n) =
      S b * f b - S a * f (a + 1) +
        ∑ n ∈ Finset.Icc (a + 1) (b - 1), S n * (f n - f (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - (a + 1), by omega⟩
  clear hab
  induction m with
  | zero =>
    have hIoc : Finset.Ioc a (a + 1 + 0) = {a + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have hIcc : Finset.Icc (a + 1) (a + 1 + 0 - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIoc, hIcc]
    simp
    ring
  | succ m ih =>
    have hIoc : Finset.Ioc a (a + 1 + (m + 1)) =
        insert (a + 1 + (m + 1)) (Finset.Ioc a (a + 1 + m)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIcc : Finset.Icc (a + 1) (a + 1 + (m + 1) - 1) =
        insert (a + 1 + m) (Finset.Icc (a + 1) (a + 1 + m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [ih]
    have hsub : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
    have hsucc : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
    rw [hsub, hsucc]
    ring

lemma theta_diff_eq (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if Nat.Prime n then Real.log (n : ℝ) else 0 := by
  rw [theta_nat_eq_sum n, theta_nat_eq_sum (n - 1)]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  by_cases hp : Nat.Prime n
  · simp only [hp, ite_true]
    rw [Finset.sum_insert (by simp [Finset.mem_filter, Finset.mem_Icc]; omega)]
    ring
  · simp only [hp, ite_false, sub_self]

lemma eventually_theta_ge_half :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 2 ≤ Chebyshev.theta (n : ℝ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 40)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop (10 : ℕ),
    tendsto_natCast_atTop_atTop.eventually hlog,
    hpow.eventually_ge_atTop 40] with n hn hl hp
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hl' : Real.log (n : ℝ) ≤ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hlog_pos,
      abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hl
  have hsqrt : Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
  have h34 : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have h34_le : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) / 40 := by
    have h40 : (40 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := hp
    have h := mul_le_mul_of_nonneg_left h40 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
    rw [h34] at h
    linarith
  have hterm : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 20 := by
    calc
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        ≤ 2 * Real.sqrt (n : ℝ) * ((1 / 40 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl' (by positivity)
      _ = (1 / 20 : ℝ) * (Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (1 / 20 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt]
      _ ≤ (1 / 20 : ℝ) * ((n : ℝ) / 40) := mul_le_mul_of_nonneg_left h34_le (by norm_num)
      _ ≤ (n : ℝ) / 20 := by linarith
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 20 := by
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hsq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
    nlinarith [hterm, hlog_pos]
  have hge := Chebyshev.theta_ge n
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [hge, hterm, hlog1, hlog2]

lemma reciprocal_primes_Ioc_lower :
    ∃ A : ℕ, ∀ a b : ℕ, A ≤ a → a + 2 ≤ b →
      (1 / 2 : ℝ) * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 2 : ℕ) : ℝ))) -
        (2 : ℝ) / Real.log (a : ℝ) ≤
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp eventually_theta_ge_half
  refine ⟨max A₀ 10, ?_⟩
  intro a b ha hab
  have ha10 : 10 ≤ a := (le_max_right A₀ 10).trans ha
  have haA : A₀ ≤ a := (le_max_left A₀ 10).trans ha
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))
  have hf_anti : ∀ n : ℕ, 3 ≤ n → f (n + 1) ≤ f n := by
    intro n hn
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) h1
    exact mul_le_mul h1 h2 hln.le (by positivity)
  have hsum_eq :
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ∑ n ∈ Finset.Ioc a b,
          (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) * f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [theta_diff_eq n hn1]
    by_cases hp : Nat.Prime n
    · simp only [hp, ite_true]
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
      have hlp : (Real.log (n : ℝ)) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      dsimp [f]
      field_simp [hnp.ne', hlp]
    · simp [hp]
  rw [hsum_eq, abel_sum_Ioc (fun n => Chebyshev.theta (n : ℝ)) f (by omega)]
  have hmid :
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc (a + 1) (b - 1), (n : ℝ) * (f n - f (n + 1)) ≤
        ∑ n ∈ Finset.Icc (a + 1) (b - 1), Chebyshev.theta (n : ℝ) * (f n - f (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : a + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hth : (n : ℝ) / 2 ≤ Chebyshev.theta (n : ℝ) := hA₀ n (by omega)
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n (by omega))
    have := mul_le_mul_of_nonneg_right hth hdiff
    linarith
  have hident :
      (∑ n ∈ Finset.Icc (a + 1) (b - 1), (n : ℝ) * (f n - f (n + 1))) =
        ((a + 1 : ℕ) : ℝ) * f (a + 1) - ((b - 1 : ℕ) : ℝ) * f b +
          ∑ n ∈ Finset.Icc (a + 2) (b - 1), f n := by
    have h := abel_sum_Ioc (fun n : ℕ => (n : ℝ)) f (a := a) (b := b) (by omega)
    have hIoc_eq :
        (∑ n ∈ Finset.Ioc a b, ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * f n) =
          f (a + 1) + (∑ n ∈ Finset.Icc (a + 2) (b - 1), f n) + f b := by
      have hterm : ∀ n ∈ Finset.Ioc a b, ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * f n = f n := by
        intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        rw [Nat.cast_sub hn1, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hsplit : Finset.Ioc a b = insert (a + 1) (insert b (Finset.Icc (a + 2) (b - 1))) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
      ring
    rw [hIoc_eq] at h
    have ha1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [ha1, hb1]
    linarith
  have hloglog :
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 2 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Icc (a + 2) (b - 1), f n := by
    have hstep : ∀ n ∈ Finset.Icc (a + 2) (b - 1),
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ f n := by
      intro n hn
      have hn3 : 3 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by push_cast; linarith)
      rw [← Real.log_div hln1.ne' hln.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hln1 hln)
      have h2 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        rw [← Real.log_div (by positivity) (by linarith)]
        have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
        refine h3.trans_eq ?_
        push_cast; field_simp [(show (n : ℝ) ≠ 0 by linarith)]; ring
      have h4 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 ≤ f n := by
        rw [show Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) by
            field_simp [hln.ne']]
        dsimp [f]
        rw [div_le_iff₀ hln, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hln.ne', mul_one, ← one_div]
        exact h2
      exact h1.trans h4
    have htel :
        (∑ n ∈ Finset.Icc (a + 2) (b - 1),
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) =
          Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 2 : ℕ) : ℝ)) := by
      have h := sum_Icc_telescope (fun n : ℕ => Real.log (Real.log (n : ℝ))) (a + 2) (b - (a + 2)) (by omega)
      have hEq : a + 2 + (b - (a + 2)) = b := by omega
      rwa [hEq] at h
    rw [← htel]
    exact Finset.sum_le_sum hstep
  have hSb : ((b - 1 : ℕ) : ℝ) * f b / 2 ≤ Chebyshev.theta (b : ℝ) * f b := by
    have hth : (b : ℝ) / 2 ≤ Chebyshev.theta (b : ℝ) := hA₀ b (by omega)
    have hfb : 0 ≤ f b := by
      dsimp [f]
      have : (0 : ℝ) ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
      positivity
    have hble : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
    nlinarith [mul_le_mul_of_nonneg_right hth hfb]
  have hSa : Chebyshev.theta (a : ℝ) * f (a + 1) ≤ (2 : ℝ) / Real.log (a : ℝ) := by
    have haR : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha10
    have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
    have hla1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hth : Chebyshev.theta (a : ℝ) ≤ 2 * (a : ℝ) := by
      have h4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
      exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg a)).trans
        (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg a))
    have hfa : f (a + 1) ≤ (1 : ℝ) / ((a : ℝ) * Real.log (a : ℝ)) := by
      dsimp [f]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (by push_cast; linarith) hla1 hla.le (by positivity)
    have hfa0 : 0 ≤ f (a + 1) := by dsimp [f]; positivity
    calc
      Chebyshev.theta (a : ℝ) * f (a + 1)
        ≤ (2 * (a : ℝ)) * ((1 : ℝ) / ((a : ℝ) * Real.log (a : ℝ))) :=
          mul_le_mul hth hfa hfa0 (by positivity)
      _ = (2 : ℝ) / Real.log (a : ℝ) := by
          field_simp [(show (a : ℝ) ≠ 0 by linarith), hla.ne']
  have hfa1_pos : 0 ≤ ((a + 1 : ℕ) : ℝ) * f (a + 1) := by
    dsimp [f]
    have : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (a + 1)
    positivity
  linarith [hmid, hident, hloglog, hSb, hSa, hfa1_pos]

lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 2 ≤ a) :
    (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ (1 : ℝ) / ((a : ℝ) - 1) := by
  have hterm : ∀ n ∈ Finset.Ioc a b,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) = (1 : ℝ) / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith), (show (n : ℝ) ≠ 0 by linarith)]
      ring
    rw [h1]
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith
  calc
    (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ (1 : ℝ) / ((a : ℝ) - 1) := by
        by_cases hab : b ≤ a
        · have hE : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hE, Finset.sum_empty]
          have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          exact div_nonneg zero_le_one (by linarith)
        · have htel :
              (∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ))) =
                (1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ) := by
            obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - (a + 1), by omega⟩
            clear hab hterm
            induction m with
            | zero =>
              have hIoc : Finset.Ioc a (a + 1 + 0) = {a + 1} := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [hIoc, Finset.sum_singleton]
              have : a + 1 + 0 - 1 = a := by omega
              rw [this]
            | succ m ih =>
              have hIoc : Finset.Ioc a (a + 1 + (m + 1)) =
                  insert (a + 1 + (m + 1)) (Finset.Ioc a (a + 1 + m)) := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
              have : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
              rw [this]
              ring
          rw [htel]
          have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have h1 : (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / ((a : ℝ) - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          have h2 : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
          linarith

lemma elem_symm_lower (B : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ B, 0 ≤ w x) (r : ℕ) (hr : 2 ≤ r) :
    let U := ∑ x ∈ B, w x
    let V := ∑ x ∈ B, (w x) ^ 2
    U ^ r - ((r * (r - 1) / 2 : ℕ) : ℝ) * V * U ^ (r - 2) ≤
      (r.factorial : ℝ) * ∑ S ∈ B.powersetCard r, ∏ x ∈ S, w x := by
  classical
  intro U V
  let T := Fintype.piFinset (fun _ : Fin r => B)
  have hpow : U ^ r = ∑ g ∈ T, ∏ i : Fin r, w (g i) := by
    have h := Finset.prod_univ_sum (t := fun _ : Fin r => B) (f := fun _ x => w x)
    simpa [U, T, Finset.prod_const, Fintype.card_fin] using h
  let Tinj := T.filter (fun g => Function.Injective g)
  let Tcol := T.filter (fun g => ¬ Function.Injective g)
  have hsplit : U ^ r = (∑ g ∈ Tinj, ∏ i : Fin r, w (g i)) + ∑ g ∈ Tcol, ∏ i : Fin r, w (g i) := by
    rw [hpow, ← Finset.sum_filter_add_sum_filter_not T (fun g => Function.Injective g)]
  let pairs := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = r * (r - 1) / 2 := by
    have hcard : 2 * pairs.card = r * (r - 1) := by
      let rev : Fin r × Fin r → Fin r × Fin r := fun p => (p.2, p.1)
      let pairs' := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.2 < p.1)
      have hdisj : Disjoint pairs pairs' := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2
      have hunion : pairs ∪ pairs' = (Finset.univ : Finset (Fin r)).offDiag := by
        ext ⟨i, j⟩
        simp only [pairs, pairs', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_offDiag]
        exact ⟨fun h => h.elim ne_of_lt (fun h' => (ne_of_lt h').symm), lt_or_gt_of_ne⟩
      have hbij : pairs'.card = pairs.card := by
        refine Finset.card_bij (fun p _ => rev p) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h
          ext <;> simp [rev] at h <;> tauto
        · intro p hp
          exact ⟨rev p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
            by ext <;> rfl⟩
      have hoff : (Finset.univ : Finset (Fin r)).offDiag.card = r * r - r := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have h2 : pairs.card + pairs'.card = r * r - r := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hoff]
      rw [hbij] at h2
      have hrr : r * (r - 1) = r * r - r := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    omega
  have hcol_le :
      (∑ g ∈ Tcol, ∏ i : Fin r, w (g i)) ≤ (pairs.card : ℝ) * V * U ^ (r - 2) := by
    have hpoint : ∀ g ∈ Tcol,
        ∏ i : Fin r, w (g i) ≤
          ∑ p ∈ pairs, if g p.1 = g p.2 then ∏ i : Fin r, w (g i) else 0 := by
      intro g hg
      have hgT : g ∈ T := (Finset.mem_filter.mp hg).1
      have hnotinj : ¬ Function.Injective g := (Finset.mem_filter.mp hg).2
      have hprod0 : 0 ≤ ∏ i : Fin r, w (g i) :=
        Finset.prod_nonneg fun i _ => hw _ (Fintype.mem_piFinset.mp hgT i)
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        calc
          ∏ k : Fin r, w (g k)
            = if g (i, j).1 = g (i, j).2 then ∏ k : Fin r, w (g k) else 0 := by simp [hij]
          _ ≤ ∑ p ∈ pairs, if g p.1 = g p.2 then ∏ k : Fin r, w (g k) else 0 :=
              Finset.single_le_sum (f := fun p : Fin r × Fin r =>
                if g p.1 = g p.2 then ∏ k : Fin r, w (g k) else 0)
                (fun p _ => by split_ifs <;> [exact hprod0; exact le_rfl]) hp
      · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        calc
          ∏ k : Fin r, w (g k)
            = if g (j, i).1 = g (j, i).2 then ∏ k : Fin r, w (g k) else 0 := by simp [hij.symm]
          _ ≤ ∑ p ∈ pairs, if g p.1 = g p.2 then ∏ k : Fin r, w (g k) else 0 :=
              Finset.single_le_sum (f := fun p : Fin r × Fin r =>
                if g p.1 = g p.2 then ∏ k : Fin r, w (g k) else 0)
                (fun p _ => by split_ifs <;> [exact hprod0; exact le_rfl]) hp
    have hpair_eq : ∀ p ∈ pairs,
        (∑ g ∈ T, if g p.1 = g p.2 then ∏ i : Fin r, w (g i) else 0) = V * U ^ (r - 2) := by
      intro ⟨i, j⟩ hp
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hp).2
      let rest : Finset (Fin r) := (Finset.univ.erase i).erase j
      have hrest_card : rest.card = r - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      let T' := Fintype.piFinset (fun _ : rest => B)
      let embed : ℕ × (rest → ℕ) → (Fin r → ℕ) := fun ⟨x, h⟩ k =>
        if hk : k = i then x else if hk' : k = j then x else h ⟨k, by
          simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨hk', hk⟩⟩
      have hbij :
          (∑ g ∈ T.filter (fun g => g i = g j), ∏ k : Fin r, w (g k)) =
            ∑ p ∈ B ×ˢ T', (w p.1) ^ 2 * ∏ k : rest, w (p.2 k) := by
        symm
        refine Finset.sum_bij (fun p _ => embed p) ?_ ?_ ?_ ?_
        · intro ⟨x, h⟩ hp'
          obtain ⟨hx, hh⟩ := Finset.mem_product.mp hp'
          rw [Finset.mem_filter]
          refine ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
          · dsimp [embed]
            split_ifs
            · exact hx
            · exact hx
            · exact Fintype.mem_piFinset.mp hh _
          · dsimp [embed]; simp [hij.symm]
        · intro ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ _ heq
          have hx : x₁ = x₂ := by
            have := congrFun heq i
            dsimp [embed] at this; simp at this; exact this
          have hh : h₁ = h₂ := by
            funext ⟨k, hk⟩
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have := congrFun heq k
            dsimp [embed] at this; simp [hki, hkj] at this; exact this
          exact Prod.ext hx hh
        · intro g hg
          obtain ⟨hgT, hgigj⟩ := Finset.mem_filter.mp hg
          refine ⟨(g i, fun k => g k.1), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hgT i,
            Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hgT k.1⟩, ?_⟩
          funext k
          dsimp [embed]
          split_ifs with h1 h2
          · rw [h1]
          · rw [h2, hgigj]
          · rfl
        · intro ⟨x, h⟩ _
          have huniv : (Finset.univ : Finset (Fin r)) = insert i (insert j rest) := by
            ext k
            simp only [rest, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
            by_cases h1 : k = i
            · exact Or.inl h1
            · by_cases h2 : k = j
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
          rw [huniv, Finset.prod_insert (by simp [rest, hij]),
            Finset.prod_insert (by simp [rest])]
          have he1 : embed (x, h) i = x := by simp [embed]
          have he2 : embed (x, h) j = x := by simp [embed, hij.symm]
          rw [he1, he2, ← mul_assoc, ← sq]
          congr 1
          rw [← Finset.prod_attach rest (fun k => w (embed (x, h) k))]
          refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [embed, hki, hkj]
      rw [← Finset.sum_filter, hbij, Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hT' : (∑ h ∈ T', ∏ k : rest, w (h k)) = U ^ (r - 2) := by
        have h := Finset.prod_univ_sum (t := fun _ : rest => B) (f := fun _ x => w x)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hrest_card] at h
        exact h.symm
      rw [hT']
    calc
      (∑ g ∈ Tcol, ∏ i : Fin r, w (g i))
        ≤ ∑ g ∈ Tcol, ∑ p ∈ pairs, if g p.1 = g p.2 then ∏ i : Fin r, w (g i) else 0 :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ g ∈ T, ∑ p ∈ pairs, if g p.1 = g p.2 then ∏ i : Fin r, w (g i) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g hg _ => Finset.sum_nonneg fun p _ => by
              split_ifs
              · exact Finset.prod_nonneg fun i _ => hw _ (Fintype.mem_piFinset.mp hg i)
              · exact le_rfl)
      _ = ∑ p ∈ pairs, ∑ g ∈ T, if g p.1 = g p.2 then ∏ i : Fin r, w (g i) else 0 :=
          Finset.sum_comm
      _ = ∑ _p ∈ pairs, V * U ^ (r - 2) := Finset.sum_congr rfl hpair_eq
      _ = (pairs.card : ℝ) * V * U ^ (r - 2) := by simp [mul_assoc]
  have hinj_eq :
      (∑ g ∈ Tinj, ∏ i : Fin r, w (g i)) =
        (r.factorial : ℝ) * ∑ S ∈ B.powersetCard r, ∏ x ∈ S, w x := by
    let img : (Fin r → ℕ) → Finset ℕ := fun g => Finset.univ.image g
    have hmaps : ∀ g ∈ Tinj, img g ∈ B.powersetCard r := by
      intro g hg
      obtain ⟨hgT, hginj⟩ := Finset.mem_filter.mp hg
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Fintype.mem_piFinset.mp hgT i
      · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hfiber_val : ∀ g ∈ Tinj.filter (fun g => img g = S),
        (∏ i : Fin r, w (g i)) = ∏ x ∈ S, w x := by
      intro g hg
      obtain ⟨hgTinj, hgS⟩ := Finset.mem_filter.mp hg
      have hginj : Function.Injective g := (Finset.mem_filter.mp hgTinj).2
      rw [← hgS]
      dsimp only [img]
      exact (Finset.prod_image (fun a _ b _ h => hginj h)).symm
    rw [Finset.sum_congr rfl hfiber_val, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Tinj.filter (fun g => img g = S)).card = r.factorial := by
      have hcard_eq : Fintype.card (Fin r ≃ S) = r.factorial := by
        rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
      rw [← hcard_eq]
      symm
      refine Finset.card_bij (fun (e : Fin r ≃ S) _ => fun i => (e i).1) ?_ ?_ ?_
      · intro e _
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2, ?_⟩, ?_⟩
        · intro i j hij
          exact e.injective (Subtype.ext hij)
        · ext x
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      · intro e₁ _ e₂ _ heq
        ext i
        exact congrFun heq i
      · intro g hg
        obtain ⟨hgTinj, hgS⟩ := Finset.mem_filter.mp hg
        have hginj : Function.Injective g := (Finset.mem_filter.mp hgTinj).2
        have hgmem : ∀ i : Fin r, g i ∈ S := fun i => by
          rw [← hgS]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
        let f' : Fin r → S := fun i => ⟨g i, hgmem i⟩
        have hf'inj : Function.Injective f' := fun i j h => hginj (congrArg Subtype.val h)
        have hf'bij : Function.Bijective f' :=
          (Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'inj, by simp [hScard]⟩
        exact ⟨Equiv.ofBijective f' hf'bij, Finset.mem_univ _, rfl⟩
    exact_mod_cast hcard
  rw [hpairs_card] at hcol_le
  linarith

theorem primorial_tail_diverges (M : ℝ) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z →
      M ≤ ∑ d ∈ (primorial (z ^ 3)).divisors with z ^ 18 < d, (1 : ℝ) / (d.totient : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := reciprocal_primes_Ioc_lower
  let c₀ : ℝ := (1 / 6 : ℝ) ^ 10 / (2 * ((Nat.factorial 10 : ℕ) : ℝ))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hpow2 : Filter.Tendsto (fun z : ℕ => ((z : ℝ) ^ 2)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogz : Filter.Tendsto (fun z : ℕ => Real.log (z : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm2 : Filter.Tendsto (fun z : ℕ => (2 : ℝ) / Real.log ((z ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h := tendsto_const_nhds (x := (2 : ℝ)).div_atTop (Real.tendsto_log_atTop.comp hpow2)
    exact h.congr fun z => by simp [Nat.cast_pow]
  have hratio : Filter.Tendsto (fun z : ℕ =>
      Real.log ((z ^ 3 : ℕ) : ℝ) / Real.log ((z ^ 2 + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
    have h0 : Filter.Tendsto (fun z : ℕ => (1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun z : ℕ => (2 : ℝ) / ((z : ℝ) ^ 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow2
      simpa using tendsto_const_nhds (x := (1 : ℝ)).add hdiv
    have h1 : Filter.Tendsto (fun z : ℕ => Real.log ((1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h0
      simpa only [Function.comp_def, Real.log_one] using hc
    have h2 : Filter.Tendsto (fun z : ℕ =>
        Real.log ((1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)) / Real.log (z : ℝ)) Filter.atTop (nhds 0) :=
      h1.div_atTop hlogz
    have h3 : Filter.Tendsto (fun z : ℕ =>
        (3 : ℝ) / (2 + Real.log ((1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)) / Real.log (z : ℝ)))
        Filter.atTop (nhds (3 / 2 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).div (tendsto_const_nhds (x := (2 : ℝ)).add h2) (by norm_num)
      rw [add_zero] at h
      exact h.congr fun z => rfl
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with z hz
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hz0 : (z : ℝ) ≠ 0 := by linarith
    have hlz : Real.log (z : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have heq1 : Real.log ((z ^ 3 : ℕ) : ℝ) = 3 * Real.log (z : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; ring
    have heq2 : Real.log ((z ^ 2 + 2 : ℕ) : ℝ) =
        2 * Real.log (z : ℝ) + Real.log ((1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)) := by
      have hfac : ((z ^ 2 + 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 * ((1 : ℝ) + (2 : ℝ) / ((z : ℝ) ^ 2)) := by
        push_cast; field_simp [hz0]
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    rw [heq1, heq2]
    field_simp [hlz]
  have hlog_ratio : Filter.Tendsto (fun z : ℕ =>
      Real.log (Real.log ((z ^ 3 : ℕ) : ℝ)) - Real.log (Real.log ((z ^ 2 + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.log (3 / 2 : ℝ))) := by
    have h := (Real.continuousAt_log (by norm_num : (3 / 2 : ℝ) ≠ 0)).tendsto.comp hratio
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with z hz
    have h1n : 1 < z ^ 3 := by
      have : 2 ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left hz 3
      omega
    have h2n : 1 < z ^ 2 + 2 := by omega
    have h1 : 0 < Real.log ((z ^ 3 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast h1n)
    have h2 : 0 < Real.log ((z ^ 2 + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast h2n)
    exact Real.log_div h1.ne' h2.ne'
  have hlim1 : Filter.Tendsto (fun z : ℕ =>
      (1 / 2 : ℝ) * (Real.log (Real.log ((z ^ 3 : ℕ) : ℝ)) -
        Real.log (Real.log ((z ^ 2 + 2 : ℕ) : ℝ))) -
        (2 : ℝ) / Real.log ((z ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (3 / 2 : ℝ))) := by
    simpa only [sub_zero] using (hlog_ratio.const_mul (1 / 2 : ℝ)).sub hterm2
  have hlog32 : (1 / 6 : ℝ) < (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ) := by
    have h3 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have h1 : (1 : ℝ) < ((3 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_pow, ← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h3
    norm_num at h1
    linarith
  have hev1 : ∀ᶠ z : ℕ in Filter.atTop,
      (1 / 6 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((z ^ 3 : ℕ) : ℝ)) -
        Real.log (Real.log ((z ^ 2 + 2 : ℕ) : ℝ))) - (2 : ℝ) / Real.log ((z ^ 2 : ℕ) : ℝ) :=
    (hlim1.eventually (Ioi_mem_nhds hlog32)).mono fun _ h => h.le
  have hev2 : ∀ᶠ z : ℕ in Filter.atTop, M / c₀ ≤ Real.log ((z ^ 2 : ℕ) : ℝ) := by
    filter_upwards [(Real.tendsto_log_atTop.comp hpow2).eventually_ge_atTop (M / c₀)] with z hz
    simpa only [Function.comp_def, Nat.cast_pow] using hz
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max A 100)).and (hev1.and hev2))
  refine ⟨Z₀, ?_⟩
  intro z hz
  obtain ⟨hzA, hU_lb, hlog_lb⟩ := hZ₀ z hz
  have hz100 : 100 ≤ z := (le_max_right A 100).trans hzA
  have hza : A ≤ z ^ 2 := (le_max_left A 100).trans (hzA.trans (by nlinarith))
  have hab : z ^ 2 + 2 ≤ z ^ 3 := by nlinarith
  let B := (Finset.Ioc (z ^ 2) (z ^ 3)).filter Nat.Prime
  let D₁ := primorial (z ^ 2)
  let D := primorial (z ^ 3)
  have hU : (1 / 6 : ℝ) ≤ ∑ p ∈ B, (1 : ℝ) / (p : ℝ) :=
    hU_lb.trans (hA (z ^ 2) (z ^ 3) hza hab)
  have hV : (∑ p ∈ B, ((1 : ℝ) / (p : ℝ)) ^ 2) ≤ (1 : ℝ) / (((z ^ 2 : ℕ) : ℝ) - 1) := by
    have hsub : B ⊆ Finset.Ioc (z ^ 2) (z ^ 3) := Finset.filter_subset _ _
    calc
      (∑ p ∈ B, ((1 : ℝ) / (p : ℝ)) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc (z ^ 2) (z ^ 3), (1 : ℝ) / ((n : ℝ) ^ 2) := by
          simp_rw [one_div, inv_pow, ← one_div]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 : ℝ) / (((z ^ 2 : ℕ) : ℝ) - 1) := sum_inv_sq_Ioc_le (z ^ 2) (z ^ 3) (by nlinarith)
  have hsymm := elem_symm_lower B (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) 10 (by decide)
  dsimp only at hsymm
  have hU_pos : (0 : ℝ) < ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by linarith
  have hV_small : (45 : ℝ) * (∑ p ∈ B, ((1 : ℝ) / (p : ℝ)) ^ 2) ≤ (1 / 2 : ℝ) * (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    have hz2 : (9999 : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) - 1 := by
      have : 10000 ≤ z ^ 2 := by nlinarith
      have : (10000 : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hV1 : (∑ p ∈ B, ((1 : ℝ) / (p : ℝ)) ^ 2) ≤ (1 : ℝ) / 9999 :=
      hV.trans (one_div_le_one_div_of_le (by norm_num) hz2)
    have hU2 : (1 / 36 : ℝ) ≤ (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 2 := by nlinarith
    linarith
  have hB10 : c₀ ≤ ∑ S ∈ B.powersetCard 10, ∏ p ∈ S, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ 10 ≤
        ((Nat.factorial 10 : ℕ) : ℝ) * ∑ S ∈ B.powersetCard 10, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have hpow10 : (1 / 6 : ℝ) ^ 10 ≤ (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) hU 10
      have hpow8 : (0 : ℝ) ≤ (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 8 := pow_nonneg hU_pos.le 8
      have h10 : (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 10 =
          (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 2 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 8 := by ring
      have hcol : (45 : ℝ) * (∑ p ∈ B, ((1 : ℝ) / (p : ℝ)) ^ 2) * (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 8 ≤
          (1 / 2 : ℝ) * (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ^ 10 := by
        rw [h10]
        nlinarith [mul_le_mul_of_nonneg_right hV_small hpow8]
      have h45 : ((10 * (10 - 1) / 2 : ℕ) : ℝ) = 45 := by norm_num
      rw [h45] at hsymm
      linarith
    have h2 : c₀ ≤ ∑ S ∈ B.powersetCard 10, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      dsimp only [c₀]
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine h2.trans (Finset.sum_le_sum fun S hS => ?_)
    refine prod_le_prod_real S _ _ (fun _ _ => by positivity) fun p hp => ?_
    have hpp : Nat.Prime p := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hp)).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < p - 1 by have := hpp.two_le; omega)
    · exact_mod_cast Nat.sub_le p 1
  have hD1_lb : Real.log ((z ^ 2 : ℕ) : ℝ) ≤ ∑ m ∈ D₁.divisors, (1 : ℝ) / (m.totient : ℝ) := by
    dsimp only [D₁, primorial]
    rw [sum_inv_totient_divisors_eq _ (fun p hp => (Finset.mem_filter.mp hp).2)]
    exact (log_le_harmonic (z ^ 2) (by nlinarith)).trans (harmonic_le_prod_primes (z ^ 2))
  let phi : ℕ × Finset ℕ → ℕ := fun ⟨m, S⟩ => m * ∏ p ∈ S, p
  have hD_split : D = D₁ * ∏ p ∈ B, p := by
    dsimp only [D, D₁, primorial, B]
    have hdisj : Disjoint ((Finset.Icc 1 (z ^ 2)).filter Nat.Prime)
        ((Finset.Ioc (z ^ 2) (z ^ 3)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion : (Finset.Icc 1 (z ^ 3)).filter Nat.Prime =
        (Finset.Icc 1 (z ^ 2)).filter Nat.Prime ∪ (Finset.Ioc (z ^ 2) (z ^ 3)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ z ^ 2
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by nlinarith⟩, hp⟩
    rw [hunion, Finset.prod_union hdisj]
  have hmaps : ∀ x ∈ D₁.divisors ×ˢ B.powersetCard 10,
      phi x ∈ D.divisors.filter (fun d => z ^ 18 < d) := by
    intro ⟨m, S⟩ hx
    obtain ⟨hm, hS⟩ := Finset.mem_product.mp hx
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, (primorial_pos (z ^ 3)).ne'⟩, ?_⟩
    · rw [hD_split]
      exact mul_dvd_mul (Nat.dvd_of_mem_divisors hm) (Finset.prod_dvd_prod_of_subset S B id hSB)
    · have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
      have hS_prod : (z ^ 2) ^ 10 < ∏ p ∈ S, p := by
        have h1 : ∀ p ∈ S, z ^ 2 + 1 ≤ p := fun p hp => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hSB hp)).1).1; omega
        have h2 : (z ^ 2 + 1) ^ 10 ≤ ∏ p ∈ S, p := by
          calc (z ^ 2 + 1) ^ 10 = ∏ _p ∈ S, (z ^ 2 + 1) := by rw [Finset.prod_const, hScard]
            _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod h1
        have h3 : (z ^ 2) ^ 10 < (z ^ 2 + 1) ^ 10 :=
          Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      have hpow : z ^ 18 < (z ^ 2) ^ 10 := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by omega) (by decide)
      dsimp [phi]
      calc z ^ 18 < (z ^ 2) ^ 10 := hpow
        _ < ∏ p ∈ S, p := hS_prod
        _ = 1 * ∏ p ∈ S, p := (one_mul _).symm
        _ ≤ m * ∏ p ∈ S, p := Nat.mul_le_mul_right _ hm1
  have hinj : Set.InjOn phi ((D₁.divisors ×ˢ B.powersetCard 10 : Finset _) : Set _) := by
    intro ⟨m₁, S₁⟩ h1 ⟨m₂, S₂⟩ h2 heq
    obtain ⟨hm1, hS1⟩ := Finset.mem_product.mp h1
    obtain ⟨hm2, hS2⟩ := Finset.mem_product.mp h2
    obtain ⟨hS1B, _⟩ := Finset.mem_powersetCard.mp hS1
    obtain ⟨hS2B, _⟩ := Finset.mem_powersetCard.mp hS2
    have hp_dvd_S : ∀ {m : ℕ} {S : Finset ℕ}, m ∈ D₁.divisors → S ⊆ B → ∀ p ∈ B,
        p ∣ m * ∏ q ∈ S, q ↔ p ∈ S := by
      intro m S hm hSB p hpB
      have hpp : Nat.Prime p := (Finset.mem_filter.mp hpB).2
      have hpgt : z ^ 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1).1
      have hndvd_D1 : ¬ p ∣ D₁ := by
        intro hd
        dsimp only [D₁, primorial] at hd
        obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff hpp _).mp hd
        have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
        have hqle : q ≤ z ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have heqp : p = q := (hqp.eq_one_or_self_of_dvd p hpq).resolve_left hpp.ne_one
        omega
      have hndvd_m : ¬ p ∣ m := fun h => hndvd_D1 (h.trans (Nat.dvd_of_mem_divisors hm))
      rw [hpp.dvd_mul, or_iff_right hndvd_m, prime_dvd_finset_prod_iff hpp _]
      constructor
      · rintro ⟨q, hqS, hpq⟩
        have hqp : Nat.Prime q := (Finset.mem_filter.mp (hSB hqS)).2
        have heqp : p = q := (hqp.eq_one_or_self_of_dvd p hpq).resolve_left hpp.ne_one
        exact heqp ▸ hqS
      · intro hpS
        exact ⟨p, hpS, dvd_refl p⟩
    have hSeq : S₁ = S₂ := by
      ext p
      by_cases hpB : p ∈ B
      · rw [← hp_dvd_S hm1 hS1B p hpB, ← hp_dvd_S hm2 hS2B p hpB]
        dsimp [phi] at heq; rw [heq]
      · exact ⟨fun h => (hpB (hS1B h)).elim, fun h => (hpB (hS2B h)).elim⟩
    subst hSeq
    have hprod_pos : 0 < ∏ p ∈ S₁, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hS1B hp)).2.pos
    dsimp [phi] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hprod_pos heq) rfl
  have htot : ∀ x ∈ D₁.divisors ×ˢ B.powersetCard 10,
      (1 : ℝ) / ((phi x).totient : ℝ) =
        ((1 : ℝ) / (x.1.totient : ℝ)) * ∏ p ∈ x.2, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro ⟨m, S⟩ hx
    obtain ⟨hm, hS⟩ := Finset.mem_product.mp hx
    obtain ⟨hSB, _⟩ := Finset.mem_powersetCard.mp hS
    have hcop_mS : Nat.Coprime m (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpp : Nat.Prime p := (Finset.mem_filter.mp (hSB hp)).2
      have hpgt : z ^ 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hSB hp)).1).1
      refine (hpp.coprime_iff_not_dvd.mpr ?_).symm
      intro hpm
      have hpD1 : p ∣ D₁ := hpm.trans (Nat.dvd_of_mem_divisors hm)
      dsimp only [D₁, primorial] at hpD1
      obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff hpp _).mp hpD1
      have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
      have hqle : q ≤ z ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have heqp : p = q := (hqp.eq_one_or_self_of_dvd p hpq).resolve_left hpp.ne_one
      omega
    have htot_S : (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hprim
          have hap : Nat.Prime a := hprim a (Finset.mem_insert_self a s)
          have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hprim p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hpp := hsp p hp
            have hne : a ≠ p := fun he => ha (he ▸ hp)
            exact hap.coprime_iff_not_dvd.mpr fun hd =>
              hne ((hpp.eq_one_or_self_of_dvd a hd).resolve_left hap.ne_one)
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
            Nat.totient_prime hap, ih hsp]
      exact haux S fun p hp => (Finset.mem_filter.mp (hSB hp)).2
    dsimp [phi]
    rw [Nat.totient_mul hcop_mS, htot_S, Nat.cast_mul, Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  calc
    M ≤ Real.log ((z ^ 2 : ℕ) : ℝ) * c₀ := by
        have := mul_le_mul_of_nonneg_right hlog_lb hc₀.le
        rwa [div_mul_cancel₀ _ hc₀.ne'] at this
    _ ≤ (∑ m ∈ D₁.divisors, (1 : ℝ) / (m.totient : ℝ)) *
          (∑ S ∈ B.powersetCard 10, ∏ p ∈ S, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
        mul_le_mul hD1_lb hB10 hc₀.le (Finset.sum_nonneg fun _ _ => by positivity)
    _ = ∑ x ∈ D₁.divisors ×ˢ B.powersetCard 10,
          ((1 : ℝ) / (x.1.totient : ℝ)) * ∏ p ∈ x.2, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x ∈ D₁.divisors ×ˢ B.powersetCard 10, (1 : ℝ) / ((phi x).totient : ℝ) :=
        Finset.sum_congr rfl fun x hx => (htot x hx).symm
    _ = ∑ d ∈ (D₁.divisors ×ˢ B.powersetCard 10).image phi, (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ ∑ d ∈ D.divisors.filter (fun d => z ^ 18 < d), (1 : ℝ) / (d.totient : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
        exact hmaps x hx

end PrimorialTail
end

section
open Complex Metric Set Filter Topology BigOperators Finset
open DirichletCharacter ArithmeticFunction

namespace ZeroFreePart

open scoped Classical

noncomputable def regL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s else χ.LFunction s

lemma regL_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regL χ) := by
  unfold regL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact χ.differentiable_LFunction hχ

lemma regL_analyticOnNhd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (regL χ) Set.univ :=
  fun z _ => (regL_differentiable χ).analyticAt z

lemma regL_eq_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    regL χ s = if χ = 1 then (s - 1) * χ.LFunction s else χ.LFunction s := by
  unfold regL
  split_ifs with hχ
  · subst hχ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  · rfl

lemma regL_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    regL χ s = 0 ↔ χ.LFunction s = 0 := by
  rw [regL_eq_of_ne_one χ hs]
  split_ifs
  · exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hs),
      fun h => mul_eq_zero_of_right _ h⟩
  · rfl

lemma regL_ne_zero_of_one_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : regL χ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    unfold regL
    split_ifs with hχ
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hs
  · rw [ne_eq, regL_zero_iff χ h1]
    exact χ.LFunction_ne_zero_of_one_le_re (.inr h1) hs

lemma regL_analyticOrderNatAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt (regL χ) s = analyticOrderNatAt χ.LFunction s := by
  by_cases hχ : χ = 1
  · subst hχ
    have hev : regL (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun w => (w - 1) * (1 : DirichletCharacter ℂ q).LFunction w := by
      filter_upwards [compl_singleton_mem_nhds hs] with w hw
      rw [regL_eq_of_ne_one _ hw, ite_eq_left rfl]
    have hf : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
    have hdiff : DifferentiableOn ℂ (1 : DirichletCharacter ℂ q).LFunction {w : ℂ | w ≠ 1} :=
      fun w hw => (DirichletCharacter.differentiableAt_LFunction _ w (.inl hw)).differentiableWithinAt
    have hg : AnalyticAt ℂ (1 : DirichletCharacter ℂ q).LFunction s :=
      hdiff.analyticAt (compl_singleton_mem_nhds hs)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul hf hg,
      hf.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs), zero_add]
  · have heq : regL χ = χ.LFunction := by
      funext w; simp only [regL, hχ, ite_false]
    rw [heq]

lemma one_fourth_le_norm_regL_anchor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖regL χ ⟨2, t⟩‖ := by
  have h1 : (⟨2, t⟩ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  rw [regL_eq_of_ne_one χ h1]
  have hL := Goldbach.one_fourth_le_norm_LFunction_anchor χ t
  split_ifs
  · rw [norm_mul]
    have hge1 : (1 : ℝ) ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ := by
      have h := Complex.abs_re_le_norm ((⟨2, t⟩ : ℂ) - 1)
      norm_num at h
      exact h
    calc (1 / 4 : ℝ) = 1 * (1 / 4) := (one_mul _).symm
      _ ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ * ‖χ.LFunction ⟨2, t⟩‖ :=
        mul_le_mul hge1 hL (by norm_num) (norm_nonneg _)
  · exact hL

lemma logDeriv_regL_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (regL χ) s = (if χ = 1 then 1 / (s - 1) else 0) + logDeriv χ.LFunction s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl]
    have hev : regL (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun w => (w - 1) * (1 : DirichletCharacter ℂ q).LFunction w := by
      filter_upwards [compl_singleton_mem_nhds hne] with w hw
      rw [regL_eq_of_ne_one _ hw, ite_eq_left rfl]
    have hLne : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hne) hs.le
    have hLd : DifferentiableAt ℂ (1 : DirichletCharacter ℂ q).LFunction s :=
      DirichletCharacter.differentiableAt_LFunction _ s (.inl hne)
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ => w - 1) (g := (1 : DirichletCharacter ℂ q).LFunction) s
        (sub_ne_zero.mpr hne) hLne (differentiableAt_id.sub_const (1 : ℂ)) hLd]
    congr 1
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ => w - 1) s = 1 := by
      have h := (hasDerivAt_id s |>.sub_const (1 : ℂ)).deriv
      exact h
    rw [hd]
  · rw [ite_eq_right hχ, zero_add]
    have heq : regL χ = χ.LFunction := by
      funext w; simp only [regL, hχ, ite_false]
    rw [heq]

lemma re_inv_sub_eq (σ t a b : ℝ) :
    ((1 : ℂ) / ((⟨σ, t⟩ : ℂ) - ⟨a, b⟩)).re =
      (σ - a) / ((σ - a) ^ 2 + (t - b) ^ 2) := by
  rw [one_div, Complex.inv_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply, sq]

lemma re_natCast_div_sub_ge {m : ℕ} (hm : 1 ≤ m) {σ t : ℝ} {ρ : ℂ} (hρ : ρ.re < σ) :
    (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2) ≤
      ((m : ℂ) / ((⟨σ, t⟩ : ℂ) - ρ)).re := by
  have heq : ((m : ℂ) / ((⟨σ, t⟩ : ℂ) - ρ)).re =
      (m : ℝ) * ((σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.inv_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply, sq]
  rw [heq]
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  nlinarith

lemma re_natCast_div_sub_nonneg (m : ℕ) {σ t : ℝ} {ρ : ℂ} (hρ : ρ.re ≤ σ) :
    0 ≤ ((m : ℂ) / ((⟨σ, t⟩ : ℂ) - ρ)).re := by
  rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.inv_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  have hgap : 0 ≤ σ - ρ.re := by linarith
  have hden : 0 ≤ (σ - ρ.re) * (σ - ρ.re) + (t - ρ.im) * (t - ρ.im) := by nlinarith
  exact mul_nonneg (Nat.cast_nonneg m) (div_nonneg hgap hden)

lemma log_twelve_elevenths_ge : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 12 by norm_num)
  have hinv : Real.log (11 / 12 : ℝ) = -Real.log (12 / 11 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  linarith

lemma regL_disk_partial_fraction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let L := Real.log ((q : ℝ) * (|t| + 2) + 2)
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20) | regL χ ρ = 0}) ∧
      (∀ ρ ∈ Z, ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (regL χ) ρ) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt (regL χ) ρ : ℝ)) ≤ 100 * L) ∧
      (∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∀ S ⊆ Z,
        (-logDeriv χ.LFunction ⟨σ, t⟩).re ≤
          (if χ = 1 then (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) else 0) +
            500000 * L -
            ∑ ρ ∈ S, (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)) := by
  intro L
  let c : ℂ := ⟨2, t⟩
  let R : ℝ := 15 / 8
  let B : ℝ := 100 * (q : ℝ) * (|t| + 5) ^ 2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR : 0 < R := by norm_num [R]
  have hB : 2 ≤ B := by
    have : 0 ≤ |t| := abs_nonneg t
    dsimp [B]
    nlinarith
  have hAnchor : (1 / 4 : ℝ) ≤ ‖regL χ c‖ := one_fourth_le_norm_regL_anchor χ t
  have hne : regL χ c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hAnchor)
  have hfB : ∀ w ∈ closedBall c (24 / 25 * R), ‖regL χ w‖ ≤ B * ‖regL χ c‖ := by
    intro w hw
    have hw' : ‖w - c‖ ≤ 9 / 5 := by
      have := mem_closedBall_iff_norm.mp hw
      dsimp [R] at this
      linarith
    have hre : (1 / 8 : ℝ) ≤ w.re := by
      have h := Complex.abs_re_le_norm (w - c)
      have h1 := (abs_le.mp (h.trans hw')).1
      simp [c] at h1
      linarith
    have hnorm : 1 + ‖w‖ ≤ |t| + 5 := by
      have hc : ‖c‖ ≤ 2 + |t| := by
        simpa [c, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
          Complex.norm_le_abs_re_add_abs_im c
      have h := norm_le_norm_sub_add w c
      linarith
    have hg := GoldbachGrhGrowth.norm_regularizedLFunction_le χ hre
    change ‖regL χ w‖ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 at hg
    calc
      ‖regL χ w‖ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 := hg
      _ ≤ 25 * (q : ℝ) * (|t| + 5) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by positivity)
      _ = B * (1 / 4) := by dsimp [B]; ring
      _ ≤ B * ‖regL χ c‖ := mul_le_mul_of_nonneg_left hAnchor (by linarith)
  obtain ⟨Z, hZ, hCount, hPF⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (f := regL χ) (c := c) hR ((regL_analyticOnNhd χ).mono (subset_univ _)) hne hB hfB
  have hR22 : 22 / 25 * R = 33 / 20 := by dsimp [R]; norm_num
  rw [hR22] at hZ
  have hL_ge4 : (4 : ℝ) ≤ (q : ℝ) * (|t| + 2) + 2 := by nlinarith [abs_nonneg t]
  have hlogB : Real.log B ≤ 7 * L := by
    have hB_le : B ≤ 4 ^ 5 * ((q : ℝ) * (|t| + 2) + 2) ^ 2 := by
      have ht : |t| + 5 ≤ (5 / 2 : ℝ) * (|t| + 2) := by linarith [abs_nonneg t]
      have hsq : (|t| + 5) ^ 2 ≤ (25 / 4 : ℝ) * (|t| + 2) ^ 2 := by nlinarith [abs_nonneg t]
      have hqsq : (q : ℝ) * (|t| + 2) ^ 2 ≤ ((q : ℝ) * (|t| + 2) + 2) ^ 2 := by
        have h1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        nlinarith [abs_nonneg t]
      dsimp [B]
      calc 100 * (q : ℝ) * (|t| + 5) ^ 2
          ≤ 100 * (q : ℝ) * ((25 / 4 : ℝ) * (|t| + 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 625 * ((q : ℝ) * (|t| + 2) ^ 2) := by ring
        _ ≤ 4 ^ 5 * ((q : ℝ) * (|t| + 2) + 2) ^ 2 := by nlinarith [abs_nonneg t]
    have hlog4 : Real.log (4 : ℝ) ≤ L := Real.log_le_log (by norm_num) hL_ge4
    calc
      Real.log B ≤ Real.log (4 ^ 5 * ((q : ℝ) * (|t| + 2) + 2) ^ 2) :=
        Real.log_le_log (by linarith) hB_le
      _ = 5 * Real.log 4 + 2 * L := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; rfl
      _ ≤ 7 * L := by linarith
  have hZ_props : ∀ ρ ∈ Z, ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (regL χ) ρ := by
    intro ρ hρ
    have hmem : ρ ∈ {z ∈ closedBall c (33 / 20) | regL χ z = 0} := hZ ▸ hρ
    have hlt1 : ρ.re < 1 := by
      by_contra! hge
      exact regL_ne_zero_of_one_le_re χ hge hmem.2
    have hord : 1 ≤ analyticOrderNatAt (regL χ) ρ := by
      have ha : AnalyticAt ℂ (regL χ) ρ := (regL_analyticOnNhd χ) ρ (Set.mem_univ _)
      have hntop : analyticOrderAt (regL χ) ρ ≠ ⊤ :=
        (regL_analyticOnNhd χ).analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
          (Set.mem_univ c) (Set.mem_univ ρ)
          (by simp [(regL_analyticOnNhd χ c trivial).analyticOrderAt_eq_zero.mpr hne])
      by_contra h0
      have h0' : analyticOrderNatAt (regL χ) ρ = 0 := by omega
      apply ha.analyticOrderAt_ne_zero.mpr hmem.2
      rw [← Nat.cast_analyticOrderNatAt hntop, h0', Nat.cast_zero]
    exact ⟨hlt1, hord⟩
  refine ⟨Z, hZ, hZ_props, ?_, ?_⟩
  · have h12 := log_twelve_elevenths_ge
    have h12pos : 0 < Real.log (12 / 11 : ℝ) := lt_of_lt_of_le (by norm_num) h12
    have hLpos : 0 ≤ L := Real.log_nonneg (by linarith)
    calc
      (∑ ρ ∈ Z, (analyticOrderNatAt (regL χ) ρ : ℝ))
        ≤ Real.log B / Real.log (12 / 11 : ℝ) := hCount
      _ ≤ (7 * L) / (1 / 12 : ℝ) :=
        div_le_div₀ (by linarith) hlogB (by norm_num) h12
      _ = 84 * L := by ring
      _ ≤ 100 * L := by linarith
  · intro σ hσ1 hσ2 S hSZ
    let s : ℂ := ⟨σ, t⟩
    have hsball : s ∈ closedBall c (83 / 100 * R) := by
      rw [mem_closedBall_iff_norm]
      have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s, c]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      dsimp [R]; linarith
    have hsne : regL χ s ≠ 0 := regL_ne_zero_of_one_le_re χ (by simpa [s] using hσ1.le)
    have hpf := hPF s hsball hsne
    have herr : 130200 / R * Real.log B ≤ 500000 * L := by
      have hLpos : 0 ≤ L := Real.log_nonneg (by linarith)
      calc 130200 / R * Real.log B
          ≤ (130200 / R) * (7 * L) := mul_le_mul_of_nonneg_left hlogB (by positivity)
        _ ≤ 500000 * L := by dsimp [R]; linarith
    have habs : |(logDeriv (regL χ) s).re -
        ∑ ρ ∈ Z, ((analyticOrderNatAt (regL χ) ρ : ℂ) / (s - ρ)).re| ≤ 500000 * L := by
      have h := (Complex.abs_re_le_norm _).trans (hpf.trans herr)
      simpa only [Complex.sub_re, Complex.re_sum] using h
    have hlower : (∑ ρ ∈ Z, ((analyticOrderNatAt (regL χ) ρ : ℂ) / (s - ρ)).re) - 500000 * L ≤
        (logDeriv (regL χ) s).re := by
      linarith [(abs_le.mp habs).1]
    have hsum_ge :
        (∑ ρ ∈ S, (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)) ≤
          ∑ ρ ∈ Z, ((analyticOrderNatAt (regL χ) ρ : ℂ) / (s - ρ)).re := by
      calc
        (∑ ρ ∈ S, (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2))
          ≤ ∑ ρ ∈ S, ((analyticOrderNatAt (regL χ) ρ : ℂ) / (s - ρ)).re := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            obtain ⟨hlt1, hord⟩ := hZ_props ρ (hSZ hρ)
            exact re_natCast_div_sub_ge hord (by linarith)
        _ ≤ ∑ ρ ∈ Z, ((analyticOrderNatAt (regL χ) ρ : ℂ) / (s - ρ)).re := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hSZ fun ρ hρ _ => ?_
            exact re_natCast_div_sub_nonneg _ (by linarith [(hZ_props ρ hρ).1])
    have hld := logDeriv_regL_of_one_lt_re χ (s := s) (by simpa [s] using hσ1)
    have hld_re : (-logDeriv χ.LFunction s).re =
        (if χ = 1 then (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) else 0) - (logDeriv (regL χ) s).re := by
      have h1 : -logDeriv χ.LFunction s =
          (if χ = 1 then 1 / (s - 1) else 0) - logDeriv (regL χ) s := by
        rw [hld]; ring
      rw [h1, Complex.sub_re]
      congr 1
      split_ifs
      · rw [one_div, Complex.inv_re]
        simp [s, Complex.normSq_apply, sq]
      · simp
    rw [hld_re]
    linarith

lemma neg_logDeriv_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)) s := by
  have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have h2 := DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
  have h3 := DirichletCharacter.LFunction_eq_LSeries χ hs
  rw [logDeriv_apply, h2, h3]
  have heq : (fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)) =
      (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (vonMangoldt n : ℂ)) := rfl
  rw [heq, h1]
  ring

lemma re_neg_logDeriv_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ γ : ℝ) (n : ℕ) :
    (LSeries.term (fun m : ℕ => χ (m : ZMod q) * (vonMangoldt m : ℂ)) ⟨σ, γ⟩ n).re =
      if n = 0 then 0 else
        (vonMangoldt n / (n : ℝ) ^ σ) *
          (χ (n : ZMod q) * ((n : ℂ) ^ (-(⟨0, γ⟩ : ℂ)))).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsplit : (⟨σ, γ⟩ : ℂ) = (σ : ℂ) + (⟨0, γ⟩ : ℂ) := by
      apply Complex.ext <;> simp
    have hpow : ((n : ℂ) ^ (⟨σ, γ⟩ : ℂ))⁻¹ =
        (((n : ℝ) ^ σ : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ)) := by
      rw [hsplit, Complex.cpow_add _ _ hnc, mul_inv, Complex.cpow_neg,
        ← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
    rw [div_eq_mul_inv, hpow]
    have hrearr :
        χ (n : ZMod q) * (vonMangoldt n : ℂ) *
          ((((n : ℝ) ^ σ : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ))) =
        (((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) *
          (χ (n : ZMod q) * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ))) := by
      rw [Complex.ofReal_div, div_eq_mul_inv]
      ring
    rw [hrearr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma re_neg_logDeriv_triv_nonneg (q : ℕ) [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re := by
  have hs : 1 < (⟨σ, 0⟩ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_eq_LSeries _ hs, LSeries]
  have hsum : Summable (LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      (vonMangoldt n : ℂ)) ⟨σ, 0⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  rw [Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  rw [re_neg_logDeriv_term]
  split_ifs with hn
  · exact le_rfl
  · have hpow0 : ((n : ℂ) ^ (-(⟨0, 0⟩ : ℂ))) = 1 := by
      rw [show (-(⟨0, 0⟩ : ℂ)) = 0 by apply Complex.ext <;> simp, Complex.cpow_zero]
    rw [hpow0, mul_one]
    refine mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu]; simp
    · rw [MulChar.map_nonunit _ hu]; simp

lemma quad_char_real {q : ℕ} {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1) (a : ZMod q) :
    starRingEnd ℂ (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have h1 : χ a ^ 2 = 1 := by
      have := congrFun (congrArg DFunLike.coe hsq) a
      simpa [MulChar.one_apply hu, sq] using this
    have h2 : χ a = 1 ∨ χ a = -1 := sq_eq_one_iff.mp h1
    rcases h2 with h | h <;> simp [h]
  · rw [MulChar.map_nonunit _ hu]; simp

lemma re_neg_logDeriv_two_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re +
      (-logDeriv χ.LFunction ⟨σ, 0⟩).re := by
  have hs : 1 < (⟨σ, 0⟩ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_eq_LSeries _ hs, neg_logDeriv_eq_LSeries χ hs, LSeries, LSeries]
  have hsum1 : Summable (LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      (vonMangoldt n : ℂ)) ⟨σ, 0⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hs
  have hsum2 : Summable (LSeries.term (fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)) ⟨σ, 0⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hre1 : Summable (fun n : ℕ => (LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q) *
      (vonMangoldt m : ℂ)) ⟨σ, 0⟩ n).re) := Complex.reCLM.summable hsum1
  have hre2 : Summable (fun n : ℕ => (LSeries.term (fun m : ℕ => χ (m : ZMod q) *
      (vonMangoldt m : ℂ)) ⟨σ, 0⟩ n).re) := Complex.reCLM.summable hsum2
  rw [Complex.re_tsum hsum1, Complex.re_tsum hsum2, ← hre1.tsum_add hre2]
  refine tsum_nonneg fun n => ?_
  rw [re_neg_logDeriv_term, re_neg_logDeriv_term]
  split_ifs with hn
  · simp
  · have hpow0 : ((n : ℂ) ^ (-(⟨0, 0⟩ : ℂ))) = 1 := by
      rw [show (-(⟨0, 0⟩ : ℂ)) = 0 by apply Complex.ext <;> simp, Complex.cpow_zero]
    rw [hpow0, mul_one, mul_one, ← mul_add]
    refine mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu, Complex.one_re]
      have hle : |(χ (n : ZMod q)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
      linarith [(abs_le.mp hle).1]
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]; simp

lemma re_neg_logDeriv_three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    0 ≤ 3 * (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re +
      4 * (-logDeriv χ.LFunction ⟨σ, γ⟩).re +
      (-logDeriv (χ ^ 2).LFunction ⟨σ, 2 * γ⟩).re := by
  have hs0 : 1 < (⟨σ, 0⟩ : ℂ).re := by simpa using hσ
  have hs1 : 1 < (⟨σ, γ⟩ : ℂ).re := by simpa using hσ
  have hs2 : 1 < (⟨σ, 2 * γ⟩ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_eq_LSeries _ hs0, neg_logDeriv_eq_LSeries χ hs1,
    neg_logDeriv_eq_LSeries (χ ^ 2) hs2, LSeries, LSeries, LSeries]
  have hsum0 : Summable (LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      (vonMangoldt n : ℂ)) ⟨σ, 0⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hs0
  have hsum1 : Summable (LSeries.term (fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)) ⟨σ, γ⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hsum2 : Summable (LSeries.term (fun n : ℕ => (χ ^ 2) (n : ZMod q) *
      (vonMangoldt n : ℂ)) ⟨σ, 2 * γ⟩) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2
  have hS0 : Summable (fun n : ℕ => (LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q) *
      (vonMangoldt m : ℂ)) ⟨σ, 0⟩ n).re) := Complex.reCLM.summable hsum0
  have hS1 : Summable (fun n : ℕ => (LSeries.term (fun m : ℕ => χ (m : ZMod q) *
      (vonMangoldt m : ℂ)) ⟨σ, γ⟩ n).re) := Complex.reCLM.summable hsum1
  have hS2 : Summable (fun n : ℕ => (LSeries.term (fun m : ℕ => (χ ^ 2) (m : ZMod q) *
      (vonMangoldt m : ℂ)) ⟨σ, 2 * γ⟩ n).re) := Complex.reCLM.summable hsum2
  rw [Complex.re_tsum hsum0, Complex.re_tsum hsum1, Complex.re_tsum hsum2,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((hS0.mul_left 3).tsum_add (hS1.mul_left 4)),
    ← (((hS0.mul_left 3).add (hS1.mul_left 4)).tsum_add hS2)]
  refine tsum_nonneg fun n => ?_
  rw [re_neg_logDeriv_term, re_neg_logDeriv_term, re_neg_logDeriv_term]
  split_ifs with hn
  · simp
  · have hpow0 : ((n : ℂ) ^ (-(⟨0, 0⟩ : ℂ))) = 1 := by
      rw [show (-(⟨0, 0⟩ : ℂ)) = 0 by apply Complex.ext <;> simp, Complex.cpow_zero]
    rw [hpow0, mul_one]
    have hfac :
        3 * (vonMangoldt n / (n : ℝ) ^ σ * ((1 : DirichletCharacter ℂ q) (n : ZMod q)).re) +
          4 * (vonMangoldt n / (n : ℝ) ^ σ * (χ (n : ZMod q) * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ))).re) +
          vonMangoldt n / (n : ℝ) ^ σ * ((χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(⟨0, 2 * γ⟩ : ℂ))).re =
        (vonMangoldt n / (n : ℝ) ^ σ) *
          (3 * ((1 : DirichletCharacter ℂ q) (n : ZMod q)).re +
            4 * (χ (n : ZMod q) * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ))).re +
            ((χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(⟨0, 2 * γ⟩ : ℂ))).re) := by ring
    rw [hfac]
    refine mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · let z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(⟨0, γ⟩ : ℂ))
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hz2 : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(⟨0, 2 * γ⟩ : ℂ)) = z ^ 2 := by
        have hadd : -(⟨0, 2 * γ⟩ : ℂ) = -(⟨0, γ⟩ : ℂ) + -(⟨0, γ⟩ : ℂ) := by
          apply Complex.ext <;> simp; ring
        rw [hadd, Complex.cpow_add _ _ hnc]
        simp only [z, sq, MulChar.mul_apply]
        ring
      have hznorm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
        have hre : (-(⟨0, γ⟩ : ℂ)).re = 0 := by simp
        rw [hre, Real.rpow_zero, mul_one]
        obtain ⟨u, hu'⟩ := hu
        have hpow := χ.norm_le_one (n : ZMod q)
        have hinv := χ.norm_le_one (↑u⁻¹ : ZMod q)
        have hmul : χ (n : ZMod q) * χ (↑u⁻¹ : ZMod q) = 1 := by
          rw [← map_mul, ← hu', ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        have h1 : ‖χ (n : ZMod q)‖ * ‖χ (↑u⁻¹ : ZMod q)‖ = 1 := by
          rw [← norm_mul, hmul, norm_one]
        nlinarith [norm_nonneg (χ (n : ZMod q)), norm_nonneg (χ (↑u⁻¹ : ZMod q))]
      have hsq_re : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
        have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h := Complex.sq_norm z
          rw [hznorm, one_pow, Complex.normSq_apply] at h
          linarith
        rw [sq, Complex.mul_re]
        linarith
      rw [MulChar.one_apply hu, Complex.one_re, hz2, hsq_re]
      change 0 ≤ 3 * 1 + 4 * z.re + (2 * z.re ^ 2 - 1)
      nlinarith [sq_nonneg (z.re + 1)]
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

lemma differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  intro s
  have hds : HasDerivAt f (deriv f (starRingEnd ℂ s)) (starRingEnd ℂ s) :=
    (hf (starRingEnd ℂ s)).hasDerivAt
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ s))) ?_
  rw [hasDerivAt_iff_isLittleO] at hds ⊢
  have hcomp := hds.comp_tendsto (Complex.continuous_conj.tendsto s)
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with z hz
  have h1 : starRingEnd ℂ (f (starRingEnd ℂ z)) - starRingEnd ℂ (f (starRingEnd ℂ s)) -
      (z - s) • starRingEnd ℂ (deriv f (starRingEnd ℂ s)) =
      starRingEnd ℂ (f (starRingEnd ℂ z) - f (starRingEnd ℂ s) -
        (starRingEnd ℂ z - starRingEnd ℂ s) • deriv f (starRingEnd ℂ s)) := by
    simp only [smul_eq_mul, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h1, Complex.norm_conj]
  simp only [Function.comp_def] at hz
  simpa only [← map_sub, Complex.norm_conj] using hz

lemma quad_LFunction_conj_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hsq : χ ^ 2 = 1) {ρ : ℂ} (hρ : ρ.re < 1) (hz : χ.LFunction ρ = 0) :
    χ.LFunction (starRingEnd ℂ ρ) = 0 := by
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (regL χ (starRingEnd ℂ z))
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    fun z _ => (differentiable_conj_conj (regL_differentiable χ)).analyticAt z
  have hagree : regL χ =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz1
    have hz1' : 1 < (starRingEnd ℂ z).re := by simpa using hz1
    have hne : z ≠ 1 := by intro h; simp [h] at hz1
    have hne' : starRingEnd ℂ z ≠ 1 := by intro h; simp [h] at hz1'
    have hLconj : χ.LFunction z = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z)) := by
      rw [χ.LFunction_eq_LSeries hz1, χ.LFunction_eq_LSeries hz1', LSeries, LSeries,
        Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, quad_char_real hsq]
        congr 1
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
          exact Real.pi_ne_zero.symm
        rw [Complex.cpow_conj _ _ harg]
        simp
    dsimp [g]
    rw [regL_eq_of_ne_one χ hne, regL_eq_of_ne_one χ hne']
    split_ifs
    · rw [map_mul, map_sub, map_one, Complex.conj_conj, hLconj]
    · exact hLconj
  have heq := (regL_analyticOnNhd χ).eqOn_of_preconnected_of_eventuallyEq hg
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) hagree (Set.mem_univ ρ)
  have hne : ρ ≠ 1 := by intro h; simp [h] at hρ
  have hne' : starRingEnd ℂ ρ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hreg0 : regL χ ρ = 0 := (regL_zero_iff χ hne).mpr hz
  rw [hreg0] at heq
  have hreg0' : regL χ (starRingEnd ℂ ρ) = 0 := by
    dsimp [g] at heq
    have := congrArg (starRingEnd ℂ) heq
    simpa using this.symm
  exact (regL_zero_iff χ hne').mp hreg0'

set_option maxHeartbeats 400000 in
theorem classical_zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
          c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2) + 2) ≤ 1 - ρ.re := by
  obtain ⟨c_s, hc_s, hSiegel⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let A : ℝ := 500000
  let K : ℝ := 9 * A
  let c₀ : ℝ := min c_s (1 / (200 * K))
  have hc₀_pos : 0 < c₀ := lt_min hc_s (by dsimp [K, A]; positivity)
  have hc₀_le : c₀ ≤ 1 / 4 := (min_le_right _ _).trans (by dsimp [K, A]; norm_num)
  refine ⟨c₀, hc₀_pos, hc₀_le, ?_⟩
  intro q _ χ ρ hρ0 hρ1 hL0
  let β := ρ.re
  let γ := ρ.im
  let L := Real.log ((q : ℝ) * (|γ| + 2) + 2)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL_ge : (1 : ℝ) < L := by
    have h4 : Real.exp 1 < (q : ℝ) * (|γ| + 2) + 2 := by
      have := Real.exp_one_lt_d9
      nlinarith [abs_nonneg γ]
    exact (Real.lt_log_iff_exp_lt (by nlinarith [abs_nonneg γ])).mpr h4
  have hL_pos : 0 < L := zero_lt_one.trans hL_ge
  by_cases hβ : β < 3 / 4
  · calc c₀ / L ≤ c₀ / 1 := div_le_div_of_nonneg_left hc₀_pos.le zero_lt_one hL_ge.le
      _ = c₀ := div_one c₀
      _ ≤ 1 / 4 := hc₀_le
      _ ≤ 1 - β := by linarith
  · push Not at hβ
    have hL0_le : Real.log ((q : ℝ) * (|(0 : ℝ)| + 2) + 2) ≤ L := by
      apply Real.log_le_log (by positivity)
      simp only [abs_zero]
      nlinarith [abs_nonneg γ]
    have hL2_le : Real.log ((q : ℝ) * (|2 * γ| + 2) + 2) ≤ 2 * L := by
      have harg : (q : ℝ) * (|2 * γ| + 2) + 2 ≤ 2 * ((q : ℝ) * (|γ| + 2) + 2) := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        nlinarith [abs_nonneg γ]
      have hlog2 : Real.log 2 ≤ L :=
        (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg γ])).trans le_rfl
      calc Real.log ((q : ℝ) * (|2 * γ| + 2) + 2)
          ≤ Real.log (2 * ((q : ℝ) * (|γ| + 2) + 2)) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * L := by linarith
    by_cases hsq : χ ^ 2 = 1
    · by_cases hγ_big : 1 / (10 * K * L) ≤ |γ|
      · let δ : ℝ := 1 / (40 * K * L)
        have hδ_pos : 0 < δ := by dsimp [δ, K, A]; positivity
        have hδ_le1 : δ ≤ 1 := by
          dsimp [δ, K, A]; rw [div_le_one (by positivity)]; nlinarith
        let σ : ℝ := 1 + δ
        have hσ1 : 1 < σ := by dsimp [σ]; linarith
        have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith
        obtain ⟨Z0, _, _, _, hB0⟩ := regL_disk_partial_fraction (1 : DirichletCharacter ℂ q) 0
        obtain ⟨Z1, hZ1, _, _, hB1⟩ := regL_disk_partial_fraction χ γ
        obtain ⟨Z2, _, _, _, hB2⟩ := regL_disk_partial_fraction (χ ^ 2) (2 * γ)
        have hρ_mem : ρ ∈ Z1 := by
          change ρ ∈ (Z1 : Set ℂ)
          rw [hZ1]
          refine ⟨?_, (regL_zero_iff χ (by intro h; simp [h] at hρ1)).mpr hL0⟩
          rw [mem_closedBall_iff_norm]
          have hsub : ρ - (⟨2, γ⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [β, γ]
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          linarith
        have h0 := hB0 σ hσ1 hσ2 ∅ (Finset.empty_subset _)
        have h1 := hB1 σ hσ1 hσ2 {ρ} (Finset.singleton_subset_iff.mpr hρ_mem)
        have h2 := hB2 σ hσ1 hσ2 ∅ (Finset.empty_subset _)
        have h341 := re_neg_logDeriv_three_four_one χ hσ1 γ
        simp only [ite_true, Finset.sum_empty, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Finset.sum_singleton] at h0 h1 h2
        have h0' : (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re ≤
            1 / δ + A * L := by
          have hdiv : (σ - 1) / (σ - 1) ^ 2 = 1 / δ := by
            have : σ - 1 = δ := by dsimp [σ]; ring
            rw [this]; field_simp [hδ_pos.ne']
          rw [hdiv] at h0
          have hmulA : 500000 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2) + 2) ≤ A * L := by
            dsimp [A]; linarith [hL0_le]
          exact h0.trans (add_le_add le_rfl hmulA)
        have h1_pole : (if χ = 1 then (σ - 1) / ((σ - 1) ^ 2 + γ ^ 2) else 0) ≤
            (1 / 16 : ℝ) / δ := by
          split_ifs
          · have hγ2 : (4 * δ) ^ 2 ≤ γ ^ 2 := by
              have h4 : 4 * δ ≤ |γ| := by
                have h4eq : 4 * δ = 1 / (10 * K * L) := by dsimp [δ]; ring
                linarith
              have hsq' := pow_le_pow_left₀ (by positivity) h4 2
              simpa only [sq_abs] using hsq'
            have hσsub : σ - 1 = δ := by dsimp [σ]; ring
            rw [hσsub]
            calc δ / (δ ^ 2 + γ ^ 2) ≤ δ / (16 * δ ^ 2) :=
                  div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
              _ = (1 / 16 : ℝ) / δ := by field_simp [hδ_pos.ne']
          · positivity
        have h1' : (-logDeriv χ.LFunction ⟨σ, γ⟩).re ≤
            (1 / 16 : ℝ) / δ + A * L - 1 / (σ - β) := by
          have hsub : (σ - β) / ((σ - β) ^ 2 + (γ - γ) ^ 2) = 1 / (σ - β) := by
            have hpos : 0 < σ - β := by dsimp [σ]; linarith
            rw [sub_self, zero_pow (by norm_num), add_zero]
            field_simp [hpos.ne']
          change (-logDeriv χ.LFunction ⟨σ, γ⟩).re ≤
            (if χ = 1 then (σ - 1) / ((σ - 1) ^ 2 + γ ^ 2) else 0) +
              500000 * L - (σ - β) / ((σ - β) ^ 2 + (γ - γ) ^ 2) at h1
          rw [hsub] at h1
          change (-logDeriv χ.LFunction ⟨σ, γ⟩).re ≤ (1 / 16 : ℝ) / δ + 500000 * L - 1 / (σ - β)
          linarith [h1, h1_pole]
        have h2' : (-logDeriv (χ ^ 2).LFunction ⟨σ, 2 * γ⟩).re ≤
            (1 / 64 : ℝ) / δ + 2 * A * L := by
          rw [ite_eq_left hsq] at h2
          have hγ2 : (8 * δ) ^ 2 ≤ (2 * γ) ^ 2 := by
            have h8 : 8 * δ ≤ |2 * γ| := by
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
              have h8eq : 8 * δ = 2 * (1 / (10 * K * L)) := by dsimp [δ]; ring
              linarith
            have hsq' := pow_le_pow_left₀ (by positivity) h8 2
            simpa only [sq_abs] using hsq'
          have hσsub : σ - 1 = δ := by dsimp [σ]; ring
          rw [hσsub] at h2
          have hp2 : δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ (1 / 64 : ℝ) / δ := by
            calc δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ δ / (64 * δ ^ 2) :=
                  div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
              _ = (1 / 64 : ℝ) / δ := by field_simp [hδ_pos.ne']
          change (-logDeriv (χ ^ 2).LFunction ⟨σ, 2 * γ⟩).re ≤ (1 / 64 : ℝ) / δ + 2 * 500000 * L
          linarith [h2, hp2, hL2_le]
        have hKL : K * L = (1 / 40 : ℝ) / δ := by
          dsimp [δ]; rw [div_div_eq_mul_div, div_one]; ring
        have hcomb : 4 / (σ - β) ≤ (33 / 10 : ℝ) / δ := by
          have hlin : 4 * (1 / (σ - β)) ≤
              3 * (1 / δ) + 4 * ((1 / 16 : ℝ) / δ) + (1 / 64 : ℝ) / δ + 9 * A * L := by
            linarith [h341, h0', h1', h2']
          have h9 : 9 * A * L = K * L := by dsimp [K]
          rw [h9, hKL] at hlin
          have hsum_eq : 3 * (1 / δ) + 4 * ((1 / 16 : ℝ) / δ) + (1 / 64 : ℝ) / δ +
              (1 / 40 : ℝ) / δ = (1053 / 320 : ℝ) / δ := by ring
          rw [hsum_eq] at hlin
          have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
          rw [h4eq] at hlin
          have hcmp : (1053 / 320 : ℝ) / δ ≤ (33 / 10 : ℝ) / δ :=
            div_le_div_of_nonneg_right (by norm_num) hδ_pos.le
          exact hlin.trans hcmp
        have hσβ_pos : 0 < σ - β := by dsimp [σ]; linarith
        have hmul : 4 * δ ≤ (33 / 10 : ℝ) * (σ - β) := by
          have := (div_le_div_iff₀ hσβ_pos hδ_pos).mp hcomb
          linarith
        have h1β : (7 / 33 : ℝ) * δ ≤ 1 - β := by
          have : σ - β = δ + (1 - β) := by dsimp [σ]; ring
          linarith
        calc c₀ / L ≤ (1 / (200 * K)) / L :=
              div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le
          _ = (1 / 5 : ℝ) * δ := by dsimp [δ]; ring
          _ ≤ (7 / 33 : ℝ) * δ := by linarith
          _ ≤ 1 - β := h1β
      · push Not at hγ_big
        by_cases hγ0 : γ = 0
        · have hρeq : ρ = (β : ℂ) := by apply Complex.ext <;> simp [β, γ, hγ0]
          rw [hρeq] at hL0
          have hnot : ¬ (1 - c_s / Real.log ((q : ℝ) + 2) < β) := fun hlt =>
            hSiegel q χ β hsq hlt hρ1 hL0
          push Not at hnot
          have hlog_le : Real.log ((q : ℝ) + 2) ≤ L := by
            apply Real.log_le_log (by positivity)
            nlinarith [abs_nonneg γ]
          have hlogq_pos : 0 < Real.log ((q : ℝ) + 2) := Real.log_pos (by linarith)
          calc c₀ / L ≤ c_s / L := div_le_div_of_nonneg_right (min_le_left _ _) hL_pos.le
            _ ≤ c_s / Real.log ((q : ℝ) + 2) :=
              div_le_div_of_nonneg_left hc_s.le hlogq_pos hlog_le
            _ ≤ 1 - β := by linarith
        · let δ : ℝ := 1 / (5 * K * L)
          have hδ_pos : 0 < δ := by dsimp [δ, K, A]; positivity
          have hδ_le_tenth : δ ≤ 1 / 10 := by
            dsimp [δ, K, A]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          let σ : ℝ := 1 + δ
          have hσ1 : 1 < σ := by dsimp [σ]; linarith
          have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith
          have hγ_half : |γ| < δ / 2 := by
            have heq : δ / 2 = 1 / (10 * K * L) := by dsimp [δ]; ring
            linarith
          obtain ⟨Zχ, hZχ, _, _, hBχ⟩ := regL_disk_partial_fraction χ 0
          have hρ_mem : ρ ∈ Zχ := by
            change ρ ∈ (Zχ : Set ℂ)
            rw [hZχ]
            refine ⟨?_, (regL_zero_iff χ (by intro h; simp [h] at hρ1)).mpr hL0⟩
            rw [mem_closedBall_iff_norm]
            have hnorm : ‖ρ - (⟨2, 0⟩ : ℂ)‖ ≤ |β - 2| + |γ| := by
              have h := Complex.norm_le_abs_re_add_abs_im (ρ - ⟨2, 0⟩)
              simpa [β, γ] using h
            rw [abs_of_nonpos (by linarith)] at hnorm
            linarith
          have hconj_zero : χ.LFunction (starRingEnd ℂ ρ) = 0 :=
            quad_LFunction_conj_zero hsq hρ1 hL0
          have hconj_mem : starRingEnd ℂ ρ ∈ Zχ := by
            change starRingEnd ℂ ρ ∈ (Zχ : Set ℂ)
            rw [hZχ]
            refine ⟨?_, (regL_zero_iff χ (by
              intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr hconj_zero⟩
            rw [mem_closedBall_iff_norm]
            have hnorm : ‖starRingEnd ℂ ρ - (⟨2, 0⟩ : ℂ)‖ ≤ |β - 2| + |γ| := by
              have h := Complex.norm_le_abs_re_add_abs_im (starRingEnd ℂ ρ - ⟨2, 0⟩)
              simpa [β, γ, abs_neg] using h
            rw [abs_of_nonpos (by linarith)] at hnorm
            linarith
          have hne_conj : ρ ≠ starRingEnd ℂ ρ := by
            intro h
            have := congrArg Complex.im h
            simp only [Complex.conj_im] at this
            exact hγ0 (by linarith)
          let S : Finset ℂ := {ρ, starRingEnd ℂ ρ}
          have hSZ : S ⊆ Zχ := by
            intro z hz
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hS_sum :
              (∑ z ∈ S, (σ - z.re) / ((σ - z.re) ^ 2 + (0 - z.im) ^ 2)) =
                2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
            dsimp [S]
            rw [Finset.sum_pair hne_conj]
            simp only [Complex.conj_re, Complex.conj_im, zero_sub, neg_sq, neg_neg]
            dsimp [β, γ]; ring
          have hbound_two : 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) ≤ 1 / δ + 2 * (A * L) := by
            have hmulA : 500000 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2) + 2) ≤ A * L := by
              dsimp [A]; linarith [hL0_le]
            have hAL_nonneg : 0 ≤ A * L := by dsimp [A]; positivity
            by_cases hχ1 : χ = 1
            · have hpos := re_neg_logDeriv_triv_nonneg q hσ1
              have hB := hBχ σ hσ1 hσ2 S hSZ
              rw [hS_sum, ite_eq_left hχ1, zero_pow (by norm_num), add_zero] at hB
              have hdiv : (σ - 1) / (σ - 1) ^ 2 = 1 / δ := by
                have : σ - 1 = δ := by dsimp [σ]; ring
                rw [this]; field_simp [hδ_pos.ne']
              rw [hdiv, hχ1] at hB
              have hB' : (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re ≤
                  1 / δ + A * L - 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) :=
                hB.trans (sub_le_sub_right (add_le_add le_rfl hmulA) _)
              linarith [hpos, hB', hAL_nonneg]
            · have hpos := re_neg_logDeriv_two_nonneg χ hσ1
              obtain ⟨Z0, _, _, _, hB0⟩ := regL_disk_partial_fraction (1 : DirichletCharacter ℂ q) 0
              have h0 := hB0 σ hσ1 hσ2 ∅ (Finset.empty_subset _)
              have h1 := hBχ σ hσ1 hσ2 S hSZ
              simp only [ite_true, Finset.sum_empty, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
              rw [ite_eq_right hχ1, zero_add, hS_sum] at h1
              have hdiv : (σ - 1) / (σ - 1) ^ 2 = 1 / δ := by
                have : σ - 1 = δ := by dsimp [σ]; ring
                rw [this]; field_simp [hδ_pos.ne']
              rw [hdiv] at h0
              have h0' := h0.trans (add_le_add le_rfl hmulA)
              have h1' := h1.trans (sub_le_sub_right hmulA _)
              have hsum := add_le_add h0' h1'
              linarith [hpos, hsum]
          let x := σ - β
          have hx_gt : δ < x := by dsimp [x, σ]; linarith
          have hx_pos : 0 < x := hδ_pos.trans hx_gt
          have hγ_sq : γ ^ 2 ≤ x ^ 2 / 4 := by
            have h1 : |γ| ≤ x / 2 := by linarith
            have h2 := pow_le_pow_left₀ (abs_nonneg γ) h1 2
            rw [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
            exact h2
          have hlb : (8 / 5 : ℝ) / x ≤ 2 * x / (x ^ 2 + γ ^ 2) := by
            calc (8 / 5 : ℝ) / x = 2 * x / ((5 / 4 : ℝ) * x ^ 2) := by
                  field_simp [hx_pos.ne']; ring
              _ ≤ 2 * x / (x ^ 2 + γ ^ 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have h2AL : 2 * (A * L) = (2 / 45 : ℝ) / δ := by
            dsimp [δ, K]; rw [div_div_eq_mul_div, div_one]; ring
          have hcomb : (8 / 5 : ℝ) / x ≤ (47 / 45 : ℝ) / δ := by
            have hle : (8 / 5 : ℝ) / x ≤ 1 / δ + 2 * (A * L) := hlb.trans hbound_two
            rw [h2AL] at hle
            have hsum_eq : 1 / δ + (2 / 45 : ℝ) / δ = (47 / 45 : ℝ) / δ := by ring
            rwa [hsum_eq] at hle
          have hmul : (8 / 5 : ℝ) * δ ≤ (47 / 45 : ℝ) * x := by
            have := (div_le_div_iff₀ hx_pos hδ_pos).mp hcomb
            linarith
          have h1β : (25 / 47 : ℝ) * δ ≤ 1 - β := by
            have : x = δ + (1 - β) := by dsimp [x, σ]; ring
            linarith
          calc c₀ / L ≤ (1 / (200 * K)) / L :=
                div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le
            _ = (1 / 40 : ℝ) * δ := by dsimp [δ]; ring
            _ ≤ (25 / 47 : ℝ) * δ := by linarith
            _ ≤ 1 - β := h1β
    · have hχ_ne1 : χ ≠ 1 := fun h => hsq (by simp [h])
      let δ : ℝ := 1 / (40 * K * L)
      have hδ_pos : 0 < δ := by dsimp [δ, K, A]; positivity
      have hδ_le1 : δ ≤ 1 := by
        dsimp [δ, K, A]; rw [div_le_one (by positivity)]; nlinarith
      let σ : ℝ := 1 + δ
      have hσ1 : 1 < σ := by dsimp [σ]; linarith
      have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith
      obtain ⟨Z0, _, _, _, hB0⟩ := regL_disk_partial_fraction (1 : DirichletCharacter ℂ q) 0
      obtain ⟨Z1, hZ1, _, _, hB1⟩ := regL_disk_partial_fraction χ γ
      obtain ⟨Z2, _, _, _, hB2⟩ := regL_disk_partial_fraction (χ ^ 2) (2 * γ)
      have hρ_mem : ρ ∈ Z1 := by
        change ρ ∈ (Z1 : Set ℂ)
        rw [hZ1]
        refine ⟨?_, (regL_zero_iff χ (by intro h; simp [h] at hρ1)).mpr hL0⟩
        rw [mem_closedBall_iff_norm]
        have hsub : ρ - (⟨2, γ⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [β, γ]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have h0 := hB0 σ hσ1 hσ2 ∅ (Finset.empty_subset _)
      have h1 := hB1 σ hσ1 hσ2 {ρ} (Finset.singleton_subset_iff.mpr hρ_mem)
      have h2 := hB2 σ hσ1 hσ2 ∅ (Finset.empty_subset _)
      have h341 := re_neg_logDeriv_three_four_one χ hσ1 γ
      simp only [ite_true, ite_eq_right hχ_ne1, ite_eq_right hsq, Finset.sum_empty, sub_zero,
        zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero, Finset.sum_singleton] at h0 h1 h2
      have hdiv0 : (σ - 1) / (σ - 1) ^ 2 = 1 / δ := by
        have : σ - 1 = δ := by dsimp [σ]; ring
        rw [this]; field_simp [hδ_pos.ne']
      rw [hdiv0] at h0
      have hdiv1 : (σ - β) / ((σ - β) ^ 2 + (γ - γ) ^ 2) = 1 / (σ - β) := by
        have hpos : 0 < σ - β := by dsimp [σ]; linarith
        rw [sub_self, zero_pow (by norm_num), add_zero]
        field_simp [hpos.ne']
      change (-logDeriv χ.LFunction ⟨σ, γ⟩).re ≤
        500000 * L - (σ - β) / ((σ - β) ^ 2 + (γ - γ) ^ 2) at h1
      rw [hdiv1] at h1
      have hKL : K * L = (1 / 40 : ℝ) / δ := by
        dsimp [δ]; rw [div_div_eq_mul_div, div_one]; ring
      have hcomb : 4 / (σ - β) ≤ (121 / 40 : ℝ) / δ := by
        have h0' : (-logDeriv (1 : DirichletCharacter ℂ q).LFunction ⟨σ, 0⟩).re ≤
            1 / δ + 500000 * L :=
          h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL0_le (by norm_num)))
        have h2' : (-logDeriv (χ ^ 2).LFunction ⟨σ, 2 * γ⟩).re ≤ 2 * 500000 * L :=
          h2.trans (by linarith [hL2_le])
        have hlin : 4 * (1 / (σ - β)) ≤ 3 * (1 / δ) + K * L := by
          have hKA : K * L = 9 * 500000 * L := by dsimp [K, A]
          rw [hKA]
          linarith [h341, h0', h1, h2']
        rw [hKL] at hlin
        have hsum_eq : 3 * (1 / δ) + (1 / 40 : ℝ) / δ = (121 / 40 : ℝ) / δ := by ring
        have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
        rwa [hsum_eq, h4eq] at hlin
      have hσβ_pos : 0 < σ - β := by dsimp [σ]; linarith
      have hmul : 4 * δ ≤ (121 / 40 : ℝ) * (σ - β) := by
        have := (div_le_div_iff₀ hσβ_pos hδ_pos).mp hcomb
        linarith
      have h1β : (39 / 121 : ℝ) * δ ≤ 1 - β := by
        have : σ - β = δ + (1 - β) := by dsimp [σ]; ring
        linarith
      calc c₀ / L ≤ (1 / (200 * K)) / L :=
            div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le
        _ = (1 / 5 : ℝ) * δ := by dsimp [δ]; ring
        _ ≤ (39 / 121 : ℝ) * δ := by linarith
        _ ≤ 1 - β := h1β

private lemma gammaFactor_ne_zero_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

private lemma analyticAt_gammaFactor_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ χ.gammaFactor s := by
  have hi : Differentiable ℂ (fun w => (χ.gammaFactor w)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ χ.gammaFactor {w : ℂ | 0 < w.re} := by
    intro w hw
    have h := (hi w).inv (inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ hw))
    change DifferentiableAt ℂ (fun z => ((χ.gammaFactor z)⁻¹)⁻¹) w at h
    have heq : (fun z => ((χ.gammaFactor z)⁻¹)⁻¹) = χ.gammaFactor := by
      funext z; exact inv_inv _
    rw [heq] at h
    exact h.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

private lemma rootNumber_ne_zero_of_primitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ.rootNumber ≠ 0 := by
  intro h0
  have he := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [h0, mul_zero, zero_mul, show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at he
  have hL2 : χ.LFunction 2 ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num)
  have hG2 : χ.gammaFactor 2 ≠ 0 := gammaFactor_ne_zero_of_re_pos χ (by norm_num)
  rw [χ.LFunction_eq_completed_div_gammaFactor 2 (.inl (by norm_num)), he, zero_div] at hL2
  exact hL2 rfl

lemma primitive_reflect_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : χ.LFunction s = 0) : (χ⁻¹).LFunction (1 - s) = 0 := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at h0
  have h1s0 : (1 : ℂ) - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hcomp : χ.completedLFunction s = 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0), div_eq_zero_iff] at hz
    exact hz.resolve_right (gammaFactor_ne_zero_of_re_pos χ h0)
  rw [(χ⁻¹).LFunction_eq_completed_div_gammaFactor (1 - s) (.inl h1s0),
    hχ.inv.completedLFunction_one_sub]
  simp [hcomp]

lemma primitive_order_reflect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderNatAt χ.LFunction s = analyticOrderNatAt (χ⁻¹).LFunction (1 - s) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ U := ⟨h0, h1⟩
  let Cfun : ℂ → ℂ := fun w =>
    (χ.gammaFactor w)⁻¹ * ((q : ℂ) ^ ((1 - w) - 1 / 2) * (χ.rootNumber * (χ⁻¹).gammaFactor (1 - w)))
  have hfe : χ.LFunction =ᶠ[𝓝 s] fun w => Cfun w * (χ⁻¹).LFunction (1 - w) := by
    filter_upwards [hUopen.mem_nhds hsU] with w hw
    have hw0 : w ≠ 0 := by intro h; subst h; simp [U] at hw
    have hw2 : w.re < 1 := hw.2
    have h1w0 : (1 : ℂ) - w ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hw2]
    have hG1 : (χ⁻¹).gammaFactor (1 - w) ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos χ⁻¹ (by simp; linarith [hw2])
    have he := hχ.completedLFunction_one_sub (1 - w)
    rw [sub_sub_cancel] at he
    have hL1 : (χ⁻¹).completedLFunction (1 - w) =
        (χ⁻¹).LFunction (1 - w) * (χ⁻¹).gammaFactor (1 - w) := by
      rw [(χ⁻¹).LFunction_eq_completed_div_gammaFactor (1 - w) (.inl h1w0),
        div_mul_cancel₀ _ hG1]
    rw [χ.LFunction_eq_completed_div_gammaFactor w (.inl hw0), he, hL1]
    dsimp [Cfun]
    ring
  have hC_ne : Cfun s ≠ 0 := by
    dsimp [Cfun]
    refine mul_ne_zero (inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ h0)) ?_
    refine mul_ne_zero ?_ (mul_ne_zero (rootNumber_ne_zero_of_primitive hχ)
      (gammaFactor_ne_zero_of_re_pos χ⁻¹ (by simp; linarith)))
    exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hC_an : AnalyticAt ℂ Cfun s := by
    dsimp [Cfun]
    have h1 : AnalyticAt ℂ (fun w => (χ.gammaFactor w)⁻¹) s :=
      (analyticAt_gammaFactor_of_re_pos χ h0).inv (gammaFactor_ne_zero_of_re_pos χ h0)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have h2 : AnalyticAt ℂ (fun w : ℂ => (q : ℂ) ^ ((1 - w) - 1 / 2)) s := by
      have hd : Differentiable ℂ (fun w : ℂ => (q : ℂ) ^ ((1 - w) - 1 / 2)) := fun w =>
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).sub_const _).const_cpow (.inl hq0)
      exact hd.analyticAt s
    have h3 : AnalyticAt ℂ (fun w : ℂ => (χ⁻¹).gammaFactor (1 - w)) s :=
      (analyticAt_gammaFactor_of_re_pos χ⁻¹ (by simp; linarith)).comp
        (analyticAt_const.sub analyticAt_id)
    exact h1.mul (h2.mul (analyticAt_const.mul h3))
  have hL1_an : AnalyticAt ℂ (χ⁻¹).LFunction (1 - s) := by
    have h1s1 : (1 : ℂ) - s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hdiff : DifferentiableOn ℂ (χ⁻¹).LFunction {w : ℂ | w ≠ 1} := fun w hw =>
      ((χ⁻¹).differentiableAt_LFunction w (.inl hw)).differentiableWithinAt
    exact hdiff.analyticAt (compl_singleton_mem_nhds h1s1)
  have hcomp_an : AnalyticAt ℂ (fun w => (χ⁻¹).LFunction (1 - w)) s :=
    hL1_an.comp (analyticAt_const.sub analyticAt_id)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hfe, analyticOrderAt_fun_mul hC_an hcomp_an,
    hC_an.analyticOrderAt_eq_zero.mpr hC_ne, zero_add]
  have hderiv : deriv (fun w : ℂ => 1 - w) s ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := (hasDerivAt_id s).const_sub 1
    rw [hd.deriv]; norm_num
  have hcomp_ord := analyticOrderAt_comp_of_deriv_ne_zero (f := (χ⁻¹).LFunction)
    (g := fun w : ℂ => 1 - w) (analyticAt_const.sub analyticAt_id) hderiv
  exact congrArg ENat.toNat (by simpa only [Function.comp_def] using hcomp_ord)

theorem unit_window_zero_count_strip {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      200 * Real.log ((q : ℝ) * (|t| + 2) + 2) := by
  let Zright := Z.filter (fun z => (1 / 2 : ℝ) ≤ z.re)
  let Zleft := Z.filter (fun z => ¬ ((1 / 2 : ℝ) ≤ z.re))
  have hsplit : (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) =
      (∑ z ∈ Zright, (analyticOrderNatAt χ.LFunction z : ℝ)) +
        (∑ z ∈ Zleft, (analyticOrderNatAt χ.LFunction z : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Z (fun z : ℂ => (1 / 2 : ℝ) ≤ z.re) _).symm
  have hright_bound :
      (∑ z ∈ Zright, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        100 * Real.log ((q : ℝ) * (|t| + 2) + 2) := by
    obtain ⟨Zr, hZr, _, hCount, _⟩ := regL_disk_partial_fraction χ t
    have hsub : Zright ⊆ Zr := by
      intro z hz
      obtain ⟨hzZ, hre⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0, h1, him, hL0⟩ := hZ z hzZ
      change z ∈ (Zr : Set ℂ)
      rw [hZr]
      refine ⟨?_, (regL_zero_iff χ (by intro h; simp [h] at h1)).mpr hL0⟩
      rw [mem_closedBall_iff_norm]
      have hsq : ‖z - (⟨2, t⟩ : ℂ)‖ ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have ha : (z.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
        have hb : (z.im - t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) him 2
          simpa only [sq_abs] using this
        nlinarith
      nlinarith [norm_nonneg (z - (⟨2, t⟩ : ℂ))]
    calc
      (∑ z ∈ Zright, (analyticOrderNatAt χ.LFunction z : ℝ))
        = ∑ z ∈ Zright, (analyticOrderNatAt (regL χ) z : ℝ) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have h1 := (hZ z (Finset.mem_filter.mp hz).1).2.1
          rw [regL_analyticOrderNatAt χ (by intro h; simp [h] at h1)]
      _ ≤ ∑ z ∈ Zr, (analyticOrderNatAt (regL χ) z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ 100 * Real.log ((q : ℝ) * (|t| + 2) + 2) := hCount
  have hleft_bound :
      (∑ z ∈ Zleft, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        100 * Real.log ((q : ℝ) * (|t| + 2) + 2) := by
    obtain ⟨Zl, hZl, _, hCount, _⟩ := regL_disk_partial_fraction (χ⁻¹) (-t)
    have hlog_eq : Real.log ((q : ℝ) * (|-t| + 2) + 2) = Real.log ((q : ℝ) * (|t| + 2) + 2) := by
      rw [abs_neg]
    rw [hlog_eq] at hCount
    let refl : ℂ → ℂ := fun z => 1 - z
    have hmaps : Zleft.image refl ⊆ Zl := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hzZ, hre⟩ := Finset.mem_filter.mp hz
      push Not at hre
      obtain ⟨h0, h1, him, hL0⟩ := hZ z hzZ
      have hL0' : (χ⁻¹).LFunction (1 - z) = 0 := primitive_reflect_zero hχ h0 h1 hL0
      have h1w : (1 - z).re < 1 := by simp; linarith
      change (1 - z) ∈ (Zl : Set ℂ)
      rw [hZl]
      refine ⟨?_, (regL_zero_iff (χ⁻¹) (by intro h; simp [h] at h1w)).mpr hL0'⟩
      rw [mem_closedBall_iff_norm]
      have hsq : ‖(1 - z) - (⟨2, -t⟩ : ℂ)‖ ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
        have ha : (1 - z.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
        have hb : (-z.im - -t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) him 2
          rw [sq_abs] at this
          nlinarith
        nlinarith
      nlinarith [norm_nonneg ((1 - z) - (⟨2, -t⟩ : ℂ))]
    have hinj : Function.Injective refl := fun a b h => by dsimp [refl] at h; linear_combination -h
    calc
      (∑ z ∈ Zleft, (analyticOrderNatAt χ.LFunction z : ℝ))
        = ∑ z ∈ Zleft, (analyticOrderNatAt (regL (χ⁻¹)) (refl z) : ℝ) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          obtain ⟨h0, h1, _, _⟩ := hZ z (Finset.mem_filter.mp hz).1
          have h1r : refl z ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp [refl] at this; linarith
          rw [primitive_order_reflect hχ h0 h1, regL_analyticOrderNatAt (χ⁻¹) h1r]
      _ = ∑ w ∈ Zleft.image refl, (analyticOrderNatAt (regL (χ⁻¹)) w : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      _ ≤ ∑ w ∈ Zl, (analyticOrderNatAt (regL (χ⁻¹)) w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ 100 * Real.log ((q : ℝ) * (|t| + 2) + 2) := hCount
  rw [hsplit]
  linarith

end ZeroFreePart
end

section
open Complex Metric Set Filter Topology BigOperators Finset
open DirichletCharacter ArithmeticFunction
open GoldbachR581 GoldbachR581.Triangular

namespace PntApPart

open scoped Classical

lemma exp_le_two_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : Real.exp u ≤ 2 := by
  have h1 : Real.exp u ^ 2 ≤ Real.exp 1 := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos u]

lemma mellin_norm_le_exp {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    ‖Triangular.mellin d z‖ ≤ Real.exp (d * |z.re|) := by
  have hmain := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id d z hd hz
  change (∫ v : ℝ in -d..d, ((1 / d * (1 - |v| / d) : ℝ) : ℂ) * Complex.exp (z * ↑v)) =
    Triangular.mellin d z at hmain
  rw [← hmain]
  have hle : -d ≤ d := by linarith
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
  have hint_l : IntervalIntegrable (fun v : ℝ => ‖↑(1 / d * (1 - |v| / d)) * Complex.exp (z * ↑v)‖)
      MeasureTheory.volume (-d) d := by
    have hc : Continuous (fun v : ℝ => ‖↑(1 / d * (1 - |v| / d)) * Complex.exp (z * ↑v)‖) := by
      fun_prop
    exact hc.intervalIntegrable (-d) d
  have hint_r : IntervalIntegrable (fun v : ℝ => (1 / d * (1 - |v| / d)) * Real.exp (d * |z.re|))
      MeasureTheory.volume (-d) d := by
    have hc : Continuous (fun v : ℝ => (1 / d * (1 - |v| / d)) * Real.exp (d * |z.re|)) := by
      fun_prop
    exact hc.intervalIntegrable (-d) d
  calc
    (∫ v : ℝ in -d..d, ‖↑(1 / d * (1 - |v| / d)) * Complex.exp (z * ↑v)‖)
      ≤ ∫ v : ℝ in -d..d, (1 / d * (1 - |v| / d)) * Real.exp (d * |z.re|) := by
        refine intervalIntegral.integral_mono_on hle hint_l hint_r fun v hv => ?_
        have habs : |v| ≤ d := abs_le.mpr hv
        have hker : 0 ≤ 1 / d * (1 - |v| / d) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hd habs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hker, Complex.norm_exp]
        have hre : (z * (v : ℂ)).re = z.re * v := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hker
        have h2 : z.re * v ≤ |z.re| * |v| := by
          rw [← abs_mul]; exact le_abs_self _
        calc z.re * v ≤ |z.re| * |v| := h2
          _ ≤ |z.re| * d := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ = d * |z.re| := mul_comm _ _
    _ = (∫ v : ℝ in -d..d, 1 / d * (1 - |v| / d)) * Real.exp (d * |z.re|) :=
        intervalIntegral.integral_mul_const _ _
    _ = Real.exp (d * |z.re|) := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker d hd, one_mul]

lemma abs_exp_sub_one_le {v : ℝ} (hv : |v| ≤ 1 / 2) : |Real.exp v - 1| ≤ 2 * |v| := by
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  rw [abs_le]
  constructor
  · have h1 := Real.add_one_le_exp v
    rcases le_total 0 v with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_nonpos h0]; linarith
  · rcases le_total 0 v with h0 | h0
    · rw [abs_of_nonneg h0]
      have h1 : (1 - v) * Real.exp v ≤ 1 := by
        have h := Real.add_one_le_exp (-v)
        have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos v).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos v).ne'] at hm
        linarith
      have hden : (1 / 2 : ℝ) ≤ 1 - v := by linarith
      have hexp : Real.exp v ≤ 1 / (1 - v) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hfrac : 1 / (1 - v) - 1 ≤ 2 * v := by
        rw [show 1 / (1 - v) - 1 = v / (1 - v) by field_simp [(show 1 - v ≠ 0 by linarith)]; ring]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · rw [abs_of_nonpos h0]
      have h1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr h0
      linarith

lemma mellin_one_sub_one_norm {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖mellin δ 1 - 1‖ ≤ 2 * δ := by
  have hmain := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ 1 hδ one_ne_zero
  change (∫ v : ℝ in -δ..δ, ↑(1 / δ * (1 - |v| / δ)) * Complex.exp ((1 : ℂ) * ↑v)) = mellin δ 1 at hmain
  have hker1 : (∫ v : ℝ in -δ..δ, (↑(1 / δ * (1 - |v| / δ)) : ℂ)) = 1 := by
    have h := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
    rw [intervalIntegral.integral_ofReal, h, Complex.ofReal_one]
  have hle : -δ ≤ δ := by linarith
  have hint1 : IntervalIntegrable (fun v : ℝ => (↑(1 / δ * (1 - |v| / δ)) : ℂ) * Complex.exp (v : ℂ))
      MeasureTheory.volume (-δ) δ :=
    (show Continuous _ by fun_prop).intervalIntegrable (-δ) δ
  have hint2 : IntervalIntegrable (fun v : ℝ => (↑(1 / δ * (1 - |v| / δ)) : ℂ))
      MeasureTheory.volume (-δ) δ :=
    (show Continuous _ by fun_prop).intervalIntegrable (-δ) δ
  have hmain' : (∫ v : ℝ in -δ..δ, (↑(1 / δ * (1 - |v| / δ)) : ℂ) * Complex.exp (v : ℂ)) =
      Triangular.mellin δ 1 := by
    rw [← hmain]
    refine intervalIntegral.integral_congr fun v _ => by rw [one_mul]
  have hdiff : Triangular.mellin δ 1 - 1 =
      ∫ v : ℝ in -δ..δ, (↑(1 / δ * (1 - |v| / δ)) : ℂ) * (Complex.exp (v : ℂ) - 1) := by
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [hmain', hker1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun v _ => by ring
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
  have hint_l : IntervalIntegrable
      (fun v : ℝ => ‖(↑(1 / δ * (1 - |v| / δ)) : ℂ) * (Complex.exp (v : ℂ) - 1)‖)
      MeasureTheory.volume (-δ) δ :=
    (show Continuous _ by fun_prop).intervalIntegrable (-δ) δ
  have hint_r : IntervalIntegrable (fun v : ℝ => (1 / δ * (1 - |v| / δ)) * (2 * δ))
      MeasureTheory.volume (-δ) δ :=
    (show Continuous _ by fun_prop).intervalIntegrable (-δ) δ
  calc
    (∫ v : ℝ in -δ..δ, ‖(↑(1 / δ * (1 - |v| / δ)) : ℂ) * (Complex.exp (v : ℂ) - 1)‖)
      ≤ ∫ v : ℝ in -δ..δ, (1 / δ * (1 - |v| / δ)) * (2 * δ) := by
        refine intervalIntegral.integral_mono_on hle hint_l hint_r fun v hv => ?_
        have habs : |v| ≤ δ := abs_le.mpr hv
        have hker : 0 ≤ 1 / δ * (1 - |v| / δ) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ habs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hker]
        refine mul_le_mul_of_nonneg_left ?_ hker
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact (abs_exp_sub_one_le (habs.trans hd)).trans (by linarith)
    _ = (∫ v : ℝ in -δ..δ, 1 / δ * (1 - |v| / δ)) * (2 * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ = 2 * δ := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ, one_mul]

lemma dirichletOrder_eq_natOrder_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have hne : z ≠ 1 := by intro h; simp [h] at hz
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl hne)
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht; simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

lemma criticalZeroTerm_eq_ite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) :
    dirichletCriticalZeroTerm χ W z =
      if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
        ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * W z
      else 0 := by
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
    · rw [dirichletCriticalZeroTerm, ite_eq_left hz, ite_eq_left ⟨hz.1, hz.2, hzero⟩,
        dirichletOrder_eq_natOrder_strip χ hz.2, Int.cast_natCast]
    · have hne : z ≠ 1 := by intro h; have := hz.2; norm_num [h] at this
      have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl hne)
      have horder := ha.analyticOrderAt_eq_zero.mpr hzero
      rw [dirichletCriticalZeroTerm, ite_eq_left hz, ite_eq_right (fun h => hzero h.2.2),
        dirichletOrder_eq_natOrder_strip χ hz.2]
      simp [analyticOrderNatAt, horder]
  · rw [dirichletCriticalZeroTerm, ite_eq_right hz, ite_eq_right (fun h => hz ⟨h.1, h.2.1⟩)]

lemma laplace_goldbachWindow_eq {x δ : ℝ} {z : ℂ} (hx : 2 ≤ x) (hδ : 0 < δ) (hz : z ≠ 0) :
    laplaceTransform (goldbachWindow x δ) z = upperReference x δ z - lowerReference z := by
  change laplace (difference (Real.log x) δ (3 / 8) (1 / 4)) z = _
  rw [laplace_difference hδ (by norm_num) hz, sub_div, upperReference, lowerReference,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0)),
    ← Complex.ofReal_log (by linarith : 0 ≤ x)]

lemma norm_trivial_goldbachWindow_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖∑' n, laplaceTransform (goldbachWindow x δ) (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log x + 1) := by
  have he := goldbachWindow_endpoints hx hδ hd
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have ha : (1 / 8 : ℝ) ≤ Real.log x + δ := by linarith [Real.log_two_gt_d9]
  change ‖∑' n, laplace (goldbachWindow x δ) (dirichletTrivialZero χ n)‖ ≤ _
  have h1 := norm_laplace_tsum_of_negative_real_parts ha
    (continuous_iff_continuousAt.mpr fun t =>
      (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt)
    (difference_tsupport hδ (by norm_num) he.1 he.2)
    (norm_difference_le_one hδ (by norm_num)) (dirichletTrivialZero χ) (fun n => by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re])
  change ‖∑' n, laplace (difference (Real.log x) δ (3 / 8) (1 / 4)) (dirichletTrivialZero χ n)‖ ≤ _
  linarith [h1]

lemma strip_window_sum_le_of_count
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hCount : ∀ (t : ℝ) (Z : Finset ℂ),
      (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        200 * Real.log ((q : ℝ) * (|t| + 2) + 2))
    {T : ℝ} (hT : 2 ≤ T) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      800 * T * Real.log ((q : ℝ) * (T + 3) + 2) := by
  let M : ℕ := Nat.ceil T
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcover : ∀ z ∈ Z, ∃ m ∈ I, |z.im - (m : ℝ)| ≤ 1 / 2 := by
    intro z hz
    let m : ℤ := round z.im
    refine ⟨m, ?_, abs_sub_round z.im⟩
    rw [Finset.mem_Icc]
    have him : |z.im| ≤ T := (hZ z hz).2.2.1
    have hTM : T ≤ (M : ℝ) := Nat.le_ceil T
    have habs_m : |(m : ℝ)| ≤ (M : ℝ) := by
      have h1 : |z.im - (m : ℝ)| ≤ 1 / 2 := abs_sub_round z.im
      have h2 : |(m : ℝ)| ≤ |z.im| + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) z.im
        rw [abs_sub_comm] at this
        linarith
      have h3 : (|(m : ℝ)|) < (M : ℝ) + 1 := by linarith
      have hm_nat : (m.natAbs : ℝ) < (M : ℝ) + 1 := by
        have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      have hm_le : m.natAbs ≤ M := by
        have : m.natAbs < M + 1 := by exact_mod_cast hm_nat
        omega
      have hcast2 : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast2]
      exact_mod_cast hm_le
    obtain ⟨hl, hr⟩ := abs_le.mp habs_m
    have hl' : -(M : ℤ) ≤ m := by exact_mod_cast hl
    have hr' : m ≤ (M : ℤ) := by exact_mod_cast hr
    exact ⟨hl', hr'⟩
  have hpoint : ∀ z ∈ Z,
      (analyticOrderNatAt χ.LFunction z : ℝ) ≤
        ∑ m ∈ I, if |z.im - (m : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0 := by
    intro z hz
    obtain ⟨m, hmI, hm⟩ := hcover z hz
    calc
      (analyticOrderNatAt χ.LFunction z : ℝ)
        = if |z.im - (m : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0 := by
          rw [ite_eq_left hm]
      _ ≤ ∑ k ∈ I, if |z.im - (k : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0 :=
          Finset.single_le_sum (f := fun k : ℤ =>
            if |z.im - (k : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0)
            (fun k _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) hmI
  have hbin : ∀ m ∈ I,
      (∑ z ∈ Z, if |z.im - (m : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0) ≤
        200 * Real.log ((q : ℝ) * (T + 3) + 2) := by
    intro m hm
    rw [← Finset.sum_filter]
    have hc := hCount (m : ℝ) (Z.filter fun z => |z.im - (m : ℝ)| ≤ 1 / 2) (fun z hz => by
      obtain ⟨hzZ, hzm⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0, h1, _, hL⟩ := hZ z hzZ
      exact ⟨h0, h1, hzm, hL⟩)
    refine hc.trans ?_
    have hm_le : |(m : ℝ)| ≤ T + 1 := by
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
      have hM : (M : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have hl' : -(M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl
      have hr' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    nlinarith
  have hIcard : (I.card : ℝ) ≤ 4 * T := by
    have hcard : I.card = 2 * M + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    rw [hcard]
    have hM : (M : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (T + 3) + 2) :=
    Real.log_nonneg (by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      nlinarith)
  calc
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ))
      ≤ ∑ z ∈ Z, ∑ m ∈ I,
          if |z.im - (m : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0 :=
        Finset.sum_le_sum hpoint
    _ = ∑ m ∈ I, ∑ z ∈ Z,
          if |z.im - (m : ℝ)| ≤ 1 / 2 then (analyticOrderNatAt χ.LFunction z : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _m ∈ I, 200 * Real.log ((q : ℝ) * (T + 3) + 2) := Finset.sum_le_sum hbin
    _ = (I.card : ℝ) * (200 * Real.log ((q : ℝ) * (T + 3) + 2)) := by simp
    _ ≤ (4 * T) * (200 * Real.log ((q : ℝ) * (T + 3) + 2)) :=
        mul_le_mul_of_nonneg_right hIcard (by positivity)
    _ = 800 * T * Real.log ((q : ℝ) * (T + 3) + 2) := by ring

lemma strip_tail_tsum_bound
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hCount : ∀ (t : ℝ) (Z : Finset ℂ),
      (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        200 * Real.log ((q : ℝ) * (|t| + 2) + 2))
    {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A)
    (F : ℂ → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ z, F z ≠ 0 → 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 ∧ T ≤ |z.im| ∧
      F z ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3)) :
    Summable F ∧ (∑' z, F z) ≤ 1600 * A * Real.log ((q : ℝ) * T + 2) / T ^ 2 := by
  have hfin_bound : ∀ S : Finset ℂ,
      (∑ z ∈ S, F z) ≤ 1600 * A * Real.log ((q : ℝ) * T + 2) / T ^ 2 := by
    intro S
    let S' := S.filter (fun z => F z ≠ 0)
    have hSeq : (∑ z ∈ S, F z) = ∑ z ∈ S', F z := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot => ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hz, hne⟩)
    rw [hSeq]
    let bin : ℂ → ℕ := fun z => ⌊|z.im| - T⌋₊
    let M : ℕ := (S'.image bin).sup id
    have hmaps : ∀ z ∈ S', bin z ∈ Finset.range (M + 1) := by
      intro z hz
      rw [Finset.mem_range]
      have hle : bin z ≤ M := Finset.le_sup (f := id) (Finset.mem_image_of_mem bin hz)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_ge : Real.log 4 ≤ Real.log ((q : ℝ) * T + 2) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    have hlog_pos : 0 < Real.log ((q : ℝ) * T + 2) :=
      lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog_ge
    have hbin_le : ∀ k ∈ Finset.range (M + 1),
        (∑ z ∈ S'.filter (fun z => bin z = k), F z) ≤
          400 * A * (3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T) / (T + (k : ℝ)) ^ 3 := by
      intro k _
      let Bk := S'.filter (fun z => bin z = k)
      let Bpos := Bk.filter (fun z => 0 ≤ z.im)
      let Bneg := Bk.filter (fun z => ¬ (0 ≤ z.im))
      have hBk_im : ∀ z ∈ Bk, T + (k : ℝ) ≤ |z.im| ∧ |z.im| < T + (k : ℝ) + 1 := by
        intro z hz
        obtain ⟨hzS', hzk⟩ := Finset.mem_filter.mp hz
        have hTle : T ≤ |z.im| := (hF z (Finset.mem_filter.mp hzS').2).2.2.2.1
        have h1 := Nat.floor_le (sub_nonneg.mpr hTle)
        have h2 := Nat.lt_floor_add_one (|z.im| - T)
        change (bin z : ℝ) ≤ |z.im| - T at h1
        change |z.im| - T < (bin z : ℝ) + 1 at h2
        rw [hzk] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hsum_le : (∑ z ∈ Bk, F z) ≤
          (A / (T + (k : ℝ)) ^ 3) * ∑ z ∈ Bk, (analyticOrderNatAt χ.LFunction z : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        have hFz := (hF z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).2.2.2.2
        have him := (hBk_im z hz).1
        have hTk : 0 < T + (k : ℝ) := by positivity
        calc F z ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := hFz
          _ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / (T + (k : ℝ)) ^ 3) := by
              refine mul_le_mul_of_nonneg_left ?_ hA
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hTk 3)
                (pow_le_pow_left₀ hTk.le him 3)
          _ = A / (T + (k : ℝ)) ^ 3 * (analyticOrderNatAt χ.LFunction z : ℝ) := by ring
      have hsplit : (∑ z ∈ Bk, (analyticOrderNatAt χ.LFunction z : ℝ)) =
          (∑ z ∈ Bpos, (analyticOrderNatAt χ.LFunction z : ℝ)) +
            (∑ z ∈ Bneg, (analyticOrderNatAt χ.LFunction z : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not Bk (fun z : ℂ => 0 ≤ z.im) _).symm
      have hBpos : (∑ z ∈ Bpos, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
          200 * Real.log ((q : ℝ) * (|(T + (k : ℝ) + 1 / 2)| + 2) + 2) := by
        refine hCount (T + (k : ℝ) + 1 / 2) Bpos fun z hz => ?_
        obtain ⟨hzBk, hge0⟩ := Finset.mem_filter.mp hz
        obtain ⟨h0, h1, hL, _, _⟩ := hF z (Finset.mem_filter.mp (Finset.mem_filter.mp hzBk).1).2
        obtain ⟨hl, hr⟩ := hBk_im z hzBk
        rw [abs_of_nonneg hge0] at hl hr
        exact ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith⟩, hL⟩
      have hBneg : (∑ z ∈ Bneg, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
          200 * Real.log ((q : ℝ) * (|-(T + (k : ℝ) + 1 / 2)| + 2) + 2) := by
        refine hCount (-(T + (k : ℝ) + 1 / 2)) Bneg fun z hz => ?_
        obtain ⟨hzBk, hlt0⟩ := Finset.mem_filter.mp hz
        push Not at hlt0
        obtain ⟨h0, h1, hL, _, _⟩ := hF z (Finset.mem_filter.mp (Finset.mem_filter.mp hzBk).1).2
        obtain ⟨hl, hr⟩ := hBk_im z hzBk
        rw [abs_of_neg hlt0] at hl hr
        exact ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith⟩, hL⟩
      rw [abs_neg] at hBneg
      have hlogk : Real.log ((q : ℝ) * (|(T + (k : ℝ) + 1 / 2)| + 2) + 2) ≤
          3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T := by
        rw [abs_of_nonneg (by positivity)]
        have harg : (q : ℝ) * (T + (k : ℝ) + 1 / 2 + 2) + 2 ≤
            4 * ((q : ℝ) * T + 2) * (1 + (k : ℝ) / T) := by
          have hTne : T ≠ 0 := by linarith
          have hmul : 4 * ((q : ℝ) * T + 2) * (1 + (k : ℝ) / T) =
              4 * (q : ℝ) * T + 4 * (q : ℝ) * (k : ℝ) + 8 + 8 * (k : ℝ) / T := by
            field_simp [hTne]; ring
          rw [hmul]
          have h8k : 0 ≤ 8 * (k : ℝ) / T := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hlog_1 : Real.log (1 + (k : ℝ) / T) ≤ (k : ℝ) / T := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (k : ℝ) / T by positivity)
          linarith
        calc
          Real.log ((q : ℝ) * (T + (k : ℝ) + 1 / 2 + 2) + 2)
            ≤ Real.log (4 * ((q : ℝ) * T + 2) * (1 + (k : ℝ) / T)) :=
              Real.log_le_log (by positivity) harg
          _ = Real.log 4 + Real.log ((q : ℝ) * T + 2) + Real.log (1 + (k : ℝ) / T) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by positivity)]
          _ ≤ 3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T := by linarith
      have htot : (∑ z ∈ Bk, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
          400 * (3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T) := by
        rw [hsplit]; linarith
      calc
        (∑ z ∈ Bk, F z)
          ≤ (A / (T + (k : ℝ)) ^ 3) * ∑ z ∈ Bk, (analyticOrderNatAt χ.LFunction z : ℝ) := hsum_le
        _ ≤ (A / (T + (k : ℝ)) ^ 3) * (400 * (3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = 400 * A * (3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T) / (T + (k : ℝ)) ^ 3 := by ring
    have hsum1 := sum_reciprocal_cubes T hT M
    have hsum2 : (∑ k ∈ Finset.range (M + 1), ((k : ℝ) / T) / (T + (k : ℝ)) ^ 3) ≤
        1 / (2 * T ^ 2) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_div, add_zero]
      have heq : (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) / T) / (T + ((k + 1 : ℕ) : ℝ)) ^ 3) =
          (1 / T) * ∑ k ∈ Finset.range M, ((k : ℝ) + 1) / (T + (k : ℝ) + 1) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [heq]
      have hw := sum_weighted_reciprocal_cubes T (by linarith) M
      calc
        (1 / T) * ∑ k ∈ Finset.range M, ((k : ℝ) + 1) / (T + (k : ℝ) + 1) ^ 3
          ≤ (1 / T) * (1 / (2 * T)) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 1 / (2 * T ^ 2) := by ring
    calc
      (∑ k ∈ Finset.range (M + 1), ∑ z ∈ S'.filter (fun z => bin z = k), F z)
        ≤ ∑ k ∈ Finset.range (M + 1),
            400 * A * (3 * Real.log ((q : ℝ) * T + 2) + (k : ℝ) / T) / (T + (k : ℝ)) ^ 3 :=
          Finset.sum_le_sum hbin_le
      _ = 400 * A * (3 * Real.log ((q : ℝ) * T + 2) *
            (∑ k ∈ Finset.range (M + 1), 1 / (T + (k : ℝ)) ^ 3) +
            ∑ k ∈ Finset.range (M + 1), ((k : ℝ) / T) / (T + (k : ℝ)) ^ 3) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 400 * A * (3 * Real.log ((q : ℝ) * T + 2) * ((41 / 50 : ℝ) / T ^ 2) +
            1 / (2 * T ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity)) hsum2
      _ ≤ 1600 * A * Real.log ((q : ℝ) * T + 2) / T ^ 2 := by
          have h1 : 1 / (2 * T ^ 2) ≤ Real.log ((q : ℝ) * T + 2) / T ^ 2 := by
            have hlog1 : (1 / 2 : ℝ) ≤ Real.log ((q : ℝ) * T + 2) := by
              have h2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
              linarith [Real.log_two_gt_d9]
            rw [show 1 / (2 * T ^ 2) = (1 / 2 : ℝ) / T ^ 2 by ring]
            exact div_le_div_of_nonneg_right hlog1 (by positivity)
          have hcomb : 3 * Real.log ((q : ℝ) * T + 2) * ((41 / 50 : ℝ) / T ^ 2) +
              1 / (2 * T ^ 2) ≤ 4 * Real.log ((q : ℝ) * T + 2) / T ^ 2 := by
            have hlin : 3 * Real.log ((q : ℝ) * T + 2) * ((41 / 50 : ℝ) / T ^ 2) =
                (123 / 50 : ℝ) * (Real.log ((q : ℝ) * T + 2) / T ^ 2) := by ring
            have h4 : 4 * Real.log ((q : ℝ) * T + 2) / T ^ 2 =
                4 * (Real.log ((q : ℝ) * T + 2) / T ^ 2) := by ring
            have hpos : 0 ≤ Real.log ((q : ℝ) * T + 2) / T ^ 2 := by positivity
            linarith
          calc
            400 * A * (3 * Real.log ((q : ℝ) * T + 2) * ((41 / 50 : ℝ) / T ^ 2) + 1 / (2 * T ^ 2))
              ≤ 400 * A * (4 * Real.log ((q : ℝ) * T + 2) / T ^ 2) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = 1600 * A * Real.log ((q : ℝ) * T + 2) / T ^ 2 := by ring
  have hsum : Summable F := summable_of_sum_le hF0 hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

set_option maxHeartbeats 600000 in
lemma smoothed_explicit_formula_primitive
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hZF : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2) + 2) ≤ 1 - ρ.re)
    (hRefl : ∀ (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ {s : ℂ}, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → (χ⁻¹).LFunction (1 - s) = 0)
    (hCount : ∀ (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ (t : ℝ) (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) →
        (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
          200 * Real.log ((q : ℝ) * (|t| + 2) + 2))
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {x δ T : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (hT : 2 ≤ T) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) -
      (if q = 1 then (x : ℂ) else 0)‖ ≤
      (2 * δ * x + 200) + 5 * (Real.log x + 1) +
        (16000 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 + 120000 * Real.log (2 * (q : ℝ) + 2)) +
        16000 * x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) +
        1600 / c₀ * T * (Real.log ((q : ℝ) * (T + 3) + 2)) ^ 2 * x *
          Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
  let H := goldbachWindow x δ
  have he := goldbachWindow_endpoints hx hδ hd
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log x + δ) :=
    difference_tsupport hδ (by norm_num) he.1 he.2
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log x + δ) :=
    laplace_difference_cubic_decay hδ (by norm_num) he.1 he.2
  have hab : (1 / 8 : ℝ) ≤ Real.log x + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)
  have hprime := goldbachWindow_mangoldt_sum χ hx hδ
  change mangoldtSum χ H = _ at hprime
  rw [← hprime, hmain]
  have hmain_err : ‖(if q = 1 then laplaceTransform H 1 else 0) -
      (if q = 1 then (x : ℂ) else 0)‖ ≤ 2 * δ * x + 200 := by
    split_ifs
    · rw [laplace_goldbachWindow_eq hx hδ one_ne_zero]
      have hU : upperReference x δ 1 = (x : ℂ) * mellin δ 1 := by
        simp [upperReference]
      rw [hU]
      have heq : (x : ℂ) * mellin δ 1 - lowerReference 1 - (x : ℂ) =
          (x : ℂ) * (mellin δ 1 - 1) - lowerReference 1 := by ring
      rw [heq]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
        have := mul_le_mul_of_nonneg_left (mellin_one_sub_one_norm hδ hd) (by linarith : 0 ≤ x)
        linarith
      · unfold lowerReference
        rw [div_one, norm_mul, Complex.norm_exp]
        have hre : (((3 / 8 : ℝ) : ℂ) * 1).re = 3 / 8 := by simp
        rw [hre]
        have hm := mellin_norm_le_exp (show (0 : ℝ) < 1 / 4 by norm_num) one_ne_zero
        have he1 : Real.exp (3 / 8 : ℝ) ≤ 2 := exp_le_two_of_le_half (by norm_num)
        have hm2 : ‖Triangular.mellin (1 / 4) 1‖ ≤ 2 := by
          have : Real.exp (1 / 4 * |(1 : ℂ).re|) = Real.exp (1 / 4) := by simp
          rw [this] at hm
          exact hm.trans (exp_le_two_of_le_half (by norm_num))
        calc Real.exp (3 / 8) * ‖Triangular.mellin (1 / 4) 1‖ ≤ 2 * 2 :=
              mul_le_mul he1 hm2 (norm_nonneg _) (by norm_num)
          _ ≤ 200 := by norm_num
    · simp; positivity
  have htriv_err := norm_trivial_goldbachWindow_all χ hx hδ hd
  obtain ⟨Z_T, hZ_T⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ T
  obtain ⟨Z_2, hZ_2⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ 2
  let U_low (z : ℂ) : ℂ := if z ∈ Z_T then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * upperReference x δ z else 0
  let U_hi (z : ℂ) : ℂ := if T < |z.im| then dirichletCriticalZeroTerm χ (upperReference x δ) z else 0
  let L_low (z : ℂ) : ℂ := if z ∈ Z_2 then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z else 0
  let L_hi (z : ℂ) : ℂ := if 2 < |z.im| then dirichletCriticalZeroTerm χ lowerReference z else 0
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      U_low z + U_hi z - (L_low z + L_hi z) := by
    intro z
    rw [criticalZeroTerm_eq_ite]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hz0 : z ≠ 0 := by intro h; simp [h] at hRoot
      rw [ite_eq_left hRoot, laplace_goldbachWindow_eq hx hδ hz0, mul_sub]
      have hU : ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * upperReference x δ z = U_low z + U_hi z := by
        dsimp [U_low, U_hi]
        rw [criticalZeroTerm_eq_ite, ite_eq_left hRoot]
        rcases le_or_gt |z.im| T with hle | hgt
        · rw [ite_eq_left ((hZ_T z).mpr ⟨hRoot.1, hRoot.2.1, hle, hRoot.2.2⟩),
            ite_eq_right (not_lt.mpr hle), add_zero]
        · rw [ite_eq_right (fun hm => (not_le.mpr hgt) ((hZ_T z).mp hm).2.2.1),
            ite_eq_left hgt, zero_add]
      have hL : ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z = L_low z + L_hi z := by
        dsimp [L_low, L_hi]
        rw [criticalZeroTerm_eq_ite, ite_eq_left hRoot]
        rcases le_or_gt |z.im| 2 with hle | hgt
        · rw [ite_eq_left ((hZ_2 z).mpr ⟨hRoot.1, hRoot.2.1, hle, hRoot.2.2⟩),
            ite_eq_right (not_lt.mpr hle), add_zero]
        · rw [ite_eq_right (fun hm => (not_le.mpr hgt) ((hZ_2 z).mp hm).2.2.1),
            ite_eq_left hgt, zero_add]
      rw [hU, hL]
    · have hnotT : z ∉ Z_T := fun hm => by
        have h := (hZ_T z).mp hm; exact hRoot ⟨h.1, h.2.1, h.2.2.2⟩
      have hnot2 : z ∉ Z_2 := fun hm => by
        have h := (hZ_2 z).mp hm; exact hRoot ⟨h.1, h.2.1, h.2.2.2⟩
      simp [U_low, U_hi, L_low, L_hi, hnotT, hnot2, criticalZeroTerm_eq_ite, hRoot]
  have hU_low_sum : Summable U_low :=
    summable_of_ne_finset_zero (s := Z_T) (fun z hz => ite_eq_right hz)
  have hL_low_sum : Summable L_low :=
    summable_of_ne_finset_zero (s := Z_2) (fun z hz => ite_eq_right hz)
  have hU_hi_res := strip_tail_tsum_bound (hCount q hχ) hT
    (show 0 ≤ 8 * x / δ ^ 2 by positivity) (fun z => ‖U_hi z‖) (fun _ => norm_nonneg _) (by
      intro z hz
      have hTz : T < |z.im| := by by_contra h; exact hz (by simp [U_hi, h])
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
        by_contra h; exact hz (by simp [U_hi, hTz, criticalZeroTerm_eq_ite, h])
      refine ⟨hRoot.1, hRoot.2.1, hRoot.2.2, hTz.le, ?_⟩
      dsimp [U_hi]
      rw [ite_eq_left hTz, criticalZeroTerm_eq_ite, ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
      have hz0 : z ≠ 0 := by intro h; simp [h] at hRoot
      have him_pos : 0 < |z.im| := by linarith
      have hxpow : ‖(x : ℂ) ^ z‖ ≤ x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        calc x ^ z.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hRoot.2.1.le
          _ = x := Real.rpow_one x
      have hm := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hz0
      change ‖Triangular.mellin δ z‖ ≤ 4 * Real.exp (δ * |z.re|) / (δ ^ 2 * ‖z‖ ^ 2) at hm
      have hexp : Real.exp (δ * |z.re|) ≤ 2 := by
        rw [abs_of_pos hRoot.1]
        exact exp_le_two_of_le_half (by nlinarith)
      have hm' : ‖Triangular.mellin δ z‖ ≤ 4 * 2 / (δ ^ 2 * ‖z‖ ^ 2) :=
        hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity))
      have hU_norm : ‖upperReference x δ z‖ ≤ (8 * x / δ ^ 2) / |z.im| ^ 3 := by
        unfold upperReference
        rw [norm_div, norm_mul]
        have h1 : ‖(x : ℂ) ^ z‖ * ‖Triangular.mellin δ z‖ / ‖z‖ ≤
            x * (4 * 2 / (δ ^ 2 * ‖z‖ ^ 2)) / ‖z‖ := by
          gcongr
        have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        calc ‖(x : ℂ) ^ z‖ * ‖Triangular.mellin δ z‖ / ‖z‖
            ≤ x * (4 * 2 / (δ ^ 2 * ‖z‖ ^ 2)) / ‖z‖ := h1
          _ = (8 * x / δ ^ 2) / ‖z‖ ^ 3 := by field_simp [hδ.ne', hnorm_pos.ne']; ring
          _ ≤ (8 * x / δ ^ 2) / |z.im| ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos him_pos 3)
                (pow_le_pow_left₀ him_pos.le (Complex.abs_im_le_norm z) 3)
      calc
        (analyticOrderNatAt χ.LFunction z : ℝ) * ‖upperReference x δ z‖
          ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * ((8 * x / δ ^ 2) / |z.im| ^ 3) :=
            mul_le_mul_of_nonneg_left hU_norm (Nat.cast_nonneg _)
        _ = (8 * x / δ ^ 2) * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by ring)
  have hL_hi_res := strip_tail_tsum_bound (hCount q hχ) (le_refl (2 : ℝ))
    (show (0 : ℝ) ≤ 256 by norm_num) (fun z => ‖L_hi z‖) (fun _ => norm_nonneg _) (by
      intro z hz
      have h2z : 2 < |z.im| := by by_contra h; exact hz (by simp [L_hi, h])
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
        by_contra h; exact hz (by simp [L_hi, h2z, criticalZeroTerm_eq_ite, h])
      refine ⟨hRoot.1, hRoot.2.1, hRoot.2.2, h2z.le, ?_⟩
      dsimp [L_hi]
      rw [ite_eq_left h2z, criticalZeroTerm_eq_ite, ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
      have hz0 : z ≠ 0 := by intro h; simp [h] at hRoot
      have him_pos : 0 < |z.im| := by linarith
      have hexp38 : ‖Complex.exp (((3 / 8 : ℝ) : ℂ) * z)‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have hre : (((3 / 8 : ℝ) : ℂ) * z).re = (3 / 8 : ℝ) * z.re := by simp
        rw [hre]
        exact exp_le_two_of_le_half (by linarith)
      have hm := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed (1 / 4) z (by norm_num) hz0
      change ‖Triangular.mellin (1 / 4) z‖ ≤ 4 * Real.exp (1 / 4 * |z.re|) / ((1 / 4) ^ 2 * ‖z‖ ^ 2) at hm
      have hexp14 : Real.exp (1 / 4 * |z.re|) ≤ 2 := by
        rw [abs_of_pos hRoot.1]
        exact exp_le_two_of_le_half (by linarith)
      have hm' : ‖Triangular.mellin (1 / 4) z‖ ≤ 4 * 2 / ((1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2) :=
        hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp14 (by norm_num)) (by positivity))
      have hL_norm : ‖lowerReference z‖ ≤ 256 / |z.im| ^ 3 := by
        unfold lowerReference
        rw [norm_div, norm_mul]
        have h1 : ‖Complex.exp (((3 / 8 : ℝ) : ℂ) * z)‖ * ‖Triangular.mellin (1 / 4) z‖ / ‖z‖ ≤
            2 * (4 * 2 / ((1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2)) / ‖z‖ := by
          gcongr
        have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        calc ‖Complex.exp (((3 / 8 : ℝ) : ℂ) * z)‖ * ‖Triangular.mellin (1 / 4) z‖ / ‖z‖
            ≤ 2 * (4 * 2 / ((1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2)) / ‖z‖ := h1
          _ = 256 / ‖z‖ ^ 3 := by field_simp [hnorm_pos.ne']; ring
          _ ≤ 256 / |z.im| ^ 3 :=
              div_le_div_of_nonneg_left (by norm_num) (pow_pos him_pos 3)
                (pow_le_pow_left₀ him_pos.le (Complex.abs_im_le_norm z) 3)
      calc
        (analyticOrderNatAt χ.LFunction z : ℝ) * ‖lowerReference z‖
          ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (256 / |z.im| ^ 3) :=
            mul_le_mul_of_nonneg_left hL_norm (Nat.cast_nonneg _)
        _ = 256 * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by ring)
  have hU_low_bound : ‖∑' z, U_low z‖ ≤
      1600 / c₀ * T * (Real.log ((q : ℝ) * (T + 3) + 2)) ^ 2 * x *
        Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
    rw [tsum_eq_sum (s := Z_T) (fun z hz => ite_eq_right hz)]
    have heq : (∑ z ∈ Z_T, U_low z) =
        ∑ z ∈ Z_T, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * upperReference x δ z :=
      Finset.sum_congr rfl fun z hz => ite_eq_left hz
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    have hcnt := strip_window_sum_le_of_count (hCount q hχ) hT Z_T (fun z hz => (hZ_T z).mp hz)
    have hlogT2_pos : 0 < Real.log ((q : ℝ) * (T + 2) + 2) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact Real.log_pos (by nlinarith)
    have hlog_mono : Real.log ((q : ℝ) * (T + 2) + 2) ≤ Real.log ((q : ℝ) * (T + 3) + 2) := by
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hpt : ∀ z ∈ Z_T,
        ‖((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * upperReference x δ z‖ ≤
          (analyticOrderNatAt χ.LFunction z : ℝ) *
            ((2 / c₀ * Real.log ((q : ℝ) * (T + 3) + 2)) * x *
              Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2))) := by
      intro z hz
      obtain ⟨h0, h1, him, hL0⟩ := (hZ_T z).mp hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at h0
      have hlogz_le : Real.log ((q : ℝ) * (|z.im| + 2) + 2) ≤ Real.log ((q : ℝ) * (T + 2) + 2) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        exact Real.log_le_log (by positivity) (by nlinarith)
      have hlogz_pos : 0 < Real.log ((q : ℝ) * (|z.im| + 2) + 2) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        exact Real.log_pos (by nlinarith [abs_nonneg z.im])
      have hre_hi : z.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (T + 2) + 2) := by
        have hzf := hZF q χ z h0 h1 hL0
        have hdiv : c₀ / Real.log ((q : ℝ) * (T + 2) + 2) ≤ c₀ / Real.log ((q : ℝ) * (|z.im| + 2) + 2) :=
          div_le_div_of_nonneg_left hc₀.le hlogz_pos hlogz_le
        linarith
      have hre_lo : c₀ / Real.log ((q : ℝ) * (T + 2) + 2) ≤ z.re := by
        have hL0' := hRefl q hχ h0 h1 hL0
        have h10 : 0 < (1 - z).re := by simp; linarith
        have h11 : (1 - z).re < 1 := by simp; linarith
        have hzf := hZF q (χ⁻¹) (1 - z) h10 h11 hL0'
        have him' : |(1 - z).im| = |z.im| := by simp [abs_neg]
        have hre' : 1 - (1 - z).re = z.re := by simp
        rw [him', hre'] at hzf
        have hdiv : c₀ / Real.log ((q : ℝ) * (T + 2) + 2) ≤ c₀ / Real.log ((q : ℝ) * (|z.im| + 2) + 2) :=
          div_le_div_of_nonneg_left hc₀.le hlogz_pos hlogz_le
        exact hdiv.trans hzf
      have hnorm_z : c₀ / Real.log ((q : ℝ) * (T + 2) + 2) ≤ ‖z‖ :=
        hre_lo.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
      have hxpow : ‖(x : ℂ) ^ z‖ ≤ x * Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
        calc Real.exp (Real.log x * z.re)
            ≤ Real.exp (Real.log x * (1 - c₀ / Real.log ((q : ℝ) * (T + 2) + 2))) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_hi (Real.log_nonneg (by linarith)))
          _ = Real.exp (Real.log x + (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2))) := by
              congr 1; ring
          _ = x * Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
              rw [Real.exp_add, Real.exp_log (by linarith)]
      have hm2 : ‖Triangular.mellin δ z‖ ≤ 2 := by
        refine (mellin_norm_le_exp hδ hz0).trans ?_
        rw [abs_of_pos h0]
        exact exp_le_two_of_le_half (by nlinarith)
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      unfold upperReference
      rw [norm_div, norm_mul]
      calc ‖(x : ℂ) ^ z‖ * ‖Triangular.mellin δ z‖ / ‖z‖
          ≤ (x * Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2))) * 2 /
              (c₀ / Real.log ((q : ℝ) * (T + 2) + 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hxpow hm2 (norm_nonneg _) (by positivity))
              (div_pos hc₀ hlogT2_pos) hnorm_z
        _ = (2 / c₀ * Real.log ((q : ℝ) * (T + 2) + 2)) * x *
              Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
            field_simp [hc₀.ne', hlogT2_pos.ne']
        _ ≤ (2 / c₀ * Real.log ((q : ℝ) * (T + 3) + 2)) * x *
              Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by
            gcongr
    have hlogT3_nonneg : 0 ≤ Real.log ((q : ℝ) * (T + 3) + 2) :=
      hlogT2_pos.le.trans hlog_mono
    calc
      (∑ z ∈ Z_T, ‖((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * upperReference x δ z‖)
        ≤ (∑ z ∈ Z_T, (analyticOrderNatAt χ.LFunction z : ℝ)) *
            ((2 / c₀ * Real.log ((q : ℝ) * (T + 3) + 2)) * x *
              Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hpt
      _ ≤ (800 * T * Real.log ((q : ℝ) * (T + 3) + 2)) *
            ((2 / c₀ * Real.log ((q : ℝ) * (T + 3) + 2)) * x *
              Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2))) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 1600 / c₀ * T * (Real.log ((q : ℝ) * (T + 3) + 2)) ^ 2 * x *
            Real.exp (-c₀ * Real.log x / Real.log ((q : ℝ) * (T + 2) + 2)) := by ring
  have hL_low_bound : ‖∑' z, L_low z‖ ≤
      16000 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 := by
    rw [tsum_eq_sum (s := Z_2) (fun z hz => ite_eq_right hz)]
    have heq : (∑ z ∈ Z_2, L_low z) =
        ∑ z ∈ Z_2, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z :=
      Finset.sum_congr rfl fun z hz => ite_eq_left hz
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    have hcnt := strip_window_sum_le_of_count (hCount q hχ) (le_refl (2 : ℝ)) Z_2
      (fun z hz => (hZ_2 z).mp hz)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog5_pos : 0 < Real.log (5 * (q : ℝ) + 2) := Real.log_pos (by linarith)
    have hpt : ∀ z ∈ Z_2,
        ‖((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z‖ ≤
          (analyticOrderNatAt χ.LFunction z : ℝ) * (4 / c₀ * Real.log (5 * (q : ℝ) + 2)) := by
      intro z hz
      obtain ⟨h0, h1, him, hL0⟩ := (hZ_2 z).mp hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at h0
      have hlogz_le : Real.log ((q : ℝ) * (|z.im| + 2) + 2) ≤ Real.log (5 * (q : ℝ) + 2) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        exact Real.log_le_log (by positivity) (by nlinarith)
      have hlogz_pos : 0 < Real.log ((q : ℝ) * (|z.im| + 2) + 2) :=
        Real.log_pos (by nlinarith [abs_nonneg z.im])
      have hre_lo : c₀ / Real.log (5 * (q : ℝ) + 2) ≤ z.re := by
        have hL0' := hRefl q hχ h0 h1 hL0
        have h10 : 0 < (1 - z).re := by simp; linarith
        have h11 : (1 - z).re < 1 := by simp; linarith
        have hzf := hZF q (χ⁻¹) (1 - z) h10 h11 hL0'
        have him' : |(1 - z).im| = |z.im| := by simp [abs_neg]
        have hre' : 1 - (1 - z).re = z.re := by simp
        rw [him', hre'] at hzf
        exact (div_le_div_of_nonneg_left hc₀.le hlogz_pos hlogz_le).trans hzf
      have hnorm_z : c₀ / Real.log (5 * (q : ℝ) + 2) ≤ ‖z‖ :=
        hre_lo.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
      have hexp38 : ‖Complex.exp (((3 / 8 : ℝ) : ℂ) * z)‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have hre : (((3 / 8 : ℝ) : ℂ) * z).re = (3 / 8 : ℝ) * z.re := by simp
        rw [hre]
        exact exp_le_two_of_le_half (by linarith)
      have hm2 : ‖Triangular.mellin (1 / 4) z‖ ≤ 2 := by
        refine (mellin_norm_le_exp (by norm_num) hz0).trans ?_
        rw [abs_of_pos h0]
        exact exp_le_two_of_le_half (by linarith)
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      unfold lowerReference
      rw [norm_div, norm_mul]
      calc ‖Complex.exp (((3 / 8 : ℝ) : ℂ) * z)‖ * ‖Triangular.mellin (1 / 4) z‖ / ‖z‖
          ≤ (2 * 2) / (c₀ / Real.log (5 * (q : ℝ) + 2)) :=
            div_le_div₀ (by norm_num)
              (mul_le_mul hexp38 hm2 (norm_nonneg _) (by norm_num))
              (div_pos hc₀ hlog5_pos) hnorm_z
        _ = 4 / c₀ * Real.log (5 * (q : ℝ) + 2) := by
            field_simp [hc₀.ne', hlog5_pos.ne']; norm_num
    have h5eq : (q : ℝ) * (2 + 3) + 2 = 5 * (q : ℝ) + 2 := by ring
    rw [h5eq] at hcnt
    calc
      (∑ z ∈ Z_2, ‖((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z‖)
        ≤ (∑ z ∈ Z_2, (analyticOrderNatAt χ.LFunction z : ℝ)) *
            (4 / c₀ * Real.log (5 * (q : ℝ) + 2)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt
      _ ≤ (800 * 2 * Real.log (5 * (q : ℝ) + 2)) * (4 / c₀ * Real.log (5 * (q : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 6400 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 := by ring
      _ ≤ 16000 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 := by
          have : 0 ≤ (Real.log (5 * (q : ℝ) + 2)) ^ 2 / c₀ := by positivity
          have heq1 : 6400 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 =
              6400 * ((Real.log (5 * (q : ℝ) + 2)) ^ 2 / c₀) := by ring
          have heq2 : 16000 / c₀ * (Real.log (5 * (q : ℝ) + 2)) ^ 2 =
              16000 * ((Real.log (5 * (q : ℝ) + 2)) ^ 2 / c₀) := by ring
          linarith
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) =
      (∑' z, U_low z) + (∑' z, U_hi z) - ((∑' z, L_low z) + (∑' z, L_hi z)) := by
    simp_rw [hsplit]
    rw [Summable.tsum_sub (hU_low_sum.add hU_hi_res.1.of_norm) (hL_low_sum.add hL_hi_res.1.of_norm),
      Summable.tsum_add hU_low_sum hU_hi_res.1.of_norm,
      Summable.tsum_add hL_low_sum hL_hi_res.1.of_norm]
  have hrearr :
      (if q = 1 then laplaceTransform H 1 else 0) -
          (∑' n, laplaceTransform H (dirichletTrivialZero χ n)) -
          (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) -
        (if q = 1 then (x : ℂ) else 0) =
      ((if q = 1 then laplaceTransform H 1 else 0) - (if q = 1 then (x : ℂ) else 0)) -
        (∑' n, laplaceTransform H (dirichletTrivialZero χ n)) +
        ((∑' z, L_low z) + (∑' z, L_hi z)) -
        (∑' z, U_hi z) - (∑' z, U_low z) := by
    rw [hcrit]; ring
  rw [hrearr]
  have hU_hi_norm : ‖∑' z, U_hi z‖ ≤ 16000 * x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) := by
    refine (norm_tsum_le_tsum_norm hU_hi_res.1).trans (hU_hi_res.2.trans ?_)
    have heq : 1600 * (8 * x / δ ^ 2) * Real.log ((q : ℝ) * T + 2) / T ^ 2 =
        12800 * (x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2)) := by ring
    have heq2 : 16000 * x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) =
        16000 * (x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2)) := by ring
    have hpos : 0 ≤ x * Real.log ((q : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have : 0 ≤ Real.log ((q : ℝ) * T + 2) := Real.log_nonneg (by nlinarith)
      positivity
    linarith
  have hL_hi_norm : ‖∑' z, L_hi z‖ ≤ 120000 * Real.log (2 * (q : ℝ) + 2) := by
    refine (norm_tsum_le_tsum_norm hL_hi_res.1).trans (hL_hi_res.2.trans ?_)
    have heq : 1600 * 256 * Real.log ((q : ℝ) * 2 + 2) / (2 : ℝ) ^ 2 =
        102400 * Real.log (2 * (q : ℝ) + 2) := by
      rw [show (q : ℝ) * 2 + 2 = 2 * (q : ℝ) + 2 by ring]; ring
    rw [heq]
    have hpos : 0 ≤ Real.log (2 * (q : ℝ) + 2) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact Real.log_nonneg (by linarith)
    linarith
  have htri1 := norm_sub_le
    (((if q = 1 then laplaceTransform H 1 else 0) - (if q = 1 then (x : ℂ) else 0)) -
      (∑' n, laplaceTransform H (dirichletTrivialZero χ n)) +
      ((∑' z, L_low z) + (∑' z, L_hi z)) - (∑' z, U_hi z))
    (∑' z, U_low z)
  have htri2 := norm_sub_le
    (((if q = 1 then laplaceTransform H 1 else 0) - (if q = 1 then (x : ℂ) else 0)) -
      (∑' n, laplaceTransform H (dirichletTrivialZero χ n)) +
      ((∑' z, L_low z) + (∑' z, L_hi z)))
    (∑' z, U_hi z)
  have htri3 := norm_add_le
    (((if q = 1 then laplaceTransform H 1 else 0) - (if q = 1 then (x : ℂ) else 0)) -
      (∑' n, laplaceTransform H (dirichletTrivialZero χ n)))
    ((∑' z, L_low z) + (∑' z, L_hi z))
  have htri4 := norm_sub_le
    ((if q = 1 then laplaceTransform H 1 else 0) - (if q = 1 then (x : ℂ) else 0))
    (∑' n, laplaceTransform H (dirichletTrivialZero χ n))
  have htri5 := norm_add_le (∑' z, L_low z) (∑' z, L_hi z)
  linarith

lemma unsmooth_mangoldt_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q))‖ ≤
      (4 * δ * x + 2) * (Real.log x + 1) := by
  let N1 := ⌊x⌋₊
  let N2 := ⌊Real.exp δ * x⌋₊
  let N0 := ⌊Real.exp (-δ) * x⌋₊
  have h1le : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hN12 : N1 ≤ N2 := Nat.floor_mono (by nlinarith)
  have hN01 : N0 ≤ N1 := Nat.floor_mono (by
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith)
  have hpad : (∑ n ∈ Finset.Icc 1 N1, (vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 N2,
        (if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hpad, ← Finset.sum_sub_distrib]
  have hzero_low : ∀ n ∈ Finset.Icc 1 N2, n ≤ N0 →
      (if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
        ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q) = 0 := by
    intro n hn hn0
    have hn1 : n ≤ N1 := hn0.trans hN01
    rw [ite_eq_left hn1]
    have hw1 : window δ (Real.log ((n : ℝ) / x)) = 1 := by
      unfold window
      have hlog : Real.log ((n : ℝ) / x) ≤ -δ := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hle_exp : (n : ℝ) ≤ Real.exp (-δ) * x :=
          (Nat.le_floor_iff (by positivity)).mp hn0
        rw [← Real.log_exp (-δ)]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hle_exp)
      rw [ite_eq_left hlog]
    rw [hw1, mul_one, sub_self]
  have hfilter :
      (∑ n ∈ Finset.Icc 1 N2,
        ((if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q))) =
      ∑ n ∈ (Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0)),
        ((if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hn0 : n ≤ N0 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    exact hzero_low n hn hn0
  rw [hfilter]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ (Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0)),
      ‖(if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
        ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        Real.log x + 1 := by
    intro n hn
    have hnIcc : n ∈ Finset.Icc 1 N2 := (Finset.mem_filter.mp hn).1
    have hwin := window_mem_Icc hδ (Real.log ((n : ℝ) / x))
    have hcoeff : ‖((if n ≤ N1 then (1 : ℝ) else 0) - window δ (Real.log ((n : ℝ) / x)))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [hwin.1, hwin.2]
    have hrearr :
        (if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q) =
        (((if n ≤ N1 then (1 : ℝ) else 0) - window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) *
          ((vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
      split_ifs <;> push_cast <;> ring
    rw [hrearr, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    have hlam : vonMangoldt n ≤ Real.log x + 1 := by
      have hn_le : (n : ℝ) ≤ Real.exp δ * x :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hnIcc).2
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).1
      calc vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
        _ ≤ Real.log (Real.exp δ * x) := Real.log_le_log hnp hn_le
        _ = δ + Real.log x := by rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
        _ ≤ Real.log x + 1 := by linarith
    have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have hcoeff' : |(if n ≤ N1 then (1 : ℝ) else 0) - window δ (Real.log ((n : ℝ) / x))| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using hcoeff
    calc
      |(if n ≤ N1 then (1 : ℝ) else 0) - window δ (Real.log ((n : ℝ) / x))| *
          (vonMangoldt n * ‖χ (n : ZMod q)‖)
        ≤ 1 * ((Real.log x + 1) * 1) :=
          mul_le_mul hcoeff' (mul_le_mul hlam hχ1 (norm_nonneg _) (by
            have : 0 ≤ Real.log x := Real.log_nonneg (by linarith); linarith))
            (mul_nonneg vonMangoldt_nonneg (norm_nonneg _)) zero_le_one
      _ = Real.log x + 1 := by ring
  have hsub : (Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0)) ⊆ Finset.Ioc N0 N2 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp h1).2⟩
  have hcard : (((Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0))).card : ℝ) ≤ 4 * δ * x + 2 := by
    have hle1 : ((Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0))).card ≤ N2 - N0 := by
      calc ((Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0))).card
          ≤ (Finset.Ioc N0 N2).card := Finset.card_le_card hsub
        _ = N2 - N0 := Nat.card_Ioc N0 N2
    have hle2 : (N2 - N0 : ℝ) ≤ Real.exp δ * x - Real.exp (-δ) * x + 1 := by
      have h1 : (N2 : ℝ) ≤ Real.exp δ * x := Nat.floor_le (by positivity)
      have h2 : Real.exp (-δ) * x - 1 < (N0 : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp (-δ) * x); linarith
      linarith
    have hexp_diff : Real.exp δ - Real.exp (-δ) ≤ 4 * δ := by
      have h1 := abs_exp_sub_one_le (show |δ| ≤ 1 / 2 by rw [abs_of_pos hδ]; exact hd)
      have h2 := abs_exp_sub_one_le (show |-δ| ≤ 1 / 2 by rw [abs_neg, abs_of_pos hδ]; exact hd)
      rw [abs_of_pos hδ] at h1
      rw [abs_neg, abs_of_pos hδ] at h2
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    have hcast : (((Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0))).card : ℝ) ≤ (N2 : ℝ) - (N0 : ℝ) := by
      have : ((N2 - N0 : ℕ) : ℝ) = (N2 : ℝ) - (N0 : ℝ) := Nat.cast_sub (hN01.trans hN12)
      rw [← this]
      exact_mod_cast hle1
    have hprod : Real.exp δ * x - Real.exp (-δ) * x = (Real.exp δ - Real.exp (-δ)) * x := by ring
    nlinarith [mul_le_mul_of_nonneg_right hexp_diff (show (0 : ℝ) ≤ x by linarith)]
  have hlog_nonneg : 0 ≤ Real.log x + 1 := by
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith); linarith
  calc
    (∑ n ∈ (Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0)),
        ‖(if n ≤ N1 then (vonMangoldt n : ℂ) * χ (n : ZMod q) else 0) -
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖)
      ≤ ∑ _n ∈ (Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0)), (Real.log x + 1) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 1 N2).filter (fun n => ¬ (n ≤ N0))).card : ℝ) * (Real.log x + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * δ * x + 2) * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_right hcard hlog_nonneg

lemma mangoldt_noncoprime_sum_le (q N : ℕ) (hq : 1 ≤ q) (hN : 2 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), vonMangoldt n) ≤
      2 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q ∧ vonMangoldt n ≠ 0)
  have hEq : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), vonMangoldt n) =
      ∑ n ∈ S, vonMangoldt n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · intro n hn hnot
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hne⟩)
  rw [hEq]
  let P := (Finset.Icc 1 q).filter Nat.Prime
  let K := Nat.log 2 N
  let f : ℕ × ℕ → ℕ := fun ⟨p, m⟩ => p ^ m
  have hsub : S ⊆ (P ×ˢ Finset.Icc 1 K).image f := by
    intro n hn
    obtain ⟨hnIcc, hncop, hvne⟩ := Finset.mem_filter.mp hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hvne (by rw [vonMangoldt_apply, ite_eq_right h])
    obtain ⟨p, m, hp_prime, hm_pos, rfl⟩ := hpp
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_prime
    have hpdvd : p ∣ q := by
      by_contra hndvd
      have hcop1 : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop1.pow_left m)
    have hpP : p ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_of_dvd (by omega) hpdvd⟩, hp⟩
    have hmK : m ∈ Finset.Icc 1 K := by
      refine Finset.mem_Icc.mpr ⟨hm_pos, ?_⟩
      have h2m : 2 ^ m ≤ N := calc
        2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
        _ ≤ N := (Finset.mem_Icc.mp hnIcc).2
      exact Nat.le_log_of_pow_le (by decide) h2m
    exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hpP, hmK⟩, rfl⟩
  have hScard : (S.card : ℝ) ≤ (q : ℝ) * (2 * Real.log (N : ℝ) + 1) := by
    have h1 : S.card ≤ P.card * K := by
      calc S.card ≤ ((P ×ˢ Finset.Icc 1 K).image f).card := Finset.card_le_card hsub
        _ ≤ (P ×ˢ Finset.Icc 1 K).card := Finset.card_image_le
        _ = P.card * (Finset.Icc 1 K).card := Finset.card_product _ _
        _ = P.card * K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hP : P.card ≤ q := by
      calc P.card ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
        _ = q := by rw [Nat.card_Icc]; omega
    have hK : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h2K : ((2 : ℝ) ^ K) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2K
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hcast : (S.card : ℝ) ≤ (q : ℝ) * (K : ℝ) := by
      have : S.card ≤ q * K := h1.trans (Nat.mul_le_mul_right K hP)
      exact_mod_cast this
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  have hterm : ∀ n ∈ S, vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).1
    have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).2
    exact vonMangoldt_le_log.trans (Real.log_le_log hnpos hnle)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  calc
    (∑ n ∈ S, vonMangoldt n) ≤ ∑ _n ∈ S, Real.log (N : ℝ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ ((q : ℝ) * (2 * Real.log (N : ℝ) + 1)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hScard hlogN
    _ ≤ 2 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (q : ℝ) := by positivity
        nlinarith

lemma primitive_conductor_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.conductor = 1 ↔ χ = 1 := by
  constructor
  · intro h1
    have htriv : χ.primitiveCharacter = 1 := by
      ext a
      have ha : a = 1 := by
        have hsub : Subsingleton (ZMod χ.conductor) := by rw [h1]; infer_instance
        exact Subsingleton.elim a 1
      rw [ha, Units.val_one, map_one, map_one]
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, htriv, map_one]
  · intro h1; rw [h1, DirichletCharacter.conductor_one]

lemma primitive_character_eq_of_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hcop : n.Coprime q) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
  obtain ⟨u, hu'⟩ := hu
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level u
  rw [DirichletCharacter.changeLevel_primitiveCharacter χ, hu'] at h
  rw [h]
  congr 1
  exact ZMod.cast_natCast χ.conductor_dvd_level n

private lemma pnt_budget_eventually {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let β : ℝ := Real.sqrt (c₀ / 12)
    let c₁ : ℝ := β / 8
    ∀ᶠ N : ℕ in atTop,
      let s := Real.sqrt (Real.log (N : ℝ))
      2 ≤ N ∧
      2 ≤ Real.exp (β * s) ∧
      Real.exp (-(β / 2) * s) ≤ 1 / 2 ∧
      Real.log (Real.exp (β * s) * (Real.exp (β * s) + 2) + 2) ≤ 3 * β * s ∧
      Real.log (Real.exp (β * s) * (Real.exp (β * s) + 3) + 2) ≤ 3 * β * s ∧
      Real.log (5 * Real.exp (β * s) + 2) ≤ 2 * β * s ∧
      (2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ)) +
        5 * (s ^ 2 + 1) / (N : ℝ) +
        (16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ) +
        16000 * (3 * β * s) * Real.exp (-β * s) +
        1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s) +
        (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1) +
        4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ) ≤
        Real.exp (-c₁ * s) := by
  intro β c₁
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hs_tend : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpoly_exp : ∀ (a : ℝ), 0 < a → ∀ (C : ℝ) (k : ℕ),
      ∀ᶠ s : ℝ in atTop, C * s ^ k ≤ Real.exp (a * s) := by
    intro a ha C k
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop ha)).eventually (Iio_mem_nhds (show (0 : ℝ) < a ^ k / max |C| 1 by positivity))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with s hs h1
    simp only [Function.comp_def, id_eq] at hs
    have hC : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
    have hM : 0 < max |C| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ha_k : 0 < a ^ k := pow_pos ha k
    have hmul : (a * s) ^ k * Real.exp (-(a * s)) < a ^ k / max |C| 1 := hs
    rw [mul_pow, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)] at hmul
    have hdiv : a ^ k * s ^ k < a ^ k * (Real.exp (a * s) / max |C| 1) := by
      simpa only [div_mul_eq_mul_div, mul_div_assoc] using hmul
    have hsk : s ^ k < Real.exp (a * s) / max |C| 1 := lt_of_mul_lt_mul_left hdiv ha_k.le
    have hmul2 : max |C| 1 * s ^ k < Real.exp (a * s) := by
      have := (lt_div_iff₀ hM).mp hsk; linarith
    calc C * s ^ k ≤ max |C| 1 * s ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) k)
      _ ≤ Real.exp (a * s) := hmul2.le
  have h_s1 := hs_tend.eventually_ge_atTop (max 10 (10 / β))
  have h_s2 := hs_tend.eventually (hpoly_exp (β / 8) (by positivity) (10000000 * (1 + 1 / c₀) * (1 + β ^ 2)) 4)
  have h_s3 := hs_tend.eventually_ge_atTop (100 * (1 + β))
  filter_upwards [eventually_ge_atTop 10, h_s1, h_s2, h_s3] with N hN10 hs1 hs2 hs3
  let s := Real.sqrt (Real.log (N : ℝ))
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hs1)
  have hβs : 10 ≤ β * s := by
    have h : 10 / β ≤ s := (le_max_right _ _).trans hs1
    linarith [(div_le_iff₀ hβ_pos).mp h]
  have hs_sq : s ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg N)
  have hN_eq : (N : ℝ) = Real.exp (s ^ 2) := by
    rw [hs_sq, Real.exp_log (by exact_mod_cast (show 0 < N by omega))]
  have h2leT : 2 ≤ Real.exp (β * s) := by
    have : Real.exp 1 ≤ Real.exp (β * s) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_d9]
  have hδle : Real.exp (-(β / 2) * s) ≤ 1 / 2 := by
    have : Real.exp (-(β / 2) * s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at this
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h2e)
  have hlog3 : Real.log (Real.exp (β * s) * (Real.exp (β * s) + 3) + 2) ≤ 3 * β * s := by
    have h1 : Real.exp (β * s) * (Real.exp (β * s) + 3) + 2 ≤ Real.exp (3 * β * s) := by
      have h3 : Real.exp (3 * β * s) = Real.exp (β * s) * Real.exp (β * s) * Real.exp (β * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h3]
      have he : 5 ≤ Real.exp (β * s) := by
        have : Real.exp 2 ≤ Real.exp (β * s) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h2, Real.exp_one_gt_d9]
      nlinarith only [he]
    calc Real.log (Real.exp (β * s) * (Real.exp (β * s) + 3) + 2)
        ≤ Real.log (Real.exp (3 * β * s)) := Real.log_le_log (by positivity) h1
      _ = 3 * β * s := Real.log_exp _
  have hlog2 : Real.log (Real.exp (β * s) * (Real.exp (β * s) + 2) + 2) ≤ 3 * β * s :=
    (Real.log_le_log (by positivity) (by nlinarith only [Real.exp_pos (β * s)])).trans hlog3
  have hlog5 : Real.log (5 * Real.exp (β * s) + 2) ≤ 2 * β * s := by
    have h1 : 5 * Real.exp (β * s) + 2 ≤ Real.exp (2 * β * s) := by
      have h2 : Real.exp (2 * β * s) = Real.exp (β * s) * Real.exp (β * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      have he : 6 ≤ Real.exp (β * s) := by
        have : Real.exp 2 ≤ Real.exp (β * s) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h2', Real.exp_one_gt_d9]
      nlinarith only [he]
    calc Real.log (5 * Real.exp (β * s) + 2) ≤ Real.log (Real.exp (2 * β * s)) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * β * s := Real.log_exp _
  refine ⟨by omega, h2leT, hδle, hlog2, hlog3, hlog5, ?_⟩
  have h10 : (10 : ℝ) ≤ s := (le_max_left _ _).trans hs1
  have hN_ge : Real.exp (2 * β * s) ≤ (N : ℝ) := by
    rw [hN_eq]; apply Real.exp_le_exp.mpr
    have : 100 * (1 + β) ≤ s := hs3
    nlinarith only [this, h10, hβ_pos]
  have hBig : 10000000 * (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 ≤ Real.exp ((β / 8) * s) := hs2
  have hExp_pos : 0 < Real.exp ((β / 8) * s) := Real.exp_pos _
  have hInv : ∀ (K : ℝ), 0 ≤ K → K ≤ 1000000 * (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 →
      K * Real.exp (-(β / 4) * s) ≤ (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    intro K hK0 hK
    have hsplit_exp : Real.exp (-(β / 4) * s) = Real.exp (-((β / 8) * s)) * Real.exp (-c₁ * s) := by
      rw [← Real.exp_add]; congr 1; dsimp [c₁]; ring
    rw [hsplit_exp, Real.exp_neg]
    have hK' : K * (Real.exp ((β / 8) * s))⁻¹ ≤ 1 / 10 := by
      rw [mul_inv_le_iff₀ hExp_pos]; linarith
    calc K * ((Real.exp ((β / 8) * s))⁻¹ * Real.exp (-c₁ * s))
        = (K * (Real.exp ((β / 8) * s))⁻¹) * Real.exp (-c₁ * s) := by ring
      _ ≤ (1 / 10 : ℝ) * Real.exp (-c₁ * s) :=
          mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le
  have hs2_ge : (100 : ℝ) ≤ s ^ 2 := by nlinarith only [h10]
  have hs4_eq : s ^ 4 = (s ^ 2) ^ 2 := by ring
  have h1_s4 : (1 : ℝ) ≤ s ^ 4 := by rw [hs4_eq]; nlinarith only [hs2_ge]
  have hs1_s4 : s ≤ s ^ 4 := by
    have h1 : s ≤ s ^ 2 := by nlinarith only [h10]
    have h2 : s ^ 2 ≤ s ^ 4 := by rw [hs4_eq]; nlinarith only [hs2_ge]
    linarith
  have hs2_s4 : s ^ 2 ≤ s ^ 4 := by rw [hs4_eq]; nlinarith only [hs2_ge]
  have h1_c0 : (1 : ℝ) ≤ 1 + 1 / c₀ := by
    have hpos : (0 : ℝ) < 1 / c₀ := by positivity
    linarith
  have h1_b2 : (1 : ℝ) ≤ 1 + β ^ 2 := by nlinarith only [sq_nonneg β]
  have hβ_le : β ≤ 1 + β ^ 2 := by nlinarith only [sq_nonneg (β - 1)]
  have hprod_cb : (1 : ℝ) ≤ (1 + 1 / c₀) * (1 + β ^ 2) := by
    have := mul_le_mul h1_c0 h1_b2 zero_le_one (by positivity)
    linarith
  have hprod_all : (1 : ℝ) ≤ (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 := by
    have := mul_le_mul hprod_cb h1_s4 zero_le_one (by positivity)
    linarith
  have hβ_cb : β ≤ (1 + 1 / c₀) * (1 + β ^ 2) :=
    hβ_le.trans (le_mul_of_one_le_left (by positivity) h1_c0)
  have hcβ_cb : (1 / c₀) * β ^ 2 ≤ (1 + 1 / c₀) * (1 + β ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (sq_nonneg β) (by positivity)
  have hM_nonneg : 0 ≤ (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 := by positivity
  have hN_inv : (1 : ℝ) / (N : ℝ) ≤ Real.exp (-(β / 4) * s) := by
    rw [one_div]
    calc ((N : ℝ))⁻¹ ≤ (Real.exp (2 * β * s))⁻¹ := inv_anti₀ (Real.exp_pos _) hN_ge
      _ = Real.exp (-(2 * β * s)) := (Real.exp_neg _).symm
      _ ≤ Real.exp (-(β / 4) * s) := Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hs_pos])
  have hN_inv2 : Real.exp (c₁ * s) / (N : ℝ) ≤ Real.exp (-(β / 4) * s) := by
    rw [div_eq_mul_inv]
    calc Real.exp (c₁ * s) * ((N : ℝ))⁻¹
        ≤ Real.exp (c₁ * s) * (Real.exp (2 * β * s))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hN_ge) (Real.exp_pos _).le
      _ = Real.exp (c₁ * s - 2 * β * s) := by rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(β / 4) * s) := Real.exp_le_exp.mpr (by dsimp [c₁]; nlinarith only [hβ_pos, hs_pos])
  have hE5 : Real.exp (-(β / 2) * s) ≤ Real.exp (-(β / 4) * s) :=
    Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hs_pos])
  have hE1 : Real.exp (-β * s) ≤ Real.exp (-(β / 4) * s) :=
    Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hs_pos])
  have hE3 : Real.exp (-3 * β * s) ≤ Real.exp (-(β / 4) * s) :=
    Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hs_pos])
  have hscale : ∀ (a x : ℝ), a ≤ 1000000 → x ≤ a * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) →
      x ≤ 1000000 * (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 := by
    intro a x ha hx
    have hmul : a * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) ≤
        1000000 * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) :=
      mul_le_mul_of_nonneg_right ha hM_nonneg
    have hr : (1000000 : ℝ) * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) =
        1000000 * (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 := by ring
    linarith
  have hp1 : 2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ) ≤ (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 : 2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ) ≤ 202 * Real.exp (-(β / 4) * s) := by
      rw [show 200 / (N : ℝ) = 200 * (1 / (N : ℝ)) by ring]; linarith
    refine h1.trans (hInv 202 (by norm_num) (hscale 202 202 (by norm_num) ?_))
    linarith
  have hp2 : 5 * (s ^ 2 + 1) / (N : ℝ) ≤ (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 : 5 * (s ^ 2 + 1) / (N : ℝ) ≤ (10 * s ^ 2) * Real.exp (-(β / 4) * s) := by
      rw [show 5 * (s ^ 2 + 1) / (N : ℝ) = (5 * (s ^ 2 + 1)) * (1 / (N : ℝ)) by ring]
      exact mul_le_mul (by linarith) hN_inv (by positivity) (by positivity)
    refine h1.trans (hInv (10 * s ^ 2) (by positivity) (hscale 10 (10 * s ^ 2) (by norm_num) ?_))
    have hcb_s4 : s ^ 2 ≤ (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 :=
      hs2_s4.trans (le_mul_of_one_le_left (by positivity) hprod_cb)
    linarith
  have hp3 : (16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ) ≤
      (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    let K := 16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)
    have h1 : K / (N : ℝ) ≤ K * Real.exp (-(β / 4) * s) := by
      rw [show K / (N : ℝ) = K * (1 / (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hN_inv (by dsimp [K]; positivity)
    refine h1.trans (hInv K (by dsimp [K]; positivity) (hscale 304000 K (by norm_num) ?_))
    dsimp [K]
    have h1a : 16000 / c₀ * (2 * β * s) ^ 2 ≤ 64000 * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) := by
      have heq : 16000 / c₀ * (2 * β * s) ^ 2 = 64000 * ((1 / c₀) * β ^ 2 * s ^ 2) := by ring
      rw [heq]
      have hb := mul_le_mul hcβ_cb hs2_s4 (by positivity) (by positivity)
      linarith
    have h1b : 120000 * (2 * β * s) ≤ 240000 * ((1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4) := by
      have heq : 120000 * (2 * β * s) = 240000 * (β * s) := by ring
      rw [heq]
      have hb := mul_le_mul hβ_cb hs1_s4 (by positivity) (by positivity)
      linarith
    linarith
  have hp4 : 16000 * (3 * β * s) * Real.exp (-β * s) ≤ (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 16000 * (3 * β * s) by positivity)
    refine h1.trans (hInv (16000 * (3 * β * s)) (by positivity)
      (hscale 48000 (16000 * (3 * β * s)) (by norm_num) ?_))
    have heq : 16000 * (3 * β * s) = 48000 * (β * s) := by ring
    rw [heq]
    have hb := mul_le_mul hβ_cb hs1_s4 (by positivity) (by positivity)
    linarith
  have hp5 : 1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s) ≤
      (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 := mul_le_mul_of_nonneg_left hE3 (show 0 ≤ 1600 / c₀ * (3 * β * s) ^ 2 by positivity)
    refine h1.trans (hInv (1600 / c₀ * (3 * β * s) ^ 2) (by positivity)
      (hscale 14400 (1600 / c₀ * (3 * β * s) ^ 2) (by norm_num) ?_))
    have heq : 1600 / c₀ * (3 * β * s) ^ 2 = 14400 * ((1 / c₀) * β ^ 2 * s ^ 2) := by ring
    rw [heq]
    have hb := mul_le_mul hcβ_cb hs2_s4 (by positivity) (by positivity)
    linarith
  have hp6 : (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1) ≤
      (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 : (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1) ≤
        (12 * s ^ 2) * Real.exp (-(β / 4) * s) := by
      have hsum : 4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ) ≤ 6 * Real.exp (-(β / 4) * s) := by
        rw [show 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring]; linarith
      calc (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1)
          ≤ (6 * Real.exp (-(β / 4) * s)) * (2 * s ^ 2) :=
            mul_le_mul hsum (by linarith) (by positivity) (by positivity)
        _ = (12 * s ^ 2) * Real.exp (-(β / 4) * s) := by ring
    refine h1.trans (hInv (12 * s ^ 2) (by positivity) (hscale 12 (12 * s ^ 2) (by norm_num) ?_))
    have hcb_s4 : s ^ 2 ≤ (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 :=
      hs2_s4.trans (le_mul_of_one_le_left (by positivity) hprod_cb)
    linarith
  have hp7 : 4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ) ≤
      (1 / 10 : ℝ) * Real.exp (-c₁ * s) := by
    have h1 : 4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ) ≤
        (16 * s ^ 4) * Real.exp (-(β / 4) * s) := by
      rw [show 4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ) =
          (4 * (s ^ 2 + 1) ^ 2) * (Real.exp (c₁ * s) / (N : ℝ)) by ring]
      have hs21 : 4 * (s ^ 2 + 1) ^ 2 ≤ 16 * s ^ 4 := by
        have hle : s ^ 2 + 1 ≤ 2 * s ^ 2 := by linarith
        have hsq' : (s ^ 2 + 1) ^ 2 ≤ (2 * s ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
        linarith [show (2 * s ^ 2) ^ 2 = 4 * s ^ 4 by ring]
      exact mul_le_mul hs21 hN_inv2 (by positivity) (by positivity)
    refine h1.trans (hInv (16 * s ^ 4) (by positivity) (hscale 16 (16 * s ^ 4) (by norm_num) ?_))
    have hcb_s4 : s ^ 4 ≤ (1 + 1 / c₀) * (1 + β ^ 2) * s ^ 4 :=
      le_mul_of_one_le_left (by positivity) hprod_cb
    linarith
  linarith [Real.exp_pos (-c₁ * s)]

set_option maxHeartbeats 1200000 in
theorem pnt_all_characters_uniform
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hZF : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2) + 2) ≤ 1 - ρ.re)
    (hRefl : ∀ (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ {s : ℂ}, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → (χ⁻¹).LFunction (1 - s) = 0)
    (hCount : ∀ (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ (t : ℝ) (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) →
        (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
          200 * Real.log ((q : ℝ) * (|t| + 2) + 2)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (N : ℝ))) →
      ∀ (χ : DirichletCharacter ℂ q),
        ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (N : ℂ) else 0)‖ ≤
          (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
  let β : ℝ := Real.sqrt (c₀ / 12)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : β ^ 2 = c₀ / 12 := Real.sq_sqrt (by positivity)
  let c₁ : ℝ := β / 8
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (pnt_budget_eventually hc₀)
  refine ⟨c₁, hc₁_pos, N₀, ?_⟩
  intro N hN q _ hq_le χ
  obtain ⟨hN2, hT2, hδ_le, hlog2, hlog3, hlog5, hbudget⟩ := hN₀ N hN
  let s : ℝ := Real.sqrt (Real.log (N : ℝ))
  let T : ℝ := Real.exp (β * s)
  let δ : ℝ := Real.exp (-(β / 2) * s)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hs_sq : s ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg N)
  -- Reduce χ mod q to its primitive character χ₀ mod d (d | q).
  let d : ℕ := χ.conductor
  have : NeZero d := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let χ₀ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hχ₀ : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq_pos hd_dvd
  have hd_le_T : (d : ℝ) ≤ T := by
    refine hd_le_q.trans (hq_le.trans ?_)
    apply Real.exp_le_exp.mpr
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    dsimp [c₁]; nlinarith
  have hiff : (χ = 1) ↔ (d = 1) := (primitive_conductor_one_iff χ).symm
  have hmain_eq : (if χ = 1 then ((N : ℝ) : ℂ) else 0) = (if d = 1 then ((N : ℝ) : ℂ) else 0) := by
    by_cases h : χ = 1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hd1 => h (hiff.mpr hd1))]
  -- Step A: compare χ sum with χ₀ sum.
  have hchar_diff :
      ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d))‖ ≤
        4 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hsplit_s :
        (∑ n ∈ Finset.Icc 1 N, ((vonMangoldt n : ℂ) * χ (n : ZMod q) -
          (vonMangoldt n : ℂ) * χ₀ (n : ZMod d))) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          ((vonMangoldt n : ℂ) * χ (n : ZMod q) - (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hcop : n.Coprime q := by
        by_contra hnc; exact hnot (Finset.mem_filter.mpr ⟨hn, hnc⟩)
      rw [primitive_character_eq_of_coprime χ hcop, sub_self]
    rw [hsplit_s]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
        ‖(vonMangoldt n : ℂ) * χ (n : ZMod q) - (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)‖ ≤
          2 * vonMangoldt n := by
      intro n _
      calc ‖(vonMangoldt n : ℂ) * χ (n : ZMod q) - (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)‖
          ≤ ‖(vonMangoldt n : ℂ) * χ (n : ZMod q)‖ + ‖(vonMangoldt n : ℂ) * χ₀ (n : ZMod d)‖ :=
            norm_sub_le _ _
        _ ≤ vonMangoldt n * 1 + vonMangoldt n * 1 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg vonMangoldt_nonneg]
            exact add_le_add (mul_le_mul_of_nonneg_left (χ.norm_le_one _) vonMangoldt_nonneg)
              (mul_le_mul_of_nonneg_left (χ₀.norm_le_one _) vonMangoldt_nonneg)
        _ = 2 * vonMangoldt n := by ring
    calc
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          ‖(vonMangoldt n : ℂ) * χ (n : ZMod q) - (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)‖)
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), 2 * vonMangoldt n :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), vonMangoldt n := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (mangoldt_noncoprime_sum_le q N hq_pos hN2) (by norm_num)
      _ = 4 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by ring
  -- Step B: unsmoothing + smoothed explicit formula for χ₀.
  have huns := unsmooth_mangoldt_diff χ₀ hNR hδ_pos hδ_le
  have hsm := smoothed_explicit_formula_primitive hc₀ hZF hRefl hCount hχ₀ hNR hδ_pos hδ_le hT2
  rw [Nat.floor_natCast] at huns
  have hcomb_χ₀ :
      ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)) -
        (if d = 1 then ((N : ℝ) : ℂ) else 0)‖ ≤
        (2 * δ * (N : ℝ) + 200) + 5 * (Real.log (N : ℝ) + 1) +
        (16000 / c₀ * (Real.log (5 * (d : ℝ) + 2)) ^ 2 + 120000 * Real.log (2 * (d : ℝ) + 2)) +
        16000 * (N : ℝ) * Real.log ((d : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) +
        1600 / c₀ * T * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 * (N : ℝ) *
          Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) +
        (4 * δ * (N : ℝ) + 2) * (Real.log (N : ℝ) + 1) := by
    have htri := norm_add_le
      ((∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (N : ℝ)⌋₊,
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) * χ₀ (n : ZMod d)))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (N : ℝ)⌋₊,
          ((vonMangoldt n * window δ (Real.log ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) * χ₀ (n : ZMod d)) -
        (if d = 1 then ((N : ℝ) : ℂ) else 0))
    rw [sub_add_sub_cancel] at htri
    linarith [htri, huns, hsm]
  -- Step C: combine with hchar_diff and simplify using d ≤ T and hbudget!
  have htotal :
      ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (N : ℂ) else 0)‖ ≤
        ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d))‖ +
        ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)) -
          (if d = 1 then ((N : ℝ) : ℂ) else 0)‖ := by
    have htri := norm_add_le
      ((∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)))
      ((∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ₀ (n : ZMod d)) -
        (if d = 1 then ((N : ℝ) : ℂ) else 0))
    rw [sub_add_sub_cancel] at htri
    rw [show (if χ = 1 then (N : ℂ) else 0) = (if d = 1 then ((N : ℝ) : ℂ) else 0) by
      simpa only [Complex.ofReal_natCast] using hmain_eq]
    exact htri
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hlog_d5 : Real.log (5 * (d : ℝ) + 2) ≤ 2 * β * s :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog5
  have hlog_d2 : Real.log (2 * (d : ℝ) + 2) ≤ 2 * β * s :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog5
  have hlog_dT : Real.log ((d : ℝ) * T + 2) ≤ 3 * β * s :=
    (Real.log_le_log (by positivity) (by nlinarith)).trans hlog2
  have hlog_dT2 : Real.log ((d : ℝ) * (T + 2) + 2) ≤ 3 * β * s :=
    (Real.log_le_log (by positivity) (by nlinarith)).trans hlog2
  have hlog_dT3 : Real.log ((d : ℝ) * (T + 3) + 2) ≤ 3 * β * s :=
    (Real.log_le_log (by positivity) (by nlinarith)).trans hlog3
  have hlog_dT2_pos : 0 < Real.log ((d : ℝ) * (T + 2) + 2) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    exact Real.log_pos (by nlinarith)
  have hlog_d5_nonneg : 0 ≤ Real.log (5 * (d : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have hlog_dT3_nonneg : 0 ≤ Real.log ((d : ℝ) * (T + 3) + 2) :=
    Real.log_nonneg (by nlinarith)
  have hδ2T2 : δ ^ 2 * T ^ 2 = Real.exp (β * s) := by
    dsimp [δ, T]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hT_exp : T * Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) ≤
      Real.exp (-3 * β * s) := by
    have hs_pos : 0 < s := by
      have : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      exact Real.sqrt_pos.mpr this
    have hexp_le : -c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2) ≤ -4 * β * s := by
      rw [← hs_sq]
      have h1 : c₀ * s ^ 2 / (3 * β * s) ≤ c₀ * s ^ 2 / Real.log ((d : ℝ) * (T + 2) + 2) :=
        div_le_div_of_nonneg_left (by positivity) hlog_dT2_pos hlog_dT2
      have h2 : c₀ * s ^ 2 / (3 * β * s) = 4 * β * s := by
        have hc0 : c₀ = 12 * β ^ 2 := by linarith [hβ_sq]
        rw [hc0]; field_simp [hβ_pos.ne', hs_pos.ne']; ring
      have h3 : -c₀ * s ^ 2 / Real.log ((d : ℝ) * (T + 2) + 2) =
          -(c₀ * s ^ 2 / Real.log ((d : ℝ) * (T + 2) + 2)) := by ring
      linarith
    calc T * Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2))
        ≤ Real.exp (β * s) * Real.exp (-4 * β * s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le
      _ = Real.exp (-3 * β * s) := by rw [← Real.exp_add]; congr 1; ring
  have hmulN := mul_le_mul_of_nonneg_left hbudget hNpos.le
  -- Bound each summand against (N : ℝ) * (corresponding term in hbudget):
  have hb1 : 2 * δ * (N : ℝ) + 200 = (N : ℝ) * (2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ)) := by
    dsimp [δ]; rw [mul_add, mul_div_cancel₀ _ hNpos.ne']; ring
  have hb2 : 5 * (Real.log (N : ℝ) + 1) = (N : ℝ) * (5 * (s ^ 2 + 1) / (N : ℝ)) := by
    rw [hs_sq, mul_div_cancel₀ _ hNpos.ne']
  have hb3 : 16000 / c₀ * (Real.log (5 * (d : ℝ) + 2)) ^ 2 + 120000 * Real.log (2 * (d : ℝ) + 2) ≤
      (N : ℝ) * ((16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ)) := by
    rw [mul_div_cancel₀ _ hNpos.ne']
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_d5_nonneg hlog_d5 2)
      (by positivity)) (mul_le_mul_of_nonneg_left hlog_d2 (by norm_num))
  have hb4 : 16000 * (N : ℝ) * Real.log ((d : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) ≤
      (N : ℝ) * (16000 * (3 * β * s) * Real.exp (-β * s)) := by
    rw [hδ2T2, div_eq_mul_inv, ← Real.exp_neg, show -(β * s) = -β * s by ring]
    calc 16000 * (N : ℝ) * Real.log ((d : ℝ) * T + 2) * Real.exp (-β * s)
        ≤ 16000 * (N : ℝ) * (3 * β * s) * Real.exp (-β * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_dT (by positivity)) (Real.exp_pos _).le
      _ = (N : ℝ) * (16000 * (3 * β * s) * Real.exp (-β * s)) := by ring
  have hb5 : 1600 / c₀ * T * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 * (N : ℝ) *
        Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) ≤
      (N : ℝ) * (1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s)) := by
    have hre : 1600 / c₀ * T * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 * (N : ℝ) *
        Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) =
        (N : ℝ) * (1600 / c₀ * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 *
          (T * Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)))) := by ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    refine mul_le_mul ?_ hT_exp (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_dT3_nonneg hlog_dT3 2) (by positivity)
  have hb6 : (4 * δ * (N : ℝ) + 2) * (Real.log (N : ℝ) + 1) =
      (N : ℝ) * ((4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1)) := by
    rw [hs_sq]; dsimp [δ]
    rw [← mul_assoc (N : ℝ), mul_add (N : ℝ), mul_div_cancel₀ _ hNpos.ne']
    ring
  have hb7 : 4 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 ≤
      (N : ℝ) * (4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ)) := by
    rw [mul_div_cancel₀ _ hNpos.ne', hs_sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num)) (by positivity)
  have hsum7 :
      (2 * δ * (N : ℝ) + 200) +
        5 * (Real.log (N : ℝ) + 1) +
        (16000 / c₀ * (Real.log (5 * (d : ℝ) + 2)) ^ 2 + 120000 * Real.log (2 * (d : ℝ) + 2)) +
        16000 * (N : ℝ) * Real.log ((d : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) +
        1600 / c₀ * T * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 * (N : ℝ) *
          Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) +
        (4 * δ * (N : ℝ) + 2) * (Real.log (N : ℝ) + 1) +
        4 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 ≤
      (N : ℝ) * Real.exp (-c₁ * s) := by
    have h1234567 :
        (2 * δ * (N : ℝ) + 200) +
          5 * (Real.log (N : ℝ) + 1) +
          (16000 / c₀ * (Real.log (5 * (d : ℝ) + 2)) ^ 2 + 120000 * Real.log (2 * (d : ℝ) + 2)) +
          16000 * (N : ℝ) * Real.log ((d : ℝ) * T + 2) / (δ ^ 2 * T ^ 2) +
          1600 / c₀ * T * (Real.log ((d : ℝ) * (T + 3) + 2)) ^ 2 * (N : ℝ) *
            Real.exp (-c₀ * Real.log (N : ℝ) / Real.log ((d : ℝ) * (T + 2) + 2)) +
          (4 * δ * (N : ℝ) + 2) * (Real.log (N : ℝ) + 1) +
          4 * (q : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 ≤
        (N : ℝ) *
          ((2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ)) +
            5 * (s ^ 2 + 1) / (N : ℝ) +
            (16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ) +
            16000 * (3 * β * s) * Real.exp (-β * s) +
            1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s) +
            (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1) +
            4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ)) := by
      have hfactor :
          (N : ℝ) *
            ((2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ)) +
              5 * (s ^ 2 + 1) / (N : ℝ) +
              (16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ) +
              16000 * (3 * β * s) * Real.exp (-β * s) +
              1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s) +
              (4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1) +
              4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ)) =
          (N : ℝ) * (2 * Real.exp (-(β / 2) * s) + 200 / (N : ℝ)) +
            (N : ℝ) * (5 * (s ^ 2 + 1) / (N : ℝ)) +
            (N : ℝ) * ((16000 / c₀ * (2 * β * s) ^ 2 + 120000 * (2 * β * s)) / (N : ℝ)) +
            (N : ℝ) * (16000 * (3 * β * s) * Real.exp (-β * s)) +
            (N : ℝ) * (1600 / c₀ * (3 * β * s) ^ 2 * Real.exp (-3 * β * s)) +
            (N : ℝ) * ((4 * Real.exp (-(β / 2) * s) + 2 / (N : ℝ)) * (s ^ 2 + 1)) +
            (N : ℝ) * (4 * Real.exp (c₁ * s) * (s ^ 2 + 1) ^ 2 / (N : ℝ)) := by ring
      rw [hfactor]
      linarith only [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    exact h1234567.trans hmulN
  linarith only [htotal, hchar_diff, hcomb_χ₀, hsum7]

end PntApPart
end

section
open Complex Filter Topology BigOperators Finset
open DirichletCharacter ArithmeticFunction

namespace MajorArcPart

open scoped Classical

noncomputable def eC (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

noncomputable def primeLogWeight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_int (m : ℤ) : eC (m : ℝ) = 1 := by
  unfold eC
  have heq : (↑(2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma eC_nat (m : ℕ) : eC (m : ℝ) = 1 := by
  simpa using eC_int (m : ℤ)

lemma eC_zero : eC 0 = 1 := by
  simpa using eC_int 0

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_sub_norm_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : eC x - eC y = eC y * (eC (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eC_add, add_sub_cancel]
  rw [h1, norm_mul, eC_norm, one_mul]
  unfold eC
  set θ := 2 * Real.pi * (x - y)
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hadd := Real.cos_add (θ / 2) (θ / 2)
      rw [show θ / 2 + θ / 2 = θ by ring] at hadd
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith only [hadd, hsc]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith only [hcos, hsc]
    rw [htrig]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := θ / 2)
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
      simpa only [sq_abs] using hnorm_sq
    nlinarith only [hsq, norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]
  have h3 : |θ| = 2 * Real.pi * |x - y| := by
    dsimp [θ]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  simpa only [h3] using hle

lemma eC_mul_pow (x : ℝ) (n : ℕ) : eC ((n : ℝ) * x) = (eC x) ^ n := by
  induction n with
  | zero => simp [eC_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

lemma sum_eC_range_div {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (∑ r ∈ Finset.range q, eC (((m * r : ℕ) : ℝ) / (q : ℝ))) =
      if q ∣ m then (q : ℂ) else 0 := by
  by_cases hdvd : q ∣ m
  · rw [ite_eq_left hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ r ∈ Finset.range q, eC (((q * k * r : ℕ) : ℝ) / (q : ℝ)) = 1 := by
      intro r _
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have heq : (((q * k * r : ℕ) : ℝ) / (q : ℝ)) = ((k * r : ℕ) : ℝ) := by
        push_cast; field_simp [hq0]
      rw [heq, eC_nat]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    let ζ : ℂ := eC ((m : ℝ) / (q : ℝ))
    have hpow : ∀ r : ℕ, eC (((m * r : ℕ) : ℝ) / (q : ℝ)) = ζ ^ r := by
      intro r
      rw [← eC_mul_pow]
      congr 1; push_cast; ring
    simp_rw [hpow]
    have hζq : ζ ^ q = 1 := by
      rw [← eC_mul_pow]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have heq : (q : ℝ) * ((m : ℝ) / (q : ℝ)) = (m : ℝ) := by field_simp [hq0]
      rw [heq, eC_nat]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have hlog := Complex.exp_eq_one_iff.mp h1
      obtain ⟨k, hk⟩ := hlog
      have him : 2 * Real.pi * ((m : ℝ) / (q : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simpa [Complex.mul_im] using this
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hdiv : (m : ℝ) / (q : ℝ) = (k : ℝ) := by
        have := mul_left_cancel₀ hpi (by linarith : (2 * Real.pi) * ((m : ℝ) / (q : ℝ)) = (2 * Real.pi) * (k : ℝ))
        exact this
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hmul : (m : ℝ) = (k : ℝ) * (q : ℝ) := (div_eq_iff hq0).mp hdiv
      have hk0 : 0 ≤ k := by
        have : (0 : ℝ) ≤ (k : ℝ) := by
          have : (0 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by positivity
          linarith
        exact_mod_cast this
      lift k to ℕ using hk0
      have hnat : m = q * k := by
        have : (m : ℝ) = ((q * k : ℕ) : ℝ) := by push_cast at hmul ⊢; linarith
        exact_mod_cast this
      exact hdvd ⟨k, hnat⟩
    have hgeom := geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

noncomputable def ramanujanSum (m q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eC (((m * a : ℕ) : ℝ) / (q : ℝ))

lemma sum_divisors_ramanujanSum (m q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, ramanujanSum m d) = if q ∣ m then (q : ℂ) else 0 := by
  rw [← sum_eC_range_div hq m]
  let g : ℕ → ℕ := fun r => q / Nat.gcd r q
  have hmaps : ∀ r ∈ Finset.range q, g r ∈ q.divisors := by
    intro r _
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r q), by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hddvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  let k := q / d
  have hkq : d * k = q := Nat.mul_div_cancel' hddvd
  have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) hdpos
  unfold ramanujanSum
  refine Finset.sum_bij (fun a _ => k * a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨har, hacop⟩ := Finset.mem_filter.mp ha
    have halt : a < d := Finset.mem_range.mp har
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc k * a < k * d := Nat.mul_lt_mul_of_pos_left halt hkpos
        _ = q := by rw [mul_comm, hkq]
    · dsimp [g]
      have hgcd : Nat.gcd (k * a) q = k := by
        rw [← hkq, mul_comm d k, Nat.gcd_mul_left, hacop.gcd_eq_one, mul_one]
      rw [hgcd, ← hkq, mul_comm d k, Nat.mul_div_cancel_left d hkpos]
  · intro a₁ _ a₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hkpos heq
  · intro r hr
    obtain ⟨hrq, hgr⟩ := Finset.mem_filter.mp hr
    have hrlt : r < q := Finset.mem_range.mp hrq
    have hgcd_dvd : Nat.gcd r q ∣ q := Nat.gcd_dvd_right r q
    have hgcd_eq : Nat.gcd r q = k := by
      have h1 : d * Nat.gcd r q = q := by
        dsimp [g] at hgr
        rw [← hgr, Nat.div_mul_cancel hgcd_dvd]
      have h2 : d * Nat.gcd r q = d * k := h1.trans hkq.symm
      exact Nat.eq_of_mul_eq_mul_left hdpos h2
    have hkr : k ∣ r := hgcd_eq ▸ Nat.gcd_dvd_left r q
    let a := r / k
    have hka : k * a = r := Nat.mul_div_cancel' hkr
    have halt : a < d := by
      by_contra hle
      have h1 : d * k ≤ a * k := Nat.mul_le_mul_right k (by omega)
      rw [hkq, mul_comm a k, hka] at h1
      omega
    have hacop : a.Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : k * Nat.gcd a d = k := by
        rw [← Nat.gcd_mul_left, hka, mul_comm k d, hkq, hgcd_eq]
      exact Nat.eq_of_mul_eq_mul_left hkpos (by simpa using h1)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hacop⟩, hka⟩
  · intro a _
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hkqR : (d : ℝ) * (k : ℝ) = (q : ℝ) := by exact_mod_cast hkq
    push_cast
    rw [← hkqR]
    field_simp [hd0, hk0]

lemma ramanujanSum_eq_moebius_sum (m q : ℕ) (hq : 1 ≤ q) :
    ramanujanSum m q =
      ∑ x ∈ q.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ m then (x.2 : ℂ) else 0) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => ramanujanSum m n)
    (g := fun n => if n ∣ m then (n : ℂ) else 0)).mp
    (fun n hn => sum_divisors_ramanujanSum m n hn) q hq
  exact h.symm

lemma ramanujanSum_coprime {m q : ℕ} (hq : 1 ≤ q) (hcop : m.Coprime q) :
    ramanujanSum m q = (ArithmeticFunction.moebius q : ℂ) := by
  rw [ramanujanSum_eq_moebius_sum m q hq]
  have hmem : (q, 1) ∈ q.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, by omega⟩
  rw [Finset.sum_eq_single (q, 1)]
  · simp
  · intro ⟨a, b⟩ hab hne
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have hbdvd : b ∣ q := ⟨a, by linarith⟩
    by_cases hbm : b ∣ m
    · have hb1 : b = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hbm hbdvd)
      have haq : a = q := by rw [hb1, mul_one] at hmul; exact hmul
      exact (hne (Prod.ext haq hb1)).elim
    · simp [hbm]
  · intro h; exact (h hmem).elim

lemma abs_moebius_le_one (n : ℕ) : |ArithmeticFunction.moebius n| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h, abs_pow, abs_neg, abs_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

lemma ramanujanSum_pow_two_norm_le_one {q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q) (j : ℕ) :
    ‖ramanujanSum (2 ^ (j + 1)) q‖ ≤ 1 := by
  rw [ramanujanSum_eq_moebius_sum (2 ^ (j + 1)) q hq]
  have hmem1 : (q, 1) ∈ q.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, by omega⟩
  by_cases h2 : 2 ∣ q
  · obtain ⟨r, rfl⟩ := h2
    have hr_odd : ¬ 2 ∣ r := by
      intro h2r
      obtain ⟨s, rfl⟩ := h2r
      have hsq2 : 2 * 2 ∣ 2 * (2 * s) := ⟨s, by ring⟩
      have hu := hsq 2 hsq2
      norm_num at hu
    have hcop2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr_odd
    have hmem2 : (r, 2) ∈ (2 * r).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm r 2, by omega⟩
    have hpair : (∑ x ∈ (2 * r).divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ 2 ^ (j + 1) then (x.2 : ℂ) else 0)) =
        (ArithmeticFunction.moebius (2 * r) : ℂ) * 1 +
          (ArithmeticFunction.moebius r : ℂ) * 2 := by
      have hsub : ({(2 * r, 1), (r, 2)} : Finset (ℕ × ℕ)) ⊆ (2 * r).divisorsAntidiagonal := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · have hne : ((2 * r, 1) : ℕ × ℕ) ≠ (r, 2) := by
          intro h; have := congrArg Prod.snd h; norm_num at this
        rw [Finset.sum_pair hne]
        have h2dvd : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
        simp [h2dvd]
      · intro ⟨a, b⟩ hab hnot
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
        by_cases hbm : b ∣ 2 ^ (j + 1)
        · obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hbm
          have he2 : e ≤ 1 := by
            by_contra hgt
            have h4 : 2 * 2 ∣ 2 * r := by
              have h4e : 2 * 2 ∣ 2 ^ e := by
                rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num]
                exact Nat.pow_dvd_pow 2 (by omega)
              exact h4e.trans ⟨a, by linarith⟩
            have hu := hsq 2 h4
            norm_num at hu
          interval_cases e
          · have ha : a = 2 * r := by simpa using hmul
            exact (hnot (by simp [ha])).elim
          · have ha : a = r := by omega
            exact (hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext ha rfl)))).elim
        · simp [hbm]
    rw [hpair]
    have hμ_mul : ArithmeticFunction.moebius (2 * r) =
        ArithmeticFunction.moebius 2 * ArithmeticFunction.moebius r :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2r
    have hμ2 : ArithmeticFunction.moebius 2 = -1 := by
      simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
    rw [hμ_mul, hμ2]
    push_cast
    have heq : (-1 : ℂ) * (ArithmeticFunction.moebius r : ℂ) * 1 +
        (ArithmeticFunction.moebius r : ℂ) * 2 = (ArithmeticFunction.moebius r : ℂ) := by ring
    rw [heq, Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one r
  · have hcop : (2 ^ (j + 1)).Coprime q := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left _
    rw [← ramanujanSum_eq_moebius_sum (2 ^ (j + 1)) q hq, ramanujanSum_coprime hq hcop,
      Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one q

lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := q) (a := 1) isUnit_one 1
  have h1inv : (1 : ZMod q)⁻¹ = 1 := by
    have hm := ZMod.mul_inv_of_unit (1 : ZMod q) isUnit_one
    simpa only [one_mul] using hm
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ (1 : ZMod q)⁻¹ * χ (1 : ZMod q) = 1 := by
    intro χ; rw [h1inv, map_one, mul_one]
  simp_rw [h1] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  simp only [ite_true] at h
  exact_mod_cast h

lemma prime_ap_sum_approx
    {c₁ : ℝ} (_hc₁ : 0 < c₁) {N₀ : ℕ}
    (hPNT : ∀ (N : ℕ), N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (N : ℝ))) →
      ∀ (χ : DirichletCharacter ℂ q),
        ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (N : ℂ) else 0)‖ ≤
          (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ)))) :
    ∃ N₁ : ℕ, ∀ (N : ℕ), N₁ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (N : ℝ))) →
      ∀ (r : ℕ), r.Coprime q →
        ‖(∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
            (primeLogWeight k : ℂ)) - ((N : ℂ) / (q.totient : ℂ))‖ ≤
          2 * (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
  -- For large N, 2 * √N * log N ≤ N * exp(-c₁ * √(log N)).
  have hsq_exp : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
    have ht : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hpoly := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num))).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))
    filter_upwards [eventually_ge_atTop 10, ht.eventually_ge_atTop (max 10 (4 * c₁)),
      ht.eventually hpoly] with N hN10 hs1 hs2
    let s := Real.sqrt (Real.log (N : ℝ))
    have hs10 : 10 ≤ s := (le_max_left _ _).trans hs1
    have hs4c : 4 * c₁ ≤ s := (le_max_right _ _).trans hs1
    have hsq : s ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNeq : (N : ℝ) = Real.exp (s ^ 2) := by rw [hsq, Real.exp_log hNpos]
    have hsqrt : Real.sqrt (N : ℝ) = Real.exp (s ^ 2 / 2) := by
      rw [hNeq, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have h2 : (1 / 4 * s) ^ 2 * Real.exp (-(1 / 4 * s)) < 1 / 64 := by
      simpa only [Function.comp_def, id_eq] using hs2
    have hs2_lt : 2 * s ^ 2 ≤ Real.exp (s / 4) := by
      rw [mul_pow, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)] at h2
      have h4 : 4 * s ^ 2 < Real.exp (1 / 4 * s) := by linarith
      have h0 : 0 ≤ s ^ 2 := sq_nonneg s
      rw [show s / 4 = 1 / 4 * s by ring]; linarith
    have hexp_cmp : Real.exp (s ^ 2 / 2) * Real.exp (s / 4) ≤ Real.exp (s ^ 2) * Real.exp (-c₁ * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hs10, hs4c]
    calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        = Real.exp (s ^ 2 / 2) * (2 * s ^ 2) := by rw [hsqrt, ← hsq]; ring
      _ ≤ Real.exp (s ^ 2 / 2) * Real.exp (s / 4) :=
          mul_le_mul_of_nonneg_left hs2_lt (Real.exp_pos _).le
      _ ≤ Real.exp (s ^ 2) * Real.exp (-c₁ * s) := hexp_cmp
      _ = (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by rw [← hNeq]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hsq_exp
  refine ⟨max N₀ (max N₂ 2), ?_⟩
  intro N hN q _ hq_le r hrcop
  have hN_N0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_N2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  -- Step 1: vonMangoldt in AP via character orthogonality.
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφpos : 0 < q.totient := Nat.totient_pos.mpr hqpos
  have hφC : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφpos.ne'
  have hr_unit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hrcop
  have hortho :
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
          (vonMangoldt k : ℂ)) =
      ((q.totient : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q,
        χ (r : ZMod q)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) * χ (k : ZMod q) := by
    have h1 :
        (∑ χ : DirichletCharacter ℂ q,
            χ (r : ZMod q)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) * χ (k : ZMod q)) =
        ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) *
          (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (k : ZMod q)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [h1]
    have h2 : ∀ k ∈ Finset.Icc 1 N,
        (vonMangoldt k : ℂ) * (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (k : ZMod q)) =
        if (k : ZMod q) = (r : ZMod q) then (q.totient : ℂ) * (vonMangoldt k : ℂ) else 0 := by
      intro k _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr_unit (k : ZMod q)]
      by_cases heq : (k : ZMod q) = (r : ZMod q)
      · rw [ite_eq_left heq.symm, ite_eq_left heq]; ring
      · rw [ite_eq_right (fun h => heq h.symm), ite_eq_right heq, mul_zero]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ hφC, one_mul]
  have hmain_split :
      ((N : ℂ) / (q.totient : ℂ)) =
      ((q.totient : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q,
        χ (r : ZMod q)⁻¹ * (if χ = 1 then (N : ℂ) else 0) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · have hr_inv_unit : IsUnit ((r : ZMod q)⁻¹) :=
        isUnit_iff_exists_inv.mpr ⟨(r : ZMod q), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hr_unit⟩
      rw [ite_eq_left rfl, MulChar.one_apply hr_inv_unit, one_mul, div_eq_inv_mul]
    · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpsi_ap :
      ‖(∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
          (vonMangoldt k : ℂ)) - ((N : ℂ) / (q.totient : ℂ))‖ ≤
        (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
    rw [hortho, hmain_split, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hsum_le :
        ‖∑ χ : DirichletCharacter ℂ q,
            (χ (r : ZMod q)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) * χ (k : ZMod q) -
              χ (r : ZMod q)⁻¹ * (if χ = 1 then (N : ℂ) else 0))‖ ≤
        (q.totient : ℝ) * ((N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ)))) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        (∑ χ : DirichletCharacter ℂ q,
            ‖χ (r : ZMod q)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) * χ (k : ZMod q) -
              χ (r : ZMod q)⁻¹ * (if χ = 1 then (N : ℂ) else 0)‖)
          ≤ ∑ _χ : DirichletCharacter ℂ q,
              (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [← mul_sub, norm_mul]
            calc ‖χ (r : ZMod q)⁻¹‖ *
                  ‖(∑ k ∈ Finset.Icc 1 N, (vonMangoldt k : ℂ) * χ (k : ZMod q)) -
                    (if χ = 1 then (N : ℂ) else 0)‖
                ≤ 1 * ((N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ)))) :=
                  mul_le_mul (χ.norm_le_one _) (hPNT N hN_N0 q hq_le χ) (norm_nonneg _) zero_le_one
              _ = (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := one_mul _
        _ = (q.totient : ℝ) * ((N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter_eq_totient, nsmul_eq_mul]
    calc
      (q.totient : ℝ)⁻¹ * ‖_‖
        ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * ((N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hφpos.ne'), one_mul]
  -- Step 2: pass from vonMangoldt to primeLogWeight via Chebyshev.psi_sub_theta_le.
  have hdiff_w :
      ‖(∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
          (primeLogWeight k : ℂ)) -
        (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
          (vonMangoldt k : ℂ))‖ ≤
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hnonneg : ∀ k : ℕ, 0 ≤ vonMangoldt k - primeLogWeight k := by
      intro k
      unfold primeLogWeight
      by_cases hp : Nat.Prime k
      · rw [ite_eq_left hp, vonMangoldt_apply_prime hp, sub_self]
      · rw [ite_eq_right hp, sub_zero]; exact vonMangoldt_nonneg
    calc
      ‖∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
          ((primeLogWeight k : ℂ) - (vonMangoldt k : ℂ))‖
        ≤ ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
            ‖(primeLogWeight k : ℂ) - (vonMangoldt k : ℂ)‖ := norm_sum_le _ _
      _ = ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
            (vonMangoldt k - primeLogWeight k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (hnonneg k)]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (vonMangoldt k - primeLogWeight k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hnonneg k
      _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
          rw [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta]
          have hIoc : Finset.Ioc 0 ⌊(N : ℝ)⌋₊ = Finset.Icc 1 N := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_natCast]; omega
          rw [hIoc, Finset.sum_filter]
          congr 1
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
          Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N by omega))
  have htri := norm_add_le
    ((∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
        (primeLogWeight k : ℂ)) -
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
        (vonMangoldt k : ℂ)))
    ((∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
        (vonMangoldt k : ℂ)) - ((N : ℂ) / (q.totient : ℂ)))
  rw [sub_add_sub_cancel] at htri
  have hsq := hN₂ N hN_N2
  linarith

lemma abel_sum_Icc_complex (A f : ℕ → ℂ) (hA0 : A 0 = 0) (X : ℕ) :
    (∑ k ∈ Finset.Icc 1 X, (A k - A (k - 1)) * f k) =
      A X * f X + ∑ k ∈ Finset.Icc 1 (X - 1), A k * (f k - f (k + 1)) := by
  induction X with
  | zero => simp [hA0]
  | succ m ih =>
    cases m with
    | zero =>
      simp [hA0]
    | succ r =>
      have h1 : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (r + 2 - 1) = insert (r + 1) (Finset.Icc 1 (r + 1 - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hsub : r + 2 - 1 = r + 1 := by omega
      have hsucc : r + 1 + 1 = r + 2 := by omega
      rw [hsub, hsucc]
      ring

theorem major_arc_prime_sum_approx
    {c₁ : ℝ} (hc₁ : 0 < c₁) {N₀ : ℕ}
    (hPNT : ∀ (N : ℕ), N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (N : ℝ))) →
      ∀ (χ : DirichletCharacter ℂ q),
        ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (N : ℂ) else 0)‖ ≤
          (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ)))) :
    ∃ c_pnt : ℝ, 0 < c_pnt ∧ ∃ X₀ : ℕ, ∀ (X : ℕ), X₀ ≤ X →
      ∀ (q a : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X : ℝ))) →
      Nat.Coprime a q →
      ∀ (β : ℝ), |β| ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X : ℝ))) / ((q : ℝ) * (X : ℝ)) →
        ‖(∑ k ∈ Finset.range (X + 1), (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
            (∑ k ∈ Finset.range (X + 1), eC ((k : ℝ) * β))‖ ≤
          (X : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X : ℝ))) := by
  obtain ⟨N₁, hAP⟩ := prime_ap_sum_approx hc₁ hPNT
  let c_pnt : ℝ := c₁ / 8
  have hc_pos : 0 < c_pnt := by dsimp [c_pnt]; positivity
  -- Threshold X₀ so that √X ≥ max N₁ 4 and error budget holds.
  have hs_tend : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrtX_tend : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in atTop,
      let s := Real.sqrt (Real.log (X : ℝ))
      4 ≤ X ∧
      (max N₁ 4 : ℝ) ≤ Real.sqrt (X : ℝ) - 1 ∧
      Real.log (Real.sqrt (X : ℝ) - 1) ≥ Real.log (X : ℝ) / 4 ∧
      (Real.exp (c_pnt * s) * (Real.log (X : ℝ) + 1) +
        (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
          (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) + 1) ≤
        (X : ℝ) * Real.exp (-c_pnt * s) := by
    have h_s1 := hs_tend.eventually_ge_atTop (max 20 (40 / c₁))
    have h_s2 := hs_tend.eventually_ge_atTop (100 * (1 + c₁))
    have h_sq := hsqrtX_tend.eventually_ge_atTop ((max N₁ 4 : ℝ) + 10)
    filter_upwards [eventually_ge_atTop 100, h_s1, h_s2, h_sq] with X hX100 hs1 hs2 hsq
    let s := Real.sqrt (Real.log (X : ℝ))
    have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have hs20 : 20 ≤ s := (le_max_left _ _).trans hs1
    have hsc1 : 40 ≤ c₁ * s := by
      have h : 40 / c₁ ≤ s := (le_max_right _ _).trans hs1
      linarith [(div_le_iff₀ hc₁).mp h]
    have hsq_ge : (max N₁ 4 : ℝ) ≤ Real.sqrt (X : ℝ) - 1 := by linarith
    have hsqrt_ge10 : 10 ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hlog_quarter : Real.log (X : ℝ) / 4 ≤ Real.log (Real.sqrt (X : ℝ) - 1) := by
      have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (X : ℝ) - 1 := by
        have hsq_eq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
        have h4 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (X : ℝ) := by
          rw [hsq_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        have hx14 : 3 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
          have : (3 : ℝ) ^ 4 ≤ (X : ℝ) := by norm_num; linarith
          have hpow : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (X : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (X : ℝ)) (1 / 4 : ℝ),
            sq_nonneg ((X : ℝ) ^ (1 / 4 : ℝ) - 3)]
        nlinarith
      calc Real.log (X : ℝ) / 4 = Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.log_rpow (by linarith)]; ring
        _ ≤ Real.log (Real.sqrt (X : ℝ) - 1) := Real.log_le_log (by positivity) h1
    refine ⟨by omega, hsq_ge, hlog_quarter, ?_⟩
    have hs_sq : s ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (Real.log_natCast_nonneg X)
    have hX_eq : (X : ℝ) = Real.exp (s ^ 2) := by rw [hs_sq, Real.exp_log (by linarith)]
    have hsqrtX_eq : Real.sqrt (X : ℝ) = Real.exp (s ^ 2 / 2) := by
      rw [hX_eq, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (c_pnt * s) := Real.one_le_exp (by positivity)
    have h_exp_c : (100 : ℝ) ≤ Real.exp (c_pnt * s) := by
      have h5 : (5 : ℝ) ≤ c_pnt * s := by dsimp [c_pnt]; linarith
      have h100 : (100 : ℝ) ≤ Real.exp 5 := by
        have h1 := Real.exp_one_gt_d9
        have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he5]
        have : (27 / 10 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
        norm_num at this; linarith
      exact h100.trans (Real.exp_le_exp.mpr h5)
    have hX_big : Real.exp (c_pnt * s) ^ 4 * (s ^ 2 + 1) ≤ Real.exp (s ^ 2 / 4) := by
      rw [← Real.exp_nat_mul]
      have h1 : s ^ 2 + 1 ≤ Real.exp (s ^ 2 / 8) := by
        have ht := Real.sum_le_exp_of_nonneg (x := s ^ 2 / 8) (by positivity) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at ht
        have hs2_ge : (400 : ℝ) ≤ s ^ 2 := by nlinarith only [hs20]
        nlinarith only [ht, hs2_ge]
      calc Real.exp ((4 : ℕ) * (c_pnt * s)) * (s ^ 2 + 1)
          ≤ Real.exp ((4 : ℕ) * (c_pnt * s)) * Real.exp (s ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp ((4 : ℕ) * (c_pnt * s) + s ^ 2 / 8) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (s ^ 2 / 4) := by
            apply Real.exp_le_exp.mpr
            push_cast; dsimp [c_pnt]
            have h100 : 100 * (1 + c₁) ≤ s := hs2
            nlinarith only [h100, hs20, hc₁]
    have hE_ge : (1 : ℝ) ≤ Real.exp (s ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hE_half : Real.exp (s ^ 2 / 4) * Real.exp (s ^ 2 / 2) ≤ (X : ℝ) * Real.exp (-c_pnt * s) := by
      rw [hX_eq, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [c_pnt]
      have h100 : 100 * (1 + c₁) ≤ s := hs2
      nlinarith only [h100, hs20, hc₁]
    have hmain_exp : (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
        (Real.exp (c_pnt * s) * (2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) ≤
        (1 / 2 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by
      have hcoeff : 1 + 2 * Real.pi * Real.exp (c_pnt * s) ≤ 9 * Real.exp (c_pnt * s) := by
        nlinarith only [hpi, h1_le_exp]
      have hprod : (9 * Real.exp (c_pnt * s)) * (Real.exp (c_pnt * s) * (2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) =
          18 * (X : ℝ) * Real.exp ((2 * c_pnt - c₁ / 2) * s) := by
        rw [show (2 * c_pnt - c₁ / 2) * s = c_pnt * s + c_pnt * s + -(c₁ / 2) * s by ring,
          Real.exp_add, Real.exp_add]
        ring
      have h18 : 18 * Real.exp ((2 * c_pnt - c₁ / 2) * s) ≤ (1 / 2 : ℝ) * Real.exp (-c_pnt * s) := by
        have hdiff : Real.exp ((2 * c_pnt - c₁ / 2) * s) =
            Real.exp (-c_pnt * s) * Real.exp (-c_pnt * s) := by
          rw [← Real.exp_add]; congr 1; dsimp [c_pnt]; ring
        rw [hdiff]
        have hinv : Real.exp (-c_pnt * s) ≤ 1 / 100 := by
          rw [show -c_pnt * s = -(c_pnt * s) by ring, Real.exp_neg]
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          linarith only [h_exp_c]
        nlinarith only [hinv, Real.exp_pos (-c_pnt * s)]
      calc (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
            (Real.exp (c_pnt * s) * (2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s)))
          ≤ (9 * Real.exp (c_pnt * s)) *
            (Real.exp (c_pnt * s) * (2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 18 * (X : ℝ) * Real.exp ((2 * c_pnt - c₁ / 2) * s) := hprod
        _ ≤ (1 / 2 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by
            have := mul_le_mul_of_nonneg_left h18 (show (0 : ℝ) ≤ (X : ℝ) by linarith only [hXR])
            linarith only [this]
    have hsqrt_part : (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
        (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ))) ≤
        (1 / 4 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by
      have hcoeff : 1 + 2 * Real.pi * Real.exp (c_pnt * s) ≤ 9 * Real.exp (c_pnt * s) := by
        nlinarith only [hpi, h1_le_exp]
      have hsq2 : 36 * Real.exp (c_pnt * s) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (s ^ 2 / 4) := by
        have h144 : (144 : ℝ) * Real.exp (c_pnt * s) ^ 2 ≤ Real.exp (c_pnt * s) ^ 4 * (s ^ 2 + 1) := by
          have ha : (144 : ℝ) ≤ Real.exp (c_pnt * s) ^ 2 := by nlinarith only [h_exp_c]
          have hb : (1 : ℝ) ≤ s ^ 2 + 1 := by nlinarith only [sq_nonneg s]
          have h4 : Real.exp (c_pnt * s) ^ 4 = Real.exp (c_pnt * s) ^ 2 * Real.exp (c_pnt * s) ^ 2 := by ring
          have hmul : (144 : ℝ) * Real.exp (c_pnt * s) ^ 2 ≤ Real.exp (c_pnt * s) ^ 4 := by
            rw [h4]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
          exact hmul.trans (le_mul_of_one_le_right (by positivity) hb)
        linarith only [h144, hX_big]
      calc (1 + 2 * Real.pi * Real.exp (c_pnt * s)) * (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ)))
          ≤ (9 * Real.exp (c_pnt * s)) * (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (36 * Real.exp (c_pnt * s) ^ 2) * Real.exp (s ^ 2 / 2) := by rw [hsqrtX_eq]; ring
        _ ≤ ((1 / 4 : ℝ) * Real.exp (s ^ 2 / 4)) * Real.exp (s ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hsq2 (Real.exp_pos _).le
        _ = (1 / 4 : ℝ) * (Real.exp (s ^ 2 / 4) * Real.exp (s ^ 2 / 2)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by linarith only [hE_half]
    have hrem_part : Real.exp (c_pnt * s) * (Real.log (X : ℝ) + 1) + 1 ≤
        (1 / 4 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by
      rw [← hs_sq]
      have h1 : Real.exp (c_pnt * s) * (s ^ 2 + 1) + 1 ≤ (1 / 4 : ℝ) * Real.exp (s ^ 2 / 4) := by
        have h8 : (8 : ℝ) * Real.exp (c_pnt * s) ≤ Real.exp (c_pnt * s) ^ 4 := by
          have h2 : (10000 : ℝ) ≤ Real.exp (c_pnt * s) ^ 2 := by nlinarith only [h_exp_c]
          have h3 : (1000000 : ℝ) ≤ Real.exp (c_pnt * s) ^ 3 := by
            have : Real.exp (c_pnt * s) ^ 3 = Real.exp (c_pnt * s) ^ 2 * Real.exp (c_pnt * s) := by ring
            rw [this]; exact (by norm_num : (1000000 : ℝ) = 10000 * 100) ▸
              mul_le_mul h2 h_exp_c (by norm_num) (by positivity)
          have h4 : Real.exp (c_pnt * s) ^ 4 = Real.exp (c_pnt * s) ^ 3 * Real.exp (c_pnt * s) := by ring
          rw [h4]
          exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (Real.exp_pos _).le
        have hmul : (8 : ℝ) * (Real.exp (c_pnt * s) * (s ^ 2 + 1)) ≤ Real.exp (c_pnt * s) ^ 4 * (s ^ 2 + 1) := by
          have := mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ s ^ 2 + 1 by positivity)
          linarith only [this]
        have h1_le : (1 : ℝ) ≤ Real.exp (c_pnt * s) * (s ^ 2 + 1) :=
          one_le_mul_of_one_le_of_one_le h1_le_exp (by nlinarith only [sq_nonneg s])
        linarith only [hmul, h1_le, hX_big]
      have h2 : (1 : ℝ) ≤ Real.exp (s ^ 2 / 2) := Real.one_le_exp (by positivity)
      calc Real.exp (c_pnt * s) * (s ^ 2 + 1) + 1
          ≤ (1 / 4 : ℝ) * Real.exp (s ^ 2 / 4) := h1
        _ ≤ (1 / 4 : ℝ) * (Real.exp (s ^ 2 / 4) * Real.exp (s ^ 2 / 2)) := by
            have := le_mul_of_one_le_right (Real.exp_pos (s ^ 2 / 4)).le h2
            linarith only [this]
        _ ≤ (1 / 4 : ℝ) * ((X : ℝ) * Real.exp (-c_pnt * s)) := by linarith only [hE_half]
    have hdist : (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
        (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) =
        (1 + 2 * Real.pi * Real.exp (c_pnt * s)) * (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ))) +
        (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
          (Real.exp (c_pnt * s) * (2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) := by ring
    linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨c_pnt, hc_pos, X₀, ?_⟩
  intro X hX q a hq1 hq_le haq β hβ_le
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hX4, hsq_ge, hlog_qtr, hbudget⟩ := hX₀ X hX
  let s := Real.sqrt (Real.log (X : ℝ))
  -- Split k ∈ range (X + 1) into k = 0 (weight 0) and k ∈ Icc 1 X.
  have hS_split :
      (∑ k ∈ Finset.range (X + 1), (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
      ∑ k ∈ Finset.Icc 1 X, (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le X),
      Finset.sum_insert (by simp)]
    simp [primeLogWeight, Nat.not_prime_zero]
  have hV_split :
      (∑ k ∈ Finset.range (X + 1), eC ((k : ℝ) * β)) =
      1 + ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le X),
      Finset.sum_insert (by simp)]
    simp [eC_zero]
  rw [hS_split, hV_split]
  -- Partition Icc 1 X by residue r = k mod q ∈ range q.
  have hmod_maps : ∀ k ∈ Finset.Icc 1 X, Nat.mod k q ∈ Finset.range q :=
    fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega))
  have hS_fiber :
      (∑ k ∈ Finset.Icc 1 X, (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
      ∑ r ∈ Finset.range q, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmod_maps]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : Nat.mod k q = r := (Finset.mem_filter.mp hk).2
    have hdiv : k = q * (k / q) + r := by
      have hdm : q * (k / q) + Nat.mod k q = k := Nat.div_add_mod k q
      rw [hkr] at hdm; exact hdm.symm
    have hphase : eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        eC (((a * r : ℕ) : ℝ) / (q : ℝ)) * eC ((k : ℝ) * β) := by
      rw [mul_add, eC_add]
      congr 1
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have harg : (k : ℝ) * ((a : ℝ) / (q : ℝ)) =
          ((a * (k / q) : ℕ) : ℝ) + ((a * r : ℕ) : ℝ) / (q : ℝ) := by
        have hcast : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        rw [hcast]; push_cast; field_simp [hq0]
      rw [harg, eC_add, eC_nat, one_mul]
    rw [hphase]; ring
  -- Split r ∈ range q into coprime and non-coprime to q.
  let Rcop := (Finset.range q).filter (fun r => r.Coprime q)
  let Rnon := (Finset.range q).filter (fun r => ¬ r.Coprime q)
  have hS_cop_non :
      (∑ k ∈ Finset.Icc 1 X, (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
      (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) +
      (∑ r ∈ Rnon, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) := by
    rw [hS_fiber, ← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => r.Coprime q)]
  -- Bound the non-coprime primes directly!
  have hnon_bound :
      ‖∑ r ∈ Rnon, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)‖ ≤
        (q : ℝ) * (Real.log (X : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∀ r ∈ Rnon,
        ‖eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)‖ ≤
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r), primeLogWeight k := by
      intro r _
      rw [norm_mul, eC_norm, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by unfold primeLogWeight; split_ifs <;> [exact Real.log_natCast_nonneg k; exact le_rfl])]
    refine (Finset.sum_le_sum hstep).trans ?_
    -- Any prime k with ¬ (k mod q).Coprime q divides q, so k ≤ q!
    have hle_sum :
        (∑ r ∈ Rnon, ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r), primeLogWeight k) ≤
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q), primeLogWeight k := by
      have hflat : (∑ r ∈ Rnon, ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r), primeLogWeight k) =
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ (Nat.mod k q).Coprime q), primeLogWeight k := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.mod k q)
          (t := Rnon) (fun k hk => Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt k (by omega)), (Finset.mem_filter.mp hk).2⟩)]
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1; ext k
        have hr' : ¬ r.Coprime q := (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_filter]; constructor
        · intro ⟨hk, hkr⟩; exact ⟨⟨hk, hkr ▸ hr'⟩, hkr⟩
        · intro ⟨⟨hk, _⟩, hkr⟩; exact ⟨hk, hkr⟩
      rw [hflat]
      have hw0 : ∀ k, 0 ≤ primeLogWeight k := fun k => by
        unfold primeLogWeight; split_ifs <;> [exact Real.log_natCast_nonneg k; exact le_rfl]
      calc
        (∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ (Nat.mod k q).Coprime q), primeLogWeight k)
          = ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ (Nat.mod k q).Coprime q ∧ Nat.Prime k),
              primeLogWeight k := by
            symm
            refine Finset.sum_subset (fun k hk => by
              obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hk; exact Finset.mem_filter.mpr ⟨h1, h2⟩)
              fun k hk hnot => ?_
            have hnp : ¬ Nat.Prime k := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2, hp⟩)
            simp [primeLogWeight, hnp]
        _ ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q), primeLogWeight k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw0 k)
            intro k hk
            obtain ⟨hIcc, hncop, hp⟩ := Finset.mem_filter.mp hk
            refine Finset.mem_filter.mpr ⟨hIcc, hp, ?_⟩
            by_contra hndvd
            have hcop_kq : k.Coprime q := hp.coprime_iff_not_dvd.mpr hndvd
            have hcop_mod : (Nat.mod k q).Coprime q := by
              have hrec : (Nat.mod k q).gcd q = q.gcd k := (Nat.gcd_rec q k).symm
              rw [Nat.coprime_iff_gcd_eq_one, hrec, Nat.gcd_comm]
              exact hcop_kq.gcd_eq_one
            exact hncop hcop_mod
    refine hle_sum.trans ?_
    have hsub : (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q) ⊆ Finset.Icc 1 q := by
      intro k hk
      obtain ⟨_, hp, hdvd⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_of_dvd (by omega) hdvd⟩
    have hcard : (((Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q)).card : ℝ) ≤ (q : ℝ) := by
      have : ((Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q)).card ≤ (Finset.Icc 1 q).card :=
        Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hterm : ∀ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q),
        primeLogWeight k ≤ Real.log (X : ℝ) + 1 := by
      intro k hk
      obtain ⟨hIcc, hp, _⟩ := Finset.mem_filter.mp hk
      rw [primeLogWeight, ite_eq_left hp]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp.pos
      have hkle : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hIcc).2
      linarith [Real.log_le_log hkpos hkle]
    calc
      (∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q), primeLogWeight k)
        ≤ ∑ _k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q), (Real.log (X : ℝ) + 1) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 X).filter (fun k => Nat.Prime k ∧ k ∣ q)).card : ℝ) * (Real.log (X : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hcard (by linarith [Real.log_natCast_nonneg X])
  -- Main term rewrite via ramanujanSum_coprime!
  have hram : (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ))) = (ArithmeticFunction.moebius q : ℂ) :=
    ramanujanSum_coprime hq1 haq
  have hmain_rew :
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)) =
      ∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)) := by
    rw [← Finset.sum_mul, hram]; ring
  -- Bound each coprime residue class r ∈ Rcop using Abel summation!
  have hcop_class : ∀ r ∈ Rcop,
      ‖(∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
        ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β))‖ ≤
        (1 + 2 * Real.pi * (X : ℝ) * |β|) *
          (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s)) := by
    intro r hr
    obtain ⟨hrq, hrcop⟩ := Finset.mem_filter.mp hr
    have hrlt : r < q := Finset.mem_range.mp hrq
    let A : ℕ → ℂ := fun m =>
      (∑ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
        (primeLogWeight k : ℂ)) - ((m : ℂ) / (q.totient : ℂ))
    have hA0 : A 0 = 0 := by simp [A]
    have hAdiff : ∀ k : ℕ, 1 ≤ k →
        A k - A (k - 1) =
          (if Nat.mod k q = r then (primeLogWeight k : ℂ) else 0) - 1 / (q.totient : ℂ) := by
      intro k hk
      dsimp [A]
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      have hmod_iff : ((k : ZMod q) = (r : ZMod q)) ↔ Nat.mod k q = r := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hrlt]; exact Iff.rfl
      have hsub_cast : ((k : ℂ) - ((k - 1 : ℕ) : ℂ)) = 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]; ring
      by_cases hkr : Nat.mod k q = r
      · rw [ite_eq_left (hmod_iff.mpr hkr), ite_eq_left hkr,
          Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
        have hdiv : (k : ℂ) / (q.totient : ℂ) - ((k - 1 : ℕ) : ℂ) / (q.totient : ℂ) =
            1 / (q.totient : ℂ) := by rw [← sub_div, hsub_cast]
        linear_combination -hdiv
      · rw [ite_eq_right (fun h => hkr (hmod_iff.mp h)), ite_eq_right hkr]
        have hdiv : (k : ℂ) / (q.totient : ℂ) - ((k - 1 : ℕ) : ℂ) / (q.totient : ℂ) =
            1 / (q.totient : ℂ) := by rw [← sub_div, hsub_cast]
        linear_combination -hdiv
    have hsum_eq :
        (∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)) =
        ∑ k ∈ Finset.Icc 1 X, (A k - A (k - 1)) * eC ((k : ℝ) * β) := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hAdiff k (Finset.mem_Icc.mp hk).1]
      split_ifs <;> ring
    rw [hsum_eq, abel_sum_Icc_complex A (fun k => eC ((k : ℝ) * β)) hA0 X]
    -- Uniform bound on ‖A m‖ for ALL m ∈ Icc 1 X!
    have hA_bound : ∀ m ∈ Finset.Icc 1 X,
        ‖A m‖ ≤ 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s) := by
      intro m hm
      have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
      by_cases hbig : (Real.sqrt (X : ℝ) - 1) ≤ (m : ℝ)
      · have hm_N1 : N₁ ≤ m := by
          have : (N₁ : ℝ) ≤ (m : ℝ) := (le_max_left (N₁ : ℝ) 4).trans (by linarith)
          exact_mod_cast this
        have h4_le : (4 : ℝ) ≤ Real.sqrt (X : ℝ) - 1 :=
          (le_max_right (N₁ : ℝ) 4).trans hsq_ge
        have hlogm : Real.log (X : ℝ) / 4 ≤ Real.log (m : ℝ) :=
          hlog_qtr.trans (Real.log_le_log (by linarith only [h4_le]) hbig)
        have hsm : s / 2 ≤ Real.sqrt (Real.log (m : ℝ)) := by
          have h1 : Real.sqrt (Real.log (X : ℝ) / 4) = s / 2 := by
            rw [Real.sqrt_div (Real.log_natCast_nonneg X), show Real.sqrt 4 = 2 by norm_num]
          rw [← h1]
          exact Real.sqrt_le_sqrt hlogm
        have hqm : (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (m : ℝ))) := by
          refine hq_le.trans (Real.exp_le_exp.mpr ?_)
          have hs0 : 0 ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_nonneg _
          dsimp [c_pnt, s] at hsm ⊢
          nlinarith only [hc₁, hsm, hs0]
        have hap := hAP m hm_N1 q hqm r hrcop
        calc ‖A m‖ ≤ 2 * (m : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (m : ℝ))) := hap
          _ ≤ 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hmX) (by norm_num))
                (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
          _ ≤ 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s) := by
              linarith [Real.sqrt_nonneg (X : ℝ)]
      · push Not at hbig
        have hmlt : (m : ℝ) ≤ Real.sqrt (X : ℝ) := by linarith
        dsimp [A]
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖∑ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
            (primeLogWeight k : ℂ)‖ ≤ 2 * (m : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hsum_le :
              (∑ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
                ‖(primeLogWeight k : ℂ)‖) ≤ Chebyshev.theta (m : ℝ) := by
            have hpt : ∀ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)),
                ‖(primeLogWeight k : ℂ)‖ = primeLogWeight k := fun k _ => by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
                unfold primeLogWeight; split_ifs <;> [exact Real.log_natCast_nonneg k; exact le_rfl])]
            rw [Finset.sum_congr rfl hpt]
            calc
              (∑ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (k : ZMod q) = (r : ZMod q)), primeLogWeight k)
                ≤ ∑ k ∈ Finset.Icc 1 m, primeLogWeight k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
                    unfold primeLogWeight; split_ifs <;> [exact Real.log_natCast_nonneg k; exact le_rfl]
              _ = Chebyshev.theta (m : ℝ) := by
                  rw [Chebyshev.theta, Finset.sum_filter]
                  have hIoc : Finset.Ioc 0 ⌊(m : ℝ)⌋₊ = Finset.Icc 1 m := by
                    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_natCast]; omega
                  rw [hIoc]; rfl
          refine hsum_le.trans ((Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m)).trans ?_)
          have h4 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
          exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg m)
        have h2 : ‖(m : ℂ) / (q.totient : ℂ)‖ ≤ (m : ℝ) := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          exact div_le_self (Nat.cast_nonneg m) hφ1
        linarith [show (0 : ℝ) ≤ 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s) by positivity]
    let M_err := 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s)
    have hM_nonneg : 0 ≤ M_err := by dsimp [M_err]; positivity
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖A X * eC ((X : ℝ) * β)‖ ≤ M_err := by
      rw [norm_mul, eC_norm, mul_one]
      exact hA_bound X (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have ht2 : ‖∑ k ∈ Finset.Icc 1 (X - 1), A k * (eC ((k : ℝ) * β) - eC (((k + 1 : ℕ) : ℝ) * β))‖ ≤
        2 * Real.pi * (X : ℝ) * |β| * M_err := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Icc 1 (X - 1),
          ‖A k * (eC ((k : ℝ) * β) - eC (((k + 1 : ℕ) : ℝ) * β))‖ ≤
            M_err * (2 * Real.pi * |β|) := by
        intro k hk
        rw [norm_mul]
        have hkX : k ∈ Finset.Icc 1 X :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le X 1)⟩
        have hdiff_e : ‖eC ((k : ℝ) * β) - eC (((k + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
          refine (eC_sub_norm_le _ _).trans_eq ?_
          push_cast; rw [show (k : ℝ) * β - ((k : ℝ) + 1) * β = -β by ring, abs_neg]
        exact mul_le_mul (hA_bound k hkX) hdiff_e (norm_nonneg _) hM_nonneg
      calc
        (∑ k ∈ Finset.Icc 1 (X - 1), ‖A k * (eC ((k : ℝ) * β) - eC (((k + 1 : ℕ) : ℝ) * β))‖)
          ≤ ∑ _k ∈ Finset.Icc 1 (X - 1), M_err * (2 * Real.pi * |β|) := Finset.sum_le_sum hterm
        _ = ((X - 1 : ℕ) : ℝ) * (M_err * (2 * Real.pi * |β|)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (X : ℝ) * (M_err * (2 * Real.pi * |β|)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X 1) (by positivity)
        _ = 2 * Real.pi * (X : ℝ) * |β| * M_err := by ring
    calc ‖A X * eC ((X : ℝ) * β)‖ +
          ‖∑ k ∈ Finset.Icc 1 (X - 1), A k * (eC ((k : ℝ) * β) - eC (((k + 1 : ℕ) : ℝ) * β))‖
        ≤ M_err + 2 * Real.pi * (X : ℝ) * |β| * M_err := add_le_add ht1 ht2
      _ = (1 + 2 * Real.pi * (X : ℝ) * |β|) * M_err := by ring
  -- Combine everything: coprime sum + non-coprime sum + k=0 term!
  have hdiff_eq :
      (∑ k ∈ Finset.Icc 1 X, (primeLogWeight k : ℂ) * eC ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (1 + ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)) =
      (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)))) +
      (∑ r ∈ Rnon, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) := by
    rw [mul_add, mul_one, hS_cop_non, hmain_rew]
    have hsub :
        (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
          ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
              (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
            ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)))) =
        (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
        (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsub]; ring
  rw [hdiff_eq]
  have hk0_bound : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    have hμ1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one q
    have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    exact (div_le_one (by linarith)).mpr (hμ1.trans hφ1)
  have hcop_tot :
      ‖∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)))‖ ≤
        (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
          (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) := by
    refine (norm_sum_le _ _).trans ?_
    have hRcop_card : (Rcop.card : ℝ) ≤ (q : ℝ) := by
      have : Rcop.card ≤ (Finset.range q).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hXβ : (X : ℝ) * |β| ≤ Real.exp (c_pnt * s) := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      calc (X : ℝ) * |β| ≤ (X : ℝ) * (Real.exp (c_pnt * s) / ((q : ℝ) * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hβ_le hXpos.le
        _ = Real.exp (c_pnt * s) / (q : ℝ) := by field_simp [hXpos.ne']
        _ ≤ Real.exp (c_pnt * s) := div_le_self (Real.exp_pos _).le hq1R
    calc
      (∑ r ∈ Rcop, ‖eC (((a * r : ℕ) : ℝ) / (q : ℝ)) * _‖)
        ≤ ∑ _r ∈ Rcop, (1 + 2 * Real.pi * (X : ℝ) * |β|) *
            (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, eC_norm, one_mul]
          exact hcop_class r hr
      _ = (Rcop.card : ℝ) * ((1 + 2 * Real.pi * (X : ℝ) * |β|) *
            (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.exp (c_pnt * s)) * ((1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
            (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) := by
          have hpi_le : 2 * Real.pi * (X : ℝ) * |β| ≤ 2 * Real.pi * Real.exp (c_pnt * s) := by
            have := mul_le_mul_of_nonneg_left hXβ (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
            linarith
          refine mul_le_mul (hRcop_card.trans hq_le)
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity) (Real.exp_pos _).le
      _ = (1 + 2 * Real.pi * Real.exp (c_pnt * s)) *
            (Real.exp (c_pnt * s) * (4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) * Real.exp (-(c₁ / 2) * s))) := by
          ring
  have hnon_le : (q : ℝ) * (Real.log (X : ℝ) + 1) ≤ Real.exp (c_pnt * s) * (Real.log (X : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hq_le (by linarith [Real.log_natCast_nonneg X])
  have htri1 := norm_sub_le
    ((∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β)))) +
      (∑ r ∈ Rnon, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)))
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))
  have htri2 := norm_add_le
    (∑ r ∈ Rcop, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
            (primeLogWeight k : ℂ) * eC ((k : ℝ) * β)) -
          ((1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Icc 1 X, eC ((k : ℝ) * β))))
    (∑ r ∈ Rnon, eC (((a * r : ℕ) : ℝ) / (q : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.mod k q = r),
          (primeLogWeight k : ℂ) * eC ((k : ℝ) * β))
  linarith

end MajorArcPart
end

section
open Complex Filter Topology BigOperators Finset MeasureTheory

namespace CircleMethodPart

open scoped Classical

-- ============================================================================
-- 1. Core Definitions (matching statement.txt verbatim)
-- ============================================================================

noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def E (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

noncomputable def S (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * E ((k : ℝ) * t)

def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

noncomputable def low (n k : ℕ) : ℝ := if k ^ 3 ≤ n then w k else 0

noncomputable def high (n k : ℕ) : ℝ := w k - low n k

def L (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

noncomputable def K (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)

noncomputable def J (n : ℕ) (v : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator
    (fun u => (v u : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)) t).re

noncomputable def V (X : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (X + 1), E ((k : ℝ) * β)

noncomputable def arc (X P q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - (P : ℝ) / ((q : ℝ) * (X : ℝ)))
          ((a : ℝ) / (q : ℝ) + (P : ℝ) / ((q : ℝ) * (X : ℝ)))

def arcsP (X P : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (X : ℝ))}

noncomputable def lowArcs (X P : ℕ) : Set ℝ :=
  arc X P 1 0 ∪ arc X P 1 1 ∪ arc X P 2 1

def medPairs (P : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 P).biUnion fun q =>
    ((Finset.range q).filter (fun a => a.Coprime q)).image fun a => (q, a)

-- ============================================================================
-- 2. Elementary Properties of E, V, S, K, and Indicators
-- ============================================================================

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma E_int (m : ℤ) : E (m : ℝ) = 1 := by
  unfold E
  have heq : (↑(2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I m

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by simpa using E_int (m : ℤ)

lemma E_zero : E 0 = 1 := by simpa using E_int 0

lemma E_neg (x : ℝ) : E (-x) = (E x)⁻¹ := by
  unfold E; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma E_conj (x : ℝ) : starRingEnd ℂ (E x) = E (-x) := by
  unfold E
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma E_norm (x : ℝ) : ‖E x‖ = 1 := by
  unfold E; exact Complex.norm_exp_ofReal_mul_I _

lemma E_mul_pow (x : ℝ) (n : ℕ) : E ((n : ℝ) * x) = (E x) ^ n := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, E_add, ih, pow_succ]

lemma continuous_sum_finset {ι X_sp E_sp : Type*} [TopologicalSpace X_sp]
    [AddCommMonoid E_sp] [TopologicalSpace E_sp] [ContinuousAdd E_sp]
    (s : Finset ι) (f : ι → X_sp → E_sp) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_sum_finset {ι E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    (s : Finset ι) {f : ι → ℝ → E_sp} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegral_sum_finset {ι E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    [CompleteSpace E_sp] (s : Finset ι) {f : ι → ℝ → E_sp} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hfun, Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

lemma continuous_S (n : ℕ) (a : ℕ → ℝ) : Continuous (S n a) := by
  unfold S
  refine continuous_sum_finset _ _ fun k _ => ?_
  exact continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))

lemma continuous_V (X : ℕ) : Continuous (V X) := by
  unfold V
  refine continuous_sum_finset _ _ fun k _ => ?_
  exact continuous_E.comp (continuous_const.mul continuous_id)

lemma continuous_K (n : ℕ) : Continuous (K n) := by
  unfold K
  refine Continuous.div_const ?_ _
  refine continuous_sum_finset _ _ fun j _ => ?_
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma norm_E_sub_one_sq (x : ℝ) : ‖E x - 1‖ ^ 2 = 4 * Real.sin (Real.pi * x) ^ 2 := by
  unfold E
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    have hadd := Real.cos_add (Real.pi * x) (Real.pi * x)
    rw [show Real.pi * x + Real.pi * x = 2 * Real.pi * x by ring] at hadd
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    nlinarith only [hadd, hsc]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  nlinarith only [hcos, hsc]

lemma norm_E_sub_one (x : ℝ) : ‖E x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hsq : ‖E x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [norm_E_sub_one_sq]; ring_nf; rw [sq_abs]
  have h1 : 0 ≤ ‖E x - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  nlinarith only [hsq, h1, h2]

lemma E_sub_norm_le (x y : ℝ) : ‖E x - E y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : E x - E y = E y * (E (x - y) - 1) := by
    rw [mul_sub, mul_one, ← E_add, add_sub_cancel]
  rw [h1, norm_mul, E_norm, one_mul, norm_E_sub_one]
  have hsin := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

lemma norm_E_sub_one_ge_four_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖E x - 1‖ := by
  rw [norm_E_sub_one]
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hx' : x ≤ 1 / 2 := by rwa [abs_of_nonneg h] at hx
      nlinarith [Real.pi_pos]
    · rw [abs_of_neg h, show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg]
      have hneg : 0 ≤ -Real.sin (Real.pi * x) := by
        rw [← Real.sin_neg]
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        have hx' : -x ≤ 1 / 2 := by rwa [abs_of_neg h] at hx
        nlinarith [Real.pi_pos]
      rw [abs_of_nonpos (by linarith)]
  rw [hsin_eq]
  have hmul := Real.mul_le_sin (x := Real.pi * |x|) (by positivity) (by nlinarith [Real.pi_pos])
  have heq : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp [Real.pi_pos.ne']
  linarith

lemma integral_E_int_gen (a : ℝ) (m : ℤ) :
    (∫ t in a..(a + 1), E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [E_zero]
  · rw [ite_eq_right hm]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t => E ((m : ℝ) * t) / c
    have hderiv : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt F (E ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * ((m : ℝ) * u) : ℝ) : ℂ) * Complex.I) c t := by
        have hlin : (fun u : ℝ => ((2 * Real.pi * ((m : ℝ) * u) : ℝ) : ℂ) * Complex.I) =
            (fun u : ℝ => (u : ℂ) * c) := by
          ext u; dsimp [c]; push_cast; ring
        rw [hlin]
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
      have h2 : HasDerivAt (fun u : ℝ => E ((m : ℝ) * u)) (E ((m : ℝ) * t) * c) t := by
        unfold E; exact h1.cexp
      have h3 : HasDerivAt F ((E ((m : ℝ) * t) * c) / c) t := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable (fun t : ℝ => E ((m : ℝ) * t)) volume a (a + 1) :=
      (continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hper : E ((m : ℝ) * (a + 1)) = E ((m : ℝ) * a) := by
      rw [mul_add, mul_one, E_add, show ((m : ℝ) : ℝ) = (m : ℝ) from rfl]
      have h1 : E (m : ℝ) = 1 := E_int m
      rw [h1, mul_one]
    rw [hper, sub_self]

lemma integral_E_int (m : ℤ) :
    (∫ t in (0 : ℝ)..(1 : ℝ), E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  simpa using integral_E_int_gen 0 m

lemma integral_E_int_symm (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  have h := integral_E_int_gen (-1 / 2) m
  rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h

lemma measurableSet_arcsP (X P : ℕ) : MeasurableSet (arcsP X P) := by
  have heq : arcsP X P =
      ⋃ q ∈ Finset.Icc 1 P, ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        arc X P q a := by
    ext t
    simp only [arcsP, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range, arc, Set.mem_Icc, abs_sub_le_iff]
    constructor
    · rintro ⟨q, a, hq1, hqP, haq, hcop, h1, h2⟩
      exact ⟨q, ⟨hq1, hqP⟩, a, ⟨by omega, hcop⟩, by linarith, by linarith⟩
    · rintro ⟨q, ⟨hq1, hqP⟩, a, ⟨halt, hcop⟩, h1, h2⟩
      exact ⟨q, a, hq1, hqP, by omega, hcop, by linarith, by linarith⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun q _ => Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

lemma measurableSet_arcs (n : ℕ) : MeasurableSet (arcs n) := by
  have : arcs n = arcsP n (Q n) := rfl
  rw [this]; exact measurableSet_arcsP n (Q n)

lemma measurableSet_lowArcs (X P : ℕ) : MeasurableSet (lowArcs X P) :=
  (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc

lemma intervalIntegrable_indicator_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Continuous f) {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ) :
    IntervalIntegrable (s.indicator f) volume a b := by
  rw [intervalIntegrable_iff]
  exact (hf.integrableOn_uIoc).indicator hs

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w; split_ifs with hp
  · exact Real.log_natCast_nonneg k
  · exact le_rfl

lemma low_nonneg (n k : ℕ) : 0 ≤ low n k := by
  unfold low; split_ifs; exact w_nonneg k; exact le_rfl

lemma high_nonneg (n k : ℕ) : 0 ≤ high n k := by
  unfold high low; split_ifs
  · linarith
  · linarith [w_nonneg k]

lemma high_le_w (n k : ℕ) : high n k ≤ w k := by
  unfold high; linarith [low_nonneg n k]

lemma w_le_log {k n : ℕ} (hk : k ≤ n) : w k ≤ Real.log (n : ℝ) := by
  unfold w; split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_natCast_nonneg n

lemma sum_w_eq_theta (n : ℕ) : (∑ k ∈ Finset.range (n + 1), w k) = Chebyshev.theta (n : ℝ) := by
  rw [Chebyshev.theta, Finset.sum_filter]
  have h1 : Finset.range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [h1, Finset.sum_insert (by simp), Nat.floor_natCast]
  simp [w, Nat.not_prime_zero]

lemma norm_S_le (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ‖S n a t‖ ≤ ∑ k ∈ Finset.range (n + 1), |a k| := by
  unfold S
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_S_w_le (X : ℕ) (t : ℝ) : ‖S X w t‖ ≤ 2 * (X : ℝ) := by
  refine (norm_S_le X w t).trans ?_
  have habs : (∑ k ∈ Finset.range (X + 1), |w k|) = ∑ k ∈ Finset.range (X + 1), w k :=
    Finset.sum_congr rfl fun k _ => abs_of_nonneg (w_nonneg k)
  rw [habs, sum_w_eq_theta]
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)).trans ?_
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg X)

lemma norm_S_high_le (n : ℕ) (t : ℝ) : ‖S n (high n) t‖ ≤ 2 * (n : ℝ) := by
  refine (norm_S_le n (high n) t).trans ?_
  have hle : (∑ k ∈ Finset.range (n + 1), |high n k|) ≤ ∑ k ∈ Finset.range (n + 1), w k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_of_nonneg (high_nonneg n k)]
    exact high_le_w n k
  refine hle.trans ?_
  rw [sum_w_eq_theta]
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)).trans ?_
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)

lemma parseval_S_gen (a_int : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∫ t in a_int..(a_int + 1), ‖S n f t‖ ^ 2) = ∑ k ∈ Finset.range (n + 1), (f k) ^ 2 := by
  have hpt : ∀ t : ℝ, ((‖S n f t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((f j * f k : ℝ) : ℂ) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    have hmul : ((‖S n f t‖ ^ 2 : ℝ) : ℂ) = S n f t * starRingEnd ℂ (S n f t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    unfold S
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, E_conj]
    have hE : E ((j : ℝ) * t) * E (-((k : ℝ) * t)) = E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
      rw [← E_add]; congr 1; push_cast; ring
    calc ((f j : ℂ) * E ((j : ℝ) * t)) * ((f k : ℂ) * E (-((k : ℝ) * t)))
        = ((f j * f k : ℝ) : ℂ) * (E ((j : ℝ) * t) * E (-((k : ℝ) * t))) := by push_cast; ring
      _ = _ := by rw [hE]
  have hC : (∫ t in a_int..(a_int + 1), ((‖S n f t‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ k ∈ Finset.range (n + 1), (f k) ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]
    rw [intervalIntegral_sum_finset]
    · have hinner : ∀ j ∈ Finset.range (n + 1),
          (∫ t in a_int..(a_int + 1), ∑ k ∈ Finset.range (n + 1),
            ((f j * f k : ℝ) : ℂ) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
          ((f j ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [intervalIntegral_sum_finset]
        · have hterm : ∀ k ∈ Finset.range (n + 1),
              (∫ t in a_int..(a_int + 1),
                ((f j * f k : ℝ) : ℂ) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
              if k = j then ((f j ^ 2 : ℝ) : ℂ) else 0 := by
            intro k _
            rw [intervalIntegral.integral_const_mul, integral_E_int_gen a_int ((j : ℤ) - (k : ℤ))]
            by_cases hkj : k = j
            · subst hkj
              rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, mul_one]; push_cast; ring
            · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
              rw [ite_eq_right hne, ite_eq_right hkj, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ j, ite_eq_left hj]
        · intro k _
          exact (continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner]
      push_cast; rfl
    · intro j _
      exact (continuous_sum_finset _ _ fun k _ =>
        continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hre := congrArg Complex.re hC
  rw [intervalIntegral.integral_ofReal] at hre
  simpa only [Complex.ofReal_re] using hre

lemma parseval_S (n : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n f t‖ ^ 2) = ∑ k ∈ Finset.range (n + 1), (f k) ^ 2 := by
  simpa using parseval_S_gen 0 n f

lemma parseval_V_symm (X : ℕ) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖V X β‖ ^ 2) = (X : ℝ) + 1 := by
  have hV : ∀ β : ℝ, V X β = S X (fun _ => 1) β := by
    intro β; unfold V S; refine Finset.sum_congr rfl fun k _ => by simp
  simp_rw [hV]
  have h := parseval_S_gen (-1 / 2) X (fun _ => 1)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
  rw [h]; simp [Nat.cast_add]

lemma integral_norm_sq_S_w (X : ℕ) :
    (∫ t in (0 : ℝ)..(1 : ℝ), ‖S X w t‖ ^ 2) ≤ 2 * (X : ℝ) * Real.log (X : ℝ) := by
  rw [parseval_S]
  have hterm : ∀ k ∈ Finset.range (X + 1), (w k) ^ 2 ≤ w k * Real.log (X : ℝ) := by
    intro k hk
    have hkle : k ≤ X := by have := Finset.mem_range.mp hk; omega
    have h1 := w_le_log hkle
    have h0 := w_nonneg k
    rw [sq]
    exact mul_le_mul_of_nonneg_left h1 h0
  calc (∑ k ∈ Finset.range (X + 1), (w k) ^ 2)
      ≤ ∑ k ∈ Finset.range (X + 1), w k * Real.log (X : ℝ) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (X + 1), w k) * Real.log (X : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = Chebyshev.theta (X : ℝ) * Real.log (X : ℝ) := by rw [sum_w_eq_theta]
    _ ≤ (2 * (X : ℝ)) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg X)
        refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)).trans ?_
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg X)
    _ = 2 * (X : ℝ) * Real.log (X : ℝ) := by ring

lemma integral_norm_sq_S_high (n : ℕ) :
    (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n (high n) t‖ ^ 2) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
  rw [parseval_S]
  have hle : (∑ k ∈ Finset.range (n + 1), (high n k) ^ 2) ≤ ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact pow_le_pow_left₀ (high_nonneg n k) (high_le_w n k) 2
  refine hle.trans ?_
  rw [← parseval_S]
  exact integral_norm_sq_S_w n

lemma integral_norm_sq_S_diff {X n H : ℕ} (hX4 : 4 ≤ X) (hXn : X ≤ n) (hnH : n ≤ X + H)
    (hn2X : n ≤ 2 * X) (hsqrtH : 2 * Real.sqrt (X : ℝ) ≤ (H : ℝ)) :
    (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n (high n) t - S X w t‖ ^ 2) ≤
      2 * (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  let b : ℕ → ℝ := fun k => high n k - (if k ≤ X then w k else 0)
  have hdiff : ∀ t : ℝ, S n (high n) t - S X w t = S n b t := by
    intro t
    unfold S
    have hSX : (∑ k ∈ Finset.range (X + 1), (w k : ℂ) * E ((k : ℝ) * t)) =
        ∑ k ∈ Finset.range (n + 1), ((if k ≤ X then w k else 0 : ℝ) : ℂ) * E ((k : ℝ) * t) := by
      have hsub : Finset.range (X + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkX : k ≤ X := by have := Finset.mem_range.mp hk; omega
        simp [hkX]
      · intro k _ hnot
        have hgt : ¬ k ≤ X := by intro hle; exact hnot (Finset.mem_range.mpr (by omega))
        simp [hgt]
    rw [hSX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [b]; push_cast; ring
  simp_rw [hdiff]
  rw [parseval_S]
  -- Split range (n + 1) into k ≤ X and X < k ≤ n.
  have hpart : Finset.range (n + 1) = Finset.range (X + 1) ∪ Finset.Icc (X + 1) n := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (X + 1)) (Finset.Icc (X + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hlog_pos : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg; exact_mod_cast (show 1 ≤ 2 * X by omega)
  have hlog_n : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    exact_mod_cast hn2X
  -- Part 1: k ≤ X -> b k = -low n k, supported on k^3 ≤ n (hence k ≤ ⌊√X⌋₊!).
  have hpart1 : (∑ k ∈ Finset.range (X + 1), (b k) ^ 2) ≤
      2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    let S1 := (Finset.range (X + 1)).filter (fun k => k ^ 3 ≤ n)
    have hsub1 : (∑ k ∈ Finset.range (X + 1), (b k) ^ 2) = ∑ k ∈ S1, (b k) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      have hkX : k ≤ X := by have := Finset.mem_range.mp hk; omega
      have hgt : ¬ k ^ 3 ≤ n := fun hle => hnot (Finset.mem_filter.mpr ⟨hk, hle⟩)
      dsimp [b, high, low]
      rw [ite_eq_left hkX, ite_eq_right hgt]; ring
    rw [hsub1]
    have hS1_sub : S1 ⊆ Finset.range (Nat.floor (Real.sqrt (X : ℝ)) + 1) := by
      intro k hk
      obtain ⟨_, hk3⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range]
      have hkle : (k : ℝ) ≤ Real.sqrt (X : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hX4
        have hsq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
        have hk3_gt : (2 * X : ℝ) < (k : ℝ) ^ 3 := by
          have h1 : Real.sqrt (X : ℝ) ^ 3 < (k : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
          have h2 : (2 * X : ℝ) ≤ Real.sqrt (X : ℝ) ^ 3 := by
            have : Real.sqrt (X : ℝ) ^ 3 = Real.sqrt (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) := by ring
            rw [this, hsq]; nlinarith
          linarith
        have hk3R : ((k : ℝ) ^ 3) ≤ (2 * X : ℝ) := by
          exact_mod_cast (hk3.trans hn2X)
        linarith
      have hfl : k ≤ Nat.floor (Real.sqrt (X : ℝ)) := Nat.le_floor hkle
      omega
    have hcard1 : (S1.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have hc : S1.card ≤ Nat.floor (Real.sqrt (X : ℝ)) + 1 := by
        simpa using Finset.card_le_card hS1_sub
      have hfl : (Nat.floor (Real.sqrt (X : ℝ)) : ℝ) ≤ Real.sqrt (X : ℝ) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg X)]; exact_mod_cast (show 1 ≤ X by omega)
      have hcR : (S1.card : ℝ) ≤ (Nat.floor (Real.sqrt (X : ℝ)) : ℝ) + 1 := by exact_mod_cast hc
      linarith
    have hterm1 : ∀ k ∈ S1, (b k) ^ 2 ≤ (Real.log (2 * (X : ℝ))) ^ 2 := by
      intro k hk
      obtain ⟨hkr, hk3⟩ := Finset.mem_filter.mp hk
      have hkX : k ≤ X := by have := Finset.mem_range.mp hkr; omega
      have hbk : b k = -w k := by dsimp [b, high, low]; rw [ite_eq_left hkX, ite_eq_left hk3]; ring
      rw [hbk, neg_sq]
      exact pow_le_pow_left₀ (w_nonneg k) ((w_le_log (hkX.trans hXn)).trans hlog_n) 2
    calc (∑ k ∈ S1, (b k) ^ 2)
        ≤ ∑ _k ∈ S1, (Real.log (2 * (X : ℝ))) ^ 2 := Finset.sum_le_sum hterm1
      _ = (S1.card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt (X : ℝ)) * (Real.log (2 * (X : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard1 (sq_nonneg _)
  -- Part 2: X + 1 ≤ k ≤ n -> b k = high n k ≤ w k ≤ log(2X), card ≤ H.
  have hpart2 : (∑ k ∈ Finset.Icc (X + 1) n, (b k) ^ 2) ≤
      (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    have hcard2 : ((Finset.Icc (X + 1) n).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n + 1 - (X + 1) ≤ H by omega)
    have hterm2 : ∀ k ∈ Finset.Icc (X + 1) n, (b k) ^ 2 ≤ (Real.log (2 * (X : ℝ))) ^ 2 := by
      intro k hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
      have hgt : ¬ k ≤ X := by omega
      have hbk : b k = high n k := by dsimp [b]; rw [ite_eq_right hgt, sub_zero]
      rw [hbk]
      exact pow_le_pow_left₀ (high_nonneg n k) ((high_le_w n k).trans ((w_le_log hkhi).trans hlog_n)) 2
    calc (∑ k ∈ Finset.Icc (X + 1) n, (b k) ^ 2)
        ≤ ∑ _k ∈ Finset.Icc (X + 1) n, (Real.log (2 * (X : ℝ))) ^ 2 := Finset.sum_le_sum hterm2
      _ = ((Finset.Icc (X + 1) n).card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard2 (sq_nonneg _)
  have h1' : 2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤
      (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 :=
    mul_le_mul_of_nonneg_right hsqrtH (sq_nonneg _)
  linarith

lemma abs_K_le_one (n : ℕ) (t : ℝ) : |K n t| ≤ 1 := by
  unfold K
  have hLpos : (0 : ℝ) < (L n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  rw [abs_div, abs_of_pos hLpos, div_le_one hLpos]
  calc |∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)|
      ≤ ∑ j ∈ Finset.range (L n), |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (L n), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = (L n : ℝ) := by simp

lemma one_sub_K_nonneg (n : ℕ) (t : ℝ) : 0 ≤ 1 - K n t := by
  linarith [(abs_le.mp (abs_K_le_one n t)).2]

lemma abs_one_sub_K_le_two (n : ℕ) (t : ℝ) : |1 - K n t| ≤ 2 := by
  have h := abs_le.mp (abs_K_le_one n t)
  rw [abs_le]; constructor <;> linarith

lemma K_zero (n : ℕ) : K n 0 = 1 := by
  unfold K
  have hLpos : (L n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)).ne'
  simp [hLpos]

lemma K_one (n : ℕ) : K n 1 = 1 := by
  unfold K
  have hLpos : (L n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)).ne'
  have hterm : ∀ j ∈ Finset.range (L n),
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * 1) = 1 := by
    intro j _
    have hre : Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * 1) =
        (E (((2 ^ (j + 1) : ℕ) : ℝ))).re := by
      unfold E; rw [Complex.exp_ofReal_mul_I_re]; congr 1; push_cast; ring
    rw [hre, E_nat, Complex.one_re]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    div_self hLpos]

lemma K_half (n : ℕ) : K n (1 / 2) = 1 := by
  unfold K
  have hLpos : (L n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)).ne'
  have hterm : ∀ j ∈ Finset.range (L n),
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * (1 / 2)) = 1 := by
    intro j _
    have hre : Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * (1 / 2)) =
        (E (((2 ^ j : ℕ) : ℝ))).re := by
      unfold E; rw [Complex.exp_ofReal_mul_I_re]; congr 1; push_cast; rw [pow_succ]; ring
    rw [hre, E_nat, Complex.one_re]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    div_self hLpos]

lemma K_lipschitz (n : ℕ) (x y : ℝ) :
    |K n x - K n y| ≤ 2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y| := by
  unfold K
  have hLpos : (0 : ℝ) < (L n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  rw [← sub_div, abs_div, abs_of_pos hLpos, ← Finset.sum_sub_distrib]
  have hsum : |∑ j ∈ Finset.range (L n),
      (Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x) -
       Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * y))| ≤
      (L n : ℝ) * (2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (L n),
        |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x) -
         Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * y)| ≤
        2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y| := by
      intro j hj
      have hjle : j + 1 ≤ L n := by have := Finset.mem_range.mp hj; omega
      have hre : Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x) -
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * y) =
          (E ((2 : ℝ) ^ (j + 1) * x) - E ((2 : ℝ) ^ (j + 1) * y)).re := by
        unfold E
        rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
        congr 2 <;> ring
      rw [hre]
      calc |(E ((2 : ℝ) ^ (j + 1) * x) - E ((2 : ℝ) ^ (j + 1) * y)).re|
          ≤ ‖E ((2 : ℝ) ^ (j + 1) * x) - E ((2 : ℝ) ^ (j + 1) * y)‖ := Complex.abs_re_le_norm _
        _ ≤ 2 * Real.pi * |(2 : ℝ) ^ (j + 1) * x - (2 : ℝ) ^ (j + 1) * y| := E_sub_norm_le _ _
        _ = 2 * Real.pi * (2 : ℝ) ^ (j + 1) * |x - y| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))]
            ring
        _ ≤ 2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y| := by
            have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (L n) :=
              pow_le_pow_right₀ (by norm_num) hjle
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (abs_nonneg _)
    calc (∑ j ∈ Finset.range (L n), |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x) -
            Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * y)|)
        ≤ ∑ _j ∈ Finset.range (L n), (2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y|) :=
          Finset.sum_le_sum hterm
      _ = (L n : ℝ) * (2 * Real.pi * (2 : ℝ) ^ (L n) * |x - y|) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_le_iff₀ hLpos]
  linarith

-- ============================================================================
-- 3. Section 4a: Freezing J n (1 - K n) on [X, X + H] to X
-- ============================================================================

lemma params_const_on_block {k n H : ℕ} (hk : 4 ≤ k)
    (hnlo : 2 ^ k ≤ n) (hnhi : n ≤ 2 ^ k + H) (hH : H + 2 < 2 ^ k) :
    Q n = Q (2 ^ k) ∧ L n = L (2 ^ k) ∧ K n = K (2 ^ k) ∧ arcs n ⊆ arcs (2 ^ k) := by
  let X := 2 ^ k
  have hlog_X : Nat.log 2 X = k := Nat.log_pow (by norm_num) k
  have hlog_X2 : Nat.log 2 (X + 2) = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    have h2 : 2 < 2 ^ k := by
      calc 2 < 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    refine ⟨by omega, ?_⟩
    rw [pow_succ]; dsimp [X]; omega
  have hlog_n : Nat.log 2 n = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    refine ⟨hnlo, ?_⟩
    rw [pow_succ]; omega
  have hlog_n2 : Nat.log 2 (n + 2) = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    refine ⟨by omega, ?_⟩
    rw [pow_succ]; omega
  have hQ : Q n = Q X := by unfold Q; rw [hlog_n2, hlog_X2]
  have hL : L n = L X := by unfold L; rw [hlog_n, hlog_X]
  have hK : K n = K X := by ext t; unfold K; rw [hL]
  have harcs : arcs n ⊆ arcs X := by
    intro t ht
    obtain ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩ := ht
    rw [hQ] at hqQ hdist
    refine ⟨q, a, hq1, hqQ, haq, hcop, hdist.trans ?_⟩
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnlo) (Nat.cast_nonneg q)
  exact ⟨hQ, hL, hK, harcs⟩

lemma integral_indicator_Icc_le (c r₁ r₂ : ℝ) (_h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    (∫ t in (0 : ℝ)..(1 : ℝ),
      (Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁)).indicator (fun _ => (1 : ℝ)) t) ≤
      2 * (r₂ - r₁) := by
  let A := Set.Icc (c - r₂) (c - r₁)
  let B := Set.Icc (c + r₁) (c + r₂)
  have hsub : Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁) ⊆ A ∪ B := by
    intro t ⟨⟨hlo, hhi⟩, hnot⟩
    rw [Set.mem_Icc] at hnot
    push Not at hnot
    by_cases ht : t < c - r₁
    · exact Or.inl ⟨hlo, ht.le⟩
    · push Not at ht
      exact Or.inr ⟨(hnot ht).le, hhi⟩
  have hle_pt : ∀ t : ℝ,
      (Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁)).indicator (fun _ => (1 : ℝ)) t ≤
      A.indicator (fun _ => (1 : ℝ)) t + B.indicator (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases hmem : t ∈ Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁)
    · rw [Set.indicator_of_mem hmem]
      rcases hsub hmem with hA | hB
      · rw [Set.indicator_of_mem hA]
        linarith [Set.indicator_apply_nonneg (s := B) (f := fun _ => (1 : ℝ)) (a := t) (fun _ => zero_le_one)]
      · rw [Set.indicator_of_mem hB]
        linarith [Set.indicator_apply_nonneg (s := A) (f := fun _ => (1 : ℝ)) (a := t) (fun _ => zero_le_one)]
    · rw [Set.indicator_of_notMem hmem]
      exact add_nonneg (Set.indicator_apply_nonneg (fun _ => zero_le_one))
        (Set.indicator_apply_nonneg (fun _ => zero_le_one))
  have hbound_Icc : ∀ u v : ℝ, u ≤ v →
      (∫ t in (0 : ℝ)..(1 : ℝ), (Set.Icc u v).indicator (fun _ => (1 : ℝ)) t) ≤ v - u := by
    intro u v huv
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, (Set.Icc u v).indicator (fun _ => (1 : ℝ)) t) ≤
        ∫ t in Set.Icc u v, (1 : ℝ) := by
      have hint_uv : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc u v) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      have hmono := MeasureTheory.setIntegral_mono_set
        (f := (Set.Icc u v).indicator (fun _ => (1 : ℝ)))
        (s := Set.Ioc (0 : ℝ) 1) (t := Set.univ)
        ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hint_uv).integrableOn
        (Filter.Eventually.of_forall fun _ => Set.indicator_apply_nonneg (fun _ => zero_le_one))
        (Filter.Eventually.of_forall fun _ _ => Set.mem_univ _)
      simpa only [MeasureTheory.setIntegral_univ] using hmono
    refine h1.trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le huv]
  have hint_diff : IntervalIntegrable
      ((Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁)).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont continuous_const (measurableSet_Icc.diff measurableSet_Icc) 0 1
  have hintA : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont continuous_const measurableSet_Icc 0 1
  have hintB : IntervalIntegrable (B.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont continuous_const measurableSet_Icc 0 1
  calc (∫ t in (0 : ℝ)..(1 : ℝ),
        (Set.Icc (c - r₂) (c + r₂) \ Set.Icc (c - r₁) (c + r₁)).indicator (fun _ => (1 : ℝ)) t)
      ≤ ∫ t in (0 : ℝ)..(1 : ℝ),
        (A.indicator (fun _ => (1 : ℝ)) t + B.indicator (fun _ => (1 : ℝ)) t) :=
        intervalIntegral.integral_mono_on zero_le_one hint_diff (hintA.add hintB) fun t _ => hle_pt t
    _ = (∫ t in (0 : ℝ)..(1 : ℝ), A.indicator (fun _ => (1 : ℝ)) t) +
        (∫ t in (0 : ℝ)..(1 : ℝ), B.indicator (fun _ => (1 : ℝ)) t) :=
        intervalIntegral.integral_add hintA hintB
    _ ≤ ((c - r₁) - (c - r₂)) + ((c + r₂) - (c + r₁)) :=
        (add_le_add (hbound_Icc _ _ (by linarith)) (hbound_Icc _ _ (by linarith)))
    _ = 2 * (r₂ - r₁) := by ring

set_option maxHeartbeats 400000 in
lemma arcs_diff_measure_le {X n H : ℕ} (hX1 : 1 ≤ X) (hXn : X ≤ n) (hnH : n ≤ X + H)
    (hQ : Q n = Q X) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t) ≤
      4 * ((Q X : ℝ) ^ 2 * (H : ℝ) / (X : ℝ) ^ 2) := by
  let S_idx := (Finset.Icc 1 (Q X)).biUnion fun q =>
    (Finset.range (q + 1)).image fun a => (q, a)
  let piece : ℕ × ℕ → Set ℝ := fun p =>
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)))
            ((p.2 : ℝ) / (p.1 : ℝ) + (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))) \
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - (Q X : ℝ) / ((p.1 : ℝ) * (n : ℝ)))
            ((p.2 : ℝ) / (p.1 : ℝ) + (Q X : ℝ) / ((p.1 : ℝ) * (n : ℝ)))
  have hsub : arcs X \ arcs n ⊆ ⋃ p ∈ S_idx, piece p := by
    intro t ⟨htX, htn⟩
    obtain ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩ := htX
    rw [Set.mem_iUnion₂]
    refine ⟨(q, a), ?_, ?_, ?_⟩
    · simp only [S_idx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨q, ⟨hq1, hqQ⟩, a, by omega, rfl⟩
    · rw [Set.mem_Icc]; have := abs_sub_le_iff.mp hdist; constructor <;> linarith
    · intro hmem
      apply htn
      refine ⟨q, a, hq1, hQ ▸ hqQ, haq, hcop, ?_⟩
      rw [hQ, abs_sub_le_iff]
      rw [Set.mem_Icc] at hmem
      constructor <;> linarith
  have hpt : ∀ t : ℝ, (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t ≤
      ∑ p ∈ S_idx, (piece p).indicator (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases hmem : t ∈ arcs X \ arcs n
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨p, hp, htp⟩ := Set.mem_iUnion₂.mp (hsub hmem)
      have hsingle := Finset.single_le_sum
        (f := fun p => (piece p).indicator (fun _ => (1 : ℝ)) t)
        (fun p _ => Set.indicator_apply_nonneg (fun _ => zero_le_one)) hp
      rwa [Set.indicator_of_mem htp] at hsingle
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun p _ => Set.indicator_apply_nonneg (fun _ => zero_le_one)
  have hint_lhs : IntervalIntegrable ((arcs X \ arcs n).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont continuous_const
      ((measurableSet_arcs X).diff (measurableSet_arcs n)) 0 1
  have hint_piece : ∀ p ∈ S_idx,
      IntervalIntegrable ((piece p).indicator (fun _ => (1 : ℝ))) volume 0 1 := fun p _ =>
    intervalIntegrable_indicator_cont continuous_const
      (measurableSet_Icc.diff measurableSet_Icc) 0 1
  have hint_rhs : IntervalIntegrable
      (fun t => ∑ p ∈ S_idx, (piece p).indicator (fun _ => (1 : ℝ)) t) volume 0 1 :=
    intervalIntegrable_sum_finset S_idx hint_piece
  have hstep1 :
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t) ≤
      ∑ p ∈ S_idx, ∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t := by
    calc (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t)
        ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ∑ p ∈ S_idx, (piece p).indicator (fun _ => (1 : ℝ)) t :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t _ => hpt t
      _ = ∑ p ∈ S_idx, ∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t :=
          intervalIntegral_sum_finset S_idx hint_piece
  refine hstep1.trans ?_
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (Q X)) : Set ℕ)
      (fun q => (Finset.range (q + 1)).image fun a => (q, a)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Prod.fst h2).symm
  rw [Finset.sum_biUnion hS_disj]
  have hq_bound : ∀ q ∈ Finset.Icc 1 (Q X),
      (∑ p ∈ (Finset.range (q + 1)).image (fun a => (q, a)),
          ∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t) ≤
        4 * ((Q X : ℝ) * (H : ℝ) / (X : ℝ) ^ 2) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hrle : (Q X : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ (Q X : ℝ) / ((q : ℝ) * (X : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hXn) hqpos.le)
    have hdiff_r : (Q X : ℝ) / ((q : ℝ) * (X : ℝ)) - (Q X : ℝ) / ((q : ℝ) * (n : ℝ)) ≤
        (Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2) := by
      have heq : (Q X : ℝ) / ((q : ℝ) * (X : ℝ)) - (Q X : ℝ) / ((q : ℝ) * (n : ℝ)) =
          (Q X : ℝ) * ((n : ℝ) - (X : ℝ)) / ((q : ℝ) * (X : ℝ) * (n : ℝ)) := by
        field_simp [hqpos.ne', hXpos.ne', hnpos.ne']
      rw [heq]
      have hnX : (n : ℝ) - (X : ℝ) ≤ (H : ℝ) := by
        have : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hnH
        linarith
      have hnum : (Q X : ℝ) * ((n : ℝ) - (X : ℝ)) ≤ (Q X : ℝ) * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hnX (Nat.cast_nonneg _)
      have hden : (q : ℝ) * (X : ℝ) ^ 2 ≤ (q : ℝ) * (X : ℝ) * (n : ℝ) := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hXn) (by positivity)
      calc (Q X : ℝ) * ((n : ℝ) - (X : ℝ)) / ((q : ℝ) * (X : ℝ) * (n : ℝ))
          ≤ (Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) * (n : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hcard : (((Finset.range (q + 1)).image (fun a => (q, a))).card : ℝ) ≤ 2 * (q : ℝ) := by
      have h1 : ((Finset.range (q + 1)).image (fun a => (q, a))).card ≤ q + 1 :=
        (Finset.card_image_le).trans (by simp)
      have h1R : (((Finset.range (q + 1)).image (fun a => (q, a))).card : ℝ) ≤ (q : ℝ) + 1 := by
        exact_mod_cast h1
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith
    have hterm : ∀ p ∈ (Finset.range (q + 1)).image (fun a => (q, a)),
        (∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t) ≤
          2 * ((Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      exact (integral_indicator_Icc_le _ _ _ (by positivity) hrle).trans (by linarith)
    calc (∑ p ∈ (Finset.range (q + 1)).image (fun a => (q, a)),
            ∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t)
        ≤ ∑ _p ∈ (Finset.range (q + 1)).image (fun a => (q, a)),
            2 * ((Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (((Finset.range (q + 1)).image (fun a => (q, a))).card : ℝ) *
            (2 * ((Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (q : ℝ)) * (2 * ((Q X : ℝ) * (H : ℝ) / ((q : ℝ) * (X : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * ((Q X : ℝ) * (H : ℝ) / (X : ℝ) ^ 2) := by
          field_simp [hqpos.ne', hXpos.ne']; ring
  calc (∑ q ∈ Finset.Icc 1 (Q X), ∑ p ∈ (Finset.range (q + 1)).image (fun a => (q, a)),
          ∫ t in (0 : ℝ)..(1 : ℝ), (piece p).indicator (fun _ => (1 : ℝ)) t)
      ≤ ∑ _q ∈ Finset.Icc 1 (Q X), 4 * ((Q X : ℝ) * (H : ℝ) / (X : ℝ) ^ 2) :=
        Finset.sum_le_sum hq_bound
    _ = ((Q X : ℝ)) * (4 * ((Q X : ℝ) * (H : ℝ) / (X : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 4 * ((Q X : ℝ) ^ 2 * (H : ℝ) / (X : ℝ) ^ 2) := by ring

set_option maxHeartbeats 400000 in
theorem J_freeze_bound {k n H : ℕ} {c_am : ℝ} (hc_am : 0 < c_am)
    (hk : 4 ≤ k) (hnlo : 2 ^ k ≤ n) (hnhi : n ≤ 2 ^ k + H) (hH : H + 2 < 2 ^ k)
    (hsqrtH : 2 * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ (H : ℝ)) :
    let X := 2 ^ k
    |J n (fun t => 1 - K n t) -
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator
        (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t).re| ≤
      32 * (Q X : ℝ) ^ 2 * (H : ℝ) +
      4 * c_am * (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 +
      (8 / c_am) * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
  intro X
  obtain ⟨hQ, _, hK, harcs⟩ := params_const_on_block hk hnlo hnhi hH
  have hX4 : 4 ≤ X := by
    calc 4 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hn2X : n ≤ 2 * X := by dsimp [X]; omega
  unfold J
  rw [hK]
  let g_n : ℝ → ℂ := fun u =>
    ((1 - K X u : ℝ) : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)
  let g_X : ℝ → ℂ := fun u =>
    ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)
  have hcont_n : Continuous g_n := by
    dsimp [g_n]
    have h1 : Continuous (fun u : ℝ => ((1 - K X u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))
    have h2 : Continuous (S n (high n)) := continuous_S n (high n)
    have h3 : Continuous (fun u : ℝ => E (-(n : ℝ) * u)) :=
      continuous_E.comp (continuous_const.mul continuous_id)
    exact ((h1.mul h2).mul h2).mul h3
  have hcont_X : Continuous g_X := by
    dsimp [g_X]
    have h1 : Continuous (fun u : ℝ => ((1 - K X u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))
    have h2 : Continuous (S X w) := continuous_S X w
    have h3 : Continuous (fun u : ℝ => E (-(n : ℝ) * u)) :=
      continuous_E.comp (continuous_const.mul continuous_id)
    exact ((h1.mul h2).mul h2).mul h3
  have hint1 : IntervalIntegrable ((arcs n)ᶜ.indicator g_n) volume 0 1 :=
    intervalIntegrable_indicator_cont hcont_n (measurableSet_arcs n).compl 0 1
  have hint2 : IntervalIntegrable ((arcs n)ᶜ.indicator g_X) volume 0 1 :=
    intervalIntegrable_indicator_cont hcont_X (measurableSet_arcs n).compl 0 1
  have hint3 : IntervalIntegrable ((arcs X)ᶜ.indicator g_X) volume 0 1 :=
    intervalIntegrable_indicator_cont hcont_X (measurableSet_arcs X).compl 0 1
  -- Step 1: |Re(I₁) - Re(I₃)| ≤ ‖I₁ - I₂‖ + ‖I₂ - I₃‖.
  have htri :
      |(∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_n t).re -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g_X t).re| ≤
      ‖(∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_n t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t)‖ +
      ‖(∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g_X t)‖ := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h := norm_add_le
      ((∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_n t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t))
      ((∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g_X t))
    rwa [sub_add_sub_cancel] at h
  -- Step 2: Bound ‖I₂ - I₃‖ via arcs_diff_measure_le!
  have hpart_arcs :
      ‖(∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g_X t)‖ ≤
        32 * (Q X : ℝ) ^ 2 * (H : ℝ) := by
    rw [← intervalIntegral.integral_sub hint2 hint3]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hpt : ∀ t : ℝ, ‖(arcs n)ᶜ.indicator g_X t - (arcs X)ᶜ.indicator g_X t‖ ≤
        (8 * (X : ℝ) ^ 2) * (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t := by
      intro t
      by_cases htn : t ∈ arcs n
      · have htX : t ∈ arcs X := harcs htn
        simp [htn, htX]
      · by_cases htX : t ∈ arcs X
        · rw [Set.indicator_of_mem (show t ∈ (arcs n)ᶜ from htn),
            Set.indicator_of_notMem (show t ∉ (arcs X)ᶜ from fun h => h htX),
            sub_zero, Set.indicator_of_mem (show t ∈ arcs X \ arcs n from ⟨htX, htn⟩), mul_one]
          dsimp [g_X]
          rw [norm_mul, norm_mul, norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hK2 := abs_one_sub_K_le_two X t
          have hS2 := norm_S_w_le X t
          have hS_sq : ‖S X w t‖ * ‖S X w t‖ ≤ (2 * (X : ℝ)) * (2 * (X : ℝ)) :=
            mul_le_mul hS2 hS2 (norm_nonneg _) (by positivity)
          have hmul := mul_le_mul hK2 hS_sq (by positivity) (by norm_num)
          nlinarith only [hmul]
        · simp [htn, htX]
    have hint_diff_norm : IntervalIntegrable
        (fun t => ‖(arcs n)ᶜ.indicator g_X t - (arcs X)ᶜ.indicator g_X t‖) volume 0 1 :=
      (hint2.sub hint3).norm
    have hint_meas : IntervalIntegrable
        (fun t => (8 * (X : ℝ) ^ 2) * (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t) volume 0 1 :=
      (intervalIntegrable_indicator_cont (f := fun _ : ℝ => (1 : ℝ)) continuous_const
        ((measurableSet_arcs X).diff (measurableSet_arcs n)) 0 1).const_mul (8 * (X : ℝ) ^ 2)
    calc (∫ t in (0 : ℝ)..(1 : ℝ), ‖(arcs n)ᶜ.indicator g_X t - (arcs X)ᶜ.indicator g_X t‖)
        ≤ ∫ t in (0 : ℝ)..(1 : ℝ),
            (8 * (X : ℝ) ^ 2) * (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t :=
          intervalIntegral.integral_mono_on zero_le_one hint_diff_norm hint_meas fun t _ => hpt t
      _ = (8 * (X : ℝ) ^ 2) *
            ∫ t in (0 : ℝ)..(1 : ℝ), (arcs X \ arcs n).indicator (fun _ => (1 : ℝ)) t :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (8 * (X : ℝ) ^ 2) * (4 * ((Q X : ℝ) ^ 2 * (H : ℝ) / (X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (arcs_diff_measure_le (by omega) hnlo hnhi hQ) (by positivity)
      _ = 32 * (Q X : ℝ) ^ 2 * (H : ℝ) := by
          have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
          field_simp [hX0]; ring
  -- Step 3: Bound ‖I₁ - I₂‖ via Parseval + elementary AM-GM!
  have hpart_S :
      ‖(∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_n t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs n)ᶜ.indicator g_X t)‖ ≤
        4 * c_am * (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 +
        (8 / c_am) * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hpt : ∀ t : ℝ, ‖(arcs n)ᶜ.indicator g_n t - (arcs n)ᶜ.indicator g_X t‖ ≤
        2 * c_am * ‖S n (high n) t - S X w t‖ ^ 2 +
        (1 / (2 * c_am)) * (2 * ‖S n (high n) t‖ ^ 2 + 2 * ‖S X w t‖ ^ 2) := by
      intro t
      have hsub : ‖(arcs n)ᶜ.indicator g_n t - (arcs n)ᶜ.indicator g_X t‖ ≤ ‖g_n t - g_X t‖ := by
        by_cases hmem : t ∈ (arcs n)ᶜ
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, sub_self, norm_zero]
          exact norm_nonneg _
      refine hsub.trans ?_
      have hfac : g_n t - g_X t =
          ((1 - K X t : ℝ) : ℂ) * E (-(n : ℝ) * t) *
            ((S n (high n) t - S X w t) * (S n (high n) t + S X w t)) := by
        dsimp [g_n, g_X]; ring
      rw [hfac, norm_mul, norm_mul, norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      let A := ‖S n (high n) t - S X w t‖
      let B := ‖S n (high n) t + S X w t‖
      have hB_le : B ≤ ‖S n (high n) t‖ + ‖S X w t‖ := norm_add_le _ _
      have hB2 : B ^ 2 ≤ 2 * ‖S n (high n) t‖ ^ 2 + 2 * ‖S X w t‖ ^ 2 := by
        have h1 : B ^ 2 ≤ (‖S n (high n) t‖ + ‖S X w t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hB_le 2
        nlinarith only [h1, sq_nonneg (‖S n (high n) t‖ - ‖S X w t‖)]
      have hAB : 2 * (A * B) ≤ 2 * c_am * A ^ 2 + (1 / (2 * c_am)) * B ^ 2 := by
        have hsq : 0 ≤ (2 * c_am * A - B) ^ 2 := sq_nonneg _
        have h2c : 0 < 2 * c_am := by positivity
        have hdiv : 0 ≤ (2 * c_am * A - B) ^ 2 / (2 * c_am) := div_nonneg hsq h2c.le
        have hexp : (2 * c_am * A - B) ^ 2 / (2 * c_am) =
            2 * c_am * A ^ 2 + (1 / (2 * c_am)) * B ^ 2 - 2 * (A * B) := by
          field_simp [h2c.ne']; ring
        linarith
      have hK2 := abs_one_sub_K_le_two X t
      calc |1 - K X t| * (A * B) ≤ 2 * (A * B) :=
            mul_le_mul_of_nonneg_right hK2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ 2 * c_am * A ^ 2 + (1 / (2 * c_am)) * B ^ 2 := hAB
        _ ≤ 2 * c_am * A ^ 2 + (1 / (2 * c_am)) * (2 * ‖S n (high n) t‖ ^ 2 + 2 * ‖S X w t‖ ^ 2) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB2 (by positivity))
    have hint_diff_sq : IntervalIntegrable (fun t => ‖S n (high n) t - S X w t‖ ^ 2) volume 0 1 :=
      (((continuous_S n (high n)).sub (continuous_S X w)).norm.pow 2).intervalIntegrable 0 1
    have hint_n_sq : IntervalIntegrable (fun t => ‖S n (high n) t‖ ^ 2) volume 0 1 :=
      ((continuous_S n (high n)).norm.pow 2).intervalIntegrable 0 1
    have hint_X_sq : IntervalIntegrable (fun t => ‖S X w t‖ ^ 2) volume 0 1 :=
      ((continuous_S X w).norm.pow 2).intervalIntegrable 0 1
    have hint_rhs : IntervalIntegrable (fun t =>
        2 * c_am * ‖S n (high n) t - S X w t‖ ^ 2 +
        (1 / (2 * c_am)) * (2 * ‖S n (high n) t‖ ^ 2 + 2 * ‖S X w t‖ ^ 2)) volume 0 1 :=
      (hint_diff_sq.const_mul _).add (((hint_n_sq.const_mul _).add (hint_X_sq.const_mul _)).const_mul _)
    have hstep := intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2).norm hint_rhs
      fun t _ => hpt t
    rw [intervalIntegral.integral_add (hint_diff_sq.const_mul _)
        (((hint_n_sq.const_mul _).add (hint_X_sq.const_mul _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_n_sq.const_mul _) (hint_X_sq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstep
    have hd := integral_norm_sq_S_diff hX4 hnlo hnhi hn2X hsqrtH
    have hn_sq := integral_norm_sq_S_high n
    have hX_sq := integral_norm_sq_S_w X
    have hlog_n : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn2X)
    have hlog_X : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast (show X ≤ 2 * X by omega))
    have hlog_pos : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
    have hn_le : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 4 * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
      have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X
      have h1 := mul_le_mul hnR hlog_n (Real.log_natCast_nonneg n) (by positivity)
      linarith
    have hX_le : 2 * (X : ℝ) * Real.log (X : ℝ) ≤ 4 * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_X (show (0 : ℝ) ≤ 2 * (X : ℝ) by positivity)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (X : ℝ) by positivity) hlog_pos]
    have hsum_sq :
        2 * (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n (high n) t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..(1 : ℝ), ‖S X w t‖ ^ 2) ≤
        16 * (X : ℝ) * Real.log (2 * (X : ℝ)) := by linarith
    have h1_mul : 2 * c_am * (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n (high n) t - S X w t‖ ^ 2) ≤
        4 * c_am * (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * c_am)
      linarith
    have h2_mul : (1 / (2 * c_am)) *
        (2 * (∫ t in (0 : ℝ)..(1 : ℝ), ‖S n (high n) t‖ ^ 2) +
         2 * (∫ t in (0 : ℝ)..(1 : ℝ), ‖S X w t‖ ^ 2)) ≤
        (8 / c_am) * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 1 / (2 * c_am))
      have heq : 1 / (2 * c_am) * (16 * (X : ℝ) * Real.log (2 * (X : ℝ))) =
          (8 / c_am) * (X : ℝ) * Real.log (2 * (X : ℝ)) := by
        field_simp [hc_am.ne']; ring
      linarith
    linarith
  linarith

-- ============================================================================
-- 4. Section 4b: Deep Minor Arcs via Vaughan + Bessel
-- ============================================================================

lemma deep_minor_approximant {P X : ℕ} (hP : 1 ≤ P) (hPX : P ≤ X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hminor : t ∉ arcsP X P) :
    ∃ q a : ℕ, P < q ∧ q ≤ X / P ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  let B := X / P
  have hB : 0 < B := Nat.div_pos hPX hP
  obtain ⟨s, hs, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos, sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
      _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  have hsec : |t - (s.num.natAbs : ℝ) / (s.den : ℝ)| ≤ 1 / (s.den : ℝ) ^ 2 := by
    refine hs.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hd) hdpos.le
  refine ⟨s.den, s.num.natAbs, ?_, hd, hle, s.reduced, hsec⟩
  by_contra! hsmall
  apply hminor
  refine ⟨s.den, s.num.natAbs, s.pos, hsmall, hle, s.reduced, hs.trans ?_⟩
  have hbound : (X : ℝ) < (P : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ X hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound.le hdpos.le]

theorem deep_minor_pointwise_vaughan :
    ∃ X_v : ℕ, ∀ (X P : ℕ), X_v ≤ X → 1 ≤ P → P ≤ X →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsP X P →
        ‖S X w t‖ ≤ 16200 * (Real.log (X : ℝ)) ^ 4 *
          (2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ)) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨X_v, hX_v⟩ := eventually_atTop.mp OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  refine ⟨max X_v 2, ?_⟩
  intro X P hX hP hPX t ht hminor
  have hXv : X_v ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨q, a, hPq, hqB, _, hcop, hsec⟩ := deep_minor_approximant hP hPX ht hminor
  have hqpos : 0 < q := by omega
  have hqX : q ≤ X := hqB.trans (Nat.div_le_self _ _)
  have hv := hX_v X hXv t (a : ℤ) q hqpos hcop.isCoprime (by simpa using hsec) hqX
  -- Relate weightedSum to S X vonMangoldt t.
  have hsum : S X ArithmeticFunction.vonMangoldt t =
      OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 X)
        (fun k => OAI.Problem337.VaughanBilinear.phase (t * (k : ℝ)))
        ArithmeticFunction.vonMangoldt := by
    dsimp [S, E, OAI.Problem337.Vaughan.weightedSum, OAI.Problem337.VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add,
      Real.fourierChar_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm t (k : ℝ)]
  -- Bound approximationEnvelope X q by 2 * X / √P + X^(4/5).
  have hEnv : OAI.Problem337.Vaughan.approximationEnvelope (X : ℝ) (q : ℝ) ≤
      2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ) := by
    unfold OAI.Problem337.Vaughan.approximationEnvelope
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have h1 : (X : ℝ) / Real.sqrt (q : ℝ) ≤ (X : ℝ) / Real.sqrt (P : ℝ) :=
      div_le_div_of_nonneg_left hXpos.le (Real.sqrt_pos.mpr hPpos)
        (Real.sqrt_le_sqrt (by exact_mod_cast hPq.le))
    have h2 : Real.sqrt ((X : ℝ) * (q : ℝ)) ≤ (X : ℝ) / Real.sqrt (P : ℝ) := by
      have hqP : (q : ℝ) * (P : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < P)).mp hqB
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt hPpos.le, le_div_iff₀ hPpos]
      have := mul_le_mul_of_nonneg_left hqP hXpos.le
      nlinarith only [this]
    have h2X : 2 * (X : ℝ) / Real.sqrt (P : ℝ) = (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) / Real.sqrt (P : ℝ) := by ring
    linarith
  -- Bridge from vonMangoldt to w via Chebyshev.psi_sub_theta_le.
  have hdiff : ‖S X ArithmeticFunction.vonMangoldt t - S X w t‖ ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    unfold S
    rw [← Finset.sum_sub_distrib]
    have hnon : ∀ k : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt k - w k := fun k => by
      by_cases hk : Nat.Prime k
      · simp [w, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
      · simp [w, hk, ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖∑ k ∈ Finset.range (X + 1),
            ((ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t) -
             (w k : ℂ) * E ((k : ℝ) * t))‖
        ≤ ∑ k ∈ Finset.range (X + 1),
            ‖((ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t) -
              (w k : ℂ) * E ((k : ℝ) * t))‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - w k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_mul, norm_mul, E_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (hnon k)]
      _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
          rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
          simp [Chebyshev.psi, Chebyshev.theta, w, Finset.sum_filter, Finset.sum_sub_distrib]
      _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
          Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ X by omega))
  have htri := norm_sub_le (S X ArithmeticFunction.vonMangoldt t)
    (S X ArithmeticFunction.vonMangoldt t - S X w t)
  rw [sub_sub_cancel, hsum] at htri
  rw [hsum] at hdiff
  have hmul_env : 16200 * (Real.log (X : ℝ)) ^ 4 *
      OAI.Problem337.Vaughan.approximationEnvelope (X : ℝ) (q : ℝ) ≤
      16200 * (Real.log (X : ℝ)) ^ 4 * (2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_left hEnv (by positivity)
  linarith

lemma bessel_progression {D M X₀ : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℂ} (hf : Continuous f) :
    (‖(∑ m ∈ Finset.range M,
        ∫ t in (0 : ℝ)..(1 : ℝ), s.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t))‖ / (M : ℝ)) ^ 2 ≤
      (1 / (M : ℝ)) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2 := by
  let c : ℕ → ℂ := fun m =>
    ∫ t in (0 : ℝ)..(1 : ℝ), s.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t)
  let g : ℝ → ℂ := fun t => ∑ m ∈ Finset.range M, c m * E (((X₀ + D * m : ℕ) : ℝ) * t)
  have hcont_g : Continuous g := by
    dsimp [g]
    refine continuous_sum_finset _ _ fun m _ => ?_
    exact continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))
  -- Expand 0 ≤ ∫ ‖s.indicator f - g‖^2 = ∫ ‖s.indicator f‖^2 - ∑ ‖c m‖^2!
  have hpt : ∀ t : ℝ, ‖s.indicator f t - g t‖ ^ 2 =
      ‖s.indicator f t‖ ^ 2 - 2 * (s.indicator f t * starRingEnd ℂ (g t)).re + ‖g t‖ ^ 2 := by
    intro t
    have h1 : ((‖s.indicator f t - g t‖ ^ 2 : ℝ) : ℂ) =
        (s.indicator f t - g t) * starRingEnd ℂ (s.indicator f t - g t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (s.indicator f t - g t) * starRingEnd ℂ (s.indicator f t - g t) =
        ((‖s.indicator f t‖ ^ 2 : ℝ) : ℂ) + ((‖g t‖ ^ 2 : ℝ) : ℂ) -
        (s.indicator f t * starRingEnd ℂ (g t) + starRingEnd ℂ (s.indicator f t * starRingEnd ℂ (g t))) := by
      rw [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hsf : s.indicator f t * starRingEnd ℂ (s.indicator f t) = ((‖s.indicator f t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hgg : g t * starRingEnd ℂ (g t) = ((‖g t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hsf, ← hgg]; ring
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at hre
    linarith
  have hint_f : IntervalIntegrable (s.indicator f) volume 0 1 :=
    intervalIntegrable_indicator_cont hf hs 0 1
  have hint_f2 : IntervalIntegrable (fun t => ‖s.indicator f t‖ ^ 2) volume 0 1 := by
    have heq : (fun t => ‖s.indicator f t‖ ^ 2) = s.indicator (fun t => ‖f t‖ ^ 2) := by
      ext t; by_cases h : t ∈ s <;> simp [h]
    rw [heq]
    exact intervalIntegrable_indicator_cont (hf.norm.pow 2) hs 0 1
  have hint_g2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 1 :=
    (hcont_g.norm.pow 2).intervalIntegrable 0 1
  have hint_fg : IntervalIntegrable (fun t => s.indicator f t * starRingEnd ℂ (g t)) volume 0 1 := by
    have heq : (fun t => s.indicator f t * starRingEnd ℂ (g t)) =
        s.indicator (fun t => f t * starRingEnd ℂ (g t)) := by
      ext t; by_cases h : t ∈ s <;> simp [h]
    rw [heq]
    exact intervalIntegrable_indicator_cont (hf.mul (Complex.continuous_conj.comp hcont_g)) hs 0 1
  have hint_fg_re : IntervalIntegrable (fun t => (s.indicator f t * starRingEnd ℂ (g t)).re) volume 0 1 := by
    have heq : (fun t => (s.indicator f t * starRingEnd ℂ (g t)).re) =
        s.indicator (fun t => (f t * starRingEnd ℂ (g t)).re) := by
      ext t; by_cases h : t ∈ s <;> simp [h]
    rw [heq]
    exact intervalIntegrable_indicator_cont
      (Complex.continuous_re.comp (hf.mul (Complex.continuous_conj.comp hcont_g))) hs 0 1
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hint_cross : (∫ t in (0 : ℝ)..(1 : ℝ), s.indicator f t * starRingEnd ℂ (g t)) =
      ∑ m ∈ Finset.range M, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ t : ℝ, s.indicator f t * starRingEnd ℂ (g t) =
        ∑ m ∈ Finset.range M, starRingEnd ℂ (c m) *
          (s.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t)) := by
      intro t; dsimp [g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, E_conj, show -(((X₀ + D * m : ℕ) : ℝ) * t) = -((X₀ + D * m : ℕ) : ℝ) * t by ring]
      ring
    simp_rw [hexp]
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul]
      change starRingEnd ℂ (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro m _
      have heq : (fun t => starRingEnd ℂ (c m) * (s.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t))) =
          s.indicator (fun t => starRingEnd ℂ (c m) * (f t * E (-((X₀ + D * m : ℕ) : ℝ) * t))) := by
        ext t; by_cases h : t ∈ s <;> simp [h]
      rw [heq]
      exact intervalIntegrable_indicator_cont
        (continuous_const.mul (hf.mul (continuous_E.comp (continuous_const.mul continuous_id)))) hs 0 1
  have hint_g_norm : (∫ t in (0 : ℝ)..(1 : ℝ), ‖g t‖ ^ 2) = ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    have hpt_g : ∀ t : ℝ, ((‖g t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
          (c m * starRingEnd ℂ (c m')) * E ((((D : ℤ) * ((m : ℤ) - (m' : ℤ)) : ℤ) : ℝ) * t) := by
      intro t
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp [g]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [map_mul, E_conj]
      have hE : E (((X₀ + D * m : ℕ) : ℝ) * t) * E (-(((X₀ + D * m' : ℕ) : ℝ) * t)) =
          E ((((D : ℤ) * ((m : ℤ) - (m' : ℤ)) : ℤ) : ℝ) * t) := by
        rw [← E_add]; congr 1; push_cast; ring
      calc (c m * E (((X₀ + D * m : ℕ) : ℝ) * t)) *
              (starRingEnd ℂ (c m') * E (-(((X₀ + D * m' : ℕ) : ℝ) * t)))
          = (c m * starRingEnd ℂ (c m')) *
              (E (((X₀ + D * m : ℕ) : ℝ) * t) * E (-(((X₀ + D * m' : ℕ) : ℝ) * t))) := by ring
        _ = _ := by rw [hE]
    have hC : (∫ t in (0 : ℝ)..(1 : ℝ), ((‖g t‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ m ∈ Finset.range M, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hpt_g]
      rw [intervalIntegral_sum_finset]
      · have hinner : ∀ m ∈ Finset.range M,
            (∫ t in (0 : ℝ)..(1 : ℝ), ∑ m' ∈ Finset.range M,
              (c m * starRingEnd ℂ (c m')) * E ((((D : ℤ) * ((m : ℤ) - (m' : ℤ)) : ℤ) : ℝ) * t)) =
            ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
          intro m hm
          rw [intervalIntegral_sum_finset]
          · have hterm : ∀ m' ∈ Finset.range M,
                (∫ t in (0 : ℝ)..(1 : ℝ),
                  (c m * starRingEnd ℂ (c m')) * E ((((D : ℤ) * ((m : ℤ) - (m' : ℤ)) : ℤ) : ℝ) * t)) =
                if m' = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := by
              intro m' _
              rw [intervalIntegral.integral_const_mul,
                integral_E_int ((D : ℤ) * ((m : ℤ) - (m' : ℤ)))]
              by_cases hmm : m' = m
              · subst hmm
                rw [sub_self, mul_zero, ite_eq_left rfl, ite_eq_left rfl, mul_one,
                  Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · have hne : (D : ℤ) * ((m : ℤ) - (m' : ℤ)) ≠ 0 :=
                  mul_ne_zero (by omega) (by omega)
                rw [ite_eq_right hne, ite_eq_right hmm, mul_zero]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m, ite_eq_left hm]
          · intro m' _
            exact (continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [Finset.sum_congr rfl hinner]
        push_cast; rfl
      · intro m _
        exact (continuous_sum_finset _ _ fun m' _ =>
          continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hre := congrArg Complex.re hC
    rw [intervalIntegral.integral_ofReal] at hre
    simpa only [Complex.ofReal_re] using hre
  have hcross_re : (∫ t in (0 : ℝ)..(1 : ℝ), (s.indicator f t * starRingEnd ℂ (g t)).re) =
      ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_fg
    change (∫ t in (0 : ℝ)..(1 : ℝ), (s.indicator f t * starRingEnd ℂ (g t)).re) =
      (∫ t in (0 : ℝ)..(1 : ℝ), s.indicator f t * starRingEnd ℂ (g t)).re at h1
    rw [h1, hint_cross, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Complex.ofReal_re _
  have hexp_int : (∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t - g t‖ ^ 2) =
      (∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2) - ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hint_f2.sub (hint_fg_re.const_mul 2)) hint_g2,
      intervalIntegral.integral_sub hint_f2 (hint_fg_re.const_mul 2),
      intervalIntegral.integral_const_mul, hcross_re, hint_g_norm]
    ring
  have hbessel : (∑ m ∈ Finset.range M, ‖c m‖ ^ 2) ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2 := by
    linarith
  -- Finite Cauchy-Schwarz on ∑_{m < M} ‖c m‖:
  have hcs : (∑ m ∈ Finset.range M, ‖c m‖) ^ 2 ≤ (M : ℝ) * ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun _ => (1 : ℝ)) (fun m => ‖c m‖)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnorm_sum : ‖∑ m ∈ Finset.range M, c m‖ ^ 2 ≤ (M : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2 := by
    calc ‖∑ m ∈ Finset.range M, c m‖ ^ 2
        ≤ (∑ m ∈ Finset.range M, ‖c m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (M : ℝ) * ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := hcs
      _ ≤ (M : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbessel hMpos.le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hMpos)]
  calc ‖∑ m ∈ Finset.range M, c m‖ ^ 2
      ≤ (M : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2 := hnorm_sum
    _ = 1 / (M : ℝ) * (∫ t in (0 : ℝ)..(1 : ℝ), ‖s.indicator f t‖ ^ 2) * (M : ℝ) ^ 2 := by
        field_simp [hMpos.ne']

theorem deep_minor_avg_bound {X P D M X₀ : ℕ} {B_v : ℝ}
    (hD : 1 ≤ D) (hM : 1 ≤ M) (_hBv : 0 ≤ B_v)
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsP X P → ‖S X w t‖ ≤ B_v) :
    (|∑ m ∈ Finset.range M,
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator
          (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-((X₀ + D * m : ℕ) : ℝ) * u)) t).re| /
        (M : ℝ)) ^ 2 ≤
      (8 / (M : ℝ)) * B_v ^ 2 * (X : ℝ) * Real.log (X : ℝ) := by
  let f : ℝ → ℂ := fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u
  have hcont_f : Continuous f := by
    dsimp [f]
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))).mul
      (continuous_S X w)).mul (continuous_S X w)
  have hrew : ∀ m : ℕ,
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator
        (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-((X₀ + D * m : ℕ) : ℝ) * u)) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t) := by
    intro m
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases h : t ∈ (arcsP X P)ᶜ <;> simp [h, f]
  have hre_le :
      |∑ m ∈ Finset.range M,
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t)).re| ≤
      ‖∑ m ∈ Finset.range M,
        ∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t)‖ := by
    rw [← Complex.re_sum]
    exact Complex.abs_re_le_norm _
  simp_rw [hrew]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h1 : (|∑ m ∈ Finset.range M,
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator f t * E (-((X₀ + D * m : ℕ) : ℝ) * t)).re| /
      (M : ℝ)) ^ 2 ≤
      (1 / (M : ℝ)) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hre_le hMpos.le) 2).trans ?_
    exact bessel_progression hD hM (measurableSet_arcsP X P).compl hcont_f
  refine h1.trans ?_
  have hint_lhs : IntervalIntegrable (fun t => ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2) volume 0 1 := by
    have heq : (fun t => ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2) =
        (arcsP X P)ᶜ.indicator (fun t => ‖f t‖ ^ 2) := by
      ext t; by_cases h : t ∈ (arcsP X P)ᶜ <;> simp [h]
    rw [heq]
    exact intervalIntegrable_indicator_cont (hcont_f.norm.pow 2) (measurableSet_arcsP X P).compl 0 1
  have hint_rhs : IntervalIntegrable (fun t => (4 * B_v ^ 2) * ‖S X w t‖ ^ 2) volume 0 1 :=
    (((continuous_S X w).norm.pow 2).intervalIntegrable 0 1).const_mul (4 * B_v ^ 2)
  have hpt_f : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2 ≤ (4 * B_v ^ 2) * ‖S X w t‖ ^ 2 := by
    intro t ht
    by_cases hmem : t ∈ (arcsP X P)ᶜ
    · rw [Set.indicator_of_mem hmem]
      dsimp [f]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
      have hK4 : |1 - K X t| ^ 2 ≤ 4 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_K_le_two X t) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hS2 : ‖S X w t‖ ^ 2 ≤ B_v ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hpt t ht hmem) 2
      have hmul : |1 - K X t| ^ 2 * ‖S X w t‖ ^ 2 ≤ 4 * B_v ^ 2 :=
        mul_le_mul hK4 hS2 (sq_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    · rw [Set.indicator_of_notMem hmem, norm_zero, zero_pow (by norm_num)]
      positivity
  have hint_le : (∫ t in (0 : ℝ)..(1 : ℝ), ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2) ≤
      (4 * B_v ^ 2) * (2 * (X : ℝ) * Real.log (X : ℝ)) := by
    calc (∫ t in (0 : ℝ)..(1 : ℝ), ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2)
        ≤ ∫ t in (0 : ℝ)..(1 : ℝ), (4 * B_v ^ 2) * ‖S X w t‖ ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpt_f
      _ = (4 * B_v ^ 2) * ∫ t in (0 : ℝ)..(1 : ℝ), ‖S X w t‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (4 * B_v ^ 2) * (2 * (X : ℝ) * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_norm_sq_S_w X) (by positivity)
  calc (1 / (M : ℝ)) * (∫ t in (0 : ℝ)..(1 : ℝ), ‖(arcsP X P)ᶜ.indicator f t‖ ^ 2)
      ≤ (1 / (M : ℝ)) * ((4 * B_v ^ 2) * (2 * (X : ℝ) * Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (8 / (M : ℝ)) * B_v ^ 2 * (X : ℝ) * Real.log (X : ℝ) := by ring

-- === BEGIN PART4B ===

-- ============================================================================
-- 5. Section 4c: Medium Arcs Separation, Low Arcs, V_X Model, Averaging
-- ============================================================================

lemma two_pow_L_le_sqrt {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) ^ (L (2 ^ k)) ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  have hL : L (2 ^ k) = k / 2 := by unfold L; rw [hlog]; omega
  rw [hL, Real.le_sqrt (by positivity) (by positivity)]
  have hsq : ((2 : ℝ) ^ (k / 2)) ^ 2 = (2 : ℝ) ^ (2 * (k / 2)) := by
    rw [← pow_mul, mul_comm]
  rw [hsq]
  have hle : 2 * (k / 2) ≤ k := by omega
  have hpow : (2 : ℝ) ^ (2 * (k / 2)) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hle
  simpa using hpow

lemma arc_separation {X P q₁ a₁ q₂ a₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₁P : q₁ ≤ P) (ha₁cop : a₁.Coprime q₁)
    (hq₂ : 1 ≤ q₂) (hq₂P : q₂ ≤ P) (ha₂cop : a₂.Coprime q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) (hPX : 2 * P ^ 3 < X) :
    Disjoint (arc X P q₁ a₁) (arc X P q₂ a₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (show 0 < q₂ by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hd₁ : |t - (a₁ : ℝ) / (q₁ : ℝ)| ≤ (P : ℝ) / ((q₁ : ℝ) * (X : ℝ)) := by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht₁.1, ht₁.2]
  have hd₂ : |t - (a₂ : ℝ) / (q₂ : ℝ)| ≤ (P : ℝ) / ((q₂ : ℝ) * (X : ℝ)) := by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht₂.1, ht₂.2]
  have hcenter_ne : (a₁ : ℤ) * (q₂ : ℤ) ≠ (a₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast heq
    have hdvd1 : q₁ ∣ q₂ := by
      have : q₁ ∣ a₁ * q₂ := ⟨a₂, by linarith⟩
      exact (ha₁cop.symm).dvd_of_dvd_mul_left this
    have hdvd2 : q₂ ∣ q₁ := by
      have : q₂ ∣ a₂ * q₁ := ⟨a₁, by linarith⟩
      exact (ha₂cop.symm).dvd_of_dvd_mul_left this
    have hqq : q₁ = q₂ := Nat.dvd_antisymm hdvd1 hdvd2
    subst hqq
    have haa : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hnat
    exact hne (Prod.ext rfl haa)
  have hnum_ge : (1 : ℝ) ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| := by
    have hz : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hcenter_ne)
    have hzR : (1 : ℝ) ≤ (|(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| : ℝ) := by exact_mod_cast hz
    simpa [Int.cast_abs] using hzR
  have hdist_ge : (1 : ℝ) / ((P : ℝ) ^ 2) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have heq : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq₁pos.ne', hq₂pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (P : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast hq₁P) (by exact_mod_cast hq₂P) hq₂pos.le hPpos.le
    calc (1 : ℝ) / ((P : ℝ) ^ 2) ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hq₁pos hq₂pos) hprod_le
      _ ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁pos hq₂pos).le
  have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤
      (P : ℝ) / ((q₁ : ℝ) * (X : ℝ)) + (P : ℝ) / ((q₂ : ℝ) * (X : ℝ)) := by
    have h := abs_sub_le ((a₁ : ℝ) / (q₁ : ℝ)) t ((a₂ : ℝ) / (q₂ : ℝ))
    rw [abs_sub_comm ((a₁ : ℝ) / (q₁ : ℝ)) t] at h
    linarith
  have hr_sum : (P : ℝ) / ((q₁ : ℝ) * (X : ℝ)) + (P : ℝ) / ((q₂ : ℝ) * (X : ℝ)) ≤
      2 * (P : ℝ) / (X : ℝ) := by
    have h1 : (P : ℝ) / ((q₁ : ℝ) * (X : ℝ)) ≤ (P : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_left hPpos.le hXpos
        (le_mul_of_one_le_left hXpos.le (by exact_mod_cast hq₁))
    have h2 : (P : ℝ) / ((q₂ : ℝ) * (X : ℝ)) ≤ (P : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_left hPpos.le hXpos
        (le_mul_of_one_le_left hXpos.le (by exact_mod_cast hq₂))
    have h2P : 2 * (P : ℝ) / (X : ℝ) = (P : ℝ) / (X : ℝ) + (P : ℝ) / (X : ℝ) := by ring
    linarith
  have hstrict : 2 * (P : ℝ) / (X : ℝ) < 1 / ((P : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ hXpos (sq_pos_of_pos hPpos), one_mul]
    have hPX' : 2 * (P : ℝ) ^ 3 < (X : ℝ) := by exact_mod_cast hPX
    have hpow : 2 * (P : ℝ) * (P : ℝ) ^ 2 = 2 * (P : ℝ) ^ 3 := by ring
    linarith
  linarith

lemma mem_medPairs_iff {P : ℕ} {p : ℕ × ℕ} :
    p ∈ medPairs P ↔ 3 ≤ p.1 ∧ p.1 ≤ P ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  unfold medPairs
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hq3, hqP⟩, a, ⟨haq, hcop⟩, rfl⟩
    exact ⟨hq3, hqP, haq, hcop⟩
  · rintro ⟨hq3, hqP, haq, hcop⟩
    exact ⟨p.1, ⟨hq3, hqP⟩, p.2, ⟨haq, hcop⟩, rfl⟩

lemma arc_subset_Ioo_of_medPairs {X P : ℕ} {p : ℕ × ℕ} (hp : p ∈ medPairs P)
    (hPX : 2 * P ^ 3 < X) : arc X P p.1 p.2 ⊆ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hq3, hqP, haq, hcop⟩ := mem_medPairs_iff.mp hp
  have ha1 : 1 ≤ p.2 := by
    by_contra h0
    have hp0 : p.2 = 0 := by omega
    rw [hp0, Nat.coprime_zero_left] at hcop
    omega
  have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hrlt : (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) < 1 / (p.1 : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hqpos hXpos) hqpos, one_mul]
    have hP1 : 1 ≤ P := by omega
    have hPX' : 2 * (P : ℝ) ^ 3 < (X : ℝ) := by exact_mod_cast hPX
    have hP_le : (P : ℝ) ≤ (P : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
      nlinarith [sq_nonneg ((P : ℝ) - 1)]
    have : (P : ℝ) < (X : ℝ) := by linarith
    rw [mul_comm (p.1 : ℝ) (X : ℝ)]
    exact mul_lt_mul_of_pos_right this hqpos
  intro t ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · have ha_ge : (1 : ℝ) / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqpos.le
    linarith
  · have ha_le : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
      have h1 : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : p.2 + 1 ≤ p.1 := haq
        have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : (p.2 : ℝ) / (p.1 : ℝ) ≤ ((p.1 : ℝ) - 1) / (p.1 : ℝ) :=
        div_le_div_of_nonneg_right h1 hqpos.le
      have heq : ((p.1 : ℝ) - 1) / (p.1 : ℝ) = 1 - 1 / (p.1 : ℝ) := by
        rw [sub_div, div_self hqpos.ne']
      linarith
    linarith

lemma intervalIntegral_indicator_Icc_subset {g : ℝ → ℂ} (_hg : Continuous g)
    {u v : ℝ} (h0u : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (Set.Icc u v).indicator g t) = ∫ t in u..v, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le huv]
  have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, (Set.Icc u v).indicator g t) =
      ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc u v, g t := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have h2 : (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc u v : Set ℝ) =ᵐ[volume] Set.Ioc u v := by
    have hsub1 : Set.Ioc u v ⊆ Set.Ioc (0 : ℝ) 1 ∩ Set.Icc u v := by
      intro t ⟨htu, htv⟩
      exact ⟨⟨lt_of_le_of_lt h0u htu, htv.trans hv1⟩, htu.le, htv⟩
    have hdiff : (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc u v) \ Set.Ioc u v ⊆ {u} := by
      intro t ⟨⟨_, htu, htv⟩, hnot⟩
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with hle | hgt
      · exact Set.mem_singleton_iff.mpr (le_antisymm hle htu)
      · linarith
    rw [MeasureTheory.ae_eq_set]
    refine ⟨MeasureTheory.measure_mono_null hdiff (by simp), ?_⟩
    rw [Set.sdiff_eq_empty.mpr hsub1]; simp
  rw [h1, MeasureTheory.setIntegral_congr_set h2]

noncomputable def medArcIntegral (X P q a : ℕ) (g : ℝ → ℂ) : ℂ :=
  (∫ β in (-(P : ℝ) / ((q : ℝ) * (X : ℝ)))..((P : ℝ) / ((q : ℝ) * (X : ℝ))),
      g ((a : ℝ) / (q : ℝ) + β)) -
  if q ≤ Q X then
    ∫ β in (-(Q X : ℝ) / ((q : ℝ) * (X : ℝ)))..((Q X : ℝ) / ((q : ℝ) * (X : ℝ))),
      g ((a : ℝ) / (q : ℝ) + β)
  else 0

set_option maxHeartbeats 400000 in
theorem integral_arcs_compl_split {X P : ℕ} (hP2 : 2 ≤ P) (hQ_le : Q X ≤ P) (hPX : 2 * P ^ 3 < X)
    {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g t) =
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator g t) +
      (∫ t in (0 : ℝ)..(1 : ℝ), (lowArcs X P \ arcs X).indicator g t) +
      ∑ p ∈ medPairs P, medArcIntegral X P p.1 p.2 g := by
  have harcs_sub : arcs X ⊆ arcsP X P := by
    intro t ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
    refine ⟨q, a, hq1, hqQ.trans hQ_le, haq, hcop, hdist.trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
  have hlow_sub : lowArcs X P ⊆ arcsP X P := by
    intro t ht
    rcases ht with (h0 | h1) | h2
    · refine ⟨1, 0, le_rfl, by omega, by omega, by decide, ?_⟩
      rw [abs_sub_le_iff]; constructor <;> linarith [h0.1, h0.2]
    · refine ⟨1, 1, le_rfl, by omega, le_rfl, by decide, ?_⟩
      rw [abs_sub_le_iff]; constructor <;> linarith [h1.1, h1.2]
    · refine ⟨2, 1, by omega, hP2, by omega, by decide, ?_⟩
      rw [abs_sub_le_iff]; constructor <;> linarith [h2.1, h2.2]
  have hmed_sub : ∀ p ∈ medPairs P, arc X P p.1 p.2 ⊆ arcsP X P := by
    intro p hp t ht
    obtain ⟨hq3, hqP, haq, hcop⟩ := mem_medPairs_iff.mp hp
    refine ⟨p.1, p.2, by omega, hqP, by omega, hcop, ?_⟩
    rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2]
  have harcsP_cover : arcsP X P ⊆ lowArcs X P ∪ ⋃ p ∈ medPairs P, arc X P p.1 p.2 := by
    intro t ⟨q, a, hq1, hqP, haq, hcop, hdist⟩
    have hmem : t ∈ arc X P q a := by
      rw [arc, Set.mem_Icc]; have := abs_sub_le_iff.mp hdist; constructor <;> linarith
    by_cases hq3 : 3 ≤ q
    · right
      have ha_lt : a < q := by
        by_contra hge
        have haeq : a = q := by omega
        rw [haeq, Nat.coprime_self] at hcop; omega
      exact Set.mem_iUnion₂.mpr ⟨(q, a), mem_medPairs_iff.mpr ⟨hq3, hqP, ha_lt, hcop⟩, hmem⟩
    · left
      have hq12 : q = 1 ∨ q = 2 := by omega
      rcases hq12 with rfl | rfl
      · have ha01 : a = 0 ∨ a = 1 := by omega
        rcases ha01 with rfl | rfl
        · exact Or.inl (Or.inl hmem)
        · exact Or.inl (Or.inr hmem)
      · have ha1 : a = 1 := by
          have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          rcases this with rfl | rfl | rfl
          · norm_num at hcop
          · rfl
          · norm_num at hcop
        subst ha1
        exact Or.inr hmem
  have hdisj_low_med : ∀ p ∈ medPairs P, Disjoint (lowArcs X P) (arc X P p.1 p.2) := by
    intro p hp
    obtain ⟨hq3, hqP, _, hcop⟩ := mem_medPairs_iff.mp hp
    have hd1 : Disjoint (arc X P 1 0) (arc X P p.1 p.2) :=
      arc_separation le_rfl (by omega) (by decide) (by omega) hqP hcop
        (by intro h; have := congrArg Prod.fst h; omega) hPX
    have hd2 : Disjoint (arc X P 1 1) (arc X P p.1 p.2) :=
      arc_separation le_rfl (by omega) (by decide) (by omega) hqP hcop
        (by intro h; have := congrArg Prod.fst h; omega) hPX
    have hd3 : Disjoint (arc X P 2 1) (arc X P p.1 p.2) :=
      arc_separation (by omega) hP2 (by decide) (by omega) hqP hcop
        (by intro h; have := congrArg Prod.fst h; omega) hPX
    exact (hd1.union_left hd2).union_left hd3
  have hdisj_med : Set.PairwiseDisjoint (↑(medPairs P) : Set (ℕ × ℕ)) (fun p => arc X P p.1 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hq₁3, hq₁P, _, hcop₁⟩ := mem_medPairs_iff.mp hp₁
    obtain ⟨hq₂3, hq₂P, _, hcop₂⟩ := mem_medPairs_iff.mp hp₂
    exact arc_separation (by omega) hq₁P hcop₁ (by omega) hq₂P hcop₂ hne hPX
  -- Pointwise decomposition of (arcs X)ᶜ.indicator g!
  have hpt : ∀ t : ℝ, (arcs X)ᶜ.indicator g t =
      (arcsP X P)ᶜ.indicator g t +
      (lowArcs X P \ arcs X).indicator g t +
      ∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t := by
    intro t
    by_cases htX : t ∈ arcs X
    · have htP : t ∈ arcsP X P := harcs_sub htX
      rw [Set.indicator_of_notMem (show t ∉ (arcs X)ᶜ from fun h => h htX),
        Set.indicator_of_notMem (show t ∉ (arcsP X P)ᶜ from fun h => h htP),
        Set.indicator_of_notMem (show t ∉ lowArcs X P \ arcs X from fun h => h.2 htX)]
      have hsum0 : (∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t) = 0 :=
        Finset.sum_eq_zero fun p _ =>
          Set.indicator_of_notMem (show t ∉ arc X P p.1 p.2 \ arcs X from fun h => h.2 htX) _
      rw [hsum0]; ring
    · rw [Set.indicator_of_mem (show t ∈ (arcs X)ᶜ from htX)]
      by_cases htP : t ∈ arcsP X P
      · rw [Set.indicator_of_notMem (show t ∉ (arcsP X P)ᶜ from fun h => h htP), zero_add]
        rcases harcsP_cover htP with hlow | hmed
        · rw [Set.indicator_of_mem (show t ∈ lowArcs X P \ arcs X from ⟨hlow, htX⟩)]
          have hsum0 : (∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t) = 0 := by
            refine Finset.sum_eq_zero fun p hp =>
              Set.indicator_of_notMem (show t ∉ arc X P p.1 p.2 \ arcs X from fun h =>
                Set.disjoint_left.mp (hdisj_low_med p hp) hlow h.1) _
          rw [hsum0, add_zero]
        · obtain ⟨p, hp, htp⟩ := Set.mem_iUnion₂.mp hmed
          have hnot_low : t ∉ lowArcs X P := fun hl =>
            Set.disjoint_left.mp (hdisj_low_med p hp) hl htp
          rw [Set.indicator_of_notMem (show t ∉ lowArcs X P \ arcs X from fun h => hnot_low h.1), zero_add]
          rw [Finset.sum_eq_single p]
          · exact (Set.indicator_of_mem (show t ∈ arc X P p.1 p.2 \ arcs X from ⟨htp, htX⟩) _).symm
          · intro p' hp' hne
            exact Set.indicator_of_notMem (show t ∉ arc X P p'.1 p'.2 \ arcs X from fun h =>
              Set.disjoint_left.mp (hdisj_med hp' hp hne) h.1 htp) _
          · intro h; exact (h hp).elim
      · rw [Set.indicator_of_mem (show t ∈ (arcsP X P)ᶜ from htP),
          Set.indicator_of_notMem (show t ∉ lowArcs X P \ arcs X from fun h => htP (hlow_sub h.1))]
        have hsum0 : (∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t) = 0 :=
          Finset.sum_eq_zero fun p hp =>
            Set.indicator_of_notMem (show t ∉ arc X P p.1 p.2 \ arcs X from fun h => htP (hmed_sub p hp h.1)) _
        rw [hsum0]; ring
  -- Integrate the pointwise identity!
  have hint1 : IntervalIntegrable ((arcsP X P)ᶜ.indicator g) volume 0 1 :=
    intervalIntegrable_indicator_cont hg (measurableSet_arcsP X P).compl 0 1
  have hint2 : IntervalIntegrable ((lowArcs X P \ arcs X).indicator g) volume 0 1 :=
    intervalIntegrable_indicator_cont hg ((measurableSet_lowArcs X P).diff (measurableSet_arcs X)) 0 1
  have hint_p : ∀ p ∈ medPairs P, IntervalIntegrable ((arc X P p.1 p.2 \ arcs X).indicator g) volume 0 1 :=
    fun p _ => intervalIntegrable_indicator_cont hg (measurableSet_Icc.diff (measurableSet_arcs X)) 0 1
  have hint3 : IntervalIntegrable (fun t => ∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t) volume 0 1 :=
    intervalIntegrable_sum_finset (medPairs P) hint_p
  have hsplit :
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator g t) =
      (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator g t) +
      (∫ t in (0 : ℝ)..(1 : ℝ), (lowArcs X P \ arcs X).indicator g t) +
      ∑ p ∈ medPairs P, ∫ t in (0 : ℝ)..(1 : ℝ), (arc X P p.1 p.2 \ arcs X).indicator g t := by
    have hfun : (arcs X)ᶜ.indicator g = fun t =>
        ((arcsP X P)ᶜ.indicator g t + (lowArcs X P \ arcs X).indicator g t) +
        ∑ p ∈ medPairs P, (arc X P p.1 p.2 \ arcs X).indicator g t := by
      ext t; exact hpt t
    rw [hfun, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral_sum_finset (medPairs P) hint_p]
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hq3, hqP, haq, hcop⟩ := mem_medPairs_iff.mp hp
  have hsub01 : arc X P p.1 p.2 ⊆ Set.Ioo (0 : ℝ) 1 := arc_subset_Ioo_of_medPairs hp hPX
  have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hΔ2_nonneg : 0 ≤ (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) := by positivity
  have hΔ1_nonneg : 0 ≤ (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) := by positivity
  have hI_P : (∫ t in (0 : ℝ)..(1 : ℝ), (arc X P p.1 p.2).indicator g t) =
      ∫ β in (-(P : ℝ) / ((p.1 : ℝ) * (X : ℝ)))..((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))),
        g ((p.2 : ℝ) / (p.1 : ℝ) + β) := by
    have hlo0 : 0 ≤ (p.2 : ℝ) / (p.1 : ℝ) - (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) :=
      (hsub01 ⟨le_rfl, by linarith⟩).1.le
    have hhi1 : (p.2 : ℝ) / (p.1 : ℝ) + (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) ≤ 1 :=
      (hsub01 ⟨by linarith, le_rfl⟩).2.le
    rw [arc, intervalIntegral_indicator_Icc_subset hg hlo0 (by linarith) hhi1]
    have hshift := intervalIntegral.integral_comp_add_left g ((p.2 : ℝ) / (p.1 : ℝ))
      (a := -(P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) (b := (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)))
    rw [show (p.2 : ℝ) / (p.1 : ℝ) + -(P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) =
          (p.2 : ℝ) / (p.1 : ℝ) - (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) by ring] at hshift
    exact hshift.symm
  -- Identify arc X P p.1 p.2 ∩ arcs X!
  have hinter_eq : ∀ t ∈ arc X P p.1 p.2,
      t ∈ arcs X ↔ p.1 ≤ Q X ∧ t ∈ arc X (Q X) p.1 p.2 := by
    intro t ht
    constructor
    · rintro ⟨q', a', hq'1, hq'Q, ha'q', hcop', hdist'⟩
      have ht' : t ∈ arc X P q' a' := by
        rw [arc, Set.mem_Icc]
        have h1 : (Q X : ℝ) / ((q' : ℝ) * (X : ℝ)) ≤ (P : ℝ) / ((q' : ℝ) * (X : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
        have h2 := abs_sub_le_iff.mp (hdist'.trans h1)
        constructor <;> linarith
      have heq : (q', a') = (p.1, p.2) := by
        by_contra hne
        exact Set.disjoint_left.mp
          (arc_separation hq'1 (hq'Q.trans hQ_le) hcop' (by omega) hqP hcop hne hPX) ht' ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨hq'Q, ?_⟩
      rw [arc, Set.mem_Icc]; have := abs_sub_le_iff.mp hdist'; constructor <;> linarith
    · rintro ⟨hqQ, htQ⟩
      refine ⟨p.1, p.2, by omega, hqQ, by omega, hcop, ?_⟩
      rw [abs_sub_le_iff]; constructor <;> linarith [htQ.1, htQ.2]
  unfold medArcIntegral
  by_cases hqQ : p.1 ≤ Q X
  · rw [ite_eq_left hqQ]
    have hQsubP : arc X (Q X) p.1 p.2 ⊆ arc X P p.1 p.2 := by
      intro t ht
      have hr : (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) ≤ (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpt_sub : (arc X P p.1 p.2 \ arcs X).indicator g =
        fun t => (arc X P p.1 p.2).indicator g t - (arc X (Q X) p.1 p.2).indicator g t := by
      ext t
      by_cases htP : t ∈ arc X P p.1 p.2
      · by_cases htQ : t ∈ arc X (Q X) p.1 p.2
        · have htX : t ∈ arcs X := (hinter_eq t htP).mpr ⟨hqQ, htQ⟩
          rw [Set.indicator_of_notMem (show t ∉ arc X P p.1 p.2 \ arcs X from fun h => h.2 htX),
            Set.indicator_of_mem htP, Set.indicator_of_mem htQ, sub_self]
        · have htX : t ∉ arcs X := fun h => htQ ((hinter_eq t htP).mp h).2
          rw [Set.indicator_of_mem (show t ∈ arc X P p.1 p.2 \ arcs X from ⟨htP, htX⟩),
            Set.indicator_of_mem htP, Set.indicator_of_notMem htQ, sub_zero]
      · have htQ : t ∉ arc X (Q X) p.1 p.2 := fun h => htP (hQsubP h)
        rw [Set.indicator_of_notMem (show t ∉ arc X P p.1 p.2 \ arcs X from fun h => htP h.1),
          Set.indicator_of_notMem htP, Set.indicator_of_notMem htQ, sub_self]
    have hI_Q : (∫ t in (0 : ℝ)..(1 : ℝ), (arc X (Q X) p.1 p.2).indicator g t) =
        ∫ β in (-(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)))..((Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))),
          g ((p.2 : ℝ) / (p.1 : ℝ) + β) := by
      have hlo0 : 0 ≤ (p.2 : ℝ) / (p.1 : ℝ) - (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) :=
        (hsub01 (hQsubP ⟨le_rfl, by linarith⟩)).1.le
      have hhi1 : (p.2 : ℝ) / (p.1 : ℝ) + (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) ≤ 1 :=
        (hsub01 (hQsubP ⟨by linarith, le_rfl⟩)).2.le
      rw [arc, intervalIntegral_indicator_Icc_subset hg hlo0 (by linarith) hhi1]
      have hshift := intervalIntegral.integral_comp_add_left g ((p.2 : ℝ) / (p.1 : ℝ))
        (a := -(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))) (b := (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)))
      rw [show (p.2 : ℝ) / (p.1 : ℝ) + -(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) =
            (p.2 : ℝ) / (p.1 : ℝ) - (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) by ring] at hshift
      exact hshift.symm
    have hIntP : IntervalIntegrable ((arc X P p.1 p.2).indicator g) volume 0 1 :=
      intervalIntegrable_indicator_cont hg (s := arc X P p.1 p.2) measurableSet_Icc 0 1
    have hIntQ : IntervalIntegrable ((arc X (Q X) p.1 p.2).indicator g) volume 0 1 :=
      intervalIntegrable_indicator_cont hg (s := arc X (Q X) p.1 p.2) measurableSet_Icc 0 1
    rw [hpt_sub, intervalIntegral.integral_sub hIntP hIntQ, hI_P, hI_Q]
  · rw [ite_eq_right hqQ, sub_zero]
    have hset_eq : arc X P p.1 p.2 \ arcs X = arc X P p.1 p.2 := by
      ext t; constructor
      · exact fun h => h.1
      · intro ht; exact ⟨ht, fun hX => hqQ ((hinter_eq t ht).mp hX).1⟩
    rw [hset_eq, hI_P]

lemma low_arcs_bound {k P n : ℕ} (hk : 4 ≤ k) (hP1 : 1 ≤ P) :
    let X := 2 ^ k
    ‖∫ t in (0 : ℝ)..(1 : ℝ), (lowArcs X P \ arcs X).indicator
        (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t‖ ≤
      48 * Real.pi * (P : ℝ) ^ 2 * Real.sqrt (X : ℝ) := by
  intro X
  have hXpos : (0 : ℝ) < (X : ℝ) := by dsimp [X]; positivity
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have h2L : (2 : ℝ) ^ (L X) ≤ Real.sqrt (X : ℝ) := two_pow_L_le_sqrt hk
  let g : ℝ → ℂ := fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)
  have hcont_g : Continuous g := by
    dsimp [g]
    exact (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))).mul
      (continuous_S X w)).mul (continuous_S X w)).mul
      (continuous_E.comp (continuous_const.mul continuous_id))
  -- Pointwise bound on lowArcs X P:
  have hpt_low : ∀ t ∈ lowArcs X P, ‖g t‖ ≤ 8 * Real.pi * (P : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) := by
    intro t ht
    have h1subK : |1 - K X t| ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ)) := by
      have hlip : ∀ c : ℝ, K X c = 1 → |t - c| ≤ (P : ℝ) / (X : ℝ) →
          |1 - K X t| ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ)) := by
        intro c hc hdist
        rw [← hc]
        calc |K X c - K X t| = |K X t - K X c| := abs_sub_comm _ _
          _ ≤ 2 * Real.pi * (2 : ℝ) ^ (L X) * |t - c| := K_lipschitz X t c
          _ ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2L (by positivity)) hdist
                (abs_nonneg _) (by positivity)
      rcases ht with (h0 | h1) | h2
      · refine hlip 0 (K_zero X) ?_
        rw [abs_sub_le_iff]; constructor <;> linarith [h0.1, h0.2, show (0 : ℝ) / (1 : ℝ) = 0 by norm_num,
          show (P : ℝ) / ((1 : ℝ) * (X : ℝ)) = (P : ℝ) / (X : ℝ) by ring]
      · refine hlip 1 (K_one X) ?_
        rw [abs_sub_le_iff]; constructor <;> linarith [h1.1, h1.2, show (1 : ℝ) / (1 : ℝ) = 1 by norm_num,
          show (P : ℝ) / ((1 : ℝ) * (X : ℝ)) = (P : ℝ) / (X : ℝ) by ring]
      · refine hlip (1 / 2) (K_half X) ?_
        have hhalf : (P : ℝ) / ((2 : ℝ) * (X : ℝ)) ≤ (P : ℝ) / (X : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg P) hXpos (by linarith)
        have hd : |t - 1 / 2| ≤ (P : ℝ) / ((2 : ℝ) * (X : ℝ)) := by
          rw [abs_sub_le_iff]
          have hlo := h2.1; have hhi := h2.2
          norm_num at hlo hhi
          constructor <;> linarith
        exact hd.trans hhalf
    dsimp [g]
    rw [norm_mul, norm_mul, norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hS := norm_S_w_le X t
    have hS2 : ‖S X w t‖ * ‖S X w t‖ ≤ 4 * (X : ℝ) ^ 2 := by
      have := mul_le_mul hS hS (norm_nonneg _) (by positivity)
      linarith [show (2 * (X : ℝ)) * (2 * (X : ℝ)) = 4 * (X : ℝ) ^ 2 by ring]
    calc |1 - K X t| * ‖S X w t‖ * ‖S X w t‖
        = |1 - K X t| * (‖S X w t‖ * ‖S X w t‖) := by ring
      _ ≤ (2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ))) * (4 * (X : ℝ) ^ 2) :=
          mul_le_mul h1subK hS2 (by positivity) (by positivity)
      _ = 8 * Real.pi * (P : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) := by
          field_simp [hXpos.ne']; ring
  -- Bound integral of indicator of lowArcs X P \ arcs X by (8 π P X √X) * (6 P / X) = 48 π P^2 √X!
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  let C_low := 8 * Real.pi * (P : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ)
  have hC0 : 0 ≤ C_low := by dsimp [C_low]; positivity
  have hpt_ind : ∀ t : ℝ, ‖(lowArcs X P \ arcs X).indicator g t‖ ≤
      C_low * ((arc X P 1 0).indicator (fun _ => (1 : ℝ)) t +
               (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t +
               (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t) := by
    intro t
    by_cases hmem : t ∈ lowArcs X P \ arcs X
    · rw [Set.indicator_of_mem hmem]
      have hg_le := hpt_low t hmem.1
      have h1 : (1 : ℝ) ≤ (arc X P 1 0).indicator (fun _ => (1 : ℝ)) t +
          (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t +
          (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t := by
        have h00 := Set.indicator_apply_nonneg (s := arc X P 1 0) (f := fun _ => (1 : ℝ)) (a := t) (fun _ => zero_le_one)
        have h01 := Set.indicator_apply_nonneg (s := arc X P 1 1) (f := fun _ => (1 : ℝ)) (a := t) (fun _ => zero_le_one)
        have h02 := Set.indicator_apply_nonneg (s := arc X P 2 1) (f := fun _ => (1 : ℝ)) (a := t) (fun _ => zero_le_one)
        rcases hmem.1 with (ha | hb) | hc
        · rw [Set.indicator_of_mem ha]; linarith
        · rw [Set.indicator_of_mem hb]; linarith
        · rw [Set.indicator_of_mem hc]; linarith
      calc ‖g t‖ ≤ C_low := hg_le
        _ = C_low * 1 := (mul_one _).symm
        _ ≤ C_low * _ := mul_le_mul_of_nonneg_left h1 hC0
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg hC0 (add_nonneg (add_nonneg
        (Set.indicator_apply_nonneg (fun _ => zero_le_one))
        (Set.indicator_apply_nonneg (fun _ => zero_le_one)))
        (Set.indicator_apply_nonneg (fun _ => zero_le_one)))
  have hbound_Icc : ∀ u v : ℝ, u ≤ v →
      (∫ t in (0 : ℝ)..(1 : ℝ), (Set.Icc u v).indicator (fun _ => (1 : ℝ)) t) ≤ v - u := by
    intro u v huv
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, (Set.Icc u v).indicator (fun _ => (1 : ℝ)) t) ≤
        ∫ t in Set.Icc u v, (1 : ℝ) := by
      have hint_uv : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc u v) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      have hmono := MeasureTheory.setIntegral_mono_set
        (f := (Set.Icc u v).indicator (fun _ => (1 : ℝ)))
        (s := Set.Ioc (0 : ℝ) 1) (t := Set.univ)
        ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hint_uv).integrableOn
        (Filter.Eventually.of_forall fun _ => Set.indicator_apply_nonneg (fun _ => zero_le_one))
        (Filter.Eventually.of_forall fun _ _ => Set.mem_univ _)
      simpa only [MeasureTheory.setIntegral_univ] using hmono
    refine h1.trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le huv]
  have hint_l : IntervalIntegrable (fun t => ‖(lowArcs X P \ arcs X).indicator g t‖) volume 0 1 :=
    (intervalIntegrable_indicator_cont hcont_g ((measurableSet_lowArcs X P).diff (measurableSet_arcs X)) 0 1).norm
  have hi0 : IntervalIntegrable ((arc X P 1 0).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont (f := fun _ : ℝ => (1 : ℝ)) continuous_const measurableSet_Icc 0 1
  have hi1 : IntervalIntegrable ((arc X P 1 1).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont (f := fun _ : ℝ => (1 : ℝ)) continuous_const measurableSet_Icc 0 1
  have hi2 : IntervalIntegrable ((arc X P 2 1).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator_cont (f := fun _ : ℝ => (1 : ℝ)) continuous_const measurableSet_Icc 0 1
  have hsum_meas :
      (∫ t in (0 : ℝ)..(1 : ℝ),
        ((arc X P 1 0).indicator (fun _ => (1 : ℝ)) t +
         (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t +
         (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t)) ≤ 6 * (P : ℝ) / (X : ℝ) := by
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1]
    have hm0 := hbound_Icc _ _ (show (0 : ℝ) / (1 : ℝ) - (P : ℝ) / ((1 : ℝ) * (X : ℝ)) ≤
        (0 : ℝ) / (1 : ℝ) + (P : ℝ) / ((1 : ℝ) * (X : ℝ)) by linarith [show (0 : ℝ) ≤ (P : ℝ) / ((1 : ℝ) * (X : ℝ)) by positivity])
    have hm1 := hbound_Icc _ _ (show (1 : ℝ) / (1 : ℝ) - (P : ℝ) / ((1 : ℝ) * (X : ℝ)) ≤
        (1 : ℝ) / (1 : ℝ) + (P : ℝ) / ((1 : ℝ) * (X : ℝ)) by linarith [show (0 : ℝ) ≤ (P : ℝ) / ((1 : ℝ) * (X : ℝ)) by positivity])
    have hm2 := hbound_Icc _ _ (show (1 : ℝ) / (2 : ℝ) - (P : ℝ) / ((2 : ℝ) * (X : ℝ)) ≤
        (1 : ℝ) / (2 : ℝ) + (P : ℝ) / ((2 : ℝ) * (X : ℝ)) by linarith [show (0 : ℝ) ≤ (P : ℝ) / ((2 : ℝ) * (X : ℝ)) by positivity])
    have hP0 : (0 : ℝ) ≤ (P : ℝ) / (X : ℝ) := by positivity
    have hlen0 : ((0 : ℝ) / (1 : ℝ) + (P : ℝ) / ((1 : ℝ) * (X : ℝ))) -
        ((0 : ℝ) / (1 : ℝ) - (P : ℝ) / ((1 : ℝ) * (X : ℝ))) = 2 * ((P : ℝ) / (X : ℝ)) := by ring
    have hlen1 : ((1 : ℝ) / (1 : ℝ) + (P : ℝ) / ((1 : ℝ) * (X : ℝ))) -
        ((1 : ℝ) / (1 : ℝ) - (P : ℝ) / ((1 : ℝ) * (X : ℝ))) = 2 * ((P : ℝ) / (X : ℝ)) := by ring
    have hlen2 : ((1 : ℝ) / (2 : ℝ) + (P : ℝ) / ((2 : ℝ) * (X : ℝ))) -
        ((1 : ℝ) / (2 : ℝ) - (P : ℝ) / ((2 : ℝ) * (X : ℝ))) = (P : ℝ) / (X : ℝ) := by ring
    have hm0' : (∫ t in (0 : ℝ)..(1 : ℝ), (arc X P 1 0).indicator (fun _ => (1 : ℝ)) t) ≤ 2 * ((P : ℝ) / (X : ℝ)) := by
      unfold arc; push_cast; linarith
    have hm1' : (∫ t in (0 : ℝ)..(1 : ℝ), (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t) ≤ 2 * ((P : ℝ) / (X : ℝ)) := by
      unfold arc; push_cast; linarith
    have hm2' : (∫ t in (0 : ℝ)..(1 : ℝ), (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t) ≤ (P : ℝ) / (X : ℝ) := by
      unfold arc; push_cast; linarith
    linarith [show 6 * (P : ℝ) / (X : ℝ) = 6 * ((P : ℝ) / (X : ℝ)) by ring]
  calc (∫ t in (0 : ℝ)..(1 : ℝ), ‖(lowArcs X P \ arcs X).indicator g t‖)
      ≤ ∫ t in (0 : ℝ)..(1 : ℝ), C_low *
          ((arc X P 1 0).indicator (fun _ => (1 : ℝ)) t +
           (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t +
           (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t) :=
        intervalIntegral.integral_mono_on zero_le_one hint_l ((hi0.add hi1).add hi2 |>.const_mul C_low)
          fun t _ => hpt_ind t
    _ = C_low * ∫ t in (0 : ℝ)..(1 : ℝ),
          ((arc X P 1 0).indicator (fun _ => (1 : ℝ)) t +
           (arc X P 1 1).indicator (fun _ => (1 : ℝ)) t +
           (arc X P 2 1).indicator (fun _ => (1 : ℝ)) t) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C_low * (6 * (P : ℝ) / (X : ℝ)) := mul_le_mul_of_nonneg_left hsum_meas hC0
    _ = 48 * Real.pi * (P : ℝ) ^ 2 * Real.sqrt (X : ℝ) := by
        dsimp [C_low]; field_simp [hXpos.ne']; ring

-- ============================================================================
-- 6. V_X(β) Exact Integral, Tail Bound, and Skirt Lower Bound
-- ============================================================================

lemma norm_V_le_inv_two_abs {X : ℕ} {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖V X β‖ ≤ 1 / (2 * |β|) := by
  have hgeom : V X β * (E β - 1) = E (((X + 1 : ℕ) : ℝ) * β) - 1 := by
    unfold V
    have hpow : ∀ k : ℕ, E ((k : ℝ) * β) = (E β) ^ k := fun k => E_mul_pow β k
    simp_rw [hpow]
    rw [geom_sum_mul]
  have hnorm_rhs : ‖E (((X + 1 : ℕ) : ℝ) * β) - 1‖ ≤ 2 := by
    calc ‖E (((X + 1 : ℕ) : ℝ) * β) - 1‖
        ≤ ‖E (((X + 1 : ℕ) : ℝ) * β)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [E_norm, norm_one]; norm_num
  have hlb : 4 * |β| ≤ ‖E β - 1‖ := norm_E_sub_one_ge_four_abs hβ
  have h4pos : 0 < 4 * |β| := by positivity
  have hprod : ‖V X β‖ * (4 * |β|) ≤ 2 := by
    calc ‖V X β‖ * (4 * |β|) ≤ ‖V X β‖ * ‖E β - 1‖ :=
          mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
      _ = ‖V X β * (E β - 1)‖ := (norm_mul _ _).symm
      _ = ‖E (((X + 1 : ℕ) : ℝ) * β) - 1‖ := by rw [hgeom]
      _ ≤ 2 := hnorm_rhs
  rw [le_div_iff₀ (by positivity : 0 < 2 * |β|)]
  linarith

lemma V_integral_exact {X n : ℕ} (hXn : X ≤ n) (hn2X : n ≤ 2 * X) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), V X β * V X β * E (-(n : ℝ) * β)) =
      ((2 * X + 1 - n : ℕ) : ℂ) := by
  have hpt : ∀ β : ℝ, V X β * V X β * E (-(n : ℝ) * β) =
      ∑ j ∈ Finset.range (X + 1), ∑ k ∈ Finset.range (X + 1),
        E ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * β) := by
    intro β; unfold V
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← E_add, ← E_add]; congr 1; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral_sum_finset]
  · have hinner : ∀ j ∈ Finset.range (X + 1),
        (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ k ∈ Finset.range (X + 1),
          E ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * β)) =
        if n - X ≤ j then (1 : ℂ) else 0 := by
      intro j hj
      have hjX : j ≤ X := by have := Finset.mem_range.mp hj; omega
      rw [intervalIntegral_sum_finset]
      · have hterm : ∀ k ∈ Finset.range (X + 1),
            (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              E ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * β)) =
            if k = n - j then (1 : ℂ) else 0 := by
          intro k _
          rw [integral_E_int_symm ((j : ℤ) + (k : ℤ) - (n : ℤ))]
          by_cases hk : k = n - j
          · subst hk
            have hz : (j : ℤ) + ((n - j : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [ite_eq_left hz, ite_eq_left rfl]
          · have hne : (j : ℤ) + (k : ℤ) - (n : ℤ) ≠ 0 := by omega
            rw [ite_eq_right hne, ite_eq_right hk]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hnj : n - X ≤ j
        · rw [ite_eq_left (Finset.mem_range.mpr (by omega)), ite_eq_left hnj]
        · rw [ite_eq_right (fun h => hnj (by have := Finset.mem_range.mp h; omega)), ite_eq_right hnj]
      · intro k _
        exact (continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.range (X + 1)).filter (fun j => n - X ≤ j) = Finset.Icc (n - X) X := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]
    congr 1; omega
  · intro j _
    exact (continuous_sum_finset _ _ fun k _ =>
      continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

lemma V_tail_bound {X n : ℕ} {Δ : ℝ} (hXn : X ≤ n) (hn2X : n ≤ 2 * X)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) :
    |(∫ β in (-Δ)..Δ, V X β * V X β * E (-(n : ℝ) * β)).re - ((2 * X + 1 - n : ℕ) : ℝ)| ≤
      1 / (2 * Δ) := by
  let f : ℝ → ℂ := fun β => V X β * V X β * E (-(n : ℝ) * β)
  have hcont_f : Continuous f :=
    ((continuous_V X).mul (continuous_V X)).mul (continuous_E.comp (continuous_const.mul continuous_id))
  have hsplit : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β) - (∫ β in (-Δ)..Δ, f β) =
      (∫ β in (-1 / 2 : ℝ)..(-Δ), f β) + (∫ β in Δ..(1 / 2 : ℝ), f β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-1 / 2) (-Δ)) (hcont_f.intervalIntegrable (μ := volume) (-Δ) Δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-1 / 2) Δ) (hcont_f.intervalIntegrable (μ := volume) Δ (1 / 2))
    linear_combination h2.symm - h1
  have hre_diff : (∫ β in (-Δ)..Δ, f β).re - ((2 * X + 1 - n : ℕ) : ℝ) =
      -((∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β) - (∫ β in (-Δ)..Δ, f β)).re := by
    rw [Complex.sub_re, V_integral_exact hXn hn2X, Complex.natCast_re]; ring
  rw [hre_diff, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- Bound integral of ‖f β‖ ≤ 1 / (4 * β^2) on [Δ, 1/2] and [-1/2, -Δ] via FTC!
  have hftc_pos : (∫ β in Δ..(1 / 2 : ℝ), (1 / (4 * β ^ 2))) ≤ 1 / (4 * Δ) := by
    let F : ℝ → ℝ := fun β => -1 / (4 * β)
    have hderiv : ∀ β ∈ Set.uIcc Δ (1 / 2 : ℝ), HasDerivAt F (1 / (4 * β ^ 2)) β := by
      intro β hβ
      rw [Set.uIcc_of_le hΔ] at hβ
      have hβ0 : β ≠ 0 := by linarith [hβ.1]
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 β := by
        simpa using (hasDerivAt_id β).const_mul 4
      have h2 := h1.inv (mul_ne_zero (by norm_num) hβ0)
      have h3 := h2.const_mul (-1 : ℝ)
      have hF : F = fun x => -1 * (4 * x)⁻¹ := by ext x; dsimp [F]; ring
      rw [hF]
      convert h3 using 1
      field_simp [hβ0]
    have hint : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume Δ (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hΔ]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun β hβ => ?_
      have hβ0 : β ≠ 0 := by linarith [hβ.1]
      exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hβ0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have heq : -1 / (4 * (1 / 2 : ℝ)) - -1 / (4 * Δ) = 1 / (4 * Δ) - 1 / 2 := by ring
    linarith
  have hpos_tail : ‖∫ β in Δ..(1 / 2 : ℝ), f β‖ ≤ 1 / (4 * Δ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hΔ).trans ?_
    have hint_inv : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume Δ (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hΔ]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun β hβ => ?_
      have hβ0 : β ≠ 0 := by linarith [hβ.1]
      exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hβ0)
    refine (intervalIntegral.integral_mono_on hΔ (hcont_f.norm.intervalIntegrable _ _) hint_inv ?_).trans hftc_pos
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ0 hβ.1
    have habs : |β| ≤ 1 / 2 := by rw [abs_of_pos hβpos]; exact hβ.2
    have hV := norm_V_le_inv_two_abs (X := X) hβpos.ne' habs
    rw [abs_of_pos hβpos] at hV
    dsimp [f]
    rw [norm_mul, norm_mul, E_norm, mul_one]
    calc ‖V X β‖ * ‖V X β‖ ≤ (1 / (2 * β)) * (1 / (2 * β)) :=
          mul_le_mul hV hV (norm_nonneg _) (by positivity)
      _ = 1 / (4 * β ^ 2) := by ring
  have hneg_tail : ‖∫ β in (-1 / 2 : ℝ)..(-Δ), f β‖ ≤ 1 / (4 * Δ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    have hcomp := intervalIntegral.integral_comp_neg (f := fun β : ℝ => ‖f β‖) (a := Δ) (b := 1 / 2)
    have hsym : (∫ β in (-1 / 2 : ℝ)..(-Δ), ‖f β‖) = ∫ β in Δ..(1 / 2 : ℝ), ‖f (-β)‖ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, ← hcomp]
    rw [hsym]
    have hint_inv : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume Δ (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hΔ]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun β hβ => ?_
      have hβ0 : β ≠ 0 := by linarith [hβ.1]
      exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hβ0)
    refine (intervalIntegral.integral_mono_on hΔ ((hcont_f.comp continuous_neg).norm.intervalIntegrable _ _)
      hint_inv ?_).trans hftc_pos
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ0 hβ.1
    have habs : |-β| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos hβpos]; exact hβ.2
    have hV := norm_V_le_inv_two_abs (X := X) (neg_ne_zero.mpr hβpos.ne') habs
    rw [abs_neg, abs_of_pos hβpos] at hV
    dsimp [f]
    rw [norm_mul, norm_mul, E_norm, mul_one]
    calc ‖V X (-β)‖ * ‖V X (-β)‖ ≤ (1 / (2 * β)) * (1 / (2 * β)) :=
          mul_le_mul hV hV (norm_nonneg _) (by positivity)
      _ = 1 / (4 * β ^ 2) := by ring
  have h2 : 1 / (4 * Δ) + 1 / (4 * Δ) = 1 / (2 * Δ) := by ring
  linarith

lemma V_integral_re_le {X n : ℕ} {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 2) :
    (∫ β in (-Δ)..Δ, V X β * V X β * E (-(n : ℝ) * β)).re ≤ (X : ℝ) + 1 := by
  let f : ℝ → ℂ := fun β => V X β * V X β * E (-(n : ℝ) * β)
  have hcont_V2 : Continuous (fun β : ℝ => ‖V X β‖ ^ 2) := (continuous_V X).norm.pow 2
  have hre : (∫ β in (-Δ)..Δ, f β).re ≤ ‖∫ β in (-Δ)..Δ, f β‖ := Complex.re_le_norm _
  have hnorm : ‖∫ β in (-Δ)..Δ, f β‖ ≤ ∫ β in (-Δ)..Δ, ‖V X β‖ ^ 2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp [f]; rw [norm_mul, norm_mul, E_norm, mul_one, sq]
  have hmono : (∫ β in (-Δ)..Δ, ‖V X β‖ ^ 2) ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖V X β‖ ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_V2.intervalIntegrable (μ := volume) (-1 / 2) (-Δ)) (hcont_V2.intervalIntegrable (μ := volume) (-Δ) Δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_V2.intervalIntegrable (μ := volume) (-1 / 2) Δ) (hcont_V2.intervalIntegrable (μ := volume) Δ (1 / 2))
    have hleft : 0 ≤ ∫ β in (-1 / 2 : ℝ)..(-Δ), ‖V X β‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hright : 0 ≤ ∫ β in Δ..(1 / 2 : ℝ), ‖V X β‖ ^ 2 :=
      intervalIntegral.integral_nonneg hΔ fun _ _ => sq_nonneg _
    linarith
  rw [parseval_V_symm] at hmono
  linarith

lemma V_skirt_lower {X n : ℕ} {Δ₁ Δ₂ : ℝ} (hXn : X ≤ n) (hn2X : n ≤ 2 * X)
    (hΔ₁ : 0 ≤ Δ₁) (hΔ₁_half : Δ₁ ≤ 1 / 2) (hΔ₂0 : 0 < Δ₂) (hΔ₂ : Δ₂ ≤ 1 / 2) :
    (X : ℝ) - (n : ℝ) - 1 / (2 * Δ₂) ≤
      ((∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)) -
       (∫ β in (-Δ₁)..Δ₁, V X β * V X β * E (-(n : ℝ) * β))).re := by
  rw [Complex.sub_re]
  have h1 := (abs_le.mp (V_tail_bound hXn hn2X hΔ₂0 hΔ₂)).1
  have h2 := V_integral_re_le (X := X) (n := n) hΔ₁ hΔ₁_half
  have hcast : ((2 * X + 1 - n : ℕ) : ℝ) = 2 * (X : ℝ) + 1 - (n : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ 2 * X + 1)]; push_cast; ring
  rw [hcast] at h1
  linarith

-- ============================================================================
-- 7. Linearization + Major-Arc Replacement, q ∤ D Cancellation, q | D Lower
-- ============================================================================

noncomputable def V_arc_int (X P q n : ℕ) : ℂ :=
  (∫ β in (-(P : ℝ) / ((q : ℝ) * (X : ℝ)))..((P : ℝ) / ((q : ℝ) * (X : ℝ))),
      V X β * V X β * E (-(n : ℝ) * β)) -
  if q ≤ Q X then
    ∫ β in (-(Q X : ℝ) / ((q : ℝ) * (X : ℝ)))..((Q X : ℝ) / ((q : ℝ) * (X : ℝ))),
      V X β * V X β * E (-(n : ℝ) * β)
  else 0

noncomputable def modelTerm (X P q a n : ℕ) : ℂ :=
  ((1 - K X ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    E (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * V_arc_int X P q n

lemma norm_medArcIntegral_le {X P q a : ℕ} {g : ℝ → ℂ} {M : ℝ}
    (hq1 : 1 ≤ q) (hX1 : 1 ≤ X) (hQ_le : Q X ≤ P) (hM : 0 ≤ M) (hg : Continuous g)
    (hb : ∀ β : ℝ, |β| ≤ (P : ℝ) / ((q : ℝ) * (X : ℝ)) → ‖g ((a : ℝ) / (q : ℝ) + β)‖ ≤ M) :
    ‖medArcIntegral X P q a g‖ ≤ 2 * ((P : ℝ) / ((q : ℝ) * (X : ℝ))) * M := by
  let Δ₂ := (P : ℝ) / ((q : ℝ) * (X : ℝ))
  let Δ₁ := (Q X : ℝ) / ((q : ℝ) * (X : ℝ))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hΔ₂ : 0 ≤ Δ₂ := by dsimp [Δ₂]; positivity
  have hΔ₁ : 0 ≤ Δ₁ := by dsimp [Δ₁]; positivity
  have h12 : Δ₁ ≤ Δ₂ := div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
  let h : ℝ → ℂ := fun β => g ((a : ℝ) / (q : ℝ) + β)
  have hcont_h : Continuous h := hg.comp (continuous_const.add continuous_id)
  have hneg_eq : -(P : ℝ) / ((q : ℝ) * (X : ℝ)) = -Δ₂ := by dsimp [Δ₂]; ring
  have hneg1_eq : -(Q X : ℝ) / ((q : ℝ) * (X : ℝ)) = -Δ₁ := by dsimp [Δ₁]; ring
  unfold medArcIntegral
  rw [hneg_eq, hneg1_eq]
  change ‖(∫ β in (-Δ₂)..Δ₂, h β) - if q ≤ Q X then ∫ β in (-Δ₁)..Δ₁, h β else 0‖ ≤ 2 * Δ₂ * M
  by_cases hqQ : q ≤ Q X
  · rw [ite_eq_left hqQ]
    have hsplit : (∫ β in (-Δ₂)..Δ₂, h β) - (∫ β in (-Δ₁)..Δ₁, h β) =
        (∫ β in (-Δ₂)..(-Δ₁), h β) + (∫ β in Δ₁..Δ₂, h β) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hcont_h.intervalIntegrable (μ := volume) (-Δ₂) (-Δ₁)) (hcont_h.intervalIntegrable (μ := volume) (-Δ₁) Δ₁)
      have hb' := intervalIntegral.integral_add_adjacent_intervals
        (hcont_h.intervalIntegrable (μ := volume) (-Δ₂) Δ₁) (hcont_h.intervalIntegrable (μ := volume) Δ₁ Δ₂)
      linear_combination hb'.symm - ha
    rw [hsplit]
    have hL : ‖∫ β in (-Δ₂)..(-Δ₁), h β‖ ≤ (Δ₂ - Δ₁) * M := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
      · intro β hβ
        rw [Set.uIoc_of_le (by linarith)] at hβ
        exact hb β (abs_le.mpr ⟨hβ.1.le, by linarith [hβ.2]⟩)
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hR : ‖∫ β in Δ₁..Δ₂, h β‖ ≤ (Δ₂ - Δ₁) * M := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
      · intro β hβ
        rw [Set.uIoc_of_le h12] at hβ
        exact hb β (abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩)
      · rw [abs_of_nonneg (by linarith)]; linarith
    calc ‖(∫ β in (-Δ₂)..(-Δ₁), h β) + (∫ β in Δ₁..Δ₂, h β)‖
        ≤ ‖∫ β in (-Δ₂)..(-Δ₁), h β‖ + ‖∫ β in Δ₁..Δ₂, h β‖ := norm_add_le _ _
      _ ≤ (Δ₂ - Δ₁) * M + (Δ₂ - Δ₁) * M := add_le_add hL hR
      _ ≤ 2 * Δ₂ * M := by nlinarith only [hΔ₁, hM]
  · rw [ite_eq_right hqQ, sub_zero]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · intro β hβ
      rw [Set.uIoc_of_le (by linarith)] at hβ
      exact hb β (abs_le.mpr ⟨hβ.1.le, hβ.2⟩)
    · rw [show Δ₂ - -Δ₂ = 2 * Δ₂ by ring, abs_of_nonneg (by linarith)]; linarith

lemma abs_moebius_le_one_local (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

set_option maxHeartbeats 400000 in
theorem med_replace_error {k P n : ℕ} {E_maj : ℝ} (hk : 4 ≤ k) (hQ_le : Q (2 ^ k) ≤ P)
    (hE0 : 0 ≤ E_maj)
    (hMaj : ∀ q a : ℕ, 1 ≤ q → q ≤ P → a.Coprime q →
      ∀ β : ℝ, |β| ≤ (P : ℝ) / ((q : ℝ) * ((2 ^ k : ℕ) : ℝ)) →
        ‖S (2 ^ k) w ((a : ℝ) / (q : ℝ) + β) -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * V (2 ^ k) β‖ ≤ E_maj) :
    let X := 2 ^ k
    ‖(∑ p ∈ medPairs P, medArcIntegral X P p.1 p.2
        (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u))) -
      (∑ p ∈ medPairs P, modelTerm X P p.1 p.2 n)‖ ≤
      16 * Real.pi * (P : ℝ) ^ 3 * Real.sqrt (X : ℝ) + 16 * (P : ℝ) ^ 2 * E_maj := by
  intro X
  have hX1 : 1 ≤ X := by dsimp [X]; exact Nat.one_le_pow k 2 (by norm_num)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h2L : (2 : ℝ) ^ (L X) ≤ Real.sqrt (X : ℝ) := two_pow_L_le_sqrt hk
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ medPairs P,
      ‖medArcIntegral X P p.1 p.2
          (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) -
        modelTerm X P p.1 p.2 n‖ ≤
        (16 * Real.pi * (P : ℝ) ^ 2 * Real.sqrt (X : ℝ) + 16 * (P : ℝ) * E_maj) / (p.1 : ℝ) := by
    intro p hp
    obtain ⟨hq3, hqP, haq, hcop⟩ := mem_medPairs_iff.mp hp
    have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    let c_K : ℂ := ((1 - K X ((p.2 : ℝ) / (p.1 : ℝ)) : ℝ) : ℂ)
    let c_μ : ℂ := (ArithmeticFunction.moebius p.1 : ℂ) / (p.1.totient : ℂ)
    let g₁ : ℝ → ℂ := fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)
    let g₂ : ℝ → ℂ := fun u => c_K * (c_μ * V X (u - (p.2 : ℝ) / (p.1 : ℝ))) ^ 2 * E (-(n : ℝ) * u)
    -- Rewrite modelTerm as medArcIntegral X P p.1 p.2 g₂!
    have hmod_eq : modelTerm X P p.1 p.2 n = medArcIntegral X P p.1 p.2 g₂ := by
      unfold modelTerm V_arc_int medArcIntegral
      have harg : ∀ β : ℝ, g₂ ((p.2 : ℝ) / (p.1 : ℝ) + β) =
          (c_K * c_μ ^ 2 * E (-(n : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ)))) *
            (V X β * V X β * E (-(n : ℝ) * β)) := by
        intro β; dsimp [g₂]
        rw [add_sub_cancel_left, mul_add, E_add]; ring
      simp_rw [harg, intervalIntegral.integral_const_mul]
      by_cases hqQ : p.1 ≤ Q X
      · rw [ite_eq_left hqQ, ite_eq_left hqQ]; dsimp [c_K, c_μ]; ring
      · rw [ite_eq_right hqQ, ite_eq_right hqQ, sub_zero, sub_zero]
    rw [hmod_eq]
    have hcont1 : Continuous g₁ :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))).mul
        (continuous_S X w)).mul (continuous_S X w)).mul (continuous_E.comp (continuous_const.mul continuous_id))
    have hcont2 : Continuous g₂ :=
      (continuous_const.mul ((continuous_const.mul ((continuous_V X).comp (continuous_id.sub continuous_const))).pow 2)).mul
        (continuous_E.comp (continuous_const.mul continuous_id))
    have hsub_med : medArcIntegral X P p.1 p.2 g₁ - medArcIntegral X P p.1 p.2 g₂ =
        medArcIntegral X P p.1 p.2 (fun u => g₁ u - g₂ u) := by
      unfold medArcIntegral
      have hcont1_sh : Continuous (fun β : ℝ => g₁ ((p.2 : ℝ) / (p.1 : ℝ) + β)) :=
        hcont1.comp (continuous_const.add continuous_id)
      have hcont2_sh : Continuous (fun β : ℝ => g₂ ((p.2 : ℝ) / (p.1 : ℝ) + β)) :=
        hcont2.comp (continuous_const.add continuous_id)
      have h1 := intervalIntegral.integral_sub (μ := volume)
        (hcont1_sh.intervalIntegrable
          (-(P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) ((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))))
        (hcont2_sh.intervalIntegrable
          (-(P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) ((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))))
      by_cases hqQ : p.1 ≤ Q X
      · rw [ite_eq_left hqQ, ite_eq_left hqQ, ite_eq_left hqQ]
        have h2 := intervalIntegral.integral_sub (μ := volume)
          (hcont1_sh.intervalIntegrable
            (-(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))) ((Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))))
          (hcont2_sh.intervalIntegrable
            (-(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))) ((Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))))
        linear_combination h1.symm - h2.symm
      · rw [ite_eq_right hqQ, ite_eq_right hqQ, ite_eq_right hqQ, sub_zero, sub_zero, sub_zero]
        exact h1.symm
    rw [hsub_med]
    let M_pt := 8 * Real.pi * (P : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) + 8 * (X : ℝ) * E_maj
    have hM0 : 0 ≤ M_pt := by dsimp [M_pt]; positivity
    have hpt_diff : ∀ β : ℝ, |β| ≤ (P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) →
        ‖g₁ ((p.2 : ℝ) / (p.1 : ℝ) + β) - g₂ ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ≤ M_pt := by
      intro β hβ
      let u := (p.2 : ℝ) / (p.1 : ℝ) + β
      have hfac : g₁ u - g₂ u =
          (((1 - K X u : ℝ) : ℂ) - c_K) * (S X w u * S X w u) * E (-(n : ℝ) * u) +
          c_K * ((S X w u - c_μ * V X β) * (S X w u + c_μ * V X β)) * E (-(n : ℝ) * u) := by
        dsimp [g₁, g₂, u]; rw [add_sub_cancel_left]; ring
      rw [hfac]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, E_norm, mul_one]
        have hKdiff : ‖((1 - K X u : ℝ) : ℂ) - c_K‖ ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ)) := by
          dsimp [c_K]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show (1 - K X u) - (1 - K X ((p.2 : ℝ) / (p.1 : ℝ))) = -(K X u - K X ((p.2 : ℝ) / (p.1 : ℝ))) by ring,
            abs_neg]
          have hu_dist : |u - (p.2 : ℝ) / (p.1 : ℝ)| = |β| := by dsimp [u]; rw [add_sub_cancel_left]
          have hβ_le : |β| ≤ (P : ℝ) / (X : ℝ) :=
            hβ.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg P) hXpos
              (le_mul_of_one_le_left hXpos.le (by exact_mod_cast (show 1 ≤ p.1 by omega))))
          calc |K X u - K X ((p.2 : ℝ) / (p.1 : ℝ))|
              ≤ 2 * Real.pi * (2 : ℝ) ^ (L X) * |u - (p.2 : ℝ) / (p.1 : ℝ)| := K_lipschitz X _ _
            _ = 2 * Real.pi * (2 : ℝ) ^ (L X) * |β| := by rw [hu_dist]
            _ ≤ 2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2L (by positivity)) hβ_le (abs_nonneg _) (by positivity)
        have hS := norm_S_w_le X u
        have hS2 : ‖S X w u‖ * ‖S X w u‖ ≤ 4 * (X : ℝ) ^ 2 := by
          have := mul_le_mul hS hS (norm_nonneg _) (by positivity)
          linarith [show (2 * (X : ℝ)) * (2 * (X : ℝ)) = 4 * (X : ℝ) ^ 2 by ring]
        calc ‖((1 - K X u : ℝ) : ℂ) - c_K‖ * (‖S X w u‖ * ‖S X w u‖)
            ≤ (2 * Real.pi * Real.sqrt (X : ℝ) * ((P : ℝ) / (X : ℝ))) * (4 * (X : ℝ) ^ 2) :=
              mul_le_mul hKdiff hS2 (by positivity) (by positivity)
          _ = 8 * Real.pi * (P : ℝ) * (X : ℝ) * Real.sqrt (X : ℝ) := by
              field_simp [hXpos.ne']; ring
      · rw [norm_mul, norm_mul, norm_mul, E_norm, mul_one]
        have hcK : ‖c_K‖ ≤ 2 := by
          dsimp [c_K]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_one_sub_K_le_two X _
        have hcμ : ‖c_μ‖ ≤ 1 := by
          dsimp [c_μ]; rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have hφ1 : (1 : ℝ) ≤ (p.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          exact (div_le_one (by linarith)).mpr ((abs_moebius_le_one_local p.1).trans hφ1)
        have hV : ‖V X β‖ ≤ 2 * (X : ℝ) := by
          unfold V
          calc ‖∑ k ∈ Finset.range (X + 1), E ((k : ℝ) * β)‖
              ≤ ∑ k ∈ Finset.range (X + 1), ‖E ((k : ℝ) * β)‖ := norm_sum_le _ _
            _ = (X : ℝ) + 1 := by simp [E_norm, Nat.cast_add]
            _ ≤ 2 * (X : ℝ) := by
                have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
                linarith
        have hsum_norm : ‖S X w u + c_μ * V X β‖ ≤ 4 * (X : ℝ) := by
          calc ‖S X w u + c_μ * V X β‖ ≤ ‖S X w u‖ + ‖c_μ‖ * ‖V X β‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
            _ ≤ 2 * (X : ℝ) + 1 * (2 * (X : ℝ)) :=
                (add_le_add (norm_S_w_le X u) (mul_le_mul hcμ hV (norm_nonneg _) zero_le_one))
            _ = 4 * (X : ℝ) := by ring
        have hmaj_u : ‖S X w u - c_μ * V X β‖ ≤ E_maj :=
          hMaj p.1 p.2 (by omega) hqP hcop β hβ
        have hmul1 := mul_le_mul hmaj_u hsum_norm (norm_nonneg _) hE0
        have hmul2 := mul_le_mul hcK hmul1 (by positivity) (by norm_num)
        linarith [show (2 : ℝ) * (E_maj * (4 * (X : ℝ))) = 8 * (X : ℝ) * E_maj by ring]
    have hmed := norm_medArcIntegral_le (by omega) hX1 hQ_le hM0 (hcont1.sub hcont2) hpt_diff
    refine hmed.trans_eq ?_
    dsimp [M_pt]; field_simp [hqpos.ne', hXpos.ne']; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  -- Sum over medPairs P: for each q ∈ Icc 3 P, at most q coprime a's, cancelling 1/q!
  unfold medPairs
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 3 P) : Set ℕ)
      (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image fun a => (q, a)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Prod.fst h2).symm
  rw [Finset.sum_biUnion hdisj]
  let K_tot := 16 * Real.pi * (P : ℝ) ^ 2 * Real.sqrt (X : ℝ) + 16 * (P : ℝ) * E_maj
  have hK0 : 0 ≤ K_tot := by dsimp [K_tot]; positivity
  have hq_sum : ∀ q ∈ Finset.Icc 3 P,
      (∑ p ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
          K_tot / (p.1 : ℝ)) ≤ K_tot := by
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by have := (Finset.mem_Icc.mp hq).1; omega)
    have hconst : ∀ p ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
        K_tot / (p.1 : ℝ) = K_tot / (q : ℝ) := by
      intro p hp; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))).card : ℝ) ≤ (q : ℝ) := by
      have h1 : (((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))).card ≤ q := by
        calc (((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))).card
            ≤ ((Finset.range q).filter (fun a => a.Coprime q)).card := Finset.card_image_le
          _ ≤ (Finset.range q).card := Finset.card_filter_le _ _
          _ = q := Finset.card_range q
      exact_mod_cast h1
    calc _ ≤ (q : ℝ) * (K_tot / (q : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K_tot := mul_div_cancel₀ _ hqpos.ne'
  calc (∑ q ∈ Finset.Icc 3 P, ∑ p ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
          K_tot / (p.1 : ℝ))
      ≤ ∑ _q ∈ Finset.Icc 3 P, K_tot := Finset.sum_le_sum hq_sum
    _ = ((Finset.Icc 3 P).card : ℝ) * K_tot := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P : ℝ) * K_tot := by
        have hc : (Finset.Icc 3 P).card ≤ P := by rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK0
    _ = 16 * Real.pi * (P : ℝ) ^ 3 * Real.sqrt (X : ℝ) + 16 * (P : ℝ) ^ 2 * E_maj := by
        dsimp [K_tot]; ring

lemma geom_sum_E_nondiv {D q a M : ℕ} {β : ℝ}
    (hq3 : 3 ≤ q) (hcop : a.Coprime q) (hndvd : ¬ q ∣ D)
    (hDβ : (D : ℝ) * |β| ≤ 1 / (2 * (q : ℝ))) :
    ‖∑ m ∈ Finset.range M, E (-((D * m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤ (q : ℝ) := by
  let θ : ℝ := -(D : ℝ) * ((a : ℝ) / (q : ℝ) + β)
  have hpow : ∀ m : ℕ, E (-((D * m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) = (E θ) ^ m := by
    intro m; rw [← E_mul_pow]; congr 1; dsimp [θ]; push_cast; ring
  simp_rw [hpow]
  have hgeom := geom_sum_mul (E θ) M
  have hrhs : ‖(E θ) ^ M - 1‖ ≤ 2 := by
    calc ‖(E θ) ^ M - 1‖ ≤ ‖(E θ) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, E_norm, one_pow, norm_one]; norm_num
  -- Show 2 / q ≤ ‖E θ - 1‖!
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hndvd_Da : ¬ q ∣ D * a := fun h => hndvd (hcop.symm.dvd_of_dvd_mul_right h)
  let r := Nat.mod (D * a) q
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    exact hndvd_Da (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : r < q := Nat.mod_lt (D * a) (by omega)
  let u : ℝ := (r : ℝ) / (q : ℝ) + (D : ℝ) * β
  have hu_lo : 1 / (2 * (q : ℝ)) ≤ u := by
    have h1 : 1 / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr_pos) hqpos.le
    have h2 : -(1 / (2 * (q : ℝ))) ≤ (D : ℝ) * β := by
      have := (abs_le.mp (show |(D : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]; exact hDβ)).1
      linarith
    have hhalf : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
    dsimp [u]; linarith
  have hu_hi : u ≤ 1 - 1 / (2 * (q : ℝ)) := by
    have h1 : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have hr1 : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ q by omega)
        linarith
      calc (r : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right hr1 hqpos.le
        _ = 1 - 1 / (q : ℝ) := by rw [sub_div, div_self hqpos.ne']
    have h2 : (D : ℝ) * β ≤ 1 / (2 * (q : ℝ)) := by
      have := (abs_le.mp (show |(D : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]; exact hDβ)).2
      linarith
    have hhalf : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
    dsimp [u]; linarith
  have hE_eq : E θ = E (-u) := by
    have hdiv : q * (D * a / q) + r = D * a := Nat.div_add_mod (D * a) q
    have hθ_eq : θ = -((D * a / q : ℕ) : ℝ) + (-u) := by
      dsimp [θ, u]
      have hcast : (q : ℝ) * ((D * a / q : ℕ) : ℝ) + (r : ℝ) = (D : ℝ) * (a : ℝ) := by exact_mod_cast hdiv
      field_simp [hqpos.ne']
      linarith
    rw [hθ_eq, E_add, E_neg, E_nat, inv_one, one_mul]
  have hlb : 2 / (q : ℝ) ≤ ‖E θ - 1‖ := by
    rw [hE_eq, norm_E_sub_one, mul_neg, Real.sin_neg, abs_neg]
    have hu0 : 0 ≤ u := le_trans (by positivity) hu_lo
    rcases le_or_gt u (1 / 2) with hu | hu
    · have hsin : 2 * u ≤ Real.sin (Real.pi * u) := by
        have h := Real.mul_le_sin (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu0)
          (by nlinarith [Real.pi_pos])
        have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_pos.ne']
        linarith
      have habs : 2 * u ≤ |Real.sin (Real.pi * u)| := hsin.trans (le_abs_self _)
      have h4 : 2 / (q : ℝ) ≤ 4 * u := by
        have : 2 / (q : ℝ) = 4 * (1 / (2 * (q : ℝ))) := by field_simp [hqpos.ne']; ring
        linarith
      linarith
    · have h1u : 1 / (2 * (q : ℝ)) ≤ 1 - u := by linarith
      have h1u0 : 0 ≤ 1 - u := le_trans (by positivity) h1u
      have h1u_half : 1 - u ≤ 1 / 2 := by linarith
      have hsin_eq : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rw [hsin_eq]
      have hsin : 2 * (1 - u) ≤ Real.sin (Real.pi * (1 - u)) := by
        have h := Real.mul_le_sin (x := Real.pi * (1 - u)) (mul_nonneg Real.pi_pos.le h1u0)
          (by nlinarith [Real.pi_pos])
        have heq : 2 / Real.pi * (Real.pi * (1 - u)) = 2 * (1 - u) := by field_simp [Real.pi_pos.ne']
        linarith
      have habs : 2 * (1 - u) ≤ |Real.sin (Real.pi * (1 - u))| := hsin.trans (le_abs_self _)
      have h4 : 2 / (q : ℝ) ≤ 4 * (1 - u) := by
        have : 2 / (q : ℝ) = 4 * (1 / (2 * (q : ℝ))) := by field_simp [hqpos.ne']; ring
        linarith
      linarith
  have hprod : ‖∑ m ∈ Finset.range M, (E θ) ^ m‖ * (2 / (q : ℝ)) ≤ 2 := by
    calc ‖∑ m ∈ Finset.range M, (E θ) ^ m‖ * (2 / (q : ℝ))
        ≤ ‖∑ m ∈ Finset.range M, (E θ) ^ m‖ * ‖E θ - 1‖ :=
          mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
      _ = ‖(∑ m ∈ Finset.range M, (E θ) ^ m) * (E θ - 1)‖ := (norm_mul _ _).symm
      _ = ‖(E θ) ^ M - 1‖ := by rw [hgeom]
      _ ≤ 2 := hrhs
  have h2q : 0 < 2 / (q : ℝ) := by positivity
  have hdiv : ‖∑ m ∈ Finset.range M, (E θ) ^ m‖ ≤ 2 / (2 / (q : ℝ)) := (le_div_iff₀ h2q).mpr hprod
  have heq : 2 / (2 / (q : ℝ)) = (q : ℝ) := by field_simp [hqpos.ne']
  linarith

set_option maxHeartbeats 400000 in
theorem med_nondiv_avg_bound {X P D M X₀ : ℕ}
    (hP1 : 1 ≤ P) (hQ_le : Q X ≤ P) (hDPX : 2 * D * P ≤ X) (hPX : 2 * P ≤ X) (hM1 : 1 ≤ M) :
    ‖∑ m ∈ Finset.range M, ∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D),
        modelTerm X P p.1 p.2 (X₀ + D * m)‖ / (M : ℝ) ≤
      4 * (P : ℝ) ^ 3 * ((X : ℝ) + 1) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [Finset.sum_comm]
  refine div_le_div_of_nonneg_right ?_ hMpos.le
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D),
      ‖∑ m ∈ Finset.range M, modelTerm X P p.1 p.2 (X₀ + D * m)‖ ≤
        4 * (p.1 : ℝ) * ((X : ℝ) + 1) := by
    intro p hp
    obtain ⟨hp_med, hndvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq3, hqP, haq, hcop⟩ := mem_medPairs_iff.mp hp_med
    have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    let Δ₂ := (P : ℝ) / ((p.1 : ℝ) * (X : ℝ))
    let Δ₁ := (Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))
    have hΔ₂_half : Δ₂ ≤ 1 / 2 := by
      dsimp [Δ₂]; rw [div_le_iff₀ (mul_pos hqpos hXpos)]
      have h1 : 2 * (P : ℝ) ≤ (X : ℝ) := by exact_mod_cast hPX
      have h2 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (show 1 ≤ p.1 by omega)
      nlinarith
    have hΔ₁_le : Δ₁ ≤ Δ₂ := div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
    have hΔ₁_nonneg : 0 ≤ Δ₁ := by dsimp [Δ₁]; positivity
    -- Factor out constants and pull ∑_m inside the β-integral!
    let c₀ : ℂ := ((1 - K X ((p.2 : ℝ) / (p.1 : ℝ)) : ℝ) : ℂ) *
      ((ArithmeticFunction.moebius p.1 : ℂ) / (p.1.totient : ℂ)) ^ 2
    let G : ℝ → ℂ := fun β =>
      V X β * V X β * E (-(X₀ : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) *
        ∑ m ∈ Finset.range M, E (-((D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))
    have hcont_G : Continuous G := by
      dsimp [G]
      refine (((continuous_V X).mul (continuous_V X)).mul
        (continuous_E.comp (continuous_const.mul (continuous_const.add continuous_id)))).mul ?_
      exact continuous_sum_finset _ _ fun m _ =>
        continuous_E.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hsum_eq : (∑ m ∈ Finset.range M, modelTerm X P p.1 p.2 (X₀ + D * m)) =
        c₀ * ((∫ β in (-Δ₂)..Δ₂, G β) - if p.1 ≤ Q X then ∫ β in (-Δ₁)..Δ₁, G β else 0) := by
      have hstep : ∀ a_int b_int : ℝ,
          (∑ m ∈ Finset.range M, E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            ∫ β in a_int..b_int, V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β)) =
          ∫ β in a_int..b_int, G β := by
        intro a_int b_int
        have hpull : ∀ m ∈ Finset.range M,
            E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in a_int..b_int, V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β)) =
            ∫ β in a_int..b_int,
              V X β * V X β * E (-(X₀ : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) *
                E (-((D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) := by
          intro m _
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun β _ => ?_
          have hE : E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              E (-((X₀ + D * m : ℕ) : ℝ) * β) =
              E (-(X₀ : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) *
              E (-((D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) := by
            rw [← E_add, ← E_add]; congr 1; push_cast; ring
          calc E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
                  (V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β))
              = V X β * V X β *
                  (E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
                   E (-((X₀ + D * m : ℕ) : ℝ) * β)) := by ring
            _ = _ := by rw [hE]; ring
        rw [Finset.sum_congr rfl hpull, ← intervalIntegral_sum_finset]
        · refine intervalIntegral.integral_congr fun β _ => ?_
          dsimp [G]; rw [Finset.mul_sum]
        · intro m _
          exact (((continuous_V X).mul (continuous_V X)).mul
            (continuous_E.comp (continuous_const.mul (continuous_const.add continuous_id)))).mul
            (continuous_E.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.intervalIntegrable _ _
      unfold modelTerm V_arc_int
      have hfactor : ∀ m : ℕ,
          ((1 - K X ((p.2 : ℝ) / (p.1 : ℝ)) : ℝ) : ℂ) *
            ((ArithmeticFunction.moebius p.1 : ℂ) / (p.1.totient : ℂ)) ^ 2 *
            E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            ((∫ β in (-(P : ℝ) / ((p.1 : ℝ) * (X : ℝ)))..((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))),
                V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β)) -
              if p.1 ≤ Q X then
                ∫ β in (-(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)))..((Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))),
                  V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β)
              else 0) =
          c₀ * (E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β)) -
            if p.1 ≤ Q X then
              E (-((X₀ + D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
                (∫ β in (-Δ₁)..Δ₁, V X β * V X β * E (-((X₀ + D * m : ℕ) : ℝ) * β))
            else 0) := by
        intro m; dsimp [c₀, Δ₂, Δ₁]
        rw [show -(P : ℝ) / ((p.1 : ℝ) * (X : ℝ)) = -((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) by ring,
          show -(Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ)) = -((Q X : ℝ) / ((p.1 : ℝ) * (X : ℝ))) by ring]
        split_ifs <;> ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hstep (-Δ₂) Δ₂]
      by_cases hqQ : p.1 ≤ Q X
      · simp only [ite_eq_left hqQ]; rw [hstep (-Δ₁) Δ₁]
      · simp [hqQ]
    rw [hsum_eq, norm_mul]
    have hc₀ : ‖c₀‖ ≤ 2 := by
      dsimp [c₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_div,
        Complex.norm_intCast, Complex.norm_natCast]
      have hφ1 : (1 : ℝ) ≤ (p.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hμ1 : |(ArithmeticFunction.moebius p.1 : ℝ)| / (p.1.totient : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr ((abs_moebius_le_one_local p.1).trans hφ1)
      have hμ2 : (|(ArithmeticFunction.moebius p.1 : ℝ)| / (p.1.totient : ℝ)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (by positivity) hμ1 2; simpa using this
      calc |1 - K X ((p.2 : ℝ) / (p.1 : ℝ))| * (|(ArithmeticFunction.moebius p.1 : ℝ)| / (p.1.totient : ℝ)) ^ 2
          ≤ 2 * 1 := mul_le_mul (abs_one_sub_K_le_two X _) hμ2 (by positivity) (by norm_num)
        _ = 2 := mul_one 2
    have hpt_G : ∀ β : ℝ, |β| ≤ Δ₂ → ‖G β‖ ≤ (p.1 : ℝ) * ‖V X β‖ ^ 2 := by
      intro β hβ
      have hDβ : (D : ℝ) * |β| ≤ 1 / (2 * (p.1 : ℝ)) := by
        calc (D : ℝ) * |β| ≤ (D : ℝ) * ((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg D)
          _ ≤ 1 / (2 * (p.1 : ℝ)) := by
              rw [show (D : ℝ) * ((P : ℝ) / ((p.1 : ℝ) * (X : ℝ))) =
                  ((D : ℝ) * (P : ℝ)) / ((p.1 : ℝ) * (X : ℝ)) by ring,
                div_le_div_iff₀ (mul_pos hqpos hXpos) (by positivity)]
              have hDPX' : 2 * (D : ℝ) * (P : ℝ) ≤ (X : ℝ) := by exact_mod_cast hDPX
              have := mul_le_mul_of_nonneg_left hDPX' hqpos.le
              linarith
      dsimp [G]
      rw [norm_mul, norm_mul, norm_mul, E_norm, mul_one, ← sq]
      calc ‖V X β‖ ^ 2 * ‖∑ m ∈ Finset.range M, E (-((D * m : ℕ) : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖
          ≤ ‖V X β‖ ^ 2 * (p.1 : ℝ) :=
            mul_le_mul_of_nonneg_left (geom_sum_E_nondiv hq3 hcop hndvd hDβ) (sq_nonneg _)
        _ = (p.1 : ℝ) * ‖V X β‖ ^ 2 := mul_comm _ _
    -- Bound ‖(∫_{-Δ₂}^{Δ₂} G) - if q ≤ Q then (∫_{-Δ₁}^{Δ₁} G) else 0‖ ≤ 2 * p.1 * (X + 1)!
    have hint_le : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₂ →
        ‖∫ β in (-Δ)..Δ, G β‖ ≤ (p.1 : ℝ) * ((X : ℝ) + 1) := by
      intro Δ hΔ0 hΔ2
      have hΔhalf : Δ ≤ 1 / 2 := hΔ2.trans hΔ₂_half
      have hcont_V2 : Continuous (fun β : ℝ => ‖V X β‖ ^ 2) := (continuous_V X).norm.pow 2
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      calc (∫ β in (-Δ)..Δ, ‖G β‖)
          ≤ ∫ β in (-Δ)..Δ, (p.1 : ℝ) * ‖V X β‖ ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_G.norm.intervalIntegrable _ _)
              ((hcont_V2.intervalIntegrable _ _).const_mul (p.1 : ℝ)) fun β hβ =>
                hpt_G β (abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
        _ = (p.1 : ℝ) * ∫ β in (-Δ)..Δ, ‖V X β‖ ^ 2 := intervalIntegral.integral_const_mul _ _
        _ ≤ (p.1 : ℝ) * ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖V X β‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hqpos.le
            have ha := intervalIntegral.integral_add_adjacent_intervals
              (hcont_V2.intervalIntegrable (μ := volume) (-1 / 2) (-Δ)) (hcont_V2.intervalIntegrable (μ := volume) (-Δ) Δ)
            have hb := intervalIntegral.integral_add_adjacent_intervals
              (hcont_V2.intervalIntegrable (μ := volume) (-1 / 2) Δ) (hcont_V2.intervalIntegrable (μ := volume) Δ (1 / 2))
            have hL : 0 ≤ ∫ β in (-1 / 2 : ℝ)..(-Δ), ‖V X β‖ ^ 2 :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
            have hR : 0 ≤ ∫ β in Δ..(1 / 2 : ℝ), ‖V X β‖ ^ 2 :=
              intervalIntegral.integral_nonneg hΔhalf fun _ _ => sq_nonneg _
            linarith
        _ = (p.1 : ℝ) * ((X : ℝ) + 1) := by rw [parseval_V_symm]
    have hdiff_G : ‖(∫ β in (-Δ₂)..Δ₂, G β) - if p.1 ≤ Q X then ∫ β in (-Δ₁)..Δ₁, G β else 0‖ ≤
        2 * (p.1 : ℝ) * ((X : ℝ) + 1) := by
      by_cases hqQ : p.1 ≤ Q X
      · rw [ite_eq_left hqQ]
        calc ‖(∫ β in (-Δ₂)..Δ₂, G β) - (∫ β in (-Δ₁)..Δ₁, G β)‖
            ≤ ‖∫ β in (-Δ₂)..Δ₂, G β‖ + ‖∫ β in (-Δ₁)..Δ₁, G β‖ := norm_sub_le _ _
          _ ≤ (p.1 : ℝ) * ((X : ℝ) + 1) + (p.1 : ℝ) * ((X : ℝ) + 1) :=
              (add_le_add (hint_le Δ₂ (by positivity) le_rfl) (hint_le Δ₁ hΔ₁_nonneg hΔ₁_le))
          _ = 2 * (p.1 : ℝ) * ((X : ℝ) + 1) := by ring
      · rw [ite_eq_right hqQ, sub_zero]
        have := hint_le Δ₂ (by positivity) le_rfl
        have hnon : 0 ≤ (p.1 : ℝ) * ((X : ℝ) + 1) := by positivity
        linarith
    calc ‖c₀‖ * ‖(∫ β in (-Δ₂)..Δ₂, G β) - if p.1 ≤ Q X then ∫ β in (-Δ₁)..Δ₁, G β else 0‖
        ≤ 2 * (2 * (p.1 : ℝ) * ((X : ℝ) + 1)) :=
          mul_le_mul hc₀ hdiff_G (norm_nonneg _) (by norm_num)
      _ = 4 * (p.1 : ℝ) * ((X : ℝ) + 1) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hle_const : ∀ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D),
      4 * (p.1 : ℝ) * ((X : ℝ) + 1) ≤ 4 * (P : ℝ) * ((X : ℝ) + 1) := by
    intro p hp
    have hqP : p.1 ≤ P := (mem_medPairs_iff.mp (Finset.mem_filter.mp hp).1).2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hqP) (by norm_num)) (by positivity)
  have hcard : (((medPairs P).filter (fun p => ¬ p.1 ∣ D)).card : ℝ) ≤ (P : ℝ) ^ 2 := by
    have h1 : ((medPairs P).filter (fun p => ¬ p.1 ∣ D)).card ≤ (medPairs P).card :=
      Finset.card_filter_le _ _
    have h2 : (medPairs P).card ≤ P ^ 2 := by
      unfold medPairs
      refine Finset.card_biUnion_le.trans ?_
      calc (∑ q ∈ Finset.Icc 3 P, (((Finset.range q).filter (fun a => a.Coprime q)).image fun a => (q, a)).card)
          ≤ ∑ _q ∈ Finset.Icc 3 P, P := Finset.sum_le_sum fun q hq =>
            (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
              (by rw [Finset.card_range]; exact (Finset.mem_Icc.mp hq).2)
        _ = (Finset.Icc 3 P).card * P := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P * P := Nat.mul_le_mul_right P (by rw [Nat.card_Icc]; omega)
        _ = P ^ 2 := (sq P).symm
    exact_mod_cast (h1.trans h2)
  calc (∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D), 4 * (p.1 : ℝ) * ((X : ℝ) + 1))
      ≤ ∑ _p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D), 4 * (P : ℝ) * ((X : ℝ) + 1) :=
        Finset.sum_le_sum hle_const
    _ = (((medPairs P).filter (fun p => ¬ p.1 ∣ D)).card : ℝ) * (4 * (P : ℝ) * ((X : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P : ℝ) ^ 2 * (4 * (P : ℝ) * ((X : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * (P : ℝ) ^ 3 * ((X : ℝ) + 1) := by ring

lemma totient_ge_two {q : ℕ} (hq3 : 3 ≤ q) : 2 ≤ q.totient := by
  have h1 : 1 ∈ (Finset.range q).filter (fun a => q.Coprime a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_right q⟩
  have h2 : q - 1 ∈ (Finset.range q).filter (fun a => q.Coprime a) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hcop : Nat.Coprime (q - 1) q := by
      have : q = (q - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.symm
  have hsub : ({1, q - 1} : Finset ℕ) ⊆ (Finset.range q).filter (fun a => q.Coprime a) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : (1 : ℕ) ≠ q - 1 := by omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  rwa [← Nat.totient_eq_card_coprime] at hcard

set_option maxHeartbeats 600000 in
theorem med_div_lower_bound {X P D H n : ℕ} {S_all T_tail : ℝ}
    (hD_pos : 1 ≤ D) (hD_sq : Squarefree D) (hDn : D ∣ n)
    (hXn : X ≤ n) (hnH : n ≤ X + H) (hH100 : 100 * H ≤ X)
    (h200D : 200 * D ≤ P) (hQ3 : 3 ≤ Q X) (hQ_le : Q X ≤ P) (h2P_X : 2 * P ≤ X)
    (hS_all : (∑ d ∈ D.divisors, (1 : ℝ) / (d.totient : ℝ)) ≤ S_all)
    (hT_tail : T_tail ≤ ∑ d ∈ D.divisors.filter (fun d => Q X < d), (1 : ℝ) / (d.totient : ℝ))
    (_hT0 : 0 ≤ T_tail)
    (hRamPow2 : ∀ {q : ℕ}, 1 ≤ q → Squarefree q → ∀ j : ℕ,
      ‖∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          E (((2 ^ (j + 1) * a : ℕ) : ℝ) / (q : ℝ))‖ ≤ 1) :
    (9 / 20 : ℝ) * (X : ℝ) * T_tail - ((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * S_all) ≤
      (∑ p ∈ (medPairs P).filter (fun p => p.1 ∣ D), modelTerm X P p.1 p.2 n).re := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hn2X : n ≤ 2 * X := by omega
  -- Group (medPairs P).filter (fun p => p.1 ∣ D) by q ∈ D.divisors.filter (fun q => 3 ≤ q)!
  let D3 := D.divisors.filter (fun q => 3 ≤ q)
  have hD3_leP : ∀ q ∈ D3, q ≤ P := by
    intro q hq
    have hdvd : q ∣ D := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
  have hgrp : (medPairs P).filter (fun p => p.1 ∣ D) =
      D3.biUnion fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image fun a => (q, a) := by
    ext ⟨q, a⟩
    simp only [Finset.mem_filter, mem_medPairs_iff, Finset.mem_biUnion, D3, Nat.mem_divisors,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hq3, _, haq, hcop⟩, hqD⟩
      exact ⟨q, ⟨⟨hqD, by omega⟩, hq3⟩, a, ⟨haq, hcop⟩, rfl⟩
    · rintro ⟨q', ⟨⟨hq'D, _⟩, hq'3⟩, a', ⟨ha'q', hcop'⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨⟨hq'3, (Nat.le_of_dvd (by omega) hq'D).trans (by omega), ha'q', hcop'⟩, hq'D⟩
  have hdisj : Set.PairwiseDisjoint (↑D3 : Set ℕ)
      (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image fun a => (q, a)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Prod.fst h2).symm
  rw [hgrp, Finset.sum_biUnion hdisj, Complex.re_sum]
  -- Evaluate the inner sum for each q ∈ D3!
  let w_q : ℕ → ℝ := fun q =>
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), (1 - K X ((a : ℝ) / (q : ℝ)))) /
      ((q.totient : ℝ) ^ 2)
  have hinner : ∀ q ∈ D3,
      (∑ p ∈ ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a)),
          modelTerm X P p.1 p.2 n).re = w_q q * (V_arc_int X P q n).re := by
    intro q hq
    have hqD : q ∣ D := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hqsq : Squarefree q := hD_sq.squarefree_of_dvd hqD
    have hqn : q ∣ n := hqD.trans hDn
    have hμ2 : (ArithmeticFunction.moebius q : ℂ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hqsq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hE1 : ∀ a : ℕ, E (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) = 1 := by
      intro a
      obtain ⟨m, rfl⟩ := hqn
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have heq : -((q * m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) = -(((m * a : ℕ) : ℝ)) := by
        push_cast; field_simp [hq0]
      rw [heq, E_neg, E_nat, inv_one]
    have hinj : ∀ a₁ ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∀ a₂ ∈ (Finset.range q).filter (fun a => a.Coprime q), (q, a₁) = (q, a₂) → a₁ = a₂ :=
      fun _ _ _ _ h => (Prod.mk.inj h).2
    rw [Finset.sum_image hinj]
    have hsimp : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        modelTerm X P q a n =
        (((1 - K X ((a : ℝ) / (q : ℝ))) / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) * V_arc_int X P q n := by
      intro a _
      unfold modelTerm
      rw [div_pow, hμ2, hE1 a, mul_one]
      push_cast; ring
    rw [Finset.sum_congr rfl hsimp, ← Finset.sum_mul]
    have hcast : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (((1 - K X ((a : ℝ) / (q : ℝ))) / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ)) = (w_q q : ℂ) := by
      dsimp [w_q]; rw [Finset.sum_div]; push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.sum_congr rfl hinner]
  -- Bound w_q q ∈ [1 / (2 φ(q)), 2 / φ(q)] for every q ∈ D3!
  have hw_bounds : ∀ q ∈ D3,
      1 / (2 * (q.totient : ℝ)) ≤ w_q q ∧ w_q q ≤ 2 / (q.totient : ℝ) := by
    intro q hq
    have hqD : q ∣ D := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hqsq : Squarefree q := hD_sq.squarefree_of_dvd hqD
    have hφ2 : (2 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast totient_ge_two hq3
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by linarith
    have hcard : (((Finset.range q).filter (fun a => a.Coprime q)).card : ℝ) = (q.totient : ℝ) := by
      have heq : (Finset.range q).filter (fun a => a.Coprime q) =
          (Finset.range q).filter (fun a => q.Coprime a) := by
        ext a; simp only [Finset.mem_filter, Nat.coprime_comm]
      rw [heq, ← Nat.totient_eq_card_coprime]
    have hK_sum : |∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), K X ((a : ℝ) / (q : ℝ))| ≤ 1 := by
      unfold K
      rw [← Finset.sum_div, Finset.sum_comm]
      have hLpos : (0 : ℝ) < (L X : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      rw [abs_div, abs_of_pos hLpos, div_le_one hLpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_le : ∀ j ∈ Finset.range (L X),
          |∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((a : ℝ) / (q : ℝ)))| ≤ 1 := by
        intro j _
        have hre : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((a : ℝ) / (q : ℝ)))) =
            (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              E (((2 ^ (j + 1) * a : ℕ) : ℝ) / (q : ℝ))).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold E; rw [Complex.exp_ofReal_mul_I_re]; congr 1; push_cast; ring
        rw [hre]
        exact (Complex.abs_re_le_norm _).trans (hRamPow2 (by omega) hqsq j)
      calc (∑ j ∈ Finset.range (L X), |∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), _|)
          ≤ ∑ _j ∈ Finset.range (L X), (1 : ℝ) := Finset.sum_le_sum hj_le
        _ = (L X : ℝ) := by simp
    have h1_sum : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), (1 - K X ((a : ℝ) / (q : ℝ)))) =
        (q.totient : ℝ) - ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), K X ((a : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hK_abs := abs_le.mp hK_sum
    dsimp [w_q]; rw [h1_sum]
    constructor
    · rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hφpos)]
      nlinarith only [hφ2, hK_abs.2]
    · rw [div_le_div_iff₀ (sq_pos_of_pos hφpos) hφpos]
      nlinarith only [hφ2, hK_abs.1]
  -- Split D3 into full arcs (Q X < q) and skirt arcs (q ≤ Q X)!
  let D_full := D3.filter (fun q => Q X < q)
  let D_skirt := D3.filter (fun q => ¬ Q X < q)
  rw [← Finset.sum_filter_add_sum_filter_not D3 (fun q => Q X < q)]
  -- Full arcs lower bound:
  have hfull_eq : D_full = D.divisors.filter (fun d => Q X < d) := by
    ext q; simp only [D_full, D3, Finset.mem_filter]; constructor
    · rintro ⟨⟨hq, _⟩, hgt⟩; exact ⟨hq, hgt⟩
    · rintro ⟨hq, hgt⟩; exact ⟨⟨hq, by omega⟩, hgt⟩
  have hfull_lb : (9 / 20 : ℝ) * (X : ℝ) * T_tail ≤ ∑ q ∈ D_full, w_q q * (V_arc_int X P q n).re := by
    have hterm : ∀ q ∈ D_full, (9 / 20 : ℝ) * (X : ℝ) * (1 / (q.totient : ℝ)) ≤
        w_q q * (V_arc_int X P q n).re := by
      intro q hq
      have hq3_mem : q ∈ D3 := (Finset.mem_filter.mp hq).1
      have hgt : Q X < q := (Finset.mem_filter.mp hq).2
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq3_mem).2
      have hqD : q ∣ D := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq3_mem).1
      have hqleD : q ≤ D := Nat.le_of_dvd (by omega) hqD
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hV_eq : V_arc_int X P q n =
          ∫ β in (-((P : ℝ) / ((q : ℝ) * (X : ℝ))))..((P : ℝ) / ((q : ℝ) * (X : ℝ))),
            V X β * V X β * E (-(n : ℝ) * β) := by
        unfold V_arc_int
        rw [ite_eq_right (by omega : ¬ q ≤ Q X), sub_zero,
          show -(P : ℝ) / ((q : ℝ) * (X : ℝ)) = -((P : ℝ) / ((q : ℝ) * (X : ℝ))) by ring]
      rw [hV_eq]
      let Δ₂ := (P : ℝ) / ((q : ℝ) * (X : ℝ))
      have hΔ₂_pos : 0 < Δ₂ := by dsimp [Δ₂]; positivity
      have hΔ₂_half : Δ₂ ≤ 1 / 2 := by
        dsimp [Δ₂]; rw [div_le_iff₀ (mul_pos hqpos hXpos)]
        have h1 : 2 * (P : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2P_X
        have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        nlinarith
      have htail := (abs_le.mp (V_tail_bound hXn hn2X hΔ₂_pos hΔ₂_half)).1
      have hinv : 1 / (2 * Δ₂) ≤ (X : ℝ) / 400 := by
        have heq : 1 / (2 * Δ₂) = (q : ℝ) * (X : ℝ) / (2 * (P : ℝ)) := by
          dsimp [Δ₂]; field_simp [hqpos.ne', hXpos.ne', hPpos.ne']
        rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h200 : 200 * (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 200 * q ≤ P by omega)
        nlinarith only [h200, hXpos]
      have hcast : ((2 * X + 1 - n : ℕ) : ℝ) = 2 * (X : ℝ) + 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega : n ≤ 2 * X + 1)]; push_cast; ring
      have hn_le : (n : ℝ) ≤ (X : ℝ) + (X : ℝ) / 100 := by
        have h1 : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hnH
        have h2 : 100 * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hH100
        linarith
      have hVre : (9 / 10 : ℝ) * (X : ℝ) ≤
          (∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)).re := by
        rw [hcast] at htail; linarith
      have hw_lo := (hw_bounds q hq3_mem).1
      calc (9 / 20 : ℝ) * (X : ℝ) * (1 / (q.totient : ℝ))
          = (1 / (2 * (q.totient : ℝ))) * ((9 / 10 : ℝ) * (X : ℝ)) := by ring
        _ ≤ w_q q * (∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)).re :=
            mul_le_mul hw_lo hVre (by positivity) (le_trans (by positivity) hw_lo)
    calc (9 / 20 : ℝ) * (X : ℝ) * T_tail
        ≤ (9 / 20 : ℝ) * (X : ℝ) * ∑ q ∈ D_full, (1 : ℝ) / (q.totient : ℝ) := by
          rw [hfull_eq]; exact mul_le_mul_of_nonneg_left hT_tail (by positivity)
      _ = ∑ q ∈ D_full, (9 / 20 : ℝ) * (X : ℝ) * (1 / (q.totient : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ D_full, w_q q * (V_arc_int X P q n).re := Finset.sum_le_sum hterm
  -- Skirt arcs lower bound:
  have hskirt_lb : -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * S_all) ≤
      ∑ q ∈ D_skirt, w_q q * (V_arc_int X P q n).re := by
    have hterm : ∀ q ∈ D_skirt,
        -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * (1 / (q.totient : ℝ))) ≤
          w_q q * (V_arc_int X P q n).re := by
      intro q hq
      have hq3_mem : q ∈ D3 := (Finset.mem_filter.mp hq).1
      have hleQ : q ≤ Q X := by have := (Finset.mem_filter.mp hq).2; omega
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq3_mem).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      let Δ₂ := (P : ℝ) / ((q : ℝ) * (X : ℝ))
      let Δ₁ := (Q X : ℝ) / ((q : ℝ) * (X : ℝ))
      have hΔ₂_pos : 0 < Δ₂ := by dsimp [Δ₂]; positivity
      have hΔ₂_half : Δ₂ ≤ 1 / 2 := by
        dsimp [Δ₂]; rw [div_le_iff₀ (mul_pos hqpos hXpos)]
        have h1 : 2 * (P : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2P_X
        have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        nlinarith
      have hΔ₁_le : Δ₁ ≤ Δ₂ := div_le_div_of_nonneg_right (by exact_mod_cast hQ_le) (by positivity)
      have hV_eq : V_arc_int X P q n =
          (∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)) -
          (∫ β in (-Δ₁)..Δ₁, V X β * V X β * E (-(n : ℝ) * β)) := by
        unfold V_arc_int
        rw [ite_eq_left hleQ,
          show -(P : ℝ) / ((q : ℝ) * (X : ℝ)) = -Δ₂ by dsimp [Δ₂]; ring,
          show -(Q X : ℝ) / ((q : ℝ) * (X : ℝ)) = -Δ₁ by dsimp [Δ₁]; ring]
      rw [hV_eq]
      have hsk := V_skirt_lower hXn hn2X (by dsimp [Δ₁]; positivity) (hΔ₁_le.trans hΔ₂_half) hΔ₂_pos hΔ₂_half
      have hinv : 1 / (2 * Δ₂) ≤ (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ)) := by
        have heq : 1 / (2 * Δ₂) = (q : ℝ) * (X : ℝ) / (2 * (P : ℝ)) := by
          dsimp [Δ₂]; field_simp [hqpos.ne', hXpos.ne', hPpos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hleQ) hXpos.le) (by positivity)
      have hn_le : (n : ℝ) - (X : ℝ) ≤ (H : ℝ) := by
        have : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hnH
        linarith
      have hre_ge : -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) ≤
          ((∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)) -
           (∫ β in (-Δ₁)..Δ₁, V X β * V X β * E (-(n : ℝ) * β))).re := by linarith
      obtain ⟨hw_lo, hw_hi⟩ := hw_bounds q hq3_mem
      have hw0 : 0 ≤ w_q q := le_trans (by positivity) hw_lo
      have hB0 : 0 ≤ (H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ)) := by positivity
      calc -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * (1 / (q.totient : ℝ)))
          = (2 / (q.totient : ℝ)) * (-((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ)))) := by ring
        _ ≤ w_q q * (-((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ)))) := by
            have := mul_le_mul_of_nonneg_right hw_hi hB0; linarith
        _ ≤ w_q q * ((∫ β in (-Δ₂)..Δ₂, V X β * V X β * E (-(n : ℝ) * β)) -
              (∫ β in (-Δ₁)..Δ₁, V X β * V X β * E (-(n : ℝ) * β))).re :=
            mul_le_mul_of_nonneg_left hre_ge hw0
    have hsub : D_skirt ⊆ D.divisors :=
      fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hsum_le : (∑ q ∈ D_skirt, (1 : ℝ) / (q.totient : ℝ)) ≤ S_all :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hS_all
    have hB0 : 0 ≤ (H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ)) := by positivity
    calc -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * S_all)
        ≤ -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) *
            (2 * ∑ q ∈ D_skirt, (1 : ℝ) / (q.totient : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)) hB0
          linarith
      _ = ∑ q ∈ D_skirt, -((H : ℝ) + (Q X : ℝ) * (X : ℝ) / (2 * (P : ℝ))) * (2 * (1 / (q.totient : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ q ∈ D_skirt, w_q q * (V_arc_int X P q n).re := Finset.sum_le_sum hterm
  linarith

-- ============================================================================
-- 8. Section 4d: Parameter Choice & Final Refutation Theorem
-- ============================================================================

private lemma exp_dominates_pow (a : ℝ) (ha : 0 < a) (C : ℝ) (d : ℕ) :
    ∀ᶠ z : ℕ in atTop, C * (z : ℝ) ^ d ≤ Real.exp (a * (z : ℝ)) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_id.const_mul_atTop ha)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < a ^ d / max |C| 1 by positivity))
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [hnat, eventually_ge_atTop 1] with z hz hz1
  simp only [Function.comp_def, id_eq] at hz
  have hC : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  have hM : 0 < max |C| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_d : 0 < a ^ d := pow_pos ha d
  rw [mul_pow, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)] at hz
  have hdiv : a ^ d * (z : ℝ) ^ d < a ^ d * (Real.exp (a * (z : ℝ)) / max |C| 1) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hz
  have hzd : (z : ℝ) ^ d < Real.exp (a * (z : ℝ)) / max |C| 1 := lt_of_mul_lt_mul_left hdiv ha_d.le
  have hmul : max |C| 1 * (z : ℝ) ^ d < Real.exp (a * (z : ℝ)) := by
    have := (lt_div_iff₀ hM).mp hzd; linarith
  calc C * (z : ℝ) ^ d ≤ max |C| 1 * (z : ℝ) ^ d := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ Real.exp (a * (z : ℝ)) := hmul.le

private def k_of (z : ℕ) : ℕ := z ^ 9
private def X_of (z : ℕ) : ℕ := 2 ^ (k_of z)
private def H_of (z : ℕ) : ℕ := X_of z / (k_of z) ^ 10
private noncomputable def P_of (z : ℕ) : ℕ := Nat.floor (Real.exp (5 * (z : ℝ) ^ 3))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
private lemma choose_refutation_z
    (D_fn : ℕ → ℕ)
    (hD_pos : ∀ z, 1 ≤ D_fn z)
    (hD_le : ∀ z, (D_fn z : ℝ) ≤ Real.exp (2 * ((z ^ 3 : ℕ) : ℝ)))
    (Z₀ N_target X_maj X_v : ℕ) {c_pnt : ℝ} (hc_pnt : 0 < c_pnt) :
    ∃ z : ℕ,
      Z₀ ≤ z ∧ 10 ≤ z ∧
      max N_target (max X_maj X_v) ≤ X_of z ∧
      2 ≤ P_of z ∧ 200 * D_fn z ≤ P_of z ∧ z ^ 18 ≤ P_of z ∧
      2 * (P_of z) ^ 3 < X_of z ∧ 2 * D_fn z * P_of z ≤ X_of z ∧
      4 * D_fn z ≤ H_of z ∧ 100 * H_of z ≤ X_of z ∧ H_of z + 2 < X_of z ∧
      2 * Real.sqrt (X_of z : ℝ) ≤ (H_of z : ℝ) ∧
      (P_of z : ℝ) ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X_of z : ℝ))) ∧
      (32 * (z ^ 18 : ℝ) ^ 2 * (H_of z : ℝ) +
        4 * ((k_of z : ℝ) ^ 4) * (H_of z : ℝ) * (Real.log (2 * (X_of z : ℝ))) ^ 2 +
        (8 / ((k_of z : ℝ) ^ 4)) * (X_of z : ℝ) * Real.log (2 * (X_of z : ℝ))) ≤ (X_of z : ℝ) / 100 ∧
      48 * Real.pi * (P_of z : ℝ) ^ 2 * Real.sqrt (X_of z : ℝ) ≤ (X_of z : ℝ) / 100 ∧
      (16 * Real.pi * (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) +
        16 * (P_of z : ℝ) ^ 2 * ((X_of z : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ))))) ≤ (X_of z : ℝ) / 100 ∧
      ((H_of z : ℝ) + ((z ^ 18 : ℕ) : ℝ) * (X_of z : ℝ) / (2 * (P_of z : ℝ))) * (2 * ((z ^ 3 : ℕ) : ℝ)) ≤ (X_of z : ℝ) / 100 ∧
      4 * (P_of z : ℝ) ^ 3 * ((X_of z : ℝ) + 1) / ((H_of z : ℝ) / (4 * (D_fn z : ℝ))) ≤ (X_of z : ℝ) / 100 ∧
      ((X_of z : ℝ) ^ (4 / 5 : ℝ) ≤ (X_of z : ℝ) / Real.sqrt (P_of z : ℝ) ∧
        2 * Real.sqrt (X_of z : ℝ) * Real.log (X_of z : ℝ) ≤ (X_of z : ℝ) / Real.sqrt (P_of z : ℝ)) ∧
      (8 / ((H_of z : ℝ) / (4 * (D_fn z : ℝ)))) *
        (50000 * (Real.log (X_of z : ℝ)) ^ 4 * ((X_of z : ℝ) / Real.sqrt (P_of z : ℝ))) ^ 2 *
        (X_of z : ℝ) * Real.log (X_of z : ℝ) ≤ ((X_of z : ℝ) / 100) ^ 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_e1 := exp_dominates_pow 1 zero_lt_one (max N_target (max X_maj X_v) + 100 : ℝ) 0
  have h_e2 := exp_dominates_pow 3 (by norm_num) (10 ^ 14 : ℝ) 180
  have h_e3 := exp_dominates_pow (c_pnt / 4) (by positivity) 1000 1
  have h_z_big : ∀ᶠ z : ℕ in atTop,
      max Z₀ 100 ≤ z ∧
      (1000 : ℝ) / c_pnt ≤ (z : ℝ) ∧
      (max N_target (max X_maj X_v) + 100 : ℝ) ≤ Real.exp (1 * (z : ℝ)) ∧
      (10 ^ 14 : ℝ) * (z : ℝ) ^ 180 ≤ Real.exp (3 * (z : ℝ)) ∧
      1000 * (z : ℝ) ^ 1 ≤ Real.exp ((c_pnt / 4) * (z : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max Z₀ 100),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1000 / c_pnt),
      h_e1, h_e2, h_e3] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, by simpa only [pow_zero, mul_one] using h3, h4, h5⟩
  obtain ⟨z, hz1, hz_c, he1, he2, he3⟩ := h_z_big.exists
  refine ⟨z, ?_⟩
  have hz100 : 100 ≤ z := (le_max_right _ _).trans hz1
  have hzZ₀ : Z₀ ≤ z := (le_max_left _ _).trans hz1
  have hzR : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz100
  have hDpos_nat : 1 ≤ D_fn z := hD_pos z
  have hz3_ge : (z : ℝ) ≤ (z : ℝ) ^ 3 := by nlinarith only [hzR, sq_nonneg (z : ℝ)]
  have hz4_ge : (z : ℝ) ^ 3 ≤ (z : ℝ) ^ 4 := by
    have : (z : ℝ) ^ 4 = (z : ℝ) ^ 3 * (z : ℝ) := by ring
    rw [this]; nlinarith only [hzR, pow_nonneg (show (0 : ℝ) ≤ (z : ℝ) by linarith) 3]
  have hz9_eq : (k_of z : ℝ) = (z : ℝ) ^ 9 := by unfold k_of; push_cast; rfl
  have hX_exp : (X_of z : ℝ) = Real.exp ((k_of z : ℝ) * Real.log 2) := by
    unfold X_of
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hX100 : 100 ≤ X_of z := by
    unfold X_of k_of
    calc 100 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (z ^ 9) := Nat.pow_le_pow_right (by norm_num)
          (by calc 7 ≤ 100 := by norm_num
                _ ≤ z := hz100
                _ ≤ z ^ 9 := Nat.le_self_pow (by norm_num) z)
  have hXpos_R : (0 : ℝ) < (X_of z : ℝ) := by exact_mod_cast (show 0 < X_of z by omega)
  have hX1_R : (1 : ℝ) ≤ (X_of z : ℝ) := by exact_mod_cast (show 1 ≤ X_of z by omega)
  have hlogX : Real.log (X_of z : ℝ) = (k_of z : ℝ) * Real.log 2 := by rw [hX_exp, Real.log_exp]
  have hX_ge_exp : Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) ≤ (X_of z : ℝ) := by
    rw [hX_exp, hz9_eq]; apply Real.exp_le_exp.mpr
    nlinarith only [hlog2, show 0 ≤ (z : ℝ) ^ 9 by positivity]
  have hlogX_le : Real.log (X_of z : ℝ) ≤ (z : ℝ) ^ 9 := by
    rw [hlogX, hz9_eq]; nlinarith only [hlog2_lt, show 0 ≤ (z : ℝ) ^ 9 by positivity]
  have hlog2X_le : Real.log (2 * (X_of z : ℝ)) ≤ 2 * (z : ℝ) ^ 9 := by
    rw [Real.log_mul (by norm_num) hXpos_R.ne', hlogX, hz9_eq]
    have hz9_1 : (1 : ℝ) ≤ (z : ℝ) ^ 9 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (z : ℝ))
    nlinarith only [hlog2_lt, hz9_1]
  have hsqrt_logX : (1 / 2 : ℝ) * (z : ℝ) ^ 4 ≤ Real.sqrt (Real.log (X_of z : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by rw [hlogX]; positivity), hlogX, hz9_eq]
    have hsq : ((1 / 2 : ℝ) * (z : ℝ) ^ 4) ^ 2 = (1 / 4 : ℝ) * (z : ℝ) ^ 8 := by ring
    rw [hsq]
    have hz8 : (z : ℝ) ^ 8 * 100 ≤ (z : ℝ) ^ 9 := by
      rw [show (z : ℝ) ^ 9 = (z : ℝ) ^ 8 * (z : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hzR (by positivity)
    nlinarith only [hlog2, hz8, show 0 ≤ (z : ℝ) ^ 8 by positivity]
  have hz3_100 : (1000000 : ℝ) ≤ (z : ℝ) ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ (z : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hzR 3
    norm_num at this; exact this
  have hz9_ge_z3 : 1000000 * (z : ℝ) ^ 3 ≤ (z : ℝ) ^ 9 := by
    have h6 : (1000000 : ℝ) ≤ (z : ℝ) ^ 6 := by
      have : (z : ℝ) ^ 6 = ((z : ℝ) ^ 3) ^ 2 := by ring
      rw [this]; nlinarith only [hz3_100]
    have : (z : ℝ) ^ 9 = (z : ℝ) ^ 6 * (z : ℝ) ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have hD_exp : (D_fn z : ℝ) ≤ Real.exp (2 * (z : ℝ) ^ 3) := by simpa using hD_le z
  have hP_le_exp : (P_of z : ℝ) ≤ Real.exp (5 * (z : ℝ) ^ 3) := Nat.floor_le (Real.exp_pos _).le
  have hP_ge_half : (1 / 2 : ℝ) * Real.exp (5 * (z : ℝ) ^ 3) ≤ (P_of z : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp (5 * (z : ℝ) ^ 3))
    have he : (2 : ℝ) ≤ Real.exp (5 * (z : ℝ) ^ 3) := by
      have := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 5 * (z : ℝ) ^ 3 by linarith)
      linarith [Real.exp_one_gt_d9]
    unfold P_of; linarith
  have hExp3_big : (10 ^ 14 : ℝ) * (z : ℝ) ^ 180 ≤ Real.exp (3 * (z : ℝ) ^ 3) :=
    he2.trans (Real.exp_le_exp.mpr (by linarith))
  have hX_big_target : max N_target (max X_maj X_v) ≤ X_of z := by
    have h1 : ((max N_target (max X_maj X_v) : ℕ) : ℝ) ≤ (X_of z : ℝ) := by
      calc ((max N_target (max X_maj X_v) : ℕ) : ℝ) ≤ Real.exp (1 * (z : ℝ)) := by linarith
        _ ≤ Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (X_of z : ℝ) := hX_ge_exp
    exact_mod_cast h1
  have hP2 : 2 ≤ P_of z := by
    have : (2 : ℝ) ≤ (P_of z : ℝ) := by
      have h1 : (4 : ℝ) ≤ Real.exp (5 * (z : ℝ) ^ 3) := by
        have := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 5 * (z : ℝ) ^ 3 by linarith)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h2, Real.exp_one_gt_d9]
      linarith
    exact_mod_cast this
  have hPpos_R : (0 : ℝ) < (P_of z : ℝ) := by exact_mod_cast (show 0 < P_of z by omega)
  have hDpos_R : (0 : ℝ) < (D_fn z : ℝ) := by exact_mod_cast hDpos_nat
  have h200D : 200 * D_fn z ≤ P_of z := by
    have : (200 * D_fn z : ℝ) ≤ (P_of z : ℝ) := by
      have h400 : (400 : ℝ) ≤ Real.exp (3 * (z : ℝ) ^ 3) := by
        have hz180 : (1 : ℝ) ≤ (z : ℝ) ^ 180 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (z : ℝ))
        nlinarith only [hExp3_big, hz180]
      calc (200 * D_fn z : ℝ) ≤ 200 * Real.exp (2 * (z : ℝ) ^ 3) := by linarith
        _ = (1 / 2 : ℝ) * (400 * Real.exp (2 * (z : ℝ) ^ 3)) := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.exp (3 * (z : ℝ) ^ 3) * Real.exp (2 * (z : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h400 (Real.exp_pos _).le) (by norm_num)
        _ = (1 / 2 : ℝ) * Real.exp (5 * (z : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (P_of z : ℝ) := hP_ge_half
    exact_mod_cast this
  have hz18_P : z ^ 18 ≤ P_of z := by
    have : ((z ^ 18 : ℕ) : ℝ) ≤ (P_of z : ℝ) := by
      have hz18 : (z : ℝ) ^ 18 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hz18_0 : (0 : ℝ) ≤ (z : ℝ) ^ 18 := by positivity
      have h1 : (z : ℝ) ^ 18 ≤ (1 / 2 : ℝ) * Real.exp (3 * (z : ℝ) ^ 3) := by linarith
      have h2 : Real.exp (3 * (z : ℝ) ^ 3) ≤ Real.exp (5 * (z : ℝ) ^ 3) :=
        Real.exp_le_exp.mpr (by linarith)
      push_cast; linarith
    exact_mod_cast this
  have h2P3_X : 2 * (P_of z) ^ 3 < X_of z := by
    have : (2 * (P_of z) ^ 3 : ℝ) < (X_of z : ℝ) := by
      have hP3 : (P_of z : ℝ) ^ 3 ≤ Real.exp (15 * (z : ℝ) ^ 3) := by
        calc (P_of z : ℝ) ^ 3 ≤ (Real.exp (5 * (z : ℝ) ^ 3)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le_exp 3
          _ = Real.exp (15 * (z : ℝ) ^ 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hlt : 2 * Real.exp (15 * (z : ℝ) ^ 3) < Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc 2 * Real.exp (15 * (z : ℝ) ^ 3)
            < Real.exp 1 * Real.exp (15 * (z : ℝ) ^ 3) :=
              mul_lt_mul_of_pos_right h2e (Real.exp_pos _)
          _ = Real.exp (1 + 15 * (z : ℝ) ^ 3) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact_mod_cast this
  have h2DP_X : 2 * D_fn z * P_of z ≤ X_of z := by
    have hDP : D_fn z ≤ P_of z := by omega
    have hle : 2 * D_fn z * P_of z ≤ 2 * (P_of z) ^ 3 := by
      calc 2 * D_fn z * P_of z ≤ 2 * P_of z * P_of z := by gcongr
        _ ≤ 2 * P_of z * P_of z * P_of z := Nat.le_mul_of_pos_right _ (by omega)
        _ = 2 * (P_of z) ^ 3 := by ring
    omega
  have hk10_eq : (((k_of z) ^ 10 : ℕ) : ℝ) = (z : ℝ) ^ 90 := by unfold k_of; push_cast; ring
  have hk10_pos : 0 < (k_of z) ^ 10 := by unfold k_of; positivity
  have hX_div_k10 : (X_of z : ℝ) / ((z : ℝ) ^ 90) - 1 ≤ (H_of z : ℝ) := by
    have hfl : (X_of z : ℝ) / (((k_of z) ^ 10 : ℕ) : ℝ) - 1 ≤ (H_of z : ℝ) := by
      unfold H_of
      have hlt : X_of z < (k_of z) ^ 10 * (X_of z / (k_of z) ^ 10 + 1) := Nat.lt_mul_div_succ _ hk10_pos
      have hltR : (X_of z : ℝ) < (((k_of z) ^ 10 : ℕ) : ℝ) * (((X_of z / (k_of z) ^ 10 : ℕ) : ℝ) + 1) := by
        exact_mod_cast hlt
      have hkRpos : (0 : ℝ) < (((k_of z) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hk10_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hkRpos]; linarith
    rwa [hk10_eq] at hfl
  have hH_le_div : (H_of z : ℝ) ≤ (X_of z : ℝ) / ((z : ℝ) ^ 90) := by
    unfold H_of
    have hmul : (k_of z) ^ 10 * (X_of z / (k_of z) ^ 10) ≤ X_of z := Nat.mul_div_le _ _
    have hmulR : (((k_of z) ^ 10 : ℕ) : ℝ) * ((X_of z / (k_of z) ^ 10 : ℕ) : ℝ) ≤ (X_of z : ℝ) := by
      exact_mod_cast hmul
    rw [← hk10_eq, le_div_iff₀ (by exact_mod_cast hk10_pos)]; linarith
  have hH_ge_half : (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) ≤ (H_of z : ℝ) := by
    have hX_big : 2 * (z : ℝ) ^ 90 ≤ (X_of z : ℝ) := by
      have h1 : (z : ℝ) ^ 90 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 2 * (z : ℝ) ^ 90 ≤ Real.exp (3 * (z : ℝ) ^ 3) := by linarith
      exact h2.trans ((Real.exp_le_exp.mpr (by linarith)).trans hX_ge_exp)
    have hz90_pos : (0 : ℝ) < (z : ℝ) ^ 90 := by positivity
    have h1 : (1 : ℝ) ≤ (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) := by
      rw [one_le_div (by positivity)]; exact hX_big
    have h2 : (X_of z : ℝ) / ((z : ℝ) ^ 90) - (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) =
        (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) := by field_simp [hz90_pos.ne']; ring
    linarith
  have h4D_H : 4 * D_fn z ≤ H_of z := by
    have : (4 * D_fn z : ℝ) ≤ (H_of z : ℝ) := by
      have hmul : 8 * (z : ℝ) ^ 90 * (D_fn z : ℝ) ≤ (X_of z : ℝ) := by
        have hz90 : (z : ℝ) ^ 90 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc 8 * (z : ℝ) ^ 90 * (D_fn z : ℝ)
            ≤ (10 ^ 14 * (z : ℝ) ^ 180) * Real.exp (2 * (z : ℝ) ^ 3) :=
              mul_le_mul (by linarith) hD_exp (Nat.cast_nonneg _) (by positivity)
          _ ≤ Real.exp (3 * (z : ℝ) ^ 3) * Real.exp (2 * (z : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hExp3_big (Real.exp_pos _).le
          _ = Real.exp (5 * (z : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ (X_of z : ℝ) := hX_ge_exp
      have hdiv : 4 * (D_fn z : ℝ) ≤ (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast this
  have hHpos_R : (0 : ℝ) < (H_of z : ℝ) := by exact_mod_cast (show 0 < H_of z by omega)
  have h100H_X : 100 * H_of z ≤ X_of z := by
    have : (100 * H_of z : ℝ) ≤ (X_of z : ℝ) := by
      have hz90_100 : (100 : ℝ) ≤ (z : ℝ) ^ 90 := by
        calc (100 : ℝ) ≤ (z : ℝ) ^ 1 := by rw [pow_one]; exact hzR
          _ ≤ (z : ℝ) ^ 90 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : 100 * ((X_of z : ℝ) / (z : ℝ) ^ 90) ≤ (X_of z : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (100 : ℝ)]
        exact mul_le_mul_of_nonneg_left hz90_100 hXpos_R.le
      linarith
    exact_mod_cast this
  have hH2_X : H_of z + 2 < X_of z := by omega
  have hsqrtX_le_H : 2 * Real.sqrt (X_of z : ℝ) ≤ (H_of z : ℝ) := by
    have hsq : Real.sqrt (X_of z : ℝ) = Real.exp ((1 / 2 : ℝ) * ((k_of z : ℝ) * Real.log 2)) := by
      rw [hX_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have h4z90 : 4 * (z : ℝ) ^ 90 ≤ Real.sqrt (X_of z : ℝ) := by
      have hz90 : (z : ℝ) ^ 90 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 4 * (z : ℝ) ^ 90 ≤ Real.exp (3 * (z : ℝ) ^ 3) := by linarith
        _ ≤ Real.exp ((1 / 4 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp ((1 / 2 : ℝ) * ((k_of z : ℝ) * Real.log 2)) := by
            apply Real.exp_le_exp.mpr; rw [hz9_eq]; nlinarith only [hlog2, show 0 ≤ (z : ℝ) ^ 9 by positivity]
        _ = Real.sqrt (X_of z : ℝ) := hsq.symm
    have hprod : 2 * Real.sqrt (X_of z : ℝ) * (2 * (z : ℝ) ^ 90) ≤ (X_of z : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h4z90 (Real.sqrt_nonneg (X_of z : ℝ))
      have hsq' : Real.sqrt (X_of z : ℝ) * Real.sqrt (X_of z : ℝ) = (X_of z : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      linarith
    have hdiv : 2 * Real.sqrt (X_of z : ℝ) ≤ (X_of z : ℝ) / (2 * (z : ℝ) ^ 90) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hP_maj : (P_of z : ℝ) ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X_of z : ℝ))) := by
    refine hP_le_exp.trans (Real.exp_le_exp.mpr ?_)
    have hcz : (1000 : ℝ) ≤ c_pnt * (z : ℝ) := by
      have := (div_le_iff₀ hc_pnt).mp hz_c; linarith
    have hz4 : 5 * (z : ℝ) ^ 3 ≤ c_pnt * ((1 / 2 : ℝ) * (z : ℝ) ^ 4) := by
      have h1 : (5 : ℝ) ≤ c_pnt * (z : ℝ) / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (z : ℝ) ^ 3 by positivity)
      have heq : c_pnt * (z : ℝ) / 2 * (z : ℝ) ^ 3 = c_pnt * ((1 / 2 : ℝ) * (z : ℝ) ^ 4) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_logX hc_pnt.le
    linarith
  have herr1 :
      (32 * (z ^ 18 : ℝ) ^ 2 * (H_of z : ℝ) +
        4 * ((k_of z : ℝ) ^ 4) * (H_of z : ℝ) * (Real.log (2 * (X_of z : ℝ))) ^ 2 +
        (8 / ((k_of z : ℝ) ^ 4)) * (X_of z : ℝ) * Real.log (2 * (X_of z : ℝ))) ≤ (X_of z : ℝ) / 100 := by
    have hX0 : (0 : ℝ) ≤ (X_of z : ℝ) := Nat.cast_nonneg _
    have ht1 : 32 * (z ^ 18 : ℝ) ^ 2 * (H_of z : ℝ) ≤ (X_of z : ℝ) / 300 := by
      have h1 : 32 * (z : ℝ) ^ 36 / (z : ℝ) ^ 90 ≤ 1 / 300 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hz54 : (9600 : ℝ) ≤ (z : ℝ) ^ 54 := by
          calc (9600 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
            _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hzR 2
            _ ≤ (z : ℝ) ^ 54 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq : (z : ℝ) ^ 90 = (z : ℝ) ^ 36 * (z : ℝ) ^ 54 := by ring
        rw [heq]; nlinarith only [hz54, show (0 : ℝ) ≤ (z : ℝ) ^ 36 by positivity]
      calc 32 * (z ^ 18 : ℝ) ^ 2 * (H_of z : ℝ)
          ≤ 32 * (z : ℝ) ^ 36 * ((X_of z : ℝ) / (z : ℝ) ^ 90) := by
            rw [show ((z : ℝ) ^ 18) ^ 2 = (z : ℝ) ^ 36 by ring]
            exact mul_le_mul_of_nonneg_left hH_le_div (by positivity)
        _ = (32 * (z : ℝ) ^ 36 / (z : ℝ) ^ 90) * (X_of z : ℝ) := by ring
        _ ≤ (1 / 300 : ℝ) * (X_of z : ℝ) := mul_le_mul_of_nonneg_right h1 hX0
        _ = (X_of z : ℝ) / 300 := by ring
    have ht2 : 4 * ((k_of z : ℝ) ^ 4) * (H_of z : ℝ) * (Real.log (2 * (X_of z : ℝ))) ^ 2 ≤ (X_of z : ℝ) / 300 := by
      have hlog2_nn : 0 ≤ Real.log (2 * (X_of z : ℝ)) := Real.log_nonneg (by linarith)
      have hlog2_sq : (Real.log (2 * (X_of z : ℝ))) ^ 2 ≤ 4 * (z : ℝ) ^ 18 := by
        have := pow_le_pow_left₀ hlog2_nn hlog2X_le 2
        linarith [show (2 * (z : ℝ) ^ 9) ^ 2 = 4 * (z : ℝ) ^ 18 by ring]
      have h1 : 16 * (z : ℝ) ^ 54 / (z : ℝ) ^ 90 ≤ 1 / 300 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hz36 : (4800 : ℝ) ≤ (z : ℝ) ^ 36 := by
          calc (4800 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
            _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hzR 2
            _ ≤ (z : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq : (z : ℝ) ^ 90 = (z : ℝ) ^ 54 * (z : ℝ) ^ 36 := by ring
        rw [heq]; nlinarith only [hz36, show (0 : ℝ) ≤ (z : ℝ) ^ 54 by positivity]
      calc 4 * ((k_of z : ℝ) ^ 4) * (H_of z : ℝ) * (Real.log (2 * (X_of z : ℝ))) ^ 2
          ≤ 4 * ((z : ℝ) ^ 36) * ((X_of z : ℝ) / (z : ℝ) ^ 90) * (4 * (z : ℝ) ^ 18) := by
            rw [hz9_eq, show ((z : ℝ) ^ 9) ^ 4 = (z : ℝ) ^ 36 by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hH_le_div (by positivity)) hlog2_sq (sq_nonneg _) (by positivity)
        _ = (16 * (z : ℝ) ^ 54 / (z : ℝ) ^ 90) * (X_of z : ℝ) := by ring
        _ ≤ (1 / 300 : ℝ) * (X_of z : ℝ) := mul_le_mul_of_nonneg_right h1 hX0
        _ = (X_of z : ℝ) / 300 := by ring
    have ht3 : (8 / ((k_of z : ℝ) ^ 4)) * (X_of z : ℝ) * Real.log (2 * (X_of z : ℝ)) ≤ (X_of z : ℝ) / 300 := by
      have h1 : 16 * (z : ℝ) ^ 9 / (z : ℝ) ^ 36 ≤ 1 / 300 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hz27 : (4800 : ℝ) ≤ (z : ℝ) ^ 27 := by
          calc (4800 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
            _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hzR 2
            _ ≤ (z : ℝ) ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq : (z : ℝ) ^ 36 = (z : ℝ) ^ 9 * (z : ℝ) ^ 27 := by ring
        rw [heq]; nlinarith only [hz27, show (0 : ℝ) ≤ (z : ℝ) ^ 9 by positivity]
      calc (8 / ((k_of z : ℝ) ^ 4)) * (X_of z : ℝ) * Real.log (2 * (X_of z : ℝ))
          ≤ (8 / ((z : ℝ) ^ 36)) * (X_of z : ℝ) * (2 * (z : ℝ) ^ 9) := by
            rw [hz9_eq, show ((z : ℝ) ^ 9) ^ 4 = (z : ℝ) ^ 36 by ring]
            exact mul_le_mul_of_nonneg_left hlog2X_le (by positivity)
        _ = (16 * (z : ℝ) ^ 9 / (z : ℝ) ^ 36) * (X_of z : ℝ) := by ring
        _ ≤ (1 / 300 : ℝ) * (X_of z : ℝ) := mul_le_mul_of_nonneg_right h1 hX0
        _ = (X_of z : ℝ) / 300 := by ring
    linarith
  have hP3_sqrt : 100000 * (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) ≤ (X_of z : ℝ) := by
    have hsq : Real.sqrt (X_of z : ℝ) = Real.exp ((1 / 2 : ℝ) * ((k_of z : ℝ) * Real.log 2)) := by
      rw [hX_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hle : 100000 * (P_of z : ℝ) ^ 3 ≤ Real.sqrt (X_of z : ℝ) := by
      have hP3 : (P_of z : ℝ) ^ 3 ≤ Real.exp (15 * (z : ℝ) ^ 3) := by
        calc (P_of z : ℝ) ^ 3 ≤ (Real.exp (5 * (z : ℝ) ^ 3)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le_exp 3
          _ = Real.exp (15 * (z : ℝ) ^ 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h100k : (100000 : ℝ) ≤ Real.exp (3 * (z : ℝ) ^ 3) := by
        have hz180 : (1 : ℝ) ≤ (z : ℝ) ^ 180 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (z : ℝ))
        nlinarith only [hExp3_big, hz180]
      calc 100000 * (P_of z : ℝ) ^ 3
          ≤ Real.exp (3 * (z : ℝ) ^ 3) * Real.exp (15 * (z : ℝ) ^ 3) :=
            mul_le_mul h100k hP3 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (18 * (z : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((1 / 4 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.sqrt (X_of z : ℝ) := by
            rw [hsq]; apply Real.exp_le_exp.mpr; rw [hz9_eq]
            nlinarith only [hlog2, show 0 ≤ (z : ℝ) ^ 9 by positivity]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (X_of z : ℝ))
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
  have herr2 : 48 * Real.pi * (P_of z : ℝ) ^ 2 * Real.sqrt (X_of z : ℝ) ≤ (X_of z : ℝ) / 100 := by
    have hP1 : (1 : ℝ) ≤ (P_of z : ℝ) := by exact_mod_cast (show 1 ≤ P_of z by omega)
    have hP23 : (P_of z : ℝ) ^ 2 ≤ (P_of z : ℝ) ^ 3 := by
      rw [show (P_of z : ℝ) ^ 3 = (P_of z : ℝ) ^ 2 * (P_of z : ℝ) by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) hP1
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h1 : 48 * Real.pi * (P_of z : ℝ) ^ 2 * Real.sqrt (X_of z : ℝ) ≤
        1000 * (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) := by
      have hA : 48 * Real.pi * (P_of z : ℝ) ^ 2 ≤ 1000 * (P_of z : ℝ) ^ 3 :=
        mul_le_mul (by linarith) hP23 (sq_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)
    linarith
  have herr3 :
      16 * Real.pi * (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) +
        16 * (P_of z : ℝ) ^ 2 * ((X_of z : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ)))) ≤
        (X_of z : ℝ) / 100 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have ha : 16 * Real.pi * (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) ≤ (X_of z : ℝ) / 200 := by
      have := mul_le_mul_of_nonneg_right (show 16 * Real.pi ≤ 500 by linarith)
        (show (0 : ℝ) ≤ (P_of z : ℝ) ^ 3 * Real.sqrt (X_of z : ℝ) by positivity)
      linarith
    have hb : 16 * (P_of z : ℝ) ^ 2 * ((X_of z : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ)))) ≤
        (X_of z : ℝ) / 200 := by
      have hP2_e : (P_of z : ℝ) ^ 2 ≤ Real.exp (10 * (z : ℝ) ^ 3) := by
        calc (P_of z : ℝ) ^ 2 ≤ (Real.exp (5 * (z : ℝ) ^ 3)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le_exp 2
          _ = Real.exp (10 * (z : ℝ) ^ 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hcz : (1000 : ℝ) ≤ c_pnt * (z : ℝ) := by
        have := (div_le_iff₀ hc_pnt).mp hz_c; linarith
      have hexp_diff : 10 * (z : ℝ) ^ 3 - c_pnt * Real.sqrt (Real.log (X_of z : ℝ)) ≤ -(c_pnt / 4) * (z : ℝ) := by
        have h1 : c_pnt * ((1 / 2 : ℝ) * (z : ℝ) ^ 4) ≤ c_pnt * Real.sqrt (Real.log (X_of z : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_logX hc_pnt.le
        have h2 : (10 : ℝ) * (z : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * c_pnt * (z : ℝ) ^ 4 := by
          have h3 : (40 : ℝ) ≤ c_pnt * (z : ℝ) := by linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (z : ℝ) ^ 3 by positivity)
          have heq : c_pnt * (z : ℝ) * (z : ℝ) ^ 3 = c_pnt * (z : ℝ) ^ 4 := by ring
          linarith
        have h3 : (c_pnt / 4) * (z : ℝ) ≤ (1 / 4 : ℝ) * c_pnt * (z : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left (show (z : ℝ) ≤ (z : ℝ) ^ 4 by linarith)
            (show (0 : ℝ) ≤ c_pnt / 4 by positivity)
          linarith
        linarith
      have h3200 : 3200 * (P_of z : ℝ) ^ 2 * Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ))) ≤ 1 := by
        have h3200_e : (3200 : ℝ) ≤ Real.exp ((c_pnt / 4) * (z : ℝ)) := by
          have : 1000 * (z : ℝ) ^ 1 ≤ Real.exp ((c_pnt / 4) * (z : ℝ)) := he3
          rw [pow_one] at this; linarith
        calc 3200 * (P_of z : ℝ) ^ 2 * Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ)))
            ≤ Real.exp ((c_pnt / 4) * (z : ℝ)) * Real.exp (10 * (z : ℝ) ^ 3) *
                Real.exp (-c_pnt * Real.sqrt (Real.log (X_of z : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h3200_e hP2_e (sq_nonneg _) (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = Real.exp ((c_pnt / 4) * (z : ℝ) + (10 * (z : ℝ) ^ 3 - c_pnt * Real.sqrt (Real.log (X_of z : ℝ)))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      have hmul := mul_le_mul_of_nonneg_right h3200 (Nat.cast_nonneg (X_of z))
      linarith
    linarith
  have herr4 :
      ((H_of z : ℝ) + ((z ^ 18 : ℕ) : ℝ) * (X_of z : ℝ) / (2 * (P_of z : ℝ))) * (2 * ((z ^ 3 : ℕ) : ℝ)) ≤
        (X_of z : ℝ) / 100 := by
    have ha : (H_of z : ℝ) * (2 * (z : ℝ) ^ 3) ≤ (X_of z : ℝ) / 200 := by
      have h1 : 2 * (z : ℝ) ^ 3 / (z : ℝ) ^ 90 ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hz87 : (400 : ℝ) ≤ (z : ℝ) ^ 87 := by
          calc (400 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
            _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hzR 2
            _ ≤ (z : ℝ) ^ 87 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq : (z : ℝ) ^ 90 = (z : ℝ) ^ 3 * (z : ℝ) ^ 87 := by ring
        rw [heq]; nlinarith only [hz87, show (0 : ℝ) ≤ (z : ℝ) ^ 3 by positivity]
      calc (H_of z : ℝ) * (2 * (z : ℝ) ^ 3)
          ≤ ((X_of z : ℝ) / (z : ℝ) ^ 90) * (2 * (z : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hH_le_div (by positivity)
        _ = (2 * (z : ℝ) ^ 3 / (z : ℝ) ^ 90) * (X_of z : ℝ) := by ring
        _ ≤ (1 / 200 : ℝ) * (X_of z : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (X_of z : ℝ) / 200 := by ring
    have hb : ((z : ℝ) ^ 18 * (X_of z : ℝ) / (2 * (P_of z : ℝ))) * (2 * (z : ℝ) ^ 3) ≤ (X_of z : ℝ) / 200 := by
      have h1 : 200 * (z : ℝ) ^ 21 ≤ (P_of z : ℝ) := by
        have hz21 : (z : ℝ) ^ 21 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hz21_0 : (0 : ℝ) ≤ (z : ℝ) ^ 21 := by positivity
        have h2 : Real.exp (3 * (z : ℝ) ^ 3) ≤ Real.exp (5 * (z : ℝ) ^ 3) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have h2 : (z : ℝ) ^ 21 / (P_of z : ℝ) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ hPpos_R (by norm_num)]; linarith
      have heq : ((z : ℝ) ^ 18 * (X_of z : ℝ) / (2 * (P_of z : ℝ))) * (2 * (z : ℝ) ^ 3) =
          ((z : ℝ) ^ 21 / (P_of z : ℝ)) * (X_of z : ℝ) := by field_simp [hPpos_R.ne']
      rw [heq]
      have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (X_of z))
      linarith
    push_cast; linarith
  have herr5 : 4 * (P_of z : ℝ) ^ 3 * ((X_of z : ℝ) + 1) / ((H_of z : ℝ) / (4 * (D_fn z : ℝ))) ≤ (X_of z : ℝ) / 100 := by
    have hMlb : (X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ)) ≤ (H_of z : ℝ) / (4 * (D_fn z : ℝ)) := by
      have heq : (X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ)) =
          ((X_of z : ℝ) / (2 * (z : ℝ) ^ 90)) / (4 * (D_fn z : ℝ)) := by
        field_simp [hDpos_R.ne', (show (z : ℝ) ≠ 0 by linarith)]; norm_num
      rw [heq]
      exact div_le_div_of_nonneg_right hH_ge_half (by positivity)
    have hP3D : 6400 * (P_of z : ℝ) ^ 3 * (D_fn z : ℝ) * (z : ℝ) ^ 90 ≤ (X_of z : ℝ) := by
      have hP3 : (P_of z : ℝ) ^ 3 ≤ Real.exp (15 * (z : ℝ) ^ 3) := by
        calc (P_of z : ℝ) ^ 3 ≤ (Real.exp (5 * (z : ℝ) ^ 3)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le_exp 3
          _ = Real.exp (15 * (z : ℝ) ^ 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hz90 : (z : ℝ) ^ 90 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 6400 * (P_of z : ℝ) ^ 3 * (D_fn z : ℝ) * (z : ℝ) ^ 90
          = (6400 * (z : ℝ) ^ 90) * ((P_of z : ℝ) ^ 3 * (D_fn z : ℝ)) := by ring
        _ ≤ Real.exp (3 * (z : ℝ) ^ 3) * (Real.exp (15 * (z : ℝ) ^ 3) * Real.exp (2 * (z : ℝ) ^ 3)) :=
            mul_le_mul (by linarith) (mul_le_mul hP3 hD_exp (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (20 * (z : ℝ) ^ 3) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (X_of z : ℝ) := hX_ge_exp
    calc 4 * (P_of z : ℝ) ^ 3 * ((X_of z : ℝ) + 1) / ((H_of z : ℝ) / (4 * (D_fn z : ℝ)))
        ≤ 4 * (P_of z : ℝ) ^ 3 * (2 * (X_of z : ℝ)) / ((X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) hMlb
      _ = 64 * (P_of z : ℝ) ^ 3 * (D_fn z : ℝ) * (z : ℝ) ^ 90 := by
          field_simp [hXpos_R.ne', hDpos_R.ne', (show (z : ℝ) ≠ 0 by linarith)]; ring
      _ ≤ (X_of z : ℝ) / 100 := by linarith
  have herr6 : (X_of z : ℝ) ^ (4 / 5 : ℝ) ≤ (X_of z : ℝ) / Real.sqrt (P_of z : ℝ) ∧
      2 * Real.sqrt (X_of z : ℝ) * Real.log (X_of z : ℝ) ≤ (X_of z : ℝ) / Real.sqrt (P_of z : ℝ) := by
    have hsqrtP : Real.sqrt (P_of z : ℝ) ≤ Real.exp (3 * (z : ℝ) ^ 3) := by
      calc Real.sqrt (P_of z : ℝ) ≤ Real.sqrt (Real.exp (5 * (z : ℝ) ^ 3)) := Real.sqrt_le_sqrt hP_le_exp
        _ = Real.exp ((5 / 2 : ℝ) * (z : ℝ) ^ 3) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (3 * (z : ℝ) ^ 3) := Real.exp_le_exp.mpr (by linarith)
    constructor
    · rw [le_div_iff₀ (Real.sqrt_pos.mpr hPpos_R)]
      have h1 : Real.sqrt (P_of z : ℝ) ≤ (X_of z : ℝ) ^ (1 / 5 : ℝ) := by
        rw [hX_exp, ← Real.exp_mul]
        refine hsqrtP.trans (Real.exp_le_exp.mpr ?_)
        rw [hz9_eq]; nlinarith only [hlog2, hz9_ge_z3, show 0 ≤ (z : ℝ) ^ 3 by positivity]
      calc (X_of z : ℝ) ^ (4 / 5 : ℝ) * Real.sqrt (P_of z : ℝ)
          ≤ (X_of z : ℝ) ^ (4 / 5 : ℝ) * (X_of z : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos_R.le _)
        _ = (X_of z : ℝ) := by rw [← Real.rpow_add hXpos_R]; norm_num
    · rw [le_div_iff₀ (Real.sqrt_pos.mpr hPpos_R)]
      have h1 : 2 * Real.log (X_of z : ℝ) * Real.sqrt (P_of z : ℝ) ≤ Real.sqrt (X_of z : ℝ) := by
        have hz9 : (z : ℝ) ^ 9 ≤ (z : ℝ) ^ 180 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hsq : Real.sqrt (X_of z : ℝ) = Real.exp ((1 / 2 : ℝ) * ((k_of z : ℝ) * Real.log 2)) := by
          rw [hX_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        calc 2 * Real.log (X_of z : ℝ) * Real.sqrt (P_of z : ℝ)
            ≤ (2 * (z : ℝ) ^ 9) * Real.exp (3 * (z : ℝ) ^ 3) :=
              mul_le_mul (by linarith) hsqrtP (Real.sqrt_nonneg _) (by positivity)
          _ ≤ Real.exp (3 * (z : ℝ) ^ 3) * Real.exp (3 * (z : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = Real.exp (6 * (z : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((1 / 4 : ℝ) * (z : ℝ) ^ 9) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.sqrt (X_of z : ℝ) := by
              rw [hsq]; apply Real.exp_le_exp.mpr; rw [hz9_eq]
              nlinarith only [hlog2, show 0 ≤ (z : ℝ) ^ 9 by positivity]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (X_of z : ℝ))
      have hsq' : Real.sqrt (X_of z : ℝ) * Real.sqrt (X_of z : ℝ) = (X_of z : ℝ) := Real.mul_self_sqrt hXpos_R.le
      linarith
  have herr7 :
      (8 / ((H_of z : ℝ) / (4 * (D_fn z : ℝ)))) *
        (50000 * (Real.log (X_of z : ℝ)) ^ 4 * ((X_of z : ℝ) / Real.sqrt (P_of z : ℝ))) ^ 2 *
        (X_of z : ℝ) * Real.log (X_of z : ℝ) ≤ ((X_of z : ℝ) / 100) ^ 2 := by
    have hMlb : (X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ)) ≤ (H_of z : ℝ) / (4 * (D_fn z : ℝ)) := by
      have heq : (X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ)) =
          ((X_of z : ℝ) / (2 * (z : ℝ) ^ 90)) / (4 * (D_fn z : ℝ)) := by
        field_simp [hDpos_R.ne', (show (z : ℝ) ≠ 0 by linarith)]; norm_num
      rw [heq]; exact div_le_div_of_nonneg_right hH_ge_half (by positivity)
    have hinvM : 8 / ((H_of z : ℝ) / (4 * (D_fn z : ℝ))) ≤ 64 * (z : ℝ) ^ 90 * (D_fn z : ℝ) / (X_of z : ℝ) := by
      calc 8 / ((H_of z : ℝ) / (4 * (D_fn z : ℝ)))
          ≤ 8 / ((X_of z : ℝ) / (8 * (z : ℝ) ^ 90 * (D_fn z : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hMlb
        _ = 64 * (z : ℝ) ^ 90 * (D_fn z : ℝ) / (X_of z : ℝ) := by
            field_simp [hXpos_R.ne', hDpos_R.ne', (show (z : ℝ) ≠ 0 by linarith)]; ring
    have hlog9 : (Real.log (X_of z : ℝ)) ^ 9 ≤ (z : ℝ) ^ 81 := by
      calc (Real.log (X_of z : ℝ)) ^ 9 ≤ ((z : ℝ) ^ 9) ^ 9 :=
            pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogX_le 9
        _ = (z : ℝ) ^ 81 := by ring
    have hDP : 32 * 10 ^ 14 * (z : ℝ) ^ 171 * (D_fn z : ℝ) ≤ (P_of z : ℝ) := by
      have h64 : 64 * (z : ℝ) ^ 171 ≤ (z : ℝ) ^ 180 := by
        have hz9 : (64 : ℝ) ≤ (z : ℝ) ^ 9 := by
          calc (64 : ℝ) ≤ (100 : ℝ) := by norm_num
            _ ≤ (z : ℝ) ^ 1 := by rw [pow_one]; exact hzR
            _ ≤ (z : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq : (z : ℝ) ^ 180 = (z : ℝ) ^ 171 * (z : ℝ) ^ 9 := by ring
        rw [heq]; nlinarith only [hz9, show (0 : ℝ) ≤ (z : ℝ) ^ 171 by positivity]
      calc 32 * 10 ^ 14 * (z : ℝ) ^ 171 * (D_fn z : ℝ)
          = (1 / 2 : ℝ) * (64 * 10 ^ 14 * (z : ℝ) ^ 171) * (D_fn z : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (10 ^ 14 * (z : ℝ) ^ 180) * Real.exp (2 * (z : ℝ) ^ 3) :=
            mul_le_mul (by linarith) hD_exp (Nat.cast_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * Real.exp (3 * (z : ℝ) ^ 3) * Real.exp (2 * (z : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp3_big (by norm_num)) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * Real.exp (5 * (z : ℝ) ^ 3) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (P_of z : ℝ) := hP_ge_half
    have hsq_P : (Real.sqrt (P_of z : ℝ)) ^ 2 = (P_of z : ℝ) := Real.sq_sqrt hPpos_R.le
    have hLHS : (64 * (z : ℝ) ^ 90 * (D_fn z : ℝ) / (X_of z : ℝ)) *
          (50000 * (Real.log (X_of z : ℝ)) ^ 4 * ((X_of z : ℝ) / Real.sqrt (P_of z : ℝ))) ^ 2 *
          (X_of z : ℝ) * Real.log (X_of z : ℝ) =
        (16 * 10 ^ 10 * (z : ℝ) ^ 90 * (Real.log (X_of z : ℝ)) ^ 9 * (D_fn z : ℝ) / (P_of z : ℝ)) * (X_of z : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, hsq_P]
      field_simp [hXpos_R.ne', hPpos_R.ne']; ring
    calc (8 / ((H_of z : ℝ) / (4 * (D_fn z : ℝ)))) *
            (50000 * (Real.log (X_of z : ℝ)) ^ 4 * ((X_of z : ℝ) / Real.sqrt (P_of z : ℝ))) ^ 2 *
            (X_of z : ℝ) * Real.log (X_of z : ℝ)
        ≤ (64 * (z : ℝ) ^ 90 * (D_fn z : ℝ) / (X_of z : ℝ)) *
            (50000 * (Real.log (X_of z : ℝ)) ^ 4 * ((X_of z : ℝ) / Real.sqrt (P_of z : ℝ))) ^ 2 *
            (X_of z : ℝ) * Real.log (X_of z : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinvM (sq_nonneg _)) hXpos_R.le) (Real.log_natCast_nonneg _)
      _ = (16 * 10 ^ 10 * (z : ℝ) ^ 90 * (Real.log (X_of z : ℝ)) ^ 9 * (D_fn z : ℝ) / (P_of z : ℝ)) *
            (X_of z : ℝ) ^ 2 := hLHS
      _ ≤ (16 * 10 ^ 10 * (z : ℝ) ^ 90 * (z : ℝ) ^ 81 * (D_fn z : ℝ) / (P_of z : ℝ)) * (X_of z : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hPpos_R.le) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog9 (by positivity)) hDpos_R.le
      _ ≤ (1 / 10000 : ℝ) * (X_of z : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ hPpos_R (by norm_num)]
          have heq : 16 * 10 ^ 10 * (z : ℝ) ^ 90 * (z : ℝ) ^ 81 * (D_fn z : ℝ) * 10000 =
              16 * 10 ^ 14 * (z : ℝ) ^ 171 * (D_fn z : ℝ) := by ring
          rw [heq]; linarith
      _ = ((X_of z : ℝ) / 100) ^ 2 := by ring
  exact ⟨hzZ₀, by omega, hX_big_target, hP2, h200D, hz18_P, h2P3_X, h2DP_X, h4D_H, h100H_X,
    hH2_X, hsqrtX_le_H, hP_maj, herr1, herr2, herr3, herr4, herr5, herr6, herr7⟩

set_option maxHeartbeats 600000 in
theorem refute_target
    (D_fn : ℕ → ℕ)
    (hD_pos : ∀ z, 1 ≤ D_fn z)
    (hD_even : ∀ z, 2 ≤ z → Even (D_fn z))
    (hD_sq : ∀ z, Squarefree (D_fn z))
    (hD_le : ∀ z, (D_fn z : ℝ) ≤ Real.exp (2 * ((z ^ 3 : ℕ) : ℝ)))
    (hD_sum_le : ∀ z, 2 ≤ z → (∑ d ∈ (D_fn z).divisors, (1 : ℝ) / (d.totient : ℝ)) ≤ ((z ^ 3 : ℕ) : ℝ))
    (hD_tail : ∃ Z₀ : ℕ, ∀ z ≥ Z₀, (1 : ℝ) ≤ ∑ d ∈ (D_fn z).divisors.filter (fun d => z ^ 18 < d), (1 : ℝ) / (d.totient : ℝ))
    (hRamPow2 : ∀ {q : ℕ}, 1 ≤ q → Squarefree q → ∀ j : ℕ,
      ‖∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          E (((2 ^ (j + 1) * a : ℕ) : ℝ) / (q : ℝ))‖ ≤ 1)
    (hMajorArc : ∃ c_pnt : ℝ, 0 < c_pnt ∧ ∃ X₀ : ℕ, ∀ (X : ℕ), X₀ ≤ X →
      ∀ (q a : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X : ℝ))) →
      Nat.Coprime a q →
      ∀ (β : ℝ), |β| ≤ Real.exp (c_pnt * Real.sqrt (Real.log (X : ℝ))) / ((q : ℝ) * (X : ℝ)) →
        ‖S X w ((a : ℝ) / (q : ℝ) + β) -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * V X β‖ ≤
          (X : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X : ℝ))))
    (hFreeze : ∀ {k n H : ℕ} {c_am : ℝ}, 0 < c_am →
      4 ≤ k → 2 ^ k ≤ n → n ≤ 2 ^ k + H → H + 2 < 2 ^ k →
      2 * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ (H : ℝ) →
      let X := 2 ^ k
      |J n (fun t => 1 - K n t) -
        (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator
          (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t).re| ≤
        32 * (Q X : ℝ) ^ 2 * (H : ℝ) +
        4 * c_am * (H : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 +
        (8 / c_am) * (X : ℝ) * Real.log (2 * (X : ℝ)))
    (hVaughan : ∃ X_v : ℕ, ∀ (X P : ℕ), X_v ≤ X → 1 ≤ P → P ≤ X →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsP X P →
        ‖S X w t‖ ≤ 16200 * (Real.log (X : ℝ)) ^ 4 *
          (2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ)) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ))
    (hDeepAvg : ∀ {X P D M X₀ : ℕ} {B_v : ℝ},
      1 ≤ D → 1 ≤ M → 0 ≤ B_v →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsP X P → ‖S X w t‖ ≤ B_v) →
      (|∑ m ∈ Finset.range M,
          (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator
            (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-((X₀ + D * m : ℕ) : ℝ) * u)) t).re| /
          (M : ℝ)) ^ 2 ≤
        (8 / (M : ℝ)) * B_v ^ 2 * (X : ℝ) * Real.log (X : ℝ)) :
    ¬ (∃ N : ℕ, ∀ n ≥ N, Even n → J n (fun t => 1 - K n t) ≤ (n : ℝ) / 1152) := by
  rintro ⟨N_target, hTarget⟩
  obtain ⟨Z₀, hZ₀⟩ := hD_tail
  obtain ⟨c_pnt, hc_pnt, X_maj, hMaj⟩ := hMajorArc
  obtain ⟨X_v, hV⟩ := hVaughan
  obtain ⟨z, hzZ₀, hz10, hX_big, hP2, h200D, hz18_P, h2P3_X, h2DP_X, h4D_H, h100H_X,
    hH2_X, hsqrtX_le_H, hP_maj, herr1, herr2, herr3, herr4, herr5, herr6, herr7⟩ :=
    choose_refutation_z D_fn hD_pos hD_le Z₀ N_target X_maj X_v hc_pnt
  set k := k_of z
  set X := X_of z
  set H := H_of z
  set D := D_fn z
  set P := P_of z
  have hX_def : X = 2 ^ k := rfl
  let X₀ := D * ((X + D - 1) / D)
  let M := (X + H - X₀) / D + 1
  have hk4 : 4 ≤ k := by
    change 4 ≤ z ^ 9
    calc 4 ≤ 10 := by norm_num
      _ ≤ z := hz10
      _ ≤ z ^ 9 := Nat.le_self_pow (by norm_num) z
  have hQX_eq : Q X = z ^ 18 := by
    unfold Q
    have hlog_X2 : Nat.log 2 (X + 2) = k := by
      rw [hX_def, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      have h2 : 2 < 2 ^ k := by
        calc 2 < 2 ^ 4 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
      refine ⟨by omega, ?_⟩
      rw [pow_succ]; omega
    rw [hlog_X2]; change (z ^ 9) ^ 2 = z ^ 18; ring
  have hQ3 : 3 ≤ Q X := by
    rw [hQX_eq]; calc 3 ≤ 10 := by norm_num
      _ ≤ z := hz10
      _ ≤ z ^ 18 := Nat.le_self_pow (by norm_num) z
  have hQ_le_P : Q X ≤ P := by rw [hQX_eq]; exact hz18_P
  have hDpos : 1 ≤ D := hD_pos z
  have hHpos_nat : 1 ≤ H := by omega
  have h2P_X : 2 * P ≤ X := by
    have : P ≤ P ^ 3 := Nat.le_self_pow (by norm_num) P
    omega
  have hX₀_ge : X ≤ X₀ := by
    dsimp [X₀]
    have hlt := Nat.lt_mul_div_succ (X + D - 1) (show 0 < D by omega)
    have hmul : D * ((X + D - 1) / D) + D = D * ((X + D - 1) / D + 1) := by ring
    omega
  have hX₀_lt : X₀ < X + D := by
    dsimp [X₀]
    have hle := Nat.mul_div_le (X + D - 1) D
    omega
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_ge : (H : ℝ) / (4 * (D : ℝ)) ≤ (M : ℝ) := by
    have h1 : H - D ≤ X + H - X₀ := by omega
    have h2 : (X + H - X₀) < D * M := by
      dsimp [M]; exact Nat.lt_mul_div_succ (X + H - X₀) (show 0 < D by omega)
    have h3 : H ≤ 2 * (D * M) := by omega
    have h3' : H ≤ 4 * D * M := by
      calc H ≤ 2 * (D * M) := h3
        _ ≤ 4 * (D * M) := by omega
        _ = 4 * D * M := by ring
    have h3R : (H : ℝ) ≤ 4 * (D : ℝ) * (M : ℝ) := by exact_mod_cast h3'
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (D : ℝ))]; linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hHD_pos : (0 : ℝ) < (H : ℝ) / (4 * (D : ℝ)) := by positivity
  have hn_props : ∀ m ∈ Finset.range M,
      let n := X₀ + D * m
      X ≤ n ∧ n ≤ X + H ∧ D ∣ n ∧ Even n ∧ N_target ≤ n := by
    intro m hm
    have hmlt : m < M := Finset.mem_range.mp hm
    have hDm : D * m ≤ X + H - X₀ := by
      have hmle : m ≤ (X + H - X₀) / D := by dsimp [M] at hmlt; omega
      exact (Nat.mul_le_mul_left D hmle).trans (Nat.mul_div_le (X + H - X₀) D)
    have hD_dvd : D ∣ X₀ + D * m := dvd_add (dvd_mul_right D _) (dvd_mul_right D _)
    have heven : Even (X₀ + D * m) := Even.trans_dvd (hD_even z (by omega)) hD_dvd
    have hN : N_target ≤ X₀ + D * m := ((le_max_left _ _).trans hX_big).trans (by omega)
    exact ⟨by omega, by omega, hD_dvd, heven, hN⟩
  have hAvg_upper : (∑ m ∈ Finset.range M, J (X₀ + D * m) (fun t => 1 - K (X₀ + D * m) t)) / (M : ℝ) ≤
      (2 : ℝ) * (X : ℝ) / 1152 := by
    rw [div_le_iff₀ hMpos]
    calc (∑ m ∈ Finset.range M, J (X₀ + D * m) (fun t => 1 - K (X₀ + D * m) t))
        ≤ ∑ m ∈ Finset.range M, ((X₀ + D * m : ℕ) : ℝ) / 1152 := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨_, _, _, heven, hN⟩ := hn_props m hm
          exact hTarget (X₀ + D * m) hN heven
      _ ≤ ∑ _m ∈ Finset.range M, (2 * (X : ℝ) / 1152) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨_, hnhi, _, _, _⟩ := hn_props m hm
          have hn2X : ((X₀ + D * m : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (show X₀ + D * m ≤ 2 * X by omega)
          linarith
      _ = (2 * (X : ℝ) / 1152) * (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  let frozenI : ℕ → ℝ := fun n =>
    (∫ t in (0 : ℝ)..(1 : ℝ), (arcs X)ᶜ.indicator
      (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t).re
  let deepI : ℕ → ℝ := fun n =>
    (∫ t in (0 : ℝ)..(1 : ℝ), (arcsP X P)ᶜ.indicator
      (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t).re
  let lowI : ℕ → ℝ := fun n =>
    (∫ t in (0 : ℝ)..(1 : ℝ), (lowArcs X P \ arcs X).indicator
      (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) t).re
  let medI : ℕ → ℝ := fun n =>
    (∑ p ∈ medPairs P, medArcIntegral X P p.1 p.2
      (fun u => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u))).re
  let modDivI : ℕ → ℝ := fun n =>
    (∑ p ∈ (medPairs P).filter (fun p => p.1 ∣ D), modelTerm X P p.1 p.2 n).re
  let modNonI : ℕ → ℝ := fun n =>
    (∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D), modelTerm X P p.1 p.2 n).re
  have hpt_m : ∀ m ∈ Finset.range M,
      (41 / 100 : ℝ) * (X : ℝ) + deepI (X₀ + D * m) + modNonI (X₀ + D * m) ≤
        J (X₀ + D * m) (fun t => 1 - K (X₀ + D * m) t) := by
    intro m hm
    obtain ⟨hXn, hnH, hDn, _, _⟩ := hn_props m hm
    let n := X₀ + D * m
    have hfr : |J n (fun t => 1 - K n t) - frozenI n| ≤ (X : ℝ) / 100 := by
      have hf := hFreeze (k := k) (n := n) (H := H) (c_am := (k : ℝ) ^ 4)
        (by positivity) hk4 (hX_def ▸ hXn) (hX_def ▸ hnH) (hX_def ▸ hH2_X) (hX_def ▸ hsqrtX_le_H)
      dsimp only at hf
      rw [← hX_def] at hf
      have hQcast : (Q X : ℝ) = (z ^ 18 : ℝ) := by rw [hQX_eq]; push_cast; rfl
      rw [hQcast] at hf
      exact hf.trans herr1
    have hsp : frozenI n = deepI n + lowI n + medI n := by
      dsimp [frozenI, deepI, lowI, medI]
      have hcont : Continuous (fun u : ℝ => ((1 - K X u : ℝ) : ℂ) * S X w u * S X w u * E (-(n : ℝ) * u)) :=
        (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_K X))).mul
          (continuous_S X w)).mul (continuous_S X w)).mul (continuous_E.comp (continuous_const.mul continuous_id))
      have heq := integral_arcs_compl_split hP2 hQ_le_P h2P3_X hcont
      have hre := congrArg Complex.re heq
      simpa only [Complex.add_re] using hre
    have hlo : |lowI n| ≤ (X : ℝ) / 100 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have hb := low_arcs_bound (k := k) (P := P) (n := n) hk4 (by omega)
      dsimp only at hb; rw [← hX_def] at hb
      exact hb.trans herr2
    have hmed_err : |medI n - (modDivI n + modNonI n)| ≤ (X : ℝ) / 100 := by
      have hmod_split : (∑ p ∈ medPairs P, modelTerm X P p.1 p.2 n) =
          (∑ p ∈ (medPairs P).filter (fun p => p.1 ∣ D), modelTerm X P p.1 p.2 n) +
          (∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D), modelTerm X P p.1 p.2 n) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      dsimp [medI, modDivI, modNonI]
      rw [← Complex.add_re, ← hmod_split, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      have hX_maj : X_maj ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_big
      have hMaj_X : ∀ q a : ℕ, 1 ≤ q → q ≤ P → a.Coprime q →
          ∀ β : ℝ, |β| ≤ (P : ℝ) / ((q : ℝ) * ((2 ^ k : ℕ) : ℝ)) →
            ‖S (2 ^ k) w ((a : ℝ) / (q : ℝ) + β) -
              ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * V (2 ^ k) β‖ ≤
              (X : ℝ) * Real.exp (-c_pnt * Real.sqrt (Real.log (X : ℝ))) := by
        intro q a hq1 hqP hcop β hβ
        rw [← hX_def] at hβ ⊢
        exact hMaj X hX_maj q a hq1 ((by exact_mod_cast hqP : (q : ℝ) ≤ (P : ℝ)).trans hP_maj)
          hcop β (hβ.trans (div_le_div_of_nonneg_right hP_maj (by positivity)))
      have hm := med_replace_error (k := k) (P := P) (n := n) hk4 (hX_def ▸ hQ_le_P) (by positivity) hMaj_X
      dsimp only at hm; rw [← hX_def] at hm
      exact hm.trans herr3
    have hdiv_lb : (44 / 100 : ℝ) * (X : ℝ) ≤ modDivI n := by
      have hT : (1 : ℝ) ≤ ∑ d ∈ D.divisors.filter (fun d => Q X < d), (1 : ℝ) / (d.totient : ℝ) := by
        rw [hQX_eq]; exact hZ₀ z hzZ₀
      have hlb := med_div_lower_bound hDpos (hD_sq z) hDn hXn hnH h100H_X h200D hQ3 hQ_le_P h2P_X
        (hD_sum_le z (by omega)) hT zero_le_one hRamPow2
      rw [hQX_eq] at hlb
      linarith
    have hfr_abs := abs_le.mp hfr
    have hlo_abs := abs_le.mp hlo
    have hmed_abs := abs_le.mp hmed_err
    linarith
  have hAvg_nondiv : |∑ m ∈ Finset.range M, modNonI (X₀ + D * m)| / (M : ℝ) ≤ (X : ℝ) / 100 := by
    have hre_le : |∑ m ∈ Finset.range M, modNonI (X₀ + D * m)| ≤
        ‖∑ m ∈ Finset.range M, ∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D),
          modelTerm X P p.1 p.2 (X₀ + D * m)‖ := by
      dsimp [modNonI]; rw [← Complex.re_sum]; exact Complex.abs_re_le_norm _
    calc |∑ m ∈ Finset.range M, modNonI (X₀ + D * m)| / (M : ℝ)
        ≤ ‖∑ m ∈ Finset.range M, ∑ p ∈ (medPairs P).filter (fun p => ¬ p.1 ∣ D),
            modelTerm X P p.1 p.2 (X₀ + D * m)‖ / (M : ℝ) :=
          div_le_div_of_nonneg_right hre_le hMpos.le
      _ ≤ 4 * (P : ℝ) ^ 3 * ((X : ℝ) + 1) / (M : ℝ) :=
          med_nondiv_avg_bound (by omega) hQ_le_P h2DP_X h2P_X hM1
      _ ≤ 4 * (P : ℝ) ^ 3 * ((X : ℝ) + 1) / ((H : ℝ) / (4 * (D : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hHD_pos hM_ge
      _ ≤ (X : ℝ) / 100 := herr5
  have hAvg_deep : |∑ m ∈ Finset.range M, deepI (X₀ + D * m)| / (M : ℝ) ≤ (X : ℝ) / 100 := by
    let B_v := 50000 * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) / Real.sqrt (P : ℝ))
    have hBv0 : 0 ≤ B_v := by dsimp [B_v]; positivity
    have hpt_V : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsP X P → ‖S X w t‖ ≤ B_v := by
      intro t ht hnot
      have hXv : X_v ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX_big
      have hPX : P ≤ X := by omega
      have hv := hV X P hXv (by omega) hPX t ht hnot
      have hlog1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := by
        have hX3 : (3 : ℝ) ≤ (X : ℝ) := by
          have : 3 ≤ 2 ^ 4 := by norm_num
          exact_mod_cast (this.trans (hX_def ▸ Nat.pow_le_pow_right (by norm_num) hk4))
        have hlog_ge : (1 : ℝ) ≤ Real.log (X : ℝ) := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        exact one_le_pow₀ hlog_ge
      have h1 : 16200 * (Real.log (X : ℝ)) ^ 4 * (2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ)) ≤
          48600 * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) / Real.sqrt (P : ℝ)) := by
        have ha : 2 * (X : ℝ) / Real.sqrt (P : ℝ) + (X : ℝ) ^ (4 / 5 : ℝ) ≤
            3 * ((X : ℝ) / Real.sqrt (P : ℝ)) := by
          have : 2 * (X : ℝ) / Real.sqrt (P : ℝ) = 2 * ((X : ℝ) / Real.sqrt (P : ℝ)) := by ring
          linarith [herr6.1]
        have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16200 * (Real.log (X : ℝ)) ^ 4)
        linarith
      have h2 : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
          1400 * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) / Real.sqrt (P : ℝ)) := by
        have hle := herr6.2
        have hmul : (X : ℝ) / Real.sqrt (P : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) / Real.sqrt (P : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hlog1
        linarith
      dsimp [B_v]; linarith
    have hsq := hDeepAvg (X := X) (P := P) (D := D) (M := M) (X₀ := X₀) hDpos hM1 hBv0 hpt_V
    have hsq2 : (|∑ m ∈ Finset.range M, deepI (X₀ + D * m)| / (M : ℝ)) ^ 2 ≤ ((X : ℝ) / 100) ^ 2 := by
      refine hsq.trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hHD_pos hM_ge) (sq_nonneg _)) hXpos.le)
        (Real.log_natCast_nonneg X)).trans herr7
    nlinarith only [hsq2, show (0 : ℝ) ≤ |∑ m ∈ Finset.range M, deepI (X₀ + D * m)| / (M : ℝ) by positivity,
      hXpos]
  have hAvg_sum :
      (41 / 100 : ℝ) * (X : ℝ) +
        (∑ m ∈ Finset.range M, deepI (X₀ + D * m)) / (M : ℝ) +
        (∑ m ∈ Finset.range M, modNonI (X₀ + D * m)) / (M : ℝ) ≤
      (∑ m ∈ Finset.range M, J (X₀ + D * m) (fun t => 1 - K (X₀ + D * m) t)) / (M : ℝ) := by
    have hsum := Finset.sum_le_sum hpt_m
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hMpos.le
    rw [add_div, add_div, mul_div_cancel_left₀ _ hMpos.ne'] at hdiv
    exact hdiv
  have hd_lo : -((X : ℝ) / 100) ≤ (∑ m ∈ Finset.range M, deepI (X₀ + D * m)) / (M : ℝ) := by
    have h := (abs_le.mp (show |(∑ m ∈ Finset.range M, deepI (X₀ + D * m)) / (M : ℝ)| ≤ (X : ℝ) / 100 by
      rwa [abs_div, abs_of_pos hMpos])).1
    linarith
  have hn_lo : -((X : ℝ) / 100) ≤ (∑ m ∈ Finset.range M, modNonI (X₀ + D * m)) / (M : ℝ) := by
    have h := (abs_le.mp (show |(∑ m ∈ Finset.range M, modNonI (X₀ + D * m)) / (M : ℝ)| ≤ (X : ℝ) / 100 by
      rwa [abs_div, abs_of_pos hMpos])).1
    linarith
  linarith

end CircleMethodPart
end

theorem Conjectures.Cuts.Refute6bf02ae1b2fbace8cb5ae0fa : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; have x9 : ℕ → ℕ := fun (x9 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x9 / (2 : ℕ)); have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (∑ x12 ∈ Finset.range (x9 x10), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x12 + (1 : ℕ)) * x11)) / ↑(x9 x10); have x11 : ℕ → (ℝ → ℝ) → ℝ := fun (x11 : ℕ) (x12 : ℝ → ℝ) => (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x11)ᶜ.indicator (fun (x14 : ℝ) => ↑(x12 x14) * x3 x11 (x7 x11) x14 * x3 x11 (x7 x11) x14 * x2 (-↑x11 * x14)) x13).re; ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → (x11 x13 fun (x16 : ℝ) => (1 : ℝ) - x10 x13 x16) ≤ ↑x13 / (1152 : ℝ)) := by
  have hRef : ¬ (∃ N : ℕ, ∀ n ≥ N, Even n →
      CircleMethodPart.J n (fun t => 1 - CircleMethodPart.K n t) ≤ (n : ℝ) / 1152) := by
    obtain ⟨c₀, hc₀, _, hZF⟩ := ZeroFreePart.classical_zero_free_region
    obtain ⟨c₁, hc₁, N₀, hPNT⟩ :=
      PntApPart.pnt_all_characters_uniform hc₀ hZF
        (fun _ _ {_} hχ => ZeroFreePart.primitive_reflect_zero hχ)
        (fun _ _ {_} hχ => ZeroFreePart.unit_window_zero_count_strip hχ)
    have hMaj := MajorArcPart.major_arc_prime_sum_approx hc₁ hPNT
    exact CircleMethodPart.refute_target
      (fun z => PrimorialTail.primorial (z ^ 3))
      (fun z => Nat.succ_le_of_lt (PrimorialTail.primorial_pos (z ^ 3)))
      (fun z hz => PrimorialTail.primorial_even (hz.trans (Nat.le_self_pow (by norm_num) z)))
      (fun z => PrimorialTail.primorial_squarefree (z ^ 3))
      (fun z => PrimorialTail.primorial_le_exp_two (z ^ 3))
      (fun z hz => PrimorialTail.sum_inv_totient_primorial_le (z ^ 3) ((by omega : 1 ≤ z).trans (Nat.le_self_pow (by norm_num) z)))
      (PrimorialTail.primorial_tail_diverges 1)
      (fun {_} hq hsq j => MajorArcPart.ramanujanSum_pow_two_norm_le_one hq hsq j)
      hMaj
      (fun {_ _ _ _} hc_am hk hnlo hnhi hH hsqrtH => CircleMethodPart.J_freeze_bound hc_am hk hnlo hnhi hH hsqrtH)
      CircleMethodPart.deep_minor_pointwise_vaughan
      (fun {_ _ _ _ _ _} hD hM hBv hpt => CircleMethodPart.deep_minor_avg_bound hD hM hBv hpt)
  exact hRef

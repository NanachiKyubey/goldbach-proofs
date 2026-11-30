import Mathlib
import Conjectures.Cuts.Task9f52e54ebbff9f85ee741a46

-- GRH bound for the twisted von Mangoldt sum of any non-principal character, y at least 10^8:
-- pass to the primitive character inducing it (helper lemmas adapted from
-- Taskbd6e4b66b25b700fab02fa07) and apply the primitive bound Task9f52e54ebbff9f85ee741a46.


section GrhLowerOrtho

open Complex Real
open scoped BigOperators ArithmeticFunction

private lemma riemannZeta_ne_zero_of_grh
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at hL

private lemma level_two_eq_one (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  ext a
  have ha1 : a = 1 := (by decide : ∀ x : (ZMod 2)ˣ, x = 1) a
  rw [ha1, Units.val_one, map_one, map_one]

private lemma conductor_ge_three_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) : 3 ≤ χ.conductor := by
  have hd0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hd1 : χ.conductor ≠ 1 := (χ.eq_one_iff_conductor_eq_one.not).mp hχ1
  have hd2 : χ.conductor ≠ 2 := by
    intro hd2
    have hprim1 : χ.primitiveCharacter = 1 := by
      have h : ∀ (d : ℕ) (hd : d = 2) (ψ : DirichletCharacter ℂ d), ψ = 1 := by
        intro d hd ψ
        subst hd
        exact level_two_eq_one ψ
      exact h χ.conductor hd2 χ.primitiveCharacter
    have hEq : χ = 1 := by
      rw [← χ.changeLevel_primitiveCharacter, hprim1, DirichletCharacter.changeLevel_one]
    exact hχ1 hEq
  omega

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hsdiff : t a ∪ s.biUnion t = (t a \ s.biUnion t) ∪ s.biUnion t := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.sum_union Finset.sdiff_disjoint]
      have hsub : ∑ b ∈ t a \ s.biUnion t, f b ≤ ∑ b ∈ t a, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _)
      linarith
    linarith

private lemma conductor_change_sum_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hx0 : 0 < x := by positivity
  have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hterm : ∀ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      ‖(Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
        if IsPrimePow n ∧ ¬ n.Coprime q then Λ n else 0 := by
    intro n _
    by_cases hpp : IsPrimePow n
    · by_cases hcop : n.Coprime q
      · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have heq := χ.primitiveCharacter_apply_of_isCoprime hcopZ
        simp only [Int.cast_natCast] at heq
        rw [heq, sub_self, mul_zero, norm_zero]
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      · simp only [hpp, hcop, not_false_eq_true, and_self, ↓reduceIte]
        have hnu : ¬ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).not.mpr hcop
        rw [MulChar.map_nonunit _ hnu, zero_sub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, Complex.ofReal_zero, zero_mul,
        norm_zero]
      simp only [hpp, false_and, ↓reduceIte, le_rfl]
  have h1 : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_filter]
  have hsub : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image] at hn ⊢
    rcases hn with ⟨⟨_, hn_le⟩, hpp, hncop⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp_ncop : ¬ p.Coprime q := fun hc => hncop (hc.pow_left k)
    have hp_dvd : p ∣ q := hp.dvd_iff_not_coprime.mpr hp_ncop
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩, k, ⟨hk, ?_⟩, rfl⟩
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hn_le
  have h2 : ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n ≤
      ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    exact Finset.sum_le_sum (fun p _ => sum_image_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg))
  have h3 : ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) ≤
      (q.primeFactors.card : ℝ) * Real.log x := by
    calc ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k)
        ≤ ∑ p ∈ q.primeFactors, Real.log x := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          have hterm_k : ∀ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) = Real.log p := by
            intro k hk
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
          rw [Finset.sum_congr rfl hterm_k, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          have hpow_le : (p : ℝ) ^ Nat.log p ⌊x⌋₊ ≤ x := by
            have hnat : p ^ Nat.log p ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self p (by omega)
            have h1' : ((p ^ Nat.log p ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
            push_cast at h1'
            exact h1'.trans (Nat.floor_le hx0.le)
          have hpow_pos : 0 < (p : ℝ) ^ Nat.log p ⌊x⌋₊ := by
            have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
            positivity
          calc (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p
              = Real.log ((p : ℝ) ^ Nat.log p ⌊x⌋₊) := (Real.log_pow (p : ℝ) (Nat.log p ⌊x⌋₊)).symm
            _ ≤ Real.log x := Real.log_le_log hpow_pos hpow_le
      _ = (q.primeFactors.card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    have hpow_le_q : 2 ^ q.primeFactors.card ≤ q := by
      have h1' : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by
        rw [Finset.prod_const]
      have h2' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      have h3' : ∏ p ∈ q.primeFactors, p ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      omega
    have hpow_le_qR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
    exact Real.log_le_log (by positivity) hpow_le_qR
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hcard hlogx_nn)))

private lemma prim_char_mod_bound
    (hprim : ∀ (x2 : ℝ) (x3 : ℕ) [NeZero x3] (x5 : DirichletCharacter ℂ x3),
      (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive →
      x5 ≠ (1 : DirichletCharacter ℂ x3) →
      ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(Λ x11) * x5 ↑x11‖ ≤
        √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    {x : ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hq : 3 ≤ q) (hqx : (q : ℝ) < √x) (hχ1 : χ ≠ 1) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(Λ n) * χ ↑n‖ ≤
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by
  set d := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_ne0 : d ≠ 0 := χ.conductor_ne_zero
  have : NeZero d := ⟨hd_ne0⟩
  have hd_ge3 : 3 ≤ d := conductor_ge_three_of_ne_one hχ1
  have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) hd_dvd
  by_cases hdq : d = q
  · have hprim_χ : χ.IsPrimitive := χ.isPrimitive_def.mpr hdq
    exact hprim x q χ hx hq hqx hprim_χ hχ1
  · have h2d_le_q : 2 * d ≤ q := by
      rcases hd_dvd with ⟨k, hk⟩
      have hk_ge2 : 2 ≤ k := by
        by_contra hk2
        have hk_le1 : k ≤ 1 := by omega
        rcases eq_or_lt_of_le hk_le1 with rfl | hk0
        · exact hdq (by omega)
        · have : k = 0 := by omega
          subst this; omega
      nlinarith
    have hdx : (d : ℝ) < √x := lt_of_le_of_lt (by exact_mod_cast hd_le_q) hqx
    have hχ0_prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ0_ne1 : χ.primitiveCharacter ≠ 1 := by
      intro h1
      apply hχ1
      rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
    have hbd0 := hprim x d χ.primitiveCharacter hx hd_ge3 hdx hχ0_prim hχ0_ne1
    have hdiff := conductor_change_sum_le hq χ hx
    have hsplit : ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) =
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)) +
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have htri : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ +
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d))‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hsqx0 : 0 < √x := Real.sqrt_pos.mpr hx0
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlog_d_le : Real.log (d : ℝ) ≤ Real.log (q : ℝ) - Real.log 2 := by
      have h2d_le_qR : 2 * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2d_le_q
      have hlg := Real.log_le_log (by positivity) h2d_le_qR
      rw [Real.log_mul (by norm_num) hd_pos.ne'] at hlg
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlogd_le_logq : Real.log (d : ℝ) ≤ Real.log (q : ℝ) := by linarith
    have hbd0' : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) -
          √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by
      have hmul1 : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤
          (Real.log (q : ℝ) - Real.log 2) * Real.log x / (2 * Real.pi) := by gcongr
      have hmul2 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * Real.log (q : ℝ) := by gcongr
      have hsub_eq :
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            (Real.log ↑q - Real.log 2) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) =
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) -
            √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by ring
      calc ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖
          ≤ √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d) := hbd0
        _ ≤ √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              (Real.log ↑q - Real.log 2) * Real.log x / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by
            refine mul_le_mul_of_nonneg_left ?_ hsqx0.le
            linarith
        _ = _ := hsub_eq
    have herr_le : Real.log (q : ℝ) / Real.log 2 * Real.log x ≤
        √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by
      refine mul_le_mul_of_nonneg_right ?_ hlogx_nn
      have hlogq_half : Real.log (q : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
        have hlg := Real.log_le_log hq_pos hqx.le
        rwa [Real.sqrt_eq_rpow, Real.log_rpow hx0] at hlg
      have hlogx_rpow : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
        rw [Real.log_rpow hx0] at h4
        linarith
      have hx4_ge : (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have h100 : (100 : ℝ) = ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [show (10 : ℝ) ^ (8 : ℕ) = (100 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h100]
        exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hsqx_eq : √x = (x ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hx4_sq : 100 * x ^ (1 / 4 : ℝ) ≤ √x := by
        rw [hsqx_eq]
        nlinarith [hx4_ge]
      have hlogq_sqx : Real.log (q : ℝ) ≤ 0.02 * √x := by linarith
      have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpi_lt : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
      have h1' : Real.log (q : ℝ) / Real.log 2 ≤ 0.03 * √x := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [hlogq_sqx, hlog2_gt, hsqx0.le]
      have h2' : (0.03 : ℝ) ≤ Real.log 2 / ((2 : ℝ) * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hlog2_gt, hpi_lt]
      nlinarith [h1', h2', hsqx0.le]
    linarith [htri, hbd0', hdiff, herr_le]


end GrhLowerOrtho

theorem Conjectures.Cuts.Task43c036214921c6261411cfaf : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) → (10 : ℝ) ^ (8 : ℕ) ≤ x2 → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q _ χ hy hq hqx hχ h8
  exact prim_char_mod_bound
    (fun x2 x3 _ x5 hx hq hqx hp h1 =>
      Conjectures.Cuts.Task9f52e54ebbff9f85ee741a46 hGRH x2 x3 x5 hx hq hqx hp h1)
    χ h8 hq hqx hχ

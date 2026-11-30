import Mathlib

private lemma fraction_product_le (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (Finset.mem_insert_self ..)
    have old (p : ℕ) (hp : p ∈ S) := hs p (Finset.mem_insert_of_mem hp)
    have ha' : 0 < (a : ℝ) - 1 := by
      have h : (2 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have notMem : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : S ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨old p hp, hmax p hp⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have cr : (S.card : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast (show S.card + 2 ≤ a by omega)
    rw [Finset.prod_insert notMem, Finset.card_insert_of_notMem notMem, Nat.cast_add, Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (ih old) (div_nonneg (Nat.cast_nonneg _) ha'.le)).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha').mpr
    linarith

private lemma totient_ratio_le (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / (q.totient : ℝ) ≤ (Nat.log 2 q : ℝ) + 1 := by
  let S := q.primeFactors
  have hs (p : ℕ) (hp : p ∈ S) := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hs
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hf : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have id : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, ((p : ℝ) - 1) := Finset.prod_pos (fun p hp => by
      have h : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
      linarith)
    apply (div_eq_div_iff hf.ne' pos.ne').mpr
    have formula := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul, Nat.cast_prod] at formula
    change (q : ℝ) * _ = _ * (q.totient : ℝ)
    rw [mul_comm _ (q.totient : ℝ)]
    dsimp [S]
    rw [formula]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have h := hs p hp; omega), Nat.cast_one]
  rw [id]
  exact (fraction_product_le S hs).trans (by exact_mod_cast (show S.card + 1 ≤ Nat.log 2 q + 1 by omega))

theorem Conjectures.Cuts.Task0fe0244fc6cfc0c4daa6ffa2 :
    (∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → x3.Coprime x2 → x1 ≤ ↑x2 ^ (2 : ℕ) → -(√x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) ≤ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x8 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x8 - x1 / ↑x2.totient) := by
  intro x q a hx hq _hcop hxq2
  have hsum_nonneg :
      0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos_nat
  have hx_pos : 0 < x := by linarith
  have hsqrt10 : 10 ≤ √x := by
    rw [show (10 : ℝ) = √100 by norm_num]
    exact Real.sqrt_le_sqrt hx
  have hsqrt_le_q : √x ≤ (q : ℝ) := Real.sqrt_le_iff.mpr ⟨hq_pos.le, hxq2⟩
  have hnatlog_le : (Nat.log 2 q : ℝ) ≤ (3 / 2 : ℝ) * Real.log (q : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 q : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using h1
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith [ (show (0 : ℝ) ≤ (Nat.log 2 q : ℝ) by positivity) ]
  have hratio : (q : ℝ) / (q.totient : ℝ) ≤ (3 / 2 : ℝ) * Real.log (q : ℝ) + 1 :=
    (totient_ratio_le q hq_pos_nat).trans (by linarith)
  have hexp9 : Real.exp 9 < x ^ 2 := by
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 9 < (272 / 100 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)
    have hx2 : (10000 : ℝ) ≤ x ^ 2 := by nlinarith
    linarith [show (272 / 100 : ℝ) ^ 9 < 10000 by norm_num]
  have hlogx_92 : (9 / 2 : ℝ) < Real.log x := by
    have hlog_sq : 9 < Real.log (x ^ 2) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp9
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    linarith
  have hlogq_half : (1 / 2 : ℝ) * Real.log x ≤ Real.log (q : ℝ) := by
    have h1 : Real.log x ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log hx_pos hxq2
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by
    have h := Real.pi_lt_d2
    norm_num at h ⊢
    exact h
  have hsplit_x : x / (q.totient : ℝ) = (x / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
    field_simp
  suffices hmain :
      x / (q.totient : ℝ) ≤
        √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) by
    linarith
  rcases lt_or_ge x (q : ℝ) with hxq | hqx
  · have hxq1 : x / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hxq.le
    have hlhs : x / (q.totient : ℝ) ≤ (3 / 2 : ℝ) * Real.log (q : ℝ) + 1 := by
      rw [hsplit_x]
      calc
        (x / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ))
          ≤ 1 * ((3 / 2 : ℝ) * Real.log (q : ℝ) + 1) :=
            mul_le_mul hxq1 hratio (by positivity) zero_le_one
        _ = (3 / 2 : ℝ) * Real.log (q : ℝ) + 1 := one_mul _
    have hrhs_ge : 5 * Real.log (q : ℝ) ≤
        √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
      have hnonneg :
          0 ≤ Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x := by positivity
      nlinarith
    linarith
  · have hxq_sqrt : x / (q : ℝ) ≤ √x := by
      rw [div_le_iff₀ hq_pos]
      have hsq : x = √x * √x := (Real.mul_self_sqrt hx_pos.le).symm
      nlinarith
    have hlogq_le_x : Real.log (q : ℝ) ≤ Real.log x := Real.log_le_log hq_pos hqx
    have hbrack :
        (3 / 2 : ℝ) * Real.log (q : ℝ) + 1 ≤
          Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
      have ht1 : (5 / 28 : ℝ) * Real.log x ≤ Real.log x ^ 2 / (8 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have ht2 : (5 / 14 : ℝ) * Real.log x ≤ Real.log (q : ℝ) * Real.log x / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    rw [hsplit_x]
    calc
      (x / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ))
        ≤ √x * ((3 / 2 : ℝ) * Real.log (q : ℝ) + 1) :=
          mul_le_mul hxq_sqrt hratio (by positivity) (Real.sqrt_nonneg x)
      _ ≤ √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hbrack (Real.sqrt_nonneg x)

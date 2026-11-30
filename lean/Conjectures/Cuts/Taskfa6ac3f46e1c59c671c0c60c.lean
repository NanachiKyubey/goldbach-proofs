import Mathlib

open scoped BigOperators
open Filter

private theorem factors_ordered {a b c d : ℕ} (ha : a.Prime)
    (hc : c.Prime) (hd : d.Prime) (he : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hdiv : a ∣ c * d := he ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hdiv with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    subst c
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos he⟩
  · have e := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
    subst d
    rw [mul_comm c a] at he
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos he⟩

private theorem shifted_le_sq {n p X : ℕ} (hp : p ≤ n) (hq : n ≤ X) (hPrime : p.Prime) :
    2 * p * (n - p) + 1 ≤ X^2 := by
  have hTwo := hPrime.two_le
  have hSquare : 1 ≤ p * p := by
    exact le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul hTwo hTwo)
  calc
    2 * p * (n - p) + 1 ≤ 2 * p * (n - p) + (p * p + (n - p) * (n - p)) := by omega
    _ = (p + (n - p))^2 := by ring
    _ ≤ X^2 := by rw [Nat.add_sub_of_le hp]; exact Nat.pow_le_pow_left hq 2

private theorem reciprocal_tail (z X : ℕ) (hz : 2 ≤ z) (hzX : z ≤ X) :
    (∑ r ∈ Finset.Icc z X, 1 / (r : ℝ)^2) ≤ 1 / ((z : ℝ) - 1) := by
  -- A telescoping sum bounds the reciprocal squares.
  let g (r : ℕ) : ℝ := 1 / ((r : ℝ) - 1)
  have hterm (r : ℕ) (hr : r ∈ Finset.Icc z X) : 1 / (r : ℝ)^2 ≤ g r - g (r + 1) := by
    have hrTwo : (2 : ℝ) ≤ r := by exact_mod_cast hz.trans (Finset.mem_Icc.mp hr).1
    have hp : (0 : ℝ) < r := by linarith
    have hm : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    calc
      _ ≤ 1 / (((r : ℝ) - 1) * r) :=
        one_div_le_one_div_of_le (mul_pos hm hp) (by nlinarith)
      _ = g r - g (r + 1) := by
        simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp [ne_of_gt hp, ne_of_gt hm]
        ring
  have hInterval : Finset.Ico z (X + 1) = Finset.Icc z X := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  have htel : (∑ r ∈ Finset.Icc z X, (g r - g (r + 1))) = g z - g (X + 1) := by
    rw [← hInterval, Finset.sum_Ico_eq_sub _ (by omega : z ≤ X + 1),
      Finset.sum_range_sub', Finset.sum_range_sub']
    ring
  calc
    _ ≤ ∑ r ∈ Finset.Icc z X, (g r - g (r + 1)) := Finset.sum_le_sum hterm
    _ = g z - g (X + 1) := htel
    _ ≤ _ := sub_le_self _ (by
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      positivity)

private theorem codes_bound (z X : ℕ) (hz : 2 ≤ z) (hzX : z ≤ X) :
    ((Finset.Icc z X).sigma (fun r => Finset.Icc 1 (X^2 / r^2))).card ≤
      (X : ℝ)^2 / ((z : ℝ) - 1) := by
  rw [Finset.card_sigma]
  push_cast
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  calc
    (∑ r ∈ Finset.Icc z X, (↑(X^2 / r^2) : ℝ)) ≤
        ∑ r ∈ Finset.Icc z X, (X : ℝ)^2 * (1 / (r : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrpos : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hNat : (X^2 / r^2) * r^2 ≤ X^2 := Nat.div_mul_le_self _ _
      rw [mul_one_div]
      apply (le_div_iff₀ (show (0 : ℝ) < (r : ℝ)^2 by positivity)).2
      exact_mod_cast hNat
    _ = (X : ℝ)^2 * (∑ r ∈ Finset.Icc z X, 1 / (r : ℝ)^2) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (reciprocal_tail z X hz hzX) (sq_nonneg _)

theorem Conjectures.Cuts.Taskfa6ac3f46e1c59c671c0c60c :
    (∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => (2 : ℕ) * x7 * (x6 - x7) + (1 : ℕ);       have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ x5 x7 | ((x6 x7 x8).primeFactorsList.all fun (x9 : ℕ) => Decidable.decide (x3 ≤ x9 ^ (24 : ℕ))) = Bool.true};       have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => {x9 ∈ x7 x8 | ¬(x6 x8 x9).primeFactorsList.Nodup};       ↑{x9 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 | (6 : ℕ) ∣ x9 ∧ ↑x3 / Real.log ↑x3 ^ (6 : ℕ) / (8 : ℝ) < ↑(x8 x9).card}.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (3 : ℝ)) := by
  intro A
  have hAsymptotic := (isLittleO_log_rpow_rpow_atTop (↑(A + 6) : ℝ)
    (show 0 < (24 : ℝ)⁻¹ by positivity)).def (show 0 < (1 / 96 : ℝ) by norm_num)
  obtain ⟨C, hC⟩ := eventually_atTop.1 hAsymptotic
  refine ⟨max (3^24) ⌈C⌉₊, ?_⟩
  intro X hX
  have hBig : 3^24 ≤ X := (le_max_left _ _).trans hX
  have hTwo : 2 ≤ X := le_trans (by decide : 2 ≤ 3^24) hBig
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hPow : (Real.log (X : ℝ))^(A + 6) ≤ (1 / 96 : ℝ) * (X : ℝ) ^ (24 : ℝ)⁻¹ := by
    have h := hC (X : ℝ) ((Nat.le_ceil C).trans (by exact_mod_cast (le_max_right _ _).trans hX))
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _),
      Real.norm_of_nonneg (pow_nonneg hLog.le _)] using h
  let z := Nat.nthRoot 24 X
  have hz : 3 ≤ z := (Nat.le_nthRoot_iff (by decide : (24 : ℕ) ≠ 0)).mpr hBig
  have hzX : z ≤ X := by
    have hp : z^24 ≤ X := Nat.pow_nthRoot_le (Or.inl (by decide : (24 : ℕ) ≠ 0))
    exact (Nat.le_self_pow (by decide : 24 ≠ 0) _).trans hp
  have hRootUpper : (X : ℝ) ^ (24 : ℝ)⁻¹ ≤ (z : ℝ) + 1 := by
    have h : X < (z + 1)^24 := Nat.lt_pow_nthRoot_add_one (by decide : (24 : ℕ) ≠ 0) X
    have hReal : (X : ℝ) ≤ ((z : ℝ) + 1)^24 := by exact_mod_cast h.le
    have hmono := Real.rpow_le_rpow hXpos.le hReal (by positivity : (0 : ℝ) ≤ (24 : ℝ)⁻¹)
    have hPower : (((z : ℝ) + 1) ^ (24 : ℕ)) ^ ((24 : ℝ)⁻¹) = (z : ℝ) + 1 := by
      simpa only [Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (x := (z : ℝ) + 1) (n := 24) (by positivity) (by decide))
    rwa [hPower] at hmono
  have hRoot : (X : ℝ) ^ (24 : ℝ)⁻¹ ≤ 2 * ((z : ℝ) - 1) := by
    have hzReal : (3 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)
  let Q := fun n p : ℕ => 2 * p * (n - p) + 1
  let R := fun n : ℕ => (P n).filter (fun p =>
    ((Q n p).primeFactorsList.all fun r => decide (X ≤ r^24)) = true)
  let S := fun n : ℕ => (R n).filter (fun p => ¬ (Q n p).primeFactorsList.Nodup)
  let I := Finset.Ioc (X / 2) X
  let T : ℝ := (X : ℝ) / (Real.log (X : ℝ))^6 / 8
  let Bad := I.filter (fun n => 6 ∣ n ∧ T < ((S n).card : ℝ))
  let pairs := I.sigma S
  let codes := ((Finset.Icc z X).sigma (fun r => Finset.Icc 1 (X^2 / r^2))) ×ˢ
    (Finset.univ : Finset Bool)
  have pairData (a : {a // a ∈ pairs}) :
      a.val.2 ≤ a.val.1 ∧ a.val.1 ≤ X ∧ a.val.2.Prime ∧
        (a.val.1 - a.val.2).Prime ∧
        (∀ r ∈ (Q a.val.1 a.val.2).primeFactorsList, X ≤ r^24) ∧
        ¬ (Q a.val.1 a.val.2).primeFactorsList.Nodup := by
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp a.property
    obtain ⟨hR, hRep⟩ := Finset.mem_filter.mp hb
    obtain ⟨hP, hRough⟩ := Finset.mem_filter.mp hR
    obtain ⟨hp, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hP
    refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hp), (Finset.mem_Ioc.mp ha).2,
      hpPrime, hqPrime, ?_, hRep⟩
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hRough r hr)
  have witness (a : {a // a ∈ pairs}) :
      ∃ r : ℕ, r.Prime ∧ r^2 ∣ Q a.val.1 a.val.2 := by
    have hQ : Q a.val.1 a.val.2 ≠ 0 := by dsimp [Q]; omega
    have hNot : ¬ Squarefree (Q a.val.1 a.val.2) :=
      fun hs => (pairData a).2.2.2.2.2 ((Nat.squarefree_iff_nodup_primeFactorsList hQ).mp hs)
    rw [Nat.squarefree_iff_prime_squarefree] at hNot
    push Not at hNot
    simpa only [pow_two] using hNot
  let r (a : {a // a ∈ pairs}) := Classical.choose (witness a)
  let k (a : {a // a ∈ pairs}) := Q a.val.1 a.val.2 / (r a)^2
  have datum (a : {a // a ∈ pairs}) :
      z ≤ r a ∧ r a ≤ X ∧ 1 ≤ k a ∧ k a ≤ X^2 / (r a)^2 ∧
        Q a.val.1 a.val.2 = k a * (r a)^2 := by
    obtain ⟨hp, hn, hpPrime, _, hRough, _⟩ := pairData a
    obtain ⟨hrPrime, hrDvd⟩ := Classical.choose_spec (witness a)
    change (r a).Prime at hrPrime
    change (r a)^2 ∣ Q a.val.1 a.val.2 at hrDvd
    have hQpos : 0 < Q a.val.1 a.val.2 := by dsimp [Q]; omega
    have hQle : Q a.val.1 a.val.2 ≤ X^2 := shifted_le_sq hp hn hpPrime
    have hrLe := (Nat.le_of_dvd hQpos hrDvd).trans hQle
    have hrMem : r a ∈ (Q a.val.1 a.val.2).primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd hQpos.ne' hrPrime).2 (dvd_trans (dvd_pow_self _ (by decide)) hrDvd)
    have hEq : Q a.val.1 a.val.2 = k a * (r a)^2 := by
      dsimp [k]
      exact (Nat.div_mul_cancel hrDvd).symm
    refine ⟨?_, ?_,
      Nat.div_pos (Nat.le_of_dvd hQpos hrDvd) (pow_pos hrPrime.pos 2),
      Nat.div_le_div_right hQle, hEq⟩
    · by_contra! h
      have hh := Nat.pow_lt_pow_left h (by decide : (24 : ℕ) ≠ 0)
      exact (not_lt_of_ge (hRough _ hrMem)) (hh.trans_le
        (Nat.pow_nthRoot_le (Or.inl (by decide : (24 : ℕ) ≠ 0))))
    · by_contra! h
      exact (not_lt_of_ge hrLe) (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  -- The product determines the two prime factors up to swapping them.
  let encode (a : {a // a ∈ pairs}) : (Σ _ : ℕ, ℕ) × Bool :=
    (⟨r a, k a⟩, decide (a.val.2 ≤ a.val.1 - a.val.2))
  have hPairs : pairs.card ≤ codes.card := by
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn encode
    · intro a _
      obtain ⟨hr₁, hr₂, hk₁, hk₂, _⟩ := datum a
      exact Finset.mem_product.mpr
        ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr₁, hr₂⟩,
          Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩⟩, Finset.mem_univ _⟩
    · intro a _ b _ he
      have hr : r a = r b := congrArg (fun u : (Σ _ : ℕ, ℕ) × Bool => u.1.1) he
      have hk : k a = k b := congrArg (fun u : (Σ _ : ℕ, ℕ) × Bool => u.1.2) he
      have hf := congrArg Prod.snd he
      change decide (a.val.2 ≤ a.val.1 - a.val.2) = decide (b.val.2 ≤ b.val.1 - b.val.2) at hf
      have hOrder : a.val.2 ≤ a.val.1 - a.val.2 ↔ b.val.2 ≤ b.val.1 - b.val.2 := by
        simpa only [decide_eq_decide] using hf
      have hQa : Q a.val.1 a.val.2 = Q b.val.1 b.val.2 := by
        rw [(datum a).2.2.2.2, (datum b).2.2.2.2, hr, hk]
      have hm : a.val.2 * (a.val.1 - a.val.2) = b.val.2 * (b.val.1 - b.val.2) := by
        dsimp [Q] at hQa
        simp only [mul_assoc] at hQa
        omega
      obtain ⟨ha, _, hpa, _, _⟩ := pairData a
      obtain ⟨hb, _, hpb, hqb, _⟩ := pairData b
      have hEqual : a.val.2 = b.val.2 ∧ a.val.1 - a.val.2 = b.val.1 - b.val.2 := by
        rcases factors_ordered hpa hpb hqb hm with h | ⟨h₁, h₂⟩
        · exact h
        · by_cases h : a.val.2 ≤ a.val.1 - a.val.2
          · have := hOrder.mp h
            omega
          · have := mt hOrder.mpr h
            omega
      apply Subtype.ext
      rcases a with ⟨⟨n, p⟩, _⟩
      rcases b with ⟨⟨m, q⟩, _⟩
      simp only at ha hb hEqual ⊢
      have hnm : n = m := by omega
      subst m
      rw [hEqual.1]
  have hCodes : (codes.card : ℝ) ≤ 2 * (X : ℝ)^2 / ((z : ℝ) - 1) := by
    change (↑((((Finset.Icc z X).sigma (fun r => Finset.Icc 1 (X^2 / r^2))) ×ˢ
      (Finset.univ : Finset Bool)).card) : ℝ) ≤ _
    have hBool : (Finset.univ : Finset Bool).card = 2 := by decide
    rw [Finset.card_product, hBool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (X : ℝ)^2 / ((z : ℝ) - 1) * 2 :=
        mul_le_mul_of_nonneg_right (codes_bound z X (by omega) hzX) (by norm_num)
      _ = _ := by ring
  -- Each exceptional target contributes more than T pairs to the same global count.
  have hBadCount : (Bad.card : ℝ) * T ≤ (pairs.card : ℝ) := by
    rw [Finset.card_sigma]
    push_cast
    calc
      _ = ∑ _n ∈ Bad, T := by simp
      _ ≤ ∑ n ∈ Bad, ((S n).card : ℝ) := Finset.sum_le_sum
        (fun n hn => (Finset.mem_filter.mp hn).2.2.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
  have hzPos : 0 < (z : ℝ) - 1 := by
    have hzR : (3 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hPairBound : (Bad.card : ℝ) * T ≤ 2 * (X : ℝ)^2 / ((z : ℝ) - 1) :=
    hBadCount.trans ((by exact_mod_cast hPairs : (pairs.card : ℝ) ≤ codes.card).trans hCodes)
  have hWeighted : (Bad.card : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ) / 3 := by
    have hMain : (Bad.card : ℝ) * ((X : ℝ) / (Real.log (X : ℝ))^6 / 8) ≤
        2 * (X : ℝ)^2 / ((z : ℝ) - 1) := hPairBound
    have hNum : (Bad.card : ℝ) * ((z : ℝ) - 1) ≤
        16 * (X : ℝ) * (Real.log (X : ℝ))^6 := by
      have h₁ := (le_div_iff₀ hzPos).mp hMain
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 8 * (Real.log (X : ℝ))^6 by positivity)
      have hden : (Real.log (X : ℝ))^6 ≠ 0 := pow_ne_zero _ hLog.ne'
      field_simp [hden] at h₂
      apply le_of_mul_le_mul_right _ hXpos
      nlinarith only [h₂]
    have hMul := mul_le_mul_of_nonneg_right hNum (pow_nonneg hLog.le A)
    have hSmall : (Real.log (X : ℝ))^(A + 6) ≤ ((z : ℝ) - 1) / 48 := by
      have haux := mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 1 / 96)
      linarith only [hPow, haux]
    apply le_of_mul_le_mul_right _ hzPos
    calc
      _ = ((Bad.card : ℝ) * ((z : ℝ) - 1)) * (Real.log (X : ℝ))^A := by ring
      _ ≤ 16 * (X : ℝ) * (Real.log (X : ℝ))^6 * (Real.log (X : ℝ))^A := hMul
      _ = 16 * (X : ℝ) * (Real.log (X : ℝ))^(A + 6) := by rw [pow_add]; ring
      _ ≤ 16 * (X : ℝ) * (((z : ℝ) - 1) / 48) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = (X : ℝ) / 3 * ((z : ℝ) - 1) := by ring
  exact hWeighted

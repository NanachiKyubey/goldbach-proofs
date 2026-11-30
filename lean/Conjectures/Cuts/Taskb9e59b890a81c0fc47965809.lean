import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma mod_two_mul_eq_of_odd {m n a : ℕ} (hodd : Odd m) (hm : n % m = a % m)
    (h2 : n % 2 = a % 2) : n % (2 * m) = a % (2 * m) := by
  obtain ⟨k, rfl⟩ := hodd
  have hn1 : n % (2 * (2 * k + 1)) % (2 * k + 1) = n % (2 * k + 1) :=
    Nat.mod_mod_of_dvd n ⟨2, by ring⟩
  have ha1 : a % (2 * (2 * k + 1)) % (2 * k + 1) = a % (2 * k + 1) :=
    Nat.mod_mod_of_dvd a ⟨2, by ring⟩
  have hn2 : n % (2 * (2 * k + 1)) % 2 = n % 2 :=
    Nat.mod_mod_of_dvd n ⟨2 * k + 1, by ring⟩
  have ha2 : a % (2 * (2 * k + 1)) % 2 = a % 2 :=
    Nat.mod_mod_of_dvd a ⟨2 * k + 1, by ring⟩
  have hlt1 : n % (2 * (2 * k + 1)) < 2 * (2 * k + 1) := Nat.mod_lt n (by omega)
  have hlt2 : a % (2 * (2 * k + 1)) < 2 * (2 * k + 1) := Nat.mod_lt a (by omega)
  set x := n % (2 * (2 * k + 1))
  set y := a % (2 * (2 * k + 1))
  have hx : x % (2 * k + 1) = x ∨ x % (2 * k + 1) + (2 * k + 1) = x := by
    rcases lt_or_ge x (2 * k + 1) with h | h
    · left; exact Nat.mod_eq_of_lt h
    · right
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have hy : y % (2 * k + 1) = y ∨ y % (2 * k + 1) + (2 * k + 1) = y := by
    rcases lt_or_ge y (2 * k + 1) with h | h
    · left; exact Nat.mod_eq_of_lt h
    · right
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

theorem Conjectures.Cuts.Taskb9e59b890a81c0fc47965809 :
    ∀ (x1 x2 x3 : ℕ), Odd x1 → x2.Coprime ((2 : ℕ) * x1) →
      |∑ x6 ∈ Finset.range (x3 + (1 : ℕ)) with x6 % ((2 : ℕ) * x1) = x2 % ((2 : ℕ) * x1),
          ArithmeticFunction.vonMangoldt x6 -
       ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)) with x6 % x1 = x2 % x1,
          ArithmeticFunction.vonMangoldt x6| ≤ Real.log ↑x3 := by
  intro m a x hodd hcop
  classical
  set S1 : Finset ℕ := (Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m))
  set S2 : Finset ℕ := (Finset.range (x + 1)).filter (fun n => n % m = a % m)
  have hsub : S1 ⊆ S2 := by
    intro n hn
    simp only [S1, S2, Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have h1 : n % (2 * m) % m = n % m := Nat.mod_mod_of_dvd n ⟨2, by ring⟩
    have h2 : a % (2 * m) % m = a % m := Nat.mod_mod_of_dvd a ⟨2, by ring⟩
    rw [← h1, ← h2, hn.2]
  have hdiff_eq :
      |∑ n ∈ S1, ArithmeticFunction.vonMangoldt n - ∑ n ∈ S2, ArithmeticFunction.vonMangoldt n| =
        ∑ n ∈ S2 \ S1, ArithmeticFunction.vonMangoldt n := by
    rw [abs_sub_comm]
    have hsdiff := Finset.sum_sdiff hsub (f := fun n => ArithmeticFunction.vonMangoldt n)
    have hsub_eq :
        ∑ n ∈ S2, ArithmeticFunction.vonMangoldt n - ∑ n ∈ S1, ArithmeticFunction.vonMangoldt n =
          ∑ n ∈ S2 \ S1, ArithmeticFunction.vonMangoldt n := by linarith
    rw [hsub_eq, abs_of_nonneg]
    exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  change |∑ n ∈ S1, ArithmeticFunction.vonMangoldt n - ∑ n ∈ S2, ArithmeticFunction.vonMangoldt n| ≤
    Real.log (x : ℝ)
  rw [hdiff_eq]
  have ha_odd : a % 2 = 1 := by
    have hc2 : a.Coprime 2 := Nat.Coprime.coprime_mul_right_right hcop
    have hndvd : ¬ (2 ∣ a) := by
      intro hd
      have h1 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd hd (dvd_refl 2)
      rw [hc2.gcd_eq_one] at h1
      omega
    omega
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · have hzero : ∑ n ∈ S2 \ S1, ArithmeticFunction.vonMangoldt n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn0 : n = 0 := by
        have hmem := (Finset.mem_sdiff.mp hn).1
        have hr := (Finset.mem_filter.mp hmem).1
        simp only [Finset.mem_range] at hr
        omega
      rw [hn0]
      simp
    rw [hzero]
    simp
  · set T : Finset ℕ := (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k)
    have hsupport : ∀ n ∈ S2 \ S1, n ∉ T → ArithmeticFunction.vonMangoldt n = 0 := by
      intro n hn hnT
      by_contra hne
      have hpp : IsPrimePow n := by
        by_contra hnot
        exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])
      obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
      have heven : p ^ k % 2 = 0 := by
        have hmem := Finset.mem_sdiff.mp hn
        have hm := (Finset.mem_filter.mp hmem.1).2
        have hnot1 : ¬ (p ^ k % (2 * m) = a % (2 * m)) := by
          intro heq
          exact hmem.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem.1).1, heq⟩)
        by_contra hodd_n
        have h2eq : p ^ k % 2 = a % 2 := by omega
        exact hnot1 (mod_two_mul_eq_of_odd hodd hm h2eq)
      have h2dvd : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero heven
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp h2p).symm
      subst hp2
      have hle : 2 ^ k ≤ x := by
        have hr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
        simp only [Finset.mem_range] at hr
        omega
      have hk_le : k ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide : 1 < 2) hle
      exact hnT (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩)
    have hsum_inter :
        ∑ n ∈ S2 \ S1, ArithmeticFunction.vonMangoldt n =
          ∑ n ∈ (S2 \ S1) ∩ T, ArithmeticFunction.vonMangoldt n := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro n hn hn_inter
      have hnT : n ∉ T := by
        intro hT
        exact hn_inter (Finset.mem_inter.mpr ⟨hn, hT⟩)
      exact hsupport n hn hnT
    have hle_T :
        ∑ n ∈ (S2 \ S1) ∩ T, ArithmeticFunction.vonMangoldt n ≤
          ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hT_eq :
        ∑ n ∈ T, ArithmeticFunction.vonMangoldt n = (Nat.log 2 x : ℝ) * Real.log 2 := by
      rw [Finset.sum_image]
      · have hconst :
            ∀ k ∈ Finset.Icc 1 (Nat.log 2 x), ArithmeticFunction.vonMangoldt (2 ^ k) = Real.log 2 := by
          intro k hk
          have hk0 : k ≠ 0 := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : Nat.log 2 x + 1 - 1 = Nat.log 2 x := by omega
        rw [this]
      · intro k1 _ k2 _ heq
        exact Nat.pow_right_injective (by decide : 1 < 2) heq
    have hlog_le : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      have hpow : (2 ^ Nat.log 2 x : ℕ) ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hpowR : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast hpow
      have h1 : (Nat.log 2 x : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 x) :=
        (Real.log_pow 2 (Nat.log 2 x)).symm
      rw [h1]
      exact Real.log_le_log (by positivity) hpowR
    linarith [hsum_inter, hle_T, hT_eq, hlog_le]

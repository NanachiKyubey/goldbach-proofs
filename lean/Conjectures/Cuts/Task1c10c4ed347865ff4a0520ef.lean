import Mathlib
import Conjectures.Goldbach.CosetLograngeAp

noncomputable section

namespace Task1c10c4edProof

open Finset Filter MeasureTheory
open scoped Topology BigOperators

/-! ### Section 1: Interval `I(n)` and basic sum identities -/

def I_fin (n : ℕ) : Finset ℕ :=
  {k ∈ Finset.range (n + 1) | 3 * k ≤ 2 * n ∧ 2 * n ≤ 6 * k}

def aI (n : ℕ) : ℕ := (n + 2) / 3

def bI (n : ℕ) : ℕ := (2 * n) / 3

lemma I_fin_eq_Icc {n : ℕ} (_hn : 6 ≤ n) :
    I_fin n = Finset.Icc (aI n) (bI n) := by
  ext k
  simp only [I_fin, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, aI, bI]
  omega

lemma aI_pos {n : ℕ} (hn : 6 ≤ n) : 1 ≤ aI n := by
  dsimp [aI]; omega

lemma aI_le_bI {n : ℕ} (hn : 6 ≤ n) : aI n ≤ bI n := by
  dsimp [aI, bI]; omega

lemma bI_le_sub_two {n : ℕ} (hn : 6 ≤ n) : bI n ≤ n - 2 := by
  dsimp [bI]; omega

lemma I_fin_card_eq {n : ℕ} (hn : 6 ≤ n) :
    (I_fin n).card = bI n + 1 - aI n := by
  rw [I_fin_eq_Icc hn, Nat.card_Icc]

lemma I_fin_card_lower {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) / 3 - 2 ≤ ((I_fin n).card : ℝ) := by
  have hcard := I_fin_card_eq hn
  have h1 : n ≤ 3 * (bI n + 1 - aI n) + 6 := by
    dsimp [aI, bI]; omega
  rw [hcard]
  have h1R : (n : ℝ) ≤ 3 * ((bI n + 1 - aI n : ℕ) : ℝ) + 6 := by exact_mod_cast h1
  linarith

lemma I_fin_card_upper {n : ℕ} (hn : 6 ≤ n) :
    ((I_fin n).card : ℝ) ≤ (n : ℝ) / 3 + 2 := by
  have hcard := I_fin_card_eq hn
  have h1 : 3 * (bI n + 1 - aI n) ≤ n + 6 := by
    dsimp [aI, bI]; omega
  rw [hcard]
  have h1R : 3 * ((bI n + 1 - aI n : ℕ) : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast h1
  linarith

lemma sum_I_fin_eq_sub {M : Type*} [AddCommGroup M] (f : ℕ → M) {n : ℕ} (hn : 6 ≤ n) :
    ∑ k ∈ I_fin n, f k = (∑ k ∈ Finset.range (bI n + 1), f k) - ∑ k ∈ Finset.range (aI n), f k := by
  have hdisj : Disjoint (Finset.range (aI n)) (I_fin n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [I_fin_eq_Icc hn, Finset.mem_Icc] at hk2
    omega
  have hunion : Finset.range (aI n) ∪ I_fin n = Finset.range (bI n + 1) := by
    ext k
    rw [Finset.mem_union, Finset.mem_range, I_fin_eq_Icc hn, Finset.mem_Icc, Finset.mem_range]
    have := aI_le_bI hn
    omega
  have hsum := Finset.sum_union hdisj (f := f)
  rw [hunion] at hsum
  exact eq_sub_of_add_eq' hsum.symm

lemma primeSum_I_fin_eq {n : ℕ} (hn : 6 ≤ n) (α : ℝ) :
    (∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α)) =
      GoldbachMajorArc.primeSum (bI n) α - GoldbachMajorArc.primeSum (aI n - 1) α := by
  have ha : 1 ≤ aI n := aI_pos hn
  have ha1 : aI n - 1 + 1 = aI n := Nat.sub_add_cancel ha
  rw [sum_I_fin_eq_sub (fun k => (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α)) hn]
  simp only [GoldbachMajorArc.primeSum, ha1]

lemma kernel_I_fin_eq {n : ℕ} (hn : 6 ≤ n) (β : ℝ) :
    (∑ k ∈ I_fin n, GoldbachMajorArc.phase ((k : ℝ) * β)) =
      GoldbachMajorArc.kernel (bI n) β - GoldbachMajorArc.kernel (aI n - 1) β := by
  have ha : 1 ≤ aI n := aI_pos hn
  have ha1 : aI n - 1 + 1 = aI n := Nat.sub_add_cancel ha
  rw [sum_I_fin_eq_sub (fun k => GoldbachMajorArc.phase ((k : ℝ) * β)) hn]
  simp only [GoldbachMajorArc.kernel, ha1]

/-! ### Section 2: LHS asymptotic via CosetLograngeAp mod 30 -/

def L_factor (m : ℕ) : ℝ :=
  (45 / 32 : ℝ) * (if 3 ∣ m then 2 else 1) * (if 5 ∣ m then 4 / 3 else 1)

private lemma mod30_coprime_card_even :
    ∀ m0 : Fin 30, m0.1 % 2 = 0 →
      (((Finset.range 30).filter (fun r => r.Coprime 30)).filter
        (fun r => ((m0.1 + 30 - r) % 30).Coprime 30)).card =
        (if 3 ∣ m0.1 then 2 else 1) * (if 5 ∣ m0.1 then 4 else 3) := by
  decide

private lemma coprime_mod_left_iff (a b : ℕ) (_hb : 0 < b) :
    (a % b).Coprime b ↔ a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec b a, Nat.gcd_comm]

private lemma coprime_sub_iff_mod30 {m k : ℕ} (hk : k ≤ m) :
    (m - k).Coprime 30 ↔ ((m % 30 + 30 - k % 30) % 30).Coprime 30 := by
  have h30 : (0 : ℕ) < 30 := by decide
  rw [← coprime_mod_left_iff (m - k) 30 h30,
    ← coprime_mod_left_iff ((m % 30 + 30 - k % 30) % 30) 30 h30]
  have h1 : ((m - k : ℕ) : ZMod 30) = (m : ZMod 30) - (k : ZMod 30) := Nat.cast_sub hk
  have hk30 : k % 30 ≤ m % 30 + 30 := by
    have := Nat.mod_lt k h30
    omega
  have hm_mod : ((m % 30 : ℕ) : ZMod 30) = (m : ZMod 30) := ZMod.natCast_mod m 30
  have hk_mod : ((k % 30 : ℕ) : ZMod 30) = (k : ZMod 30) := ZMod.natCast_mod k 30
  have h2 : ((m % 30 + 30 - k % 30 : ℕ) : ZMod 30) = (m : ZMod 30) - (k : ZMod 30) := by
    rw [Nat.cast_sub hk30, Nat.cast_add, hm_mod, hk_mod, ZMod.natCast_self, add_zero]
  have hz : ((m - k : ℕ) : ZMod 30) = ((m % 30 + 30 - k % 30 : ℕ) : ZMod 30) := h1.trans h2.symm
  have hval := congrArg ZMod.val hz
  simp only [ZMod.val_natCast] at hval
  rw [hval, Nat.mod_mod]

lemma L_factor_eq_sum_mod30 {m : ℕ} (hm : Even m) :
    (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30),
      if ((m % 30 + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0) / 8 =
      L_factor m := by
  have hm2 : (m % 30) % 2 = 0 := by
    obtain ⟨t, rfl⟩ := hm
    have h1 : t + t = 2 * t := by ring
    rw [h1, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_mod_iff (by decide : 2 ∣ 30)]
    exact ⟨t, rfl⟩
  have hc := mod30_coprime_card_even ⟨m % 30, Nat.mod_lt m (by decide)⟩ hm2
  have h3 : 3 ∣ m % 30 ↔ 3 ∣ m := Nat.dvd_mod_iff (by decide : 3 ∣ 30)
  have h5 : 5 ∣ m % 30 ↔ 5 ∣ m := Nat.dvd_mod_iff (by decide : 5 ∣ 30)
  dsimp at hc
  simp only [h3, h5] at hc
  have hsum : (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30),
      if ((m % 30 + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0) =
      (((Finset.range 30).filter (fun r => r.Coprime 30)).filter
        (fun r => ((m % 30 + 30 - r) % 30).Coprime 30)).card * (15 / 4 : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hc]
  dsimp [L_factor]
  by_cases h3' : 3 ∣ m <;> by_cases h5' : 5 ∣ m <;> simp [h3', h5'] <;> norm_num

lemma primeWeight_nonneg (k : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight k := by
  unfold GoldbachMajorArc.primeWeight
  split_ifs with hk
  · exact Real.log_nonneg (by exact_mod_cast hk.one_le)
  · exact le_rfl

lemma primeWeight_le_log {k m : ℕ} (hkm : k ≤ m) :
    GoldbachMajorArc.primeWeight k ≤ Real.log (m : ℝ) := by
  unfold GoldbachMajorArc.primeWeight
  split_ifs with hk
  · exact Real.log_le_log (by exact_mod_cast hk.pos) (by exact_mod_cast hkm)
  · by_cases hm : m = 0
    · subst hm; simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm)

lemma noncoprime_prime_sum_le {S : Finset ℕ} {q : ℕ} (hq : 0 < q)
    (hnc : ∀ k ∈ S, ¬ k.Coprime q) :
    ∑ k ∈ S, GoldbachMajorArc.primeWeight k ≤ (q : ℝ) * Real.log (q : ℝ) := by
  let P := S.filter Nat.Prime
  have hsum : ∑ k ∈ S, GoldbachMajorArc.primeWeight k = ∑ k ∈ P, GoldbachMajorArc.primeWeight k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold GoldbachMajorArc.primeWeight
    split_ifs <;> rfl
  have hsub : P ⊆ Finset.range (q + 1) := by
    intro k hk
    obtain ⟨hkS, hkp⟩ := Finset.mem_filter.mp hk
    have hknc := hnc k hkS
    have hdvd : k ∣ q := hkp.dvd_iff_not_coprime.mpr hknc
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hq hdvd))
  rw [hsum]
  calc
    ∑ k ∈ P, GoldbachMajorArc.primeWeight k
      ≤ ∑ k ∈ Finset.range (q + 1), GoldbachMajorArc.primeWeight k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => primeWeight_nonneg k)
    _ ≤ ∑ _k ∈ Finset.Icc 1 q, Real.log (q : ℝ) := by
        rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le q),
          Finset.sum_insert (by simp)]
        have h0 : GoldbachMajorArc.primeWeight 0 = 0 := by simp [GoldbachMajorArc.primeWeight]
        rw [h0, zero_add]
        exact Finset.sum_le_sum fun k hk => primeWeight_le_log (Finset.mem_Icc.mp hk).2
    _ = (q : ℝ) * Real.log (q : ℝ) := by
        simp [Nat.card_Icc]

private lemma log_25_le_4 : Real.log 25 ≤ 4 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (25 : ℝ) ≤ Real.exp 4 := by
    have he : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    linarith [show (25 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
  rw [← Real.log_exp 4]
  exact Real.log_le_log (by norm_num) h4

private lemma log_30_le_4 : Real.log 30 ≤ 4 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (30 : ℝ) ≤ Real.exp 4 := by
    have he : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    linarith [show (30 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
  rw [← Real.log_exp 4]
  exact Real.log_le_log (by norm_num) h4

private lemma log_4_le_4 : Real.log 4 ≤ 4 :=
  (Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 30)).trans log_30_le_4

private lemma five_log_le_self {x : ℝ} (hx : Real.exp 30 ≤ x) : 5 * Real.log x ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hx
  have h31 : (31 : ℝ) ≤ x := by linarith [Real.add_one_le_exp 30, hx]
  have h1 : Real.log (x / 25) ≤ x / 25 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log x = Real.log (x / 25) + Real.log 25 := by
    rw [Real.log_div hx0.ne' (by norm_num)]; ring
  have h3 := log_25_le_4
  linarith

private lemma sum_I_fin_filter_eq {n q r : ℕ} (hn : 6 ≤ n) :
    ∑ k ∈ (I_fin n).filter (fun k => k % q = r), GoldbachMajorArc.primeWeight k =
      GoldbachMajorArc.classMass (bI n + 1) q r - GoldbachMajorArc.classMass (aI n) q r := by
  unfold GoldbachMajorArc.classMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact sum_I_fin_eq_sub _ hn

lemma lhs_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → Even n →
      (∑ k ∈ I_fin n, ∑ j ∈ Finset.range 3,
        GoldbachMajorArc.primeWeight k *
          if (n + 2 * j - 2 - k).Coprime 30 then (15 / 4 : ℝ) else 0) ≤
        ((I_fin n).card : ℝ) * (∑ j ∈ Finset.range 3, L_factor (n + 2 * j - 2)) +
          C * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨C1, hC1, X1, hX1⟩ := Conjectures.Goldbach.CosetLograngeAp 1 1
  have h30_tot : (30 : ℕ).totient = 8 := by decide
  let M0 : ℕ := max 6 (3 * X1 + 3 * Nat.ceil (Real.exp 30) + 100)
  have hM0_6 : 6 ≤ M0 := le_max_left _ _
  have hM0_X1 : X1 ≤ aI M0 - 1 := by dsimp [M0, aI]; omega
  have hM0_exp : Real.exp 30 ≤ ((aI M0 - 1 : ℕ) : ℝ) := by
    have hle : Nat.ceil (Real.exp 30) ≤ aI M0 - 1 := by dsimp [M0, aI]; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  refine ⟨400 * C1 + 10000, by positivity, M0, fun n hn heven => ?_⟩
  have hn6 : 6 ≤ n := hM0_6.trans hn
  have ha_ge_M0 : aI M0 - 1 ≤ aI n - 1 := by dsimp [aI]; omega
  have ha_ge_X1 : X1 ≤ aI n - 1 := hM0_X1.trans ha_ge_M0
  have ha_le_b : aI n - 1 ≤ bI n := by dsimp [aI, bI]; omega
  have hb_ge_X1 : X1 ≤ bI n := ha_ge_X1.trans ha_le_b
  have ha_le_n : aI n - 1 ≤ n := by dsimp [aI]; omega
  have ha_exp : Real.exp 30 ≤ ((aI n - 1 : ℕ) : ℝ) :=
    hM0_exp.trans (by exact_mod_cast ha_ge_M0)
  have hn_exp : Real.exp 30 ≤ (n : ℝ) :=
    ha_exp.trans (by exact_mod_cast ha_le_n)
  have hlogn_30 : 30 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos 30) hn_exp
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_a : (30 : ℝ) ≤ Real.log ((aI n - 1 : ℕ) : ℝ) := by
    rw [← Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos 30) ha_exp
  have hlog_b : (30 : ℝ) ≤ Real.log (bI n : ℝ) :=
    hlog_a.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 30) ha_exp) (by exact_mod_cast ha_le_b))
  have hlog_lower : Real.log (n : ℝ) / 2 ≤ Real.log ((aI n - 1 : ℕ) : ℝ) := by
    have ha_ge : (n : ℝ) / 4 ≤ ((aI n - 1 : ℕ) : ℝ) := by
      have : n ≤ 4 * (aI n - 1) := by dsimp [aI]; omega
      have hR : (n : ℝ) ≤ 4 * ((aI n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog4 : Real.log 4 ≤ Real.log (n : ℝ) / 2 := by
      have := log_4_le_4; linarith
    calc
      Real.log (n : ℝ) / 2 = Real.log (n : ℝ) - Real.log (n : ℝ) / 2 := by ring
      _ ≤ Real.log (n : ℝ) - Real.log 4 := by linarith
      _ = Real.log ((n : ℝ) / 4) := by rw [Real.log_div hn_pos.ne' (by norm_num)]
      _ ≤ Real.log ((aI n - 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) ha_ge
  let coeff : ℕ → ℝ := fun r =>
    ∑ j ∈ Finset.range 3, if (((n + 2 * j - 2) % 30 + 30 - r) % 30).Coprime 30 then (15 / 4 : ℝ) else 0
  have hcoeff_nonneg : ∀ r, 0 ≤ coeff r := fun r =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hcoeff_le : ∀ r, coeff r ≤ 45 / 4 := fun r => by
    calc
      coeff r ≤ ∑ _j ∈ Finset.range 3, (15 / 4 : ℝ) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
      _ = 45 / 4 := by norm_num
  have hlhs_eq : (∑ k ∈ I_fin n, ∑ j ∈ Finset.range 3,
      GoldbachMajorArc.primeWeight k *
        if (n + 2 * j - 2 - k).Coprime 30 then (15 / 4 : ℝ) else 0) =
      ∑ r ∈ Finset.range 30, coeff r *
        (∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k) := by
    have h1 : (∑ k ∈ I_fin n, ∑ j ∈ Finset.range 3,
        GoldbachMajorArc.primeWeight k *
          if (n + 2 * j - 2 - k).Coprime 30 then (15 / 4 : ℝ) else 0) =
        ∑ k ∈ I_fin n, coeff (k % 30) * GoldbachMajorArc.primeWeight k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ bI n := (Finset.mem_Icc.mp (I_fin_eq_Icc hn6 ▸ hk)).2
      have hk_m : ∀ j ∈ Finset.range 3, k ≤ n + 2 * j - 2 := fun j _ =>
        hk_le.trans (by have := bI_le_sub_two hn6; omega)
      dsimp [coeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mul_comm (GoldbachMajorArc.primeWeight k)]
      simp only [coprime_sub_iff_mod30 (hk_m j hj)]
    rw [h1]
    symm
    calc
      ∑ r ∈ Finset.range 30, coeff r *
          (∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k)
        = ∑ r ∈ Finset.range 30,
            ∑ k ∈ (I_fin n).filter (fun k => k % 30 = r),
              coeff (k % 30) * GoldbachMajorArc.primeWeight k := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [(Finset.mem_filter.mp hk).2]
      _ = ∑ k ∈ I_fin n, coeff (k % 30) * GoldbachMajorArc.primeWeight k :=
          Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by decide))) _
  rw [hlhs_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.range 30) (fun r => r.Coprime 30)]
  have hcop_bound : ∀ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30),
      ∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k ≤
        ((I_fin n).card : ℝ) / 8 + 4 * C1 * (n : ℝ) / Real.log (n : ℝ) := by
    intro r hr
    obtain ⟨hr_lt, hr_cop⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_range] at hr_lt
    rw [sum_I_fin_filter_eq hn6]
    have hb_err := hX1 (bI n) hb_ge_X1 30 (by decide)
      (by simpa only [pow_one, Nat.cast_ofNat] using hlog_b) r hr_lt hr_cop
    have ha_err := hX1 (aI n - 1) ha_ge_X1 30 (by decide)
      (by simpa only [pow_one, Nat.cast_ofNat] using hlog_a) r hr_lt hr_cop
    have ha1 : aI n - 1 + 1 = aI n := Nat.sub_add_cancel (aI_pos hn6)
    change |GoldbachMajorArc.classMass (bI n + 1) 30 r - (bI n : ℝ) / ((30 : ℕ).totient : ℝ)| ≤
      C1 * (bI n : ℝ) / (Real.log (bI n : ℝ)) ^ 1 at hb_err
    change |GoldbachMajorArc.classMass (aI n - 1 + 1) 30 r - ((aI n - 1 : ℕ) : ℝ) / ((30 : ℕ).totient : ℝ)| ≤
      C1 * ((aI n - 1 : ℕ) : ℝ) / (Real.log ((aI n - 1 : ℕ) : ℝ)) ^ 1 at ha_err
    rw [ha1, h30_tot, pow_one] at ha_err
    rw [h30_tot, pow_one] at hb_err
    have hb_le : (bI n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show bI n ≤ n by dsimp [bI]; omega)
    have ha_le : ((aI n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le_n
    have hlog_b_ge : Real.log (n : ℝ) / 2 ≤ Real.log (bI n : ℝ) :=
      hlog_lower.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 30) ha_exp)
        (by exact_mod_cast ha_le_b))
    have hb_rhs : C1 * (bI n : ℝ) / Real.log (bI n : ℝ) ≤ 2 * C1 * (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hlogn_pos]
      calc
        C1 * (bI n : ℝ) * Real.log (n : ℝ) ≤ C1 * (n : ℝ) * Real.log (n : ℝ) := by gcongr
        _ = 2 * C1 * (n : ℝ) * (Real.log (n : ℝ) / 2) := by ring
        _ ≤ 2 * C1 * (n : ℝ) * Real.log (bI n : ℝ) := by gcongr
    have ha_rhs : C1 * ((aI n - 1 : ℕ) : ℝ) / Real.log ((aI n - 1 : ℕ) : ℝ) ≤
        2 * C1 * (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hlogn_pos]
      calc
        C1 * ((aI n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ C1 * (n : ℝ) * Real.log (n : ℝ) := by gcongr
        _ = 2 * C1 * (n : ℝ) * (Real.log (n : ℝ) / 2) := by ring
        _ ≤ 2 * C1 * (n : ℝ) * Real.log ((aI n - 1 : ℕ) : ℝ) := by gcongr
    have hcard_eq : ((I_fin n).card : ℝ) = (bI n : ℝ) - ((aI n - 1 : ℕ) : ℝ) := by
      rw [I_fin_card_eq hn6]
      have hnat : bI n + 1 - aI n = bI n - (aI n - 1) := by
        have := aI_pos hn6; have := aI_le_bI hn6; omega
      rw [hnat, Nat.cast_sub ha_le_b]
    rw [hcard_eq]
    have hb_up := (abs_le.mp hb_err).2
    have ha_lo := (abs_le.mp ha_err).1
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hb_up ha_lo
    have hsum_err : 4 * C1 * (n : ℝ) / Real.log (n : ℝ) =
        2 * C1 * (n : ℝ) / Real.log (n : ℝ) + 2 * C1 * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith
  have hterm1 : (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r *
      (∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k)) ≤
      ((I_fin n).card : ℝ) * (∑ j ∈ Finset.range 3, L_factor (n + 2 * j - 2)) +
        360 * C1 * (n : ℝ) / Real.log (n : ℝ) := by
    have hmain : (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r) / 8 =
        ∑ j ∈ Finset.range 3, L_factor (n + 2 * j - 2) := by
      dsimp [coeff]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hev : Even (n + 2 * j - 2) := by
        obtain ⟨t, rfl⟩ := heven
        refine ⟨t + j - 1, ?_⟩
        omega
      exact L_factor_eq_sum_mod30 hev
    have hcoeff_sum_le : ∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r ≤ 90 := by
      have hcard8 : ((Finset.range 30).filter (fun r => r.Coprime 30)).card = 8 := by decide
      calc
        _ ≤ ∑ _r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), (45 / 4 : ℝ) :=
          Finset.sum_le_sum fun r _ => hcoeff_le r
        _ = ((8 : ℕ) : ℝ) * (45 / 4 : ℝ) := by rw [Finset.sum_const, hcard8, nsmul_eq_mul]
        _ = 90 := by norm_num
    have herr_pos : 0 ≤ 4 * C1 * (n : ℝ) / Real.log (n : ℝ) := by positivity
    have hprod_le : (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r) *
        (4 * C1 * (n : ℝ) / Real.log (n : ℝ)) ≤ 90 * (4 * C1 * (n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff_sum_le herr_pos
    have h360 : 90 * (4 * C1 * (n : ℝ) / Real.log (n : ℝ)) = 360 * C1 * (n : ℝ) / Real.log (n : ℝ) := by ring
    calc
      _ ≤ ∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30),
          coeff r * (((I_fin n).card : ℝ) / 8 + 4 * C1 * (n : ℝ) / Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hcop_bound r hr) (hcoeff_nonneg r)
      _ = ((I_fin n).card : ℝ) * ((∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r) / 8) +
          (∑ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30), coeff r) * (4 * C1 * (n : ℝ) / Real.log (n : ℝ)) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ ((I_fin n).card : ℝ) * (∑ j ∈ Finset.range 3, L_factor (n + 2 * j - 2)) +
          360 * C1 * (n : ℝ) / Real.log (n : ℝ) := by
        rw [hmain]; linarith
  have hterm2 : (∑ r ∈ (Finset.range 30).filter (fun r => ¬ r.Coprime 30), coeff r *
      (∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k)) ≤
      10000 * (n : ℝ) / Real.log (n : ℝ) := by
    have hnc_sum : ∀ r ∈ (Finset.range 30).filter (fun r => ¬ r.Coprime 30),
        ∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k ≤
          30 * Real.log 30 := by
      intro r hr
      have hrnc := (Finset.mem_filter.mp hr).2
      refine noncoprime_prime_sum_le (by decide : 0 < 30) fun k hk => ?_
      have hkr := (Finset.mem_filter.mp hk).2
      rwa [← coprime_mod_left_iff k 30 (by decide), hkr]
    have hbound1 : (∑ r ∈ (Finset.range 30).filter (fun r => ¬ r.Coprime 30), coeff r *
        (∑ k ∈ (I_fin n).filter (fun k => k % 30 = r), GoldbachMajorArc.primeWeight k)) ≤
        30 * (45 / 4) * (30 * Real.log 30) := by
      calc
        _ ≤ ∑ r ∈ (Finset.range 30).filter (fun r => ¬ r.Coprime 30),
            (45 / 4 : ℝ) * (30 * Real.log 30) :=
          Finset.sum_le_sum fun r hr => mul_le_mul (hcoeff_le r) (hnc_sum r hr)
            (Finset.sum_nonneg fun k _ => primeWeight_nonneg k) (by norm_num)
        _ ≤ ∑ _r ∈ Finset.range 30, (45 / 4 : ℝ) * (30 * Real.log 30) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = 30 * (45 / 4) * (30 * Real.log 30) := by simp [mul_assoc]
    have hlog30 := log_30_le_4
    have h5 := five_log_le_self hn_exp
    have hdiv : (5 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := (le_div_iff₀ hlogn_pos).mpr h5
    have h10000 : (50000 : ℝ) ≤ 10000 * (n : ℝ) / Real.log (n : ℝ) := by
      have : 10000 * (5 : ℝ) ≤ 10000 * ((n : ℝ) / Real.log (n : ℝ)) := by gcongr
      linarith [show 10000 * ((n : ℝ) / Real.log (n : ℝ)) = 10000 * (n : ℝ) / Real.log (n : ℝ) by ring]
    linarith
  have hC_pos : 0 ≤ C1 * (n : ℝ) / Real.log (n : ℝ) := by positivity
  have h360_le : 360 * C1 * (n : ℝ) / Real.log (n : ℝ) + 10000 * (n : ℝ) / Real.log (n : ℝ) ≤
      (400 * C1 + 10000) * (n : ℝ) / Real.log (n : ℝ) := by
    have : 360 * (C1 * (n : ℝ) / Real.log (n : ℝ)) ≤ 400 * (C1 * (n : ℝ) / Real.log (n : ℝ)) := by nlinarith
    linarith [show 360 * C1 * (n : ℝ) / Real.log (n : ℝ) = 360 * (C1 * (n : ℝ) / Real.log (n : ℝ)) by ring,
              show 400 * C1 * (n : ℝ) / Real.log (n : ℝ) = 400 * (C1 * (n : ℝ) / Real.log (n : ℝ)) by ring,
              show (400 * C1 + 10000) * (n : ℝ) / Real.log (n : ℝ) =
                400 * C1 * (n : ℝ) / Real.log (n : ℝ) + 10000 * (n : ℝ) / Real.log (n : ℝ) by ring]
  linarith

/-! ### Section 3: Ramanujan sums and unitMean -/

lemma phase_add (x y : ℝ) :
    GoldbachMajorArc.phase (x + y) = GoldbachMajorArc.phase x * GoldbachMajorArc.phase y := by
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_neg (x : ℝ) :
    GoldbachMajorArc.phase (-x) = star (GoldbachMajorArc.phase x) := by
  unfold GoldbachMajorArc.phase
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma phase_int (k : ℤ) :
    GoldbachMajorArc.phase (k : ℝ) = 1 := by
  unfold GoldbachMajorArc.phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

lemma phase_nat (k : ℕ) :
    GoldbachMajorArc.phase (k : ℝ) = 1 := by
  simpa using phase_int (k : ℤ)

lemma norm_phase (x : ℝ) : ‖GoldbachMajorArc.phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma geom_phase_sum {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∑ a ∈ Finset.range d, GoldbachMajorArc.phase ((a : ℝ) * (m : ℝ) / (d : ℝ)) =
      if d ∣ m then (d : ℂ) else 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hdm : d ∣ m
  · rw [ite_eq_left hdm]
    obtain ⟨k, rfl⟩ := hdm
    have hterm : ∀ a ∈ Finset.range d, GoldbachMajorArc.phase ((a : ℝ) * ((d * k : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      intro a _
      have harg : (a : ℝ) * ((d * k : ℕ) : ℝ) / (d : ℝ) = ((a * k : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [harg, phase_nat]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdm]
    let z := GoldbachMajorArc.phase ((m : ℝ) / (d : ℝ))
    have hpow : ∀ a : ℕ, GoldbachMajorArc.phase ((a : ℝ) * (m : ℝ) / (d : ℝ)) = z ^ a := by
      intro a
      dsimp [z, GoldbachMajorArc.phase]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow]
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp [z, GoldbachMajorArc.phase] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hre : 2 * Real.pi * ((m : ℝ) / (d : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simpa [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] using this
      have hmd : (m : ℝ) = (k : ℝ) * (d : ℝ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h1 : (m : ℝ) / (d : ℝ) = (k : ℝ) := mul_left_cancel₀ hpi (by linarith)
        exact (div_eq_iff hdR).mp h1
      have hdz : (d : ℤ) ∣ (m : ℤ) := ⟨k, by exact_mod_cast (by linarith : (m : ℝ) = (d : ℝ) * (k : ℝ))⟩
      exact hdm (Int.natCast_dvd_natCast.mp hdz)
    rw [geom_sum_eq hz_ne]
    have hzd : z ^ d = 1 := by
      rw [← hpow d]
      have harg : (d : ℝ) * (m : ℝ) / (d : ℝ) = (m : ℝ) := by field_simp
      rw [harg, phase_nat]
    rw [hzd, sub_self, zero_div]

def ramanujanSum (q m : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    GoldbachMajorArc.phase ((a : ℝ) * (m : ℝ) / (q : ℝ))

lemma ramanujanSum_sum_divisors (q m : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors, ramanujanSum d m = if q ∣ m then (q : ℂ) else 0 := by
  rw [← geom_phase_sum hq m]
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range q) (t := q.divisors) (g := fun a => Nat.gcd a q)
    (fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q, hq.ne'⟩)
    (fun a => GoldbachMajorArc.phase ((a : ℝ) * (m : ℝ) / (q : ℝ)))
  rw [← hfib]
  refine Finset.sum_bij (fun g _ => q / g) ?_ ?_ ?_ ?_
  · intro g hg
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg), hq.ne'⟩
  · intro g1 hg1 g2 hg2 h
    have h1 := Nat.dvd_of_mem_divisors hg1
    have h2 := Nat.dvd_of_mem_divisors hg2
    have hq1 : g1 * (q / g1) = q := Nat.mul_div_cancel' h1
    have hq2 : g2 * (q / g2) = q := Nat.mul_div_cancel' h2
    have hpos : 0 < q / g1 := Nat.div_pos (Nat.le_of_dvd hq h1) (Nat.pos_of_mem_divisors hg1)
    nlinarith
  · intro d hd
    have hdd := Nat.dvd_of_mem_divisors hd
    refine ⟨q / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdd, hq.ne'⟩, ?_⟩
    exact Nat.div_div_self hdd hq.ne'
  · intro g hg
    have hgd := Nat.dvd_of_mem_divisors hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    let d := q / g
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq hgd) hg_pos
    have hqg : g * d = q := Nat.mul_div_cancel' hgd
    dsimp [ramanujanSum]
    symm
    refine Finset.sum_bij (fun b _ => b * g) ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
      rw [Finset.mem_range] at hb_lt
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · calc
          b * g < d * g := Nat.mul_lt_mul_of_pos_right hb_lt hg_pos
          _ = q := by rw [mul_comm, hqg]
      · calc
          Nat.gcd (b * g) q = Nat.gcd (b * g) (d * g) := by rw [← hqg, mul_comm g d]
          _ = Nat.gcd b d * g := Nat.gcd_mul_right b g d
          _ = 1 * g := by rw [hb_cop]
          _ = g := one_mul g
    · intro b1 _ b2 _ h
      exact Nat.eq_of_mul_eq_mul_right hg_pos h
    · intro a ha
      obtain ⟨ha_lt, ha_gcd⟩ := Finset.mem_filter.mp ha
      rw [Finset.mem_range] at ha_lt
      have hga : g ∣ a := ha_gcd ▸ Nat.gcd_dvd_left a q
      refine ⟨a / g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Nat.div_mul_cancel hga⟩
      · exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm, hqg]; exact ha_lt)
      · have h1 : Nat.gcd (a / g) d * g = g := by
          calc
            Nat.gcd (a / g) d * g = Nat.gcd ((a / g) * g) (d * g) := (Nat.gcd_mul_right (a / g) g d).symm
            _ = Nat.gcd a q := by rw [Nat.div_mul_cancel hga, mul_comm d g, hqg]
            _ = g := ha_gcd
        exact Nat.eq_of_mul_eq_mul_right hg_pos (by simpa using h1)
    · intro b _
      have harg : (b : ℝ) * (m : ℝ) / (d : ℝ) = ((b * g : ℕ) : ℝ) * (m : ℝ) / (q : ℝ) := by
        have hqR : (q : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hqg.symm
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        push_cast
        rw [hqR]
        field_simp
      rw [harg]

lemma ramanujanSum_eq_moebius_sum {q m : ℕ} (hq : 0 < q) :
    ramanujanSum q m =
      ∑ x ∈ q.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ m then (x.2 : ℂ) else 0) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun d => ramanujanSum d m) (g := fun d => if d ∣ m then (d : ℂ) else 0)).mp
    (fun d hd => ramanujanSum_sum_divisors d m hd) q hq
  exact h.symm

lemma ramanujanSum_eq_moebius_of_coprime {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    ramanujanSum q a = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  rw [ramanujanSum_eq_moebius_sum hq]
  have hmem : (q, 1) ∈ q.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one q, hq.ne'⟩
  rw [Finset.sum_eq_single (q, 1)]
  · simp
  · intro x hx hxne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2_dvd : x.2 ∣ q := ⟨x.1, by rw [mul_comm, hx.1]⟩
    by_cases hxa : x.2 ∣ a
    · have hx1 : x.2 = 1 := by
        have h1 : x.2 ∣ Nat.gcd a q := Nat.dvd_gcd hxa hx2_dvd
        rw [hcop] at h1
        exact Nat.eq_one_of_dvd_one h1
      exfalso
      apply hxne
      ext
      · dsimp; nlinarith [hx.1]
      · exact hx1
    · simp [hxa]
  · intro h; exact (h hmem).elim

lemma unitMean_eq_moebius_div_totient {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    GoldbachMajorArc.unitMean q a = (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
  unfold GoldbachMajorArc.unitMean
  have h1 : (∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
      GoldbachMajorArc.phase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) = ramanujanSum q a := by
    unfold ramanujanSum
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ring
  rw [h1, ramanujanSum_eq_moebius_of_coprime hq hcop]

lemma norm_unitMean_le_one (q a : ℕ) (hq : 0 < q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 := by
  unfold GoldbachMajorArc.unitMean
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  calc
    ‖∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
        GoldbachMajorArc.phase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      ≤ ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
          ‖GoldbachMajorArc.phase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
    _ = ∑ _r ∈ (Finset.range q).filter (fun r => r.Coprime q), (1 : ℝ) :=
        Finset.sum_congr rfl fun r _ => norm_phase _
    _ = (q.totient : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]
        exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (Finset.filter_congr fun r _ => Nat.coprime_comm)

lemma sum_coprime_phase_neg_eq_ramanujanSum {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      GoldbachMajorArc.phase (-((m : ℝ) * ((a : ℝ) / (q : ℝ)))) = ramanujanSum q m := by
  have h1 : ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      GoldbachMajorArc.phase (-((m : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      star (ramanujanSum q m) := by
    unfold ramanujanSum
    rw [star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← phase_neg]
    congr 1; ring
  have hreal : star (ramanujanSum q m) = ramanujanSum q m := by
    rw [ramanujanSum_eq_moebius_sum hq, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.2 ∣ m
    · simp [h, mul_comm]
    · simp [h]
  exact h1.trans hreal

lemma ramanujanSum_squarefree_eq {q m : ℕ} (hq : 0 < q) (hsq : Squarefree q) :
    ramanujanSum q m =
      ((ArithmeticFunction.moebius (q / Nat.gcd q m) : ℤ) * ((Nat.gcd q m).totient : ℤ) : ℂ) := by
  classical
  let g := Nat.gcd q m
  let r := q / g
  have hgdvd : g ∣ q := Nat.gcd_dvd_left q m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hq
  have hqg : g * r = q := Nat.mul_div_cancel' hgdvd
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hgdvd) hg_pos
  have hcop_gr : g.Coprime r := by
    by_contra hnc
    obtain ⟨p, hp, hpg, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p * p ∣ q := hqg ▸ Nat.mul_dvd_mul hpg hpr
    exact hp.not_isUnit (hsq p hp2)
  have hmoeb_tot : ∑ x ∈ g.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) = (g.totient : ℂ) := by
    have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
      (f := fun d => (d.totient : ℂ)) (g := fun d => (d : ℂ))).mp
      (fun d _ => by exact_mod_cast Nat.sum_totient d) g hg_pos
    exact h
  rw [ramanujanSum_eq_moebius_sum hq]
  have hfilt : (∑ x ∈ q.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ m then (x.2 : ℂ) else 0)) =
      ∑ y ∈ g.divisorsAntidiagonal,
        (ArithmeticFunction.moebius (y.1 * r) : ℂ) * (y.2 : ℂ) := by
    symm
    refine Finset.sum_bij_ne_zero (fun y _ _ => (y.1 * r, y.2)) ?_ ?_ ?_ ?_
    · intro y hy _
      rw [Nat.mem_divisorsAntidiagonal] at hy ⊢
      refine ⟨?_, hq.ne'⟩
      calc
        y.1 * r * y.2 = (y.1 * y.2) * r := by ring
        _ = g * r := by rw [hy.1]
        _ = q := hqg
    · intro y1 _ _ y2 _ _ heq
      have hfst : y1.1 * r = y2.1 * r := (Prod.ext_iff.mp heq).1
      have hsnd : y1.2 = y2.2 := (Prod.ext_iff.mp heq).2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hr_pos hfst) hsnd
    · intro x hx hnz
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hxm : x.2 ∣ m := by
        by_contra h
        simp [h] at hnz
      have hxq : x.2 ∣ q := ⟨x.1, by rw [mul_comm, hx.1]⟩
      have hxg : x.2 ∣ g := Nat.dvd_gcd hxq hxm
      obtain ⟨d1, hd1⟩ := hxg
      have hx2_pos : 0 < x.2 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hx; exact hq.ne' hx.1.symm
      have hd1_r : x.1 = d1 * r := by
        have : x.1 * x.2 = (d1 * r) * x.2 := by
          calc
            x.1 * x.2 = q := hx.1
            _ = g * r := hqg.symm
            _ = (x.2 * d1) * r := by rw [hd1]
            _ = (d1 * r) * x.2 := by ring
        exact Nat.eq_of_mul_eq_mul_right hx2_pos this
      refine ⟨(d1, x.2), ?_, ?_, ?_⟩
      · rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨by rw [mul_comm, hd1], hg_pos.ne'⟩
      · intro h0
        apply hnz
        rw [hd1_r]
        simp [h0]
      · ext <;> simp [hd1_r]
    · intro y hy _
      rw [Nat.mem_divisorsAntidiagonal] at hy
      have hy2_dvd : y.2 ∣ g := ⟨y.1, by rw [mul_comm, hy.1]⟩
      have hy2_m : y.2 ∣ m := hy2_dvd.trans (Nat.gcd_dvd_right q m)
      simp [hy2_m]
  rw [hfilt]
  have hmult : ∀ y ∈ g.divisorsAntidiagonal,
      (ArithmeticFunction.moebius (y.1 * r) : ℂ) =
        (ArithmeticFunction.moebius r : ℂ) * (ArithmeticFunction.moebius y.1 : ℂ) := by
    intro y hy
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hy1_dvd : y.1 ∣ g := ⟨y.2, hy.1.symm⟩
    have hcop_yr : y.1.Coprime r := hcop_gr.coprime_dvd_left hy1_dvd
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_yr
    push_cast [hm]
    ring
  calc
    ∑ y ∈ g.divisorsAntidiagonal, (ArithmeticFunction.moebius (y.1 * r) : ℂ) * (y.2 : ℂ)
      = ∑ y ∈ g.divisorsAntidiagonal,
          (ArithmeticFunction.moebius r : ℂ) * ((ArithmeticFunction.moebius y.1 : ℂ) * (y.2 : ℂ)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hmult y hy]; ring
    _ = (ArithmeticFunction.moebius r : ℂ) *
          ∑ y ∈ g.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : ℂ) * (y.2 : ℂ) := by
          rw [← Finset.mul_sum]
    _ = (ArithmeticFunction.moebius r : ℂ) * (g.totient : ℂ) := by rw [hmoeb_tot]
    _ = _ := by push_cast; rfl

/-! ### Section 4: Major-arc decomposition and approximation -/

def Q_val (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

def F_fn (n : ℕ) (α : ℝ) : ℂ :=
  ((∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α)) *
      GoldbachMajorArc.primeSum (n + 2) α) *
    ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * α)

def V_I (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ I_fin n, GoldbachMajorArc.phase ((k : ℝ) * β)

def V_N (n : ℕ) (β : ℝ) : ℂ :=
  GoldbachMajorArc.kernel (n + 2) β

def W_q (n q m : ℕ) : ℂ :=
  ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
    V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β)

def arc (n q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - (Q_val n : ℝ) / ((q : ℝ) * n))
    ((a : ℝ) / q + (Q_val n : ℝ) / ((q : ℝ) * n))

def M_set (n : ℕ) : Set ℝ :=
  {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q_val n ∧ a ≤ q ∧ a.Coprime q ∧
    |α - (a : ℝ) / q| ≤ (Q_val n : ℝ) / ((q : ℝ) * n)}

lemma Q_val_le_log_sq {n : ℕ} (hn : 1 ≤ n) :
    (Q_val n : ℝ) ≤ 4 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by
  have h2 := Real.log_two_gt_d9
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  have hnat := Real.natLog_le_logb (n + 2) 2
  simp only [Nat.cast_ofNat, Real.logb] at hnat
  have hpos : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hle : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) := by
    calc
      (Nat.log 2 (n + 2) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 := hnat
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left hpos (by norm_num) hlog2
      _ = 2 * Real.log ((n + 2 : ℕ) : ℝ) := by ring
  have h0 : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  calc
    (Q_val n : ℝ) = ((Nat.log 2 (n + 2) : ℝ)) ^ 2 := by dsimp [Q_val]; push_cast; rfl
    _ ≤ (2 * Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := sq_le_sq' (by linarith) hle
    _ = 4 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := by ring

lemma Q_val_ge_36 {n : ℕ} (hn : 64 ≤ n) : 36 ≤ Q_val n := by
  have hlog : 6 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 6 ≤ n + 2)
  dsimp [Q_val]
  nlinarith

lemma F_fn_periodic (n : ℕ) (α : ℝ) : F_fn n (α + 1) = F_fn n α := by
  have hph : ∀ k : ℕ, GoldbachMajorArc.phase ((k : ℝ) * (α + 1)) =
      GoldbachMajorArc.phase ((k : ℝ) * α) := by
    intro k
    rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
  have hph_neg : ∀ k : ℕ, GoldbachMajorArc.phase (-(k : ℝ) * (α + 1)) =
      GoldbachMajorArc.phase (-(k : ℝ) * α) := by
    intro k
    have : -(k : ℝ) * (α + 1) = -(k : ℝ) * α + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, phase_add, phase_int, mul_one]
  dsimp only [F_fn, GoldbachMajorArc.primeSum]
  have h1 : (∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * (α + 1))) =
      ∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α) :=
    Finset.sum_congr rfl fun k _ => by rw [hph k]
  have h2 : (∑ k ∈ Finset.range (n + 3), (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * (α + 1))) =
      ∑ k ∈ Finset.range (n + 3), (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α) :=
    Finset.sum_congr rfl fun k _ => by rw [hph k]
  have h3 : (∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * (α + 1))) =
      ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * α) :=
    Finset.sum_congr rfl fun j _ => by rw [hph_neg (n + 2 * j - 2)]
  rw [h1, h2, h3]

lemma F_fn_continuous (n : ℕ) : Continuous (F_fn n) := by
  unfold F_fn GoldbachMajorArc.primeSum GoldbachMajorArc.phase
  fun_prop

private lemma mem_arc_iff (n q a : ℕ) (α : ℝ) :
    α ∈ arc n q a ↔ |α - (a : ℝ) / q| ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by
  rw [arc, Set.mem_Icc, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

private lemma arc_disjoint {n q1 a1 q2 a2 : ℕ} (hn : 1 ≤ n) (hQ : 2 * (Q_val n) ^ 2 < n)
    (hq1 : 1 ≤ q1) (hq1Q : q1 ≤ Q_val n) (hc1 : a1.Coprime q1)
    (hq2 : 1 ≤ q2) (hq2Q : q2 ≤ Q_val n) (hc2 : a2.Coprime q2)
    (hne : (q1, a1) ≠ (q2, a2)) :
    Disjoint (arc n q1 a1) (arc n q2 a2) := by
  rw [Set.disjoint_left]
  intro α hα1 hα2
  rw [mem_arc_iff] at hα1 hα2
  have hrat : (a1 : ℝ) / q1 ≠ (a2 : ℝ) / q2 := by
    intro heq
    have hq1_pos : 0 < q1 := by omega
    have hq2_pos : 0 < q2 := by omega
    have h1 : a1 * q2 = a2 * q1 := by
      have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
      have hq2R : (q2 : ℝ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
      exact_mod_cast (div_eq_div_iff hq1R hq2R).mp heq
    have hq_eq : q1 = q2 := by
      have h1d : q1 ∣ q2 := hc1.symm.dvd_of_dvd_mul_left ⟨a2, by linarith⟩
      have h2d : q2 ∣ q1 := hc2.symm.dvd_of_dvd_mul_left ⟨a1, by linarith⟩
      exact Nat.dvd_antisymm h1d h2d
    subst hq_eq
    have ha_eq : a1 = a2 := Nat.eq_of_mul_eq_mul_right hq1_pos h1
    exact hne (by rw [ha_eq])
  have hdiff : (1 : ℝ) / ((q1 : ℝ) * q2) ≤ |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| := by
    have hq1R : (0 : ℝ) < q1 := by exact_mod_cast (by omega : 0 < q1)
    have hq2R : (0 : ℝ) < q2 := by exact_mod_cast (by omega : 0 < q2)
    have hnum_ne : (a1 : ℤ) * q2 - (a2 : ℤ) * q1 ≠ 0 := by
      intro hz
      apply hrat
      rw [div_eq_div_iff hq1R.ne' hq2R.ne']
      exact_mod_cast sub_eq_zero.mp hz
    have hnum_ge : (1 : ℝ) ≤ |((a1 : ℤ) * q2 - (a2 : ℤ) * q1 : ℝ)| := by
      exact_mod_cast Int.one_le_abs hnum_ne
    have heq : (a1 : ℝ) / q1 - (a2 : ℝ) / q2 =
        (((a1 : ℤ) * q2 - (a2 : ℤ) * q1 : ℤ) : ℝ) / ((q1 : ℝ) * q2) := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hq1R hq2R)]
    push_cast at hnum_ge ⊢
    exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq1R hq2R).le
  have htri : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| ≤
      (Q_val n : ℝ) / ((q1 : ℝ) * n) + (Q_val n : ℝ) / ((q2 : ℝ) * n) := by
    calc
      |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| = |((a1 : ℝ) / q1 - α) + (α - (a2 : ℝ) / q2)| := by ring_nf
      _ ≤ |(a1 : ℝ) / q1 - α| + |α - (a2 : ℝ) / q2| := abs_add_le _ _
      _ = |α - (a1 : ℝ) / q1| + |α - (a2 : ℝ) / q2| := by rw [abs_sub_comm ((a1 : ℝ) / q1) α]
      _ ≤ _ := add_le_add hα1 hα2
  have hsum_lt : (Q_val n : ℝ) / ((q1 : ℝ) * n) + (Q_val n : ℝ) / ((q2 : ℝ) * n) <
      (1 : ℝ) / ((q1 : ℝ) * q2) := by
    have hq1R : (0 : ℝ) < q1 := by exact_mod_cast (by omega : 0 < q1)
    have hq2R : (0 : ℝ) < q2 := by exact_mod_cast (by omega : 0 < q2)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hQ2 : (Q_val n : ℝ) * ((q1 : ℝ) + q2) ≤ 2 * (Q_val n : ℝ) ^ 2 := by
      have h1 : (q1 : ℝ) ≤ Q_val n := by exact_mod_cast hq1Q
      have h2 : (q2 : ℝ) ≤ Q_val n := by exact_mod_cast hq2Q
      nlinarith
    have hQn : 2 * (Q_val n : ℝ) ^ 2 < n := by exact_mod_cast hQ
    have hnum : (Q_val n : ℝ) * ((q1 : ℝ) + q2) < n := hQ2.trans_lt hQn
    have heq : (Q_val n : ℝ) / ((q1 : ℝ) * n) + (Q_val n : ℝ) / ((q2 : ℝ) * n) =
        ((Q_val n : ℝ) * ((q1 : ℝ) + q2)) / ((q1 : ℝ) * q2 * n) := by
      field_simp; ring
    have heq2 : (1 : ℝ) / ((q1 : ℝ) * q2) = (n : ℝ) / ((q1 : ℝ) * q2 * n) := by
      field_simp
    rw [heq, heq2]
    exact div_lt_div_of_pos_right hnum (by positivity)
  linarith

lemma M_set_measurable (n : ℕ) : MeasurableSet (M_set n) := by
  have heq : M_set n = ⋃ q ∈ Finset.Icc 1 (Q_val n),
      ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), arc n q a := by
    ext α
    simp only [M_set, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range, mem_arc_iff]
    constructor
    · rintro ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
      exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨Nat.lt_succ_of_le haq, hcop⟩, hdist⟩
    · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hdist⟩
      exact ⟨q, a, hq1, hqQ, Nat.le_of_lt_succ haq, hcop, hdist⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 (Q_val n))) fun q _ =>
    MeasurableSet.biUnion (Finset.countable_toSet ((Finset.range (q + 1)).filter (fun a => a.Coprime q)))
      fun a _ => measurableSet_Icc

private lemma inner_arc_subset_Ioc {n q a : ℕ} (hn : 1 ≤ n) (hQ : 2 * (Q_val n) ^ 2 < n)
    (hq2 : 2 ≤ q) (hqQ : q ≤ Q_val n) (ha : a < q) (hcop : a.Coprime q) :
    arc n q a ⊆ Set.Ioc 0 1 := by
  intro α hα
  rw [mem_arc_iff, abs_sub_le_iff] at hα
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hcop
    omega
  have ha_le : a ≤ q - 1 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ_pos : 1 ≤ Q_val n := hq2.trans hqQ |>.trans' (by omega)
  have hrad : (Q_val n : ℝ) / ((q : ℝ) * n) < 1 / (2 * (q : ℝ)) := by
    have h2Q : 2 * (Q_val n : ℝ) < n := by
      have : 2 * (Q_val n : ℝ) ≤ 2 * (Q_val n : ℝ) ^ 2 := by
        have hQR : (1 : ℝ) ≤ Q_val n := by exact_mod_cast hQ_pos
        nlinarith
      linarith [show 2 * (Q_val n : ℝ) ^ 2 < n from by exact_mod_cast hQ]
    have heq1 : (Q_val n : ℝ) / ((q : ℝ) * n) = (2 * (Q_val n : ℝ)) / (2 * (q : ℝ) * n) := by field_simp
    have heq2 : 1 / (2 * (q : ℝ)) = (n : ℝ) / (2 * (q : ℝ) * n) := by field_simp
    rw [heq1, heq2]
    exact div_lt_div_of_pos_right h2Q (by positivity)
  have hlo : (0 : ℝ) < (a : ℝ) / q - (Q_val n : ℝ) / ((q : ℝ) * n) := by
    have ha1 : (1 : ℝ) / q ≤ (a : ℝ) / q := by gcongr; exact_mod_cast ha_pos
    have : (1 : ℝ) / (2 * q) < 1 / q := by
      exact one_div_lt_one_div_of_lt hqR (by linarith)
    linarith
  have hhi : (a : ℝ) / q + (Q_val n : ℝ) / ((q : ℝ) * n) ≤ 1 := by
    have ha_up : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
      have : (a : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : a + 1 ≤ q)
      rw [le_sub_iff_add_le, ← add_div, div_le_one hqR]
      exact this
    have : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) := by
      exact one_div_le_one_div_of_le hqR (by linarith)
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma integrableOn_sum_indicator {α_set : Finset (ℕ × ℕ)} (S : ℕ × ℕ → Set ℝ)
    (f : ℝ → ℂ) (T : Set ℝ) (h : ∀ p ∈ α_set, IntegrableOn ((S p).indicator f) T) :
    IntegrableOn (fun x => ∑ p ∈ α_set, (S p).indicator f x) T := by
  classical
  induction α_set using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    simp_rw [Finset.sum_insert hps]
    exact (h p (Finset.mem_insert_self p s)).add
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

private lemma integral_sum_indicator {α_set : Finset (ℕ × ℕ)} (S : ℕ × ℕ → Set ℝ)
    (f : ℝ → ℂ) (T : Set ℝ) (h : ∀ p ∈ α_set, IntegrableOn ((S p).indicator f) T) :
    ∫ x in T, ∑ p ∈ α_set, (S p).indicator f x =
      ∑ p ∈ α_set, ∫ x in T, (S p).indicator f x := by
  classical
  induction α_set using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    simp_rw [Finset.sum_insert hps]
    have hs : IntegrableOn (fun x => ∑ q ∈ s, (S q).indicator f x) T :=
      integrableOn_sum_indicator S f T fun q hq => h q (Finset.mem_insert_of_mem hq)
    rw [MeasureTheory.integral_add (h p (Finset.mem_insert_self p s)) hs,
      ih fun q hq => h q (Finset.mem_insert_of_mem hq)]

lemma integral_M_set_eq {n : ℕ} (hn : 6 ≤ n) (hQ : 2 * (Q_val n) ^ 2 < n) (hQ1 : 1 ≤ Q_val n) :
    ∫ α in (0 : ℝ)..1, (M_set n).indicator (F_fn n) α =
      ∑ q ∈ Finset.Icc 1 (Q_val n),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
            F_fn n ((a : ℝ) / q + β) := by
  have hn1 : 1 ≤ n := by omega
  have hQn_lt : (Q_val n : ℝ) / n < 1 / 2 := by
    have h2Q : 2 * (Q_val n : ℝ) < n := by
      have hQR : (1 : ℝ) ≤ Q_val n := by exact_mod_cast hQ1
      have : 2 * (Q_val n : ℝ) ≤ 2 * (Q_val n : ℝ) ^ 2 := by nlinarith
      linarith [show 2 * (Q_val n : ℝ) ^ 2 < n from by exact_mod_cast hQ]
    rw [div_lt_div_iff₀ (by exact_mod_cast hn1) (by norm_num)]
    linarith
  have hQn_nonneg : 0 ≤ (Q_val n : ℝ) / n := by positivity
  let halfL := Set.Icc (0 : ℝ) ((Q_val n : ℝ) / n)
  let halfR := Set.Icc (1 - (Q_val n : ℝ) / n) 1
  let innerPairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 (Q_val n)).biUnion fun q =>
      ((Finset.range q).filter (fun a => a.Coprime q)).map
        ⟨fun a => (q, a), fun a b h => (Prod.ext_iff.mp h).2⟩
  have h_eq_Ioc : Set.EqOn ((M_set n).indicator (F_fn n))
      (fun α => halfL.indicator (F_fn n) α + halfR.indicator (F_fn n) α +
        ∑ p ∈ innerPairs, (arc n p.1 p.2).indicator (F_fn n) α) (Set.Ioc 0 1) := by
    intro α hα
    have hdisj_LR : Disjoint halfL halfR := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      dsimp [halfL, halfR] at hx1 hx2
      linarith [hx1.2, hx2.1, hQn_lt]
    have hdisj_inner_L : ∀ p ∈ innerPairs, Disjoint (arc n p.1 p.2) halfL := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨q, hq, ha⟩ := hp
      rw [Finset.mem_map] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have hd := arc_disjoint hn1 hQ (by omega : 1 ≤ q) hq.2 ha.2 (by omega) hQ1 (by decide : Nat.Coprime 0 1)
        (by intro h; have h1 := (Prod.ext_iff.mp h).1; dsimp at h1; omega)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hd hx1 ((mem_arc_iff n 1 0 x).mpr (by
        simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one, one_mul]
        rw [abs_of_nonneg hx2.1]
        exact hx2.2))
    have hdisj_inner_R : ∀ p ∈ innerPairs, Disjoint (arc n p.1 p.2) halfR := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨q, hq, ha⟩ := hp
      rw [Finset.mem_map] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have hd := arc_disjoint hn1 hQ (by omega : 1 ≤ q) hq.2 ha.2 (by omega) hQ1 (by decide : Nat.Coprime 1 1)
        (by intro h; have h1 := (Prod.ext_iff.mp h).1; dsimp at h1; omega)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hd hx1 ((mem_arc_iff n 1 1 x).mpr (by
        simp only [Nat.cast_one, div_one, one_mul]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx2.2])]
        linarith [hx2.1]))
    have hdisj_inner : (innerPairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => arc n p.1 p.2) := by
      intro p1 hp1 p2 hp2 hne
      rw [Finset.mem_coe, Finset.mem_biUnion] at hp1 hp2
      obtain ⟨q1, hq1, ha1⟩ := hp1
      obtain ⟨q2, hq2, ha2⟩ := hp2
      rw [Finset.mem_map] at ha1 ha2
      obtain ⟨a1, ha1, rfl⟩ := ha1
      obtain ⟨a2, ha2, rfl⟩ := ha2
      rw [Finset.mem_Icc] at hq1 hq2
      rw [Finset.mem_filter, Finset.mem_range] at ha1 ha2
      exact arc_disjoint hn1 hQ (Nat.le_of_lt hq1.1) hq1.2 ha1.2 (Nat.le_of_lt hq2.1) hq2.2 ha2.2 hne
    by_cases hM : α ∈ M_set n
    · rw [Set.indicator_of_mem hM]
      dsimp only
      obtain ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩ := hM
      rcases eq_or_lt_of_le hq1 with rfl | hq2
      · have ha_cases : a = 0 ∨ a = 1 := by omega
        rcases ha_cases with rfl | rfl
        · have hαL : α ∈ halfL := by
            refine ⟨hα.1.le, ?_⟩
            rw [abs_sub_le_iff] at hdist
            simpa using hdist.1
          have hαR : α ∉ halfR := fun h => Set.disjoint_left.mp hdisj_LR hαL h
          have hαI : ∀ p ∈ innerPairs, α ∉ arc n p.1 p.2 := fun p hp h =>
            Set.disjoint_left.mp (hdisj_inner_L p hp) h hαL
          rw [Set.indicator_of_mem hαL, Set.indicator_of_notMem hαR, add_zero,
            Finset.sum_eq_zero (fun p hp => Set.indicator_of_notMem (hαI p hp) _), add_zero]
        · have hαR : α ∈ halfR := by
            refine ⟨?_, hα.2⟩
            rw [abs_sub_le_iff] at hdist
            simp only [Nat.cast_one, div_one, one_mul] at hdist
            linarith [hdist.2]
          have hαL : α ∉ halfL := fun h => Set.disjoint_left.mp hdisj_LR h hαR
          have hαI : ∀ p ∈ innerPairs, α ∉ arc n p.1 p.2 := fun p hp h =>
            Set.disjoint_left.mp (hdisj_inner_R p hp) h hαR
          rw [Set.indicator_of_notMem hαL, Set.indicator_of_mem hαR, zero_add,
            Finset.sum_eq_zero (fun p hp => Set.indicator_of_notMem (hαI p hp) _), add_zero]
      · have ha_lt : a < q := by
          rcases eq_or_lt_of_le haq with rfl | hlt
          · simp at hcop; omega
          · exact hlt
        have hp_mem : (q, a) ∈ innerPairs := by
          rw [Finset.mem_biUnion]
          exact ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqQ⟩, Finset.mem_map.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hcop⟩, rfl⟩⟩
        have hαp : α ∈ arc n q a := (mem_arc_iff n q a α).mpr hdist
        have hαL : α ∉ halfL := fun h => Set.disjoint_left.mp (hdisj_inner_L (q, a) hp_mem) hαp h
        have hαR : α ∉ halfR := fun h => Set.disjoint_left.mp (hdisj_inner_R (q, a) hp_mem) hαp h
        rw [Set.indicator_of_notMem hαL, Set.indicator_of_notMem hαR, zero_add, zero_add,
          Finset.sum_eq_single (q, a)]
        · exact (Set.indicator_of_mem hαp _).symm
        · intro p hp hpne
          exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp
            (hdisj_inner (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hp_mem) hpne) h hαp) _
        · intro h; exact (h hp_mem).elim
    · rw [Set.indicator_of_notMem hM]
      dsimp only
      have hαL : α ∉ halfL := by
        intro h
        apply hM
        refine ⟨1, 0, le_rfl, hQ1, by omega, by decide, ?_⟩
        simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one, one_mul]
        rw [abs_of_nonneg h.1]
        exact h.2
      have hαR : α ∉ halfR := by
        intro h
        apply hM
        refine ⟨1, 1, le_rfl, hQ1, le_rfl, by decide, ?_⟩
        simp only [Nat.cast_one, div_one, one_mul]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h.2])]
        linarith [h.1]
      have hαI : ∀ p ∈ innerPairs, α ∉ arc n p.1 p.2 := by
        intro p hp h
        apply hM
        rw [Finset.mem_biUnion] at hp
        obtain ⟨q, hq, ha⟩ := hp
        rw [Finset.mem_map] at ha
        obtain ⟨a, ha, rfl⟩ := ha
        rw [Finset.mem_Icc] at hq
        rw [Finset.mem_filter, Finset.mem_range] at ha
        exact ⟨q, a, by omega, hq.2, ha.1.le, ha.2, (mem_arc_iff n q a α).mp h⟩
      rw [Set.indicator_of_notMem hαL, Set.indicator_of_notMem hαR, zero_add, zero_add,
        Finset.sum_eq_zero (fun p hp => Set.indicator_of_notMem (hαI p hp) _)]
  have hint_F : IntegrableOn (F_fn n) (Set.Ioc 0 1) :=
    (F_fn_continuous n).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_L : IntegrableOn (halfL.indicator (F_fn n)) (Set.Ioc 0 1) :=
    hint_F.indicator measurableSet_Icc
  have hint_R : IntegrableOn (halfR.indicator (F_fn n)) (Set.Ioc 0 1) :=
    hint_F.indicator measurableSet_Icc
  have hint_I : ∀ p ∈ innerPairs, IntegrableOn ((arc n p.1 p.2).indicator (F_fn n)) (Set.Ioc 0 1) :=
    fun p _ => hint_F.indicator measurableSet_Icc
  have hint_sum_I := integrableOn_sum_indicator (fun p => arc n p.1 p.2) (F_fn n) (Set.Ioc 0 1) hint_I
  have hint_sum_eq := integral_sum_indicator (fun p => arc n p.1 p.2) (F_fn n) (Set.Ioc 0 1) hint_I
  have hint_LR : IntegrableOn (fun x => halfL.indicator (F_fn n) x + halfR.indicator (F_fn n) x) (Set.Ioc 0 1) :=
    hint_L.add hint_R
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq_Ioc]
  rw [MeasureTheory.integral_add hint_LR hint_sum_I]
  rw [MeasureTheory.integral_add hint_L hint_R]
  rw [hint_sum_eq]
  have hI_L : ∫ α in Set.Ioc 0 1, halfL.indicator (F_fn n) α =
      ∫ α in (0 : ℝ)..((Q_val n : ℝ) / n), F_fn n α := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc 0 1 ∩ halfL = Set.Ioc 0 ((Q_val n : ℝ) / n) := by
      ext x; dsimp [halfL]; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]; constructor
      · rintro ⟨hx1, hx2⟩; exact ⟨hx1.1, hx2.2⟩
      · intro hx; exact ⟨⟨hx.1, by linarith [hx.2, hQn_lt]⟩, ⟨hx.1.le, hx.2⟩⟩
    rw [hinter, intervalIntegral.integral_of_le hQn_nonneg]
  have hI_R : ∫ α in Set.Ioc 0 1, halfR.indicator (F_fn n) α =
      ∫ β in (-(Q_val n : ℝ) / n)..0, F_fn n β := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc 0 1 ∩ halfR = Set.Icc (1 - (Q_val n : ℝ) / n) 1 := by
      ext x; dsimp [halfR]; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]; constructor
      · rintro ⟨_, hx2⟩; exact hx2
      · intro hx; exact ⟨⟨by linarith [hx.1, hQn_lt], hx.2⟩, hx⟩
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hQn_lt] : 1 - (Q_val n : ℝ) / n ≤ 1)]
    have hsub : ∫ x in (1 - (Q_val n : ℝ) / n)..1, F_fn n x =
        ∫ β in (-(Q_val n : ℝ) / n)..0, F_fn n (β + 1) := by
      rw [intervalIntegral.integral_comp_add_right (F_fn n) 1]
      congr 1 <;> ring
    rw [hsub]
    refine intervalIntegral.integral_congr fun β _ => F_fn_periodic n β
  have hI_LR : (∫ α in (0 : ℝ)..((Q_val n : ℝ) / n), F_fn n α) +
      (∫ β in (-(Q_val n : ℝ) / n)..0, F_fn n β) =
      ∫ β in (-(Q_val n : ℝ) / n)..((Q_val n : ℝ) / n), F_fn n β := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((F_fn_continuous n).intervalIntegrable (-(Q_val n : ℝ) / n) 0)
      ((F_fn_continuous n).intervalIntegrable 0 ((Q_val n : ℝ) / n))
    rw [add_comm]
    exact hadd
  have hI_inner : ∀ p ∈ innerPairs,
      ∫ α in Set.Ioc 0 1, (arc n p.1 p.2).indicator (F_fn n) α =
        ∫ β in (-(Q_val n : ℝ) / ((p.1 : ℝ) * n))..((Q_val n : ℝ) / ((p.1 : ℝ) * n)),
          F_fn n ((p.2 : ℝ) / p.1 + β) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨q, hq, ha⟩ := hp
    rw [Finset.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    change ∫ α in Set.Ioc 0 1, (arc n q a).indicator (F_fn n) α =
      ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
        F_fn n ((a : ℝ) / q + β)
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hsub := inner_arc_subset_Ioc hn1 hQ hq.1 hq.2 ha.1 ha.2
    rw [arc, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc 0 1 ∩ arc n q a = arc n q a := Set.inter_eq_right.mpr hsub
    change ∫ α in Set.Ioc 0 1 ∩ arc n q a, F_fn n α = _
    rw [hinter]
    have hle : (a : ℝ) / q - (Q_val n : ℝ) / ((q : ℝ) * n) ≤
        (a : ℝ) / q + (Q_val n : ℝ) / ((q : ℝ) * n) := by
      have : 0 ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by positivity
      linarith
    rw [arc, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hshift : ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) * 1 / ((q : ℝ) * n)),
        F_fn n ((a : ℝ) / q + β) =
        ∫ x in ((a : ℝ) / q - (Q_val n : ℝ) / ((q : ℝ) * n))..((a : ℝ) / q + (Q_val n : ℝ) / ((q : ℝ) * n)),
          F_fn n x := by
      simp_rw [add_comm ((a : ℝ) / q)]
      rw [intervalIntegral.integral_comp_add_right (F_fn n) ((a : ℝ) / q)]
      congr 1 <;> ring
    simpa only [mul_one] using hshift.symm
  rw [hI_L, hI_R, hI_LR]
  rw [Finset.sum_congr rfl hI_inner]
  have hq1_eq : (∑ a ∈ (Finset.range 1).filter (fun a => a.Coprime 1),
      ∫ β in (-(Q_val n : ℝ) / ((1 : ℕ) * n))..((Q_val n : ℝ) / ((1 : ℕ) * n)),
        F_fn n ((a : ℝ) / (1 : ℕ) + β)) =
      ∫ β in (-(Q_val n : ℝ) / n)..((Q_val n : ℝ) / n), F_fn n β := by
    have hf1 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [hf1, Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add, one_mul]
  have hIcc_split : Finset.Icc 1 (Q_val n) = insert 1 (Finset.Icc 2 (Q_val n)) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [add_comm, hIcc_split, Finset.sum_insert (by simp), hq1_eq, add_comm]
  congr 1
  dsimp only [innerPairs]
  rw [Finset.sum_biUnion (fun q1 _ q2 _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => by
    rw [Finset.mem_map] at hp1 hp2
    obtain ⟨a1, _, rfl⟩ := hp1
    obtain ⟨a2, _, h⟩ := hp2
    exact hne (Prod.ext_iff.mp h).1.symm)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_map]
  rfl

private lemma prefixError_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ m q a : ℕ, m ≤ n + 2 → 1 ≤ q → q ≤ Q_val n → a < q → a.Coprime q →
        GoldbachMajorArc.prefixError m ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤
          C * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
  obtain ⟨C2, hC2, X2, hX2⟩ := Conjectures.Goldbach.CosetLograngeAp 3 12
  have hev_pow : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (12 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 12 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X_pow, hX_pow⟩ := eventually_atTop.mp hev_pow
  let N0 : ℕ := max (Nat.ceil (Real.exp 500) + 100) (max ((X2 + 10) ^ 2 + 100) (Nat.ceil X_pow ^ 2 + 100))
  refine ⟨20000000 * C2 + 1000, by positivity, N0, fun n hn m q a hm hq1 hqQ ha hcop => ?_⟩
  have hn_exp : Real.exp 500 ≤ (n : ℝ) := by
    have : Nat.ceil (Real.exp 500) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlogn_100 : (500 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 500]
    exact Real.log_le_log (Real.exp_pos 500) hn_exp
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 500) hn_exp
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by linarith [Real.add_one_le_exp 500, hn_exp]
  have hn64 : 64 ≤ n := by
    have : (64 : ℝ) ≤ Real.exp 500 := by
      have := Real.add_one_le_exp 500; linarith
    exact_mod_cast this.trans hn_exp
  have hn_ge_Xpow : X_pow ≤ (n : ℝ) := by
    have h1 : Nat.ceil X_pow ≤ n := by
      have : Nat.ceil X_pow ≤ Nat.ceil X_pow ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlog12_le : (Real.log (n : ℝ)) ^ 12 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) 12]
    exact hX_pow (n : ℝ) hn_ge_Xpow
  have hQ_le_log2 : (Q_val n : ℝ) ≤ 4 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := Q_val_le_log_sq (by omega)
  have hlog_n2_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hle : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      push_cast; nlinarith
    calc
      Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hQ_le_16 : (Q_val n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
    have h0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
    nlinarith [sq_nonneg (Real.log ((n + 2 : ℕ) : ℝ) - 2 * Real.log (n : ℝ)),
      show (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 from sq_le_sq' (by linarith) hlog_n2_le]
  unfold GoldbachMajorArc.prefixError
  apply Finset.sup'_le
  intro k hk
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ n + 3 := by omega
  refine (GoldbachMajorArc.center_prefix_bound hq1 a k).trans ?_
  let K0 : ℕ := Nat.floor (Real.sqrt (n : ℝ))
  by_cases hk_small : k ≤ K0
  · have hsum_mass : ∑ b ∈ Finset.range q, GoldbachMajorArc.classMass k q b =
        ∑ i ∈ Finset.range k, GoldbachMajorArc.primeWeight i := by
      unfold GoldbachMajorArc.classMass
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : i % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt i hq1)
      rw [Finset.sum_eq_single (i % q)]
      · simp
      · intro b _ hne
        simp [hne.symm]
      · intro h; exact (h hlt).elim
    have hsum_main : ∑ b ∈ Finset.range q,
        (if b.Coprime q then (k : ℝ) / (q.totient : ℝ) else 0) = (k : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range q).filter (fun b => b.Coprime q)).card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; refine Finset.filter_congr fun b _ => Nat.coprime_comm
      rw [hcard]
      have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
      field_simp
    have h1 : ∑ b ∈ Finset.range q, |GoldbachMajorArc.classError k q b| ≤
        (∑ i ∈ Finset.range k, GoldbachMajorArc.primeWeight i) + (k : ℝ) := by
      calc
        _ ≤ ∑ b ∈ Finset.range q,
            (GoldbachMajorArc.classMass k q b + if b.Coprime q then (k : ℝ) / (q.totient : ℝ) else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          unfold GoldbachMajorArc.classError
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · unfold GoldbachMajorArc.classMass
            rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => primeWeight_nonneg i)]
          · rw [abs_of_nonneg]; split_ifs <;> positivity
        _ = _ := by rw [Finset.sum_add_distrib, hsum_mass, hsum_main]
    have h2 : ∑ i ∈ Finset.range k, GoldbachMajorArc.primeWeight i ≤ (k : ℝ) * Real.log ((n + 3 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range k, Real.log ((n + 3 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i hi => primeWeight_le_log (by rw [Finset.mem_range] at hi; omega)
        _ = (k : ℝ) * Real.log ((n + 3 : ℕ) : ℝ) := by simp
    have hlog_n3 : Real.log ((n + 3 : ℕ) : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
      have hle : ((n + 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        push_cast; nlinarith
      have hln3 : Real.log ((n + 3 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        calc
          Real.log ((n + 3 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
      linarith
    have hk_sqrt : (k : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (show (k : ℝ) ≤ (K0 : ℝ) from by exact_mod_cast hk_small).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hsqrt_le : Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) ≤
        (20000000 * C2 + 1000) * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
      have hlog10 : (Real.log (n : ℝ)) ^ 10 ≤ (Real.log (n : ℝ)) ^ 12 := by
        have h1 : 1 ≤ Real.log (n : ℝ) := by linarith
        exact pow_le_pow_right₀ h1 (by norm_num)
      have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have h1 : (1 / 4 : ℝ) + 1 / 2 ≤ 1 := by norm_num
        calc
          (n : ℝ) ^ ((1 / 4 : ℝ) + 1 / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_le_n h1
          _ = (n : ℝ) := Real.rpow_one _
      have hmul : (Real.log (n : ℝ)) ^ 10 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          (Real.log (n : ℝ)) ^ 10 * (n : ℝ) ^ (1 / 2 : ℝ)
            ≤ (Real.log (n : ℝ)) ^ 12 * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ (n : ℝ) := hn14
      rw [le_div_iff₀ (pow_pos hlogn_pos 9)]
      have heq : Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 9 =
          3 * ((Real.log (n : ℝ)) ^ 10 * Real.sqrt (n : ℝ)) := by ring
      rw [heq]
      have hC_ge : 3 ≤ 20000000 * C2 + 1000 := by linarith
      nlinarith
    have hcomb : (∑ i ∈ Finset.range k, GoldbachMajorArc.primeWeight i) + (k : ℝ) ≤
        Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) := by
      have h1' : (k : ℝ) * Real.log ((n + 3 : ℕ) : ℝ) + (k : ℝ) =
          (k : ℝ) * (Real.log ((n + 3 : ℕ) : ℝ) + 1) := by ring
      have h2' : (k : ℝ) * (Real.log ((n + 3 : ℕ) : ℝ) + 1) ≤ Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) :=
        mul_le_mul hk_sqrt hlog_n3 (by positivity) (Real.sqrt_nonneg _)
      linarith
    linarith
  · have hk_gt : K0 < k := lt_of_not_ge hk_small
    have hk_pos : 1 ≤ k := by omega
    let k1 := k - 1
    have hk1_succ : k1 + 1 = k := Nat.sub_add_cancel hk_pos
    have hk1_le : k1 ≤ n + 2 := by omega
    have hsqrt_lt : Real.sqrt (n : ℝ) < (k : ℝ) := Nat.lt_of_floor_lt hk_gt
    have hk1_ge_half : Real.sqrt (n : ℝ) / 2 ≤ (k1 : ℝ) := by
      have hsqrt_10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
        exact Real.sqrt_le_sqrt (by linarith)
      have : (k1 : ℝ) = (k : ℝ) - 1 := by
        have hk_cast : (k1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1_succ
        linarith
      linarith
    have hk1_ge_X2 : X2 ≤ k1 := by
      have hX2_sq : ((X2 + 10 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast (show (X2 + 10) ^ 2 ≤ n by omega)
      have hX2_sqrt : (X2 : ℝ) + 10 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (X2 : ℝ) + 10)]
        exact Real.sqrt_le_sqrt (by push_cast at hX2_sq; exact hX2_sq)
      have hk_gt_X2 : (X2 : ℝ) + 2 < (k : ℝ) := by linarith
      have hk_nat : X2 + 2 ≤ k := by
        exact_mod_cast (show (X2 : ℝ) + 2 ≤ (k : ℝ) by linarith)
      omega
    have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by
      have : (0 : ℝ) < Real.sqrt (n : ℝ) / 2 := by positivity
      linarith
    have hlog_k1_ge : Real.log (n : ℝ) / 3 ≤ Real.log (k1 : ℝ) := by
      have hlog_sqrt : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 := by
        rw [Real.log_sqrt hn_pos.le]
      have hlog_half : Real.log (Real.sqrt (n : ℝ) / 2) = Real.log (n : ℝ) / 2 - Real.log 2 := by
        rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' (by norm_num), hlog_sqrt]
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1 : Real.log (n : ℝ) / 3 ≤ Real.log (n : ℝ) / 2 - Real.log 2 := by linarith
      exact h1.trans (hlog_half ▸ Real.log_le_log (by positivity) hk1_ge_half)
    have hq_le_log3 : (q : ℝ) ≤ (Real.log (k1 : ℝ)) ^ 3 := by
      have hq_le_16' : (q : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 :=
        (show (q : ℝ) ≤ Q_val n from by exact_mod_cast hqQ).trans hQ_le_16
      have h16 : 16 * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ) / 3) ^ 3 := by
        have h1 : 16 * (Real.log (n : ℝ)) ^ 2 * 27 ≤ (Real.log (n : ℝ)) ^ 3 := by
          nlinarith [sq_nonneg (Real.log (n : ℝ))]
        linarith
      have hpow : (Real.log (n : ℝ) / 3) ^ 3 ≤ (Real.log (k1 : ℝ)) ^ 3 := by
        have h0 : 0 ≤ Real.log (n : ℝ) / 3 := by linarith
        exact pow_le_pow_left₀ h0 hlog_k1_ge 3
      exact hq_le_16'.trans (h16.trans hpow)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun b => b.Coprime q)]
    have hcop_part : ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
        |GoldbachMajorArc.classError k q b| ≤
        (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1) := by
      have hcard_le : (((Finset.range q).filter (fun b => b.Coprime q)).card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.range q) (fun b => b.Coprime q)).trans
          (by rw [Finset.card_range])
      have hterm : ∀ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
          |GoldbachMajorArc.classError k q b| ≤
            C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1 := by
        intro b hb
        obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_range] at hb_lt
        have herr := hX2 k1 hk1_ge_X2 q hq1 hq_le_log3 b hb_lt hb_cop
        change |GoldbachMajorArc.classMass (k1 + 1) q b - (k1 : ℝ) / (q.totient : ℝ)| ≤
          C2 * (k1 : ℝ) / (Real.log (k1 : ℝ)) ^ 12 at herr
        rw [hk1_succ] at herr
        have hdiff : |((k1 : ℝ) / (q.totient : ℝ) - (k : ℝ) / (q.totient : ℝ))| ≤ 1 := by
          have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
          have hk_eq : (k : ℝ) = (k1 : ℝ) + 1 := by exact_mod_cast hk1_succ.symm
          rw [hk_eq, ← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
          exact div_le_one_of_le₀ hφ (by linarith)
        have htri : |GoldbachMajorArc.classError k q b| ≤
            |GoldbachMajorArc.classMass k q b - (k1 : ℝ) / (q.totient : ℝ)| +
            |(k1 : ℝ) / (q.totient : ℝ) - (k : ℝ) / (q.totient : ℝ)| := by
          unfold GoldbachMajorArc.classError
          rw [ite_eq_left hb_cop]
          exact abs_sub_le _ _ _
        have hrhs : C2 * (k1 : ℝ) / (Real.log (k1 : ℝ)) ^ 12 ≤
            C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 := by
          have hlog_pow : (Real.log (n : ℝ) / 3) ^ 12 ≤ (Real.log (k1 : ℝ)) ^ 12 :=
            pow_le_pow_left₀ (by linarith) hlog_k1_ge 12
          have hpos_lp : 0 < (Real.log (n : ℝ) / 3) ^ 12 := pow_pos (by linarith) 12
          have hk1_leR : (k1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hk1_le
          calc
            C2 * (k1 : ℝ) / (Real.log (k1 : ℝ)) ^ 12
              ≤ C2 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ) / 3) ^ 12 := by
                exact div_le_div₀ (by positivity) (by gcongr) hpos_lp hlog_pow
            _ = C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 := by ring
        linarith
      calc
        _ ≤ ∑ _b ∈ (Finset.range q).filter (fun b => b.Coprime q),
            (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1) :=
          Finset.sum_le_sum hterm
        _ = (((Finset.range q).filter (fun b => b.Coprime q)).card : ℝ) *
            (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hnc_part : ∑ b ∈ (Finset.range q).filter (fun b => ¬ b.Coprime q),
        |GoldbachMajorArc.classError k q b| ≤ (q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ b ∈ (Finset.range q).filter (fun b => ¬ b.Coprime q),
          |GoldbachMajorArc.classError k q b| =
          ∑ b ∈ (Finset.range q).filter (fun b => ¬ b.Coprime q), GoldbachMajorArc.classMass k q b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hnc := (Finset.mem_filter.mp hb).2
        unfold GoldbachMajorArc.classError GoldbachMajorArc.classMass
        rw [ite_eq_right hnc, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => primeWeight_nonneg i)]
      rw [h1]
      have h2 : ∑ b ∈ (Finset.range q).filter (fun b => ¬ b.Coprime q), GoldbachMajorArc.classMass k q b =
          ∑ i ∈ (Finset.range k).filter (fun i => ¬ i.Coprime q), GoldbachMajorArc.primeWeight i := by
        unfold GoldbachMajorArc.classMass
        simp_rw [Finset.sum_filter]
        have hstep : (∑ b ∈ Finset.range q,
            if ¬ b.Coprime q then ∑ i ∈ Finset.range k, (if i % q = b then GoldbachMajorArc.primeWeight i else 0) else 0) =
            ∑ b ∈ Finset.range q, ∑ i ∈ Finset.range k,
              (if ¬ b.Coprime q ∧ i % q = b then GoldbachMajorArc.primeWeight i else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbc : ¬ b.Coprime q
          · simp [hbc]
          · simp [hbc]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmod_cop : (i % q).Coprime q ↔ i.Coprime q := coprime_mod_left_iff i q hq1
        have hlt : i % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt i hq1)
        by_cases hic : i.Coprime q
        · have him : (i % q).Coprime q := hmod_cop.mpr hic
          rw [ite_eq_right (not_not.mpr hic)]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hbi : i % q = b
          · rw [← hbi]; exact ite_eq_right (fun h => h.1 him)
          · exact ite_eq_right (fun h => hbi h.2)
        · have him : ¬ (i % q).Coprime q := fun h => hic (hmod_cop.mp h)
          rw [ite_eq_left hic, Finset.sum_eq_single (i % q)]
          · exact ite_eq_left ⟨him, rfl⟩
          · intro b _ hne
            exact ite_eq_right (fun h => hne h.2.symm)
          · intro h; exact (h hlt).elim
      rw [h2]
      exact noncoprime_prime_sum_le hq1 fun i hi => (Finset.mem_filter.mp hi).2
    have hq_le_n : (q : ℝ) ≤ (n : ℝ) := by
      have h1 : 16 * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 12 := by
        have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith
        have h2 : (Real.log (n : ℝ)) ^ 2 * 16 ≤ (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 10 := by
          gcongr
          have : (16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
          exact this.trans (pow_le_pow_right₀ hlog1 (by norm_num))
        linarith [show (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 10 = (Real.log (n : ℝ)) ^ 12 by ring]
      have h3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_le_n (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact (show (q : ℝ) ≤ Q_val n from by exact_mod_cast hqQ).trans (hQ_le_16.trans (h1.trans (hlog12_le.trans h3)))
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hq1) hq_le_n
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by linarith [Real.add_one_le_exp 500, hn_exp]
      push_cast; linarith
    have hq_le_16' : (q : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 :=
      (show (q : ℝ) ≤ Q_val n from by exact_mod_cast hqQ).trans hQ_le_16
    have h312 : (3 : ℝ) ^ 12 = 531441 := by norm_num
    have hpart1 : (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12) ≤
        16 * 2 * 531441 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10 := by
      rw [h312]
      have heq : 16 * (Real.log (n : ℝ)) ^ 2 * (C2 * 531441 * (2 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 12) =
          16 * 2 * 531441 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10 := by
        have hnz : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
        field_simp
      have hnum : C2 * 531441 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 ≤
          C2 * 531441 * (2 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn2_le (by positivity))
          (pow_nonneg hlogn_pos.le 12)
      have hmul := mul_le_mul hq_le_16' hnum (by positivity) (by positivity)
      exact hmul.trans_eq heq
    have hpart2 : (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 1000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
      have h3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_le_n (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hpow12 : 32 * (Real.log (n : ℝ)) ^ 12 ≤ 1000 * (n : ℝ) := by linarith [hlog12_le, h3]
      have h1log : 1 + Real.log (q : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      have hq_1 : (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 32 * (Real.log (n : ℝ)) ^ 3 := by
        have h0 : 0 ≤ 1 + Real.log (q : ℝ) := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hq1))
        have hmul := mul_le_mul hq_le_16' h1log h0 (by positivity)
        exact hmul.trans_eq (by ring)
      rw [le_div_iff₀ (pow_pos hlogn_pos 9)]
      calc
        (q : ℝ) * (1 + Real.log (q : ℝ)) * (Real.log (n : ℝ)) ^ 9
          ≤ 32 * (Real.log (n : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ 9 :=
            mul_le_mul_of_nonneg_right hq_1 (pow_nonneg hlogn_pos.le 9)
        _ = 32 * (Real.log (n : ℝ)) ^ 12 := by ring
        _ ≤ 1000 * (n : ℝ) := hpow12
    have hdiv10 : 16 * 2 * 531441 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10 ≤
        17006112 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
      have hlog_ge_1 : 1 ≤ Real.log (n : ℝ) := by linarith only [hlogn_100]
      have hpow_le : (Real.log (n : ℝ)) ^ 9 ≤ (Real.log (n : ℝ)) ^ 10 :=
        pow_le_pow_right₀ hlog_ge_1 (by norm_num)
      have hle_const : (16 * 2 * 531441 : ℝ) ≤ 17006112 := by norm_num
      have hnum : 16 * 2 * 531441 * C2 * (n : ℝ) ≤ 17006112 * C2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_const hC2.le) hn_pos.le
      calc
        16 * 2 * 531441 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10
          ≤ (17006112 * C2 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 10 :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hlogn_pos.le 10)
        _ ≤ 17006112 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hlogn_pos 9) hpow_le
    have hdiv10' : 17006112 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 ≤
        20000000 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
      have hle_c2 : (17006112 : ℝ) ≤ 20000000 := by norm_num
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c2 hC2.le) hn_pos.le)
        (pow_nonneg hlogn_pos.le 9)
    have htot : (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1) +
        (q : ℝ) * Real.log (q : ℝ) ≤ (20000000 * C2 + 1000) * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by
      have h1_le : (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12) ≤
          20000000 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 :=
        hpart1.trans (hdiv10.trans hdiv10')
      have heq1 : (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12 + 1) +
          (q : ℝ) * Real.log (q : ℝ) =
          (q : ℝ) * (C2 * 3 ^ 12 * ((n + 2 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 12) +
            (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
      have heq2 : 20000000 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 +
          1000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 =
          (20000000 * C2 + 1000) * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by ring
      rw [heq1, ← heq2]
      exact add_le_add h1_le hpart2
    exact (add_le_add hcop_part hnc_part).trans htot

private def Model_fn (n q a : ℕ) (β : ℝ) : ℂ :=
  GoldbachMajorArc.unitMean q a ^ 2 * V_I n β * V_N n β *
    ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))

private lemma model_fn_continuous (n q a : ℕ) :
    Continuous (Model_fn n q a) := by
  unfold Model_fn V_I V_N GoldbachMajorArc.kernel GoldbachMajorArc.phase
  fun_prop

private lemma norm_prod_sub_mul_le (a a0 b b0 w : ℂ) :
    ‖(a * b) * w - (a0 * b0) * w‖ ≤ (‖a‖ * ‖b - b0‖ + ‖a - a0‖ * ‖b0‖) * ‖w‖ := by
  have heq : (a * b) * w - (a0 * b0) * w = (a * (b - b0) + (a - a0) * b0) * w := by ring
  rw [heq, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
  calc
    ‖a * (b - b0) + (a - a0) * b0‖ ≤ ‖a * (b - b0)‖ + ‖(a - a0) * b0‖ := norm_add_le _ _
    _ = ‖a‖ * ‖b - b0‖ + ‖a - a0‖ * ‖b0‖ := by rw [norm_mul, norm_mul]

private lemma major_arc_pointwise {Cp : ℝ} (hCp : 0 < Cp) {n : ℕ} (hn64 : 64 ≤ n)
    (hlogn_1 : 1 ≤ Real.log (n : ℝ)) (hQ_le_16 : (Q_val n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2)
    (hNp : ∀ m q a : ℕ, m ≤ n + 2 → 1 ≤ q → q ≤ Q_val n → a < q → a.Coprime q →
      GoldbachMajorArc.prefixError m ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) ≤
        Cp * (n : ℝ) / (Real.log (n : ℝ)) ^ 9)
    {q a : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q_val n) (ha_lt : a < q) (ha_cop : a.Coprime q)
    {β : ℝ} (hβ : β ∈ Set.uIcc (-(Q_val n : ℝ) / ((q : ℝ) * n)) ((Q_val n : ℝ) / ((q : ℝ) * n))) :
    ‖F_fn n ((a : ℝ) / q + β) - Model_fn n q a β‖ ≤
      (18 * (2 * Cp * (1 + 2 * Real.pi * 64))) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := by
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_le : -(Q_val n : ℝ) / ((q : ℝ) * n) ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by
    have h0 : 0 ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by positivity
    rw [neg_div]; linarith
  rw [Set.uIcc_of_le hT_le] at hβ
  have hβ_neg : -((Q_val n : ℝ) / ((q : ℝ) * n)) ≤ β := by
    have h1 : -(Q_val n : ℝ) / ((q : ℝ) * n) = -((Q_val n : ℝ) / ((q : ℝ) * n)) := neg_div _ _
    linarith [hβ.1, h1]
  have hβ_abs : |β| ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := abs_le.mpr ⟨hβ_neg, hβ.2⟩
  have hmul_β : ∀ m ≤ n + 2, 1 + 2 * Real.pi * (m : ℝ) * |β| ≤
      (1 + 2 * Real.pi * 64) * (Real.log (n : ℝ)) ^ 2 := by
    intro m hm
    have h1 : (m : ℝ) * |β| ≤ 2 * (n : ℝ) * ((Q_val n : ℝ) / ((q : ℝ) * n)) :=
      mul_le_mul (by exact_mod_cast (by omega : m ≤ 2 * n)) hβ_abs (abs_nonneg β) (by positivity)
    have h2 : 2 * (n : ℝ) * ((Q_val n : ℝ) / ((q : ℝ) * n)) = 2 * (Q_val n : ℝ) / q := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have h3 : 2 * (Q_val n : ℝ) / q ≤ 32 * (Real.log (n : ℝ)) ^ 2 := by
      have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      calc
        2 * (Q_val n : ℝ) / q ≤ 2 * (Q_val n : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hqR1
        _ = 2 * (Q_val n : ℝ) := div_one _
        _ ≤ 2 * (16 * (Real.log (n : ℝ)) ^ 2) := by linarith [hQ_le_16]
        _ = 32 * (Real.log (n : ℝ)) ^ 2 := by ring
    have h4 : 1 + 2 * Real.pi * (m : ℝ) * |β| ≤ 1 + 2 * Real.pi * 64 * (Real.log (n : ℝ)) ^ 2 := by
      have hm_le : (m : ℝ) * |β| ≤ 32 * (Real.log (n : ℝ)) ^ 2 := h1.trans (h2.symm ▸ h3)
      have hmul : 2 * Real.pi * ((m : ℝ) * |β|) ≤ 2 * Real.pi * (32 * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      have hpi_ge : 2 * Real.pi * (32 * (Real.log (n : ℝ)) ^ 2) ≤ 2 * Real.pi * 64 * (Real.log (n : ℝ)) ^ 2 := by
        have hpos : 0 ≤ Real.pi * (Real.log (n : ℝ)) ^ 2 := by positivity
        linarith only [hpos,
          show 2 * Real.pi * (32 * (Real.log (n : ℝ)) ^ 2) = 64 * (Real.pi * (Real.log (n : ℝ)) ^ 2) by ring,
          show 2 * Real.pi * 64 * (Real.log (n : ℝ)) ^ 2 = 128 * (Real.pi * (Real.log (n : ℝ)) ^ 2) by ring]
      linarith only [hmul, hpi_ge, show 2 * Real.pi * (m : ℝ) * |β| = 2 * Real.pi * ((m : ℝ) * |β|) by ring]
    have hsq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlogn_1
    have h2pi : 0 ≤ 2 * Real.pi * 64 * (Real.log (n : ℝ)) ^ 2 := by positivity
    linarith [h4, hsq1, show (1 + 2 * Real.pi * 64) * (Real.log (n : ℝ)) ^ 2 =
      (Real.log (n : ℝ)) ^ 2 + 2 * Real.pi * 64 * (Real.log (n : ℝ)) ^ 2 by ring]
  have hpi_nonneg : 0 ≤ 1 + 2 * Real.pi * 64 := by positivity
  have hCS_def : ∀ m ≤ n + 2,
      GoldbachMajorArc.prefixError m ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) *
          (1 + 2 * Real.pi * (m : ℝ) * |β|) ≤
        (2 * Cp * (1 + 2 * Real.pi * 64)) / 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by
    intro m hm
    have h1 := hNp m q a hm hq1 hqQ ha_lt ha_cop
    have h2 := hmul_β m hm
    have h0a : 0 ≤ 1 + 2 * Real.pi * (m : ℝ) * |β| := by positivity
    have h0b : 0 ≤ Cp * (n : ℝ) / (Real.log (n : ℝ)) ^ 9 := by positivity
    have hmul := mul_le_mul h1 h2 h0a h0b
    refine hmul.trans_eq ?_
    have hnz : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
    field_simp
  have herr_b := (GoldbachMajorArc.shifted_sum_error (bI n) ((a : ℝ) / q) β (GoldbachMajorArc.unitMean q a)).trans
    (hCS_def (bI n) (by dsimp [bI]; omega))
  have herr_a := (GoldbachMajorArc.shifted_sum_error (aI n - 1) ((a : ℝ) / q) β (GoldbachMajorArc.unitMean q a)).trans
    (hCS_def (aI n - 1) (by dsimp [aI]; omega))
  have herr_N := (GoldbachMajorArc.shifted_sum_error (n + 2) ((a : ℝ) / q) β (GoldbachMajorArc.unitMean q a)).trans
    (hCS_def (n + 2) le_rfl)
  obtain ⟨C_S, hCS_eq⟩ : ∃ x : ℝ, x = 2 * Cp * (1 + 2 * Real.pi * 64) := ⟨_, rfl⟩
  have hCS_pos : 0 < C_S := by rw [hCS_eq]; positivity
  rw [← hCS_eq] at herr_b herr_a herr_N ⊢
  have hSI_err : ‖(∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
        GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))) -
      GoldbachMajorArc.unitMean q a * V_I n β‖ ≤ C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by
    rw [primeSum_I_fin_eq (by omega)]
    dsimp [V_I]
    rw [kernel_I_fin_eq (by omega), mul_sub]
    have heq : (GoldbachMajorArc.primeSum (bI n) ((a : ℝ) / q + β) -
        GoldbachMajorArc.primeSum (aI n - 1) ((a : ℝ) / q + β)) -
        (GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (bI n) β -
          GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (aI n - 1) β) =
        (GoldbachMajorArc.primeSum (bI n) ((a : ℝ) / q + β) -
          GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (bI n) β) -
        (GoldbachMajorArc.primeSum (aI n - 1) ((a : ℝ) / q + β) -
          GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (aI n - 1) β) := by ring
    rw [heq]
    calc
      _ ≤ ‖GoldbachMajorArc.primeSum (bI n) ((a : ℝ) / q + β) -
            GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (bI n) β‖ +
          ‖GoldbachMajorArc.primeSum (aI n - 1) ((a : ℝ) / q + β) -
            GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel (aI n - 1) β‖ := norm_sub_le _ _
      _ ≤ C_S / 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 + C_S / 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by
          exact add_le_add herr_b herr_a
      _ = C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by ring
  have hSN_err : ‖GoldbachMajorArc.primeSum (n + 2) ((a : ℝ) / q + β) -
      GoldbachMajorArc.unitMean q a * V_N n β‖ ≤ C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by
    dsimp only [V_N]
    have h0 : 0 ≤ C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by positivity
    linarith only [herr_N, h0, show C_S / 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 =
      (1 / 2 : ℝ) * (C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7) by ring]
  have hSI_norm : ‖∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
      GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))‖ ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ I_fin n, ‖(GoldbachMajorArc.primeWeight k : ℂ) *
            GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))‖ := norm_sum_le _ _
      _ = ∑ k ∈ I_fin n, GoldbachMajorArc.primeWeight k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeWeight_nonneg k)]
      _ ≤ ∑ _k ∈ I_fin n, 2 * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          exact (primeWeight_le_log hk_le).trans (by linarith)
      _ = ((I_fin n).card : ℝ) * (2 * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / 3 + 2) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (I_fin_card_upper (Nat.le_trans (by decide : 6 ≤ 64) hn64)) (by positivity)
      _ ≤ (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by
          have h64n : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hVN_norm : ‖GoldbachMajorArc.unitMean q a * V_N n β‖ ≤ 2 * (n : ℝ) := by
    have hVN_le : ‖V_N n β‖ ≤ ((n + 3 : ℕ) : ℝ) := by
      dsimp [V_N, GoldbachMajorArc.kernel]
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 3), ‖GoldbachMajorArc.phase ((k : ℝ) * β)‖ := norm_sum_le _ _
        _ = ((n + 3 : ℕ) : ℝ) := by
            simp only [norm_phase, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc
      ‖GoldbachMajorArc.unitMean q a * V_N n β‖
        = ‖GoldbachMajorArc.unitMean q a‖ * ‖V_N n β‖ := norm_mul _ _
      _ ≤ 1 * ((n + 3 : ℕ) : ℝ) := mul_le_mul (norm_unitMean_le_one q a hq1) hVN_le (norm_nonneg _) zero_le_one
      _ ≤ 2 * (n : ℝ) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        push_cast; linarith
  have hW_norm : ‖∑ j ∈ Finset.range 3,
      GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ ≤ 3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 3, ‖GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ :=
        norm_sum_le _ _
      _ = 3 := by simp [norm_phase]
  have hF_eq : F_fn n ((a : ℝ) / q + β) - Model_fn n q a β =
      ((∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))) *
        GoldbachMajorArc.primeSum (n + 2) ((a : ℝ) / q + β)) *
        (∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))) -
      ((GoldbachMajorArc.unitMean q a * V_I n β) * (GoldbachMajorArc.unitMean q a * V_N n β)) *
        (∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))) := by
    dsimp only [F_fn, Model_fn]
    ring
  rw [hF_eq]
  have ht1 : ‖∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
        GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))‖ *
      ‖GoldbachMajorArc.primeSum (n + 2) ((a : ℝ) / q + β) - GoldbachMajorArc.unitMean q a * V_N n β‖ ≤
      4 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := by
    have h0a : 0 ≤ ‖GoldbachMajorArc.primeSum (n + 2) ((a : ℝ) / q + β) - GoldbachMajorArc.unitMean q a * V_N n β‖ :=
      norm_nonneg _
    have h0b : 0 ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by positivity
    have hmul := mul_le_mul hSI_norm hSN_err h0a h0b
    refine hmul.trans_eq ?_
    have hnz : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
    field_simp
  have ht2 : ‖(∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
        GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))) -
      GoldbachMajorArc.unitMean q a * V_I n β‖ *
      ‖GoldbachMajorArc.unitMean q a * V_N n β‖ ≤
      2 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := by
    have h0a : 0 ≤ ‖GoldbachMajorArc.unitMean q a * V_N n β‖ := norm_nonneg _
    have h0b : 0 ≤ C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7 := by positivity
    have hmul := mul_le_mul hSI_err hVN_norm h0a h0b
    have hpow67 : (Real.log (n : ℝ)) ^ 6 ≤ (Real.log (n : ℝ)) ^ 7 := pow_le_pow_right₀ hlogn_1 (by norm_num)
    calc
      _ ≤ (C_S * (n : ℝ) / (Real.log (n : ℝ)) ^ 7) * (2 * (n : ℝ)) := hmul
      _ = 2 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 7 := by ring
      _ ≤ 2 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlogn_pos 6) hpow67
  have hsum_t : (4 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 +
      2 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6) * 3 =
      18 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := by ring
  calc
    _ ≤ (‖∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
            GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))‖ *
          ‖GoldbachMajorArc.primeSum (n + 2) ((a : ℝ) / q + β) - GoldbachMajorArc.unitMean q a * V_N n β‖ +
        ‖(∑ k ∈ I_fin n, (GoldbachMajorArc.primeWeight k : ℂ) *
            GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) / q + β))) -
          GoldbachMajorArc.unitMean q a * V_I n β‖ *
          ‖GoldbachMajorArc.unitMean q a * V_N n β‖) *
        ‖∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ :=
      norm_prod_sub_mul_le _ _ _ _ _
    _ ≤ (4 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 +
          2 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6) * 3 :=
      mul_le_mul (add_le_add ht1 ht2) hW_norm (norm_nonneg _) (by positivity)
    _ = 18 * C_S * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := hsum_t

lemma major_arc_approx :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ‖(∫ α in (0 : ℝ)..1, (M_set n).indicator (F_fn n) α) -
        ∑ q ∈ Finset.Icc 1 (Q_val n),
          ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ∑ j ∈ Finset.range 3, ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2)‖ ≤
        C * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨Cp, hCp, Np, hNp⟩ := prefixError_bound
  have hev_pow : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (10 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 10 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X_pow, hX_pow⟩ := eventually_atTop.mp hev_pow
  obtain ⟨N0, hN0_eq⟩ : ∃ x : ℕ, x = max Np (max (Nat.ceil (Real.exp 500) + 100) (Nat.ceil X_pow + 100)) :=
    ⟨_, rfl⟩
  obtain ⟨C_F, hCF_eq⟩ : ∃ x : ℝ, x = 18 * (2 * Cp * (1 + 2 * Real.pi * 64)) := ⟨_, rfl⟩
  obtain ⟨C_int, hCint_eq⟩ : ∃ x : ℝ, x = 512 * C_F := ⟨_, rfl⟩
  have hCF_pos : 0 < C_F := by rw [hCF_eq]; positivity
  have hCint_pos : 0 < C_int := by rw [hCint_eq]; positivity
  refine ⟨C_int + 1, by positivity, N0, fun n hn => ?_⟩
  rw [hN0_eq] at hn
  have hn_Np : Np ≤ n := (le_max_left _ _).trans hn
  have hn_exp : Real.exp 500 ≤ (n : ℝ) := by
    have : Nat.ceil (Real.exp 500) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlogn_500 : (500 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 500]
    exact Real.log_le_log (Real.exp_pos 500) hn_exp
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 500) hn_exp
  have hn64 : 64 ≤ n := by
    have : (64 : ℝ) ≤ Real.exp 500 := by
      have := Real.add_one_le_exp 500; linarith
    exact_mod_cast this.trans hn_exp
  have hn_ge_Xpow : X_pow ≤ (n : ℝ) := by
    have hXpow_le : Nat.ceil X_pow + 100 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil X_pow ≤ n by omega))
  have hlog10_le : (Real.log (n : ℝ)) ^ 10 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 10]
    exact hX_pow (n : ℝ) hn_ge_Xpow
  have hQ_le_16 : (Q_val n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := Q_val_le_log_sq (n := n) (by omega)
    have hlog_n2_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith only [show 2 ≤ n by omega] : n + 2 ≤ n ^ 2)
      calc
        Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have h0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
    calc
      (Q_val n : ℝ) ≤ 4 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := h1
      _ ≤ 4 * (2 * Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [h0, hlogn_pos]) hlog_n2_le) (by norm_num)
      _ = 16 * (Real.log (n : ℝ)) ^ 2 := by ring
  have hQ2_lt : 2 * (Q_val n) ^ 2 < n := by
    have h0 : (0 : ℝ) ≤ Q_val n := Nat.cast_nonneg _
    have h1sq : (Q_val n : ℝ) ^ 2 ≤ (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 :=
      sq_le_sq' (by linarith only [h0, sq_nonneg (Real.log (n : ℝ))]) hQ_le_16
    have h1 : 2 * (Q_val n : ℝ) ^ 2 ≤ 512 * (Real.log (n : ℝ)) ^ 4 := by
      linarith only [h1sq, show 2 * (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 512 * (Real.log (n : ℝ)) ^ 4 by ring]
    have h2 : 512 * (Real.log (n : ℝ)) ^ 4 < (Real.log (n : ℝ)) ^ 10 := by
      have h512 : (512 : ℝ) < (Real.log (n : ℝ)) ^ 6 := by
        have h500 := pow_le_pow_left₀ (by norm_num) hlogn_500 6
        linarith only [h500, show (512 : ℝ) < (500 : ℝ) ^ 6 by norm_num]
      calc
        512 * (Real.log (n : ℝ)) ^ 4 < (Real.log (n : ℝ)) ^ 6 * (Real.log (n : ℝ)) ^ 4 := by gcongr
        _ = (Real.log (n : ℝ)) ^ 10 := by ring
    have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by linarith only [Real.add_one_le_exp 500, hn_exp]
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith only [h1n]⟩
    have hR : 2 * (Q_val n : ℝ) ^ 2 < (n : ℝ) := by linarith only [h1, h2, hlog10_le, h3]
    exact_mod_cast (by exact_mod_cast hR : ((2 * (Q_val n) ^ 2 : ℕ) : ℝ) < (n : ℝ))
  have hQ1 : 1 ≤ Q_val n := le_trans (by omega) (Q_val_ge_36 hn64)
  rw [integral_M_set_eq (by omega) hQ2_lt hQ1]
  have hmodel_sum : (∑ q ∈ Finset.Icc 1 (Q_val n),
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)), Model_fn n q a β) =
      ∑ q ∈ Finset.Icc 1 (Q_val n),
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ∑ j ∈ Finset.range 3, ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have h_inner : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)), Model_fn n q a β) =
          ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
              W_q n q (n + 2 * j - 2) := by
      intro a ha
      have hacop := (Finset.mem_filter.mp ha).2
      have hu : GoldbachMajorArc.unitMean q a ^ 2 =
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 := by
        rw [unitMean_eq_moebius_div_totient hq1 hacop, div_pow]
      have hint_V : ∀ j ∈ Finset.range 3,
          IntervalIntegrable (fun β : ℝ => GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
            (V_I n β * V_N n β * GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * β))) volume
            (-(Q_val n : ℝ) / ((q : ℝ) * n)) ((Q_val n : ℝ) / ((q : ℝ) * n)) := by
        intro j _
        apply Continuous.intervalIntegrable
        have hc : ∀ c : ℝ, Continuous (fun β : ℝ => GoldbachMajorArc.phase (c * β)) := fun c => by
          unfold GoldbachMajorArc.phase
          fun_prop
        dsimp only [V_I, V_N, GoldbachMajorArc.kernel]
        fun_prop
      have hint_sum_3 : ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
          ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
            (V_I n β * V_N n β * GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * β)) =
          ∑ j ∈ Finset.range 3,
            ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
              GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
                (V_I n β * V_N n β * GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * β)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [intervalIntegral.integral_add ((hint_V 0 (by decide)).add (hint_V 1 (by decide))) (hint_V 2 (by decide)),
          intervalIntegral.integral_add (hint_V 0 (by decide)) (hint_V 1 (by decide))]
      have hfn_eq : Model_fn n q a =
          (fun β => ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ∑ j ∈ Finset.range 3, GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
              (V_I n β * V_N n β * GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * β))) := by
        ext β
        dsimp [Model_fn]
        rw [← hu, Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hph : GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q + β)) =
            GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q)) *
              GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * β) := by
          rw [mul_add, phase_add]
        rw [hph]
        ring
      rw [hfn_eq, intervalIntegral.integral_const_mul, hint_sum_3]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      rfl
    rw [Finset.sum_congr rfl h_inner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    have hram : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        GoldbachMajorArc.phase (-((n + 2 * j - 2 : ℕ) : ℝ) * ((a : ℝ) / q))) =
        ramanujanSum q (n + 2 * j - 2) := by
      simp_rw [neg_mul]
      exact sum_coprime_phase_neg_eq_ramanujanSum hq1 _
    rw [hram]
  rw [← hmodel_sum, ← Finset.sum_sub_distrib]
  have hpointwise : ∀ q ∈ Finset.Icc 1 (Q_val n),
      ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.uIcc (-(Q_val n : ℝ) / ((q : ℝ) * n)) ((Q_val n : ℝ) / ((q : ℝ) * n)),
        ‖F_fn n ((a : ℝ) / q + β) - Model_fn n q a β‖ ≤ C_F * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6 := by
    intro q hq a ha β hβ
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q_val n := (Finset.mem_Icc.mp hq).2
    have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha_cop : a.Coprime q := (Finset.mem_filter.mp ha).2
    rw [hCF_eq]
    exact major_arc_pointwise hCp hn64 hlogn_1 hQ_le_16 (hNp n hn_Np) hq1 hqQ ha_lt ha_cop hβ
  calc
    ‖∑ q ∈ Finset.Icc 1 (Q_val n),
        ((∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)), F_fn n ((a : ℝ) / q + β)) -
          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)), Model_fn n q a β)‖
      ≤ ∑ q ∈ Finset.Icc 1 (Q_val n),
          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ‖∫ β in (-(Q_val n : ℝ) / ((q : ℝ) * n))..((Q_val n : ℝ) / ((q : ℝ) * n)),
                (F_fn n ((a : ℝ) / q + β) - Model_fn n q a β)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [← intervalIntegral.integral_sub]
          · exact Continuous.intervalIntegrable ((F_fn_continuous n).comp (continuous_const.add continuous_id)) _ _
          · exact (model_fn_continuous n q a).intervalIntegrable _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q_val n),
          ∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            (C_F * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6) * (2 * (Q_val n : ℝ) / ((q : ℝ) * n)) := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => ?_
          have hT_le : -(Q_val n : ℝ) / ((q : ℝ) * n) ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by
            have h0 : 0 ≤ (Q_val n : ℝ) / ((q : ℝ) * n) := by positivity
            rw [neg_div]; linarith
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Q_val n : ℝ) / ((q : ℝ) * n))
            (b := (Q_val n : ℝ) / ((q : ℝ) * n)) (C := C_F * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6)
            (fun β hβ => hpointwise q hq a ha β (by
              rw [Set.uIcc_of_le hT_le]
              exact Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le hT_le] using hβ)))
          refine hnorm.trans_eq ?_
          rw [abs_of_nonneg (by linarith : 0 ≤ (Q_val n : ℝ) / ((q : ℝ) * n) - (-(Q_val n : ℝ) / ((q : ℝ) * n)))]
          ring
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q_val n),
          (q : ℝ) * ((C_F * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6) * (2 * (Q_val n : ℝ) / ((q : ℝ) * n))) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range q).filter (fun a => a.Coprime q)).card : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (Finset.card_filter_le (Finset.range q) _).trans (by rw [Finset.card_range])
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Q_val n : ℝ) * (2 * C_F * (Q_val n : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 6) := by
          have hq_eq : ∀ q ∈ Finset.Icc 1 (Q_val n),
              (q : ℝ) * ((C_F * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 6) * (2 * (Q_val n : ℝ) / ((q : ℝ) * n))) =
              2 * C_F * (Q_val n : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 6 := by
            intro q hq
            have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hq).1; omega : 0 < q).ne'
            have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
          rw [Finset.sum_congr rfl hq_eq, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 2 * C_F * (Q_val n : ℝ) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 6 := by ring
    _ ≤ 2 * C_F * (256 * (Real.log (n : ℝ)) ^ 4) * (n : ℝ) / (Real.log (n : ℝ)) ^ 6 := by
          have hQ2 : (Q_val n : ℝ) ^ 2 ≤ 256 * (Real.log (n : ℝ)) ^ 4 := by
            have hQ_nn : (0 : ℝ) ≤ (Q_val n : ℝ) := Nat.cast_nonneg _
            have hlog_sq_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
            have hneg : -(16 * (Real.log (n : ℝ)) ^ 2) ≤ (Q_val n : ℝ) := by linarith only [hQ_nn, hlog_sq_nn]
            have h1 := sq_le_sq' hneg hQ_le_16
            linarith [show (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 256 * (Real.log (n : ℝ)) ^ 4 by ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 (by linarith [hCF_pos])) hn_pos.le)
            (pow_nonneg hlogn_pos.le 6)
    _ = C_int * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          rw [hCint_eq]
          have hnz : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
          field_simp
          ring
    _ ≤ (C_int + 1) * (n : ℝ) / Real.log (n : ℝ) := by
          have hpow12 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
          have h1 : C_int * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ C_int * (n : ℝ) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogn_pos hpow12
          have h2 : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
          linarith [show (C_int + 1) * (n : ℝ) / Real.log (n : ℝ) =
            C_int * (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) by ring]

-- Section 5a: Exact orthogonality, integration by parts, and W_q asymptotics

private lemma phase_conj (x : ℝ) :
    star (GoldbachMajorArc.phase x) = GoldbachMajorArc.phase (-x) := by
  unfold GoldbachMajorArc.phase
  change (starRingEnd ℂ) (Complex.exp (↑(2 * Real.pi * x) * Complex.I)) =
    Complex.exp (↑(2 * Real.pi * (-x)) * Complex.I)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma phase_pow_nat (k : ℕ) (β : ℝ) :
    (GoldbachMajorArc.phase β) ^ k = GoldbachMajorArc.phase ((k : ℝ) * β) := by
  induction k with
  | zero => simp [GoldbachMajorArc.phase]
  | succ k ih =>
      rw [pow_succ, ih, ← phase_add]
      congr 1
      push_cast
      ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hboth : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b ∧
        ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨by simp [intervalIntegrable_const], by simp⟩
    | @insert i t hit ih =>
        have hsub : ∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b :=
          fun j hj => ht j (Finset.mem_insert_of_mem hj)
        obtain ⟨hint_t, heq_t⟩ := ih hsub
        have hi := ht i (Finset.mem_insert_self i t)
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_insert hit]
          exact hi.add hint_t
        · simp_rw [Finset.sum_insert hit]
          rw [intervalIntegral.integral_add hi hint_t, heq_t]
  exact (hboth s hf).2

private lemma integral_phase_int_mul (c : ℤ) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), GoldbachMajorArc.phase ((c : ℝ) * β) =
      if c = 0 then (1 : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, Int.cast_zero, zero_mul, GoldbachMajorArc.phase, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const]
    norm_num
  · simp only [hc, ↓reduceIte]
    let K : ℂ := ↑(2 * Real.pi * (c : ℝ)) * Complex.I
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hK : K ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hcR
    have hderiv : ∀ β : ℝ, HasDerivAt (fun x : ℝ => GoldbachMajorArc.phase ((c : ℝ) * x) / K)
        (GoldbachMajorArc.phase ((c : ℝ) * β)) β := by
      intro β
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * ((c : ℝ) * x)) (2 * Real.pi * (c : ℝ)) β := by
        have hmul := (hasDerivAt_id β).const_mul (2 * Real.pi * (c : ℝ))
        simpa [mul_assoc] using hmul
      have h2 : HasDerivAt (fun x : ℝ => (↑(2 * Real.pi * ((c : ℝ) * x)) : ℂ) * Complex.I) K β :=
        (h1.ofReal_comp).mul_const Complex.I
      have h3 : HasDerivAt (fun x : ℝ => GoldbachMajorArc.phase ((c : ℝ) * x))
          (GoldbachMajorArc.phase ((c : ℝ) * β) * K) β := by
        simpa [GoldbachMajorArc.phase, K] using h2.cexp
      simpa [mul_div_cancel_right₀ _ hK] using h3.div_const K
    have hint : IntervalIntegrable (fun x : ℝ => GoldbachMajorArc.phase ((c : ℝ) * x))
        MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      apply Continuous.intervalIntegrable
      unfold GoldbachMajorArc.phase
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
    have hper : GoldbachMajorArc.phase ((c : ℝ) * (1 / 2 : ℝ)) =
        GoldbachMajorArc.phase ((c : ℝ) * (-1 / 2 : ℝ)) := by
      have heq : (c : ℝ) * (1 / 2 : ℝ) = (c : ℝ) * (-1 / 2 : ℝ) + (c : ℝ) := by ring
      rw [heq, phase_add, phase_int c, mul_one]
    rw [hper, sub_self]

private lemma W_full_eq_card {n m : ℕ} (hn : 6 ≤ n) (hm_lo : n - 2 ≤ m) (hm_hi : m ≤ n + 2) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β) =
      ((I_fin n).card : ℂ) := by
  have hfn : (fun β : ℝ => V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β)) =
      (fun β : ℝ => ∑ k1 ∈ I_fin n, ∑ k2 ∈ Finset.range (n + 3),
        GoldbachMajorArc.phase ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)) := by
    ext β
    dsimp [V_I, V_N, GoldbachMajorArc.kernel]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  rw [hfn]
  have hint_inner : ∀ k1 ∈ I_fin n,
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ k2 ∈ Finset.range (n + 3),
        GoldbachMajorArc.phase ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) =
      ∑ k2 ∈ Finset.range (n + 3), ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        GoldbachMajorArc.phase ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
    intro k1 _
    refine intervalIntegral_finset_sum (Finset.range (n + 3)) _ _ _ fun k2 _ =>
      Continuous.intervalIntegrable ?_ _ _
    unfold GoldbachMajorArc.phase
    fun_prop
  have hint_outer : ∀ k1 ∈ I_fin n,
      IntervalIntegrable (fun β : ℝ => ∑ k2 ∈ Finset.range (n + 3),
        GoldbachMajorArc.phase ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β))
        MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    intro k1 _
    refine Continuous.intervalIntegrable ?_ _ _
    unfold GoldbachMajorArc.phase
    fun_prop
  rw [intervalIntegral_finset_sum (I_fin n) _ _ _ hint_outer]
  calc
    ∑ k1 ∈ I_fin n, ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ k2 ∈ Finset.range (n + 3),
        GoldbachMajorArc.phase ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)
      = ∑ k1 ∈ I_fin n, ∑ k2 ∈ Finset.range (n + 3),
          (if (k1 : ℤ) + (k2 : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k1 hk1 => ?_
          rw [hint_inner k1 hk1]
          refine Finset.sum_congr rfl fun k2 _ => integral_phase_int_mul _
    _ = ∑ _k1 ∈ I_fin n, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k1 hk1 => ?_
          have hk1_mem := Finset.mem_filter.mp hk1
          have hk1_le : 3 * k1 ≤ 2 * n := hk1_mem.2.1
          have hk1_m : k1 ≤ m := by omega
          have hm_sub : m - k1 < n + 3 := by omega
          rw [Finset.sum_eq_single (m - k1)]
          · simp only [show (k1 : ℤ) + ((m - k1 : ℕ) : ℤ) - (m : ℤ) = 0 by omega, ↓reduceIte]
          · intro k2 _ hne
            simp only [show (k1 : ℤ) + (k2 : ℤ) - (m : ℤ) ≠ 0 by omega, ↓reduceIte]
          · intro habs
            exact (habs (Finset.mem_range.mpr hm_sub)).elim
    _ = ((I_fin n).card : ℂ) := by simp

private lemma phase_sub_one_sq (β : ℝ) :
    (GoldbachMajorArc.phase β - 1) ^ 2 =
      -4 * ((Real.sin (Real.pi * β) : ℂ) ^ 2) * GoldbachMajorArc.phase β := by
  let w : ℂ := Complex.exp (↑(Real.pi * β) * Complex.I)
  let winv : ℂ := Complex.exp (-(↑(Real.pi * β) * Complex.I))
  have hw_sq : w ^ 2 = GoldbachMajorArc.phase β := by
    dsimp [w, GoldbachMajorArc.phase]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw_inv : w * winv = 1 := by
    dsimp [w, winv]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hw_diff : w - winv = 2 * (Real.sin (Real.pi * β) : ℂ) * Complex.I := by
    dsimp [w, winv]
    have h1 : Complex.exp (↑(Real.pi * β) * Complex.I) =
        (Real.cos (Real.pi * β) : ℂ) + (Real.sin (Real.pi * β) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : Complex.exp (-(↑(Real.pi * β) * Complex.I)) =
        (Real.cos (Real.pi * β) : ℂ) - (Real.sin (Real.pi * β) : ℂ) * Complex.I := by
      have heq : -(↑(Real.pi * β) * Complex.I) = (↑(-(Real.pi * β)) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2]
    ring
  have hfac : w ^ 2 - 1 = w * (w - winv) := by
    calc
      w ^ 2 - 1 = w * w - w * winv := by rw [sq, hw_inv]
      _ = w * (w - winv) := by ring
  rw [← hw_sq, hfac, hw_diff]
  calc
    (w * (2 * (Real.sin (Real.pi * β) : ℂ) * Complex.I)) ^ 2
      = w ^ 2 * (4 * (Real.sin (Real.pi * β) : ℂ) ^ 2 * Complex.I ^ 2) := by ring
    _ = -4 * ((Real.sin (Real.pi * β) : ℂ) ^ 2) * w ^ 2 := by
        rw [Complex.I_sq]; ring

private lemma telescope_Icc_diff (z : ℂ) (a m : ℕ) :
    ∑ k ∈ Finset.Icc a (a + m), (z ^ (k + 1) - z ^ k) = z ^ (a + m + 1) - z ^ a := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : Finset.Icc a (a + (m + 1)) = insert (a + m + 1) (Finset.Icc a (a + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : a + m + 1 ∉ Finset.Icc a (a + m) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      ring

private lemma phase_mul_sum_Icc (z : ℂ) {a b : ℕ} (hab : a ≤ b) :
    (z - 1) * ∑ k ∈ Finset.Icc a b, z ^ k = z ^ (b + 1) - z ^ a := by
  have h1 : (z - 1) * ∑ k ∈ Finset.Icc a b, z ^ k =
      ∑ k ∈ Finset.Icc a b, (z ^ (k + 1) - z ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  exact telescope_Icc_diff z a m

private lemma V_prod_eq_csc_sq {n m : ℕ} (hn : 6 ≤ n) {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / 2) :
    V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β) =
      -(((1 : ℝ) / (4 * (Real.sin (Real.pi * β)) ^ 2) : ℝ) : ℂ) *
        (GoldbachMajorArc.phase ((((bI n : ℤ) + n + 3 - m : ℤ) : ℝ) * β) -
         GoldbachMajorArc.phase ((((bI n : ℤ) - m : ℤ) : ℝ) * β) -
         GoldbachMajorArc.phase ((((aI n : ℤ) + n + 2 - m : ℤ) : ℝ) * β) +
         GoldbachMajorArc.phase ((((aI n : ℤ) - 1 - m : ℤ) : ℝ) * β)) := by
  let z : ℂ := GoldbachMajorArc.phase β
  have hsin_pos : 0 < Real.sin (Real.pi * β) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ_pos)
    have : Real.pi * β ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hβ_le]
    linarith only [this, Real.pi_pos]
  have hz_ne : z ≠ 0 := by
    dsimp [z, GoldbachMajorArc.phase]
    exact Complex.exp_ne_zero _
  have hz1_sq : (z - 1) ^ 2 = -4 * ((Real.sin (Real.pi * β) : ℂ) ^ 2) * z :=
    phase_sub_one_sq β
  have hz1_ne : z - 1 ≠ 0 := by
    intro h0
    have hsq0 : (z - 1) ^ 2 = 0 := by rw [h0]; ring
    rw [hz1_sq] at hsq0
    have h4sin : (-4 * ((Real.sin (Real.pi * β) : ℂ) ^ 2)) ≠ 0 := by
      refine mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hsin_pos.ne'))
    exact mul_ne_zero h4sin hz_ne hsq0
  have hVI : (z - 1) * V_I n β = z ^ (bI n + 1) - z ^ (aI n) := by
    dsimp [V_I]
    rw [I_fin_eq_Icc hn]
    have hpow : ∑ k ∈ Finset.Icc (aI n) (bI n), GoldbachMajorArc.phase ((k : ℝ) * β) =
        ∑ k ∈ Finset.Icc (aI n) (bI n), z ^ k := by
      refine Finset.sum_congr rfl fun k _ => (phase_pow_nat k β).symm
    rw [hpow]
    exact phase_mul_sum_Icc z (aI_le_bI hn)
  have hVN : (z - 1) * V_N n β = z ^ (n + 3) - 1 := by
    dsimp [V_N, GoldbachMajorArc.kernel]
    have hpow : ∑ k ∈ Finset.range (n + 3), GoldbachMajorArc.phase ((k : ℝ) * β) =
        ∑ k ∈ Finset.range (n + 3), z ^ k := by
      refine Finset.sum_congr rfl fun k _ => (phase_pow_nat k β).symm
    rw [hpow]
    simpa [mul_comm] using mul_geom_sum z (n + 3)
  have hcomb : (z - 1) ^ 2 * (V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β)) =
      z * (GoldbachMajorArc.phase ((((bI n : ℤ) + n + 3 - m : ℤ) : ℝ) * β) -
           GoldbachMajorArc.phase ((((bI n : ℤ) - m : ℤ) : ℝ) * β) -
           GoldbachMajorArc.phase ((((aI n : ℤ) + n + 2 - m : ℤ) : ℝ) * β) +
           GoldbachMajorArc.phase ((((aI n : ℤ) - 1 - m : ℤ) : ℝ) * β)) := by
    have hlhs : (z - 1) ^ 2 * (V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β)) =
        ((z - 1) * V_I n β) * ((z - 1) * V_N n β) * GoldbachMajorArc.phase (-(m : ℝ) * β) := by ring
    rw [hlhs, hVI, hVN]
    have h1 : z ^ (bI n + 1) = GoldbachMajorArc.phase (((bI n + 1 : ℕ) : ℝ) * β) := phase_pow_nat _ β
    have h2 : z ^ (aI n) = GoldbachMajorArc.phase (((aI n : ℕ) : ℝ) * β) := phase_pow_nat _ β
    have h3 : z ^ (n + 3) = GoldbachMajorArc.phase (((n + 3 : ℕ) : ℝ) * β) := phase_pow_nat _ β
    have hz_ph : z = GoldbachMajorArc.phase β := rfl
    rw [h1, h2, h3]
    have hp1 : GoldbachMajorArc.phase (((bI n + 1 : ℕ) : ℝ) * β) *
          GoldbachMajorArc.phase (((n + 3 : ℕ) : ℝ) * β) * GoldbachMajorArc.phase (-(m : ℝ) * β) =
        z * GoldbachMajorArc.phase ((((bI n : ℤ) + n + 3 - m : ℤ) : ℝ) * β) := by
      rw [hz_ph, ← phase_add, ← phase_add, ← phase_add]
      congr 1; push_cast; ring
    have hp2 : GoldbachMajorArc.phase (((bI n + 1 : ℕ) : ℝ) * β) * 1 *
          GoldbachMajorArc.phase (-(m : ℝ) * β) =
        z * GoldbachMajorArc.phase ((((bI n : ℤ) - m : ℤ) : ℝ) * β) := by
      rw [mul_one, hz_ph, ← phase_add, ← phase_add]
      congr 1; push_cast; ring
    have hp3 : GoldbachMajorArc.phase (((aI n : ℕ) : ℝ) * β) *
          GoldbachMajorArc.phase (((n + 3 : ℕ) : ℝ) * β) * GoldbachMajorArc.phase (-(m : ℝ) * β) =
        z * GoldbachMajorArc.phase ((((aI n : ℤ) + n + 2 - m : ℤ) : ℝ) * β) := by
      rw [hz_ph, ← phase_add, ← phase_add, ← phase_add]
      congr 1; push_cast; ring
    have hp4 : GoldbachMajorArc.phase (((aI n : ℕ) : ℝ) * β) * 1 *
          GoldbachMajorArc.phase (-(m : ℝ) * β) =
        z * GoldbachMajorArc.phase ((((aI n : ℤ) - 1 - m : ℤ) : ℝ) * β) := by
      rw [mul_one, hz_ph, ← phase_add, ← phase_add]
      congr 1; push_cast; ring
    simp only [sub_mul, mul_sub]
    rw [hp1, hp2, hp3, hp4]
    ring
  have hmul_eq := congrArg (fun x : ℂ => x / (z - 1) ^ 2) hcomb
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hz1_ne)] at hmul_eq
  rw [hmul_eq, hz1_sq]
  have hsin_c : (Real.sin (Real.pi * β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  push_cast
  field_simp

private def cscSqWeight (β : ℝ) : ℝ := 1 / (4 * (Real.sin (Real.pi * β)) ^ 2)

private def cscSqWeightDeriv (β : ℝ) : ℝ := -Real.pi * Real.cos (Real.pi * β) / (2 * (Real.sin (Real.pi * β)) ^ 3)

private lemma cscSqWeight_hasDerivAt {β : ℝ} (hsin : Real.sin (Real.pi * β) ≠ 0) :
    HasDerivAt cscSqWeight (cscSqWeightDeriv β) β := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi β := by
    simpa using (hasDerivAt_id β).const_mul Real.pi
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * β) * Real.pi) β :=
    (Real.hasDerivAt_sin (Real.pi * β)).comp β h1
  have h3 : HasDerivAt (fun x : ℝ => 4 * (Real.sin (Real.pi * x)) ^ 2)
      (4 * (2 * Real.sin (Real.pi * β) * (Real.cos (Real.pi * β) * Real.pi))) β := by
    simpa using (h2.pow 2).const_mul 4
  have h4 : HasDerivAt (fun x : ℝ => (4 * (Real.sin (Real.pi * x)) ^ 2)⁻¹)
      (-(4 * (2 * Real.sin (Real.pi * β) * (Real.cos (Real.pi * β) * Real.pi))) /
        (4 * (Real.sin (Real.pi * β)) ^ 2) ^ 2) β :=
    h3.inv (by positivity [hsin])
  have heq_fn : (fun x : ℝ => (4 * (Real.sin (Real.pi * x)) ^ 2)⁻¹) = cscSqWeight := by
    ext x; simp [cscSqWeight, one_div]
  have heq_val : -(4 * (2 * Real.sin (Real.pi * β) * (Real.cos (Real.pi * β) * Real.pi))) /
      (4 * (Real.sin (Real.pi * β)) ^ 2) ^ 2 = cscSqWeightDeriv β := by
    change _ = -Real.pi * Real.cos (Real.pi * β) / (2 * (Real.sin (Real.pi * β)) ^ 3)
    field_simp
    ring
  rw [heq_fn, heq_val] at h4
  exact h4

private lemma cscSqWeightDeriv_contOn {a b : ℝ} (hs : ∀ β ∈ Set.uIcc a b, Real.sin (Real.pi * β) ≠ 0) :
    ContinuousOn cscSqWeightDeriv (Set.uIcc a b) := by
  intro β hβ
  apply ContinuousAt.continuousWithinAt
  unfold cscSqWeightDeriv
  have hden : 2 * (Real.sin (Real.pi * β)) ^ 3 ≠ 0 := by
    have := hs β hβ
    positivity
  fun_prop (disch := exact hden)

private lemma integral_csc_sq_phase_norm_le {T : ℝ} (hT0 : 0 < T) (hT12 : T ≤ 1 / 2)
    {c : ℤ} (hc : c ≠ 0) :
    ‖∫ β in T..(1 / 2 : ℝ),
        (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c : ℝ) * β)‖ ≤
      cscSqWeight T / (Real.pi * |(c : ℝ)|) := by
  let K : ℂ := ↑(2 * Real.pi * (c : ℝ)) * Complex.I
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hK : K ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hcR))
    Complex.I_ne_zero
  have hsin_pos : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ), 0 < Real.sin (Real.pi * β) := by
    intro β hβ
    rw [Set.uIcc_of_le hT12] at hβ
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hT0 hβ.1))
    have : Real.pi * β ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hβ.2]
    linarith only [this, Real.pi_pos]
  have hcos_nonneg : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ), 0 ≤ Real.cos (Real.pi * β) := by
    intro β hβ
    rw [Set.uIcc_of_le hT12] at hβ
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by nlinarith only [Real.pi_pos, hT0, hβ.1], by nlinarith only [Real.pi_pos, hβ.2]⟩
  have hu_deriv : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ),
      HasDerivAt (fun x => (cscSqWeight x : ℂ)) (cscSqWeightDeriv β : ℂ) β := fun β hβ =>
    (cscSqWeight_hasDerivAt (hsin_pos β hβ).ne').ofReal_comp
  have hv_deriv : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ),
      HasDerivAt (fun x => GoldbachMajorArc.phase ((c : ℝ) * x) / K)
        (GoldbachMajorArc.phase ((c : ℝ) * β)) β := by
    intro β _
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * ((c : ℝ) * x)) (2 * Real.pi * (c : ℝ)) β := by
      simpa [mul_assoc] using (hasDerivAt_id β).const_mul (2 * Real.pi * (c : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => (↑(2 * Real.pi * ((c : ℝ) * x)) : ℂ) * Complex.I) K β :=
      (h1.ofReal_comp).mul_const Complex.I
    have h3 : HasDerivAt (fun x : ℝ => GoldbachMajorArc.phase ((c : ℝ) * x))
        (GoldbachMajorArc.phase ((c : ℝ) * β) * K) β := by
      simpa [GoldbachMajorArc.phase, K] using h2.cexp
    simpa [mul_div_cancel_right₀ _ hK] using h3.div_const K
  have hu'R_cont : ContinuousOn cscSqWeightDeriv (Set.uIcc T (1 / 2 : ℝ)) :=
    cscSqWeightDeriv_contOn fun β hβ => (hsin_pos β hβ).ne'
  have hu'_cont : ContinuousOn (fun β : ℝ => (cscSqWeightDeriv β : ℂ)) (Set.uIcc T (1 / 2 : ℝ)) :=
    Complex.continuous_ofReal.continuousOn.comp hu'R_cont (Set.mapsTo_univ _ _)
  have hv'_cont : ContinuousOn (fun β : ℝ => GoldbachMajorArc.phase ((c : ℝ) * β)) (Set.uIcc T (1 / 2 : ℝ)) := by
    apply Continuous.continuousOn
    unfold GoldbachMajorArc.phase
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
  have hK_norm : ‖K‖ = 2 * Real.pi * |(c : ℝ)| := by
    dsimp [K]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  have hv_norm : ∀ β : ℝ, ‖GoldbachMajorArc.phase ((c : ℝ) * β) / K‖ = 1 / (2 * Real.pi * |(c : ℝ)|) := by
    intro β
    rw [norm_div, norm_phase, hK_norm]
  have hint_tail_norm :
      ‖∫ β in T..(1 / 2 : ℝ), (cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖ ≤
        (1 / (2 * Real.pi * |(c : ℝ)|)) * (cscSqWeight T - cscSqWeight (1 / 2 : ℝ)) := by
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun β => (cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)) hT12
    have heq_norm : Set.EqOn
        (fun β => ‖(cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖)
        (fun β => (1 / (2 * Real.pi * |(c : ℝ)|)) * (-cscSqWeightDeriv β)) (Set.uIcc T (1 / 2 : ℝ)) := by
      intro β hβ
      dsimp only
      rw [norm_mul, hv_norm β, Complex.norm_real, Real.norm_eq_abs]
      have hu'_nonpos : cscSqWeightDeriv β ≤ 0 := by
        dsimp [cscSqWeightDeriv]
        have hs := hsin_pos β hβ
        have hc0 := hcos_nonneg β hβ
        have hnum : -Real.pi * Real.cos (Real.pi * β) ≤ 0 := by nlinarith only [Real.pi_pos, hc0]
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      rw [abs_of_nonpos hu'_nonpos, mul_comm]
    have hftc : ∫ β in T..(1 / 2 : ℝ), -cscSqWeightDeriv β = cscSqWeight T - cscSqWeight (1 / 2 : ℝ) := by
      have hd : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ), HasDerivAt (fun x => -cscSqWeight x) (-cscSqWeightDeriv β) β :=
        fun β hβ => (cscSqWeight_hasDerivAt (hsin_pos β hβ).ne').neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hu'R_cont.neg.intervalIntegrable]
      ring
    calc
      ‖∫ β in T..(1 / 2 : ℝ), (cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖
        ≤ ∫ β in T..(1 / 2 : ℝ), ‖(cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖ :=
            hnorm_le
      _ = ∫ β in T..(1 / 2 : ℝ), (1 / (2 * Real.pi * |(c : ℝ)|)) * (-cscSqWeightDeriv β) :=
            intervalIntegral.integral_congr heq_norm
      _ = (1 / (2 * Real.pi * |(c : ℝ)|)) * ∫ β in T..(1 / 2 : ℝ), -cscSqWeightDeriv β :=
            intervalIntegral.integral_const_mul _ _
      _ = (1 / (2 * Real.pi * |(c : ℝ)|)) * (cscSqWeight T - cscSqWeight (1 / 2 : ℝ)) := by rw [hftc]
  have huR_pos_T : 0 < cscSqWeight T := by
    dsimp [cscSqWeight]
    have := hsin_pos T (by rw [Set.uIcc_of_le hT12]; exact ⟨le_rfl, hT12⟩)
    positivity
  have huR_pos_12 : 0 < cscSqWeight (1 / 2 : ℝ) := by
    dsimp [cscSqWeight]
    have := hsin_pos (1 / 2 : ℝ) (by rw [Set.uIcc_of_le hT12]; exact ⟨hT12, le_rfl⟩)
    positivity
  have hbd_12 : ‖(cscSqWeight (1 / 2 : ℝ) : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * (1 / 2 : ℝ)) / K)‖ =
      cscSqWeight (1 / 2 : ℝ) * (1 / (2 * Real.pi * |(c : ℝ)|)) := by
    rw [norm_mul, hv_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huR_pos_12]
  have hbd_T : ‖(cscSqWeight T : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * T) / K)‖ =
      cscSqWeight T * (1 / (2 * Real.pi * |(c : ℝ)|)) := by
    rw [norm_mul, hv_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huR_pos_T]
  rw [hparts]
  calc
    ‖(cscSqWeight (1 / 2 : ℝ) : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * (1 / 2 : ℝ)) / K) -
        (cscSqWeight T : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * T) / K) -
        ∫ β in T..(1 / 2 : ℝ), (cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖
      ≤ ‖(cscSqWeight (1 / 2 : ℝ) : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * (1 / 2 : ℝ)) / K) -
          (cscSqWeight T : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * T) / K)‖ +
          ‖∫ β in T..(1 / 2 : ℝ), (cscSqWeightDeriv β : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * β) / K)‖ :=
          norm_sub_le _ _
    _ ≤ (‖(cscSqWeight (1 / 2 : ℝ) : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * (1 / 2 : ℝ)) / K)‖ +
          ‖(cscSqWeight T : ℂ) * (GoldbachMajorArc.phase ((c : ℝ) * T) / K)‖) +
          (1 / (2 * Real.pi * |(c : ℝ)|)) * (cscSqWeight T - cscSqWeight (1 / 2 : ℝ)) := by
          exact add_le_add (norm_sub_le _ _) hint_tail_norm
    _ = cscSqWeight T / (Real.pi * |(c : ℝ)|) := by
          rw [hbd_12, hbd_T]
          ring

private lemma sin_pi_T_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 100) :
    (999 / 1000 : ℝ) * x ≤ Real.sin x := by
  have h := Real.sin_gt_sub_cube hx0
  have hx2 : x ^ 2 ≤ (1 / 10000 : ℝ) := by nlinarith only [hx0, hx1]
  have hx3 : x ^ 3 / 6 ≤ (1 / 1000 : ℝ) * x := by
    have : x ^ 3 = x * x ^ 2 := by ring
    nlinarith only [hx0, hx2, this]
  linarith only [h, hx3]

private lemma W_q_sub_card_le {n q m : ℕ} (hn : 10000 ≤ n) (hq1 : 1 ≤ q) (hqQ : q ≤ Q_val n)
    (hm_lo : n - 2 ≤ m) (hm_hi : m ≤ n + 2)
    (hpiQ : Real.pi * (Q_val n : ℝ) / n ≤ 1 / 100) :
    ‖W_q n q m - ((I_fin n).card : ℂ)‖ ≤
      (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by
  have hn6 : 6 ≤ n := by omega
  have hQ1 : 1 ≤ Q_val n := hq1.trans hqQ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQ_pos : (0 : ℝ) < (Q_val n : ℝ) := by exact_mod_cast hQ1
  let T : ℝ := (Q_val n : ℝ) / ((q : ℝ) * n)
  have hT_pos : 0 < T := by positivity
  have hpiT_le : Real.pi * T ≤ 1 / 100 := by
    have h1 : (Q_val n : ℝ) / ((q : ℝ) * n) ≤ (Q_val n : ℝ) / n := by
      have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      exact div_le_div_of_nonneg_left hQ_pos.le hn_pos (by nlinarith only [hn_pos, hqR1])
    have h2 : Real.pi * T ≤ Real.pi * ((Q_val n : ℝ) / n) :=
      mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    linarith only [h2, hpiQ, show Real.pi * ((Q_val n : ℝ) / n) = Real.pi * (Q_val n : ℝ) / n by ring]
  have hT12 : T ≤ 1 / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
    nlinarith only [hpiT_le, hpi3, hT_pos]
  let g : ℝ → ℂ := fun β => V_I n β * V_N n β * GoldbachMajorArc.phase (-(m : ℝ) * β)
  have hg_cont : Continuous g := by
    dsimp [g, V_I, V_N, GoldbachMajorArc.kernel, GoldbachMajorArc.phase]
    fun_prop
  have hW_full := W_full_eq_card hn6 hm_lo hm_hi
  have hsplit1 : ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g β =
      (∫ β in (-1 / 2 : ℝ)..(-T), g β) + (∫ β in (-T)..(1 / 2 : ℝ), g β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ β in (-T)..(1 / 2 : ℝ), g β =
      (∫ β in (-T)..T, g β) + (∫ β in T..(1 / 2 : ℝ), g β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hW_q_eq : W_q n q m = ∫ β in (-T)..T, g β := by
    dsimp [W_q, T, g]
    congr 1
    ring
  have hdiff_eq : W_q n q m - ((I_fin n).card : ℂ) =
      -((∫ β in (-1 / 2 : ℝ)..(-T), g β) + (∫ β in T..(1 / 2 : ℝ), g β)) := by
    have h1 : ((I_fin n).card : ℂ) = ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g β := hW_full.symm
    rw [h1, hW_q_eq, hsplit1, hsplit2]
    ring
  have hsymm : ∫ β in (-1 / 2 : ℝ)..(-T), g β = star (∫ β in T..(1 / 2 : ℝ), g β) := by
    have hcomp : ∫ β in T..(1 / 2 : ℝ), g (-β) = ∫ β in (-1 / 2 : ℝ)..(-T), g β := by
      rw [intervalIntegral.integral_comp_neg g]
      congr 1
      ring
    have hconj : ∀ β : ℝ, g (-β) = star (g β) := by
      intro β
      dsimp [g, V_I, V_N, GoldbachMajorArc.kernel]
      simp only [map_mul, map_sum]
      change (∑ x ∈ I_fin n, GoldbachMajorArc.phase ((x : ℝ) * -β)) *
          (∑ x ∈ Finset.range (n + 3), GoldbachMajorArc.phase ((x : ℝ) * -β)) *
          GoldbachMajorArc.phase (-(m : ℝ) * -β) =
        (∑ x ∈ I_fin n, star (GoldbachMajorArc.phase ((x : ℝ) * β))) *
          (∑ x ∈ Finset.range (n + 3), star (GoldbachMajorArc.phase ((x : ℝ) * β))) *
          star (GoldbachMajorArc.phase (-(m : ℝ) * β))
      have hV1 : ∑ x ∈ I_fin n, GoldbachMajorArc.phase ((x : ℝ) * -β) =
          ∑ x ∈ I_fin n, star (GoldbachMajorArc.phase ((x : ℝ) * β)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [phase_conj]; congr 1; ring
      have hV2 : ∑ x ∈ Finset.range (n + 3), GoldbachMajorArc.phase ((x : ℝ) * -β) =
          ∑ x ∈ Finset.range (n + 3), star (GoldbachMajorArc.phase ((x : ℝ) * β)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [phase_conj]; congr 1; ring
      have hV3 : GoldbachMajorArc.phase (-(m : ℝ) * -β) =
          star (GoldbachMajorArc.phase (-(m : ℝ) * β)) := by
        rw [phase_conj]; congr 1; ring
      rw [hV1, hV2, hV3]
    have heq1 : (∫ β in (-1 / 2 : ℝ)..(-T), g β) = ∫ β in T..(1 / 2 : ℝ), star (g β) := by
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun β _ => hconj β
    rw [heq1, intervalIntegral.integral_of_le hT12, intervalIntegral.integral_of_le hT12]
    change (∫ β in Set.Ioc T (1 / 2 : ℝ), (starRingEnd ℂ) (g β)) =
      (starRingEnd ℂ) (∫ β in Set.Ioc T (1 / 2 : ℝ), g β)
    exact integral_conj
  have hright_bound : ‖∫ β in T..(1 / 2 : ℝ), g β‖ ≤
      cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ)) := by
    let c1 : ℤ := (bI n : ℤ) + n + 3 - m
    let c2 : ℤ := (bI n : ℤ) - m
    let c3 : ℤ := (aI n : ℤ) + n + 2 - m
    let c4 : ℤ := (aI n : ℤ) - 1 - m
    have hc1_pos : (2 * (n : ℝ) / 3) ≤ (c1 : ℝ) := by
      have h3b : 2 * n ≤ 3 * bI n + 2 := by dsimp [bI]; omega
      have : (2 * (n : ℤ)) ≤ 3 * c1 := by dsimp [c1]; omega
      have hR : (2 * (n : ℝ)) ≤ 3 * (c1 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hc2_neg : ((n : ℝ) - 6) / 3 ≤ -(c2 : ℝ) := by
      have h3b : 3 * bI n ≤ 2 * n := by dsimp [bI]; omega
      have : (n : ℤ) - 6 ≤ 3 * (-c2) := by dsimp [c2]; omega
      have hR : (n : ℝ) - 6 ≤ 3 * (-(c2 : ℝ)) := by exact_mod_cast this
      linarith only [hR]
    have hc3_pos : (n : ℝ) / 3 ≤ (c3 : ℝ) := by
      have h3a : n ≤ 3 * aI n := by dsimp [aI]; omega
      have : (n : ℤ) ≤ 3 * c3 := by dsimp [c3]; omega
      have hR : (n : ℝ) ≤ 3 * (c3 : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hc4_neg : (2 * (n : ℝ) - 5) / 3 ≤ -(c4 : ℝ) := by
      have h3a : 3 * aI n ≤ n + 2 := by dsimp [aI]; omega
      have : 2 * (n : ℤ) - 5 ≤ 3 * (-c4) := by dsimp [c4]; omega
      have hR : 2 * (n : ℝ) - 5 ≤ 3 * (-(c4 : ℝ)) := by exact_mod_cast this
      linarith only [hR]
    have hn10k : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc1_ne : c1 ≠ 0 := Int.cast_ne_zero.mp (by linarith only [hc1_pos, hn_pos] : (0 : ℝ) < (c1 : ℝ)).ne'
    have hc2_ne : c2 ≠ 0 :=
      Int.cast_ne_zero.mp (ne_of_lt (by linarith only [hc2_neg, hn10k] : (c2 : ℝ) < 0))
    have hc3_ne : c3 ≠ 0 := Int.cast_ne_zero.mp (by linarith only [hc3_pos, hn_pos] : (0 : ℝ) < (c3 : ℝ)).ne'
    have hc4_ne : c4 ≠ 0 :=
      Int.cast_ne_zero.mp (ne_of_lt (by linarith only [hc4_neg, hn10k] : (c4 : ℝ) < 0))
    let t1 : ℝ → ℂ := fun β => (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c1 : ℝ) * β)
    let t2 : ℝ → ℂ := fun β => (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c2 : ℝ) * β)
    let t3 : ℝ → ℂ := fun β => (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c3 : ℝ) * β)
    let t4 : ℝ → ℂ := fun β => (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c4 : ℝ) * β)
    have hsin_on : ∀ β ∈ Set.uIcc T (1 / 2 : ℝ), 0 < Real.sin (Real.pi * β) := by
      intro β hβ
      rw [Set.uIcc_of_le hT12] at hβ
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hT_pos hβ.1))
      have : Real.pi * β ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hβ.2]
      linarith only [this, Real.pi_pos]
    have ht_int : ∀ c : ℤ, IntervalIntegrable
        (fun β => (cscSqWeight β : ℂ) * GoldbachMajorArc.phase ((c : ℝ) * β))
        MeasureTheory.volume T (1 / 2 : ℝ) := by
      intro c
      apply ContinuousOn.intervalIntegrable
      intro β hβ
      apply ContinuousAt.continuousWithinAt
      have hden : 4 * (Real.sin (Real.pi * β)) ^ 2 ≠ 0 := by
        have := hsin_on β hβ
        positivity
      dsimp [cscSqWeight, GoldbachMajorArc.phase]
      fun_prop (disch := exact hden)
    have heq_on : Set.EqOn g (fun β => -(t1 β - t2 β - t3 β + t4 β)) (Set.uIcc T (1 / 2 : ℝ)) := by
      intro β hβ
      rw [Set.uIcc_of_le hT12] at hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le hT_pos hβ.1
      dsimp [g, t1, t2, t3, t4, cscSqWeight, c1, c2, c3, c4]
      rw [V_prod_eq_csc_sq hn6 hβ_pos hβ.2]
      ring
    rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_neg, norm_neg]
    have hlin : ∫ β in T..(1 / 2 : ℝ), (t1 β - t2 β - t3 β + t4 β) =
        (∫ β in T..(1 / 2 : ℝ), t1 β) - (∫ β in T..(1 / 2 : ℝ), t2 β) -
        (∫ β in T..(1 / 2 : ℝ), t3 β) + (∫ β in T..(1 / 2 : ℝ), t4 β) := by
      have h12 := intervalIntegral.integral_sub (ht_int c1) (ht_int c2)
      have h123 := intervalIntegral.integral_sub ((ht_int c1).sub (ht_int c2)) (ht_int c3)
      have h1234 := intervalIntegral.integral_add (((ht_int c1).sub (ht_int c2)).sub (ht_int c3)) (ht_int c4)
      rw [h1234, h123, h12]
    rw [hlin]
    have hb1 : ‖∫ β in T..(1 / 2 : ℝ), t1 β‖ ≤ cscSqWeight T / (Real.pi * |(c1 : ℝ)|) :=
      integral_csc_sq_phase_norm_le hT_pos hT12 hc1_ne
    have hb2 : ‖∫ β in T..(1 / 2 : ℝ), t2 β‖ ≤ cscSqWeight T / (Real.pi * |(c2 : ℝ)|) :=
      integral_csc_sq_phase_norm_le hT_pos hT12 hc2_ne
    have hb3 : ‖∫ β in T..(1 / 2 : ℝ), t3 β‖ ≤ cscSqWeight T / (Real.pi * |(c3 : ℝ)|) :=
      integral_csc_sq_phase_norm_le hT_pos hT12 hc3_ne
    have hb4 : ‖∫ β in T..(1 / 2 : ℝ), t4 β‖ ≤ cscSqWeight T / (Real.pi * |(c4 : ℝ)|) :=
      integral_csc_sq_phase_norm_le hT_pos hT12 hc4_ne
    have hH_nonneg : 0 ≤ cscSqWeight T := by
      have := hsin_on T (by rw [Set.uIcc_of_le hT12]; exact ⟨le_rfl, hT12⟩)
      dsimp [cscSqWeight]; positivity
    have hsum_abs : 1 / |(c1 : ℝ)| + 1 / |(c2 : ℝ)| + 1 / |(c3 : ℝ)| + 1 / |(c4 : ℝ)| ≤
        9003 / 1000 / (n : ℝ) := by
      have h1 : 1 / |(c1 : ℝ)| ≤ 1500 / 1000 / (n : ℝ) := by
        rw [abs_of_pos (by linarith only [hc1_pos, hn_pos])]
        rw [div_le_div_iff₀ (by linarith only [hc1_pos, hn_pos]) hn_pos]
        nlinarith only [hc1_pos, hn_pos]
      have h2 : 1 / |(c2 : ℝ)| ≤ 3002 / 1000 / (n : ℝ) := by
        rw [abs_of_neg (by linarith only [hc2_neg, hn10k])]
        rw [div_le_div_iff₀ (by linarith only [hc2_neg, hn10k]) hn_pos]
        nlinarith only [hc2_neg, hn10k]
      have h3 : 1 / |(c3 : ℝ)| ≤ 3000 / 1000 / (n : ℝ) := by
        rw [abs_of_pos (by linarith only [hc3_pos, hn_pos])]
        rw [div_le_div_iff₀ (by linarith only [hc3_pos, hn_pos]) hn_pos]
        nlinarith only [hc3_pos, hn_pos]
      have h4 : 1 / |(c4 : ℝ)| ≤ 1501 / 1000 / (n : ℝ) := by
        rw [abs_of_neg (by linarith only [hc4_neg, hn10k])]
        rw [div_le_div_iff₀ (by linarith only [hc4_neg, hn10k]) hn_pos]
        nlinarith only [hc4_neg, hn10k]
      have heq9 : (1500 / 1000 / (n : ℝ)) + (3002 / 1000 / (n : ℝ)) +
          (3000 / 1000 / (n : ℝ)) + (1501 / 1000 / (n : ℝ)) = 9003 / 1000 / (n : ℝ) := by ring
      linarith only [h1, h2, h3, h4, heq9]
    calc
      ‖(∫ β in T..(1 / 2 : ℝ), t1 β) - (∫ β in T..(1 / 2 : ℝ), t2 β) -
          (∫ β in T..(1 / 2 : ℝ), t3 β) + (∫ β in T..(1 / 2 : ℝ), t4 β)‖
        ≤ ‖(∫ β in T..(1 / 2 : ℝ), t1 β) - (∫ β in T..(1 / 2 : ℝ), t2 β) -
            (∫ β in T..(1 / 2 : ℝ), t3 β)‖ + ‖∫ β in T..(1 / 2 : ℝ), t4 β‖ := norm_add_le _ _
      _ ≤ ‖(∫ β in T..(1 / 2 : ℝ), t1 β) - (∫ β in T..(1 / 2 : ℝ), t2 β)‖ +
            ‖∫ β in T..(1 / 2 : ℝ), t3 β‖ + ‖∫ β in T..(1 / 2 : ℝ), t4 β‖ := by
            linarith only [norm_sub_le ((∫ β in T..(1 / 2 : ℝ), t1 β) - ∫ β in T..(1 / 2 : ℝ), t2 β)
              (∫ β in T..(1 / 2 : ℝ), t3 β)]
      _ ≤ ‖∫ β in T..(1 / 2 : ℝ), t1 β‖ + ‖∫ β in T..(1 / 2 : ℝ), t2 β‖ +
            ‖∫ β in T..(1 / 2 : ℝ), t3 β‖ + ‖∫ β in T..(1 / 2 : ℝ), t4 β‖ := by
            linarith only [norm_sub_le (∫ β in T..(1 / 2 : ℝ), t1 β) (∫ β in T..(1 / 2 : ℝ), t2 β)]
      _ ≤ cscSqWeight T / (Real.pi * |(c1 : ℝ)|) + cscSqWeight T / (Real.pi * |(c2 : ℝ)|) +
            cscSqWeight T / (Real.pi * |(c3 : ℝ)|) + cscSqWeight T / (Real.pi * |(c4 : ℝ)|) := by
            linarith only [hb1, hb2, hb3, hb4]
      _ = cscSqWeight T / Real.pi * (1 / |(c1 : ℝ)| + 1 / |(c2 : ℝ)| + 1 / |(c3 : ℝ)| + 1 / |(c4 : ℝ)|) := by ring
      _ ≤ cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_abs (div_nonneg hH_nonneg Real.pi_pos.le)
  have hnorm_tot : ‖W_q n q m - ((I_fin n).card : ℂ)‖ ≤
      2 * (cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ))) := by
    rw [hdiff_eq, norm_neg]
    calc
      ‖(∫ β in (-1 / 2 : ℝ)..(-T), g β) + (∫ β in T..(1 / 2 : ℝ), g β)‖
        ≤ ‖∫ β in (-1 / 2 : ℝ)..(-T), g β‖ + ‖∫ β in T..(1 / 2 : ℝ), g β‖ := norm_add_le _ _
      _ = ‖star (∫ β in T..(1 / 2 : ℝ), g β)‖ + ‖∫ β in T..(1 / 2 : ℝ), g β‖ := by rw [hsymm]
      _ = 2 * ‖∫ β in T..(1 / 2 : ℝ), g β‖ := by rw [norm_star]; ring
      _ ≤ 2 * (cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hright_bound two_pos.le
  have hsin_lo := sin_pi_T_lower (mul_pos Real.pi_pos hT_pos) hpiT_le
  have hsin_sq_lo : (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 2 * T ^ 2 ≤ (Real.sin (Real.pi * T)) ^ 2 := by
    have h1 : 0 ≤ (999 / 1000 : ℝ) * (Real.pi * T) := by positivity
    have hsq := mul_le_mul hsin_lo hsin_lo h1 (by linarith only [h1, hsin_lo])
    linarith only [hsq,
      show (999 / 1000 * (Real.pi * T)) * (999 / 1000 * (Real.pi * T)) =
        (999 / 1000) ^ 2 * Real.pi ^ 2 * T ^ 2 by ring,
      show Real.sin (Real.pi * T) * Real.sin (Real.pi * T) = (Real.sin (Real.pi * T)) ^ 2 by ring]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
  have hpi3_gt : (314 / 100 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
  have hT_sq : T ^ 2 = (Q_val n : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    dsimp [T]; ring
  have h_step1 : 2 * (cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ))) ≤
      2 * ((1 / (4 * ((999 / 1000 : ℝ) ^ 2 * Real.pi ^ 2 * ((Q_val n : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (n : ℝ) ^ 2))))) /
        Real.pi * (9003 / 1000 / (n : ℝ))) := by
    dsimp [cscSqWeight]
    gcongr
    rw [← hT_sq]
    exact hsin_sq_lo
  have h_eq : 2 * ((1 / (4 * ((999 / 1000 : ℝ) ^ 2 * Real.pi ^ 2 * ((Q_val n : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (n : ℝ) ^ 2))))) /
        Real.pi * (9003 / 1000 / (n : ℝ))) =
      (9003 / 1000 / (2 * (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 3)) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by
    have hqnz : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hQnz : (Q_val n : ℝ) ≠ 0 := hQ_pos.ne'
    have hnnz : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hpinz : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  have h_const : 9003 / 1000 / (2 * (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 3) ≤ (45 / 100 : ℝ) * (333 / 1000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnum : (9003 / 1000 : ℝ) ≤ (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (2 * (999 / 1000 : ℝ) ^ 2 * (314 / 100 : ℝ) ^ 3) := by
      norm_num
    have hpi_mul : (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (2 * (999 / 1000 : ℝ) ^ 2 * (314 / 100 : ℝ) ^ 3) ≤
        (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (2 * (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 3) := by
      gcongr
    linarith only [hnum, hpi_mul]
  have h_step2 : (9003 / 1000 / (2 * (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 3)) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 ≤
      (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_const hn_pos.le) (by positivity)
  have hcard_lo : (333 / 1000 : ℝ) * (n : ℝ) ≤ ((I_fin n).card : ℝ) := by
    have hc1 := I_fin_card_lower hn6
    have hn10k : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hc1, hn10k]
  have h_card_step : (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 ≤
      (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by
    calc
      (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2
        = (45 / 100 : ℝ) * ((333 / 1000 : ℝ) * (n : ℝ)) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by ring
      _ ≤ (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by gcongr
  calc
    ‖W_q n q m - ((I_fin n).card : ℂ)‖
      ≤ 2 * (cscSqWeight T / Real.pi * (9003 / 1000 / (n : ℝ))) := hnorm_tot
    _ ≤ 2 * ((1 / (4 * ((999 / 1000 : ℝ) ^ 2 * Real.pi ^ 2 * ((Q_val n : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (n : ℝ) ^ 2))))) /
          Real.pi * (9003 / 1000 / (n : ℝ))) := h_step1
    _ = (9003 / 1000 / (2 * (999 / 1000 : ℝ) ^ 2 * Real.pi ^ 3)) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := h_eq
    _ ≤ (45 / 100 : ℝ) * (333 / 1000 : ℝ) * (n : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := h_step2
    _ ≤ (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := h_card_step

-- Section 5b: Prime-factor product bounds, singular series lower bound, and main theorem

private lemma inv_sqrt_step {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hx_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hy_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlt : Real.sqrt ((k - 1 : ℕ) : ℝ) < Real.sqrt (k : ℝ) := by
    apply Real.sqrt_lt_sqrt hk1_pos.le
    exact_mod_cast (by omega : k - 1 < k)
  have hsq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
    linarith only [hk_eq]
  have hdiff : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
    linarith only [hsq, show (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
      Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 by ring]
  have hrhs : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
      2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith only [hx_pos, hy_pos]
    field_simp
    linarith only [hdiff]
  have hden_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hlt.le hy_pos.le
    have h2 : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      linarith only [hlt]
    have h3 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    rw [h4] at h3
    linarith only [h3, show (k : ℝ) * (2 * Real.sqrt (k : ℝ)) = 2 * (k : ℝ) * Real.sqrt (k : ℝ) by ring]
  rw [hrhs]
  calc
    (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) = 2 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
    _ ≤ 2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

private lemma sum_Icc_37_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 37 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 1 / 3 := by
  have htel : ∑ k ∈ Finset.Icc 37 M, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) ≤
      2 / Real.sqrt ((36 : ℕ) : ℝ) - 2 / Real.sqrt ((max 36 M : ℕ) : ℝ) := by
    induction M with
    | zero =>
        have hemp : Finset.Icc 37 0 = ∅ := by decide
        have hmax : max 36 0 = 36 := by decide
        rw [hemp, Finset.sum_empty, hmax, sub_self]
    | succ M ih =>
        by_cases hM36 : M + 1 < 37
        · have hemp : Finset.Icc 37 (M + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          have hmax : max 36 (M + 1) = 36 := by omega
          rw [hemp, Finset.sum_empty, hmax, sub_self]
        · have hge : 37 ≤ M + 1 := by omega
          have hsplit : Finset.Icc 37 (M + 1) = insert (M + 1) (Finset.Icc 37 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : M + 1 ∉ Finset.Icc 37 M := by simp only [Finset.mem_Icc]; omega
          have hmax_eq : max 36 M = M := by omega
          have hmax_succ : max 36 (M + 1) = M + 1 := by omega
          rw [hsplit, Finset.sum_insert hnotmem, hmax_succ]
          rw [hmax_eq] at ih
          have hsub_eq : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M + 1 - 1 = M)
          rw [hsub_eq]
          linarith only [ih]
  have hsum_le : ∑ k ∈ Finset.Icc 37 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      ∑ k ∈ Finset.Icc 37 M, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk37 : 37 ≤ k := (Finset.mem_Icc.mp hk).1
    exact inv_sqrt_step (by omega)
  have h36 : Real.sqrt ((36 : ℕ) : ℝ) = 6 := by
    rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnonneg : 0 ≤ 2 / Real.sqrt ((max 36 M : ℕ) : ℝ) := by positivity
  linarith only [hsum_le, htel, h36, hnonneg]

private lemma sum_powerset_prod_eq {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b) :
    ∑ s ∈ S.powerset, f (∏ q ∈ s, q) = ∏ q ∈ S, (1 + f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hf1]
  | @insert p S hp ih =>
      have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
      have hdisj : Disjoint S.powerset (S.powerset.image (insert p)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_image] at hs2
        obtain ⟨t, _, rfl⟩ := hs2
        exact hp (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self p t))
      have hinj : ∀ s1 ∈ S.powerset, ∀ s2 ∈ S.powerset, insert p s1 = insert p s2 → s1 = s2 := by
        intro s1 hs1 s2 hs2 heq
        ext x
        by_cases hxp : x = p
        · have h1 : x ∉ s1 := hxp ▸ fun h => hp (Finset.mem_powerset.mp hs1 h)
          have h2 : x ∉ s2 := hxp ▸ fun h => hp (Finset.mem_powerset.mp hs2 h)
          simp [h1, h2]
        · have := Finset.ext_iff.mp heq x
          simpa [hxp] using this
      have himg : ∑ s ∈ S.powerset.image (insert p), f (∏ q ∈ s, q) =
          f p * ∑ s ∈ S.powerset, f (∏ q ∈ s, q) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hps : p ∉ s := fun h => hp (Finset.mem_powerset.mp hs h)
        rw [Finset.prod_insert hps]
        have hcop : p.Coprime (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_prime := hS' q (Finset.mem_powerset.mp hs hq)
          refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
          have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdvd
          exact hps (heq ▸ hq)
        exact hfmul p (∏ q ∈ s, q) hcop
      rw [Finset.powerset_insert, Finset.sum_union hdisj, himg, ih hS', Finset.prod_insert hp]
      ring

private lemma sum_squarefree_primeFactors_subset_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b)
    {T : Finset ℕ} (hT : ∀ r ∈ T, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ S) :
    ∑ r ∈ T, f r ≤ ∏ q ∈ S, (1 + f q) := by
  classical
  have hinj : ∀ r1 ∈ T, ∀ r2 ∈ T, r1.primeFactors = r2.primeFactors → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    have h1 := Nat.prod_primeFactors_of_squarefree (hT r1 hr1).1
    have h2 := Nat.prod_primeFactors_of_squarefree (hT r2 hr2).1
    rw [← h1, ← h2, heq]
  have heq_img : ∑ r ∈ T, f r = ∑ s ∈ T.image Nat.primeFactors, f (∏ q ∈ s, q) := by
    symm
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.prod_primeFactors_of_squarefree (hT r hr).1]
  have hsub : T.image Nat.primeFactors ⊆ S.powerset := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    exact Finset.mem_powerset.mpr (hT r hr).2
  rw [heq_img]
  calc
    ∑ s ∈ T.image Nat.primeFactors, f (∏ q ∈ s, q)
      ≤ ∑ s ∈ S.powerset, f (∏ q ∈ s, q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf0 _)
    _ = ∏ q ∈ S, (1 + f q) := sum_powerset_prod_eq hS f hf1 hfmul

private def S37 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31}

private def Sodd37 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

private lemma S37_prime : ∀ p ∈ S37, Nat.Prime p := by decide

private lemma Sodd37_prime : ∀ p ∈ Sodd37, Nat.Prime p := by decide

private lemma S37_subset_Sodd37 : S37 ⊆ Sodd37 := by decide

private lemma prime_lt_37_cases {p : ℕ} (hp : Nat.Prime p) (hlt : p < 37) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ S37 := by
  have hmem : p ∈ (Finset.range 37).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩
  have heq : (Finset.range 37).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by decide
  rw [heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, S37] at hmem ⊢
  tauto

private lemma prime_odd_lt_37_mem {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) (hlt : p < 37) :
    p ∈ Sodd37 := by
  rcases prime_lt_37_cases hp hlt with rfl | rfl | rfl | hmem
  · exact (hodd rfl).elim
  · decide
  · decide
  · exact S37_subset_Sodd37 hmem

private lemma prime_ge7_lt_37_mem {p : ℕ} (hp : Nat.Prime p) (hge : 7 ≤ p) (hlt : p < 37) :
    p ∈ S37 := by
  rcases prime_lt_37_cases hp hlt with rfl | rfl | rfl | hmem
  · omega
  · omega
  · omega
  · exact hmem

private lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hp_prime := hs p (Finset.mem_insert_self p s)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime := hs' q hq
        exact hp_prime.coprime_iff_not_dvd.mpr fun hdvd =>
          hp ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdvd ▸ hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
        Nat.totient_prime hp_prime, ih hs']

private lemma tail_prime_ineq_A {p : ℕ} (hp : 37 ≤ p) :
    5 * (p : ℝ) * Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
  have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith only [hpR]
  have hpoly : (5 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 ≤ (((p : ℝ) - 1) ^ 2) ^ 2 := by
    have hsq : (5 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = 25 * (p : ℝ) ^ 3 := by
      calc
        (5 * (p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = 25 * (p : ℝ) ^ 2 * (Real.sqrt (p : ℝ) ^ 2) := by ring
        _ = 25 * (p : ℝ) ^ 2 * (p : ℝ) := by rw [Real.sq_sqrt hp0]
        _ = 25 * (p : ℝ) ^ 3 := by ring
    rw [hsq]
    have hdiff : ((p : ℝ) - 1) ^ 4 - 25 * (p : ℝ) ^ 3 =
        (p : ℝ) ^ 3 * ((p : ℝ) - 29) + (p : ℝ) * (6 * (p : ℝ) - 4) + 1 := by ring
    have h1 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 29) :=
      mul_nonneg (pow_nonneg hp0 3) (by linarith only [hpR])
    have h2 : 0 ≤ (p : ℝ) * (6 * (p : ℝ) - 4) :=
      mul_nonneg hp0 (by linarith only [hpR])
    have hpow : (((p : ℝ) - 1) ^ 2) ^ 2 = ((p : ℝ) - 1) ^ 4 := by ring
    linarith only [hdiff, h1, h2, hpow]
  have hpos1 : 0 ≤ 5 * (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
  have hpos2 : 0 ≤ ((p : ℝ) - 1) ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ hpos1 hpos2).mp hpoly

private lemma tail_prime_ineq_B {p : ℕ} (hp : 37 ≤ p) :
    2 * (2 * (p : ℝ) - 1) * Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
  have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith only [hpR]
  have hpoly : (2 * (2 * (p : ℝ) - 1) * Real.sqrt (p : ℝ)) ^ 2 ≤ (((p : ℝ) - 1) ^ 2) ^ 2 := by
    have hsq : (2 * (2 * (p : ℝ) - 1) * Real.sqrt (p : ℝ)) ^ 2 =
        4 * (2 * (p : ℝ) - 1) ^ 2 * (p : ℝ) := by
      calc
        (2 * (2 * (p : ℝ) - 1) * Real.sqrt (p : ℝ)) ^ 2
          = 4 * (2 * (p : ℝ) - 1) ^ 2 * (Real.sqrt (p : ℝ) ^ 2) := by ring
        _ = 4 * (2 * (p : ℝ) - 1) ^ 2 * (p : ℝ) := by rw [Real.sq_sqrt hp0]
    rw [hsq]
    have hdiff : ((p : ℝ) - 1) ^ 4 - 4 * (2 * (p : ℝ) - 1) ^ 2 * (p : ℝ) =
        (p : ℝ) ^ 3 * ((p : ℝ) - 20) + 14 * (p : ℝ) ^ 2 + (8 * (p : ℝ) ^ 2 - 8 * (p : ℝ)) + 1 := by ring
    have h1 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 20) := mul_nonneg (pow_nonneg hp0 3) (by linarith only [hpR])
    have h2 : 0 ≤ 14 * (p : ℝ) ^ 2 := by positivity
    have h3 : 0 ≤ 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) := by nlinarith only [hpR]
    have hpow : (((p : ℝ) - 1) ^ 2) ^ 2 = ((p : ℝ) - 1) ^ 4 := by ring
    linarith only [hdiff, h1, h2, h3, hpow]
  have hpos1 : 0 ≤ 2 * (2 * (p : ℝ) - 1) * Real.sqrt (p : ℝ) := by
    have : 0 ≤ 2 * (p : ℝ) - 1 := by linarith only [hpR]
    positivity
  have hpos2 : 0 ≤ ((p : ℝ) - 1) ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ hpos1 hpos2).mp hpoly

private lemma r2_totient_sq_lower {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r)
    (hge : ∀ p ∈ r.primeFactors, 37 ≤ p) :
    (1 : ℝ) / (r.totient : ℝ) ^ 2 ≤ (1 / 5 : ℝ) * (1 / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
  have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  have hne : r.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.prod_empty] at hprod_eq
    omega
  have hmul_ineq : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, Nat.Prime p ∧ 37 ≤ p) →
      5 * ((∏ p ∈ s, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        ((∏ p ∈ s, (p - 1) : ℕ) : ℝ) ^ 2 := by
    intro s hs hps
    induction hs using Finset.Nonempty.cons_induction with
    | singleton p =>
        have hp := hps p (Finset.mem_singleton_self p)
        simp only [Finset.prod_singleton]
        have hp_ge1 : 1 ≤ p := by omega
        rw [Nat.cast_sub hp_ge1, Nat.cast_one]
        exact tail_prime_ineq_A hp.2
    | cons p s hps_mem hs_ne ih =>
        have hp := hps p (Finset.mem_cons_self p s)
        have hps' : ∀ q ∈ s, Nat.Prime q ∧ 37 ≤ q := fun q hq => hps q (Finset.mem_cons_of_mem hq)
        have ih' := ih hps'
        have hp_step := tail_prime_ineq_A hp.2
        have hp_ge1 : 1 ≤ p := by omega
        have hp_step1 : (p : ℝ) * Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
          have : (0 : ℝ) ≤ (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
          nlinarith only [hp_step, this]
        rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg p), Nat.cast_sub hp_ge1, Nat.cast_one]
        have heq_lhs : 5 * ((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)) *
            (Real.sqrt (p : ℝ) * Real.sqrt ((∏ q ∈ s, q : ℕ) : ℝ)) =
            ((p : ℝ) * Real.sqrt (p : ℝ)) * (5 * ((∏ q ∈ s, q : ℕ) : ℝ) *
              Real.sqrt ((∏ q ∈ s, q : ℕ) : ℝ)) := by ring
        have heq_rhs : (((p : ℝ) - 1) * ((∏ q ∈ s, (q - 1) : ℕ) : ℝ)) ^ 2 =
            ((p : ℝ) - 1) ^ 2 * (((∏ q ∈ s, (q - 1) : ℕ) : ℝ) ^ 2) := by ring
        rw [heq_lhs, heq_rhs]
        exact mul_le_mul hp_step1 ih' (by positivity) (by positivity)
  have htot : (r.totient : ℝ) ^ 2 = ((∏ p ∈ r.primeFactors, (p - 1) : ℕ) : ℝ) ^ 2 := by
    have htot_eq : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
      conv_lhs => rw [← hprod_eq]
      exact totient_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [htot_eq]
  have hmain := hmul_ineq r.primeFactors hne (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hge p hp⟩)
  rw [hprod_eq, ← htot] at hmain
  have hpos_r : (0 : ℝ) < (r : ℝ) * Real.sqrt (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hpos_tot : (0 : ℝ) < (r.totient : ℝ) ^ 2 := by
    have : 0 < r.totient := Nat.totient_pos.mpr (by omega)
    positivity
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hpos_tot (by positivity)]
  linarith only [hmain]

private lemma sum_ge7_tail_le (M : ℕ) :
    ∑ r ∈ (Finset.Icc 7 M).filter (fun r => Squarefree r ∧ ∀ p ∈ r.primeFactors, 7 ≤ p),
      (1 : ℝ) / (r.totient : ℝ) ^ 2 ≤ 128 / 1000 := by
  classical
  let P37 : ℕ := ∏ p ∈ S37, p
  let T : Finset ℕ := (Finset.Icc 7 M).filter (fun r => Squarefree r ∧ ∀ p ∈ r.primeFactors, 7 ≤ p)
  let T1 : Finset ℕ := (Finset.Icc 1 M).filter (fun r1 => Squarefree r1 ∧ ∀ p ∈ r1.primeFactors, p ∈ S37)
  let T2 : Finset ℕ := (Finset.Icc 1 M).filter (fun r2 =>
    r2 = 1 ∨ (37 ≤ r2 ∧ Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p))
  have hsum_T1 : ∑ r1 ∈ T1, (1 : ℝ) / (r1.totient : ℝ) ^ 2 ≤
      ∏ p ∈ S37, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    let f : ℕ → ℝ := fun n => if n = 0 then 0 else (1 : ℝ) / (n.totient : ℝ) ^ 2
    have hf0 : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; split_ifs <;> positivity
    have hf1 : f 1 = 1 := by simp [f]
    have hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b := by
      intro a b hcop
      by_cases ha : a = 0
      · subst ha; simp [f]
      by_cases hb : b = 0
      · subst hb; simp [f]
      have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      simp only [f, ha, hb, hab, ↓reduceIte, Nat.totient_mul hcop, Nat.cast_mul]
      ring
    have heq_f : ∑ r1 ∈ T1, (1 : ℝ) / (r1.totient : ℝ) ^ 2 = ∑ r1 ∈ T1, f r1 := by
      refine Finset.sum_congr rfl fun r1 hr1 => ?_
      have hr1_pos : r1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr1).1).1; omega
      simp [f, hr1_pos]
    have hle := sum_squarefree_primeFactors_subset_le S37_prime f hf0 hf1 hfmul (T := T1)
      (fun r1 hr1 => (Finset.mem_filter.mp hr1).2)
    rw [heq_f]
    refine hle.trans_eq ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := S37_prime p hp
    have hp_ne : p ≠ 0 := hp_prime.ne_zero
    have hp_ge1 : 1 ≤ p := hp_prime.one_lt.le
    simp only [f, hp_ne, ↓reduceIte, Nat.totient_prime hp_prime, Nat.cast_sub hp_ge1, Nat.cast_one]
  have hsum_T2 : ∑ r2 ∈ T2, (1 : ℝ) / (r2.totient : ℝ) ^ 2 ≤ 1 + 1 / 15 := by
    have hsub : T2 ⊆ insert 1 ((Finset.Icc 37 M).filter (fun r2 => Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p)) := by
      intro r2 hr2
      rcases (Finset.mem_filter.mp hr2).2 with rfl | ⟨hr37, hsq, hge⟩
      · exact Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hr37, (Finset.mem_Icc.mp (Finset.mem_filter.mp hr2).1).2⟩, hsq, hge⟩)
    have hnotmem1 : 1 ∉ (Finset.Icc 37 M).filter (fun r2 => Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    calc
      ∑ r2 ∈ T2, (1 : ℝ) / (r2.totient : ℝ) ^ 2
        ≤ ∑ r2 ∈ insert 1 ((Finset.Icc 37 M).filter (fun r2 => Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p)),
            (1 : ℝ) / (r2.totient : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 + ∑ r2 ∈ (Finset.Icc 37 M).filter (fun r2 => Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p),
            (1 : ℝ) / (r2.totient : ℝ) ^ 2 := by
          rw [Finset.sum_insert hnotmem1]; simp
      _ ≤ 1 + ∑ r2 ∈ (Finset.Icc 37 M).filter (fun r2 => Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p),
            (1 / 5 : ℝ) * (1 / ((r2 : ℝ) * Real.sqrt (r2 : ℝ))) := by
          gcongr with r2 hr2
          have hr2_mem := Finset.mem_filter.mp hr2
          have hr2_gt1 : 1 < r2 := by have := (Finset.mem_Icc.mp hr2_mem.1).1; omega
          exact r2_totient_sq_lower hr2_gt1 hr2_mem.2.1 hr2_mem.2.2
      _ ≤ 1 + ∑ r2 ∈ Finset.Icc 37 M, (1 / 5 : ℝ) * (1 / ((r2 : ℝ) * Real.sqrt (r2 : ℝ))) := by
          gcongr
          exact Finset.filter_subset _ _
      _ = 1 + (1 / 5 : ℝ) * ∑ r2 ∈ Finset.Icc 37 M, (1 : ℝ) / ((r2 : ℝ) * Real.sqrt (r2 : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 1 + (1 / 5 : ℝ) * (1 / 3) := by
          gcongr
          exact sum_Icc_37_inv_sqrt_le M
      _ = 1 + 1 / 15 := by norm_num
  have h1_T1 : 1 ∈ T1 ∨ T = ∅ := by
    by_cases hM7 : 7 ≤ M
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, by simp⟩
    · right
      ext x; simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rcases h1_T1 with h1_mem | hemp
  · have hnotmem_T : 1 ∉ T := by simp only [T, Finset.mem_filter, Finset.mem_Icc]; omega
    have hinj : (insert 1 T).image (fun r => (Nat.gcd r P37, r / Nat.gcd r P37)) ⊆ T1 ×ˢ T2 := by
      intro pair hp
      rw [Finset.mem_image] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      have hr_le : r ≤ M := by
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h1_mem).1).2
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hrT).1).2
      have hr_pos : 1 ≤ r := by
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · omega
        · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrT).1).1; omega
      have hsq_r : Squarefree r := by
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · exact squarefree_one
        · exact (Finset.mem_filter.mp hrT).2.1
      have hge7_r : ∀ p ∈ r.primeFactors, 7 ≤ p := by
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · simp
        · exact (Finset.mem_filter.mp hrT).2.2
      let r1 := Nat.gcd r P37
      let r2 := r / r1
      have hr1_dvd_r : r1 ∣ r := Nat.gcd_dvd_left r P37
      have hr1_dvd_P : r1 ∣ P37 := Nat.gcd_dvd_right r P37
      have hr1_pos : 1 ≤ r1 := Nat.pos_of_dvd_of_pos hr1_dvd_r hr_pos
      have hr2_pos : 1 ≤ r2 := Nat.div_pos (Nat.le_of_dvd hr_pos hr1_dvd_r) hr1_pos
      have hr_eq : r1 * r2 = r := Nat.mul_div_cancel' hr1_dvd_r
      have hr1_le : r1 ≤ M := (Nat.le_of_dvd hr_pos hr1_dvd_r).trans hr_le
      have hr2_le : r2 ≤ M := (Nat.div_le_self r r1).trans hr_le
      have hsq_r1 : Squarefree r1 := hsq_r.squarefree_of_dvd hr1_dvd_r
      have hsq_r2 : Squarefree r2 := hsq_r.squarefree_of_dvd ⟨r1, by rw [mul_comm, hr_eq]⟩
      have hr1_fac : ∀ p ∈ r1.primeFactors, p ∈ S37 := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ P37 := (Nat.dvd_of_mem_primeFactors hp).trans hr1_dvd_P
        dsimp [P37] at hp_dvd
        have hdvd_s : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → p ∣ ∏ q ∈ s, q → p ∈ s := by
          intro s hs hd
          induction s using Finset.induction_on with
          | empty =>
              simp only [Finset.prod_empty] at hd
              exact False.elim (hp_prime.ne_one (Nat.dvd_one.mp hd))
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha] at hd
              rcases hp_prime.dvd_mul.mp hd with hpa | hps
              · have ha_prime := hs a (Finset.mem_insert_self a s)
                have hpa_eq : p = a := (Nat.prime_dvd_prime_iff_eq hp_prime ha_prime).mp hpa
                subst hpa_eq; exact Finset.mem_insert_self p s
              · exact Finset.mem_insert_of_mem (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hps)
        exact hdvd_s S37 S37_prime hp_dvd
      have hr2_fac : ∀ p ∈ r2.primeFactors, 37 ≤ p := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_r2 : p ∣ r2 := Nat.dvd_of_mem_primeFactors hp
        have hp_dvd_r : p ∣ r := hp_dvd_r2.trans ⟨r1, by rw [mul_comm, hr_eq]⟩
        have hp_ge7 : 7 ≤ p := hge7_r p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_r, by omega⟩)
        by_contra hlt
        push Not at hlt
        have hp_S37 := prime_ge7_lt_37_mem hp_prime hp_ge7 hlt
        have hp_P37 : p ∣ P37 := by
          dsimp [P37]
          exact Finset.dvd_prod_of_mem _ hp_S37
        have hp_r1 : p ∣ r1 := Nat.dvd_gcd hp_dvd_r hp_P37
        have hp2 : p * p ∣ r := by
          rw [← hr_eq]
          exact mul_dvd_mul hp_r1 hp_dvd_r2
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq_r p hp2))
      have hr2_mem : r2 = 1 ∨ (37 ≤ r2 ∧ Squarefree r2 ∧ ∀ p ∈ r2.primeFactors, 37 ≤ p) := by
        by_cases h21 : r2 = 1
        · exact Or.inl h21
        · right
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd h21
          have hp := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
          have hp37 := hr2_fac p hp
          have hp_le_r2 : p ≤ r2 := Nat.le_of_dvd hr2_pos hp_dvd
          exact ⟨hp37.trans hp_le_r2, hsq_r2, hr2_fac⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1_pos, hr1_le⟩, hsq_r1, hr1_fac⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr2_pos, hr2_le⟩, hr2_mem⟩⟩
    have hbij_sum : ∑ r ∈ insert 1 T, (1 : ℝ) / (r.totient : ℝ) ^ 2 ≤
        (∑ r1 ∈ T1, (1 : ℝ) / (r1.totient : ℝ) ^ 2) * (∑ r2 ∈ T2, (1 : ℝ) / (r2.totient : ℝ) ^ 2) := by
      have hinj_map : ∀ a ∈ insert 1 T, ∀ b ∈ insert 1 T,
          (Nat.gcd a P37, a / Nat.gcd a P37) = (Nat.gcd b P37, b / Nat.gcd b P37) → a = b := by
        intro a _ b _ heq
        have h1 : Nat.gcd a P37 = Nat.gcd b P37 := (Prod.ext_iff.mp heq).1
        have h2 : a / Nat.gcd a P37 = b / Nat.gcd b P37 := (Prod.ext_iff.mp heq).2
        calc
          a = Nat.gcd a P37 * (a / Nat.gcd a P37) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a P37)).symm
          _ = Nat.gcd b P37 * (b / Nat.gcd b P37) := by rw [h2, h1]
          _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b P37)
      have heq_img : ∑ r ∈ insert 1 T, (1 : ℝ) / (r.totient : ℝ) ^ 2 =
          ∑ pair ∈ (insert 1 T).image (fun r => (Nat.gcd r P37, r / Nat.gcd r P37)),
            ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2) := by
        rw [Finset.sum_image hinj_map]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hsq_r : Squarefree r := by
          rcases Finset.mem_insert.mp hr with rfl | hrT
          · exact squarefree_one
          · exact (Finset.mem_filter.mp hrT).2.1
        have hr_eq : Nat.gcd r P37 * (r / Nat.gcd r P37) = r :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left r P37)
        have hcop : (Nat.gcd r P37).Coprime (r / Nat.gcd r P37) := by
          refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
          have hp2 : p * p ∣ r := by rw [← hr_eq]; exact mul_dvd_mul hd1 hd2
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq_r p hp2))
        rw [← hr_eq, Nat.totient_mul hcop, Nat.cast_mul, hr_eq]
        ring
      rw [heq_img]
      calc
        ∑ pair ∈ (insert 1 T).image (fun r => (Nat.gcd r P37, r / Nat.gcd r P37)),
            ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2)
          ≤ ∑ pair ∈ T1 ×ˢ T2,
              ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hinj (fun _ _ _ => by positivity)
        _ = (∑ r1 ∈ T1, (1 : ℝ) / (r1.totient : ℝ) ^ 2) * (∑ r2 ∈ T2, (1 : ℝ) / (r2.totient : ℝ) ^ 2) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r1 _ => by rw [Finset.mul_sum]
    have hprod_bound : (∏ p ∈ S37, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) * (1 + 1 / 15) ≤ 1 + 128 / 1000 := by
      dsimp [S37]
      norm_num
    have htot1 : 1 + ∑ r ∈ T, (1 : ℝ) / (r.totient : ℝ) ^ 2 ≤ 1 + 128 / 1000 := by
      calc
        1 + ∑ r ∈ T, (1 : ℝ) / (r.totient : ℝ) ^ 2
          = ∑ r ∈ insert 1 T, (1 : ℝ) / (r.totient : ℝ) ^ 2 := by
            rw [Finset.sum_insert hnotmem_T]; simp
        _ ≤ (∑ r1 ∈ T1, (1 : ℝ) / (r1.totient : ℝ) ^ 2) * (∑ r2 ∈ T2, (1 : ℝ) / (r2.totient : ℝ) ^ 2) :=
            hbij_sum
        _ ≤ (∏ p ∈ S37, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) * (1 + 1 / 15) :=
            mul_le_mul hsum_T1 hsum_T2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ 1 + 128 / 1000 := hprod_bound
    linarith only [htot1]
  · change ∑ r ∈ T, (1 : ℝ) / (r.totient : ℝ) ^ 2 ≤ 128 / 1000
    rw [hemp, Finset.sum_empty]
    norm_num

private noncomputable def P_m (m X : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r.Coprime m ∧ Squarefree r),
    (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2

private lemma P_m_lower {m X : ℕ} (hm : 2 ∣ m) (hX : 1 ≤ X) :
    (if 3 ∣ m then (80 / 100 : ℝ) else (51 / 100 : ℝ)) ≤ P_m m X := by
  classical
  let U : Finset ℕ := (Finset.Icc 1 X).filter (fun r => r.Coprime m ∧ Squarefree r)
  have h1_mem : 1 ∈ U := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, Nat.coprime_one_left m, squarefree_one⟩
  have hU_ne2 : ∀ r ∈ U, ¬ 2 ∣ r := by
    intro r hr h2r
    have hcop := (Finset.mem_filter.mp hr).2.1
    have h2 : 2 ∣ Nat.gcd r m := Nat.dvd_gcd h2r hm
    rw [hcop] at h2
    omega
  have hsplit_main : P_m m X =
      ∑ r ∈ U.filter (fun r => r ∈ ({1, 3, 5, 15} : Finset ℕ)),
        (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2 +
      ∑ r ∈ U.filter (fun r => r ∉ ({1, 3, 5, 15} : Finset ℕ)),
        (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2 := by
    dsimp [P_m]
    exact (Finset.sum_filter_add_sum_filter_not U (fun r => r ∈ ({1, 3, 5, 15} : Finset ℕ)) _).symm
  have hhead_bound :
      (if 3 ∣ m then (15 / 16 : ℝ) else (11 / 16 : ℝ)) ≤
        ∑ r ∈ U.filter (fun r => r ∈ ({1, 3, 5, 15} : Finset ℕ)),
          (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2 := by
    have heq_fsum : ∑ r ∈ U.filter (fun r => r ∈ ({1, 3, 5, 15} : Finset ℕ)),
          (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2 =
        (if 1 ∈ U then (1 : ℝ) else 0) +
        (if 3 ∈ U then (-1 / 4 : ℝ) else 0) +
        (if 5 ∈ U then (-1 / 16 : ℝ) else 0) +
        (if 15 ∈ U then (1 / 64 : ℝ) else 0) := by
      have heq_filter : U.filter (fun r => r ∈ ({1, 3, 5, 15} : Finset ℕ)) =
          ({1, 3, 5, 15} : Finset ℕ).filter (fun r => r ∈ U) := by
        ext r; simp only [Finset.mem_filter]; tauto
      rw [heq_filter, Finset.sum_filter]
      have hm1 : (ArithmeticFunction.moebius 1 : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2 = 1 := by norm_num
      have hm3 : (ArithmeticFunction.moebius 3 : ℝ) / ((3 : ℕ).totient : ℝ) ^ 2 = -1 / 4 := by
        have hp3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
        have ht3 : (3 : ℕ).totient = 2 := by decide
        rw [hp3, ht3]; norm_num
      have hm5 : (ArithmeticFunction.moebius 5 : ℝ) / ((5 : ℕ).totient : ℝ) ^ 2 = -1 / 16 := by
        have hp5 : ArithmeticFunction.moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
        have ht5 : (5 : ℕ).totient = 4 := by decide
        rw [hp5, ht5]; norm_num
      have hm15 : (ArithmeticFunction.moebius 15 : ℝ) / ((15 : ℕ).totient : ℝ) ^ 2 = 1 / 64 := by
        have hmul : ArithmeticFunction.moebius 15 = ArithmeticFunction.moebius 3 * ArithmeticFunction.moebius 5 :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 5)
        have hp3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
        have hp5 : ArithmeticFunction.moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
        have ht15 : (15 : ℕ).totient = 8 := by decide
        rw [hmul, hp3, hp5, ht15]; norm_num
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 5, 15} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 15} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({15} : Finset ℕ)),
        Finset.sum_singleton, hm1, hm3, hm5, hm15]
      split_ifs <;> ring
    simp only [heq_fsum, h1_mem, ↓reduceIte]
    have h15_nonneg : 0 ≤ (if 15 ∈ U then (1 / 64 : ℝ) else 0) := by split_ifs <;> norm_num
    have h5_ge : (-1 / 16 : ℝ) ≤ (if 5 ∈ U then (-1 / 16 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases h3m : 3 ∣ m
    · have h3_not : 3 ∉ U := by
        intro h3U
        have hcop := (Finset.mem_filter.mp h3U).2.1
        have h3g : 3 ∣ Nat.gcd 3 m := Nat.dvd_gcd dvd_rfl h3m
        rw [hcop] at h3g
        omega
      simp only [h3m, h3_not, ↓reduceIte]
      linarith only [h5_ge, h15_nonneg]
    · have h3_ge : (-1 / 4 : ℝ) ≤ (if 3 ∈ U then (-1 / 4 : ℝ) else 0) := by split_ifs <;> norm_num
      simp only [h3m, ↓reduceIte]
      linarith only [h3_ge, h5_ge, h15_nonneg]
  let V := U.filter (fun r => r ∉ ({1, 3, 5, 15} : Finset ℕ))
  let D35 : Finset ℕ := if 3 ∣ m then {1, 5} else {1, 3, 5, 15}
  let G7 : Finset ℕ := (Finset.Icc 7 X).filter (fun r => Squarefree r ∧ ∀ p ∈ r.primeFactors, 7 ≤ p)
  have htail_abs : ∑ r ∈ V, |((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2)| ≤
      (∑ d ∈ D35, (1 : ℝ) / (d.totient : ℝ) ^ 2) * (128 / 1000 : ℝ) := by
    have heq_abs : ∑ r ∈ V, |((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2)| =
        ∑ r ∈ V, (1 : ℝ) / (r.totient : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsq : Squarefree r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
      rw [abs_div, abs_of_nonneg (sq_nonneg (r.totient : ℝ))]
      have hmsq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      have habs1 : |(ArithmeticFunction.moebius r : ℝ)| = 1 := by
        have hsq_abs := sq_abs (ArithmeticFunction.moebius r : ℝ)
        have hnn := abs_nonneg (ArithmeticFunction.moebius r : ℝ)
        nlinarith only [hmsq, hsq_abs, hnn]
      rw [habs1]
    have hinj : V.image (fun r => (Nat.gcd r 15, r / Nat.gcd r 15)) ⊆ D35 ×ˢ G7 := by
      intro pair hp
      rw [Finset.mem_image] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      have hrU : r ∈ U := (Finset.mem_filter.mp hr).1
      have hr_not : r ∉ ({1, 3, 5, 15} : Finset ℕ) := (Finset.mem_filter.mp hr).2
      have hr_le : r ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrU).1).2
      have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrU).1).1
      have hcop_m : r.Coprime m := (Finset.mem_filter.mp hrU).2.1
      have hsq_r : Squarefree r := (Finset.mem_filter.mp hrU).2.2
      let d := Nat.gcd r 15
      let s := r / d
      have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left r 15
      have hd_dvd_15 : d ∣ 15 := Nat.gcd_dvd_right r 15
      have hs_eq : d * s = r := Nat.mul_div_cancel' hd_dvd_r
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_r hr_pos
      have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hr_pos hd_dvd_r) hd_pos
      have hsq_s : Squarefree s := hsq_r.squarefree_of_dvd ⟨d, by rw [mul_comm, hs_eq]⟩
      have hd_mem : d ∈ D35 := by
        have hd_15 : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by
          have : d ∈ (15 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd_dvd_15, by decide⟩
          have heq15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
          rw [heq15] at this
          simpa using this
        dsimp [D35]
        split_ifs with h3m
        · rcases hd_15 with h | h | h | h
          · simp [h]
          · exfalso; have h3r : 3 ∣ r := h ▸ hd_dvd_r; have h3g : 3 ∣ Nat.gcd r m := Nat.dvd_gcd h3r h3m; rw [hcop_m] at h3g; omega
          · simp [h]
          · exfalso; have h3r : 3 ∣ r := (by omega : 3 ∣ 15).trans (h ▸ hd_dvd_r); have h3g : 3 ∣ Nat.gcd r m := Nat.dvd_gcd h3r h3m; rw [hcop_m] at h3g; omega
        · rcases hd_15 with h | h | h | h <;> simp [h]
      have hs_ne1 : s ≠ 1 := by
        intro hs1
        rw [hs1, mul_one] at hs_eq
        rw [← hs_eq] at hr_not
        have hd_15 : d ∈ ({1, 3, 5, 15} : Finset ℕ) := by
          have : d ∈ (15 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd_dvd_15, by decide⟩
          have heq15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
          rwa [heq15] at this
        exact hr_not hd_15
      have hs_ge7 : ∀ p ∈ s.primeFactors, 7 ≤ p := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_s : p ∣ s := Nat.dvd_of_mem_primeFactors hp
        have hp_dvd_r : p ∣ r := hp_dvd_s.trans ⟨d, by rw [mul_comm, hs_eq]⟩
        have hnot2 : p ≠ 2 := by
          rintro rfl; exact hU_ne2 r hrU hp_dvd_r
        have hnot3 : p ≠ 3 := by
          rintro rfl
          have hp_d : 3 ∣ d := Nat.dvd_gcd hp_dvd_r (by decide : 3 ∣ 15)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq_r 3 (by rw [← hs_eq]; exact mul_dvd_mul hp_d hp_dvd_s)))
        have hnot5 : p ≠ 5 := by
          rintro rfl
          have hp_d : 5 ∣ d := Nat.dvd_gcd hp_dvd_r (by decide : 5 ∣ 15)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq_r 5 (by rw [← hs_eq]; exact mul_dvd_mul hp_d hp_dvd_s)))
        have hnot4 : p ≠ 4 := fun h => by subst h; revert hp_prime; decide
        have hnot6 : p ≠ 6 := fun h => by subst h; revert hp_prime; decide
        have hp2 := hp_prime.two_le
        omega
      have hs_ge7_num : 7 ≤ s := by
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hs_ne1
        have hp := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
        exact (hs_ge7 p hp).trans (Nat.le_of_dvd hs_pos hp_dvd)
      have hs_le : s ≤ X := (Nat.div_le_self r d).trans hr_le
      exact Finset.mem_product.mpr ⟨hd_mem, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hs_ge7_num, hs_le⟩, hsq_s, hs_ge7⟩⟩
    have hinj_map : ∀ a ∈ V, ∀ b ∈ V,
        (Nat.gcd a 15, a / Nat.gcd a 15) = (Nat.gcd b 15, b / Nat.gcd b 15) → a = b := by
      intro a _ b _ heq
      have h1 : Nat.gcd a 15 = Nat.gcd b 15 := (Prod.ext_iff.mp heq).1
      have h2 : a / Nat.gcd a 15 = b / Nat.gcd b 15 := (Prod.ext_iff.mp heq).2
      calc
        a = Nat.gcd a 15 * (a / Nat.gcd a 15) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a 15)).symm
        _ = Nat.gcd b 15 * (b / Nat.gcd b 15) := by rw [h2, h1]
        _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b 15)
    rw [heq_abs]
    have hsplit_V : ∑ r ∈ V, (1 : ℝ) / (r.totient : ℝ) ^ 2 =
        ∑ pair ∈ V.image (fun r => (Nat.gcd r 15, r / Nat.gcd r 15)),
          ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2) := by
      rw [Finset.sum_image hinj_map]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsq_r : Squarefree r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
      have hr_eq : Nat.gcd r 15 * (r / Nat.gcd r 15) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r 15)
      have hcop : (Nat.gcd r 15).Coprime (r / Nat.gcd r 15) := by
        refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
        have hp2 : p * p ∣ r := by rw [← hr_eq]; exact mul_dvd_mul hd1 hd2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq_r p hp2))
      rw [← hr_eq, Nat.totient_mul hcop, Nat.cast_mul, hr_eq]
      ring
    rw [hsplit_V]
    calc
      ∑ pair ∈ V.image (fun r => (Nat.gcd r 15, r / Nat.gcd r 15)),
          ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2)
        ≤ ∑ pair ∈ D35 ×ˢ G7,
            ((1 : ℝ) / (pair.1.totient : ℝ) ^ 2) * ((1 : ℝ) / (pair.2.totient : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hinj (fun _ _ _ => by positivity)
      _ = (∑ d ∈ D35, (1 : ℝ) / (d.totient : ℝ) ^ 2) * (∑ s ∈ G7, (1 : ℝ) / (s.totient : ℝ) ^ 2) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ ≤ (∑ d ∈ D35, (1 : ℝ) / (d.totient : ℝ) ^ 2) * (128 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_ge7_tail_le X) (Finset.sum_nonneg fun _ _ => by positivity)
  have htail_lower : -∑ r ∈ V, |((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2)| ≤
      ∑ r ∈ V, (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun r _ => neg_abs_le _
  have ht1 : (3 : ℕ).totient = 2 := by decide
  have ht5 : (5 : ℕ).totient = 4 := by decide
  have ht15 : (15 : ℕ).totient = 8 := by decide
  rw [hsplit_main]
  by_cases h3m : 3 ∣ m
  · have hD35 : ∑ d ∈ D35, (1 : ℝ) / (d.totient : ℝ) ^ 2 = 17 / 16 := by
      dsimp [D35]
      simp only [h3m, ↓reduceIte, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]
      rw [Nat.totient_one, ht5]
      norm_num
    rw [hD35] at htail_abs
    simp only [h3m, ↓reduceIte] at hhead_bound ⊢
    linarith only [hhead_bound, htail_abs, htail_lower]
  · have hD35 : ∑ d ∈ D35, (1 : ℝ) / (d.totient : ℝ) ^ 2 = 85 / 64 := by
      dsimp [D35]
      simp only [h3m, ↓reduceIte]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 5, 15} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 15} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({15} : Finset ℕ)),
        Finset.sum_singleton, Nat.totient_one, ht1, ht5, ht15]
      norm_num
    rw [hD35] at htail_abs
    simp only [h3m, ↓reduceIte] at hhead_bound ⊢
    linarith only [hhead_bound, htail_abs, htail_lower]

private noncomputable def ratioG (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2

private lemma ratioG_one : ratioG 1 = 1 := by
  simp [ratioG]

private lemma ratioG_nonneg (n : ℕ) : 0 ≤ ratioG n := by
  dsimp [ratioG]
  refine Finset.prod_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hnum : 0 ≤ 2 * (p : ℝ) - 1 := by linarith only [hp2]
  positivity

private lemma ratioG_mul {a b : ℕ} (hcop : a.Coprime b) :
    ratioG (a * b) = ratioG a * ratioG b := by
  dsimp [ratioG]
  rw [hcop.primeFactors_mul]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp := Nat.prime_of_mem_primeFactors hpa
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hcop] at hdvd
  exact hp.ne_one (Nat.isUnit_iff.mp (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_one hdvd)))

private lemma primeFactors_prime {p : ℕ} (hp : Nat.Prime p) : p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton, ne_eq, hp.ne_zero, not_false_eq_true, and_true]
  exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd, fun h => by subst h; exact ⟨hp, dvd_rfl⟩⟩

private lemma ratio_sq_eq_sum_powerset {r : ℕ} (_hr_pos : 0 < r) (hsq : Squarefree r) :
    ((r : ℝ) / (r.totient : ℝ)) ^ 2 = ∑ s ∈ r.primeFactors.powerset, ratioG (∏ p ∈ s, p) := by
  have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  have htot : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
    have htot_eq : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
      conv_lhs => rw [← hprod]
      exact totient_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [htot_eq]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hrR : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  have hfac : ((r : ℝ) / (r.totient : ℝ)) ^ 2 =
      ∏ p ∈ r.primeFactors, (1 + ratioG p) := by
    rw [hrR, htot, ← Finset.prod_div_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpf := primeFactors_prime hp_prime
    have hrG : ratioG p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
      dsimp [ratioG]; rw [hpf, Finset.prod_singleton]
    rw [hrG]
    have hnz : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
    field_simp
    ring
  rw [hfac]
  exact (sum_powerset_prod_eq (fun p hp => Nat.prime_of_mem_primeFactors hp) ratioG ratioG_one
    (fun _ _ h => ratioG_mul h)).symm

private lemma r2_ratioG_div_upper {d : ℕ} (hd1 : 1 < d) (hsq : Squarefree d)
    (hge : ∀ p ∈ d.primeFactors, 37 ≤ p) :
    ratioG d / (d : ℝ) ≤ (1 / 2 : ℝ) * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
  have hprod_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  have hne : d.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.prod_empty] at hprod_eq
    omega
  have hstep : ∀ p : ℕ, 37 ≤ p →
      (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤ (1 / 2 : ℝ) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    intro p hp
    have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hpR]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hpR]
    have hnum_pos : 0 ≤ 2 * (p : ℝ) - 1 := by linarith only [hpR]
    have hden_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by positivity
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hden_pos (by positivity)]
    have h2 := tail_prime_ineq_B hp
    nlinarith only [h2, hp_pos]
  have hmul_ineq : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, Nat.Prime p ∧ 37 ≤ p) →
      ∏ p ∈ s, ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) ≤
        (1 / 2 : ℝ) * (1 / (((∏ p ∈ s, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ))) := by
    intro s hs hps
    induction hs using Finset.Nonempty.cons_induction with
    | singleton p =>
        simp only [Finset.prod_singleton]
        exact hstep p (hps p (Finset.mem_singleton_self p)).2
    | cons p s hps_mem hs_ne ih =>
        have hp := hps p (Finset.mem_cons_self p s)
        have hps' : ∀ q ∈ s, Nat.Prime q ∧ 37 ≤ q := fun q hq => hps q (Finset.mem_cons_of_mem hq)
        have ih' := ih hps'
        have hp_le := hstep p hp.2
        have hp_le1 : (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤
            1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have : 0 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
          linarith only [hp_le, this]
        rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
        have hnonneg : 0 ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
          have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
          have : 0 ≤ 2 * (p : ℝ) - 1 := by linarith only [hpR]
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hpR]
          positivity
        have heq_rhs : (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
            ((1 / 2 : ℝ) * (1 / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.sqrt ((∏ q ∈ s, q : ℕ) : ℝ)))) =
            (1 / 2 : ℝ) * (1 / (((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)) *
              (Real.sqrt (p : ℝ) * Real.sqrt ((∏ q ∈ s, q : ℕ) : ℝ)))) := by ring
        calc
          ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) *
              ∏ q ∈ s, ((2 * (q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) - 1) ^ 2))
            ≤ (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
                ((1 / 2 : ℝ) * (1 / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.sqrt ((∏ q ∈ s, q : ℕ) : ℝ)))) :=
              mul_le_mul hp_le1 ih' (Finset.prod_nonneg fun q hq => by
                have hqR : (37 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hps' q hq).2
                have : 0 ≤ 2 * (q : ℝ) - 1 := by linarith only [hqR]
                have : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
                positivity) (by positivity)
          _ = _ := heq_rhs
  have heq_div : ratioG d / (d : ℝ) =
      ∏ p ∈ d.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← hprod_eq]
      push_cast; rfl
    dsimp [ratioG]
    rw [hd_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge p hp
    have hpnz : (p : ℝ) ≠ 0 := by linarith only [hpR]
    have hp1nz : (p : ℝ) - 1 ≠ 0 := by linarith only [hpR]
    field_simp
  rw [heq_div]
  have hmain := hmul_ineq d.primeFactors hne (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hge p hp⟩)
  rwa [hprod_eq] at hmain

private lemma sum_odd_sqf_ratio_le (X : ℕ) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => Odd r ∧ Squarefree r), ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤
      (205 / 100 : ℝ) * (X : ℝ) := by
  classical
  let T_odd := (Finset.Icc 1 X).filter (fun r => Odd r ∧ Squarefree r)
  have hsum_eq : ∑ r ∈ T_odd, ((r : ℝ) / (r.totient : ℝ)) ^ 2 =
      ∑ r ∈ T_odd, ∑ d ∈ T_odd.filter (fun d => d ∣ r), ratioG d := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_mem := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_mem.1).1
    have hr_odd : Odd r := hr_mem.2.1
    have hr_sq : Squarefree r := hr_mem.2.2
    rw [ratio_sq_eq_sum_powerset hr_pos hr_sq]
    have hinj : ∀ s1 ∈ r.primeFactors.powerset, ∀ s2 ∈ r.primeFactors.powerset,
        (∏ p ∈ s1, p) = (∏ p ∈ s2, p) → s1 = s2 := by
      intro s1 hs1 s2 hs2 heq
      have h1 : ∀ p ∈ s1, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs1 hp)
      have h2 : ∀ p ∈ s2, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs2 hp)
      rw [← Nat.primeFactors_prod h1, ← Nat.primeFactors_prod h2, heq]
    have himg : r.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) = T_odd.filter (fun d => d ∣ r) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_Icc, T_odd]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hprimes : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
        have hd_pos : 1 ≤ ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hprimes p hp).pos
        have hd_dvd : (∏ p ∈ s, p) ∣ r := by
          rw [← Nat.prod_primeFactors_of_squarefree hr_sq]
          exact Finset.prod_dvd_prod_of_subset s r.primeFactors id hs
        have hd_le : ∏ p ∈ s, p ≤ X :=
          (Nat.le_of_dvd hr_pos hd_dvd).trans (Finset.mem_Icc.mp hr_mem.1).2
        have hd_odd : Odd (∏ p ∈ s, p) := by
          rw [Nat.odd_iff]
          by_contra h
          have h2d : 2 ∣ ∏ p ∈ s, p := by omega
          have h2r : 2 ∣ r := h2d.trans hd_dvd
          rw [Nat.odd_iff] at hr_odd
          omega
        have hd_sq : Squarefree (∏ p ∈ s, p) := hr_sq.squarefree_of_dvd hd_dvd
        exact ⟨⟨⟨hd_pos, hd_le⟩, hd_odd, hd_sq⟩, hd_dvd⟩
      · rintro ⟨⟨⟨_, _⟩, _, hd_sq⟩, hd_dvd⟩
        refine ⟨d.primeFactors, fun p hp => ?_, Nat.prod_primeFactors_of_squarefree hd_sq⟩
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd, hr_pos.ne'⟩
    rw [← himg, Finset.sum_image hinj]
  have hswap : ∑ r ∈ T_odd, ∑ d ∈ T_odd.filter (fun d => d ∣ r), ratioG d =
      ∑ d ∈ T_odd, ratioG d * ((T_odd.filter (fun r => d ∣ r)).card : ℝ) := by
    have heq_ite : ∀ r ∈ T_odd, ∑ d ∈ T_odd.filter (fun d => d ∣ r), ratioG d =
        ∑ d ∈ T_odd, if d ∣ r then ratioG d else 0 :=
      fun r _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl heq_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_le : ∀ d ∈ T_odd, ((T_odd.filter (fun r => d ∣ r)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have himg : (T_odd.filter (fun r => d ∣ r)).image (fun r => r / d) ⊆ Finset.Icc 1 (X / d) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨r, hr, rfl⟩ := hk
      have hr1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have hdvd : d ∣ r := (Finset.mem_filter.mp hr).2
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1.1 hdvd) hd_pos, Nat.div_le_div_right hr1.2⟩
    have hinj : ∀ r1 ∈ T_odd.filter (fun r => d ∣ r), ∀ r2 ∈ T_odd.filter (fun r => d ∣ r),
        r1 / d = r2 / d → r1 = r2 := by
      intro r1 hr1 r2 hr2 heq
      have h1 : d ∣ r1 := (Finset.mem_filter.mp hr1).2
      have h2 : d ∣ r2 := (Finset.mem_filter.mp hr2).2
      calc
        r1 = d * (r1 / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (r2 / d) := by rw [heq]
        _ = r2 := Nat.mul_div_cancel' h2
    have hcard_nat : (T_odd.filter (fun r => d ∣ r)).card ≤ X / d := by
      calc
        (T_odd.filter (fun r => d ∣ r)).card
          = ((T_odd.filter (fun r => d ∣ r)).image (fun r => r / d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_le_card himg
        _ = X / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h1 : ((T_odd.filter (fun r => d ∣ r)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    exact h1.trans (Nat.cast_div_le)
  have hbound_div : ∑ d ∈ T_odd, ratioG d * ((T_odd.filter (fun r => d ∣ r)).card : ℝ) ≤
      (∑ d ∈ T_odd, ratioG d / (d : ℝ)) * (X : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hmul := mul_le_mul_of_nonneg_left (hcard_le d hd) (ratioG_nonneg d)
    linarith only [hmul, show ratioG d * ((X : ℝ) / (d : ℝ)) = (ratioG d / (d : ℝ)) * (X : ℝ) by ring]
  let Podd := ∏ p ∈ Sodd37, p
  let D1 := (Finset.Icc 1 X).filter (fun d1 => Squarefree d1 ∧ ∀ p ∈ d1.primeFactors, p ∈ Sodd37)
  let D2 := (Finset.Icc 1 X).filter (fun d2 =>
    d2 = 1 ∨ (37 ≤ d2 ∧ Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p))
  have hsum_D1 : ∑ d1 ∈ D1, ratioG d1 / (d1 : ℝ) ≤
      ∏ p ∈ Sodd37, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
    let f : ℕ → ℝ := fun n => if n = 0 then 0 else ratioG n / (n : ℝ)
    have hf0 : ∀ n, 0 ≤ f n := fun n => by
      dsimp [f]; split_ifs
      · exact le_rfl
      · exact div_nonneg (ratioG_nonneg n) (Nat.cast_nonneg n)
    have hf1 : f 1 = 1 := by simp [f, ratioG_one]
    have hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b := by
      intro a b hcop
      by_cases ha : a = 0
      · subst ha; simp [f]
      by_cases hb : b = 0
      · subst hb; simp [f]
      have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      simp only [f, ha, hb, hab, ↓reduceIte, ratioG_mul hcop, Nat.cast_mul]
      ring
    have heq_f : ∑ d1 ∈ D1, ratioG d1 / (d1 : ℝ) = ∑ d1 ∈ D1, f d1 := by
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      have hd1_pos : d1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1; omega
      simp [f, hd1_pos]
    have hle := sum_squarefree_primeFactors_subset_le Sodd37_prime f hf0 hf1 hfmul (T := D1)
      (fun d1 hd1 => (Finset.mem_filter.mp hd1).2)
    rw [heq_f]
    refine hle.trans_eq ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Sodd37_prime p hp
    have hpf := primeFactors_prime hp_prime
    have hrG : ratioG p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
      dsimp [ratioG]; rw [hpf, Finset.prod_singleton]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith only [h2p]
    simp only [f, hp_prime.ne_zero, ↓reduceIte, hrG]
    field_simp
  have hsum_D2 : ∑ d2 ∈ D2, ratioG d2 / (d2 : ℝ) ≤ 1 + 1 / 6 := by
    by_cases hX1 : 1 ≤ X
    · have hsub : D2 ⊆ insert 1 ((Finset.Icc 37 X).filter (fun d2 => Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p)) := by
        intro d2 hd2
        rcases (Finset.mem_filter.mp hd2).2 with rfl | ⟨h37, hsq, hge⟩
        · exact Finset.mem_insert_self 1 _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨h37, (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).2⟩, hsq, hge⟩)
      have hnot1 : 1 ∉ (Finset.Icc 37 X).filter (fun d2 => Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc
        ∑ d2 ∈ D2, ratioG d2 / (d2 : ℝ)
          ≤ ∑ d2 ∈ insert 1 ((Finset.Icc 37 X).filter (fun d2 => Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p)),
              ratioG d2 / (d2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d2 _ _ => div_nonneg (ratioG_nonneg d2) (Nat.cast_nonneg d2))
        _ = 1 + ∑ d2 ∈ (Finset.Icc 37 X).filter (fun d2 => Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p),
              ratioG d2 / (d2 : ℝ) := by
            rw [Finset.sum_insert hnot1, ratioG_one]; simp
        _ ≤ 1 + ∑ d2 ∈ (Finset.Icc 37 X).filter (fun d2 => Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p),
              (1 / 2 : ℝ) * (1 / ((d2 : ℝ) * Real.sqrt (d2 : ℝ))) := by
            gcongr with d2 hd2
            have hd2_mem := Finset.mem_filter.mp hd2
            have hd2_gt1 : 1 < d2 := by have := (Finset.mem_Icc.mp hd2_mem.1).1; omega
            exact r2_ratioG_div_upper hd2_gt1 hd2_mem.2.1 hd2_mem.2.2
        _ ≤ 1 + ∑ d2 ∈ Finset.Icc 37 X, (1 / 2 : ℝ) * (1 / ((d2 : ℝ) * Real.sqrt (d2 : ℝ))) := by
            gcongr; exact Finset.filter_subset _ _
        _ = 1 + (1 / 2 : ℝ) * ∑ d2 ∈ Finset.Icc 37 X, (1 : ℝ) / ((d2 : ℝ) * Real.sqrt (d2 : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ 1 + (1 / 2 : ℝ) * (1 / 3) := by gcongr; exact sum_Icc_37_inv_sqrt_le X
        _ = 1 + 1 / 6 := by norm_num
    · have hD2_emp : D2 = ∅ := by
        ext x; simp only [D2, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hD2_emp, Finset.sum_empty]
      norm_num
  have hsplit_Todd : ∑ d ∈ T_odd, ratioG d / (d : ℝ) ≤
      (∑ d1 ∈ D1, ratioG d1 / (d1 : ℝ)) * (∑ d2 ∈ D2, ratioG d2 / (d2 : ℝ)) := by
    have hinj_sub : T_odd.image (fun d => (Nat.gcd d Podd, d / Nat.gcd d Podd)) ⊆ D1 ×ˢ D2 := by
      intro pair hp
      rw [Finset.mem_image] at hp
      obtain ⟨d, hd, rfl⟩ := hp
      have hd_mem := Finset.mem_filter.mp hd
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
      have hd_le : d ≤ X := (Finset.mem_Icc.mp hd_mem.1).2
      have hd_odd : Odd d := hd_mem.2.1
      have hd_sq : Squarefree d := hd_mem.2.2
      let d1 := Nat.gcd d Podd
      let d2 := d / d1
      have hd1_dvd_d : d1 ∣ d := Nat.gcd_dvd_left d Podd
      have hd1_dvd_P : d1 ∣ Podd := Nat.gcd_dvd_right d Podd
      have hd_eq : d1 * d2 = d := Nat.mul_div_cancel' hd1_dvd_d
      have hd1_pos : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hd1_dvd_d hd_pos
      have hd2_pos : 1 ≤ d2 := Nat.div_pos (Nat.le_of_dvd hd_pos hd1_dvd_d) hd1_pos
      have hsq_d1 : Squarefree d1 := hd_sq.squarefree_of_dvd hd1_dvd_d
      have hsq_d2 : Squarefree d2 := hd_sq.squarefree_of_dvd ⟨d1, by rw [mul_comm, hd_eq]⟩
      have hd1_fac : ∀ p ∈ d1.primeFactors, p ∈ Sodd37 := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ Podd := (Nat.dvd_of_mem_primeFactors hp).trans hd1_dvd_P
        dsimp [Podd] at hp_dvd
        have hdvd_s : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → p ∣ ∏ q ∈ s, q → p ∈ s := by
          intro s hs hd
          induction s using Finset.induction_on with
          | empty =>
              simp only [Finset.prod_empty] at hd
              exact False.elim (hp_prime.ne_one (Nat.dvd_one.mp hd))
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha] at hd
              rcases hp_prime.dvd_mul.mp hd with hpa | hps
              · have ha_prime := hs a (Finset.mem_insert_self a s)
                have hpa_eq : p = a := (Nat.prime_dvd_prime_iff_eq hp_prime ha_prime).mp hpa
                subst hpa_eq; exact Finset.mem_insert_self p s
              · exact Finset.mem_insert_of_mem (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hps)
        exact hdvd_s Sodd37 Sodd37_prime hp_dvd
      have hd2_fac : ∀ p ∈ d2.primeFactors, 37 ≤ p := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_d2 : p ∣ d2 := Nat.dvd_of_mem_primeFactors hp
        have hp_dvd_d : p ∣ d := hp_dvd_d2.trans ⟨d1, by rw [mul_comm, hd_eq]⟩
        have hnot2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hp_dvd_d)) hd_odd
        by_contra hlt
        push Not at hlt
        have hp_S := prime_odd_lt_37_mem hp_prime hnot2 hlt
        have hp_P : p ∣ Podd := by dsimp [Podd]; exact Finset.dvd_prod_of_mem _ hp_S
        have hp_d1 : p ∣ d1 := Nat.dvd_gcd hp_dvd_d hp_P
        have hp2 : p * p ∣ d := by rw [← hd_eq]; exact mul_dvd_mul hp_d1 hp_dvd_d2
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hd_sq p hp2))
      have hd2_mem : d2 = 1 ∨ (37 ≤ d2 ∧ Squarefree d2 ∧ ∀ p ∈ d2.primeFactors, 37 ≤ p) := by
        by_cases h21 : d2 = 1
        · exact Or.inl h21
        · right
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd h21
          have hp := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
          exact ⟨(hd2_fac p hp).trans (Nat.le_of_dvd hd2_pos hp_dvd), hsq_d2, hd2_fac⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, (Nat.le_of_dvd hd_pos hd1_dvd_d).trans hd_le⟩, hsq_d1, hd1_fac⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2_pos, (Nat.div_le_self d d1).trans hd_le⟩, hd2_mem⟩⟩
    have hinj_map : ∀ a ∈ T_odd, ∀ b ∈ T_odd,
        (Nat.gcd a Podd, a / Nat.gcd a Podd) = (Nat.gcd b Podd, b / Nat.gcd b Podd) → a = b := by
      intro a _ b _ heq
      have h1 : Nat.gcd a Podd = Nat.gcd b Podd := (Prod.ext_iff.mp heq).1
      have h2 : a / Nat.gcd a Podd = b / Nat.gcd b Podd := (Prod.ext_iff.mp heq).2
      calc
        a = Nat.gcd a Podd * (a / Nat.gcd a Podd) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a Podd)).symm
        _ = Nat.gcd b Podd * (b / Nat.gcd b Podd) := by rw [h2, h1]
        _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b Podd)
    have heq_img : ∑ d ∈ T_odd, ratioG d / (d : ℝ) =
        ∑ pair ∈ T_odd.image (fun d => (Nat.gcd d Podd, d / Nat.gcd d Podd)),
          (ratioG pair.1 / (pair.1 : ℝ)) * (ratioG pair.2 / (pair.2 : ℝ)) := by
      rw [Finset.sum_image hinj_map]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hsq_d : Squarefree d := (Finset.mem_filter.mp hd).2.2
      have hd_eq : Nat.gcd d Podd * (d / Nat.gcd d Podd) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Podd)
      have hcop : (Nat.gcd d Podd).Coprime (d / Nat.gcd d Podd) := by
        refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
        have hp2 : p * p ∣ d := by rw [← hd_eq]; exact mul_dvd_mul hd1 hd2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq_d p hp2))
      conv_lhs => rw [← hd_eq, ratioG_mul hcop, Nat.cast_mul]
      ring
    rw [heq_img]
    calc
      ∑ pair ∈ T_odd.image (fun d => (Nat.gcd d Podd, d / Nat.gcd d Podd)),
          (ratioG pair.1 / (pair.1 : ℝ)) * (ratioG pair.2 / (pair.2 : ℝ))
        ≤ ∑ pair ∈ D1 ×ˢ D2,
            (ratioG pair.1 / (pair.1 : ℝ)) * (ratioG pair.2 / (pair.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hinj_sub (fun _ _ _ =>
            mul_nonneg (div_nonneg (ratioG_nonneg _) (Nat.cast_nonneg _))
              (div_nonneg (ratioG_nonneg _) (Nat.cast_nonneg _)))
      _ = (∑ d1 ∈ D1, ratioG d1 / (d1 : ℝ)) * (∑ d2 ∈ D2, ratioG d2 / (d2 : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => by rw [Finset.mul_sum]
  have hprod_bound : (∏ p ∈ Sodd37, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) * (1 + 1 / 6) ≤
      (205 / 100 : ℝ) := by
    dsimp [Sodd37]
    norm_num
  have htot_div : ∑ d ∈ T_odd, ratioG d / (d : ℝ) ≤ (205 / 100 : ℝ) := by
    have hprod_nn : 0 ≤ ∏ p ∈ Sodd37, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Sodd37_prime p hp).two_le
      have : 0 ≤ 2 * (p : ℝ) - 1 := by linarith only [hp2]
      positivity
    calc
      ∑ d ∈ T_odd, ratioG d / (d : ℝ)
        ≤ (∑ d1 ∈ D1, ratioG d1 / (d1 : ℝ)) * (∑ d2 ∈ D2, ratioG d2 / (d2 : ℝ)) := hsplit_Todd
      _ ≤ (∏ p ∈ Sodd37, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) * (1 + 1 / 6) :=
          mul_le_mul hsum_D1 hsum_D2
            (Finset.sum_nonneg fun d2 _ => div_nonneg (ratioG_nonneg d2) (Nat.cast_nonneg d2))
            hprod_nn
      _ ≤ (205 / 100 : ℝ) := hprod_bound
  calc
    ∑ r ∈ T_odd, ((r : ℝ) / (r.totient : ℝ)) ^ 2
      = ∑ r ∈ T_odd, ∑ d ∈ T_odd.filter (fun d => d ∣ r), ratioG d := hsum_eq
    _ = ∑ d ∈ T_odd, ratioG d * ((T_odd.filter (fun r => d ∣ r)).card : ℝ) := hswap
    _ ≤ (∑ d ∈ T_odd, ratioG d / (d : ℝ)) * (X : ℝ) := hbound_div
    _ ≤ (205 / 100 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right htot_div (Nat.cast_nonneg X)

private lemma sum_coprime_ratio_le {m X : ℕ} (hm : 2 ∣ m) (_hX : 1 ≤ X) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r.Coprime m ∧ Squarefree r),
      ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ (205 / 100 : ℝ) * (X : ℝ) := by
  classical
  have hsub : (Finset.Icc 1 X).filter (fun r => r.Coprime m ∧ Squarefree r) ⊆
      (Finset.Icc 1 X).filter (fun r => Odd r ∧ Squarefree r) := by
    intro r hr
    have hrm := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hrm.1, ?_, hrm.2.2⟩
    rw [Nat.odd_iff]
    by_contra hev
    have h2r : 2 ∣ r := by omega
    have h2g : 2 ∣ Nat.gcd r m := Nat.dvd_gcd h2r hm
    rw [hrm.2.1] at h2g
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_odd_sqf_ratio_le X)

private lemma coprime_factor_sum_eq {Q m : ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, f (q.gcd m) (q / q.gcd m)) =
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => d ∣ m ∧ Squarefree d),
        ∑ r ∈ (Finset.Icc 1 (Q / d)).filter (fun r => r.Coprime m ∧ Squarefree r), f d r := by
  classical
  let RHS_set := ((Finset.Icc 1 Q).filter (fun d => d ∣ m ∧ Squarefree d)).sigma
    (fun d => (Finset.Icc 1 (Q / d)).filter (fun r => r.Coprime m ∧ Squarefree r))
  have heq_sigma : (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => d ∣ m ∧ Squarefree d),
      ∑ r ∈ (Finset.Icc 1 (Q / d)).filter (fun r => r.Coprime m ∧ Squarefree r), f d r) =
      ∑ x ∈ RHS_set, f x.1 x.2 := by
    dsimp [RHS_set]
    rw [Finset.sum_sigma']
  rw [heq_sigma]
  refine Finset.sum_bij (fun q _ => ⟨q.gcd m, q / q.gcd m⟩) ?_ ?_ ?_ ?_
  · intro q hq
    have hq_mem := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq_mem.1).2
    have hsq : Squarefree q := hq_mem.2
    let d := q.gcd m
    let r := q / d
    have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q m
    have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right q m
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q hq1
    have hdQ : d ≤ Q := (Nat.le_of_dvd hq1 hd_dvd_q).trans hqQ
    have hsq_d : Squarefree d := hsq.squarefree_of_dvd hd_dvd_q
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd_q) hd1
    have hrQ : r ≤ Q / d := Nat.div_le_div_right hqQ
    have hr_eq : d * r = q := Nat.mul_div_cancel' hd_dvd_q
    have hsq_r : Squarefree r := hsq.squarefree_of_dvd ⟨d, by rw [mul_comm, hr_eq]⟩
    have hr_cop : r.Coprime m := by
      refine Nat.coprime_of_dvd fun p hp hpr hpm => ?_
      have hpq : p ∣ q := hpr.trans ⟨d, by rw [mul_comm, hr_eq]⟩
      have hpd : p ∣ d := Nat.dvd_gcd hpq hpm
      have hp2 : p * p ∣ q := by rw [← hr_eq]; exact mul_dvd_mul hpd hpr
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdQ⟩, hd_dvd_m, hsq_d⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrQ⟩, hr_cop, hsq_r⟩⟩
  · intro q1 _ q2 _ heq
    have h1 : q1.gcd m = q2.gcd m := congrArg Sigma.fst heq
    have h2 : q1 / q1.gcd m = q2 / q2.gcd m := by
      have hsig := Sigma.ext_iff.mp heq
      exact eq_of_heq (by simpa [h1] using hsig.2)
    calc
      q1 = q1.gcd m * (q1 / q1.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q1 m)).symm
      _ = q2.gcd m * (q2 / q2.gcd m) := by rw [h2, h1]
      _ = q2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q2 m)
  · rintro ⟨d, r⟩ hx
    rw [Finset.mem_sigma] at hx
    have hd_mem := Finset.mem_filter.mp hx.1
    have hr_mem := Finset.mem_filter.mp hx.2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
    have hd_m : d ∣ m := hd_mem.2.1
    have hsq_d : Squarefree d := hd_mem.2.2
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem.1).1
    have hrQ : r ≤ Q / d := (Finset.mem_Icc.mp hr_mem.1).2
    have hr_m : r.Coprime m := hr_mem.2.1
    have hsq_r : Squarefree r := hr_mem.2.2
    have hcop_dr : d.Coprime r := (hr_m.symm).coprime_dvd_left hd_m
    have hsq_dr : Squarefree (d * r) := (Nat.squarefree_mul hcop_dr).mpr ⟨hsq_d, hsq_r⟩
    have hdr_le : d * r ≤ Q := (Nat.mul_le_mul_left d hrQ).trans (Nat.mul_div_le Q d)
    have hdr_ge1 : 1 ≤ d * r := Nat.mul_pos hd1 hr1
    refine ⟨d * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdr_ge1, hdr_le⟩, hsq_dr⟩, ?_⟩
    have hgcd : (d * r).gcd m = d := by
      have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hd_m).symm
      conv_lhs => rw [hm_eq]
      rw [Nat.gcd_mul_left]
      have hcop_rmd : r.Coprime (m / d) := hr_m.coprime_dvd_right (Nat.div_dvd_of_dvd hd_m)
      rw [hcop_rmd, mul_one]
    have hdiv : (d * r) / (d * r).gcd m = r := by
      rw [hgcd, Nat.mul_div_cancel_left r hd1]
    exact Sigma.ext hgcd (heq_of_eq hdiv)
  · intro q _; rfl

private lemma D30_sum_eq {m : ℕ} (hm : 2 ∣ m) :
    ∑ d ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ).filter (fun d => d ∣ m),
      (1 : ℝ) / (d.totient : ℝ) =
      if 3 ∣ m then (if 5 ∣ m then (15 / 4 : ℝ) else 3)
      else (if 5 ∣ m then (5 / 2 : ℝ) else 2) := by
  have ht2 : (2 : ℕ).totient = 1 := by decide
  have ht3 : (3 : ℕ).totient = 2 := by decide
  have ht5 : (5 : ℕ).totient = 4 := by decide
  have ht6 : (6 : ℕ).totient = 2 := by decide
  have ht10 : (10 : ℕ).totient = 4 := by decide
  have ht15 : (15 : ℕ).totient = 8 := by decide
  have ht30 : (30 : ℕ).totient = 8 := by decide
  rw [Finset.sum_filter]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (10 : ℕ) ∉ ({15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (15 : ℕ) ∉ ({30} : Finset ℕ)),
    Finset.sum_singleton, Nat.totient_one, ht2, ht3, ht5, ht6, ht10, ht15, ht30,
    one_dvd, hm, ↓reduceIte]
  have h6 : 6 ∣ m ↔ 3 ∣ m := ⟨fun h => (by decide : 3 ∣ 6).trans h,
    fun h => (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hm h⟩
  have h10 : 10 ∣ m ↔ 5 ∣ m := ⟨fun h => (by decide : 5 ∣ 10).trans h,
    fun h => (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hm h⟩
  have h15 : 15 ∣ m ↔ 3 ∣ m ∧ 5 ∣ m := ⟨fun h => ⟨(by decide : 3 ∣ 15).trans h, (by decide : 5 ∣ 15).trans h⟩,
    fun ⟨ha, hb⟩ => (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd ha hb⟩
  have h30 : 30 ∣ m ↔ 3 ∣ m ∧ 5 ∣ m := ⟨fun h => h15.mp ((by decide : 15 ∣ 30).trans h),
    fun ⟨ha, hb⟩ => (by decide : Nat.Coprime 2 15).mul_dvd_of_dvd_of_dvd hm (h15.mpr ⟨ha, hb⟩)⟩
  by_cases h3m : 3 ∣ m <;> by_cases h5m : 5 ∣ m <;>
    simp [h3m, h5m, h6, h10, h15, h30] <;> norm_num

private lemma model_lower_bound :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → Even n →
      ((I_fin n).card : ℝ) * ∑ j ∈ Finset.range 3, L_factor (n + 2 * j - 2) ≤
        2 * (∑ q ∈ Finset.Icc 1 (Q_val n),
          ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ∑ j ∈ Finset.range 3, ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2)).re := by
  have hev_pow : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ (4 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X_pow, hX_pow⟩ := Filter.eventually_atTop.mp hev_pow
  obtain ⟨N0, hN0_eq⟩ : ∃ x : ℕ, x = max (Nat.ceil (Real.exp 500) + 10000) (Nat.ceil X_pow + 10000) :=
    ⟨_, rfl⟩
  refine ⟨N0, fun n hn hneven => ?_⟩
  rw [hN0_eq] at hn
  have hn10k : 10000 ≤ n := by omega
  have hn_exp : Real.exp 500 ≤ (n : ℝ) := by
    have : Nat.ceil (Real.exp 500) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlogn_500 : (500 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 500]
    exact Real.log_le_log (Real.exp_pos 500) hn_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 500) hn_exp
  have hn_ge_Xpow : X_pow ≤ (n : ℝ) := by
    have : Nat.ceil X_pow ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlog4_le : (Real.log (n : ℝ)) ^ 4 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 4]
    exact hX_pow (n : ℝ) hn_ge_Xpow
  have hQ_le_16 : (Q_val n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := Q_val_le_log_sq (n := n) (by omega)
    have hlog_n2_le : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith only [show 2 ≤ n by omega] : n + 2 ≤ n ^ 2)
      calc
        Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have h0 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))
    calc
      (Q_val n : ℝ) ≤ 4 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 := h1
      _ ≤ 4 * (2 * Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [h0, hlogn_500]) hlog_n2_le) (by norm_num)
      _ = 16 * (Real.log (n : ℝ)) ^ 2 := by ring
  have hpiQ : Real.pi * (Q_val n : ℝ) / (n : ℝ) ≤ 1 / 100 := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith only [h1n]⟩
    have hlog2_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity [hlogn_500]
    have hlog2_le : 250000 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_500]
    have h16_le : 16 * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have heq4 : (Real.log (n : ℝ)) ^ 4 = (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
      rw [heq4]
      nlinarith only [hlog2_pos, hlog2_le]
    have hQ_le_n : (Q_val n : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) :=
      hQ_le_16.trans (h16_le.trans (mul_le_mul_of_nonneg_left (hlog4_le.trans hsqrt_le) (by norm_num)))
    have hpi4 : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
    rw [div_le_iff₀ hn_pos]
    nlinarith only [hpi4, hQ_le_n, hn_pos, Real.pi_pos]
  have hQ_10k : 10000 ≤ Q_val n := by
    have hlog2_500 : (500 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
      have hn2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2)
      exact hlogn_500.trans (Real.log_le_log hn_pos hn2)
    have hlog2_val : (100 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 := by
      have h2_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      have h2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ h2_pos]
      linarith only [hlog2_500, h2_le]
    have hnat_log : 100 ≤ Nat.log 2 (n + 2) := by
      by_contra hlt
      push Not at hlt
      have h1 : Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 < ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) := by
        have hlt_pow : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
        have hltR : ((n + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by exact_mod_cast hlt_pow
        have hlogR := Real.log_lt_log (by positivity) hltR
        rw [Real.log_pow] at hlogR
        push_cast at hlogR
        rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
        simpa [Nat.cast_add] using hlogR
      have h2 : ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast (by omega : Nat.log 2 (n + 2) + 1 ≤ 100)
      linarith only [hlog2_val, h1, h2]
    dsimp [Q_val]
    nlinarith only [hnat_log]
  have hQ1 : 1 ≤ Q_val n := by omega
  have hQ_pos : (0 : ℝ) < (Q_val n : ℝ) := by exact_mod_cast hQ1
  have hcard_nn : (0 : ℝ) ≤ ((I_fin n).card : ℝ) := Nat.cast_nonneg _
  let jSum : ℕ → ℂ := fun j =>
    ∑ q ∈ Finset.Icc 1 (Q_val n),
      ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        (ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2))
  have hswap_j : (∑ q ∈ Finset.Icc 1 (Q_val n),
      ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ∑ j ∈ Finset.range 3, ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2)).re =
      ∑ j ∈ Finset.range 3, (jSum j).re := by
    have heq_sum : (∑ q ∈ Finset.Icc 1 (Q_val n),
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ∑ j ∈ Finset.range 3, ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2)) =
        ∑ j ∈ Finset.range 3, jSum j := by
      simp_rw [Finset.mul_sum, jSum]
      rw [Finset.sum_comm]
    rw [heq_sum, Complex.re_sum]
  rw [hswap_j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj3 : j < 3 := Finset.mem_range.mp hj
  let m : ℕ := n + 2 * j - 2
  have hm_lo : n - 2 ≤ m := by dsimp [m]; omega
  have hm_hi : m ≤ n + 2 := by dsimp [m]; omega
  have hm_even : 2 ∣ m := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hneven
    dsimp [m]; omega
  have hj_re : (jSum j).re = ∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
      (((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) *
        (W_q n q m).re := by
    dsimp [jSum, m]
    rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Q_val n)) Squarefree]
    have hzero : ∑ q ∈ (Finset.Icc 1 (Q_val n)).filter (fun q => ¬ Squarefree q),
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          (ramanujanSum q (n + 2 * j - 2) * W_q n q (n + 2 * j - 2))).re = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hnsq : ¬ Squarefree q := (Finset.mem_filter.mp hq).2
      have hm0 : ArithmeticFunction.moebius q = 0 := by
        by_contra hne
        exact hnsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
      simp [hm0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    have hsq : Squarefree q := hq_mem.2
    have hmsq : ArithmeticFunction.moebius q ^ 2 = 1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    rw [ramanujanSum_squarefree_eq hq1 hsq]
    have hcast : ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        (((ArithmeticFunction.moebius (q / q.gcd (n + 2 * j - 2)) : ℤ) *
            ((q.gcd (n + 2 * j - 2)).totient : ℤ) : ℂ) * W_q n q (n + 2 * j - 2)) =
        (((ArithmeticFunction.moebius (q / q.gcd (n + 2 * j - 2)) : ℝ) *
            ((q.gcd (n + 2 * j - 2)).totient : ℝ) / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          W_q n q (n + 2 * j - 2) := by
      have hmsqC : (ArithmeticFunction.moebius q : ℂ) ^ 2 = 1 := by exact_mod_cast hmsq
      rw [hmsqC]
      push_cast
      ring
    rw [hcast, Complex.re_ofReal_mul]
  have hterm_ge : ∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
      ((((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) *
        ((I_fin n).card : ℝ) -
        ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 *
          ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2)) ≤ (jSum j).re := by
    rw [hj_re]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    have hqQ : q ≤ Q_val n := (Finset.mem_Icc.mp hq_mem.1).2
    have hW_err := W_q_sub_card_le hn10k hq1 hqQ hm_lo hm_hi hpiQ
    have hre_abs : |(W_q n q m).re - ((I_fin n).card : ℝ)| ≤
        (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by
      have hre_eq : (W_q n q m).re - ((I_fin n).card : ℝ) = (W_q n q m - ((I_fin n).card : ℂ)).re := by
        simp
      rw [hre_eq]
      exact (Complex.abs_re_le_norm _).trans hW_err
    have hre_lo : ((I_fin n).card : ℝ) - (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 ≤
        (W_q n q m).re := by linarith only [(abs_le.mp hre_abs).1]
    have hre_hi : (W_q n q m).re ≤
        ((I_fin n).card : ℝ) + (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2 := by
      linarith only [(abs_le.mp hre_abs).2]
    let c : ℝ := ((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2
    have hmu_cases : ArithmeticFunction.moebius (q / q.gcd m) = 1 ∨
        ArithmeticFunction.moebius (q / q.gcd m) = -1 ∨ ArithmeticFunction.moebius (q / q.gcd m) = 0 := by
      have hsq_r : Squarefree (q / q.gcd m) := hq_mem.2.squarefree_of_dvd
        ⟨q.gcd m, by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)]⟩
      have hmsq : ArithmeticFunction.moebius (q / q.gcd m) ^ 2 = 1 :=
        ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_r
      have : (ArithmeticFunction.moebius (q / q.gcd m) - 1) *
          (ArithmeticFunction.moebius (q / q.gcd m) + 1) = 0 := by linarith only [hmsq]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    rcases hmu_cases with hmu1 | hmu_neg1 | hmu0
    · change c * ((I_fin n).card : ℝ) - _ ≤ c * (W_q n q m).re
      have hc_eq : c = ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 := by dsimp [c]; rw [hmu1]; ring
      rw [hc_eq]
      have hmul := mul_le_mul_of_nonneg_left hre_lo (by positivity : 0 ≤ ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2)
      linarith only [hmul, show (((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2) *
        (((I_fin n).card : ℝ) - (45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) =
        (((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2) * ((I_fin n).card : ℝ) -
        (((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2) *
          ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) by ring]
    · change c * ((I_fin n).card : ℝ) - _ ≤ c * (W_q n q m).re
      have hc_eq : c = -(((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2) := by
        dsimp [c]; rw [hmu_neg1]; ring
      rw [hc_eq]
      have hmul := mul_le_mul_of_nonneg_left hre_hi (by positivity : 0 ≤ ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2)
      linarith only [hmul]
    · change c * ((I_fin n).card : ℝ) - _ ≤ c * (W_q n q m).re
      have hc0 : c = 0 := by dsimp [c]; rw [hmu0]; simp
      rw [hc0, zero_mul, zero_mul, zero_sub]
      have : 0 ≤ ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 *
          ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) := by positivity
      linarith only [this]
  have hfactor_dr :
      2 * ∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
        ((((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) *
          ((I_fin n).card : ℝ) -
          ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 *
            ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2)) =
      ((I_fin n).card : ℝ) * ∑ d ∈ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d),
        ((1 : ℝ) / (d.totient : ℝ)) *
          (2 * P_m m (Q_val n / d) - (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
            ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
              ((r : ℝ) / (r.totient : ℝ)) ^ 2) := by
    let f1 : ℕ → ℕ → ℝ := fun d r =>
      ((1 : ℝ) / (d.totient : ℝ)) * ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) ^ 2)
    let f2 : ℕ → ℕ → ℝ := fun d r =>
      ((1 : ℝ) / (d.totient : ℝ)) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((r : ℝ) / (r.totient : ℝ)) ^ 2
    have hq_split : ∀ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
        (((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) =
          f1 (q.gcd m) (q / q.gcd m) ∧
        (((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) =
          f2 (q.gcd m) (q / q.gcd m) := by
      intro q hq
      have hsq := (Finset.mem_filter.mp hq).2
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hd_dvd : q.gcd m ∣ q := Nat.gcd_dvd_left q m
      have hqr_eq : q.gcd m * (q / q.gcd m) = q := Nat.mul_div_cancel' hd_dvd
      have hcop : (q.gcd m).Coprime (q / q.gcd m) := by
        refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
        have hp2 : p * p ∣ q := by rw [← hqr_eq]; exact mul_dvd_mul hd1 hd2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      have htot_eq : (q.totient : ℝ) = ((q.gcd m).totient : ℝ) * ((q / q.gcd m).totient : ℝ) := by
        conv_lhs => rw [← hqr_eq, Nat.totient_mul hcop]
        push_cast; rfl
      have hq_cast : (q : ℝ) = ((q.gcd m : ℕ) : ℝ) * ((q / q.gcd m : ℕ) : ℝ) := by
        conv_lhs => rw [← hqr_eq]
        push_cast; rfl
      have hdt_nz : ((q.gcd m).totient : ℝ) ≠ 0 := by
        have hd1 : 1 ≤ q.gcd m := Nat.pos_of_dvd_of_pos hd_dvd hq1
        exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
      dsimp [f1, f2]
      rw [htot_eq, hq_cast]
      constructor
      · field_simp
      · field_simp
    have hs1 : (∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
        (((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2)) =
        ∑ d ∈ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d),
          ((1 : ℝ) / (d.totient : ℝ)) * P_m m (Q_val n / d) := by
      rw [Finset.sum_congr rfl (fun q hq => (hq_split q hq).1), coprime_factor_sum_eq f1]
      refine Finset.sum_congr rfl fun d _ => by dsimp [f1, P_m]; rw [← Finset.mul_sum]
    have hs2 : (∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
        ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) =
        ∑ d ∈ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d),
          ((1 : ℝ) / (d.totient : ℝ)) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
            ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
              ((r : ℝ) / (r.totient : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl (fun q hq => (hq_split q hq).2), coprime_factor_sum_eq f2]
      refine Finset.sum_congr rfl fun d _ => by dsimp [f2]; rw [← Finset.mul_sum]
    have hsplit_sub : (∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
        ((((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) *
          ((I_fin n).card : ℝ) -
          ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 *
            ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2))) =
        ((I_fin n).card : ℝ) * (∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
          (((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2)) -
        ((I_fin n).card : ℝ) * (45 / 100 : ℝ) * (∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
          ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 * ((q : ℝ) / (Q_val n : ℝ)) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit_sub, hs1, hs2, mul_sub]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  let coeff_d : ℕ → ℝ := fun d => ((1 : ℝ) / (d.totient : ℝ)) *
    (2 * P_m m (Q_val n / d) - (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
      ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
        ((r : ℝ) / (r.totient : ℝ)) ^ 2)
  have hcoeff_nonneg : ∀ d ∈ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d),
      0 ≤ coeff_d d := by
    intro d hd
    have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hd_mem.1
    have hdQ : d ≤ Q_val n := hd_mem.2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hX1 : 1 ≤ Q_val n / d := Nat.div_pos hdQ hd1
    have hinner : 0 ≤ 2 * P_m m (Q_val n / d) - (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
        ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
          ((r : ℝ) / (r.totient : ℝ)) ^ 2 := by
      by_cases hX4 : 4 ≤ Q_val n / d
      · have hP : (51 / 100 : ℝ) ≤ P_m m (Q_val n / d) := by
          have hP0 := P_m_lower hm_even hX1
          split_ifs at hP0 <;> linarith only [hP0]
        have herr := sum_coprime_ratio_le hm_even hX1
        have h4_le : (4 : ℝ) ≤ (Q_val n : ℝ) / (d : ℝ) := by
          have h1 : ((Q_val n / d : ℕ) : ℝ) ≤ (Q_val n : ℝ) / (d : ℝ) := Nat.cast_div_le
          have h2 : (4 : ℝ) ≤ ((Q_val n / d : ℕ) : ℝ) := by exact_mod_cast hX4
          linarith only [h1, h2]
        have hdQ_le : (d : ℝ) / (Q_val n : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hQ_pos]
          have h4d : 4 * (d : ℝ) ≤ (Q_val n : ℝ) := (le_div_iff₀ hd_pos).mp h4_le
          linarith only [h4d]
        have herr2 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
            ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
              ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤
            (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) * (205 / 100 : ℝ) := by
          have hmul1 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
              ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
                ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤
              (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n / d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
          have hmul2 : ((Q_val n / d : ℕ) : ℝ) ≤ (Q_val n : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hmul3 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n : ℝ) / (d : ℝ))) =
              (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) * (205 / 100 : ℝ) := by
            have hd_nz := hd_pos.ne'
            have hQ_nz := hQ_pos.ne'
            field_simp
          calc
            _ ≤ (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n / d : ℕ) : ℝ)) := hmul1
            _ ≤ (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n : ℝ) / (d : ℝ))) := by
                gcongr
            _ = _ := hmul3
        have herr3 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) * (205 / 100 : ℝ) ≤
            (90 / 100 : ℝ) * (1 / 4 : ℝ) * (205 / 100 : ℝ) := by gcongr
        linarith only [hP, herr2, herr3]
      · have hX_lt4 : Q_val n / d ≤ 3 := by omega
        have hP : (3 / 4 : ℝ) ≤ P_m m (Q_val n / d) := by
          have hsub_le : (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r) ⊆
              ({1, 3} : Finset ℕ) := by
            intro r hr
            have hrm := Finset.mem_filter.mp hr
            have hr_mem := Finset.mem_Icc.mp hrm.1
            have hr_odd : r ≠ 2 := by
              intro r2
              have h2r : 2 ∣ r := by omega
              have h2g : 2 ∣ Nat.gcd r m := Nat.dvd_gcd h2r hm_even
              rw [hrm.2.1] at h2g; omega
            have hr3 : r = 1 ∨ r = 3 := by omega
            rcases hr3 with rfl | rfl <;> simp
          have h1_mem : 1 ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩, Nat.coprime_one_left m, squarefree_one⟩
          have heq_f : ({1, 3} : Finset ℕ).filter (fun r =>
                r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r)) =
              (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r) := by
            ext r
            rw [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hsub_le h, h⟩⟩
          dsimp [P_m]
          rw [← heq_f, Finset.sum_filter, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
          simp only [h1_mem, ↓reduceIte]
          have hm1 : (ArithmeticFunction.moebius 1 : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2 = 1 := by norm_num
          have hm3 : (ArithmeticFunction.moebius 3 : ℝ) / ((3 : ℕ).totient : ℝ) ^ 2 = -1 / 4 := by
            have hp3 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
            have ht3 : (3 : ℕ).totient = 2 := by decide
            rw [hp3, ht3]; norm_num
          rw [hm1, hm3]
          split_ifs <;> norm_num
        have hsum_le : ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
            ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ 13 / 4 := by
          have hsub_le : (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r) ⊆
              ({1, 3} : Finset ℕ) := by
            intro r hr
            have hrm := Finset.mem_filter.mp hr
            have hr_mem := Finset.mem_Icc.mp hrm.1
            have hr_odd : r ≠ 2 := by
              intro r2
              have h2r : 2 ∣ r := by omega
              have h2g : 2 ∣ Nat.gcd r m := Nat.dvd_gcd h2r hm_even
              rw [hrm.2.1] at h2g; omega
            have hr3 : r = 1 ∨ r = 3 := by omega
            rcases hr3 with rfl | rfl <;> simp
          have h13 : ∑ r ∈ ({1, 3} : Finset ℕ), ((r : ℝ) / (r.totient : ℝ)) ^ 2 = 13 / 4 := by
            rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
            have ht3 : (3 : ℕ).totient = 2 := by decide
            rw [Nat.totient_one, ht3]; norm_num
          calc
            _ ≤ ∑ r ∈ ({1, 3} : Finset ℕ), ((r : ℝ) / (r.totient : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_le (fun _ _ _ => by positivity)
            _ = 13 / 4 := h13
        by_cases hX2 : 2 ≤ Q_val n / d
        · have hdQ_le : (d : ℝ) / (Q_val n : ℝ) ≤ 1 / 2 := by
            have h2d : 2 * d ≤ Q_val n := by
              have hmul : d * 2 ≤ d * (Q_val n / d) := Nat.mul_le_mul_left d hX2
              have hdiv : d * (Q_val n / d) ≤ Q_val n := Nat.mul_div_le (Q_val n) d
              linarith only [hmul, hdiv]
            rw [div_le_iff₀ hQ_pos]
            have h2dR : 2 * (d : ℝ) ≤ (Q_val n : ℝ) := by exact_mod_cast h2d
            linarith only [h2dR]
          have hdQ_nn : 0 ≤ (d : ℝ) / (Q_val n : ℝ) := div_nonneg hd_pos.le hQ_pos.le
          have hdQ_sq : ((d : ℝ) / (Q_val n : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith only [hdQ_le, hdQ_nn]
          have herr2 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
              ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
                ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ (90 / 100 : ℝ) * (1 / 4 : ℝ) * (13 / 4 : ℝ) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hdQ_sq (by norm_num)) hsum_le
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          linarith only [hP, herr2]
        · have hX_eq1 : Q_val n / d = 1 := by omega
          have hP1 : P_m m (Q_val n / d) = 1 := by
            rw [hX_eq1]
            have hsub1 : (Finset.Icc 1 1).filter (fun r => r.Coprime m ∧ Squarefree r) = {1} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left m, squarefree_one⟩⟩
            dsimp [P_m]; rw [hsub1, Finset.sum_singleton]; norm_num
          have hsum1 : ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
              ((r : ℝ) / (r.totient : ℝ)) ^ 2 = 1 := by
            rw [hX_eq1]
            have hsub1 : (Finset.Icc 1 1).filter (fun r => r.Coprime m ∧ Squarefree r) = {1} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left m, squarefree_one⟩⟩
            rw [hsub1, Finset.sum_singleton, Nat.totient_one]; norm_num
          have hdQ_le1 : (d : ℝ) / (Q_val n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdQ) hQ_pos.le
          have hdQ_nn : 0 ≤ (d : ℝ) / (Q_val n : ℝ) := div_nonneg hd_pos.le hQ_pos.le
          have hdQ_sq1 : ((d : ℝ) / (Q_val n : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hdQ_le1, hdQ_nn]
          rw [hP1, hsum1]
          nlinarith only [hdQ_sq1]
    exact mul_nonneg (by positivity) hinner
  have hD30_props : ∀ d ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ), d ∣ 30 ∧ 1 ≤ d ∧ d ≤ 30 := by decide
  let D30_m := ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ).filter (fun d => d ∣ m)
  have hD30_sub : D30_m ⊆ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d) := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    obtain ⟨hd_dvd_30, hd_pos, hd_le30⟩ := hD30_props d hdm.1
    have hsq30 : Squarefree 30 := by
      have h2 : Squarefree 2 := Nat.prime_two.squarefree
      have h3 : Squarefree 3 := Nat.prime_three.squarefree
      have h5 : Squarefree 5 := (by decide : Nat.Prime 5).squarefree
      have h6 : Squarefree 6 := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨h2, h3⟩
      exact (Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr ⟨h6, h5⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le30.trans (by omega)⟩,
      hdm.2, hsq30.squarefree_of_dvd hd_dvd_30⟩
  have hD30_coeff : ∀ d ∈ D30_m,
      ((1 : ℝ) / (d.totient : ℝ)) * (2 * (if 3 ∣ m then (80 / 100 : ℝ) else (51 / 100 : ℝ)) - 1 / 100) ≤
        coeff_d d := by
    intro d hd
    obtain ⟨_, hd_pos, hd_le30⟩ := hD30_props d (Finset.mem_filter.mp hd).1
    have hX1 : 1 ≤ Q_val n / d := Nat.div_pos (hd_le30.trans (by omega)) hd_pos
    have hP := P_m_lower hm_even hX1
    have herr := sum_coprime_ratio_le hm_even hX1
    have hdtot_nn : (0 : ℝ) ≤ (1 : ℝ) / (d.totient : ℝ) := by positivity
    have herr_100 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
        ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
          ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ 1 / 100 := by
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hmul1 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 *
          ∑ r ∈ (Finset.Icc 1 (Q_val n / d)).filter (fun r => r.Coprime m ∧ Squarefree r),
            ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤
          (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n / d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
      have hmul2 : ((Q_val n / d : ℕ) : ℝ) ≤ (Q_val n : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hmul3 : (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n : ℝ) / (d : ℝ))) =
          (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) * (205 / 100 : ℝ) := by
        have hd_nz := hd_posR.ne'
        have hQ_nz := hQ_pos.ne'
        field_simp
      have hdQ_small : (d : ℝ) / (Q_val n : ℝ) ≤ 30 / 10000 := by
        have hd30 : (d : ℝ) ≤ 30 := by exact_mod_cast hd_le30
        have hQ10k : (10000 : ℝ) ≤ (Q_val n : ℝ) := by exact_mod_cast hQ_10k
        exact div_le_div₀ (by norm_num) hd30 (by norm_num) hQ10k
      calc
        _ ≤ (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n / d : ℕ) : ℝ)) := hmul1
        _ ≤ (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) ^ 2 * ((205 / 100 : ℝ) * ((Q_val n : ℝ) / (d : ℝ))) := by
            gcongr
        _ = (90 / 100 : ℝ) * ((d : ℝ) / (Q_val n : ℝ)) * (205 / 100 : ℝ) := hmul3
        _ ≤ (90 / 100 : ℝ) * (30 / 10000 : ℝ) * (205 / 100 : ℝ) := by gcongr
        _ ≤ 1 / 100 := by norm_num
    refine mul_le_mul_of_nonneg_left ?_ hdtot_nn
    linarith only [hP, herr_100]
  have hL_le_sum : L_factor m ≤ ∑ d ∈ D30_m, coeff_d d := by
    have h1 : (∑ d ∈ D30_m, ((1 : ℝ) / (d.totient : ℝ))) *
          (2 * (if 3 ∣ m then (80 / 100 : ℝ) else (51 / 100 : ℝ)) - 1 / 100) ≤
        ∑ d ∈ D30_m, coeff_d d := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hD30_coeff
    have hD30_val := D30_sum_eq hm_even
    have hL_cmp : L_factor m ≤
        (∑ d ∈ D30_m, ((1 : ℝ) / (d.totient : ℝ))) *
          (2 * (if 3 ∣ m then (80 / 100 : ℝ) else (51 / 100 : ℝ)) - 1 / 100) := by
      rw [hD30_val]
      dsimp [L_factor]
      by_cases h3m : 3 ∣ m <;> by_cases h5m : 5 ∣ m <;> simp [h3m, h5m] <;> norm_num
    exact hL_cmp.trans h1
  calc
    ((I_fin n).card : ℝ) * L_factor m
      ≤ ((I_fin n).card : ℝ) * ∑ d ∈ D30_m, coeff_d d := mul_le_mul_of_nonneg_left hL_le_sum hcard_nn
    _ ≤ ((I_fin n).card : ℝ) *
          ∑ d ∈ (Finset.Icc 1 (Q_val n)).filter (fun d => d ∣ m ∧ Squarefree d), coeff_d d := by
        refine mul_le_mul_of_nonneg_left ?_ hcard_nn
        exact Finset.sum_le_sum_of_subset_of_nonneg hD30_sub (fun d hd _ => hcoeff_nonneg d hd)
    _ = 2 * ∑ q ∈ (Finset.Icc 1 (Q_val n)).filter Squarefree,
          ((((ArithmeticFunction.moebius (q / q.gcd m) : ℝ) * ((q.gcd m).totient : ℝ)) / (q.totient : ℝ) ^ 2) *
            ((I_fin n).card : ℝ) -
            ((q.gcd m).totient : ℝ) / (q.totient : ℝ) ^ 2 *
              ((45 / 100 : ℝ) * ((I_fin n).card : ℝ) * ((q : ℝ) / (Q_val n : ℝ)) ^ 2)) := hfactor_dr.symm
    _ ≤ 2 * (jSum j).re := mul_le_mul_of_nonneg_left hterm_ge (by norm_num)

end Task1c10c4edProof

theorem Conjectures.Cuts.Task1c10c4ed347865ff4a0520ef : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));             have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};             (∑ x13 ∈ x9, ∑ x14 ∈ Finset.range (3 : ℕ), x7 x13 * if (x4 + (2 : ℕ) * x14 - (2 : ℕ) - x13).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x12.indicator x10 x13).re + x1 * ↑x4) := by
  intro x1 hx1
  obtain ⟨C_lhs, hClhs_pos, N_lhs, h_lhs⟩ := Task1c10c4edProof.lhs_asymptotic
  obtain ⟨C_int, hCint_pos, N_int, h_int⟩ := Task1c10c4edProof.major_arc_approx
  obtain ⟨N_mod, h_mod⟩ := Task1c10c4edProof.model_lower_bound
  obtain ⟨K, hK_eq⟩ : ∃ x : ℝ, x = (C_lhs + 2 * C_int) / x1 + 10 := ⟨_, rfl⟩
  obtain ⟨x3, hx3_eq⟩ : ∃ x : ℕ, x = max N_lhs (max N_int (max N_mod (Nat.ceil (Real.exp K) + 10))) :=
    ⟨_, rfl⟩
  refine ⟨x3, fun x4 hx4 heven => ?_⟩
  dsimp only
  rw [hx3_eq] at hx4
  have h1 : x4 ≥ N_lhs := (le_max_left _ _).trans hx4
  have h2 : x4 ≥ N_int := ((le_max_left _ _).trans (le_max_right _ _)).trans hx4
  have h3 : x4 ≥ N_mod := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx4
  have hexp : Real.exp K ≤ (x4 : ℝ) := by
    have hce : Nat.ceil (Real.exp K) ≤ x4 := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hce)
  have hlog_ge : K ≤ Real.log (x4 : ℝ) := by
    rw [← Real.log_exp K]
    exact Real.log_le_log (Real.exp_pos K) hexp
  have hlog_pos : 0 < Real.log (x4 : ℝ) := by
    have hK_pos : 0 < K := by rw [hK_eq]; positivity
    exact hK_pos.trans_le hlog_ge
  have hx4_pos : (0 : ℝ) < (x4 : ℝ) := by
    have : 10 ≤ x4 := by omega
    exact_mod_cast (by omega : 0 < x4)
  have hlhs_le := h_lhs x4 h1 heven
  have hint_le := h_int x4 h2
  have hmod_le := h_mod x4 h3 heven
  have hre_err : |((∫ α in (0 : ℝ)..1, (Task1c10c4edProof.M_set x4).indicator (Task1c10c4edProof.F_fn x4) α).re) -
      ((∑ q ∈ Finset.Icc 1 (Task1c10c4edProof.Q_val x4),
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ∑ j ∈ Finset.range 3, Task1c10c4edProof.ramanujanSum q (x4 + 2 * j - 2) *
            Task1c10c4edProof.W_q x4 q (x4 + 2 * j - 2)).re)| ≤
      C_int * (x4 : ℝ) / Real.log (x4 : ℝ) := by
    have hre_sub : (∫ α in (0 : ℝ)..1, (Task1c10c4edProof.M_set x4).indicator (Task1c10c4edProof.F_fn x4) α).re -
        (∑ q ∈ Finset.Icc 1 (Task1c10c4edProof.Q_val x4),
          ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ∑ j ∈ Finset.range 3, Task1c10c4edProof.ramanujanSum q (x4 + 2 * j - 2) *
              Task1c10c4edProof.W_q x4 q (x4 + 2 * j - 2)).re =
        ((∫ α in (0 : ℝ)..1, (Task1c10c4edProof.M_set x4).indicator (Task1c10c4edProof.F_fn x4) α) -
          ∑ q ∈ Finset.Icc 1 (Task1c10c4edProof.Q_val x4),
            ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ∑ j ∈ Finset.range 3, Task1c10c4edProof.ramanujanSum q (x4 + 2 * j - 2) *
                Task1c10c4edProof.W_q x4 q (x4 + 2 * j - 2)).re := by simp
    rw [hre_sub]
    exact (Complex.abs_re_le_norm _).trans hint_le
  have hmod_re : (Task1c10c4edProof.I_fin x4).card * ∑ j ∈ Finset.range 3, Task1c10c4edProof.L_factor (x4 + 2 * j - 2) ≤
      2 * (∫ α in (0 : ℝ)..1, (Task1c10c4edProof.M_set x4).indicator (Task1c10c4edProof.F_fn x4) α).re +
        2 * C_int * (x4 : ℝ) / Real.log (x4 : ℝ) := by
    have h_ab := (abs_le.mp hre_err).1
    linarith only [hmod_le, h_ab, show 2 * (C_int * (x4 : ℝ) / Real.log (x4 : ℝ)) =
      2 * C_int * (x4 : ℝ) / Real.log (x4 : ℝ) by ring]
  have herr_small : (C_lhs + 2 * C_int) * (x4 : ℝ) / Real.log (x4 : ℝ) ≤ x1 * (x4 : ℝ) := by
    have hK_le : (C_lhs + 2 * C_int) / x1 ≤ Real.log (x4 : ℝ) := by rw [hK_eq] at hlog_ge; linarith only [hlog_ge]
    have hdiv : (C_lhs + 2 * C_int) / Real.log (x4 : ℝ) ≤ x1 := by
      rw [div_le_iff₀ hlog_pos]
      have h1' := (div_le_iff₀ hx1).mp hK_le
      linarith only [h1']
    have hmul := mul_le_mul_of_nonneg_right hdiv hx4_pos.le
    linarith only [hmul, show (C_lhs + 2 * C_int) / Real.log (x4 : ℝ) * (x4 : ℝ) =
      (C_lhs + 2 * C_int) * (x4 : ℝ) / Real.log (x4 : ℝ) by ring]
  have htot : (∑ k ∈ Task1c10c4edProof.I_fin x4, ∑ j ∈ Finset.range 3,
        GoldbachMajorArc.primeWeight k *
          if (x4 + 2 * j - 2 - k).Coprime 30 then (15 / 4 : ℝ) else 0) ≤
      2 * (∫ α in (0 : ℝ)..1, (Task1c10c4edProof.M_set x4).indicator (Task1c10c4edProof.F_fn x4) α).re +
        x1 * (x4 : ℝ) := by
    have hsum_err : C_lhs * (x4 : ℝ) / Real.log (x4 : ℝ) + 2 * C_int * (x4 : ℝ) / Real.log (x4 : ℝ) =
        (C_lhs + 2 * C_int) * (x4 : ℝ) / Real.log (x4 : ℝ) := by ring
    linarith only [hlhs_le, hmod_re, herr_small, hsum_err]
  have hI_eq : {x9 ∈ Finset.range (x4 + 1) | 3 * x9 ≤ 2 * x4 ∧ 2 * x4 ≤ 6 * x9} =
      Task1c10c4edProof.I_fin x4 := rfl
  have hpw_eq : ∀ k : ℕ, (if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ)) =
      GoldbachMajorArc.primeWeight k := fun _ => rfl
  have hM_eq : {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), 1 ≤ x13 ∧ x13 ≤ Nat.log 2 (x4 + 2) ^ 2 ∧
        x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑(Nat.log 2 (x4 + 2) ^ 2) / (↑x13 * ↑x4)} =
      Task1c10c4edProof.M_set x4 := rfl
  have hF_eq : (fun (x10 : ℝ) =>
        ((∑ x11 ∈ {x9 ∈ Finset.range (x4 + 1) | 3 * x9 ≤ 2 * x4 ∧ 2 * x4 ≤ 6 * x9},
            ↑(if Nat.Prime x11 then Real.log ↑x11 else (0 : ℝ)) *
              Complex.exp (↑(2 * Real.pi * (↑x11 * x10)) * Complex.I)) *
          ∑ x11 ∈ Finset.range (x4 + 3),
            ↑(if Nat.Prime x11 then Real.log ↑x11 else (0 : ℝ)) *
              Complex.exp (↑(2 * Real.pi * (↑x11 * x10)) * Complex.I)) *
          ∑ x11 ∈ Finset.range 3, Complex.exp (↑(2 * Real.pi * (-(↑(x4 + 2 * x11 - 2) * x10))) * Complex.I)) =
      Task1c10c4edProof.F_fn x4 := by
    ext α
    simp only [Task1c10c4edProof.F_fn, GoldbachMajorArc.primeSum, GoldbachMajorArc.primeWeight,
      GoldbachMajorArc.phase, Task1c10c4edProof.I_fin, neg_mul]
  rw [hF_eq, hI_eq, hM_eq]
  simp only [hpw_eq]
  exact htot

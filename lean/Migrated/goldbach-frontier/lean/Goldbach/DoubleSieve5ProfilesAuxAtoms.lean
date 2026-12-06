import Goldbach.DoubleSieve5ProfilesAuxWeights
import Goldbach.DoubleSieve3SignsClassesB

/-! Size and rough support of the positive factors, before and after squarefree deletion. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan
open scoped Classical

noncomputable section

def atomTuples {k : ℕ} (g : Layout) (X n : ℕ) (j : FineBox k) :
    Finset (Fin k → Fin (Y X + 1)) :=
  univ.filter fun p => (∏ i, (p i).val) = n ∧ ∀ i,
    (p i).val.Prime ∧ sr2Z (Y X) g.cutoff ≤ (p i).val ∧
      Real.log ((p i).val : ℝ) / Real.log (x X) ∈ Set.Ico (cellLo (j i).val) (cellHi (j i).val)

theorem ofFn_prime_perm {k : ℕ} {g : Layout} {X n : ℕ} {j : FineBox k}
    {p : Fin k → Fin (Y X + 1)} (hp : p ∈ atomTuples g X n j) :
    (List.ofFn fun i => (p i).val).Perm n.primeFactorsList := by
  obtain ⟨_, hprod, hpr⟩ := mem_filter.mp hp
  refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hprod]) ?_
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact (hpr i).1

private theorem fine_cell_unique {a b : ℕ} {v : ℝ}
    (ha : v ∈ Set.Ico (cellLo a) (cellHi a)) (hb : v ∈ Set.Ico (cellLo b) (cellHi b)) : a = b := by
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have hd (j : ℕ) (h : v ∈ Set.Ico (cellLo j) (cellHi j)) : ⌊v * (mesh : ℝ)⌋₊ = j := by
    have h₁ := (div_le_iff₀ hm).mp h.1
    have h₂ := (lt_div_iff₀ hm).mp h.2
    apply (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁)).mpr
    exact ⟨h₁, by simpa only [Nat.cast_add, Nat.cast_one] using h₂⟩
  exact (hd a ha).symm.trans (hd b hb)

private theorem fine_cell_exists {v : ℝ} (hv : 0 ≤ v) (hv' : v < 2) :
    ∃ j : Fin (2 * mesh), v ∈ Set.Ico (cellLo j.val) (cellHi j.val) := by
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have htop : ⌊v * (mesh : ℝ)⌋₊ < 2 * mesh := Nat.floor_lt (by positivity) |>.mpr (by
    push_cast
    exact mul_lt_mul_of_pos_right hv' hm)
  refine ⟨⟨⌊v * (mesh : ℝ)⌋₊, htop⟩, ?_⟩
  change cellLo _ ≤ v ∧ v < cellHi _
  unfold cellLo cellHi
  rw [div_le_iff₀ hm, lt_div_iff₀ hm, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem prime_abs_cell {X p : ℕ} (hX : 3 ≤ X) (hp : p.Prime) (hpY : p ≤ Y X) :
    ∃ j : Fin (2 * mesh), Real.log (p : ℝ) / Real.log (x X) ∈ Set.Ico (cellLo j.val) (cellHi j.val) := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  apply fine_cell_exists
  · exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hx).le
  · apply (div_lt_iff₀ (Real.log_pos hx)).mpr
    have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have htop : (p : ℝ) < x X ^ (2 : ℕ) := by
      have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
      have hX' : (3 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
      calc (p : ℝ) ≤ Y X := Nat.cast_le.mpr hpY
        _ = _ := hY
        _ < _ := by nlinarith
    have h := Real.log_lt_log hp₀ htop
    simpa [Real.log_pow] using h

/-- On a rough squarefree composite the fine boxes account for all ordered prime tuples,
including primes on the original mesh boundaries. -/
theorem primeBoxAtom_sum_eq_factorial {k X n : ℕ} {g : Layout} (hX : 3 ≤ X) (hn : 0 < n)
    (hnY : n ≤ Y X) (hsf : Squarefree n) (hsize : n.primeFactorsList.length = k)
    (hrough : ∀ q ∈ n.primeFactorsList, sr2Z (Y X) g.cutoff ≤ q) :
    (∑ j : FineBox k, primeBoxAtom g X n j) = k.factorial := by
  let S := (univ : Finset (FineBox k)).sigma (atomTuples g X n)
  let F (v : Σ _ : FineBox k, Fin k → Fin (Y X + 1)) := List.ofFn fun i => (v.2 i).val
  have hcard : S.card = ∑ j : FineBox k, primeBoxAtom g X n j := card_sigma _ _
  rw [← hcard]
  have hp : S.card = n.primeFactorsList.permutations.toFinset.card := by
    apply card_bij (fun p _ => F p)
    · intro v hv
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (ofFn_prime_perm (mem_sigma.mp hv).2))
    · rintro ⟨a, p⟩ hap ⟨b, q⟩ hbq heq
      have hpq : p = q := funext fun i => Fin.ext (congrFun (List.ofFn_injective heq) i)
      subst q
      have ha := (mem_filter.mp (mem_sigma.mp hap).2).2.2
      have hb := (mem_filter.mp (mem_sigma.mp hbq).2).2.2
      have hab : a = b := funext fun i => Fin.ext (fine_cell_unique (ha i).2.2 (hb i).2.2)
      subst b
      rfl
    · intro l hl
      have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      have hlen := hperm.length_eq.trans hsize
      let raw (i : Fin k) := l.get (Fin.cast hlen.symm i)
      have hm (i : Fin k) : raw i ∈ n.primeFactorsList := hperm.mem_iff.mp (List.get_mem ..)
      have hf (i : Fin k) : (raw i).Prime := Nat.prime_of_mem_primeFactorsList (hm i)
      have hY (i : Fin k) : raw i ≤ Y X :=
        (Nat.le_of_dvd hn ((Nat.mem_primeFactorsList hn.ne').mp (hm i)).2).trans hnY
      let p (i : Fin k) : Fin (Y X + 1) := ⟨raw i, Nat.lt_succ_of_le (hY i)⟩
      let j (i : Fin k) := (prime_abs_cell hX (hf i) (hY i)).choose
      have hj (i : Fin k) := (prime_abs_cell hX (hf i) (hY i)).choose_spec
      have hr : List.ofFn (fun i => (p i).val) = l := by
        apply List.ext_get (by simpa using hlen.symm)
        intro i hi hi'
        simp [raw, p, Fin.cast]
      have hprod : (∏ i, (p i).val) = n := by
        rw [← List.prod_ofFn, hr, hperm.prod_eq, Nat.prod_primeFactorsList hn.ne']
      exact ⟨⟨j, p⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hprod,
        fun i => ⟨hf i, hrough _ (hm i), hj i⟩⟩⟩, hr⟩
  rw [hp, List.toFinset_card_of_nodup (List.nodup_permutations _ hsf.nodup_primeFactorsList),
    List.length_permutations, hsize]

/-- Every ordered tuple has exactly one fine-cell label, even on a mesh wall, and there
are at most `k!` ordered tuples producing an integer in degree `k`. -/
theorem primeBoxAtom_sum_le {k : ℕ} (g : Layout) (X n : ℕ) :
    (∑ j : FineBox k, primeBoxAtom g X n j) ≤ k.factorial := by
  let S := (univ : Finset (FineBox k)).sigma (atomTuples g X n)
  let F (v : Σ _ : FineBox k, Fin k → Fin (Y X + 1)) := List.ofFn fun i => (v.2 i).val
  have he : S.card = ∑ j : FineBox k, primeBoxAtom g X n j := card_sigma _ _
  rw [← he]
  by_cases hS : S.Nonempty
  · obtain ⟨j, hj⟩ := hS
    have hjp := ofFn_prime_perm (mem_sigma.mp hj).2
    have hlen : n.primeFactorsList.length = k := hjp.length_eq.symm.trans List.length_ofFn
    have hsub : S.card ≤ n.primeFactorsList.permutations.toFinset.card := by
      apply card_le_card_of_injOn F
      · intro u hu
        exact List.mem_toFinset.mpr (List.mem_permutations.mpr (ofFn_prime_perm (mem_sigma.mp hu).2))
      · rintro ⟨a, p⟩ hap ⟨b, q⟩ hbq hEq
        have hpq : p = q := by
          funext i
          apply Fin.ext
          exact congrFun (List.ofFn_injective hEq) i
        subst q
        have ha := (mem_filter.mp (mem_sigma.mp hap).2).2.2
        have hb := (mem_filter.mp (mem_sigma.mp hbq).2).2.2
        have hab : a = b := by
          funext i
          apply Fin.ext
          exact fine_cell_unique (ha i).2.2 (hb i).2.2
        subst b
        rfl
    calc _ ≤ n.primeFactorsList.permutations.toFinset.card := hsub
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]
  · simp [not_nonempty_iff_eq_empty.mp hS]

private theorem positiveUndeleted_nonneg {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n) (X n : ℕ) : 0 ≤ positiveUndeleted neg g τ w X n := by
  unfold positiveUndeleted
  refine mul_nonneg (mul_nonneg (hw X n) (Real.log_natCast_nonneg _))
    (sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_))
  have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
  exact mul_nonneg (boxShare_bounds hk' neg g hτ j).1 (Nat.cast_nonneg _)

theorem positiveUndeleted_abs_le {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1) {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |positiveUndeleted neg g τ w X n| ≤ 600000 * L X := by
  rw [abs_of_nonneg (positiveUndeleted_nonneg hτ neg (fun X n => (hw X n).1) X n)]
  have h (k : ℕ) (hk : k ∈ Icc 1 6) :
      (1 / ((k + 1).factorial : ℝ)) *
        (∑ j : FineBox (k + 1), boxShare neg g τ j * primeBoxAtom g X n j) ≤ 10 ^ 5 := by
    have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
    have hsum : (∑ j : FineBox (k + 1), (primeBoxAtom g X n j : ℝ)) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast primeBoxAtom_sum_le (k := k + 1) g X n
    have hcap : (∑ j : FineBox (k + 1), boxShare neg g τ j * primeBoxAtom g X n j) ≤
        10 ^ 5 * ((k + 1).factorial : ℝ) := by
      calc _ ≤ ∑ j : FineBox (k + 1), (10 ^ 5 : ℝ) * primeBoxAtom g X n j :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (boxShare_bounds hk' neg g hτ j).2 (Nat.cast_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    exact hcap
  have hsum := sum_le_sum h
  have hsum' : (∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) *
      (∑ j : FineBox (k + 1), boxShare neg g τ j * primeBoxAtom g X n j)) ≤ 600000 := by
    exact hsum.trans_eq (by norm_num [sum_const, nsmul_eq_mul, Nat.card_Icc])
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
  unfold positiveUndeleted
  calc _ ≤ (w X n * Real.log (x X)) * 600000 := mul_le_mul_of_nonneg_left hsum' (mul_nonneg (hw X n).1 hlog)
    _ ≤ (1 * L X) * 600000 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw X n).2 (SieveRangeGap.log_X_le_L hX)
        hlog zero_le_one) (by norm_num)
    _ = _ := by ring

theorem positiveWeight_abs_le {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1) {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |positiveWeight neg g τ w X n| ≤ 600000 * L X := by
  unfold positiveWeight
  split_ifs
  · exact positiveUndeleted_abs_le hτ neg hw hX n
  · simp [zero_le_one.trans (PowerSavingGap.one_le_L X)]

theorem positiveUndeleted_rough {g : Layout} {τ : Table} {neg : Bool} {w : DSWeight} {X n : ℕ}
    (h : positiveUndeleted neg g τ w X n ≠ 0) : w X n ≠ 0 ∧ 0 < n ∧
      ∀ q : ℕ, q.Prime → q ∣ n → sr2Z (Y X) g.cutoff ≤ q := by
  have hw : w X n ≠ 0 := by intro hw; apply h; simp [positiveUndeleted, hw]
  have hsum : (∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) *
      (∑ j : FineBox (k + 1), boxShare neg g τ j * primeBoxAtom g X n j)) ≠ 0 := by
    intro he
    exact h (by unfold positiveUndeleted; rw [he, mul_zero])
  obtain ⟨k, _, hterm⟩ := exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hterm)
  have ha : (atomTuples g X n j).Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro h0; apply hj; change boxShare neg g τ j * ((atomTuples g X n j).card : ℝ) = 0; simp [h0]))
  obtain ⟨p, hp⟩ := ha
  obtain ⟨_, hprod, hpr⟩ := mem_filter.mp hp
  have hn : 0 < n := hprod ▸ prod_pos fun i _ => (hpr i).1.pos
  refine ⟨hw, hn, ?_⟩
  intro q hq hqn
  have hm : q ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn.ne').mpr ⟨hq, hqn⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((ofFn_prime_perm hp).mem_iff.mpr hm)
  exact (hpr i).2.1

end

end Goldbach.DS5Profile

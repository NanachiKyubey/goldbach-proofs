import Mathlib

namespace Conjectures.Goldbach.LinnikTwelveUnsplitUpper_aux

lemma refine_to_twelve :
    ∀ (k j : ℕ) (b : Fin j → ℕ), j + k = 12 → (∀ i, 1 ≤ b i) → 24 ≤ ∑ i, 2 ^ (b i) →
      ∃ c : Fin 12 → ℕ, (∀ i, 1 ≤ c i) ∧ ∑ i, 2 ^ (c i) = ∑ i, 2 ^ (b i) := by
  intro k
  induction k with
  | zero =>
    intro j b hjk hb hsum
    have hj : j = 12 := by omega
    subst hj
    exact ⟨b, hb, rfl⟩
  | succ k ih =>
    intro j b hjk hb hsum
    have hjlt : j < 12 := by omega
    have hex : ∃ i : Fin j, 2 ≤ b i := by
      by_contra hcon
      have hcon' : ∀ i : Fin j, ¬ (2 ≤ b i) := fun i hi => hcon ⟨i, hi⟩
      have hb1 : ∀ i, b i = 1 := fun i => by have := hcon' i; have := hb i; omega
      have hsum1 : ∑ i : Fin j, 2 ^ (b i) = 2 * j := by
        have h1 : ∑ i : Fin j, 2 ^ (b i) = ∑ _i : Fin j, 2 :=
          Finset.sum_congr rfl (fun i _ => by rw [hb1 i]; rfl)
        rw [h1]
        simp [Finset.card_univ, Fintype.card_fin]
        ring
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 1 ≤ b i₀ := hb i₀
    let b' : Fin (j + 1) → ℕ :=
      Fin.cases (b i₀ - 1) (fun i => if i = i₀ then b i₀ - 1 else b i)
    have hb' : ∀ kk, 1 ≤ b' kk := by
      intro kk
      refine Fin.cases ?_ ?_ kk
      · show 1 ≤ b i₀ - 1
        omega
      · intro i
        show 1 ≤ (if i = i₀ then b i₀ - 1 else b i)
        split_ifs
        · omega
        · exact hb i
    have hsplit : ∀ (f : Fin j → ℕ) (A : ℕ),
        ∑ i : Fin j, (if i = i₀ then A else f i) =
          A + ∑ i ∈ (Finset.univ : Finset (Fin j)).erase i₀, f i := by
      intro f A
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h1 : (if i₀ = i₀ then A else f i₀) = A := by simp
      rw [h1]
      congr 1
      exact Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)])
    have herase : ∑ i ∈ (Finset.univ : Finset (Fin j)).erase i₀, 2 ^ (b i) + 2 ^ (b i₀) =
        ∑ i : Fin j, 2 ^ (b i) := by
      rw [add_comm, ← Finset.add_sum_erase Finset.univ (fun i => 2 ^ (b i)) (Finset.mem_univ i₀)]
    have hsum' : ∑ kk : Fin (j + 1), 2 ^ (b' kk) = ∑ i : Fin j, 2 ^ (b i) := by
      rw [Fin.sum_univ_succ]
      have hz : b' 0 = b i₀ - 1 := rfl
      have hs : ∀ i : Fin j, b' i.succ = (if i = i₀ then b i₀ - 1 else b i) := fun _ => rfl
      have hrw : ∑ i : Fin j, 2 ^ (b' i.succ) =
          2 ^ (b i₀ - 1) + ∑ i ∈ (Finset.univ : Finset (Fin j)).erase i₀, 2 ^ (b i) := by
        have h1 : ∑ i : Fin j, 2 ^ (b' i.succ) =
            ∑ i : Fin j, (if i = i₀ then 2 ^ (b i₀ - 1) else 2 ^ (b i)) :=
          Finset.sum_congr rfl (fun i _ => by rw [hs i]; split_ifs <;> rfl)
        rw [h1, hsplit]
      have hpow : 2 ^ (b i₀) = 2 ^ (b i₀ - 1) + 2 ^ (b i₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos]
        rw [Nat.pow_succ]
        ring
      rw [hz, hrw]
      linarith [herase]
    have hres := ih (j + 1) b' (by omega) hb' (by omega)
    rw [hsum'] at hres
    exact hres

lemma twelve_repr :
    ∀ (j : ℕ) (b : Fin j → ℕ), j ≤ 12 → (∀ i, 1 ≤ b i) → 24 ≤ ∑ i, 2 ^ (b i) →
      ∃ a : Fin 12 → ℕ, ∑ i : Fin 12, 2 ^ (a i + 1) = ∑ i, 2 ^ (b i) := by
  intro j b hj hb hsum
  obtain ⟨c, hc, hceq⟩ := refine_to_twelve (12 - j) j b (by omega) hb hsum
  refine ⟨fun i => c i - 1, ?_⟩
  have hstep : ∀ i, 2 ^ ((c i - 1) + 1) = 2 ^ (c i) := fun i => by
    rw [Nat.sub_add_cancel (hc i)]
  simp_rw [hstep]
  exact hceq

end Conjectures.Goldbach.LinnikTwelveUnsplitUpper_aux

theorem Conjectures.Goldbach.LinnikTwelveUnsplitUpper :
    ∀ N d : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → 7 ≤ d → d ≤ 10 → ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) → let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); |W| ≤ U := by
  intro N d hN hd7 hd10 hrep L Le wf th w cnt c W bad U
  have hd1 : 1 ≤ d := by omega
  have hNbig : 1000 < N := by omega
  have hdiv : 8 ≤ 101 * N / 800 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have hL3 : 3 ≤ L := by
    have hLdef : L = Nat.log 2 (101 * N / 800) := rfl
    rw [hLdef, Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    exact hdiv
  have hLsub : 1 ≤ L - 2 := by omega
  have hLe1 : (1 : ℝ) ≤ Le := by
    show (1 : ℝ) ≤ ((L - 2 : ℕ) : ℝ)
    exact_mod_cast hLsub
  have hLe0 : (0 : ℝ) < Le := lt_of_lt_of_le one_pos hLe1
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hwf0 : ∀ m, 0 ≤ wf m := by
    intro m
    show 0 ≤ (if m = 1 ∨ m = L then (1 : ℝ) / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1)
    split_ifs <;> norm_num
  have hwf1 : ∀ m, wf m ≤ 1 := by
    intro m
    show (if m = 1 ∨ m = L then (1 : ℝ) / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1) ≤ 1
    split_ifs <;> norm_num
  have hth0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ th k := by
    intro k hk
    show 0 ≤ (if Nat.Prime k then Real.log (k : ℝ) else 0)
    by_cases hp : Nat.Prime k
    · rw [if_pos hp]
      exact Real.log_nonneg (by exact_mod_cast hk)
    · rw [if_neg hp]
  have hth : ∀ k : ℕ, 1 ≤ k → k ≤ N → th k ≤ Real.log (N : ℝ) := by
    intro k hk hkN
    show (if Nat.Prime k then Real.log (k : ℝ) else 0) ≤ Real.log (N : ℝ)
    by_cases hp : Nat.Prime k
    · rw [if_pos hp]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hkN)
    · rw [if_neg hp]
      exact hlogN
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    show 0 ≤ Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2
    positivity
  have hw1 : ∀ k, w k ≤ 1 := by
    intro k
    show Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 ≤ 1
    nlinarith [Real.sin_le_one (Real.pi * (k : ℝ) / (N : ℝ)),
      Real.neg_one_le_sin (Real.pi * (k : ℝ) / (N : ℝ))]
  have hcntnn : ∀ M : ℕ, 0 ≤ cnt M := by
    intro M
    show 0 ≤ ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
    refine Finset.sum_nonneg (fun n hn => ?_)
    have hn' := Finset.mem_Ico.mp hn
    exact mul_nonneg (mul_nonneg (mul_nonneg (hth0 n hn'.1) (hth0 (M - n) (by omega)))
      (hw0 n)) (hw0 (M - n))
  have hcnt0 : ∀ M : ℕ, (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ M = p + q) → cnt M = 0 := by
    intro M hM
    show ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n) = 0
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have hn' := Finset.mem_Ico.mp hn
    by_cases hp : Nat.Prime n
    · by_cases hq : Nat.Prime (M - n)
      · exfalso
        exact hM ⟨n, M - n, hp, hq, by omega⟩
      · have hz : th (M - n) = 0 := by
          show (if Nat.Prime (M - n) then Real.log ((M - n : ℕ) : ℝ) else 0) = 0
          rw [if_neg hq]
        rw [hz]
        ring
    · have hz : th n = 0 := by
        show (if Nat.Prime n then Real.log (n : ℝ) else 0) = 0
        rw [if_neg hp]
      rw [hz]
      ring
  have hcntle : ∀ M : ℕ, M ≤ N → cnt M ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    intro M hMN
    show ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n) ≤
      (N : ℝ) * Real.log (N : ℝ) ^ 2
    have hterm : ∀ n ∈ Finset.Ico 1 M,
        th n * th (M - n) * w n * w (M - n) ≤ Real.log (N : ℝ) ^ 2 := by
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      have ha := hth n hn'.1 (by omega)
      have hb := hth (M - n) (by omega) (by omega)
      have hprod : th n * th (M - n) ≤ Real.log (N : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul ha hb (hth0 (M - n) (by omega)) hlogN
      have h1 : th n * th (M - n) * w n ≤ Real.log (N : ℝ) * Real.log (N : ℝ) * 1 :=
        mul_le_mul hprod (hw1 n) (hw0 n) (mul_nonneg hlogN hlogN)
      have h2 : th n * th (M - n) * w n * w (M - n) ≤
          Real.log (N : ℝ) * Real.log (N : ℝ) * 1 * 1 :=
        mul_le_mul h1 (hw1 (M - n)) (hw0 (M - n)) (by positivity)
      linarith [h2]
    calc ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
        ≤ (Finset.Ico 1 M).card • Real.log (N : ℝ) ^ 2 :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((Finset.Ico 1 M).card : ℝ) * Real.log (N : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
          have hcard : (Finset.Ico 1 M).card ≤ N := by rw [Nat.card_Ico]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  let term : ∀ (j : ℕ), (Fin j → Fin L) → ℝ := fun j m =>
    (∏ i, wf ((m i : ℕ) + 1) / Le) *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
  have hW : W = ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m :=
    rfl
  have hU : U = ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) *
      Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) := rfl
  have hvanish : ∀ (j : ℕ) (m : Fin j → Fin L), j ≤ 12 → 12 ≤ ∑ i, 2 ^ ((m i : ℕ)) →
      term j m = 0 := by
    intro j m hj hsum
    have hb : ∀ i, 1 ≤ (m i : ℕ) + 1 := fun _ => Nat.succ_le_succ (Nat.zero_le _)
    have h24 : 24 ≤ ∑ i : Fin j, 2 ^ ((m i : ℕ) + 1) := by
      have h2 : ∑ i : Fin j, 2 ^ ((m i : ℕ) + 1) = 2 * ∑ i : Fin j, 2 ^ ((m i : ℕ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
      omega
    obtain ⟨a, ha⟩ := Conjectures.Goldbach.LinnikTwelveUnsplitUpper_aux.twelve_repr j (fun i => (m i : ℕ) + 1) hj hb h24
    show (∏ i, wf ((m i : ℕ) + 1) / Le) *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) = 0
    by_cases hlt : ∑ i, 2 ^ ((m i : ℕ) + 1) < N
    · rw [if_pos hlt]
      have hno : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) = p + q := by
        rintro ⟨p, q, hp, hq, hpq⟩
        exact hrep ⟨p, q, hp, hq, a, by omega⟩
      rw [hcnt0 _ hno]
      ring
    · rw [if_neg hlt]
      ring
  have hbound : ∀ (j : ℕ) (m : Fin j → Fin L), (∑ i, 2 ^ ((m i : ℕ)) < 12) →
      |term j m| ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j := by
    intro j m hsum
    have hprod : 0 ≤ ∏ i, wf ((m i : ℕ) + 1) / Le ∧
        ∏ i, wf ((m i : ℕ) + 1) / Le ≤ (1 / Le) ^ j := by
      constructor
      · exact Finset.prod_nonneg (fun i _ => div_nonneg (hwf0 _) (le_of_lt hLe0))
      · calc ∏ i, wf ((m i : ℕ) + 1) / Le ≤ ∏ _i : Fin j, (1 / Le : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => div_nonneg (hwf0 _) (le_of_lt hLe0))
              (fun i _ => div_le_div_of_nonneg_right (hwf1 _) (le_of_lt hLe0))
          _ = (1 / Le : ℝ) ^ j := by simp
    have hX : |(if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then
          cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      by_cases hlt : ∑ i, 2 ^ ((m i : ℕ) + 1) < N
      · rw [if_pos hlt, abs_of_nonneg (hcntnn _)]
        exact hcntle _ (by omega)
      · rw [if_neg hlt, abs_zero]
        positivity
    show |(∏ i, wf ((m i : ℕ) + 1) / Le) *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| ≤ _
    rw [abs_mul, abs_of_nonneg hprod.1]
    calc (∏ i, wf ((m i : ℕ) + 1) / Le) *
          |(if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then
            cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)|
        ≤ (1 / Le : ℝ) ^ j * ((N : ℝ) * Real.log (N : ℝ) ^ 2) :=
          mul_le_mul hprod.2 hX (abs_nonneg _) (by positivity)
      _ = (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j := by
          rw [div_pow, one_pow]
          ring
  have hle3 : ∀ (j : ℕ) (m : Fin j → Fin L), (∑ i, 2 ^ ((m i : ℕ)) < 12) →
      ∀ i, (m i : ℕ) ≤ 3 := by
    intro j m hsum i
    have h1 : 2 ^ ((m i : ℕ)) ≤ ∑ k : Fin j, 2 ^ ((m k : ℕ)) :=
      Finset.single_le_sum (f := fun k : Fin j => 2 ^ ((m k : ℕ)))
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (m i : ℕ) < 4 := by
      by_contra hge
      have hge' : 4 ≤ (m i : ℕ) := by omega
      have h3 : 16 ≤ 2 ^ ((m i : ℕ)) := by
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ ((m i : ℕ)) := Nat.pow_le_pow_right (by norm_num) hge'
      omega
    omega
  have hinner : ∀ (j : ℕ), j ≤ 12 →
      |∑ m : (Fin j → Fin L), term j m| ≤
        (bad j : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j) := by
    intro j hj
    let S : Finset (Fin j → Fin L) :=
      Finset.univ.filter (fun m => ∑ i, 2 ^ ((m i : ℕ)) < 12)
    have hsumS : ∑ m : (Fin j → Fin L), term j m = ∑ m ∈ S, term j m := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun m _ hnot => ?_)
      have h12 : 12 ≤ ∑ i, 2 ^ ((m i : ℕ)) := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_le.mp hlt⟩)
      exact hvanish j m hj h12
    have hcard : S.card ≤ bad j := by
      show S.card ≤ ((Finset.univ : Finset (Fin j → Fin 4)).filter
        (fun f => ∑ i, 2 ^ ((f i : ℕ)) < 12)).card
      let F : (Fin j → Fin L) → (Fin j → Fin 4) :=
        fun m i => ⟨min (m i : ℕ) 3, by omega⟩
      refine Finset.card_le_card_of_injOn F ?_ ?_
      · intro m hm
        have hm' : ∑ i, 2 ^ ((m i : ℕ)) < 12 := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hF : ∀ i, (F m i : ℕ) = (m i : ℕ) := fun i => by
          show min (m i : ℕ) 3 = (m i : ℕ)
          exact Nat.min_eq_left (hle3 j m hm' i)
        simp_rw [hF]
        exact hm'
      · intro m₁ hm₁ m₂ hm₂ hF
        have h1 : ∑ i, 2 ^ ((m₁ i : ℕ)) < 12 := (Finset.mem_filter.mp hm₁).2
        have h2 : ∑ i, 2 ^ ((m₂ i : ℕ)) < 12 := (Finset.mem_filter.mp hm₂).2
        funext i
        have hval : (F m₁ i : ℕ) = (F m₂ i : ℕ) := congrArg (fun g => (g i : ℕ)) hF
        have e1 : (F m₁ i : ℕ) = (m₁ i : ℕ) := by
          show min (m₁ i : ℕ) 3 = (m₁ i : ℕ)
          exact Nat.min_eq_left (hle3 j m₁ h1 i)
        have e2 : (F m₂ i : ℕ) = (m₂ i : ℕ) := by
          show min (m₂ i : ℕ) 3 = (m₂ i : ℕ)
          exact Nat.min_eq_left (hle3 j m₂ h2 i)
        exact Fin.ext (by omega)
    rw [hsumS]
    calc |∑ m ∈ S, term j m| ≤ ∑ m ∈ S, |term j m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.card • ((N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j) :=
          Finset.sum_le_card_nsmul _ _ _ (fun m hm => hbound j m (Finset.mem_filter.mp hm).2)
      _ = (S.card : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j) := by simp [nsmul_eq_mul]
      _ ≤ (bad j : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hzero : ∑ m : (Fin (12 - 0) → Fin L), term (12 - 0) m = 0 := by
    refine Finset.sum_eq_zero (fun m _ => hvanish 12 m (le_refl 12) ?_)
    have h12 : 12 ≤ ∑ i : Fin 12, 2 ^ ((m i : ℕ)) := by
      calc (12 : ℕ) = ∑ _i : Fin 12, 1 := by simp
        _ ≤ ∑ i : Fin 12, 2 ^ ((m i : ℕ)) :=
            Finset.sum_le_sum (fun i _ => Nat.one_le_two_pow)
    exact h12
  have htermW : ∀ r ∈ Finset.range (d + 1),
      |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| ≤
        |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) := by
    intro r hr
    have hr1 : r ≤ d := by have := Finset.mem_range.mp hr; omega
    by_cases h0 : r = 0
    · subst h0
      rw [hzero, mul_zero, abs_zero]
      have : (0 : ℝ) < Le ^ (12 - 0) := by positivity
      positivity
    · have hj : 12 - r ≤ 12 := by omega
      rw [abs_mul]
      calc |c r| * |∑ m : (Fin (12 - r) → Fin L), term (12 - r) m|
          ≤ |c r| * ((bad (12 - r) : ℝ) *
              ((N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r))) :=
            mul_le_mul_of_nonneg_left (hinner (12 - r) hj) (abs_nonneg _)
        _ = |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) := by
            ring
  have hset : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hstep1 : |W| ≤ ∑ r ∈ Finset.range (d + 1),
      |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := by
    rw [hW]
    exact Finset.abs_sum_le_sum_abs _ _
  have hstep2 : (∑ r ∈ Finset.range (d + 1),
      |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m|) =
      |c 0 * ∑ m : (Fin (12 - 0) → Fin L), term (12 - 0) m| +
        ∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := by
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hstep3 : |c 0 * ∑ m : (Fin (12 - 0) → Fin L), term (12 - 0) m| +
        ∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| =
      ∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := by
    rw [hzero, mul_zero, abs_zero, zero_add]
  have hstep4 : (∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m|) ≤
      ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) :=
    Finset.sum_le_sum (fun r hr => htermW r (by
      have := Finset.mem_Icc.mp hr
      exact Finset.mem_range.mpr (by omega)))
  calc |W| ≤ ∑ r ∈ Finset.range (d + 1),
        |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := hstep1
    _ = |c 0 * ∑ m : (Fin (12 - 0) → Fin L), term (12 - 0) m| +
        ∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := hstep2
    _ = ∑ r ∈ Finset.Icc 1 d, |c r * ∑ m : (Fin (12 - r) → Fin L), term (12 - r) m| := hstep3
    _ ≤ ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) := hstep4
    _ = U := hU.symm


import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge

namespace LinnikTwelveLowRange

open MeasureTheory Set Filter Complex Chebyshev Finset GoldbachShortInterval
open scoped BigOperators Topology Interval Pointwise

/-! ### Section 1: Binary popcount and splitting into twelve powers of two -/

def popCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popCount ((n + 1) / 2)

lemma popCount_zero : popCount 0 = 0 := by
  simp [popCount]

lemma popCount_two_mul (n : ℕ) : popCount (2 * n) = popCount n := by
  cases n with
  | zero => simp [popCount]
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, popCount]
    have hm : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hd : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    rw [hm, hd, zero_add]

lemma popCount_two_mul_add_one (n : ℕ) : popCount (2 * n + 1) = popCount n + 1 := by
  rw [popCount]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [hm, hd, add_comm]

lemma popCount_add_mul_pow_two : ∀ (a c t : ℕ), t < 2 ^ a →
    popCount (2 ^ a * c + t) = popCount c + popCount t := by
  intro a
  induction a with
  | zero =>
    intro c t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [popCount_zero]
  | succ a ih =>
    intro c t ht
    have hq : t / 2 < 2 ^ a := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have ht_eq : t = 2 * (t / 2) := by omega
      have hpow : 2 ^ (a + 1) * c + t = 2 * (2 ^ a * c + t / 2) := by
        rw [pow_succ']
        ring_nf
        omega
      rw [hpow, popCount_two_mul, ih c (t / 2) hq]
      conv_rhs => rw [ht_eq, popCount_two_mul]
    · have ht_eq : t = 2 * (t / 2) + 1 := by omega
      have hpow : 2 ^ (a + 1) * c + t = 2 * (2 ^ a * c + t / 2) + 1 := by
        rw [pow_succ']
        ring_nf
        omega
      rw [hpow, popCount_two_mul_add_one, ih c (t / 2) hq]
      conv_rhs => rw [ht_eq, popCount_two_mul_add_one]
      omega

lemma exists_pow2_list_of_popCount (m : ℕ) :
    ∃ l : List ℕ, l.length = popCount m ∧ (l.map (fun k => 2 ^ k)).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨[], by simp [popCount_zero], rfl⟩
    | succ m' =>
      have hlt : (m' + 1) / 2 < m' + 1 := by omega
      obtain ⟨l, hlen, hsum⟩ := ih ((m' + 1) / 2) hlt
      have hmap : ((l.map (fun k => k + 1)).map (fun k => 2 ^ k)).sum =
          2 * (l.map (fun k => 2 ^ k)).sum := by
        clear ih hlen hsum hlt m'
        induction l with
        | nil => simp
        | cons x xs ihs =>
          simp only [List.map_cons, List.sum_cons, pow_succ', ihs]
          ring
      have hmod : (m' + 1) % 2 = 0 ∨ (m' + 1) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · refine ⟨l.map (fun k => k + 1), ?_, ?_⟩
        · rw [List.length_map, hlen]
          have hm : m' + 1 = 2 * ((m' + 1) / 2) := by omega
          conv_rhs => rw [hm, popCount_two_mul]
        · rw [hmap, hsum]
          omega
      · refine ⟨0 :: l.map (fun k => k + 1), ?_, ?_⟩
        · rw [List.length_cons, List.length_map, hlen]
          have hm : m' + 1 = 2 * ((m' + 1) / 2) + 1 := by omega
          conv_rhs => rw [hm, popCount_two_mul_add_one]
        · simp only [List.map_cons, List.sum_cons, pow_zero, hmap, hsum]
          omega

lemma split_pow2_list_step : ∀ (d : ℕ) (l : List ℕ),
    l.length + d ≤ (l.map (fun e => 2 ^ e)).sum →
    ∃ l' : List ℕ, l'.length = l.length + d ∧
      (l'.map (fun e => 2 ^ e)).sum = (l.map (fun e => 2 ^ e)).sum := by
  intro d
  induction d with
  | zero =>
    intro l _
    exact ⟨l, by simp, rfl⟩
  | succ d ih =>
    intro l hsum
    have hex : ∃ e ∈ l, 0 < e := by
      by_contra hall
      push Not at hall
      have hle : (l.map (fun e => 2 ^ e)).sum = l.length := by
        clear ih hsum
        induction l with
        | nil => simp
        | cons x xs ihs =>
          have hx0 : x = 0 := Nat.eq_zero_of_le_zero (hall x (by simp))
          have hxs : ∀ y ∈ xs, y ≤ 0 := fun y hy => hall y (by simp [hy])
          simp [hx0, ihs hxs]
          omega
      omega
    obtain ⟨e, he_mem, he_pos⟩ := hex
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he_mem
    let l_next := l₁ ++ (e - 1) :: (e - 1) :: l₂
    have hlen_next : l_next.length = (l₁ ++ e :: l₂).length + 1 := by
      simp [l_next]
      omega
    have hsum_next : (l_next.map (fun k => 2 ^ k)).sum =
        ((l₁ ++ e :: l₂).map (fun k => 2 ^ k)).sum := by
      simp only [l_next, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h2 : 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e := by
        have he1 : e = (e - 1) + 1 := by omega
        conv_rhs => rw [he1, pow_succ']
        ring
      omega
    obtain ⟨l', hl'len, hl'sum⟩ := ih l_next (by omega)
    exact ⟨l', by omega, hl'sum.trans hsum_next⟩

lemma list_map_sum_eq_fin_sum (f : ℕ → ℕ) : ∀ (l : List ℕ),
    (l.map f).sum = ∑ i : Fin l.length, f (l[i.1]'i.2) := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    have h := Fin.sum_univ_succ (n := xs.length) (fun i : Fin (xs.length + 1) => f ((x :: xs)[i.1]'i.2))
    simpa [List.length_cons] using h

lemma two_mul_eq_sum_twelve_pow2 {m : ℕ} (hm : 12 ≤ m) (hp : popCount m ≤ 12) :
    ∃ a : Fin 12 → ℕ, 2 * m = ∑ i : Fin 12, 2 ^ (a i + 1) := by
  obtain ⟨l, hlen, hsum⟩ := exists_pow2_list_of_popCount m
  obtain ⟨l', hl'len, hl'sum⟩ := split_pow2_list_step (12 - l.length) l (by omega)
  have hl'12 : l'.length = 12 := by omega
  have hsum' : (l'.map (fun e => 2 ^ e)).sum = m := hl'sum.trans hsum
  refine ⟨fun i => l'[i.1]'(by omega), ?_⟩
  have hfin : ∑ i : Fin 12, 2 ^ (l'[i.1]'(by omega)) = (l'.map (fun e => 2 ^ e)).sum := by
    rw [list_map_sum_eq_fin_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i j _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => rfl)
  calc
    2 * m = 2 * ∑ i : Fin 12, 2 ^ (l'[i.1]'(by omega)) := by rw [hfin, hsum']
    _ = ∑ i : Fin 12, 2 * 2 ^ (l'[i.1]'(by omega)) := by rw [Finset.mul_sum]
    _ = ∑ i : Fin 12, 2 ^ (l'[i.1]'(by omega) + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']

/-! ### Section 2: Exact modulo-three count of high-popcount shifts in [12, 90112) -/

def dpStep (tab : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let get (k : ℕ) : ℕ × ℕ × ℕ := tab.getD k (0, 0, 0)
  (List.range 18).map fun k =>
    let (a0, a1, a2) := get k
    if k = 0 then (a0, a2, a1)
    else
      let (b0, b1, b2) := get (k - 1)
      (a0 + b1, a2 + b0, a1 + b2)

def dpInit : List (ℕ × ℕ × ℕ) :=
  (1, 0, 0) :: List.replicate 17 (0, 0, 0)

def dpTable : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => dpInit
  | n + 1 => dpStep (dpTable n)

def dpVal (n k r : ℕ) : ℕ :=
  let (c0, c1, c2) := (dpTable n).getD k (0, 0, 0)
  match r with
  | 0 => c0
  | 1 => c1
  | _ => c2

lemma dpVal_zero (k r : ℕ) (hr : r < 3) :
    dpVal 0 k r = if k = 0 ∧ r = 0 then 1 else 0 := by
  cases k with
  | zero =>
    interval_cases r <;> rfl
  | succ k =>
    have hget : dpInit.getD (k + 1) (0, 0, 0) = (0, 0, 0) := by
      simp only [dpInit, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      by_cases hk : k < 17
      · rw [List.getElem?_replicate, ite_eq_left hk]; rfl
      · rw [List.getElem?_replicate, ite_eq_right hk]; rfl
    simp only [dpVal, dpTable, hget]
    interval_cases r <;> simp

lemma dpVal_succ (n k r : ℕ) (hk : k < 18) (hr : r < 3) :
    dpVal (n + 1) k r =
      dpVal n k ((2 * r) % 3) +
        if k = 0 then 0 else dpVal n (k - 1) ((2 * r + 1) % 3) := by
  have hstep : (dpTable (n + 1)).getD k (0, 0, 0) =
      let (a0, a1, a2) := (dpTable n).getD k (0, 0, 0)
      if k = 0 then (a0, a2, a1)
      else
        let (b0, b1, b2) := (dpTable n).getD (k - 1) (0, 0, 0)
        (a0 + b1, a2 + b0, a1 + b2) := by
    simp only [dpTable, dpStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
  simp only [dpVal, hstep]
  rcases h1 : (dpTable n).getD k (0, 0, 0) with ⟨a0, a1, a2⟩
  by_cases hk0 : k = 0
  · subst hk0
    interval_cases r <;> rfl
  · rcases h2 : (dpTable n).getD (k - 1) (0, 0, 0) with ⟨b0, b1, b2⟩
    simp only [hk0, ↓reduceIte]
    interval_cases r <;> rfl

lemma card_range_pow2_popCount_mod3 : ∀ (n k r : ℕ), n ≤ 17 → k < 18 → r < 3 →
    ((Finset.range (2 ^ n)).filter (fun m => popCount m = k ∧ m % 3 = r)).card =
      dpVal n k r := by
  intro n
  induction n with
  | zero =>
    intro k r _ _ hr
    rw [dpVal_zero k r hr]
    have h1 : Finset.range (2 ^ 0) = {0} := by decide
    rw [h1, Finset.filter_singleton]
    by_cases h : k = 0 ∧ r = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [popCount_zero]
    · have hne : ¬ (popCount 0 = k ∧ 0 % 3 = r) := by
        rw [popCount_zero]; omega
      simp [hne, h]
  | succ n ih =>
    intro k r hn hk hr
    rw [dpVal_succ n k r hk hr]
    let S := (Finset.range (2 ^ (n + 1))).filter (fun m => popCount m = k ∧ m % 3 = r)
    let Se := (Finset.range (2 ^ n)).filter
      (fun q => popCount q = k ∧ q % 3 = (2 * r) % 3)
    let So := (Finset.range (2 ^ n)).filter
      (fun q => popCount q + 1 = k ∧ q % 3 = (2 * r + 1) % 3)
    have hdecomp : S = Se.image (fun q => 2 * q) ∪ So.image (fun q => 2 * q + 1) := by
      ext m
      simp only [S, Se, So, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hm, hpk, hmr⟩
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
        · left
          refine ⟨m / 2, ⟨by omega, ?_, ?_⟩, by omega⟩
          · have : m = 2 * (m / 2) := by omega
            rwa [this, popCount_two_mul] at hpk
          · omega
        · right
          refine ⟨m / 2, ⟨by omega, ?_, ?_⟩, by omega⟩
          · have : m = 2 * (m / 2) + 1 := by omega
            rwa [this, popCount_two_mul_add_one] at hpk
          · omega
      · rintro (⟨q, ⟨hq, hpk, hqr⟩, rfl⟩ | ⟨q, ⟨hq, hpk, hqr⟩, rfl⟩)
        · refine ⟨by rw [pow_succ']; omega, ?_, ?_⟩
          · rw [popCount_two_mul]; exact hpk
          · omega
        · refine ⟨by rw [pow_succ']; omega, ?_, ?_⟩
          · rw [popCount_two_mul_add_one]; exact hpk
          · omega
    have hdisj : Disjoint (Se.image (fun q => 2 * q)) (So.image (fun q => 2 * q + 1)) := by
      rw [Finset.disjoint_left]
      intro m hme hmo
      simp only [Finset.mem_image] at hme hmo
      obtain ⟨q₁, _, rfl⟩ := hme
      obtain ⟨q₂, _, hq⟩ := hmo
      omega
    have hcard : S.card = Se.card + So.card := by
      rw [hdecomp, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_image_of_injective _ (fun a b h => by omega)]
    have hSe : Se.card = dpVal n k ((2 * r) % 3) :=
      ih k ((2 * r) % 3) (by omega) hk (by omega)
    have hSo : So.card = if k = 0 then 0 else dpVal n (k - 1) ((2 * r + 1) % 3) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hemp : So = ∅ := by
          ext q; simp [So]
        simp [hemp]
      · simp only [hk0, ↓reduceIte]
        have hSo_eq : So = (Finset.range (2 ^ n)).filter
            (fun q => popCount q = k - 1 ∧ q % 3 = (2 * r + 1) % 3) := by
          ext q
          simp only [So, Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
        rw [hSo_eq]
        exact ih (k - 1) ((2 * r + 1) % 3) (by omega) (by omega) (by omega)
    simpa only [S, hSe, hSo] using hcard

lemma popCount_le_of_lt_pow2 : ∀ (n m : ℕ), m < 2 ^ n → popCount m ≤ n := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    simp [hm0, popCount_zero]
  | succ n ih =>
    intro m hm
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have hq : m / 2 < 2 ^ n := by omega
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · have : m = 2 * (m / 2) := by omega
      rw [this, popCount_two_mul]
      exact (ih (m / 2) hq).trans (Nat.le_succ n)
    · have : m = 2 * (m / 2) + 1 := by omega
      rw [this, popCount_two_mul_add_one]
      exact Nat.succ_le_succ (ih (m / 2) hq)

lemma card_range_pow2_ge_popCount_mod3 (n minOnes r : ℕ) (hn : n ≤ 17) (hr : r < 3) :
    ((Finset.range (2 ^ n)).filter (fun m => minOnes ≤ popCount m ∧ m % 3 = r)).card =
      ∑ k ∈ Finset.Icc minOnes n, dpVal n k r := by
  have hbi : (Finset.range (2 ^ n)).filter (fun m => minOnes ≤ popCount m ∧ m % 3 = r) =
      (Finset.Icc minOnes n).biUnion
        (fun k => (Finset.range (2 ^ n)).filter (fun m => popCount m = k ∧ m % 3 = r)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hge, hmr⟩
      exact ⟨popCount m, ⟨hge, popCount_le_of_lt_pow2 n m hm⟩, hm, rfl, hmr⟩
    · rintro ⟨k, ⟨hge, _⟩, hm, rfl, hmr⟩
      exact ⟨hm, hge, hmr⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact card_range_pow2_popCount_mod3 n k r hn (by omega) hr
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hi hj
    simp only [Finset.mem_filter] at hi hj
    exact hij (hi.2.1.symm.trans hj.2.1)

def badSet : Finset ℕ := (Finset.Ico 12 90112).filter (fun m => 13 ≤ popCount m)

lemma dp_total_mod3_le (r : ℕ) (hr : r < 3) :
    (∑ k ∈ Finset.Icc 13 16, dpVal 16 k r) +
      (∑ k ∈ Finset.Icc 12 14, dpVal 14 k ((r + 2) % 3)) +
      (∑ k ∈ Finset.Icc 11 13, dpVal 13 k ((r + 1) % 3)) ≤ 337 := by
  interval_cases r <;> decide

lemma popCount_four : popCount 4 = 1 := by
  have h : 4 = 2 * (2 * 1) := rfl
  rw [h, popCount_two_mul, popCount_two_mul]
  have h1 : 1 = 2 * 0 + 1 := rfl
  rw [h1, popCount_two_mul_add_one, popCount_zero]

lemma popCount_ten : popCount 10 = 2 := by
  have h : 10 = 2 * (2 * (2 * 1) + 1) := rfl
  rw [h, popCount_two_mul, popCount_two_mul_add_one, popCount_two_mul]
  have h1 : 1 = 2 * 0 + 1 := rfl
  rw [h1, popCount_two_mul_add_one, popCount_zero]

lemma card_badSet_mod3 (r : ℕ) (hr : r < 3) :
    (badSet.filter (fun m => m % 3 = r)).card ≤ 337 := by
  let S0 := (Finset.range (2 ^ 16)).filter (fun m => 13 ≤ popCount m ∧ m % 3 = r)
  let S1 := (Finset.range (2 ^ 14)).filter
    (fun t => 12 ≤ popCount t ∧ t % 3 = (r + 2) % 3)
  let S2 := (Finset.range (2 ^ 13)).filter
    (fun t => 11 ≤ popCount t ∧ t % 3 = (r + 1) % 3)
  have hsub : badSet.filter (fun m => m % 3 = r) ⊆
      S0 ∪ (S1.image (fun t => 2 ^ 16 + t) ∪ S2.image (fun t => 2 ^ 16 + 2 ^ 14 + t)) := by
    intro m hm
    simp only [badSet, Finset.mem_filter, Finset.mem_Ico] at hm
    obtain ⟨⟨⟨_, hmhi⟩, hpop⟩, hmr⟩ := hm
    simp only [Finset.mem_union, Finset.mem_image, S0, S1, S2, Finset.mem_filter, Finset.mem_range]
    by_cases h1 : m < 2 ^ 16
    · left; exact ⟨h1, hpop, hmr⟩
    · by_cases h2 : m < 2 ^ 16 + 2 ^ 14
      · right; left
        refine ⟨m - 2 ^ 16, ⟨by omega, ?_, ?_⟩, by omega⟩
        · have hm_eq : m = 2 ^ 14 * 4 + (m - 2 ^ 16) := by omega
          have hpc := popCount_add_mul_pow_two 14 4 (m - 2 ^ 16) (by omega)
          rw [← hm_eq, popCount_four] at hpc
          omega
        · omega
      · right; right
        refine ⟨m - (2 ^ 16 + 2 ^ 14), ⟨by omega, ?_, ?_⟩, by omega⟩
        · have hm_eq : m = 2 ^ 13 * 10 + (m - (2 ^ 16 + 2 ^ 14)) := by omega
          have hpc := popCount_add_mul_pow_two 13 10 (m - (2 ^ 16 + 2 ^ 14)) (by omega)
          rw [← hm_eq, popCount_ten] at hpc
          omega
        · omega
  have hcard : (badSet.filter (fun m => m % 3 = r)).card ≤ S0.card + S1.card + S2.card := by
    calc
      (badSet.filter (fun m => m % 3 = r)).card
        ≤ (S0 ∪ (S1.image (fun t => 2 ^ 16 + t) ∪
            S2.image (fun t => 2 ^ 16 + 2 ^ 14 + t))).card := Finset.card_le_card hsub
      _ ≤ S0.card + (S1.image (fun t => 2 ^ 16 + t) ∪
            S2.image (fun t => 2 ^ 16 + 2 ^ 14 + t)).card := Finset.card_union_le _ _
      _ ≤ S0.card + ((S1.image (fun t => 2 ^ 16 + t)).card +
            (S2.image (fun t => 2 ^ 16 + 2 ^ 14 + t)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S0.card + (S1.card + S2.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ = S0.card + S1.card + S2.card := by omega
  have hS0 : S0.card = ∑ k ∈ Finset.Icc 13 16, dpVal 16 k r :=
    card_range_pow2_ge_popCount_mod3 16 13 r (by omega) hr
  have hS1 : S1.card = ∑ k ∈ Finset.Icc 12 14, dpVal 14 k ((r + 2) % 3) :=
    card_range_pow2_ge_popCount_mod3 14 12 ((r + 2) % 3) (by omega) (by omega)
  have hS2 : S2.card = ∑ k ∈ Finset.Icc 11 13, dpVal 13 k ((r + 1) % 3) :=
    card_range_pow2_ge_popCount_mod3 13 11 ((r + 1) % 3) (by omega) (by omega)
  calc
    (badSet.filter (fun m => m % 3 = r)).card ≤ S0.card + S1.card + S2.card := hcard
    _ ≤ 337 := by rw [hS0, hS1, hS2]; exact dp_total_mod3_le r hr

/-! ### Section 3: Integer sumset lower bound and modulo-three pigeonhole -/

lemma card_add_ge_sum_sub_one {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  let U := B.image (fun b => a₀ + b)
  let V := A.image (fun a => a + b₁)
  have hU : U ⊆ A + B := by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.add_mem_add (Finset.min'_mem A hA) hb
  have hV : V ⊆ A + B := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.add_mem_add ha (Finset.max'_mem B hB)
  have hinter : U ∩ V ⊆ {a₀ + b₁} := by
    intro s hs
    rw [Finset.mem_inter] at hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs.1
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hs.2
    have ha0 : a₀ ≤ a := Finset.min'_le A a ha
    have hb1 : b ≤ b₁ := Finset.le_max' B b hb
    rw [Finset.mem_singleton]
    omega
  have hcardU : U.card = B.card :=
    Finset.card_image_of_injective _ (fun x y h => by omega)
  have hcardV : V.card = A.card :=
    Finset.card_image_of_injective _ (fun x y h => by omega)
  have hcardInter : (U ∩ V).card ≤ 1 :=
    (Finset.card_le_card hinter).trans (by simp)
  have hcardUnion : (U ∪ V).card ≤ (A + B).card :=
    Finset.card_le_card (Finset.union_subset hU hV)
  have hinc := Finset.card_union_add_card_inter U V
  omega

lemma prime_pairs_card_le_676 {N : ℕ} (hNeven : Even N) {P₁ P₂ : Finset ℕ}
    (hP₁ne : P₁.Nonempty) (hP₂ne : P₂.Nonempty)
    (hP₁ : ∀ p ∈ P₁, p.Prime ∧ 3 < p) (hP₂ : ∀ q ∈ P₂, q.Prime ∧ 3 < q)
    (hbad : ∀ p ∈ P₁, ∀ q ∈ P₂,
      p + q ≤ N ∧ (N - (p + q)) / 2 ∈ badSet) :
    P₁.card + P₂.card ≤ 676 := by
  have pick_half : ∀ (P : Finset ℕ), P.Nonempty → (∀ p ∈ P, p.Prime ∧ 3 < p) →
      ∃ (r : ℕ) (Q : Finset ℕ), (r = 1 ∨ r = 2) ∧ Q ⊆ P ∧ Q.Nonempty ∧
        (∀ p ∈ Q, p % 3 = r) ∧ P.card ≤ 2 * Q.card := by
    intro P hPne hP
    let Q₁ := P.filter (fun p => p % 3 = 1)
    let Q₂ := P.filter (fun p => p % 3 = 2)
    have hcov : P ⊆ Q₁ ∪ Q₂ := by
      intro p hp
      obtain ⟨hpr, hgt⟩ := hP p hp
      have hndvd : ¬ 3 ∣ p := by
        intro hd
        have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp hd |>.symm
        omega
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
        have : p % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
        omega
      simp only [Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
      rcases hmod with h1 | h2
      · left; exact ⟨hp, h1⟩
      · right; exact ⟨hp, h2⟩
    have hsum : P.card ≤ Q₁.card + Q₂.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le Q₁ Q₂)
    by_cases hcmp : Q₂.card ≤ Q₁.card
    · refine ⟨1, Q₁, Or.inl rfl, Finset.filter_subset _ _, ?_,
        fun p hp => (Finset.mem_filter.mp hp).2, by omega⟩
      have hpos : 0 < P.card := Finset.Nonempty.card_pos hPne
      exact Finset.card_pos.mp (by omega)
    · refine ⟨2, Q₂, Or.inr rfl, Finset.filter_subset _ _, ?_,
        fun p hp => (Finset.mem_filter.mp hp).2, by omega⟩
      have hpos : 0 < P.card := Finset.Nonempty.card_pos hPne
      exact Finset.card_pos.mp (by omega)
  obtain ⟨r₁, Q₁, hr₁, hQ₁sub, hQ₁ne, hQ₁mod, hQ₁card⟩ := pick_half P₁ hP₁ne hP₁
  obtain ⟨r₂, Q₂, hr₂, hQ₂sub, hQ₂ne, hQ₂mod, hQ₂card⟩ := pick_half P₂ hP₂ne hP₂
  let c : ℕ := (2 * (N + 6 - (r₁ + r₂))) % 3
  have hc : c < 3 := Nat.mod_lt _ (by decide)
  have himg : (Q₁ + Q₂).image (fun s => (N - s) / 2) ⊆
      badSet.filter (fun m => m % 3 = c) := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hs
    have hp' := hQ₁sub hp
    have hq' := hQ₂sub hq
    obtain ⟨hle, hmbad⟩ := hbad p hp' q hq'
    refine Finset.mem_filter.mpr ⟨hmbad, ?_⟩
    have hp_odd : Odd p := (hP₁ p hp').1.odd_of_ne_two (by have := (hP₁ p hp').2; omega)
    have hq_odd : Odd q := (hP₂ q hq').1.odd_of_ne_two (by have := (hP₂ q hq').2; omega)
    obtain ⟨kN, hkN⟩ := hNeven
    obtain ⟨kp, hkp⟩ := hp_odd
    obtain ⟨kq, hkq⟩ := hq_odd
    have hpm := hQ₁mod p hp
    have hqm := hQ₂mod q hq
    dsimp only [c]
    omega
  have hinj : Set.InjOn (fun s => (N - s) / 2) (↑(Q₁ + Q₂) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hs₁)
    obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hs₂)
    have hle₁ := (hbad p₁ (hQ₁sub hp₁) q₁ (hQ₂sub hq₁)).1
    have hle₂ := (hbad p₂ (hQ₁sub hp₂) q₂ (hQ₂sub hq₂)).1
    have hp₁o : Odd p₁ := (hP₁ p₁ (hQ₁sub hp₁)).1.odd_of_ne_two
      (by have := (hP₁ p₁ (hQ₁sub hp₁)).2; omega)
    have hq₁o : Odd q₁ := (hP₂ q₁ (hQ₂sub hq₁)).1.odd_of_ne_two
      (by have := (hP₂ q₁ (hQ₂sub hq₁)).2; omega)
    have hp₂o : Odd p₂ := (hP₁ p₂ (hQ₁sub hp₂)).1.odd_of_ne_two
      (by have := (hP₁ p₂ (hQ₁sub hp₂)).2; omega)
    have hq₂o : Odd q₂ := (hP₂ q₂ (hQ₂sub hq₂)).1.odd_of_ne_two
      (by have := (hP₂ q₂ (hQ₂sub hq₂)).2; omega)
    obtain ⟨kN, hkN⟩ := hNeven
    obtain ⟨kp1, hkp1⟩ := hp₁o
    obtain ⟨kq1, hkq1⟩ := hq₁o
    obtain ⟨kp2, hkp2⟩ := hp₂o
    obtain ⟨kq2, hkq2⟩ := hq₂o
    dsimp only at heq
    omega
  have hsumset : (Q₁ + Q₂).card ≤ 337 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (card_badSet_mod3 c hc)
  have hlow := card_add_ge_sum_sub_one hQ₁ne hQ₂ne
  omega

/-! ### Section 4: Re-centered weighted energy upper bound on [x/100, x] -/

noncomputable def Kweight (x y : ℝ) : ℝ :=
  if y ≤ x / 2 then 1 else (x / (2 * y)) ^ 4

lemma Kweight_nonneg {x y : ℝ} : 0 ≤ Kweight x y := by
  unfold Kweight
  split_ifs
  · norm_num
  · positivity

lemma Kweight_le_one {x y : ℝ} (hx : 0 < x) : Kweight x y ≤ 1 := by
  unfold Kweight
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hypos : 0 < y := by linarith
    have hdiv : x / (2 * y) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hnn : 0 ≤ x / (2 * y) := by positivity
    simpa using pow_le_pow_left₀ hnn hdiv 4

lemma continuousOn_Kweight {x : ℝ} (hx : 0 < x) :
    ContinuousOn (Kweight x) (Ici (1 : ℝ)) := by
  have heq : EqOn (Kweight x) (fun y => min 1 ((x / (2 * y)) ^ 4)) (Ici (1 : ℝ)) := by
    intro y hy
    have hypos : 0 < y := by linarith [Set.mem_Ici.mp hy]
    unfold Kweight
    split_ifs with h
    · symm
      apply min_eq_left
      have hge : 1 ≤ x / (2 * y) := (one_le_div (by positivity)).2 (by linarith)
      simpa using one_le_pow₀ hge
    · push Not at h
      symm
      apply min_eq_right
      have hle : x / (2 * y) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      simpa using pow_le_pow_left₀ (by positivity) hle 4
  have hpow : ContinuousOn (fun y : ℝ => (x / (2 * y)) ^ 4) (Ici (1 : ℝ)) := by
    refine ContinuousOn.pow ?_ 4
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id) ?_
    intro y hy
    have hypos : 0 < y := by linarith [Set.mem_Ici.mp hy]
    exact mul_ne_zero two_ne_zero hypos.ne'
  have hcont : ContinuousOn (fun y : ℝ => min (1 : ℝ) ((x / (2 * y)) ^ 4)) (Ici (1 : ℝ)) :=
    continuousOn_const.inf hpow
  exact hcont.congr heq

lemma centered_critical_line_energy_le {ι : Type*} (s : Finset ι) (a ρ : ι → ℂ)
    (hρ : ∀ j ∈ s, (ρ j).re = 1 / 2) {x : ℝ} (hx : 2 ≤ x) :
    (∫ y : ℝ in 1..x, Kweight x y * ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2) ≤
      (x / 2) ^ 2 * ∑ j ∈ s, ‖a j‖ ^ 2 * ∑ k ∈ s, 4 / (4 + ((ρ j).im - (ρ k).im) ^ 2) := by
  let x₀ := x / 2
  let T₁ := -Real.log x₀
  let T₂ := Real.log 2
  let φ (u : ℝ) := x₀ * Real.exp u
  let c (u : ℝ) := Real.exp (Real.log (φ u) / 2)
  let γ (j : ι) := (ρ j).im
  let phase (j : ι) := Complex.exp (I * (γ j : ℂ) * (Real.log x₀ : ℝ))
  let b (j : ι) := a j * phase j
  let P (y : ℝ) := Kweight x y * ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2
  let A (u : ℝ) := ‖∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u)‖ ^ 2
  let W (u : ℝ) := Real.exp (-2 * |u|) * A u
  have hx₀ : 1 ≤ x₀ := by dsimp [x₀]; linarith
  have hx₀pos : 0 < x₀ := by linarith
  have hT : T₁ ≤ T₂ := by
    have h1 : 0 ≤ Real.log x₀ := Real.log_nonneg hx₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [T₁, T₂]
    linarith
  have hp (u : ℝ) : 0 < φ u := mul_pos hx₀pos (Real.exp_pos _)
  have hc (u : ℝ) : c u ^ 2 = φ u := by
    dsimp only [c]
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log (hp u)]
  have hb (j : ι) : ‖b j‖ = ‖a j‖ := by simp [b, phase, Complex.norm_exp]
  have hsum_cont : Continuous (fun y : ℝ => ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2) := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (Complex.continuous_ofReal_cpow_const (by rw [hρ j hj]; norm_num))
  have hPcont : ContinuousOn P (Icc 1 x) :=
    ((continuousOn_Kweight (by linarith)).mono (fun y (hy : y ∈ Icc 1 x) => hy.1)).mul
      hsum_cont.continuousOn
  have hφ (u : ℝ) : HasDerivAt φ (φ u) u := (Real.hasDerivAt_exp u).const_mul x₀
  have hφ_maps : MapsTo φ (uIcc T₁ T₂) (Icc 1 x) := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    have hlow : 1 ≤ φ u := by
      have : Real.exp T₁ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
      have h1 : x₀ * Real.exp T₁ = 1 := by
        dsimp [T₁]; rw [Real.exp_neg, Real.exp_log hx₀pos, mul_inv_cancel₀ hx₀pos.ne']
      calc 1 = x₀ * Real.exp T₁ := h1.symm
        _ ≤ x₀ * Real.exp u := mul_le_mul_of_nonneg_left this hx₀pos.le
    have hhigh : φ u ≤ x := by
      have : Real.exp u ≤ Real.exp T₂ := Real.exp_le_exp.mpr hu.2
      have h2 : x₀ * Real.exp T₂ = x := by
        dsimp [T₂, x₀]; rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
      calc φ u = x₀ * Real.exp u := rfl
        _ ≤ x₀ * Real.exp T₂ := mul_le_mul_of_nonneg_left this hx₀pos.le
        _ = x := h2
    exact ⟨hlow, hhigh⟩
  have hφ_cont : ContinuousOn φ (uIcc T₁ T₂) :=
    (continuous_const.mul Real.continuous_exp).continuousOn
  have hchange := intervalIntegral.integral_comp_mul_deriv' (a := T₁) (b := T₂)
    (fun u _ => hφ u) hφ_cont (hPcont.mono (fun y hy => by
      obtain ⟨u, hu, rfl⟩ := hy
      exact hφ_maps hu))
  have h1 : φ T₁ = 1 := by
    dsimp [φ, T₁]; rw [Real.exp_neg, Real.exp_log hx₀pos, mul_inv_cancel₀ hx₀pos.ne']
  have h2 : φ T₂ = x := by
    dsimp [φ, T₂, x₀]; rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  rw [h1, h2] at hchange
  have hmode (u : ℝ) (j : ι) (hj : j ∈ s) :
      (φ u : ℂ) ^ (ρ j) = (c u : ℂ) * phase j * Complex.exp (I * (γ j : ℂ) * u) := by
    have hdecomp : ρ j = 1 / 2 + I * (γ j : ℂ) := by
      apply Complex.ext <;> simp [γ, hρ j hj]
    have hlog : Real.log (φ u) = Real.log x₀ + u := by
      rw [show φ u = _ from rfl, Real.log_mul hx₀pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [c, phase]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp u).ne'),
      ← Complex.ofReal_log (hp u).le, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      hdecomp, hlog]
    congr 1
    push_cast
    ring
  have hpoint (u : ℝ) (_ : u ∈ uIcc T₁ T₂) : (P ∘ φ) u * φ u = x₀ ^ 2 * W u := by
    have hsum : ∑ j ∈ s, a j * (φ u : ℂ) ^ (ρ j) =
        (c u : ℂ) * ∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hmode u j hj]; dsimp only [b]; ring
    change Kweight x (φ u) * ‖∑ j ∈ s, a j * (φ u : ℂ) ^ (ρ j)‖ ^ 2 * φ u =
      x₀ ^ 2 * (Real.exp (-2 * |u|) * A u)
    rw [hsum, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le, hc]
    change Kweight x (φ u) * (φ u * A u) * φ u = x₀ ^ 2 * (Real.exp (-2 * |u|) * A u)
    by_cases hu : u ≤ 0
    · have hle : φ u ≤ x / 2 := by
        dsimp only [φ, x₀]
        calc (x / 2) * Real.exp u ≤ (x / 2) * Real.exp 0 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hx₀pos.le
          _ = x / 2 := by simp
      have hK : Kweight x (φ u) = 1 := ite_eq_left hle
      rw [hK, abs_of_nonpos hu, show -2 * -u = u + u by ring, Real.exp_add]
      dsimp only [φ]
      ring
    · push Not at hu
      have hgt : ¬ φ u ≤ x / 2 := by
        push Not
        dsimp only [φ, x₀]
        calc x / 2 = (x / 2) * Real.exp 0 := by simp
          _ < (x / 2) * Real.exp u :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hu) hx₀pos
      have hK : Kweight x (φ u) = (x / (2 * φ u)) ^ 4 := ite_eq_right hgt
      have hdiv : x / (2 * φ u) = Real.exp (-u) := by
        dsimp only [φ, x₀]
        rw [Real.exp_neg]
        field_simp [hx₀pos.ne', (Real.exp_pos u).ne']
      rw [hK, hdiv, abs_of_pos hu]
      have hexp : (Real.exp (-u)) ^ 4 * (Real.exp u) ^ 2 = Real.exp (-2 * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      dsimp only [φ]
      calc (Real.exp (-u)) ^ 4 * (x₀ * Real.exp u * A u) * (x₀ * Real.exp u)
          = x₀ ^ 2 * ((Real.exp (-u)) ^ 4 * (Real.exp u) ^ 2) * A u := by ring
        _ = x₀ ^ 2 * (Real.exp (-2 * u) * A u) := by rw [hexp]; ring
  have hwi : Integrable W := exp_abs_energy_integrable s b γ
  change (∫ y : ℝ in 1..x, P y) ≤ _
  calc
    _ = ∫ u in T₁..T₂, (P ∘ φ) u * φ u := hchange.symm
    _ = ∫ u in T₁..T₂, x₀ ^ 2 * W u := intervalIntegral.integral_congr hpoint
    _ = x₀ ^ 2 * (∫ u in T₁..T₂, W u) := intervalIntegral.integral_const_mul _ _
    _ ≤ x₀ ^ 2 * (∫ u : ℝ, W u) := by
      rw [intervalIntegral.integral_of_le hT]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hwi (Eventually.of_forall
        (fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))) (sq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x₀)
      simpa only [hb, γ, W, A] using exp_abs_energy_le s b γ

lemma centered_smoothedZeroPolynomial_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {x δ η : ℝ} (hx : 2 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1 / 10000000000000)
    (hη : 0 < η) (hη' : η ≤ 1 / 1000) :
    (∫ y : ℝ in 1..x, Kweight x y * ‖smoothedZeroPolynomial S δ η y‖ ^ 2) ≤
      0.5562 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2 := by
  let C := zetaZeroCopies S
  let a (i : (_ : ℂ) × ℕ) := zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1
  let w (i : (_ : ℂ) × ℕ) := ∑ j ∈ C, zeroPoissonKernel (i.1.im - j.1.im)
  let A (i : (_ : ℂ) × ℕ) := zeroIncrementMajorant δ i.1.im
  have hr (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re = 1 / 2 := by
    obtain ⟨hpos, h1, hz⟩ := hS ρ hρ
    apply hRH ρ hz
    · rintro ⟨n, hn⟩
      have he := congrArg Complex.re hn
      norm_num [Complex.mul_re] at he
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h; simp [h] at h1
  have hrC (i) (hi : i ∈ C) : i.1.re = 1 / 2 := hr i.1 (Finset.mem_sigma.mp hi).1
  have heq (y : ℝ) : smoothedZeroPolynomial S δ η y = ∑ i ∈ C, a i * (y : ℂ) ^ i.1 := by
    change _ = ∑ i ∈ zetaZeroCopies S,
      (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y : ℂ) ^ ρ) i.1
    rw [sum_zetaZeroCopies S
      (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y : ℂ) ^ ρ)]
    simp only [nsmul_eq_mul, smoothedZeroPolynomial]
  have hφ := centered_critical_line_energy_le C a (fun i => i.1) hrC hx
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := Finset.sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i ∈ C) : ‖a i‖ ^ 2 ≤ 1.001 ^ 2 * A i ^ 2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖ ^ 2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001 : ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs : (∑ i ∈ C, A i ^ 2 * w i) ≤ 2.22 * δ * (Real.log (2.0001 / δ)) ^ 2 := by
    let T := 2.0001 / δ
    let P := fun k : ℕ => ((2 : ℝ) ^ (k + 1) * T / 3) * (Real.log ((2 : ℝ) ^ (k + 1) * T)) ^ 2
    have hT : 0 < T := by dsimp [T]; positivity
    have hT₂ : 2 * 10 ^ 13 ≤ T := (le_div_iff₀ hd).2 (by linarith)
    have hP (k : ℕ) :
        (∑ i ∈ C.filter (fun i => |i.1.im| ≤ (2 : ℝ) ^ (k + 1) * T), w i) ≤ P k := by
      apply poisson_weighted_count_from_rows C (fun i => i.1.im)
        (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
      exact hT₂.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))
    have hser : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * P k) := by
      have eqn : (fun k : ℕ => (1 / 4 : ℝ) ^ k * P k) = layerMajorant T := by
        funext k
        simp only [P, layerMajorant, mul_assoc]
      rw [eqn]
      exact layerMajorant_summable hT (spectral_log_lower hd hu)
    apply (spectral_increment_majorant_le_cumulative C (fun i => i.1.im) w hd hT
      (by dsimp [T]; field_simp) (fun i _ => hW i) P hP hser).trans
    simpa only [P, layerMajorant, mul_assoc, T] using spectral_layer_total hd hu
  have hb : (∑ i ∈ C, ‖a i‖ ^ 2 * w i) ≤
      1.001 ^ 2 * (2.22 * δ * (Real.log (2.0001 / δ)) ^ 2) := calc
    _ ≤ ∑ i ∈ C, 1.001 ^ 2 * (A i ^ 2 * w i) := Finset.sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  change _ ≤ (x / 2) ^ 2 * (∑ i ∈ C, ‖a i‖ ^ 2 * w i) at hφ
  apply hφ.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg (x / 2))).trans ?_)
  have hnn : 0 ≤ δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2 := by positivity
  nlinarith only [hnn]

lemma log_bounds_of_range {x : ℝ} (hxlo : (18 : ℝ) * 10 ^ 21 ≤ x) (hxhi : x ≤ (2 : ℝ) ^ 143) :
    50 ≤ Real.log x ∧ Real.log x ≤ 99.13 ∧ Real.log (2 * x) ≤ 99.82 ∧
      Real.log (2.0001 / (180200 / x)) ≤ Real.log x - 11 ∧
      0 ≤ Real.log x - 11 := by
  have hxpos : 0 < x := by linarith
  have hlog_lo : 50 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hxpos).2
    have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h50 : Real.exp 50 ≤ (2.72 : ℝ) ^ 50 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h1 50
      rw [← Real.exp_nat_mul] at this
      simpa using this
    have hnum : (2.72 : ℝ) ^ 50 ≤ (18 : ℝ) * 10 ^ 21 := by norm_num
    linarith
  have hlog2 : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have hlog_hi : Real.log x ≤ 99.13 := by
    have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ 143) := Real.log_le_log hxpos hxhi
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog2x : Real.log (2 * x) ≤ 99.82 := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have h1 : Real.log x ≤ 143 * Real.log 2 := by
      have := Real.log_le_log hxpos hxhi
      rw [Real.log_pow] at this
      simpa using this
    linarith [Real.log_two_lt_d9]
  have hlog_90000 : 11 ≤ Real.log 90000 := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 90000)).2
    have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h11 : Real.exp 11 ≤ (2.72 : ℝ) ^ 11 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h1 11
      rw [← Real.exp_nat_mul] at this
      simpa using this
    have hnum : (2.72 : ℝ) ^ 11 ≤ 90000 := by norm_num
    linarith
  have hlog_shift : Real.log (2.0001 / (180200 / x)) ≤ Real.log x - 11 := by
    have harg : 2.0001 / (180200 / x) ≤ x / 90000 := by
      rw [div_div_eq_mul_div]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    have hpos : 0 < 2.0001 / (180200 / x) := by positivity
    have h1 := Real.log_le_log hpos harg
    rw [Real.log_div hxpos.ne' (by norm_num)] at h1
    linarith
  exact ⟨hlog_lo, hlog_hi, hlog2x, hlog_shift, by linarith⟩

lemma smoothedZeroLimit_centered_error_tight {x y δ : ℝ}
    (hxlo : (18 : ℝ) * 10 ^ 21 ≤ x) (hxhi : x ≤ (2 : ℝ) ^ 143)
    (hy : x / 100 ≤ y) (hy' : y ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hZ : ∀ t : ℝ, ‖logDeriv riemannZeta (⟨-1 / 2, t⟩ : ℂ)‖ ≤ 1000 * Real.log (2 + |t|)) :
    ‖((psi ((1 + δ) * y) - psi y - δ * y : ℝ) : ℂ) + smoothedZeroLimit (1 / (4 * x)) δ y‖
      ≤ 0.09 * (Real.log x) ^ 2 := by
  let η := 1 / (4 * x)
  let E := (smoothPsi η ((1 + δ) * y) - smoothPsi η y) - (psi ((1 + δ) * y) - psi y)
  let J := (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, smoothedLeftIntegrand η δ y t
  have hx11 : (1100000000000000000 : ℝ) ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have he : |E| ≤ Real.log (2 * x + 1) := smoothPsi_increment_error hx₀ hy₀ hδ (by
    nlinarith only [mul_le_mul_of_nonneg_right hδ' hy₀.le, hy'])
  have hJ : ‖J‖ ≤ 120 := smoothedLeftIntegral_le hx11 hy hδ hZ
  have hsize : δ * y * η / 2 ≤ 1 := by
    dsimp only [η]
    rw [mul_one_div]
    have hh := mul_le_mul_of_nonneg_right hδ' hy₀.le
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨hlog_lo, _, hlog2x, _, _⟩ := log_bounds_of_range hxlo hxhi
  have hlog2x1 : Real.log (2 * x + 1) ≤ 100 := by
    have h1 : Real.log (2 * x + 1) ≤ Real.log (2 * x) + 0.1 := by
      have hsub : 2 * x + 1 ≤ (2 * x) * Real.exp 0.1 := by
        have := Real.add_one_le_exp (0.1 : ℝ)
        nlinarith
      have h2 := Real.log_le_log (by positivity : 0 < 2 * x + 1) hsub
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
      linarith
    linarith
  have hid : ((psi ((1 + δ) * y) - psi y - δ * y : ℝ) : ℂ) + smoothedZeroLimit η δ y =
      -(E : ℂ) + ((δ * y * η / 2 : ℝ) : ℂ) + J := by
    unfold smoothedZeroLimit
    dsimp only [E, J]
    push_cast
    ring
  change ‖_ + smoothedZeroLimit η δ y‖ ≤ _
  rw [hid]
  calc
    _ ≤ ‖-(E : ℂ)‖ + ‖((δ * y * η / 2 : ℝ) : ℂ)‖ + ‖J‖ := (norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 0.09 * (Real.log x) ^ 2 := by
      rw [norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ δ * y * η / 2)]
      nlinarith only [he, hJ, hsize, hlog2x1, hlog_lo]

lemma integral_le_of_ae_limit_majorant' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f l : α → ℝ) (g : ℕ → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f μ) (hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : ∀ n, ∀ᵐ y ∂μ, 0 ≤ g n y)
    (hbound : ∀ n, ∫ y, g n y ∂μ ≤ B)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (l y)) ∧ f y ≤ l y) :
    ∫ y, f y ∂μ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf hf₀]
  calc
    _ ≤ ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlim] with y hy
      rw [(ENNReal.tendsto_ofReal hy.1).liminf_eq]
      exact ENNReal.ofReal_le_ofReal hy.2
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂μ) atTop :=
      lintegral_liminf_le' fun n => ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
        (hg n).aemeasurable
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (hg₀ n)]
      exact ENNReal.ofReal_le_ofReal (hbound n)

lemma weighted_psi_moment_upper (hRH : RiemannHypothesis) {x : ℝ}
    (hxlo : (18 : ℝ) * 10 ^ 21 ≤ x) (hxhi : x ≤ (2 : ℝ) ^ 143) :
    let δ : ℝ := 180200 / x
    (∫ y : ℝ in x / 100..x, Kweight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) ≤
      0.48 * δ * x ^ 2 * (Real.log x) ^ 2 := by
  intro δ
  have hx11 : (1100000000000000000 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd_small : δ ≤ 1 / 10000000000000 := by
    dsimp [δ]
    rw [div_le_div_iff₀ hxpos (by norm_num)]
    linarith
  have hd_le_one : δ ≤ 1 := hd_small.trans (by norm_num)
  let η : ℝ := 1 / (4 * x)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 / 1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨u, v, hul, hvl, hu, hv, hsafe, hH⟩ := exists_smoothed_contour_heights hRH
  let S (n : ℕ) := smoothedZeroCut (u n) (v n)
  let P (n : ℕ) (y : ℝ) := smoothedZeroPolynomial (S n) δ η y
  let L (y : ℝ) := smoothedZeroLimit η δ y
  let e : ℝ := 0.09 * (Real.log x) ^ 2
  let t : ℝ := x / 100
  let m := volume.restrict (Ioc t x)
  let E (y : ℝ) := psi ((1 + δ) * y) - psi y - δ * y
  let G (n : ℕ) (y : ℝ) := Kweight x y * (1.05 * ‖P n y‖ ^ 2 + 21 * e ^ 2)
  let major (y : ℝ) := Kweight x y * (1.05 * ‖L y‖ ^ 2 + 21 * e ^ 2)
  let A : ℝ := δ * (Real.log x) ^ 2 * x ^ 2
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  obtain ⟨hlog_lo, hlog_hi, _, hlog_shift, hlog_sub_nn⟩ := log_bounds_of_range hxlo hxhi
  have hcontP (n : ℕ) : Continuous (P n) :=
    smoothedZeroPolynomial_continuous (S n) δ η (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  have hKcont : ContinuousOn (Kweight x) (Icc 1 x) :=
    (continuousOn_Kweight hxpos).mono (fun y (hy : y ∈ Icc 1 x) => hy.1)
  have hGcont (n : ℕ) : ContinuousOn (G n) (Icc t x) := by
    refine (hKcont.mono (Icc_subset_Icc ht1 le_rfl)).mul ?_
    exact (((hcontP n).norm.pow 2).const_mul (1.05 : ℝ) |>.add continuous_const).continuousOn
  have hpoly (n : ℕ) :
      (∫ y : ℝ in 1..x, Kweight x y * ‖P n y‖ ^ 2) ≤
        0.5562 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2 := by
    apply centered_smoothedZeroPolynomial_energy hRH (S n) _ (by linarith) hd hd_small hη hη'
    intro ρ hρ
    obtain ⟨hr, _, _, hz⟩ := mem_smoothedZeroCut.mp hρ
    exact ⟨by linarith, by linarith, hz⟩
  have hlog_sq_ratio : (Real.log (2.0001 / δ)) ^ 2 ≤ 0.791 * (Real.log x) ^ 2 := by
    have hlog_pos : 0 ≤ Real.log (2.0001 / δ) := (by linarith [spectral_log_lower hd hd_small])
    have hsq : (Real.log (2.0001 / δ)) ^ 2 ≤ (Real.log x - 11) ^ 2 :=
      pow_le_pow_left₀ hlog_pos hlog_shift 2
    have hratio : Real.log x - 11 ≤ 0.8891 * Real.log x := by nlinarith
    have hsq2 : (Real.log x - 11) ^ 2 ≤ (0.8891 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlog_sub_nn hratio 2
    nlinarith [sq_nonneg (Real.log x)]
  have hdom (n : ℕ) : (∫ y : ℝ in t..x, Kweight x y * ‖P n y‖ ^ 2) ≤ 0.440 * A := by
    have hint1 : IntervalIntegrable (fun y => Kweight x y * ‖P n y‖ ^ 2) volume 1 x :=
      (hKcont.mul ((hcontP n).norm.pow 2).continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hmono := intervalIntegral.integral_mono_interval ht1 htx le_rfl
      (Eventually.of_forall fun y => mul_nonneg Kweight_nonneg (sq_nonneg _)) hint1
    apply hmono.trans ((hpoly n).trans ?_)
    have h1 := mul_le_mul_of_nonneg_left hlog_sq_ratio (by positivity : 0 ≤ 0.5562 * δ)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    dsimp only [A]
    nlinarith [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log x))) (sq_nonneg x)]
  have hpen : 21 * e ^ 2 * x ≤ 0.01 * A := by
    have hdx : δ * x = 180200 := by dsimp [δ]; exact div_mul_cancel₀ _ hxpos.ne'
    have hlog2 : (Real.log x) ^ 2 ≤ 99.13 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog_hi 2
    have hAeq : A = 180200 * (Real.log x) ^ 2 * x := by
      dsimp only [A]
      linear_combination (Real.log x) ^ 2 * x * hdx
    rw [hAeq]
    dsimp only [e]
    nlinarith [hlog2, mul_nonneg (sq_nonneg (Real.log x)) hxpos.le]
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 0.48 * A := by
    change (∫ y in Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have hi1 : IntervalIntegrable (fun y => Kweight x y * (1.05 * ‖P n y‖ ^ 2)) volume t x :=
      ((hKcont.mono (Icc_subset_Icc ht1 le_rfl)).mul
        (((hcontP n).norm.pow 2).const_mul (1.05 : ℝ)).continuousOn).intervalIntegrable_of_Icc htx
    have hi2 : IntervalIntegrable (fun y => Kweight x y * (21 * e ^ 2)) volume t x :=
      ((hKcont.mono (Icc_subset_Icc ht1 le_rfl)).mul continuousOn_const).intervalIntegrable_of_Icc
        htx
    have hsplit : (∫ y in t..x, G n y) =
        1.05 * (∫ y in t..x, Kweight x y * ‖P n y‖ ^ 2) +
          (∫ y in t..x, Kweight x y * (21 * e ^ 2)) := by
      have hfeq : (fun y => G n y) =
          (fun y => Kweight x y * (1.05 * ‖P n y‖ ^ 2) + Kweight x y * (21 * e ^ 2)) := by
        ext y; dsimp only [G]; ring
      rw [hfeq, intervalIntegral.integral_add hi1 hi2]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    have hconst : (∫ y in t..x, Kweight x y * (21 * e ^ 2)) ≤ 21 * e ^ 2 * x := by
      have hle : (∫ y in t..x, Kweight x y * (21 * e ^ 2)) ≤ ∫ _ in t..x, (21 * e ^ 2) :=
        intervalIntegral.integral_mono_on htx hi2 intervalIntegrable_const (fun y _ => by
          calc Kweight x y * (21 * e ^ 2) ≤ 1 * (21 * e ^ 2) :=
                mul_le_mul_of_nonneg_right (Kweight_le_one hxpos) (by positivity)
            _ = 21 * e ^ 2 := one_mul _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      nlinarith [mul_nonneg (sq_nonneg e) ht0]
    rw [hsplit]
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    nlinarith [hdom n, hconst, hpen, hA0]
  have hlocal : ∀ᵐ y ∂volume.restrict (Icc t x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((E y : ℝ) : ℂ) + L y‖ ≤ e := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := t) (b := x))] with y hy
    refine ⟨smoothedZeroPolynomial_tendsto hRH hx11 hy.1 hd.le hul hvl hu hv hsafe
        zeta_logDeriv_left_bound
        ((hH hη hd.le (by linarith [hy.1])).1) ((hH hη hd.le (by linarith [hy.1])).2),
      smoothedZeroLimit_centered_error_tight hxlo hxhi hy.1 hy.2 hd.le hd_le_one
        zeta_logDeriv_left_bound⟩
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧
      Kweight x y * (E y) ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    refine ⟨(((hy.1.norm.pow 2).const_mul (1.05 : ℝ)).add_const _).const_mul (Kweight x y), ?_⟩
    apply mul_le_mul_of_nonneg_left _ Kweight_nonneg
    have htri : |E y| ≤ ‖L y‖ + e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖ + ‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (‖L y‖ - 20 * e)]
  have hEint : Integrable (fun y => Kweight x y * (E y) ^ 2) m := by
    have hpsi_int : Integrable (fun y => (E y) ^ 2) m :=
      (psi_increment_sq_intervalIntegrable δ t x).1
    have hKmeas : AEStronglyMeasurable (Kweight x) m :=
      ((hKcont.mono (Icc_subset_Icc ht1 le_rfl)).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    refine hpsi_int.mono' (hKmeas.mul hpsi_int.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg Kweight_nonneg (sq_nonneg _))]
    calc Kweight x y * (E y) ^ 2 ≤ 1 * (E y) ^ 2 :=
          mul_le_mul_of_nonneg_right (Kweight_le_one hxpos) (sq_nonneg _)
      _ = (E y) ^ 2 := one_mul _
  have hFatou := integral_le_of_ae_limit_majorant'
    (fun y => Kweight x y * (E y) ^ 2) major G (B := 0.48 * A) (by dsimp [A]; positivity)
    hEint (Eventually.of_forall fun _ => mul_nonneg Kweight_nonneg (sq_nonneg _))
    (fun n => ((hGcont n).intervalIntegrable_of_Icc htx).1)
    (fun _ => Eventually.of_forall fun _ => mul_nonneg Kweight_nonneg (by positivity))
    hbound hlim
  change (∫ y in t..x, Kweight x y * (E y) ^ 2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  apply hFatou.trans_eq
  dsimp only [A]
  ring

/-! ### Section 5: Weighted reflected lower bound and contradiction -/

lemma poly_ratio_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ^ 2 * (1 + 16 * (1 - t) ^ 4) ≤ 1 := by
  let s : ℝ := 1 - 2 * t
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - s ^ 3 := by
    have : 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) := by ring
    rw [this]; nlinarith [sq_nonneg s]
  have h3 : 0 ≤ s * (1 - s) := by nlinarith
  have hid : 2 * (1 - 2 * t ^ 2 * (1 + 16 * (1 - t) ^ 4)) =
      s ^ 3 * (2 + (1 - s ^ 2) + (1 - s ^ 3) + s * (1 - s)) := by
    dsimp only [s]
    ring
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hpos : 0 ≤ s ^ 3 * (2 + (1 - s ^ 2) + (1 - s ^ 3) + s * (1 - s)) :=
    mul_nonneg hs3 (by linarith)
  linarith

lemma psi_increment_eq_sum_primes {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (honly : ∀ n : ℕ, IsPrimePow n → a < (n : ℝ) → (n : ℝ) ≤ b → n.Prime) :
    let P := (Finset.Icc (0 : ℕ) ⌊b⌋₊).filter
      (fun (p : ℕ) => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)
    psi b - psi a = ∑ p ∈ P, Real.log p := by
  intro P
  rw [psi_eq_sum_Icc, psi_eq_sum_Icc]
  have hsub : Finset.Icc (0 : ℕ) ⌊a⌋₊ ⊆ Finset.Icc (0 : ℕ) ⌊b⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hfilt : (Finset.Icc (0 : ℕ) ⌊b⌋₊ \ Finset.Icc (0 : ℕ) ⌊a⌋₊).filter
      (fun n => IsPrimePow n) = P := by
    ext n
    simp only [P, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h0, hnb⟩, hna⟩, hpp⟩
      have hnb' : (n : ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).1 hnb
      have hna' : a < (n : ℝ) := lt_of_not_ge fun h =>
        hna ⟨h0, (Nat.le_floor_iff ha).2 h⟩
      exact ⟨⟨h0, hnb⟩, honly n hpp hna' hnb', hna', hnb'⟩
    · rintro ⟨⟨h0, hnb⟩, hpr, hna', _⟩
      refine ⟨⟨⟨h0, hnb⟩, ?_⟩, hpr.isPrimePow⟩
      rintro ⟨_, hle⟩
      have := (Nat.le_floor_iff ha).1 hle
      linarith
  calc
    ∑ n ∈ Finset.Icc (0 : ℕ) ⌊b⌋₊ \ Finset.Icc (0 : ℕ) ⌊a⌋₊, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ (Finset.Icc (0 : ℕ) ⌊b⌋₊ \ Finset.Icc (0 : ℕ) ⌊a⌋₊).filter (fun n => IsPrimePow n),
          ArithmeticFunction.vonMangoldt n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n _ hnot
        simp only [Finset.mem_filter, not_and] at hnot
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp => hnot ‹_› hpp)
    _ = ∑ p ∈ P, Real.log p := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1

lemma weighted_pointwise_lower {N : ℕ} (hNeven : Even N)
    {x : ℝ} (hx_def : x = (N : ℝ) - 180224) (hxlo : (18 : ℝ) * 10 ^ 21 ≤ x)
    (hxhi : x ≤ (2 : ℝ) ^ 143)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      ∃ m : ℕ, 12 ≤ m ∧ m < 90112 ∧ popCount m ≤ 12 ∧ N = p + q + 2 * m) :
    let δ : ℝ := 180200 / x
    let B := primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ
    ∀ y ∈ Icc (x / 100) (x / 2), y ∉ B →
      (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 ≤
        Kweight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 +
        Kweight x (x - y) * (psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y)) ^ 2 := by
  intro δ B y hy hyB
  have hxpos : 0 < x := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdx : δ * x = 180200 := by dsimp [δ]; exact div_mul_cancel₀ _ hxpos.ne'
  have hd1 : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one hxpos]; linarith
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hxy : y ≤ x - y := by linarith [hy.2]
  have hxy0 : 0 ≤ x - y := by linarith
  have hKy : Kweight x y = 1 := ite_eq_left hy.2
  have hKxy_ge : (x / (2 * (x - y))) ^ 4 ≤ Kweight x (x - y) := by
    unfold Kweight
    split_ifs with h
    · have hle : x / (2 * (x - y)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      simpa using pow_le_pow_left₀ (by positivity) hle 4
    · exact le_rfl
  have extract {t : ℝ} (ht : t = y ∨ t = x - y) {n : ℕ}
      (hp : IsPrimePow n) (hl : t < (n : ℝ)) (hu : (n : ℝ) ≤ (1 + δ) * t) : n.Prime := by
    by_contra hn
    have htx : t ≤ x := by rcases ht with rfl | rfl <;> linarith
    have hbound := hu.trans (mul_le_mul_of_nonneg_left htx (by linarith))
    have hmem := (mem_properPrimePowersLE (by positivity)).2 ⟨hbound, hp, hn⟩
    have hbase : (n : ℝ) / (1 + δ) ≤ t := (div_le_iff₀ (by linarith)).2 (by rwa [mul_comm])
    apply hyB
    apply mem_iUnion.mpr
    refine ⟨n, mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    rcases ht with rfl | rfl
    · exact .inl ⟨hbase, hl.le⟩
    · exact .inr ⟨by linarith, by linarith⟩
  let P₁ := (Finset.Icc (0 : ℕ) ⌊(1 + δ) * y⌋₊).filter
    (fun (p : ℕ) => p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * y)
  let P₂ := (Finset.Icc (0 : ℕ) ⌊(1 + δ) * (x - y)⌋₊).filter
    (fun (q : ℕ) => q.Prime ∧ x - y < (q : ℝ) ∧ (q : ℝ) ≤ (1 + δ) * (x - y))
  have hΔ₁ : psi ((1 + δ) * y) - psi y = ∑ p ∈ P₁, Real.log p :=
    psi_increment_eq_sum_primes hy0 (by nlinarith only [hd, hy0])
      (fun n hpp hl hu => extract (.inl rfl) hpp hl hu)
  have hΔ₂ : psi ((1 + δ) * (x - y)) - psi (x - y) = ∑ q ∈ P₂, Real.log q :=
    psi_increment_eq_sum_primes hxy0 (by nlinarith only [hd, hxy0])
      (fun n hpp hl hu => extract (.inr rfl) hpp hl hu)
  rw [hKy, one_mul]
  by_cases hP₁ : P₁ = ∅
  · rw [hΔ₁, hP₁, Finset.sum_empty, zero_sub, neg_sq, mul_pow]
    have hnn : 0 ≤ Kweight x (x - y) * (psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y)) ^ 2 :=
      mul_nonneg Kweight_nonneg (sq_nonneg _)
    nlinarith only [hnn, mul_nonneg (sq_nonneg δ) (sq_nonneg y)]
  · by_cases hP₂ : P₂ = ∅
    · rw [hΔ₂, hP₂, Finset.sum_empty, zero_sub, neg_sq]
      have hge1 : δ ^ 2 * y ^ 2 ≤ (x / (2 * (x - y))) ^ 4 * (δ * (x - y)) ^ 2 := by
        have hpos : 0 < 2 * (x - y) := by linarith
        have hsq : 4 * y * (x - y) ≤ x ^ 2 := by nlinarith only [sq_nonneg (x - 2 * y)]
        have hsq2 : (4 * y * (x - y)) ^ 2 ≤ x ^ 4 :=
          (pow_le_pow_left₀ (by nlinarith only [hy0, hxy0]) hsq 2).trans_eq (by ring)
        have h4 : (2 * (x - y)) ^ 4 * (δ ^ 2 * y ^ 2) ≤ x ^ 4 * (δ * (x - y)) ^ 2 := by
          have : (2 * (x - y)) ^ 4 * (δ ^ 2 * y ^ 2) =
              (4 * y * (x - y)) ^ 2 * (δ * (x - y)) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
        have hdiv : δ ^ 2 * y ^ 2 ≤ x ^ 4 / (2 * (x - y)) ^ 4 * (δ * (x - y)) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpos 4)]
          linarith only [h4]
        simpa only [div_pow] using hdiv
      have hge2 : (x / (2 * (x - y))) ^ 4 * (δ * (x - y)) ^ 2 ≤
          Kweight x (x - y) * (δ * (x - y)) ^ 2 :=
        mul_le_mul_of_nonneg_right hKxy_ge (sq_nonneg _)
      nlinarith only [hge1, hge2, sq_nonneg (psi ((1 + δ) * y) - psi y - δ * y),
        mul_nonneg (sq_nonneg δ) (sq_nonneg y)]
    · have hP₁ne : P₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP₁
      have hP₂ne : P₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP₂
      have hP₁pr : ∀ p ∈ P₁, p.Prime ∧ 3 < p := by
        intro p hp
        obtain ⟨_, hpr, hgt, _⟩ := Finset.mem_filter.mp hp
        refine ⟨hpr, ?_⟩
        have : (3 : ℝ) < (p : ℝ) := by linarith [hy.1]
        exact_mod_cast this
      have hP₂pr : ∀ q ∈ P₂, q.Prime ∧ 3 < q := by
        intro q hq
        obtain ⟨_, hpr, hgt, _⟩ := Finset.mem_filter.mp hq
        refine ⟨hpr, ?_⟩
        have : (3 : ℝ) < (q : ℝ) := by linarith [hy.1]
        exact_mod_cast this
      have hbad : ∀ p ∈ P₁, ∀ q ∈ P₂, p + q ≤ N ∧ (N - (p + q)) / 2 ∈ badSet := by
        intro p hp q hq
        obtain ⟨_, hp_pr, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq_pr, hq_lo, hq_hi⟩ := Finset.mem_filter.mp hq
        have hp_odd : Odd p := hp_pr.odd_of_ne_two (by have := (hP₁pr p hp).2; omega)
        have hq_odd : Odd q := hq_pr.odd_of_ne_two (by have := (hP₂pr q hq).2; omega)
        have hsum_lo : x < ((p + q : ℕ) : ℝ) := by push_cast; linarith only [hp_lo, hq_lo]
        have hsum_hi : ((p + q : ℕ) : ℝ) ≤ x + 180200 := by
          push_cast; nlinarith only [hp_hi, hq_hi, hdx]
        have hN_lo : N - 180224 < p + q := by
          have : (N : ℝ) - 180224 < ((p + q : ℕ) : ℝ) := by linarith only [hx_def, hsum_lo]
          have hNbig : 180224 ≤ N := by
            have : (180224 : ℝ) ≤ (N : ℝ) := by linarith only [hx_def, hxlo]
            exact_mod_cast this
          have hcast : ((N - 180224 : ℕ) : ℝ) < ((p + q : ℕ) : ℝ) := by
            rw [Nat.cast_sub hNbig]; exact this
          exact_mod_cast hcast
        have hN_hi : p + q + 24 ≤ N := by
          have : ((p + q : ℕ) : ℝ) + 24 ≤ (N : ℝ) := by linarith only [hx_def, hsum_hi]
          exact_mod_cast this
        have ⟨kN, hkN⟩ := hNeven
        have ⟨kp, hkp⟩ := hp_odd
        have ⟨kq, hkq⟩ := hq_odd
        let m : ℕ := (N - (p + q)) / 2
        have hm_eq : N = p + q + 2 * m := by dsimp [m]; omega
        have hm_lo : 12 ≤ m := by dsimp [m]; omega
        have hm_hi : m < 90112 := by dsimp [m]; omega
        have hm_pop : 13 ≤ popCount m := by
          by_contra hle
          push Not at hle
          exact hno ⟨p, q, hp_pr, hq_pr, hp_odd, hq_odd, m, hm_lo, hm_hi, by omega, hm_eq⟩
        exact ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩, hm_pop⟩⟩
      have hcard := prime_pairs_card_le_676 hNeven hP₁ne hP₂ne hP₁pr hP₂pr hbad
      obtain ⟨_, _, hlog2x, _, _⟩ := log_bounds_of_range hxlo hxhi
      have hΔ₁_le : psi ((1 + δ) * y) - psi y ≤ (P₁.card : ℝ) * Real.log (2 * x) := by
        rw [hΔ₁]
        calc
          ∑ p ∈ P₁, Real.log p ≤ ∑ _p ∈ P₁, Real.log (2 * x) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hp
            apply Real.log_le_log (by linarith only [hlo, hy.1, hxpos])
            nlinarith only [hhi, hy.2, hd1, hy0, hxpos]
          _ = (P₁.card : ℝ) * Real.log (2 * x) := by simp
      have hΔ₂_le : psi ((1 + δ) * (x - y)) - psi (x - y) ≤
          (P₂.card : ℝ) * Real.log (2 * x) := by
        rw [hΔ₂]
        calc
          ∑ q ∈ P₂, Real.log q ≤ ∑ _q ∈ P₂, Real.log (2 * x) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hq
            apply Real.log_le_log (by linarith only [hlo, hxy0])
            nlinarith only [hhi, hy.1, hd1, hxy0, hxpos]
          _ = (P₂.card : ℝ) * Real.log (2 * x) := by simp
      have hcard_real : (P₁.card : ℝ) + (P₂.card : ℝ) ≤ 676 := by exact_mod_cast hcard
      have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hxlo])
      have hsum_Δ : (psi ((1 + δ) * y) - psi y) +
          (psi ((1 + δ) * (x - y)) - psi (x - y)) ≤ (3 / 8 : ℝ) * (δ * x) := by
        have h1 : (psi ((1 + δ) * y) - psi y) + (psi ((1 + δ) * (x - y)) - psi (x - y)) ≤
            676 * Real.log (2 * x) := by
          nlinarith only [hΔ₁_le, hΔ₂_le, hcard_real, hlog2x_nn]
        linarith only [h1, hdx, hlog2x]
      let a := -(psi ((1 + δ) * y) - psi y - δ * y)
      let b := -(psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y))
      let w := (x / (2 * (x - y))) ^ 4
      have hxmy_pos : 0 < x - y := by linarith only [hy.2, hxpos]
      have hw : 0 < w := pow_pos (div_pos hxpos (by linarith only [hxmy_pos])) 4
      have hab : (5 / 8 : ℝ) * (δ * x) ≤ a + b := by
        have : a + b = δ * x - ((psi ((1 + δ) * y) - psi y) +
            (psi ((1 + δ) * (x - y)) - psi (x - y))) := by dsimp [a, b]; ring
        linarith only [this, hsum_Δ]
      have hcs : w * (a + b) ^ 2 ≤ (a ^ 2 + w * b ^ 2) * (1 + w) := by
        nlinarith only [sq_nonneg (a - w * b)]
      have hsq : ((5 / 8 : ℝ) * (δ * x)) ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hab 2
      have ht_lo : 0 ≤ y / x := by positivity
      have ht_hi : y / x ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith only [hy.2]
      have hpoly := poly_ratio_lower ht_lo ht_hi
      have hwinv : 1 + 1 / w = 1 + 16 * (1 - y / x) ^ 4 := by
        dsimp only [w]
        have h1 : 1 - y / x = (x - y) / x := by field_simp [hxpos.ne']
        rw [h1]
        field_simp [hxpos.ne', hxmy_pos.ne']
        ring
      have hbound_w : (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 ≤ a ^ 2 + w * b ^ 2 := by
        have h1 : (25 / 64 : ℝ) * (δ * x) ^ 2 ≤ (a ^ 2 + w * b ^ 2) * (1 + 1 / w) := by
          have h2 : w * ((5 / 8 : ℝ) * (δ * x)) ^ 2 ≤ (a ^ 2 + w * b ^ 2) * (1 + w) :=
            (mul_le_mul_of_nonneg_left hsq hw.le).trans hcs
          have h3 : (1 + w) / w = 1 + 1 / w := by field_simp [hw.ne']; ring
          have h4 := (le_div_iff₀ hw).2 (by linarith only [h2] : ((5 / 8 : ℝ) * (δ * x)) ^ 2 * w ≤
            (a ^ 2 + w * b ^ 2) * (1 + w))
          rw [mul_div_assoc, h3] at h4
          linarith only [h4]
        have h2 : 2 * (y / x) ^ 2 * ((25 / 64 : ℝ) * (δ * x) ^ 2) ≤
            2 * (y / x) ^ 2 * ((a ^ 2 + w * b ^ 2) * (1 + 1 / w)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 2 * (y / x) ^ 2 * ((a ^ 2 + w * b ^ 2) * (1 + 1 / w)) ≤
            a ^ 2 + w * b ^ 2 := by
          rw [hwinv]
          have hnn : 0 ≤ a ^ 2 + w * b ^ 2 := by positivity
          calc
            2 * (y / x) ^ 2 * ((a ^ 2 + w * b ^ 2) * (1 + 16 * (1 - y / x) ^ 4))
              = (a ^ 2 + w * b ^ 2) * (2 * (y / x) ^ 2 * (1 + 16 * (1 - y / x) ^ 4)) := by ring
            _ ≤ (a ^ 2 + w * b ^ 2) * 1 := mul_le_mul_of_nonneg_left hpoly hnn
            _ = a ^ 2 + w * b ^ 2 := mul_one _
        have h4 : 2 * (y / x) ^ 2 * ((25 / 64 : ℝ) * (δ * x) ^ 2) =
            (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 := by
          field_simp [hxpos.ne']
          ring
        linarith only [h2, h3, h4]
      have ha2 : a ^ 2 = (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 := by dsimp [a]; ring
      have hb2 : b ^ 2 = (psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y)) ^ 2 := by
        dsimp [b]; ring
      have hKmul : w * b ^ 2 ≤ Kweight x (x - y) * b ^ 2 :=
        mul_le_mul_of_nonneg_right hKxy_ge (sq_nonneg _)
      linarith only [hbound_w, ha2, hb2, hKmul]

lemma weighted_reflected_lower_off_set (e : ℝ → ℝ) (x δ : ℝ) (hx : 0 < x)
    (B : Set ℝ) (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤)
    (hint : IntervalIntegrable (fun y => Kweight x y * (e y) ^ 2) volume (x / 100) x)
    (hpair : ∀ y ∈ Icc (x / 100) (x / 2), y ∉ B →
      (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 ≤ Kweight x y * (e y) ^ 2 + Kweight x (x - y) * (e (x - y)) ^ 2) :
    (25 / 32 : ℝ) * (δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 100 : ℝ) ^ 3)) -
        (25 / 32 : ℝ) * δ ^ 2 * (x / 2) ^ 2 * volume.real B ≤
      ∫ y in x / 100..x, Kweight x y * (e y) ^ 2 := by
  classical
  let f (y : ℝ) := Kweight x y * (e y) ^ 2
  let A := (25 / 32 : ℝ) * δ ^ 2 * (x / 2) ^ 2
  let penalty := B.indicator (fun _ => A)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp : Integrable penalty volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const hBfin)
  have hp0 : ∀ y, 0 ≤ penalty y := fun y => indicator_nonneg (fun _ _ => hA) y
  have hab : x / 100 ≤ x / 2 := by linarith
  have hbc : x / 2 ≤ x - x / 100 := by linarith
  have hcx : x - x / 100 ≤ x := by linarith
  have hrestrict {a b : ℝ} (ha : x / 100 ≤ a) (hab' : a ≤ b) (hb : b ≤ x) :
      IntervalIntegrable f volume a b := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hab', Set.uIcc_of_le (by linarith : x / 100 ≤ x)]
    exact Icc_subset_Icc ha hb
  have hleft := hrestrict le_rfl hab (by linarith)
  have hright := hrestrict hab hbc hcx
  have href : IntervalIntegrable (fun y => f (x - y)) volume (x / 100) (x / 2) := by
    have h := hright.symm.comp_sub_left x
    rwa [sub_sub_cancel, show x - x / 2 = x / 2 by ring] at h
  have hpoly : IntervalIntegrable (fun y : ℝ => (25 / 32 : ℝ) * δ ^ 2 * y ^ 2)
      volume (x / 100) (x / 2) :=
    (by fun_prop : Continuous (fun y : ℝ => (25 / 32 : ℝ) * δ ^ 2 * y ^ 2)).intervalIntegrable _ _
  have hpt (y : ℝ) (hy : y ∈ Icc (x / 100) (x / 2)) :
      (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 ≤ (f y + f (x - y)) + penalty y := by
    by_cases h : y ∈ B
    · rw [show penalty y = A from indicator_of_mem h _]
      have hle : (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 ≤ A := by
        dsimp [A]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hy.1]) hy.2 2) (by positivity)
      have hfn : 0 ≤ f y + f (x - y) := add_nonneg (mul_nonneg Kweight_nonneg (sq_nonneg _))
        (mul_nonneg Kweight_nonneg (sq_nonneg _))
      linarith
    · simpa only [penalty, indicator_of_notMem h, add_zero, f] using hpair y hy h
  have hpen : (∫ y in x / 100..x / 2, penalty y) ≤ A * volume.real B := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ y, penalty y := setIntegral_le_integral hp (Eventually.of_forall hp0)
      _ = _ := by
        rw [show penalty = _ from rfl, integral_indicator hB, setIntegral_const, smul_eq_mul,
          mul_comm]
  apply sub_le_iff_le_add.mpr
  calc
    _ = ∫ y in x / 100..x / 2, (25 / 32 : ℝ) * δ ^ 2 * y ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    _ ≤ ∫ y in x / 100..x / 2, (f y + f (x - y)) + penalty y :=
      intervalIntegral.integral_mono_on hab hpoly ((hleft.add href).add hp.intervalIntegrable) hpt
    _ = (∫ y in x / 100..(x - x / 100), f y) + ∫ y in x / 100..x / 2, penalty y := by
      rw [intervalIntegral.integral_add (hleft.add href) hp.intervalIntegrable,
        intervalIntegral.integral_add hleft href, intervalIntegral.integral_comp_sub_left f x,
        show x - x / 2 = x / 2 by ring, intervalIntegral.integral_add_adjacent_intervals hleft hright]
    _ ≤ _ := add_le_add (intervalIntegral.integral_mono_interval le_rfl (hab.trans hbc) hcx
      (Eventually.of_forall fun y => mul_nonneg Kweight_nonneg (sq_nonneg _)) hint) hpen

lemma riemannHypothesis_of_grh
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (1 / 2 : ℝ) < s.re → χ ≠ (1 : DirichletCharacter ℂ q) ∨ s ≠ (1 : ℂ) →
      DirichletCharacter.LFunction χ s ≠ (0 : ℂ)) :
    RiemannHypothesis := by
  intro s hzs hnt hs1
  have hzeta_ne : ∀ w : ℂ, (1 / 2 : ℝ) < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1
    have h := hGRH 1 (1 : DirichletCharacter ℂ 1) w hw (Or.inr hw1)
    simpa only [DirichletCharacter.LFunction_modOne_eq] using h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, riemannZeta_zero] at hzs
      norm_num at hzs
    have hGam : Gammaℝ s ≠ 0 := by
      intro hG
      obtain ⟨n, hn⟩ := (Complex.Gammaℝ_eq_zero_iff).mp hG
      cases n with
      | zero => exact hs0 (by simpa using hn)
      | succ k =>
        exact hnt ⟨k, by rw [hn]; push_cast; ring⟩
    have hcomp : completedRiemannZeta s = 0 := by
      have hdef := riemannZeta_def_of_ne_zero hs0
      rw [hdef, div_eq_zero_iff] at hzs
      exact hzs.resolve_right hGam
    have hcomp1 : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]
      exact hcomp
    have hre1 : (1 / 2 : ℝ) < (1 - s).re := by simp; linarith
    have h1ne0 : 1 - s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1ne1 : 1 - s ≠ 1 := by
      intro h; exact hs0 (by linear_combination -h)
    have hzeta1 : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1ne0, hcomp1, zero_div]
    exact hzeta_ne (1 - s) hre1 h1ne1 hzeta1
  · exact hzeta_ne s hgt hs1 hzs

end LinnikTwelveLowRange

theorem Conjectures.Cuts.Task24f96fe2b619ebde398d2004 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) := by
  intro hGRH N hNlo hNeven hNlog
  open LinnikTwelveLowRange GoldbachShortInterval MeasureTheory Set Chebyshev in
  have hRH : RiemannHypothesis := riemannHypothesis_of_grh hGRH
  have hN_lt_pow : N < 2 ^ 143 := by
    have hlt : 101 * N / 800 < 2 ^ 140 := by
      by_contra hge
      push Not at hge
      have h140 : 140 ≤ Nat.log 2 (101 * N / 800) := Nat.le_log_of_pow_le (by decide) hge
      omega
    have hmul : 101 * N < 800 * 2 ^ 140 + 800 := by omega
    have hbound : 800 * 2 ^ 140 + 800 ≤ 101 * 2 ^ 143 := by norm_num
    omega
  let x : ℝ := (N : ℝ) - 180224
  have hxlo : (18 : ℝ) * 10 ^ 21 ≤ x := by
    have hNbig : 18 * 10 ^ 21 + 180224 < N := by
      have : 18 * 10 ^ 21 + 180224 ≤
          ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) := by
        norm_num
      omega
    have hNreal : ((18 * 10 ^ 21 + 180224 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hNbig
    push_cast at hNreal
    dsimp [x]
    linarith
  have hxhi : x ≤ (2 : ℝ) ^ 143 := by
    have hNreal : (N : ℝ) ≤ (2 : ℝ) ^ 143 := by exact_mod_cast hN_lt_pow.le
    dsimp [x]
    linarith
  have hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      ∃ m : ℕ, 12 ≤ m ∧ m < 90112 ∧ popCount m ≤ 12 ∧ N = p + q + 2 * m := by
    by_contra hno
    let δ : ℝ := 180200 / x
    let B := primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ
    have hxpos : 0 < x := by linarith
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hdx : δ * x = 180200 := by dsimp [δ]; exact div_mul_cancel₀ _ hxpos.ne'
    have hupper := weighted_psi_moment_upper hRH hxlo hxhi
    change (∫ y in x / 100..x, Kweight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) ≤ _ at hupper
    have hint : IntervalIntegrable
        (fun y => Kweight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) volume (x / 100) x := by
      have hKcont : ContinuousOn (Kweight x) (Icc (x / 100) x) :=
        (continuousOn_Kweight hxpos).mono (fun y (hy : y ∈ Icc (x / 100) x) => by
          change (1 : ℝ) ≤ y
          linarith [hy.1])
      have hpsi := psi_increment_sq_intervalIntegrable δ (x / 100) x
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hpsi ⊢
      have hKmeas : AEStronglyMeasurable (Kweight x) (volume.restrict (Ioc (x / 100) x)) :=
        (hKcont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      refine hpsi.mono' (hKmeas.mul hpsi.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg Kweight_nonneg (sq_nonneg _))]
      calc Kweight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2
          ≤ 1 * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 :=
            mul_le_mul_of_nonneg_right (Kweight_le_one hxpos) (sq_nonneg _)
        _ = (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 := one_mul _
    have hc : IsCompact B := primePowerCover_isCompact _ _ _
    have hlow := weighted_reflected_lower_off_set
      (fun y => psi ((1 + δ) * y) - psi y - δ * y) x δ hxpos B
      hc.measurableSet hc.measure_lt_top.ne hint
      (weighted_pointwise_lower hNeven rfl hxlo hxhi hno)
    have hvol : volume.real B ≤ (1 / 10000 : ℝ) * x := by
      have h1 : volume.real B ≤ 2 * δ * x * ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) :=
        proper_power_cover_volume_le hxpos.le hd.le
      have hd1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one hxpos]; linarith
      have hsub : properPrimePowersLE ((1 + δ) * x) ⊆ properPrimePowersLE (2 * x) := by
        intro n hn
        obtain ⟨h, hnp, hnpr⟩ := (mem_properPrimePowersLE (by positivity)).1 hn
        exact (mem_properPrimePowersLE (by linarith only [hxpos])).2
          ⟨h.trans (by nlinarith only [hd1, hxpos]), hnp, hnpr⟩
      have hcard : ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) ≤ 6 * Real.sqrt x :=
        (show ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) ≤
            ((properPrimePowersLE (2 * x)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans (card_properPrimePowersLE_two_mul hxpos.le)
      have hrt : (13 : ℝ) * 10 ^ 10 ≤ Real.sqrt x :=
        (Real.le_sqrt (by positivity) hxpos.le).2 (by
          have h1 : ((13 : ℝ) * 10 ^ 10) ^ 2 = 169 * (10 : ℝ) ^ 20 := by ring
          have h2 : (18 : ℝ) * 10 ^ 21 = 180 * (10 : ℝ) ^ 20 := by ring
          have hpow : (0 : ℝ) < (10 : ℝ) ^ 20 := by positivity
          nlinarith only [h1, h2, hpow, hxlo])
      have hrt2 : 12 * 180200 * Real.sqrt x ≤ (1 / 10000 : ℝ) * x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
        have hcoeff : (12 : ℝ) * 180200 ≤ (1 / 10000 : ℝ) * ((13 : ℝ) * 10 ^ 10) := by norm_num
        have hmul : (12 : ℝ) * 180200 * Real.sqrt x ≤
            ((1 / 10000 : ℝ) * ((13 : ℝ) * 10 ^ 10)) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg x)
        have hmul2 : ((1 / 10000 : ℝ) * ((13 : ℝ) * 10 ^ 10)) * Real.sqrt x ≤
            (1 / 10000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by
          have := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg x)
          linarith
        linarith
      calc
        volume.real B ≤ 2 * δ * x * (6 * Real.sqrt x) :=
          h1.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
        _ = 12 * (δ * x) * Real.sqrt x := by ring
        _ = 12 * 180200 * Real.sqrt x := by rw [hdx]
        _ ≤ (1 / 10000 : ℝ) * x := hrt2
    have hlow2 : (325 / 10000 : ℝ) * (δ ^ 2 * x ^ 3) ≤
        (25 / 32 : ℝ) * (δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 100 : ℝ) ^ 3)) -
        (25 / 32 : ℝ) * δ ^ 2 * (x / 2) ^ 2 * volume.real B := by
      have hsub := mul_le_mul_of_nonneg_left hvol (show 0 ≤ (25 / 32 : ℝ) * δ ^ 2 * (x / 2) ^ 2 by
        positivity)
      have hpos3 : 0 ≤ δ ^ 2 * x ^ 3 := by positivity
      have hnum : (325 / 10000 : ℝ) + (25 / 32 : ℝ) * (1 / 4) * (1 / 10000) ≤
          (25 / 32 : ℝ) * ((1 / 3) * (1 / 8 - (1 / 100 : ℝ) ^ 3)) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hnum hpos3
      linarith
    obtain ⟨hlog_lo, hlog_hi, _, _, _⟩ := log_bounds_of_range hxlo hxhi
    have hlog2 : (Real.log x) ^ 2 ≤ 99.13 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog_hi 2
    have hdx_scale : δ ^ 2 * x ^ 3 = 180200 * (δ * x ^ 2) := by
      linear_combination δ * x ^ 2 * hdx
    have hU2 : 0.48 * δ * x ^ 2 * (Real.log x) ^ 2 ≤ 4718 * (δ * x ^ 2) := by
      have hdx2 : 0 ≤ δ * x ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hlog2 hdx2
      have hnum : (0.48 : ℝ) * 99.13 ^ 2 ≤ 4718 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right hnum hdx2
      linarith
    have hL2 : 5856 * (δ * x ^ 2) ≤ (325 / 10000 : ℝ) * (δ ^ 2 * x ^ 3) := by
      rw [hdx_scale]
      have hdx2 : 0 ≤ δ * x ^ 2 := by positivity
      have hnum : (5856 : ℝ) ≤ (325 / 10000 : ℝ) * 180200 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hnum hdx2
      linarith
    have hdx2pos : 0 < δ * x ^ 2 := by positivity
    linarith [hlow, hupper, hlow2, hU2, hL2, hdx2pos]
  obtain ⟨p, q, hp, hq, _, _, m, hm12, _, hmpop, hNeq⟩ := hex
  obtain ⟨a, ha⟩ := two_mul_eq_sum_twelve_pow2 hm12 hmpop
  exact ⟨p, q, hp, hq, a, by omega⟩

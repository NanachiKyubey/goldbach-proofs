import Goldbach.DoubleSieve4SignsClassesB

/-! # Double sieve 4, module M2s: residue classes, part C

A monotone score separates the cell data on a fibre, so the weight is constant on each of
boundedly many prime intervals. The score counts the cells, the root-band indicators
(`X/4 < q^j`, `X < q^j`, `2 ≤ j ≤ 7`) and the eligibility bits of the squarefree marks:
`e ^ 641 ≤ (u q) ^ 362` is monotone increasing in `q`, and
`(e q) ^ 641 ≤ (u q) ^ 362 ⇔ e ^ 641 q ^ 279 ≤ u ^ 362` is monotone decreasing. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

/-- The monotone score of the cell data of `u q`, with the eligibility bits of the squarefree
marks `e ∣ u` and `e q`. -/
def score (X u q : ℕ) : ℕ :=
  ((∑ p ∈ u.primeFactors, (641 - ds4Cell (u * q) p)) + ds4Cell (u * q) q +
    ∑ j ∈ Icc 2 7, ((if X / 4 < q ^ j then 1 else 0) + (if X < q ^ j then 1 else 0))) +
  ∑ e ∈ u.divisors.filter Squarefree,
    ((if e ^ 641 ≤ (u * q) ^ 362 then 1 else 0) +
      (if (e * q) ^ 641 ≤ (u * q) ^ 362 then 0 else 1))

lemma cell_top_mono {u q q' : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hqq : q ≤ q') :
    ds4Cell (u * q) q ≤ ds4Cell (u * q') q' := by
  unfold ds4Cell
  apply Nat.floor_le_floor
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
  have ha : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hu1
  have hb : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hbb : Real.log (q : ℝ) ≤ Real.log q' := Real.log_le_log (by linarith) hqq'
  push_cast
  rw [Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith),
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma ite_le_ite {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0 : ℕ) ≤ (if Q then 1 else 0) := by
  split_ifs <;> simp_all

lemma iff_of_ite_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 1 else 0 : ℕ) = (if Q then 1 else 0)) : P ↔ Q := by
  split_ifs at h with hP hQ <;> simp_all

lemma ite_le_ite' {P Q : Prop} [Decidable P] [Decidable Q] (h : Q → P) :
    (if P then 0 else 1 : ℕ) ≤ (if Q then 0 else 1) := by
  by_cases hQ : Q
  · rw [if_pos hQ, if_pos (h hQ)]
  · rw [if_neg hQ]
    split_ifs <;> omega

lemma iff_of_ite_eq' {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 0 else 1 : ℕ) = (if Q then 0 else 1)) : P ↔ Q := by
  split_ifs at h with hP hQ <;> simp_all

lemma elig_mul_iff {e u q : ℕ} (hq : 0 < q) :
    (e * q) ^ 641 ≤ (u * q) ^ 362 ↔ e ^ 641 * q ^ 279 ≤ u ^ 362 := by
  have h1 : (e * q) ^ 641 = e ^ 641 * q ^ 279 * q ^ 362 := by
    rw [mul_pow, show (641 : ℕ) = 279 + 362 from rfl, pow_add]
    ring
  rw [h1, mul_pow]
  exact Nat.mul_le_mul_right_iff (pow_pos hq _)

lemma elig_mul_anti {e u q q' : ℕ} (hq : 0 < q) (hqq : q ≤ q') :
    (e * q') ^ 641 ≤ (u * q') ^ 362 → (e * q) ^ 641 ≤ (u * q) ^ 362 := by
  intro h
  rw [elig_mul_iff (lt_of_lt_of_le hq hqq)] at h
  rw [elig_mul_iff hq]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqq 279)) h

lemma score_parts {X u q q' : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hqq : q ≤ q') :
    (∀ p ∈ u.primeFactors, 641 - ds4Cell (u * q) p ≤ 641 - ds4Cell (u * q') p) ∧
    ds4Cell (u * q) q ≤ ds4Cell (u * q') q' ∧
    (∀ j ∈ Icc 2 7, (if X / 4 < q ^ j then 1 else 0 : ℕ) ≤ (if X / 4 < q' ^ j then 1 else 0)) ∧
    (∀ j ∈ Icc 2 7, (if X < q ^ j then 1 else 0 : ℕ) ≤ (if X < q' ^ j then 1 else 0)) ∧
    (∀ e ∈ u.divisors.filter Squarefree,
      (if e ^ 641 ≤ (u * q) ^ 362 then 1 else 0 : ℕ) ≤
          (if e ^ 641 ≤ (u * q') ^ 362 then 1 else 0) ∧
        (if (e * q) ^ 641 ≤ (u * q) ^ 362 then 0 else 1 : ℕ) ≤
          (if (e * q') ^ 641 ≤ (u * q') ^ 362 then 0 else 1)) := by
  have hn1 : 1 < u * q := by nlinarith
  refine ⟨fun p hp => ?_, cell_top_mono hu hq hqq, fun j _ => ite_le_ite fun h =>
    h.trans_le (Nat.pow_le_pow_left hqq j), fun j _ => ite_le_ite fun h =>
    h.trans_le (Nat.pow_le_pow_left hqq j), fun e _ => ⟨ite_le_ite fun h =>
    h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left u hqq) 362),
    ite_le_ite' (elig_mul_anti (by omega) hqq)⟩⟩
  apply Nat.sub_le_sub_left
  exact cell_le_of_le hn1 (Nat.mul_le_mul_left u hqq) (Nat.prime_of_mem_primeFactors hp).pos

lemma score_mono {X u q q' : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hqq : q ≤ q') :
    score X u q ≤ score X u q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := score_parts (X := X) hu hq hqq
  unfold score
  refine add_le_add (add_le_add (add_le_add (sum_le_sum h1) h2)
    (sum_le_sum fun j hj => add_le_add (h3 j hj) (h4 j hj))) ?_
  exact sum_le_sum fun e he => add_le_add (h5 e he).1 (h5 e he).2

lemma card_sqfree_le {u : ℕ} (hu : u ≠ 0) (hω : u.primeFactors.card ≤ 7) :
    (u.divisors.filter Squarefree).card ≤ 128 := by
  have h := sum_squarefree_divisors hu (M := ℕ) (fun _ => 1)
  rw [← card_eq_sum_ones] at h
  have hlen : ((primeList u).sublists.map (fun _ => (1 : ℕ))).sum = 2 ^ (primeList u).length := by
    rw [← List.length_sublists]
    simp
  rw [h, hlen, primeList_length]
  calc 2 ^ u.primeFactors.card ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hω
    _ = 128 := by norm_num

lemma score_le {X u q : ℕ} (hu : 0 < u) (hq : 2 ≤ q) :
    score X u q ≤ 641 * u.primeFactors.card + 653 + 2 * (u.divisors.filter Squarefree).card := by
  have hn1 : 1 < u * q := by nlinarith
  have h1 : (∑ p ∈ u.primeFactors, (641 - ds4Cell (u * q) p)) ≤ 641 * u.primeFactors.card := by
    calc _ ≤ ∑ _p ∈ u.primeFactors, 641 := sum_le_sum fun p _ => Nat.sub_le _ _
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : ds4Cell (u * q) q ≤ 641 :=
    cell_le_641 hn1 (by omega) (Nat.le_mul_of_pos_left q hu)
  have h3 : ∑ j ∈ Icc 2 7, ((if X / 4 < q ^ j then 1 else 0 : ℕ) +
      (if X < q ^ j then 1 else 0)) ≤ 12 := by
    calc _ ≤ ∑ _j ∈ Icc 2 7, 2 := sum_le_sum fun j _ => by split_ifs <;> simp
      _ = 12 := by simp
  have h4 : ∑ e ∈ u.divisors.filter Squarefree,
      ((if e ^ 641 ≤ (u * q) ^ 362 then 1 else 0 : ℕ) +
        (if (e * q) ^ 641 ≤ (u * q) ^ 362 then 0 else 1)) ≤
      2 * (u.divisors.filter Squarefree).card := by
    calc _ ≤ ∑ _e ∈ u.divisors.filter Squarefree, 2 :=
          sum_le_sum fun e _ => by split_ifs <;> simp
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  unfold score
  omega

lemma score_lt {X u q : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hω : u.primeFactors.card ≤ 7) :
    score X u q < 5440 := by
  have h1 := score_le (X := X) hu hq
  have h2 := card_sqfree_le hu.ne' hω
  omega

lemma sameCells_of_score {X u q q' : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hqq : q ≤ q')
    (heq : score X u q = score X u q') : SameCells X u q q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := score_parts (X := X) hu hq hqq
  have hn1 : 1 < u * q := by nlinarith
  have hn1' : 1 < u * q' := by nlinarith
  have hA := sum_le_sum h1
  have hR := sum_le_sum fun j hj => add_le_add (h3 j hj) (h4 j hj)
  have hE := sum_le_sum fun e he => add_le_add (h5 e he).1 (h5 e he).2
  unfold score at heq
  have hAeq : (∑ p ∈ u.primeFactors, (641 - ds4Cell (u * q) p)) =
      ∑ p ∈ u.primeFactors, (641 - ds4Cell (u * q') p) := by omega
  have hBeq : ds4Cell (u * q) q = ds4Cell (u * q') q' := by omega
  have hReq : (∑ j ∈ Icc 2 7, ((if X / 4 < q ^ j then 1 else 0 : ℕ) +
      (if X < q ^ j then 1 else 0))) = ∑ j ∈ Icc 2 7,
      ((if X / 4 < q' ^ j then 1 else 0 : ℕ) + (if X < q' ^ j then 1 else 0)) := by omega
  have hEeq : (∑ e ∈ u.divisors.filter Squarefree,
      ((if e ^ 641 ≤ (u * q) ^ 362 then 1 else 0 : ℕ) +
        (if (e * q) ^ 641 ≤ (u * q) ^ 362 then 0 else 1))) =
      ∑ e ∈ u.divisors.filter Squarefree,
      ((if e ^ 641 ≤ (u * q') ^ 362 then 1 else 0 : ℕ) +
        (if (e * q') ^ 641 ≤ (u * q') ^ 362 then 0 else 1)) := by omega
  have hAall := (sum_eq_sum_iff_of_le h1).mp hAeq
  have hRall := (sum_eq_sum_iff_of_le fun j hj => add_le_add (h3 j hj) (h4 j hj)).mp hReq
  have hEall := (sum_eq_sum_iff_of_le fun e he => add_le_add (h5 e he).1 (h5 e he).2).mp hEeq
  refine ⟨fun p hp => ?_, hBeq, ?_, fun e he hsq => ?_⟩
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.le_of_dvd hu (Nat.dvd_of_mem_primeFactors hp)
    have c1 := cell_le_641 hn1 hpp.pos (hpu.trans (Nat.le_mul_of_pos_right u (by omega)))
    have c2 := cell_le_641 hn1' hpp.pos (hpu.trans (Nat.le_mul_of_pos_right u (by omega)))
    have := hAall p hp
    omega
  · have hj (j : ℕ) (hj : j ∈ Icc 2 7) : (X / 4 < q ^ j ↔ X / 4 < q' ^ j) ∧
        (X < q ^ j ↔ X < q' ^ j) := by
      have e := hRall j hj
      have a := h3 j hj
      have b := h4 j hj
      constructor
      · apply iff_of_ite_eq
        omega
      · apply iff_of_ite_eq
        omega
    constructor
    · rintro ⟨j, hjm, hjI⟩
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hjI
      refine ⟨j, hjm, mem_Ioc.mpr ⟨(hj j hjm).1.mp hlo, ?_⟩⟩
      by_contra hc
      exact (not_lt.mpr hhi) ((hj j hjm).2.mpr (not_le.mp hc))
    · rintro ⟨j, hjm, hjI⟩
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hjI
      refine ⟨j, hjm, mem_Ioc.mpr ⟨(hj j hjm).1.mpr hlo, ?_⟩⟩
      by_contra hc
      exact (not_lt.mpr hhi) ((hj j hjm).2.mp (not_le.mp hc))
  · have hmem : e ∈ u.divisors.filter Squarefree :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he, hu.ne'⟩, hsq⟩
    have e1 := hEall e hmem
    obtain ⟨a1, a2⟩ := h5 e hmem
    constructor
    · apply iff_of_ite_eq
      omega
    · apply iff_of_ite_eq'
      omega

lemma sameCells_symm {X u q q' : ℕ} (h : SameCells X u q q') : SameCells X u q' q :=
  ⟨fun p hp => (h.base p hp).symm, h.top.symm, h.root.symm,
    fun e he hsq => ⟨(h.elig e he hsq).1.symm, (h.elig e he hsq).2.symm⟩⟩

/-- A level set of a monotone function on an interval is an interval. -/
lemma level_interval {σ : ℕ → ℕ} {lo hi : ℕ} (hσ : ∀ q q', lo < q → q ≤ q' → σ q ≤ σ q')
    (s : ℕ) : ∃ a b : ℕ, b ≤ hi ∧ (Ioc lo hi).filter (fun q => σ q = s) = Ioc a b := by
  set S := (Ioc lo hi).filter (fun q => σ q = s) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, 0, Nat.zero_le _, by rw [h]; rfl⟩
  · have hmin := S.min'_mem h
    have hmax := S.max'_mem h
    obtain ⟨hminI, hmins⟩ := mem_filter.mp hmin
    obtain ⟨hmaxI, hmaxs⟩ := mem_filter.mp hmax
    obtain ⟨hlo1, -⟩ := mem_Ioc.mp hminI
    obtain ⟨-, hhi2⟩ := mem_Ioc.mp hmaxI
    refine ⟨S.min' h - 1, S.max' h, hhi2, ?_⟩
    ext r
    constructor
    · intro hr
      have h1 := S.min'_le r hr
      have h2 := S.le_max' r hr
      exact mem_Ioc.mpr ⟨by omega, h2⟩
    · intro hr
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hr
      have h1' : S.min' h ≤ r := by omega
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h2.trans hhi2⟩, ?_⟩
      have a := hσ _ _ hlo1 h1'
      have b := hσ _ _ (by omega) h2
      omega

end Ds4Signs

end
end Goldbach

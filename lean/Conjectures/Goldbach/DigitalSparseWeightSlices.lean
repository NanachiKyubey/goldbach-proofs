import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
Relative power saving for Binary Goldbach exceptions on binary-digit weight slices
between quarter and three-quarter filling in any base at least two.

Adapts the circle-method exceptional-set framework of James Cumberbatch,
Digitally Restricted Sets and the Goldbach Conjecture: An Exceptional Set Result,
arXiv:2402.07921v1 (CC BY 4.0), combined with a saddle-point tilted Riesz-product
moment bound on fixed Hamming weight slices and the verified major-arc and minor-arc
estimates from Conjectures.Goldbach.BinaryShiftExceptionUnion.
-/

section

open scoped BigOperators Classical Topology
open Finset Filter MeasureTheory intervalIntegral

namespace Conjectures.Goldbach.DigitalSparseWeightSlices_aux

/-! ### Section 1: Digit Bijection, Top-Digit Localization, and Binomial Saddle Bounds -/

def evalDigits (b : ℕ) (I : Finset ℕ) : ℕ :=
  ∑ i ∈ I, b ^ i

lemma sum_pow_range_lt {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (∑ i ∈ Finset.range k, b ^ i) < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h2 : 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
    omega

lemma evalDigits_lt_pow {b k : ℕ} (hb : 2 ≤ b) {I : Finset ℕ} (hI : I ⊆ Finset.range k) :
    evalDigits b I < b ^ k :=
  (Finset.sum_le_sum_of_subset hI).trans_lt (sum_pow_range_lt hb k)

lemma evalDigits_div_pow_mod {b : ℕ} (hb : 2 ≤ b) (I : Finset ℕ) (i : ℕ) :
    (evalDigits b I / b ^ i) % b = if i ∈ I then 1 else 0 := by
  have hb0 : 0 < b ^ i := pow_pos (by omega) i
  have hsplit : evalDigits b I =
      evalDigits b (I.filter (fun u => u < i)) + evalDigits b (I.filter (fun u => i ≤ u)) := by
    unfold evalDigits
    exact (Finset.sum_filter_add_sum_filter_not I (fun u => u < i) (fun u => b ^ u)).symm.trans
      (by congr 2; ext u; simp)
  have hlt : evalDigits b (I.filter (fun u => u < i)) < b ^ i := by
    apply evalDigits_lt_pow hb
    intro u hu
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  let q : ℕ := ∑ u ∈ I.filter (fun u => i < u), b ^ (u - (i + 1))
  let d : ℕ := if i ∈ I then 1 else 0
  have hge : evalDigits b (I.filter (fun u => i ≤ u)) = (d + b * q) * b ^ i := by
    have hpart : I.filter (fun u => i ≤ u) =
        (if i ∈ I then ({i} : Finset ℕ) else ∅) ∪ I.filter (fun u => i < u) := by
      ext u
      by_cases hi : i ∈ I
      · simp only [hi, ite_true, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨huI, hui⟩
          by_cases heq : u = i
          · exact Or.inl heq
          · exact Or.inr ⟨huI, lt_of_le_of_ne hui (Ne.symm heq)⟩
        · rintro (rfl | ⟨huI, hui⟩)
          · exact ⟨hi, le_rfl⟩
          · exact ⟨huI, hui.le⟩
      · simp only [hi, ite_false, Finset.empty_union, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne h2 (fun he => hi (he ▸ h1))⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩⟩
    have hdisj : Disjoint (if i ∈ I then ({i} : Finset ℕ) else ∅) (I.filter (fun u => i < u)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hgt := (Finset.mem_filter.mp hu2).2
      by_cases hi : i ∈ I
      · simp [hi] at hu1; omega
      · simp [hi] at hu1
    unfold evalDigits
    rw [hpart, Finset.sum_union hdisj]
    have hmid : (∑ u ∈ (if i ∈ I then ({i} : Finset ℕ) else ∅), b ^ u) = d * b ^ i := by
      by_cases hi : i ∈ I <;> simp [d, hi]
    have hhi : (∑ u ∈ I.filter (fun u => i < u), b ^ u) = b * q * b ^ i := by
      dsimp only [q]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hgt : i + 1 ≤ u := (Finset.mem_filter.mp hu).2
      have heq : u = (u - (i + 1)) + i + 1 := by omega
      calc
        b ^ u = b ^ ((u - (i + 1)) + i + 1) := by rw [← heq]
        _ = b * b ^ (u - (i + 1)) * b ^ i := by
          rw [pow_succ', pow_add]
          ring
    rw [hmid, hhi, add_mul]
  rw [hsplit, hge, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left]
  have hd : d < b := by dsimp [d]; split_ifs <;> omega
  exact Nat.mod_eq_of_lt hd

lemma evalDigits_injective {b : ℕ} (hb : 2 ≤ b) : Function.Injective (evalDigits b) := by
  intro I J hIJ
  ext i
  have h := congrArg (fun n => (n / b ^ i) % b) hIJ
  rw [evalDigits_div_pow_mod hb, evalDigits_div_pow_mod hb] at h
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [hi, hj] at h ⊢

lemma eq_evalDigits_of_digits_le_one {b : ℕ} (hb : 2 ≤ b) :
    ∀ k n : ℕ, n < b ^ k → (∀ i < k, (n / b ^ i) % b ≤ 1) →
      evalDigits b ((Finset.range k).filter (fun i => (n / b ^ i) % b = 1)) = n
  | 0, n, hn, _ => by
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, evalDigits]
  | k + 1, n, hn, hdig => by
    have hn' : n / b < b ^ k := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hdig' : ∀ i < k, ((n / b) / b ^ i) % b ≤ 1 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (i + 1) (by omega)
    have ih := eq_evalDigits_of_digits_le_one hb k (n / b) hn' hdig'
    have hd0 : n % b ≤ 1 := by simpa using hdig 0 (by omega)
    let I0 : Finset ℕ := if n % b = 1 then {0} else ∅
    let I1 : Finset ℕ := ((Finset.range k).filter (fun i => ((n / b) / b ^ i) % b = 1)).image (· + 1)
    have hfilt : (Finset.range (k + 1)).filter (fun i => (n / b ^ i) % b = 1) = I0 ∪ I1 := by
      ext m
      cases m with
      | zero =>
        simp only [I0, I1, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, pow_zero, Nat.div_one]
        constructor
        · rintro ⟨_, hm⟩
          left
          simp [hm]
        · rintro (hm | ⟨a, _, ha⟩)
          · by_cases h1 : n % b = 1
            · exact ⟨by omega, h1⟩
            · simp [h1] at hm
          · omega
      | succ m =>
        simp only [I0, I1, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_image]
        have hdiv : n / b ^ (m + 1) = (n / b) / b ^ m := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        constructor
        · rintro ⟨hm1, hm2⟩
          right
          exact ⟨m, ⟨by omega, by rwa [← hdiv]⟩, rfl⟩
        · rintro (hm | ⟨a, ⟨ha1, ha2⟩, ham⟩)
          · by_cases h1 : n % b = 1 <;> simp [h1] at hm
          · obtain rfl : a = m := by omega
            exact ⟨by omega, by rwa [hdiv]⟩
    have hdisj : Disjoint I0 I1 := by
      rw [Finset.disjoint_left]
      intro m hm0 hm1
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm1
      by_cases h1 : n % b = 1 <;> simp [I0, h1] at hm0
    rw [hfilt]
    unfold evalDigits
    rw [Finset.sum_union hdisj]
    have hs0 : (∑ i ∈ I0, b ^ i) = n % b := by
      dsimp [I0]
      by_cases h1 : n % b = 1
      · simp [h1]
      · have h0 : n % b = 0 := by omega
        simp [h0]
    have hs1 : (∑ i ∈ I1, b ^ i) = b * (n / b) := by
      dsimp [I1]
      rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
      have hmul : (∑ x ∈ (Finset.range k).filter (fun i => ((n / b) / b ^ i) % b = 1), b ^ (x + 1)) =
          b * evalDigits b ((Finset.range k).filter (fun i => ((n / b) / b ^ i) % b = 1)) := by
        unfold evalDigits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ']
      rw [hmul, ih]
    rw [hs0, hs1, Nat.mod_add_div]

def weightSlice (b k j : ℕ) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun n : ℕ =>
    (∀ i < k, (n / b ^ i) % b ≤ 1) ∧
    ((Finset.range k).filter (fun i => (n / b ^ i) % b = 1)).card = j)

lemma weightSlice_eq_image {b k j : ℕ} (hb : 2 ≤ b) :
    weightSlice b k j = ((Finset.range k).powersetCard j).image (evalDigits b) := by
  ext n
  simp only [weightSlice, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hn, hdig, hcard⟩
    refine ⟨(Finset.range k).filter (fun i => (n / b ^ i) % b = 1),
      ⟨Finset.filter_subset _ _, hcard⟩, eq_evalDigits_of_digits_le_one hb k n hn hdig⟩
  · rintro ⟨I, ⟨hIsub, hIcard⟩, rfl⟩
    refine ⟨evalDigits_lt_pow hb hIsub, ?_, ?_⟩
    · intro i _
      rw [evalDigits_div_pow_mod hb]
      split_ifs <;> omega
    · have hfeq : (Finset.range k).filter (fun i => (evalDigits b I / b ^ i) % b = 1) = I := by
        ext i
        simp only [Finset.mem_filter, evalDigits_div_pow_mod hb]
        constructor
        · rintro ⟨_, hi⟩
          by_cases hmem : i ∈ I
          · exact hmem
          · simp [hmem] at hi
        · intro hi
          exact ⟨hIsub hi, by simp [hi]⟩
      rw [hfeq, hIcard]

lemma card_weightSlice {b k j : ℕ} (hb : 2 ≤ b) :
    (weightSlice b k j).card = Nat.choose k j := by
  rw [weightSlice_eq_image hb, Finset.card_image_of_injective _ (evalDigits_injective hb),
    Finset.card_powersetCard, Finset.card_range]

lemma top_digit_bounds {b k : ℕ} (hb : 2 ≤ b) {I : Finset ℕ}
    (hI : I ⊆ Finset.range k) (hne : I.Nonempty) :
    I.max' hne < k ∧ b ^ (I.max' hne) ≤ evalDigits b I ∧ evalDigits b I < 2 * b ^ (I.max' hne) := by
  have hmI : I.max' hne ∈ I := Finset.max'_mem I hne
  have hmk : I.max' hne < k := Finset.mem_range.mp (hI hmI)
  have hlo : b ^ (I.max' hne) ≤ evalDigits b I :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmI
  have herase : I.erase (I.max' hne) ⊆ Finset.range (I.max' hne) := by
    intro u hu
    obtain ⟨hne_u, huI⟩ := Finset.mem_erase.mp hu
    have hle : u ≤ I.max' hne := Finset.le_max' I u huI
    exact Finset.mem_range.mpr (by omega)
  have hlt : evalDigits b (I.erase (I.max' hne)) < b ^ (I.max' hne) := evalDigits_lt_pow hb herase
  have hsum : evalDigits b I = b ^ (I.max' hne) + evalDigits b (I.erase (I.max' hne)) := by
    unfold evalDigits
    exact (Finset.add_sum_erase I (fun i => b ^ i) hmI).symm
  exact ⟨hmk, hlo, by omega⟩

lemma weightSlice_subset_low_union_dyadic {b k j m₀ : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) :
    weightSlice b k j ⊆ weightSlice b m₀ j ∪
      (Finset.Ico m₀ k).biUnion
        (fun m => (weightSlice b k j).filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)) := by
  intro n hn
  have hn' := hn
  rw [weightSlice_eq_image hb, Finset.mem_image] at hn'
  obtain ⟨I, hI, rfl⟩ := hn'
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  let m := I.max' hne
  by_cases hm : m < m₀
  · apply Finset.mem_union_left
    rw [weightSlice_eq_image hb, Finset.mem_image]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨?_, hIcard⟩, rfl⟩
    intro u hu
    have hle : u ≤ m := Finset.le_max' I u hu
    exact Finset.mem_range.mpr (by omega)
  · apply Finset.mem_union_right
    obtain ⟨hmk, hlo, hhi⟩ := top_digit_bounds hb hIsub hne
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega, hmk⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hn, hlo, hhi.le⟩

lemma choose_succ_mul_eq : ∀ n v : ℕ, (v + 1) * Nat.choose n (v + 1) = (n - v) * Nat.choose n v
  | 0, _ => by simp
  | n + 1, 0 => by simp [mul_comm]
  | n + 1, v + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
    have h1 := choose_succ_mul_eq n v
    have h2 := choose_succ_mul_eq n (v + 1)
    by_cases hvn : v < n
    · have hsub : n - v = (n - (v + 1)) + 1 := by omega
      rw [hsub] at h1 ⊢
      nlinarith
    · have hv1 : Nat.choose n (v + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hv2 : n - v = 0 := by omega
      simp [hv1, hv2] at h1 ⊢
      nlinarith

lemma binomial_mode_max {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (m : ℕ) (hm : m ≤ k) :
    (Nat.choose k m : ℝ) * ((j : ℝ) / k) ^ m * (((k - j : ℕ) : ℝ) / k) ^ (k - m) ≤
      (Nat.choose k j : ℝ) * ((j : ℝ) / k) ^ j * (((k - j : ℕ) : ℝ) / k) ^ (k - j) := by
  let p : ℝ := (j : ℝ) / k
  let q : ℝ := ((k - j : ℕ) : ℝ) / k
  let f (u : ℕ) : ℝ := (Nat.choose k u : ℝ) * p ^ u * q ^ (k - u)
  change f m ≤ f j
  have hstep (u : ℕ) (hu : u < k) :
      ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * f (u + 1) =
        ((k - u : ℕ) : ℝ) * (j : ℝ) * f u := by
    dsimp only [f, p, q]
    have hqpow : (((k - j : ℕ) : ℝ) / k) ^ (k - u) =
        (((k - j : ℕ) : ℝ) / k) ^ (k - (u + 1)) * (((k - j : ℕ) : ℝ) / k) := by
      have hsub : k - u = (k - (u + 1)) + 1 := by omega
      rw [hsub, pow_succ]
    have hppow : ((j : ℝ) / k) ^ (u + 1) = ((j : ℝ) / k) ^ u * ((j : ℝ) / k) := pow_succ _ u
    have hchooseR : ((u + 1 : ℕ) : ℝ) * (Nat.choose k (u + 1) : ℝ) =
        ((k - u : ℕ) : ℝ) * (Nat.choose k u : ℝ) := by exact_mod_cast choose_succ_mul_eq k u
    rw [hppow, hqpow]
    calc
      ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) *
          ((Nat.choose k (u + 1) : ℝ) * (((j : ℝ) / k) ^ u * ((j : ℝ) / k)) *
            (((k - j : ℕ) : ℝ) / k) ^ (k - (u + 1)))
        = (((u + 1 : ℕ) : ℝ) * (Nat.choose k (u + 1) : ℝ)) * (j : ℝ) *
            (((j : ℝ) / k) ^ u * (((k - j : ℕ) : ℝ) / k) ^ (k - (u + 1)) *
              (((k - j : ℕ) : ℝ) / k)) := by ring
      _ = (((k - u : ℕ) : ℝ) * (Nat.choose k u : ℝ)) * (j : ℝ) *
            (((j : ℝ) / k) ^ u * (((k - j : ℕ) : ℝ) / k) ^ (k - (u + 1)) *
              (((k - j : ℕ) : ℝ) / k)) := by rw [hchooseR]
      _ = ((k - u : ℕ) : ℝ) * (j : ℝ) *
            ((Nat.choose k u : ℝ) * ((j : ℝ) / k) ^ u *
              ((((k - j : ℕ) : ℝ) / k) ^ (k - (u + 1)) * (((k - j : ℕ) : ℝ) / k))) := by ring
  have hf_nonneg (u : ℕ) : 0 ≤ f u := by dsimp [f, p, q]; positivity
  have hkj_pos : 0 < k - j := Nat.sub_pos_of_lt hjk
  have hup : ∀ u : ℕ, u < j → f u ≤ f (u + 1) := by
    intro u huj
    have hst := hstep u (huj.trans hjk)
    have hpos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast Nat.succ_pos u) (by exact_mod_cast hkj_pos)
    have hcoef : ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ≤ ((k - u : ℕ) : ℝ) * (j : ℝ) := by
      exact_mod_cast (show (u + 1) * (k - j) ≤ (k - u) * j by
        have hksub : k = j + (k - j) := (Nat.add_sub_of_le hjk.le).symm
        have husub : k = u + (k - u) := (Nat.add_sub_of_le (huj.trans hjk).le).symm
        nlinarith)
    nlinarith [hf_nonneg u]
  have hdown : ∀ u : ℕ, j ≤ u → u < k → f (u + 1) ≤ f u := by
    intro u hju huk
    have hst := hstep u huk
    have hpos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast Nat.succ_pos u) (by exact_mod_cast hkj_pos)
    have hcoef : ((k - u : ℕ) : ℝ) * (j : ℝ) ≤ ((u + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) := by
      exact_mod_cast (show (k - u) * j ≤ (u + 1) * (k - j) by
        have hksub : k = j + (k - j) := (Nat.add_sub_of_le hjk.le).symm
        have husub : k = u + (k - u) := (Nat.add_sub_of_le huk.le).symm
        nlinarith)
    nlinarith [hf_nonneg u]
  by_cases hmj : m ≤ j
  · obtain ⟨d, hd⟩ : ∃ d, j = m + d := Nat.exists_eq_add_of_le hmj
    have hind : ∀ d : ℕ, m + d ≤ j → f m ≤ f (m + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hmd
        exact (ih (by omega)).trans (hup (m + d) (by omega))
    simpa [← hd] using hind d (by omega)
  · have hjm : j ≤ m := by omega
    obtain ⟨d, hd⟩ : ∃ d, m = j + d := Nat.exists_eq_add_of_le hjm
    have hind : ∀ d : ℕ, j + d ≤ k → f (j + d) ≤ f j := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hjdk
        exact (hdown (j + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [← hd] using hind d (by omega)

lemma one_le_mode_mass {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    1 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) *
      ((j : ℝ) / k) ^ j * (((k - j : ℕ) : ℝ) / k) ^ (k - j) := by
  let p : ℝ := (j : ℝ) / k
  let q : ℝ := ((k - j : ℕ) : ℝ) / k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpq : p + q = 1 := by
    dsimp [p, q]
    have hsub : (j : ℝ) + ((k - j : ℕ) : ℝ) = k := by exact_mod_cast Nat.add_sub_of_le hjk.le
    rw [← add_div, hsub, div_self hk0]
  have hbinom : (1 : ℝ) = ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * p ^ m * q ^ (k - m) := by
    calc
      (1 : ℝ) = (p + q) ^ k := by rw [hpq, one_pow]
      _ = ∑ m ∈ Finset.range (k + 1), p ^ m * q ^ (k - m) * (Nat.choose k m : ℝ) := add_pow p q k
      _ = _ := Finset.sum_congr rfl fun m _ => by ring
  rw [hbinom]
  calc
    (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * p ^ m * q ^ (k - m))
      ≤ ∑ _m ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * p ^ j * q ^ (k - j) :=
        Finset.sum_le_sum fun m hm =>
          binomial_mode_max hj1 hjk m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    _ = ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * p ^ j * q ^ (k - j) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma saddle_tilt_le {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    let r : ℝ := (j : ℝ) / ((k - j : ℕ) : ℝ)
    (1 + r) ^ k / r ^ j ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
  intro r
  have hkj0 : (0 : ℝ) < (k - j : ℕ) := by exact_mod_cast (show 0 < k - j by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr0 : 0 < r := div_pos hj0 hkj0
  have h1r : 1 + r = (k : ℝ) / ((k - j : ℕ) : ℝ) := by
    dsimp [r]
    rw [one_add_div hkj0.ne']
    congr 1
    exact_mod_cast Nat.sub_add_cancel hjk.le
  have hratio : r ^ j / (1 + r) ^ k = ((j : ℝ) / k) ^ j * (((k - j : ℕ) : ℝ) / k) ^ (k - j) := by
    rw [h1r]
    dsimp [r]
    rw [div_pow, div_pow, div_pow, div_pow]
    have hsplit : (k : ℝ) ^ k = (k : ℝ) ^ j * (k : ℝ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk.le]
    have hksplit : ((k - j : ℕ) : ℝ) ^ k = ((k - j : ℕ) : ℝ) ^ j * ((k - j : ℕ) : ℝ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk.le]
    rw [hsplit, hksplit]
    field_simp [hkj0.ne', hk0.ne']
  have hmode := one_le_mode_mass hj1 hjk
  have hmode' : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * (r ^ j / (1 + r) ^ k) := by
    rw [hratio]
    linarith
  rw [div_le_iff₀ (pow_pos hr0 j)]
  have hm := mul_le_mul_of_nonneg_left hmode' (pow_pos (by linarith : 0 < 1 + r) k).le
  have heq : (1 + r) ^ k * (((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * (r ^ j / (1 + r) ^ k)) =
      ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * r ^ j := by
    field_simp [(pow_pos (by linarith : 0 < 1 + r) k).ne']
  linarith

lemma choose_sub_le {k j r u : ℕ} (hk4 : 4 ≤ k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (hr : r ≤ k) (hur : u ≤ r) (huj : u ≤ j) :
    (Nat.choose (k - r) (j - u) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r * (Nat.choose k j : ℝ) := by
  have hj1 : 1 ≤ j := by omega
  have hjk : j < k := by omega
  by_cases hjhi : j - u ≤ k - r
  · let p : ℝ := (j : ℝ) / k
    let q : ℝ := ((k - j : ℕ) : ℝ) / k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hp34 : p ≤ 3 / 4 := by
      dsimp [p]
      rw [div_le_iff₀ hk0]
      have hhiR : (4 : ℝ) * j ≤ 3 * k := by exact_mod_cast hhi
      linarith
    have hq34 : q ≤ 3 / 4 := by
      dsimp [q]
      rw [div_le_iff₀ hk0]
      have hloR : (k : ℝ) ≤ 4 * j := by exact_mod_cast hlo
      have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := by exact_mod_cast Nat.cast_sub hjk.le
      linarith
    have hpq : p + q = 1 := by
      dsimp [p, q]
      have hsub : (j : ℝ) + ((k - j : ℕ) : ℝ) = k := by exact_mod_cast Nat.add_sub_of_le hjk.le
      rw [← add_div, hsub, div_self hk0.ne']
    have hsingle : (Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u)) ≤ 1 := by
      have hmem : j - u ∈ Finset.range ((k - r) + 1) := Finset.mem_range.mpr (by omega)
      calc
        (Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u))
          ≤ ∑ m ∈ Finset.range ((k - r) + 1),
              (Nat.choose (k - r) m : ℝ) * p ^ m * q ^ ((k - r) - m) :=
            Finset.single_le_sum
              (f := fun m => (Nat.choose (k - r) m : ℝ) * p ^ m * q ^ ((k - r) - m))
              (fun m _ => by positivity) hmem
        _ = ∑ m ∈ Finset.range ((k - r) + 1),
              p ^ m * q ^ ((k - r) - m) * (Nat.choose (k - r) m : ℝ) :=
            Finset.sum_congr rfl fun m _ => by ring
        _ = (p + q) ^ (k - r) := (add_pow p q (k - r)).symm
        _ = 1 := by rw [hpq, one_pow]
    have hpow_r : p ^ u * q ^ (r - u) ≤ (3 / 4 : ℝ) ^ r := by
      calc
        p ^ u * q ^ (r - u) ≤ (3 / 4 : ℝ) ^ u * (3 / 4 : ℝ) ^ (r - u) :=
          mul_le_mul (pow_le_pow_left₀ hp0 hp34 u) (pow_le_pow_left₀ hq0 hq34 (r - u))
            (pow_nonneg hq0 _) (by positivity)
        _ = (3 / 4 : ℝ) ^ r := by rw [← pow_add, Nat.add_sub_of_le hur]
    have hp_split : p ^ j = p ^ u * p ^ (j - u) := by
      rw [← pow_add, Nat.add_sub_of_le huj]
    have hq_split : q ^ (k - j) = q ^ (r - u) * q ^ ((k - r) - (j - u)) := by
      rw [← pow_add]
      congr 1
      omega
    have hprod : (Nat.choose (k - r) (j - u) : ℝ) * (p ^ j * q ^ (k - j)) ≤ (3 / 4 : ℝ) ^ r := by
      calc
        (Nat.choose (k - r) (j - u) : ℝ) * (p ^ j * q ^ (k - j))
          = (p ^ u * q ^ (r - u)) *
              ((Nat.choose (k - r) (j - u) : ℝ) * p ^ (j - u) * q ^ ((k - r) - (j - u))) := by
            rw [hp_split, hq_split]
            ring
        _ ≤ (3 / 4 : ℝ) ^ r * 1 :=
          mul_le_mul hpow_r hsingle (by positivity) (by positivity)
        _ = (3 / 4 : ℝ) ^ r := mul_one _
    have hmode := one_le_mode_mass hj1 hjk
    change 1 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) * p ^ j * q ^ (k - j) at hmode
    nlinarith [mul_le_mul_of_nonneg_left hmode (show 0 ≤ (3 / 4 : ℝ) ^ r by positivity),
      mul_le_mul_of_nonneg_left hprod (show 0 ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) by positivity)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    positivity

lemma multiples_in_weightSlice_le {b k j r q : ℕ} (hb : 2 ≤ b)
    (hk4 : 4 ≤ k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (hr : r ≤ k) (hq : b ^ r ≤ q) :
    (((weightSlice b k j).filter (fun n => q ∣ n)).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r * ((weightSlice b k j).card : ℝ) := by
  let Z := (weightSlice b k j).filter (fun n => q ∣ n)
  let U := (Finset.range (r + 1)).biUnion (fun u =>
    if u ≤ j then weightSlice b (k - r) (j - u) else ∅)
  have hmap : Set.MapsTo (fun n => n / b ^ r) (Z : Set ℕ) (U : Set ℕ) := by
    intro n hn
    have hnw : n ∈ weightSlice b k j := (Finset.mem_filter.mp hn).1
    rw [weightSlice_eq_image hb, Finset.mem_image] at hnw
    obtain ⟨I, hI, rfl⟩ := hnw
    obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
    let I_lo := I.filter (fun i => i < r)
    let I_hi := (I.filter (fun i => r ≤ i)).image (fun i => i - r)
    have hsplit : evalDigits b I = evalDigits b I_lo + evalDigits b I_hi * b ^ r := by
      have hp : evalDigits b I = evalDigits b I_lo + evalDigits b (I.filter (fun i => r ≤ i)) := by
        unfold evalDigits
        exact (Finset.sum_filter_add_sum_filter_not I (fun i => i < r) (fun i => b ^ i)).symm.trans
          (by congr 2; ext i; simp)
      rw [hp]
      congr 1
      unfold evalDigits
      rw [Finset.sum_image (by
        intro x hx y hy hxy
        dsimp at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hri : r ≤ i := (Finset.mem_filter.mp hi).2
      rw [← pow_add, Nat.sub_add_cancel hri]
    have hlt : evalDigits b I_lo < b ^ r :=
      evalDigits_lt_pow hb (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    have hdiv : evalDigits b I / b ^ r = evalDigits b I_hi := by
      rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) r), Nat.div_eq_of_lt hlt, zero_add]
    have hu_le_r : I_lo.card ≤ r := by
      calc
        I_lo.card ≤ (Finset.range r).card :=
          Finset.card_le_card (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        _ = r := Finset.card_range r
    have hu_le_j : I_lo.card ≤ j :=
      (Finset.card_le_card (Finset.filter_subset _ I)).trans_eq hIcard
    have hcard_hi : I_hi.card = j - I_lo.card := by
      have hsum_card : I_lo.card + (I.filter (fun i => r ≤ i)).card = j := by
        have hc := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => i < r)
        have hfeq : I.filter (fun i => ¬ i < r) = I.filter (fun i => r ≤ i) := by
          ext i; simp
        rw [hfeq, hIcard] at hc
        exact hc
      have hinj_card : I_hi.card = (I.filter (fun i => r ≤ i)).card :=
        Finset.card_image_of_injOn (by
          intro x hx y hy hxy
          dsimp at hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          omega)
      omega
    have hsub_hi : I_hi ⊆ Finset.range (k - r) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hik : i < k := Finset.mem_range.mp (hIsub (Finset.mem_filter.mp hi).1)
      have hri : r ≤ i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    change evalDigits b I / b ^ r ∈ U
    rw [hdiv]
    refine Finset.mem_biUnion.mpr ⟨I_lo.card, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [hu_le_j, ite_true, weightSlice_eq_image hb, Finset.mem_image, Finset.mem_powersetCard]
    exact ⟨I_hi, ⟨hsub_hi, hcard_hi⟩, rfl⟩
  have hinj : Set.InjOn (fun n => n / b ^ r) (Z : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hqx : q ∣ x := (Finset.mem_filter.mp hx).2
    have hqy : q ∣ y := (Finset.mem_filter.mp hy).2
    obtain ⟨P, hP⟩ : ∃ P : ℕ, b ^ r * (y / b ^ r) = P := ⟨b ^ r * (y / b ^ r), rfl⟩
    obtain ⟨Rx, hRx⟩ : ∃ Rx : ℕ, x % b ^ r = Rx := ⟨x % b ^ r, rfl⟩
    obtain ⟨Ry, hRy⟩ : ∃ Ry : ℕ, y % b ^ r = Ry := ⟨y % b ^ r, rfl⟩
    have hx_eq : P + Rx = x := by
      rw [← hP, ← hRx, ← hxy]
      exact Nat.div_add_mod x (b ^ r)
    have hy_eq : P + Ry = y := by
      rw [← hP, ← hRy]
      exact Nat.div_add_mod y (b ^ r)
    have hrx : Rx < b ^ r := hRx ▸ Nat.mod_lt x (pow_pos (by omega) r)
    have hry : Ry < b ^ r := hRy ▸ Nat.mod_lt y (pow_pos (by omega) r)
    by_cases hle : x ≤ y
    · have hsub : y - x < q := by omega
      have hdvd : q ∣ y - x := Nat.dvd_sub hqy hqx
      have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub
      omega
    · have hsub : x - y < q := by omega
      have hdvd : q ∣ x - y := Nat.dvd_sub hqx hqy
      have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub
      omega
  have hcard_le : Z.card ≤ U.card := Finset.card_le_card_of_injOn _ hmap hinj
  have hU_le : (U.card : ℝ) ≤
      ∑ _u ∈ Finset.range (r + 1), ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r * (Nat.choose k j : ℝ) := by
    have h1 : (U.card : ℝ) ≤ ∑ u ∈ Finset.range (r + 1),
        ((if u ≤ j then weightSlice b (k - r) (j - u) else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans (Finset.sum_le_sum fun u hu => ?_)
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases huj : u ≤ j
    · simp only [huj, ite_true, card_weightSlice hb]
      exact choose_sub_le hk4 hlo hhi hr hur huj
    · simp only [huj, ite_false, Finset.card_empty, Nat.cast_zero]
      positivity
  rw [card_weightSlice hb]
  calc
    (Z.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ _u ∈ Finset.range (r + 1), ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r * (Nat.choose k j : ℝ) := hU_le
    _ = ((k + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r * (Nat.choose k j : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-! ### Section 2: Tilted Riesz-Product Even-Moment Bound and Young-Hölder Inequality -/

lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α]
    (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma cont_finset_prod {ι α : Type*} [TopologicalSpace α] [CommMonoid α] [ContinuousMul α]
    (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma interval_integral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  have hboth : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume (0 : ℝ) 1 ∧
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfa : IntervalIntegrable (f a) volume (0 : ℝ) 1 := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨hfa.add hsum_int, (intervalIntegral.integral_add hfa hsum_int).trans (by rw [hsum_eq])⟩
  exact hboth.2

noncomputable abbrev wave : ℝ → ℂ := GoldbachPolynomialMinor205.wave

lemma wave_zero : wave 0 = 1 := by
  simp [wave, GoldbachPolynomialMinor205.wave]

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave GoldbachPolynomialMinor205.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_int (z : ℤ) : wave (z : ℝ) = 1 := by
  unfold wave GoldbachPolynomialMinor205.wave
  convert Complex.exp_int_mul_two_pi_mul_I z using 1
  congr 1
  push_cast
  ring

lemma wave_add_nat (x : ℝ) (a : ℕ) : wave (x + (a : ℝ)) = wave x := by
  rw [wave_add, show (a : ℝ) = ((a : ℤ) : ℝ) by simp, wave_int, mul_one]

lemma wave_neg (x : ℝ) : wave (-x) = starRingEnd ℂ (wave x) := by
  unfold wave GoldbachPolynomialMinor205.wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma wave_continuous : Continuous wave := by
  unfold wave GoldbachPolynomialMinor205.wave
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma integral_wave_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, wave ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [wave_zero]
  · simp only [hm, ite_false]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (Int.cast_ne_zero.mpr hm))
      · exact Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (wave ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      have hcancel : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = wave ((m : ℝ) * t) := by
        have hcc : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = Complex.exp (c * (t : ℂ)) := by
          calc
            c⁻¹ * (Complex.exp (c * (t : ℂ)) * c)
              = (c⁻¹ * c) * Complex.exp (c * (t : ℂ)) := by ring
            _ = 1 * Complex.exp (c * (t : ℂ)) := by rw [inv_mul_cancel₀ hc]
            _ = Complex.exp (c * (t : ℂ)) := one_mul _
        rw [hcc]
        dsimp [wave, GoldbachPolynomialMinor205.wave, c]
        congr 1
        push_cast
        ring
      exact hcancel ▸ h2
    have hint : IntervalIntegrable (fun t : ℝ => wave ((m : ℝ) * t)) volume 0 1 :=
      (wave_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he1 : Complex.exp (c * (1 : ℂ)) = wave (m : ℝ) := by
      dsimp [wave, GoldbachPolynomialMinor205.wave, c]
      congr 1
      push_cast
      ring
    have he0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    rw [Complex.ofReal_one, Complex.ofReal_zero, he1, he0, wave_int, sub_self]

noncomputable def trigPoly (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), c n * wave ((n : ℝ) * t)

lemma integral_norm_trigPoly_sq (N : ℕ) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖trigPoly N c t‖ ^ 2) =
      ∑ n ∈ Finset.range (N + 1), ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ t : ℝ, ((‖trigPoly N c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (c n * starRingEnd ℂ (c m)) * wave ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    have hnorm : ((‖trigPoly N c t‖ ^ 2 : ℝ) : ℂ) =
        trigPoly N c t * starRingEnd ℂ (trigPoly N c t) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact (Complex.mul_conj _).symm
    rw [hnorm]
    unfold trigPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc
      (c n * wave ((n : ℝ) * t)) * starRingEnd ℂ (c m * wave ((m : ℝ) * t))
        = (c n * starRingEnd ℂ (c m)) * (wave ((n : ℝ) * t) * wave (-((m : ℝ) * t))) := by
            rw [map_mul, ← wave_neg]
            ring
      _ = (c n * starRingEnd ℂ (c m)) * wave ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
            rw [← wave_add]
            congr 2
            push_cast
            ring
  simp_rw [hpoint]
  rw [interval_integral_finset_sum]
  · simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [interval_integral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_wave_int]
      have hsub : ∀ m : ℕ, ((n : ℤ) - (m : ℤ) = 0) ↔ m = n := by omega
      simp_rw [hsub]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hn, ite_true]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro m _
      exact ((wave_continuous.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
        (μ := volume) 0 1
  · intro n _
    refine Continuous.intervalIntegrable ?_ (μ := volume) 0 1
    exact cont_finset_sum _ _ fun m _ =>
      (wave_continuous.comp (continuous_const.mul continuous_id)).const_mul _

noncomputable def seqConv (c₁ c₂ : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (m + 1), c₁ u * c₂ (m - u)

noncomputable def seqConvPow (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun m => if m = 0 then 1 else 0
  | s + 1 => seqConv c (seqConvPow c s)

lemma seqConv_supp {M₁ M₂ : ℕ} {c₁ c₂ : ℕ → ℂ}
    (hc₁ : ∀ n, M₁ < n → c₁ n = 0) (hc₂ : ∀ n, M₂ < n → c₂ n = 0) :
    ∀ m, M₁ + M₂ < m → seqConv c₁ c₂ m = 0 := by
  intro m hm
  unfold seqConv
  refine Finset.sum_eq_zero fun u hu => ?_
  have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  by_cases h1 : M₁ < u
  · rw [hc₁ u h1, zero_mul]
  · rw [hc₂ (m - u) (by omega), mul_zero]

lemma seqConvPow_supp {N : ℕ} {c : ℕ → ℂ} (hc : ∀ n, N < n → c n = 0) :
    ∀ s m, s * N < m → seqConvPow c s m = 0
  | 0, m, hm => by
    simp only [Nat.zero_mul] at hm
    simp [seqConvPow, hm.ne']
  | s + 1, m, hm => by
    have h : N + s * N < m := by nlinarith
    exact seqConv_supp hc (seqConvPow_supp hc s) m h

lemma trigPoly_mul {M₁ M₂ : ℕ} {c₁ c₂ : ℕ → ℂ}
    (hc₁ : ∀ n, M₁ < n → c₁ n = 0) (hc₂ : ∀ n, M₂ < n → c₂ n = 0) (t : ℝ) :
    trigPoly M₁ c₁ t * trigPoly M₂ c₂ t = trigPoly (M₁ + M₂) (seqConv c₁ c₂) t := by
  unfold trigPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let P := Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1)
  have hlhs : (∑ u ∈ Finset.range (M₁ + 1), ∑ v ∈ Finset.range (M₂ + 1),
        c₁ u * wave ((u : ℝ) * t) * (c₂ v * wave ((v : ℝ) * t))) =
      ∑ p ∈ P, (c₁ p.1 * c₂ p.2) * wave ((((p.1 + p.2 : ℕ) : ℝ)) * t) := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    have hw : wave ((p.1 : ℝ) * t) * wave ((p.2 : ℝ) * t) = wave ((((p.1 + p.2 : ℕ) : ℝ)) * t) := by
      rw [← wave_add]
      congr 1
      push_cast
      ring
    calc
      c₁ p.1 * wave ((p.1 : ℝ) * t) * (c₂ p.2 * wave ((p.2 : ℝ) * t))
        = (c₁ p.1 * c₂ p.2) * (wave ((p.1 : ℝ) * t) * wave ((p.2 : ℝ) * t)) := by ring
      _ = _ := by rw [hw]
  rw [hlhs]
  refine (Finset.sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range (M₁ + M₂ + 1)) ?_ _).symm.trans ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 := Finset.mem_range.mp hp1
    have h2 := Finset.mem_range.mp hp2
    exact Finset.mem_range.mpr (by omega)
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hterm : (∑ p ∈ P.filter (fun p => p.1 + p.2 = m),
          c₁ p.1 * c₂ p.2 * wave ((((p.1 + p.2 : ℕ) : ℝ)) * t)) =
        (∑ p ∈ P.filter (fun p => p.1 + p.2 = m), c₁ p.1 * c₂ p.2) * wave ((m : ℝ) * t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hterm]
    congr 1
    let U := (Finset.range (m + 1)).filter (fun u => u ≤ M₁ ∧ m - u ≤ M₂)
    have hbij : (∑ p ∈ P.filter (fun p => p.1 + p.2 = m), c₁ p.1 * c₂ p.2) =
        ∑ u ∈ U, c₁ u * c₂ (m - u) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hsum⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
        have h1 := Finset.mem_range.mp hp1
        have h2 := Finset.mem_range.mp hp2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hs1 := (Finset.mem_filter.mp hp₁).2
        have hs2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by omega)
      · intro u hu
        obtain ⟨hur, hu1, hu2⟩ := Finset.mem_filter.mp hu
        have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hur)
        refine ⟨(u, m - u), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro p hp
        have hsum := (Finset.mem_filter.mp hp).2
        have hp2 : p.2 = m - p.1 := by omega
        rw [hp2]
    rw [hbij]
    unfold seqConv
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hur hnotU
    have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hur)
    have hnot : ¬ (u ≤ M₁ ∧ m - u ≤ M₂) := fun h => hnotU (Finset.mem_filter.mpr ⟨hur, h⟩)
    by_cases h1 : M₁ < u
    · rw [hc₁ u h1, zero_mul]
    · rw [hc₂ (m - u) (by omega), mul_zero]

lemma trigPoly_pow {N : ℕ} {c : ℕ → ℂ} (hc : ∀ n, N < n → c n = 0) :
    ∀ (s : ℕ) (t : ℝ), (trigPoly N c t) ^ s = trigPoly (s * N) (seqConvPow c s) t
  | 0, t => by simp [trigPoly, seqConvPow, wave_zero]
  | s + 1, t => by
    rw [pow_succ', trigPoly_pow hc s t, trigPoly_mul hc (seqConvPow_supp hc s) t]
    have hmul : N + s * N = (s + 1) * N := by ring
    rw [hmul]
    rfl

noncomputable def realConv (d₁ d₂ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (m + 1), d₁ u * d₂ (m - u)

noncomputable def realConvPow (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 1 else 0
  | s + 1 => realConv d (realConvPow d s)

lemma seqConvPow_ofReal (d : ℕ → ℝ) :
    ∀ s m, seqConvPow (fun n => (d n : ℂ)) s m = ((realConvPow d s m : ℝ) : ℂ)
  | 0, m => by
    unfold seqConvPow realConvPow
    split_ifs <;> simp
  | s + 1, m => by
    unfold seqConvPow seqConv realConvPow realConv
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [seqConvPow_ofReal d s (m - u)]

lemma norm_seqConvPow_le {c : ℕ → ℂ} {d : ℕ → ℝ} (hcd : ∀ n, ‖c n‖ ≤ d n) :
    ∀ s m, ‖seqConvPow c s m‖ ≤ realConvPow d s m
  | 0, m => by
    unfold seqConvPow realConvPow
    split_ifs <;> simp
  | s + 1, m => by
    unfold seqConvPow seqConv realConvPow realConv
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hcd u) (norm_seqConvPow_le hcd s (m - u)) (norm_nonneg _)
      ((norm_nonneg _).trans (hcd u))

lemma trigPoly_even_moment_le {N : ℕ} {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hc : ∀ n, N < n → c n = 0) (hd : ∀ n, N < n → d n = 0)
    (hcd : ∀ n, ‖c n‖ ≤ d n) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖trigPoly N c t‖ ^ (2 * s)) ≤
      ∫ t in (0 : ℝ)..1, ‖trigPoly N (fun n => (d n : ℂ)) t‖ ^ (2 * s) := by
  have hdC : ∀ n, N < n → ((d n : ℝ) : ℂ) = 0 := fun n hn => by simp [hd n hn]
  have h1 : ∀ t : ℝ, ‖trigPoly N c t‖ ^ (2 * s) = ‖trigPoly (s * N) (seqConvPow c s) t‖ ^ 2 := by
    intro t
    rw [← trigPoly_pow hc s t, norm_pow, pow_mul']
  have h2 : ∀ t : ℝ, ‖trigPoly N (fun n => (d n : ℂ)) t‖ ^ (2 * s) =
      ‖trigPoly (s * N) (seqConvPow (fun n => (d n : ℂ)) s) t‖ ^ 2 := by
    intro t
    rw [← trigPoly_pow hdC s t, norm_pow, pow_mul']
  simp_rw [h1, h2, integral_norm_trigPoly_sq]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [seqConvPow_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hle := norm_seqConvPow_le hcd s m
  have h0 : 0 ≤ realConvPow d s m := (norm_nonneg _).trans hle
  rw [abs_of_nonneg h0]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

noncomputable def rieszFactor (r x : ℝ) : ℂ :=
  1 + (r : ℂ) * wave x

noncomputable def rieszProd (b : ℕ) (r : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∏ i ∈ Finset.range k, rieszFactor r (((b ^ i : ℕ) : ℝ) * t)

lemma rieszProd_eq_powerset_sum (b : ℕ) (r : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      rieszProd b r k t =
        ∑ I ∈ (Finset.range k).powerset, ((r ^ I.card : ℝ) : ℂ) * wave ((evalDigits b I : ℝ) * t)
  | 0, t => by
    simp [rieszProd, evalDigits, wave_zero]
  | k + 1, t => by
    have hrange : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [rieszProd, Finset.prod_range_succ, ← rieszProd, rieszProd_eq_powerset_sum b r k t,
      hrange, Finset.sum_powerset_insert Finset.notMem_range_self]
    simp only [rieszFactor, mul_add, mul_one, Finset.sum_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun I hI => ?_
    have hkI : k ∉ I := by
      intro hmem
      have := Finset.mem_range.mp (Finset.mem_powerset.mp hI hmem)
      omega
    have hcard : (insert k I).card = I.card + 1 := Finset.card_insert_of_notMem hkI
    have heval : evalDigits b (insert k I) = b ^ k + evalDigits b I := by
      unfold evalDigits
      exact Finset.sum_insert hkI
    rw [hcard, heval, pow_succ', Complex.ofReal_mul]
    have hw : wave ((((b ^ k + evalDigits b I : ℕ) : ℝ)) * t) =
        wave (((b ^ k : ℕ) : ℝ) * t) * wave ((evalDigits b I : ℝ) * t) := by
      rw [← wave_add]
      congr 1
      push_cast
      ring
    rw [hw]
    ring

noncomputable def thetaBase (b : ℕ) : ℝ :=
  1 - (3 / 8 : ℝ) * (1 - Real.cos (Real.pi / (b : ℝ)))

lemma thetaBase_bounds {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ thetaBase b ∧ thetaBase b < 1 := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by positivity
  have hpi_lo : 0 < Real.pi / (b : ℝ) := div_pos Real.pi_pos hb0
  have hpi_hi : Real.pi / (b : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hbR
  have hcos_lt : Real.cos (Real.pi / (b : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hpi_hi.trans (by linarith [Real.pi_pos])) hpi_lo
  have hcos_ge : -1 ≤ Real.cos (Real.pi / (b : ℝ)) := Real.neg_one_le_cos _
  unfold thetaBase
  constructor <;> linarith

lemma norm_rieszFactor_sq (r x : ℝ) :
    ‖rieszFactor r x‖ ^ 2 = (1 + r) ^ 2 - 2 * r * (1 - Real.cos (2 * Real.pi * x)) := by
  have hwave : wave x = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    unfold wave GoldbachPolynomialMinor205.wave
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hrf : rieszFactor r x = ((1 + r * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
      ((r * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    unfold rieszFactor
    rw [hwave]
    push_cast
    ring
  rw [← Complex.normSq_eq_norm_sq, hrf, Complex.normSq_add_mul_I]
  have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
  calc
    (1 + r * Real.cos (2 * Real.pi * x)) ^ 2 + (r * Real.sin (2 * Real.pi * x)) ^ 2
      = 1 + 2 * r * Real.cos (2 * Real.pi * x) +
          r ^ 2 * (Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2) := by ring
    _ = (1 + r) ^ 2 - 2 * r * (1 - Real.cos (2 * Real.pi * x)) := by rw [hsc]; ring

lemma norm_rieszFactor_pow_le_trivial {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (s : ℕ) :
    ‖rieszFactor r x‖ ^ (2 * s) ≤ (1 + r) ^ (2 * s) := by
  have h1 : ‖rieszFactor r x‖ ^ 2 ≤ (1 + r) ^ 2 := by
    rw [norm_rieszFactor_sq]
    have hc : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
    nlinarith
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h1 s

lemma norm_rieszFactor_pow_le_interior {b : ℕ} (hb : 2 ≤ b) {r : ℝ}
    (hr1 : 1 / 3 ≤ r) (hr2 : r ≤ 3) {x : ℝ}
    (hx1 : 1 / (2 * (b : ℝ)) ≤ x) (hx2 : x ≤ 1 - 1 / (2 * (b : ℝ))) (s : ℕ) :
    ‖rieszFactor r x‖ ^ (2 * s) ≤ (thetaBase b) ^ s * (1 + r) ^ (2 * s) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcos : Real.cos (2 * Real.pi * x) ≤ Real.cos (Real.pi / (b : ℝ)) := by
    have hlo : Real.pi / (b : ℝ) ≤ 2 * Real.pi * x := by
      have h := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have heq : 2 * Real.pi * (1 / (2 * (b : ℝ))) = Real.pi / (b : ℝ) := by field_simp
      linarith
    have hhi : 2 * Real.pi * x ≤ 2 * Real.pi - Real.pi / (b : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have heq : 2 * Real.pi * (1 - 1 / (2 * (b : ℝ))) = 2 * Real.pi - Real.pi / (b : ℝ) := by
        field_simp
      linarith
    by_cases hpi : 2 * Real.pi * x ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hb0.le) hpi hlo
    · have hsub : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi - 2 * Real.pi * x) := by
        rw [Real.cos_two_pi_sub]
      rw [hsub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hb0.le)
        (by linarith) (by linarith)
  have hquad : (3 / 8 : ℝ) * (1 + r) ^ 2 ≤ 2 * r := by nlinarith
  have h1mc : 0 ≤ 1 - Real.cos (Real.pi / (b : ℝ)) := by linarith [Real.cos_le_one (Real.pi / (b : ℝ))]
  have hsq : ‖rieszFactor r x‖ ^ 2 ≤ thetaBase b * (1 + r) ^ 2 := by
    rw [norm_rieszFactor_sq]
    unfold thetaBase
    nlinarith [mul_le_mul_of_nonneg_right hquad h1mc]
  calc
    ‖rieszFactor r x‖ ^ (2 * s) = (‖rieszFactor r x‖ ^ 2) ^ s := by rw [pow_mul]
    _ ≤ (thetaBase b * (1 + r) ^ 2) ^ s := pow_le_pow_left₀ (sq_nonneg _) hsq s
    _ = (thetaBase b) ^ s * (1 + r) ^ (2 * s) := by rw [mul_pow, ← pow_mul]

lemma sum_rieszFactor_shifts_le {b : ℕ} (hb : 2 ≤ b) {r : ℝ}
    (hr1 : 1 / 3 ≤ r) (hr2 : r ≤ 3) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
      (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) * (1 + r) ^ (2 * s) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hb_eq : (b - 1) + 1 = b := Nat.sub_add_cancel (by omega)
  by_cases hum : u ≤ 1 / 2
  · have hsplit := Finset.sum_range_succ'
      (fun a : ℕ => ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) (b - 1)
    rw [hb_eq] at hsplit
    rw [hsplit]
    have h0 := norm_rieszFactor_pow_le_trivial hr0 ((u + ((0 : ℕ) : ℝ)) / (b : ℝ)) s
    have hrest : (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
        ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) := by
      calc
        (∑ k ∈ Finset.range (b - 1),
            ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s))
          ≤ ∑ _k ∈ Finset.range (b - 1), (thetaBase b) ^ s * (1 + r) ^ (2 * s) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hklt : k < b - 1 := Finset.mem_range.mp hk
            have hk1R : (k : ℝ) + 2 ≤ b := by exact_mod_cast (show k + 2 ≤ b by omega)
            have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            apply norm_rieszFactor_pow_le_interior hb hr1 hr2
            · rw [div_le_div_iff₀ (by positivity) hb0]
              push_cast
              nlinarith
            · have htarget : 1 - 1 / (2 * (b : ℝ)) = (2 * (b : ℝ) - 1) / (2 * (b : ℝ)) := by field_simp
              rw [htarget, div_le_div_iff₀ hb0 (by positivity)]
              push_cast
              nlinarith
        _ = ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + ((k + 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)) +
          ‖rieszFactor r ((u + ((0 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)
        ≤ ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) + (1 + r) ^ (2 * s) :=
          (add_le_add hrest h0)
      _ = (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) * (1 + r) ^ (2 * s) := by ring
  · have hsplit := Finset.sum_range_succ
      (fun a : ℕ => ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) (b - 1)
    rw [hb_eq] at hsplit
    rw [hsplit]
    have htop := norm_rieszFactor_pow_le_trivial hr0 ((u + ((b - 1 : ℕ) : ℝ)) / (b : ℝ)) s
    have hrest : (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s)) ≤
        ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) := by
      calc
        (∑ k ∈ Finset.range (b - 1),
            ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s))
          ≤ ∑ _k ∈ Finset.range (b - 1), (thetaBase b) ^ s * (1 + r) ^ (2 * s) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hklt : k < b - 1 := Finset.mem_range.mp hk
            have hk1R : (k : ℝ) + 2 ≤ b := by exact_mod_cast (show k + 2 ≤ b by omega)
            have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            apply norm_rieszFactor_pow_le_interior hb hr1 hr2
            · rw [div_le_div_iff₀ (by positivity) hb0]
              nlinarith
            · have htarget : 1 - 1 / (2 * (b : ℝ)) = (2 * (b : ℝ) - 1) / (2 * (b : ℝ)) := by field_simp
              rw [htarget, div_le_div_iff₀ hb0 (by positivity)]
              nlinarith
        _ = ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ k ∈ Finset.range (b - 1),
          ‖rieszFactor r ((u + (k : ℝ)) / (b : ℝ))‖ ^ (2 * s)) +
          ‖rieszFactor r ((u + ((b - 1 : ℕ) : ℝ)) / (b : ℝ))‖ ^ (2 * s)
        ≤ ((b - 1 : ℕ) : ℝ) * ((thetaBase b) ^ s * (1 + r) ^ (2 * s)) + (1 + r) ^ (2 * s) :=
          (add_le_add hrest htop)
      _ = (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) * (1 + r) ^ (2 * s) := by ring

lemma rieszProd_continuous (b : ℕ) (r : ℝ) (k : ℕ) : Continuous (rieszProd b r k) := by
  unfold rieszProd rieszFactor
  refine cont_finset_prod _ _ fun i _ => ?_
  exact continuous_const.add (continuous_const.mul (wave_continuous.comp (continuous_const.mul continuous_id)))

lemma rieszProd_add_nat (b : ℕ) (r : ℝ) (k : ℕ) (u : ℝ) (a : ℕ) :
    rieszProd b r k (u + (a : ℝ)) = rieszProd b r k u := by
  unfold rieszProd rieszFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  have heq : ((b ^ i : ℕ) : ℝ) * (u + (a : ℝ)) =
      ((b ^ i : ℕ) : ℝ) * u + (((b ^ i * a : ℕ) : ℝ)) := by push_cast; ring
  rw [heq, wave_add_nat]

lemma rieszProd_succ_apply (b : ℕ) (r : ℝ) (k : ℕ) (t : ℝ) :
    rieszProd b r (k + 1) t = rieszFactor r t * rieszProd b r k ((b : ℝ) * t) := by
  calc
    rieszProd b r (k + 1) t
      = (∏ i ∈ Finset.range k, rieszFactor r (((b ^ (i + 1) : ℕ) : ℝ) * t)) *
          rieszFactor r (((b ^ 0 : ℕ) : ℝ) * t) := Finset.prod_range_succ' _ k
    _ = rieszFactor r t * ∏ i ∈ Finset.range k, rieszFactor r (((b ^ (i + 1) : ℕ) : ℝ) * t) := by
          rw [pow_zero, Nat.cast_one, one_mul, mul_comm]
    _ = rieszFactor r t * rieszProd b r k ((b : ℝ) * t) := by
          refine congrArg (rieszFactor r t * ·) ?_
          refine Finset.prod_congr rfl fun i _ => ?_
          refine congrArg (rieszFactor r) ?_
          rw [pow_succ']
          push_cast
          ring

lemma rieszFactor_shift_continuous (r : ℝ) (a b s : ℕ) :
    Continuous (fun u : ℝ => ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) := by
  unfold rieszFactor
  exact ((continuous_const.add (continuous_const.mul
    (wave_continuous.comp ((continuous_id.add continuous_const).div_const (b : ℝ))))).norm).pow (2 * s)

lemma rieszProd_moment_le {b : ℕ} (hb : 2 ≤ b) {r : ℝ}
    (hr1 : 1 / 3 ≤ r) (hr2 : r ≤ 3) (s : ℕ) :
    ∀ k : ℕ,
      (∫ t in (0 : ℝ)..1, ‖rieszProd b r k t‖ ^ (2 * s)) ≤
        (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k := by
  intro k
  induction k with
  | zero =>
    simp [rieszProd]
  | succ k ih =>
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hF_cont : Continuous (fun t : ℝ => ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) :=
      ((rieszProd_continuous b r (k + 1)).norm).pow (2 * s)
    have hG_cont : Continuous (fun u : ℝ => ‖rieszProd b r k u‖ ^ (2 * s)) :=
      ((rieszProd_continuous b r k).norm).pow (2 * s)
    have hadj : (∑ a ∈ Finset.range b,
          ∫ t in ((a : ℝ) / (b : ℝ))..(((a + 1 : ℕ) : ℝ) / (b : ℝ)),
            ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
        ∫ t in (0 : ℝ)..1, ‖rieszProd b r (k + 1) t‖ ^ (2 * s) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun a : ℕ => (a : ℝ) / (b : ℝ)) (n := b)
        (fun a _ => hF_cont.intervalIntegrable (μ := volume) _ _)
      simpa [div_self hb0.ne'] using h
    have hpiece (a : ℕ) :
        (∫ t in ((a : ℝ) / (b : ℝ))..(((a + 1 : ℕ) : ℝ) / (b : ℝ)),
          ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
          (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s) := by
      have hdiv := (intervalIntegral.inv_smul_integral_comp_div
        (a := (a : ℝ)) (b := ((a + 1 : ℕ) : ℝ))
        (fun t : ℝ => ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) (b : ℝ)).symm
      have hshift := (intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := 1)
        (fun x : ℝ => ‖rieszProd b r (k + 1) (x / (b : ℝ))‖ ^ (2 * s)) (a : ℝ)).symm
      have ha0 : (0 : ℝ) + (a : ℝ) = (a : ℝ) := zero_add _
      have ha1 : (1 : ℝ) + (a : ℝ) = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [ha0, ha1] at hshift
      rw [hdiv, smul_eq_mul, hshift]
      refine congrArg ((b : ℝ)⁻¹ * ·) ?_
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [rieszProd_succ_apply, norm_mul, mul_pow, mul_div_cancel₀ _ hb0.ne', rieszProd_add_nat]
    have hadj' : (∫ t in (0 : ℝ)..1, ‖rieszProd b r (k + 1) t‖ ^ (2 * s)) =
        (b : ℝ)⁻¹ * ∑ a ∈ Finset.range b,
          ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s) := by
      rw [← hadj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hpiece a
    rw [hadj']
    have hsum_int : (∑ a ∈ Finset.range b,
          ∫ u in (0 : ℝ)..1,
            ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s) *
              ‖rieszProd b r k u‖ ^ (2 * s)) =
        ∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s) := by
      rw [← interval_integral_finset_sum]
      · refine intervalIntegral.integral_congr fun u _ => ?_
        rw [Finset.sum_mul]
      · intro a _
        exact ((rieszFactor_shift_continuous r a b s).mul hG_cont).intervalIntegrable (μ := volume) 0 1
    rw [hsum_int]
    let C_step : ℝ := (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) * (1 + r) ^ (2 * s)
    have hmono : (∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s)) ≤
        ∫ u in (0 : ℝ)..1, C_step * ‖rieszProd b r k u‖ ^ (2 * s) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        ((hG_cont.const_mul C_step).intervalIntegrable (μ := volume) 0 1) fun u hu => ?_
      · exact ((cont_finset_sum _ _ fun a _ =>
          rieszFactor_shift_continuous r a b s).mul hG_cont).intervalIntegrable (μ := volume) 0 1
      · exact mul_le_mul_of_nonneg_right (sum_rieszFactor_shifts_le hb hr1 hr2 hu s)
          (pow_nonneg (norm_nonneg _) _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have htheta0 : 0 ≤ thetaBase b := (thetaBase_bounds hb).1
    have hC0 : 0 ≤ C_step := by dsimp [C_step]; positivity
    calc
      (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
          (∑ a ∈ Finset.range b, ‖rieszFactor r ((u + (a : ℝ)) / (b : ℝ))‖ ^ (2 * s)) *
            ‖rieszProd b r k u‖ ^ (2 * s)
        ≤ (b : ℝ)⁻¹ * (C_step * ∫ u in (0 : ℝ)..1, ‖rieszProd b r k u‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hb0.le)
      _ ≤ (b : ℝ)⁻¹ * (C_step *
            (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hC0) (inv_nonneg.mpr hb0.le)
      _ = (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ (k + 1) := by
          rw [pow_succ']
          dsimp [C_step]
          field_simp [hb0.ne']

lemma tilted_slice_moment_le {b k j s : ℕ} (hb : 2 ≤ b)
    (hk4 : 4 ≤ k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (E : Finset ℕ) (hE : E ⊆ weightSlice b k j)
    (η : ℕ → ℂ) (hη : ∀ n ∈ E, ‖η n‖ ≤ 1) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s)) ≤
      (((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)) ^ (2 * s) *
        ((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ)) ^ k := by
  have hj1 : 1 ≤ j := by omega
  have hjk : j < k := by omega
  let r : ℝ := (j : ℝ) / ((k - j : ℕ) : ℝ)
  have hkj0 : (0 : ℝ) < (k - j : ℕ) := by exact_mod_cast (show 0 < k - j by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hr0 : 0 < r := div_pos hj0 hkj0
  have hr1 : 1 / 3 ≤ r := by
    dsimp [r]
    rw [div_le_div_iff₀ (by norm_num) hkj0]
    have hloR : (k : ℝ) ≤ 4 * j := by exact_mod_cast hlo
    have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := by exact_mod_cast Nat.cast_sub hjk.le
    linarith
  have hr2 : r ≤ 3 := by
    dsimp [r]
    rw [div_le_iff₀ hkj0]
    have hhiR : (4 : ℝ) * j ≤ 3 * k := by exact_mod_cast hhi
    have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := by exact_mod_cast Nat.cast_sub hjk.le
    linarith
  let N := b ^ k
  let c : ℕ → ℂ := fun n => if n ∈ E then starRingEnd ℂ (η n) * ((r ^ j : ℝ) : ℂ) else 0
  let d : ℕ → ℝ := fun n =>
    ∑ I ∈ ((Finset.range k).powerset).filter (fun I => evalDigits b I = n), r ^ I.card
  have hc_supp : ∀ n, N < n → c n = 0 := by
    intro n hn
    dsimp [c]
    split_ifs with hmem
    · exfalso
      have hw := hE hmem
      have hlt : n < b ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
      omega
    · rfl
  have hd_supp : ∀ n, N < n → d n = 0 := by
    intro n hn
    dsimp [d]
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hIp, rfl⟩ := Finset.mem_filter.mp hI
    have hlt := evalDigits_lt_pow hb (Finset.mem_powerset.mp hIp)
    omega
  have hcd : ∀ n, ‖c n‖ ≤ d n := by
    intro n
    dsimp [c, d]
    split_ifs with hmem
    · have hw := hE hmem
      rw [weightSlice_eq_image hb, Finset.mem_image] at hw
      obtain ⟨I, hI, hIn⟩ := hw
      obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
      have hmem_f : I ∈ ((Finset.range k).powerset).filter (fun J => evalDigits b J = n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIsub, hIn⟩
      have hnorm : ‖starRingEnd ℂ (η n) * ((r ^ j : ℝ) : ℂ)‖ ≤ r ^ j := by
        rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hr0.le j)]
        exact (mul_le_mul_of_nonneg_right (hη n hmem) (pow_nonneg hr0.le j)).trans_eq (one_mul _)
      refine hnorm.trans ?_
      rw [← hIcard]
      exact Finset.single_le_sum (f := fun J => r ^ J.card) (fun _ _ => pow_nonneg hr0.le _) hmem_f
    · rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  have hK_norm : ∀ t : ℝ,
      (r ^ (2 * s * j)) * ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s) =
        ‖trigPoly N c t‖ ^ (2 * s) := by
    intro t
    have hconj : starRingEnd ℂ (∑ n ∈ E, η n * wave (-(n : ℝ) * t)) =
        ∑ n ∈ E, starRingEnd ℂ (η n) * wave ((n : ℝ) * t) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, neg_mul, wave_neg, starRingEnd_self_apply]
    have hpoly : trigPoly N c t =
        ((r ^ j : ℝ) : ℂ) * starRingEnd ℂ (∑ n ∈ E, η n * wave (-(n : ℝ) * t)) := by
      rw [hconj, Finset.mul_sum]
      unfold trigPoly
      have hsub : E ⊆ Finset.range (N + 1) := by
        intro n hn
        have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp (hE hn)).1
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        simp only [c, hn, ite_true]
        ring
      · intro n _ hnE
        simp [c, hnE]
    rw [hpoly, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr0.le j), mul_pow, ← pow_mul']
  have hQ_eq : ∀ t : ℝ, trigPoly N (fun n => (d n : ℂ)) t = rieszProd b r k t := by
    intro t
    rw [rieszProd_eq_powerset_sum]
    unfold trigPoly
    have hstep : (∑ n ∈ Finset.range (N + 1), (d n : ℂ) * wave ((n : ℝ) * t)) =
        ∑ n ∈ Finset.range (N + 1),
          ∑ I ∈ ((Finset.range k).powerset).filter (fun I => evalDigits b I = n),
            ((r ^ I.card : ℝ) : ℂ) * wave ((evalDigits b I : ℝ) * t) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [d]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [hstep]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun I : Finset ℕ => evalDigits b I)
      (t := Finset.range (N + 1))
      (fun I hI => Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (evalDigits_lt_pow hb (Finset.mem_powerset.mp hI))))
      (fun I => ((r ^ I.card : ℝ) : ℂ) * wave ((evalDigits b I : ℝ) * t))
  have hint_le : (r ^ (2 * s * j)) *
        (∫ t in (0 : ℝ)..1, ‖∑ n ∈ E, η n * wave (-(n : ℝ) * t)‖ ^ (2 * s)) ≤
      (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ)) * (1 + r) ^ (2 * s)) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hK_norm]
    refine (trigPoly_even_moment_le hc_supp hd_supp hcd s).trans ?_
    simp_rw [hQ_eq]
    exact rieszProd_moment_le hb hr1 hr2 s k
  have hr_pos : 0 < r ^ (2 * s * j) := pow_pos hr0 _
  rw [← le_div_iff₀' hr_pos] at hint_le
  refine hint_le.trans ?_
  rw [mul_pow, mul_div_assoc]
  have htheta0 : 0 ≤ thetaBase b := (thetaBase_bounds hb).1
  have hfac_nonneg : 0 ≤ (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ))) ^ k := by positivity
  have htilt : ((1 + r) ^ (2 * s)) ^ k / r ^ (2 * s * j) ≤
      (((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)) ^ (2 * s) := by
    have h1 : ((1 + r) ^ (2 * s)) ^ k = ((1 + r) ^ k) ^ (2 * s) := by
      rw [← pow_mul, mul_comm, pow_mul]
    have h2 : r ^ (2 * s * j) = (r ^ j) ^ (2 * s) := by
      rw [mul_comm, pow_mul]
    rw [h1, h2, ← div_pow, card_weightSlice hb]
    exact pow_le_pow_left₀ (by positivity) (saddle_tilt_le hj1 hjk) (2 * s)
  exact (mul_le_mul_of_nonneg_left htilt hfac_nonneg).trans_eq (mul_comm _ _)

lemma exists_good_moment_exponent {b : ℕ} (hb : 2 ≤ b) :
    ∃ s : ℕ, 2 ≤ s ∧
      (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  have hgap : 0 < (b : ℝ) ^ (1 / 20 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hb1 (by norm_num))
  obtain ⟨ht0, ht1⟩ := thetaBase_bounds hb
  have htend : Tendsto (fun s : ℕ => ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul ((b - 1 : ℕ) : ℝ)
  have hev := (htend.eventually (gt_mem_nhds hgap)).and (eventually_ge_atTop 2)
  obtain ⟨s, hs_lt, hs2⟩ := hev.exists
  refine ⟨s, hs2, ?_⟩
  rw [div_le_iff₀ hb0]
  have hmul : (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) = (b : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) =
        (b : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hb0]
    norm_num
  rw [hmul]
  linarith

lemma young_holder_interval_le {s : ℕ} (hs : 1 ≤ s)
    {M I₂ I_K : ℝ} (hM : 0 ≤ M) (hI₂ : 0 < I₂) (hIK : 0 < I_K)
    {A : Set ℝ} (hA : MeasurableSet A)
    {S K : ℝ → ℝ} (hS_cont : Continuous S) (hK_cont : Continuous K)
    (hS_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ S t)
    (hK_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K t)
    (hS_sup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A → S t ≤ M)
    (hS_L2 : (∫ t in (0 : ℝ)..1, (S t) ^ 2) ≤ I₂)
    (hK_Ls : (∫ t in (0 : ℝ)..1, (K t) ^ (2 * s)) ≤ I_K) :
    (∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => (S t) ^ 2 * K t) t) ≤
      M ^ (1 / (s : ℝ)) * I₂ ^ (1 - 1 / (2 * (s : ℝ))) * I_K ^ (1 / (2 * (s : ℝ))) := by
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := zero_lt_one.trans_le hs1R
  let w₁ : ℝ := 1 - 1 / (2 * (s : ℝ))
  let w₂ : ℝ := 1 / (2 * (s : ℝ))
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity
  have hw₁ : 0 ≤ w₁ := by
    dsimp [w₁]
    have h2s : (1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
    have hdiv : 1 / (2 * (s : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h2s
    linarith
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
  let C_pre : ℝ := M ^ (1 / (s : ℝ)) * I₂ ^ w₁ * I_K ^ w₂
  have hC_nonneg : 0 ≤ C_pre := by dsimp [C_pre]; positivity
  let maj (t : ℝ) : ℝ := C_pre * (w₁ * ((S t) ^ 2 / I₂) + w₂ * ((K t) ^ (2 * s) / I_K))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Aᶜ.indicator (fun t => (S t) ^ 2 * K t) t ≤ maj t := by
    intro t ht
    have hSt0 : 0 ≤ S t := hS_nonneg t ht
    have hKt0 : 0 ≤ K t := hK_nonneg t ht
    by_cases htA : t ∈ A
    · have hnot : t ∉ Aᶜ := by simp [htA]
      rw [Set.indicator_of_notMem hnot]
      dsimp [maj]
      positivity
    · have hmem : t ∈ Aᶜ := htA
      rw [Set.indicator_of_mem hmem]
      have hSM : S t ≤ M := hS_sup t ht htA
      have hS_split : (S t) ^ 2 ≤ M ^ (1 / (s : ℝ)) * ((S t) ^ 2) ^ w₁ := by
        have h1 : (S t) ^ (1 / (s : ℝ)) ≤ M ^ (1 / (s : ℝ)) :=
          Real.rpow_le_rpow hSt0 hSM (by positivity)
        have h2 : ((S t) ^ 2) ^ w₁ = (S t) ^ (2 * w₁) := by
          rw [← Real.rpow_natCast (S t) 2, ← Real.rpow_mul hSt0]
          norm_num
        have hexp : 1 / (s : ℝ) + 2 * w₁ = 2 := by dsimp [w₁]; field_simp; ring
        calc
          (S t) ^ 2 = (S t) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast (S t) 2).symm
          _ = (S t) ^ (1 / (s : ℝ) + 2 * w₁) := by rw [hexp]; norm_num
          _ = (S t) ^ (1 / (s : ℝ)) * (S t) ^ (2 * w₁) := by
            by_cases h0 : S t = 0
            · have hp1 : 1 / (s : ℝ) ≠ 0 := by positivity
              have hp2 : 1 / (s : ℝ) + 2 * w₁ ≠ 0 := by rw [hexp]; norm_num
              rw [h0, Real.zero_rpow hp2, Real.zero_rpow hp1, zero_mul]
            · exact Real.rpow_add (lt_of_le_of_ne hSt0 (Ne.symm h0)) _ _
          _ = (S t) ^ (1 / (s : ℝ)) * ((S t) ^ 2) ^ w₁ := by rw [h2]
          _ ≤ M ^ (1 / (s : ℝ)) * ((S t) ^ 2) ^ w₁ :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sq_nonneg _) _)
      have hK_pow : ((K t) ^ (2 * s)) ^ w₂ = K t := by
        rw [← Real.rpow_natCast (K t) (2 * s), ← Real.rpow_mul hKt0]
        dsimp [w₂]
        push_cast
        have hmul1 : (2 : ℝ) * (s : ℝ) * (1 / (2 * (s : ℝ))) = 1 := by field_simp
        rw [hmul1, Real.rpow_one]
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (div_nonneg (sq_nonneg (S t)) hI₂.le) (div_nonneg (pow_nonneg hKt0 (2 * s)) hIK.le) hw_sum
      have hdiv1 : ((S t) ^ 2 / I₂) ^ w₁ = ((S t) ^ 2) ^ w₁ / I₂ ^ w₁ :=
        Real.div_rpow (sq_nonneg _) hI₂.le w₁
      have hdiv2 : ((K t) ^ (2 * s) / I_K) ^ w₂ = K t / I_K ^ w₂ := by
        rw [Real.div_rpow (pow_nonneg hKt0 _) hIK.le w₂, hK_pow]
      rw [hdiv1, hdiv2] at hamgm
      have hprod_le : ((S t) ^ 2) ^ w₁ * K t ≤
          I₂ ^ w₁ * I_K ^ w₂ * (w₁ * ((S t) ^ 2 / I₂) + w₂ * ((K t) ^ (2 * s) / I_K)) := by
        have hpos_den : 0 < I₂ ^ w₁ * I_K ^ w₂ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hamgm hpos_den.le
        have hlhs : I₂ ^ w₁ * I_K ^ w₂ * ((((S t) ^ 2) ^ w₁ / I₂ ^ w₁) * (K t / I_K ^ w₂)) =
            ((S t) ^ 2) ^ w₁ * K t := by
          field_simp [(Real.rpow_pos_of_pos hI₂ w₁).ne', (Real.rpow_pos_of_pos hIK w₂).ne']
        linarith only [hmul, hlhs]
      calc
        (S t) ^ 2 * K t ≤ (M ^ (1 / (s : ℝ)) * ((S t) ^ 2) ^ w₁) * K t :=
          mul_le_mul_of_nonneg_right hS_split hKt0
        _ = M ^ (1 / (s : ℝ)) * (((S t) ^ 2) ^ w₁ * K t) := by ring
        _ ≤ M ^ (1 / (s : ℝ)) *
              (I₂ ^ w₁ * I_K ^ w₂ * (w₁ * ((S t) ^ 2 / I₂) + w₂ * ((K t) ^ (2 * s) / I_K))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hM _)
        _ = maj t := by dsimp [maj, C_pre]; ring
  have hint_ind : IntervalIntegrable (Aᶜ.indicator (fun t => (S t) ^ 2 * K t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((((hS_cont.pow 2).mul hK_cont).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)).indicator hA.compl
  have hmaj_cont : Continuous maj :=
    continuous_const.mul ((((hS_cont.pow 2).div_const I₂).const_mul w₁).add
      (((hK_cont.pow (2 * s)).div_const I_K).const_mul w₂))
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one hint_ind
    (hmaj_cont.intervalIntegrable (μ := volume) 0 1) hpt
  refine hint_mono.trans ?_
  have hint_S : IntervalIntegrable (fun t => (S t) ^ 2) volume 0 1 :=
    (hS_cont.pow 2).intervalIntegrable (μ := volume) 0 1
  have hint_K : IntervalIntegrable (fun t => (K t) ^ (2 * s)) volume 0 1 :=
    (hK_cont.pow (2 * s)).intervalIntegrable (μ := volume) 0 1
  have hmaj_eval : (∫ t in (0 : ℝ)..1, maj t) =
      C_pre * (w₁ * ((∫ t in (0 : ℝ)..1, (S t) ^ 2) / I₂) +
        w₂ * ((∫ t in (0 : ℝ)..1, (K t) ^ (2 * s)) / I_K)) := by
    dsimp [maj]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hint_S.div_const I₂).const_mul w₁)
        ((hint_K.div_const I_K).const_mul w₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_div]
  rw [hmaj_eval]
  have h1 : (∫ t in (0 : ℝ)..1, (S t) ^ 2) / I₂ ≤ 1 := (div_le_one hI₂).mpr hS_L2
  have h2 : (∫ t in (0 : ℝ)..1, (K t) ^ (2 * s)) / I_K ≤ 1 := (div_le_one hIK).mpr hK_Ls
  have hcomb : w₁ * ((∫ t in (0 : ℝ)..1, (S t) ^ 2) / I₂) +
      w₂ * ((∫ t in (0 : ℝ)..1, (K t) ^ (2 * s)) / I_K) ≤ 1 := by
    nlinarith only [hw₁, hw₂, hw_sum, h1, h2]
  calc
    C_pre * (w₁ * ((∫ t in (0 : ℝ)..1, (S t) ^ 2) / I₂) +
        w₂ * ((∫ t in (0 : ℝ)..1, (K t) ^ (2 * s)) / I_K))
      ≤ C_pre * 1 := mul_le_mul_of_nonneg_left hcomb hC_nonneg
    _ = C_pre := mul_one _

/-! ### Section 3: Circle-Method Major and Minor Arc Interface on Weight Slices -/

section CircleSlice

open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachWeightedMajorResidual GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

def noGoldbachPair (m : ℕ) : Prop :=
  ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m

lemma defaultCutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := (((4 * X : ℕ) : ℝ))
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by
    change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
    exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩
  · linarith only [hfloor, hm, h1]
  · linarith only [hfloor, hm, h1]

noncomputable abbrev defaultCutoff : GoldbachMajorCutoff where
  value X := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  lower X hX := (defaultCutoff_bounds X hX).1
  principalLower X hX := (defaultCutoff_bounds X hX).2.1
  upper X hX := (defaultCutoff_bounds X hX).2.2

lemma abelVariation_scaledWeight :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
      GoldbachNarrowMajor.abelVariation X (2 * X - 1)
        (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ D := by
  let _ : GoldbachMajorCutoff := defaultCutoff
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨2 + 2 * M, by positivity, ?_⟩
  intro X hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  let w (k : ℕ) : ℝ := scaledWeight (X : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (X : ℝ))
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
        (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ y)
  have hs (j : ℕ) : |w (j + 1) - w j| ≤ M / (X : ℝ) := by
    dsimp [w]
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast; rw [← sub_div]; ring
    have hraw := hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
    rwa [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] at hraw
  have hterm (j : ℕ) :
      ‖(scaledWeight (X : ℝ) (j : ℝ) : ℂ) - (scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) : ℂ)‖ =
        |w (j + 1) - w j| := by
    dsimp only [w]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  unfold GoldbachNarrowMajor.abelVariation
  simp_rw [hterm]
  have hhead : ‖(scaledWeight (X : ℝ) ((2 * X - 1 : ℕ) : ℝ) : ℂ)‖ ≤ 1 := by
    change ‖((w (2 * X - 1) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  have hsub : Finset.Ioc X (2 * X - 1 - 1) ⊆ Finset.range (2 * X) := by
    intro j hj
    have hhi := (Finset.mem_Ioc.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have htail : (∑ j ∈ Finset.Ioc X (2 * X - 1 - 1), |w (j + 1) - w j|) ≤ 2 * M := by
    calc
      (∑ j ∈ Finset.Ioc X (2 * X - 1 - 1), |w (j + 1) - w j|)
        ≤ ∑ j ∈ Finset.range (2 * X), |w (j + 1) - w j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ _j ∈ Finset.range (2 * X), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hs j
      _ = 2 * M := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp [hXR.ne']
  linarith only [hhead, htail]

lemma primeSeries_L2_eventually (C_cut : GoldbachMajorCutoff) {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ X : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
        (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ))) := by
  let _ : GoldbachMajorCutoff := C_cut
  have hs0 : (0 : ℝ) < 1 / (40 * (s : ℝ)) := by positivity
  have hlog := ((isLittleO_log_rpow_atTop hs0).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1 / 16)
  filter_upwards [hlog, eventually_ge_atTop (4 : ℕ)] with X hlogX hX4
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hparseval : (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) =
      ∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2 := by
    have htri : primeSeries X = trigPoly (4 * X) (fun k => (primeWeight X k : ℂ)) := rfl
    rw [htri, integral_norm_trigPoly_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hparseval]
  have hw_le : (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun k => (GoldbachMovingWindows.primeLog k) ^ 2) fun k _ => ?_).trans
      (GoldbachMovingWindows.primeLog_energy (4 * X))
    obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
    rw [primeWeight, mul_pow]
    have hw1 : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
      simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hlog_4X : Real.log ((4 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) hXR.ne']
    have h4X : (4 : ℝ) ≤ X := by exact_mod_cast hX4
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4X]
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hlog_bound : Real.log (X : ℝ) ≤ (1 / 16 : ℝ) * (X : ℝ) ^ (1 / (40 * (s : ℝ))) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlogX_nonneg,
      abs_of_nonneg (Real.rpow_nonneg hXR.le _)] using hlogX
  calc
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2)
      ≤ Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := hw_le
    _ ≤ (2 * ((4 * X : ℕ) : ℝ)) * (2 * Real.log (X : ℝ)) := by
        have h1 : Real.log 4 * ((4 * X : ℕ) : ℝ) ≤ 2 * ((4 * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hlog4_le (Nat.cast_nonneg _)
        exact mul_le_mul h1 hlog_4X (Real.log_natCast_nonneg (4 * X)) (by positivity)
    _ = 16 * (X : ℝ) * Real.log (X : ℝ) := by push_cast; ring
    _ ≤ 16 * (X : ℝ) * ((1 / 16 : ℝ) * (X : ℝ) ^ (1 / (40 * (s : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 / (40 * (s : ℝ))) := by rw [Real.rpow_one]; ring
    _ = (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ))) := (Real.rpow_add hXR _ _).symm

lemma primeSeries_minor_sup_eventually (C_cut : GoldbachMajorCutoff) :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ GoldbachNarrowMajor.arcs (4 * X) (@cutoff C_cut X) →
      ‖primeSeries X t‖ ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
  let _ : GoldbachMajorCutoff := C_cut
  obtain ⟨D, hD, hvar⟩ := abelVariation_scaledWeight
  obtain ⟨N_min, hN_min⟩ := eventually_atTop.mp GoldbachNarrowMajor.weighted_minor_prefix
  have hlog := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 3 / 2000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
    (show (0 : ℝ) < 1 / (D * 300000 * 3 ^ 4 * 4) by positivity)
  filter_upwards [hlog, eventually_ge_atTop (max N_min (2 ^ 200))] with X hlogX hX t ht hnot
  let n : ℕ := 4 * X
  let P : ℕ := cutoff X
  have hX200 : 2 ^ 200 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := (by positivity : 0 < (2 ^ 200 : ℕ)).trans_le hX200
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX0
  have hn : 2 ^ 200 ≤ n := hX200.trans (by dsimp [n]; omega)
  have hnN : N_min ≤ n := ((le_max_left _ _).trans hX).trans (by dsimp [n]; omega)
  obtain ⟨hP1, _, _, h2Pn, _⟩ := chosen_cutoff_bounds (X := X) hn
  have hPn : P ≤ n := by omega
  have hab : X < 2 * X - 1 := by
    have h2 : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans hX200
    omega
  have hraw := hN_min n hnN P hP1 hPn t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
    (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
  rw [primeSeries_eq_block hX0]
  have hB0 : 0 ≤ 100000 * (Real.log (n : ℝ)) ^ 4 * GoldbachPolynomialMinor205.scale n P := by
    unfold GoldbachPolynomialMinor205.scale; positivity
  have hstep1 : ‖∑ k ∈ Finset.Ioc X (2 * X - 1),
        (scaledWeight (X : ℝ) (k : ℝ) : ℂ) * ((GoldbachMovingWindows.primeLog k : ℂ) * wave ((k : ℝ) * t))‖ ≤
      D * (100000 * (Real.log (n : ℝ)) ^ 4 * GoldbachPolynomialMinor205.scale n P) :=
    hraw.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB0)
  have hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ) := GoldbachMajorCutoff.lower X hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP1
  have hscale_le : GoldbachPolynomialMinor205.scale n P ≤ 3 * (n : ℝ) ^ (1797 / 2000 : ℝ) := by
    unfold GoldbachPolynomialMinor205.scale
    have hsqrt_le : (n : ℝ) / Real.sqrt (P : ℝ) ≤ 2 * (n : ℝ) ^ (1797 / 2000 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hPR)]
      have hsq : (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (1797 / 2000 : ℝ) * Real.sqrt (P : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hPR.le, ← Real.rpow_mul_natCast hnR.le]
        have hmul_cut := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hnR.le (1797 / 1000 : ℝ))
        have hexp : (n : ℝ) ^ (1797 / 1000 : ℝ) * (n : ℝ) ^ (203 / 1000 : ℝ) = (n : ℝ) ^ 2 := by
          rw [← Real.rpow_add hnR, show (1797 / 1000 : ℝ) + 203 / 1000 = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        have hrew : ((1797 / 2000 : ℝ) * ((2 : ℕ) : ℝ)) = 1797 / 1000 := by norm_num
        rw [hrew]
        nlinarith only [hmul_cut, hexp]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have h45 : (n : ℝ) ^ (4 / 5 : ℝ) ≤ (n : ℝ) ^ (1797 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
    linarith only [hsqrt_le, h45]
  have hn4X : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  have h4_pow : (n : ℝ) ^ (1797 / 2000 : ℝ) ≤ 4 * (X : ℝ) ^ (1797 / 2000 : ℝ) := by
    rw [hn4X, Real.mul_rpow (by norm_num) hXR.le]
    have h4le : (4 : ℝ) ^ (1797 / 2000 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h4le
    exact mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hXR.le _)
  have hlog_n : Real.log (n : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    rw [hn4X, Real.log_mul (by norm_num) hXR.ne']
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast ((by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans hX200)
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2]
  have hlog4_X : (Real.log (X : ℝ)) ^ 4 ≤
      (1 / (D * 300000 * 3 ^ 4 * 4)) * (X : ℝ) ^ (3 / 2000 : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) 4),
      abs_of_nonneg (Real.rpow_nonneg hXR.le _)] using hlogX
  calc
    ‖∑ k ∈ Finset.Ioc X (2 * X - 1),
        (scaledWeight (X : ℝ) (k : ℝ) : ℂ) * ((GoldbachMovingWindows.primeLog k : ℂ) * wave ((k : ℝ) * t))‖
      ≤ D * (100000 * (Real.log (n : ℝ)) ^ 4 * GoldbachPolynomialMinor205.scale n P) := hstep1
    _ ≤ D * (100000 * (3 * Real.log (X : ℝ)) ^ 4 * (3 * (4 * (X : ℝ) ^ (1797 / 2000 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hD.le
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog_n 4) (by norm_num))
          (hscale_le.trans (mul_le_mul_of_nonneg_left h4_pow (by norm_num)))
          (by unfold GoldbachPolynomialMinor205.scale; positivity) (by positivity)
    _ = (D * 300000 * 3 ^ 4 * 4) * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (1797 / 2000 : ℝ) := by ring
    _ ≤ (D * 300000 * 3 ^ 4 * 4) *
          ((1 / (D * 300000 * 3 ^ 4 * 4)) * (X : ℝ) ^ (3 / 2000 : ℝ)) *
          (X : ℝ) ^ (1797 / 2000 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4_X (by positivity))
          (Real.rpow_nonneg hXR.le _)
    _ = (X : ℝ) ^ (3 / 2000 : ℝ) * (X : ℝ) ^ (1797 / 2000 : ℝ) := by field_simp [hD.ne']
    _ = (X : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hXR]; norm_num

lemma major_add_minor_eq_zero (C_cut : GoldbachMajorCutoff) {X m : ℕ} (hno : noGoldbachPair m) :
    @majorCoefficient C_cut X m + @minorCoefficient C_cut X m = 0 := by
  let _ : GoldbachMajorCutoff := C_cut
  have hpairs (i j : ℕ) (hij : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    by_cases hi : i.Prime
    · by_cases hj : j.Prime
      · exact False.elim (hno ⟨i, j, hi, hj, hij⟩)
      · simp [primeWeight, GoldbachMovingWindows.primeLog, hj]
    · simp [primeWeight, GoldbachMovingWindows.primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  have hmeas : MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
    GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)
  have hcont : Continuous (integrand X m) :=
    ((finiteModel_continuous (primeWeight X) (4 * X)).pow 2).mul
      (wave_continuous.comp (continuous_const.mul continuous_id))
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split hmeas
    (hcont.intervalIntegrable (μ := volume) 0 1)).trans hz

set_option maxHeartbeats 3500000 in
lemma major_floor_outside_classModulus :
    ∃ (C_cut : GoldbachMajorCutoff) (L : ℝ) (H N_modes : ℕ) (c_maj : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c_maj ∧
      (∀ᶠ X : ℕ in atTop, (@cappedGlobalModes C_cut X L).card ≤ N_modes) ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (@cappedGlobalModes C_cut X L) globalLevel H m : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) →
        c_maj * (X : ℝ) ≤ (@majorCoefficient C_cut X m).re) := by
  obtain ⟨θ, hθ₀, hθ₁, hSharp⟩ := fixedModulusClassBound_via_public_square
  let ε : ℝ := (1 - θ) / 40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  let _ : GoldbachMajorCutoff := defaultCutoff
  obtain ⟨L, hL, hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨C_cut, η, hη, hSep⟩ := exists_majorCutoff_separated L
  let _ : GoldbachMajorCutoff := C_cut
  have hCapped := hLBound.mono (fun X h => h C_cut)
  obtain ⟨K, H, hK, hH, hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A, hA, hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H := H) hK
  obtain ⟨T, hT, hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨N_modes, hCardModes⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨s_sing, hs_sing, hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K := K) hθ₀ hSharp hH hL (zero_le_one.trans hT)
  let c₀ : ℝ := ((1 - θ) / 8) * s_sing
  have hc₀ : 0 < c₀ := mul_pos (by linarith only [hθ₁]) hs_sing
  have hSignedErr := signed_coefficient_error_le_eventually shortNearArcCorrection
    continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc₀
  have hShortFloor : ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
      (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) →
      c₀ * (X : ℝ) ≤ (shortSignedCoefficient X m).re := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_norm_shortSigned_sub_smooth_le hε,
      hCapped, hSupport, hFull, hCompact, hSharp',
      eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0 : ℝ) < 16)) hε A,
      eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
      with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
    obtain ⟨hm₁, hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
    have hm0 : 0 < m := by omega
    have hmX : m ≤ 4 * X := by omega
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hLeft : (5 / 2 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
      have h' : (5 : ℝ) * (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm₁
      linarith only [h']
    have hRight : (m : ℝ) ≤ (7 / 2 : ℝ) * (X : ℝ) := by
      have h' : (2 : ℝ) * (m : ℝ) ≤ 7 * (X : ℝ) := by exact_mod_cast hm₂
      linarith only [h']
    let S := globalOrdinarySingularSeries m
    have hS : 0 ≤ S := (hs_sing.trans (hSing m hm0 he)).le
    have a₁ := hsmooth m hm0 he
    have a₂ := hcap m hm0 he
    have a₃ := hsupp m hm0 he
    have a₄ : ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ ≤
        ε * (X : ℝ) * S := (hfull m hm0 hmX he hLeft hRight).trans (by
      change A * (X : ℝ) * S * (X : ℝ) ^ (-(η / 16)) ≤ ε * (X : ℝ) * S
      calc
        _ = (A * (X : ℝ) ^ (-(η / 16))) * ((X : ℝ) * S) := by ring
        _ ≤ ε * ((X : ℝ) * S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
        _ = _ := by ring)
    have a₅ := hcompact m hm0 hLeft hRight
    have htri (u v w : ℂ) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
      rw [show u - w = (u - v) + (v - w) by ring]
      exact norm_add_le _ _
    have hErr : ‖shortSignedCoefficient X m - compactFullCoefficient X m L T K H‖ ≤
        5 * ε * (X : ℝ) * S := by
      have h1 := htri (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
        (compactFullCoefficient X m L T K H)
      have h2 := htri (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
        (supportedFullCoefficient X m L K H)
      have h3 := htri (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
        (supportedSmoothCoefficient X m L K H)
      have h4 := htri (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
        (cappedSmoothCoefficient X m L)
      linarith only [h1, h2, h3, h4, a₁, a₂, a₃, a₄, a₅]
    have hRe : (compactFullCoefficient X m L T K H).re - 5 * ε * (X : ℝ) * S ≤
        (shortSignedCoefficient X m).re := by
      have hh := (neg_le_neg (Complex.abs_re_le_norm
        (shortSignedCoefficient X m - compactFullCoefficient X m L T K H))).trans
        (neg_abs_le (shortSignedCoefficient X m - compactFullCoefficient X m L T K H).re)
      rw [Complex.sub_re] at hh
      linarith only [hErr, hh]
    have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
    have hs' := (hSing m hm0 he).le
    have hfac : 0 ≤ ((1 - θ) / 8) * (X : ℝ) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
    calc
      c₀ * (X : ℝ) = (((1 - θ) / 8) * (X : ℝ)) * s_sing := by dsimp [c₀]; ring
      _ ≤ (((1 - θ) / 8) * (X : ℝ)) * S := mul_le_mul_of_nonneg_left hs' hfac
      _ ≤ (shortSignedCoefficient X m).re := by
          have hr : (((1 - θ) / 8) * (X : ℝ)) * S =
              (1 - θ) * ((X : ℝ) / 4) * S - 5 * ε * (X : ℝ) * S := by
            dsimp [ε]; ring
          linarith only [hFloor, hRe, hr]
  refine ⟨C_cut, L, H, N_modes, c₀ / 2, hL, hH, by positivity, hCardModes, ?_⟩
  filter_upwards [hShortFloor, hSignedErr] with X hFl hErr m hm he hMod
  have hdef : shortSignedCoefficient X m = signedModelCoefficient shortNearArcCorrection X m := rfl
  have h1 := hFl m hm he hMod
  rw [hdef] at h1
  have h2 := hErr m
  have hre := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  rw [Complex.sub_re] at hre
  linarith only [h1, h2, hre]

lemma minor_slice_window_card_le (C_cut : GoldbachMajorCutoff)
    {b k j s X : ℕ} (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hs_decay : (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)))
    (hk4 : 4 ≤ k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (hX1 : 1 ≤ X) (hXbk : X ≤ b ^ k)
    {c_maj : ℝ} (hc_maj : 0 < c_maj)
    (hS_sup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4 * X) (@cutoff C_cut X) →
      ‖primeSeries X t‖ ≤ (X : ℝ) ^ (9 / 10 : ℝ))
    (hS_L2 : (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ))))
    (E : Finset ℕ) (hE_sub : E ⊆ weightSlice b k j)
    (hE_floor : ∀ m ∈ E, noGoldbachPair m ∧ c_maj * (X : ℝ) ≤ (@majorCoefficient C_cut X m).re) :
    (E.card : ℝ) ≤
      (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
        (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by
  let _ : GoldbachMajorCutoff := C_cut
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX1
  have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hterm_norm : ∀ m ∈ E, c_maj * (X : ℝ) ≤ ‖minorCoefficient X m‖ := by
    intro m hm
    obtain ⟨hno, hmaj⟩ := hE_floor m hm
    have hzero := congrArg Complex.re (major_add_minor_eq_zero C_cut (X := X) hno)
    simp only [Complex.add_re, Complex.zero_re] at hzero
    have hnrm := (abs_le.mp (Complex.abs_re_le_norm (minorCoefficient X m))).1
    linarith only [hmaj, hzero, hnrm]
  let η (m : ℕ) : ℂ :=
    if minorCoefficient X m = 0 then 0
    else starRingEnd ℂ (minorCoefficient X m) / ((‖minorCoefficient X m‖ : ℝ) : ℂ)
  have hη_norm : ∀ m ∈ E, ‖η m‖ ≤ 1 := by
    intro m _
    dsimp [η]
    split_ifs with hz
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hη_mul : ∀ m : ℕ, ((‖minorCoefficient X m‖ : ℝ) : ℂ) = η m * minorCoefficient X m := by
    intro m
    dsimp [η]
    split_ifs with hz
    · simp [hz]
    · have hnz : ((‖minorCoefficient X m‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnz]
  let A : Set ℝ := GoldbachNarrowMajor.arcs (4 * X) (cutoff X)
  have hA_meas : MeasurableSet A := GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)
  let K_fun (t : ℝ) : ℝ := ‖∑ m ∈ E, η m * wave (-(m : ℝ) * t)‖
  let S_fun (t : ℝ) : ℝ := ‖primeSeries X t‖
  have hS_cont : Continuous S_fun := (finiteModel_continuous (primeWeight X) (4 * X)).norm
  have hK_cont : Continuous K_fun :=
    (cont_finset_sum E _ fun m _ =>
      continuous_const.mul (wave_continuous.comp (continuous_const.mul continuous_id))).norm
  have hsum_norm : (∑ m ∈ E, ‖minorCoefficient X m‖) ≤
      ∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => (S_fun t) ^ 2 * K_fun t) t := by
    have h1 : (∑ m ∈ E, ‖minorCoefficient X m‖) =
        (∑ m ∈ E, η m * minorCoefficient X m).re := by
      have hc : (((∑ m ∈ E, ‖minorCoefficient X m‖ : ℝ) : ℂ)) =
          ∑ m ∈ E, η m * minorCoefficient X m := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ => hη_mul m
      simpa only [Complex.ofReal_re] using congrArg Complex.re hc
    have h2 : (∑ m ∈ E, η m * minorCoefficient X m) =
        ∫ t in (0 : ℝ)..1,
          Aᶜ.indicator (fun t => (primeSeries X t) ^ 2 *
            (∑ m ∈ E, η m * wave (-(m : ℝ) * t))) t := by
      unfold minorCoefficient
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← interval_integral_finset_sum]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        by_cases htA : t ∈ A
        · have hnot : t ∉ (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ := by
            dsimp [A] at htA
            simp [htA]
          have hnotA : t ∉ Aᶜ := hnot
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotA]
        · have hmem : t ∈ (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ := htA
          have hmemA : t ∈ Aᶜ := htA
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmemA, integrand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      · intro m _
        have hcont_m : Continuous (integrand X m) :=
          ((finiteModel_continuous (primeWeight X) (4 * X)).pow 2).mul
            (wave_continuous.comp (continuous_const.mul continuous_id))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (((hcont_m.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          hA_meas.compl)).const_mul (η m)
    rw [h1, h2]
    refine (Complex.re_le_norm _).trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hcont_prod : Continuous (fun t => (primeSeries X t) ^ 2 *
          (∑ m ∈ E, η m * wave (-(m : ℝ) * t))) :=
        ((finiteModel_continuous (primeWeight X) (4 * X)).pow 2).mul
          (cont_finset_sum E _ fun m _ =>
            continuous_const.mul (wave_continuous.comp (continuous_const.mul continuous_id)))
      exact (((hcont_prod.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        hA_meas.compl)).norm
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((((hS_cont.pow 2).mul hK_cont).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)).indicator hA_meas.compl
    · by_cases htA : t ∈ A
      · have hnot : t ∉ Aᶜ := by simp [htA]
        simp [Set.indicator_of_notMem hnot]
      · have hmem : t ∈ Aᶜ := htA
        simp only [Set.indicator_of_mem hmem, norm_mul, norm_pow]
        exact le_rfl
  have hS_pos : 0 < (weightSlice b k j).card := by
    rw [card_weightSlice hb]
    exact Nat.choose_pos (by omega)
  let W : ℝ := ((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ)
  have hW_pos : 0 < W := mul_pos (by positivity) (by exact_mod_cast hS_pos)
  let I_K : ℝ := W ^ (2 * s) * (X : ℝ) ^ (-(19 / 20 : ℝ))
  have hIK_pos : 0 < I_K := mul_pos (pow_pos hW_pos _) (Real.rpow_pos_of_pos hXR _)
  have hK_moment : (∫ t in (0 : ℝ)..1, (K_fun t) ^ (2 * s)) ≤ I_K := by
    refine (tilted_slice_moment_le hb hk4 hlo hhi E hE_sub η hη_norm).trans ?_
    dsimp only [I_K, W]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW_pos.le _)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbase_nonneg : 0 ≤ (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ) := by
      have ht0 := (thetaBase_bounds hb).1
      positivity
    calc
      (((1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ))) ^ k
        ≤ ((b : ℝ) ^ (-(19 / 20 : ℝ))) ^ k := pow_le_pow_left₀ hbase_nonneg hs_decay k
      _ = (((b ^ k : ℕ) : ℝ)) ^ (-(19 / 20 : ℝ)) := by
          rw [← Real.rpow_mul_natCast hb0.le, mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
          push_cast; rfl
      _ ≤ (X : ℝ) ^ (-(19 / 20 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hXR (by exact_mod_cast hXbk) (by norm_num)
  have hyh := young_holder_interval_le hs1
    (Real.rpow_nonneg hXR.le (9 / 10 : ℝ))
    (Real.rpow_pos_of_pos hXR (1 + 1 / (40 * (s : ℝ))))
    hIK_pos hA_meas hS_cont hK_cont
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    hS_sup hS_L2 hK_moment
  have hIK_rpow : I_K ^ (1 / (2 * (s : ℝ))) = W * (X : ℝ) ^ (-(19 / (40 * (s : ℝ)))) := by
    dsimp [I_K]
    rw [Real.mul_rpow (pow_nonneg hW_pos.le _) (Real.rpow_nonneg hXR.le _),
      ← Real.rpow_natCast W (2 * s), ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hXR.le]
    push_cast
    have he1 : (2 : ℝ) * (s : ℝ) * (1 / (2 * (s : ℝ))) = 1 := by field_simp
    have he2 : -(19 / 20 : ℝ) * (1 / (2 * (s : ℝ))) = -(19 / (40 * (s : ℝ))) := by ring
    rw [he1, he2, Real.rpow_one]
  have hX_prod : ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
      ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
      (X : ℝ) ^ (-(19 / (40 * (s : ℝ)))) ≤ (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) := by
    rw [← Real.rpow_mul hXR.le, ← Real.rpow_mul hXR.le, ← Real.rpow_add hXR, ← Real.rpow_add hXR]
    apply Real.rpow_le_rpow_of_exponent_le hX1R
    have hsq_pos : 0 ≤ 1 / (80 * (s : ℝ) ^ 2) := by positivity
    have hid : (9 / 10 : ℝ) * (1 / (s : ℝ)) +
        (1 + 1 / (40 * (s : ℝ))) * (1 - 1 / (2 * (s : ℝ))) +
        -(19 / (40 * (s : ℝ))) =
        (1 - 1 / (20 * (s : ℝ))) - 1 / (80 * (s : ℝ) ^ 2) := by
      field_simp
      ring
    linarith only [hsq_pos, hid]
  have hcard_mul : (E.card : ℝ) * (c_maj * (X : ℝ)) ≤ W * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) := by
    calc
      (E.card : ℝ) * (c_maj * (X : ℝ)) = ∑ _m ∈ E, c_maj * (X : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ E, ‖minorCoefficient X m‖ := Finset.sum_le_sum hterm_norm
      _ ≤ ∫ t in (0 : ℝ)..1, Aᶜ.indicator (fun t => (S_fun t) ^ 2 * K_fun t) t := hsum_norm
      _ ≤ ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
            ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
            I_K ^ (1 / (2 * (s : ℝ))) := hyh
      _ = W * (((X : ℝ) ^ (9 / 10 : ℝ)) ^ (1 / (s : ℝ)) *
            ((X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) ^ (1 - 1 / (2 * (s : ℝ))) *
            (X : ℝ) ^ (-(19 / (40 * (s : ℝ))))) := by rw [hIK_rpow]; ring
      _ ≤ W * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hX_prod hW_pos.le
  rw [← le_div_iff₀ (mul_pos hc_maj hXR)] at hcard_mul
  refine hcard_mul.trans_eq ?_
  have hX_div : (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) = (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by
    have h1 : (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) =
        (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_sub hXR]
    congr 1; ring
  dsimp [W]
  calc
    ((k + 1 : ℕ) : ℝ) * ((weightSlice b k j).card : ℝ) * (X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) /
        (c_maj * (X : ℝ))
      = (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
          ((X : ℝ) ^ (1 - 1 / (20 * (s : ℝ))) / (X : ℝ)) := by ring
    _ = (((k + 1 : ℕ) : ℝ) / c_maj) * ((weightSlice b k j).card : ℝ) *
          (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := by rw [hX_div]

lemma major_exc_slice_card_le (C_cut : GoldbachMajorCutoff)
    {b k j H N_modes X : ℕ} {L : ℝ} (hb : 2 ≤ b) (hH : 0 < H)
    (hk4 : 4 ≤ k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (hX1 : 1 ≤ X)
    (hModes : (@cappedGlobalModes C_cut X L).card ≤ N_modes)
    (hScale : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ)) :
    (((weightSlice b k j).filter (fun m =>
      (X : ℝ) ^ (81 / 400 : ℝ) <
        (classModulus (@cappedGlobalModes C_cut X L) globalLevel H m : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) *
        ((weightSlice b k j).card : ℝ) := by
  let _ : GoldbachMajorCutoff := C_cut
  let S_modes := cappedGlobalModes X L
  let Z := (weightSlice b k j).filter (fun m =>
    (X : ℝ) ^ (81 / 400 : ℝ) < (classModulus S_modes globalLevel H m : ℝ))
  let key (m : ℕ) := divisorClass S_modes globalLevel H m
  have hmap : Set.MapsTo key (Z : Set ℕ) (S_modes.powerset : Set (Finset GlobalMode)) := by
    intro m _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX1
  have hT_pos : 0 < (X : ℝ) ^ (81 / 400 : ℝ) := Real.rpow_pos_of_pos hXR _
  have hfiber (A : Finset GlobalMode) (_ : A ∈ S_modes.powerset) :
      ((Z.filter (fun m => key m = A)).card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) * ((weightSlice b k j).card : ℝ) := by
    let q_A : ℕ := A.lcm globalLevel
    by_cases hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q_A : ℝ)
    · have hq0 : 0 < q_A := by exact_mod_cast (hT_pos.trans hq)
      let g : ℕ := Nat.gcd q_A H
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right q_A hH
      have hg_le : g ≤ H := Nat.le_of_dvd hH (Nat.gcd_dvd_right q_A H)
      let q' : ℕ := q_A / g
      have hq_eq : g * q' = q_A := Nat.mul_div_cancel' (Nat.gcd_dvd_left q_A H)
      have hH_eq : g * (H / g) = H := Nat.mul_div_cancel' (Nat.gcd_dvd_right q_A H)
      have hcop : Nat.Coprime q' (H / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hq'_ge : b ^ (k / 12) ≤ q' := by
        have h1 : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) < (H : ℝ) * (q' : ℝ) := by
          calc
            (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) := hScale
            _ < (q_A : ℝ) := hq
            _ = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq.symm
            _ ≤ (H : ℝ) * (q' : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le) (Nat.cast_nonneg q')
        have h2 : ((b ^ (k / 12) : ℕ) : ℝ) < (q' : ℝ) :=
          lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg H)
        exact (Nat.cast_lt.mp h2).le
      have hsub_mult : Z.filter (fun m => key m = A) ⊆
          (weightSlice b k j).filter (fun m => q' ∣ m) := by
        intro m hm
        obtain ⟨hmZ, hkey⟩ := Finset.mem_filter.mp hm
        have hmw : m ∈ weightSlice b k j := (Finset.mem_filter.mp hmZ).1
        have hdvd_cm : classModulus S_modes globalLevel H m ∣ H * m :=
          classModulus_dvd S_modes globalLevel H m
        change (key m).lcm globalLevel ∣ H * m at hdvd_cm
        rw [hkey] at hdvd_cm
        change q_A ∣ H * m at hdvd_cm
        rw [← hq_eq, ← hH_eq, mul_assoc] at hdvd_cm
        have hdvd_div : q' ∣ (H / g) * m := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_cm
        rw [mul_comm] at hdvd_div
        exact Finset.mem_filter.mpr ⟨hmw, hcop.dvd_of_dvd_mul_right hdvd_div⟩
      have hcard_mult : ((Z.filter (fun m => key m = A)).card : ℝ) ≤
          (((weightSlice b k j).filter (fun m => q' ∣ m)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_mult
      refine hcard_mult.trans ?_
      refine (multiples_in_weightSlice_le hb hk4 hlo hhi (Nat.div_le_self k 12) hq'_ge).trans ?_
      have hr_le : ((k / 12 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.div_le_self k 12) 1
      calc
        ((k + 1 : ℕ) : ℝ) * ((k / 12 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k / 12) *
            ((weightSlice b k j).card : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k / 12) *
              ((weightSlice b k j).card : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr_le (by positivity)) (by positivity))
              (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) * ((weightSlice b k j).card : ℝ) := by ring
    · have hempty : Z.filter (fun m => key m = A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        obtain ⟨hmZ, hkey⟩ := Finset.mem_filter.mp hm
        have hgt : (X : ℝ) ^ (81 / 400 : ℝ) < (((key m).lcm globalLevel : ℕ) : ℝ) :=
          (Finset.mem_filter.mp hmZ).2
        rw [hkey] at hgt
        exact hq hgt
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hpow_le : ((S_modes.powerset.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ N_modes := by
    rw [Finset.card_powerset]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hModes
  calc
    (Z.card : ℝ) = ∑ _m ∈ Z, (1 : ℝ) := by simp [nsmul_eq_mul]
    _ = ∑ A ∈ S_modes.powerset, ∑ _m ∈ Z.filter (fun m => key m = A), (1 : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ A ∈ S_modes.powerset, ((Z.filter (fun m => key m = A)).card : ℝ) := by
        simp [nsmul_eq_mul]
    _ ≤ ∑ _A ∈ S_modes.powerset,
          ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) * ((weightSlice b k j).card : ℝ) :=
        Finset.sum_le_sum hfiber
    _ = ((S_modes.powerset.card : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) * ((weightSlice b k j).card : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k / 12) *
          ((weightSlice b k j).card : ℝ) := by
        refine (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq ?_
        ring

end CircleSlice

/-! ### Section 4: Asymptotic Assembly Across All Dyadic Top-Digit Scales -/

lemma choose_le_two_pow (k j : ℕ) : Nat.choose k j ≤ 2 ^ k := by
  by_cases hjk : j ≤ k
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    calc
      Nat.choose k j ≤ ∑ m ∈ Finset.range (k + 1), Nat.choose k m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ k := Nat.sum_range_choose k
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

lemma one_add_slice_rpow_delta_le {b k j : ℕ} (hb : 2 ≤ b) (hk1 : 1 ≤ k)
    {α δ : ℝ} (hδ0 : 0 ≤ δ) (hδα : δ * Real.log 4 ≤ α) :
    (1 + ((weightSlice b k j).card : ℝ)) ^ δ ≤ Real.exp (α * (k : ℝ)) := by
  have hcard : ((weightSlice b k j).card : ℝ) ≤ (2 : ℝ) ^ k := by
    rw [card_weightSlice hb]
    exact_mod_cast choose_le_two_pow k j
  have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hbase : 1 + ((weightSlice b k j).card : ℝ) ≤ (4 : ℝ) ^ k := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
      have hk_sub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      have h24 : (2 : ℝ) ^ (k - 1) ≤ (4 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 1)
      calc
        (2 : ℝ) * (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [hk_sub, pow_succ]
          ring
        _ ≤ 4 * (4 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h24 (by norm_num)
        _ = (4 : ℝ) ^ k := by conv_rhs => rw [hk_sub, pow_succ']; rfl
    linarith only [hcard, h1_le_2k, h2]
  have hpos : 0 < (4 : ℝ) ^ k := by positivity
  calc
    (1 + ((weightSlice b k j).card : ℝ)) ^ δ ≤ ((4 : ℝ) ^ k) ^ δ :=
      Real.rpow_le_rpow (by positivity) hbase hδ0
    _ = Real.exp (δ * Real.log ((4 : ℝ) ^ k)) := by
      rw [Real.rpow_def_of_pos hpos, mul_comm]
    _ = Real.exp ((δ * Real.log 4) * (k : ℝ)) := by
      rw [Real.log_pow]
      congr 1
      ring
    _ ≤ Real.exp (α * (k : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδα (Nat.cast_nonneg k))

lemma exists_asymptotic_threshold {b H X_base : ℕ} (hb : 2 ≤ b)
    {α : ℝ} (hα : 0 < α) :
    ∃ K₀ : ℕ, 24 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        max 100 (3 * X_base + 1) ≤ b ^ (k - k / 2) ∧
        (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (((b ^ (k - k / 2) : ℕ) : ℝ) / 4) ^ (81 / 400 : ℝ) ∧
        (((k + 1 : ℕ) : ℝ) ^ 3) * Real.exp (-α * (k : ℝ)) ≤ 1 := by
  have hb1R : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0R : (0 : ℝ) < b := zero_lt_one.trans hb1R
  let K₁ : ℕ := 2 * max 100 (3 * X_base + 1) + 24
  let K₂ : ℕ := ⌈(4 * (H : ℝ)) / ((43 / 2400 : ℝ) * Real.log (b : ℝ))⌉₊ + 1
  let K₃ : ℕ := ⌈2048 / α ^ 4⌉₊ + 4
  refine ⟨max K₁ (max K₂ K₃), by dsimp [K₁]; omega, ?_⟩
  intro k hk
  have hk_ge_K₁ : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk_ge_K₂ : K₂ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk_ge_K₃ : K₃ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk4 : 4 ≤ k := by dsimp [K₁] at hk_ge_K₁; omega
  let m₀ : ℕ := k - k / 2
  refine ⟨?_, ?_, ?_⟩
  · have hm₀_lin : max 100 (3 * X_base + 1) ≤ m₀ := by dsimp [m₀, K₁] at hk_ge_K₁ ⊢; omega
    have hn_le_pow : ∀ n : ℕ, n ≤ b ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        have h1 : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
        have h2 : 2 * b ^ n ≤ b * b ^ n := Nat.mul_le_mul_right (b ^ n) hb
        omega
    exact hm₀_lin.trans (hn_le_pow m₀)
  · have hk_ceil₂ : ⌈(4 * (H : ℝ)) / ((43 / 2400 : ℝ) * Real.log (b : ℝ))⌉₊ ≤ k :=
      (Nat.le_succ _).trans hk_ge_K₂
    have hk_K₂R : (4 * (H : ℝ)) / ((43 / 2400 : ℝ) * Real.log (b : ℝ)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil₂)
    have hden_pos : 0 < (43 / 2400 : ℝ) * Real.log (b : ℝ) :=
      mul_pos (by norm_num) (Real.log_pos hb1R)
    have h4H_le : 4 * (H : ℝ) ≤ (43 / 2400 : ℝ) * Real.log (b : ℝ) * (k : ℝ) := by
      have h := (div_le_iff₀ hden_pos).mp hk_K₂R
      linarith only [h]
    have hexp_ge : 4 * (H : ℝ) ≤ (b : ℝ) ^ ((43 / 2400 : ℝ) * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hb0R]
      have heq : Real.log (b : ℝ) * ((43 / 2400 : ℝ) * (k : ℝ)) =
          (43 / 2400 : ℝ) * Real.log (b : ℝ) * (k : ℝ) := by ring
      rw [heq]
      have hexp1 := Real.add_one_le_exp ((43 / 2400 : ℝ) * Real.log (b : ℝ) * (k : ℝ))
      linarith only [h4H_le, hexp1]
    have h12_le : ((b ^ (k / 12) : ℕ) : ℝ) ≤ (b : ℝ) ^ ((k : ℝ) / 12) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hb1R.le
      have hd : 12 * (k / 12) ≤ k := Nat.mul_div_le k 12
      have hdR : (12 : ℝ) * ((k / 12 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
      linarith only [hdR]
    have hm₀_ge : (b : ℝ) ^ ((81 / 800 : ℝ) * (k : ℝ)) ≤ (((b ^ m₀ : ℕ) : ℝ)) ^ (81 / 400 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0R.le]
      apply Real.rpow_le_rpow_of_exponent_le hb1R.le
      have hm2 : k ≤ 2 * m₀ := by dsimp [m₀]; omega
      have hm2R : (k : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hm2
      linarith only [hm2R]
    have h4_rpow : (4 : ℝ) ^ (81 / 400 : ℝ) ≤ 4 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (81 / 400 : ℝ) ≤ 1)
    have hprod4 : 4 * ((H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ)) ≤
        (((b ^ m₀ : ℕ) : ℝ)) ^ (81 / 400 : ℝ) := by
      calc
        4 * ((H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ))
          = (4 * (H : ℝ)) * ((b ^ (k / 12) : ℕ) : ℝ) := by ring
        _ ≤ (b : ℝ) ^ ((43 / 2400 : ℝ) * (k : ℝ)) * (b : ℝ) ^ ((k : ℝ) / 12) :=
            mul_le_mul hexp_ge h12_le (by positivity) (by positivity)
        _ = (b : ℝ) ^ ((81 / 800 : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_add hb0R]
            congr 1; ring
        _ ≤ (((b ^ m₀ : ℕ) : ℝ)) ^ (81 / 400 : ℝ) := hm₀_ge
    rw [Real.div_rpow (by positivity) (by norm_num)]
    have hpos4 : 0 < (4 : ℝ) ^ (81 / 400 : ℝ) := by positivity
    rw [le_div_iff₀ hpos4]
    exact (mul_le_mul_of_nonneg_left h4_rpow (by positivity)).trans
      (by simpa only [mul_comm] using hprod4)
  · have hk_ceil₃ : ⌈2048 / α ^ 4⌉₊ ≤ k := (Nat.le_add_right _ 4).trans hk_ge_K₃
    have hk_K₃R : 2048 / α ^ 4 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil₃)
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      linarith only [hk4R, hcast]
    let v : ℝ := α * (k : ℝ) / 4
    have hv0 : 0 ≤ v := by dsimp [v]; positivity
    have hv_exp : v ^ 4 ≤ Real.exp (α * (k : ℝ)) := by
      have hv1 : v ≤ Real.exp v := by
        have hexpv := Real.add_one_le_exp v
        linarith only [hexpv]
      calc
        v ^ 4 ≤ (Real.exp v) ^ 4 := pow_le_pow_left₀ hv0 hv1 4
        _ = Real.exp ((4 : ℕ) * v) := (Real.exp_nat_mul v 4).symm
        _ = Real.exp (α * (k : ℝ)) := by dsimp [v]; congr 1; ring
    have hcub_le_v4 : (((k + 1 : ℕ) : ℝ) ^ 3) ≤ v ^ 4 := by
      have h1 : (((k + 1 : ℕ) : ℝ) ^ 3) ≤ 8 * (k : ℝ) ^ 3 := by
        calc
          (((k + 1 : ℕ) : ℝ) ^ 3) ≤ (2 * (k : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hk1_le 3
          _ = 8 * (k : ℝ) ^ 3 := by ring
      have h2 : 8 ≤ (α ^ 4 / 256) * (k : ℝ) := by
        have hmul := (div_le_iff₀ (pow_pos hα 4)).mp hk_K₃R
        linarith only [hmul]
      calc
        (((k + 1 : ℕ) : ℝ) ^ 3) ≤ 8 * (k : ℝ) ^ 3 := h1
        _ ≤ ((α ^ 4 / 256) * (k : ℝ)) * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = v ^ 4 := by dsimp [v]; ring
    have hexp_neg : Real.exp (-α * (k : ℝ)) = (Real.exp (α * (k : ℝ)))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [hexp_neg]
    exact (mul_le_mul_of_nonneg_right (hcub_le_v4.trans hv_exp)
      (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')

lemma parameterized_slice_bound (C_cut : GoldbachMajorCutoff)
    {b s H N_modes X₁ : ℕ} {L c_maj : ℝ}
    (hb : 2 ≤ b) (hs2 : 2 ≤ s)
    (hs_decay : (1 + ((b - 1 : ℕ) : ℝ) * (thetaBase b) ^ s) / (b : ℝ) ≤ (b : ℝ) ^ (-(19 / 20 : ℝ)))
    (hH : 0 < H) (hc_maj : 0 < c_maj)
    (hX₁ : ∀ X : ℕ, X₁ ≤ X →
      (@GoldbachSignedPairs.cappedGlobalModes C_cut X L).card ≤ N_modes ∧
      (∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
          GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) →
        c_maj * (X : ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C_cut X m).re) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ∉ GoldbachNarrowMajor.arcs (4 * X) (@GoldbachWeightedException.cutoff C_cut X) →
        ‖GoldbachWeightedException.primeSeries X t‖ ≤ (X : ℝ) ^ (9 / 10 : ℝ)) ∧
      (∫ t in (0 : ℝ)..1, ‖GoldbachWeightedException.primeSeries X t‖ ^ 2) ≤
        (X : ℝ) ^ (1 + 1 / (40 * (s : ℝ)))) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, k ≤ 4 * j → 4 * j ≤ 3 * k →
      (((weightSlice b k j).filter (fun n : ℕ => Even n ∧ noGoldbachPair n)).card : ℝ) ≤
        C * (1 + ((weightSlice b k j).card : ℝ)) ^ (1 - δ) := by
  have hs1 : 1 ≤ s := by omega
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0 : ℝ) < s := zero_lt_one.trans_le hs1R
  have hb1R : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0R : (0 : ℝ) < b := zero_lt_one.trans hb1R
  let X_base : ℕ := max 1 (max X₁ 100)
  let α₁ : ℝ := Real.log (b : ℝ) / (160 * (s : ℝ))
  let α₂ : ℝ := Real.log (4 / 3 : ℝ) / 48
  have hα₁ : 0 < α₁ := div_pos (Real.log_pos hb1R) (by positivity)
  have hα₂ : 0 < α₂ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  let δ : ℝ := min (1 / 2 : ℝ) (α / Real.log 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hα hlog4_pos)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδα : δ * Real.log 4 ≤ α :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog4_pos.le).trans_eq
      (div_mul_cancel₀ α hlog4_pos.ne')
  obtain ⟨K₀, hK₀24, hK₀_props⟩ := exists_asymptotic_threshold (H := H) (X_base := X_base) hb hα
  let C₁ : ℝ := 1 + 3 * (4 / c_maj + (2 : ℝ) ^ N_modes)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let C_final : ℝ := max C₁ (1 + (2 : ℝ) ^ K₀)
  have hC_pos : 0 < C_final := lt_max_of_lt_left hC₁_pos
  refine ⟨δ, C_final, hδ0, hδ1, hC_pos, ?_⟩
  intro k j hlo hhi
  let S := weightSlice b k j
  let E := S.filter (fun n : ℕ => Even n ∧ noGoldbachPair n)
  change (E.card : ℝ) ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ)
  have h1S_pos : 0 < 1 + (S.card : ℝ) := by positivity
  have h1S_ge1 : (1 : ℝ) ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  by_cases hkK : k < K₀
  · have hE_le_S : E.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
    have hS_le_2K : S.card ≤ 2 ^ K₀ := by
      rw [show S = weightSlice b k j from rfl, card_weightSlice hb]
      exact (choose_le_two_pow k j).trans (Nat.pow_le_pow_right (by norm_num) hkK.le)
    have h1S_le : 1 + (S.card : ℝ) ≤ 1 + (2 : ℝ) ^ K₀ := by
      exact_mod_cast Nat.add_le_add_left hS_le_2K 1
    have hpow_split : 1 + (S.card : ℝ) =
        (1 + (S.card : ℝ)) ^ δ * (1 + (S.card : ℝ)) ^ (1 - δ) := by
      rw [← Real.rpow_add h1S_pos, add_sub_cancel, Real.rpow_one]
    have hδ_le_1 : (1 + (S.card : ℝ)) ^ δ ≤ 1 + (S.card : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1S_ge1 hδ1.le
    calc
      (E.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hE_le_S
      _ ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_left zero_le_one
      _ = (1 + (S.card : ℝ)) ^ δ * (1 + (S.card : ℝ)) ^ (1 - δ) := hpow_split
      _ ≤ (1 + (2 : ℝ) ^ K₀) * (1 + (S.card : ℝ)) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (hδ_le_1.trans h1S_le) (Real.rpow_nonneg h1S_pos.le _)
      _ ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1S_pos.le _)
  · have hk_ge_K₀ : K₀ ≤ k := by omega
    have hk24 : 24 ≤ k := hK₀24.trans hk_ge_K₀
    have hk4 : 4 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    have hj1 : 1 ≤ j := by omega
    obtain ⟨hm₀_ge_M, hH_scale, hpoly_exp⟩ := hK₀_props k hk_ge_K₀
    let m₀ : ℕ := k - k / 2
    have h34_exp : (3 / 4 : ℝ) ^ (k / 12) ≤ Real.exp (-2 * α * (k : ℝ)) := by
      have hk12_ge : (k : ℝ) / 24 ≤ ((k / 12 : ℕ) : ℝ) := by
        have hdiv : k ≤ 12 * (k / 12) + 11 := by omega
        have hdivR : (k : ℝ) ≤ 12 * ((k / 12 : ℕ) : ℝ) + 11 := by exact_mod_cast hdiv
        have hk24R : (24 : ℝ) ≤ k := by exact_mod_cast hk24
        linarith only [hdivR, hk24R]
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hα_le : α ≤ α₂ := min_le_right _ _
      calc
        (3 / 4 : ℝ) ^ (k / 12) = Real.exp (Real.log (3 / 4 : ℝ) * ((k / 12 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        _ = Real.exp (-Real.log (4 / 3 : ℝ) * ((k / 12 : ℕ) : ℝ)) := by rw [hlog34]
        _ ≤ Real.exp (-Real.log (4 / 3 : ℝ) * ((k : ℝ) / 24)) := by
          apply Real.exp_le_exp.mpr
          have hpos_l : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
          have hm := mul_le_mul_of_nonneg_left hk12_ge hpos_l.le
          linarith only [hm]
        _ = Real.exp (-2 * α₂ * (k : ℝ)) := by dsimp [α₂]; congr 1; ring
        _ ≤ Real.exp (-2 * α * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg (α := ℝ) k)
          linarith only [hm]
    have hb_exp : (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) ≤
        Real.exp (-2 * α * (k : ℝ)) := by
      have hm₀_ge : (k : ℝ) / 2 ≤ (m₀ : ℝ) := by
        have hm2 : k ≤ 2 * m₀ := by dsimp [m₀]; omega
        have hm2R : (k : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hm2
        linarith only [hm2R]
      have hα_le : α ≤ α₁ := min_le_left _ _
      calc
        (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ))))
          = (b : ℝ) ^ (-(m₀ : ℝ) / (20 * (s : ℝ))) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0R.le]
              congr 1; ring
        _ ≤ (b : ℝ) ^ (-(k : ℝ) / (80 * (s : ℝ))) := by
              apply Real.rpow_le_rpow_of_exponent_le hb1R.le
              have hk0R : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have h1 : (k : ℝ) / 4 ≤ (m₀ : ℝ) := by linarith only [hm₀_ge, hk0R]
              have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 20 * (s : ℝ))
              have h3 : (k : ℝ) / 4 / (20 * (s : ℝ)) = (k : ℝ) / (80 * (s : ℝ)) := by ring
              rw [neg_div, neg_div]
              linarith only [h2, h3]
        _ = Real.exp (-2 * α₁ * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hb0R]
              dsimp [α₁]; congr 1; field_simp; ring
        _ ≤ Real.exp (-2 * α * (k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hm := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg (α := ℝ) k)
              linarith only [hm]
    have hwin_bound : ∀ X : ℕ, X_base ≤ X → X ≤ b ^ k →
        (((b ^ m₀ : ℕ) : ℝ) / 4) ≤ (X : ℝ) →
        (((E.filter (fun m => m ∈ GoldbachCenterWindows.centralWindow X)).card : ℝ)) ≤
          (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      intro X hXb hXbk hXm₀
      have hX1 : 1 ≤ X := (le_max_left _ _).trans hXb
      have hXX₁ : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXb
      obtain ⟨hModesX, hMajX, hSupX, hL2X⟩ := hX₁ X hXX₁
      let W_E := E.filter (fun m => m ∈ GoldbachCenterWindows.centralWindow X)
      let W_out := W_E.filter (fun m =>
        (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
          GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ))
      let W_in := S.filter (fun m =>
        (X : ℝ) ^ (81 / 400 : ℝ) <
          (GoldbachSignedPairs.classModulus (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
            GoldbachSignedPairs.globalLevel H m : ℝ))
      have hW_sub : W_E ⊆ W_out ∪ W_in := by
        intro m hm
        obtain ⟨hmE, _⟩ := Finset.mem_filter.mp hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hmE).1
        by_cases hle : (GoldbachSignedPairs.classModulus
            (@GoldbachSignedPairs.cappedGlobalModes C_cut X L)
            GoldbachSignedPairs.globalLevel H m : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmS, lt_of_not_ge hle⟩)
      have hW_card : (W_E.card : ℝ) ≤ (W_out.card : ℝ) + (W_in.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hW_sub).trans (Finset.card_union_le _ _)
      have hW_out_le : (W_out.card : ℝ) ≤
          (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
        have hsubS : W_out ⊆ weightSlice b k j := fun m hm =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
        have hfl : ∀ m ∈ W_out, noGoldbachPair m ∧
            c_maj * (X : ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C_cut X m).re := by
          intro m hm
          obtain ⟨hmWE, hle⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmE, hmC⟩ := Finset.mem_filter.mp hmWE
          obtain ⟨_, hev, hno⟩ := Finset.mem_filter.mp hmE
          exact ⟨hno, hMajX m hmC hev hle⟩
        have hm_card := minor_slice_window_card_le C_cut hb hs2 hs_decay hk4 hlo hhi hX1 hXbk hc_maj
          hSupX hL2X W_out hsubS hfl
        have hX_pow : (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) ≤ 4 * Real.exp (-2 * α * (k : ℝ)) := by
          have hm₀_pos : 0 < ((b ^ m₀ : ℕ) : ℝ) / 4 := by
            have hb_pos : 0 < b ^ m₀ := pow_pos (by omega) m₀
            positivity
          have h1 : (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) ≤
              (((b ^ m₀ : ℕ) : ℝ) / 4) ^ (-(1 / (20 * (s : ℝ)))) :=
            Real.rpow_le_rpow_of_nonpos hm₀_pos hXm₀ (neg_nonpos.mpr (by positivity))
          have h2 : (((b ^ m₀ : ℕ) : ℝ) / 4) ^ (-(1 / (20 * (s : ℝ)))) =
              (4 : ℝ) ^ (1 / (20 * (s : ℝ))) * (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) := by
            have hb_pos : (0 : ℝ) < (b ^ m₀ : ℕ) := by exact_mod_cast pow_pos (by omega) m₀
            rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
          have h4_le : (4 : ℝ) ^ (1 / (20 * (s : ℝ))) ≤ 4 := by
            have hexp_le : 1 / (20 * (s : ℝ)) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith only [hs1R])
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          calc
            (X : ℝ) ^ (-(1 / (20 * (s : ℝ))))
              ≤ (4 : ℝ) ^ (1 / (20 * (s : ℝ))) * (((b ^ m₀ : ℕ) : ℝ)) ^ (-(1 / (20 * (s : ℝ)))) :=
                h1.trans_eq h2
            _ ≤ 4 * Real.exp (-2 * α * (k : ℝ)) :=
                mul_le_mul h4_le hb_exp (by positivity) (by norm_num)
        have hk1_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith only [hk1_ge1]
        calc
          (W_out.card : ℝ)
            ≤ (((k + 1 : ℕ) : ℝ) / c_maj) * (S.card : ℝ) * (X : ℝ) ^ (-(1 / (20 * (s : ℝ)))) := hm_card
          _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 / c_maj) * (S.card : ℝ) * (4 * Real.exp (-2 * α * (k : ℝ))) := by
              refine mul_le_mul ?_ hX_pow (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hk1_sq hc_maj.le) (Nat.cast_nonneg _)
          _ = (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
      have hW_in_le : (W_in.card : ℝ) ≤
          (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
        have hScaleX : (H : ℝ) * ((b ^ (k / 12) : ℕ) : ℝ) ≤ (X : ℝ) ^ (81 / 400 : ℝ) :=
          hH_scale.trans (Real.rpow_le_rpow (by positivity) hXm₀ (by norm_num))
        refine (major_exc_slice_card_le C_cut hb hH hk4 hlo hhi hX1 hModesX hScaleX).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h34_exp (by positivity)) (Nat.cast_nonneg _)
      calc
        (W_E.card : ℝ) ≤ (W_out.card : ℝ) + (W_in.card : ℝ) := hW_card
        _ ≤ (4 / c_maj) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
              (2 : ℝ) ^ N_modes * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
            (add_le_add hW_out_le hW_in_le)
        _ = (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hdyadic_m : ∀ m ∈ Finset.Ico m₀ k,
        (((E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)).card : ℝ)) ≤
          3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      intro m hm
      obtain ⟨hmm₀, hmk⟩ := Finset.mem_Ico.mp hm
      let Z : ℕ := b ^ m
      have hZ_ge_bm₀ : b ^ m₀ ≤ Z := Nat.pow_le_pow_right (by omega) hmm₀
      have hZ_ge_M : max 100 (3 * X_base + 1) ≤ Z := hm₀_ge_M.trans hZ_ge_bm₀
      have hZ100 : 100 ≤ Z := (le_max_left _ _).trans hZ_ge_M
      have hZ_le_bk : Z ≤ b ^ k := Nat.pow_le_pow_right (by omega) hmk.le
      have hcov := GoldbachCenterWindows.centralWindows_cover Z hZ100
      let Em := E.filter (fun n => Z ≤ n ∧ n ≤ 2 * Z)
      have hEm_sub : Em ⊆
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3)) ∪
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9)) ∪
          E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27)) := by
        intro n hn
        obtain ⟨hnE, hnlo, hnhi⟩ := Finset.mem_filter.mp hn
        have hc := hcov (Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩)
        rcases Finset.mem_union.mp hc with hc12 | h3
        · rcases Finset.mem_union.mp hc12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnE, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnE, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnE, h3⟩)
      have hEm_card : (Em.card : ℝ) ≤
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3))).card : ℝ) +
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9))).card : ℝ) +
          ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hEm_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hZ3X : 3 * X_base + 1 ≤ Z := (le_max_right _ _).trans hZ_ge_M
      have hbm₀_le_Z : ((b ^ m₀ : ℕ) : ℝ) / 4 ≤ (Z : ℝ) / 4 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hZ_ge_bm₀) (by norm_num)
      have hb1 := hwin_bound (Z / 3) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (Z / 3) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((Z / 3 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      have hb2 := hwin_bound (4 * Z / 9) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (4 * Z / 9) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((4 * Z / 9 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      have hb3 := hwin_bound (16 * Z / 27) (by omega) (by omega)
        (hbm₀_le_Z.trans (by
          have h4 : Z ≤ 4 * (16 * Z / 27) := by omega
          have h4R : (Z : ℝ) ≤ 4 * ((16 * Z / 27 : ℕ) : ℝ) := by exact_mod_cast h4
          linarith only [h4R]))
      calc
        (Em.card : ℝ)
          ≤ ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (Z / 3))).card : ℝ) +
            ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (4 * Z / 9))).card : ℝ) +
            ((E.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (16 * Z / 27))).card : ℝ) := hEm_card
        _ ≤ (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
          (add_le_add (add_le_add hb1 hb2) hb3)
        _ = 3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hE_decomp : E ⊆ weightSlice b m₀ j ∪
        (Finset.Ico m₀ k).biUnion (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)) := by
      intro n hn
      obtain ⟨hnS, _⟩ := Finset.mem_filter.mp hn
      have hu := weightSlice_subset_low_union_dyadic (m₀ := m₀) hb hj1 hnS
      rcases Finset.mem_union.mp hu with hlow | hhigh
      · exact Finset.mem_union_left _ hlow
      · obtain ⟨m, hmI, hnm⟩ := Finset.mem_biUnion.mp hhigh
        obtain ⟨_, hnlo, hnhi⟩ := Finset.mem_filter.mp hnm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m, hmI, Finset.mem_filter.mpr ⟨hn, hnlo, hnhi⟩⟩)
    have hlow_card : ((weightSlice b m₀ j).card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      rw [card_weightSlice hb]
      have hc := choose_sub_le hk4 hlo hhi (Nat.div_le_self k 2) (Nat.zero_le _) (Nat.zero_le _)
      simp only [Nat.sub_zero] at hc
      have hpow_le : (3 / 4 : ℝ) ^ (k / 2) ≤ (3 / 4 : ℝ) ^ (k / 12) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hk1_cub : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
        have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hsq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hk1_ge1]
        nlinarith only [hk1_ge1, hsq]
      have hS_eq : (Nat.choose k j : ℝ) = (S.card : ℝ) := by
        rw [show S = weightSlice b k j from rfl, card_weightSlice hb]
      rw [hS_eq] at hc
      calc
        (Nat.choose m₀ j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k / 2) * (S.card : ℝ) := hc
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul hk1_cub (hpow_le.trans h34_exp) (by positivity) (by positivity)
    have hhigh_card : (((Finset.Ico m₀ k).biUnion
          (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) ≤
        3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
          Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      have hbi : (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) ≤
          ∑ m ∈ Finset.Ico m₀ k,
            (((E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m)).card : ℝ)) := by
        exact_mod_cast Finset.card_biUnion_le
      have hIco_card : (((Finset.Ico m₀ k).card : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (Nat.sub_le k m₀).trans (Nat.le_succ k)
      calc
        (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ)
          ≤ ∑ _m ∈ Finset.Ico m₀ k,
              3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
            hbi.trans (Finset.sum_le_sum hdyadic_m)
        _ = (((Finset.Ico m₀ k).card : ℕ) : ℝ) *
              (3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              (3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hIco_card (by positivity)
        _ = 3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by ring
    have hE_tot : (E.card : ℝ) ≤
        C₁ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
      have hu_card : (E.card : ℝ) ≤ ((weightSlice b m₀ j).card : ℝ) +
          (((Finset.Ico m₀ k).biUnion
            (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hE_decomp).trans (Finset.card_union_le _ _)
      calc
        (E.card : ℝ) ≤ ((weightSlice b m₀ j).card : ℝ) +
            (((Finset.Ico m₀ k).biUnion
              (fun m => E.filter (fun n => b ^ m ≤ n ∧ n ≤ 2 * b ^ m))).card : ℝ) := hu_card
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) +
            3 * (4 / c_maj + (2 : ℝ) ^ N_modes) * ((k + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) :=
          (add_le_add hlow_card hhigh_card)
        _ = C₁ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * α * (k : ℝ)) * (S.card : ℝ) := by
          dsimp [C₁]; ring
    have hexp_split : Real.exp (-2 * α * (k : ℝ)) =
        Real.exp (-α * (k : ℝ)) * Real.exp (-α * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hexp_rpow : Real.exp (-α * (k : ℝ)) * (S.card : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) := by
      have hdel := one_add_slice_rpow_delta_le (j := j) hb hk1 hδ0.le hδα
      have hexp_inv : Real.exp (-α * (k : ℝ)) ≤ (1 + (S.card : ℝ)) ^ (-δ) := by
        rw [neg_mul, Real.exp_neg, Real.rpow_neg h1S_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1S_pos δ) hdel
      have hS_le : (S.card : ℝ) ≤ 1 + (S.card : ℝ) := le_add_of_nonneg_left zero_le_one
      calc
        Real.exp (-α * (k : ℝ)) * (S.card : ℝ)
          ≤ (1 + (S.card : ℝ)) ^ (-δ) * (1 + (S.card : ℝ)) :=
            mul_le_mul hexp_inv hS_le (Nat.cast_nonneg _) (Real.rpow_nonneg h1S_pos.le _)
        _ = (1 + (S.card : ℝ)) ^ (-δ) * (1 + (S.card : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 + (S.card : ℝ)) ^ (1 - δ) := by
            rw [← Real.rpow_add h1S_pos]
            congr 1; ring
    calc
      (E.card : ℝ)
        ≤ C₁ * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-α * (k : ℝ))) *
            (Real.exp (-α * (k : ℝ)) * (S.card : ℝ)) := by
          refine hE_tot.trans_eq ?_
          rw [hexp_split]; ring
      _ ≤ C₁ * 1 * (1 + (S.card : ℝ)) ^ (1 - δ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly_exp hC₁_pos.le) hexp_rpow
            (by positivity) (by positivity)
      _ ≤ C_final * (1 + (S.card : ℝ)) ^ (1 - δ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1S_pos.le _)

theorem digital_sparse_weight_slices_main (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, k ≤ 4 * j → 4 * j ≤ 3 * k →
      (((weightSlice b k j).filter (fun n : ℕ => Even n ∧ noGoldbachPair n)).card : ℝ) ≤
        C * (1 + ((weightSlice b k j).card : ℝ)) ^ (1 - δ) := by
  obtain ⟨s, hs2, hs_decay⟩ := exists_good_moment_exponent hb
  obtain ⟨C_cut, L, H, N_modes, c_maj, _, hH, hc_maj, hCardModes, hMajFloor⟩ :=
    major_floor_outside_classModulus
  have hs1 : 1 ≤ s := by omega
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hCardModes.and (hMajFloor.and
      ((primeSeries_minor_sup_eventually C_cut).and (primeSeries_L2_eventually C_cut hs1))))
  exact parameterized_slice_bound C_cut hb hs2 hs_decay hH hc_maj hX₁

end Conjectures.Goldbach.DigitalSparseWeightSlices_aux

end

theorem Conjectures.Goldbach.DigitalSparseWeightSlices :
    by
      classical
      exact ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, k ≤ 4 * j → 4 * j ≤ 3 * k →
        let S := (Finset.range (b ^ k)).filter (fun n : ℕ =>
          (∀ i < k, (n / b ^ (i)) % b ≤ 1) ∧
          ((Finset.range k).filter (fun i => (n / b ^ (i)) % b = 1)).card = j)
        (((S).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n))).card : ℝ) ≤
          C * (1 + (S.card : ℝ)) ^ (1 - δ) := by
  classical
  intro b hb
  obtain ⟨δ, C, hδ0, hδ1, hC, hmain⟩ :=
    Conjectures.Goldbach.DigitalSparseWeightSlices_aux.digital_sparse_weight_slices_main b hb
  refine ⟨δ, C, hδ0, hδ1, hC, ?_⟩
  intro k j hlo hhi S
  have hS : S = Conjectures.Goldbach.DigitalSparseWeightSlices_aux.weightSlice b k j := by
    refine Finset.filter_congr fun n _ => ?_
    refine and_congr Iff.rfl ?_
    rw [Finset.filter_congr (fun _ _ => Iff.rfl)]
  have hE : S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)) =
      (Conjectures.Goldbach.DigitalSparseWeightSlices_aux.weightSlice b k j).filter
        (fun n : ℕ => Even n ∧ Conjectures.Goldbach.DigitalSparseWeightSlices_aux.noGoldbachPair n) := by
    rw [hS]
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [hE, hS]
  exact hmain k j hlo hhi

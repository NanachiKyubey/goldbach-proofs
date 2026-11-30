import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Conjectures.Cuts.DigitBlockCount

private abbrev digit (b n i : ℕ) := n / b ^ i % b

private def good (b : ℕ) (D : Finset ℕ) (edge : ℕ → Prop) (k n : ℕ) : Prop :=
  n < b^k ∧ (∀ i < k, digit b n i ∈ D) ∧
    ∀ i, i+1 < k → edge i → digit b n i ≠ digit b n (i+1)

private noncomputable def words (b : ℕ) (D : Finset ℕ) (edge : ℕ → Prop) (k : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (b^k)).filter (good b D edge k)

private lemma mem_words {b D e k n} : n ∈ words b D e k ↔ good b D e k n := by
  classical
  simp only [words, Finset.mem_filter, Finset.mem_range, and_iff_right_of_imp
    (show good b D e k n → n < b^k from fun h => h.1)]

-- The top-digit decomposition also underlies the adjacent-distinct count in
-- Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68.
private lemma low_digit {b : ℕ} (hb : 0 < b) {k i : ℕ} (hi : i < k) (s d : ℕ) :
    digit b (s + b^k*d) i = digit b s i := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
  subst k
  simp only [digit, pow_add, pow_succ, mul_assoc, Nat.add_mul_div_left s _ (pow_pos hb i),
    Nat.add_mul_mod_self_left]

private lemma top_digit {b k s d : ℕ} (hb : 0 < b) (hs : s < b^k) (hd : d < b) :
    digit b (s + b^k*d) k = d := by
  simp [digit, Nat.add_mul_div_left _ _ (pow_pos hb k), Nat.div_eq_of_lt hs,
    Nat.mod_eq_of_lt hd]

private noncomputable def choices (b : ℕ) (D : Finset ℕ) (e : ℕ → Prop) (k s : ℕ) :
    Finset ℕ := by
  classical
  exact if 0 < k ∧ e (k-1) then D.erase (digit b s (k-1)) else D

private lemma mem_choices {b D e k s d} : d ∈ choices b D e k s ↔
    d ∈ D ∧ (0 < k → e (k-1) → digit b s (k-1) ≠ d) := by
  classical
  unfold choices
  split <;> simp_all [Finset.mem_erase, ne_comm, and_comm]

private lemma extend {b k s d : ℕ} {D : Finset ℕ} {e : ℕ → Prop}
    (hb : 0 < b) (hs : s < b^k) (hd : d < b) :
    good b D e (k+1) (s + b^k*d) ↔ good b D e k s ∧ d ∈ choices b D e k s := by
  have htop := top_digit hb hs hd
  have hlow := fun i (hi : i < k) => low_digit hb hi s d
  rw [mem_choices]
  constructor
  · rintro ⟨_, hmem, hadj⟩
    refine ⟨⟨hs, fun i hi => (hlow i hi) ▸ hmem i (by omega), ?_⟩,
      htop ▸ hmem k (by omega), ?_⟩
    · intro i hi he
      simpa only [hlow i (by omega), hlow (i+1) hi] using hadj i (by omega) he
    · intro hk he
      have hpos : k-1+1 = k := by omega
      simpa only [hpos, htop, hlow (k-1) (by omega)] using hadj (k-1) (by omega) he
  · rintro ⟨⟨_, hmem, hadj⟩, hdD, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      calc
        s + b^k*d < b^k + b^k*d := Nat.add_lt_add_right hs _
        _ = b^k*(d+1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hd
    · intro i hi
      obtain hi' | rfl := Nat.lt_or_eq_of_le (show i ≤ k by omega)
      · rw [hlow i hi']; exact hmem i hi'
      · rwa [htop]
    · intro i hi he
      obtain hi' | hi' := Nat.lt_or_eq_of_le (show i+1 ≤ k by omega)
      · rw [hlow i (by omega), hlow (i+1) hi']; exact hadj i hi' he
      · subst k
        rw [hlow i (by omega), htop]
        exact hbound (by omega) he

private lemma recurrence {b D} (hb : 0 < b) (hD : D ⊆ Finset.range b) (e : ℕ → Prop) (k : ℕ) :
    (words b D e (k+1)).card =
      ∑ s ∈ words b D e k, (choices b D e k s).card := by
  classical
  let F (s : ℕ) := (choices b D e k s).image (fun d => s + b^k*d)
  have hp := pow_pos hb k
  have hmod (s d : ℕ) (hs : s < b^k) : (s + b^k*d) % b^k = s := by
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have hset : words b D e (k+1) = (words b D e k).biUnion F := by
    ext n
    rw [mem_words, Finset.mem_biUnion]
    constructor
    · intro hn
      let s := n % b^k
      let d := n / b^k
      have hs : s < b^k := Nat.mod_lt _ hp
      have hd : d < b := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hn.1)
      have heq : s + b^k*d = n := Nat.mod_add_div _ _
      obtain ⟨hgood, hc⟩ := (extend (D:=D) (e:=e) hb hs hd).mp (heq.symm ▸ hn)
      exact ⟨s, mem_words.mpr hgood, Finset.mem_image.mpr ⟨d,hc,heq⟩⟩
    · rintro ⟨s, hs, hn⟩
      obtain ⟨d,hc,rfl⟩ := Finset.mem_image.mp hn
      have hs' := mem_words.mp hs
      exact (extend hb hs'.1 (Finset.mem_range.mp (hD (mem_choices.mp hc).1))).mpr ⟨hs',hc⟩
  rw [hset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro s _
    exact Finset.card_image_of_injective _ (fun d f h => by
      change s + b^k*d = s + b^k*f at h
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h))
  · intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hn
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hm
    apply hne
    rw [← hmod s d (mem_words.mp hs).1, ← hmod t f (mem_words.mp ht).1, hd, hf]


private lemma zero_words (b : ℕ) (D : Finset ℕ) (e : ℕ → Prop) :
    words b D e 0 = {0} := by
  ext n
  simp [mem_words, good]

private lemma card_one {b D} (hb : 0 < b) (hD : D ⊆ Finset.range b) (e : ℕ → Prop) :
    (words b D e 1).card = D.card := by
  classical
  rw [show 1 = 0+1 from rfl, recurrence hb hD, zero_words]
  simp [choices]

private lemma step {b D} (hb : 0 < b) (hD : D ⊆ Finset.range b) (e : ℕ → Prop)
    (i : ℕ) [Decidable (e i)] :
    (words b D e (i+1+1)).card =
      (words b D e (i+1)).card * (if e i then D.card-1 else D.card) := by
  classical
  rw [recurrence hb hD]
  calc
    _ = ∑ _s ∈ words b D e (i+1), (if e i then D.card-1 else D.card) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hmem := (mem_words.mp hs).2.1 i (Nat.lt_succ_self i)
      by_cases he : e i <;> simp [choices, he, Finset.card_erase_of_mem hmem]
    _ = _ := by simp

private lemma compare_counts {b D} (hb : 0 < b) (hD : D ⊆ Finset.range b)
    (hm : 3 ≤ D.card) (r k : ℕ) :
    (words b D (fun i => i/r = (i+1)/r) (k+1)).card ≤
      2^(k/r) * (words b D (fun _ => True) (k+1)).card ∧
    2^k ≤ (words b D (fun _ => True) (k+1)).card := by
  classical
  let e := fun i : ℕ => i/r = (i+1)/r
  change (words b D e (k+1)).card ≤ _ ∧ _
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.zero_div, pow_zero, one_mul, card_one hb hD]
    exact ⟨le_rfl, by omega⟩
  | succ k ih =>
    obtain ⟨ihT, ihS⟩ := ih
    simp only [step hb hD e k, step hb hD (fun _ => True) k, ite_true]
    constructor
    · by_cases hj : k/r = (k+1)/r
      · have he : e k := hj
        simp only [he, ite_true]
        rw [← hj, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ihT
      · have he : ¬e k := hj
        have hle : k/r ≤ (k+1)/r := Nat.div_le_div_right (Nat.le_succ k)
        have hq : 2^(k/r+1) ≤ (2:ℕ)^((k+1)/r) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simp only [he, ite_false]
        calc
          _ ≤ (2^(k/r) * (words b D (fun _ => True) (k+1)).card) * (2*(D.card-1)) :=
            Nat.mul_le_mul ihT (by omega)
          _ = 2^(k/r+1) * ((words b D (fun _ => True) (k+1)).card * (D.card-1)) := by
            rw [pow_succ]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ hq
    · rw [pow_succ]
      exact Nat.mul_le_mul ihS (by omega)

end Conjectures.Cuts.DigitBlockCount

open Conjectures.Cuts.DigitBlockCount

theorem Conjectures.Cuts.Task286ab61d1c2926cd9ef0c695 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∀ (x6 : ℕ), (1 : ℕ) ≤ x6 → ∀ (x8 : ℕ) (x9 x10 : Finset ℕ), (∀ (x11 : ℕ), x11 ∈ x9 ↔ x11 < x1 ^ x8 ∧ (∀ x12 < x8, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ (x12 : ℕ), x12 + (1 : ℕ) < x8 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1) → (∀ (x12 : ℕ), x12 ∈ x10 ↔ x12 < x1 ^ x8 ∧ (∀ x13 < x8, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ (x13 : ℕ), x13 + (1 : ℕ) < x8 → x13 / x6 = (x13 + (1 : ℕ)) / x6 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1) → (1 : ℝ) + ↑x10.card ≤ ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) + (1 : ℝ) / ↑x6)) := by
  classical
  intro b hb D hD hm r hr k S T hS hT
  let e := fun i : ℕ => i/r = (i+1)/r
  have hs : S = words b D (fun _ => True) k := by
    ext n
    simp only [hS n, mem_words, good, digit, true_implies]
  have ht : T = words b D e k := by
    ext n
    rw [hT, mem_words]; rfl
  subst S T
  cases k with
  | zero =>
    simp only [zero_words, Finset.card_singleton, Nat.cast_one]
    apply Real.self_le_rpow_of_one_le (by norm_num)
    have : 0 ≤ 1/(r:ℝ) := by positivity
    linarith
  | succ k =>
    let s := (words b D (fun _ => True) (k+1)).card
    let t := (words b D e (k+1)).card
    change 1 + (t:ℝ) ≤ (1 + (s:ℝ)) ^ (1 + 1/(r:ℝ))
    obtain ⟨ht, hs⟩ := compare_counts (by omega : 0 < b) hD hm r k
    have hp : (2:ℕ)^((k/r)*r) ≤ s :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k r)).trans hs
    have hp' : ((2:ℝ)^(k/r))^r ≤ (s:ℝ) := by
      rw [← pow_mul]; exact_mod_cast hp
    have hq : (2:ℝ)^(k/r) ≤ (1+(s:ℝ))^(1/(r:ℝ)) := by
      rw [one_div]
      calc
        _ = (((2:ℝ)^(k/r))^r)^((r:ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega : r ≠ 0)).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hu : (t:ℝ) ≤ (2:ℝ)^(k/r)*(s:ℝ) := by exact_mod_cast ht
    have hone : 1 ≤ (2:ℝ)^(k/r) := one_le_pow₀ (by norm_num)
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc
      _ ≤ (1+(s:ℝ))*(2:ℝ)^(k/r) := by linarith only [hu, hone]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

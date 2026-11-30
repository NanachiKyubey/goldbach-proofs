import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge

namespace LinnikTwelveMidRange

open Finset Real Complex MeasureTheory Set Filter GoldbachShortInterval
open scoped Topology Interval

-- Part 1: Dirichlet GRH implies Mathlib's RiemannHypothesis

private lemma rh_of_grh
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) :
    RiemannHypothesis := by
  have h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have h1 := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h1
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg Complex.re h0
    rw [Complex.neg_re, Complex.natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hwn
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (Real.pi : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

-- Part 2: Binary weight, exact 12-power-of-two splitting, and bad-set cardinality

private def binWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binWeight ((n + 1) / 2)

private lemma binWeight_zero : binWeight 0 = 0 := by simp [binWeight]

private lemma binWeight_one : binWeight 1 = 1 := by simp [binWeight]

private lemma binWeight_two_mul (q : ℕ) : binWeight (2 * q) = binWeight q := by
  cases q with
  | zero => simp
  | succ q =>
    have hpos : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [hpos, binWeight]
    have hmod : (2 * q + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hmod, hdiv, zero_add]

private lemma binWeight_two_mul_add_one (q : ℕ) : binWeight (2 * q + 1) = binWeight q + 1 := by
  rw [binWeight]
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  rw [hmod, hdiv, Nat.add_comm]

private lemma binWeight_le_of_lt_pow : ∀ d m : ℕ, m < 2 ^ d → binWeight m ≤ d
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    rw [binWeight_zero]
  | d + 1, m, hm => by
    have hdiv : m / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have ih := binWeight_le_of_lt_pow d (m / 2) hdiv
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [binWeight_two_mul]
      have hq : q = (2 * q) / 2 := by omega
      rw [← hq] at ih
      omega
    · rw [binWeight_two_mul_add_one]
      have hq : q = (2 * q + 1) / 2 := by omega
      rw [← hq] at ih
      omega

private lemma binWeight_pow_add : ∀ d r : ℕ, r < 2 ^ d → binWeight (2 ^ d + r) = binWeight r + 1
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp [binWeight_zero, binWeight_one]
  | d + 1, r, hr => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ d := by omega
      have h1 : 2 ^ (d + 1) + 2 * q = 2 * (2 ^ d + q) := by omega
      rw [h1, binWeight_two_mul, binWeight_two_mul, binWeight_pow_add d q hq]
    · have hq : q < 2 ^ d := by omega
      have h1 : 2 ^ (d + 1) + (2 * q + 1) = 2 * (2 ^ d + q) + 1 := by omega
      rw [h1, binWeight_two_mul_add_one, binWeight_two_mul_add_one, binWeight_pow_add d q hq]

private lemma exists_fin_pow_two_of_binWeight :
    ∀ m : ℕ, ∃ a : Fin (binWeight m) → ℕ, m = ∑ i, 2 ^ (a i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [binWeight_zero]
      exact ⟨Fin.elim0, by simp⟩
    · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have hq : q < 2 * q := by omega
        obtain ⟨a, ha⟩ := ih q hq
        rw [binWeight_two_mul]
        refine ⟨fun i => a i + 1, ?_⟩
        calc 2 * q = 2 * ∑ i, 2 ^ (a i) := by rw [← ha]
          _ = ∑ i, 2 * 2 ^ (a i) := Finset.mul_sum _ _ _
          _ = ∑ i, 2 ^ (a i + 1) := by
              refine Finset.sum_congr rfl fun i _ => by rw [Nat.pow_succ, mul_comm]
      · have hq : q < 2 * q + 1 := by omega
        obtain ⟨a, ha⟩ := ih q hq
        rw [binWeight_two_mul_add_one]
        refine ⟨Fin.lastCases 0 (fun i => a i + 1), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, pow_zero]
        have hsum : ∑ i : Fin (binWeight q), 2 ^ (a i + 1) = 2 * q := by
          calc ∑ i : Fin (binWeight q), 2 ^ (a i + 1)
              = ∑ i : Fin (binWeight q), 2 * 2 ^ (a i) :=
                Finset.sum_congr rfl fun i _ => by rw [Nat.pow_succ, mul_comm]
            _ = 2 * ∑ i, 2 ^ (a i) := (Finset.mul_sum _ _ _).symm
            _ = 2 * q := by rw [← ha]
        omega

private lemma pad_pow_two_step {m k : ℕ} (hkm : k < m)
    (a : Fin k → ℕ) (ha : m = ∑ i, 2 ^ (a i)) :
    ∃ b : Fin (k + 1) → ℕ, m = ∑ i, 2 ^ (b i) := by
  classical
  have hex : ∃ j : Fin k, 1 ≤ a j := by
    by_contra hall
    have hall0 : ∀ i : Fin k, a i = 0 := fun i => by
      have hni : ¬ (1 ≤ a i) := fun h => hall ⟨i, h⟩
      omega
    have hsum : ∑ i : Fin k, 2 ^ (a i) = k := by simp [hall0]
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨u, hu⟩ : ∃ u, a j = u + 1 := ⟨a j - 1, by omega⟩
  let b : Fin (k + 1) → ℕ := Fin.lastCases u (fun i => if i = j then u else a i)
  refine ⟨b, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
  have h1 : (∑ i : Fin k, 2 ^ (if i = j then u else a i)) + 2 ^ u = ∑ i : Fin k, 2 ^ (a i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i : Fin k => 2 ^ (a i)) (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have herase : ∑ i ∈ Finset.univ.erase j, 2 ^ (if i = j then u else a i) =
        ∑ i ∈ Finset.univ.erase j, 2 ^ (a i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij]
    rw [herase, hu, Nat.pow_succ]
    omega
  omega

private lemma pad_pow_two_many {m : ℕ} :
    ∀ t k : ℕ, k + t ≤ m → (∃ a : Fin k → ℕ, m = ∑ i, 2 ^ (a i)) →
      ∃ b : Fin (k + t) → ℕ, m = ∑ i, 2 ^ (b i)
  | 0, k, _, h => h
  | t + 1, k, hle, h => by
    have hle1 : k + t ≤ m := by omega
    obtain ⟨a, ha⟩ := pad_pow_two_many t k hle1 h
    have hlt : k + t < m := by omega
    exact pad_pow_two_step hlt a ha

private lemma exists_twelve_pow_two {m : ℕ} (hm : 12 ≤ m) (hw : binWeight m ≤ 12) :
    ∃ a : Fin 12 → ℕ, m = ∑ i, 2 ^ (a i) := by
  obtain ⟨a, ha⟩ := exists_fin_pow_two_of_binWeight m
  have hpad := pad_pow_two_many (12 - binWeight m) (binWeight m) (by omega) ⟨a, ha⟩
  have heq : binWeight m + (12 - binWeight m) = 12 := by omega
  rwa [heq] at hpad

private lemma card_range_pow_binWeight_eq :
    ∀ d k : ℕ, ((Finset.range (2 ^ d)).filter (fun m => binWeight m = k)).card = d.choose k
  | 0, k => by
    cases k with
    | zero =>
      have hset : (Finset.range (2 ^ 0)).filter (fun m => binWeight m = 0) = {0} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, pow_zero]
        constructor
        · intro h; omega
        · rintro rfl; exact ⟨by omega, binWeight_zero⟩
      rw [hset]
      simp
    | succ k => simp [binWeight_zero]
  | d + 1, k => by
    let S := (Finset.range (2 ^ (d + 1))).filter (fun m => binWeight m = k)
    let E := (Finset.range (2 ^ d)).filter (fun q => binWeight q = k)
    let O := if k = 0 then ∅ else (Finset.range (2 ^ d)).filter (fun q => binWeight q = k - 1)
    let fE : ℕ → ℕ := fun q => 2 * q
    let fO : ℕ → ℕ := fun q => 2 * q + 1
    have hE_inj : Function.Injective fE := fun a b h => by dsimp [fE] at h; omega
    have hO_inj : Function.Injective fO := fun a b h => by dsimp [fO] at h; omega
    have hdisj : Disjoint (E.image fE) (O.image fO) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
      dsimp [fE, fO] at hb
      omega
    have hunion : S = E.image fE ∪ O.image fO := by
      ext x
      simp only [S, E, O, fE, fO, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      constructor
      · rintro ⟨hxlt, hxw⟩
        rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
        · left
          refine ⟨q, ⟨by omega, ?_⟩, rfl⟩
          rwa [binWeight_two_mul] at hxw
        · right
          rw [binWeight_two_mul_add_one] at hxw
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
          exact ⟨q, ⟨by omega, by omega⟩, rfl⟩
      · rintro (⟨q, ⟨hqlt, hqw⟩, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨by omega, by rw [binWeight_two_mul]; exact hqw⟩
        · by_cases hk0 : k = 0
          · simp [hk0] at hq
          · simp only [hk0, ↓reduceIte, Finset.mem_filter, Finset.mem_range] at hq
            exact ⟨by omega, by rw [binWeight_two_mul_add_one]; omega⟩
    have hcard : S.card = E.card + O.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hE_inj, Finset.card_image_of_injective _ hO_inj]
    rw [hcard]
    have hEcard : E.card = d.choose k := card_range_pow_binWeight_eq d k
    cases k with
    | zero =>
      simp [O, hEcard]
    | succ k =>
      have hOcard : O.card = d.choose k := by
        simpa [O] using card_range_pow_binWeight_eq d k
      rw [hEcard, hOcard, Nat.choose_succ_succ, add_comm]

private def badSet : Finset ℕ :=
  (Finset.range 49152).filter (fun m => 13 ≤ binWeight m)

private lemma badSet_card_le : badSet.card ≤ 227 := by
  let A := (Finset.range (2 ^ 15)).filter (fun m => 13 ≤ binWeight m)
  let B := (Finset.range (2 ^ 14)).filter (fun r => 12 ≤ binWeight r)
  have hsub : badSet ⊆ A ∪ B.image (fun r => 2 ^ 15 + r) := by
    intro m hm
    simp only [badSet, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at hm ⊢
    by_cases h : m < 2 ^ 15
    · exact Or.inl ⟨h, hm.2⟩
    · right
      refine ⟨m - 2 ^ 15, ⟨by omega, ?_⟩, by omega⟩
      have hlt : m - 2 ^ 15 < 2 ^ 15 := by omega
      have hw := binWeight_pow_add 15 (m - 2 ^ 15) hlt
      have heq : 2 ^ 15 + (m - 2 ^ 15) = m := by omega
      rw [heq] at hw
      omega
  have hA : A.card ≤ 121 := by
    let A13 := (Finset.range (2 ^ 15)).filter (fun m => binWeight m = 13)
    let A14 := (Finset.range (2 ^ 15)).filter (fun m => binWeight m = 14)
    let A15 := (Finset.range (2 ^ 15)).filter (fun m => binWeight m = 15)
    have hsubA : A ⊆ A13 ∪ (A14 ∪ A15) := by
      intro m hm
      simp only [A, A13, A14, A15, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hm ⊢
      have hle := binWeight_le_of_lt_pow 15 m hm.1
      have : binWeight m = 13 ∨ binWeight m = 14 ∨ binWeight m = 15 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hm.1, h⟩
      · exact Or.inr (Or.inl ⟨hm.1, h⟩)
      · exact Or.inr (Or.inr ⟨hm.1, h⟩)
    calc A.card ≤ (A13 ∪ (A14 ∪ A15)).card := Finset.card_le_card hsubA
      _ ≤ A13.card + (A14 ∪ A15).card := Finset.card_union_le _ _
      _ ≤ A13.card + (A14.card + A15.card) := by gcongr; exact Finset.card_union_le _ _
      _ = Nat.choose 15 13 + (Nat.choose 15 14 + Nat.choose 15 15) := by
          rw [card_range_pow_binWeight_eq 15 13, card_range_pow_binWeight_eq 15 14,
              card_range_pow_binWeight_eq 15 15]
      _ = 121 := by decide
  have hB : B.card ≤ 106 := by
    let B12 := (Finset.range (2 ^ 14)).filter (fun r => binWeight r = 12)
    let B13 := (Finset.range (2 ^ 14)).filter (fun r => binWeight r = 13)
    let B14 := (Finset.range (2 ^ 14)).filter (fun r => binWeight r = 14)
    have hsubB : B ⊆ B12 ∪ (B13 ∪ B14) := by
      intro r hr
      simp only [B, B12, B13, B14, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hle := binWeight_le_of_lt_pow 14 r hr.1
      have : binWeight r = 12 ∨ binWeight r = 13 ∨ binWeight r = 14 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hr.1, h⟩
      · exact Or.inr (Or.inl ⟨hr.1, h⟩)
      · exact Or.inr (Or.inr ⟨hr.1, h⟩)
    calc B.card ≤ (B12 ∪ (B13 ∪ B14)).card := Finset.card_le_card hsubB
      _ ≤ B12.card + (B13 ∪ B14).card := Finset.card_union_le _ _
      _ ≤ B12.card + (B13.card + B14.card) := by gcongr; exact Finset.card_union_le _ _
      _ = Nat.choose 14 12 + (Nat.choose 14 13 + Nat.choose 14 14) := by
          rw [card_range_pow_binWeight_eq 14 12, card_range_pow_binWeight_eq 14 13,
              card_range_pow_binWeight_eq 14 14]
      _ = 106 := by decide
  calc badSet.card ≤ (A ∪ B.image (fun r => 2 ^ 15 + r)).card := Finset.card_le_card hsub
    _ ≤ A.card + (B.image (fun r => 2 ^ 15 + r)).card := Finset.card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add_left Finset.card_image_le A.card
    _ ≤ 121 + 106 := Nat.add_le_add hA hB
    _ = 227 := by norm_num

-- Part 3: Integer sumset lower bound, Kweight, and weighted reflected lower bound

private lemma sumset_card_lower {A B C : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : A.card + B.card ≤ C.card + 1 := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  have ha₀ : a₀ ∈ A := Finset.min'_mem A hA
  have hb₁ : b₁ ∈ B := Finset.max'_mem B hB
  let f₁ : ℕ → ℕ := fun b => a₀ + b
  let f₂ : ℕ → ℕ := fun a => a + b₁
  let S₁ := B.image f₁
  let S₂ := (A.erase a₀).image f₂
  have hS₁ : S₁ ⊆ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact hsum a₀ ha₀ b hb
  have hS₂ : S₂ ⊆ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hsum a (Finset.mem_of_mem_erase ha) b₁ hb₁
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, hab⟩
    dsimp [f₁, f₂] at hab
    have hle_b : b ≤ b₁ := Finset.le_max' B b hb
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hle_a : a₀ ≤ a := Finset.min'_le A a (Finset.mem_of_mem_erase ha)
    omega
  have h1 : S₁.card = B.card :=
    Finset.card_image_of_injective B (fun x y h => by dsimp [f₁] at h; omega)
  have h2 : S₂.card = A.card - 1 := by
    rw [Finset.card_image_of_injective (A.erase a₀) (fun x y h => by dsimp [f₂] at h; omega),
        Finset.card_erase_of_mem ha₀]
  have hle : (S₁ ∪ S₂).card ≤ C.card := Finset.card_le_card (Finset.union_subset hS₁ hS₂)
  rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hle
  have hApos : 1 ≤ A.card := Finset.Nonempty.card_pos hA
  omega

private lemma log_ten_pow_30_le : Real.log ((10 : ℝ) ^ 30) ≤ 70 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  have h : (2.7 : ℝ) ^ 70 ≤ (Real.exp 1) ^ 70 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 70
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

private noncomputable def Kweight (x y : ℝ) : ℝ :=
  min (4 / x ^ 2) (x ^ 2 / (4 * y ^ 4))

private lemma Kweight_nonneg {x y : ℝ} : 0 ≤ Kweight x y := by
  unfold Kweight
  exact le_min (by positivity) (by positivity)

private lemma Kweight_le_left {x y : ℝ} : Kweight x y ≤ 4 / x ^ 2 :=
  min_le_left _ _

private lemma Kweight_measurable (x : ℝ) : Measurable (Kweight x) := by
  unfold Kweight
  exact measurable_const.min (measurable_const.div (measurable_const.mul (measurable_id.pow_const 4)))

private lemma Kweight_eq_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x / 2) :
    Kweight x y = 4 / x ^ 2 := by
  unfold Kweight
  apply min_eq_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (2 * y) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  nlinarith

private lemma Kweight_eq_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x / 2 ≤ y) :
    Kweight x y = x ^ 2 / (4 * y ^ 4) := by
  unfold Kweight
  apply min_eq_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : x ^ 4 ≤ (2 * y) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  nlinarith

private lemma Kweight_continuousOn {x : ℝ} (hx : 0 < x) :
    ContinuousOn (Kweight x) (Set.Icc (x / 100) x) := by
  unfold Kweight
  refine ContinuousOn.inf continuousOn_const ?_
  refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_pow 4)) ?_
  intro y hy
  have hypos : 0 < y := by linarith [hy.1]
  exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 4 hypos.ne')

private lemma integral_Kweight_le {x : ℝ} (hx : 0 < x) :
    (∫ y in (x / 100)..x, Kweight x y) ≤ 8 / (3 * x) := by
  have h1 : IntervalIntegrable (Kweight x) volume (x / 100) (x / 2) :=
    ((Kweight_continuousOn hx).mono (by
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have h2 : IntervalIntegrable (Kweight x) volume (x / 2) x :=
    ((Kweight_continuousOn hx).mono (by
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft : (∫ y in (x / 100)..(x / 2), Kweight x y) ≤ 2 / x := by
    have hcongr : ∫ y in (x / 100)..(x / 2), Kweight x y = ∫ _ in (x / 100)..(x / 2), (4 / x ^ 2) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact Kweight_eq_left hx (by linarith [hy.1]) hy.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have : (x / 2 - x / 100) * (4 / x ^ 2) = 49 / (25 * x) := by field_simp; ring
    rw [this]
    have hinv : 0 < 1 / x := by positivity
    nlinarith [show 49 / (25 * x) = (49 / 25 : ℝ) * (1 / x) by ring,
               show 2 / x = 2 * (1 / x) by ring]
  have hright : (∫ y in (x / 2)..x, Kweight x y) ≤ 2 / (3 * x) := by
    have hcongr : ∫ y in (x / 2)..x, Kweight x y = ∫ y in (x / 2)..x, (x ^ 2 / 4) * y ^ (-4 : ℤ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [Kweight_eq_right hx (by linarith [hy.1]) hy.1,
          show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have h0 : (0 : ℝ) ∉ Set.uIcc (x / 2) x := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h
      linarith [h.1]
    have hint := integral_zpow (n := -4) (a := x / 2) (b := x) (Or.inr ⟨by norm_num, h0⟩)
    rw [hint]
    have hval : (x ^ 2 / 4) * ((x ^ (-4 + 1 : ℤ) - (x / 2) ^ (-4 + 1 : ℤ)) / ((-4 : ℤ) + 1)) =
        7 / (12 * x) := by
      have hxne : x ≠ 0 := hx.ne'
      have hx2ne : x / 2 ≠ 0 := by positivity
      rw [show (-4 + 1 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      norm_num
      field_simp [hxne, hx2ne]
      ring
    rw [hval]
    have hinv : 0 < 1 / x := by positivity
    nlinarith [show 7 / (12 * x) = (7 / 12 : ℝ) * (1 / x) by ring,
               show 2 / (3 * x) = (2 / 3 : ℝ) * (1 / x) by ring]
  have hsum : 2 / x + 2 / (3 * x) = 8 / (3 * x) := by field_simp; ring
  linarith

private lemma psi_sub_eq_sum_primes {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hprime : ∀ n : ℕ, IsPrimePow n → a < (n : ℝ) → (n : ℝ) ≤ b → n.Prime) :
    Chebyshev.psi b - Chebyshev.psi a =
      ∑ p ∈ (Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  have hle : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hunion : Finset.Icc 0 ⌊b⌋₊ = Finset.Icc 0 ⌊a⌋₊ ∪ Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 0 ⌊a⌋₊) (Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have hlt : a < (n : ℝ) := by
    have h1 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    have h2 : (⌊a⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn'.1
    linarith
  have hub : (n : ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).1 hn'.2
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ↓reduceIte]
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpp => hp (hprime n hpp hlt hub)

private lemma weighted_cs_case3 {x y δ e1 e2 : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y) (hy2 : y ≤ x / 2)
    (hδ : 0 ≤ δ) (hsum : (82320 / 98280 : ℝ) * (δ * x) ≤ -(e1 + e2)) :
    (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤
      (4 / x ^ 2) * e1 ^ 2 + (x ^ 2 / (4 * (x - y) ^ 4)) * e2 ^ 2 := by
  have hxy : 0 < x - y := by linarith
  set t := y / x
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ hx]
    linarith
  have hpoly1 : 4 * t * (1 - t) ^ 2 ≤ 16 / 27 := by
    have h4 : 0 ≤ 4 - 3 * t := by linarith
    have hid : 16 / 27 - 4 * t * (1 - t) ^ 2 = (4 / 27) * (1 - 3 * t) ^ 2 * (4 - 3 * t) := by ring
    nlinarith [sq_nonneg (1 - 3 * t)]
  have hpoly2 : t ^ 2 + 16 * t ^ 2 * (1 - t) ^ 4 ≤ 7 / 10 := by
    have hsq1 : (4 * t * (1 - t) ^ 2) ^ 2 ≤ (16 / 27 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpoly1 2
    have hsq2 : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht2 2
    have heq : 16 * t ^ 2 * (1 - t) ^ 4 = (4 * t * (1 - t) ^ 2) ^ 2 := by ring
    nlinarith
  have hcs : (e1 + e2) ^ 2 ≤
      ((4 / x ^ 2) * e1 ^ 2 + (x ^ 2 / (4 * (x - y) ^ 4)) * e2 ^ 2) *
        (x ^ 2 / 4 + 4 * (x - y) ^ 4 / x ^ 2) := by
    have hid : ((4 / x ^ 2) * e1 ^ 2 + (x ^ 2 / (4 * (x - y) ^ 4)) * e2 ^ 2) *
        (x ^ 2 / 4 + 4 * (x - y) ^ 4 / x ^ 2) - (e1 + e2) ^ 2 =
        (4 * (x - y) ^ 2 / x ^ 2 * e1 - x ^ 2 / (4 * (x - y) ^ 2) * e2) ^ 2 := by
      field_simp [hx.ne', hxy.ne']
      ring
    nlinarith [sq_nonneg (4 * (x - y) ^ 2 / x ^ 2 * e1 - x ^ 2 / (4 * (x - y) ^ 2) * e2)]
  have hprod : (4 / x ^ 2) * δ ^ 2 * y ^ 2 * (x ^ 2 / 4 + 4 * (x - y) ^ 4 / x ^ 2) ≤
      (e1 + e2) ^ 2 := by
    have hrew : (4 / x ^ 2) * δ ^ 2 * y ^ 2 * (x ^ 2 / 4 + 4 * (x - y) ^ 4 / x ^ 2) =
        (δ * x) ^ 2 * (t ^ 2 + 16 * t ^ 2 * (1 - t) ^ 4) := by
      dsimp [t]
      field_simp [hx.ne']
      ring
    rw [hrew]
    have hsq_sum : ((82320 / 98280 : ℝ) * (δ * x)) ^ 2 ≤ (-(e1 + e2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have hcoeff : (7 / 10 : ℝ) ≤ (82320 / 98280 : ℝ) ^ 2 := by norm_num
    have hle1 : (δ * x) ^ 2 * (t ^ 2 + 16 * t ^ 2 * (1 - t) ^ 4) ≤ (δ * x) ^ 2 * (7 / 10) :=
      mul_le_mul_of_nonneg_left hpoly2 (sq_nonneg _)
    nlinarith [sq_nonneg (δ * x)]
  have hpos : 0 < x ^ 2 / 4 + 4 * (x - y) ^ 4 / x ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hprod.trans hcs) hpos

private lemma reflected_weighted_psi_lower_off_cover {N : ℕ}
    (hNlo : ((2 : ℕ) ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hNhi : N ≤ 10 ^ 30) (hNeven : Even N)
    (hno : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ,
      N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) :
    let x : ℝ := ((N - 98304 : ℕ) : ℝ)
    let δ : ℝ := (98280 : ℝ) / x
    let e : ℝ → ℝ := fun y => Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
    ∀ y ∈ Set.Icc (x / 100) (x / 2),
      y ∉ primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ →
      (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤
        Kweight x y * (e y) ^ 2 + Kweight x (x - y) * (e (x - y)) ^ 2 := by
  intro x δ e y hy hgood
  have hNbig : 98304 + 1100000000000000000 < N := by omega
  have hxpos : 0 < x := by
    dsimp [x]
    exact_mod_cast (show 0 < N - 98304 by omega)
  have hx100 : 2 < x / 100 := by
    have : (1000000 : ℝ) < x := by
      dsimp [x]
      exact_mod_cast (show 1000000 < N - 98304 by omega)
    linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδx : δ * x = 98280 := div_mul_cancel₀ _ hxpos.ne'
  have hy0 : 0 < y := by linarith [hy.1]
  have hxy : y ≤ x - y := by linarith [hy.2]
  have hxypos : 0 < x - y := by linarith
  have hKl : Kweight x y = 4 / x ^ 2 := Kweight_eq_left hxpos hy0 hy.2
  have hKr : Kweight x (x - y) = x ^ 2 / (4 * (x - y) ^ 4) :=
    Kweight_eq_right hxpos hxypos (by linarith [hy.2])
  have extract : ∀ {t : ℝ}, (t = y ∨ t = x - y) → ∀ n : ℕ,
      IsPrimePow n → t < (n : ℝ) → (n : ℝ) ≤ (1 + δ) * t → n.Prime := by
    intro t ht n hpp hl hu
    by_contra hn
    have htx : t ≤ x := by rcases ht with rfl | rfl <;> linarith
    have hbound := hu.trans (mul_le_mul_of_nonneg_left htx (by linarith))
    have hmem := (mem_properPrimePowersLE (mul_nonneg (by linarith) hxpos.le)).2 ⟨hbound, hpp, hn⟩
    have hbase : (n : ℝ) / (1 + δ) ≤ t := (div_le_iff₀ (by linarith)).2 (by rwa [mul_comm])
    apply hgood
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    rcases ht with rfl | rfl
    · exact Or.inl ⟨hbase, hl.le⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  let P₁ := (Finset.Icc (⌊y⌋₊ + 1) ⌊(1 + δ) * y⌋₊).filter Nat.Prime
  let P₂ := (Finset.Icc (⌊x - y⌋₊ + 1) ⌊(1 + δ) * (x - y)⌋₊).filter Nat.Prime
  have hpsi1 : Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y = ∑ p ∈ P₁, Real.log (p : ℝ) :=
    psi_sub_eq_sum_primes hy0.le (by nlinarith) (extract (Or.inl rfl))
  have hpsi2 : Chebyshev.psi ((1 + δ) * (x - y)) - Chebyshev.psi (x - y) =
      ∑ q ∈ P₂, Real.log (q : ℝ) :=
    psi_sub_eq_sum_primes hxypos.le (by nlinarith) (extract (Or.inr rfl))
  rw [hKl, hKr]
  by_cases h1 : P₁ = ∅
  · have he1 : e y = -(δ * y) := by dsimp [e]; rw [hpsi1, h1]; simp
    rw [he1, neg_sq, mul_pow]
    have hnn : 0 ≤ x ^ 2 / (4 * (x - y) ^ 4) * e (x - y) ^ 2 := by positivity
    nlinarith
  · by_cases h2 : P₂ = ∅
    · have he2 : e (x - y) = -(δ * (x - y)) := by dsimp [e]; rw [hpsi2, h2]; simp
      rw [he2, neg_sq, mul_pow]
      have hcmp : (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤
          x ^ 2 / (4 * (x - y) ^ 4) * (δ ^ 2 * (x - y) ^ 2) := by
        have hrew : x ^ 2 / (4 * (x - y) ^ 4) * (δ ^ 2 * (x - y) ^ 2) =
            (x ^ 2 / (4 * (x - y) ^ 2)) * δ ^ 2 := by field_simp [hxypos.ne']
        rw [hrew]
        have hrat : 4 * y ^ 2 / x ^ 2 ≤ x ^ 2 / (4 * (x - y) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : 4 * y * (x - y) ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
          have h4sq : (4 * y * (x - y)) ^ 2 ≤ (x ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h4 2
          nlinarith
        nlinarith [sq_nonneg δ, show (4 / x ^ 2) * δ ^ 2 * y ^ 2 = (4 * y ^ 2 / x ^ 2) * δ ^ 2 by ring]
      have hnn : 0 ≤ 4 / x ^ 2 * e y ^ 2 := by positivity
      linarith
    · have hne1 : P₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      have hne2 : P₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
      let C := badSet.image (fun m => N - 2 * m)
      have hsumC : ∀ p ∈ P₁, ∀ q ∈ P₂, p + q ∈ C := by
        intro p hp q hq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have hp_icc := Finset.mem_Icc.mp hp'.1
        have hq_icc := Finset.mem_Icc.mp hq'.1
        have hpy_lo : y < (p : ℝ) := by
          have hlt := Nat.lt_floor_add_one y
          have hle : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_icc.1
          linarith
        have hpy_hi : (p : ℝ) ≤ (1 + δ) * y :=
          (Nat.le_floor_iff (by positivity)).1 hp_icc.2
        have hqy_lo : x - y < (q : ℝ) := by
          have hlt := Nat.lt_floor_add_one (x - y)
          have hle : (⌊x - y⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_icc.1
          linarith
        have hqy_hi : (q : ℝ) ≤ (1 + δ) * (x - y) :=
          (Nat.le_floor_iff (by positivity)).1 hq_icc.2
        have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < (p : ℝ) by linarith [hy.1])
        have hq2 : 2 < q := by exact_mod_cast (show (2 : ℝ) < (q : ℝ) by linarith [hy.1])
        have hp_odd : Odd p := hp'.2.odd_of_ne_two (by omega)
        have hq_odd : Odd q := hq'.2.odd_of_ne_two (by omega)
        have hpq_lo_R : x < ((p + q : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
        have hpq_hi_R : ((p + q : ℕ) : ℝ) ≤ x + 98280 := by
          rw [Nat.cast_add]; nlinarith [hδx]
        have hx_eq : x = ((N - 98304 : ℕ) : ℝ) := rfl
        have hpq_lo : N - 98304 < p + q := by
          rw [hx_eq] at hpq_lo_R
          exact_mod_cast hpq_lo_R
        have hpq_hi : p + q ≤ N - 24 := by
          have hcast : x + 98280 = ((N - 24 : ℕ) : ℝ) := by
            rw [hx_eq]
            have : N - 98304 + 98280 = N - 24 := by omega
            exact_mod_cast this
          rw [hcast] at hpq_hi_R
          exact_mod_cast hpq_hi_R
        have hpq_even : Even (p + q) := hp_odd.add_odd hq_odd
        have hdiff_even : 2 ∣ (N - (p + q)) := by
          rcases hNeven with ⟨k1, hk1⟩
          rcases hpq_even with ⟨k2, hk2⟩
          exact ⟨k1 - k2, by omega⟩
        let m := (N - (p + q)) / 2
        have hm2 : 2 * m = N - (p + q) := by
          rcases hdiff_even with ⟨k, hk⟩
          dsimp [m]; omega
        have hm_lo : 12 ≤ m := by omega
        have hm_hi : m < 49152 := by omega
        have hmw : 13 ≤ binWeight m := by
          by_contra hle12
          have hw12 : binWeight m ≤ 12 := by omega
          obtain ⟨a, ha⟩ := exists_twelve_pow_two hm_lo hw12
          apply hno
          refine ⟨p, q, hp'.2, hq'.2, a, ?_⟩
          have hsum2 : ∑ i : Fin 12, 2 ^ (a i + 1) = 2 * m := by
            calc ∑ i : Fin 12, 2 ^ (a i + 1)
                = ∑ i : Fin 12, 2 * 2 ^ (a i) :=
                  Finset.sum_congr rfl fun i _ => by rw [Nat.pow_succ, mul_comm]
              _ = 2 * ∑ i : Fin 12, 2 ^ (a i) := (Finset.mul_sum _ _ _).symm
              _ = 2 * m := by rw [← ha]
          omega
        refine Finset.mem_image.mpr ⟨m, ?_, by omega⟩
        simp only [badSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨hm_hi, hmw⟩
      have hcardC : C.card ≤ 227 := (Finset.card_image_le).trans badSet_card_le
      have hcardP : P₁.card + P₂.card ≤ 228 := by
        have := sumset_card_lower hne1 hne2 hsumC
        omega
      have hlog_bound : ∀ p : ℕ, (p : ℝ) ≤ (1 + δ) * x → Real.log (p : ℝ) ≤ 70 := by
        intro p hp
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
          have h10 : (1 + δ) * x ≤ (10 : ℝ) ^ 30 := by
            have hN30 : (N : ℝ) ≤ (10 : ℝ) ^ 30 := by exact_mod_cast hNhi
            have hxN : x + 98280 ≤ (N : ℝ) := by
              dsimp [x]
              have : N - 98304 + 98280 ≤ N := by omega
              exact_mod_cast this
            linarith only [hδx, hxN, hN30]
          exact (Real.log_le_log hppos (hp.trans h10)).trans log_ten_pow_30_le
      have hsum1 : ∑ p ∈ P₁, Real.log (p : ℝ) ≤ (P₁.card : ℝ) * 70 := by
        calc ∑ p ∈ P₁, Real.log (p : ℝ)
            ≤ ∑ _p ∈ P₁, (70 : ℝ) := by
              refine Finset.sum_le_sum fun p hp => hlog_bound p ?_
              have hp_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
              have hpy : (p : ℝ) ≤ (1 + δ) * y := (Nat.le_floor_iff (by positivity)).1 hp_icc.2
              have hyx : y ≤ x := by linarith only [hy.2, hxpos]
              exact hpy.trans (mul_le_mul_of_nonneg_left hyx (by linarith only [hδpos]))
          _ = (P₁.card : ℝ) * 70 := by simp
      have hsum2 : ∑ q ∈ P₂, Real.log (q : ℝ) ≤ (P₂.card : ℝ) * 70 := by
        calc ∑ q ∈ P₂, Real.log (q : ℝ)
            ≤ ∑ _q ∈ P₂, (70 : ℝ) := by
              refine Finset.sum_le_sum fun q hq => hlog_bound q ?_
              have hq_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
              have hqy : (q : ℝ) ≤ (1 + δ) * (x - y) :=
                (Nat.le_floor_iff (by positivity)).1 hq_icc.2
              have hxyx : x - y ≤ x := by linarith only [hy0]
              exact hqy.trans (mul_le_mul_of_nonneg_left hxyx (by linarith only [hδpos]))
          _ = (P₂.card : ℝ) * 70 := by simp
      have hcardPR : (P₁.card : ℝ) + (P₂.card : ℝ) ≤ 228 := by exact_mod_cast hcardP
      have he_sum : (82320 / 98280 : ℝ) * (δ * x) ≤ -(e y + e (x - y)) := by
        have hrew : -(e y + e (x - y)) =
            δ * x - ((∑ p ∈ P₁, Real.log (p : ℝ)) + ∑ q ∈ P₂, Real.log (q : ℝ)) := by
          dsimp [e]
          rw [hpsi1, hpsi2]
          ring
        rw [hrew]
        linarith only [hδx, hsum1, hsum2, hcardPR]
      exact weighted_cs_case3 hxpos hy0.le hy.2 hδpos.le he_sum

private lemma reflected_Kweight_lower_off_set (e : ℝ → ℝ) (x δ : ℝ) (hx : 0 < x)
    (B : Set ℝ) (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤)
    (hint : IntervalIntegrable (fun y => Kweight x y * (e y) ^ 2) volume (x / 100) x)
    (hpair : ∀ y ∈ Set.Icc (x / 100) (x / 2), y ∉ B →
      (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤ Kweight x y * (e y) ^ 2 + Kweight x (x - y) * (e (x - y)) ^ 2) :
    (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) * δ ^ 2 * x - δ ^ 2 * volume.real B ≤
      ∫ y in (x / 100)..x, Kweight x y * (e y) ^ 2 := by
  classical
  let f (y : ℝ) := Kweight x y * (e y) ^ 2
  let A := δ ^ 2
  let penalty := B.indicator (fun _ => A)
  have hA : 0 ≤ A := sq_nonneg _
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
    exact Set.Icc_subset_Icc ha hb
  have hleft := hrestrict le_rfl hab (by linarith)
  have hright := hrestrict hab hbc hcx
  have href : IntervalIntegrable (fun y => f (x - y)) volume (x / 100) (x / 2) := by
    have h := hright.symm.comp_sub_left x
    rwa [sub_sub_cancel, show x - x / 2 = x / 2 by ring] at h
  have hpoly : IntervalIntegrable (fun y : ℝ => (4 / x ^ 2) * δ ^ 2 * y ^ 2) volume (x / 100) (x / 2) :=
    (by fun_prop : Continuous (fun y : ℝ => (4 / x ^ 2) * δ ^ 2 * y ^ 2)).intervalIntegrable _ _
  have hpt (y : ℝ) (hy : y ∈ Set.Icc (x / 100) (x / 2)) :
      (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤ (f y + f (x - y)) + penalty y := by
    by_cases h : y ∈ B
    · rw [show penalty y = A from Set.indicator_of_mem h _]
      have hy2 : 4 * y ^ 2 ≤ x ^ 2 := by nlinarith [hy.1, hy.2]
      have hle : (4 / x ^ 2) * δ ^ 2 * y ^ 2 ≤ δ ^ 2 := by
        have : (4 / x ^ 2) * y ^ 2 ≤ 1 := by
          rw [show (4 / x ^ 2) * y ^ 2 = (4 * y ^ 2) / x ^ 2 by ring, div_le_one (by positivity)]
          exact hy2
        nlinarith [sq_nonneg δ]
      have hf0 : 0 ≤ f y + f (x - y) := by
        exact add_nonneg (mul_nonneg Kweight_nonneg (sq_nonneg _))
          (mul_nonneg Kweight_nonneg (sq_nonneg _))
      linarith
    · simpa only [penalty, Set.indicator_of_notMem h, add_zero, f] using hpair y hy h
  have hpen : (∫ y in (x / 100)..(x / 2), penalty y) ≤ A * volume.real B := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ y, penalty y := setIntegral_le_integral hp (Eventually.of_forall hp0)
      _ = _ := by
        rw [show penalty = _ from rfl, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]
  apply sub_le_iff_le_add.mpr
  calc
    (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) * δ ^ 2 * x
        = ∫ y in (x / 100)..(x / 2), (4 / x ^ 2) * δ ^ 2 * y ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          field_simp [hx.ne']
          ring
    _ ≤ ∫ y in (x / 100)..(x / 2), (f y + f (x - y)) + penalty y :=
          intervalIntegral.integral_mono_on hab hpoly ((hleft.add href).add hp.intervalIntegrable) hpt
    _ = (∫ y in (x / 100)..(x - x / 100), f y) + ∫ y in (x / 100)..(x / 2), penalty y := by
          rw [intervalIntegral.integral_add (hleft.add href) hp.intervalIntegrable,
            intervalIntegral.integral_add hleft href, intervalIntegral.integral_comp_sub_left f x,
            show x - x / 2 = x / 2 by ring, intervalIntegral.integral_add_adjacent_intervals hleft hright]
    _ ≤ _ := add_le_add (intervalIntegral.integral_mono_interval le_rfl (hab.trans hbc) hcx
          (Eventually.of_forall fun y => mul_nonneg Kweight_nonneg (sq_nonneg (e y))) hint) hpen

-- Part 4: Centered-at-x/2 critical-line energy bound and Fatou transfer

private lemma critical_line_Kweight_energy_le {ι : Type*} (s : Finset ι) (a ρ : ι → ℂ)
    (hρ : ∀ j ∈ s, (ρ j).re = 1 / 2) {x : ℝ} (hx : 100 ≤ x) :
    (∫ y : ℝ in (x / 100)..x, Kweight x y * ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2) ≤
      ∑ j ∈ s, ‖a j‖ ^ 2 * ∑ k ∈ s, 4 / (4 + ((ρ j).im - (ρ k).im) ^ 2) := by
  let x₀ : ℝ := x / 2
  let u₁ : ℝ := -Real.log 50
  let u₂ : ℝ := Real.log 2
  let φ (u : ℝ) := x₀ * Real.exp u
  let c (u : ℝ) := Real.exp (Real.log (φ u) / 2)
  let γ (j : ι) := (ρ j).im
  let phase (j : ι) := Complex.exp (I * (γ j : ℂ) * (Real.log x₀ : ℝ))
  let b (j : ι) := a j * phase j
  let P (y : ℝ) := Kweight x y * ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2
  let A (u : ℝ) := ‖∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u)‖ ^ 2
  let W (u : ℝ) := Real.exp (-2 * |u|) * A u
  have hxpos : 0 < x := by linarith
  have hx₀ : 0 < x₀ := by dsimp [x₀]; linarith
  have hu12 : u₁ ≤ u₂ := by
    dsimp [u₁, u₂]
    have h1 : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hp (u : ℝ) : 0 < φ u := mul_pos hx₀ (Real.exp_pos _)
  have hc (u : ℝ) : c u ^ 2 = φ u := by
    dsimp only [c]
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log (hp u)]
  have hb (j : ι) : ‖b j‖ = ‖a j‖ := by simp [b, phase, Complex.norm_exp]
  have hPcont : ContinuousOn P (Set.Icc (x / 100) x) := by
    refine (Kweight_continuousOn hxpos).mul ?_
    have hsum_cont : Continuous (fun y : ℝ => ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2) := by
      apply Continuous.pow
      apply Continuous.norm
      apply continuous_finsetSum
      intro j hj
      exact continuous_const.mul (Complex.continuous_ofReal_cpow_const (by rw [hρ j hj]; norm_num))
    exact hsum_cont.continuousOn
  have hφderiv (u : ℝ) : HasDerivAt φ (φ u) u := (Real.hasDerivAt_exp u).const_mul x₀
  have hφ1 : φ u₁ = x / 100 := by
    dsimp only [φ, x₀, u₁]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 50)]
    ring
  have hφ2 : φ u₂ = x := by
    dsimp only [φ, x₀, u₂]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hφ_maps : Set.MapsTo φ (Set.uIcc u₁ u₂) (Set.Icc (x / 100) x) := by
    intro u hu
    rw [Set.uIcc_of_le hu12] at hu
    have hlo : φ u₁ ≤ φ u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) hx₀.le
    have hhi : φ u ≤ φ u₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hx₀.le
    rw [hφ1] at hlo
    rw [hφ2] at hhi
    exact ⟨hlo, hhi⟩
  have hP_on_img : ContinuousOn P (φ '' Set.uIcc u₁ u₂) :=
    hPcont.mono (Set.image_subset_iff.mpr hφ_maps)
  have hchange := intervalIntegral.integral_comp_mul_deriv' (a := u₁) (b := u₂)
    (fun u _ => hφderiv u)
    (show ContinuousOn φ (Set.uIcc u₁ u₂) from (continuous_const.mul Real.continuous_exp).continuousOn)
    hP_on_img
  rw [hφ1, hφ2] at hchange
  have hmode (u : ℝ) (j : ι) (hj : j ∈ s) :
      (φ u : ℂ) ^ (ρ j) = (c u : ℂ) * phase j * Complex.exp (I * (γ j : ℂ) * u) := by
    have hdecomp : ρ j = 1 / 2 + I * (γ j : ℂ) := by
      apply Complex.ext <;> simp [γ, hρ j hj]
    have hlog : Real.log (φ u) = Real.log x₀ + u := by
      rw [show φ u = _ from rfl, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [c, phase]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp u).ne'),
      ← Complex.ofReal_log (hp u).le, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      hdecomp, hlog]
    congr 1
    push_cast
    ring
  have hpoint (u : ℝ) (_hu : u ∈ Set.uIcc u₁ u₂) : (P ∘ φ) u * φ u = W u := by
    have hsum : ∑ j ∈ s, a j * (φ u : ℂ) ^ (ρ j) =
        (c u : ℂ) * ∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hmode u j hj]; dsimp only [b]; ring
    change Kweight x (φ u) * ‖∑ j ∈ s, a j * (φ u : ℂ) ^ (ρ j)‖ ^ 2 * φ u =
        Real.exp (-2 * |u|) * A u
    rw [hsum, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le, hc]
    change Kweight x (φ u) * (φ u * A u) * φ u = Real.exp (-2 * |u|) * A u
    rcases le_total u 0 with hu0 | hu0
    · have hle : φ u ≤ x / 2 := by
        dsimp [φ, x₀]
        have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
        nlinarith
      rw [Kweight_eq_left hxpos (hp u) hle, abs_of_nonpos hu0]
      have hexp : Real.exp (-2 * -u) = Real.exp u * Real.exp u := by
        rw [show -2 * -u = u + u by ring, Real.exp_add]
      rw [hexp]
      dsimp [φ, x₀]
      field_simp [hxpos.ne']
      ring
    · have hge : x / 2 ≤ φ u := by
        dsimp [φ, x₀]
        have he : 1 ≤ Real.exp u := Real.one_le_exp hu0
        nlinarith
      rw [Kweight_eq_right hxpos (hp u) hge, abs_of_nonneg hu0]
      have hexp : Real.exp (-2 * u) = (Real.exp u)⁻¹ * (Real.exp u)⁻¹ := by
        rw [show -2 * u = (-u) + (-u) by ring, Real.exp_add, Real.exp_neg]
      rw [hexp]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      dsimp [φ, x₀]
      field_simp [hxpos.ne', hexp_ne]
      ring
  have hwi : Integrable W := exp_abs_energy_integrable s b γ
  change (∫ y : ℝ in (x / 100)..x, P y) ≤ _
  calc
    _ = ∫ u in u₁..u₂, (P ∘ φ) u * φ u := hchange.symm
    _ = ∫ u in u₁..u₂, W u := intervalIntegral.integral_congr hpoint
    _ ≤ ∫ u : ℝ, W u := by
      rw [intervalIntegral.integral_of_le hu12]
      exact setIntegral_le_integral hwi (Eventually.of_forall fun u =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    _ ≤ _ := by simpa only [hb, γ, W, A] using exp_abs_energy_le s b γ

private lemma increment_spectral_sum_aux {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ 1 / 10000000000000)
    (hrow : ∀ U : ℝ, 10 ^ 13 ≤ U → ∀ t : ℝ, |t| ≤ U →
      ∑ i ∈ S, zeroPoissonKernel (t - γ i) ≤ Real.log U) :
    (∑ i ∈ S, (zeroIncrementMajorant δ (γ i)) ^ 2 * ∑ j ∈ S, zeroPoissonKernel (γ i - γ j)) ≤
      2.22 * δ * (Real.log (2.0001 / δ)) ^ 2 := by
  let T := 2.0001 / δ
  let w := fun i => ∑ j ∈ S, zeroPoissonKernel (γ i - γ j)
  let P := fun k : ℕ => ((2 : ℝ) ^ (k + 1) * T / 3) * (Real.log ((2 : ℝ) ^ (k + 1) * T)) ^ 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₂ : 2 * 10 ^ 13 ≤ T := (le_div_iff₀ hd).2 (by linarith)
  have hP (k : ℕ) : (∑ i ∈ S.filter (fun i => |γ i| ≤ (2 : ℝ) ^ (k + 1) * T), w i) ≤ P k := by
    apply poisson_weighted_count_from_rows S γ hrow
    exact hT₂.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))
  have hser : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * P k) := by
    have eqn : (fun k : ℕ => (1 / 4 : ℝ) ^ k * P k) = layerMajorant T := by
      funext k
      simp only [P, layerMajorant, mul_assoc]
    rw [eqn]
    exact layerMajorant_summable hT (spectral_log_lower hd hu)
  apply (spectral_increment_majorant_le_cumulative S γ w hd hT
    (by dsimp [T]; field_simp) (fun i _ => Finset.sum_nonneg fun j _ => zeroPoissonKernel_nonneg _)
    P hP hser).trans
  simpa only [P, layerMajorant, mul_assoc, T] using spectral_layer_total hd hu

private lemma smoothedZeroPolynomial_Kweight_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {x δ η : ℝ} (hx : 1100000000000000000 ≤ x)
    (hd : 0 < δ) (hu : δ ≤ 1 / 10000000000000)
    (hl : 0 ≤ Real.log (2.0001 / δ)) (hxlog : Real.log (2.0001 / δ) ≤ Real.log x)
    (hη : 0 < η) (hη' : η ≤ 1 / 1000) :
    (∫ y : ℝ in (x / 100)..x, Kweight x y * ‖smoothedZeroPolynomial S δ η y‖ ^ 2) ≤
      2.23 * δ * (Real.log x) ^ 2 := by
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
  have hφ := critical_line_Kweight_energy_le C a (fun i => i.1) hrC (by linarith : 100 ≤ x)
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := Finset.sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i ∈ C) : ‖a i‖ ^ 2 ≤ 1.001 ^ 2 * A i ^ 2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖ ^ 2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001 : ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs := increment_spectral_sum_aux C (fun i => i.1.im) hd hu
    (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
  change (∑ i ∈ C, A i ^ 2 * w i) ≤ _ at hs
  have hb : (∑ i ∈ C, ‖a i‖ ^ 2 * w i) ≤ 1.001 ^ 2 * (2.22 * δ * (Real.log x) ^ 2) := calc
    _ ≤ ∑ i ∈ C, 1.001 ^ 2 * (A i ^ 2 * w i) := Finset.sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl hxlog 2) (by positivity))) (by positivity)
  apply hφ.trans (hb.trans ?_)
  nlinarith [mul_nonneg hd.le (sq_nonneg (Real.log x))]

private lemma integral_le_of_ae_limit_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma local_psi_Kweight_moment {x δ : ℝ}
    (hx : 1100000000000000000 ≤ x) (hdx : δ * x = 98280) (hlog70 : Real.log x ≤ 70)
    (P : ℕ → ℝ → ℂ) (L : ℝ → ℂ) (hcont : ∀ n, Continuous (P n))
    (hpoly : ∀ n, (∫ y : ℝ in (x / 100)..x, Kweight x y * ‖P n y‖ ^ 2) ≤
      2.23 * δ * (Real.log x) ^ 2)
    (hlocal : ∀ᵐ y ∂volume.restrict (Set.Icc (x / 100) x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y : ℝ) : ℂ) + L y‖ ≤
        0.5 * (Real.log x) ^ 2) :
    (∫ y : ℝ in (x / 100)..x,
      Kweight x y * (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2) ≤
      2.876 * δ * (Real.log x) ^ 2 := by
  let e := 0.5 * (Real.log x) ^ 2
  let t := x / 100
  let m := volume.restrict (Set.Ioc t x)
  let E (y : ℝ) := Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
  let G (n : ℕ) (y : ℝ) := Kweight x y * (1.2 * ‖P n y‖ ^ 2 + 6 * e ^ 2)
  let major (y : ℝ) := Kweight x y * (1.2 * ‖L y‖ ^ 2 + 6 * e ^ 2)
  have hxpos : 0 < x := by linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  have hδpos : 0 < δ := by nlinarith
  have hKcont : ContinuousOn (Kweight x) (Set.Icc t x) := Kweight_continuousOn hxpos
  have hGn_cont (n : ℕ) : ContinuousOn (G n) (Set.Icc t x) := by
    refine hKcont.mul ?_
    exact (((((hcont n).norm.pow 2).const_mul (1.2 : ℝ)).add continuous_const)).continuousOn
  have hGn_int (n : ℕ) : IntervalIntegrable (G n) volume t x :=
    ((hGn_cont n).mono (by rw [Set.uIcc_of_le htx])).intervalIntegrable
  have hK_int : IntervalIntegrable (Kweight x) volume t x :=
    (hKcont.mono (by rw [Set.uIcc_of_le htx])).intervalIntegrable
  have hKP_int (n : ℕ) : IntervalIntegrable (fun y => Kweight x y * ‖P n y‖ ^ 2) volume t x :=
    ((hKcont.mul ((hcont n).norm.pow 2).continuousOn).mono (by rw [Set.uIcc_of_le htx])).intervalIntegrable
  have hpen : 6 * e ^ 2 * (8 / (3 * x)) ≤ 0.20 * δ * (Real.log x) ^ 2 := by
    have hrew : 6 * e ^ 2 * (8 / (3 * x)) = 4 * (Real.log x) ^ 4 / x := by dsimp [e]; ring
    rw [hrew, div_le_iff₀ hxpos]
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlogsq : (Real.log x) ^ 2 ≤ 4900 := by nlinarith
    have hmul : 0.20 * δ * (Real.log x) ^ 2 * x = 0.20 * (δ * x) * (Real.log x) ^ 2 := by ring
    rw [hmul, hdx]
    nlinarith [sq_nonneg (Real.log x)]
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 2.876 * δ * (Real.log x) ^ 2 := by
    change (∫ y in Set.Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have hsplit : (fun y => G n y) =
        fun y => 1.2 * (Kweight x y * ‖P n y‖ ^ 2) + (6 * e ^ 2) * Kweight x y := by
      funext y; dsimp [G]; ring
    rw [hsplit, intervalIntegral.integral_add ((hKP_int n).const_mul 1.2) (hK_int.const_mul (6 * e ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := hpoly n
    have h2 := integral_Kweight_le hxpos
    have he2 : 0 ≤ 6 * e ^ 2 := by positivity
    have h3 : (6 * e ^ 2) * (∫ y in t..x, Kweight x y) ≤ (6 * e ^ 2) * (8 / (3 * x)) :=
      mul_le_mul_of_nonneg_left h2 he2
    linarith
  have hKE_int : Integrable (fun y => Kweight x y * E y ^ 2) m := by
    have hE2 : Integrable (fun y => E y ^ 2) m :=
      (psi_increment_sq_intervalIntegrable δ t x).1
    have hK_aesm : AEStronglyMeasurable (Kweight x) m :=
      (Kweight_measurable x).aestronglyMeasurable
    exact hE2.bdd_mul hK_aesm (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg Kweight_nonneg]
      exact Kweight_le_left)
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧
      Kweight x y * E y ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    refine ⟨(((hy.1.norm.pow 2).const_mul (1.2 : ℝ)).add_const _).const_mul _, ?_⟩
    have htri : |E y| ≤ ‖L y‖ + e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖ + ‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [show ‖((E y : ℝ) : ℂ) + L y‖ ≤ e from hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    have hsq_le : E y ^ 2 ≤ 1.2 * ‖L y‖ ^ 2 + 6 * e ^ 2 := by
      nlinarith [hs, sq_nonneg (‖L y‖ - 5 * e)]
    exact mul_le_mul_of_nonneg_left hsq_le Kweight_nonneg
  have hFatou := integral_le_of_ae_limit_majorant (fun y => Kweight x y * E y ^ 2) major G
    (B := 2.876 * δ * (Real.log x) ^ 2) (by positivity) hKE_int
    (Eventually.of_forall fun y => mul_nonneg Kweight_nonneg (sq_nonneg _))
    (fun n => (hGn_int n).1)
    (fun n => Eventually.of_forall fun y => by dsimp [G]; exact mul_nonneg Kweight_nonneg (by positivity))
    hbound hlim
  change (∫ y in t..x, Kweight x y * E y ^ 2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  exact hFatou

-- Part 5: Final assembly for B < N ≤ 10^30

private lemma linnik_twelve_mid_range_aux
    (hRH : RiemannHypothesis) {N : ℕ}
    (hNlo : ((2 : ℕ) ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hNhi : N ≤ 10 ^ 30) (hNeven : Even N) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ,
      N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1) := by
  by_contra hno
  let x : ℝ := ((N - 98304 : ℕ) : ℝ)
  let δ : ℝ := (98280 : ℝ) / x
  let η : ℝ := 1 / (4 * x)
  let e : ℝ → ℝ := fun y => Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
  have hx_ge : (10 : ℝ) ^ 22 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 10 ^ 22 ≤ N - 98304 by omega)
  have hx_18 : 1100000000000000000 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hx_le : x ≤ (10 : ℝ) ^ 30 := by
    dsimp [x]
    exact_mod_cast (show N - 98304 ≤ 10 ^ 30 by omega)
  have hlog70 : Real.log x ≤ 70 :=
    (Real.log_le_log hxpos hx_le).trans log_ten_pow_30_le
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδx : δ * x = 98280 := div_mul_cancel₀ _ hxpos.ne'
  have hδsmall : δ ≤ 1 / 10000000000000 := by
    dsimp [δ]
    rw [div_le_div_iff₀ hxpos (by norm_num)]
    linarith
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1 / 1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlog_inv_nn : 0 ≤ Real.log (2.0001 / δ) :=
    Real.log_nonneg ((one_le_div hδpos).2 (by linarith))
  have hlog_inv_le : Real.log (2.0001 / δ) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδpos, mul_comm, hδx]
    norm_num
  -- Upper bound via RhShortIntervalLarge contour machinery + Kweight energy
  obtain ⟨u, v, hul, hvl, hu, hv, hsafe, hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  have hlocal := smoothedZeroPolynomial_ae_input hRH hx_18 hδpos.le (by linarith)
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hηpos hδpos.le (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hηpos hδpos.le (show 1 ≤ y by linarith [hy.1])).2)
  have hupper : (∫ y in (x / 100)..x, Kweight x y * (e y) ^ 2) ≤
      2.876 * δ * (Real.log x) ^ 2 := by
    apply local_psi_Kweight_moment hx_18 hδx hlog70
      (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
    · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
        (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
    · intro n
      apply smoothedZeroPolynomial_Kweight_energy hRH (S n) _ hx_18 hδpos hδsmall
        hlog_inv_nn hlog_inv_le hηpos hηsmall
      intro ρ hρ
      obtain ⟨hr, _, _, hz⟩ := mem_smoothedZeroCut.mp hρ
      exact ⟨by linarith, by linarith, hz⟩
    · exact hlocal
  -- Lower bound via weighted reflection off prime-power cover
  let Bpp := primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ
  have hBcomp : IsCompact Bpp := primePowerCover_isCompact _ _ _
  have hKE_int : IntervalIntegrable (fun y => Kweight x y * (e y) ^ 2) volume (x / 100) x := by
    have hE2 := psi_increment_sq_intervalIntegrable δ (x / 100) x
    have hK_aesm : AEStronglyMeasurable (Kweight x) (volume.restrict (Set.Ioc (x / 100) x)) :=
      (Kweight_measurable x).aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hE2.1.bdd_mul hK_aesm (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg Kweight_nonneg]
      exact Kweight_le_left)
  have hlower := reflected_Kweight_lower_off_set e x δ hxpos Bpp
    hBcomp.measurableSet hBcomp.measure_lt_top.ne hKE_int
    (reflected_weighted_psi_lower_off_cover hNlo hNhi hNeven hno)
  -- Prime-power cover measure bound: volume.real Bpp ≤ 0.001 * x
  have hBvol : volume.real Bpp ≤ 0.001 * x := by
    let Sp := properPrimePowersLE ((1 + δ) * x)
    have hsub : Sp ⊆ properPrimePowersLE (2 * x) := by
      intro n hn
      obtain ⟨h1, h2, h3⟩ := (mem_properPrimePowersLE (by positivity)).1 hn
      exact (mem_properPrimePowersLE (by positivity)).2 ⟨by nlinarith, h2, h3⟩
    have hcard : (Sp.card : ℝ) ≤ 6 * Real.sqrt x :=
      (show (Sp.card : ℝ) ≤ (properPrimePowersLE (2 * x)).card by
        exact_mod_cast Finset.card_le_card hsub).trans (card_properPrimePowersLE_two_mul hxpos.le)
    have hvol1 : volume.real Bpp ≤ 2 * δ * x * (Sp.card : ℝ) :=
      proper_power_cover_volume_le hxpos.le hδpos.le
    have hsqrt : (10 : ℝ) ^ 11 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) hxpos.le]
      linarith
    have hmul : 2 * δ * x * (6 * Real.sqrt x) = 12 * 98280 * Real.sqrt x := by
      nlinarith [hδx]
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have hfinal : 12 * 98280 * Real.sqrt x ≤ 0.001 * x := by
      nlinarith [hsqrt, hsqx, Real.sqrt_nonneg x]
    calc volume.real Bpp ≤ 2 * δ * x * (Sp.card : ℝ) := hvol1
      _ ≤ 2 * δ * x * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = 12 * 98280 * Real.sqrt x := hmul
      _ ≤ 0.001 * x := hfinal
  -- Final numerical contradiction: 0.165 * 98280 ≤ 2.876 * 70^2
  have hchain : (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) * δ ^ 2 * x - δ ^ 2 * (0.001 * x) ≤
      2.876 * δ * (Real.log x) ^ 2 := by
    have hpen := mul_le_mul_of_nonneg_left hBvol (sq_nonneg δ)
    linarith
  have hstep1 : 0.165 * (δ * x) * δ ≤ 2.876 * (Real.log x) ^ 2 * δ := by
    have : 0.165 * (δ * x) * δ ≤
        (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) * δ ^ 2 * x - δ ^ 2 * (0.001 * x) := by
      have hcoeff : (0.165 : ℝ) ≤ (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) - 0.001 := by norm_num
      have hrew : (1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) * δ ^ 2 * x - δ ^ 2 * (0.001 * x) =
          ((1 / 6 - 4 / (3 * (100 : ℝ) ^ 3)) - 0.001) * (δ * x) * δ := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hδpos.le
    linarith
  have hstep2 : 0.165 * (δ * x) ≤ 2.876 * (Real.log x) ^ 2 :=
    le_of_mul_le_mul_right hstep1 hδpos
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogsq : (Real.log x) ^ 2 ≤ 4900 := by nlinarith
  rw [hδx] at hstep2
  linarith

end LinnikTwelveMidRange

theorem Conjectures.Cuts.Taskd1a5a9d81bb03ddbe2bcd111 :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (30 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  intro hGRH N hNlo hNhi hNeven
  exact LinnikTwelveMidRange.linnik_twelve_mid_range_aux
    (LinnikTwelveMidRange.rh_of_grh hGRH) hNlo hNhi hNeven

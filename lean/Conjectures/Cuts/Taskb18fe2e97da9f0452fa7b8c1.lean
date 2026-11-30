import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge

namespace Conjectures.Cuts.Taskb18fe2e97da9f0452fa7b8c1_v4

open Complex MeasureTheory Set Filter Chebyshev Finset GoldbachShortInterval
open scoped BigOperators Topology Interval Pointwise

/-! ## Section 1: Dirichlet GRH implies `RiemannHypothesis` -/

private lemma riemannHypothesis_of_dirichletGRH
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) :
    RiemannHypothesis := by
  have hhalf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at hL
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact hhalf s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n h0
    have := congrArg Complex.re h0
    rw [Complex.neg_re, Complex.natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := hhalf _ hw hw1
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
    have h3 : (Real.pi : ℂ) * (s + 2 * (k : ℂ)) = 0 := by linear_combination -2 * hk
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

/-! ## Section 2: Binary representation, twelve-power splitting, and `|B| ≤ 227` -/

private lemma refine_to_twelve :
    ∀ (k j : ℕ) (b : Fin j → ℕ), j + k = 12 → (∀ i, 1 ≤ b i) → 24 ≤ ∑ i, 2 ^ (b i) →
      ∃ c : Fin 12 → ℕ, (∀ i, 1 ≤ c i) ∧ ∑ i, 2 ^ (c i) = ∑ i, 2 ^ (b i) := by
  intro k
  induction k with
  | zero =>
    intro j b hjk hb _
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
      exact Finset.sum_congr rfl (fun x hx => by rw [ite_eq_right (fun h => absurd h (Finset.ne_of_mem_erase hx))])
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

private lemma twelve_repr
    (j : ℕ) (b : Fin j → ℕ) (hj : j ≤ 12) (hb : ∀ i, 1 ≤ b i) (hsum : 24 ≤ ∑ i, 2 ^ (b i)) :
    ∃ a : Fin 12 → ℕ, ∑ i : Fin 12, 2 ^ (a i + 1) = ∑ i, 2 ^ (b i) := by
  obtain ⟨c, hc, hceq⟩ := refine_to_twelve (12 - j) j b (by omega) hb hsum
  refine ⟨fun i => c i - 1, ?_⟩
  have hstep : ∀ i, 2 ^ ((c i - 1) + 1) = 2 ^ (c i) := fun i => by
    rw [Nat.sub_add_cancel (hc i)]
  simp_rw [hstep]
  exact hceq

private def bitsOf (k m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Nat.testBit m i.val)

private lemma sum_bitsOf_eq : ∀ (k m : ℕ), m < 2 ^ k → ∑ i ∈ bitsOf k m, 2 ^ i.val = m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [bitsOf]
  | succ k ih =>
    intro m hm
    have hdiv_lt : m / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    have hsplit : ∑ i ∈ bitsOf (k + 1) m, 2 ^ i.val =
        ∑ i : Fin (k + 1), if Nat.testBit m i.val then 2 ^ i.val else 0 := by
      rw [bitsOf, Finset.sum_filter]
    rw [hsplit, Fin.sum_univ_succ]
    have htail : (∑ i : Fin k, if Nat.testBit m (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
        2 * (∑ i ∈ bitsOf k (m / 2), 2 ^ i.val) := by
      rw [bitsOf, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : Nat.testBit m (i.val + 1) = Nat.testBit (m / 2) i.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, htb]
      split_ifs
      · rw [Nat.pow_succ]; ring
      · ring
    rw [htail, ih (m / 2) hdiv_lt]
    have h0 : Nat.testBit m 0 = decide (m - 2 * (m / 2) = 1) := by
      rw [Nat.testBit_zero, Nat.mod_def]
    simp only [Fin.val_zero, pow_zero, h0]
    by_cases h1 : m - 2 * (m / 2) = 1
    · simp only [h1, decide_true, ↓reduceIte]; omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma bitsOf_injOn (k : ℕ) : Set.InjOn (bitsOf k) {m : ℕ | m < 2 ^ k} := by
  intro a ha b hb hab
  rw [← sum_bitsOf_eq k a ha, ← sum_bitsOf_eq k b hb, hab]

private lemma card_filter_bitsOf_ge (k t : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun m => t ≤ (bitsOf k m).card)).card ≤
      ∑ r ∈ Finset.Icc t k, Nat.choose k r := by
  let S := (Finset.range (2 ^ k)).filter (fun m => t ≤ (bitsOf k m).card)
  let T : Finset (Finset (Fin k)) := (Finset.Icc t k).biUnion (fun r => (Finset.univ : Finset (Fin k)).powersetCard r)
  have hsub : S.image (bitsOf k) ⊆ T := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
    have hmt : t ≤ (bitsOf k m).card := (Finset.mem_filter.mp hm).2
    have hmk : (bitsOf k m).card ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (bitsOf k m)
    exact Finset.mem_biUnion.mpr ⟨(bitsOf k m).card, Finset.mem_Icc.mpr ⟨hmt, hmk⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hinj : Set.InjOn (bitsOf k) (S : Set ℕ) := by
    intro a ha b hb hab
    exact bitsOf_injOn k (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  calc S.card = (S.image (bitsOf k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.Icc t k, ((Finset.univ : Finset (Fin k)).powersetCard r).card :=
      Finset.card_biUnion_le
    _ = ∑ r ∈ Finset.Icc t k, Nat.choose k r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def badSet : Finset ℕ :=
  (Finset.Ico 12 49152).filter (fun m => 13 ≤ (bitsOf 16 m).card)

private lemma card_bitsOf_16_eq_15 {m : ℕ} (hm : m < 2 ^ 15) :
    (bitsOf 16 m).card = (bitsOf 15 m).card := by
  have h15 : Nat.testBit m 15 = false := Nat.testBit_eq_false_of_lt hm
  let f : Fin 15 → Fin 16 := Fin.castSucc
  have hbij : (bitsOf 15 m).image f = bitsOf 16 m := by
    ext i
    simp only [Finset.mem_image, bitsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      have hilt : i.val < 15 := by
        by_contra hge
        have hi15 : i.val = 15 := by omega
        rw [hi15, h15] at hi
        exact Bool.false_ne_true hi
      exact ⟨⟨i.val, hilt⟩, hi, Fin.ext rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ (Fin.castSucc_injective 15)]

private lemma card_bitsOf_16_add_pow15 {r : ℕ} (hr : r < 2 ^ 14) :
    (bitsOf 16 (2 ^ 15 + r)).card = 1 + (bitsOf 14 r).card := by
  have hbit15 : Nat.testBit (2 ^ 15 + r) 15 = true := by
    have h1 : (2 ^ 15 + r) / 2 ^ 15 = 1 := by omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
    rfl
  have hbit14 : Nat.testBit (2 ^ 15 + r) 14 = false := by
    have h1 : (2 ^ 15 + r) / 2 ^ 14 = 2 := by omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
    rfl
  have hbit_lt : ∀ j : Fin 14, Nat.testBit (2 ^ 15 + r) j.val = Nat.testBit r j.val := by
    intro j
    have hj : j.val < 14 := j.isLt
    have hdiv : (2 ^ 15 + r) / 2 ^ j.val = 2 ^ (15 - j.val) + r / 2 ^ j.val := by
      have hpow : 2 ^ 15 = 2 ^ j.val * 2 ^ (15 - j.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h2p : 0 < 2 ^ j.val := Nat.pow_pos (by norm_num)
      rw [hpow, Nat.mul_add_div h2p]
    have heven : 2 ∣ 2 ^ (15 - j.val) := dvd_pow_self 2 (by omega)
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    obtain ⟨q, hq⟩ := heven
    rw [hq]
    simp
  let f : Fin 14 → Fin 16 := fun j => ⟨j.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hnot : (⟨15, by omega⟩ : Fin 16) ∉ (bitsOf 14 r).image f := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have : j.val = 15 := congrArg Fin.val hj
    omega
  have heq : bitsOf 16 (2 ^ 15 + r) = insert (⟨15, by omega⟩ : Fin 16) ((bitsOf 14 r).image f) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_image, bitsOf, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hi
      by_cases h15 : i.val = 15
      · exact Or.inl (Fin.ext h15)
      · right
        have hilt : i.val < 14 := by
          by_contra hge
          have h14 : i.val = 14 := by omega
          rw [h14, hbit14] at hi
          exact Bool.false_ne_true hi
        refine ⟨⟨i.val, hilt⟩, ?_, Fin.ext rfl⟩
        rwa [← hbit_lt ⟨i.val, hilt⟩]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact hbit15
      · simpa [f] using (hbit_lt j).symm ▸ hj
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hf_inj]
  omega

private lemma card_badSet_le : badSet.card ≤ 227 := by
  let S1 := (Finset.range (2 ^ 15)).filter (fun m => 13 ≤ (bitsOf 15 m).card)
  let S2 := (Finset.range (2 ^ 14)).filter (fun r => 12 ≤ (bitsOf 14 r).card)
  have hsub : badSet ⊆ S1 ∪ S2.image (fun r => 2 ^ 15 + r) := by
    intro m hm
    obtain ⟨hIco, hpop⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hlt⟩ := Finset.mem_Ico.mp hIco
    by_cases h15 : m < 2 ^ 15
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h15, ?_⟩)
      rwa [← card_bitsOf_16_eq_15 h15]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m - 2 ^ 15, ?_, by omega⟩)
      have hr : m - 2 ^ 15 < 2 ^ 14 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩
      have hcard := card_bitsOf_16_add_pow15 hr
      rw [show 2 ^ 15 + (m - 2 ^ 15) = m by omega] at hcard
      omega
  have h1 : S1.card ≤ 121 := by
    refine (card_filter_bitsOf_ge 15 13).trans ?_
    decide
  have h2 : S2.card ≤ 106 := by
    refine (card_filter_bitsOf_ge 14 12).trans ?_
    decide
  calc badSet.card ≤ (S1 ∪ S2.image (fun r => 2 ^ 15 + r)).card := Finset.card_le_card hsub
    _ ≤ S1.card + (S2.image (fun r => 2 ^ 15 + r)).card := Finset.card_union_le _ _
    _ ≤ S1.card + S2.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 121 + 106 := Nat.add_le_add h1 h2
    _ = 227 := rfl

private lemma good_repr_of_not_mem_badSet {m : ℕ} (hm12 : 12 ≤ m) (hmhi : m < 49152)
    (hnb : m ∉ badSet) :
    ∃ a : Fin 12 → ℕ, 2 * m = ∑ i : Fin 12, 2 ^ (a i + 1) := by
  have hpop : (bitsOf 16 m).card ≤ 12 := by
    by_contra hgt
    exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm12, hmhi⟩, by omega⟩)
  let s := bitsOf 16 m
  let e := s.equivFin
  let b : Fin s.card → ℕ := fun i => (e.symm i).val.val + 1
  have hb : ∀ i, 1 ≤ b i := fun i => by dsimp [b]; omega
  have hsum : ∑ i : Fin s.card, 2 ^ (b i) = 2 * m := by
    have h1 : ∑ i : Fin s.card, 2 ^ (b i) = ∑ x ∈ s, 2 ^ (x.val + 1) := by
      rw [← Finset.sum_coe_sort s (fun x => 2 ^ (x.val + 1))]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [h1]
    have h2 : ∑ x ∈ s, 2 ^ (x.val + 1) = 2 * ∑ x ∈ s, 2 ^ x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.pow_succ]; ring
    rw [h2, sum_bitsOf_eq 16 m (by omega)]
  obtain ⟨a, ha⟩ := twelve_repr s.card b hpop hb (by omega)
  exact ⟨a, by omega⟩

/-! ## Section 3: Sumset lower bound, Cauchy-Schwarz, and pointwise pair inequality -/

private lemma card_add_ge (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  let U := A.image (· + b₁)
  let V := B.image (a₀ + ·)
  have hU_sub : U ⊆ A + B := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.add_mem_add ha (Finset.max'_mem B hB)
  have hV_sub : V ⊆ A + B := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.add_mem_add (Finset.min'_mem A hA) hb
  have hinter : U ∩ V ⊆ {a₀ + b₁} := by
    intro z hz
    obtain ⟨hzU, hzV⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzU
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hzV
    have ha' : a₀ ≤ a := Finset.min'_le A a ha
    have hb' : b ≤ b₁ := Finset.le_max' B b hb
    have hae : a = a₀ := by omega
    subst hae
    exact Finset.mem_singleton.mpr rfl
  have hU_card : U.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h => by omega)
  have hV_card : V.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => by omega)
  have hcard_inter : (U ∩ V).card ≤ 1 :=
    (Finset.card_le_card hinter).trans (by simp)
  have hcard_union : (U ∪ V).card ≤ (A + B).card :=
    Finset.card_le_card (Finset.union_subset hU_sub hV_sub)
  have hinc := Finset.card_union_add_card_inter U V
  omega

private lemma weighted_cs_lower {A B u v c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 ≤ c) (huv : c ≤ u + v) :
    (A * B / (A + B)) * c ^ 2 ≤ A * u ^ 2 + B * v ^ 2 := by
  have hAB : 0 < A + B := by linarith
  have hsq : c ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  have hcs : A * B * (u + v) ^ 2 ≤ (A * u ^ 2 + B * v ^ 2) * (A + B) := by
    nlinarith [sq_nonneg (A * u - B * v)]
  have h1 : A * B * c ^ 2 ≤ (A * u ^ 2 + B * v ^ 2) * (A + B) := by
    nlinarith [mul_pos hA hB]
  rw [div_mul_eq_mul_div, div_le_iff₀ hAB]
  exact h1

private lemma poly_weight_ineq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ^ 2 * (1 + 16 * (1 - t) ^ 4) ≤ 1 := by
  let s : ℝ := 1 - 2 * t
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hident : 2 * (1 - 2 * t ^ 2 * (1 + 16 * (1 - t) ^ 4)) =
      s ^ 3 * (2 + (1 - s ^ 2) + (1 - s ^ 3) + s * (1 - s)) := by
    dsimp [s]; ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs3 : s ^ 3 ≤ 1 := by nlinarith
  have hs3_nn : 0 ≤ s ^ 3 := by positivity
  have hfac_nn : 0 ≤ 2 + (1 - s ^ 2) + (1 - s ^ 3) + s * (1 - s) := by nlinarith
  have hprod_nn : 0 ≤ s ^ 3 * (2 + (1 - s ^ 2) + (1 - s ^ 3) + s * (1 - s)) :=
    mul_nonneg hs3_nn hfac_nn
  linarith

private noncomputable def recenteredWeight (x y : ℝ) : ℝ :=
  min 1 (x ^ 4 / (16 * y ^ 4))

private lemma recenteredWeight_nonneg {x y : ℝ} (hy : 0 < y) :
    0 ≤ recenteredWeight x y :=
  le_min (by norm_num) (by positivity)

private lemma recenteredWeight_le_one (x y : ℝ) :
    recenteredWeight x y ≤ 1 :=
  min_le_left _ _

private lemma recenteredWeight_of_le_half {x y : ℝ} (hy0 : 0 < y) (hy : y ≤ x / 2) :
    recenteredWeight x y = 1 := by
  unfold recenteredWeight
  apply min_eq_left
  rw [one_le_div (by positivity)]
  have h1 : 2 * y ≤ x := by linarith
  have h2 : (2 * y) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
  linarith [show (2 * y) ^ 4 = 16 * y ^ 4 by ring]

private lemma recenteredWeight_of_ge_half {x y : ℝ} (hx0 : 0 < x) (hy : x / 2 ≤ y) :
    recenteredWeight x y = x ^ 4 / (16 * y ^ 4) := by
  unfold recenteredWeight
  apply min_eq_right
  have hy0 : 0 < y := by linarith
  rw [div_le_one (by positivity)]
  have h1 : x ≤ 2 * y := by linarith
  have h2 : x ^ 4 ≤ (2 * y) ^ 4 := pow_le_pow_left₀ hx0.le h1 4
  linarith [show (2 * y) ^ 4 = 16 * y ^ 4 by ring]

private lemma recenteredWeight_continuousOn {x : ℝ} (hx0 : 0 < x) :
    ContinuousOn (recenteredWeight x) (Icc (x / 100) x) := by
  unfold recenteredWeight
  refine (continuous_const.min continuous_id).comp_continuousOn (continuousOn_const.div ?_ fun y hy => ?_)
  · exact (continuousOn_const.mul (continuousOn_id.pow 4))
  · have hy0 : 0 < y := by linarith [hy.1]
    exact ne_of_gt (by positivity : (0 : ℝ) < 16 * y ^ 4)

private lemma psi_sub_le_prime_card_mul_log {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbB : b ≤ B) (hB1 : 1 ≤ B)
    (hno_pp : ∀ n : ℕ, IsPrimePow n → a < (n : ℝ) → (n : ℝ) ≤ b → n.Prime) :
    psi b - psi a ≤
      (((Finset.Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ))).card : ℝ) * Real.log B := by
  let P : Finset ℕ := (Finset.Icc 1 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ))
  rw [psi_eq_sum_Icc, psi_eq_sum_Icc]
  have hsub : Finset.Icc 0 ⌊a⌋₊ ⊆ Finset.Icc 0 ⌊b⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hsdiff : Finset.Icc 0 ⌊b⌋₊ \ Finset.Icc 0 ⌊a⌋₊ = Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊ := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  rw [hsdiff]
  have hsum_eq : ∑ n ∈ Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊, ArithmeticFunction.vonMangoldt n =
      ∑ p ∈ P, ArithmeticFunction.vonMangoldt p := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      obtain ⟨hIcc, _, hap⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpb⟩ := Finset.mem_Icc.mp hIcc
      have hgt : ⌊a⌋₊ < p := by
        by_contra hle
        have hle' : (p : ℝ) ≤ a := (Nat.le_floor_iff ha).mp (by omega)
        linarith
      exact Finset.mem_Icc.mpr ⟨by omega, hpb⟩
    · intro n hn hnP
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
      have han : a < (n : ℝ) := lt_of_not_ge (fun h => by
        have := (Nat.le_floor_iff ha).mpr h
        omega)
      have hnb : (n : ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).mp hhi
      by_cases hpp : IsPrimePow n
      · exfalso
        have hp : n.Prime := hno_pp n hpp han hnb
        exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hp, han⟩)
      · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
  rw [hsum_eq]
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  calc ∑ p ∈ P, ArithmeticFunction.vonMangoldt p
      ≤ ∑ _p ∈ P, Real.log B := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hIcc, hprime, _⟩ := Finset.mem_filter.mp hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
        have hpB : (p : ℝ) ≤ B :=
          ((Nat.le_floor_iff (ha.trans hab)).mp (Finset.mem_Icc.mp hIcc).2).trans hbB
        exact Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hpB
    _ = (P.card : ℝ) * Real.log B := by simp

private lemma pointwise_pair_lower_off_cover
    {N : ℕ} (hNlo : ((2 : ℕ) ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hNhi : N ≤ 2 ^ 100) (hNeven : Even N)
    (hno : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) :
    let x : ℝ := (N : ℝ) - 98304
    let δ : ℝ := 98280 / x
    ∀ y ∈ Icc (x / 100) (x / 2),
      y ∉ primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ →
      δ ^ 2 * y ^ 2 ≤
        recenteredWeight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 +
        recenteredWeight x (x - y) * (psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y)) ^ 2 := by
  intro x δ y hy hgood
  have hN_ge : 18000000000000000000000 ≤ N := by omega
  have hx_ge : (17000000000000000000000 : ℝ) ≤ x := by
    have hNR : (18000000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    dsimp [x]; linarith
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδx : δ * x = 98280 := by dsimp [δ]; field_simp [hx0.ne']
  have hy0 : 0 < y := by linarith [hy.1]
  have hxy_ge : x / 2 ≤ x - y := by linarith [hy.2]
  have hz0 : 0 < x - y := by linarith
  have hWy : recenteredWeight x y = 1 := recenteredWeight_of_le_half hy0 hy.2
  have hWz : recenteredWeight x (x - y) = x ^ 4 / (16 * (x - y) ^ 4) :=
    recenteredWeight_of_ge_half hx0 hxy_ge
  have hWz_pos : 0 < recenteredWeight x (x - y) := by rw [hWz]; positivity
  have hgrow : ∀ t : ℝ, 0 ≤ t → t ≤ (1 + δ) * t := fun t ht => by nlinarith
  have extract : ∀ {t : ℝ}, (t = y ∨ t = x - y) → ∀ {n : ℕ},
      IsPrimePow n → t < (n : ℝ) → (n : ℝ) ≤ (1 + δ) * t → n.Prime := by
    intro t ht n hp hl hu
    by_contra hn
    have htx : t ≤ x := by rcases ht with rfl | rfl <;> linarith [hy.1, hy.2]
    have hd : 0 < 1 + δ := by linarith
    have hbound := hu.trans (mul_le_mul_of_nonneg_left htx hd.le)
    have hmem := (mem_properPrimePowersLE (mul_nonneg hd.le hx0.le)).2 ⟨hbound, hp, hn⟩
    have hbase : (n : ℝ) / (1 + δ) ≤ t := (div_le_iff₀ hd).2 (by rwa [mul_comm])
    apply hgood
    apply mem_iUnion.mpr
    refine ⟨n, mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    rcases ht with rfl | rfl
    · exact Or.inl ⟨hbase, hl.le⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  let P1 : Finset ℕ := (Finset.Icc 1 ⌊(1 + δ) * y⌋₊).filter (fun p => p.Prime ∧ y < (p : ℝ))
  let P2 : Finset ℕ := (Finset.Icc 1 ⌊(1 + δ) * (x - y)⌋₊).filter (fun q => q.Prime ∧ x - y < (q : ℝ))
  by_cases hP1 : P1.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hP1
    have hpsi1 : psi ((1 + δ) * y) = psi y := by
      apply psi_eq_of_no_interval_prime_power hy0.le (hgrow y hy0.le)
      rintro ⟨n, hpp, hl, hu⟩
      have hp : n.Prime := extract (Or.inl rfl) hpp hl hu
      have hmem : n ∈ P1 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Nat.le_floor_iff (by positivity)).mpr hu⟩, hp, hl⟩
      rw [hP1] at hmem
      exact Finset.notMem_empty n hmem
    rw [hWy, one_mul, hpsi1]
    simp only [sub_self, zero_sub, neg_sq, mul_pow]
    exact le_add_of_nonneg_right (mul_nonneg hWz_pos.le (sq_nonneg _))
  by_cases hP2 : P2.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hP2
    have hpsi2 : psi ((1 + δ) * (x - y)) = psi (x - y) := by
      apply psi_eq_of_no_interval_prime_power hz0.le (hgrow (x - y) hz0.le)
      rintro ⟨n, hpp, hl, hu⟩
      have hp : n.Prime := extract (Or.inr rfl) hpp hl hu
      have hmem : n ∈ P2 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Nat.le_floor_iff (by positivity)).mpr hu⟩, hp, hl⟩
      rw [hP2] at hmem
      exact Finset.notMem_empty n hmem
    rw [hpsi2]
    simp only [sub_self, zero_sub, neg_sq, mul_pow]
    have hstep : δ ^ 2 * y ^ 2 ≤ recenteredWeight x (x - y) * (δ ^ 2 * (x - y) ^ 2) := by
      rw [hWz]
      have h4 : 4 * y * (x - y) ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
      have h16 : 16 * y ^ 2 * (x - y) ^ 2 ≤ x ^ 4 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * y * (x - y)) h4 2
        linarith [show (4 * y * (x - y)) ^ 2 = 16 * y ^ 2 * (x - y) ^ 2 by ring,
          show (x ^ 2) ^ 2 = x ^ 4 by ring]
      have hdiv : y ^ 2 ≤ x ^ 4 / (16 * (x - y) ^ 4) * (x - y) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [sq_nonneg δ]
    exact hstep.trans (le_add_of_nonneg_left (mul_nonneg (by rw [hWy]; norm_num) (sq_nonneg _)))
  -- Both P1 and P2 are nonempty: every sum p + q maps into badSet!
  have hsum_sub : (P1 + P2).image (fun s => (N - s) / 2) ⊆ badSet := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨hpIcc, hpP, hpy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqIcc, hqP, hqz⟩ := Finset.mem_filter.mp hq
    have hp_le : (p : ℝ) ≤ (1 + δ) * y :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hpIcc).2
    have hq_le : (q : ℝ) ≤ (1 + δ) * (x - y) :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hqIcc).2
    have hp_gt2 : 2 < p := by
      have : (2 : ℝ) < (p : ℝ) := by linarith [hy.1]
      exact_mod_cast this
    have hq_gt2 : 2 < q := by
      have : (2 : ℝ) < (q : ℝ) := by linarith [hy.1, hxy_ge]
      exact_mod_cast this
    have hp_odd : Odd p := hpP.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
    have hpq_even : Even (p + q) := hp_odd.add_odd hq_odd
    have hpq_gt : x < ((p + q : ℕ) : ℝ) := by push_cast; linarith
    have hpq_le : ((p + q : ℕ) : ℝ) ≤ (1 + δ) * x := by
      push_cast; linarith
    have h1dx : (1 + δ) * x = (N : ℝ) - 24 := by
      dsimp [x] at hδx ⊢
      linarith
    have hpq_gt_nat : N - 98304 < p + q := by
      have : ((N - 98304 : ℕ) : ℝ) < ((p + q : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simpa [x] using hpq_gt
      exact_mod_cast this
    have hpq_le_nat : p + q ≤ N - 24 := by
      have : ((p + q : ℕ) : ℝ) ≤ ((N - 24 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num; linarith [hpq_le, h1dx]
      exact_mod_cast this
    have hdiff_even : Even (N - (p + q)) := by
      obtain ⟨a, ha⟩ := hNeven
      obtain ⟨b, hb⟩ := hpq_even
      exact ⟨a - b, by omega⟩
    have hm12 : 12 ≤ (N - (p + q)) / 2 := by omega
    have hmhi : (N - (p + q)) / 2 < 49152 := by omega
    by_contra hnb
    obtain ⟨a, ha⟩ := good_repr_of_not_mem_badSet hm12 hmhi hnb
    apply hno
    refine ⟨p, q, hpP, hqP, a, ?_⟩
    obtain ⟨c, hc⟩ := hdiff_even
    omega
  have hsum_inj : Set.InjOn (fun s => (N - s) / 2) ((P1 + P2 : Finset ℕ) : Set ℕ) := by
    intro s1 hs1 s2 hs2 heq
    obtain ⟨p1, hp1, q1, hq1, rfl⟩ := Finset.mem_add.mp hs1
    obtain ⟨p2, hp2, q2, hq2, rfl⟩ := Finset.mem_add.mp hs2
    obtain ⟨hp1Icc, hp1P, hp1y⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hq1Icc, hq1P, hq1z⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hp2Icc, hp2P, hp2y⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hq2Icc, hq2P, hq2z⟩ := Finset.mem_filter.mp hq2
    have hodd : ∀ {p : ℕ}, p.Prime → (2 : ℝ) < (p : ℝ) → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by
        have hp2 : 2 < p := by exact_mod_cast h2
        omega)
    have he1 : Even (p1 + q1) := (hodd hp1P (by linarith [hy.1])).add_odd
      (hodd hq1P (by linarith [hy.1, hxy_ge]))
    have he2 : Even (p2 + q2) := (hodd hp2P (by linarith [hy.1])).add_odd
      (hodd hq2P (by linarith [hy.1, hxy_ge]))
    have hle1 : p1 + q1 ≤ N := by
      have hp_le : (p1 : ℝ) ≤ (1 + δ) * y :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hp1Icc).2
      have hq_le : (q1 : ℝ) ≤ (1 + δ) * (x - y) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hq1Icc).2
      have : ((p1 + q1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast; dsimp [x] at hδx ⊢; linarith
      exact_mod_cast this
    have hle2 : p2 + q2 ≤ N := by
      have hp_le : (p2 : ℝ) ≤ (1 + δ) * y :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hp2Icc).2
      have hq_le : (q2 : ℝ) ≤ (1 + δ) * (x - y) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hq2Icc).2
      have : ((p2 + q2 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast; dsimp [x] at hδx ⊢; linarith
      exact_mod_cast this
    dsimp only at heq
    obtain ⟨k0, hk0⟩ := hNeven
    obtain ⟨k1, hk1⟩ := he1
    obtain ⟨k2, hk2⟩ := he2
    omega
  have hcard_sum : (P1 + P2).card ≤ 227 := by
    calc (P1 + P2).card = ((P1 + P2).image (fun s => (N - s) / 2)).card :=
          (Finset.card_image_of_injOn hsum_inj).symm
      _ ≤ badSet.card := Finset.card_le_card hsum_sub
      _ ≤ 227 := card_badSet_le
  have hcard_P : P1.card + P2.card ≤ 228 := by
    have := card_add_ge P1 P2 hP1 hP2
    omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1dxN : (1 + δ) * x ≤ (N : ℝ) := by dsimp [x] at hδx ⊢; linarith
  have hpsi1_le : psi ((1 + δ) * y) - psi y ≤ (P1.card : ℝ) * Real.log (N : ℝ) :=
    psi_sub_le_prime_card_mul_log hy0.le (hgrow y hy0.le)
      (by nlinarith [hy.2, h1dxN]) hN1 (fun n hpp hl hu => extract (Or.inl rfl) hpp hl hu)
  have hpsi2_le : psi ((1 + δ) * (x - y)) - psi (x - y) ≤ (P2.card : ℝ) * Real.log (N : ℝ) :=
    psi_sub_le_prime_card_mul_log hz0.le (hgrow (x - y) hz0.le)
      (by nlinarith [hy.1, h1dxN]) hN1 (fun n hpp hl hu => extract (Or.inr rfl) hpp hl hu)
  have hlogN_le : Real.log (N : ℝ) ≤ 69.32 := by
    have hNpow : (N : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by exact_mod_cast hNhi
    have h1 := Real.log_le_log (by positivity) hNpow
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  have hcard_PR : (P1.card : ℝ) + (P2.card : ℝ) ≤ 228 := by exact_mod_cast hcard_P
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hsum_psi : (psi ((1 + δ) * y) - psi y) + (psi ((1 + δ) * (x - y)) - psi (x - y)) ≤ 15805 := by
    calc (psi ((1 + δ) * y) - psi y) + (psi ((1 + δ) * (x - y)) - psi (x - y))
        ≤ ((P1.card : ℝ) + (P2.card : ℝ)) * Real.log (N : ℝ) := by linarith
      _ ≤ 228 * 69.32 := mul_le_mul hcard_PR hlogN_le hlogN_nn (by norm_num)
      _ ≤ 15805 := by norm_num
  let u : ℝ := -(psi ((1 + δ) * y) - psi y - δ * y)
  let v : ℝ := -(psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y))
  have huv : (82475 : ℝ) ≤ u + v := by
    dsimp [u, v]
    linarith [hsum_psi, hδx]
  have hcs := weighted_cs_lower (by norm_num : (0 : ℝ) < 1) hWz_pos (by norm_num : (0 : ℝ) ≤ 82475) huv
  have hsq_u : u ^ 2 = (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 := neg_sq _
  have hsq_v : v ^ 2 = (psi ((1 + δ) * (x - y)) - psi (x - y) - δ * (x - y)) ^ 2 := neg_sq _
  rw [hsq_u, hsq_v] at hcs
  rw [hWy]
  refine (le_trans ?_ hcs)
  -- Show δ^2 * y^2 ≤ (1 * Wz / (1 + Wz)) * 82475^2
  let t : ℝ := y / x
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_iff₀ hx0]; linarith [hy.2]
  have hpoly := poly_weight_ineq ht0 ht1
  have h1mt : 1 - t = (x - y) / x := by dsimp [t]; field_simp [hx0.ne']
  have hfrac : 1 * recenteredWeight x (x - y) / (1 + recenteredWeight x (x - y)) =
      1 / (1 + 16 * (1 - t) ^ 4) := by
    rw [hWz, h1mt]
    have hx4 : x ^ 4 ≠ 0 := by positivity
    have hxy4 : (x - y) ^ 4 ≠ 0 := by positivity
    field_simp [hx4, hxy4]
    ring
  rw [hfrac]
  have hinv : 2 * t ^ 2 ≤ 1 / (1 + 16 * (1 - t) ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    exact hpoly
  have hc2 : (1 / 2 : ℝ) * (δ * x) ^ 2 ≤ (82475 : ℝ) ^ 2 := by
    rw [hδx]; norm_num
  have hstep1 : (2 * t ^ 2) * ((1 / 2) * (δ * x) ^ 2) ≤
      (1 / (1 + 16 * (1 - t) ^ 4)) * (82475 : ℝ) ^ 2 :=
    mul_le_mul hinv hc2 (by positivity) (by positivity)
  have hEq : (2 * t ^ 2) * ((1 / 2) * (δ * x) ^ 2) = δ ^ 2 * y ^ 2 := by
    dsimp [t]; field_simp [hx0.ne']
  linarith

/-! ## Section 4: Re-centered energy bound and Fatou passage -/

private lemma recentered_physical_energy_le {ι : Type*} (s : Finset ι) (a ρ : ι → ℂ)
    (hρ : ∀ j ∈ s, (ρ j).re = 1 / 2) {x : ℝ} (hx : 100 ≤ x) :
    (∫ y : ℝ in (x / 100)..x, recenteredWeight x y * ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2) ≤
      (x ^ 2 / 4) * ∑ j ∈ s, ‖a j‖ ^ 2 * ∑ k ∈ s, 4 / (4 + ((ρ j).im - (ρ k).im) ^ 2) := by
  let x₀ : ℝ := x / 2
  have hx0 : 0 < x := by linarith
  have hx₀0 : 0 < x₀ := by dsimp [x₀]; linarith
  let Tlo : ℝ := Real.log (1 / 50)
  let Thi : ℝ := Real.log 2
  have hTlo : Tlo ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hThi : 0 ≤ Thi := Real.log_nonneg (by norm_num)
  have hTlh : Tlo ≤ Thi := hTlo.trans hThi
  let φ (u : ℝ) : ℝ := x₀ * Real.exp u
  let c (u : ℝ) : ℝ := Real.exp (Real.log (φ u) / 2)
  let γ (j : ι) : ℝ := (ρ j).im
  let phase (j : ι) : ℂ := Complex.exp (I * (γ j : ℂ) * (Real.log x₀ : ℝ))
  let b (j : ι) : ℂ := a j * phase j
  let P (y : ℝ) : ℝ := ‖∑ j ∈ s, a j * (y : ℂ) ^ (ρ j)‖ ^ 2
  let Q (y : ℝ) : ℝ := recenteredWeight x y * P y
  let A (u : ℝ) : ℝ := ‖∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u)‖ ^ 2
  let W (u : ℝ) : ℝ := Real.exp (-2 * |u|) * A u
  have hp (u : ℝ) : 0 < φ u := mul_pos hx₀0 (Real.exp_pos _)
  have hc (u : ℝ) : c u ^ 2 = φ u := by
    dsimp only [c]
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log (hp u)]
  have hb (j : ι) : ‖b j‖ = ‖a j‖ := by simp [b, phase, Complex.norm_exp]
  have hP_cont : Continuous P := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (Complex.continuous_ofReal_cpow_const (by rw [hρ j hj]; norm_num))
  have hQ_cont : ContinuousOn Q (Icc (x / 100) x) :=
    (recenteredWeight_continuousOn hx0).mul hP_cont.continuousOn
  have hφ_deriv (u : ℝ) : HasDerivAt φ (φ u) u := (Real.hasDerivAt_exp u).const_mul x₀
  have hφ_lo : φ Tlo = x / 100 := by
    dsimp [φ, x₀, Tlo]; rw [Real.exp_log (by norm_num)]; ring
  have hφ_hi : φ Thi = x := by
    dsimp [φ, x₀, Thi]; rw [Real.exp_log (by norm_num)]; ring
  have hmaps : Set.MapsTo φ (uIcc Tlo Thi) (Icc (x / 100) x) := by
    intro u hu
    rw [uIcc_of_le hTlh] at hu
    have h1 : φ Tlo ≤ φ u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) hx₀0.le
    have h2 : φ u ≤ φ Thi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hx₀0.le
    rw [hφ_lo] at h1; rw [hφ_hi] at h2
    exact ⟨h1, h2⟩
  have hchange := intervalIntegral.integral_comp_mul_deriv' (a := Tlo) (b := Thi)
    (fun u _ => hφ_deriv u)
    (show ContinuousOn φ (uIcc Tlo Thi) from (continuous_const.mul Real.continuous_exp).continuousOn)
    (hQ_cont.mono hmaps.image_subset)
  rw [hφ_lo, hφ_hi] at hchange
  have hmode (u : ℝ) (j : ι) (hj : j ∈ s) :
      (φ u : ℂ) ^ (ρ j) = (c u : ℂ) * phase j * Complex.exp (I * (γ j : ℂ) * u) := by
    have hdecomp : ρ j = 1 / 2 + I * (γ j : ℂ) := by
      apply Complex.ext <;> simp [γ, hρ j hj]
    have hlog : Real.log (φ u) = Real.log x₀ + u := by
      rw [show φ u = x₀ * Real.exp u from rfl,
        Real.log_mul hx₀0.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [c, phase]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp u).ne'), ← Complex.ofReal_log (hp u).le,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hdecomp, hlog]
    congr 1
    push_cast
    ring
  have hpoint (u : ℝ) (_hu : u ∈ uIcc Tlo Thi) : (Q ∘ φ) u * φ u = (x ^ 2 / 4) * W u := by
    have hsum : ∑ j ∈ s, a j * (φ u : ℂ) ^ (ρ j) =
        (c u : ℂ) * ∑ j ∈ s, b j * Complex.exp (I * (γ j : ℂ) * u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hmode u j hj]; dsimp only [b]; ring
    have hPeq : P (φ u) = φ u * A u := by
      dsimp only [P]
      rw [hsum, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.exp_pos _).le, hc]
    change recenteredWeight x (φ u) * P (φ u) * φ u = (x ^ 2 / 4) * (Real.exp (-2 * |u|) * A u)
    rw [hPeq]
    by_cases hu0 : u ≤ 0
    · have hφ_le : φ u ≤ x / 2 := by
        have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
        dsimp [φ, x₀]; nlinarith
      rw [recenteredWeight_of_le_half (hp u) hφ_le, one_mul, abs_of_nonpos hu0]
      have hexp2 : Real.exp (-2 * -u) = Real.exp u * Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      dsimp only [φ, x₀]; ring
    · have hu0' : 0 ≤ u := le_of_not_ge hu0
      have hφ_ge : x / 2 ≤ φ u := by
        have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu0'
        dsimp [φ, x₀]; nlinarith
      rw [recenteredWeight_of_ge_half hx0 hφ_ge, abs_of_nonneg hu0']
      have hexp2 : Real.exp (-2 * u) = (Real.exp u * Real.exp u)⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      rw [hexp2]
      dsimp only [φ, x₀]
      have heu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      field_simp [hx0.ne', heu]
      ring
  have hwi : Integrable W := exp_abs_energy_integrable s b γ
  change (∫ y : ℝ in (x / 100)..x, Q y) ≤ _
  calc (∫ y : ℝ in (x / 100)..x, Q y)
      = ∫ u in Tlo..Thi, (Q ∘ φ) u * φ u := hchange.symm
    _ = ∫ u in Tlo..Thi, (x ^ 2 / 4) * W u := intervalIntegral.integral_congr hpoint
    _ = (x ^ 2 / 4) * (∫ u in Tlo..Thi, W u) := intervalIntegral.integral_const_mul _ _
    _ ≤ (x ^ 2 / 4) * (∫ u : ℝ, W u) := by
      rw [intervalIntegral.integral_of_le hTlh]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hwi
        (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
        (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hb, γ, W, A] using exp_abs_energy_le s b γ

private lemma increment_spectral_sum_gen {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {δ : ℝ}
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

private lemma recentered_smoothedZeroPolynomial_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {x δ η : ℝ} (hx : 1100000000000000000 ≤ x)
    (hd : 0 < δ) (hu : δ ≤ 1 / 10000000000000) (hTle : 2.0001 / δ ≤ x)
    (hη : 0 < η) (hη' : η ≤ 1 / 1000) :
    (∫ y : ℝ in (x / 100)..x, recenteredWeight x y * ‖smoothedZeroPolynomial S δ η y‖ ^ 2) ≤
      2.23 * δ * (Real.log x) ^ 2 * (x ^ 2 / 4) := by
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
  have hφ := recentered_physical_energy_le C a (fun i => i.1) hrC (by linarith : 100 ≤ x)
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := Finset.sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i ∈ C) : ‖a i‖ ^ 2 ≤ 1.001 ^ 2 * A i ^ 2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖ ^ 2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001 : ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs := increment_spectral_sum_gen C (fun i => i.1.im) hd hu
    (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
  change (∑ i ∈ C, A i ^ 2 * w i) ≤ _ at hs
  have hlog0 : 0 ≤ Real.log (2.0001 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hlog_le : Real.log (2.0001 / δ) ≤ Real.log x :=
    Real.log_le_log (by positivity) hTle
  have hb : (∑ i ∈ C, ‖a i‖ ^ 2 * w i) ≤ 1.001 ^ 2 * (2.22 * δ * (Real.log x) ^ 2) := calc
    _ ≤ ∑ i ∈ C, 1.001 ^ 2 * (A i ^ 2 * w i) := Finset.sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog0 hlog_le 2) (by positivity))) (by positivity)
  change _ ≤ (x ^ 2 / 4) * (∑ i ∈ C, ‖a i‖ ^ 2 * w i) at hφ
  apply hφ.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log x))) (show (0 : ℝ) ≤ x ^ 2 / 4 by positivity)]

private lemma integral_le_of_ae_limit_majorant_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f l : α → ℝ) (g : ℕ → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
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

private lemma recentered_local_psi_moment {x δ : ℝ}
    (hx : 1100000000000000000 ≤ x) (hδ : 0 < δ) (hδx : δ * x = 98280)
    (hlogx : Real.log x ≤ 69.32)
    (P : ℕ → ℝ → ℂ) (L : ℝ → ℂ) (hcont : ∀ n, Continuous (P n))
    (hpoly : ∀ n, (∫ y : ℝ in (x / 100)..x, recenteredWeight x y * ‖P n y‖ ^ 2) ≤
      2.23 * δ * (Real.log x) ^ 2 * (x ^ 2 / 4))
    (hlocal : ∀ᵐ y ∂volume.restrict (Icc (x / 100) x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((psi ((1 + δ) * y) - psi y - δ * y : ℝ) : ℂ) + L y‖ ≤ 0.5 * (Real.log x) ^ 2) :
    (∫ y : ℝ in (x / 100)..x,
      recenteredWeight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) ≤
      0.74 * δ * x ^ 2 * (Real.log x) ^ 2 := by
  let e : ℝ := 0.5 * (Real.log x) ^ 2
  let t : ℝ := x / 100
  let m := volume.restrict (Ioc t x)
  let E (y : ℝ) : ℝ := psi ((1 + δ) * y) - psi y - δ * y
  let K (y : ℝ) : ℝ := recenteredWeight x y
  let G (n : ℕ) (y : ℝ) : ℝ := K y * (1.14 * ‖P n y‖ ^ 2 + 8.2 * e ^ 2)
  let major (y : ℝ) : ℝ := K y * (1.14 * ‖L y‖ ^ 2 + 8.2 * e ^ 2)
  let A : ℝ := δ * x ^ 2 * (Real.log x) ^ 2
  have hx0 : 0 < x := by linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK_cont : ContinuousOn K (uIcc t x) := by
    rw [uIcc_of_le htx]; exact recenteredWeight_continuousOn hx0
  have hK_nn : ∀ y ∈ Ioc t x, 0 ≤ K y := fun y hy =>
    recenteredWeight_nonneg (by dsimp [t] at hy; linarith [hy.1])
  have hK_le1 : ∀ y : ℝ, K y ≤ 1 := fun y => recenteredWeight_le_one x y
  have hG_int (n : ℕ) : IntervalIntegrable (G n) volume t x := by
    have h1 : ContinuousOn (fun y => 1.14 * ‖P n y‖ ^ 2 + 8.2 * e ^ 2) (uIcc t x) :=
      (((hcont n).norm.pow 2).const_mul 1.14 |>.add continuous_const).continuousOn
    exact (hK_cont.mul h1).intervalIntegrable
  have hE2_int : IntervalIntegrable (fun y => K y * E y ^ 2) volume t x :=
    (psi_increment_sq_intervalIntegrable δ t x).continuousOn_mul hK_cont
  have hpen : 8.2 * e ^ 2 * x ≤ 0.104 * A := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlog2 : (Real.log x) ^ 2 ≤ 4806 := by nlinarith
    have h1 : 8.2 * (0.25 * (Real.log x) ^ 2) ≤ 0.104 * 98280 := by nlinarith
    have h2 : 8.2 * e ^ 2 * x = (8.2 * (0.25 * (Real.log x) ^ 2)) * ((Real.log x) ^ 2 * x) := by
      dsimp [e]; ring
    have h3 : 0.104 * A = (0.104 * 98280) * ((Real.log x) ^ 2 * x) := by
      dsimp [A]
      calc 0.104 * (δ * x ^ 2 * (Real.log x) ^ 2)
          = 0.104 * (δ * x) * ((Real.log x) ^ 2 * x) := by ring
        _ = (0.104 * 98280) * ((Real.log x) ^ 2 * x) := by rw [hδx]
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 0.74 * A := by
    change (∫ y in Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have h1_int : IntervalIntegrable (fun y => 1.14 * (K y * ‖P n y‖ ^ 2)) volume t x :=
      ((hK_cont.mul ((hcont n).norm.pow 2).continuousOn).const_mul 1.14).intervalIntegrable
    have h2_int : IntervalIntegrable (fun y => K y * (8.2 * e ^ 2)) volume t x :=
      (hK_cont.mul continuousOn_const).intervalIntegrable
    have hG_eq : G n = fun y => 1.14 * (K y * ‖P n y‖ ^ 2) + K y * (8.2 * e ^ 2) := by
      funext y; dsimp [G]; ring
    rw [hG_eq, intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul]
    have hpart2 : (∫ y in t..x, K y * (8.2 * e ^ 2)) ≤ 8.2 * e ^ 2 * x := by
      have hle : (∫ y in t..x, K y * (8.2 * e ^ 2)) ≤ ∫ _y in t..x, (8.2 * e ^ 2) := by
        refine intervalIntegral.integral_mono_on htx h2_int intervalIntegrable_const fun y _ => ?_
        have := mul_le_mul_of_nonneg_right (hK_le1 y) (by positivity : 0 ≤ 8.2 * e ^ 2)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      nlinarith [show 0 ≤ 8.2 * e ^ 2 by positivity]
    have hpart1 : 1.14 * (∫ y in t..x, K y * ‖P n y‖ ^ 2) ≤ 0.63555 * A := by
      have h := hpoly n
      have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1.14)
      dsimp [A, K, t] at hmul ⊢
      linarith
    linarith
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧ K y * E y ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal, ae_restrict_mem measurableSet_Ioc] with y hy hyIoc
    refine ⟨tendsto_const_nhds.mul (((hy.1.norm.pow 2).const_mul (1.14 : ℝ)).add_const _), ?_⟩
    have htri : |E y| ≤ ‖L y‖ + e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖ + ‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [show ‖((E y : ℝ) : ℂ) + L y‖ ≤ e from hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    have hquad : E y ^ 2 ≤ 1.14 * ‖L y‖ ^ 2 + 8.2 * e ^ 2 := by
      nlinarith [hs, sq_nonneg (7 * ‖L y‖ - 50 * e)]
    exact mul_le_mul_of_nonneg_left hquad (hK_nn y hyIoc)
  have hFatou := integral_le_of_ae_limit_majorant_local (fun y => K y * E y ^ 2) major G
    (B := 0.74 * A) (by positivity) hE2_int.1
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact mul_nonneg (hK_nn y hy) (sq_nonneg _))
    (fun n => (hG_int n).1)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact mul_nonneg (hK_nn y hy) (by positivity))
    hbound hlim
  change (∫ y in t..x, K y * E y ^ 2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  exact hFatou.trans_eq (by dsimp [A]; ring)

end Conjectures.Cuts.Taskb18fe2e97da9f0452fa7b8c1_v4

/-! ## Section 5: Main Theorem -/

open MeasureTheory Set Chebyshev GoldbachShortInterval Conjectures.Cuts.Taskb18fe2e97da9f0452fa7b8c1_v4

theorem Conjectures.Cuts.Taskb18fe2e97da9f0452fa7b8c1 :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → x2 ≤ (2 : ℕ) ^ (100 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  intro hGRH N hNlo hNhi hNeven
  have hRH : RiemannHypothesis := riemannHypothesis_of_dirichletGRH hGRH
  by_contra hno
  let x : ℝ := (N : ℝ) - 98304
  let δ : ℝ := 98280 / x
  let η : ℝ := 1 / (4 * x)
  have hN_ge : 18000000000000000000000 ≤ N := by omega
  have hx_ge : (17000000000000000000000 : ℝ) ≤ x := by
    have hNR : (18000000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    dsimp [x]; linarith
  have hx11 : (1100000000000000000 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_small : δ ≤ 1 / 10000000000000 := by
    dsimp [δ]; rw [div_le_iff₀ hx0]; linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδx : δ * x = 98280 := by dsimp [δ]; field_simp [hx0.ne']
  have hTle : 2.0001 / δ ≤ x := by
    rw [div_le_iff₀ hδ0, mul_comm, hδx]; norm_num
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 / 1000 := by
    dsimp [η]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlogx : Real.log x ≤ 69.32 := by
    have hNpow : (N : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by exact_mod_cast hNhi
    have hxN : x ≤ (N : ℝ) := by dsimp [x]; linarith
    have h1 := Real.log_le_log hx0 (hxN.trans hNpow)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  -- Upper bound from re-centered smoothed explicit formula energy
  obtain ⟨u, v, hul, hvl, hu, hv, hsafe, hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  have hlocal := smoothedZeroPolynomial_ae_input hRH hx11 hδ0.le hδ1
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hδ0.le (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hδ0.le (show 1 ≤ y by linarith [hy.1])).2)
  have hupper :
      (∫ y : ℝ in (x / 100)..x,
        recenteredWeight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) ≤
      0.74 * δ * x ^ 2 * (Real.log x) ^ 2 := by
    apply recentered_local_psi_moment hx11 hδ0 hδx hlogx
      (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
    · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
        (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
    · intro n
      apply recentered_smoothedZeroPolynomial_energy hRH (S n) _ hx11 hδ0 hδ_small hTle hη hη'
      intro ρ hρ
      obtain ⟨hr, _, _, hz⟩ := mem_smoothedZeroCut.mp hρ
      exact ⟨by linarith, by linarith, hz⟩
    · exact hlocal
  -- Lower bound from reflected_second_moment_lower_off_set + pointwise_pair_lower_off_cover
  let C : Set ℝ := primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ
  let e (y : ℝ) : ℝ := Real.sqrt (recenteredWeight x y) * (psi ((1 + δ) * y) - psi y - δ * y)
  have he_sq : ∀ y ∈ Icc (x / 100) x,
      (e y) ^ 2 = recenteredWeight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 := by
    intro y hy
    dsimp [e]
    rw [mul_pow, Real.sq_sqrt (recenteredWeight_nonneg (by linarith [hy.1]))]
  have he_int : IntervalIntegrable (fun y => (e y) ^ 2) volume (x / 100) x := by
    have hK_cont : ContinuousOn (recenteredWeight x) (uIcc (x / 100) x) := by
      rw [uIcc_of_le (by linarith)]; exact recenteredWeight_continuousOn hx0
    have h1 := (psi_increment_sq_intervalIntegrable δ (x / 100) x).continuousOn_mul hK_cont
    refine h1.congr fun y hy => ?_
    rw [uIoc_of_le (by linarith)] at hy
    exact (he_sq y ⟨hy.1.le, hy.2⟩).symm
  have hC_comp : IsCompact C := primePowerCover_isCompact _ x δ
  have hlower := reflected_second_moment_lower_off_set e x δ hx0.le C hC_comp.measurableSet
    hC_comp.measure_lt_top.ne he_int (fun y hy hyC => by
      have hpair := pointwise_pair_lower_off_cover hNlo hNhi hNeven hno y hy hyC
      have hy_in : y ∈ Icc (x / 100) x := ⟨hy.1, by linarith [hy.2]⟩
      have hz_in : x - y ∈ Icc (x / 100) x := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [he_sq y hy_in, he_sq (x - y) hz_in]
      exact hpair)
  have hint_eq : (∫ y in (x / 100)..x, (e y) ^ 2) =
      ∫ y in (x / 100)..x, recenteredWeight x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact he_sq y hy
  rw [hint_eq] at hlower
  -- Bound volume.real C ≤ 0.0001 * x
  have hvol : volume.real C ≤ 0.0001 * x := by
    have h1 : volume.real C ≤ 2 * δ * x * ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) :=
      proper_power_cover_volume_le hx0.le hδ0.le
    have hsub : properPrimePowersLE ((1 + δ) * x) ⊆ properPrimePowersLE (2 * x) := by
      intro n hn
      have hmem := (mem_properPrimePowersLE (by positivity)).mp hn
      exact (mem_properPrimePowersLE (by positivity)).mpr ⟨by nlinarith [hmem.1], hmem.2.1, hmem.2.2⟩
    have hcard : ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) ≤ 6 * Real.sqrt x := by
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_properPrimePowersLE_two_mul hx0.le)
    have hsqx_ge : (100000000000 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
    have hsqx_le : 12 * 98280 * Real.sqrt x ≤ 0.0001 * x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      nlinarith
    calc volume.real C ≤ 2 * δ * x * (6 * Real.sqrt x) :=
          h1.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
      _ = 12 * (δ * x) * Real.sqrt x := by ring
      _ = 12 * 98280 * Real.sqrt x := by rw [hδx]
      _ ≤ 0.0001 * x := hsqx_le
  -- Combine lower and upper bounds for contradiction!
  have hlog_sq : (Real.log x) ^ 2 ≤ 4806 := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    nlinarith
  have hdx2 : 0 < δ * x ^ 2 := by positivity
  have hRHS : 0.74 * δ * x ^ 2 * (Real.log x) ^ 2 ≤ 3557 * (δ * x ^ 2) := by
    have : 0.74 * (Real.log x) ^ 2 ≤ 3557 := by linarith
    nlinarith
  have hLHS : 4000 * (δ * x ^ 2) ≤
      δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 100 : ℝ) ^ 3) - δ ^ 2 * (x / 2) ^ 2 * volume.real C := by
    have hpen : δ ^ 2 * (x / 2) ^ 2 * volume.real C ≤ δ ^ 2 * (x / 2) ^ 2 * (0.0001 * x) :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    have hmain : δ ^ 2 * x ^ 3 = 98280 * (δ * x ^ 2) := by
      calc δ ^ 2 * x ^ 3 = (δ * x) * (δ * x ^ 2) := by ring
        _ = 98280 * (δ * x ^ 2) := by rw [hδx]
    nlinarith [hpen, hmain]
  linarith [hlower, hupper, hLHS, hRHS]

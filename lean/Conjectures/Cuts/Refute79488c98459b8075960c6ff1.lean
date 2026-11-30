import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.TwinPrimes.PositiveProduct
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.Cuts.Task384f96fed86c001313e32e28
import Conjectures.Cuts.Task41287dcb348940361406fd06

namespace Conjectures.Cuts.Refute79488c98459b8075960c6ff1_aux

open Finset Filter
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

noncomputable section

private def win (X : ℕ) : Finset ℕ :=
  {n ∈ Finset.range (2 * X + 1) | X < n ∧ 50 * n < 51 * X}

private def winLen (X : ℕ) : ℕ := (51 * X - 1) / 50 - X

private def coeff (d : ℕ) : ℝ :=
  -((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ)

private def cutA (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊

private def cutD (X : ℕ) : ℕ := ⌊Real.sqrt (X : ℝ) / Real.log (2 + (X : ℝ)) ^ 5⌋₊

private def shortSum (X : ℕ) : ℝ :=
  (∑ p ∈ win X with Nat.Prime p,
    Real.log (p : ℝ) * {d ∈ (p + 2).divisors | d ≤ cutA X}.sum coeff) / (X : ℝ)

private def midSum (X : ℕ) : ℝ :=
  (∑ p ∈ win X with Nat.Prime p,
    Real.log (p : ℝ) * {d ∈ (p + 2).divisors | cutA X < d ∧ d ≤ cutD X}.sum coeff) / (X : ℝ)

private def tailSum (X : ℕ) : ℝ :=
  (∑ p ∈ win X with Nat.Prime p,
    Real.log (p : ℝ) * {d ∈ (p + 2).divisors | cutA X < d ∧ cutD X < d}.sum coeff) / (X : ℝ)

private def totalSum (X : ℕ) : ℝ :=
  (∑ p ∈ win X with Nat.Prime p,
    Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) / (X : ℝ)

private def twinCount (X : ℕ) : ℕ :=
  ((win X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card

private lemma win_eq_Ico {X : ℕ} (hX : 1 ≤ X) :
    win X = Finset.Ico (X + 1) ((X + 1) + winLen X) := by
  ext n
  simp only [win, winLen, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have h1 : X ≤ (51 * X - 1) / 50 := by omega
  constructor
  · rintro ⟨_, hXn, h50⟩
    have hle : n ≤ (51 * X - 1) / 50 := by omega
    omega
  · rintro ⟨hlow, hhigh⟩
    have hle : n ≤ (51 * X - 1) / 50 := by omega
    have h50 : 50 * n ≤ 51 * X - 1 := by
      have hm := Nat.mul_le_mul_left 50 hle
      have hd := Nat.mul_div_le (51 * X - 1) 50
      omega
    omega

private lemma card_win_eq {X : ℕ} (hX : 1 ≤ X) : (win X).card = winLen X := by
  rw [win_eq_Ico hX, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma winLen_le {X : ℕ} (hX : 1 ≤ X) : (winLen X : ℝ) ≤ (X : ℝ) / 50 := by
  have h50 : 50 * winLen X ≤ X := by
    unfold winLen
    have h1 : X ≤ (51 * X - 1) / 50 := by omega
    have hd := Nat.mul_div_le (51 * X - 1) 50
    omega
  have h50R : (50 : ℝ) * (winLen X : ℝ) ≤ (X : ℝ) := by exact_mod_cast h50
  linarith

private lemma divisor_split_three (n A D : ℕ) :
    {d ∈ n.divisors | d ≤ A}.sum coeff +
      {d ∈ n.divisors | A < d ∧ d ≤ D}.sum coeff +
      {d ∈ n.divisors | A < d ∧ D < d}.sum coeff =
      ArithmeticFunction.vonMangoldt n := by
  have hm : (∑ d ∈ n.divisors, coeff d) = ArithmeticFunction.vonMangoldt n := by
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
    change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
      -ArithmeticFunction.vonMangoldt n at h
    unfold coeff
    simpa [Finset.sum_neg_distrib] using congrArg Neg.neg h
  have h1 : {d ∈ n.divisors | d ≤ A}.sum coeff + {d ∈ n.divisors | A < d}.sum coeff =
      ∑ d ∈ n.divisors, coeff d := by
    simpa only [not_le] using
      Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ A) coeff
  have h2 : {d ∈ n.divisors | A < d ∧ d ≤ D}.sum coeff +
      {d ∈ n.divisors | A < d ∧ D < d}.sum coeff =
      {d ∈ n.divisors | A < d}.sum coeff := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (n.divisors.filter (fun d => A < d)) (fun d => d ≤ D) coeff
    have hf1 : (n.divisors.filter (fun d => A < d)).filter (fun d => d ≤ D) =
        n.divisors.filter (fun d => A < d ∧ d ≤ D) := by
      ext d; simp [Finset.mem_filter, and_assoc]
    have hf2 : (n.divisors.filter (fun d => A < d)).filter (fun d => ¬ d ≤ D) =
        n.divisors.filter (fun d => A < d ∧ D < d) := by
      ext d; simp [Finset.mem_filter, and_assoc, not_le]
    rw [hf1, hf2] at hsplit
    exact hsplit
  linarith

private lemma sum_decomp (X : ℕ) : shortSum X + midSum X + tailSum X = totalSum X := by
  unfold shortSum midSum tailSum totalSum
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add, ← mul_add, divisor_split_three (p + 2) (cutA X) (cutD X)]

private lemma eventually_short_pos : ∀ᶠ X : ℕ in atTop, (0 : ℝ) < shortSum X := by
  have hlim := Conjectures.TwinPrimes.UnconditionalShort
  have hpos := Conjectures.TwinPrimes.PositiveProduct
  dsimp only at hlim hpos
  have hpos' : (0 : ℝ) < 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) / 50 := by
    positivity
  have hev := hlim.eventually (Ioi_mem_nhds hpos')
  filter_upwards [hev] with X hX
  exact hX

private lemma eventually_mid_gt : ∀ᶠ X : ℕ in atTop, -(1 / 100 : ℝ) < midSum X := by
  have hlim := Conjectures.Cuts.Task384f96fed86c001313e32e28
  dsimp only at hlim
  have hev := hlim.eventually (Ioi_mem_nhds (by norm_num : -(1 / 100 : ℝ) < 0))
  filter_upwards [hev] with X hX
  exact hX

private lemma eventually_total_le :
    ∀ᶠ X : ℕ in atTop,
      totalSum X ≤ (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) + 1 / 100 := by
  obtain ⟨N₀, hN₀⟩ := Conjectures.Cuts.Task41287dcb348940361406fd06 (1 / 100) (by norm_num)
  filter_upwards [eventually_ge_atTop (max N₀ 3)] with X hX
  have hXN₀ : N₀ ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hpp := hN₀ X hXN₀
  have hsplit :
      (∑ p ∈ (win X).filter Nat.Prime,
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) =
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) +
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have htwin_eq :
      ((win X).filter Nat.Prime).filter (fun p => Nat.Prime (p + 2)) =
      (win X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) := by
    ext p; simp [Finset.mem_filter, and_assoc]
  have hpart1 :
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) ≤
      (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    rw [htwin_eq]
    calc
      (∑ p ∈ (win X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
          Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2))
        ≤ ∑ _p ∈ (win X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
            (Real.log (2 * (X : ℝ))) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpW, hpP, hp2P⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, hXp, h50⟩ := Finset.mem_filter.mp hpW
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp2P, sq]
          have hp_le : (p : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * X)
          have hp2_le : ((p + 2 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
            exact_mod_cast (by omega : p + 2 ≤ 2 * X)
          have hl1 : Real.log (p : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hpP.pos) hp_le
          have hl2 : Real.log ((p + 2 : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hp2P.pos) hp2_le
          have hl2_nn : 0 ≤ Real.log ((p + 2 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hp2P.one_le)
          have hlX_nn : 0 ≤ Real.log (2 * (X : ℝ)) := by
            have hX3R : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
            exact Real.log_nonneg (by linarith)
          exact mul_le_mul hl1 hl2 hl2_nn hlX_nn
      _ = (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
          unfold twinCount
          rw [Finset.sum_const, nsmul_eq_mul]
  have hpart2 :
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) ≤
      (1 / 100 : ℝ) * (X : ℝ) := by
    have hsub : ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)) ⊆
        (Finset.Ioc X (2 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))) := by
      intro p hp
      obtain ⟨hp1, hnp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpW, hpP⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, hXp, h50⟩ := Finset.mem_filter.mp hpW
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hXp, by omega⟩, ?_⟩
      intro hboth
      exact hnp2 hboth.2
    have hcongr :
        (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
          Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) =
        ∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
          ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpP : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
    rw [hcongr]
    calc
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
          ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 2))
        ≤ ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2))),
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ (1 / 100 : ℝ) * (X : ℝ) := hpp
  unfold totalSum
  rw [hsplit]
  have hsum :
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => Nat.Prime (p + 2)),
          Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) +
      (∑ p ∈ ((win X).filter Nat.Prime).filter (fun p => ¬ Nat.Prime (p + 2)),
          Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) ≤
      (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 + (1 / 100 : ℝ) * (X : ℝ) := by
    exact add_le_add hpart1 hpart2
  calc
    _ ≤ ((twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 + (1 / 100 : ℝ) * (X : ℝ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right hsum hXpos.le
    _ = (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) + 1 / 100 := by
      rw [add_div, mul_div_cancel_right₀ _ hXpos.ne']

private def twinSieve (X z : ℕ) : BoundingSieve :=
  PrimePairSieve.imageSieve (win X) (fun n => n * (n + 2)) (primorial z)
    (squarefree_primorial z)
    (goldbachSieveDensity 2)
    (goldbachSieveDensity_isMultiplicative 2)
    (fun p hp _ => goldbachSieveDensity_prime_pos 2 p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one 2 p hp (fun _ => dvd_refl 2))

private lemma twin_root_card_eq (d : ℕ) [NeZero d] :
    (Finset.univ.filter (fun x : ZMod d => x * (x + (2 : ZMod d)) = 0)).card =
      goldbachSieveRootCount 2 d := by
  classical
  rw [goldbachSieveRootCount_eq_filter_card 2 d]
  apply Finset.card_bij (fun x _ => -x)
  · intro x hx
    have h0 : x * (x + (2 : ZMod d)) = 0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Nat.cast_ofNat]
    have heq : (-x) * ((2 : ZMod d) - (-x)) = -(x * (x + (2 : ZMod d))) := by ring
    rw [heq, h0, neg_zero]
  · intro x₁ _ x₂ _ h
    exact neg_inj.mp h
  · intro y hy
    have h0 : y * ((2 : ZMod d) - y) = 0 := by
      simpa only [Nat.cast_ofNat] using (Finset.mem_filter.mp hy).2
    refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg y⟩
    have heq : (-y) * ((-y) + (2 : ZMod d)) = -(y * ((2 : ZMod d) - y)) := by ring
    rw [heq, h0, neg_zero]

private lemma twinSieve_rem_le {X z d : ℕ} (hX : 1 ≤ X) [NeZero d] :
    |(twinSieve X z).rem d| ≤ (goldbachSieveRootCount 2 d : ℝ) := by
  classical
  unfold twinSieve
  rw [PrimePairSieve.imageSieve_rem, card_win_eq hX, win_eq_Ico hX]
  have hfilter :
      (Finset.Ico (X + 1) ((X + 1) + winLen X)).filter (fun n => d ∣ n * (n + 2)) =
      (Finset.Ico (X + 1) ((X + 1) + winLen X)).filter
        (fun n : ℕ => (n : ZMod d) * ((n : ZMod d) + (2 : ZMod d)) = 0) := by
    apply Finset.filter_congr
    intro n _
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  rw [hfilter]
  have hdisc := zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * (x + (2 : ZMod d)) = 0) (X + 1) (winLen X)
  rw [twin_root_card_eq d] at hdisc
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using hdisc

private lemma twinSieve_rem_lcm_le {X z : ℕ} (hX : 1 ≤ X)
    (a : ℕ) (ha : a ∈ (primorial z).divisors)
    (b : ℕ) (hb : b ∈ (primorial z).divisors) :
    |(twinSieve X z).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha2 := goldbachSieveRootCount_le_two_pow 2 a
    ((squarefree_primorial z).squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow 2 b
    ((squarefree_primorial z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    |(twinSieve X z).rem (Nat.lcm a b)|
      ≤ (goldbachSieveRootCount 2 (Nat.lcm a b) : ℝ) := twinSieve_rem_le hX
    _ ≤ (goldbachSieveRootCount 2 a : ℝ) * (goldbachSieveRootCount 2 b : ℝ) := by
      exact_mod_cast goldbachSieveRootCount_lcm_le 2 a b
    _ ≤ (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
      exact_mod_cast Nat.mul_le_mul ha2 hb2

private lemma twinSieve_normalizer_eq (X z : ℕ) :
    SelbergOptimal.normalizer (twinSieve X z) z =
      GoldbachSelberg.denominator 2 (primorial z) z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply Finset.sum_congr rfl
  intro d _
  rw [BoundingSieve.selbergTerms_apply]
  rfl

private lemma twinCount_selberg_le {X z : ℕ} (hX : 1 ≤ X) (hz : 1 ≤ z) (hzX : z ≤ X) :
    (twinCount X : ℝ) ≤
      (X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z +
      (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  have hsub : (win X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) ⊆
      (win X).filter (fun n => (primorial z).Coprime (n * (n + 2))) := by
    intro p hp
    obtain ⟨hpW, hpP, hp2P⟩ := Finset.mem_filter.mp hp
    have hXp : X < p := (Finset.mem_filter.mp hpW).2.1
    have hnd1 : ¬ (p ∣ primorial z) := by
      intro hd
      have hmem : p ∈ (primorial z).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hd, primorial_ne_zero z⟩
      rw [primeFactors_primorial] at hmem
      have hle := (Nat.mem_primesLE.mp hmem).1
      omega
    have hnd2 : ¬ (p + 2 ∣ primorial z) := by
      intro hd
      have hmem : p + 2 ∈ (primorial z).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp2P, hd, primorial_ne_zero z⟩
      rw [primeFactors_primorial] at hmem
      have hle := (Nat.mem_primesLE.mp hmem).1
      omega
    refine Finset.mem_filter.mpr ⟨hpW, ?_⟩
    exact ((hpP.coprime_iff_not_dvd.mpr hnd1).symm).mul_right
      ((hp2P.coprime_iff_not_dvd.mpr hnd2).symm)
  have hcard : (twinCount X : ℝ) ≤ (twinSieve X z).siftedSum := by
    unfold twinSieve
    rw [PrimePairSieve.imageSieve_siftedSum]
    exact_mod_cast Finset.card_le_card hsub
  have hsieve := SelbergOptimal.siftedSum_le_log_error (twinSieve X z) hz
    (fun a ha b hb => twinSieve_rem_lcm_le hX a ha b hb)
  rw [twinSieve_normalizer_eq] at hsieve
  have hmass : (twinSieve X z).totalMass = (winLen X : ℝ) := by
    change ((win X).card : ℝ) = (winLen X : ℝ)
    rw [card_win_eq hX]
  rw [hmass] at hsieve
  have hDpos : 0 < GoldbachSelberg.denominator 2 (primorial z) z :=
    GoldbachSelberg.denominator_pos 2 (primorial z) (dvd_refl 2) (squarefree_primorial z) hz
  have hdiv : (winLen X : ℝ) / GoldbachSelberg.denominator 2 (primorial z) z ≤
      (X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z :=
    div_le_div_of_nonneg_right (winLen_le hX) hDpos.le
  linarith

private def gTerm (d : ℕ) : ℝ :=
  goldbachSieveDensity 2 d * ∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity 2 p)⁻¹

private lemma gTerm_eq_prod {d : ℕ} (hd : Squarefree d) :
    gTerm d = ∏ p ∈ d.primeFactors, (if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2)) := by
  unfold gTerm
  have hprimes : ∀ p ∈ d.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hd_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have hdens : goldbachSieveDensity 2 d = ∏ p ∈ d.primeFactors, goldbachSieveDensity 2 p := by
    conv_lhs => rw [← hd_eq]
    exact (goldbachSieveDensity_isMultiplicative 2).map_prod_of_prime d.primeFactors hprimes
  rw [hdens, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpP := hprimes p hp
  rw [goldbachSieveDensity_prime 2 p hpP]
  by_cases hp2 : p = 2
  · subst hp2
    norm_num
  · have hnd : ¬ (p ∣ 2) := by
      intro hd2
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      have h2le := hpP.two_le
      omega
    have hpR : (2 : ℝ) < (p : ℝ) := by
      have h2le := hpP.two_le
      exact_mod_cast (by omega : 2 < p)
    simp only [hp2, hnd, ↓reduceIte]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp

private lemma gTerm_nonneg {d : ℕ} (hd : Squarefree d) : 0 ≤ gTerm d := by
  rw [gTerm_eq_prod hd]
  apply Finset.prod_nonneg
  intro p hp
  split_ifs with hp2
  · norm_num
  · have hpP := Nat.prime_of_mem_primeFactors hp
    have h2le := hpP.two_le
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    positivity

private lemma gTerm_odd_eq {d : ℕ} (hd : Squarefree d) (hodd : Odd d) :
    gTerm d = ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 2)) := by
  rw [gTerm_eq_prod hd]
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p ≠ 2 := by
    intro h2
    subst h2
    have hd2 : 2 ∣ d := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd2)
  simp [hne]

private lemma gTerm_two_mul {d : ℕ} (hd : Squarefree d) (hodd : Odd d) :
    Squarefree (2 * d) ∧ gTerm (2 * d) = gTerm d := by
  have hnd2 : ¬ (2 ∣ d) := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hnd2
  have hsq : Squarefree (2 * d) := (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hd⟩
  refine ⟨hsq, ?_⟩
  rw [gTerm_eq_prod hsq, gTerm_eq_prod hd]
  have hd0 : d ≠ 0 := hd.ne_zero
  have hpf : (2 * d).primeFactors = insert 2 d.primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hd0, Nat.Prime.primeFactors Nat.prime_two]
    ext q
    simp
  have hnot : 2 ∉ d.primeFactors := fun h => hnd2 (Nat.dvd_of_mem_primeFactors h)
  rw [hpf, Finset.prod_insert hnot]
  simp

private lemma denom_ge_two_mul_odd (z : ℕ) :
    2 * ∑ d ∈ (Finset.Icc 1 (z / 2)).filter (fun d => Squarefree d ∧ Odd d), gTerm d ≤
      GoldbachSelberg.denominator 2 (primorial z) z := by
  classical
  rw [GoldbachSelberg.denominator_primorial 2 z, ← Finset.sum_filter]
  let Sodd := (Finset.Icc 1 (z / 2)).filter (fun d => Squarefree d ∧ Odd d)
  let Seven := Sodd.image (fun d => 2 * d)
  have hdisj : Disjoint Sodd Seven := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hodd : Odd m := (Finset.mem_filter.mp hm1).2.2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm2
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨d, by ring⟩
  have hsub : Sodd ∪ Seven ⊆ (Finset.Icc 1 z).filter Squarefree := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨hmI, hsq, _⟩ := Finset.mem_filter.mp hm1
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hsq⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm2
      obtain ⟨hdI, hsq, hodd⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hdI
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (gTerm_two_mul hsq hodd).1⟩
  have heven_sum : (∑ m ∈ Seven, gTerm m) = ∑ d ∈ Sodd, gTerm d := by
    unfold Seven
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨_, hsq, hodd⟩ := Finset.mem_filter.mp hd
    exact (gTerm_two_mul hsq hodd).2
  have hsum_union : (∑ m ∈ Sodd ∪ Seven, gTerm m) = 2 * ∑ d ∈ Sodd, gTerm d := by
    rw [Finset.sum_union hdisj, heven_sum, two_mul]
  rw [← hsum_union]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun d hd _ => gTerm_nonneg (Finset.mem_filter.mp hd).2)

private lemma single_prime_pair_sum_le {p M : ℕ} (_hp : p.Prime) (hp2 : 2 < p) :
    (∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).erase (0, 0),
      ((p : ℝ)⁻¹) ^ (ij.1 + ij.2)) ≤ 2 / ((p : ℝ) - 2) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have hmem : (0, 0) ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M),
      Finset.mem_range.mpr (Nat.succ_pos M)⟩
  have hfull :
      (∑ ij ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), r ^ (ij.1 + ij.2)) =
      (∑ i ∈ Finset.range (M + 1), r ^ i) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pow_add r i j
  have herase :
      (∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).erase (0, 0), r ^ (ij.1 + ij.2)) =
      (∑ i ∈ Finset.range (M + 1), r ^ i) ^ 2 - 1 := by
    have h1 := Finset.add_sum_erase (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
      (fun ij : ℕ × ℕ => r ^ (ij.1 + ij.2)) hmem
    simp only [Nat.add_zero, pow_zero] at h1
    rw [hfull] at h1
    linarith
  have hgeom : ∑ i ∈ Finset.range (M + 1), r ^ i ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [geom_sum_eq hr1.ne]
    have hnum : 1 - r ^ (M + 1) ≤ 1 := by
      have : 0 ≤ r ^ (M + 1) := pow_nonneg hr0.le _
      linarith
    have hden : 0 < 1 - r := by linarith
    have heq1 : (r ^ (M + 1) - 1) / (r - 1) = (1 - r ^ (M + 1)) / (1 - r) := by
      field_simp [hden.ne', (sub_ne_zero.mpr hr1.ne)]
      ring
    have heq2 : 1 / (1 - r) = (p : ℝ) / ((p : ℝ) - 1) := by
      dsimp [r]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [heq1, ← heq2]
    exact div_le_div_of_nonneg_right hnum hden.le
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (M + 1), r ^ i :=
    Finset.sum_nonneg (fun _ _ => pow_nonneg hr0.le _)
  have hsq : (∑ i ∈ Finset.range (M + 1), r ^ i) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ hsum_nn hgeom 2
  have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ 2 / ((p : ℝ) - 2) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp2' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [div_pow, sub_le_iff_le_add]
    have hdiff : 0 ≤ 2 / ((p : ℝ) - 2) + 1 - (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
      have heq : 2 / ((p : ℝ) - 2) + 1 - (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 =
          (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
    linarith
  dsimp [r] at herase hsq
  linarith

private lemma sum_inv_mul_primeFactors_le (M : ℕ) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) →
      (∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => (ab.1 * ab.2).primeFactors = s),
        ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹) ≤
      ∏ p ∈ s, (2 / ((p : ℝ) - 2)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    have hsub :
        (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => (ab.1 * ab.2).primeFactors = ∅) ⊆
        {(1, 1)} := by
      intro ab hab
      obtain ⟨habI, hpf⟩ := Finset.mem_filter.mp hab
      obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
      have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp haI).1
      have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hbI).1
      have hmul_pos : 0 < ab.1 * ab.2 := Nat.mul_pos (by omega) (by omega)
      rcases Nat.primeFactors_eq_empty.mp hpf with h0 | h1
      · omega
      · have ha_eq : ab.1 = 1 := Nat.eq_one_of_mul_eq_one_right h1
        have hb_eq : ab.2 = 1 := Nat.eq_one_of_mul_eq_one_left h1
        exact Finset.mem_singleton.mpr (Prod.ext ha_eq hb_eq)
    calc
      (∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => (ab.1 * ab.2).primeFactors = ∅),
          ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹)
        ≤ ∑ ab ∈ ({(1, 1)} : Finset (ℕ × ℕ)), ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p s hp_not ih =>
    intro hs
    have hpP : p.Prime := (hs p (Finset.mem_insert_self p s)).1
    have hp2 : 2 < p := (hs p (Finset.mem_insert_self p s)).2
    have hs' : ∀ q ∈ s, q.Prime ∧ 2 < q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let Q := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun ab => (ab.1 * ab.2).primeFactors = insert p s)
    let Qs := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun ab => (ab.1 * ab.2).primeFactors = s)
    let B := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).erase (0, 0)
    let φ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun ab =>
      ((ab.1.factorization p, ab.2.factorization p),
       (ab.1 / p ^ (ab.1.factorization p), ab.2 / p ^ (ab.2.factorization p)))
    have hmaps : ∀ ab ∈ Q, φ ab ∈ B ×ˢ Qs := by
      intro ab hab
      obtain ⟨habI, hpf⟩ := Finset.mem_filter.mp hab
      obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
      obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp haI
      obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hbI
      have ha0 : ab.1 ≠ 0 := by omega
      have hb0 : ab.2 ≠ 0 := by omega
      set i := ab.1.factorization p
      set j := ab.2.factorization p
      set a' := ab.1 / p ^ i
      set b' := ab.2 / p ^ j
      have hdiva : p ^ i ∣ ab.1 := Nat.ordProj_dvd ab.1 p
      have hdivb : p ^ j ∣ ab.2 := Nat.ordProj_dvd ab.2 p
      have hmul_a : p ^ i * a' = ab.1 := Nat.mul_div_cancel' hdiva
      have hmul_b : p ^ j * b' = ab.2 := Nat.mul_div_cancel' hdivb
      have hiM : i < M + 1 := by
        have h1 : i < 2 ^ i := Nat.lt_two_pow_self
        have h2 : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hpP.two_le i
        have h3 : p ^ i ≤ ab.1 := Nat.le_of_dvd (by omega) hdiva
        omega
      have hjM : j < M + 1 := by
        have h1 : j < 2 ^ j := Nat.lt_two_pow_self
        have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hpP.two_le j
        have h3 : p ^ j ≤ ab.2 := Nat.le_of_dvd (by omega) hdivb
        omega
      have hij_ne : (i, j) ≠ (0, 0) := by
        intro h0
        have hi0 : i = 0 := congrArg Prod.fst h0
        have hj0 : j = 0 := congrArg Prod.snd h0
        have hpmem : p ∈ (ab.1 * ab.2).primeFactors := by
          rw [hpf]; exact Finset.mem_insert_self p s
        have hpdvd : p ∣ ab.1 * ab.2 := Nat.dvd_of_mem_primeFactors hpmem
        have hfp : (ab.1 * ab.2).factorization p = i + j := by
          rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
        have hpos : 0 < (ab.1 * ab.2).factorization p :=
          hpP.factorization_pos_of_dvd (Nat.mul_ne_zero ha0 hb0) hpdvd
        omega
      have ha'1 : 1 ≤ a' :=
        Nat.one_le_iff_ne_zero.mpr (fun ha'0 => by rw [ha'0, mul_zero] at hmul_a; exact ha0 hmul_a.symm)
      have hb'1 : 1 ≤ b' :=
        Nat.one_le_iff_ne_zero.mpr (fun hb'0 => by rw [hb'0, mul_zero] at hmul_b; exact hb0 hmul_b.symm)
      have ha'M : a' ≤ M := (Nat.div_le_self ab.1 _).trans haM
      have hb'M : b' ≤ M := (Nat.div_le_self ab.2 _).trans hbM
      have hnd_a' : ¬ (p ∣ a') := Nat.not_dvd_ordCompl hpP ha0
      have hnd_b' : ¬ (p ∣ b') := Nat.not_dvd_ordCompl hpP hb0
      have hnd_ab' : ¬ (p ∣ a' * b') := by
        intro h
        rcases hpP.dvd_mul.mp h with h1 | h2
        · exact hnd_a' h1
        · exact hnd_b' h2
      have hp_not_ab' : p ∉ (a' * b').primeFactors :=
        fun h => hnd_ab' (Nat.dvd_of_mem_primeFactors h)
      have hab_eq : ab.1 * ab.2 = p ^ (i + j) * (a' * b') := by
        calc
          ab.1 * ab.2 = (p ^ i * a') * (p ^ j * b') := by rw [hmul_a, hmul_b]
          _ = (p ^ i * p ^ j) * (a' * b') := by ring
          _ = p ^ (i + j) * (a' * b') := by rw [pow_add]
      have hij_pos : i + j ≠ 0 := by
        intro h0
        exact hij_ne (Prod.ext (by omega) (by omega))
      have hpf_ab : (ab.1 * ab.2).primeFactors = insert p (a' * b').primeFactors := by
        rw [hab_eq, Nat.primeFactors_mul (pow_ne_zero _ hpP.ne_zero)
          (Nat.mul_ne_zero (by omega) (by omega)),
          Nat.primeFactors_pow p hij_pos, Nat.Prime.primeFactors hpP]
        ext q
        simp
      have hpf_s : (a' * b').primeFactors = s := by
        have hcomb : insert p (a' * b').primeFactors = insert p s := hpf_ab.symm.trans hpf
        ext q
        by_cases hqp : q = p
        · subst hqp
          simp [hp_not_ab', hp_not]
        · have hmem := Finset.ext_iff.mp hcomb q
          simpa [Finset.mem_insert, hqp] using hmem
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hij_ne,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiM, Finset.mem_range.mpr hjM⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨ha'1, ha'M⟩, Finset.mem_Icc.mpr ⟨hb'1, hb'M⟩⟩, hpf_s⟩⟩
    have hinj : ∀ x ∈ Q, ∀ y ∈ Q, φ x = φ y → x = y := by
      intro x _ y _ hxy
      have h1 : x.1.factorization p = y.1.factorization p := congrArg (fun z => z.1.1) hxy
      have h2 : x.2.factorization p = y.2.factorization p := congrArg (fun z => z.1.2) hxy
      have h3 : x.1 / p ^ (x.1.factorization p) = y.1 / p ^ (y.1.factorization p) :=
        congrArg (fun z => z.2.1) hxy
      have h4 : x.2 / p ^ (x.2.factorization p) = y.2 / p ^ (y.2.factorization p) :=
        congrArg (fun z => z.2.2) hxy
      apply Prod.ext
      · calc
          x.1 = p ^ (x.1.factorization p) * (x.1 / p ^ (x.1.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)).symm
          _ = p ^ (y.1.factorization p) * (y.1 / p ^ (y.1.factorization p)) := by rw [h3, h1]
          _ = y.1 := Nat.mul_div_cancel' (Nat.ordProj_dvd y.1 p)
      · calc
          x.2 = p ^ (x.2.factorization p) * (x.2 / p ^ (x.2.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)).symm
          _ = p ^ (y.2.factorization p) * (y.2 / p ^ (y.2.factorization p)) := by rw [h4, h2]
          _ = y.2 := Nat.mul_div_cancel' (Nat.ordProj_dvd y.2 p)
    let F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun z =>
      ((p : ℝ)⁻¹) ^ (z.1.1 + z.1.2) * ((z.2.1 * z.2.2 : ℕ) : ℝ)⁻¹
    have hval : ∀ ab ∈ Q, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ = F (φ ab) := by
      intro ab _
      have ha : p ^ (ab.1.factorization p) * (ab.1 / p ^ (ab.1.factorization p)) = ab.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd ab.1 p)
      have hb : p ^ (ab.2.factorization p) * (ab.2 / p ^ (ab.2.factorization p)) = ab.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd ab.2 p)
      have hab : ab.1 * ab.2 =
          p ^ (ab.1.factorization p + ab.2.factorization p) *
            ((ab.1 / p ^ (ab.1.factorization p)) * (ab.2 / p ^ (ab.2.factorization p))) := by
        calc
          ab.1 * ab.2 =
              (p ^ (ab.1.factorization p) * (ab.1 / p ^ (ab.1.factorization p))) *
              (p ^ (ab.2.factorization p) * (ab.2 / p ^ (ab.2.factorization p))) := by
            rw [ha, hb]
          _ = (p ^ (ab.1.factorization p) * p ^ (ab.2.factorization p)) *
              ((ab.1 / p ^ (ab.1.factorization p)) * (ab.2 / p ^ (ab.2.factorization p))) := by
            ring
          _ = _ := by rw [pow_add]
      dsimp only [F, φ]
      rw [hab, Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
    have hsum_img : (∑ ab ∈ Q, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹) = ∑ z ∈ Q.image φ, F z := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hval
    have hsub_img : Q.image φ ⊆ B ×ˢ Qs := by
      intro z hz
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hz
      exact hmaps ab hab
    have hprod_sum : (∑ z ∈ B ×ˢ Qs, F z) =
        (∑ ij ∈ B, ((p : ℝ)⁻¹) ^ (ij.1 + ij.2)) *
        (∑ ab' ∈ Qs, ((ab'.1 * ab'.2 : ℕ) : ℝ)⁻¹) := by
      dsimp only [F]
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hB_nn : 0 ≤ ∑ ij ∈ B, ((p : ℝ)⁻¹) ^ (ij.1 + ij.2) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hQs_nn : 0 ≤ ∑ ab' ∈ Qs, ((ab'.1 * ab'.2 : ℕ) : ℝ)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hp_factor_nn : 0 ≤ 2 / ((p : ℝ) - 2) := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      positivity
    rw [Finset.prod_insert hp_not]
    calc
      (∑ ab ∈ Q, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹)
        = ∑ z ∈ Q.image φ, F z := hsum_img
      _ ≤ ∑ z ∈ B ×ˢ Qs, F z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by dsimp [F]; positivity)
      _ = (∑ ij ∈ B, ((p : ℝ)⁻¹) ^ (ij.1 + ij.2)) *
          (∑ ab' ∈ Qs, ((ab'.1 * ab'.2 : ℕ) : ℝ)⁻¹) := hprod_sum
      _ ≤ (2 / ((p : ℝ) - 2)) * (∏ q ∈ s, (2 / ((q : ℝ) - 2))) :=
          mul_le_mul (single_prime_pair_sum_le hpP hp2) (ih hs') hQs_nn hp_factor_nn

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma odd_harmonic_sq_le_sum_gTerm (y : ℕ) :
    (∑ a ∈ (Finset.Icc 1 (Nat.sqrt y)).filter Odd, (a : ℝ)⁻¹) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), gTerm d := by
  classical
  let M := Nat.sqrt y
  let OddM := (Finset.Icc 1 M).filter Odd
  let Sodd := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d)
  have hmaps : ∀ ab ∈ OddM ×ˢ OddM, rad (ab.1 * ab.2) ∈ Sodd := by
    intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨haI, haO⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hbO⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hbI
    have hab_pos : 0 < ab.1 * ab.2 := Nat.mul_pos (by omega) (by omega)
    have hab_le : ab.1 * ab.2 ≤ y :=
      (Nat.mul_le_mul haM hbM).trans (Nat.sqrt_le y)
    have hab_odd : Odd (ab.1 * ab.2) := haO.mul hbO
    have hrad_dvd : rad (ab.1 * ab.2) ∣ ab.1 * ab.2 := Nat.prod_primeFactors_dvd (ab.1 * ab.2)
    have hrad_pos : 0 < rad (ab.1 * ab.2) := Nat.pos_of_dvd_of_pos hrad_dvd hab_pos
    have hrad_le : rad (ab.1 * ab.2) ≤ y := (Nat.le_of_dvd hab_pos hrad_dvd).trans hab_le
    have hrad_odd : Odd (rad (ab.1 * ab.2)) := hab_odd.of_dvd_nat hrad_dvd
    have hsub_primes : (ab.1 * ab.2).primeFactors ⊆ y.primesLE := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hab_pos hpdvd).trans hab_le, hpP⟩
    have hrad_dvd_prim : rad (ab.1 * ab.2) ∣ primorial y :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub_primes
    have hrad_sq : Squarefree (rad (ab.1 * ab.2)) :=
      (squarefree_primorial y).squarefree_of_dvd hrad_dvd_prim
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_odd⟩
  have hexpand :
      (∑ a ∈ OddM, (a : ℝ)⁻¹) ^ 2 =
      ∑ ab ∈ OddM ×ˢ OddM, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ := by
    rw [sq, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Nat.cast_mul, mul_inv]
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨_, hsq, hodd⟩ := Finset.mem_filter.mp hd
  have hsub :
      (OddM ×ˢ OddM).filter (fun ab => rad (ab.1 * ab.2) = d) ⊆
      (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => (ab.1 * ab.2).primeFactors = d.primeFactors) := by
    intro ab hab
    obtain ⟨habO, hrad_eq⟩ := Finset.mem_filter.mp hab
    obtain ⟨haO, hbO⟩ := Finset.mem_product.mp habO
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp haO).1, (Finset.mem_filter.mp hbO).1⟩, ?_⟩
    have hpf_rad : (rad (ab.1 * ab.2)).primeFactors = (ab.1 * ab.2).primeFactors :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [← hpf_rad, hrad_eq]
  have hs_primes : ∀ p ∈ d.primeFactors, p.Prime ∧ 2 < p := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      intro h2
      subst h2
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have h2le := hpP.two_le
    exact ⟨hpP, by omega⟩
  calc
    (∑ ab ∈ (OddM ×ˢ OddM).filter (fun ab => rad (ab.1 * ab.2) = d),
        ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹)
      ≤ ∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
          (fun ab => (ab.1 * ab.2).primeFactors = d.primeFactors),
          ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 2)) :=
        sum_inv_mul_primeFactors_le M d.primeFactors hs_primes
    _ = gTerm d := (gTerm_odd_eq hsq hodd).symm

private lemma odd_harmonic_ge_half_log (M : ℕ) :
    (1 / 2 : ℝ) * Real.log (((M / 2 : ℕ) : ℝ) + 1) ≤
      ∑ a ∈ (Finset.Icc 1 M).filter Odd, (a : ℝ)⁻¹ := by
  let K := M / 2
  let S := (Finset.range K).image (fun k => 2 * k + 1)
  have hsub : S ⊆ (Finset.Icc 1 M).filter Odd := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hkK : k < K := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  have himg : (∑ a ∈ S, (a : ℝ)⁻¹) = ∑ k ∈ Finset.range K, ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by
    unfold S
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
  have hterm :
      (1 / 2 : ℝ) * (harmonic K : ℝ) ≤ ∑ k ∈ Finset.range K, ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    push_cast
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hle : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hinv : (2 * ((k : ℝ) + 1))⁻¹ ≤ (2 * (k : ℝ) + 1)⁻¹ :=
      inv_anti₀ hpos1 hle
    have heq : (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹ = (2 * ((k : ℝ) + 1))⁻¹ := by
      field_simp
    rw [heq]
    exact hinv
  have hlog : Real.log ((K : ℝ) + 1) ≤ (harmonic K : ℝ) := by
    simpa using log_add_one_le_harmonic K
  calc
    (1 / 2 : ℝ) * Real.log ((K : ℝ) + 1)
      ≤ (1 / 2 : ℝ) * (harmonic K : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ ≤ ∑ k ∈ Finset.range K, ((2 * k + 1 : ℕ) : ℝ)⁻¹ := hterm
    _ = ∑ a ∈ S, (a : ℝ)⁻¹ := himg.symm
    _ ≤ ∑ a ∈ (Finset.Icc 1 M).filter Odd, (a : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private lemma denom_ge_half_log_sq (z : ℕ) :
    (1 / 2 : ℝ) * (Real.log (((Nat.sqrt (z / 2) / 2 : ℕ) : ℝ) + 1)) ^ 2 ≤
      GoldbachSelberg.denominator 2 (primorial z) z := by
  have h1 := odd_harmonic_ge_half_log (Nat.sqrt (z / 2))
  have h2 := odd_harmonic_sq_le_sum_gTerm (z / 2)
  have h3 := denom_ge_two_mul_odd z
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (((Nat.sqrt (z / 2) / 2 : ℕ) : ℝ) + 1) := by
    have hge1 : (1 : ℝ) ≤ ((Nat.sqrt (z / 2) / 2 : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (z / 2) / 2)]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hsq : ((1 / 2 : ℝ) * Real.log (((Nat.sqrt (z / 2) / 2 : ℕ) : ℝ) + 1)) ^ 2 ≤
      (∑ a ∈ (Finset.Icc 1 (Nat.sqrt (z / 2))).filter Odd, (a : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  linarith

private lemma z_lt_eight_sq (z : ℕ) :
    z < 8 * (Nat.sqrt (z / 2) / 2 + 1) ^ 2 := by
  have h1 : Nat.sqrt (z / 2) + 1 ≤ 2 * (Nat.sqrt (z / 2) / 2 + 1) := by omega
  have h2 : z / 2 < (Nat.sqrt (z / 2) + 1) ^ 2 := by
    simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (z / 2)
  have h3 : (Nat.sqrt (z / 2) + 1) ^ 2 ≤ (2 * (Nat.sqrt (z / 2) / 2 + 1)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h4 : z < 2 * (z / 2 + 1) := by omega
  have h5 : 2 * (2 * (Nat.sqrt (z / 2) / 2 + 1)) ^ 2 = 8 * (Nat.sqrt (z / 2) / 2 + 1) ^ 2 := by
    ring
  omega

private lemma eventually_twin_main_le :
    ∀ᶠ X : ℕ in atTop,
      (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) ≤ 365 / 400 := by
  have hlo : (fun x : ℝ => (Real.log x) ^ (6 : ℝ)) =o[atTop] (fun x : ℝ => x ^ (1 / 9 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num)
  have hlo_nat := hlo.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo_ev := hlo_nat.bound (by norm_num : (0 : ℝ) < 1 / 102400)
  have hlog_ge : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    have ht : Tendsto (fun X : ℕ => Real.log (2 * (X : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact ht.eventually_ge_atTop 1
  filter_upwards [hlo_ev, hlog_ge, eventually_ge_atTop ((2 ^ 21) ^ 9)] with X hXlo hL1 hXbig
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := lt_of_lt_of_le (by decide : 0 < (2 ^ 21) ^ 9) hXbig
    exact_mod_cast this
  have hX1 : 1 ≤ X := le_trans (by decide : 1 ≤ (2 ^ 21) ^ 9) hXbig
  have hX2 : 2 ≤ X := le_trans (by decide : 2 ≤ (2 ^ 21) ^ 9) hXbig
  let u : ℝ := (X : ℝ) ^ (1 / 9 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hXpos _
  have hu9 : u ^ 9 = (X : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hXpos.le]
    norm_num
  have hu_ge : (2 : ℝ) ^ 21 ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (9 : ℕ) ≠ 0) hu0.le
    rw [hu9]
    exact_mod_cast hXbig
  have hu1 : (1 : ℝ) ≤ u := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
  let z : ℕ := ⌊u ^ 4⌋₊
  have hz_le_u4 : (z : ℝ) ≤ u ^ 4 := Nat.floor_le (by positivity)
  have hu4_lt_z1 : u ^ 4 < (z : ℝ) + 1 := Nat.lt_floor_add_one (u ^ 4)
  have hu4_ge : (2 : ℝ) ^ 84 ≤ u ^ 4 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 21) hu_ge 4
    have heq : ((2 : ℝ) ^ 21) ^ 4 = (2 : ℝ) ^ 84 := by norm_num
    linarith
  have hz1 : 1 ≤ z := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 84 by norm_num]
  have hzX : z ≤ X := by
    have h1 : (z : ℝ) ≤ (X : ℝ) := by
      calc
        (z : ℝ) ≤ u ^ 4 := hz_le_u4
        _ ≤ u ^ 9 := pow_le_pow_right₀ hu1 (by decide : 4 ≤ 9)
        _ = (X : ℝ) := hu9
    exact_mod_cast h1
  have hu4_le_2z : u ^ 4 ≤ 2 * (z : ℝ) := by
    have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    linarith
  let K : ℕ := Nat.sqrt (z / 2) / 2
  have hz_lt_K : (z : ℝ) < 8 * ((K : ℝ) + 1) ^ 2 := by
    exact_mod_cast z_lt_eight_sq z
  have h2z_le : 2 * (z : ℝ) ≤ 16 * ((K : ℝ) + 1) ^ 2 := by linarith
  have hpow38 : (2 * (X : ℝ)) ^ 8 ≤ ((K : ℝ) + 1) ^ 38 := by
    have hstep1 : (u ^ 4) ^ 19 ≤ (16 * ((K : ℝ) + 1) ^ 2) ^ 19 :=
      pow_le_pow_left₀ (by positivity) (hu4_le_2z.trans h2z_le) 19
    have hstep2 : (u ^ 4) ^ 19 = (X : ℝ) ^ 8 * u ^ 4 := by
      calc
        (u ^ 4) ^ 19 = (u ^ 9) ^ 8 * u ^ 4 := by ring
        _ = (X : ℝ) ^ 8 * u ^ 4 := by rw [hu9]
    have hstep3 : (2 * (X : ℝ)) ^ 8 * (16 : ℝ) ^ 19 = (X : ℝ) ^ 8 * (2 : ℝ) ^ 84 := by ring
    have hstep4 : (X : ℝ) ^ 8 * (2 : ℝ) ^ 84 ≤ (X : ℝ) ^ 8 * u ^ 4 :=
      mul_le_mul_of_nonneg_left hu4_ge (by positivity)
    have hstep5 : (16 * ((K : ℝ) + 1) ^ 2) ^ 19 = ((K : ℝ) + 1) ^ 38 * (16 : ℝ) ^ 19 := by ring
    have h16pos : (0 : ℝ) < (16 : ℝ) ^ 19 := by positivity
    have hcomb : (2 * (X : ℝ)) ^ 8 * (16 : ℝ) ^ 19 ≤ ((K : ℝ) + 1) ^ 38 * (16 : ℝ) ^ 19 := by
      linarith
    exact le_of_mul_le_mul_right hcomb h16pos
  have hlog_ineq : 4 * Real.log (2 * (X : ℝ)) ≤ 19 * Real.log ((K : ℝ) + 1) := by
    have h := Real.log_le_log (by positivity) hpow38
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hK1_ge : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hlogK_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1_ge
  have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := by linarith
  have hlog_sq :
      (Real.log (2 * (X : ℝ))) ^ 2 ≤
      (361 / 8 : ℝ) * GoldbachSelberg.denominator 2 (primorial z) z := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.log (2 * (X : ℝ))) hlog_ineq 2
    have hsq' : 16 * (Real.log (2 * (X : ℝ))) ^ 2 ≤ 361 * (Real.log ((K : ℝ) + 1)) ^ 2 := by
      ring_nf at hsq ⊢
      exact hsq
    have hD := denom_ge_half_log_sq z
    change (1 / 2 : ℝ) * (Real.log ((K : ℝ) + 1)) ^ 2 ≤
      GoldbachSelberg.denominator 2 (primorial z) z at hD
    linarith only [hsq', hD]
  have hDpos : 0 < GoldbachSelberg.denominator 2 (primorial z) z :=
    GoldbachSelberg.denominator_pos 2 (primorial z) (dvd_refl 2) (squarefree_primorial z) hz1
  have hmain_term :
      ((X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z) *
        (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) ≤ 361 / 400 := by
    have h1 :
        ((X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z) *
          (Real.log (2 * (X : ℝ))) ^ 2 ≤
        ((X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z) *
          ((361 / 8 : ℝ) * GoldbachSelberg.denominator 2 (primorial z) z) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    have h2 :
        ((X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z) *
          ((361 / 8 : ℝ) * GoldbachSelberg.denominator 2 (primorial z) z) =
        (361 / 400 : ℝ) * (X : ℝ) := by
      field_simp [hDpos.ne']
      ring
    rw [div_le_iff₀ hXpos]
    linarith
  have herr_term :
      ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) *
        (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) ≤ 1 / 100 := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hz_le_2X : (z : ℝ) ≤ 2 * (X : ℝ) := by
      have : (z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzX
      linarith
    have hlogz_le : Real.log (z : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hz_pos hz_le_2X
    have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
    have h1logz : (1 + Real.log (z : ℝ)) ^ 4 ≤ (2 * Real.log (2 * (X : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hlog2X_le : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      have h2leX : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith [Real.log_le_log (by norm_num) h2leX]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
    have hlo' : (Real.log (X : ℝ)) ^ 6 ≤ (1 / 102400 : ℝ) * u := by
      have h1 : ‖(Real.log (X : ℝ)) ^ (6 : ℝ)‖ ≤ (1 / 102400 : ℝ) * ‖(X : ℝ) ^ (1 / 9 : ℝ)‖ := hXlo
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      rw [Real.norm_of_nonneg (pow_nonneg hlogX_nn 6),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h1
      exact h1
    have hlog2X_6 : (Real.log (2 * (X : ℝ))) ^ 6 ≤ 64 * (Real.log (X : ℝ)) ^ 6 := by
      have h := pow_le_pow_left₀ hlog2X_nn hlog2X_le 6
      calc
        (Real.log (2 * (X : ℝ))) ^ 6 ≤ (2 * Real.log (X : ℝ)) ^ 6 := h
        _ = 64 * (Real.log (X : ℝ)) ^ 6 := by ring
    have hz2_le : (z : ℝ) ^ 2 ≤ u ^ 8 := by
      have h := pow_le_pow_left₀ hz_pos.le hz_le_u4 2
      calc
        (z : ℝ) ^ 2 ≤ (u ^ 4) ^ 2 := h
        _ = u ^ 8 := by ring
    have hnum :
        ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) * (Real.log (2 * (X : ℝ))) ^ 2 ≤
        (1 / 100 : ℝ) * (X : ℝ) := by
      calc
        ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) * (Real.log (2 * (X : ℝ))) ^ 2
          ≤ (u ^ 8 * (2 * Real.log (2 * (X : ℝ))) ^ 4) * (Real.log (2 * (X : ℝ))) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact mul_le_mul hz2_le h1logz (by positivity) (by positivity)
        _ = 16 * u ^ 8 * (Real.log (2 * (X : ℝ))) ^ 6 := by ring
        _ ≤ 16 * u ^ 8 * (64 * (Real.log (X : ℝ)) ^ 6) :=
            mul_le_mul_of_nonneg_left hlog2X_6 (by positivity)
        _ = 1024 * u ^ 8 * (Real.log (X : ℝ)) ^ 6 := by ring
        _ ≤ 1024 * u ^ 8 * ((1 / 102400 : ℝ) * u) :=
            mul_le_mul_of_nonneg_left hlo' (by positivity)
        _ = (1 / 100 : ℝ) * u ^ 9 := by ring
        _ = (1 / 100 : ℝ) * (X : ℝ) := by rw [hu9]
    exact (div_le_iff₀ hXpos).mpr hnum
  have hsel := twinCount_selberg_le hX1 hz1 hzX
  have hmul :
      (twinCount X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) ≤
      ((X : ℝ) / 50 / GoldbachSelberg.denominator 2 (primorial z) z) *
        (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) +
      ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) *
        (Real.log (2 * (X : ℝ))) ^ 2 / (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hsel (sq_nonneg (Real.log (2 * (X : ℝ))))
    have h2 := div_le_div_of_nonneg_right h1 hXpos.le
    rw [add_mul, add_div] at h2
    exact h2
  linarith

private lemma eventually_tail_lt_one : ∀ᶠ X : ℕ in atTop, tailSum X < (1 : ℝ) := by
  filter_upwards [eventually_short_pos, eventually_mid_gt, eventually_total_le,
    eventually_twin_main_le] with X hshort hmid htot hmain
  have hdec := sum_decomp X
  linarith

end

end Conjectures.Cuts.Refute79488c98459b8075960c6ff1_aux

open Conjectures.Cuts.Refute79488c98459b8075960c6ff1_aux in
theorem Conjectures.Cuts.Refute79488c98459b8075960c6ff1 :
    ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊√(↑x4 : ℝ) / Real.log ((2 : ℝ) + (↑x4 : ℝ)) ^ (5 : ℕ)⌋₊; have x6 : ℕ → ℝ := fun (x6 : ℕ) => (∑ x7 ∈ x1 x6 with Nat.Prime x7, Real.log (↑x7 : ℝ) * {x8 ∈ (x7 + (2 : ℕ)).divisors | x3 x6 < x8 ∧ x4 x6 < x8}.sum x2) / (↑x6 : ℝ); ∀ (x8 : ℕ), ∃ (x9 : ℕ), x8 < x9 ∧ (1 : ℝ) ≤ x6 x9) := by
  intro h
  dsimp only at h
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp eventually_tail_lt_one
  obtain ⟨X, hBX, hge1⟩ := h B
  have hlt1 : tailSum X < 1 := hB X hBX.le
  exact not_lt_of_ge hge1 hlt1

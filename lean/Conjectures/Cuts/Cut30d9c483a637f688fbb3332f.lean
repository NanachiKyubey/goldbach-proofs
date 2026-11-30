import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- child 1 en: Bound the exceptional compressed targets with no prime pair for which each shifted value has least prime factor above its own fourth root.
-- child 1 zh: 在指定同餘類中，估計沒有質數對能讓兩個加二位移的最小質因子均超過各自四次方根的壓縮指標數。
-- child 2 en: Among nonempty fourth-root sifted fibres, bound targets where at least half the candidates have a three-factor shift on either side, counting multiplicity.
-- child 2 zh: 在非空的四次方根篩選集合中，估計至少半數候選有一側加二後恰有三個質因子的指標數，質因子計重數。
theorem Conjectures.Cuts.Cut30d9c483a637f688fbb3332f
    (hEmpty : let rough := fun p : ℕ => Nat.Prime p ∧ p + 2 < (p + 2).minFac ^ 4
      let pool := fun d a b k : ℕ => (Finset.range (k + 1)).filter (fun i =>
        i + (a + b) / d ≤ k ∧ rough (d * i + a) ∧ rough (d * (k - i - (a + b) / d) + b))
      let rem := fun n m : ℕ => Nat.mod n m
      let residue := fun d c : ℕ => if rem d 6 = 1 then rem (10 - rem c 6) 6
        else rem (rem c 6 + 2) 6
      ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ d a b : ℕ,
        1 ≤ d → d.Coprime 6 → (d : ℝ) ≤ Real.log (X : ℝ) ^ j → a < d → b < d →
        (a * (a + 2) * b * (b + 2)).Coprime d →
        let c := rem (a + b) d
        let W := (Finset.Ico ((X - c) ⌈/⌉ d) ((2 * X + 1 - c) ⌈/⌉ d)).filter
          (fun k => rem k 6 = residue d c)
        2 * (((W.filter (fun k => (pool d a b k).card = 0)).card : ℝ)) ≤
          ((X : ℝ) / d) ^ (1 - δ))
    (hTriple : let rough := fun p : ℕ => Nat.Prime p ∧ p + 2 < (p + 2).minFac ^ 4
      let pool := fun d a b k : ℕ => (Finset.range (k + 1)).filter (fun i =>
        i + (a + b) / d ≤ k ∧ rough (d * i + a) ∧ rough (d * (k - i - (a + b) / d) + b))
      let triples := fun d a b k : ℕ => (pool d a b k).filter (fun i =>
        (d * i + a + 2).primeFactorsList.length = 3 ∨
        (d * (k - i - (a + b) / d) + b + 2).primeFactorsList.length = 3)
      let rem := fun n m : ℕ => Nat.mod n m
      let residue := fun d c : ℕ => if rem d 6 = 1 then rem (10 - rem c 6) 6
        else rem (rem c 6 + 2) 6
      ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ d a b : ℕ,
        1 ≤ d → d.Coprime 6 → (d : ℝ) ≤ Real.log (X : ℝ) ^ j → a < d → b < d →
        (a * (a + 2) * b * (b + 2)).Coprime d →
        let c := rem (a + b) d
        let W := (Finset.Ico ((X - c) ⌈/⌉ d) ((2 * X + 1 - c) ⌈/⌉ d)).filter
          (fun k => rem k 6 = residue d c)
        2 * (((W.filter (fun k => 0 < (pool d a b k).card ∧
          (pool d a b k).card ≤ 2 * (triples d a b k).card)).card : ℝ)) ≤
          ((X : ℝ) / d) ^ (1 - δ)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)) := by
  have rough_length_le_three {m : ℕ} (hm : 0 < m) (hcut : m < m.minFac ^ 4) :
      m.primeFactorsList.length ≤ 3 := by
    have hprod := List.pow_length_le_prod m.primeFactorsList m.minFac (fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp))
    rw [Nat.prod_primeFactorsList (Nat.ne_of_gt hm)] at hprod
    by_contra! h
    have hpow := Nat.pow_le_pow_right (Nat.minFac_pos m) (show 4 ≤ m.primeFactorsList.length by omega)
    omega

  have combine_budgets {u v : ℕ} {z e f : ℝ} (hz : 0 ≤ z) (he : e < 1) (hf : f < 1)
      (hu : 2 * (u : ℝ) ≤ z ^ (1 - e)) (hv : 2 * (v : ℝ) ≤ z ^ (1 - f)) :
      (u : ℝ) + v ≤ z ^ (1 - min e f) := by
    by_cases hbase : 1 ≤ z
    · have h₁ := Real.rpow_le_rpow_of_exponent_le hbase (sub_le_sub_left (min_le_left e f) 1)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hbase (sub_le_sub_left (min_le_right e f) 1)
      linarith
    · have h₁ := Real.rpow_le_one hz (le_of_not_ge hbase) (by linarith : 0 ≤ 1 - e)
      have h₂ := Real.rpow_le_one hz (le_of_not_ge hbase) (by linarith : 0 ≤ 1 - f)
      have hu₀ : u < 1 := by exact_mod_cast (show (u : ℝ) < 1 by linarith)
      have hv₀ : v < 1 := by exact_mod_cast (show (v : ℝ) < 1 by linarith)
      simpa [show u = 0 by omega, show v = 0 by omega] using Real.rpow_nonneg hz (1 - min e f)
  intro chen fibre residue j
  obtain ⟨e, he₀, he₁, T, hempty⟩ := hEmpty j
  obtain ⟨f, hf₀, hf₁, U, htriple⟩ := hTriple j
  refine ⟨min e f, lt_min he₀ hf₀, (min_le_left _ _).trans_lt he₁, max T U, ?_⟩
  intro X hX d a b hd hcop hlog ha hb hab
  let c := Nat.mod (a + b) d
  let I := Finset.Ico ((X - c) ⌈/⌉ d) ((2 * X + 1 - c) ⌈/⌉ d)
  let W := I.filter (fun k => Nat.mod k 6 = residue d c)
  let rough := fun p : ℕ => Nat.Prime p ∧ p + 2 < (p + 2).minFac ^ 4
  let pool := fun k => (Finset.range (k + 1)).filter (fun i =>
    i + (a + b) / d ≤ k ∧ rough (d * i + a) ∧ rough (d * (k - i - (a + b) / d) + b))
  let triples := fun k => (pool k).filter (fun i => (d * i + a + 2).primeFactorsList.length = 3 ∨
    (d * (k - i - (a + b) / d) + b + 2).primeFactorsList.length = 3)
  let E := W.filter (fun k => (pool k).card = 0)
  let F := W.filter (fun k => 0 < (pool k).card ∧ (pool k).card ≤ 2 * (triples k).card)
  have hE : 2 * (E.card : ℝ) ≤ ((X : ℝ) / d) ^ (1 - e) :=
    hempty X ((le_max_left _ _).trans hX) d a b hd hcop hlog ha hb hab
  have hF : 2 * (F.card : ℝ) ≤ ((X : ℝ) / d) ^ (1 - f) :=
    htriple X ((le_max_right _ _).trans hX) d a b hd hcop hlog ha hb hab
  let bad := I.filter (fun k => Nat.mod k 6 = residue d c ∧ ¬ fibre d a b k)
  have hcover : bad ⊆ E ∪ F := by
    intro k hk
    obtain ⟨hkI, hkclass, hnone⟩ := Finset.mem_filter.mp hk
    have hkW : k ∈ W := Finset.mem_filter.mpr ⟨hkI, hkclass⟩
    by_cases hzero : (pool k).card = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkW, hzero⟩)
    · have hall : pool k ⊆ triples k := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        obtain ⟨hir, hcarry, hp, hq⟩ := Finset.mem_filter.mp hi
        have hplen := rough_length_le_three (by omega : 0 < d * i + a + 2) hp.2
        have hqlen := rough_length_le_three (by omega : 0 < d * (k - i - (a + b) / d) + b + 2) hq.2
        by_contra! hne
        apply hnone
        exact ⟨i, Finset.mem_filter.mpr ⟨hir, hcarry, ⟨hp.1, by omega⟩, ⟨hq.1, by omega⟩⟩⟩
      have hsize := Finset.card_le_card hall
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkW, by omega, by omega⟩)
  have hcard : bad.card ≤ E.card + F.card := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  change (bad.card : ℝ) ≤ _
  exact (show (bad.card : ℝ) ≤ (E.card : ℝ) + F.card by exact_mod_cast hcard).trans
    (combine_budgets (by positivity) he₁ hf₁ hE hF)

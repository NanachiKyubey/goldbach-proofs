import BuchstabSwitching.Sieve.LinearSieveInduction
import BuchstabSwitching.Sieve.LinearSieveBJS
import BuchstabSwitching.External.BuchstabSeries.AdjointEvaluation
import BuchstabSwitching.External.EulerProductV.ProductAsymptotic
import BuchstabSwitchingK2.External.KernelSieveAssemblyK2
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Pre-Sieved Squarefree Rosser–Iwaniec Sieve Specifications (`PreSievedRISpecs`)

Constructs squarefree pre-sieved Rosser–Iwaniec sieve specifications
`L : External.LowerSieveSpec N z` and `U : External.UpperSubSieveFamily N z y` using exact
inclusion-exclusion on the small prime block `Q₀ = {p < p_star : p.Prime ∧ p < z ∧ ¬ p ∣ N}`
coupled with combinatorial Rosser–Iwaniec (`β = 2`) weights `DMinus` / `DPlus` on
`P' = {p_star ≤ p < z : p.Prime ∧ ¬ p ∣ N}`.

Exports:
- `preSievedLowerSieveSpec` and `preSievedUpperSubSieveFamily`, parametric in `p_star` and
  the Rosser–Iwaniec level `D_RI` (with concrete `oddPrimorial_29 : oddPrimorial 29 = 111546435`);
- Squarefree and support-level bounds (`preSievedLowerSieveSpec_squarefree`,
  `preSievedLowerSieveSpec_le`, `preSievedUpperSubSieveFamily_squarefree`,
  `preSievedUpperSubSieveFamily_le`);
- Exact totient main-term identities (`preSievedLower_totient_sum_eq`,
  `preSievedUpper_totient_sum_eq`);
- Explicit Buchstab main-term bounds in both all-levels BJS Theorem 6 form
  (`preSievedLower_totient_sum_ge_bjs`, `preSievedUpper_totient_sum_le_bjs`, plus
  `constDecaySeq` specializations) and finite-terminating per-level form
  (`preSievedLower_totient_sum_ge_finite`, `preSievedUpper_totient_sum_le_finite`),
  eliminating the Buchstab series premise unconditionally via
  `BuchstabSwitching.External.buchstabSeriesPremise_proved`.
-/

namespace BuchstabSwitchingK2.TailPureGRH

open BuchstabSwitching

noncomputable section

section PrimeBlockSplit

/-- Primes `< z` not dividing `N`. -/
def sievePrimes (N z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Small pre-sieve prime block `Q₀ = {p ∈ sievePrimes N z | p < p_star}`. -/
def smallBlockPrimes (N z p_star : ℕ) : Finset ℕ :=
  (sievePrimes N z).filter (· < p_star)

/-- Large Rosser–Iwaniec prime block `P' = {p ∈ sievePrimes N z | p_star ≤ p}`. -/
def largeBlockPrimes (N z p_star : ℕ) : Finset ℕ :=
  (sievePrimes N z).filter (p_star ≤ ·)

/-- Shifted-prime sieve density `g(p) = 1 / (p - 1)`. -/
def gTot (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- Product of all odd primes strictly below `p_star`. -/
def oddPrimorial (p_star : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range p_star).filter (fun p => p.Prime ∧ p ≠ 2), p

theorem disjoint_smallBlock_largeBlock (N z p_star : ℕ) :
    Disjoint (smallBlockPrimes N z p_star) (largeBlockPrimes N z p_star) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hp1 := (Finset.mem_filter.mp h1).2
  have hp2 := (Finset.mem_filter.mp h2).2
  lia

theorem smallBlock_union_largeBlock (N z p_star : ℕ) :
    smallBlockPrimes N z p_star ∪ largeBlockPrimes N z p_star = sievePrimes N z := by
  ext p
  simp only [smallBlockPrimes, largeBlockPrimes, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    by_cases hlt : p < p_star
    · exact Or.inl ⟨hp, hlt⟩
    · exact Or.inr ⟨hp, by lia⟩

theorem mem_sievePrimes_iff {N z p : ℕ} :
    p ∈ sievePrimes N z ↔ p < z ∧ p.Prime ∧ ¬ p ∣ N := by
  simp [sievePrimes]

theorem sievePrimes_prime {N z : ℕ} : ∀ p ∈ sievePrimes N z, p.Prime :=
  fun _ hp => (mem_sievePrimes_iff.mp hp).2.1

theorem smallBlockPrimes_prime {N z p_star : ℕ} : ∀ p ∈ smallBlockPrimes N z p_star, p.Prime :=
  fun _ hp => sievePrimes_prime _ (Finset.filter_subset _ _ hp)

theorem largeBlockPrimes_prime {N z p_star : ℕ} : ∀ p ∈ largeBlockPrimes N z p_star, p.Prime :=
  fun _ hp => sievePrimes_prime _ (Finset.filter_subset _ _ hp)

theorem three_le_of_mem_sievePrimes {N z p : ℕ} (hEven : Even N) (hp : p ∈ sievePrimes N z) :
    3 ≤ p := by
  obtain ⟨_, hpr, hndvd⟩ := mem_sievePrimes_iff.mp hp
  have h2dvd : 2 ∣ N := even_iff_two_dvd.mp hEven
  have hp2 : p ≠ 2 := fun h => hndvd (h ▸ h2dvd)
  have hp_ge2 : 2 ≤ p := hpr.two_le
  lia

theorem gTot_mem_unit_of_even {N z p : ℕ} (hEven : Even N) (hp : p ∈ sievePrimes N z) :
    0 ≤ gTot p ∧ gTot p ≤ 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast three_le_of_mem_sievePrimes hEven hp
  unfold gTot
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · rw [div_le_one (by linarith)]
    linarith

theorem sieveV_gTot_sievePrimes_eq_VN (N z : ℕ) :
    sieveV gTot (sievePrimes N z) = BuchstabSwitching.External.VN N z := by
  rfl

theorem sieveV_gTot_smallBlock_nonneg {N z p_star : ℕ} (hEven : Even N) :
    0 ≤ sieveV gTot (smallBlockPrimes N z p_star) :=
  sieveV_nonneg fun _ hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2

theorem prod_smallBlockPrimes_dvd_oddPrimorial {N z p_star : ℕ} (hEven : Even N) :
    (∏ q ∈ smallBlockPrimes N z p_star, q) ∣ oddPrimorial p_star := by
  unfold oddPrimorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  have hsp := mem_sievePrimes_iff.mp hmem.1
  have hp3 := three_le_of_mem_sievePrimes hEven hmem.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.2, hsp.2.1, by lia⟩

theorem oddPrimorial_pos (p_star : ℕ) : 0 < oddPrimorial p_star := by
  unfold oddPrimorial
  exact Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.1.pos

theorem prod_smallBlockPrimes_le_oddPrimorial {N z p_star : ℕ} (hEven : Even N) :
    ∏ q ∈ smallBlockPrimes N z p_star, q ≤ oddPrimorial p_star :=
  Nat.le_of_dvd (oddPrimorial_pos p_star) (prod_smallBlockPrimes_dvd_oddPrimorial hEven)

theorem oddPrimorial_29 : oddPrimorial 29 = 111546435 := by
  decide

theorem prod_smallBlockPrimes_29_le {N z : ℕ} (hEven : Even N) :
    (∏ q ∈ smallBlockPrimes N z 29, (q : ℝ)) ≤ 111546435 := by
  have hnat : ∏ q ∈ smallBlockPrimes N z 29, q ≤ 111546435 := by
    rw [← oddPrimorial_29]
    exact prod_smallBlockPrimes_le_oddPrimorial hEven
  have hcast : ((∏ q ∈ smallBlockPrimes N z 29, q : ℕ) : ℝ) ≤ (111546435 : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_prod] using hcast

end PrimeBlockSplit

section PreSievedDivisors

/-- Squarefree divisor set obtained by exact inclusion-exclusion on `Q` combined with a
sieve predicate `W` on `P'`. -/
def preSievedDset (Q P' : Finset ℕ) (W : Finset ℕ → Prop) [DecidablePred W] : Finset ℕ :=
  (Q.powerset ×ˢ P'.powerset.filter W).image (fun ST => ∏ p ∈ ST.1 ∪ ST.2, p)

/-- Squarefree Möbius weight `(-1)^ω(d)`. -/
def sqfreeMobiusLam (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

theorem abs_sqfreeMobiusLam (d : ℕ) : |sqfreeMobiusLam d| = 1 := by
  simp [sqfreeMobiusLam, abs_pow]

theorem abs_sqfreeMobiusLam_le_one (d : ℕ) : |sqfreeMobiusLam d| ≤ 1 := by
  rw [abs_sqfreeMobiusLam]

private lemma primeFactors_prod_primes {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).primeFactors = R := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_ne,
      hp.primeFactors, ih hs, Finset.insert_eq]

private lemma squarefree_prod_primes {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Squarefree (∏ p ∈ R, p) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr fun heq => hps (heq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma totient_prod_primes {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Nat.totient (∏ p ∈ R, p) = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr fun heq => hps (heq ▸ hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma inv_totient_prod_primes {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (1 : ℝ) / (Nat.totient (∏ p ∈ R, p) : ℝ) = ∏ p ∈ R, gTot p := by
  rw [totient_prod_primes hR, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (hR p hp).one_lt.le
  rw [Nat.cast_sub hp1, Nat.cast_one, gTot, one_div]

private lemma prod_union_injOn {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  intro ST₁ h₁ ST₂ h₂ hEq
  have h₁' := Finset.mem_product.mp h₁
  have h₂' := Finset.mem_product.mp h₂
  have hS₁ : ST₁.1 ⊆ Q := Finset.mem_powerset.mp h₁'.1
  have hT₁ : ST₁.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁'.2).1
  have hS₂ : ST₂.1 ⊆ Q := Finset.mem_powerset.mp h₂'.1
  have hT₂ : ST₂.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂'.2).1
  have hpr₁ : ∀ p ∈ ST₁.1 ∪ ST₁.2, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union hS₁ hT₁ hp)
  have hpr₂ : ∀ p ∈ ST₂.1 ∪ ST₂.2, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union hS₂ hT₂ hp)
  have hunion : ST₁.1 ∪ ST₁.2 = ST₂.1 ∪ ST₂.2 := by
    dsimp only at hEq
    rw [← primeFactors_prod_primes hpr₁, ← primeFactors_prod_primes hpr₂, hEq]
  have h1 : ST₁.1 = ST₂.1 := by
    ext p
    constructor
    · intro hp
      have hmem : p ∈ ST₂.1 ∪ ST₂.2 := hunion ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd (hT₂ h) (Finset.disjoint_left.mp hdisj (hS₁ hp))
    · intro hp
      have hmem : p ∈ ST₁.1 ∪ ST₁.2 := hunion.symm ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd (hT₁ h) (Finset.disjoint_left.mp hdisj (hS₂ hp))
  have h2 : ST₁.2 = ST₂.2 := by
    ext p
    constructor
    · intro hp
      have hmem : p ∈ ST₂.1 ∪ ST₂.2 := hunion ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd (hT₁ hp) (Finset.disjoint_left.mp hdisj (hS₂ h))
      · exact h
    · intro hp
      have hmem : p ∈ ST₁.1 ∪ ST₁.2 := hunion.symm ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd (hT₂ hp) (Finset.disjoint_left.mp hdisj (hS₁ h))
      · exact h
  exact Prod.ext h1 h2

private lemma sqfreeMobiusLam_prod_union {Q P' S T : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (hS : S ⊆ Q) (hT : T ⊆ P') :
    sqfreeMobiusLam (∏ p ∈ S ∪ T, p) = (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card := by
  have hpr : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (Finset.union_subset_union hS hT hp)
  have hST_disj : Disjoint S T :=
    Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hT hdisj)
  unfold sqfreeMobiusLam
  rw [primeFactors_prod_primes hpr, Finset.card_union_of_disjoint hST_disj, pow_add]

theorem preSievedDset_squarefree {Q P' : Finset ℕ}
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    ∀ d ∈ preSievedDset Q P' W, Squarefree d := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨⟨S, T⟩, hST, rfl⟩
  have hST' := Finset.mem_product.mp hST
  have hS : S ⊆ Q := Finset.mem_powerset.mp hST'.1
  have hT : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hST'.2).1
  exact squarefree_prod_primes fun p hp => hprime p (Finset.union_subset_union hS hT hp)

private lemma preSievedDset_pos_cop_smooth {N z p_star : ℕ}
    (W : Finset ℕ → Prop) [DecidablePred W] :
    ∀ d ∈ preSievedDset (smallBlockPrimes N z p_star) (largeBlockPrimes N z p_star) W,
      (1 ≤ d ∧ Nat.Coprime N d) ∧ (∀ r : ℕ, r.Prime → r ∣ d → r < z) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨⟨S, T⟩, hST, rfl⟩
  have hST' := Finset.mem_product.mp hST
  have hS : S ⊆ smallBlockPrimes N z p_star := Finset.mem_powerset.mp hST'.1
  have hT : T ⊆ largeBlockPrimes N z p_star := Finset.mem_powerset.mp (Finset.mem_filter.mp hST'.2).1
  have hsub : S ∪ T ⊆ sievePrimes N z := by
    rw [← smallBlock_union_largeBlock N z p_star]
    exact Finset.union_subset_union hS hT
  have hpr : ∀ p ∈ S ∪ T, p.Prime := fun p hp => sievePrimes_prime p (hsub hp)
  have hpos : 1 ≤ ∏ p ∈ S ∪ T, p :=
    Finset.prod_pos fun p hp => (hpr p hp).pos
  have hcop : Nat.Coprime N (∏ p ∈ S ∪ T, p) :=
    Nat.Coprime.prod_right fun p hp => by
      have hsp := mem_sievePrimes_iff.mp (hsub hp)
      exact Nat.coprime_comm.mp (hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2)
  have hsmooth : ∀ r : ℕ, r.Prime → r ∣ ∏ p ∈ S ∪ T, p → r < z := by
    intro r hr hrd
    have hmem : r ∈ (∏ p ∈ S ∪ T, p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrd, by lia⟩
    rw [primeFactors_prod_primes hpr] at hmem
    exact (mem_sievePrimes_iff.mp (hsub hmem)).1
  exact ⟨⟨hpos, hcop⟩, hsmooth⟩

private lemma presieve_ie_indicator (Q : Finset ℕ) (a : ℕ) :
    (if ∀ q ∈ Q, ¬ q ∣ a then (1 : ℝ) else 0) =
      ∑ S ∈ Q.powerset, if ∀ q ∈ S, q ∣ a then (-1 : ℝ) ^ S.card else 0 := by
  have hprod : (if ∀ q ∈ Q, ¬ q ∣ a then (1 : ℝ) else 0) =
      ∏ q ∈ Q, (1 + -(if q ∣ a then (1 : ℝ) else 0)) := by
    split_ifs with hQ
    · symm; exact Finset.prod_eq_one fun q hq => by simp [hQ q hq]
    · push Not at hQ
      rcases hQ with ⟨q, hqQ, hqa⟩
      symm
      exact Finset.prod_eq_zero hqQ (by simp [hqa])
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg]
  split_ifs with hS
  · have hp1 : (∏ q ∈ S, if q ∣ a then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun q hq => by simp [hS q hq]
    rw [hp1, mul_one]
  · push Not at hS
    rcases hS with ⟨q, hqS, hqa⟩
    have hz : (∏ r ∈ S, if r ∣ a then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hqS (by simp [hqa])
    rw [hz, mul_zero]

private lemma ite_iff_and_mul_zero {R P Q : Prop} [Decidable R] [Decidable P] [Decidable Q]
    (h : R ↔ P ∧ Q) (x y : ℝ) :
    (if R then x * y else 0) = (if P then x else 0) * (if Q then y else 0) := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hR : R := h.mpr ⟨hP, hQ⟩
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hQ (h.mp hr).2
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mp hr).1
    simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mp hr).1
    simp [hP, hQ, hR]

/-- Exact factorization of the pointwise divisor sum of `preSievedDset Q P' W` against `a`. -/
theorem preSieved_divisibility_sum_eq {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] (a : ℕ) :
    (∑ d ∈ preSievedDset Q P' W, if d ∣ a then sqfreeMobiusLam d else 0) =
      (if ∀ q ∈ Q, ¬ q ∣ a then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter W, (-1 : ℝ) ^ T.card := by
  unfold preSievedDset
  rw [Finset.sum_image (prod_union_injOn hdisj hprime W)]
  rw [Finset.sum_product]
  have hinner :
      (∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        if (∏ p ∈ S ∪ T, p) ∣ a then sqfreeMobiusLam (∏ p ∈ S ∪ T, p) else 0) =
      (∑ S ∈ Q.powerset, if ∀ q ∈ S, q ∣ a then (-1 : ℝ) ^ S.card else 0) *
        (∑ T ∈ P'.powerset.filter W, if ∀ p ∈ T, p ∣ a then (-1 : ℝ) ^ T.card else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hSsub : S ⊆ Q := Finset.mem_powerset.mp hS
    have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp =>
      hprime p (Finset.union_subset_union hSsub hTsub hp)
    have hdvd_iff : (∏ p ∈ S ∪ T, p) ∣ a ↔ (∀ q ∈ S, q ∣ a) ∧ (∀ p ∈ T, p ∣ a) := by
      rw [← forall_dvd_iff_prod_dvd_of_prime hST_pr a]
      simp [or_imp, forall_and]
    rw [sqfreeMobiusLam_prod_union hdisj hprime hSsub hTsub]
    exact ite_iff_and_mul_zero hdvd_iff ((-1 : ℝ) ^ S.card) ((-1 : ℝ) ^ T.card)
  rw [hinner, ← presieve_ie_indicator Q a]
  congr 1
  have hfilt : (P'.filter (fun p => p ∣ a)).powerset.filter W =
      (P'.powerset.filter W).filter (fun T => ∀ p ∈ T, p ∣ a) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hWT⟩
      refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hWT⟩,
        fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
    · rintro ⟨⟨hTP', hWT⟩, hTa⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP' hp, hTa p hp⟩, hWT⟩
  rw [hfilt]
  exact (Finset.sum_filter (s := P'.powerset.filter W)
    (p := fun T => ∀ p ∈ T, p ∣ a) (f := fun T => (-1 : ℝ) ^ T.card)).symm

/-- Exact factorization of the totient-reciprocal sieve sum over `preSievedDset Q P' W`. -/
theorem preSieved_totient_sum_eq {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    (∑ d ∈ preSievedDset Q P' W, sqfreeMobiusLam d / (Nat.totient d : ℝ)) =
      sieveV gTot Q * ∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gTot p := by
  unfold preSievedDset
  rw [Finset.sum_image (prod_union_injOn hdisj hprime W)]
  rw [Finset.sum_product, sieveV_eq_sum_powerset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hSsub : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp =>
    hprime p (Finset.union_subset_union hSsub hTsub hp)
  have hST_disj : Disjoint S T :=
    Finset.disjoint_of_subset_left hSsub (Finset.disjoint_of_subset_right hTsub hdisj)
  rw [sqfreeMobiusLam_prod_union hdisj hprime hSsub hTsub, div_eq_mul_one_div,
    inv_totient_prod_primes hST_pr, Finset.prod_union hST_disj]
  ring

end PreSievedDivisors

section SieveSpecs

/-- Pre-sieved squarefree Rosser–Iwaniec lower sieve specification `L : External.LowerSieveSpec N z`
using exact inclusion-exclusion on primes `< p_star` not dividing `N` and `DMinus D_RI` on
primes `p_star ≤ p < z` not dividing `N`. -/
def preSievedLowerSieveSpec (N z p_star : ℕ) (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    BuchstabSwitchingK2.External.LowerSieveSpec N z where
  Dset := preSievedDset (smallBlockPrimes N z p_star) (largeBlockPrimes N z p_star) (DMinus D_RI)
  lam := sqfreeMobiusLam
  Dset_pos_cop := fun d hd => (preSievedDset_pos_cop_smooth (DMinus D_RI) d hd).1
  Dset_smooth := fun d hd => (preSievedDset_pos_cop_smooth (DMinus D_RI) d hd).2
  lam_abs := fun d _ => abs_sqfreeMobiusLam_le_one d
  lower_dom := by
    intro a
    set Q := smallBlockPrimes N z p_star
    set P' := largeBlockPrimes N z p_star
    have hdisj : Disjoint Q P' := disjoint_smallBlock_largeBlock N z p_star
    have hprime : ∀ p ∈ Q ∪ P', p.Prime := by
      rw [smallBlock_union_largeBlock]
      exact sievePrimes_prime
    rw [preSieved_divisibility_sum_eq hdisj hprime (DMinus D_RI) a]
    have hP'_pos : ∀ p ∈ P'.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
      (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
    have hri := rosser_iwaniec_pointwise_lower (P'.filter (fun p => p ∣ a)) D_RI hP'_pos hD_RI
    have hri_real :
        (∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter (DMinus D_RI), (-1 : ℝ) ^ T.card) ≤
          if P'.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0 := by
      have hcast :
          ((∑ T ∈ (P'.filter (fun p => p ∣ a)).powerset.filter (DMinus D_RI),
              (-1 : ℤ) ^ T.card : ℤ) : ℝ) ≤
            ((if P'.filter (fun p => p ∣ a) = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) :=
        Int.cast_le.mpr hri
      push_cast at hcast
      simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
    have hQ_nn : (0 : ℝ) ≤ if ∀ q ∈ Q, ¬ q ∣ a then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left hri_real hQ_nn
    refine hmul.trans_eq ?_
    have hiff :
        (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
          ((∀ q ∈ Q, ¬ q ∣ a) ∧ P'.filter (fun p => p ∣ a) = ∅) := by
      constructor
      · intro hall
        refine ⟨fun r hr => ?_, ?_⟩
        · have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr)
          exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have hr' := Finset.mem_filter.mp hr
          have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr'.1)
          exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2 hr'.2
      · rintro ⟨hQ, hP⟩ r hr hpr hndvd
        have hmem : r ∈ Q ∪ P' := by
          rw [smallBlock_union_largeBlock]
          exact mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hndvd⟩
        rcases Finset.mem_union.mp hmem with h | h
        · exact hQ r h
        · intro hra
          exact Finset.notMem_empty r (hP ▸ Finset.mem_filter.mpr ⟨h, hra⟩)
    simpa [one_mul] using (ite_iff_and_mul_zero hiff (1 : ℝ) (1 : ℝ)).symm

/-- Pre-sieved squarefree Rosser–Iwaniec upper sub-sieve family
`U : External.UpperSubSieveFamily N z y` using exact inclusion-exclusion on primes `< p_star`
not dividing `N` and `DPlus (D_RI q)` on primes `p_star ≤ p < z` not dividing `N`. -/
def preSievedUpperSubSieveFamily (N z y p_star : ℕ) (D_RI : ℕ → ℝ)
    (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q) :
    BuchstabSwitchingK2.External.UpperSubSieveFamily N z y where
  Dset q := preSievedDset (smallBlockPrimes N z p_star) (largeBlockPrimes N z p_star) (DPlus (D_RI q))
  lam _ d := sqfreeMobiusLam d
  Dset_pos_cop := fun q _ d hd => (preSievedDset_pos_cop_smooth (DPlus (D_RI q)) d hd).1
  Dset_smooth := fun q _ d hd => (preSievedDset_pos_cop_smooth (DPlus (D_RI q)) d hd).2
  lam_abs := fun _ _ d _ => abs_sqfreeMobiusLam_le_one d
  upper_dom := by
    intro q hq a
    set Q := smallBlockPrimes N z p_star
    set P' := largeBlockPrimes N z p_star
    have hdisj : Disjoint Q P' := disjoint_smallBlock_largeBlock N z p_star
    have hprime : ∀ p ∈ Q ∪ P', p.Prime := by
      rw [smallBlock_union_largeBlock]
      exact sievePrimes_prime
    rw [preSieved_divisibility_sum_eq hdisj hprime (DPlus (D_RI q)) a]
    have hP'_pos : ∀ p ∈ P'.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
      (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
    have hri := rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ a)) (D_RI q) hP'_pos
      (hD_RI q hq)
    have hQ_nn : (0 : ℝ) ≤ if ∀ r ∈ Q, ¬ r ∣ a then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left hri hQ_nn
    refine le_trans ?_ hmul
    apply le_of_eq
    have hiff :
        (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
          ((∀ r ∈ Q, ¬ r ∣ a) ∧ P'.filter (fun p => p ∣ a) = ∅) := by
      constructor
      · intro hall
        refine ⟨fun r hr => ?_, ?_⟩
        · have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr)
          exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have hr' := Finset.mem_filter.mp hr
          have hsp := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hr'.1)
          exact hall r (Finset.mem_range.mpr hsp.1) hsp.2.1 hsp.2.2 hr'.2
      · rintro ⟨hQ, hP⟩ r hr hpr hndvd
        have hmem : r ∈ Q ∪ P' := by
          rw [smallBlock_union_largeBlock]
          exact mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hndvd⟩
        rcases Finset.mem_union.mp hmem with h | h
        · exact hQ r h
        · intro hra
          exact Finset.notMem_empty r (hP ▸ Finset.mem_filter.mpr ⟨h, hra⟩)
    simpa [one_mul] using ite_iff_and_mul_zero hiff (1 : ℝ) (1 : ℝ)

/-- Every divisor in `preSievedLowerSieveSpec` is squarefree. -/
theorem preSievedLowerSieveSpec_squarefree (N z p_star : ℕ) (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    ∀ d ∈ (preSievedLowerSieveSpec N z p_star D_RI hD_RI).Dset, Squarefree d := by
  refine preSievedDset_squarefree ?_ (DMinus D_RI)
  rw [smallBlock_union_largeBlock]
  exact sievePrimes_prime

/-- Every divisor in `preSievedUpperSubSieveFamily` is squarefree. -/
theorem preSievedUpperSubSieveFamily_squarefree (N z y p_star : ℕ) (D_RI : ℕ → ℝ)
    (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q) :
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      ∀ d ∈ (preSievedUpperSubSieveFamily N z y p_star D_RI hD_RI).Dset q, Squarefree d := by
  intro q _
  refine preSievedDset_squarefree ?_ (DPlus (D_RI q))
  rw [smallBlock_union_largeBlock]
  exact sievePrimes_prime

/-- Support level bound for `preSievedLowerSieveSpec`: every `d ∈ L.Dset` satisfies
`(d : ℝ) ≤ D_A` whenever `1 < D_RI`, `z ≤ D_RI`, and `(∏ q ∈ smallBlockPrimes N z p_star, q) * D_RI ≤ D_A`. -/
theorem preSievedLowerSieveSpec_le {N z p_star : ℕ} {D_RI D_A : ℝ}
    (hD_RI1 : 1 < D_RI) (hzD : (z : ℝ) ≤ D_RI)
    (hprod : (∏ q ∈ smallBlockPrimes N z p_star, (q : ℝ)) * D_RI ≤ D_A) :
    ∀ d ∈ (preSievedLowerSieveSpec N z p_star D_RI hD_RI1.le).Dset, (d : ℝ) ≤ D_A := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨⟨S, T⟩, hST, rfl⟩
  have hST' := Finset.mem_product.mp hST
  have hprime : ∀ p ∈ smallBlockPrimes N z p_star ∪ largeBlockPrimes N z p_star, p.Prime := by
    rw [smallBlock_union_largeBlock]; exact sievePrimes_prime
  have hP'_lt : ∀ p ∈ largeBlockPrimes N z p_star, (p : ℝ) < D_RI := fun p hp =>
    lt_of_lt_of_le (by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1) hzD
  have hbd := (riRemMinus_modulus_bounds (disjoint_smallBlock_largeBlock N z p_star)
    hprime hD_RI1 hP'_lt hST'.1 hST'.2).2.2
  exact le_trans hbd.le hprod

/-- Convenient `oddPrimorial`-parametrized support level bound for `preSievedLowerSieveSpec`. -/
theorem preSievedLowerSieveSpec_le_of_oddPrimorial {N z p_star : ℕ} {D_RI D_A : ℝ}
    (hEven : Even N) (hD_RI1 : 1 < D_RI) (hzD : (z : ℝ) ≤ D_RI)
    (hprod : (oddPrimorial p_star : ℝ) * D_RI ≤ D_A) :
    ∀ d ∈ (preSievedLowerSieveSpec N z p_star D_RI hD_RI1.le).Dset, (d : ℝ) ≤ D_A := by
  refine preSievedLowerSieveSpec_le hD_RI1 hzD ?_
  have hQ_le : (∏ q ∈ smallBlockPrimes N z p_star, (q : ℝ)) ≤ (oddPrimorial p_star : ℝ) := by
    have hnat := prod_smallBlockPrimes_le_oddPrimorial (N := N) (z := z) (p_star := p_star) hEven
    have hcast : ((∏ q ∈ smallBlockPrimes N z p_star, q : ℕ) : ℝ) ≤ (oddPrimorial p_star : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_prod] using hcast
  exact le_trans (mul_le_mul_of_nonneg_right hQ_le (by linarith)) hprod

/-- Support level bound for `preSievedUpperSubSieveFamily`: every `q ∈ midPrimes N z y` and
`d ∈ U.Dset q` satisfy `((q * d : ℕ) : ℝ) ≤ D_A`. -/
theorem preSievedUpperSubSieveFamily_le {N z y p_star : ℕ} {D_RI : ℕ → ℝ} {D_A : ℝ}
    (hD_RI1 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_RI q)
    (hprod : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (q : ℝ) * ((∏ r ∈ smallBlockPrimes N z p_star, (r : ℝ)) * D_RI q) ≤ D_A) :
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      ∀ d ∈ (preSievedUpperSubSieveFamily N z y p_star D_RI
        (fun q hq => (hD_RI1 q hq).le)).Dset q,
        ((q * d : ℕ) : ℝ) ≤ D_A := by
  intro q hq d hd
  rcases Finset.mem_image.mp hd with ⟨⟨S, T⟩, hST, rfl⟩
  have hST' := Finset.mem_product.mp hST
  have hprime : ∀ p ∈ smallBlockPrimes N z p_star ∪ largeBlockPrimes N z p_star, p.Prime := by
    rw [smallBlock_union_largeBlock]; exact sievePrimes_prime
  have hbd := (riRemPlus_modulus_bounds (disjoint_smallBlock_largeBlock N z p_star)
    hprime (hD_RI1 q hq) hST'.1 hST'.2).2.2
  rw [Nat.cast_mul]
  exact le_trans (mul_le_mul_of_nonneg_left hbd.le (Nat.cast_nonneg q)) (hprod q hq)

/-- Convenient `oddPrimorial`-parametrized support level bound for `preSievedUpperSubSieveFamily`. -/
theorem preSievedUpperSubSieveFamily_le_of_oddPrimorial {N z y p_star : ℕ} {D_RI : ℕ → ℝ} {D_A : ℝ}
    (hEven : Even N) (hD_RI1 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_RI q)
    (hprod : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (q : ℝ) * ((oddPrimorial p_star : ℝ) * D_RI q) ≤ D_A) :
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      ∀ d ∈ (preSievedUpperSubSieveFamily N z y p_star D_RI
        (fun q hq => (hD_RI1 q hq).le)).Dset q,
        ((q * d : ℕ) : ℝ) ≤ D_A := by
  refine preSievedUpperSubSieveFamily_le hD_RI1 fun q hq => ?_
  have hQ_le : (∏ r ∈ smallBlockPrimes N z p_star, (r : ℝ)) ≤ (oddPrimorial p_star : ℝ) := by
    have hnat := prod_smallBlockPrimes_le_oddPrimorial (N := N) (z := z) (p_star := p_star) hEven
    have hcast : ((∏ r ∈ smallBlockPrimes N z p_star, r : ℕ) : ℝ) ≤ (oddPrimorial p_star : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_prod] using hcast
  have h1 : (∏ r ∈ smallBlockPrimes N z p_star, (r : ℝ)) * D_RI q ≤
      (oddPrimorial p_star : ℝ) * D_RI q :=
    mul_le_mul_of_nonneg_right hQ_le (by linarith [hD_RI1 q hq])
  exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)) (hprod q hq)

end SieveSpecs

section TotientMainTermBounds

/-- Exact combinatorial identity for the lower-sieve totient sum in terms of `sieveV` and `T_sum`. -/
theorem preSievedLower_totient_sum_eq (N z p_star : ℕ) (D_RI : ℝ) (hD_RI : 1 ≤ D_RI) :
    let L := preSievedLowerSieveSpec N z p_star D_RI hD_RI
    let Q := smallBlockPrimes N z p_star
    let P' := largeBlockPrimes N z p_star
    (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) =
      sieveV gTot Q * (sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P') := by
  intro L Q P'
  have hdisj : Disjoint Q P' := disjoint_smallBlock_largeBlock N z p_star
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := by
    rw [smallBlock_union_largeBlock]; exact sievePrimes_prime
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  change (∑ d ∈ preSievedDset Q P' (DMinus D_RI), sqfreeMobiusLam d / (Nat.totient d : ℝ)) = _
  rw [preSieved_totient_sum_eq hdisj hprime (DMinus D_RI), ri_main_term_lower_eq gTot D_RI P' hP'_pos]

/-- Exact combinatorial identity for the shifted upper-sieve totient sum at `q ∈ midPrimes N z y`. -/
theorem preSievedUpper_totient_sum_eq (N z y p_star : ℕ) (D_RI : ℕ → ℝ)
    (hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q)
    {q : ℕ} (hq : q ∈ BuchstabSwitchingK2.midPrimes N z y) :
    let U := preSievedUpperSubSieveFamily N z y p_star D_RI hD_RI
    let Q := smallBlockPrimes N z p_star
    let P' := largeBlockPrimes N z p_star
    (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
      (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P')) := by
  intro U Q P'
  have hq_mem := Finset.mem_filter.mp hq
  have hq_ge_z : z ≤ q := (Finset.mem_Ico.mp hq_mem.1).1
  have hq_pr : q.Prime := hq_mem.2.1
  have hfactor :
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
        (1 / ((q : ℝ) - 1)) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hnotdvd : ¬ q ∣ d := fun hqd => by
      have hlt := U.Dset_smooth q hq d hd q hq_pr hqd
      lia
    have hcop : Nat.Coprime q d := hq_pr.coprime_iff_not_dvd.mpr hnotdvd
    rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr, Nat.cast_mul,
      Nat.cast_sub hq_pr.one_lt.le, Nat.cast_one, div_eq_mul_inv, mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, one_mul]
    ring
  rw [hfactor]
  congr 1
  have hdisj : Disjoint Q P' := disjoint_smallBlock_largeBlock N z p_star
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := by
    rw [smallBlock_union_largeBlock]; exact sievePrimes_prime
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  change (∑ d ∈ preSievedDset Q P' (DPlus (D_RI q)), sqfreeMobiusLam d / (Nat.totient d : ℝ)) = _
  rw [preSieved_totient_sum_eq hdisj hprime (DPlus (D_RI q)),
    ri_main_term_upper_eq gTot (D_RI q) P' hP'_pos]

/-- **All-Levels BJS Lower-Sieve Totient Sum Bound** (unconditional on the Buchstab series via
`BuchstabSwitching.External.buchstabSeriesPremise_proved`, parametrized by `AllLevelsMertensCond`). -/
theorem preSievedLower_totient_sum_ge_bjs {N z p_star : ℕ} {D_RI ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := preSievedLowerSieveSpec N z p_star D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) := by
  intro s hD_RI L
  set Q := smallBlockPrimes N z p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s +
            ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; lia
    have hev : (2 * k) % 2 = 0 := by lia
    have hDz' : if (2 * k) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
      simp [hev, hDz]
    exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
  have hIcc_eq : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P'.card, φ (2 * k) = ∑ k ∈ Finset.range P'.card, φ (2 * (k + 1)) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hf_sum :
      ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s ≤ 1 - buchstabf cBuchstab s := by
    have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      hs_ge2 P'.card
    linarith
  have hE_sum :
      ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s ≤
        ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    rw [hIcc_eq (fun m => E_bjs (1 + ε) m s)]
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * (k + 1)) s (by lia) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1))) * Real.exp 2 * h_bjs s := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1)) ≤ C2_bjs c_seq ε :=
            (tauBJS_even_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun m hm => (hc.1 m hm).1.le) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) (Real.exp_pos 2).le)
            (h_bjs_nonneg s)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hVQ_nn : 0 ≤ sieveV gTot Q := sieveV_gTot_smallBlock_nonneg hEven
  have hVN_eq : BuchstabSwitching.External.VN N z = sieveV gTot Q * sieveV gTot P' := by
    rw [← sieveV_gTot_sievePrimes_eq_VN, ← smallBlock_union_largeBlock N z p_star]
    unfold sieveV
    exact Finset.prod_union (disjoint_smallBlock_largeBlock N z p_star)
  rw [preSievedLower_totient_sum_eq N z p_star D_RI hD_RI, hVN_eq]
  have h1 :
      sieveV gTot P' * (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) ≤
        sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' := by
    have h2 :
        sieveV gTot P' *
            (∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s +
              ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) ≤
          sieveV gTot P' *
            ((1 - buchstabf cBuchstab s) + ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) :=
      mul_le_mul_of_nonneg_left (add_le_add hf_sum hE_sum) hVP'_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hVQ_nn
  linarith

/-- Specialization of `preSievedLower_totient_sum_ge_bjs` to `constDecaySeq`. -/
theorem preSievedLower_totient_sum_ge_bjs_const {N z p_star : ℕ} {D_RI ε : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := preSievedLowerSieveSpec N z p_star D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        (buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) :=
  preSievedLower_totient_sum_ge_bjs hEven hz2 hDz hε0 hε validDecaySeq_const hMertens

/-- **All-Levels BJS Upper-Sieve Shifted Totient Sum Bound** (unconditional on the Buchstab
series via `BuchstabSwitching.External.buchstabSeriesPremise_proved`, parametrized by
`AllLevelsMertensCond`). -/
theorem preSievedUpper_totient_sum_le_bjs {N z y p_star : ℕ} {D_RI : ℕ → ℝ} {ε : ℝ}
    {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := preSievedUpperSubSieveFamily N z y p_star D_RI hD_RI
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q) := by
  intro hD_RI U q hq s_q
  set Q := smallBlockPrimes N z p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge1 : 1 ≤ s_q := by
    rw [show s_q = Real.log (D_RI q) / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1),
      one_mul]
    exact Real.log_le_log (by positivity) (hDz q hq)
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hIcc_eq : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P'.card, φ (2 * k - 1) = ∑ k ∈ Finset.range P'.card, φ (2 * k + 1) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s_q +
            ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s_q) := by
    rw [hIcc_eq (fun m => T_sum gTot m (D_RI q) P'), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 : 1 ≤ 2 * k + 1 := by lia
    have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI q else (z : ℝ) ≤ D_RI q := by
      simp [hDz q hq]
    exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
  have hF_sum :
      1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s_q ≤ buchstabF cBuchstab s_q :=
    BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs_ge1 P'.card
  have hE_sum :
      ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s_q ≤
        ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q := by
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s_q
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * k + 1) * Real.exp 2 * h_bjs s_q :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * k + 1) s_q (by lia) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1)) * Real.exp 2 * h_bjs s_q := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1) ≤ C1_bjs c_seq ε :=
            (tauBJS_odd_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun m hm => (hc.1 m hm).1.le) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) (Real.exp_pos 2).le)
            (h_bjs_nonneg s_q)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hVQ_nn : 0 ≤ sieveV gTot Q := sieveV_gTot_smallBlock_nonneg hEven
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.1.two_le
    have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hVN_eq : BuchstabSwitching.External.VN N z = sieveV gTot Q * sieveV gTot P' := by
    rw [← sieveV_gTot_sievePrimes_eq_VN, ← smallBlock_union_largeBlock N z p_star]
    unfold sieveV
    exact Finset.prod_union (disjoint_smallBlock_largeBlock N z p_star)
  rw [preSievedUpper_totient_sum_eq N z y p_star D_RI hD_RI hq, hVN_eq]
  have h1 :
      sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P' ≤
        sieveV gTot P' *
          (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q) := by
    have h2 :
        sieveV gTot P' *
            (1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s_q +
              ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s_q) ≤
          sieveV gTot P' *
            (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q) :=
      mul_le_mul_of_nonneg_left (add_le_add hF_sum hE_sum) hVP'_nn
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hVQ_nn
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hq_sub_pos).le
  calc (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P'))
      ≤ (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q *
          (sieveV gTot P' *
            (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q))) := h3
    _ = (sieveV gTot Q * sieveV gTot P' / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab s_q + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s_q) := by ring

/-- Specialization of `preSievedUpper_totient_sum_le_bjs` to `constDecaySeq`. -/
theorem preSievedUpper_totient_sum_le_bjs_const {N z y p_star : ℕ} {D_RI : ℕ → ℝ} {ε : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let hD_RI : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := preSievedUpperSubSieveFamily N z y p_star D_RI hD_RI
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab s_q + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s_q) :=
  preSievedUpper_totient_sum_le_bjs hEven hz2 hDz hε0 hε validDecaySeq_const hMertens

/-- **Finite-Terminating Per-Level Lower-Sieve Totient Sum Bound** (mirrors
`finite_buchstab_lower_bound`, accepting arbitrary `K_seq ≥ 1` without requiring `ε ≤ 1 / 74`). -/
theorem preSievedLower_totient_sum_ge_finite {N z p_star : ℕ} {D_RI : ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (K_even : ℕ)
    (hTerm : ∀ k, K_even < k → T_sum gTot (2 * k) D_RI (largeBlockPrimes N z p_star) = 0)
    (K_seq u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ K_seq (2 * k))
    (hu_seq : ∀ k ∈ Finset.Icc 1 K_even,
      1 ≤ u_seq (2 * k) ∧ u_seq (2 * k) ≤ u_bjs (2 * k) D_RI (z : ℝ))
    (hCond : ∀ k ∈ Finset.Icc 1 K_even,
      AllLevelsMertensCondFrom gTot (largeBlockPrimes N z p_star)
        (u_seq (2 * k)) (K_seq (2 * k))) :
    let s := Real.log D_RI / Real.log (z : ℝ)
    let hD_RI : 1 ≤ D_RI := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := preSievedLowerSieveSpec N z p_star D_RI hD_RI
    BuchstabSwitching.External.VN N z *
        (buchstabf cBuchstab s -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) := by
  intro s hD_RI L
  set Q := smallBlockPrimes N z p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hT_split :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' =
        ∑ k ∈ Finset.Icc 1 K_even, T_sum gTot (2 * k) D_RI P' := by
    rcases le_or_gt K_even P'.card with hKP | hPK
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hKP)]
      intro k hk hnk
      rw [Finset.mem_Icc] at hk hnk
      exact hTerm k (by lia)
    · rw [Finset.sum_subset (Finset.Icc_subset_Icc_right hPK.le)]
      intro k hk hnk
      rw [Finset.mem_Icc] at hk hnk
      exact T_sum_eq_zero_of_card_lt (by lia)
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 K_even, T_sum gTot (2 * k) D_RI P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s +
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; lia
    have hev : (2 * k) % 2 = 0 := by lia
    have hDz' : if (2 * k) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
      simp [hev, hDz]
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk1 hz1 hDz' hP' hg
      (hK_seq k hk) (hu_seq k hk).1 (hu_seq k hk).2 (hCond k hk)
  have hf_br := BuchstabSwitching.External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
    hs_ge2 K_even
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hVQ_nn : 0 ≤ sieveV gTot Q := sieveV_gTot_smallBlock_nonneg hEven
  have hVN_eq : BuchstabSwitching.External.VN N z = sieveV gTot Q * sieveV gTot P' := by
    rw [← sieveV_gTot_sievePrimes_eq_VN, ← smallBlock_union_largeBlock N z p_star]
    unfold sieveV
    exact Finset.prod_union (disjoint_smallBlock_largeBlock N z p_star)
  rw [preSievedLower_totient_sum_eq N z p_star D_RI hD_RI, hVN_eq, hT_split]
  have h1 :
      sieveV gTot P' *
          (buchstabf cBuchstab s - ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) ≤
        sieveV gTot P' - ∑ k ∈ Finset.Icc 1 K_even, T_sum gTot (2 * k) D_RI P' := by
    have h2 :
        sieveV gTot P' *
            (buchstabf cBuchstab s - ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) ≤
          sieveV gTot P' *
            ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s) -
              ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) s) :=
      mul_le_mul_of_nonneg_left (by linarith) hVP'_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hVQ_nn
  linarith

/-- **Finite-Terminating Per-Level Upper-Sieve Shifted Totient Sum Bound** (mirrors
`finite_buchstab_upper_bound`, accepting arbitrary `K_seq ≥ 1` without requiring `ε ≤ 1 / 74`). -/
theorem preSievedUpper_totient_sum_le_finite {N z y p_star : ℕ} {D_RI : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_RI q)
    {q : ℕ} (hq : q ∈ BuchstabSwitchingK2.midPrimes N z y)
    (K_odd : ℕ)
    (hTerm : ∀ k, K_odd ≤ k → T_sum gTot (2 * k + 1) (D_RI q) (largeBlockPrimes N z p_star) = 0)
    (K_seq u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ K_seq (2 * k + 1))
    (hu_seq : ∀ k ∈ Finset.range K_odd,
      1 ≤ u_seq (2 * k + 1) ∧ u_seq (2 * k + 1) ≤ u_bjs (2 * k + 1) (D_RI q) (z : ℝ))
    (hCond : ∀ k ∈ Finset.range K_odd,
      AllLevelsMertensCondFrom gTot (largeBlockPrimes N z p_star)
        (u_seq (2 * k + 1)) (K_seq (2 * k + 1))) :
    let hD_RI : ∀ r ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_RI r := fun r hr =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz r hr)
    let U := preSievedUpperSubSieveFamily N z y p_star D_RI hD_RI
    let s_q := Real.log (D_RI q) / Real.log (z : ℝ)
    (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
      (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
        (buchstabF cBuchstab s_q +
          ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by
  intro hD_RI U s_q
  set Q := smallBlockPrimes N z p_star
  set P' := largeBlockPrimes N z p_star
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hs_ge1 : 1 ≤ s_q := by
    rw [show s_q = Real.log (D_RI q) / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1),
      one_mul]
    exact Real.log_le_log (by positivity) (hDz q hq)
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hIcc_eq :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) (D_RI q) P' =
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) (D_RI q) P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_split :
      ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) (D_RI q) P' =
        ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P' := by
    rcases le_or_gt K_odd P'.card with hKP | hPK
    · rw [← Finset.sum_subset (Finset.range_mono hKP)]
      intro k hk hnk
      rw [Finset.mem_range] at hk hnk
      exact hTerm k (by lia)
    · rw [Finset.sum_subset (Finset.range_mono hPK.le)]
      intro k hk hnk
      rw [Finset.mem_range] at hk hnk
      exact T_sum_eq_zero_of_card_lt (by lia)
  have hT_ub :
      ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P' ≤
        sieveV gTot P' *
          (∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s_q +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ 2 * k + 1 := by lia
    have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI q else (z : ℝ) ≤ D_RI q := by
      simp [hDz q hq]
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk1 hz1 hDz' hP' hg
      (hK_seq k hk) (hu_seq k hk).1 (hu_seq k hk).2 (hCond k hk)
  have hF_br := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
    hs_ge1 K_odd
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hVQ_nn : 0 ≤ sieveV gTot Q := sieveV_gTot_smallBlock_nonneg hEven
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
    linarith
  have hVN_eq : BuchstabSwitching.External.VN N z = sieveV gTot Q * sieveV gTot P' := by
    rw [← sieveV_gTot_sievePrimes_eq_VN, ← smallBlock_union_largeBlock N z p_star]
    unfold sieveV
    exact Finset.prod_union (disjoint_smallBlock_largeBlock N z p_star)
  rw [preSievedUpper_totient_sum_eq N z y p_star D_RI hD_RI hq, hVN_eq, hIcc_eq, hT_split]
  have h1 :
      sieveV gTot P' + ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P' ≤
        sieveV gTot P' *
          (buchstabF cBuchstab s_q +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by
    have h2 :
        sieveV gTot P' *
            (1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) ≤
          sieveV gTot P' *
            (buchstabF cBuchstab s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) :=
      mul_le_mul_of_nonneg_left (add_le_add hF_br le_rfl) hVP'_nn
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hVQ_nn
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hq_sub_pos).le
  calc (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q *
          (sieveV gTot P' + ∑ k ∈ Finset.range K_odd, T_sum gTot (2 * k + 1) (D_RI q) P'))
      ≤ (1 / ((q : ℝ) - 1)) *
        (sieveV gTot Q *
          (sieveV gTot P' *
            (buchstabF cBuchstab s_q +
              ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q))) := h3
    _ = (sieveV gTot Q * sieveV gTot P' / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab s_q +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) s_q) := by ring

end TotientMainTermBounds

end

end BuchstabSwitchingK2.TailPureGRH

import BuchstabSwitchingK2.FiniteSlabs.CoarseTypes
import BuchstabSwitchingK2.FiniteSlabs.CoarseBinSoundness
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Bin-Level Bounded-Multiplicity Rosser Sieve Soundness (`CoarseSieveSoundness.lean`)

Establishes the complete combinatorial soundness of the bin-level bounded-multiplicity Rosser
sieve used in `CoarseTypes.lean` (`addGapBinList`, `addCountBinSciList`, `computeOctaveHead`):
1. `alt_choose_sum_eq` & `bonferroni_elemSymm_bounds`: exact deterministic Bonferroni
   inequalities `0 ≤ (-1)^M (∑_{r ≤ M} (-1)^r e_r(g, P) - ∏_{p ∈ P} (1 - g p)) ≤ e_{M+1}(g, P)`.
2. `binRosserDivisorSum` & `binRosser_sandwich`: exact upper/lower sieve sandwich for any
   disjoint list of prime bins with per-bin even upper cap `ma0` and odd lower cap `ma0 + 1`.
3. `binRosser_abs_rem_le`: bounds `|binRosserDivisorSum R side cap bins|` by
   `binRosserSupportCount side cap bins * B` whenever `|R d| ≤ B` on all divisors in the support
   (all odd, squarefree, coprime to `N`, with `Real.log d ≤ cap * step`).
4. `binRosser_gap_step`: exact inductive expectation-gap bound connecting `binRosserDivisorSum`
   directly to `CoarseTypes.addGapBinList`, with one-line prime-deletion monotonicity (`p ∣ N`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-! ## 1. Elementary Symmetric Sums & Exact Deterministic Bonferroni Inequalities -/

/-- Exact `r`-th elementary symmetric sum `e_r(g, P) = ∑_{T ⊆ P, |T| = r} ∏_{p ∈ T} g p`. -/
noncomputable def coarseElemSymm (r : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard r, ∏ p ∈ T, g p

theorem coarseElemSymm_zero (g : ℕ → ℝ) (P : Finset ℕ) : coarseElemSymm 0 g P = 1 := by
  simp [coarseElemSymm]

theorem coarseElemSymm_nonneg {r : ℕ} {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, 0 ≤ g p) :
    0 ≤ coarseElemSymm r g P := by
  unfold coarseElemSymm
  exact Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun p hp =>
    hg p ((Finset.mem_powersetCard.mp hT).1 hp)

theorem elemSymm_mono_subset {r : ℕ} {g : ℕ → ℝ} {Q P : Finset ℕ}
    (hQP : Q ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p) :
    coarseElemSymm r g Q ≤ coarseElemSymm r g P := by
  unfold coarseElemSymm
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hQP) ?_
  intro T hT _
  exact Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hT).1 hp)

theorem elemSymm_insert {r : ℕ} {g : ℕ → ℝ} {a : ℕ} {P : Finset ℕ} (ha : a ∉ P) :
    coarseElemSymm (r + 1) g (insert a P) = coarseElemSymm (r + 1) g P + g a * coarseElemSymm r g P := by
  unfold coarseElemSymm
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro s hs t ht hst
      have has : a ∉ s := fun h => ha ((Finset.mem_powersetCard.mp hs).1 h)
      have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
      have h1 : (insert a s).erase a = (insert a t).erase a := congrArg (fun u => u.erase a) hst
      rwa [Finset.erase_insert has, Finset.erase_insert hat] at h1
  · rw [Finset.disjoint_left]
    intro T hTP hTim
    rcases Finset.mem_image.mp hTim with ⟨S, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hTP).1 (Finset.mem_insert_self a S))

/-- Maclaurin upper bound: `e_r(g, P) ≤ (∑_{p ∈ P} g p)^r / r!` for all `g ≥ 0`. -/
theorem elemSymm_le_pow_div_fact (r : ℕ) {g : ℕ → ℝ} {P : Finset ℕ} (hg : ∀ p ∈ P, 0 ≤ g p) :
    coarseElemSymm r g P ≤ (∑ p ∈ P, g p) ^ r / (r.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [coarseElemSymm]
    | succ k =>
      have hem : Finset.powersetCard (k + 1) (∅ : Finset ℕ) = ∅ := by simp
      simp [coarseElemSymm, hem]
  | @insert a P ha ih =>
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a P)
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    cases r with
    | zero => simp [coarseElemSymm]
    | succ k =>
      rw [elemSymm_insert ha, Finset.sum_insert ha]
      have h1 := ih (k + 1) hgP
      have h2 := ih k hgP
      set S : ℝ := ∑ p ∈ P, g p
      have hS0 : 0 ≤ S := Finset.sum_nonneg hgP
      -- By binomial expansion, `S^(k+1) + (k+1) * g a * S^k ≤ (g a + S)^(k+1)`!
      have hbin : S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * g a * S ^ k ≤ (g a + S) ^ (k + 1) := by
        rw [add_comm (g a) S, add_pow]
        have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢; omega
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => S ^ i * g a ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ)) hsub fun i _ _ =>
          mul_nonneg (mul_nonneg (pow_nonneg hS0 i) (pow_nonneg hga (k + 1 - i))) (Nat.cast_nonneg _)
        rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hsum_le
        have hc1 : Nat.choose (k + 1) k = k + 1 := by
          rw [Nat.choose_symm_add]; simp
        have hc2 : Nat.choose (k + 1) (k + 1) = 1 := Nat.choose_self _
        have hsub1 : k + 1 - k = 1 := by omega
        have hsub2 : k + 1 - (k + 1) = 0 := by omega
        rw [hc1, hc2, hsub1, hsub2, pow_one, pow_zero] at hsum_le
        change _ ≤ ∑ i ∈ Finset.range (k + 2), S ^ i * g a ^ (k + 1 - i) * ↑((k + 1).choose i)
        push_cast at hsum_le ⊢
        linarith
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hmul : S ^ (k + 1) / ((k + 1).factorial : ℝ) + g a * (S ^ k / (k.factorial : ℝ)) =
          (S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * g a * S ^ k) / ((k + 1).factorial : ℝ) := by
        rw [hfac_eq]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hk1, hkf]
      have hcomb : coarseElemSymm (k + 1) g P + g a * coarseElemSymm k g P ≤
          S ^ (k + 1) / ((k + 1).factorial : ℝ) + g a * (S ^ k / (k.factorial : ℝ)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hga)
      exact hcomb.trans (hmul.le.trans (div_le_div_of_nonneg_right hbin hfac_pos.le))

/-- Disjoint-union convolution for elementary symmetric sums:
    `e_r(g, A ∪ B) = ∑_{k=0}^r e_k(g, A) * e_{r-k}(g, B)`. -/
theorem elemSymm_union (r : ℕ) {g : ℕ → ℝ} {A B : Finset ℕ} (hdisj : Disjoint A B) :
    coarseElemSymm r g (A ∪ B) = ∑ k ∈ Finset.range (r + 1), coarseElemSymm k g A * coarseElemSymm (r - k) g B := by
  induction A using Finset.induction_on generalizing r with
  | empty =>
    rw [Finset.empty_union, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range r, coarseElemSymm (k + 1) g ∅ * coarseElemSymm (r - (k + 1)) g B = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hem : Finset.powersetCard (k + 1) (∅ : Finset ℕ) = ∅ := by simp
        simp [coarseElemSymm, hem]
    rw [hrest, zero_add, coarseElemSymm_zero, one_mul, Nat.sub_zero]
  | @insert a A ha ih =>
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a A)
    have hdisj' : Disjoint A B := Disjoint.mono_left (Finset.subset_insert a A) hdisj
    have haAB : a ∉ A ∪ B := by simp [ha, haB]
    rw [Finset.insert_union]
    cases r with
    | zero => simp [coarseElemSymm]
    | succ m =>
      rw [elemSymm_insert haAB, ih (m + 1) hdisj', ih m hdisj']
      rw [Finset.sum_range_succ' (fun k => coarseElemSymm k g (insert a A) * coarseElemSymm (m + 1 - k) g B)]
      rw [Finset.sum_range_succ' (fun k => coarseElemSymm k g A * coarseElemSymm (m + 1 - k) g B)]
      simp only [Nat.sub_zero, coarseElemSymm_zero, one_mul, Nat.succ_sub_succ_eq_sub]
      simp_rw [elemSymm_insert ha, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring

/-- Exact alternating binomial prefix identity (`t ≥ 1`):
    `∑_{r=0}^M (-1)^r C(t, r) = (-1)^M C(t - 1, M)`. -/
theorem alt_choose_sum_eq (M : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose t r : ℝ) =
      (-1 : ℝ) ^ M * (Nat.choose (t - 1) M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : Nat.choose t (k + 1) = Nat.choose (t - 1) k + Nat.choose (t - 1) (k + 1) := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq]
      rw [Nat.choose_succ_succ, add_comm]
    rw [hpas, Nat.cast_add, pow_succ]
    ring

/-- Auxiliary identity: `∑_{S ⊆ P} (∏_{p ∈ S} g p) * (∏_{p ∈ P \ S} (1 - g p)) = 1`. -/
private theorem sum_powerset_bern_eq_one (g : ℕ → ℝ) (P : Finset ℕ) :
    ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p)) = 1 := by
  have h := Finset.prod_add (s := P) (f := g) (g := fun p => 1 - g p)
  have h1 : ∏ p ∈ P, (g p + (1 - g p)) = 1 := by
    refine Finset.prod_eq_one fun p _ => by ring
  rw [h1] at h
  exact h.symm

/-- Exact moment identity: `∑_{S ⊆ P} w(S) * C(|S|, r) = e_r(g, P)`. -/
private theorem sum_powerset_bern_mul_choose (r : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) :
    ∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) * (Nat.choose S.card r : ℝ) =
      coarseElemSymm r g P := by
  have hchoose : ∀ S : Finset ℕ, (Nat.choose S.card r : ℝ) =
      ∑ T ∈ S.powersetCard r, (1 : ℝ) := fun S => by
    simp [Finset.card_powersetCard]
  simp_rw [hchoose, Finset.mul_sum, mul_one]
  -- Swap sums: `(S ⊆ P, T ⊆ S, |T| = r)` ↔ `(T ∈ P.powersetCard r, U ⊆ P \ T)` with `S = T ∪ U`
  have hswap :
      (∑ S ∈ P.powerset, ∑ T ∈ S.powersetCard r,
        (∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) =
      ∑ T ∈ P.powersetCard r, ∑ U ∈ (P \ T).powerset,
        (∏ p ∈ T ∪ U, g p) * (∏ p ∈ P \ (T ∪ U), (1 - g p)) := by
    have hlhs :
        (∑ S ∈ P.powerset, ∑ T ∈ S.powersetCard r, (∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) =
        ∑ x ∈ P.powerset.sigma (fun S => S.powersetCard r),
          (∏ p ∈ x.1, g p) * (∏ p ∈ P \ x.1, (1 - g p)) :=
      (Finset.sum_sigma P.powerset (fun S => S.powersetCard r)
        (fun x => (∏ p ∈ x.1, g p) * (∏ p ∈ P \ x.1, (1 - g p)))).symm
    have hrhs :
        (∑ T ∈ P.powersetCard r, ∑ U ∈ (P \ T).powerset,
          (∏ p ∈ T ∪ U, g p) * (∏ p ∈ P \ (T ∪ U), (1 - g p))) =
        ∑ y ∈ (P.powersetCard r).sigma (fun T => (P \ T).powerset),
          (∏ p ∈ y.1 ∪ y.2, g p) * (∏ p ∈ P \ (y.1 ∪ y.2), (1 - g p)) :=
      (Finset.sum_sigma (P.powersetCard r) (fun T => (P \ T).powerset)
        (fun y => (∏ p ∈ y.1 ∪ y.2, g p) * (∏ p ∈ P \ (y.1 ∪ y.2), (1 - g p)))).symm
    rw [hlhs, hrhs]
    refine Finset.sum_nbij (fun x => ⟨x.2, x.1 \ x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hSP, hTS⟩
      rcases Finset.mem_powersetCard.mp hTS with ⟨hTsub, hTcard⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.mem_powerset.mp hSP), hTcard⟩, ?_⟩
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSP) subset_rfl)
    · intro x hx y hy hxy
      rcases Finset.mem_sigma.mp hx with ⟨_, hTSx⟩
      rcases Finset.mem_sigma.mp hy with ⟨_, hTSy⟩
      have h1 : x.2 = y.2 := by simpa using congrArg Sigma.fst hxy
      have h2 : x.1 \ x.2 = y.1 \ y.2 := by
        cases x; cases y; simp only at h1 hxy; subst h1; simpa using hxy
      have hx1 : x.1 = x.2 ∪ (x.1 \ x.2) := (Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hTSx).1).symm
      have hy1 : y.1 = y.2 ∪ (y.1 \ y.2) := (Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hTSy).1).symm
      cases x; cases y; simp only at h1 h2 hx1 hy1; subst h1; rw [hx1, hy1, h2]
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hTP, hU⟩
      refine ⟨⟨y.1 ∪ y.2, y.1⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, (Finset.mem_powersetCard.mp hTP).2⟩⟩
        exact Finset.union_subset (Finset.mem_powersetCard.mp hTP).1 ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)
      · have hdisj : Disjoint y.1 y.2 := Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
        have hsd : (y.1 ∪ y.2) \ y.1 = y.2 := Finset.union_sdiff_cancel_left hdisj
        cases y; dsimp only at hsd ⊢; rw [hsd]
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hTS⟩
      have hu : x.2 ∪ (x.1 \ x.2) = x.1 := Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hTS).1
      simp only [hu]
  rw [hswap]
  unfold coarseElemSymm
  refine Finset.sum_congr rfl fun T hT => ?_
  have hinner :
      (∑ U ∈ (P \ T).powerset, (∏ p ∈ T ∪ U, g p) * (∏ p ∈ P \ (T ∪ U), (1 - g p))) =
      (∏ p ∈ T, g p) * ∑ U ∈ (P \ T).powerset, (∏ p ∈ U, g p) * (∏ p ∈ (P \ T) \ U, (1 - g p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hdisj : Disjoint T U := Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
    have hsd : P \ (T ∪ U) = (P \ T) \ U := by ext x; simp [and_assoc, not_or]
    rw [Finset.prod_union hdisj, hsd]
    ring
  rw [hinner, sum_powerset_bern_eq_one, mul_one]

/-- **Exact Deterministic Bonferroni Elementary Symmetric Inequality**:
    For any `P : Finset ℕ`, `g : ℕ → ℝ` with `∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1`, and any `M : ℕ`:
    - If `Even M`: `0 ≤ (∑_{r ≤ M} (-1)^r e_r(g, P)) - ∏_{p ∈ P} (1 - g p) ≤ e_{M+1}(g, P)`.
    - If `Odd M`: `0 ≤ ∏_{p ∈ P} (1 - g p) - (∑_{r ≤ M} (-1)^r e_r(g, P)) ≤ e_{M+1}(g, P)`. -/
theorem bonferroni_elemSymm_bounds (M : ℕ) {g : ℕ → ℝ} {P : Finset ℕ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) :
    let V := ∏ p ∈ P, (1 - g p)
    let A := ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r g P
    0 ≤ (-1 : ℝ) ^ M * (A - V) ∧ (-1 : ℝ) ^ M * (A - V) ≤ coarseElemSymm (M + 1) g P := by
  intro V A
  let w : Finset ℕ → ℝ := fun S => (∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))
  have hw0 : ∀ S ∈ P.powerset, 0 ≤ w S := fun S hS =>
    mul_nonneg (Finset.prod_nonneg fun p hp => (hg p (Finset.mem_powerset.mp hS hp)).1)
      (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hg p (Finset.mem_sdiff.mp hp).1).2)
  have hA_eq : A = ∑ S ∈ P.powerset, w S * (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose S.card r : ℝ)) := by
    dsimp only [A]
    simp_rw [← sum_powerset_bern_mul_choose, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun r _ => by dsimp only [w]; ring
  have hV_eq : V = w ∅ := by simp [V, w]
  have hdiff : (-1 : ℝ) ^ M * (A - V) =
      ∑ S ∈ P.powerset, w S * (if S = ∅ then 0 else (Nat.choose (S.card - 1) M : ℝ)) := by
    rw [hA_eq, hV_eq]
    have hempty_mem : (∅ : Finset ℕ) ∈ P.powerset := Finset.empty_mem_powerset P
    have hsplit_A := (Finset.add_sum_erase P.powerset
      (fun S => w S * ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose S.card r : ℝ)) hempty_mem).symm
    have h0term : w ∅ * (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose (∅ : Finset ℕ).card r : ℝ)) = w ∅ := by
      rw [Finset.card_empty, Finset.sum_range_succ']
      have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp
      rw [hz, zero_add]; simp
    rw [hsplit_A, h0term, add_sub_cancel_left, Finset.mul_sum]
    have hrhs_split := (Finset.add_sum_erase P.powerset
      (fun S => w S * (if S = ∅ then 0 else (Nat.choose (S.card - 1) M : ℝ))) hempty_mem).symm
    rw [hrhs_split]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hScard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rw [alt_choose_sum_eq M hScard]
    simp only [hSne, ↓reduceIte]
    have hsq : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ M * (w S * ((-1 : ℝ) ^ M * (Nat.choose (S.card - 1) M : ℝ)))
        = ((-1 : ℝ) ^ M * (-1 : ℝ) ^ M) * (w S * (Nat.choose (S.card - 1) M : ℝ)) := by ring
      _ = w S * (Nat.choose (S.card - 1) M : ℝ) := by rw [hsq, one_mul]
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun S hS => mul_nonneg (hw0 S hS) ?_
    split_ifs <;> positivity
  · rw [← sum_powerset_bern_mul_choose (M + 1) g P]
    refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hw0 S hS)
    split_ifs with hSe
    · exact Nat.cast_nonneg _
    · have ht : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
      have hch : Nat.choose (S.card - 1) M ≤ Nat.choose S.card (M + 1) := by
        have hsub : S.card = (S.card - 1) + 1 := by omega
        conv_rhs => rw [hsub, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      exact_mod_cast hch

/-! ## 2. Bin-Level Bounded-Multiplicity Rosser Sieve (`binRosserDivisorSum`, `binRosser_sandwich`) -/

/-- Specification of one prime bin: `(P_j, cost_j, ma0_j)` where `ma0_j` is even. -/
abbrev CoarseBinSpec := Finset ℕ × ℕ × ℕ

/-- Largest accepted multiplicity `M` from a bin of cost `cost` and even upper cap `ma0` at
    capacity `cap`: always EVEN for `side = false` (upper), and always ODD for `side = true`
    (lower, whenever `cost ≤ cap`). -/
def maxAccAt (side : Bool) (cap cost ma0 : ℕ) : ℕ :=
  if !side then
    -- Largest even `r ≤ ma0` with `r = 0 ∨ minCapCoarse 0 r cost ≤ cap`
    ((List.range (ma0 + 1)).filter (fun r => r % 2 == 0 && (r == 0 || Nat.ble (minCapCoarse 0 r cost) cap))).foldl max 0
  else
    -- Largest odd `r ≤ ma0 + 1` with `r = 1 ∨ minCapCoarse 1 r cost ≤ cap` (for `cost ≤ cap`)
    ((List.range (ma0 + 2)).filter (fun r => r % 2 == 1 && (r == 1 || Nat.ble (minCapCoarse 1 r cost) cap))).foldl max 1

private lemma foldl_max_mem_or_init {P : ℕ → Prop} {xs : List ℕ} {init : ℕ}
    (h : ∀ x ∈ xs, P x) (h0 : P init) : P (xs.foldl max init) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons a tl ih =>
    simp only [List.foldl_cons]
    refine ih (fun x hx => h x (List.mem_cons_of_mem a hx)) ?_
    by_cases hle : init ≤ a
    · rw [max_eq_right hle]; exact h a (List.mem_cons_self ..)
    · rw [max_eq_left (le_of_not_ge hle)]; exact h0

private lemma le_foldl_max {xs : List ℕ} {init x : ℕ} (hx : x ∈ xs) : x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have hge : ∀ (ys : List ℕ) (z : ℕ), z ≤ ys.foldl max z := by
        intro ys; induction ys with
        | nil => intro z; exact le_rfl
        | cons b bs ihb => intro z; simp only [List.foldl_cons]; exact (le_max_left z b).trans (ihb _)
      exact (le_max_right init x).trans (hge tl _)
    · exact ih htl

theorem maxAccAt_even_false (cap cost ma0 : ℕ) : Even (maxAccAt false cap cost ma0) := by
  unfold maxAccAt
  simp only [Bool.not_false, ↓reduceIte]
  have h := foldl_max_mem_or_init (P := fun r => r % 2 = 0)
    (xs := (List.range (ma0 + 1)).filter (fun r => r % 2 == 0 && (r == 0 || Nat.ble (minCapCoarse 0 r cost) cap)))
    (init := 0)
    (fun x hx => by
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
      exact hx.2.1)
    rfl
  exact Nat.even_iff.mpr h

theorem maxAccAt_odd_true (cap cost ma0 : ℕ) : Odd (maxAccAt true cap cost ma0) := by
  unfold maxAccAt
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h := foldl_max_mem_or_init (P := fun r => r % 2 = 1)
    (xs := (List.range (ma0 + 2)).filter (fun r => r % 2 == 1 && (r == 1 || Nat.ble (minCapCoarse 1 r cost) cap)))
    (init := 1)
    (fun x hx => by
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
      exact hx.2.1)
    rfl
  exact Nat.odd_iff.mpr h

theorem maxAccAt_le_false (cap cost ma0 : ℕ) : maxAccAt false cap cost ma0 ≤ ma0 := by
  unfold maxAccAt; simp only [Bool.not_false, ↓reduceIte]
  exact foldl_max_mem_or_init (P := fun r => r ≤ ma0)
    (fun x hx => by simp only [List.mem_filter, List.mem_range] at hx; omega) (Nat.zero_le _)

theorem maxAccAt_le_true (cap cost ma0 : ℕ) : maxAccAt true cap cost ma0 ≤ ma0 + 1 := by
  unfold maxAccAt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact foldl_max_mem_or_init (P := fun r => r ≤ ma0 + 1)
    (fun x hx => by simp only [List.mem_filter, List.mem_range] at hx; omega) (by omega)

/-- Exact characterization of `r ≤ maxAccAt false cap cost ma0` for `1 ≤ r` when `Even ma0`:
    `1 ≤ r ≤ maxAccAt false cap cost ma0 ↔ r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ cap`. -/
theorem le_maxAccAt_false_iff {cap cost ma0 r : ℕ} (hma0 : Even ma0) (hr : 1 ≤ r) :
    r ≤ maxAccAt false cap cost ma0 ↔ r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ cap := by
  have hM_prop : maxAccAt false cap cost ma0 = 0 ∨
      minCapCoarse 0 (maxAccAt false cap cost ma0) cost ≤ cap := by
    unfold maxAccAt; simp only [Bool.not_false, ↓reduceIte]
    exact foldl_max_mem_or_init
      (P := fun x => x = 0 ∨ minCapCoarse 0 x cost ≤ cap)
      (fun x hx => by
        simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hx
        exact hx.2.2)
      (Or.inl rfl)
  have hM_le : maxAccAt false cap cost ma0 ≤ ma0 := maxAccAt_le_false cap cost ma0
  constructor
  · intro hle
    refine ⟨hle.trans hM_le, ?_⟩
    rcases hM_prop with h0 | hmc
    · omega
    · have hmono : minCapCoarse 0 r cost ≤ minCapCoarse 0 (maxAccAt false cap cost ma0) cost := by
        unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
        have : (r - 1) / 2 ≤ (maxAccAt false cap cost ma0 - 1) / 2 := Nat.div_le_div_right (by omega)
        nlinarith
      exact hmono.trans hmc
  · rintro ⟨hrma, hmc⟩
    -- Either `r` is even (so `r` itself is in the filter), or `r` is odd (so `r + 1 ≤ ma0` is even with same `minCapCoarse`!)
    by_cases hev : r % 2 = 0
    · unfold maxAccAt; simp only [Bool.not_false, ↓reduceIte]
      apply le_foldl_max
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
      exact ⟨by omega, hev, Or.inr hmc⟩
    · have hr1_le : r + 1 ≤ ma0 := by
        rcases hma0 with ⟨k, hk⟩; omega
      have hsame : minCapCoarse 0 (r + 1) cost = minCapCoarse 0 r cost := by
        unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
        have : r / 2 = (r - 1) / 2 := by omega
        simp [this]
      have h1 : r + 1 ≤ maxAccAt false cap cost ma0 := by
        unfold maxAccAt; simp only [Bool.not_false, ↓reduceIte]
        apply le_foldl_max
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
        exact ⟨by omega, by omega, Or.inr (hsame.le.trans hmc)⟩
      omega

/-- Exact characterization of `r ≤ maxAccAt true cap cost ma0` for `1 ≤ r` when `Even ma0` and `cost ≤ cap`:
    `1 ≤ r ≤ maxAccAt true cap cost ma0 ↔ r ≤ ma0 + 1 ∧ minCapCoarse 1 r cost ≤ cap`. -/
theorem le_maxAccAt_true_iff {cap cost ma0 r : ℕ} (hma0 : Even ma0) (hcost : cost ≤ cap) (hr : 1 ≤ r) :
    r ≤ maxAccAt true cap cost ma0 ↔ r ≤ ma0 + 1 ∧ minCapCoarse 1 r cost ≤ cap := by
  have hM_prop : maxAccAt true cap cost ma0 = 1 ∨
      minCapCoarse 1 (maxAccAt true cap cost ma0) cost ≤ cap := by
    unfold maxAccAt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact foldl_max_mem_or_init
      (P := fun x => x = 1 ∨ minCapCoarse 1 x cost ≤ cap)
      (fun x hx => by
        simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hx
        exact hx.2.2)
      (Or.inl rfl)
  have hM_le : maxAccAt true cap cost ma0 ≤ ma0 + 1 := maxAccAt_le_true cap cost ma0
  constructor
  · intro hle
    refine ⟨hle.trans hM_le, ?_⟩
    by_cases hr1 : r = 1
    · subst hr1; simpa [minCapCoarse] using hcost
    · rcases hM_prop with h1 | hmc
      · omega
      · have hM_ge2 : 2 ≤ maxAccAt true cap cost ma0 := by omega
        have hmono : minCapCoarse 1 r cost ≤ minCapCoarse 1 (maxAccAt true cap cost ma0) cost := by
          unfold minCapCoarse
          have hr1' : (r == 1) = false := by simp [hr1]
          have hM1' : (maxAccAt true cap cost ma0 == 1) = false := by simp [show maxAccAt true cap cost ma0 ≠ 1 by omega]
          simp only [show (1 == 0) = false by decide, hr1', hM1', Bool.false_eq_true, ↓reduceIte]
          have : (r - 2) / 2 ≤ (maxAccAt true cap cost ma0 - 2) / 2 := Nat.div_le_div_right (by omega)
          nlinarith
        exact hmono.trans hmc
  · rintro ⟨hrma, hmc⟩
    by_cases hodd : r % 2 = 1
    · unfold maxAccAt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply le_foldl_max
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
      exact ⟨by omega, hodd, Or.inr hmc⟩
    · have hr2 : 2 ≤ r := by omega
      have hr1_le : r + 1 ≤ ma0 + 1 := by
        rcases hma0 with ⟨k, hk⟩; omega
      have hsame : minCapCoarse 1 (r + 1) cost = minCapCoarse 1 r cost := by
        unfold minCapCoarse
        have h1 : (r + 1 == 1) = false := beq_false_of_ne (by omega)
        have h2 : (r == 1) = false := beq_false_of_ne (by omega)
        simp only [show (1 == 0) = false by decide, h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hdiv : (r + 1 - 2) / 2 = (r - 2) / 2 := by omega
        rw [hdiv]
      have h1 : r + 1 ≤ maxAccAt true cap cost ma0 := by
        unfold maxAccAt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply le_foldl_max
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
        exact ⟨by omega, by omega, Or.inr (hsame.le.trans hmc)⟩
      omega

/-- Exact bin-level bounded-multiplicity Rosser divisor sum over a list of prime bins
    (head = largest bin, tail = smaller bins). -/
noncomputable def binRosserDivisorSum (f : ℕ → ℝ) : Bool → ℕ → List CoarseBinSpec → ℝ
  | _, _, [] => f 1
  | side, cap, (P, cost, ma0) :: rest =>
    let M := maxAccAt side cap cost ma0
    ∑ r ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ r *
      ∑ T ∈ P.powersetCard r,
        binRosserDivisorSum (fun d => f ((∏ p ∈ T, p) * d))
          (if r % 2 == 1 then !side else side) (cap - r * cost) rest

/-- Exact bin-level bounded-multiplicity Rosser sieve weight at integer `m`. -/
noncomputable def binRosserWeight (side : Bool) (cap : ℕ) (bins : List CoarseBinSpec) (m : ℕ) : ℝ :=
  binRosserDivisorSum (fun d => if d ∣ m then (1 : ℝ) else 0) side cap bins

/-- Exact bin-level Rosser support cardinality upper bound. -/
def binRosserSupportCount : Bool → ℕ → List CoarseBinSpec → ℕ
  | _, _, [] => 1
  | side, cap, (P, cost, ma0) :: rest =>
    let M := maxAccAt side cap cost ma0
    ∑ r ∈ Finset.range (M + 1),
      Nat.choose P.card r *
        binRosserSupportCount (if r % 2 == 1 then !side else side) (cap - r * cost) rest

/-- Strictly decreasing bin costs (largest bin at head), with every bin's `ma0` even and positive cost. -/
def ValidBinSpecs : List CoarseBinSpec → Prop
  | [] => True
  | (P, cost, ma0) :: rest =>
    (∀ p ∈ P, p.Prime) ∧ 0 < cost ∧ Even ma0 ∧
    (∀ b ∈ rest, b.2.1 < cost ∧ Disjoint P b.1) ∧ ValidBinSpecs rest

private lemma dvd_prod_primes_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {m : ℕ} :
    (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP (hsP p hp)).mpr hne
    have hcop_iff : a * (∏ p ∈ s, p) ∣ m ↔ a ∣ m ∧ (∏ p ∈ s, p) ∣ m :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hcop_iff, ih hsP]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact h1
      · exact h2 p hps
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun p hp => h p (Finset.mem_insert_of_mem hp)⟩

/-- **Fundamental Sandwich Theorem for the Bin-Level Bounded-Multiplicity Rosser Sieve**:
    For every valid list of prime bins `bins` and every `m : ℕ`:
    - Upper bound (`side = false`): `1_{∀ b ∈ bins, ∀ p ∈ b.1, ¬ p ∣ m} ≤ binRosserWeight false cap bins m`
    - Lower bound (`side = true`, for `∀ b ∈ bins, b.2.1 ≤ cap`):
      `binRosserWeight true cap bins m ≤ 1_{∀ b ∈ bins, ∀ p ∈ b.1, ¬ p ∣ m}`. -/
theorem binRosser_sandwich (bins : List CoarseBinSpec) (hvalid : ValidBinSpecs bins) (m : ℕ) :
    (∀ cap, (if ∀ b ∈ bins, ∀ p ∈ b.1, ¬ p ∣ m then (1 : ℝ) else 0) ≤
      binRosserWeight false cap bins m) ∧
    (∀ cap, (∀ b ∈ bins, b.2.1 ≤ cap) →
      binRosserWeight true cap bins m ≤
        (if ∀ b ∈ bins, ∀ p ∈ b.1, ¬ p ∣ m then (1 : ℝ) else 0)) := by
  induction bins with
  | nil =>
    simp [binRosserWeight, binRosserDivisorSum]
  | cons head rest ih =>
    rcases head with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨hP_prime, hcost_pos, hma0_even, hrest_lt, hrest_valid⟩
    obtain ⟨ih_up, ih_lo⟩ := ih hrest_valid
    set indR : ℝ := if ∀ b ∈ rest, ∀ p ∈ b.1, ¬ p ∣ m then 1 else 0
    set Sm : Finset ℕ := P.filter (fun p => p ∣ m)
    have hind_all : (if ∀ b ∈ (P, cost, ma0) :: rest, ∀ p ∈ b.1, ¬ p ∣ m then (1 : ℝ) else 0) =
        (if Sm = ∅ then indR else 0) := by
      dsimp only [indR, Sm]
      by_cases hS : P.filter (fun p => p ∣ m) = ∅
      · have hnoP : ∀ p ∈ P, ¬ p ∣ m := fun p hp hd => by
          have : p ∈ P.filter (fun p => p ∣ m) := Finset.mem_filter.mpr ⟨hp, hd⟩
          rw [hS] at this; exact Finset.notMem_empty p this
        have hall : (∀ b ∈ (P, cost, ma0) :: rest, ∀ p ∈ b.1, ¬ p ∣ m) ↔
            (∀ b ∈ rest, ∀ p ∈ b.1, ¬ p ∣ m) := by
          constructor
          · intro h b hb; exact h b (List.mem_cons_of_mem _ hb)
          · intro h b hb
            rcases List.mem_cons.mp hb with rfl | hmem
            · exact hnoP
            · exact h b hmem
        simp only [hS, ↓reduceIte, hall]
      · have hex : ∃ p ∈ P, p ∣ m := by
          rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨p, hp⟩
          exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        rcases hex with ⟨p0, hp0P, hp0m⟩
        have hnot : ¬ (∀ b ∈ (P, cost, ma0) :: rest, ∀ p ∈ b.1, ¬ p ∣ m) :=
          fun h => h (P, cost, ma0) (by simp) p0 hp0P hp0m
        simp only [hS, hnot, ↓reduceIte]
    -- Helper: for any `T ⊆ P`, `binRosserDivisorSum (fun d => if (∏ T) * d ∣ m then 1 else 0)`
    -- equals `if T ⊆ Sm then binRosserWeight side' cap' rest m else 0`!
    have hsplit_T : ∀ (side' : Bool) (cap' : ℕ) (T : Finset ℕ), T ⊆ P →
        binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0) side' cap' rest =
          if T ⊆ Sm then binRosserWeight side' cap' rest m else 0 := by
      intro side' cap' T hTP
      have hcop_all : ∀ d : ℕ, (∀ p ∈ T, ¬ p ∣ d) →
          ((∏ p ∈ T, p) * d ∣ m ↔ (T ⊆ Sm ∧ d ∣ m)) := by
        intro d hd
        have hcop : Nat.Coprime (∏ p ∈ T, p) d := by
          refine Nat.Coprime.prod_left fun p hp => ?_
          exact ((hP_prime p (hTP hp)).coprime_iff_not_dvd).mpr (hd p hp)
        have hcop_iff : (∏ p ∈ T, p) * d ∣ m ↔ (∏ p ∈ T, p) ∣ m ∧ d ∣ m :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        rw [hcop_iff, dvd_prod_primes_iff (fun p hp => hP_prime p (hTP hp))]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp, h1 p hp⟩, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun p hp => (Finset.mem_filter.mp (h1 hp)).2, h2⟩
      -- General helper showing `binRosserDivisorSum` only queries divisors whose prime factors lie in `rest`
      have hgen : ∀ (bs : List CoarseBinSpec) (hvb : ValidBinSpecs bs)
          (hdisj : ∀ b ∈ bs, Disjoint T b.1) (s : Bool) (c : ℕ) (k0 : ℕ)
          (hk0 : ∀ p ∈ T, ¬ p ∣ k0),
          binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * (k0 * d) ∣ m then (1 : ℝ) else 0) s c bs =
            if T ⊆ Sm then binRosserDivisorSum (fun d => if k0 * d ∣ m then (1 : ℝ) else 0) s c bs else 0 := by
        intro bs
        induction bs with
        | nil =>
          intro _ _ s c k0 hk0
          simp only [binRosserDivisorSum, mul_one, hcop_all k0 hk0]
          by_cases hT : T ⊆ Sm <;> simp [hT]
        | cons b bs' ihb =>
          intro hvb hdisj s c k0 hk0
          rcases b with ⟨Q, qcost, qma0⟩
          rcases hvb with ⟨hQ_prime, _, _, _, hvb'⟩
          simp only [binRosserDivisorSum]
          have hdisjQ : Disjoint T Q := hdisj (Q, qcost, qma0) (by simp)
          have hdisj' : ∀ b' ∈ bs', Disjoint T b'.1 := fun b' hb' => hdisj b' (List.mem_cons_of_mem _ hb')
          have hterm : ∀ r ∈ Finset.range (maxAccAt s c qcost qma0 + 1),
              (-1 : ℝ) ^ r * ∑ U ∈ Q.powersetCard r,
                binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * (k0 * ((∏ p ∈ U, p) * d)) ∣ m then (1 : ℝ) else 0)
                  (if r % 2 == 1 then !s else s) (c - r * qcost) bs' =
              if T ⊆ Sm then
                (-1 : ℝ) ^ r * ∑ U ∈ Q.powersetCard r,
                  binRosserDivisorSum (fun d => if k0 * ((∏ p ∈ U, p) * d) ∣ m then (1 : ℝ) else 0)
                    (if r % 2 == 1 then !s else s) (c - r * qcost) bs'
              else 0 := by
            intro r _
            have hsum_eq :
                (∑ U ∈ Q.powersetCard r,
                  binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * (k0 * ((∏ p ∈ U, p) * d)) ∣ m then (1 : ℝ) else 0)
                    (if r % 2 == 1 then !s else s) (c - r * qcost) bs') =
                ∑ U ∈ Q.powersetCard r,
                  if T ⊆ Sm then
                    binRosserDivisorSum (fun d => if k0 * ((∏ p ∈ U, p) * d) ∣ m then (1 : ℝ) else 0)
                      (if r % 2 == 1 then !s else s) (c - r * qcost) bs'
                  else 0 := by
              refine Finset.sum_congr rfl fun U hU => ?_
              have hUQ : U ⊆ Q := (Finset.mem_powersetCard.mp hU).1
              have hk0U : ∀ p ∈ T, ¬ p ∣ k0 * ∏ q ∈ U, q := by
                intro p hp hdiv
                rcases (hP_prime p (hTP hp)).dvd_mul.mp hdiv with h1 | h2
                · exact hk0 p hp h1
                · have hcopU : Nat.Coprime p (∏ q ∈ U, q) := by
                    refine Nat.Coprime.prod_right fun q hq => ?_
                    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisjQ hp (heq ▸ hUQ hq)
                    exact (Nat.coprime_primes (hP_prime p (hTP hp)) (hQ_prime q (hUQ hq))).mpr hne
                  exact (hP_prime p (hTP hp)).not_dvd_one (hcopU.dvd_of_dvd_mul_right (by simpa using h2))
              have hstep := ihb hvb' hdisj' (if r % 2 == 1 then !s else s) (c - r * qcost) (k0 * ∏ q ∈ U, q) hk0U
              simpa only [mul_assoc] using hstep
            rw [hsum_eq]
            by_cases hT : T ⊆ Sm <;> simp [hT]
          rw [Finset.sum_congr rfl hterm]
          by_cases hT : T ⊆ Sm <;> simp [hT]
      have hdisj_rest : ∀ b ∈ rest, Disjoint T b.1 := fun b hb =>
        Disjoint.mono_left hTP (hrest_lt b hb).2
      have hres := hgen rest hrest_valid hdisj_rest side' cap' 1 (fun p hp => (hP_prime p (hTP hp)).not_dvd_one)
      simpa only [one_mul, binRosserWeight] using hres
    -- Now prove both upper (`side = false`) and lower (`side = true`)!
    constructor
    · intro cap
      rw [hind_all]
      unfold binRosserWeight binRosserDivisorSum
      set M := maxAccAt false cap cost ma0
      have hM_even : Even M := maxAccAt_even_false cap cost ma0
      have hsum_simpl :
          (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ P.powersetCard r,
              binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0)
                (if r % 2 == 1 then !false else false) (cap - r * cost) rest) =
          ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) *
            binRosserWeight (if r % 2 == 1 then true else false) (cap - r * cost) rest m := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (∑ T ∈ P.powersetCard r,
            binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0)
              (if r % 2 == 1 then !false else false) (cap - r * cost) rest) =
            ∑ T ∈ P.powersetCard r, if T ⊆ Sm then
              binRosserWeight (if r % 2 == 1 then true else false) (cap - r * cost) rest m else 0 :=
          Finset.sum_congr rfl fun T hT => hsplit_T _ _ T (Finset.mem_powersetCard.mp hT).1
        rw [h1, ← Finset.sum_filter]
        have hfilt : (P.powersetCard r).filter (fun T => T ⊆ Sm) = Sm.powersetCard r := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.filter_subset _ P), hc⟩, hs⟩⟩
        rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        ring
      rw [hsum_simpl]
      have hterm_ge : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) * indR ≤
          (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) *
            binRosserWeight (if r % 2 == 1 then true else false) (cap - r * cost) rest m := by
        intro r hr
        have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          have hr1 : 1 ≤ r := by omega
          have hmc : minCapCoarse 0 r cost ≤ cap := ((le_maxAccAt_false_iff hma0_even hr1).mp hr_le).2
          have hcap_rem : ∀ b ∈ rest, b.2.1 ≤ cap - r * cost := fun b hb => by
            have hlt : b.2.1 < cost := (hrest_lt b hb).1
            have hmc_ge : (r + 1) * cost ≤ minCapCoarse 0 r cost := by
              unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
              have : r ≤ 2 * ((r - 1) / 2) + 2 := by omega
              nlinarith
            have hmul_eq : (r + 1) * cost = r * cost + cost := by ring
            omega
          have hlo := ih_lo (cap - r * cost) hcap_rem
          have hsign : (-1 : ℝ) ^ r = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
          rw [hsign]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose Sm.card r)]
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte]
          have hup := ih_up (cap - r * cost)
          have hsign : (-1 : ℝ) ^ r = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
          rw [hsign]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose Sm.card r)]
      have hge := Finset.sum_le_sum hterm_ge
      rw [← Finset.sum_mul] at hge
      by_cases hSe : Sm = ∅
      · simp only [hSe, ↓reduceIte]
        have hsum1 : ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose (∅ : Finset ℕ).card r : ℝ) = 1 := by
          rw [Finset.card_empty, Finset.sum_range_succ']
          have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp
          rw [hz, zero_add]; simp
        rw [hSe, hsum1, one_mul] at hge
        exact hge
      · simp only [hSe, ↓reduceIte]
        have ht : 1 ≤ Sm.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
        rw [alt_choose_sum_eq M ht, Even.neg_one_pow hM_even, one_mul] at hge
        have hindR0 : 0 ≤ indR := by dsimp [indR]; split_ifs <;> norm_num
        exact (mul_nonneg (Nat.cast_nonneg _) hindR0).trans hge
    · intro cap hcap_all
      rw [hind_all]
      unfold binRosserWeight binRosserDivisorSum
      have hcost_le : cost ≤ cap := hcap_all (P, cost, ma0) (by simp)
      set M := maxAccAt true cap cost ma0
      have hM_odd : Odd M := maxAccAt_odd_true cap cost ma0
      have hsum_simpl :
          (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ P.powersetCard r,
              binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0)
                (if r % 2 == 1 then !true else true) (cap - r * cost) rest) =
          ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) *
            binRosserWeight (if r % 2 == 1 then false else true) (cap - r * cost) rest m := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (∑ T ∈ P.powersetCard r,
            binRosserDivisorSum (fun d => if (∏ p ∈ T, p) * d ∣ m then (1 : ℝ) else 0)
              (if r % 2 == 1 then !true else true) (cap - r * cost) rest) =
            ∑ T ∈ P.powersetCard r, if T ⊆ Sm then
              binRosserWeight (if r % 2 == 1 then false else true) (cap - r * cost) rest m else 0 :=
          Finset.sum_congr rfl fun T hT => hsplit_T _ _ T (Finset.mem_powersetCard.mp hT).1
        rw [h1, ← Finset.sum_filter]
        have hfilt : (P.powersetCard r).filter (fun T => T ⊆ Sm) = Sm.powersetCard r := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.filter_subset _ P), hc⟩, hs⟩⟩
        rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        ring
      rw [hsum_simpl]
      have hterm_le : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) *
            binRosserWeight (if r % 2 == 1 then false else true) (cap - r * cost) rest m ≤
          (-1 : ℝ) ^ r * (Nat.choose Sm.card r : ℝ) * indR := by
        intro r hr
        have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte]
          have hup := ih_up (cap - r * cost)
          have hsign : (-1 : ℝ) ^ r = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
          rw [hsign]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose Sm.card r)]
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte]
          have hcap_rem : ∀ b ∈ rest, b.2.1 ≤ cap - r * cost := by
            intro b hb
            have hlt : b.2.1 < cost := (hrest_lt b hb).1
            cases r with
            | zero => simp; omega
            | succ r' =>
              have hr2 : 2 ≤ r' + 1 := by omega
              have hmc : minCapCoarse 1 (r' + 1) cost ≤ cap :=
                ((le_maxAccAt_true_iff hma0_even hcost_le (by omega)).mp hr_le).2
              have hmc_ge : (r' + 2) * cost ≤ minCapCoarse 1 (r' + 1) cost := by
                unfold minCapCoarse
                have hne1 : (r' + 1 == 1) = false := beq_false_of_ne (by omega)
                simp only [show (1 == 0) = false by decide, hne1, Bool.false_eq_true, ↓reduceIte]
                have : r' + 2 ≤ 2 * ((r' + 1 - 2) / 2) + 4 := by omega
                nlinarith
              have hmul_eq : (r' + 2) * cost = (r' + 1) * cost + cost := by ring
              omega
          have hlo := ih_lo (cap - r * cost) hcap_rem
          have hsign : (-1 : ℝ) ^ r = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
          rw [hsign]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose Sm.card r)]
      have hle := Finset.sum_le_sum hterm_le
      rw [← Finset.sum_mul] at hle
      by_cases hSe : Sm = ∅
      · simp only [hSe, ↓reduceIte]
        have hsum1 : ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose (∅ : Finset ℕ).card r : ℝ) = 1 := by
          rw [Finset.card_empty, Finset.sum_range_succ']
          have hz : ∑ r ∈ Finset.range M, (-1 : ℝ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℝ) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp
          rw [hz, zero_add]; simp
        rw [hSe, hsum1, one_mul] at hle
        exact hle
      · simp only [hSe, ↓reduceIte]
        have ht : 1 ≤ Sm.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
        rw [alt_choose_sum_eq M ht, Odd.neg_one_pow hM_odd] at hle
        have hindR0 : 0 ≤ indR := by dsimp [indR]; split_ifs <;> norm_num
        have hnonpos : -1 * (Nat.choose (Sm.card - 1) M : ℝ) * indR ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (Sm.card - 1) M)]
        exact hle.trans hnonpos

/-! ## 3. Exact Multiplicative Main-Term & Remainder Bound for `binRosserDivisorSum` -/

/-- Linearity of `binRosserDivisorSum` over `f₁ + f₂` and `c * f`. -/
theorem binRosserDivisorSum_add (f₁ f₂ : ℕ → ℝ) (side : Bool) (cap : ℕ) (bins : List CoarseBinSpec) :
    binRosserDivisorSum (fun d => f₁ d + f₂ d) side cap bins =
      binRosserDivisorSum f₁ side cap bins + binRosserDivisorSum f₂ side cap bins := by
  induction bins generalizing f₁ f₂ side cap with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨P, cost, ma0⟩
    simp only [binRosserDivisorSum, ih, Finset.sum_add_distrib, mul_add]

theorem binRosserDivisorSum_const_mul (c : ℝ) (f : ℕ → ℝ) (side : Bool) (cap : ℕ) (bins : List CoarseBinSpec) :
    binRosserDivisorSum (fun d => c * f d) side cap bins = c * binRosserDivisorSum f side cap bins := by
  induction bins generalizing f side cap with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨P, cost, ma0⟩
    simp only [binRosserDivisorSum, ih, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring

/-- Exact finite-sum interchange for `binRosserDivisorSum`. -/
theorem binRosserDivisorSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (side : Bool) (cap : ℕ) (bins : List CoarseBinSpec) :
    binRosserDivisorSum (fun d => ∑ i ∈ s, F i d) side cap bins =
      ∑ i ∈ s, binRosserDivisorSum (F i) side cap bins := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : ∀ (bs : List CoarseBinSpec) (s : Bool) (c : ℕ), binRosserDivisorSum (fun _ => 0) s c bs = 0 := by
      intro bs; induction bs with
      | nil => intro _ _; rfl
      | cons b rest ihb => intro s c; simp [binRosserDivisorSum, ihb]
    simp [hz]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [binRosserDivisorSum_add, ih]

private lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ihT =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes haP (hsP q hq)).mpr (fun heq => ha (heq ▸ hq))
    exact (Nat.squarefree_mul hc).mpr ⟨haP.squarefree, ihT hsP⟩

private lemma prime_dvd_prod_mem {T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ q ∈ T, q) : ∃ q ∈ T, p ∣ q := by
  induction T using Finset.induction_on with
  | empty => simp at hdvd; exact False.elim (hp.ne_one hdvd)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hq, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma validBinSpecs_prime {bins : List CoarseBinSpec} (hvalid : ValidBinSpecs bins)
    {b : CoarseBinSpec} (hb : b ∈ bins) {q : ℕ} (hq : q ∈ b.1) : q.Prime := by
  induction bins with
  | nil => simp at hb
  | cons b1 bs1 ih =>
    rcases b1 with ⟨P1, c1, m1⟩
    rcases hvalid with ⟨hP1, _, _, _, hbs1⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hP1 q hq
    · exact ih hbs1 hmem

/-- **Support-Count Remainder Bound**: if `|R d| ≤ B` for every divisor `d` formed by choosing
    a squarefree product of primes from `bins` with total bin-cost `≤ cap`, then
    `|binRosserDivisorSum R side cap bins| ≤ binRosserSupportCount side cap bins * B`. -/
theorem abs_binRosserDivisorSum_le_supportCount (R : ℕ → ℝ) (bins : List CoarseBinSpec)
    (hvalid : ValidBinSpecs bins) {B : ℝ} (_hB : 0 ≤ B) :
    ∀ (side : Bool) (cap : ℕ) (k0 : ℕ) (_c0 : ℕ),
      (∀ d : ℕ, (∀ p, p ∣ d → p.Prime → ∃ b ∈ bins, p ∈ b.1) → Squarefree d →
        (∃ costD ≤ cap, True) → |R (k0 * d)| ≤ B) →
      |binRosserDivisorSum (fun d => R (k0 * d)) side cap bins| ≤
        (binRosserSupportCount side cap bins : ℝ) * B := by
  induction bins with
  | nil =>
    intro side cap k0 c0 hR
    simp only [binRosserDivisorSum, binRosserSupportCount, Nat.cast_one, one_mul, mul_one]
    simpa using hR 1 (fun p hp hpr => False.elim (hpr.not_dvd_one hp)) squarefree_one ⟨0, Nat.zero_le _, trivial⟩
  | cons b rest ih =>
    rcases b with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨hP_prime, _, _, hrest_lt, hrest_valid⟩
    intro side cap k0 c0 hR
    simp only [binRosserDivisorSum, binRosserSupportCount, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (Nat.choose P.card r : ℝ) * (binRosserSupportCount (if r % 2 == 1 then !side else side) (cap - r * cost) rest : ℝ) * B =
        ∑ _T ∈ P.powersetCard r, (binRosserSupportCount (if r % 2 == 1 then !side else side) (cap - r * cost) rest : ℝ) * B := by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
    rw [hcard]
    refine Finset.sum_le_sum fun T hT => ?_
    have hTP : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
    have hstep := ih hrest_valid (if r % 2 == 1 then !side else side) (cap - r * cost) (k0 * ∏ p ∈ T, p) (c0 + r * cost)
      (fun d hd hsq _ => by
        rw [mul_assoc]
        have hcop : Nat.Coprime (∏ p ∈ T, p) d := by
          refine Nat.Coprime.prod_left fun p hp => ?_
          exact ((hP_prime p (hTP hp)).coprime_iff_not_dvd).mpr fun hpd => by
            rcases hd p hpd (hP_prime p (hTP hp)) with ⟨b', hb', hpb'⟩
            exact Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) hpb'
        have hsqT : Squarefree (∏ p ∈ T, p) := squarefree_prod_primes (fun q hq => hP_prime q (hTP hq))
        refine hR ((∏ p ∈ T, p) * d) ?_ ((Nat.squarefree_mul hcop).mpr ⟨hsqT, hsq⟩) ⟨0, Nat.zero_le _, trivial⟩
        intro p hp hpr
        rcases hpr.dvd_mul.mp hp with h1 | h2
        · rcases prime_dvd_prod_mem hpr h1 with ⟨q, hq, hpq⟩
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (hP_prime q (hTP hq))).mp hpq
          exact ⟨(P, cost, ma0), by simp, heq ▸ hTP hq⟩
        · rcases hd p h2 hpr with ⟨b', hb', hpb'⟩
          exact ⟨b', List.mem_cons_of_mem _ hb', hpb'⟩)
    simpa only [mul_assoc] using hstep

/-! ## 4. Exact Multiplicative Gap Recurrence & `addGapBinList` / `addCountBinSciList` Soundness -/

/-- Exact bin-level Euler product `V(g, bins) = ∏_{b ∈ bins} ∏_{p ∈ b.1} (1 - g p)`. -/
noncomputable def binSieveVol (g : ℕ → ℝ) : List CoarseBinSpec → ℝ
  | [] => 1
  | (P, _, _) :: rest => (∏ p ∈ P, (1 - g p)) * binSieveVol g rest

theorem binSieveVol_pos {g : ℕ → ℝ} {bins : List CoarseBinSpec}
    (hg : ∀ b ∈ bins, ∀ p ∈ b.1, g p < 1) : 0 < binSieveVol g bins := by
  induction bins with
  | nil => simp [binSieveVol]
  | cons b rest ih =>
    rcases b with ⟨P, cost, ma0⟩
    unfold binSieveVol
    refine mul_pos (Finset.prod_pos fun p hp => sub_pos.mpr (hg (P, cost, ma0) (by simp) p hp))
      (ih fun b' hb' => hg b' (List.mem_cons_of_mem _ hb'))

/-- Normalized upper and lower Rosser expectation gaps `(E[w⁺] - V)/V` and `(V - E[w⁻])/V`. -/
noncomputable def binGapPlus (g : ℕ → ℝ) (bins : List CoarseBinSpec) (k : ℕ) : ℝ :=
  (binRosserDivisorSum g false k bins - binSieveVol g bins) / binSieveVol g bins

noncomputable def binGapMinus (g : ℕ → ℝ) (bins : List CoarseBinSpec) (k : ℕ) : ℝ :=
  (binSieveVol g bins - binRosserDivisorSum g true k bins) / binSieveVol g bins

/-- Multiplicativity factorization of `binRosserDivisorSum` across disjoint prime bins. -/
theorem binRosserDivisorSum_mult_mul {g : ℕ → ℝ}
    (hg1 : g 1 = 1)
    (hg_mul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
    (bins : List CoarseBinSpec) (hvalid : ValidBinSpecs bins)
    (side : Bool) (cap : ℕ) {k0 : ℕ}
    (hcop : ∀ b ∈ bins, ∀ p ∈ b.1, Nat.Coprime k0 p) :
    binRosserDivisorSum (fun d => g (k0 * d)) side cap bins =
      g k0 * binRosserDivisorSum g side cap bins := by
  induction bins generalizing side cap k0 with
  | nil =>
    simp [binRosserDivisorSum, hg1]
  | cons b rest ih =>
    rcases b with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨hP_prime, _, _, hrest_lt, hrest_valid⟩
    simp only [binRosserDivisorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTP : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
    have hcop_T : Nat.Coprime k0 (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp => hcop (P, cost, ma0) (by simp) p (hTP hp)
    have hcop_rest_T : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := fun b' hb' q hq => by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
      exact (Nat.coprime_primes (hP_prime p (hTP hp)) (validBinSpecs_prime hrest_valid hb' hq)).mpr hne
    have hcop_rest_k0T : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (k0 * ∏ p ∈ T, p) q := fun b' hb' q hq =>
      (hcop b' (List.mem_cons_of_mem _ hb') q hq).mul_left (hcop_rest_T b' hb' q hq)
    have h1 := ih hrest_valid (if r % 2 == 1 then !side else side) (cap - r * cost) hcop_rest_k0T
    have h2 := ih hrest_valid (if r % 2 == 1 then !side else side) (cap - r * cost) hcop_rest_T
    simp only [mul_assoc] at h1
    rw [h1, h2, hg_mul k0 (∏ p ∈ T, p) hcop_T]
    ring

/-- **Exact One-Bin Gap Recurrence (`binRosser_gap_step`)**:
    proves nonnegativity AND the exact Bonferroni-bounded upper recurrence for both `binGapPlus`
    and `binGapMinus` when prepending bin `(P, cost, ma0)` onto `rest`! -/
theorem binRosser_gap_step {g : ℕ → ℝ}
    (hg1 : g 1 = 1)
    (hg_mul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
    (bins : List CoarseBinSpec) (hvalid : ValidBinSpecs bins)
    (hg : ∀ b ∈ bins, ∀ p ∈ b.1, 0 ≤ g p ∧ g p < 1) :
    (∀ k, 0 ≤ binGapPlus g bins k) ∧
    (∀ k, (∀ b ∈ bins, b.2.1 ≤ k) → 0 ≤ binGapMinus g bins k) := by
  induction bins with
  | nil =>
    simp [binGapPlus, binGapMinus, binRosserDivisorSum, binSieveVol, hg1]
  | cons head rest ih =>
    rcases head with ⟨P, cost, ma0⟩
    rcases hvalid with ⟨hP_prime, hcost_pos, hma0_even, hrest_lt, hrest_valid⟩
    have hgP : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 := fun p hp => hg (P, cost, ma0) (by simp) p hp
    have hgR : ∀ b ∈ rest, ∀ p ∈ b.1, 0 ≤ g p ∧ g p < 1 := fun b hb => hg b (List.mem_cons_of_mem _ hb)
    obtain ⟨ihP, ihM⟩ := ih hrest_valid hgR
    have hVP_pos : 0 < ∏ p ∈ P, (1 - g p) := Finset.prod_pos fun p hp => sub_pos.mpr (hgP p hp).2
    have hVR_pos : 0 < binSieveVol g rest := binSieveVol_pos (fun b hb p hp => (hgR b hb p hp).2)
    have hV_pos : 0 < binSieveVol g ((P, cost, ma0) :: rest) := mul_pos hVP_pos hVR_pos
    have hg_prod : ∀ T : Finset ℕ, T ⊆ P → g (∏ p ∈ T, p) = ∏ p ∈ T, g p := by
      intro T hTP
      induction T using Finset.induction_on with
      | empty => simpa using hg1
      | @insert a s ha ihT =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haP : a.Prime := hP_prime a (hTP (Finset.mem_insert_self a s))
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes haP (hP_prime p (hTP (Finset.mem_insert_of_mem hp)))).mpr
            (fun heq => ha (heq ▸ hp))
        rw [hg_mul a (∏ p ∈ s, p) hcop, ihT (fun p hp => hTP (Finset.mem_insert_of_mem hp))]
    have hcop_T : ∀ T : Finset ℕ, T ⊆ P → ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := by
      intro T hTP b' hb' q hq
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
      exact (Nat.coprime_primes (hP_prime p (hTP hp)) (validBinSpecs_prime hrest_valid hb' hq)).mpr hne
    have hsum_eq : ∀ (side : Bool) (k : ℕ),
        binRosserDivisorSum g side k ((P, cost, ma0) :: rest) =
        ∑ r ∈ Finset.range (maxAccAt side k cost ma0 + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r g P *
            binRosserDivisorSum g (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
      intro side k
      conv_lhs => unfold binRosserDivisorSum
      refine Finset.sum_congr rfl fun r _ => ?_
      have hin : (∑ T ∈ P.powersetCard r,
          binRosserDivisorSum (fun d => g ((∏ p ∈ T, p) * d))
            (if r % 2 == 1 then !side else side) (k - r * cost) rest) =
          coarseElemSymm r g P * binRosserDivisorSum g (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
        unfold coarseElemSymm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTP : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
        rw [binRosserDivisorSum_mult_mul hg1 hg_mul rest hrest_valid _ _ (hcop_T T hTP), hg_prod T hTP]
      rw [hin]; ring
    constructor
    · intro k
      unfold binGapPlus
      rw [div_nonneg_iff]; left; refine ⟨?_, hV_pos.le⟩
      rw [hsum_eq false k]
      set M := maxAccAt false k cost ma0
      have hM_even : Even M := maxAccAt_even_false k cost ma0
      have hbonf := (bonferroni_elemSymm_bounds M (g := g) (P := P) (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).1
      rw [Even.neg_one_pow hM_even, one_mul] at hbonf
      have hterm_ge : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r g P * binSieveVol g rest ≤
          (-1 : ℝ) ^ r * coarseElemSymm r g P *
            binRosserDivisorSum g (if r % 2 == 1 then !false else false) (k - r * cost) rest := by
        intro r hr
        have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have her0 : 0 ≤ coarseElemSymm r g P := coarseElemSymm_nonneg fun p hp => (hgP p hp).1
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, Bool.not_false, ↓reduceIte]
          have hr1 : 1 ≤ r := by omega
          have hmc : minCapCoarse 0 r cost ≤ k := ((le_maxAccAt_false_iff hma0_even hr1).mp hr_le).2
          have hcap_rem : ∀ b ∈ rest, b.2.1 ≤ k - r * cost := fun b hb => by
            have hlt : b.2.1 < cost := (hrest_lt b hb).1
            have hmc_ge : (r + 1) * cost ≤ minCapCoarse 0 r cost := by
              unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
              have : r ≤ 2 * ((r - 1) / 2) + 2 := by omega
              nlinarith
            have hmul_eq : (r + 1) * cost = r * cost + cost := by ring
            omega
          have hgm := ihM (k - r * cost) hcap_rem
          have hle_V : binRosserDivisorSum g true (k - r * cost) rest ≤ binSieveVol g rest := by
            unfold binGapMinus at hgm
            have := (div_nonneg_iff.mp hgm).resolve_right (fun h => by linarith [h.2])
            linarith [this.1]
          rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
          nlinarith
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte]
          have hgp := ihP (k - r * cost)
          have hge_V : binSieveVol g rest ≤ binRosserDivisorSum g false (k - r * cost) rest := by
            unfold binGapPlus at hgp
            have := (div_nonneg_iff.mp hgp).resolve_right (fun h => by linarith [h.2])
            linarith [this.1]
          rw [Even.neg_one_pow (Nat.even_iff.mpr hev)]
          nlinarith
      have h1 := Finset.sum_le_sum hterm_ge
      rw [← Finset.sum_mul] at h1
      have h2 : binSieveVol g ((P, cost, ma0) :: rest) ≤
          (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r g P) * binSieveVol g rest := by
        change (∏ p ∈ P, (1 - g p)) * binSieveVol g rest ≤ _
        exact mul_le_mul_of_nonneg_right (by linarith) hVR_pos.le
      linarith
    · intro k hk_all
      unfold binGapMinus
      rw [div_nonneg_iff]; left; refine ⟨?_, hV_pos.le⟩
      rw [hsum_eq true k]
      have hcost_le : cost ≤ k := hk_all (P, cost, ma0) (by simp)
      set M := maxAccAt true k cost ma0
      have hM_odd : Odd M := maxAccAt_odd_true k cost ma0
      have hbonf := (bonferroni_elemSymm_bounds M (g := g) (P := P) (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).1
      rw [Odd.neg_one_pow hM_odd] at hbonf
      have hterm_le : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r g P *
            binRosserDivisorSum g (if r % 2 == 1 then !true else true) (k - r * cost) rest ≤
          (-1 : ℝ) ^ r * coarseElemSymm r g P * binSieveVol g rest := by
        intro r hr
        have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have her0 : 0 ≤ coarseElemSymm r g P := coarseElemSymm_nonneg fun p hp => (hgP p hp).1
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, Bool.not_true, ↓reduceIte]
          have hgp := ihP (k - r * cost)
          have hge_V : binSieveVol g rest ≤ binRosserDivisorSum g false (k - r * cost) rest := by
            unfold binGapPlus at hgp
            have := (div_nonneg_iff.mp hgp).resolve_right (fun h => by linarith [h.2])
            linarith [this.1]
          rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
          nlinarith
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte]
          have hcap_rem : ∀ b ∈ rest, b.2.1 ≤ k - r * cost := by
            intro b hb
            have hlt : b.2.1 < cost := (hrest_lt b hb).1
            cases r with
            | zero => simp; omega
            | succ r' =>
              have hmc : minCapCoarse 1 (r' + 1) cost ≤ k :=
                ((le_maxAccAt_true_iff hma0_even hcost_le (by omega)).mp hr_le).2
              have hmc_ge : (r' + 2) * cost ≤ minCapCoarse 1 (r' + 1) cost := by
                unfold minCapCoarse
                have hne1 : (r' + 1 == 1) = false := beq_false_of_ne (by omega)
                simp only [show (1 == 0) = false by decide, hne1, Bool.false_eq_true, ↓reduceIte]
                have : r' + 2 ≤ 2 * ((r' + 1 - 2) / 2) + 4 := by omega
                nlinarith
              have hmul_eq : (r' + 2) * cost = (r' + 1) * cost + cost := by ring
              omega
          have hgm := ihM (k - r * cost) hcap_rem
          have hle_V : binRosserDivisorSum g true (k - r * cost) rest ≤ binSieveVol g rest := by
            unfold binGapMinus at hgm
            have := (div_nonneg_iff.mp hgm).resolve_right (fun h => by linarith [h.2])
            linarith [this.1]
          rw [Even.neg_one_pow (Nat.even_iff.mpr hev)]
          nlinarith
      have h1 := Finset.sum_le_sum hterm_le
      rw [← Finset.sum_mul] at h1
      have h2 : (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r g P) * binSieveVol g rest ≤
          binSieveVol g ((P, cost, ma0) :: rest) := by
        change _ ≤ (∏ p ∈ P, (1 - g p)) * binSieveVol g rest
        exact mul_le_mul_of_nonneg_right (by linarith) hVR_pos.le
      linarith

end BuchstabSwitchingK2.FiniteSlabs

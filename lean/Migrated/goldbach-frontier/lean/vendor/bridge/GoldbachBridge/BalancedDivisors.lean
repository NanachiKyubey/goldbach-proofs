import GoldbachBridge.ModulusMoments
import Mathlib.NumberTheory.SelbergSieve

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- Relative local density when an opened divisor acquires a prime.
The two cases describe whether that prime is allowed on the opposite axis. -/
theorem opened_local_density {p : ℝ} (hp : 1 < p) :
    (p / (p + 1)) ^ 2 / (1 - (1 / (p + 1)) ^ 2) = p / (p + 2) ∧
    1 - p / (p + 2) = 2 / (p + 2) ∧ 1 - p / (p + 1) = 1 / (p + 1) := by
  have hne : (p + 1) ^ 2 - 1 ≠ 0 := by nlinarith
  constructor
  · field_simp
    ring
  · constructor <;> field_simp <;> ring

/-- Removing the primes being toggled recovers a unique base for every
member of a complete family. -/
theorem toggle_family_base {α : Type*} [DecidableEq α] (P t d : Finset α)
    (ht : Disjoint t P) (hd : d ⊆ P) :
    (t ∪ d) \ P = t ∧ (t ∪ d) ∩ P = d := by
  have ht' := Finset.disjoint_left.mp ht
  constructor <;> ext p <;> simp only [mem_sdiff, mem_inter, mem_union] <;> grind

/-- Exact signed mass of any collection of full families. A base may have
been chosen because a single member meets the original interval. -/
theorem opened_family_sum {α : Type*} [DecidableEq α] (P : Finset α)
    (bases : Finset (Finset α)) (w : α → ℝ)
    (hb : ∀ t ∈ bases, Disjoint t P) :
    (∑ t ∈ bases, ∑ d ∈ P.powerset, ∏ p ∈ t ∪ d, -w p) =
      (∑ t ∈ bases, ∏ p ∈ t, -w p) * ∏ p ∈ P, (1 - w p) := by
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  calc
    _ = ∑ d ∈ P.powerset, (∏ p ∈ t, -w p) * ∏ p ∈ d, -w p := by
      exact sum_congr rfl fun d hd => prod_union ((hb t ht).mono_right (mem_powerset.mp hd))
    _ = _ := by rw [← mul_sum, ← prod_one_add]; simp [sub_eq_add_neg]

/-- Truncating the positive Euler-product weights at a level retains at
least half their mass if their first log moment is sufficiently small. -/
theorem sieve_mass_below_level {α : Type*} (S : Finset α) (w f : α → ℝ)
    (D : ℝ) (hD : 0 < D) (hw : ∀ a ∈ S, 0 ≤ w a) (hf : ∀ a ∈ S, 0 ≤ f a)
    (hm : 2 * (∑ a ∈ S, w a * f a) ≤ D * ∑ a ∈ S, w a) :
    (∑ a ∈ S, w a) ≤ 2 * ∑ a ∈ S with f a < D, w a := by
  classical
  have h : D * (∑ a ∈ S, w a) ≤
      (∑ a ∈ S, w a * f a) + D * ∑ a ∈ S with f a < D, w a := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    split_ifs with h
    · nlinarith [mul_nonneg (hw a ha) (hf a ha)]
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_not_gt h) (hw a ha)
  apply le_of_mul_le_mul_left _ hD
  linarith

/-- The exact optimal quadratic mass in Mathlib's diagonal form, given
the truncated Möbius transform of the weights. -/
theorem truncated_selberg_main (s : BoundingSieve) (D : ℕ) (w : ℕ → ℝ)
    (G : ℝ) (hG : G = ∑ d ∈ s.prodPrimes.divisors with d ≤ D, s.selbergTerms d)
    (hne : G ≠ 0)
    (hdiag : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        if l ≤ D then (moebius l : ℝ) * s.selbergTerms l / G else 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors,
          if l ≤ D then s.selbergTerms l / G ^ 2 else 0 := by
      refine sum_congr rfl fun l hl => ?_
      rw [hdiag l hl]
      split_ifs
      · have hsf := s.squarefree_of_mem_divisors_prodPrimes hl
        have hm : (moebius l : ℝ) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree hsf
        have hg := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
        rw [div_pow, mul_pow, hm, one_mul]
        field_simp
      · simp
    _ = _ := by rw [← sum_filter, ← sum_div, ← hG]; field_simp

/-- Complementation in the divisors of P takes multiples of l to divisors of P/l. -/
theorem complementary_divisor_sum {P l : ℕ} (hP : P ≠ 0) (hl : l ∣ P) (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = ∑ t ∈ (P/l).divisors, f t := by
  calc
    _ = ∑ d ∈ P.divisors, if P/d ∣ P/l then f (P/d) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hd' := Nat.dvd_of_mem_divisors hd
      have hiff : l ∣ d ↔ P/d ∣ P/l := by
        constructor
        · exact Nat.div_dvd_div_left hd'
        · intro h
          simpa only [Nat.div_div_self hl hP, Nat.div_div_self hd' hP] using
            Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hl) h
      simp only [hiff]
    _ = ∑ t ∈ P.divisors, if t ∣ P/l then f t else 0 :=
      Nat.sum_div_divisors P (fun t => if t ∣ P/l then f t else 0)
    _ = _ := by rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP (Nat.div_dvd_of_dvd hl)]

/-- Bound the upper Möbius inverse that constructs the Selberg weights.
Divisors of P/d are coprime to d because P is squarefree. -/
theorem selberg_inverse_weight_bound (s : BoundingSieve) (D d : ℕ)
    (hd : d ∣ s.prodPrimes) (G : ℝ) (hG : 0 < G)
    (hGsum : G = ∑ l ∈ s.prodPrimes.divisors with l ≤ D, s.selbergTerms l) :
    let y (l : ℕ) := if l ≤ D then (moebius l : ℝ) * s.selbergTerms l / G else 0
    |∑ a ∈ (s.prodPrimes/d).divisorsAntidiagonal,
       (moebius a.1 : ℝ) * y (s.prodPrimes/a.2)| ≤ s.selbergTerms d := by
  let P := s.prodPrimes
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  have hdpos := s.selbergTerms_pos hd
  have hdP : P/d ∣ P := Nat.div_dvd_of_dvd hd
  have hmu (a : ℕ) : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := a)
  let y (l : ℕ) := if l ≤ D then (moebius l : ℝ) * s.selbergTerms l / G else 0
  change |∑ a ∈ (P/d).divisorsAntidiagonal, (moebius a.1 : ℝ) * y (P/a.2)| ≤ _
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℝ) * y (P/b))]
  calc
    _ ≤ ∑ a ∈ (P/d).divisors, |(moebius a : ℝ) * y (P/(P/d/a))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (P/d).divisors, if a ≤ D then s.selbergTerms d / G * s.selbergTerms a else 0 := by
      refine sum_le_sum fun a ha => ?_
      have ha' := Nat.dvd_of_mem_divisors ha
      have hda : d*a ∣ P := by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).mp ha'
      have hcop := Nat.coprime_of_squarefree_mul (s.squarefree_of_dvd_prodPrimes hda)
      have hapos := s.selbergTerms_pos (ha'.trans hdP)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_self hda hP]
      dsimp only [y]
      split_ifs with h h'
      · rw [abs_mul, abs_div, abs_mul, abs_of_pos (s.selbergTerms_pos hda), abs_of_pos hG,
          s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
        calc
          _ ≤ 1 * (1 * (s.selbergTerms d * s.selbergTerms a) / G) := by
            gcongr <;> exact hmu _
          _ = _ := by ring
      · exact False.elim (h' ((Nat.le_of_dvd (Nat.pos_of_mem_divisors
          (Nat.mem_divisors.mpr ⟨hda,hP⟩)) (dvd_mul_left a d)).trans h))
      · simp [mul_nonneg (div_nonneg hdpos.le hG.le) hapos.le]
      · simp
    _ = (s.selbergTerms d / G) * ∑ a ∈ (P/d).divisors with a ≤ D, s.selbergTerms a := by
      rw [← sum_filter, mul_sum]
    _ ≤ (s.selbergTerms d / G) * G := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hdpos.le hG.le)
      rw [hGsum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors (mem_filter.mp ha).1).trans hdP, hP⟩, (mem_filter.mp ha).2⟩
      · exact fun a ha _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1)).le
    _ = _ := div_mul_cancel₀ _ hG.ne'

/-- Optimal Selberg weights with their uniform magnitude bound exist at
every positive cutoff. The arithmetic error retains its exact finite sum. -/
theorem optimal_truncated_sieve (s : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    let G := ∑ l ∈ s.prodPrimes.divisors with l ≤ D, s.selbergTerms l
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, D < d → w d = 0) ∧
      (∀ d, d ∣ s.prodPrimes → |w d| ≤ s.selbergTerms d / s.nu d) ∧
      s.siftedSum ≤ s.totalMass / G + s.errSum (BoundingSieve.lambdaSquared w) := by
  classical
  let P := s.prodPrimes
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  let G := ∑ l ∈ P.divisors with l ≤ D, s.selbergTerms l
  have hG : 0 < G := by
    apply sum_pos'
    · exact fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le
    · exact ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hP⟩, hD⟩,
        s.selbergTerms_pos (one_dvd _)⟩
  let y (l : ℕ) : ℝ := if l ≤ D then (moebius l : ℝ) * s.selbergTerms l / G else 0
  let f (n : ℕ) : ℝ := ∑ a ∈ n.divisorsAntidiagonal, (moebius a.1 : ℝ) * y (P / a.2)
  let w (d : ℕ) : ℝ := if d ∣ P then f (P/d) / s.nu d else 0
  have hf (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, f d = y (P/n) :=
    (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := fun t => y (P/t))).mpr
      (fun _ _ => rfl) n hn
  have hdiag (l : ℕ) (hl : l ∈ P.divisors) :
      (∑ d ∈ P.divisors, if l ∣ d then s.nu d * w d else 0) = y l := by
    have hl' := Nat.dvd_of_mem_divisors hl
    calc
      _ = ∑ d ∈ P.divisors, if l ∣ d then f (P/d) else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have hd' := Nat.dvd_of_mem_divisors hd
        by_cases hld : l ∣ d
        · simp only [hld, if_true, w, hd']
          field_simp [s.nu_ne_zero hd']
        · simp [hld]
      _ = _ := by
        rw [complementary_divisor_sum hP hl', hf _ (Nat.div_pos (Nat.divisor_le hl)
          (Nat.pos_of_mem_divisors hl)), Nat.div_div_self hl' hP]
  have hw1 : w 1 = 1 := by
    have he : f P = G / G := by
      dsimp only [f]
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℝ) * y (P/b)),
        show G / G = (∑ l ∈ P.divisors, if l ≤ D then s.selbergTerms l / G else 0) by
          rw [← sum_filter, ← sum_div]]
      refine sum_congr rfl fun d hd => ?_
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
      dsimp only [y]
      split_ifs
      · have hm : (moebius d : ℝ)^2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes hd)
        linear_combination (s.selbergTerms d / G) * hm
      · simp
    simp [w, he, s.nu_mult.map_one, hG.ne']
  refine ⟨w, hw1, ?_, ?_, ?_⟩
  · intro d hd
    by_cases hdP : d ∣ P
    · have hz : f (P/d) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have hb := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
        have hdiv := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hdP) hb
        rw [Nat.div_div_self hdP hP] at hdiv
        have hbP := hb.trans (Nat.div_dvd_of_dvd hdP)
        have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hbP)
          (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha))
        simp [y, not_le.mpr (hd.trans_le (Nat.le_of_dvd hpos hdiv))]
      simp [w, hdP, hz]
    · simp [w, hdP]
  · intro d hd
    change d ∣ P at hd
    simp only [w, hd, if_true, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
    exact div_le_div_of_nonneg_right (selberg_inverse_weight_bound s D d hd G hG rfl)
      (s.nu_pos_of_dvd_prodPrimes hd).le
  · have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
        (BoundingSieve.upperMoebius_lambdaSquared w hw1)
    rw [truncated_selberg_main s D w G rfl hG.ne' hdiag] at h
    simpa [div_eq_mul_inv] using h

/-- A union bound for the mass of the labels that miss the whole cofactor
interval. Each cofactor can meet at most C labels, each of weight at most M. -/
theorem missed_label_mass {α β : Type*} [DecidableEq α] (L : Finset α) (K : Finset β)
    (hits : β → Finset α) (w : α → ℝ) (C : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hsub : ∀ k ∈ K, hits k ⊆ L) (hcard : ∀ k ∈ K, (hits k).card ≤ C)
    (hw : ∀ l ∈ L, w l ≤ M) :
    (∑ l ∈ L, w l) - (K.card * C : ℕ) * M ≤ ∑ l ∈ L \ K.biUnion hits, w l := by
  have hU : K.biUnion hits ⊆ L := biUnion_subset.mpr hsub
  have hc : (K.biUnion hits).card ≤ K.card * C := calc
    _ ≤ ∑ k ∈ K, (hits k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ K, C := sum_le_sum hcard
    _ = _ := by simp
  have htotal : (∑ l ∈ K.biUnion hits, w l) ≤ (K.card * C : ℕ) * M := calc
    _ ≤ ∑ _l ∈ K.biUnion hits, M := sum_le_sum fun l hl => hw l (hU hl)
    _ = ((K.biUnion hits).card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM
  linarith [sum_sdiff hU (f := w)]

/-- Propagate a row error through Cauchy using the coefficient norm of
the selected blocks. The remaining Gram expression may be signed. -/
theorem localized_gram_charge {x A B E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hx : x ^ 2 ≤ A * (B + E)) :
    |x| ≤ Real.sqrt (A * max B 0) + Real.sqrt (A * E) := by
  have hr := Real.sq_sqrt (mul_nonneg hA (le_max_right B 0))
  have he := Real.sq_sqrt (mul_nonneg hA hE)
  have hpos := mul_nonneg (Real.sqrt_nonneg (A * max B 0)) (Real.sqrt_nonneg (A * E))
  have hs := mul_le_mul_of_nonneg_left (le_max_left B 0) hA
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs]
  nlinarith

end GoldbachBridge.RoughReflection

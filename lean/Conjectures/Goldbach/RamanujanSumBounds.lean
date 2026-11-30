import Mathlib
import Conjectures.Goldbach.RamanujanSumBasics

/-!
# Bounds and structure of the Ramanujan-type sums

This module builds on `Conjectures.Goldbach.RamanujanSumBasics`. Starting from the divisor
expansion of the Ramanujan-type sum `cR q k` proved there, it derives the classical sharp bound
by the greatest common divisor, the vanishing on moduli with a non-squarefree quotient, the value
in the coprime case, and the multiplicativity in the modulus.

Reusable lemmas live in the namespace `Conjectures.Goldbach.RamanujanSumBounds_aux`; the bundled
statement is `Conjectures.Goldbach.RamanujanSumBounds`.

Main facts, all under the hypothesis `2 ≤ q`:

* `cR_eq_sum_gcd_divisors`: `cR q k = ∑ m ∈ (Nat.gcd q k).divisors, m * μ (Nat.div q m)`;
* `norm_cR_le_gcd`: `‖cR q k‖ ≤ (Nat.gcd q k : ℝ)`;
* `cR_eq_zero_of_not_squarefree_quotient`: `cR q k = 0` when `Nat.div q (Nat.gcd q k)` is not
  squarefree;
* `cR_eq_of_gcd_one`: `cR q k = μ q` when `Nat.gcd q k = 1`;
* `norm_cR_le_modulus`: `‖cR q k‖ ≤ (q : ℝ)`.

Further tools: `cR_mul_of_coprime` (multiplicativity in the modulus), `cR_prime_pow` and
`norm_cR_prime_pow_le` (explicit value and bound on prime powers), `div_div_cancel`.

Method and caveats. The bound by the greatest common divisor is not a consequence of the triangle
inequality on the divisor expansion, which only gives the sum of the divisors of `Nat.gcd q k`.
It is obtained from multiplicativity together with the explicit prime-power value. The hypothesis
`2 ≤ q` cannot be removed: with the definition of the companion module, `cR 1 k = 2` while
`Nat.gcd 1 k = 1`, so the bound fails at `q = 1`.
-/

open Conjectures.Goldbach.RamanujanSumBasics_aux

namespace Conjectures.Goldbach.RamanujanSumBounds_aux

/-- For a divisor `d` of `q`, dividing `q` twice by `d` recovers `d`. -/
lemma div_div_cancel {q d : ℕ} (hd : d ∣ q) (hq : q ≠ 0) :
    Nat.div q (Nat.div q d) = d := by
  have hpos : 0 < Nat.div q d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
      (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq))
  have hmul : d * Nat.div q d = q := Nat.mul_div_cancel' hd
  calc Nat.div q (Nat.div q d) = Nat.div (d * Nat.div q d) (Nat.div q d) := by rw [hmul]
    _ = Nat.div (Nat.div q d * d) (Nat.div q d) := by rw [Nat.mul_comm]
    _ = d := Nat.mul_div_cancel_left d hpos

/-- Divisor expansion of the Ramanujan-type sum over the divisors of the greatest common divisor. -/
lemma cR_eq_sum_gcd_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ m ∈ (Nat.gcd q k).divisors,
      ((m : ℤ) : ℂ) * ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  rw [cR_eq_sum_divisors q k hq]
  have hmain : ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) =
      ∑ m ∈ q.divisors, ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) *
      (if m ∣ k then ((m : ℕ) : ℂ) else 0) := by
    refine Finset.sum_nbij (fun d => Nat.div q d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hq0⟩
    · intro d1 hd1 d2 hd2 h
      have h1 : d1 ∣ q := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd1)).1
      have h2 : d2 ∣ q := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd2)).1
      have h' : Nat.div q d1 = Nat.div q d2 := h
      have e1 := div_div_cancel h1 hq0
      have e2 := div_div_cancel h2 hq0
      rw [h'] at e1
      exact e1.symm.trans e2
    · intro m hm
      have hm' : m ∣ q ∧ q ≠ 0 := Nat.mem_divisors.mp (Finset.mem_coe.mp hm)
      refine ⟨Nat.div q m, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm'.1, hq0⟩)
      · exact div_div_cancel hm'.1 hq0
    · intro d hd
      have hd' : d ∣ q := (Nat.mem_divisors.mp hd).1
      rw [div_div_cancel hd' hq0]
  rw [hmain]
  have hfilter : ∑ m ∈ q.divisors, ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) *
      (if m ∣ k then ((m : ℕ) : ℂ) else 0) =
      ∑ m ∈ q.divisors.filter (fun m => m ∣ k),
        ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) * ((m : ℕ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m _
    split_ifs <;> ring
  rw [hfilter]
  have hset : q.divisors.filter (fun m => m ∣ k) = (Nat.gcd q k).divisors := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgpos : 0 < Nat.gcd q k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q k) hqpos
    constructor
    · rintro ⟨⟨hdq, -⟩, hdk⟩
      exact ⟨Nat.dvd_gcd hdq hdk, hgpos.ne'⟩
    · rintro ⟨hdg, -⟩
      have h := Nat.dvd_gcd_iff.mp hdg
      exact ⟨⟨h.1, hq0⟩, h.2⟩
  rw [hset]
  refine Finset.sum_congr rfl ?_
  intro m _
  push_cast
  ring

/-- The sum vanishes when the quotient by the greatest common divisor is not squarefree. -/
lemma cR_eq_zero_of_not_squarefree_quotient (q k : ℕ) (hq : 2 ≤ q)
    (h : ¬ Squarefree (Nat.div q (Nat.gcd q k))) : cR q k = 0 := by
  rw [cR_eq_sum_gcd_divisors q k hq]
  refine Finset.sum_eq_zero ?_
  intro m hm
  have hm' : m ∣ Nat.gcd q k ∧ Nat.gcd q k ≠ 0 := Nat.mem_divisors.mp hm
  have hgm : Nat.gcd q k = m * Nat.div (Nat.gcd q k) m := (Nat.mul_div_cancel' hm'.1).symm
  have hqg : q = Nat.gcd q k * Nat.div q (Nat.gcd q k) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left q k)).symm
  have hqm : q = m * Nat.div q m :=
    (Nat.mul_div_cancel' (hm'.1.trans (Nat.gcd_dvd_left q k))).symm
  have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
  have hkey : Nat.div q m = Nat.div (Nat.gcd q k) m * Nat.div q (Nat.gcd q k) := by
    apply Nat.mul_left_cancel hmpos
    calc m * Nat.div q m = q := hqm.symm
      _ = Nat.gcd q k * Nat.div q (Nat.gcd q k) := hqg
      _ = (m * Nat.div (Nat.gcd q k) m) * Nat.div q (Nat.gcd q k) :=
          congrArg (fun x => x * Nat.div q (Nat.gcd q k)) hgm
      _ = m * (Nat.div (Nat.gcd q k) m * Nat.div q (Nat.gcd q k)) := by ring
  have hdvd : Nat.div q (Nat.gcd q k) ∣ Nat.div q m := by
    rw [hkey]
    exact dvd_mul_left _ _
  have hnsq : ¬ Squarefree (Nat.div q m) := fun hsq => h (Squarefree.squarefree_of_dvd hdvd hsq)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  simp

/-- In the coprime case the sum is the Moebius function of the modulus. -/
lemma cR_eq_of_gcd_one (q k : ℕ) (hq : 2 ≤ q) (h : Nat.gcd q k = 1) :
    cR q k = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [cR_eq_sum_gcd_divisors q k hq, h, Nat.divisors_one, Finset.sum_singleton]
  have h1 : Nat.div q 1 = q := Nat.div_one q
  rw [h1]
  simp

/-- Multiplicativity of the Ramanujan-type sum in the modulus. -/
lemma cR_mul_of_coprime {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    cR (a * b) k = cR a k * cR b k := by
  have hab2 : 2 ≤ a * b := by nlinarith
  rw [cR_eq_sum_divisors (a * b) k hab2, cR_eq_sum_divisors a k ha, cR_eq_sum_divisors b k hb,
    Finset.sum_mul_sum]
  have hsplit : ∀ G : ℕ → ℂ, ∑ d ∈ (a * b).divisors, G d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, G (p.1 * p.2) := by
    intro G
    have h1 : ∑ d ∈ (a * b).divisors, G d =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).attach, G (p.val.1 * p.val.2) := by
      rw [Nat.Coprime.divisors_mul hab]
      exact Finset.sum_map _ _ _
    exact h1.trans (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => G (p.1 * p.2)))
  rw [hsplit, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx' : x ∣ a ∧ a ≠ 0 := Nat.mem_divisors.mp hx
  have hy' : y ∣ b ∧ b ≠ 0 := Nat.mem_divisors.mp hy
  have hxycop : Nat.Coprime x y := hab.coprime_dvd_left hx'.1 |>.coprime_dvd_right hy'.1
  have hμZ : (ArithmeticFunction.moebius (x * y) : ℤ) =
      (ArithmeticFunction.moebius x : ℤ) * (ArithmeticFunction.moebius y : ℤ) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hxycop.gcd_eq_one
  have hdiv : Nat.div (a * b) (x * y) = Nat.div a x * Nat.div b y := by
    have hxa : x * Nat.div a x = a := Nat.mul_div_cancel' hx'.1
    have hyb : y * Nat.div b y = b := Nat.mul_div_cancel' hy'.1
    have hmul : a * b = (x * y) * (Nat.div a x * Nat.div b y) := by
      calc a * b = (x * Nat.div a x) * (y * Nat.div b y) :=
            (congrArg₂ (fun u v => u * v) hxa hyb).symm
        _ = (x * y) * (Nat.div a x * Nat.div b y) := by ring
    rw [hmul]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_dvd_of_pos hx'.1 (by omega))
      (Nat.pos_of_dvd_of_pos hy'.1 (by omega)))
  have hdvd : Nat.div a x * Nat.div b y ∣ k ↔ Nat.div a x ∣ k ∧ Nat.div b y ∣ k := by
    have hcop : Nat.Coprime (Nat.div a x) (Nat.div b y) :=
      hab.coprime_dvd_left (Nat.div_dvd_of_dvd hx'.1) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd hy'.1)
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  rw [hμZ, Int.cast_mul, hdiv]
  by_cases h1 : Nat.div a x ∣ k
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_left (hdvd.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right (fun h => h2 (hdvd.mp h).2), ite_eq_left h1, ite_eq_right h2]
      ring
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_right h2]
      ring

/-- Explicit value of the Ramanujan-type sum on a prime power. -/
lemma cR_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    cR (p ^ n) k =
      (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) -
        (if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) := by
  have hnpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact (pow_succ p (n - 1)).symm
  have hq : 2 ≤ p ^ n := by
    rw [hnpow]
    calc 2 ≤ p := hp.two_le
      _ = 1 * p := (one_mul p).symm
      _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p (Nat.one_le_pow (n - 1) p hp.pos)
  rw [cR_eq_sum_divisors (p ^ n) k hq, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) *
        (if Nat.div (p ^ n) (p ^ x) ∣ k then ((Nat.div (p ^ n) (p ^ x) : ℕ) : ℂ) else 0) =
      if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
      else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0)
      else 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have h1 : Nat.div (p ^ n) 1 = p ^ n := Nat.div_one (p ^ n)
      rw [pow_zero, ArithmeticFunction.moebius_apply_one, h1, ite_eq_left rfl]
      simp
    · rcases eq_or_ne x 1 with rfl | hx1
      · have hdiv : Nat.div (p ^ n) p = p ^ (n - 1) := by
          calc Nat.div (p ^ n) p = Nat.div (p ^ (n - 1) * p) p := by rw [hnpow]
            _ = Nat.div (p * p ^ (n - 1)) p := by rw [Nat.mul_comm]
            _ = p ^ (n - 1) := Nat.mul_div_cancel_left (p ^ (n - 1)) hp.pos
        rw [pow_one, ArithmeticFunction.moebius_apply_prime hp, hdiv,
          ite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), ite_eq_left rfl]
        push_cast
        ring
      · have hne : x ≠ 0 := by omega
        have hμ : ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) = 0 := by
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hne, ite_eq_right hx1]
          simp
        rw [hμ, zero_mul, ite_eq_right hne, ite_eq_right hx1]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x : ℕ,
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
        else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) =
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) else 0) +
        (if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) := by
    intro x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hm0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hm1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [ite_eq_left hm0, ite_eq_left hm1]
  ring

/-- The sharp bound on a prime power modulus. -/
lemma norm_cR_prime_pow_le {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ‖cR (p ^ n) k‖ ≤ (Nat.gcd (p ^ n) k : ℝ) := by
  rw [cR_prime_pow hp hn]
  by_cases hdiv : p ^ n ∣ k
  · have hprev : p ^ (n - 1) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hdiv
    rw [ite_eq_left hdiv, ite_eq_left hprev]
    have hle : p ^ (n - 1) ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
    rw [← Nat.cast_sub hle, Complex.norm_natCast, Nat.gcd_eq_left hdiv]
    exact_mod_cast Nat.sub_le _ _
  · by_cases hprev : p ^ (n - 1) ∣ k
    · rw [ite_eq_right hdiv, ite_eq_left hprev, zero_sub, norm_neg, Complex.norm_natCast]
      have hg : Nat.gcd (p ^ n) k ∣ p ^ n := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).mp hg
      have hle : n - 1 ≤ j := by
        have hd : p ^ (n - 1) ∣ p ^ j := by
          rw [← hgj]
          exact Nat.dvd_gcd (pow_dvd_pow p (by omega)) hprev
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
      have hjn : j ≠ n := by
        intro hjn
        apply hdiv
        have h1 : Nat.gcd (p ^ n) k ∣ k := Nat.gcd_dvd_right _ _
        rw [hgj, hjn] at h1
        exact h1
      have hj1 : j = n - 1 := by omega
      rw [hgj, hj1]
    · rw [ite_eq_right hdiv, ite_eq_right hprev, sub_self]
      simp

/-- The sharp bound by the greatest common divisor. -/
lemma norm_cR_le_gcd (q k : ℕ) (hq : 2 ≤ q) : ‖cR q k‖ ≤ (Nat.gcd q k : ℝ) := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    exact norm_cR_prime_pow_le hp hn
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    rw [cR_mul_of_coprime ha2 hb2 hab, norm_mul]
    have h1 := iha ha2
    have h2 := ihb hb2
    have hga : Nat.gcd a k ∣ a := Nat.gcd_dvd_left _ _
    have hgb : Nat.gcd b k ∣ b := Nat.gcd_dvd_left _ _
    have hgk1 : Nat.gcd a k ∣ k := Nat.gcd_dvd_right _ _
    have hgk2 : Nat.gcd b k ∣ k := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      hab.coprime_dvd_left hga |>.coprime_dvd_right hgb
    have hprod : Nat.gcd a k * Nat.gcd b k ∣ Nat.gcd (a * b) k :=
      Nat.dvd_gcd (Nat.mul_dvd_mul hga hgb)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hgk1 hgk2)
    have hpos : 0 < Nat.gcd (a * b) k :=
      Nat.gcd_pos_of_pos_left k (Nat.mul_pos (by omega) (by omega))
    calc ‖cR a k‖ * ‖cR b k‖ ≤ (Nat.gcd a k : ℝ) * (Nat.gcd b k : ℝ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Nat.gcd a k * Nat.gcd b k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.gcd (a * b) k : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos hprod

/-- The bound by the modulus itself. -/
lemma norm_cR_le_modulus (q k : ℕ) (hq : 2 ≤ q) : ‖cR q k‖ ≤ (q : ℝ) := by
  calc ‖cR q k‖ ≤ (Nat.gcd q k : ℝ) := norm_cR_le_gcd q k hq
    _ ≤ (q : ℝ) := by exact_mod_cast Nat.gcd_le_left k (by omega)

end Conjectures.Goldbach.RamanujanSumBounds_aux

namespace Conjectures.Goldbach

/-- Bundle of the bounds and the structure of the Ramanujan-type sums over reduced residue classes. -/
theorem RamanujanSumBounds (q k : ℕ) (hq : 2 ≤ q) :
    RamanujanSumBasics_aux.cR q k =
        ∑ m ∈ (Nat.gcd q k).divisors,
          ((m : ℤ) : ℂ) * ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) ∧
      ‖RamanujanSumBasics_aux.cR q k‖ ≤ (Nat.gcd q k : ℝ) ∧
      (¬ Squarefree (Nat.div q (Nat.gcd q k)) → RamanujanSumBasics_aux.cR q k = 0) ∧
      (Nat.gcd q k = 1 →
        RamanujanSumBasics_aux.cR q k = ((ArithmeticFunction.moebius q : ℤ) : ℂ)) ∧
      ‖RamanujanSumBasics_aux.cR q k‖ ≤ (q : ℝ) := by
  refine ⟨RamanujanSumBounds_aux.cR_eq_sum_gcd_divisors q k hq,
    RamanujanSumBounds_aux.norm_cR_le_gcd q k hq,
    fun h => RamanujanSumBounds_aux.cR_eq_zero_of_not_squarefree_quotient q k hq h,
    fun h => RamanujanSumBounds_aux.cR_eq_of_gcd_one q k hq h,
    RamanujanSumBounds_aux.norm_cR_le_modulus q k hq⟩

end Conjectures.Goldbach

import Goldbach.DigitsRamanujanAuxModel
import Goldbach.DigitsRamanujanAuxKluyver
import Goldbach.DigitsRamanujanAuxLocal
import Goldbach.DigitsRamanujanAuxSingular

/-!
# Goldbach.DigitsRamanujan (module M4): the Ramanujan expansion of the model and the local main term

Interface theorems of `Goldbach.DigitsDefs`, section D:

* `Goldbach.dg_model_ramanujan_of : dg_model_ramanujan`
  (`Λ*(m) = ∑_{q ≤ Q0} μ(q)/φ(q) c_q(m)`, no hypothesis);
* `Goldbach.dg_kluyver_of : dg_kluyver` (`c_q(n) = ∑*_{h mod q} e(hn/q)`, no hypothesis);
* `Goldbach.dg_local_main_of (hd : dg_digits) : dg_local_main`
  (the `q ∣ g` block of the model over `A_{g,b,k}` is `𝔖_A(N) (g-1)^k`);
* `Goldbach.dg_singular_pos_of : dg_singular_pos` (`𝔖_A(N) ≥ 1/2`, no hypothesis).

Helper lemmas are in `Goldbach.Digits.Ram` (parts `DigitsRamanujanAuxModel`, `...AuxKluyver`,
`...AuxLocal`, `...AuxSingular`).
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Digits
namespace Ram

open ModelCount

/-- `ram` as a sum over divisors with the Möbius factor on the large divisor. -/
lemma ram_eq_sum_divisors' (q a : ℕ) :
    ram q a = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
      (if d ∣ a then (d : ℝ) else 0) := by
  unfold ram
  exact Nat.sum_divisorsAntidiagonal'
    (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℝ) * (if y ∣ a then (y : ℝ) else 0))

end Ram
end Digits

open Digits Digits.Ram ModelCount

/-- `Λ*(m) = ∑_{q ≤ Q0} μ(q)/φ(q) c_q(m)`: the model is its Ramanujan expansion. (M4) -/
theorem dg_model_ramanujan_of : dg_model_ramanujan := by
  intro Q0 m
  unfold modelR modelWeight
  have h1 : ∀ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m),
      (d : ℝ) * ∑ q ∈ (Icc 1 Q0).filter (fun q => d ∣ q),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
          (Nat.totient q : ℝ)
      = ∑ q ∈ (Icc 1 Q0).filter (fun q => d ∣ q), (d : ℝ) *
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
          (Nat.totient q : ℝ)) := fun d _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Icc 1 Q0) (s' := fun q => q.divisors.filter (fun d => d ∣ m))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [ram_eq_sum_divisors', Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdm : d ∣ m
    · rw [if_pos hdm, if_pos hdm]
      ring
    · rw [if_neg hdm, if_neg hdm]
      ring
  · intro d q
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hd1, hd2⟩, hdm⟩, ⟨hq1, hq2⟩, hdq⟩
      exact ⟨⟨⟨hdq, by omega⟩, hdm⟩, hq1, hq2⟩
    · rintro ⟨⟨⟨hdq, hq0⟩, hdm⟩, hq1, hq2⟩
      have hq : 0 < q := hq1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
      exact ⟨⟨⟨hd0, (Nat.le_of_dvd hq hdq).trans hq2⟩, hdm⟩, ⟨hq1, hq2⟩, hdq⟩

/-- Kluyver: `c_q(n) = ∑*_{h mod q} e(hn/q)`. (M4) -/
theorem dg_kluyver_of : dg_kluyver := by
  intro q n hq
  exact (Ram.kluyver_formula q n hq).symm

/-- The `q ∣ g` block of the model over `A_{g,b,k}` is exactly `𝔖_A(N) (g-1)^k`. (M4) -/
theorem dg_local_main_of (hd : dg_digits) : dg_local_main := by
  intro g b k N hg hb hk hkN
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, hsubset, -, -⟩ := hd g b (k' + 1) hg hb
  obtain ⟨hcard', -, -, -⟩ := hd g b k' hg hb
  have hsub : ∀ a ∈ digitSet g b (k' + 1), a < N := fun a ha =>
    lt_of_lt_of_le (Finset.mem_range.mp (hsubset ha)) hkN
  have h1 : ∀ a ∈ digitSet g b (k' + 1),
      ∑ q ∈ g.divisors, ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ModelCount.ram q (N - a)
      = if (N - a).Coprime g then (g : ℝ) / (Nat.totient g : ℝ) else 0 :=
    fun a _ => Ram.coprime_ram_sum g (N - a)
  rw [Finset.sum_congr rfl h1, Ram.sum_digitSet_succ_coprime g b k' N _ hcard' hsub]
  unfold singA
  have hg1 : (g : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, pow_succ]
  field_simp

/-- `𝔖_A(N) ≥ 1/2` for `g ≥ 3`, `g ≤ N`. (M4) -/
theorem dg_singular_pos_of : dg_singular_pos := by
  intro g b N hg hb hgN
  have hφ2 : 2 ≤ Nat.totient g := by
    obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < g)
    have hpos := Nat.totient_pos.mpr (by omega : 0 < g)
    omega
  have hc := Ram.totient_le_card_erase g b N hgN
  unfold singA
  have hφR : (2 : ℝ) ≤ (Nat.totient g : ℝ) := by exact_mod_cast hφ2
  have hcR : (Nat.totient g : ℝ) ≤
      ((((range g).erase b).filter (fun l => Nat.Coprime (N - l) g)).card : ℝ) + 1 := by
    exact_mod_cast hc
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  exact Ram.real_ineq g _ _ hgR hφR hcR

end Goldbach

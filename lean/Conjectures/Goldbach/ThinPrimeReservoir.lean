import Mathlib
import Conjectures.Goldbach.FrontierSkirtPolylogModuli

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.EstermannAlmostAllPolylog at base revision f40eb701. -/

section

namespace Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

/-! The short blocks use a central prime interval that moves with the target block. Its Fourier
sum is the difference of two prime sums. At each rational arc its model Dirichlet kernel
has a translated phase, and its two interval endpoints obey common major and minor estimates.
The on-block correlation estimate follows from finite Fourier orthogonality and Bessel.
The analytic background below incorporates the credited major-arc and Vaughan developments. -/
section

/-!
# Major-arc estimates for the prime logarithmic sum

The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
It is specialized to the declarations required for the small-modulus estimate and
ported from toolchain 4.34.1 to the version locked by this repository.
-/

section

-- Source module: CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise

end LargePrimeGaps
end OAI

-- Source module: ConductorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology

end LargePrimeGaps
end OAI

-- Source module: LogParameters
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology

end LargePrimeGaps
end OAI

-- Source module: DirichletGrowth
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics

open Finset

end LargePrimeGaps
end OAI

-- Source module: TaylorBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

open Complex Filter Topology Finset Set MeasureTheory

open Complex Finset ArithmeticFunction
open scoped ComplexOrder

end LargePrimeGaps
end OAI

-- Source module: SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

end
section
open Complex Finset ArithmeticFunction

end
section
open Complex Filter Topology Set MeasureTheory Finset

end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

end LargePrimeGaps
end OAI

-- Source module: ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset

end

open Complex Filter Topology Finset

end LargePrimeGaps
end OAI

-- Source module: PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology

end LargePrimeGaps
end OAI

-- Source module: RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology

end LargePrimeGaps
end OAI

-- Source module: MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory
open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI

-- Source module: RieszDecay
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

end LargePrimeGaps
end OAI

-- Source module: Main
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology

end LargePrimeGaps
end OAI

-- Source module: OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff

end LargePrimeGaps
end OAI

-- Source module: CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise

end LargePrimeGaps
end OAI

end

open Finset Filter MeasureTheory
open scoped Topology

namespace GoldbachMajorArc

noncomputable section

def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def primeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (primeWeight k : ℂ) * phase ((k : ℝ) * t)

/-- The geometric sum in the rational-frequency approximation, with the same endpoints as the prime sum. -/
def kernel (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (n + 1), phase ((k : ℝ) * β)

def unitMean (q a : ℕ) : ℂ :=
  (∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), phase ((r : ℝ) * ((a : ℝ) / q))) /
    (q.totient : ℂ)

end

end GoldbachMajorArc

namespace GoldbachMajorArc

open Finset Filter MeasureTheory
open OAI.LargePrimeGaps

noncomputable section

end

end GoldbachMajorArc

namespace GoldbachMajorArc

open Finset Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

def kernelMass (n : ℕ) (b : ℝ) : ℝ := ∫ β in -b..b, ‖kernel n β‖ ^ 2

private theorem continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel phase
  fun_prop

theorem kernelMass_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    kernelMass n u ≤ kernelMass n v :=
  intervalIntegral.integral_mono_interval (neg_le_neg huv) (by linarith) huv
    (Eventually.of_forall fun _ => sq_nonneg _) (((continuous_kernel n).norm.pow 2).intervalIntegrable _ _)

private theorem kernel_on_zero_arc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / (6 * (n : ℝ)))) : (n : ℝ) / 2 ≤ ‖kernel n t‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnt := (le_div_iff₀ (show 0 < 6 * (n : ℝ) by positivity)).mp ht.2
  have hc (k : ℕ) (hk : k ∈ range (n + 1)) :
      1 / 2 ≤ (phase ((k : ℝ) * t)).re := by
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    · linarith [Real.pi_pos]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkt := mul_le_mul_of_nonneg_right hk' ht.1
    nlinarith only [mul_le_mul_of_nonneg_left hnt Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hkt Real.pi_pos.le]
  calc
    _ ≤ ∑ _k ∈ range (n + 1), (1 / 2 : ℝ) := by simp; linarith
    _ ≤ ∑ k ∈ range (n + 1), (phase ((k : ℝ) * t)).re := sum_le_sum hc
    _ = (kernel n t).re := by rw [kernel, Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

/-- Each width at least 1/(6n) captures a positive linear amount of the model's mass. -/
theorem kernelMass_floor {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 / (6 * (n : ℝ)) ≤ b) :
    (n : ℝ) / 24 ≤ kernelMass n b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := 1 / (6 * (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb0 : 0 ≤ b := hu.trans hb
  have hc := (continuous_kernel n).norm.pow 2
  calc
    _ = ∫ _t in (0 : ℝ)..u, ((n : ℝ) / 2) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, u]
      field_simp
      ring
    _ ≤ ∫ t in (0 : ℝ)..u, ‖kernel n t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hu (by simp) (hc.intervalIntegrable _ _) fun _ ht =>
        pow_le_pow_left₀ (by positivity) (kernel_on_zero_arc hn ht) 2
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_nonpos.mpr hb0) hu hb
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)

end
end GoldbachMajorArc

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachMajorArc.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachMajorArc.RamanujanCRT
namespace GoldbachMajorArc.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachMajorArc.RamanujanPower

namespace GoldbachMajorArc

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

theorem ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

private theorem ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

theorem ram_unit (q h : ℕ) (hc : h.Coprime q) : ram q h = ram q 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hc' := (Nat.coprime_pow_right_iff (Nat.succ_pos k) h p).mp hc
      rw [ram_unit_power hp k h hc', ram_unit_power hp k 1 (by simp)]
  | coprime q r hq hr hqr iq ir =>
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [ram_mul (by omega) (by omega) hqr, ram_mul (by omega) (by omega) hqr, iq h₁, ir h₂]

theorem unitMean_eq_ram {q a : ℕ} (h : a.Coprime q) :
    unitMean q a = ram q 1 / (q.totient : ℂ) := by
  calc
    _ = ram q a / (q.totient : ℂ) := by
      apply congrArg (fun z : ℂ => z / (q.totient : ℂ))
      apply sum_congr rfl
      intro k _
      exact congrArg phase (by ring)
    _ = _ := congrArg (fun z : ℂ => z / (q.totient : ℂ)) (ram_unit q a h)

def localCoefficient (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

def coefficient (q n : ℕ) : ℂ := (ram q 1 / (q.totient : ℂ)) ^ 2 * conj (ram q n)

theorem coefficient_one (n : ℕ) : coefficient 1 n = 1 := by simp [coefficient, ram_one]

theorem coefficient_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    coefficient (q * r) n = coefficient q n * coefficient r n := by
  unfold coefficient
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

theorem coefficient_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coefficient p n = (localCoefficient p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coefficient, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoefficient, hd] <;> field_simp

theorem coefficient_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coefficient (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coefficient, h]

theorem sum_centers_eq_coefficient (q n : ℕ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      (unitMean q a) ^ 2 * phase (-(n : ℝ) * ((a : ℝ) / q))) = coefficient q n := by
  unfold coefficient ram
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [unitMean_eq_ram (mem_filter.mp ha).2]
  congr 1
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

end
end GoldbachMajorArc

namespace GoldbachMajorArc

open Finset
noncomputable section

def badFactor (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private theorem badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by unfold badFactor; positivity

private theorem tail_telescope (m : ℕ) :
    ∏ p ∈ range (m + 5), (if 5 ≤ p then 1 + badFactor p else 1) ≤
      4 * ((m : ℝ) + 3) / (3 * ((m : ℝ) + 4)) := by
  induction m with
  | zero =>
    have h : ∏ p ∈ range (0 + 5), (if 5 ≤ p then 1 + badFactor p else 1) = 1 :=
      prod_eq_one fun p hp => ite_eq_right (Nat.not_le.mpr (mem_range.mp hp))
    norm_num [h]
  | succ m ih =>
    rw [show m.succ + 5 = (m + 5) + 1 by omega, prod_range_succ, ite_eq_left (show 5 ≤ m + 5 by omega)]
    apply (mul_le_mul_of_nonneg_right ih (by linarith [badFactor_nonneg (m + 5)])).trans
    unfold badFactor
    push_cast
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h₁ : 0 < (m : ℝ) + 4 := by linarith
    have h₂ : 0 < (m : ℝ) + 1 + 4 := by linarith
    rw [show (m : ℝ) + 5 - 1 = m + 4 by ring]
    field_simp
    nlinarith only [hm]

private theorem product_tail_le {s : Finset ℕ} (hs : ∀ p ∈ s, 5 ≤ p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 4 / 3 := by
  let m := s.sup id
  have hsub : s ⊆ range (m + 5) := by
    intro p hp
    have h : p ≤ m := Finset.le_sup (f := id) hp
    exact mem_range.mpr (by omega)
  calc
    _ = ∏ p ∈ s, (if 5 ≤ p then 1 + badFactor p else 1) :=
      prod_congr rfl fun p hp => (ite_eq_left (hs p hp)).symm
    _ ≤ ∏ p ∈ range (m + 5), (if 5 ≤ p then 1 + badFactor p else 1) := by
      refine prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
      · intro i _
        split_ifs <;> linarith [badFactor_nonneg i]
      · intro i _ _
        split_ifs <;> linarith [badFactor_nonneg i]
    _ ≤ _ := tail_telescope m
    _ ≤ 4 / 3 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith

/-- Every finite set of odd primes has absolute Euler excess at most 2/3.
Separate p = 3 and telescope the comparison product starting at p = 5. -/
theorem product_bad_factors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 5 / 3 := by
  have hrest : ∀ p ∈ s.erase 3, 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨hprime, hpos⟩ := hs p hmem
    have hfour : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    omega
  have hsub : s ⊆ insert 3 (s.erase 3) := by intro p hp; by_cases p = 3 <;> simp_all
  calc
    _ ≤ ∏ p ∈ insert 3 (s.erase 3), (1 + badFactor p) :=
      prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ => by linarith [badFactor_nonneg p])
        (fun p _ _ => by linarith [badFactor_nonneg p])
    _ = (5 / 4) * ∏ p ∈ s.erase 3, (1 + badFactor p) := by
      rw [prod_insert (notMem_erase _ _)]
      congr 1
      norm_num [badFactor]
    _ ≤ (5 / 4) * (4 / 3) := mul_le_mul_of_nonneg_left (product_tail_le hrest) (by norm_num)
    _ = _ := by norm_num

/-- Summing the signed factors at primes away from an even target leaves at least
a third of the mass at d. The function W may already include a denominator cutoff. -/
theorem negative_factors_lower {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    {d : ℕ} (hd : 0 < d) :
    W d / 3 ≤ ∑ t ∈ s.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
  let P := s.powerset.erase ∅
  have hempty : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  have hrest : (∑ t ∈ P, ∏ p ∈ t, badFactor p) + 1 ≤ 5 / 3 := by
    have h := prod_one_add (f := badFactor) s
    rw [← sum_erase_add _ _ hempty] at h
    simp only [prod_empty] at h
    rw [← h]
    exact product_bad_factors hs
  have hterm (t : Finset ℕ) (ht : t ∈ P) :
      -(W d * ∏ p ∈ t, badFactor p) ≤ (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
    have ht' : t ⊆ s := mem_powerset.mp (mem_erase.mp ht).2
    have hprod : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hs p (ht' hp)).1.pos
    have hle := hmono d (d * ∏ p ∈ t, p) hd (Nat.le_mul_of_pos_right d hprod)
    apply (abs_le.mp ?_).1
    rw [abs_mul, abs_of_nonneg (hnonneg _), Finset.abs_prod]
    simp_rw [abs_neg, abs_of_nonneg (badFactor_nonneg _)]
    rw [mul_comm (W d)]
    exact mul_le_mul_of_nonneg_left hle (prod_nonneg fun _ _ => badFactor_nonneg _)
  have low := sum_le_sum hterm
  simp only [sum_neg_distrib, ← mul_sum] at low
  have cap := mul_le_mul_of_nonneg_left (show (∑ t ∈ P, ∏ p ∈ t, badFactor p) ≤ 2 / 3 by linarith) (hnonneg d)
  rw [← sum_erase_add _ _ hempty]
  simp only [prod_empty, mul_one, one_mul]
  dsimp only [P] at low cap
  linarith

end
end GoldbachMajorArc

namespace GoldbachMajorArc

open Finset
noncomputable section

end
end GoldbachMajorArc

/-! Bounds for the aggregate size of the Ramanujan coefficients of DFQDZZ's PR #316.
The bound is uniform in the frequency, including when the frequency has many prime divisors. -/
namespace GoldbachMajorArc
open Finset
noncomputable section

private def parityFactor (q : ℕ) : ℝ := if Even q then 2 else 1

private lemma parityFactor_coprime {u v : ℕ} (hc : u.Coprime v) :
    parityFactor (u*v) = parityFactor u * parityFactor v := by
  have hboth (hu : Even u) (hv : Even v) : False := by
    have hd := Nat.dvd_gcd (even_iff_two_dvd.mp hu) (even_iff_two_dvd.mp hv)
    rw [hc.gcd_eq_one] at hd; omega
  by_cases hu : Even u
  · have hv : ¬ Even v := hboth hu
    simp [parityFactor, hu, hv]
  · by_cases hv : Even v <;> simp [parityFactor, Nat.even_mul, hu, hv]

private lemma coeffPrime_size (n p : ℕ) (hp : p.Prime) :
    (p : ℝ) * ‖coefficient p n‖^2 ≤ parityFactor p := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) - 1 := by linarith
  have h1 : ‖coefficient p n‖ ≤ 1 / ((p : ℝ) - 1) := by
    rw [coefficient_prime hp, Complex.norm_real, Real.norm_eq_abs]
    unfold localCoefficient
    split_ifs with hd
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      apply one_div_le_one_div_of_le hp0; nlinarith
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (Nat.cast_nonneg p)
  apply h2.trans
  by_cases htwo : p = 2
  · subst p; norm_num [parityFactor]
  have hp3 : 3 ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hodd : ¬Even p := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two htwo)
  rw [parityFactor, ite_eq_right hodd, div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg ((p : ℝ)-3)]

/-- Even squarefree moduli can lose a factor of two at the prime 2. -/
theorem coefficient_frequency_energy (q n : ℕ) : (q : ℝ) * ‖coefficient q n‖^2 ≤ parityFactor q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp [parityFactor]
  | one => simp [coefficient_one, parityFactor]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simpa using coeffPrime_size n p hp
      | succ j => simp only [show j+1+1 = j+2 by omega, coefficient_higher_power hp, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]; unfold parityFactor; split <;> norm_num
  | coprime u v hu hv huv iu iv =>
    rw [coefficient_mul (by omega) (by omega) huv, Nat.cast_mul, norm_mul, mul_pow, parityFactor_coprime huv]
    calc _ = ((u:ℝ) * ‖coefficient u n‖^2) * ((v:ℝ) * ‖coefficient v n‖^2) := by ring
         _ ≤ parityFactor u * parityFactor v := mul_le_mul iu iv (by positivity) (by unfold parityFactor; split <;> norm_num)

/-- Summing the absolute coefficient values costs only a square root of the cutoff. -/
theorem sum_norm_coefficient_le_sqrt (Q n : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ‖coefficient q n‖ ≤ 4 * Real.sqrt Q := by
  have hs (q : ℕ) : ‖coefficient (q+1) n‖ ≤
      4 * (Real.sqrt (q+1 : ℕ) - Real.sqrt q) := by
    let X := Real.sqrt (q+1 : ℕ)
    let Y := Real.sqrt q
    have hX : 0 < X := Real.sqrt_pos.mpr (by positivity)
    have hY : 0 ≤ Y := Real.sqrt_nonneg _
    have hXY : Y ≤ X := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ q))
    have hX2 : X^2 = (q : ℝ) + 1 := by dsimp only [X]; push_cast; exact Real.sq_sqrt (by positivity)
    have hY2 : Y^2 = (q : ℝ) := Real.sq_sqrt (by positivity)
    have hh : (q+1 : ℝ) * ‖coefficient (q+1) n‖^2 ≤ 2 := by
      exact_mod_cast (coefficient_frequency_energy (q+1) n).trans (show parityFactor (q+1) ≤ 2 by unfold parityFactor; split <;> norm_num)
    have hb : ‖coefficient (q+1) n‖ * X ≤ 2 := by
      have : (‖coefficient (q+1) n‖ * X)^2 ≤ 2 := by rw [mul_pow, hX2, mul_comm]; exact hh
      nlinarith
    have hprod : (X-Y)*(X+Y) = 1 := by nlinarith [hX2,hY2]
    apply (le_of_mul_le_mul_right (a := X+Y) _ (by linarith : 0 < X+Y))
    change ‖coefficient (q+1) n‖ * (X+Y) ≤ 4 * (X-Y)*(X+Y)
    nlinarith [mul_le_mul_of_nonneg_left hXY (norm_nonneg (coefficient (q+1) n))]
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q+1)]
    linarith [hs Q]

end
end GoldbachMajorArc

/-! A change-of-frequency bound for the major-arc Dirichlet kernel. The centered-square
identity uses the reflection argument from DFQDZZ, goldbach-proofs PR #316 (Apache 2.0), and the
mode integral uses the argument from TranswarpDrive's PR #158. Taking the difference of
the two exact Fourier coefficients bounds the loss on any subinterval of one period. -/
namespace GoldbachEstermannKernel
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def kernel (M : ℕ) (t : ℝ) := ∑ k ∈ range (M + 1), phase ((k : ℝ) * t)
def twisted (M n : ℕ) (t : ℝ) := kernel M t ^ 2 * phase (-(n : ℝ) * t)

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_int (j : ℤ) : phase (j : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast; ring

private lemma centered_mode (j : ℤ) :
    (∫ t in (-(1/2) : ℝ)..1/2, phase ((j : ℝ) * t)) = if j = 0 then 1 else 0 := by
  have hp : Function.Periodic (fun t : ℝ => phase ((j : ℝ) * t)) 1 := by
    intro t; simp only [mul_add, mul_one, phase_add, phase_int, mul_one]
  have hshift := hp.intervalIntegral_add_eq (-(1/2)) 0
  norm_num only [show (-(1/2) : ℝ) + 1 = 1/2 by norm_num, zero_add] at hshift
  rw [hshift]
  by_cases hj : j = 0
  · subst j; simp [phase]
  let c : ℂ := (j : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((j : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c; congr 1; push_cast; ring
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hj)
    (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]; rw [integral_exp_mul_complex hc]; simp [hj, c, Complex.exp_int_mul_two_pi_mul_I]

/-- The coefficient of the square of a length M+1 kernel at every n up to M. -/
theorem full_coefficient (M n : ℕ) (hn : n ≤ M) :
    (∫ t in (-(1/2) : ℝ)..1/2, twisted M n t) = (n : ℂ) + 1 := by
  let I := range (M+1)
  let f (k j : ℕ) (t : ℝ) := phase (((k : ℤ) + (j : ℤ) - n : ℤ) * (t : ℝ))
  have hcont (k j : ℕ) : Continuous (f k j) := by dsimp [f, phase]; fun_prop
  have hex (t : ℝ) : twisted M n t = ∑ k ∈ I, ∑ j ∈ I, f k j t := by
    dsimp [twisted, kernel, I]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    dsimp [f]; push_cast; rw [← phase_add, ← phase_add]; congr 1; ring
  have hrow (k : ℕ) : (∫ t in (-(1/2) : ℝ)..1/2, ∑ j ∈ I, f k j t) = if k ≤ n then 1 else 0 := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
    simp only [f, centered_mode]
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, sum_eq_single_of_mem (n-k) (show n-k ∈ I by apply mem_range.mpr; omega)]
      · simp [show (k : ℤ) + ↑(n-k) - ↑n = 0 by omega]
      · intro j _ hdiff; simp [show (k : ℤ) + ↑j - ↑n ≠ 0 by omega]
    · rw [ite_eq_right hk]; apply sum_eq_zero; intro j _; simp [show (k : ℤ) + ↑j - ↑n ≠ 0 by omega]
  simp_rw [hex]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (continuous_finsetSum I fun j _ => hcont k j).intervalIntegrable _ _)]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have hset : I.filter (fun k => k ≤ n) = range (n+1) := by ext k; simp [I]; omega
  simp [hset]

private lemma centered (M : ℕ) (t : ℝ) : twisted M M t = ((‖kernel M t‖^2 : ℝ) : ℂ) := by
  have hc (x : ℝ) : conj (phase x) = phase (-x) := by
    unfold phase; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hsym : kernel M t * phase (-(M : ℝ) * t) = conj (kernel M t) := by
    unfold kernel; rw [sum_mul, map_sum]
    calc
      _ = ∑ k ∈ range (M+1), conj (phase (((M-k : ℕ) : ℝ)*t)) := by
        apply sum_congr rfl
        intro k hk
        rw [hc, ← phase_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; congr 1; ring
      _ = _ := by simpa only [Nat.add_sub_cancel] using
                    (Finset.sum_range_reflect (fun k => conj (phase ((k : ℝ)*t))) (M+1))
  calc
    _ = kernel M t * (kernel M t * phase (-(M : ℝ) * t)) := by dsimp [twisted]; ring
    _ = _ := by rw [hsym, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma cont (M n : ℕ) : Continuous (twisted M n) := by unfold twisted kernel phase; fun_prop

set_option maxHeartbeats 1200000 in
/-- On any subinterval of the centered period, changing the target M to n costs at most M−n. -/
theorem loss_on_interval (M n : ℕ) (hn : n ≤ M) {a b : ℝ} (ha : -(1/2) ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) :
    0 ≤ (∫ t in a..b, ‖kernel M t‖ ^ 2) - (∫ t in a..b, (twisted M n t).re) ∧
      (∫ t in a..b, ‖kernel M t‖ ^ 2) - (∫ t in a..b, (twisted M n t).re) ≤ (M : ℝ) - n := by
  let loss (t : ℝ) := (twisted M M t).re - (twisted M n t).re
  have hnn (t : ℝ) : 0 ≤ loss t := by
    dsimp only [loss]; rw [centered, Complex.ofReal_re]; apply sub_nonneg.mpr
    apply (Complex.re_le_norm _).trans_eq
    simp [twisted, norm_pow, norm_phase]
  have hreal (j : ℕ) : Continuous (fun t => (twisted M j t).re) := Complex.continuous_re.comp (cont M j)
  have hcont : Continuous loss := (hreal M).sub (hreal n)
  have hex (c d : ℝ) : (∫ t in c..d, loss t) =
      (∫ t in c..d, (twisted M M t).re) - (∫ t in c..d, (twisted M n t).re) :=
    intervalIntegral.integral_sub ((hreal M).intervalIntegrable c d) ((hreal n).intervalIntegrable c d)
  have hre (j : ℕ) : (∫ t in (-(1/2) : ℝ)..1/2, (twisted M j t).re) =
      (∫ t in (-(1/2) : ℝ)..1/2, twisted M j t).re :=
    intervalIntegral.intervalIntegral_re (𝕜 := ℂ) ((cont M j).intervalIntegrable _ _)
  have hwhole : (∫ t in (-(1/2) : ℝ)..1/2, loss t) = (M : ℝ) - n := by
    rw [hex, hre, hre, full_coefficient M M le_rfl, full_coefficient M n hn]; simp
  have hlocal := hex a b
  simp only [centered, Complex.ofReal_re] at hlocal
  rw [← hlocal]
  exact ⟨intervalIntegral.integral_nonneg hab (fun t _ => hnn t),
    (intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall hnn)
      (hcont.intervalIntegrable ..)).trans_eq hwhole⟩

end
end GoldbachEstermannKernel

namespace GoldbachMajorArc
noncomputable section
open Finset MeasureTheory

/-- Common rational arc radii for a block of frequencies near M. -/
def blockWidth (M Q q : ℕ) : ℝ := (Q : ℝ) / ((q : ℝ) * M)

theorem coefficient_im_zero {q : ℕ} (n : ℕ) (hq : 0 < q) : (coefficient q n).im = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [coefficient_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [coefficient_prime hp]
      | succ j => rw [coefficient_higher_power hp]; rfl
  | coprime u v hu hv huv iu iv =>
    simp [coefficient_mul (by omega : 0 < u) (by omega : 0 < v) huv,
      Complex.mul_im, iu (by omega), iv (by omega)]

end
end GoldbachMajorArc

/-!
Uniform square-model errors on full major arcs for any fixed logarithmic exponent.
The starting finite inequalities and Siegel--Walfisz application are from DFQDZZ's
goldbach-proofs PR #316 at e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
Its Siegel--Walfisz proof is adapted from OpenAI/math, as recorded in the attribution above.
The arbitrary cutoff exponent, arbitrary target twist and log-power savings below
are the new generalizations.
-/
namespace GoldbachMajorArc.Polylog
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

end
end GoldbachMajorArc.Polylog

namespace GoldbachMajorArc.Polylog
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

end
end GoldbachMajorArc.Polylog

end

section

/-!
The Vaughan estimate and its supporting development are adapted from OpenAI,
openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
lean/OAI/NumberTheory/EgyptianFractions (Apache License 2.0).
This version selects the declarations supporting the final estimate and adapts them
to version 4.36.0 of the proof assistant and its pinned Mathlib. Section comments identify upstream files.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
-/

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadic

namespace OAI
/-!
# Exact dyadic decomposition of a truncated hyperbola

The long--long convolution is partitioned into genuine dyadic row intervals.
Each column interval is shortened to `N / 2^j`, retaining the exact `mn ≤ N`
cutoff. This is a finite reindexing, with no analytic cancellation hypothesis.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.VaughanDyadic

end Problem337.VaughanDyadic

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanIdentity

namespace OAI
/-!
# Vaughan's identity with finite cutoffs

This file supplies an unconditional algebraic input to the analytic three-prime
route. Multiplication of arithmetic functions below is Dirichlet convolution.
No estimate for exponential sums over primes is assumed or asserted here.
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola

namespace OAI
/-!
# Finite hyperbola reindexing for Vaughan sums

An exact finite change of variables from `n = a*b` to pairs of positive
integers below a hyperbola. The arbitrary weight version is suitable for
both rational additive characters and real-frequency exponential sums.
-/

noncomputable section
open scoped BigOperators

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanWeighted

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.FirstDerivativeSum

namespace OAI
open scoped BigOperators

namespace Problem337

/-- A finite integration-by-parts identity with endpoint terms exposed. -/
theorem weighted_difference_sum (a b : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), b j * (a (j + 1) - a j)) =
      b n * a (n + 1) - b 0 * a 0 -
        ∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

end Problem337

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.ThreePrimePartialSummation

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.ThreePrimeAnalysis

/-- Finite Abel summation controlled by initial sums and total variation. -/
theorem weighted_sum_norm_le_partial_sum_bound
    (a b : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ n + 1, ‖∑ j ∈ Finset.range k, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range (n + 1), b j * a j‖ ≤
      B * (‖b n‖ + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖) := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a j
  have hdiff (j : ℕ) : A (j + 1) - A j = a j := by
    simp [A, Finset.sum_range_succ]
  have hid := Problem337.weighted_difference_sum A b n
  simp only [hdiff, A, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hid
  rw [hid]
  calc
    _ ≤ ‖b n * ∑ j ∈ Finset.range (n + 1), a j‖ +
        ‖∑ j ∈ Finset.range n, (b (j + 1) - b j) *
          ∑ i ∈ Finset.range (j + 1), a i‖ := norm_sub_le _ _
    _ ≤ ‖b n‖ * B + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖ * B := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (j + 1) (by
          have := Finset.mem_range.mp hj
          omega)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end Problem337.ThreePrimeAnalysis

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanTypeI

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.Vaughan

/-- Indexing positive initial intervals by a zero-based range. -/
lemma sum_Ioc_zero_eq_sum_range_succ {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (N : ℕ) :
    (∑ j ∈ Finset.Ioc 0 N, f j) = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Finset.sum_range_succ, ih]

/-- Adding a logarithmic weight costs at most twice the endpoint logarithm.
The initial-sum bound remains explicit; no cancellation estimate is assumed silently. -/
theorem log_weighted_sum_norm_le (w : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ j ∈ Finset.Ioc 0 k, w j‖ ≤ B) :
    ‖∑ j ∈ Finset.Ioc 0 N, (Real.log j : ℂ) * w j‖ ≤
      2 * B * Real.log N := by
  cases N with
  | zero => simp
  | succ n =>
    have hlog (j : ℕ) : 0 ≤ Real.log (j + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have hmono (j : ℕ) : Real.log (j + 1 : ℕ) ≤ Real.log (j + 1 + 1 : ℕ) := by
      apply Real.log_le_log
      · positivity
      · exact_mod_cast Nat.le_succ (j + 1)
    have hvar : (∑ j ∈ Finset.range n,
        ‖(Real.log (j + 1 + 1 : ℕ) : ℂ) - (Real.log (j + 1 : ℕ) : ℂ)‖) =
        Real.log (n + 1 : ℕ) := by
      calc
        _ = ∑ j ∈ Finset.range n,
            (Real.log (j + 1 + 1 : ℕ) - Real.log (j + 1 : ℕ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hmono j))]
        _ = _ := by
          simpa using Finset.sum_range_sub (fun j => Real.log (j + 1 : ℕ)) n
    have h := ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
      (fun j => w (j + 1)) (fun j => (Real.log (j + 1 : ℕ) : ℂ)) n B (by
        intro k hk
        simpa only [sum_Ioc_zero_eq_sum_range_succ] using hprefix k hk)
    rw [hvar, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlog n)] at h
    rw [sum_Ioc_zero_eq_sum_range_succ]
    convert h using 1
    ring

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDecomposition

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.DivisorSquareMean

namespace OAI
/-!
# An elementary mean-square bound for the divisor function

The pointwise majorant `tau^2 ≤ zeta^4` and the elementary harmonic-sum
bound supply the coefficient energy used in finite Type-II estimates.
-/

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta
open Finset ArithmeticFunction

namespace Problem337.DivisorSquareMean

end Problem337.DivisorSquareMean

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicDecomposition

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.HyperbolaCorrelation

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate

namespace Problem337.HyperbolaCorrelation

end Problem337.HyperbolaCorrelation

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanBilinear

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.VaughanBilinear

/-- The standard real additive phase, with the `2π` convention. -/
def phase (x : ℝ) : ℂ := Real.fourierChar x

theorem phase_mul_conj (x y : ℝ) :
    phase x * (starRingEnd ℂ) (phase y) = phase (x - y) := by
  unfold phase
  rw [Circle.starRingEnd_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 2

/-- A total geometric majorant. Resonant frequencies use the trivial bound;
the definition never interprets division by zero as cancellation. -/
def geometricBound (M : ℕ) (x : ℝ) : ℝ :=
  if phase x = 1 then M else min (M : ℝ) (2 / ‖1 - phase x‖)

end Problem337.VaughanBilinear

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.HyperbolaTypeII

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate

namespace Problem337.HyperbolaCorrelation

end Problem337.HyperbolaCorrelation

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GeometricCharacterBound

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

/-- Geometric cancellation on the complex unit circle. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- The elementary peak bound for a geometric kernel. -/
theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- The chord distance for a phase of period one. -/
theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Geometric cancellation expressed directly in terms of the phase sine. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp

/-- Uniform lower bound for the sine away from both ends of a period. -/
theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hx0 : 0 ≤ x := le_trans hδ.le hleft
  have hx1 : 0 ≤ 1 - x := by linarith
  by_cases hx : x ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hs
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le hx1)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at hs
    linarith

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.RationalPhaseSpacing

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RationalPhaseSpacing

/-- A reduced rational approximation with error at most `q⁻²` separates
frequencies whose index difference has absolute value at most `q/2`.
The estimate is uniform over every possible nearest integer. -/
theorem separation_of_rational_approximation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℤ) (hne : h ≠ 0) (hsmall : 2 * |h| ≤ (q : ℤ)) (k : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhpos : (0 : ℤ) < |h| := abs_pos.mpr hne
  have hnotdvd : ¬ (q : ℤ) ∣ h := by
    intro hd
    have hle := Int.le_of_dvd hhpos ((dvd_abs (q : ℤ) h).mpr hd)
    omega
  have hnonzero : a * h - k * (q : ℤ) ≠ 0 := by
    intro hz
    apply hnotdvd
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨k, ?_⟩
    linear_combination hz
  have hinteger : (1 : ℝ) ≤ |(a : ℝ) * h - (k : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hnonzero
  have hsmallR : (2 : ℝ) * |(h : ℝ)| ≤ q := by exact_mod_cast hsmall
  have herr : (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| ≤ 1 / 2 := by
    have hb := (le_div_iff₀ (sq_pos_of_pos hqR)).mp happrox
    have hc := mul_le_mul_of_nonneg_left hsmallR
      (mul_nonneg hqR.le (abs_nonneg (α - (a : ℝ) / q)))
    nlinarith
  have hid : (a : ℝ) * h - (k : ℝ) * q =
      (q : ℝ) * (α * h - k) - (q : ℝ) * (α - (a : ℝ) / q) * h := by
    field_simp
    ring
  have htri : |(a : ℝ) * h - (k : ℝ) * q| ≤
      (q : ℝ) * |α * h - k| + (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| := by
    rw [hid]
    calc
      _ ≤ |(q : ℝ) * (α * h - k)| + |(q : ℝ) * (α - (a : ℝ) / q) * h| :=
        abs_sub _ _
      _ = _ := by simp only [abs_mul, abs_of_pos hqR]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  nlinarith

/-- Fractional parts at two nearby distinct integer indices are separated
under the same reduced rational approximation. -/
theorem fract_separation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (m n : ℤ) (hne : m ≠ n) (hsmall : 2 * |m - n| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ |Int.fract (α * m) - Int.fract (α * n)| := by
  have hs := separation_of_rational_approximation α a q hq hcop happrox
    (m - n) (sub_ne_zero.mpr hne) hsmall (⌊α * m⌋ - ⌊α * n⌋)
  simpa only [Int.fract, Int.cast_sub, mul_sub, sub_sub_sub_comm] using hs

/-- A canonical finite bin index for the phase of an integer. -/
def phaseBin (q : ℕ) (α : ℝ) (n : ℤ) : ℕ :=
  ⌊2 * (q : ℝ) * Int.fract (α * n)⌋₊

theorem phaseBin_lt (q : ℕ) (hq : 0 < q) (α : ℝ) (n : ℤ) :
    phaseBin q α n < 2 * q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg (α * (n : ℝ))))).mpr
  push_cast
  nlinarith [Int.fract_lt_one (α * n)]

/-- Bin encoding preserves the multiplicity of indices in every short block:
no two indices have the same bin. -/
theorem phaseBin_injOn
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ)) :
    Set.InjOn (phaseBin q α) A := by
  intro m hm n hn heq
  by_contra hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs := fract_separation α a q hq hcop happrox m n hne (hspan m hm n hn)
  have hmlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * m) from mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hnlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * n) from mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hmhi := Nat.lt_floor_add_one (2 * (q : ℝ) * Int.fract (α * m))
  have hnhi := Nat.lt_floor_add_one (2 * (q : ℝ) * Int.fract (α * n))
  change phaseBin q α m = phaseBin q α n at heq
  change (phaseBin q α m : ℝ) ≤ _ at hmlo
  change (phaseBin q α n : ℝ) ≤ _ at hnlo
  change _ < (phaseBin q α m : ℝ) + 1 at hmhi
  change _ < (phaseBin q α n : ℝ) + 1 at hnhi
  rw [heq] at hmlo hmhi
  have hlt : |Int.fract (α * m) - Int.fract (α * n)| < 1 / (2 * (q : ℝ)) := by
    apply abs_sub_lt_iff.mpr
    constructor
    · apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
      nlinarith
    · apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
      nlinarith
  exact (not_lt_of_ge hs) hlt

/-- A reciprocal truncated at `Y`, with its correct value at the singular
point. The special value is needed for geometric exponential sums. -/
def truncatedInv (Y x : ℝ) : ℝ := if x = 0 then Y else min Y (1 / x)

theorem truncatedInv_nonneg {Y x : ℝ} (hY : 0 ≤ Y) (hx : 0 ≤ x) :
    0 ≤ truncatedInv Y x := by
  unfold truncatedInv
  split_ifs
  · exact hY
  · exact le_min hY (one_div_nonneg.mpr hx)

theorem truncatedInv_le_cap (Y x : ℝ) : truncatedInv Y x ≤ Y := by
  unfold truncatedInv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Bin majorant for the one-sided reciprocal distance. -/
def binWeight (H : ℕ) (Y : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then Y else (H : ℝ) / j

theorem binWeight_nonneg {H j : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ binWeight H Y j := by
  unfold binWeight
  split_ifs
  · exact hY
  · positivity

theorem truncatedInv_fract_le_binWeight (q : ℕ) (hq : 0 < q)
    (Y α : ℝ) (n : ℤ) :
    truncatedInv Y (Int.fract (α * n)) ≤ binWeight (2 * q) Y (phaseBin q α n) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hj : phaseBin q α n = 0
  · simpa [binWeight, hj] using truncatedInv_le_cap Y (Int.fract (α * n))
  · have hjpos : (0 : ℝ) < phaseBin q α n := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * n)
      from mul_nonneg (by positivity) (Int.fract_nonneg _))
    change (phaseBin q α n : ℝ) ≤ _ at hlo
    have hxpos : 0 < Int.fract (α * n) := by nlinarith [Int.fract_nonneg (α * (n : ℝ))]
    rw [binWeight, ite_eq_right hj, truncatedInv, ite_eq_right (ne_of_gt hxpos)]
    apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ hxpos hjpos).mpr
    push_cast
    simpa using hlo

/-- Summing the bin majorants costs one singular term and a harmonic sum. -/
theorem sum_binWeight_le (H : ℕ) (hH : 0 < H) (Y : ℝ) :
    (∑ j ∈ Finset.range H, binWeight H Y j) ≤
      Y + (H : ℝ) * (1 + Real.log (H : ℝ)) := by
  have hterm (j : ℕ) : binWeight H Y j =
      (if j = 0 then Y else 0) + (H : ℝ) * (1 / (j : ℝ)) := by
    by_cases hj : j = 0
    · simp [binWeight, hj]
    · simp [binWeight, hj, div_eq_mul_inv]
  have hsum : (∑ j ∈ Finset.range H, binWeight H Y j) =
      Y + (H : ℝ) * ∑ j ∈ Finset.range H, (1 / (j : ℝ)) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [hH]
  have hrecip : (∑ j ∈ Finset.range H, (1 / (j : ℝ))) ≤ (harmonic H : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (H + 1), (1 / (j : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro j _ _
        positivity
      _ = (harmonic H : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hsum]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (hrecip.trans (harmonic_le_one_add_log H)) (Nat.cast_nonneg H)

/-- A reduced rational approximation controls the sum of truncated one-sided
reciprocal distances on every short block. No cancellation hypothesis is used. -/
theorem sum_truncatedInv_fract_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ))
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ A, truncatedInv Y (Int.fract (α * n))) ≤
      Y + (2 * (q : ℝ)) * (1 + Real.log (2 * (q : ℝ))) := by
  classical
  have hinj := phaseBin_injOn α a q hq hcop happrox A hspan
  calc
    _ ≤ ∑ n ∈ A, binWeight (2 * q) Y (phaseBin q α n) := by
      exact Finset.sum_le_sum (fun n _ => truncatedInv_fract_le_binWeight q hq Y α n)
    _ = ∑ j ∈ A.image (phaseBin q α), binWeight (2 * q) Y j := by
      rw [Finset.sum_image]
      exact fun m hm n hn heq => hinj hm hn heq
    _ ≤ ∑ j ∈ Finset.range (2 * q), binWeight (2 * q) Y j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (phaseBin_lt q hq α n)
      · intro j _ _
        exact binWeight_nonneg hY
    _ ≤ _ := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_binWeight_le (2 * q) (by omega) Y

/-- Distance of a real phase to the nearest integer, expressed without a
choice of nearest integer. -/
def intDistance (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

@[simp] theorem intDistance_eq_abs_sub_round (x : ℝ) :
    intDistance x = |x - round x| := (abs_sub_round_eq_min x).symm

theorem intDistance_nonneg (x : ℝ) : 0 ≤ intDistance x :=
  le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

/-- Two one-sided reciprocal majorants control the nearest-integer one,
including integer phases where the truncation must equal `Y`. -/
theorem truncatedInv_intDistance_le {Y : ℝ} (hY : 0 ≤ Y) (x : ℝ) :
    truncatedInv Y (intDistance x) ≤
      truncatedInv Y (Int.fract x) + truncatedInv Y (Int.fract (-x)) := by
  have hsecond : truncatedInv Y (1 - Int.fract x) ≤ truncatedInv Y (Int.fract (-x)) := by
    by_cases hx : Int.fract x = 0
    · have hneg := Int.fract_neg_eq_zero.mpr hx
      rw [hneg]
      simpa [truncatedInv] using truncatedInv_le_cap Y (1 - Int.fract x)
    · rw [Int.fract_neg hx]
  unfold intDistance
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (truncatedInv_nonneg hY (Int.fract_nonneg _))
  · rw [min_eq_right h]
    exact hsecond.trans (le_add_of_nonneg_left (truncatedInv_nonneg hY (Int.fract_nonneg _)))

/-- The classical truncated reciprocal-distance estimate on one short block,
with an explicit constant and correct treatment of integer phases. -/
theorem sum_truncatedInv_intDistance_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ))
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ A, truncatedInv Y (intDistance (α * n))) ≤
      2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hnegative : |(-α) - ((-a : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm] using happrox
  have hp := sum_truncatedInv_fract_le α a q hq hcop happrox A hspan Y hY
  have hn := sum_truncatedInv_fract_le (-α) (-a) q hq hcop.neg_left hnegative A hspan Y hY
  have hs : (∑ n ∈ A, truncatedInv Y (intDistance (α * n))) ≤
      (∑ n ∈ A, truncatedInv Y (Int.fract (α * n))) +
        ∑ n ∈ A, truncatedInv Y (Int.fract ((-α) * n)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    simpa only [neg_mul] using truncatedInv_intDistance_le hY (α * n)
  linarith

/-- Any interval of `floor(q/2)+1` consecutive integers is a short block. -/
theorem short_interval_span (q : ℕ) (L : ℤ) :
    ∀ m ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1),
      ∀ n ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1),
        2 * |m - n| ≤ (q : ℤ) := by
  intro m hm n hn
  have hm' := Finset.mem_Ico.mp hm
  have hn' := Finset.mem_Ico.mp hn
  have hh : 2 * (q / 2 : ℕ) ≤ q := by omega
  have hh' : (2 : ℤ) * (q / 2 : ℕ) ≤ q := by exact_mod_cast hh
  have habs : |m - n| ≤ (q / 2 : ℕ) := by
    apply abs_le.mpr
    constructor <;> omega
  omega

/-- Interval form of the short-block estimate used in Type I/II decompositions. -/
theorem sum_truncatedInv_intDistance_short_interval_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1), truncatedInv Y (intDistance (α * n))) ≤
      2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) :=
  sum_truncatedInv_intDistance_le α a q hq hcop happrox _ (short_interval_span q L) Y hY

theorem sum_int_Ico_add (f : ℤ → ℝ) (L M R : ℤ)
    (hLM : L ≤ M) (hMR : M ≤ R) :
    (∑ n ∈ Finset.Ico L M, f n) + (∑ n ∈ Finset.Ico M R, f n) =
      ∑ n ∈ Finset.Ico L R, f n := by
  have hdisj : Disjoint (Finset.Ico L M) (Finset.Ico M R) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have h := Finset.mem_Ico.mp hn
    have h' := Finset.mem_Ico.mp hn'
    omega
  have hunion : Finset.Ico L M ∪ Finset.Ico M R = Finset.Ico L R := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Aggregate an estimate on consecutive blocks, with no periodicity premise. -/
theorem sum_int_Ico_le_blocks (f : ℤ → ℝ) (B : ℕ) (hB : 0 < B) (C : ℝ)
    (hblock : ∀ L : ℤ, (∑ n ∈ Finset.Ico L (L + B), f n) ≤ C)
    (L : ℤ) (k : ℕ) :
    (∑ n ∈ Finset.Ico L (L + (k : ℤ) * B), f n) ≤ (k : ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hBz : (0 : ℤ) < B := by exact_mod_cast hB
    have hleft : L ≤ L + (k : ℤ) * B := le_add_of_nonneg_right (by positivity)
    have hright : L + (k : ℤ) * B ≤ L + (k : ℤ) * B + B := by omega
    have hend : L + ((k + 1 : ℕ) : ℤ) * B = L + (k : ℤ) * B + B := by
      push_cast
      ring
    rw [hend, ← sum_int_Ico_add f L (L + (k : ℤ) * B)
      (L + (k : ℤ) * B + B) hleft hright]
    calc
      _ ≤ (k : ℝ) * C + C := add_le_add ih (hblock (L + (k : ℤ) * B))
      _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

/-- Full interval version, with the exact number of short blocks. -/
theorem sum_truncatedInv_intDistance_interval_le_blocks
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + N), truncatedInv Y (intDistance (α * n))) ≤
      ((N / (q / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
  let B : ℕ := q / 2 + 1
  have hB : 0 < B := by dsimp [B]; omega
  have hcover : N ≤ (N / B + 1) * B := by
    simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ N hB).le
  have hcoverZ : (N : ℤ) ≤ ((N / B + 1 : ℕ) : ℤ) * B := by exact_mod_cast hcover
  have hs := sum_int_Ico_le_blocks
    (fun n : ℤ => truncatedInv Y (intDistance (α * n))) B hB
    (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))))
    (fun l => by
      simpa [B, Nat.cast_add, Nat.cast_one, add_assoc] using
        sum_truncatedInv_intDistance_short_interval_le α a q hq hcop happrox l Y hY)
    L (N / B + 1)
  apply le_trans ?_ hs
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ico_subset_Ico le_rfl (by omega)
  · intro n _ _
    exact truncatedInv_nonneg hY (intDistance_nonneg _)

/-- Standard convenient full-interval form of the rational approximation
reciprocal-distance estimate. It applies equally to negative interval origins. -/
theorem sum_truncatedInv_intDistance_interval_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + N), truncatedInv Y (intDistance (α * n))) ≤
      (2 * (N : ℝ) / q + 1) *
        (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : q ≤ 2 * (q / 2 + 1) := by omega
  have hhR : (q : ℝ) ≤ 2 * ((q / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hh
  have hdivR : ((N / (q / 2 + 1) : ℕ) : ℝ) * ((q / 2 + 1 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (q / 2 + 1)
  have hcount : ((N / (q / 2 + 1) + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / q + 1 := by
    push_cast
    apply add_le_add _ le_rfl
    apply (le_div_iff₀ hqR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhR (Nat.cast_nonneg (N / (q / 2 + 1)) :
      (0 : ℝ) ≤ (N / (q / 2 + 1) : ℕ))]
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact (sum_truncatedInv_intDistance_interval_le_blocks α a q hq hcop happrox L N Y hY).trans
    (mul_le_mul_of_nonneg_right hcount (by positivity))

end Problem337.RationalPhaseSpacing

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanNearRational

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.VaughanBilinear

theorem phase_int (n : ℤ) : phase n = 1 := by
  rw [phase, Real.fourierChar_apply]
  have he : (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_fract (x : ℝ) : phase (Int.fract x) = phase x := by
  rw [Int.fract, ← phase_mul_conj, phase_int]
  simp

theorem phase_eq_geometric_phase (x : ℝ) :
    phase x = Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) := by
  rw [phase, Real.fourierChar_apply]
  congr 1
  ring

/-- The explicit geometric majorant itself is bounded by the truncated
reciprocal distance. This also allows variable inner interval lengths. -/
theorem geometricBound_le_truncatedInv (M : ℕ) (x : ℝ) :
    geometricBound M x ≤
      RationalPhaseSpacing.truncatedInv M (RationalPhaseSpacing.intDistance x) := by
  by_cases hd : RationalPhaseSpacing.intDistance x = 0
  · rw [RationalPhaseSpacing.truncatedInv, ite_eq_left hd]
    unfold geometricBound
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hdpos : 0 < RationalPhaseSpacing.intDistance x :=
    lt_of_le_of_ne (RationalPhaseSpacing.intDistance_nonneg x) (Ne.symm hd)
  have hlow : RationalPhaseSpacing.intDistance x ≤ Int.fract x := min_le_left _ _
  have hhigh : Int.fract x ≤ 1 - RationalPhaseSpacing.intDistance x := by
    have h := min_le_right (Int.fract x) (1 - Int.fract x)
    change RationalPhaseSpacing.intDistance x ≤ 1 - Int.fract x at h
    linarith
  have hs := sin_pi_mul_lower_on_middle hdpos hlow hhigh
  have hchord : 2 * RationalPhaseSpacing.intDistance x ≤ ‖1 - phase x‖ := by
    rw [norm_sub_rev, ← phase_fract x, phase_eq_geometric_phase, norm_exp_phase_sub_one]
    have habs := le_abs_self (Real.sin (Real.pi * Int.fract x))
    nlinarith
  have hnorm : 0 < ‖1 - phase x‖ := by linarith
  have hx : phase x ≠ 1 := by
    intro hx
    simp [hx] at hnorm
  rw [geometricBound, ite_eq_right hx, RationalPhaseSpacing.truncatedInv, ite_eq_right hd]
  apply min_le_min_left
  apply (div_le_div_iff₀ hnorm hdpos).mpr
  simpa using hchord

/-- A uniform harmonic row bound for indexed integer frequencies. The map
into the interval must be injective, but need not exhaust the interval. -/
theorem sum_geometricBound_difference_le {β : Type*}
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (M : ℕ) (t : Finset β) (f : β → ℤ) (L : ℤ) (N : ℕ)
    (hf : ∀ k ∈ t, f k ∈ Finset.Ico L (L + N))
    (hinj : Set.InjOn f t) (n : ℤ) :
    (∑ k ∈ t, geometricBound M (θ * ((n - f k : ℤ) : ℝ))) ≤
      (2 * (N : ℝ) / q + 1) *
        (2 * (M : ℝ) + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
  classical
  let A := t.image (fun k => n - f k)
  let L' : ℤ := n - L - N + 1
  have hA : A ⊆ Finset.Ico L' (L' + N) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hk' := Finset.mem_Ico.mp (hf k hk)
    apply Finset.mem_Ico.mpr
    dsimp [L']
    omega
  calc
    _ ≤ ∑ k ∈ t, RationalPhaseSpacing.truncatedInv M
        (RationalPhaseSpacing.intDistance (θ * ((n - f k : ℤ) : ℝ))) :=
      Finset.sum_le_sum (fun k _ => geometricBound_le_truncatedInv M _)
    _ = ∑ j ∈ A, RationalPhaseSpacing.truncatedInv M
        (RationalPhaseSpacing.intDistance (θ * j)) := by
      rw [Finset.sum_image]
      intro k hk i hi heq
      apply hinj hk hi
      dsimp at heq
      omega
    _ ≤ ∑ j ∈ Finset.Ico L' (L' + N), RationalPhaseSpacing.truncatedInv M
        (RationalPhaseSpacing.intDistance (θ * j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
        RationalPhaseSpacing.truncatedInv_nonneg (Nat.cast_nonneg M)
          (RationalPhaseSpacing.intDistance_nonneg _))
    _ ≤ _ := RationalPhaseSpacing.sum_truncatedInv_intDistance_interval_le
      θ a q hq hcop happrox L' N M (Nat.cast_nonneg M)

end Problem337.VaughanBilinear

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbolicNearRational

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.VaughanBilinear

end Problem337.VaughanBilinear

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicEstimate

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction
open Finset

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.TypeIIBlockScalar

namespace OAI
namespace Problem337.TypeIIBlockScalar

end Problem337.TypeIIBlockScalar

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.HyperbolaDyadicBridge

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.VaughanDyadic

end Problem337.VaughanDyadic

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicUniform

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction
open Finset

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanCutoff

namespace OAI
noncomputable section
open Filter

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanOptimized

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.RationalPhaseHyperbola

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RationalPhaseSpacing

/-- Monotonicity in the cap, valid also at integer phases. -/
theorem truncatedInv_mono_cap {Y Z : ℝ} (hYZ : Y ≤ Z) (x : ℝ) :
    truncatedInv Y x ≤ truncatedInv Z x := by
  unfold truncatedInv
  split_ifs
  · exact hYZ
  · exact min_le_min hYZ le_rfl

/-- Positive indices in the first half-block cannot approach an integer more
closely than `1/(2q)`. This removes the artificial singular term in Type I. -/
theorem intDistance_lower_bound
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (n : ℤ) (hn : n ≠ 0) (hsmall : 2 * |n| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ intDistance (α * n) := by
  simpa only [intDistance_eq_abs_sub_round] using
    separation_of_rational_approximation α a q hq hcop happrox n hn hsmall (round (α * n))

/-- First-block harmonic estimate with arbitrary, even varying, caps. The
bound is independent of those caps because zero frequency is excluded. -/
theorem sum_truncatedInv_first_block_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (cap : ℤ → ℝ) :
    (∑ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      truncatedInv (cap n) (intDistance (α * n))) ≤
      8 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhalf : (2 : ℤ) * (q / 2 : ℕ) ≤ q := by exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
  have hspan : ∀ m ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      ∀ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ), 2 * |m - n| ≤ (q : ℤ) := by
    intro m hm n hn
    apply short_interval_span q 0 m _ n _
    · have hh := Finset.mem_Ico.mp hm
      apply Finset.mem_Ico.mpr
      push_cast at hh ⊢
      omega
    · have hh := Finset.mem_Ico.mp hn
      apply Finset.mem_Ico.mpr
      push_cast at hh ⊢
      omega
  have hpoint : ∀ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      truncatedInv (cap n) (intDistance (α * n)) ≤
        truncatedInv (2 * (q : ℝ)) (intDistance (α * n)) := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hnp : 0 < n := by omega
    have hsmall : 2 * |n| ≤ (q : ℤ) := by
      rw [abs_of_pos hnp]
      push_cast at hn'
      omega
    have hd := intDistance_lower_bound α a q hq hcop happrox n (by omega) hsmall
    have hdp : 0 < intDistance (α * n) := (by positivity : (0 : ℝ) < 1 / (2 * q)).trans_le hd
    have hinv : 1 / intDistance (α * n) ≤ 2 * (q : ℝ) := by
      apply (div_le_iff₀ hdp).mpr
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp hd
      nlinarith
    simp only [truncatedInv, ite_eq_right (ne_of_gt hdp), min_eq_right hinv]
    exact min_le_right _ _
  have hs := sum_truncatedInv_intDistance_le α a q hq hcop happrox
    (Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ)) hspan (2 * (q : ℝ)) (by positivity)
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact (Finset.sum_le_sum hpoint).trans (hs.trans (by nlinarith))

/-- On later blocks the hyperbolic cap `X/n` is bounded by the cap at the
left endpoint. This is the actual ingredient that removes an `O(X)` error. -/
theorem sum_truncatedInv_hyperbolic_block_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (hL : 0 < L) (X : ℝ) (hX : 0 ≤ X) :
    (∑ n ∈ Finset.Ico L (L + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      2 * X / (L : ℝ) + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hs := sum_truncatedInv_intDistance_short_interval_le α a q hq hcop happrox
    L (X / (L : ℝ)) (by positivity)
  have hpoint : ∀ n ∈ Finset.Ico L (L + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n)) ≤
        truncatedInv (X / (L : ℝ)) (intDistance (α * n)) := by
    intro n hn
    apply truncatedInv_mono_cap
    apply div_le_div_of_nonneg_left hX hLr
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  apply (Finset.sum_le_sum hpoint).trans
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, mul_div_assoc] using hs

/-- Prefix aggregation with hyperbolic caps. The first block has no singular
term; the remaining singular terms sum harmonically rather than linearly. -/
theorem sum_truncatedInv_hyperbolic_prefix_blocks_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    (∑ n ∈ Finset.Ico 1 ((k : ℤ) * (q / 2 + 1 : ℕ) + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      ((k : ℝ) + 2) * (4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) +
        (2 * X / ((q / 2 + 1 : ℕ) : ℝ)) * (harmonic k : ℝ) := by
  let B : ℕ := q / 2 + 1
  let C : ℝ := 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))
  change (∑ n ∈ Finset.Ico 1 ((k : ℤ) * B + B),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      ((k : ℝ) + 2) * C + (2 * X / (B : ℝ)) * (harmonic k : ℝ)
  have hB : 0 < B := by dsimp [B]; omega
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  induction k with
  | zero =>
    have hs := sum_truncatedInv_first_block_le α a q hq hcop happrox (fun n => X / (n : ℝ))
    convert hs using 1 <;> simp [B, C]
    ring
  | succ k ih =>
    have hmiddle : 0 < (k : ℤ) * B + B := by positivity
    have hleft : (1 : ℤ) ≤ (k : ℤ) * B + B := by omega
    have hright : (k : ℤ) * B + B ≤ (k : ℤ) * B + B + B := by omega
    have hend : ((k + 1 : ℕ) : ℤ) * B + B = (k : ℤ) * B + B + B := by
      push_cast
      ring
    rw [hend, ← sum_int_Ico_add _ 1 ((k : ℤ) * B + B)
      ((k : ℤ) * B + B + B) hleft hright]
    have hblock := sum_truncatedInv_hyperbolic_block_le α a q hq hcop happrox
      ((k : ℤ) * B + B) hmiddle X hX
    have hrecip : 2 * X / ((k : ℝ) * B + B) =
        (2 * X / (B : ℝ)) * (1 / ((k : ℝ) + 1)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfactor : (k : ℝ) * B + B = (B : ℝ) * ((k : ℝ) + 1) := by ring
      rw [hfactor]
      field_simp
    have hblock' : (∑ n ∈ Finset.Ico ((k : ℤ) * B + B) ((k : ℤ) * B + B + B),
        truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
        (2 * X / (B : ℝ)) * (1 / ((k : ℝ) + 1)) + C := by
      change (∑ n ∈ Finset.Ico ((k : ℤ) * B + B) ((k : ℤ) * B + B + B),
          truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
          2 * X / (((k : ℤ) * B + B : ℤ) : ℝ) + C at hblock
      push_cast at hblock
      simpa only [hrecip] using hblock
    have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
      rw [harmonic_succ]
      push_cast
      simp only [one_div]
    apply (add_le_add ih hblock').trans
    rw [hharm]
    push_cast
    ring_nf
    exact le_rfl

/-- A uniform hyperbolic reciprocal-distance bound. This is the scalar
Type-I estimate: the potentially large cap contributes `X/q`, not `X`. -/
theorem sum_truncatedInv_hyperbolic_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℝ) (hX : 0 ≤ X) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 (M : ℤ),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      8 * ((M : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) +
        (4 * X / (q : ℝ)) * (1 + Real.log ((M : ℝ) + 1)) := by
  let B : ℕ := q / 2 + 1
  let k : ℕ := M / B
  let C : ℝ := 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))
  have hB : 0 < B := by dsimp [B]; omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcover : (M : ℤ) < (k : ℤ) * B + B := by
    exact_mod_cast (Nat.lt_div_mul_add (a := M) hB)
  have hsub : Finset.Icc 1 (M : ℤ) ⊆ Finset.Ico 1 ((k : ℤ) * B + B) := by
    intro n hn
    have hh := Finset.mem_Icc.mp hn
    exact Finset.mem_Ico.mpr ⟨hh.1, hh.2.trans_lt hcover⟩
  have hsum := sum_truncatedInv_hyperbolic_prefix_blocks_le α a q hq hcop happrox X hX k
  have hsum' : (∑ n ∈ Finset.Icc 1 (M : ℤ),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
        ((k : ℝ) + 2) * C + (2 * X / (B : ℝ)) * (harmonic k : ℝ) := by
    apply le_trans ?_ hsum
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    apply truncatedInv_nonneg
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      positivity
    · exact intDistance_nonneg _
  have hqB : (q : ℝ) ≤ 2 * (B : ℝ) := by
    exact_mod_cast (show q ≤ 2 * B by dsimp [B]; omega)
  have hkB : (k : ℝ) * B ≤ M := by exact_mod_cast Nat.div_mul_le_self M B
  have hkq : (k : ℝ) * q ≤ 2 * (M : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hqB (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlogq : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hh := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) by linarith)
    linarith
  have hCbound : ((k : ℝ) + 2) * C ≤
      8 * ((M : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_right hkq hlogq
    dsimp [C]
    nlinarith
  have hA : 2 * X / (B : ℝ) ≤ 4 * X / (q : ℝ) := by
    apply (div_le_div_iff₀ hBr hqR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hqB hX]
  have hharm : (harmonic k : ℝ) ≤ 1 + Real.log ((M : ℝ) + 1) := by
    have hkle : k ≤ M + 1 := (Nat.div_le_self M B).trans (by omega)
    have hmono : (harmonic k : ℝ) ≤ (harmonic (M + 1) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkle)
      intro n _ _
      positivity
    exact hmono.trans (by simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (M + 1))
  have hharm0 : (0 : ℝ) ≤ harmonic k := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  exact hsum'.trans (add_le_add hCbound (mul_le_mul hA hharm hharm0 (by positivity)))

end Problem337.RationalPhaseSpacing

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.RealPhaseEnvelope

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RealPhase

/-- Distance to the nearest integer. The tie convention of `round` does not
affect this distance. -/
def integerDistance (x : ℝ) : ℝ := |x - round x|

lemma integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

lemma abs_sin_fract (x : ℝ) :
    |Real.sin (Real.pi * Int.fract x)| = |Real.sin (Real.pi * x)| := by
  have he : Real.pi * Int.fract x = Real.pi * x - (⌊x⌋ : ℝ) * Real.pi := by
    simp only [Int.fract]
    ring
  rw [he, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

/-- Jordan's sine inequality in the nearest-integer convention used by
Diophantine approximation and minor-arc spacing. -/
theorem two_integerDistance_le_abs_sin (x : ℝ) :
    2 * integerDistance x ≤ |Real.sin (Real.pi * x)| := by
  have hd : integerDistance x = min (Int.fract x) (1 - Int.fract x) :=
    abs_sub_round_eq_min x
  by_cases hzero : integerDistance x = 0
  · simp [hzero]
  have hp : 0 < integerDistance x :=
    lt_of_le_of_ne (integerDistance_nonneg x) (Ne.symm hzero)
  have hl : integerDistance x ≤ Int.fract x := by rw [hd]; exact min_le_left _ _
  have hr : Int.fract x ≤ 1 - integerDistance x := by
    have h := min_le_right (Int.fract x) (1 - Int.fract x)
    rw [← hd] at h
    linarith
  calc
    2 * integerDistance x ≤ Real.sin (Real.pi * Int.fract x) :=
      sin_pi_mul_lower_on_middle hp hl hr
    _ ≤ |Real.sin (Real.pi * Int.fract x)| := le_abs_self _
    _ = _ := abs_sin_fract x

/-- Period-one complex phase, with the same normalization as the standard
cyclic character and the circle-method Fourier sum. -/
def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [show Complex.I * (2 * Real.pi * (x + y) : ℝ) =
      Complex.I * (2 * Real.pi * x : ℝ) + Complex.I * (2 * Real.pi * y : ℝ) by
    push_cast; ring]
  exact Complex.exp_add _ _

lemma phase_nat_mul (x : ℝ) (n : ℕ) : phase ((n : ℝ) * x) = phase x ^ n := by
  unfold phase
  rw [show Complex.I * (2 * Real.pi * ((n : ℝ) * x) : ℝ) =
      (n : ℂ) * (Complex.I * (2 * Real.pi * x : ℝ)) by push_cast; ring]
  exact Complex.exp_nat_mul _ _

/-- A capped geometric envelope with the integer frequencies accounted for
explicitly, rather than assigning an invalid reciprocal at distance zero. -/
def envelope (N : ℕ) (x : ℝ) : ℝ :=
  if integerDistance x = 0 then N else min (N : ℝ) (1 / (2 * integerDistance x))

theorem norm_sum_phase_le_envelope (x : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * x)‖ ≤ envelope N x := by
  simp_rw [phase_nat_mul]
  have hcap := norm_geometric_sum_le_card (norm_phase x) N
  by_cases hx : integerDistance x = 0
  · simpa [envelope, hx] using hcap
  simp only [envelope, ite_eq_right hx]
  refine le_min hcap ?_
  have hd : 0 < integerDistance x :=
    lt_of_le_of_ne (integerDistance_nonneg x) (Ne.symm hx)
  have hs := two_integerDistance_le_abs_sin x
  have hspos : 0 < |Real.sin (Real.pi * x)| := by linarith
  calc
    _ ≤ 1 / |Real.sin (Real.pi * x)| :=
      norm_geometric_phase_sum_le (abs_pos.mp hspos) N
    _ ≤ 1 / (2 * integerDistance x) :=
      one_div_le_one_div_of_le (by positivity) hs

/-- Translating the integer interval and adding a constant phase preserve
the norm, so the same envelope handles every interval location. -/
theorem norm_sum_shift_phase_eq (x β t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase (x * (t + n) + β)‖ =
      ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * x)‖ := by
  have he : ∀ n : ℕ, phase (x * (t + n) + β) =
      phase (x * t + β) * phase ((n : ℝ) * x) := by
    intro n
    rw [← phase_add]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, norm_mul, norm_phase, one_mul]

theorem norm_sum_shift_phase_le_envelope (x β t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase (x * (t + n) + β)‖ ≤ envelope N x := by
  rw [norm_sum_shift_phase_eq]
  exact norm_sum_phase_le_envelope x N

end Problem337.RealPhase

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.RealTypeI

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RealTypeI

open RationalPhaseSpacing

lemma geometric_envelope_le_truncated_real (t : ℝ) (M : ℕ) (cap : ℝ)
    (hM : (M : ℝ) ≤ cap) :
    RealPhase.envelope M t ≤ truncatedInv cap (intDistance t) := by
  have heq : RealPhase.integerDistance t = intDistance t := abs_sub_round_eq_min t
  unfold RealPhase.envelope
  rw [heq]
  unfold truncatedInv
  split_ifs with hzero
  · exact hM
  · have hd : 0 < intDistance t :=
      lt_of_le_of_ne (intDistance_nonneg _) (Ne.symm hzero)
    exact min_le_min hM (one_div_le_one_div_of_le hd (by linarith))

end Problem337.RealTypeI

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanRealTypeIHyperbolic

namespace OAI
/-!
# Actual near-rational estimates for the two Vaughan Type I terms

The initial-sum estimate uses the sharper canonical harmonic hyperbola bound
for its scalar aggregation.
The variable hyperbolic lengths are retained throughout.  In particular the
right hand side has size `N / q + A + q`, up to logarithmic factors, rather
than the much larger fixed-cap estimate obtained by replacing every `N / d`
with `N`.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.VaughanHyperbolic

open Vaughan

open RationalPhaseSpacing

/-- Every truncated hyperbolic inner sum has the required variable-cap envelope.
This includes the zero-frequency case and does not require a nonresonance
assumption. -/
theorem norm_phase_Ioc_mul_le_variable (α : ℝ) (N d k : ℕ) (hk : k ≤ N / d) :
    ‖∑ b ∈ Finset.Ioc 0 k, RealPhase.phase (α * (d * b : ℕ))‖ ≤
      truncatedInv ((N : ℝ) / d) (intDistance (α * d)) := by
  have heq : (∑ b ∈ Finset.Ioc 0 k, RealPhase.phase (α * (d * b : ℕ))) =
      ∑ j ∈ Finset.range k, RealPhase.phase ((α * d) * (1 + j) + 0) := by
    rw [sum_Ioc_zero_eq_sum_range_succ]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    push_cast
    ring
  rw [heq]
  exact (RealPhase.norm_sum_shift_phase_le_envelope (α * d) 0 1 k).trans
    (RealTypeI.geometric_envelope_le_truncated_real (α * d) k ((N : ℝ) / d)
      ((by exact_mod_cast hk : (k : ℝ) ≤ (N / d : ℕ)).trans Nat.cast_div_le))

end Problem337.VaughanHyperbolic

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanTypeINormalized

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.VaughanHyperbolic

end Problem337.VaughanHyperbolic

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanEstimate

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.Vaughan

end Problem337.Vaughan

end

end OAI

open Filter

end

section

/- The arc separation and clipping arguments follow DFQDZZ's goldbach-proofs PR 316
and wzhxzkk's PR 153, licensed under Apache-2.0. Here the denominator cutoff,
the integrated function, and the centered model are independent parameters. -/
namespace GoldbachBlockGeometry
noncomputable section
open Finset Filter MeasureTheory

def width (Q n q : ℕ) : ℝ := (Q:ℝ)/((q:ℝ)*n)
def arcs (Q n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ width Q n q}
def numerators (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
def center (q a : ℕ) : ℝ := (a : ℝ) / q
def window (Q n q a : ℕ) : Set ℝ := Set.Icc (center q a - width Q n q) (center q a + width Q n q)
def leftEnd (Q n q a : ℕ) : ℝ := max (center q a - width Q n q) 0 - center q a
def rightEnd (Q n q a : ℕ) : ℝ := min (center q a + width Q n q) 1 - center q a

variable {Q : ℕ}

theorem width_nonneg (n q : ℕ) : 0 ≤ width Q n q := by unfold width; positivity

theorem mem_window (n q a : ℕ) (t : ℝ) : t ∈ window Q n q a ↔ |t - center q a| ≤ width Q n q := by
  change _ ∧ _ ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Separation of reduced rational arcs, using the spacing argument of wzhxzkk,
goldbach-proofs PR 153 (93d33090fdfc93fb272dde08cb463f3bff3c64ce). -/
private theorem cross_eq_of_overlap {n q r a b : ℕ} {t : ℝ} (hn : 2 * Q^2 < n)
    (hq : q ∈ Icc 1 Q) (hr : r ∈ Icc 1 Q)
    (ha : t ∈ window Q n q a) (hb : t ∈ window Q n r b) : a*r=b*q := by
  obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr₁,hrQ⟩ := mem_Icc.mp hr
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq₁
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr₁
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Q * r + Q * q < n := by nlinarith only [hn, Nat.mul_le_mul_left Q hrQ, Nat.mul_le_mul_left Q hqQ]
  have hradii : (Q : ℝ) / (q*n) + Q/(r*n) < 1/(q*r) := calc
    _ = ((Q : ℝ)*r+Q*q)/(q*r*n) := by field_simp
    _ < (n : ℝ)/(q*r*n) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
    _ = _ := by field_simp
  by_contra hne
  have hsep : 1 / ((q : ℝ)*r) ≤ |(a : ℝ)/q - b/r| := by
    rw [show (a:ℝ)/q - b/r = (a*r-b*q)/(q*r) by field_simp, abs_div, abs_of_pos (mul_pos hqr hrr)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (a:ℝ)*r + 1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a:ℝ)*r - b*q)]
    · have hgap : (b:ℝ)*q + 1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a:ℝ)*r - b*q)]
  have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) t] at ht
  have h₁ := (mem_window (Q := Q) n q a t).mp ha
  have h₂ := (mem_window (Q := Q) n r b t).mp hb
  change |t-(a:ℝ)/q| ≤ (Q:ℝ)/(q*n) at h₁
  change |t-(b:ℝ)/r| ≤ (Q:ℝ)/(r*n) at h₂
  linarith

private theorem center_unique {n q r a b : ℕ} {t : ℝ} (hn : 2*Q^2<n)
    (hq : q ∈ Icc 1 Q) (hr : r ∈ Icc 1 Q)
    (ha : a ∈ numerators q) (hb : b ∈ numerators r)
    (hta : t ∈ window Q n q a) (htb : t ∈ window Q n r b) : q=r ∧ a=b := by
  have he := cross_eq_of_overlap hn hq hr hta htb
  have hc := (mem_filter.mp ha).2
  have hc' := (mem_filter.mp hb).2
  have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (mem_Icc.mp hq).1 he⟩

theorem arc_indicator_sum (F : ℝ → ℂ) {n : ℕ} (hn : 2*Q^2<n) (t : ℝ) :
    (arcs Q n).indicator F t =
    ∑ q ∈ Icc 1 Q, ∑ a ∈ numerators q, (window Q n q a).indicator F t := by
  classical
  by_cases ht : t ∈ arcs Q n
  · rw [Set.indicator_of_mem ht]
    obtain ⟨q,a,hq₁,hqQ,ha,hc,habs⟩ := ht
    have hq := mem_Icc.mpr ⟨hq₁,hqQ⟩
    have ha' : a ∈ numerators q := mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩
    have hw := (mem_window (Q := Q) n q a t).mpr habs
    symm
    calc
      _ = ∑ b ∈ numerators q, (window Q n q b).indicator F t := by
        apply sum_eq_single_of_mem q hq
        intro r hr hrq
        exact sum_eq_zero fun b hb => Set.indicator_of_notMem (fun ht' => hrq (center_unique hn hr hq hb ha' ht' hw).1) _
      _ = (window Q n q a).indicator F t := by
        exact sum_eq_single_of_mem a ha' fun b hb hba =>
          Set.indicator_of_notMem (fun ht' => hba (center_unique hn hq hq hb ha' ht' hw).2) _
      _ = _ := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => ht ⟨q,a,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1),(mem_filter.mp ha).2,(mem_window (Q := Q) n q a t).mp hw⟩) _

theorem center_in_unit {q a : ℕ} (hq : 0<q) (ha : a≤q) :
    0 ≤ center q a ∧ center q a ≤ 1 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  exact ⟨by unfold center; positivity, (div_le_one hq').mpr (by exact_mod_cast ha)⟩

theorem clipped_order {n q a : ℕ} (hq : 0<q) (ha : a≤q) :
    -width Q n q ≤ leftEnd Q n q a ∧ leftEnd Q n q a ≤ rightEnd Q n q a ∧ rightEnd Q n q a ≤ width Q n q := by
  obtain ⟨h₁,h₂⟩ := center_in_unit hq ha
  have hw := width_nonneg (Q := Q) n q
  unfold leftEnd rightEnd
  constructor
  · linarith [le_max_left (center q a-width Q n q) 0]
  constructor
  · apply sub_le_sub_right
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  · linarith [min_le_left (center q a+width Q n q) 1]

theorem indicator_clipped {n q a : ℕ} (hq : 0<q) (ha : a≤q) (F : ℝ→ℂ) :
    (∫ t in (0:ℝ)..1, (window Q n q a).indicator F t) =
    ∫ β in leftEnd Q n q a..rightEnd Q n q a, F (center q a+β) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (clipped_order (Q := Q) (n := n) hq ha).2.1
  unfold leftEnd rightEnd at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    window, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc, intervalIntegral.integral_of_le (by linarith : max (center q a-width Q n q) 0 ≤ min (center q a+width Q n q) 1),
    ← integral_Icc_eq_integral_Ioc]

def majorContribution (Q n : ℕ) (F : ℝ → ℂ) : ℂ := ∫ t in (0:ℝ)..1, (arcs Q n).indicator F t
def actualPiece (Q n q a : ℕ) (F : ℝ → ℂ) : ℂ := ∫ β in leftEnd Q n q a..rightEnd Q n q a, F (center q a+β)

theorem major_split (F : ℝ → ℂ) (hcont : Continuous F) {n : ℕ} (hn : 2*Q^2<n) : majorContribution Q n F =
    ∑ q ∈ Icc 1 Q, ∑ a ∈ numerators q, actualPiece Q n q a F := by
  have hInt (q a : ℕ) : IntervalIntegrable ((window Q n q a).indicator F) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  unfold majorContribution
  simp_rw [arc_indicator_sum F hn]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
    exact sum_congr rfl fun a ha => indicator_clipped (mem_Icc.mp hq).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)) _
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hInt q a).1),
      integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩

theorem width_le_unit {n q : ℕ} (hn : 2*Q^2<n) (hq : 0<q) :
    width Q n q ≤ 1/(q:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hQn : Q ≤ n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) Q]
  calc
    width Q n q = ((Q:ℝ)/n)/q := by unfold width; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one hn').mpr (by exact_mod_cast hQn)) hq'.le

private theorem interior_order {q a : ℕ} (hq : 1<q) (ha : a ∈ numerators q) : 0<a ∧ a<q := by
  obtain ⟨h,hc⟩ := mem_filter.mp ha
  have hle : a≤q := Nat.le_of_lt_succ (mem_range.mp h)
  have ha0 : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
  have hne : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
  omega

private theorem uncut {n q a : ℕ} (hn : 2*Q^2<n) (hq : 1<q) (ha : a∈numerators q) :
    leftEnd Q n q a = -(width Q n q) ∧ rightEnd Q n q a = width Q n q := by
  obtain ⟨ha₁,haq⟩ := interior_order hq ha
  have hq' : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have hw := width_le_unit hn (by omega : 0<q)
  have hc₁ : 1/(q:ℝ) ≤ center q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₁) hq'.le
  have hc₂ : center q a + 1/q ≤ 1 := by
    rw [center, ← add_div, div_le_one hq']
    exact_mod_cast (Nat.succ_le_of_lt haq)
  unfold leftEnd rightEnd
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

def modelPiece (Q n q a : ℕ) (C : ℕ → ℕ → ℂ) (K : ℝ → ℂ) : ℂ :=
  C q a * ∫ β in leftEnd Q n q a..rightEnd Q n q a, K β

private theorem endpoint_models (K : ℝ → ℂ) (hK : Continuous K) (C : ℕ → ℕ → ℂ) (hC : C 1 0 = C 1 1)
    {n : ℕ} (hn : 2*Q^2<n) :
    (∑ a ∈ numerators 1, modelPiece Q n 1 a C K) =
      C 1 0 * ∫ β in -(width Q n 1)..width Q n 1, K β := by
  let w := width Q n 1
  have hw : 0≤w := width_nonneg _ _
  have hw1 : w≤1 := by simpa [w] using width_le_unit hn (by decide : 0<1)
  have h0 : leftEnd Q n 1 0 = 0 ∧ rightEnd Q n 1 0 = w := by
    change max (0/(1:ℝ)-w) 0 - 0/1 = 0 ∧ min (0/1+w) 1 - 0/1 = w
    simp [hw,hw1]
  have h1 : leftEnd Q n 1 1 = -w ∧ rightEnd Q n 1 1 = 0 := by
    change max (1/(1:ℝ)-w) 0 - 1/1 = -w ∧ min (1/1+w) 1 - 1/1 = 0
    rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable (μ := volume) (-w) 0) (hK.intervalIntegrable 0 w)
  rw [show numerators 1 = {0,1} by decide]
  simp only [sum_insert (by decide : (0:ℕ) ∉ {1}),sum_singleton,modelPiece,h0.1,h0.2,h1.1,h1.2]
  rw [← hC, ← mul_add, add_comm, hadd]

private theorem model_by_denominator (C : ℕ → ℕ → ℂ) (K : ℝ → ℂ)
    (hK : Continuous K) (hC : C 1 0 = C 1 1) {n q : ℕ} (hn : 2*Q^2<n) (hq : 0<q) :
    (∑ a ∈ numerators q, modelPiece Q n q a C K) =
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) *
      ∫ β in -(width Q n q)..width Q n q, K β := by
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with h | h
  · subst q
    have hone : (range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [hone,sum_singleton]
    exact endpoint_models K hK C hC hn
  · have hs : numerators q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      constructor
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (interior_order h ha).2, (mem_filter.mp ha).2⟩
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp ha).1; omega),(mem_filter.mp ha).2⟩
    rw [← hs, sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hl,hr⟩ := uncut hn h ha
    simp only [modelPiece,hl,hr]

theorem major_error (F K : ℝ → ℂ) (hF : Continuous F) (hK : Continuous K)
    (C : ℕ → ℕ → ℂ) (hC : C 1 0 = C 1 1) {n : ℕ} (hn : 2*Q^2<n) :
    ‖majorContribution Q n F - ∑ q ∈ Icc 1 Q,
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) *
      ∫ β in -(width Q n q)..width Q n q, K β‖ ≤
    ∑ q ∈ Icc 1 Q, ∑ a ∈ range (q+1), ∫ β in -(width Q n q)..width Q n q,
      ‖F (center q a+β) - C q a*K β‖ := by
  rw [major_split F hF hn]
  have hmodel (q : ℕ) (hq : q ∈ Icc 1 Q) := model_by_denominator C K hK hC hn (mem_Icc.mp hq).1
  rw [← sum_congr rfl hmodel, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a ha => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
      intervalIntegral.integral_nonneg (by linarith [width_nonneg (Q := Q) n q]) fun _ _ => norm_nonneg _)))
  have hi : Continuous (fun β => F (center q a+β)) := hF.comp (continuous_const.add continuous_id)
  have hm : Continuous (fun β => C q a*K β) := continuous_const.mul hK
  have ⟨hl,ho,hr⟩ := clipped_order (Q := Q) (n := n) (mem_Icc.mp hq).1
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1))
  rw [actualPiece,modelPiece,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (hi.intervalIntegrable _ _) (hm.intervalIntegrable _ _)]
  exact (intervalIntegral.norm_integral_le_integral_norm ho).trans
    (intervalIntegral.integral_mono_interval hl ho hr (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.sub hm).norm.intervalIntegrable _ _))

end
end GoldbachBlockGeometry

end

namespace GoldbachEstermann
open MeasureTheory
theorem measurable_block_arcs (Q n : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ))} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (q * n)} :=
      measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
        measurable_const
    convert hmeas using 1
    ext t
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, h₃, h₄, _⟩
    exact h ⟨h₁, h₂, h₃, h₄⟩

end GoldbachEstermann

section
open Finset

namespace GoldbachEstermann

end GoldbachEstermann
end

section
namespace GoldbachMajorArc
open Finset MeasureTheory
noncomputable section
def anchoredModel (M Q n m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (coefficient q n).re *
    ∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re

theorem anchoredModel_real (M Q n m : ℕ) :
    (∑ q ∈ Icc 1 Q, coefficient q n *
      ∫ t in -(blockWidth M Q q)..blockWidth M Q q, GoldbachEstermannKernel.twisted M m t).re =
    anchoredModel M Q n m := by
  rw [Complex.re_sum]
  unfold anchoredModel
  apply sum_congr rfl
  intro q hq
  have hc : Continuous (GoldbachEstermannKernel.twisted M m) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  rw [Complex.mul_re, coefficient_im_zero n (by have := (mem_Icc.mp hq).1; omega),
    zero_mul, sub_zero]
  exact congrArg ((coefficient q n).re * ·)
    (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hc.intervalIntegrable _ _)).symm

end
end GoldbachMajorArc
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

def S (L D : ℕ) (t : ℝ) : ℂ := primeSum (L+D+1) t - primeSum L t
def U (L D : ℕ) (t : ℝ) : ℂ := kernel (L+D+1) t - kernel L t

theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem norm_phase (a : ℝ) : ‖phase a‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem shifted_kernel (L D : ℕ) (t : ℝ) : U L D t = phase (((L:ℝ)+1)*t)*kernel D t := by
  unfold U kernel
  rw [show L+D+1+1 = (L+1)+(D+1) by omega, sum_range_add, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_mul,phase_add]

theorem unitMean_norm (q a : ℕ) (hq : 0 < q) : ‖unitMean q a‖ ≤ 1 := by
  let U := (range q).filter (fun r => r.Coprime q)
  have hcard : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h : U = (range q).filter (fun r => q.Coprime r) := by ext k; simp [U, Nat.coprime_comm]
    rw [h]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  change ∑ r ∈ U, ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ ≤ _
  simp only [phase, Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one, hcard, le_refl]

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

theorem pw_pos (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight; split <;> rename_i h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · rfl

theorem norm_kernel_le (k : ℕ) (t : ℝ) : ‖kernel k t‖ ≤ (k:ℝ)+1 := by
  unfold kernel; apply (norm_sum_le _ _).trans; simp [norm_phase]

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
open scoped Topology
noncomputable section

end
end BulkCircle
end

section
/- The finite Parseval proof below is adapted from Clrs17’s L-goldbach-continuous-parseval,
   PR #138, commit 5ab2bcbb94ec2a8224686cc2cf35f1736f882a64 (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138
   The application after the finite Parseval helper is new. -/

open scoped BigOperators ComplexConjugate

namespace WindowBessel

end WindowBessel

/- The summation over integer frequencies uses Mathlib’s interval Parseval theorem
   hasSum_sq_fourierCoeffOn (Analysis/Fourier/AddCircle). -/

open MeasureTheory Filter

namespace WindowBessel

end WindowBessel

open MeasureTheory Filter

namespace WindowBessel

end WindowBessel

/- The Fourier coefficient, arc measurability and indicator-splitting lemmas are adapted
from TranswarpDrive, goldbach-proofs PR #158 (Apache-2.0), commit
d03fe72a521e7e8e5e06447bc0bae3a1d34465d8. The unrestricted frequency below detects an exceptional integer. -/

open MeasureTheory

namespace WindowBessel.ExceptionalCoefficients

/-- Split any interval-integrable complex coefficient at an arbitrary measurable set. -/
theorem indicator_integral_split {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    intervalIntegral (s.indicator f) a b volume +
      intervalIntegral (sᶜ.indicator f) a b volume = intervalIntegral f a b volume := by
  have hi {u : Set ℝ} (hu : MeasurableSet u) :
      IntervalIntegrable (u.indicator f) volume a b :=
    ⟨hf.1.indicator hu, hf.2.indicator hu⟩
  rw [← intervalIntegral.integral_add (hi hs) (hi hs.compl)]
  apply congrArg (fun g : ℝ → ℂ => intervalIntegral g a b volume)
  funext t
  by_cases ht : t ∈ s <;> simp [ht]

end WindowBessel.ExceptionalCoefficients
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

def ww (L D k : ℕ) := if L<k ∧ k≤L+D+1 then primeWeight k else 0

theorem as_mask (x L D : ℕ) (hx : L+D+1≤x) (t : ℝ) :
    S L D t = ∑ k ∈ range (x+1), (ww L D k:ℂ)*phase ((k:ℝ)*t) := by
  let A := range (L+D+1+1)
  let B := range (L+1)
  have hsub : B⊆A := range_subset_range.mpr (by omega)
  have hset : A \ B = (range (x+1)).filter (fun k => L<k ∧ k≤L+D+1) := by
    ext k; simp [A,B]; omega
  unfold S primeSum
  rw [←sum_sdiff_eq_sub hsub, hset, sum_filter]
  apply sum_congr rfl; intro k _
  by_cases h : L<k ∧ k≤L+D+1 <;> simp [ww,h]

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

/-! ### Generalised exponent tail -/

def length (x : ℕ) : ℕ := x/32

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace Cover
open BulkCircle

open BulkCircle

end Cover
end
end Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.Cover

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.DynThinWindowExceptions at base revision f40eb701. -/

section

/-
Prime arrivals with a small prime summand in the dyadic square-root window.
SPDX-License-Identifier: Apache-2.0. The license text accompanies this file in LICENSE.

This proof adapts the zero-density, explicit-formula, and window-average arguments in
goldbach-proofs, including LogTruSoul's PRs 2845 and 3746. The weighted moment
bounds below retain exponent 3, include the reflected zeros, and use adjacent dyadic
windows at the edge of the smoothed prime sum. The Fourier comparison uses the
published Estermann almost-all estimate and the continuous Parseval development.

Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Sources credited in the analytic development include openai/math, revision
3344da59991ed94f9ba711217b29c1d760badfa6, and
AlexKontorovich/PrimeNumberTheoremAnd, revision c39a751132c88b6e8080b74c74023fd95b3d8be0,
with rectangle calculations at 2c476fa6441c607096d93c8fc7ac0a227a655dae.
Additional goldbach-proofs contributions used in that development are DNZJSJ
(PR 2486), muxkin (PR 2458), DFQDZZ (PR 316), XianWu18 (PR 207), and wzhxzkk (PR 203).
-/

-- FrozenModel
section

open Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped ComplexConjugate BigOperators

namespace ThinWindowModel

end ThinWindowModel

end

-- ResidueMass
section

open Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped BigOperators
namespace ThinWindowModel

end ThinWindowModel

end

-- ModelWeights
section

open Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped BigOperators ComplexConjugate
namespace ThinWindowModel

end ThinWindowModel

end

-- MixedBessel
section

open Finset MeasureTheory Filter

namespace ThinWindowMinor

end ThinWindowMinor

end

-- ThinMinor
section

open Finset Filter MeasureTheory
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace ThinWindowMinor

noncomputable section

end
end ThinWindowMinor

end

-- ThinProduct
section

open Finset MeasureTheory Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace ThinWindowMinor
noncomputable section

end
end ThinWindowMinor

end

-- Overlap
section

namespace ThinBoundary
open MeasureTheory
open scoped Interval

theorem overlap {f : ℝ → ℂ} {g : ℝ → ℂ} {X δ : ℝ}
    (_hX : 0 < X) (hδ : 0 < δ) (hd : δ ≤ X/2)
    (hf : ContinuousOn f (Set.Icc (X/2) (2*X)))
    (hs : (∫ y in X..2*X, ‖g y‖^2) ≤ ∫ y in X-δ..2*X, ‖f y‖^2) :
    (∫ y in X..2*X, ‖g y‖^2) ≤
      (∫ y in X/2..X, ‖f y‖^2) + (∫ y in X..2*X, ‖f y‖^2) := by
  let w := fun y => ‖f y‖ ^ 2
  have hi : IntervalIntegrable w volume (X/2) (2*X) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) (hf.norm.pow 2)
  have hL : IntervalIntegrable w volume (X/2) X :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) ((hf.norm.pow 2).mono (Set.Icc_subset_Icc_right (by linarith)))
  have hR : IntervalIntegrable w volume X (2*X) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) ((hf.norm.pow 2).mono (Set.Icc_subset_Icc_left (by linarith)))
  refine hs.trans ?_
  change (∫ y in X-δ..2*X, w y) ≤ (∫ y in X/2..X, w y) + ∫ y in X..2*X, w y
  rw [intervalIntegral.integral_add_adjacent_intervals hL hR]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
    (Filter.Eventually.of_forall fun y => sq_nonneg _) hi

theorem overlap_budget {X h C : ℝ} (B : ℕ) (hX : 4 ≤ X) (hC : 0 ≤ C) :
    C*h^2*(X/2)/(Real.log (X/2))^B + C*h^2*X/(Real.log X)^B ≤
      ((2:ℝ)^B+1)*C*h^2*X/(Real.log X)^B := by
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hH : 0 < Real.log (X/2) := Real.log_pos (by linarith)
  have he : Real.log X = Real.log (X/2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity : X/2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    congr 1; ring
  have hlog : Real.log X ≤ 2 * Real.log (X/2) := by
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤X/2)
    linarith
  have hpow := pow_le_pow_left₀ hL.le hlog B
  rw [mul_pow] at hpow
  have hbal : (X/2)/(Real.log (X/2))^B ≤ (2:ℝ)^B * X/(Real.log X)^B := by
    apply (div_le_div_iff₀ (pow_pos hH _) (pow_pos hL _)).mpr
    calc (X/2) * (Real.log X)^B ≤ X * ((2:ℝ)^B * (Real.log (X/2))^B) :=
           mul_le_mul (by linarith) hpow (by positivity) hXpos.le
         _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hbal (show 0 ≤ C*h^2 by positivity)
  convert add_le_add_left hh (C*h^2*X/(Real.log X)^B) using 1 <;> ring

theorem scale_half {X h A : ℝ} (hX : 0 < X)
    (hs : A/(h/X) ≤ X^(5/9 : ℝ)) :
    A/(h/(X/2)) ≤ (X/2)^(5/9 : ℝ) := by
  have htwo : (2:ℝ)^(5/9 : ℝ) ≤ 2 := by
    calc (2:ℝ)^(5/9 : ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
         _ = _ := Real.rpow_one _
  calc A/(h/(X/2)) = (A/(h/X))/2 := by ring
       _ ≤ X^(5/9 : ℝ)/2 := by linarith
       _ ≤ X^(5/9 : ℝ)/(2:ℝ)^(5/9 : ℝ) :=
         div_le_div_of_nonneg_left (by positivity) (by positivity) htwo
       _ = _ := (Real.div_rpow hX.le (by norm_num) _).symm

end ThinBoundary

end

-- BoundaryAdapters
section

namespace ThinBoundary

open Finset MeasureTheory OAI.Ostmann V1e V6i Vct Vg1 Vx

open scoped BigOperators Interval Classical

def characterRaw (B : ℕ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ),1≤Q → ∀ (K : ℕ) (X h : ℝ),
      X₀≤X → 0<h → h≤X → (Q : ℝ)≤2*(Real.log X)^24 →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*(2 : ℝ)^(K+1))≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F,χ.modulus≤Q) →
      (∑ χ∈F,∫ y in X..2*X,
        ‖∑ i∈(V1 χ).V14 ((2 : ℝ)^(K+1)),
          Ve y h ((V1 χ).zeros i)‖^2)≤
        C*h^2*X/(Real.log X)^B

def principalRaw (B : ℕ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∃ X₀ : ℝ,
      ∀ (K : ℕ) (X h : ℝ),X₀≤X → 0<h → h≤X →
      1/(h/X)≤X^(5/9 : ℝ) → Real.log ((2 : ℝ)^(K+1))≤2*Real.log X →
      (∫ y in X..2*X,‖∑ c∈V3b ((2 : ℝ)^(K+1)),
        Ve y h c.val.1‖^2)≤C*h^2*X/(Real.log X)^B

/-- The endpoint averages only cost one more dyadic mean square. -/
theorem average_budget (f : ℝ → ℂ) (X h δ C : ℝ) (B : ℕ)
    (hX : 4 ≤ X) (hδ : 0 < δ) (hd : δ ≤ X/2) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Set.Icc (X/2) (2*X)))
    (hhalf : (∫ y in X/2..2*(X/2), ‖f y‖^2) ≤ C*h^2*(X/2)/(Real.log (X/2))^B)
    (hfull : (∫ y in X..2*X, ‖f y‖^2) ≤ C*h^2*X/(Real.log X)^B) :
    (∫ y in X..2*X, ‖V3q f δ y‖^2) ≤ ((2:ℝ)^B+1)*C*h^2*X/(Real.log X)^B := by
  have hwest := V6i.V1qh f X δ (by linarith) hδ
    (hf.mono (Set.Icc_subset_Icc_left (by linarith)))
  have h := overlap (f := f) (by linarith : 0<X) hδ hd hf hwest
  rw [show (2:ℝ)*(X/2)=X by ring] at hhalf
  exact h.trans ((add_le_add hhalf hfull).trans (overlap_budget B hX hC))

theorem smoothPrincipal (B : ℕ) (raw : principalRaw B) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ, ∀ (K : ℕ) (X h δ : ℝ),
    X₀≤X → 0<h → h≤X/2 → 0<δ → δ≤X/2 →
    1/(h/X) ≤ X^(5/9:ℝ) → Real.log ((2:ℝ)^(K+1)) ≤ 2*Real.log (X/2) →
    (∫ y in X..2*X, ‖V3q (fun u =>∑ c∈V3b ((2:ℝ)^(K+1)),Ve u h c.val.1) δ y‖^2) ≤
      C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,T,hm⟩ := raw
  refine ⟨((2:ℝ)^B+1)*C,by positivity,max (2*T) 4,?_⟩
  intro K X h δ hX hh hupper hd hdX hscale height
  have hX4 : 4≤X := (le_max_right _ _).trans hX
  have hT : 2*T≤X := (le_max_left _ _).trans hX
  have hlog := Real.log_le_log (by linarith : 0<X/2) (by linarith : X/2≤X)
  apply average_budget _ X h δ C B hX4 hd hdX hC.le
    (Vab _ _ _ _ h (by linarith) hh.le)
  · exact hm K (X/2) h (by linarith) hh hupper (scale_half (by linarith) hscale) height
  · exact hm K X h (by linarith) hh (by linarith) hscale (by linarith)

end ThinBoundary

end

-- Parameters
section

namespace ThinBoundary
open Filter
open scoped Topology

theorem eventual_log_power (k : ℕ) (e C : ℝ) (he : 0<e) :
    ∀ᶠ X : ℝ in atTop, C*(Real.log X)^k ≤ X^e := by
  have ht := (isLittleO_log_rpow_rpow_atTop (k:ℝ) he).tendsto_div_nhds_zero.const_mul C
  simp only [mul_zero] at ht
  have hh := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with X hsmall hX
  have hXp : 0<X := by linarith
  have hp : 0<X^e := Real.rpow_pos_of_pos hXp e
  have hs : C*(Real.log X)^k/X^e < 1 := by
    simpa only [Pi.div_apply, Real.rpow_natCast, mul_div_assoc] using hsmall
  linarith [(div_lt_one hp).mp hs]

theorem scale_from_lower {X Q h : ℝ} (hX : 0<X) (hh : 0<h)
    (hlower : Q^2*X^(4/9:ℝ) ≤ h) : Q^2/(h/X) ≤ X^(5/9:ℝ) := by
  have he : X^(5/9:ℝ)*X^(4/9:ℝ)=X := by
    rw [← Real.rpow_add hX]; norm_num
  apply (div_le_iff₀ (div_pos hh hX)).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hX).mpr
  calc _ = X^(5/9:ℝ)*(Q^2*X^(4/9:ℝ)) := by rw [mul_left_comm,he,mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

theorem residual_budget (B : ℕ) {X Q h U : ℝ}
    (hX : 4 ≤ X) (hQ : 1 ≤ Q) (hU : X^(3/2:ℝ) ≤ U)
    (hheight : Real.log (Q*U) ≤ 2*Real.log X)
    (hlower : Q^2*X^(4/9:ℝ) ≤ h)
    (habsorb : 16*(Real.log X)^(B+2) ≤ X^(1/18:ℝ)) :
    (X^(1/12:ℝ)*Real.log X + Real.sqrt X*Real.log X/X^(1/12:ℝ) +
      Q^2*X^2*Real.log (Q*U)/(X^(1/12:ℝ)*U))^2 * X ≤
      h^2*X/(Real.log X)^B := by
  have hpos : 0<X := by linarith
  have hone : 1≤X := by linarith
  have hlog : 0<Real.log X := Real.log_pos (by linarith)
  have huone : 1≤U := (Real.one_le_rpow hone (by norm_num : (0:ℝ) ≤ 3/2)).trans hU
  have hlogQU : 0≤Real.log (Q*U) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ huone)
  have hq : 1≤Q^2 := one_le_pow₀ hQ
  let d := X^(1/12:ℝ)
  let w := X^(5/12:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos hpos _
  have hw : 0<w := Real.rpow_pos_of_pos hpos _
  have hroot : d*w=Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]; dsimp [d,w]; rw [← Real.rpow_add hpos]; norm_num
  have hden : X^(3/2:ℝ)*(d*w)=X^2 := by
    dsimp [d,w]; rw [← Real.rpow_add hpos,← Real.rpow_add hpos]; norm_num
  have hdp : d ≤ w := Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have ha : d*Real.log X ≤ Q^2*w*Real.log X := by
    gcongr; exact hdp.trans (le_mul_of_one_le_left hw.le hq)
  have hb : Real.sqrt X*Real.log X/d ≤ Q^2*w*Real.log X := by
    rw [← hroot, mul_assoc, mul_div_cancel_left₀ _ hd.ne']
    gcongr; exact le_mul_of_one_le_left hw.le hq
  have hc : Q^2*X^2*Real.log (Q*U)/(d*U) ≤ 2*Q^2*w*Real.log X := by
    apply (div_le_iff₀ (mul_pos hd (by linarith))).mpr
    calc Q^2*X^2*Real.log (Q*U) ≤ Q^2*X^2*(2*Real.log X) :=
           mul_le_mul_of_nonneg_left hheight (by positivity)
         _ = (2*Q^2*w*Real.log X)*(d*X^(3/2:ℝ)) := by rw [← hden]; ring
         _ ≤ _ := by gcongr
  have hr : d*Real.log X + Real.sqrt X*Real.log X/d +
      Q^2*X^2*Real.log (Q*U)/(d*U) ≤ 4*Q^2*w*Real.log X := by linarith
  have hs := pow_le_pow_left₀ (show 0≤ d*Real.log X + Real.sqrt X*Real.log X/d +
      Q^2*X^2*Real.log (Q*U)/(d*U) by positivity) hr 2
  have hw2 : w^2*X^(1/18:ℝ) = (X^(4/9:ℝ))^2 := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_natCast (X^(4/9:ℝ)) 2]
    dsimp [w]; rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    norm_num
  have hh := pow_le_pow_left₀ (by positivity : 0≤Q^2*X^(4/9:ℝ)) hlower 2
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  calc _ ≤ (4*Q^2*w*Real.log X)^2 * X * (Real.log X)^B := by gcongr
       _ = ((Q^2)^2 * X * w^2) * (16*(Real.log X)^(B+2)) := by rw [pow_add]; ring
       _ ≤ ((Q^2)^2 * X * w^2) * X^(1/18:ℝ) := by gcongr
       _ = (Q^2 * X^(4/9:ℝ))^2 * X := by rw [mul_pow,← hw2];ring
       _ ≤ _ := by gcongr

end ThinBoundary

end

-- CharacterMean
section

namespace ThinBoundary
open Finset MeasureTheory OAI.Ostmann V7e Viu V86 V11r Vg1 Vct V6i V1e Vx
open scoped Topology BigOperators Interval Classical
end ThinBoundary

end

-- ProgressionL1
section

namespace ThinBoundary
open Complex Filter Finset MeasureTheory OAI.Ostmann ArithmeticFunction Vel V7e
open V2h (V9a)
open V5d (Vaw)
open scoped Topology Interval BigOperators Classical
end ThinBoundary

end

-- Shifted
section

namespace ThinBoundary
open Finset Filter
open scoped BigOperators Topology Classical

end ThinBoundary

end

-- ShiftShape
section

namespace ThinBoundary
open Filter
open scoped Topology

end ThinBoundary

end

-- PhysicalRow
section

open Finset Filter Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped BigOperators
namespace ThinWindowModel

end ThinWindowModel

end

-- RMS
section

open Filter Finset
open scoped Topology

namespace ThinWindowMinor

end ThinWindowMinor

end

-- RightPackets
section

/- Adapted from the formal proof of L-goldbach-frontier-skirt-polylog-moduli:
we retain the sharpened family density exponent 3 instead of rounding to 4,
which enlarges the allowed short-window inverse scale from X^(5/12) to X^(5/9).
The principal-character density proof is from LogTruSoul, goldbach-proofs PR #3746.
The source, original credits, and this adaptation are licensed Apache-2.0. -/

section
noncomputable section
open scoped BigOperators Classical
namespace V1eq
theorem Thin_family_three :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ,
      2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((OAI.Ostmann.V1 χ).count σ T : ℝ)) ≤
        C * ((Q : ℝ)^2*T)^(3*(1-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C,hC,hDensity⟩ := OAI.Ostmann.V1f0
  refine ⟨C,hC,?_⟩
  intro Q hQ T σ hT hσ hσ1 F hF
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (1 : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hBase : (1 : ℝ) ≤ (Q : ℝ)^2*T := one_le_mul_of_one_le_of_one_le hQsq hT1
  have hLog : 0 ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR hT1)
  apply (hDensity Q hQ T σ hT hσ hσ1 F hF).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hLog 13)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le hBase ((div_le_iff₀ (by linarith : 0 < 2-σ)).mpr (by nlinarith [sq_nonneg (1-σ)]))
end V1eq
end
end

section
noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators Interval Classical
namespace Vmm
end Vmm
end
end

section
noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators Interval Classical
namespace Vmm
set_option maxHeartbeats 1500000 in
theorem Thin_weighted_sum {α : Type*} (F : Finset α) (β : α → ℝ)
    {X A C L δ : ℝ} (hX : 1 ≤ X) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (hscale : A ≤ X ^ (5/9 : ℝ))
    (hβ : ∀ i ∈ F, 1/2 ≤ β i ∧ β i ≤ 1-δ)
    (hdensity : ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1-δ →
      ((F.filter (fun i => σ ≤ β i)).card : ℝ) ≤
        C * A ^ (3 * (1-σ)) * L^13) :
    (∑ i ∈ F, X ^ (2 * β i - 2)) ≤
      C * L^13 * (1 + Real.log X) * X ^ (-δ/3) := by
  have hsc : A ^ (3/4:ℝ) ≤ X ^ (5/12:ℝ) := calc
    _ ≤ (X^(5/9:ℝ))^(3/4:ℝ) := Real.rpow_le_rpow hA hscale (by norm_num)
    _ = _ := by rw [← Real.rpow_mul (by linarith : 0≤X)]; norm_num
  apply Vry F β hX (Real.rpow_nonneg hA _) hC hL hδ hδhalf hsc hβ
  intro σ hσ hs
  rw [← Real.rpow_mul hA, show (3/4:ℝ)*(4*(1-σ))=3*(1-σ) by ring]
  exact hdensity σ hσ hs

end Vmm
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Vmn
theorem Thin_Vwf :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ X T η δ : ℝ,
      1 ≤ X → 2 ≤ T → 0 < η → 0 ≤ δ → δ ≤ 1/2 →
      (Q : ℝ)^2/η ≤ X^(5/9 : ℝ) →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
          (fun i => 1/2 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
            ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1-δ),
          X ^ (2*((OAI.Ostmann.V1 χ).zeros i).re-2)) ≤
        C * (Real.log ((Q : ℝ)*T))^13 * (1 + Real.log X) *
          (max 1 (η*T))^2 * X^(-δ/3) := by
  obtain ⟨C,hC,hDensity⟩ := V1eq.Thin_family_three
  refine ⟨C,hC,?_⟩
  intro Q hQ X T η δ hX hT hη hδ hδhalf hscale F hF
  let Z := OAI.Ostmann.V1
  let S : Finset (Σ _ : OAI.Ostmann.PrimitiveComplexCharacter, ℕ) :=
    F.sigma (fun χ => ((Z χ).V14 T).filter
      (fun i => 1/2 ≤ ((Z χ).zeros i).re ∧ ((Z χ).zeros i).re ≤ 1-δ))
  let β : (Σ _ : OAI.Ostmann.PrimitiveComplexCharacter, ℕ) → ℝ :=
    fun i => ((Z i.1).zeros i.2).re
  let B := max 1 (η*T)
  have hB : 1 ≤ B := le_max_left _ _
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hpow : 0 ≤ X^(5/9 : ℝ) := Real.rpow_nonneg hXpos.le _
  have hscaleB : (Q : ℝ)^2*T ≤ X^(5/9 : ℝ)*B := by
    have hs := (div_le_iff₀ hη).mp hscale
    calc
      _ ≤ (X^(5/9 : ℝ)*η)*T :=
        mul_le_mul_of_nonneg_right hs (by linarith)
      _ = X^(5/9 : ℝ)*(η*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hpow
  have hβ : ∀ i ∈ S, (1/2 : ℝ) ≤ β i ∧ β i ≤ 1-δ := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).2).2
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hL : 0 ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith))
  have hd (σ : ℝ) (hσ : 1/2 ≤ σ) (hσδ : σ ≤ 1-δ) :
      ((S.filter (fun i => σ ≤ β i)).card : ℝ) ≤
        (C*B^2) * (X^(5/9 : ℝ))^(3*(1-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
    have hsub : S.filter (fun i => σ ≤ β i) ⊆
        F.sigma (fun χ => ((Z χ).V14 T).filter
          (fun i => σ ≤ ((Z χ).zeros i).re)) := by
      intro i hi
      obtain ⟨hiS,hiσ⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiF,hiZ⟩ := Finset.mem_sigma.mp hiS
      exact Finset.mem_sigma.mpr ⟨hiF,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiZ).1,hiσ⟩⟩
    have hf := V18s
      (show 0 ≤ (Q : ℝ)^2*T by positivity) hB hpow hscaleB
      (show 0 ≤ 3*(1-σ) by linarith) (show 3*(1-σ) ≤ 2 by linarith)
    calc
      _ ≤ ((F.sigma (fun χ => ((Z χ).V14 T).filter
          (fun i => σ ≤ ((Z χ).zeros i).re))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = ∑ χ ∈ F, ((Z χ).count σ T : ℝ) := by
        simp only [Finset.card_sigma, Nat.cast_sum, OAI.Ostmann.ComplexZeroEnumeration.count]
      _ ≤ C * ((Q : ℝ)^2*T)^(3*(1-σ)) * (Real.log ((Q : ℝ)*T))^13 :=
        hDensity Q hQ T σ hT hσ (by linarith) F hF
      _ ≤ C * (B^2 * (X^(5/9 : ℝ))^(3*(1-σ))) *
          (Real.log ((Q : ℝ)*T))^13 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf hC.le) (pow_nonneg hL _)
      _ = _ := by ring
  have hb := Vmm.Thin_weighted_sum S β hX hpow
    (show 0 ≤ C*B^2 by positivity) hL hδ hδhalf le_rfl hβ hd
  have hbr : (C*B^2) * (Real.log ((Q : ℝ)*T))^13 *
      (1+Real.log X) * X^(-δ/3) =
      C * (Real.log ((Q : ℝ)*T))^13 * (1+Real.log X) * B^2 * X^(-δ/3) := by ring
  rw [hbr] at hb
  simpa only [S,β,Z,B,Finset.sum_sigma] using hb
end Vmn
end
end

section
noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace V1l
theorem Thin_V1gm (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1 ≤ Q → ∀ X T η : ℝ,
      X₀ ≤ X → 2 ≤ T → 0 < η →
      (Q : ℝ)^2/η ≤ X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*T) ≤ 2*Real.log X →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
          (fun i => 1/2 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
            ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1-V2j A X),
          X ^ (2*((OAI.Ostmann.V1 χ).zeros i).re-2)) ≤
        C * (max 1 (η*T))^2 / (Real.log X)^A := by
  obtain ⟨C,hC,hband⟩ := Vmn.Thin_Vwf
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (Vgn A)
  refine ⟨16384*C,by positivity,X₀,?_⟩
  intro Q hQ X T η hXX Tge hη hscale hlogs F hF
  obtain ⟨hX,hlogX,hδ,hδhalf⟩ := hX₀ X hXX
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hL : 0 ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith))
  have hb := hband Q hQ X T η (V2j A X) hX.le Tge hη hδ hδhalf hscale F hF
  apply hb.trans
  calc
    _ = (C*(max 1 (η*T))^2) *
        ((Real.log ((Q : ℝ)*T))^13 * (1+Real.log X) * X^(-V2j A X/3)) := by ring
    _ ≤ (C*(max 1 (η*T))^2) * (16384/(Real.log X)^A) :=
      mul_le_mul_of_nonneg_left (V1r8 A hX hlogX hL hlogs) (by positivity)
    _ = _ := by ring
end V1l
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1l (V2j)
namespace Vda
end Vda
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1l (V2j)
namespace Vda
end Vda
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1e
open Vg2 (Vy2)
open V1l (V2j)
namespace V93
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e
open V1l (V2j)
namespace V93
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e V6b
open Vg2 (Vy2)
open V1l (V2j)
namespace V93
end V93
end
end

section
noncomputable section
namespace GoldbachPrincipalDensityThree
open scoped BigOperators Classical
open OAI.Ostmann Vx Vam
open Vl0 Vio

theorem high_log_gap_three (H σ:ℝ) (hH:4096≤H) (hσ:2/3≤σ) :
    1/Real.log H≤σ-1/2 := by
  have hl12:Real.log 4096=12*Real.log 2 := by
    have h:=Real.log_pow (2:ℝ) 12
    norm_num at h
    exact h
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<4096) hH
  rw [hl12] at hlog
  have h6:6≤Real.log H := by linarith [V1v8]
  have hb : 1/Real.log H≤(1/6:ℝ) := by
    apply (div_le_iff₀ (by linarith : 0<Real.log H)).mpr
    linarith
  linarith

theorem target_exponent_le_three (σ:ℝ) (hσ:1/2≤σ) (hσ1:σ≤1) :
    Vy σ≤3*(1-σ) := by
  unfold Vy
  apply (div_le_iff₀ (by linarith : 0<2-σ)).mpr
  have hp := mul_nonneg (by linarith : 0≤1-σ) (by linarith : 0≤1-3*(σ-1))
  nlinarith [sq_nonneg (1-σ)]

theorem shell_power_three (H T σ:ℝ) (hH:1≤H) (hHT:H≤2*T)
    (hT:2≤T) (hσ:2/3≤σ) (hσ1:σ≤1) :
    H^Vy σ≤2*T^(3*(1-σ)) := by
  have he0:0≤3*(1-σ) := by linarith
  have he1:3*(1-σ)≤1 := by linarith
  calc
    _ ≤ H^(3*(1-σ)) := Real.rpow_le_rpow_of_exponent_le hH
      (target_exponent_le_three σ (by linarith) hσ1)
    _ ≤ (2*T)^(3*(1-σ)) := Real.rpow_le_rpow (by linarith) hHT he0
    _ = (2:ℝ)^(3*(1-σ))*T^(3*(1-σ)) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 2*T^(3*(1-σ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he1
      simpa using h

theorem constant_to_thirteen_three (T σ:ℝ) (hT:2≤T) (hσ1:σ≤1) :
    1≤(Real.log 2)⁻¹^13*(T^(3*(1-σ))*(Real.log T)^13) := by
  have hl:0<Real.log 2 := Real.log_pos (by norm_num)
  have hL:Real.log 2≤Real.log T := Real.log_le_log (by norm_num) hT
  have hL0:0≤Real.log T := hl.le.trans hL
  have hp : 1≤T^(3*(1-σ)) := Real.one_le_rpow (by linarith) (by linarith)
  have hlog : (Real.log 2)^13≤(Real.log T)^13 := pow_le_pow_left₀ hl.le hL 13
  have hmul : (Real.log 2)^13≤T^(3*(1-σ))*(Real.log T)^13 :=
    hlog.trans (le_mul_of_one_le_left (by positivity) hp)
  have hh := mul_le_mul_of_nonneg_left hmul (show 0≤(Real.log 2)⁻¹^13 by positivity)
  simpa only [←mul_pow,inv_mul_cancel₀ hl.ne',one_pow] using hh

theorem principal_high_sigma_count_three :
    ∃C:ℝ,0<C ∧ ∀T σ:ℝ,2≤T → 2/3≤σ → σ≤1 →
      ∀S:Finset V1o,
      (∀c∈S,σ≤c.val.1.re) → (∀c∈S,|c.val.1.im|≤T) →
      (S.card:ℝ)≤C*T^(3*(1-σ))*(Real.log T)^13 := by
  obtain ⟨C,hC,hb⟩ := V1kk
  let D := (39/Real.log (14/13))*4096*Real.log 4096
  let E := 2*2^10*C
  have hD:0<D := by dsimp [D]; positivity
  have hE:0<E := by dsimp [E]; positivity
  refine ⟨D*(Real.log 2)⁻¹^13+4*E*(Real.log 2)⁻¹^2,by positivity,?_⟩
  intro T σ hT hσ hσ1 S hr ht
  have hlog:0≤Real.log T := Real.log_nonneg (by linarith)
  have htarget:0≤T^(3*(1-σ)) := by positivity
  obtain ⟨J,hJlo,hJhi,hJlog⟩ := V1vr T hT
  let L := S.filter (fun c => |c.val.1.im|≤4096)
  let U : ℕ→Finset V1o := fun j => S.filter (fun c =>
    4096< |c.val.1.im| ∧ (2:ℝ)^j≤|c.val.1.im| ∧ |c.val.1.im|≤(2:ℝ)^(j+1))
  have hcover : S ⊆ L ∪ (Finset.range (J+1)).biUnion U := by
    intro c hc
    by_cases hlow:|c.val.1.im|≤4096
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,hlow⟩)
    · have hhigh:4096< |c.val.1.im| := lt_of_not_ge hlow
      obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near
        (by linarith : (1:ℝ)≤|c.val.1.im|) (by norm_num : (1:ℝ)<2)
      have hj:j<J+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
        (hlo.trans (ht c hc) |>.trans_lt hJhi)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hc,hhigh,hlo,hhi.le⟩⟩)
  have hcard : (S.card:ℝ)≤(L.card:ℝ)+∑j∈Finset.range (J+1),((U j).card:ℝ) := by
    have hn := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hn
  have hlow : (L.card:ℝ)≤D := Vdt 4096 (by norm_num) L
    (fun c hc => (show (1/2:ℝ)≤σ by linarith).trans (hr c (Finset.mem_filter.mp hc).1))
    (fun c hc => (Finset.mem_filter.mp hc).2)
  have hblock (j:ℕ) (hj:j∈Finset.range (J+1)) :
      ((U j).card:ℝ)≤E*T^(3*(1-σ))*(Real.log T)^10 := by
    have hjle:j≤J := by have := Finset.mem_range.mp hj; omega
    let H := (2:ℝ)^(j+1)
    have hHT:H≤2*T := by
      have hh : (2:ℝ)^j≤(2:ℝ)^J := pow_le_pow_right₀ (by norm_num) hjle
      dsimp [H]
      rw [pow_succ]
      nlinarith
    by_cases hH:4096≤H
    · have hh := hb H σ hH (by linarith) hσ1 (high_log_gap_three H σ hH hσ) (U j)
        (fun c hc => hr c (Finset.mem_filter.mp hc).1)
        (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
        (fun c hc => by
          have hp : H/2=(2:ℝ)^j := by dsimp [H]; rw [pow_succ]; ring
          rw [hp]
          exact (Finset.mem_filter.mp hc).2.2.1)
      have hp := shell_power_three H T σ (by linarith) hHT hT hσ hσ1
      have hl := V208 H T (by positivity) hHT hT
      have hl0:0≤Real.log H := Real.log_nonneg (by linarith)
      calc
        _ ≤ C*H^Vy σ*(Real.log H)^10 := hh
        _ ≤ C*(2*T^(3*(1-σ)))*(2*Real.log T)^10 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le)
            (pow_le_pow_left₀ hl0 hl 10) (by positivity) (by positivity)
        _ = _ := by dsimp [E]; ring
    · have hu:U j=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        have hh : |c.val.1.im|≤H := hc'.2.2
        linarith
      rw [hu,Finset.card_empty,Nat.cast_zero]
      positivity
  have hsum : (∑j∈Finset.range (J+1),((U j).card:ℝ))≤
      4*E*T^(3*(1-σ))*(Real.log T)^11 := by
    calc
      _ ≤ ∑_j∈Finset.range (J+1),E*T^(3*(1-σ))*(Real.log T)^10 :=
        Finset.sum_le_sum hblock
      _ = (J+1:ℝ)*(E*T^(3*(1-σ))*(Real.log T)^10) := by simp
      _ ≤ (4*Real.log T)*(E*T^(3*(1-σ))*(Real.log T)^10) :=
        mul_le_mul_of_nonneg_right hJlog (by positivity)
      _ = _ := by ring
  have hL2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hT
  have hconst := mul_le_mul_of_nonneg_left (constant_to_thirteen_three T σ hT hσ1) hD.le
  have hraise := mul_le_mul_of_nonneg_left (V1r9 (Real.log T) hL2)
    (show 0≤4*E*T^(3*(1-σ)) by positivity)
  have hh := hcard.trans (add_le_add hlow hsum)
  apply hh.trans
  have hf := add_le_add hconst hraise
  convert hf using 1 <;> ring

theorem principal_density_three :
    ∃C:ℝ,0<C ∧ ∀T σ:ℝ,2≤T → 1/2≤σ → σ≤1 →
      ∀S:Finset V1o,
      (∀c∈S,σ≤c.val.1.re) → (∀c∈S,|c.val.1.im|≤T) →
      (S.card:ℝ)≤C*T^(3*(1-σ))*(Real.log T)^13 := by
  obtain ⟨C,hC,hb⟩ := principal_high_sigma_count_three
  let D := (39/Real.log (14/13))*(Real.log 2)⁻¹^12
  have hD:0<D := by dsimp [D]; positivity
  refine ⟨C+D,by positivity,?_⟩
  intro T σ hT hσ hσ1 S hr ht
  have hL2:=Real.log_le_log (by norm_num : (0:ℝ)<2) hT
  have hL:0≤Real.log T := Real.log_nonneg (by linarith)
  have hpow:0≤T^(3*(1-σ)) := by positivity
  by_cases hσ3:2/3≤σ
  · exact (hb T σ hT hσ3 hσ1 S hr ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C≤C+D) hpow) (by positivity))
  · have hcount := Vdt T hT S
      (fun c hc=>hσ.trans (hr c hc)) ht
    have hpower:T≤T^(3*(1-σ)) := by
      have h:=Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤T)
        (show (1:ℝ)≤3*(1-σ) by linarith)
      simpa using h
    have hlogs:=Vka (Real.log T) hL2
    calc
      _ ≤ (39/Real.log (14/13))*T*Real.log T := hcount
      _ ≤ (39/Real.log (14/13))*T^(3*(1-σ))*((Real.log 2)⁻¹^12*(Real.log T)^13) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpower (by positivity)) hlogs hL (by positivity)
      _ = D*T^(3*(1-σ))*(Real.log T)^13 := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : D≤C+D) hpow) (by positivity)

end GoldbachPrincipalDensityThree
end
end

section
noncomputable section
open Finset Filter
open scoped BigOperators Classical
open Vx Vm0
open Vmm Vmn V1l
namespace Vno
theorem Thin_Vzi :
    ∃C:ℝ,0<C ∧ ∀ X T η δ:ℝ,
      1≤X → 2≤T → 0<η → 0≤δ → δ≤1/2 →
      1/η≤X^(5/9:ℝ) →
      ∀S:Finset V1o,
      (∀c∈S,|c.val.1.im|≤T) →
      (∀c∈S,1/2≤c.val.1.re ∧ c.val.1.re≤1-δ) →
      (∑c∈S,X^(2*c.val.1.re-2))≤
        C*(Real.log T)^13*(1+Real.log X)*(max 1 (η*T))^2*X^(-δ/3) := by
  obtain ⟨C,hC,hDensity⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C,hC,?_⟩
  intro X T η δ hX hT hη hδ hδhalf hscale S ht hr
  let B:=max 1 (η*T)
  have hB:1≤B := le_max_left _ _
  have hXp:0<X := by linarith
  have hp:0≤X^(5/9:ℝ) := by positivity
  have hscaleB:T≤X^(5/9:ℝ)*B := by
    have hs:1≤X^(5/9:ℝ)*η := (div_le_iff₀ hη).mp hscale
    calc
      T=1*T := by ring
      _ ≤ (X^(5/9:ℝ)*η)*T := mul_le_mul_of_nonneg_right hs (by linarith)
      _ = X^(5/9:ℝ)*(η*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp
  have hL:0≤Real.log T := Real.log_nonneg (by linarith)
  have hd (σ:ℝ) (hσ:1/2≤σ) (hσδ:σ≤1-δ) :
      ((S.filter fun c=>σ≤c.val.1.re).card:ℝ)≤
        (C*B^2)*(X^(5/9:ℝ))^(3*(1-σ))*(Real.log T)^13 := by
    have hf:=V18s (show 0≤T by linarith) hB hp hscaleB
      (show 0≤3*(1-σ) by linarith) (show 3*(1-σ)≤2 by linarith)
    have hh:=hDensity T σ hT hσ (by linarith) (S.filter fun c=>σ≤c.val.1.re)
      (fun c hc=>(mem_filter.mp hc).2)
      (fun c hc=>ht c (mem_filter.mp hc).1)
    calc
      _ ≤ C*T^(3*(1-σ))*(Real.log T)^13 := hh
      _ ≤ C*(B^2*(X^(5/9:ℝ))^(3*(1-σ)))*(Real.log T)^13 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le) (by positivity)
      _ = _ := by ring
  have hb:=Vmm.Thin_weighted_sum S (fun c=>c.val.1.re) hX hp
    (show 0≤C*B^2 by positivity) hL hδ hδhalf le_rfl hr hd
  exact hb.trans_eq (by dsimp [B]; ring)
end Vno
end
end

section
noncomputable section
open Finset Filter
open scoped BigOperators Classical
open Vx Vm0
open Vmm Vmn V1l
namespace Vno
theorem Thin_V1ki (A:ℕ) :
    ∃C:ℝ,0<C ∧ ∃X₀:ℝ,
      ∀X T η:ℝ,X₀≤X → 2≤T → 0<η →
      1/η≤X^(5/9:ℝ) → Real.log T≤2*Real.log X →
      ∀S:Finset V1o,
      (∀c∈S,|c.val.1.im|≤T) →
      (∀c∈S,1/2≤c.val.1.re ∧ c.val.1.re≤1-V2j A X) →
      (∑c∈S,X^(2*c.val.1.re-2))≤C*(max 1 (η*T))^2/(Real.log X)^A := by
  obtain ⟨C,hC,hband⟩:=Thin_Vzi
  obtain ⟨X₀,hX₀⟩:=eventually_atTop.1 (Vgn A)
  refine ⟨16384*C,by positivity,X₀,?_⟩
  intro X T η hXX hT hη hscale hlogs S ht hr
  obtain ⟨hX,hlogX,hδ,hδhalf⟩:=hX₀ X hXX
  have hL:0≤Real.log T := Real.log_nonneg (by linarith)
  have hb:=hband X T η (V2j A X) hX.le hT hη hδ hδhalf hscale S ht hr
  apply hb.trans
  calc
    _ = (C*(max 1 (η*T))^2)*((Real.log T)^13*(1+Real.log X)*X^(-V2j A X/3)) := by ring
    _ ≤ (C*(max 1 (η*T))^2)*(16384/(Real.log X)^A) :=
      mul_le_mul_of_nonneg_left (V1r8 A hX hlogX hL hlogs) (by positivity)
    _ = _ := by ring
end Vno
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vno
open V1l Vid Vda
namespace Vqu
end Vqu
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vqu V1e
open V1l (V2j)
namespace Vzb
end Vzb
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vzb V1e
open V6b V1l
namespace Vpd
end Vpd
end
end

end

-- FullWeights
section

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace ThinWeights
open OAI.Ostmann Vx V5s V1l

theorem split_card_bound {ι : Type*} (s : Finset ι) (β : ι → ℝ) (a X : ℝ) (hx : 1≤X) :
    (∑ i∈s.filter (fun i => 0≤β i ∧ β i≤a), X^(2*β i-2)) ≤
      (∑ i∈s.filter (fun i => 1/2≤β i ∧ β i≤a), X^(2*β i-2)) + (s.card:ℝ)/X := by
  let S := s.filter (fun i => 0≤β i ∧ β i≤a)
  let P := fun i => 1/2≤β i
  have eq : S.filter P = s.filter (fun i => 1/2≤β i ∧ β i≤a) := by
    ext i; simp only [S,P,mem_filter]; constructor <;> intro h
    · exact ⟨h.1.1,h.2,h.1.2.2⟩
    · exact ⟨⟨h.1,by linarith [h.2.1],h.2.2⟩,h.2.1⟩
  have low : (∑ i∈S.filter (fun i=>¬P i), X^(2*β i-2)) ≤ (s.card:ℝ)/X := calc
    _ ≤ ∑ _i∈S.filter (fun i=>¬P i), X^(-1:ℝ) := by
      apply sum_le_sum; intro i hi
      have hh := lt_of_not_ge ((mem_filter.mp hi).2 : ¬ P i)
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hh])
    _ = ((S.filter (fun i=>¬P i)).card:ℝ)/X := by simp [div_eq_mul_inv,Real.rpow_neg_one]
    _ ≤ _ := by
      have hsub : S.filter (fun i=>¬P i) ⊆ s := (filter_subset ..).trans (filter_subset ..)
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by linarith)
  change (∑ i∈S, _) ≤ _
  rw [← sum_filter_add_sum_filter_not S P, eq]
  linarith only [low]

theorem eventually_left_budget (A:ℕ) : ∃ X₀:ℝ, ∀ X:ℝ,X₀≤X → 1≤X ∧ 1≤Real.log X ∧ (Real.log X)^(A+1)≤X^(4/9:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<4/9)).bound (by norm_num:(0:ℝ)<1)
  apply eventually_atTop.mp
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with X hh hx hL
  refine ⟨hx,hL,?_⟩
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (by linarith : 0≤Real.log X) _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0≤X) _), one_mul] using hh

theorem left_budget (A:ℕ) {X Q T η N C : ℝ}
    (hx : 1≤X) (hlog : 1≤Real.log X) (hsave : (Real.log X)^(A+1)≤X^(4/9:ℝ))
    (hQ:1≤Q) (hT:2≤T) (hη:0<η) (hC:0≤C)
    (hscale:Q^2/η≤X^(5/9:ℝ)) (hlogs:Real.log (Q*T) ≤ 2*Real.log X)
    (hN:N≤C*(Q^2*T)*Real.log (Q*T)) : N/X ≤ (2*C)*(max 1 (η*T))^2/(Real.log X)^A := by
  let B := max 1 (η*T)
  have hB : 1≤B := le_max_left _ _
  have hX : 0<X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hQT : 0≤Real.log (Q*T) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ (by linarith))
  have hb : Q^2*T ≤ X^(5/9:ℝ)*B := calc
    _ ≤ (X^(5/9:ℝ)*η)*T := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hscale) (by linarith)
    _ = X^(5/9:ℝ)*(η*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hp : X^(5/9:ℝ) * X^(4/9:ℝ) = X := by rw [←Real.rpow_add hX]; norm_num
  have hnum : N*(Real.log X)^A ≤ 2*C*B^2*X := calc
    _ ≤ (C*(X^(5/9:ℝ)*B)*(2*Real.log X))*(Real.log X)^A :=
      mul_le_mul_of_nonneg_right (hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb hC) hlogs hQT (by positivity))) (by positivity)
    _ = 2*C*B*(X^(5/9:ℝ)*(Real.log X)^(A+1)) := by rw [pow_succ]; ring
    _ ≤ 2*C*B*(X^(5/9:ℝ)*X^(4/9:ℝ)) := by gcongr
    _ = 2*C*B*X := by rw [hp]
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (B-1)]
  apply (div_le_div_iff₀ hX (pow_pos hL A)).mpr hnum

theorem full_char_weight (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ (Q : ℕ), 1 ≤ Q → ∀ X T η : ℝ,
      X₀ ≤ X → 2 ≤ T → 0 < η → (Q:ℝ)^2/η ≤ X^(5/9:ℝ) → Real.log ((Q:ℝ)*T) ≤ 2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ∈F, χ.modulus≤Q) →
      (∑ χ∈F, ∑ i∈((V1 χ).V14 T).filter (fun i => 0≤((V1 χ).zeros i).re ∧
        ((V1 χ).zeros i).re≤1-V2j A X), X^(2*((V1 χ).zeros i).re-2)) ≤ C*(max 1 (η*T))^2/(Real.log X)^A := by
  obtain ⟨C,hC,Xr,hr⟩ := Thin_V1gm A
  obtain ⟨Xl,hl⟩ := eventually_left_budget A
  let D : ℝ := 32/Real.log (14/13)
  have hD : 0 < D := by dsimp [D]; exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨C+8*D,by positivity,max Xr Xl,?_⟩
  intro Q hQ X T η hX hT hη hscale hlogs F hF
  have hx := (le_max_left _ _).trans hX
  obtain ⟨hx1,hL,hsave⟩ := hl X ((le_max_right _ _).trans hX)
  have right := hr Q hQ X T η hx hT hη hscale hlogs F hF
  let N : ℝ := ∑ χ∈F, (((V1 χ).V14 T).card:ℝ)
  have hQt : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have ht1 : 1≤(Q:ℝ)*T := one_le_mul_of_one_le_of_one_le hQt (by linarith)
  have hQt2 : 2 ≤ (Q:ℝ)*T := hT.trans (le_mul_of_one_le_left (by linarith) hQt)
  have hlogT : Real.log ((Q:ℝ)*(T+2)) ≤ 2*Real.log ((Q:ℝ)*T) := calc
    _ ≤ Real.log (2*((Q:ℝ)*T)) := Real.log_le_log (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hT (show 0≤(Q:ℝ) by positivity)])
    _ = Real.log 2 + Real.log ((Q:ℝ)*T) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hQt2]
  have ordinary := Vn5 Q hQ T (by linarith) 0 F hF
  have hs : N ≤ D*(Q:ℝ)^2*(T+1)*Real.log ((Q:ℝ)*(T+2)) := by
    simpa only [N,ComplexZeroEnumeration.Vgd] using ordinary
  have count : N ≤ (4*D)*((Q:ℝ)^2*T)*Real.log ((Q:ℝ)*T) := calc
    _ ≤ D*(Q:ℝ)^2*(T+1)*Real.log ((Q:ℝ)*(T+2)) := hs
    _ ≤ D*(Q:ℝ)^2*(2*T)*(2*Real.log ((Q:ℝ)*T)) := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlogT
      (Real.log_nonneg (by nlinarith [hQt2])) (by positivity)
    _ = _ := by ring
  have rem := left_budget A hx1 hL hsave hQt hT hη (by positivity : 0≤4*D) hscale hlogs count
  have sub := sum_le_sum (s:=F) (fun χ _ => split_card_bound ((V1 χ).V14 T)
    (fun i => ((V1 χ).zeros i).re) (1 - V2j A X) X hx1)
  rw [sum_add_distrib,← Finset.sum_div] at sub
  apply sub.trans
  exact (add_le_add right rem).trans_eq (by ring)

theorem full_principal_weight (T X η δ:ℝ) (hT:2≤T) (hx:1≤X) (hη:0<η)
    (hδ:0≤δ) (hδmax:δ≤1/2) (hscale:1/η≤X^(5/9:ℝ))
    (S : Finset V1o) (ht:∀ c∈S,|c.val.1.im|≤T)
    (hr:∀ c∈S, 0≤c.val.1.re ∧ c.val.1.re≤1-δ) (A:ℕ) (hL:1≤Real.log X)
    (hsave:(Real.log X)^(A+1)≤X^(4/9:ℝ)) (hlogs:Real.log T≤2*Real.log X) :
    (∑c∈S.filter (fun c=>c.val.1.re<1/2),X^(2*c.val.1.re-2)) ≤
      (156/Real.log (14/13))*(max 1 (η*T))^2/(Real.log X)^A := by
  let D := 78/Real.log (14/13:ℝ)
  have hD : 0 < D := by dsimp [D]; exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  have count : (S.card:ℝ) ≤ D*((1:ℝ)^2*T)*Real.log (1*T) := by simpa [D] using Vhe T hT S ht
  have rem := left_budget A (Q:=1) hx hL hsave le_rfl hT hη hD.le (by simpa using hscale) (by simpa using hlogs) count
  calc
    _ ≤ ∑ _c∈S.filter (fun c=>c.val.1.re<1/2),X^(-1:ℝ) := by
      apply sum_le_sum; intro i hi; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [(mem_filter.mp hi).2])
    _ = ((S.filter (fun c=>c.val.1.re<1/2)).card:ℝ)/X := by simp [div_eq_mul_inv,Real.rpow_neg_one]
    _ ≤ (S.card:ℝ)/X := div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le ..) (by linarith)
    _ ≤ _ := rem.trans_eq (by dsimp [D]; ring)

theorem full_principal_log_weight (A:ℕ) :
    ∃ C:ℝ,0<C ∧ ∃ X₀:ℝ, ∀ X T η:ℝ,X₀≤X → 2≤T → 0<η →
      1/η≤X^(5/9:ℝ) → Real.log T≤2*Real.log X →
      ∀ S:Finset V1o,(∀ c∈S,|c.val.1.im|≤T) →
      (∀ c∈S,0≤c.val.1.re ∧ c.val.1.re≤1-V2j A X) →
      (∑c∈S,X^(2*c.val.1.re-2)) ≤ C*(max 1 (η*T))^2/(Real.log X)^A := by
  obtain ⟨C,hC,X₁,hR⟩ := Vno.Thin_V1ki A
  obtain ⟨X₂,hL⟩ := eventually_left_budget A
  obtain ⟨X₃,hcut⟩ := eventually_atTop.mp (Vgn A)
  have hpos : 0 < Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
  refine ⟨C + 156/Real.log (14/13), by positivity,max X₁ (max X₂ X₃),?_⟩
  intro X T η hX hT hη hs hl S ht hr
  have h₁ := (le_max_left _ _).trans hX
  have h₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have h₃ := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  obtain ⟨hx,hLX,hsv⟩ := hL X h₂
  obtain ⟨_,_,hδ,hδmax⟩ := hcut X h₃
  let P (c : V1o) := 1/2≤c.val.1.re
  have hb := hR X T η h₁ hT hη hs hl (S.filter P)
    (fun i hi => ht i (mem_filter.mp hi).1) (fun i hi=>⟨(mem_filter.mp hi).2,(hr i (mem_filter.mp hi).1).2⟩)
  have ha := full_principal_weight T X η (V2j A X) hT hx hη hδ hδmax hs S ht hr A hLX hsv hl
  have heq : S.filter (fun c=>¬P c) = S.filter (fun c => c.val.1.re<1/2) := by
    ext c; simp [P,not_le]
  rw [←sum_filter_add_sum_filter_not S P,heq]
  exact (add_le_add hb ha).trans_eq (by ring)

end ThinWeights
end

end

-- AllRows
section

noncomputable section
open Finset MeasureTheory
open scoped Classical BigOperators ComplexConjugate Interval
namespace ThinRows
open OAI.Ostmann Vjr Vx V5s

theorem char_right (Q : ℕ) (hQ : 1≤Q) (T : ℝ) (hT : 2≤T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus≤Q)
    (S : Finset ℕ) (hS : S⊆(V1 χ).V14 T)
    (hr : ∀ i∈S, 1/2≤((V1 χ).zeros i).re) (u : ℝ) (hu : |u|≤T) :
    (∑ j∈S, 1/(1+|u-((V1 χ).zeros j).im|)) ≤
        (160/Real.log (14/13))*(Real.log ((Q : ℝ)*T))^2 := by
  let Z := V1 χ
  have hL : 0≤Real.log ((Q : ℝ)*T) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ)≤Q := by exact_mod_cast hQ
    nlinarith
  have hd : 0<Real.log (14/13 : ℝ) := Real.log_pos (by norm_num)
  have hb := V15d S (fun j => (Z.zeros j).im) u T ((8/Real.log (14/13))*Real.log ((Q : ℝ)*T))
    (by linarith) hu (by positivity) (fun j hj => (Z.V2r T j).mp (hS hj))
    (V1u1 Q hQ T hT χ hχ S hS hr)
  exact hb.trans <| (mul_le_mul_of_nonneg_left (V18v Q hQ T hT) (by positivity)).trans_eq (by ring)

theorem char_row (Q : ℕ) (hQ : 1≤Q) (T : ℝ) (hT : 2≤T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus≤Q)
    (S : Finset ℕ) (hS : S⊆(V1 χ).V14 T) (u : ℝ) (hu : |u|≤T) :
    (∑ j∈S, 1/(1+|u-((V1 χ).zeros j).im|)) ≤
        (320/Real.log (14/13))*(Real.log ((Q : ℝ)*T))^2 := by
  let P (j:ℕ) := 1/2 ≤ ((V1 χ).zeros j).re
  let L := S.filter (fun j => ¬ P j)
  let R := L.image (V7z χ)
  have hr := char_right Q hQ T hT χ hχ (S.filter P) ((filter_subset ..).trans hS)
    (fun _ hs => (mem_filter.mp hs).2) u hu
  have hb : R ⊆ (V1 χ).V14 T := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    apply ((V1 χ).V2r T _).mpr
    simpa [Vrj] using ((V1 χ).V2r T j).mp (hS (mem_filter.mp hj).1)
  have hR : ∀ j∈R, 1/2 ≤ ((V1 χ).zeros j).re := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h := lt_of_not_ge ((mem_filter.mp hi).2 : ¬P i)
    rw [Vrj]; simp; linarith
  have hl := char_right Q hQ T hT χ hχ R hb hR u hu
  rw [show R=L.image (V7z χ) from rfl, sum_image (fun i _ j _ hij => (V7z χ).injective hij)] at hl
  simp only [Vrj, Complex.sub_im, Complex.one_im, Complex.conj_im, sub_neg_eq_add, zero_add] at hl
  rw [← sum_filter_add_sum_filter_not S P]
  change (∑ j∈S.filter P, _) + (∑ j∈L, _) ≤ _
  exact (add_le_add hr hl).trans_eq (by ring)

theorem principal_right (T:ℝ) (hT:2≤T) (S:Finset V1o) (hS:S⊆V3b T)
    (hr:∀ c∈S,1/2≤c.val.1.re) (u:ℝ) (hu:|u|≤T) :
    (∑ d∈S,1/(1+|u-d.val.1.im|))≤(260/Real.log (14/13))*(Real.log T)^2 := by
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hd : 0 < Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
  have hb := V15d S (fun d=>d.val.1.im) u T ((13/Real.log (14/13))*Real.log T)
    (by linarith) hu (by positivity) (fun d hd => (V5l T d).mp (hS hd)) (V1sq T hT S hS hr)
  have hlog : 1+Real.log ((⌈2*T+2⌉₊+1:ℕ):ℝ)≤5*Real.log T := by
    simpa using V18v 1 (by norm_num) T hT
  exact hb.trans <| (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)

theorem principal_row (T:ℝ) (hT:2≤T) (S:Finset V1o) (hS:S⊆V3b T) (u:ℝ) (hu:|u|≤T) :
    (∑ d∈S,1/(1+|u-d.val.1.im|))≤(520/Real.log (14/13))*(Real.log T)^2 := by
  let P (j:V1o) := 1/2 ≤ j.val.1.re
  let L := S.filter (fun j => ¬P j)
  let R := L.image V1sj
  have hp := principal_right T hT (S.filter P) ((filter_subset ..).trans hS)
    (fun _ hs=> (mem_filter.mp hs).2) u hu
  have hb : R⊆V3b T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    apply (V5l T _).mpr
    simpa [V16m] using (V5l T i).mp (hS (mem_filter.mp hi).1)
  have hr : ∀ j∈R, 1/2≤j.val.1.re := by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    have h:=lt_of_not_ge ((mem_filter.mp hi).2 : ¬P i)
    rw [V16m]; simp; linarith
  have hl:=principal_right T hT R hb hr (-u) (by simpa using hu)
  rw [show R=L.image V1sj from rfl, sum_image (fun i _ j _ hij => V1qm.injective hij)] at hl
  simp only [V16m,Complex.sub_im,Complex.one_im,zero_sub,neg_sub_neg,abs_sub_comm _ u] at hl
  rw [← sum_filter_add_sum_filter_not S P]
  change (∑ j∈S.filter P, _) + (∑ j∈L, _) ≤ _
  exact (add_le_add hp hl).trans_eq (by ring)
end ThinRows
end

end

-- FullPackets
section

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
namespace Vtb
theorem Full_V1mc (Q : ℕ) (hQ : 1≤Q)
    (X T A : ℝ) (hX : 0<X) (hT : 2≤T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus≤Q)
    (S : Finset ℕ) (hS : S⊆(V1 χ).V14 T)
    (hr : ∀ i∈S, 0≤((V1 χ).zeros i).re)
    (a : ℕ → ℂ) (ha : ∀ i∈S, ‖a i‖≤A) :
    (∫ y in X..4*X, ‖∑ i∈S, a i*(y : ℂ)^((V1 χ).zeros i)‖^2) ≤
      (41600/Real.log (14/13))*A^2*X^3*(Real.log ((Q : ℝ)*T))^2 *
        ∑ i∈S, X^(2*((V1 χ).zeros i).re-2) := by
  have hd : 0<Real.log (14/13 : ℝ) := Real.log_pos (by norm_num)
  have hb := Vid.V1r0 S a
    (V1 χ).zeros X
    ((320/Real.log (14/13))*(Real.log ((Q : ℝ)*T))^2) A hX (by positivity)
    (fun i hi => by linarith [hr i hi])
    (fun i _ => ((V1 χ).in_strip i).2.le) ha
    (fun i hi => ThinRows.char_row Q hQ T hT χ hχ S hS _ (((V1 χ).V2r T i).mp (hS hi)))
  apply hb.trans_eq
  ring
end Vtb
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
namespace Vtb
theorem Full_V18i (Q : ℕ) (hQ : 1≤Q)
    (X T A δ : ℝ) (hX : 0<X) (hT : 2≤T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus≤Q)
    (a : ℕ → ℂ)
    (ha : ∀ i∈((V1 χ).V14 T).filter
      (fun i => 0≤((V1 χ).zeros i).re ∧
        ((V1 χ).zeros i).re≤1-δ), ‖a i‖≤A) :
    (∫ y in X..4*X, ‖∑ i∈((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-δ),
        a i*(y : ℂ)^((V1 χ).zeros i)‖^2) ≤
      (41600/Real.log (14/13))*A^2*X^3*(Real.log ((Q : ℝ)*T))^2 *
        ∑ i∈((V1 χ).V14 T).filter
          (fun i => 0≤((V1 χ).zeros i).re ∧
            ((V1 χ).zeros i).re≤1-δ),
          X^(2*((V1 χ).zeros i).re-2) := by
  exact Full_V1mc Q hQ X T A hX hT χ hχ _ (filter_subset _ _)
    (fun i hi => (mem_filter.mp hi).2.1) a ha
end Vtb
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
namespace Vtb
theorem Full_V18h (Q : ℕ) (hQ : 1≤Q)
    (X T A δ : ℝ) (hX : 0<X) (hT : 2≤T)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ∈F, χ.modulus≤Q)
    (a : PrimitiveComplexCharacter → ℕ → ℂ)
    (ha : ∀ χ∈F, ∀ i∈((V1 χ).V14 T).filter
      (fun i => 0≤((V1 χ).zeros i).re ∧
        ((V1 χ).zeros i).re≤1-δ), ‖a χ i‖≤A) :
    (∑ χ∈F, ∫ y in X..4*X, ‖∑ i∈((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-δ),
        a χ i*(y : ℂ)^((V1 χ).zeros i)‖^2) ≤
      (41600/Real.log (14/13))*A^2*X^3*(Real.log ((Q : ℝ)*T))^2 *
        ∑ χ∈F, ∑ i∈((V1 χ).V14 T).filter
          (fun i => 0≤((V1 χ).zeros i).re ∧
            ((V1 χ).zeros i).re≤1-δ),
          X^(2*((V1 χ).zeros i).re-2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro χ hχ
  exact Full_V18i Q hQ X T A δ hX hT χ (hF χ hχ) (a χ) (ha χ hχ)
end Vtb
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1l (V2j)
namespace Vda
theorem Full_V1gn (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ X T η K : ℝ,
      X₀≤X → 2≤T → 0<η → 0≤K →
      (Q : ℝ)^2/η≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*T)≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ a : PrimitiveComplexCharacter → ℕ → ℂ,
      (∀ χ∈F, ∀ i∈((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X),
        ‖a χ i‖≤K*min η (1/T)*Real.log X) →
      (∑ χ∈F, ∫ y in X..4*X, ‖∑ i∈((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X),
        a χ i*(y : ℂ)^((V1 χ).zeros i)‖^2) ≤
          C*K^2*η^2*X^3/(Real.log X)^B := by
  obtain ⟨C₀,hC₀,X₀,hDensity⟩ :=
    ThinWeights.full_char_weight (B+4)
  let D : ℝ := 41600/Real.log (14/13)
  have hD : 0<D := by
    dsimp [D]
    exact div_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ)<14/13))
  refine ⟨4*D*C₀, by positivity, max X₀ (Real.exp 1), ?_⟩
  intro Q hQ X T η K hX₀ hT hη hK hscale hlog F hF a ha
  have hXX : X₀≤X := (le_max_left _ _).trans hX₀
  have hXe : Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp : 0<X := (Real.exp_pos 1).trans_le hXe
  have hL1 : 1≤Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hh
  have hL : 0<Real.log X := by linarith
  have hTp : 0<T := by linarith
  have hQT : 0≤Real.log ((Q : ℝ)*T) := by
    apply Real.log_nonneg
    have hQR : (1 : ℝ)≤(Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  have hw := hDensity Q hQ X T η hXX hT hη hscale hlog F hF
  have he := Vtb.Full_V18h Q hQ X T
    (K*min η (1/T)*Real.log X) (V2j (B+4) X) hXp hT F hF a ha
  change _ ≤ D*(K*min η (1/T)*Real.log X)^2*X^3*(Real.log ((Q : ℝ)*T))^2 * _ at he
  apply he.trans
  calc
    _ ≤ D*(K*min η (1/T)*Real.log X)^2*X^3*(Real.log ((Q : ℝ)*T))^2 *
        (C₀*(max 1 (η*T))^2/(Real.log X)^(B+4)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ D*(K*min η (1/T)*Real.log X)^2*X^3*(2*Real.log X)^2 *
        (C₀*(max 1 (η*T))^2/(Real.log X)^(B+4)) := by
      gcongr
    _ = (D*C₀*X^3)*
        ((K*min η (1/T)*Real.log X)^2*(2*Real.log X)^2*(max 1 (η*T))^2/
          (Real.log X)^(B+4)) := by ring
    _ = (D*C₀*X^3)*(4*K^2*η^2/(Real.log X)^B) := by
      rw [Vjp B K (Real.log X) η T hL hTp]
    _ = (4*D*C₀)*K^2*η^2*X^3/(Real.log X)^B := by ring
end Vda
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1l (V2j)
namespace Vda
theorem Full_Vjq (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ X T η K : ℝ,
      X₀≤X → 2≤T → 0<η → 0≤K →
      (Q : ℝ)^2/η≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*T)≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
      (∀ χ∈F, S χ⊆((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X)) →
      ∀ a : PrimitiveComplexCharacter → ℕ → ℂ,
      (∀ χ∈F, ∀ i∈S χ, ‖a χ i‖≤K*min η (1/T)*Real.log X) →
      (∑ χ∈F, ∫ y in X..4*X,
        ‖∑ i∈S χ, a χ i*(y : ℂ)^((V1 χ).zeros i)‖^2) ≤
          C*K^2*η^2*X^3/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hMean⟩ := Full_V1gn B
  refine ⟨C,hC,max X₀ (Real.exp 1),?_⟩
  intro Q hQ X T η K hX₀ hT hη hK hscale hlog F hF S hS a ha
  have hXX : X₀≤X := (le_max_left _ _).trans hX₀
  have hXe : Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hL : 0≤Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos 1) hXe
    rw [Real.log_exp] at hh
    linarith
  have hTp : 0<T := by linarith
  have hA : 0≤K*min η (1/T)*Real.log X := by positivity
  let b (χ : PrimitiveComplexCharacter) (i : ℕ) : ℂ := if i∈S χ then a χ i else 0
  have hb : ∀ χ∈F, ∀ i∈((V1 χ).V14 T).filter
      (fun i => 0≤((V1 χ).zeros i).re ∧
        ((V1 χ).zeros i).re≤1-V2j (B+4) X),
      ‖b χ i‖≤K*min η (1/T)*Real.log X := by
    intro χ hχ i _
    by_cases hi : i∈S χ
    · simpa only [b, ite_eq_left hi] using ha χ hχ i hi
    · simpa only [b, ite_eq_right hi, norm_zero] using hA
  have hseries (χ : PrimitiveComplexCharacter) (hχ : χ∈F) (y : ℝ) :
      (∑ i∈((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X),
        b χ i*(y : ℂ)^((V1 χ).zeros i)) =
      ∑ i∈S χ, a χ i*(y : ℂ)^((V1 χ).zeros i) := by
    calc
      _ = ∑ i∈S χ, b χ i*(y : ℂ)^((V1 χ).zeros i) := by
        exact (sum_subset (hS χ hχ) (by intro i _ hi; simp [b,hi])).symm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simp only [b, ite_eq_left hi]
  calc
    _ = ∑ χ∈F, ∫ y in X..4*X,
        ‖∑ i∈((V1 χ).V14 T).filter
          (fun i => 0≤((V1 χ).zeros i).re ∧
            ((V1 χ).zeros i).re≤1-V2j (B+4) X),
          b χ i*(y : ℂ)^((V1 χ).zeros i)‖^2 := by
      apply sum_congr rfl
      intro χ hχ
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [hseries χ hχ y]
    _ ≤ _ := hMean Q hQ X T η K hXX hT hη hK hscale hlog F hF b hb
end Vda
end
end

section
noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1l (V2j)
namespace Vg2
noncomputable def Full_Vy2 (B : ℕ) (X T : ℝ)
    (χ : PrimitiveComplexCharacter) : Finset ℕ :=
  ((V1 χ).V14 T).filter
    (fun i => 0≤((V1 χ).zeros i).re ∧
      ((V1 χ).zeros i).re≤1-V2j (B+4) X ∧
        T/2≤|((V1 χ).zeros i).im|)
end Vg2
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann
open V1e
open Vg2 (Vy2)
open V1l (V2j)
namespace V93
theorem Full_Vz7 (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ X h T : ℝ,
      X₀≤X → 2≤T → 0<h → h≤X →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*T)≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
      (∀ χ∈F, S χ ⊆ Vg2.Full_Vy2 B X T χ) →
      (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hMean⟩ := Vda.Full_Vjq B
  refine ⟨16*C, by positivity, max X₀ (Real.exp 1), ?_⟩
  intro Q hQ X h T hX₀ hT hh hhX hscale hlog F hF S hsub
  have hXX : X₀≤X := (le_max_left _ _).trans hX₀
  have hXe : Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp : 0<X := (Real.exp_pos 1).trans_le hXe
  have hL : 1≤Real.log X := by
    have hl := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hl
  have hLp : 0<Real.log X := by linarith
  have hTp : 0<T := by linarith
  let η : ℝ := h/X
  have hη : 0<η := div_pos hh hXp
  have htarget : (16*C)*h^2*X/(Real.log X)^B =
      (16*C)*η^2*X^3/(Real.log X)^B := by
    dsimp only [η]
    field_simp
  rw [htarget]
  have hS : ∀ χ∈F, S χ ⊆
      ((V1 χ).V14 T).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X) := by
    intro χ hχ i hi
    have hi := hsub χ hχ hi
    obtain ⟨hiT,hiR,hiB,hiH⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiT,hiR,hiB⟩
  by_cases hlow : η≤1/T
  · have ha : ∀ χ∈F, ∀ i∈S χ,
        ‖(η : ℂ)‖≤1*min η (1/T)*Real.log X := by
      intro χ hχ i hi
      rw [Complex.norm_real, Real.norm_of_nonneg hη.le, min_eq_left hlow, one_mul]
      exact le_mul_of_one_le_right hη.le hL
    have hm := hMean Q hQ X T η 1 hXX hT hη (by norm_num) hscale hlog F hF
      S hS (fun _ _ => (η : ℂ)) ha
    have he : (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
      ∑ χ∈F, ∫ y in X..4*X, ‖∑ i∈S χ,
        (η : ℂ)*(y : ℂ)^((V1 χ).zeros i)‖^2 := by
      apply sum_le_sum
      intro χ hχ
      rw [Vp0 _ _ X η hη.le]
      exact V1dq _ _ (by
        intro i hi
        exact ((V1 χ).in_strip i).1) X h hXp hh.le hhX
    apply he.trans (hm.trans ?_)
    norm_num only [one_pow, mul_one]
    have hp : 0≤C*η^2*X^3/(Real.log X)^B := by positivity
    calc
      _ ≤ 16*(C*η^2*X^3/(Real.log X)^B) := by linarith only [hp]
      _ = _ := by ring
  · have hhigh : 1/T≤η := le_of_not_ge hlow
    have ha : ∀ χ∈F, ∀ i∈S χ,
        ‖(1 : ℂ)/((V1 χ).zeros i)‖≤2*min η (1/T)*Real.log X := by
      intro χ hχ i hi
      have hhgt := (mem_filter.mp (hsub χ hχ hi)).2.2.2
      have hc := Vhl _ T hTp hhgt
      rw [min_eq_right hhigh]
      apply hc.trans
      have heq : 2/T=2*(1/T) := by ring
      rw [heq]
      exact le_mul_of_one_le_right (by positivity) hL
    have hm := hMean Q hQ X T η 2 hXX hT hη (by norm_num) hscale hlog F hF
      S hS
      (fun χ i => (1 : ℂ)/((V1 χ).zeros i)) ha
    have he : (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
      4*(∑ χ∈F, ∫ y in X..4*X, ‖∑ i∈S χ,
        (1/((V1 χ).zeros i))*(y : ℂ)^((V1 χ).zeros i)‖^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro χ hχ
      exact V1p0 _ _ X h hXp hh.le hhX
    apply he.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ)≤4)).trans_eq ?_)
    ring
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e
open V1l (V2j)
namespace V93
theorem Full_V1ep (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ X h : ℝ,
      X₀≤X → 0<h → h≤X →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*2)≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
      (∀ χ∈F, S χ⊆((V1 χ).V14 2).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+4) X)) →
      (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hMean⟩ :=
    Vda.Full_Vjq B
  refine ⟨4*C, by positivity, max X₀ (Real.exp 1), ?_⟩
  intro Q hQ X h hX₀ hh hhX hscale hlog F hF S hS
  have hXX : X₀≤X := (le_max_left _ _).trans hX₀
  have hXe : Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp : 0<X := (Real.exp_pos 1).trans_le hXe
  have hL : 1≤Real.log X := by
    have hl := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hl
  let η : ℝ := h/X
  have hη : 0<η := div_pos hh hXp
  have hη1 : η≤1 := (div_le_one hXp).2 hhX
  have hmin : η≤2*min η (1/2) := by
    by_cases he : η≤1/2
    · rw [min_eq_left he]
      linarith
    · rw [min_eq_right (le_of_not_ge he)]
      linarith
  have ha : ∀ χ∈F, ∀ i∈S χ,
      ‖(η : ℂ)‖≤2*min η (1/2)*Real.log X := by
    intro χ hχ i hi
    rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact hmin.trans (le_mul_of_one_le_right (by positivity) hL)
  have hm := hMean Q hQ X 2 η 2 hXX (by norm_num) hη (by norm_num)
    hscale hlog F hF S hS (fun _ _ => (η : ℂ)) ha
  have he : (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
      Ve y h ((V1 χ).zeros i)‖^2) ≤
    ∑ χ∈F, ∫ y in X..4*X, ‖∑ i∈S χ,
      (η : ℂ)*(y : ℂ)^((V1 χ).zeros i)‖^2 := by
    apply sum_le_sum
    intro χ hχ
    rw [Vp0 _ _ X η hη.le]
    exact V1dq _ _ (by
      intro i hi
      exact ((V1 χ).in_strip i).1) X h hXp hh.le hhX
  apply he.trans (hm.trans_eq ?_)
  dsimp only [η]
  field_simp
  norm_num
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e V6b
open Vg2 (Vy2)
open V1l (V2j)
namespace V93
theorem Full_V16g (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ (K : ℕ) (X h : ℝ),
      X₀≤X → 0<h → h≤X →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*(2 : ℝ)^(K+1))≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
      (∀ χ∈F, S χ⊆((V1 χ).V14 ((2 : ℝ)^(K+1))).filter
        (fun i => 0≤((V1 χ).zeros i).re ∧
          ((V1 χ).zeros i).re≤1-V2j (B+6) X)) →
      (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨Cl,hCl,Xl,hlow⟩ := Full_V1ep (B+2)
  obtain ⟨Cd,hCd,Xd,hdyad⟩ := Full_Vz7 (B+2)
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Cl+Cd)*(2/Real.log 2)^2,by positivity,
    max (max Xl Xd) (Real.exp 1),?_⟩
  intro Q hQ K X h hX₀ hh hhX hscale hlog F hF S hS
  have hXl : Xl≤X := (le_max_left _ _).trans ((le_max_left _ _).trans hX₀)
  have hXd : Xd≤X := (le_max_right _ _).trans ((le_max_left _ _).trans hX₀)
  have hXe : Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp : 0<X := (Real.exp_pos 1).trans_le hXe
  have hL : 1≤Real.log X := by
    have hl := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hl
  have hLp : 0<Real.log X := by linarith
  have hQR : (1 : ℝ)≤Q := by exact_mod_cast hQ
  have hQp : (0 : ℝ)<Q := by linarith
  let ρ (χ : PrimitiveComplexCharacter) := (V1 χ).zeros
  let P (k : ℕ) (χ : PrimitiveComplexCharacter) :=
    Vpt (S χ) (fun i => (ρ χ i).im) k
  have hlogk (k : ℕ) (hk : k∈range (K+1)) :
      Real.log ((Q : ℝ)*(2 : ℝ)^(k+1))≤2*Real.log X := by
    apply le_trans _ hlog
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left _ hQp.le
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hPk (k : ℕ) (χ : PrimitiveComplexCharacter) (hχ : χ∈F)
      (i : ℕ) (hi : i∈P k χ) :
      i∈S χ ∧ |(ρ χ i).im|≤(2 : ℝ)^(k+1) ∧
      (k=0 ∨ (2 : ℝ)^k < |(ρ χ i).im|) := by
    exact mem_filter.mp hi
  have hband (χ : PrimitiveComplexCharacter) (hχ : χ∈F)
      (i : ℕ) (hi : i∈S χ) :
      0≤(ρ χ i).re ∧ (ρ χ i).re≤1-V2j ((B+2)+4) X := by
    simpa only [Nat.add_assoc] using (mem_filter.mp (hS χ hχ hi)).2
  have hm (k : ℕ) (hk : k∈range (K+1)) :
      (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈P k χ,
        Ve y h (ρ χ i)‖^2) ≤ (Cl+Cd)*h^2*X/(Real.log X)^(B+2) := by
    by_cases hk0 : k=0
    · subst k
      have hs : ∀ χ∈F, P 0 χ⊆((V1 χ).V14 2).filter
          (fun i => 0≤((V1 χ).zeros i).re ∧
            ((V1 χ).zeros i).re≤1-V2j ((B+2)+4) X) := by
        intro χ hχ i hi
        obtain ⟨hiS,hiT,hiL⟩ := hPk 0 χ hχ i hi
        apply mem_filter.mpr
        refine ⟨?_,hband χ hχ i hiS⟩
        exact ((V1 χ).V2r 2 i).mpr (by simpa using hiT)
      have hb := hlow Q hQ X h hXl hh hhX hscale (by simpa using hlogk 0 hk) F hF (P 0) hs
      apply hb.trans
      gcongr
      linarith
    · have hs : ∀ χ∈F, P k χ⊆Vg2.Full_Vy2 (B+2) X ((2 : ℝ)^(k+1)) χ := by
        intro χ hχ i hi
        obtain ⟨hiS,hiT,hiL⟩ := hPk k χ hχ i hi
        apply mem_filter.mpr
        refine ⟨((V1 χ).V2r _ i).mpr hiT,
          (hband χ hχ i hiS).1,(hband χ hχ i hiS).2,?_⟩
        have hl := hiL.resolve_left hk0
        rw [pow_succ]
        linarith
      have hT : (2 : ℝ)≤(2 : ℝ)^(k+1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2)
          (show 1≤k+1 by omega)
      have hb := hdyad Q hQ X h ((2 : ℝ)^(k+1)) hXd hT hh hhX hscale
        (hlogk k hk) F hF (P k) hs
      apply hb.trans
      gcongr
      linarith
  have hid (χ : PrimitiveComplexCharacter) (hχ : χ∈F) (y : ℝ) :
      (∑ i∈S χ, Ve y h (ρ χ i)) =
        ∑ k∈range (K+1), ∑ i∈P k χ, Ve y h (ρ χ i) := by
    apply V9u
    intro i hi
    exact ((V1 χ).V2r _ i).mp
      (mem_filter.mp (hS χ hχ hi)).1
  have hi (χ : PrimitiveComplexCharacter) (k : ℕ) :
      IntervalIntegrable (fun y => ‖∑ i∈P k χ, Ve y h (ρ χ i)‖^2)
        volume X (2*X) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      ((V6e (P k χ) (ρ χ) X h hXp hh.le hhX).norm.pow 2)
  have hen (χ : PrimitiveComplexCharacter) (hχ : χ∈F) :
      (∫ y in X..2*X, ‖∑ i∈S χ, Ve y h (ρ χ i)‖^2) ≤
        ((K+1 : ℕ) : ℝ)*(∑ k∈range (K+1), ∫ y in X..2*X,
          ‖∑ i∈P k χ, Ve y h (ρ χ i)‖^2) := by
    have hg := V1dr (range (K+1))
      (fun k y => ∑ i∈P k χ, Ve y h (ρ χ i)) X hXp.le
      (fun k _ => hi χ k)
    simpa only [← hid χ hχ,card_range] using hg
  have hcount := Vhn Q K hQ X hlog
  calc
    _ ≤ ∑ χ∈F, ((K+1 : ℕ) : ℝ)*(∑ k∈range (K+1), ∫ y in X..2*X,
          ‖∑ i∈P k χ, Ve y h (ρ χ i)‖^2) := sum_le_sum hen
    _ = ((K+1 : ℕ) : ℝ)*(∑ k∈range (K+1), ∑ χ∈F, ∫ y in X..2*X,
          ‖∑ i∈P k χ, Ve y h (ρ χ i)‖^2) := by
      rw [← mul_sum,sum_comm]
    _ ≤ ((K+1 : ℕ) : ℝ)*(∑ k∈range (K+1), (Cl+Cd)*h^2*X/(Real.log X)^(B+2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hm) (by positivity)
    _ = ((K+1 : ℕ) : ℝ)^2*((Cl+Cd)*h^2*X/(Real.log X)^(B+2)) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ ((2/Real.log 2)*Real.log X)^2*((Cl+Cd)*h^2*X/(Real.log X)^(B+2)) := by
      gcongr
      simpa only [Nat.cast_add,Nat.cast_one] using hcount
    _ = ((Cl+Cd)*(2/Real.log 2)^2)*h^2*X/(Real.log X)^B := by
      rw [pow_add]
      field_simp
      <;> ring
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e V6b V9h
open V1l (V2j)
namespace V93
theorem Full_Vp9 (B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ), 1≤Q → ∀ (K : ℕ) (X h : ℝ),
      X₀≤X → 0<h → h≤X →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*(2 : ℝ)^(K+1))≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F, χ.modulus≤Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
      (∀ χ∈F, S χ⊆(V1 χ).V14 ((2 : ℝ)^(K+1))) →
      (∀ χ∈F, ∀ i∈S χ,
        ((V1 χ).zeros i).re≤1-V2j (B+6) X) →
      (∑ χ∈F, ∫ y in X..2*X, ‖∑ i∈S χ,
        Ve y h ((V1 χ).zeros i)‖^2) ≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hc⟩ := Full_V16g B
  refine ⟨C,hC,X₀,?_⟩
  intro Q hQ K X h hX hh hhX hs hl F hF S hS hcut
  exact hc Q hQ K X h hX hh hhX hs hl F hF S (fun χ hχ i hi =>
    Finset.mem_filter.mpr ⟨hS χ hχ hi,((V1 χ).in_strip i).1.le,hcut χ hχ i hi⟩)
end V93
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e V93
namespace Vbg
end Vbg
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open OAI.Ostmann V1e V93
namespace Vbg
end Vbg
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vno
open V1l Vid Vda
namespace Vqu
theorem Full_V1c8 (X T A:ℝ) (hX:0<X) (hT:2≤T)
    (S:Finset V1o) (ht:∀c∈S,|c.val.1.im|≤T)
    (hr:∀c∈S,0≤c.val.1.re) (a:V1o→ℂ) (ha:∀c∈S,‖a c‖≤A) :
    (∫y in X..4*X,‖∑c∈S,a c*(y:ℂ)^c.val.1‖^2)≤
      (67600/Real.log (14/13))*A^2*X^3*(Real.log T)^2*
        ∑c∈S,X^(2*c.val.1.re-2) := by
  have hsub:S⊆V3b T := fun c hc=>(V5l T c).mpr (ht c hc)
  have hb:=V1r0 S a (fun c=>c.val.1) X
    ((520/Real.log (14/13))*(Real.log T)^2) A hX (by positivity)
    (fun c hc=>(by linarith [hr c hc])) (fun c hc=>c.property.1.2.1.le) ha
    (fun c hc=>ThinRows.principal_row T hT S hsub _ (ht c hc))
  exact hb.trans_eq (by ring)
end Vqu
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vno
open V1l Vid Vda
namespace Vqu
theorem Full_Vvi (B:ℕ) :
    ∃C:ℝ,0<C ∧ ∃X₀:ℝ,
      ∀X T η K:ℝ,X₀≤X → 2≤T → 0<η → 0≤K →
      1/η≤X^(5/9:ℝ) → Real.log T≤2*Real.log X →
      ∀S:Finset V1o,
      (∀c∈S,|c.val.1.im|≤T) →
      (∀c∈S,0≤c.val.1.re ∧ c.val.1.re≤1-V2j (B+4) X) →
      ∀a:V1o→ℂ,(∀c∈S,‖a c‖≤K*min η (1/T)*Real.log X) →
      (∫y in X..4*X,‖∑c∈S,a c*(y:ℂ)^c.val.1‖^2)≤
        C*K^2*η^2*X^3/(Real.log X)^B := by
  obtain ⟨C₀,hC₀,X₀,hDensity⟩:=ThinWeights.full_principal_log_weight (B+4)
  let D:ℝ:=67600/Real.log (14/13)
  have hD:0<D := by dsimp [D]; positivity
  refine ⟨4*D*C₀,by positivity,max X₀ (Real.exp 1),?_⟩
  intro X T η K hX₀ hT hη hK hscale hlog S ht hr a ha
  have hXX:X₀≤X := (le_max_left _ _).trans hX₀
  have hXe:Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp:0<X := (Real.exp_pos 1).trans_le hXe
  have hL1:1≤Real.log X := by
    have hh:=Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hh
  have hL:0<Real.log X := by linarith
  have hTp:0<T := by linarith
  have hTL:0≤Real.log T := Real.log_nonneg (by linarith)
  have hw:=hDensity X T η hXX hT hη hscale hlog S ht hr
  have he:=Full_V1c8 X T (K*min η (1/T)*Real.log X) hXp hT
    S ht (fun c hc=>(hr c hc).1) a ha
  change _≤D*(K*min η (1/T)*Real.log X)^2*X^3*(Real.log T)^2*_ at he
  apply he.trans
  calc
    _ ≤ D*(K*min η (1/T)*Real.log X)^2*X^3*(Real.log T)^2*
        (C₀*(max 1 (η*T))^2/(Real.log X)^(B+4)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ D*(K*min η (1/T)*Real.log X)^2*X^3*(2*Real.log X)^2*
        (C₀*(max 1 (η*T))^2/(Real.log X)^(B+4)) := by gcongr
    _ = (D*C₀*X^3)*
        ((K*min η (1/T)*Real.log X)^2*(2*Real.log X)^2*(max 1 (η*T))^2/(Real.log X)^(B+4)) := by ring
    _ = (D*C₀*X^3)*(4*K^2*η^2/(Real.log X)^B) := by
      rw [Vjp B K (Real.log X) η T hL hTp]
    _ = _ := by ring
end Vqu
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vqu V1e
open V1l (V2j)
namespace Vzb
theorem Full_V1f2 (B:ℕ) :
    ∃C:ℝ,0<C ∧ ∃X₀:ℝ,
      ∀X h T:ℝ,X₀≤X → 2≤T → 0<h → h≤X →
      1/(h/X)≤X^(5/9:ℝ) → Real.log T≤2*Real.log X →
      ∀S:Finset V1o,
      (∀c∈S,|c.val.1.im|≤T) →
      (∀c∈S,0≤c.val.1.re ∧ c.val.1.re≤1-V2j (B+4) X) →
      (T=2 ∨ ∀c∈S,T/2≤|c.val.1.im|) →
      (∫y in X..2*X,‖∑c∈S,Ve y h c.val.1‖^2)≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hMean⟩:=Vqu.Full_Vvi B
  refine ⟨16*C,by positivity,max X₀ (Real.exp 1),?_⟩
  intro X h T hX₀ hT hh hhX hscale hlog S ht hr hheight
  have hXX:X₀≤X := (le_max_left _ _).trans hX₀
  have hXe:Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp:0<X := (Real.exp_pos 1).trans_le hXe
  have hL:1≤Real.log X := by
    have hl:=Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hl
  have hTp:0<T := by linarith
  let η:=h/X
  have hη:0<η := div_pos hh hXp
  have hη1:η≤1 := (div_le_one hXp).mpr hhX
  have htarget:(16*C)*h^2*X/(Real.log X)^B=(16*C)*η^2*X^3/(Real.log X)^B := by
    dsimp [η]; field_simp
  rw [htarget]
  have hlowenergy :
      (∫y in X..2*X,‖∑c∈S,Ve y h c.val.1‖^2)≤
        (∫y in X..4*X,‖∑c∈S,(η:ℂ)*(y:ℂ)^c.val.1‖^2) := by
    rw [Vp0 _ _ X η hη.le]
    exact V1dq S (fun c=>c.val.1)
      (fun c _=>c.property.1.1) X h hXp hh.le hhX
  by_cases hsmall:η≤1/T
  · have ha:∀c∈S,‖(η:ℂ)‖≤1*min η (1/T)*Real.log X := by
      intro c hc
      rw [Complex.norm_real,Real.norm_of_nonneg hη.le,min_eq_left hsmall,one_mul]
      exact le_mul_of_one_le_right hη.le hL
    have hm:=hMean X T η 1 hXX hT hη (by norm_num) hscale hlog S ht hr (fun _=>(η:ℂ)) ha
    apply hlowenergy.trans (hm.trans ?_)
    norm_num only [one_pow,mul_one]
    have hp:0≤C*η^2*X^3/(Real.log X)^B := by positivity
    calc
      _ ≤ 16*(C*η^2*X^3/(Real.log X)^B) := by linarith only [hp]
      _ = _ := by ring
  · have hhigh:1/T≤η := le_of_not_ge hsmall
    rcases hheight with hbottom | hheight
    · have ha:∀c∈S,‖(η:ℂ)‖≤2*min η (1/T)*Real.log X := by
        intro c hc
        rw [Complex.norm_real,Real.norm_of_nonneg hη.le,min_eq_right hhigh,hbottom]
        norm_num
        exact hη1.trans hL
      have hm:=hMean X T η 2 hXX hT hη (by norm_num) hscale hlog S ht hr (fun _=>(η:ℂ)) ha
      apply hlowenergy.trans (hm.trans ?_)
      have hp:0≤C*η^2*X^3/(Real.log X)^B := by positivity
      calc
        _ = 4*(C*η^2*X^3/(Real.log X)^B) := by ring
        _ ≤ 16*(C*η^2*X^3/(Real.log X)^B) := by linarith only [hp]
        _ = _ := by ring
    · have ha:∀c∈S,‖(1:ℂ)/c.val.1‖≤2*min η (1/T)*Real.log X := by
        intro c hc
        have hinv:=Vhl c.val.1 T hTp (hheight c hc)
        rw [min_eq_right hhigh]
        apply hinv.trans
        have heq:2/T=2*(1/T) := by ring
        rw [heq]
        exact le_mul_of_one_le_right (by positivity) hL
      have hm:=hMean X T η 2 hXX hT hη (by norm_num) hscale hlog S ht hr
        (fun c=>(1:ℂ)/c.val.1) ha
      apply (V1p0 S (fun c=>c.val.1) X h hXp hh.le hhX).trans
      exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
end Vzb
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vzb V1e
open V6b V1l
namespace Vpd
theorem Full_Vx2 (B:ℕ) :
    ∃C:ℝ,0<C ∧ ∃X₀:ℝ,
      ∀(K:ℕ)(X h:ℝ),X₀≤X → 0<h → h≤X →
      1/(h/X)≤X^(5/9:ℝ) →
      Real.log ((2:ℝ)^(K+1))≤2*Real.log X →
      ∀S:Finset V1o,
      (∀c∈S,|c.val.1.im|≤(2:ℝ)^(K+1)) →
      (∀c∈S,0≤c.val.1.re ∧ c.val.1.re≤1-V2j (B+6) X) →
      (∫y in X..2*X,‖∑c∈S,Ve y h c.val.1‖^2)≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hpacket⟩:=Vzb.Full_V1f2 (B+2)
  have hl2:0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*(2/Real.log 2)^2,by positivity,max X₀ (Real.exp 1),?_⟩
  intro K X h hX₀ hh hhX hscale hlog S ht hr
  have hXX:X₀≤X := (le_max_left _ _).trans hX₀
  have hXe:Real.exp 1≤X := (le_max_right _ _).trans hX₀
  have hXp:0<X := (Real.exp_pos 1).trans_le hXe
  have hL:1≤Real.log X := by
    have hl:=Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using hl
  have hLp:0<Real.log X := by linarith
  let P:ℕ→Finset V1o := fun k=>Vpt S (fun c=>c.val.1.im) k
  have hlogk (k:ℕ) (hk:k∈range (K+1)) :
      Real.log ((2:ℝ)^(k+1))≤2*Real.log X := by
    apply le_trans _ hlog
    apply Real.log_le_log (by positivity)
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hPk (k:ℕ) (c:V1o) (hc:c∈P k) :
      c∈S ∧ |c.val.1.im|≤(2:ℝ)^(k+1) ∧
        (k=0 ∨ (2:ℝ)^k< |c.val.1.im|) := mem_filter.mp hc
  have hm (k:ℕ) (hk:k∈range (K+1)) :
      (∫y in X..2*X,‖∑c∈P k,Ve y h c.val.1‖^2)≤
        C*h^2*X/(Real.log X)^(B+2) := by
    have hT:(2:ℝ)≤(2:ℝ)^(k+1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤k+1 by omega)
    apply hpacket X h ((2:ℝ)^(k+1)) hXX hT hh hhX hscale (hlogk k hk) (P k)
      (fun c hc=>(hPk k c hc).2.1)
      (fun c hc=>by simpa only [Nat.add_assoc] using hr c (hPk k c hc).1)
    by_cases hk0:k=0
    · left; simp [hk0]
    · right
      intro c hc
      have hl: (2:ℝ)^k< |c.val.1.im| := (hPk k c hc).2.2.resolve_left hk0
      rw [pow_succ]
      linarith
  have hid (y:ℝ) : (∑c∈S,Ve y h c.val.1)=
      ∑k∈range (K+1),∑c∈P k,Ve y h c.val.1 :=
    V9u S (fun c=>c.val.1.im)
      (fun c=>Ve y h c.val.1) K ht
  have hi (k:ℕ) : IntervalIntegrable
      (fun y=>‖∑c∈P k,Ve y h c.val.1‖^2) volume X (2*X) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      ((V6e (P k) (fun c=>c.val.1) X h hXp hh.le hhX).norm.pow 2)
  have hen :
      (∫y in X..2*X,‖∑c∈S,Ve y h c.val.1‖^2)≤
      ((K+1:ℕ):ℝ)*(∑k∈range (K+1),∫y in X..2*X,‖∑c∈P k,Ve y h c.val.1‖^2) := by
    have hg:=V1dr (range (K+1))
      (fun k y=>∑c∈P k,Ve y h c.val.1) X hXp.le (fun k _=>hi k)
    simpa only [←hid,card_range] using hg
  have hcount := Vhn 1 K le_rfl X (by simpa using hlog)
  calc
    _ ≤ ((K+1:ℕ):ℝ)*(∑k∈range (K+1),∫y in X..2*X,‖∑c∈P k,Ve y h c.val.1‖^2) := hen
    _ ≤ ((K+1:ℕ):ℝ)*(∑_k∈range (K+1),C*h^2*X/(Real.log X)^(B+2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hm) (by positivity)
    _ = ((K+1:ℕ):ℝ)^2*(C*h^2*X/(Real.log X)^(B+2)) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ ((2/Real.log 2)*Real.log X)^2*(C*h^2*X/(Real.log X)^(B+2)) := by
      gcongr
      simpa only [Nat.cast_add,Nat.cast_one] using hcount
    _ = _ := by
      rw [pow_add]
      field_simp
      <;> ring
end Vpd
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vpf
open V1l V1e Vt7
namespace Vqx
theorem Full_V16f (B : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ X₀ : ℝ,
      ∀ (K : ℕ) (X h : ℝ),X₀≤X → 0<h → h≤X →
      1/(h/X)≤X^(5/9 : ℝ) → Real.log ((2 : ℝ)^(K+1))≤2*Real.log X →
      ∀ S : Finset V1o,
      (∀ c∈S,|c.val.1.im|≤(2 : ℝ)^(K+1)) →
      (∫ y in X..2*X,‖∑ c∈S,Ve y h c.val.1‖^2)≤
        C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,Xm,hm⟩ := Vpd.Full_Vx2 B
  obtain ⟨Xz,hz⟩ := Vwg (B+6)
  refine ⟨C,hC,max (max Xm Xz) 2,?_⟩
  intro K X h hX hh hhX hscale hlog S hS
  have hXm : Xm≤X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXz : Xz≤X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2≤X := (le_max_right _ _).trans hX
  have hXp : 0<X := by linarith
  have hheight : (2 : ℝ)^(K+1)≤X^2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    simpa only [Real.log_pow,Nat.cast_ofNat] using hlog
  exact hm K X h hXm hh hhX hscale hlog S hS
    (fun c hc => ⟨c.property.1.1.le,hz X hXz c ((hS c hc).trans hheight)⟩)
end Vqx
end
end

section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Interval Classical
open Vx Vpf
open V1l V1e Vt7
namespace Vqx
theorem Full_Vt4 (B : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ X₀ : ℝ,
      ∀ (K : ℕ) (X h : ℝ),X₀≤X → 0<h → h≤X →
      1/(h/X)≤X^(5/9 : ℝ) → Real.log ((2 : ℝ)^(K+1))≤2*Real.log X →
      (∫ y in X..2*X,‖∑ c∈V3b ((2 : ℝ)^(K+1)),
        Ve y h c.val.1‖^2)≤C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,X₀,hm⟩ := Full_V16f B
  refine ⟨C,hC,X₀,?_⟩
  intro K X h hX hh hhX hscale hlog
  exact hm K X h hX hh hhX hscale hlog _
    (fun c hc => (V5l _ c).mp hc)
end Vqx
end
end

end

-- ThinWindowAP
section

namespace ThinBoundary
open Filter Finset
open scoped Topology BigOperators Classical

end ThinBoundary

end

-- Finish
section

namespace ThinFinish
open Finset ThinBoundary ThinWindowModel ThinWindowMinor
open scoped BigOperators Classical

end ThinFinish

end

-- NearArc
section

open Finset Filter Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped BigOperators Topology
namespace ThinWindowModel

end ThinWindowModel

end

-- RamanujanSize
section

open Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped ComplexConjugate BigOperators
namespace ThinRamanujan

theorem ram_one_norm_le (q : ℕ) : ‖ram q 1‖ ≤ 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hn (j : ℕ) : ¬ p^(j+1) ∣ 1 := by
        intro hd
        have h := Nat.le_of_dvd (by decide : 0<1) hd
        exact (not_le_of_gt (Nat.one_lt_pow (by omega) hp.one_lt)) h
      rw [ram_primePower p k 1 hp, ite_eq_right (hn k)]
      cases k with
      | zero => norm_num
      | succ k => simp only [ite_eq_right (hn k),sub_self,norm_zero]; norm_num
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, norm_mul]
    simpa using mul_le_mul iq ir (norm_nonneg _) (show (0:ℝ)≤1 by norm_num)

private theorem totient_square_aux (q : ℕ) : q ≤ 2 * q.totient^2 ∧ (¬2∣q → q ≤ q.totient^2) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ p j, mul_pow]
      have pos := pow_pos hp.pos j
      by_cases he : p=2
      · subst p
        constructor
        · simp only [Nat.reduceSub,one_pow,mul_one]; nlinarith only [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt pos),sq_nonneg (((2:ℕ)^j)-1), Nat.mul_le_mul_left (2^j) pos]
        · intro h; exact (h (dvd_mul_left ..)).elim
      · have h3 : 3 ≤ p := by have := hp.two_le; omega
        have hloc : p ≤ (p-1)^2 := by
          have h2 : 2 ≤ p-1 := by omega
          nlinarith only [Nat.mul_le_mul_left (p-1) h2, show p ≤ 2*(p-1) by omega]
        have hmain : p^j*p ≤ (p^j)^2*(p-1)^2 := by
          apply Nat.mul_le_mul _ hloc
          nlinarith only [Nat.mul_le_mul_left (p^j) pos]
        exact ⟨by omega,fun _=>hmain⟩
  | coprime q r hq hr hqr iq ir =>
    rw [Nat.totient_mul hqr,mul_pow]
    constructor
    · by_cases hd : 2∣q
      · have hnd : ¬2∣r := by
          intro hr2
          have h := Nat.dvd_gcd hd hr2
          rw [hqr.gcd_eq_one] at h
          omega
        simpa [Nat.mul_assoc] using Nat.mul_le_mul iq.1 (ir.2 hnd)
      · calc
          q*r ≤ q.totient^2*(2*r.totient^2) := Nat.mul_le_mul (iq.2 hd) ir.1
          _ = _ := by ring
    · intro h
      exact Nat.mul_le_mul (iq.2 fun hd => h (dvd_mul_of_dvd_left hd _))
        (ir.2 fun hd => h (dvd_mul_of_dvd_right hd _))

theorem sqrt_le_twice_totient (q : ℕ) : Real.sqrt (q:ℝ) ≤ 2*q.totient := by
  have h : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast (totient_square_aux q).1
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [h,sq_nonneg (q.totient:ℝ)]⟩

theorem unitMean_sqrt (q a : ℕ) (hq : 0 < q) (hc : a.Coprime q) : ‖unitMean q a‖ ≤ 2/Real.sqrt (q:ℝ) := by
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hroot := Real.sqrt_pos.mpr (by exact_mod_cast hq : 0<(q:ℝ))
  rw [unitMean_eq_ram hc,norm_div,Complex.norm_natCast]
  apply (div_le_div_iff₀ ht hroot).mpr
  calc
    _ ≤ 1*Real.sqrt (q:ℝ) := mul_le_mul_of_nonneg_right (ram_one_norm_le q) hroot.le
    _ ≤ _ := by simpa only [one_mul] using sqrt_le_twice_totient q

end ThinRamanujan

end

-- KernelSeparation
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace ThinKernel

end ThinKernel

end

-- UniformNumbers
section

open Filter Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open scoped Topology BigOperators
namespace ThinUniform

end ThinUniform

end

-- UniformApprox
section

open Filter Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc ThinWindowModel ThinWindowMinor
open scoped Topology BigOperators
namespace ThinUniform
noncomputable section

end
end ThinUniform

end

-- FinalThin
section

open Filter Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology

end

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.LowSkirtFromShortProgressions at base revision f40eb701. -/

section

/-!
# A common short-window criterion for the full low-modulus skirt

The full range q ≤ log₂(n+2)² and the cube-root outer radius both vary with n.
Theorem 1.2 of D. Koukoulopoulos, Primes in short arithmetic progressions, enters only through the explicit real-integral hypothesis below, with A=18 and epsilon=1/16. Discretization, dyadic summation, all moduli and endpoints, the common short window, and the transfer to the full frozen target are proved here.
The displayed implication takes the short-interval prime distribution estimate as its explicit hypothesis.

The circle-method model, arc geometry and Gallagher estimates below adapt unconditional components
from LogTruSoul, goldbach-proofs PR 2829, cfde193e18afc4e0ffac53868d514142e908cd36,
and its Apache-2.0 source PR 2486, f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f.
The moving-window variance criterion and its specialization to the full skirt are new here.
-/

section GoldbachDeepFourthPrimeDenominator

namespace GoldbachFourthMoment
open Finset

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- Finite character calculation adapted from DFQDZZ, goldbach-proofs PR 316.

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

noncomputable def primeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (primeWeight k : ℂ) * phase ((k : ℝ) * t)

end GoldbachFourthMoment

end GoldbachDeepFourthPrimeDenominator

section GoldbachDeepFourthPrimeCount

open Filter Finset
open scoped BigOperators

namespace GoldbachFourthMoment

end GoldbachFourthMoment

end GoldbachDeepFourthPrimeCount

section GoldbachWideArcSeparation

open Filter
open scoped Topology

namespace GoldbachWideArcs

end GoldbachWideArcs

end GoldbachWideArcSeparation

section GoldbachDeepFourthGeometry

open Filter
open scoped Topology

open Set

namespace GoldbachFourthGeometry

noncomputable def wide (n R H : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤R ∧ a≤q ∧ Nat.Coprime a q ∧
    |t - (a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)}

end GoldbachFourthGeometry

end GoldbachDeepFourthGeometry

section GoldbachDiscreteWindowEstimate

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace GoldbachWindow

open GoldbachFourthMoment (phase phase_add)

/-- The finite Fourier series with coefficient list indexed by `range N`. -/
noncomputable def poly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range N, b j * phase ((j : ℝ) * t)

private theorem phase_cont : Continuous phase := by unfold phase; fun_prop

private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (poly N b) := by
  unfold poly
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (phase_cont.comp (by fun_prop))

private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

-- The mode integral uses the same orthogonality as Clrs17, Goldbach PR 158.
private theorem mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly N b t‖^2) = ∑ k ∈ range N, ‖b k‖^2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * phase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term phase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖poly N b t‖^2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [poly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, phase_conj]
    simp only [Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t =
      -((k : ℝ) * t) + (j : ℝ) * t by ring, phase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) = (↑(∑ k ∈ range N, ‖b k‖^2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then 1 else 0) := by
      have hm : (∫ t in (0 : ℝ)..1, phase (((j : ℝ) - (k : ℝ)) * t)) =
          if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using mode_integral ((j : ℤ) - (k : ℤ))
      unfold term
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre :
      (∫ t in (0 : ℝ)..1, (cross t).re) = (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

/-- The coefficient at frequency `m` after multiplying by the length-`h` box. -/
noncomputable def moving (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ ((range N) ×ˢ (range h)).filter (fun x => x.1 + x.2 = m), b x.1

theorem moving_eq_sum (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    moving N h b m = ∑ k ∈ (range N).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m), b k := by
  classical
  unfold moving
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨⟨hk, hj⟩, heq⟩ := (Finset.mem_filter.mp hx).imp (fun hp => Finset.mem_product.mp hp) id
    have hj' := mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩
  · intro x hx y hy hxy
    have heqx := (Finset.mem_filter.mp hx).2
    have heqy := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (by omega)
  · intro k hk
    obtain ⟨hk', hlo, hhi⟩ := Finset.mem_filter.mp hk
    refine ⟨(k, m - k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk', mem_range.mpr (by omega)⟩, by omega⟩

theorem poly_moving_mul (N h : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly (N + h) (moving N h b) t = poly N b t * poly h (fun _ => 1) t := by
  unfold poly
  have hmaps (x : ℕ × ℕ) (hx : x ∈ (range N) ×ˢ (range h)) :
      x.1 + x.2 ∈ range (N + h) := by
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
    simp only [Finset.mem_range] at hk hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ m ∈ range (N + h), ∑ x ∈ ((range N) ×ˢ (range h)).filter
        (fun x => x.1 + x.2 = m), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [moving, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      have hsumR : (x.1 : ℝ) + x.2 = m := by exact_mod_cast hsum
      rw [← add_mul, hsumR]
    _ = ∑ x ∈ (range N) ×ˢ (range h), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp only [one_mul, phase_add, mul_assoc]

private theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 600000 in
/-- A finite version of the low-frequency window estimate, using exact Parseval on one period. -/
theorem low_frequency_le (N h : ℕ) (b : ℕ → ℂ) (δ : ℝ)
    (hpos : 0 < h) (hδ : 0 ≤ δ) (hwidth : 6 * (h : ℝ) * δ ≤ 1) :
    (h : ℝ)^2 / 4 * (∫ t in (-δ)..δ, ‖poly N b t‖^2) ≤
      ∑ m ∈ range (N + h), ‖moving N h b m‖^2 := by
  have hδsmall : δ ≤ 1 / 2 := by
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    have hmul := mul_le_mul_of_nonneg_right hh hδ
    nlinarith only [hmul, hwidth]
  have hre : -δ ≤ δ := by linarith
  have hline (t : ℝ) (ht : t ∈ Set.Icc (-δ) δ) :
      (h : ℝ)^2 / 4 * ‖poly N b t‖^2 ≤ ‖poly (N + h) (moving N h b) t‖^2 := by
    have ht' : |t| ≤ δ := abs_le.mpr ht
    have hb := box_lower ((mul_le_mul_of_nonneg_left ht'
      (by positivity : 0 ≤ 6 * (h : ℝ))).trans hwidth)
    rw [poly_moving_mul, norm_mul, mul_pow]
    have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ) / 2) hb 2
    rw [show (h : ℝ)^2 / 4 = ((h : ℝ) / 2)^2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  let F (t : ℝ) := ‖poly (N + h) (moving N h b) t‖^2
  have hF : Continuous F := (poly_cont _ _).norm.pow 2
  have hpolyper : Function.Periodic (poly (N + h) (moving N h b)) 1 := by
    intro t
    unfold poly
    apply Finset.sum_congr rfl
    intro m _
    have hm : phase (m : ℝ) = 1 := by
      simpa only [Int.cast_natCast] using phase_int (m : ℤ)
    rw [mul_add, phase_add, mul_one, hm, mul_one]
  have hper : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    rw [hpolyper t]
  calc
    _ = ∫ t in (-δ)..δ, (h : ℝ)^2 / 4 * ‖poly N b t‖^2 :=
      (intervalIntegral.integral_const_mul _ (fun t : ℝ => ‖poly N b t‖^2)).symm
    _ ≤ ∫ t in (-δ)..δ, F t :=
      intervalIntegral.integral_mono_on hre
        ((continuous_const.mul ((poly_cont _ _).norm.pow 2)).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) hline
    _ ≤ ∫ t in (-(1/2):ℝ)..(-(1/2)+1), F t :=
      intervalIntegral.integral_mono_interval (by linarith) hre (by linarith)
        (Filter.Eventually.of_forall (fun _ => by dsimp [F]; positivity)) (hF.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..1, F t := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (-(1/2)) 0
    _ = _ := parseval _ _

end GoldbachWindow

end GoldbachDiscreteWindowEstimate

section GoldbachMinorArcAbelTail

open scoped BigOperators

theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ : ℝ) (K : ℕ)
    (hθ : 0 < |θ - (round θ : ℝ)|) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (2 * |θ - (round θ : ℝ)|) := by
  let k : ℤ := round θ
  let d : ℝ := θ - (k : ℝ)
  let z : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
  have hpos : 0 < |d| := hθ
  have habs : |d| ≤ 1 / 2 := abs_sub_round θ
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) := by
    have hsplit :
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [d]
      push_cast
      ring
    dsimp only [z]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
  have hsin : 2 * |d| ≤ |Real.sin (Real.pi * d)| := calc
    _ = 2 / Real.pi * |Real.pi * d| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * |d| ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * d) / 2 = Real.pi * d by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hsin]
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod : ‖∑ j ∈ Finset.range K, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ Finset.range K, z ^ j‖ * (4 * |d|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z^j := by
    have he : (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (j : ℂ) * ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    simpa only [z, he] using Complex.exp_nat_mul
      ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) j
  simp_rw [hterm]
  change ‖∑ j ∈ Finset.range K, z ^ j‖ ≤ 1 / (2 * |d|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
  nlinarith only [hscaled]

open MeasureTheory

theorem goldbach_periodic_integral_mul_nat
    (g : ℝ → ℝ) (hg : Function.Periodic g 1)
    (hi : IntervalIntegrable g volume 0 1) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, g ((m : ℝ) * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hperiod := hg.intervalIntegral_add_zsmul_eq (m : ℤ) 0
    (fun a b => hg.intervalIntegrable₀ (by norm_num) hi a b)
  have hscaled : (∫ t in (0 : ℝ)..(m : ℝ), g t) =
      (m : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using hperiod
  rw [intervalIntegral.integral_comp_mul_left g hmR, mul_zero, mul_one, hscaled,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]

open Set

noncomputable def goldbach_round_tail (δ x : ℝ) : ℝ :=
  if δ ≤ |x - (round x : ℝ)| then 1 / |x - (round x : ℝ)| ^ 2 else 0

theorem goldbach_round_tail_periodic (δ : ℝ) : Function.Periodic (goldbach_round_tail δ) 1 := by
  intro x
  simp only [goldbach_round_tail, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

theorem goldbach_round_tail_integral (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    IntervalIntegrable (goldbach_round_tail δ) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, goldbach_round_tail δ x) = 2 / δ - 4 := by
  let g := goldbach_round_tail δ
  let f : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  have hr {x : ℝ} (hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) : round x = 0 :=
    round_eq_zero_iff.2 ⟨hx.1.le, hx.2⟩
  have hpow (x : ℝ) : f x = 1 / |x| ^ 2 := by
    simp [f, zpow_neg, sq_abs, one_div]
  have heL : (Ioo (-(1 / 2 : ℝ)) (-δ)).EqOn g f := by
    intro x hx
    have hxr : x < 1 / 2 := by linarith only [hx.2, hδ]
    have hx0 : x < 0 := by linarith only [hx.2, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_neg hx0]; linarith only [hx.2]
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hx.1,hxr⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heR : (Ioo δ (1 / 2 : ℝ)).EqOn g f := by
    intro x hx
    have hxl : -(1 / 2 : ℝ) < x := by linarith only [hx.1, hδ]
    have hx0 : 0 < x := by linarith only [hx.1, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_pos hx0]; exact hx.1.le
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hxl,hx.2⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heC : (Ioo (-δ) δ).EqOn g (fun _ : ℝ => (0 : ℝ)) := by
    intro x hx
    have hx₁ : -(1 / 2 : ℝ) < x := by linarith only [hd, hx.1]
    have hx₂ : x < (1 / 2 : ℝ) := hx.2.trans_le hd
    have hxd : |x| < δ := abs_lt.2 ⟨hx.1, hx.2⟩
    simp only [g, goldbach_round_tail, hr ⟨hx₁,hx₂⟩, Int.cast_zero, sub_zero,
      ite_eq_right hxd.not_ge]
  have hAway (l r : ℝ) (hab : l ≤ r) (h0 : (0 : ℝ) ∉ Icc l r) (he : (Ioo l r).EqOn g f) :
      IntervalIntegrable g volume l r ∧ (∫ x in l..r, g x) = l⁻¹ - r⁻¹ := by
    have hz : (0 : ℝ) ∉ uIcc l r := by simpa only [uIcc_of_le hab] using h0
    have hIf : IntervalIntegrable f volume l r :=
      intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)
    refine ⟨hIf.congr_uIoo (by simpa only [uIoo_of_le hab] using he.symm), ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hab he]
    change (∫ x in l..r, x ^ (-2 : ℤ)) = _
    rw [integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num
    ring
  obtain ⟨hIL,hVL⟩ := hAway (-(1/2)) (-δ) (by linarith only [hd])
    (by intro hz; have hh := (mem_Icc.mp hz).2; linarith only [hh,hδ]) heL
  obtain ⟨hIR,hVR⟩ := hAway δ (1/2) hd
    (by intro hz; have hh := (mem_Icc.mp hz).1; linarith only [hh,hδ]) heR
  have hcent : -δ ≤ δ := by linarith only [hδ]
  have hIC : IntervalIntegrable g volume (-δ) δ :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (-δ) δ).congr_uIoo
      (by simpa only [uIoo_of_le hcent] using heC.symm)
  have hVC : (∫ x in -δ..δ, g x) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hcent heC]
    exact intervalIntegral.integral_zero
  have hp := goldbach_round_tail_periodic δ
  have hiBase : IntervalIntegrable g volume (-(1/2)) (1/2) := hIL.trans (hIC.trans hIR)
  have hBaseEnd : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  have hInt : IntervalIntegrable g volume 0 1 :=
    hp.intervalIntegrable (by norm_num) (t := -(1/2 : ℝ)) (by simpa only [hBaseEnd] using hiBase) 0 1
  refine ⟨hInt, ?_⟩
  have hperiod := hp.intervalIntegral_add_eq (-(1/2 : ℝ)) 0
  change (∫ x in (0 : ℝ)..1, g x) = _
  rw [show (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-(1/2 : ℝ))..(1/2), g x by
      simpa only [hBaseEnd, zero_add] using hperiod.symm,
      ← intervalIntegral.integral_add_adjacent_intervals hIL (hIC.trans hIR),
      ← intervalIntegral.integral_add_adjacent_intervals hIC hIR,
      hVL, hVC, hVR]
  norm_num [inv_neg, div_eq_mul_inv]
  ring

theorem goldbach_truncated_square_comparison (F : ℝ → ℝ) (hF : Continuous F)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|)
    (hpoint : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      F t ≤ A * (1 / |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)| ^ 2)) :
    (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ A * (2/δ - 4) := by
  let g := goldbach_round_tail δ
  have hi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable 0 1
  have hiind : IntervalIntegrable (s.indicator F) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi).indicator hs
  obtain ⟨hiUnit, hvalue⟩ := goldbach_round_tail_integral δ hδ hd
  have hp := goldbach_round_tail_periodic δ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hiWide : IntervalIntegrable g volume 0 (m : ℝ) :=
    hp.intervalIntegrable₀ one_ne_zero hiUnit 0 (m : ℝ)
  have hiScaled : IntervalIntegrable (fun t => g ((m : ℝ) * t)) volume 0 1 := by
    simpa only [zero_div, div_self hmR] using hiWide.comp_mul_left (c := (m : ℝ))
  have hnonneg (t : ℝ) : 0 ≤ g t := by dsimp [g, goldbach_round_tail]; split <;> positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, A * g ((m : ℝ)*t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hiind (hiScaled.const_mul A)
      intro t ht
      by_cases hb : t ∈ s
      · rw [indicator_of_mem hb]
        dsimp [g]
        rw [goldbach_round_tail, ite_eq_left (hcut t ht hb)]
        exact hpoint t ht hb
      · rw [indicator_of_notMem hb]
        exact mul_nonneg hA (hnonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        goldbach_periodic_integral_mul_nat g hp hiUnit m hm, hvalue]

theorem goldbach_geometric_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.range K,
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 1 / (2 * δ) := by
  let F : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.range K,
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ (1/4 : ℝ) * (2/δ - 4) := by
    apply goldbach_truncated_square_comparison F hF (1/4) (by norm_num) m hm δ hδ hd s hs hcut
    intro t ht hb
    have hpos := hδ.trans_le (hcut t ht hb)
    have hgeo := goldbach_geometric_sum_le_inv_twice_round_distance ((m : ℝ)*t) K hpos
    let d : ℝ := |(m : ℝ)*t - (round ((m : ℝ)*t) : ℝ)|
    have hn : 0 < d := hpos
    calc
      _ ≤ (1 / (2 * d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
      _ = (1/4 : ℝ) * (1 / d^2) := by
        field_simp [hn.ne']
        ring
  change (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ _
  have hEq : (1/4 : ℝ) * (2/δ - 4) = 1/(2*δ) - 1 := by
    field_simp [hδ.ne']
    ring
  rw [hEq] at hI
  linarith only [hI]

end GoldbachMinorArcAbelTail

section FrontierMedcoreModelHelpers

open scoped BigOperators ComplexConjugate

end FrontierMedcoreModelHelpers

section GoldbachGRHWindowParseval

open scoped BigOperators ComplexConjugate
open Finset

namespace GoldbachGRHWindow

noncomputable section

private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖ ^ 2) =
      ∑ r : A, D r * ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

variable {q : ℕ} [NeZero q]

theorem additive_energy (f : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖∑ r : ZMod q, f r * ZMod.stdAddChar (a * r)‖ ^ 2) =
      (q : ℝ) * ∑ r : ZMod q, ‖f r‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply norm_energy_of_columns (fun r a => ZMod.stdAddChar (a * r)) (fun _ => (q : ℝ))
  intro r s
  have hc (z : ZMod q) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [AddChar.map_neg_eq_inv]
    exact (Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply])).symm
  simp only [hc, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  by_cases h : r = s
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    have hne : -r + s ≠ 0 := by
      simpa only [sub_eq_add_neg, add_comm] using (sub_ne_zero.mpr (fun he : s = r => h he.symm) : s - r ≠ 0)
    calc
      _ = ∑ a : ZMod q, ZMod.stdAddChar ((-r + s) * a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
      _ = 0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hne)

/-- The additive coefficient of the unit-uniform residue distribution. -/
noncomputable def additiveModel (q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))) / (q.totient : ℂ)

/-- Write the character of two natural residues without reducing either natural number. -/
theorem stdAddChar_nat_pair (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * k : ℕ)
  push_cast at h
  rw [h]
  congr 1
  push_cast
  ring

/-- Express the unit-model coefficient as the exact reduced numerator sum
    occurring in the major-arc statements. -/
theorem additiveModel_eq_reduced_sum (a : ℕ) :
    additiveModel q (a : ZMod q) =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        Complex.exp (((2 * Real.pi * ((a : ℝ) * (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
          Complex.I)) / (q.totient : ℂ) := by
  unfold additiveModel
  congr 1
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := Finset.mem_filter.mp hr
    let hrunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hrunit.unit, Finset.mem_univ _, by
      rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (Finset.mem_range.mp hrange)]⟩
  · intro u _
    rw [← stdAddChar_nat_pair (q := q) a ((u : ZMod q).val), ZMod.natCast_zmod_val]

/-- Prime-logarithmic weights, represented in the complex field. -/
noncomputable def primeLog (k : ℕ) : ℂ :=
  ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ)

/-- A prime in a nonunit residue must divide the modulus. Its total
    logarithmic mass in any window is at most the logarithm of the modulus. -/
theorem primeLog_nonunit_mass_le (I : Finset ℕ) :
    (∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖primeLog k‖) ≤
      Real.log (q : ℝ) := by
  let J := I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q))
  change (∑ k ∈ J, ‖primeLog k‖) ≤ _
  have hsub : J.filter Nat.Prime ⊆ q.primeFactors := by
    intro k hk
    obtain ⟨hkJ, hp⟩ := Finset.mem_filter.mp hk
    have hnu := (Finset.mem_filter.mp hkJ).2
    have hd : k ∣ q := by
      by_contra hnd
      exact hnu ((ZMod.isUnit_iff_coprime k q).mpr ((hp.coprime_iff_not_dvd).mpr hnd))
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne q⟩
  calc
    _ = ∑ k ∈ J.filter Nat.Prime, Real.log (k : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : Nat.Prime k
      · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hp.pos)
        simp only [primeLog, ite_eq_left hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk)]
      · simp [primeLog, hp]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
      symm
      exact Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ _ := by
      apply Real.log_le_log (Finset.prod_pos fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

end

end GoldbachGRHWindow

end GoldbachGRHWindowParseval

section GoldbachGRHBandBase

/- The arithmetic foundation is adapted from muxkin's goldbach-proofs PR #2458,
   commit 25c1ef60495052eb22212b5560f90bbc6a4a0917 (Apache-2.0).
   Its source notes attributing earlier components are retained below. -/

/- The finite Ramanujan identities, kernel identities, CRT and prime-power computations
used below adapt DFQDZZ's goldbach-proofs PR #316, commit
e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0). Original credits are
retained with the corresponding sections. The multiplicative averaging, sieve estimates,
convolution bounds and the moving-modulus-window argument are derived below. -/

section

/-!
# An explicit lower bound for the Ramanujan-weighted major-arc model

The arithmetic and kernel estimates below are extracted from DFQDZZ's
goldbach-proofs PR #316 (commit e4ab24712555ae8c2c926adf19d368a9fb392c35,
Apache-2.0). The CRT and prime-power computations are credited below.
The estimate applies to every positive even target.
-/

open Finset Filter MeasureTheory

namespace GoldbachExplicitModeledMajor
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

end
end GoldbachExplicitModeledMajor

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachExplicitModeledMajor.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachExplicitModeledMajor.RamanujanCRT
namespace GoldbachExplicitModeledMajor.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachExplicitModeledMajor.RamanujanPower

namespace GoldbachExplicitModeledMajor

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

def coefficient (q n : ℕ) : ℂ := (ram q 1 / (q.totient : ℂ)) ^ 2 * conj (ram q n)

end
end GoldbachExplicitModeledMajor

namespace GoldbachExplicitModeledMajor

open Finset

noncomputable section

end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor
noncomputable section

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction GoldbachExplicitModeledMajor
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def smooth (n k : ℕ) : Prop := ∀ p ∈ k.primeFactors, p∣n
instance smoothDec (n k : ℕ) : Decidable (smooth n k) := by unfold smooth; infer_instance

def g (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k=0 then 0 else if smooth n k then 1 else 0,by simp⟩

def F (n : ℕ) : ArithmeticFunction ℝ := ⟨fun q => (q:ℝ)*(coefficient q n).re,by simp⟩

def invG (n : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (g n)
def h (n : ℕ) : ArithmeticFunction ℝ := invG n * F n

end
end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

end
end BandTail

end

section

/- The finite phase and Ramanujan identities in this section are adapted from
DFQDZZ's Apache-2.0 proof in goldbach-proofs PR #316,
commit e4ab24712555ae8c2c926adf19d368a9fb392c35. -/
namespace GoldbachExplicitModeledMajor
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor MeasureTheory Filter Topology
noncomputable section

end
end BandTail

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor Filter Topology
noncomputable section

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
def w (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |h n d|/(d:ℝ)^(3/4:ℝ),by simp⟩

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
noncomputable section

end
end BandTail

end

section

namespace GoldbachModelMean

open Finset Filter Topology

end GoldbachModelMean

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

end
end BandTail

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

end BandTail

end

section

namespace BandTail
open Finset Filter
noncomputable section

end
end BandTail

end

end
end
end
end
end

end GoldbachGRHBandBase

section GoldbachGRHRamanujanMobius

open scoped BigOperators

namespace GoldbachExplicitModeledMajor

/-- The reduced-residue exponential sum at numerator one is the Möbius value. -/
theorem ram_one_eq_moebius (q : ℕ) :
    ram q 1 = (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hd (a : ℕ) : ¬ p ^ (a + 1) ∣ 1 := by
        intro ha
        exact (Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt).ne' (Nat.dvd_one.mp ha)
      rw [ram_primePower p k 1 hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k), ite_eq_right (hd k)]
      cases k with
      | zero => norm_num
      | succ k => simp [hd k]
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr, Int.cast_mul]

end GoldbachExplicitModeledMajor

namespace GoldbachGRHWindow

end GoldbachGRHWindow

end GoldbachGRHRamanujanMobius

section GoldbachGRHKernel

open MeasureTheory Set Finset
open scoped Interval

namespace GoldbachGRHKernel

open GoldbachFourthMoment (phase phase_add)

noncomputable def kernel (n : ℕ) : ℝ → ℂ :=
  GoldbachWindow.poly (n + 1) fun _ => 1

noncomputable def mass (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (-r)..r, ‖kernel n t‖ ^ 2

theorem kernel_eq_sum (n : ℕ) (t : ℝ) :
    kernel n t = ∑ k ∈ range (n + 1), phase ((k : ℝ) * t) := by
  simp [kernel, GoldbachWindow.poly]

theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (k : ℤ)

theorem kernel_periodic (n : ℕ) : Function.Periodic (kernel n) 1 := by
  intro t
  simp only [kernel_eq_sum, mul_add, mul_one, phase_add, phase_nat, mul_one]

theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  rw [show kernel n = fun t => ∑ k ∈ range (n + 1), phase ((k : ℝ) * t) from
    funext (kernel_eq_sum n)]
  unfold phase
  fun_prop

theorem full_parseval (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖kernel n t‖ ^ 2) = (n : ℝ) + 1 := by
  simpa [kernel] using GoldbachWindow.parseval (n + 1) (fun _ => (1 : ℂ))

theorem mass_loss (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r ≤ 1 / 2) :
    0 ≤ (n : ℝ) + 1 - mass n r ∧
      (n : ℝ) + 1 - mass n r ≤ 1 / (2 * r) := by
  let F : ℝ → ℝ := fun t => ‖kernel n t‖ ^ 2
  have hF : Continuous F := (kernel_continuous n).norm.pow 2
  have hp : Function.Periodic F 1 := by
    intro t
    simp only [F, kernel_periodic n t]
  have hfull : (∫ t in (-r)..(1 - r), F t) = (n : ℝ) + 1 := by
    have h := hp.intervalIntegral_add_eq (-r) 0
    rw [show -r + 1 = 1 - r by ring, zero_add] at h
    exact h.trans (full_parseval n)
  have hsplit :
      mass n r + (∫ t in r..(1 - r), F t) = (n : ℝ) + 1 := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (-r) r) (hF.intervalIntegrable r (1 - r))
    exact h.trans hfull
  have htail : (n : ℝ) + 1 - mass n r = ∫ t in r..(1 - r), F t := by
    linarith only [hsplit]
  have hordered : r ≤ 1 - r := by linarith only [hh]
  have hrepr : (∫ t in (0 : ℝ)..1, (Ioc r (1 - r)).indicator F t) =
      ∫ t in r..(1 - r), F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hordered,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr (Ioc_subset_Ioc hr.le (by linarith only [hr]))]
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioc r (1 - r) →
      r ≤ |(1 : ℝ) * t - (round ((1 : ℝ) * t) : ℝ)| := by
    intro t ht hz
    rw [one_mul]
    by_cases hhalf : t < 1 / 2
    · have hround : round t = 0 :=
        round_eq_zero_iff.mpr ⟨by linarith only [ht.1], hhalf⟩
      simp only [hround, Int.cast_zero, sub_zero, abs_of_nonneg ht.1]
      exact hz.1.le
    · have hround : round t = 1 := round_eq_iff.mpr (by
        change ((1 : ℤ) : ℝ) - 1 / 2 ≤ t ∧ t < ((1 : ℤ) : ℝ) + 1 / 2
        push_cast
        constructor <;> linarith only [hhalf, ht.2])
      simp only [hround, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith only [hz.2]
  have hbound := goldbach_geometric_tail_l2 (n + 1) 1 Nat.one_pos r hr hh
    (Ioc r (1 - r)) measurableSet_Ioc hcut
  simp only [Nat.cast_one, one_mul] at hbound
  have hboundF : (∫ t in (0 : ℝ)..1, (Ioc r (1 - r)).indicator F t) ≤ 1 / (2 * r) := by
    simpa only [F, kernel_eq_sum, phase, mul_assoc] using hbound
  rw [hrepr] at hboundF
  rw [htail]
  exact ⟨intervalIntegral.integral_nonneg_of_forall hordered (fun _ => sq_nonneg _), hboundF⟩

end GoldbachGRHKernel

end GoldbachGRHKernel

section GoldbachGRHArcs

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachGRHArcs

noncomputable abbrev cap := GoldbachFourthGeometry.wide

/-- Indices of reduced fractions in the closed unit interval. The two endpoints are both
present when the denominator is one. -/
def centers (U : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 U) ×ˢ (Finset.range (U+1))).filter
    (fun i => i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1)

noncomputable def radius (n H q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * (n : ℝ))

noncomputable def center (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

noncomputable def arc (n H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ radius n H i.1}

/-- A wide arc clipped to the unit interval, with its narrow interval removed when appropriate. -/
noncomputable def cell (n Q H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (arc n H i \ (if i.1 ≤ Q then arc n Q i else ∅)) ∩ Set.Ioc 0 1

end GoldbachGRHArcs

end GoldbachGRHArcs

section GoldbachGRHCenterSums

open scoped BigOperators

namespace GoldbachGRHArcs

end GoldbachGRHArcs

end GoldbachGRHCenterSums

section GoldbachGRHArcTransport

open MeasureTheory
open Set hiding center
open scoped Interval

namespace GoldbachGRHArcTransport

open GoldbachGRHArcs

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Integral

end GoldbachGRHArcTransport

end GoldbachGRHArcTransport

section GoldbachGRHModelDef

namespace GoldbachGRHModel

/-- The principal model on a single reduced rational arc. -/
noncomputable def model (n : ℕ) (i : ℕ × ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) *
    GoldbachGRHKernel.kernel n (t - GoldbachGRHArcs.center i)

theorem model_continuous (n : ℕ) (i : ℕ × ℕ) : Continuous (model n i) :=
  continuous_const.mul ((GoldbachGRHKernel.kernel_continuous n).comp
    (continuous_id.sub continuous_const))

end GoldbachGRHModel

end GoldbachGRHModelDef

section GoldbachGRHModelAssembly

open Finset MeasureTheory
open scoped ComplexConjugate

namespace GoldbachGRHModelAssembly

open GoldbachGRHArcs (cell centers center radius)
open GoldbachGRHKernel (kernel mass)
open GoldbachFourthMoment (phase phase_add)
open GoldbachGRHModel (model)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)

end GoldbachGRHModelAssembly

end GoldbachGRHModelAssembly

section GoldbachGRHWindowEnergy

open Finset MeasureTheory
open scoped Interval

namespace GoldbachGRHWindowEnergy

open GoldbachWindow

end GoldbachGRHWindowEnergy

end GoldbachGRHWindowEnergy

section GoldbachGRHAnalytic

open Finset
open scoped Interval Classical

namespace GoldbachGRHAnalytic

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachWindow (poly moving)
open GoldbachGRHWindow (additiveModel primeLog)
open GoldbachGRHKernel (kernel)

/-- Fourier coefficients of the deviation from the principal local model. -/
noncomputable def errorCoeff {q : ℕ} [NeZero q] (a : ZMod q) (k : ℕ) : ℂ :=
  primeLog k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a

theorem shifted_error_eq {q : ℕ} [NeZero q] (n a : ℕ) (β : ℝ) :
    poly (n+1) (errorCoeff (a : ZMod q)) β =
      primeSum n ((a : ℝ) / (q:ℝ) + β) -
        additiveModel q (a : ZMod q) * kernel n β := by
  unfold kernel poly errorCoeff primeSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_mul, one_mul, GoldbachGRHWindow.stdAddChar_nat_pair]
  change (primeWeight k : ℂ) * phase ((a:ℝ)*(k:ℝ)/(q:ℝ)) * phase ((k:ℝ)*β) -
    additiveModel q (a : ZMod q) * phase ((k:ℝ)*β) =
      (primeWeight k : ℂ) * phase ((k:ℝ)*((a:ℝ)/(q:ℝ)+β)) -
        additiveModel q (a : ZMod q) * phase ((k:ℝ)*β)
  rw [mul_assoc, ← phase_add]
  congr 3
  ring

end GoldbachGRHAnalytic
end GoldbachGRHAnalytic

section GoldbachGRHBudget

open Filter Finset
open scoped Topology

namespace GoldbachGRHBudget

def narrow (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
noncomputable def width (n : ℕ) : ℕ := 256 * cutoff n * narrow n

end GoldbachGRHBudget
end GoldbachGRHBudget

section GoldbachGRHSignedModel

open Filter
open scoped Topology BigOperators ComplexConjugate

namespace GoldbachGRHSignedModel

open Finset

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset

end GoldbachGRHSignedModel

end GoldbachGRHSignedModel

section GoldbachGRHConcreteFloor

open Filter Finset MeasureTheory
open scoped Topology Interval Classical

namespace GoldbachGRHConcreteFloor

open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (radius centers cell)
open GoldbachGRHKernel (mass)
open GoldbachExplicitModeledMajor (coefficient)

noncomputable def normalized (n T q : ℕ) : ℝ :=
  mass n (radius n T (max 1 q)) / (n:ℝ)

theorem normalized_loss (n T q : ℕ) (hn : 0 < n) (hT : 0 < T) (hbudget : 24*T≤n) :
    0 ≤ ((n:ℝ)+1)/(n:ℝ)-normalized n T q ∧
     ((n:ℝ)+1)/(n:ℝ)-normalized n T q ≤ (max 1 q:ℕ)/(2*(T:ℝ)) := by
  let r := radius n T (max 1 q)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hTR : 0 < (T:ℝ) := by exact_mod_cast hT
  have hqR : (1:ℝ) ≤ (max 1 q:ℕ) := by exact_mod_cast le_max_left 1 q
  have hqpos : (0:ℝ) < ((max 1 q:ℕ):ℝ) := by linarith
  have hbn : 24*(T:ℝ) ≤ (n:ℝ) := by exact_mod_cast hbudget
  have hqp := mul_le_mul_of_nonneg_right hqR hnR.le
  have hr : 0 < r := by unfold r radius; positivity
  have hr' : r ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hqpos hnR)).2
    nlinarith only [hqp,hbn,hTR]
  have hmass := GoldbachGRHKernel.mass_loss n hr hr'
  change 0 ≤ ((n:ℝ)+1)/(n:ℝ) - mass n r/(n:ℝ) ∧
    ((n:ℝ)+1)/(n:ℝ) - mass n r/(n:ℝ) ≤ _
  rw [← sub_div]
  constructor
  · exact div_nonneg hmass.1 hnR.le
  · calc
      _ ≤ (1/(2*r))/(n:ℝ) := div_le_div_of_nonneg_right hmass.2 hnR.le
      _ = _ := by
        unfold r radius
        field_simp [hnR.ne',hqpos.ne',hTR.ne']

end GoldbachGRHConcreteFloor
end GoldbachGRHConcreteFloor

namespace GoldbachGRHApproximation
open GoldbachFourthMoment (phase primeSum)
noncomputable def integrand (n : ℕ) (t : ℝ) : ℂ := primeSum n t ^ 2 * phase (-(n:ℝ)*t)
end GoldbachGRHApproximation

open Filter Finset MeasureTheory
open scoped Topology Interval Classical

namespace GoldbachLowSkirt7

open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (radius centers cell cap)
open GoldbachGRHKernel (mass)
open GoldbachExplicitModeledMajor (coefficient)
open GoldbachGRHConcreteFloor (normalized normalized_loss)
open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHApproximation (integrand)

noncomputable def lowIntegral (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1,
    (cap n (narrow n) (width n) \ cap n (narrow n) (narrow n)).indicator (integrand n) t

noncomputable def lowModel (n : ℕ) : ℂ :=
  ∑ i ∈ centers (narrow n), ∫ t in cell n (narrow n) (width n) i,
    model n i t ^ 2 * phase (-(n:ℝ)*t)

end GoldbachLowSkirt7

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHWindow (additiveModel primeLog)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachWindow (poly moving)
open GoldbachGRHArcs (radius center cell centers)
open GoldbachFourthMoment (primeSum phase)
open GoldbachGRHModel (model)
variable {q : ℕ} [NeZero q]

-- Finite Fourier identities from the project proof in #2829.
private noncomputable def residueSum (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

noncomputable def residueError (I : Finset ℕ) (w : ℕ → ℂ) (r : ZMod q) : ℂ :=
  residueSum I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

private theorem sum_residueSum_mul (I : Finset ℕ) (w : ℕ → ℂ) (K : ZMod q → ℂ) :
    (∑ r : ZMod q, residueSum I w r * K r) =
      ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
        w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [residueSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

private theorem sum_if_isUnit (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  rw [← Finset.sum_filter]
  have hs : (univ : Finset (ZMod q)).filter IsUnit =
      (univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r
    simp [IsUnit]
  rw [hs, Finset.sum_map]
  rfl

private theorem residueError_additive (I : Finset ℕ) (w : ℕ → ℂ) (a : ZMod q) :
    (∑ r : ZMod q, residueError I w r * ZMod.stdAddChar (a * r)) =
      ∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) - additiveModel q a) := by
  classical
  simp only [residueError, sub_mul, Finset.sum_sub_distrib, sum_residueSum_mul]
  congr 1
  calc
    _ = ((I.card : ℂ) / (q.totient : ℂ)) *
        (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r <;> simp [hr]
    _ = _ := by
      rw [sum_if_isUnit, Finset.sum_const, nsmul_eq_mul]
      unfold additiveModel
      simp only [div_eq_mul_inv]
      ring

def window (n h m : ℕ) := Icc (m+1-h) (min m n)

theorem moving_fourier (n h m : ℕ) (a : ZMod q) :
    moving (n+1) h (errorCoeff a) m =
      ∑ r : ZMod q, residueError (window n h m) primeLog r * ZMod.stdAddChar (a*r) := by
  rw [residueError_additive, GoldbachWindow.moving_eq_sum]
  have hI : (range (n+1)).filter (fun k => m+1-h≤k ∧ k ≤ m) = window n h m := by
    ext k
    simp only [mem_filter,mem_range,window,mem_Icc,le_min_iff]
    omega
  rw [hI]
  rfl

def windowEnergy (q n h : ℕ) [NeZero q] :=
  (q:ℝ) * ∑ m ∈ range (n+1+h), ∑ r : ZMod q, ‖residueError (window n h m) primeLog r‖^2

theorem denominator_bound (n h : ℕ) (δ : ℝ) (hh : 0<h) (hd : 0≤δ) (hw : 6*(h:ℝ)*δ≤1) :
    (h:ℝ)^2/4 * (∑ a : ZMod q, ∫ t in (-δ)..δ, ‖poly (n+1) (errorCoeff a) t‖^2) ≤
       windowEnergy q n h := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a : ZMod q, ∑ m ∈ range (n+1+h), ‖moving (n+1) h (errorCoeff a) m‖^2 :=
      sum_le_sum fun a _ => GoldbachWindow.low_frequency_le (n+1) h (errorCoeff a) δ hh hd hw
    _ = _ := by
      rw [sum_comm,windowEnergy,Finset.mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp_rw [moving_fourier]
      exact GoldbachGRHWindow.additive_energy _

def mass (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  windowEnergy q n h

def variance (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, mass q n h

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow width cutoff)
open GoldbachGRHArcs (centers cell)
open GoldbachGRHModel (model model_continuous)
open GoldbachFourthMoment (phase primeSum)
open GoldbachGRHApproximation (integrand)
open GoldbachLowSkirt7 (lowIntegral lowModel)

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHWindow (primeLog)
variable {q : ℕ} [NeZero q]

def reducedMax (I : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  (univ : Finset (ZMod q)).sup' univ_nonempty
    (fun r => if IsUnit r then ‖residueError I primeLog r‖ else 0)

theorem reduced_le (I : Finset ℕ) (r : ZMod q) (hr : IsUnit r) :
    ‖residueError I primeLog r‖ ≤ reducedMax I q := by
  have h := Finset.le_sup' (f:=fun z : ZMod q => if IsUnit z then ‖residueError I primeLog z‖ else 0)
    (s:=univ) (mem_univ r)
  simpa only [if_pos hr,reducedMax] using h

theorem reduced_nonneg (I : Finset ℕ) : 0 ≤ reducedMax I q :=
  (norm_nonneg _).trans (reduced_le I (1:ZMod q) isUnit_one)

theorem card_window_le (n h m : ℕ) : (window n h m).card ≤ h := by
  simp only [window,Nat.card_Icc]
  omega

theorem trivial_window_error (n h m : ℕ) (hn : 2≤n) (r : ZMod q) :
    ‖residueError (window n h m) primeLog r‖ ≤ (h:ℝ)*(Real.log (n:ℝ)+1) := by
  let I := window n h m
  have hi : I.card ≤ h := card_window_le _ _ _
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hprime (k : ℕ) (hk : k ∈ I) : ‖primeLog k‖ ≤ Real.log (n:ℝ) := by
    have hkn : k≤n := ((mem_Icc.mp hk).2.trans (min_le_right _ _))
    by_cases hp : k.Prime
    · simp only [primeLog,if_pos hp,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ)≤k))]
      exact Real.log_le_log (by exact_mod_cast hp.pos : 0<(k:ℝ)) (by exact_mod_cast hkn : (k:ℝ)≤n)
    · simpa [primeLog,hp] using hL
  let J := I.filter (fun k : ℕ => (k:ZMod q)=r)
  have hj : J.card ≤ h := (card_filter_le _ _).trans hi
  have hsum : ‖∑ k ∈ J, primeLog k‖ ≤ (h:ℝ)*Real.log (n:ℝ) := by
    apply (norm_sum_le J _).trans
    calc
      _ ≤ ∑ k ∈ J, Real.log (n:ℝ) := sum_le_sum fun k hk => hprime k (mem_filter.mp hk).1
      _ = (J.card:ℝ)*Real.log (n:ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hL
  have hmodel : ‖if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0‖ ≤ (h:ℝ) := by
    split_ifs
    · simp only [norm_div,Complex.norm_natCast]
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
      exact (div_le_self (by positivity) hφ).trans (by exact_mod_cast hi)
    · simp
  change ‖(∑ k ∈ J, primeLog k) - (if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0)‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add hsum hmodel).trans_eq (by ring))

theorem classes_l1 (I : Finset ℕ) (B : ℝ) (hB : 0≤B)
    (htriv : ∀ r : ZMod q, ‖residueError I primeLog r‖ ≤ B) :
    (∑ r : ZMod q, ‖residueError I primeLog r‖^2) ≤
      (q:ℝ)*B*reducedMax I q + (Real.log (q:ℝ))^2 := by
  let U := (univ : Finset (ZMod q)).filter IsUnit
  let V := (univ : Finset (ZMod q)).filter (fun r => ¬IsUnit r)
  have hcard : U.card ≤ q := by simpa [ZMod.card] using (Finset.card_filter_le (s:=(univ : Finset (ZMod q))) IsUnit)
  have hU : (∑ r ∈ U, ‖residueError I primeLog r‖^2) ≤ (q:ℝ)*B*reducedMax I q := by
    calc
      _ ≤ ∑ r ∈ U, B*reducedMax I q := by
        apply sum_le_sum
        intro r hr
        rw [pow_two]
        exact mul_le_mul (htriv r) (reduced_le I r (mem_filter.mp hr).2) (norm_nonneg _) hB
      _ = (U.card:ℝ)*(B*reducedMax I q) := by simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hB (reduced_nonneg I))
  have hV : (∑ r ∈ V, ‖residueError I primeLog r‖) ≤ Real.log (q:ℝ) := by
    calc
      _ ≤ ∑ r ∈ V, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), ‖primeLog k‖ := by
        refine sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (mem_filter.mp hr).2
        change ‖(∑ k ∈ I.filter (fun k : ℕ => (k:ZMod q)=r), primeLog k) -
          (if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0)‖ ≤ _
        simpa only [if_neg hr',sub_zero] using norm_sum_le (I.filter (fun k : ℕ => (k:ZMod q)=r)) primeLog
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖primeLog k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]; simp [V]
      _ ≤ _ := GoldbachGRHWindow.primeLog_nonunit_mass_le I
  have hV₂ := (Finset.sum_sq_le_sq_sum_of_nonneg (fun r (_ : r ∈ V) => norm_nonneg (residueError I primeLog r))).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (ZMod q))) (p := IsUnit)]
  exact add_le_add hU hV₂

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section

def endpointSum (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  ∑ m ∈ range (n+1+h), reducedMax (window n h m) q

def clippedL1 (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, endpointSum q n h

theorem variance_of_L1 (n Q h : ℕ) (hn : 2 ≤ n) (hQ : Q ≤ n) :
    variance n Q h ≤
      (Q:ℝ)^2 * ((h:ℝ)*(Real.log (n:ℝ)+1)) * clippedL1 n Q h +
      (Q:ℝ)^2 * ((n+1+h:ℕ):ℝ) * (Real.log (n:ℝ))^2 := by
  let B := (h:ℝ)*(Real.log (n:ℝ)+1)
  let L := Real.log (n:ℝ)
  let M := ((n+1+h:ℕ):ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq' (q : ℕ) (hq : q ∈ Icc 1 Q) :
      mass q n h ≤ (Q:ℝ)^2*B*endpointSum q n h + (Q:ℝ)*M*L^2 := by
    obtain ⟨hqpos,hqQ⟩ := mem_Icc.mp hq
    have hqn : q ≠ 0 := by omega
    letI : NeZero q := ⟨hqn⟩
    let E := ∑ m ∈ range (n+1+h), reducedMax (window n h m) q
    have hE : 0 ≤ E := sum_nonneg fun _ _ => reduced_nonneg _
    have hqQ' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hqpos)
    have hlog' : Real.log (q:ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hqpos : 0<(q:ℝ)) (by exact_mod_cast hqQ.trans hQ)
    have hsum := sum_le_sum (s:=range (n+1+h)) (fun m _ =>
      classes_l1 (q:=q) (window n h m) B hB (trivial_window_error n h m hn))
    rw [mass,dite_eq_right hqn,endpointSum,dite_eq_right hqn,windowEnergy]
    calc
      _ ≤ (q:ℝ)*(((q:ℝ)*B)*E + M*(Real.log (q:ℝ))^2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
        convert hsum using 1
        simp [E,M,Finset.sum_add_distrib,Finset.mul_sum]
      _ = (q:ℝ)^2*B*E + (q:ℝ)*M*(Real.log (q:ℝ))^2 := by ring
      _ ≤ (Q:ℝ)^2*B*E + (Q:ℝ)*M*L^2 := by
        dsimp only [M]
        gcongr
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((Q:ℝ)^2*B*endpointSum q n h + (Q:ℝ)*M*L^2) := sum_le_sum hq'
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      change _ + _ = (Q:ℝ)^2*B*clippedL1 n Q h + (Q:ℝ)^2*M*L^2
      congr 1
      simp [Nat.card_Icc]
      ring

end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section

def fullEndpointSum (q n h : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  ∑ y ∈ range (n+1), reducedMax (Icc (y+1) (y+h)) q

def fullL1 (n Q h : ℕ) := ∑ q ∈ Icc 1 Q, fullEndpointSum q n h

theorem clipped_to_full (n Q h : ℕ) (hn : 2≤n) (hhn : h≤n) :
    clippedL1 n Q h ≤ fullL1 n Q h + (Q:ℝ)*2*(h:ℝ)^2*(Real.log (n:ℝ)+1) := by
  let B := (h:ℝ)*(Real.log (n:ℝ)+1)
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hB : 0≤B := by dsimp [B]; positivity
  have hq' (q : ℕ) (hq : q ∈ Icc 1 Q) :
      endpointSum q n h ≤ fullEndpointSum q n h + 2*(h:ℝ)*B := by
    have hp := (mem_Icc.mp hq).1
    have hqn : q ≠ 0 := by omega
    letI : NeZero q := ⟨hqn⟩
    let F := fun m => reducedMax (window n h m) q
    let G := fun y => reducedMax (Icc (y+1) (y+h)) q
    have hF (m : ℕ) : F m ≤ B := by
      apply Finset.sup'_le
      intro r _
      split_ifs
      · exact trivial_window_error n h m hn r
      · exact hB
    have cut (a : ℕ) : (∑ i ∈ range h, F (a+i)) ≤ (h:ℝ)*B :=
      (sum_le_sum (fun i (_ : i ∈ range h) => hF (a+i))).trans_eq (by simp)
    have start : (∑ m ∈ range h, F m) ≤ (h:ℝ)*B := by simpa using cut 0
    have middle : (∑ y ∈ range (n+1-h), F (h+y)) ≤ ∑ y ∈ range (n+1), G y := by
      calc
        _ = ∑ y ∈ range (n+1-h), G y := by
          apply sum_congr rfl
          intro y hy
          have hy' := mem_range.mp hy
          have hw : window n h (h+y) = Icc (y+1) (y+h) := by
            unfold window
            congr 1 <;> omega
          simp only [F,G,hw]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => reduced_nonneg _)
    have split' : (∑ m ∈ range (n+1), F m) =
        (∑ m ∈ range h, F m) + ∑ y ∈ range (n+1-h), F (h+y) := by
      have hs := Finset.sum_range_add F h (n+1-h)
      rwa [show h+(n+1-h) = n+1 by omega] at hs
    rw [endpointSum,dite_eq_right hqn,fullEndpointSum,dite_eq_right hqn]
    change (∑ m ∈ range (n+1+h), F m) ≤ (∑ y ∈ range (n+1), G y) + _
    rw [Finset.sum_range_add,split']
    linarith only [start,middle,cut (n+1)]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (fullEndpointSum q n h + 2*(h:ℝ)*B) := sum_le_sum hq'
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      simp [Nat.card_Icc,B]
      ring
end
end GBSkirtVariance

open Finset MeasureTheory Filter
open scoped Interval Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

theorem dyadic_cover (f : ℕ → ℝ) (hf : ∀ y, 0≤f y) (n h : ℕ) (hh : 0<h)
    (K : ℝ) (hK : 0≤K)
    (localBound : ∀ x : ℕ, h≤x → x≤n → (∑ y ∈ Ico x (2*x), f y) ≤ (x:ℝ)*K) :
    (∑ y ∈ range (n+1), f y) ≤ (∑ y ∈ range (2*h), f y) + 2*((n+1:ℕ):ℝ)*K := by
  suffices aux : ∀ m : ℕ, m≤n+1 → (∑ y ∈ range m, f y) ≤
      (∑ y ∈ range (2*h), f y) + 2*(m:ℝ)*K by exact aux _ le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases small : m≤2*h
    · apply (sum_le_sum_of_subset_of_nonneg (range_mono small) (fun y _ _ => hf y)).trans
      linarith only [mul_nonneg (by positivity : 0≤2*(m:ℝ)) hK]
    let x := (m+1)/2
    have hxm : x < m := by dsimp [x]; omega
    have hxN : x ≤ n := by omega
    have hxH : h ≤ x := by dsimp [x]; omega
    have hx2 : m≤2*x := by dsimp [x]; omega
    have hx3 : 3*x≤2*m := by dsimp [x]; omega
    have hleft := ih x hxm (by omega)
    have hright : (∑ y ∈ Ico x m, f y) ≤ (x:ℝ)*K :=
      (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_Ico.mpr
        ⟨(mem_Ico.mp hy).1,(mem_Ico.mp hy).2.trans_le hx2⟩) (fun y _ _ => hf y)).trans (localBound x hxH hxN)
    rw [← sum_range_add_sum_Ico f hxm.le]
    have hxr : 3*(x:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hx3
    linarith only [hleft,hright,mul_le_mul_of_nonneg_right hxr hK]

def pointError (q h y : ℕ) : ℝ := if hq : q=0 then 0 else
  letI := NeZero.mk hq
  reducedMax (Icc (y+1) (y+h)) q

def row (Q h y : ℕ) := ∑ q ∈ Icc 1 Q, pointError q h y

theorem row_nonneg (Q h y : ℕ) : 0 ≤ row Q h y := by
  apply sum_nonneg
  intro q _
  unfold pointError
  split
  · exact le_rfl
  · rename_i hq
    letI : NeZero q := ⟨hq⟩
    exact reduced_nonneg _

theorem fullL1_rows (n Q h : ℕ) : fullL1 n Q h = ∑ y ∈ range (n+1), row Q h y := by
  unfold fullL1 row
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  have hqn : q≠0 := by have := (mem_Icc.mp hq).1; omega
  simp only [fullEndpointSum,pointError,dite_eq_right hqn]

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow cutoff width)

end
end GBSkirtVariance

open Finset Filter
open scoped Topology Classical
namespace GBSkirtVariance
noncomputable section
open GoldbachGRHBudget (narrow)

end
end GBSkirtVariance

open Finset Filter MeasureTheory
open scoped Topology Interval Classical
namespace GBSkirtVariance
noncomputable section

end
end GBSkirtVariance

open Filter MeasureTheory
open scoped Topology Interval Classical
namespace GBSkirtVariance
noncomputable section

end
end GBSkirtVariance

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.BeaumontOneSidedHoleCluster at base revision f40eb701. -/

section

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 2000000 in
section

/-!
# Uniform central Goldbach exceptional sets in square-root intervals
Research task: L-goldbach-beaumont-one-sided-hole-cluster.
The frozen theorem is proved unconditionally at the end of this file.
SPDX-License-Identifier: Apache-2.0
Source attributions for adapted finite and analytic arguments are retained below.
-/

/- Source: BeaumontLowModulusCore.lean -/
section

/- Source section: BeaumontPolylogZeroFree.lean -/

/-! The actual character Vinogradov--Korobov zero-free theorem already
proved in the accepted R11/#3746 foundation, with an arbitrary fixed
polylogarithmic modulus exponent. No new zero-free hypothesis is used. -/

namespace GoldbachPolylogZeroFree
open Complex Filter
open scoped Topology

/-- The numerical VK width dominates every prescribed logarithmic saving,
uniformly over any fixed polylogarithmic conductor range. -/
theorem vk_width_polylog (A K : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X → ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
  have hk : 0<(K:ℝ)+1 := by positivity
  obtain ⟨X₀,hcut⟩ := Vjs.V1vq A (c/((K:ℝ)+1)) (div_pos hc hk)
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)
  have he : ∀ᶠ X : ℝ in atTop, ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
    filter_upwards [eventually_ge_atTop X₀,hLcut] with X hX hL
    intro q H hq hqL hH hHL
    let L := Real.log X
    have hL' : 1≤L := hL
    have hLp : 0<L := zero_lt_one.trans_le hL'
    have hLold : L≤2*L^24 := by
      have hp : 1≤L^23 := one_le_pow₀ hL'
      have hm := mul_le_mul_of_nonneg_left hp hLp.le
      nlinarith only [hm,hLp,show L*L^23=L^24 by ring]
    have hb := hcut X hX L H hL' hLold hH hHL
    have hlogq : Real.log q≤(K:ℝ)*Real.log L := by
      calc
        _ ≤ Real.log (L^K) := Real.log_le_log (by linarith) hqL
        _ = _ := by rw [Real.log_pow]
    have hlogL : 0≤Real.log L := Real.log_nonneg hL'
    have hlogH : 0≤Real.log H := Real.log_nonneg hH
    have hden : 1+Real.log q+Real.log H ≤
        ((K:ℝ)+1)*(1+Real.log L+Real.log H) := by
      nlinarith [show 0≤(K:ℝ) by positivity,
        mul_nonneg (show 0≤(K:ℝ) by positivity) hlogH]
    have hdq : 0<1+Real.log q+Real.log H := by
      linarith [Real.log_nonneg hq]
    have hdL : 0<1+Real.log L+Real.log H := by linarith
    apply hb.trans
    rw [show (c/((K:ℝ)+1))*H^(-(2/3:ℝ))/(1+Real.log L+Real.log H) =
        c*H^(-(2/3:ℝ))/(((K:ℝ)+1)*(1+Real.log L+Real.log H)) by
      field_simp]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) hdq hden
  exact eventually_atTop.mp he

/-- Actual high character zeros are uniformly outside any fixed
logarithmic-saving strip when the modulus is at most `log(X)^K`. -/
theorem actual_high_zero_gap_polylog (A K : ℕ) :
    ∃ T₀ : ℝ, 0<T₀ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
      ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log X)^K →
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ),
        T₀≤|z.im| → |z.im|≤X^2 → z.re<1 →
        DirichletCharacter.LFunction χ z=0 → z.re≤1-V1l.V2j A X := by
  obtain ⟨c,C,T₀,hc,hC,hT₀,hstrip⟩ := OAI.Vg.V1bc
  obtain ⟨X₀,hcut⟩ := vk_width_polylog A K c hc
  refine ⟨T₀,hT₀,max X₀ 2,?_⟩
  intro X hX q _ hq χ z ht htX hβ hz
  have hXX : X₀≤X := (le_max_left _ _).trans hX
  have hX2 : 2≤X := (le_max_right _ _).trans hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  obtain ⟨hH,hHX⟩ := Vjs.V1w7 X z.im hX2 htX
  change 1≤OAI.Vg.V96 (2*z.im) at hH
  change OAI.Vg.V96 (2*z.im)≤4*Real.log X at hHX
  have hgap := hcut X hXX (q:ℝ) (OAI.Vg.V96 (2*z.im)) hq1 hq hH hHX
  change V1l.V2j A X≤c*OAI.Vg.V36 (2*z.im)/OAI.Vg.Vcw q (2*z.im) at hgap
  by_contra hb
  have hnear : 1-V1l.V2j A X<z.re := lt_of_not_ge hb
  have hupper : z.re≤1+OAI.Vg.V36 (2*z.im)/16 := by
    have hr : 0≤OAI.Vg.V36 (2*z.im) :=
      Real.rpow_nonneg (by linarith : 0≤OAI.Vg.V96 (2*z.im)) _
    linarith
  have hn := (hstrip q χ z.im z.re ht (by linarith) hupper).1
  have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by apply Complex.ext <;> simp
  rw [he] at hn
  exact hn hz

end GoldbachPolylogZeroFree

/-! Uniform zero-free logarithmic strips for every fixed polylogarithmic
conductor range. The low-frequency part uses the actual R11 Siegel theorem
and classical complex-zero reduction, both rechecked in the supplement. -/

namespace GoldbachPolylogZeroFree
open Complex Filter OAI.Ostmann
open scoped Topology

private theorem siegel_product_identity (A : ℕ) (C X : ℝ) (hX : 1<X) :
    V1l.V2j A X*(C*(Real.log X)^(1/2:ℝ)) =
      (3*C*(A+14:ℕ))*(Real.log (Real.log X)/(Real.log X)^(1/2:ℝ)) := by
  have hL : 0<Real.log X := Real.log_pos hX
  have hR : 0<(Real.log X)^(1/2:ℝ) := Real.rpow_pos_of_pos hL _
  have hs : ((Real.log X)^(1/2:ℝ))^2=Real.log X := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hL.le]
    norm_num
  dsimp [V1l.V2j]
  field_simp
  rw [hs]
  ring

/-- Siegel's actual real-zero estimate, uniform over `q≤log(X)^K`. -/
theorem siegel_gap_polylog (A K : ℕ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X → ∀ e : PrimitiveRealZero,
      (e.modulus:ℝ)≤(Real.log X)^K → e.beta≤1-V1l.V2j A X := by
  let epsilon : ℝ := 1/(2*((K:ℝ)+1))
  have hepsilon : 0<epsilon := by dsimp [epsilon]; positivity
  have hpower : (K:ℝ)*epsilon≤1/2 := by
    dsimp [epsilon]
    have hk : 0<2*((K:ℝ)+1) := by positivity
    rw [mul_one_div,div_le_iff₀ hk]
    linarith
  obtain ⟨C,hC,hSiegel⟩ := V1uy epsilon hepsilon
  have ht : Tendsto
      (fun X : ℝ => Real.log (Real.log X)/(Real.log X)^(1/2:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
      Real.tendsto_log_atTop
  have hm := ht.const_mul (3*C*(A+14:ℕ):ℝ)
  simp only [mul_zero] at hm
  have hsmall := hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have he : ∀ᶠ X : ℝ in atTop, ∀ e : PrimitiveRealZero,
      (e.modulus:ℝ)≤(Real.log X)^K → e.beta≤1-V1l.V2j A X := by
    filter_upwards [hsmall,V1l.Vgn A] with X hsmall hX
    intro e heq
    have hL : 0<Real.log X := Real.log_pos hX.1
    have hp : (e.modulus:ℝ)^epsilon≤(Real.log X)^(1/2:ℝ) := by
      calc
        _ ≤ ((Real.log X)^K)^epsilon :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) heq hepsilon.le
        _ = (Real.log X)^((K:ℝ)*epsilon) := by
          rw [←Real.rpow_natCast, ←Real.rpow_mul hL.le]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.2.1 hpower
    have hb := (hSiegel e).trans (mul_le_mul_of_nonneg_left hp hC.le)
    have hprod : V1l.V2j A X*(1-e.beta)⁻¹≤1 := by
      calc
        _ ≤ V1l.V2j A X*(C*(Real.log X)^(1/2:ℝ)) :=
          mul_le_mul_of_nonneg_left hb hX.2.2.1
        _ = _ := siegel_product_identity A C X hX.1
        _ ≤ 1 := hsmall.le
    have hd : V1l.V2j A X≤1-e.beta := by
      apply (div_le_one (sub_pos.mpr e.beta_lt_one)).mp
      simpa only [div_eq_mul_inv] using hprod
    linarith
  exact eventually_atTop.mp he

/-- At polylogarithmic heights the classical zero-free width is much
larger than any fixed `log log X / log X` strip. -/
theorem classical_width_polylog (A K J : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X → ∀ q T : ℝ,
      1≤q → q≤(Real.log X)^K → 2≤T → T≤(Real.log X)^J →
      V1l.V2j A X≤c/Real.log (2*q*T) := by
  have ht : Tendsto
      (fun X : ℝ => (Real.log (Real.log X))^2/Real.log X) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,Real.rpow_ofNat,Real.rpow_one] using
      h.comp Real.tendsto_log_atTop
  have hm := ht.const_mul (3*(A+14:ℕ)*((K:ℝ)+(J:ℝ)+1):ℝ)
  simp only [mul_zero] at hm
  have hsmall := hm.eventually (gt_mem_nhds hc)
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)
  have he : ∀ᶠ X : ℝ in atTop, ∀ q T : ℝ,
      1≤q → q≤(Real.log X)^K → 2≤T → T≤(Real.log X)^J →
      V1l.V2j A X≤c/Real.log (2*q*T) := by
    filter_upwards [hsmall,hLcut,V1l.Vgn A] with X hsmall hL hX
    intro q T hq hqL hT hTL
    have hLp : 0<Real.log X := by linarith
    have hqlog : Real.log q≤(K:ℝ)*Real.log (Real.log X) := by
      calc
        _ ≤ Real.log ((Real.log X)^K) := Real.log_le_log (by linarith) hqL
        _ = _ := by rw [Real.log_pow]
    have hTlog : Real.log T≤(J:ℝ)*Real.log (Real.log X) := by
      calc
        _ ≤ Real.log ((Real.log X)^J) := Real.log_le_log (by linarith) hTL
        _ = _ := by rw [Real.log_pow]
    have htwo : Real.log 2≤Real.log (Real.log X) :=
      Real.log_le_log (by norm_num) hL
    have hden : Real.log (2*q*T)≤((K:ℝ)+(J:ℝ)+1)*Real.log (Real.log X) := by
      rw [Real.log_mul (by positivity : 2*q≠0) (by linarith : T≠0),
        Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : q≠0)]
      linarith
    have hdenpos : 0<Real.log (2*q*T) := Real.log_pos (by nlinarith)
    apply (le_div_iff₀ hdenpos).mpr
    calc
      _ ≤ V1l.V2j A X*(((K:ℝ)+(J:ℝ)+1)*Real.log (Real.log X)) :=
        mul_le_mul_of_nonneg_left hden hX.2.2.1
      _ = (3*(A+14:ℕ)*((K:ℝ)+(J:ℝ)+1))*
          ((Real.log (Real.log X))^2/Real.log X) := by
        dsimp [V1l.V2j]
        ring
      _ ≤ c := hsmall.le
  exact eventually_atTop.mp he

/-- The actual low zeros of all primitive nonprincipal characters in a
fixed polylogarithmic conductor range obey a uniform logarithmic gap. -/
theorem actual_low_zero_gap_polylog (A K J : ℕ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^K →
      ∀ i : ℕ, |((V1 χ).zeros i).im|≤(Real.log X)^J →
        ((V1 χ).zeros i).re≤1-V1l.V2j A X := by
  obtain ⟨c,hc,hreduce⟩ := Vta.V10u
  obtain ⟨Xc,hclassic⟩ := classical_width_polylog A K (J+1) c hc
  obtain ⟨Xs,hSiegel⟩ := siegel_gap_polylog A K
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)
  have he : ∀ᶠ X : ℝ in atTop,
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^K →
      ∀ i : ℕ, |((V1 χ).zeros i).im|≤(Real.log X)^J →
        ((V1 χ).zeros i).re≤1-V1l.V2j A X := by
    filter_upwards [eventually_ge_atTop Xc,eventually_ge_atTop Xs,hLcut]
      with X hXc hXs hL
    intro χ hq i ht
    let T := max 2 ((Real.log X)^J)
    have hT : 2≤T := le_max_left _ _
    have hTpow : T≤(Real.log X)^(J+1) := by
      have hp : 1≤(Real.log X)^J := one_le_pow₀ (by linarith : 1≤Real.log X)
      dsimp [T]
      rw [pow_succ]
      apply max_le <;> nlinarith
    have hq1 : (1:ℝ)≤χ.modulus := by exact_mod_cast χ.positive
    have hwidth := hclassic X hXc χ.modulus T hq1 hq hT hTpow
    by_contra hb
    have hnear : 1-c/Real.log (2*(χ.modulus:ℝ)*T)≤((V1 χ).zeros i).re := by
      have := lt_of_not_ge hb
      linarith
    obtain ⟨e,heq,hebeta,_heχ⟩ := hreduce χ.modulus χ.positive T hT χ le_rfl i
      (ht.trans (le_max_right _ _)) hnear
    have heqbound : (e.modulus:ℝ)≤(Real.log X)^K := by simpa only [heq] using hq
    have hegap := hSiegel X hXs e heqbound
    rw [hebeta] at hegap
    exact hb hegap
  exact eventually_atTop.mp he

/-- All actual nonprincipal character zeros up to height `X^2` satisfy
the required strip, uniformly for every fixed polylogarithmic conductor
range. This joins the unconditional Siegel and high-frequency VK inputs. -/
theorem actual_all_zero_gap_polylog (A K : ℕ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^K →
      ∀ i : ℕ, |((V1 χ).zeros i).im|≤X^2 →
        ((V1 χ).zeros i).re≤1-V1l.V2j A X := by
  obtain ⟨T₀,hT₀,Xh,hh⟩ := actual_high_zero_gap_polylog A K
  obtain ⟨Xl,hl⟩ := actual_low_zero_gap_polylog A K 1
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop T₀
  have he : ∀ᶠ X : ℝ in atTop,
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^K →
      ∀ i : ℕ, |((V1 χ).zeros i).im|≤X^2 →
        ((V1 χ).zeros i).re≤1-V1l.V2j A X := by
    filter_upwards [eventually_ge_atTop Xh,eventually_ge_atTop Xl,hLcut]
      with X hXh hXl hL
    intro χ hq i hi
    by_cases hlow : |((V1 χ).zeros i).im|≤T₀
    · exact hl X hXl χ hq i (by simpa only [pow_one] using hlow.trans hL)
    · letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
      have hz : DirichletCharacter.LFunction χ.character ((V1 χ).zeros i)=0 :=
        (V1 χ).actual_zero i
      exact hh X hXh χ.modulus hq χ.character ((V1 χ).zeros i)
        (le_of_not_ge hlow) hi ((V1 χ).in_strip i).2 hz
  exact eventually_atTop.mp he

end GoldbachPolylogZeroFree

/- Source section: BeaumontPolylogBoundary.lean -/

/-! General conductor range for the actual short progression mean.  The
zero-density moment is reused without changing its exponent; only the
polylogarithmic conductor parameter and the elementary explicit-formula
remainder estimate are generalized. -/

open Finset Filter MeasureTheory Complex
open scoped Topology Interval BigOperators Classical
open OAI.Ostmann V7e Viu V86 V11r Vg1 Vct V6i V1e Vx
open ArithmeticFunction Vel V2h V5d ThinBoundary

namespace BeaumontPolylogBoundary
noncomputable section

open V82 Vex Vbt

private theorem largeModulus_Vja (f : ℝ → ℂ) (E q Q X y h δ : ℝ)
    (hE : 0 ≤ E) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQX : Q ≤ X)
    (hX : 4 ≤ X) (hy : y ∈ Set.Icc X (2*X)) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hf : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ E*Real.sqrt u*(1+Real.log q)) :
    ‖V1c f y h δ‖ ≤ 208*E*(Real.sqrt X*Real.log X/δ) := by
  have hXp : 0 < X := by linarith
  have hlog : 1 ≤ Real.log X := V86.V23g X hX
  have hqlog : 1+Real.log q ≤ 2*Real.log X := by
    have hl := Real.log_le_log (by linarith : 0 < q) (hqQ.trans hQX)
    linarith
  have hqlog0 : 0 ≤ 1+Real.log q := by
    have := Real.log_nonneg hq
    linarith
  have hb (u : ℝ) (hu : X/2 ≤ u) (huX : u ≤ 3*X) :
      ‖f u‖ ≤ 52*E*Real.sqrt X*Real.log X := by
    have hu1 : 1 ≤ u := by linarith
    have hsqrt : Real.sqrt u ≤ 2*Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hXp.le]
    have hp := mul_le_mul hsqrt hqlog hqlog0 (by positivity : 0 ≤ 2*Real.sqrt X)
    have he := mul_le_mul_of_nonneg_left hp hE
    have hn : 0 ≤ E*Real.sqrt X*Real.log X := by positivity
    apply (hf u hu1).trans
    nlinarith only [he, hn]
  have he := Vun f y h δ (52*E*Real.sqrt X*Real.log X) hδ
    (hb (y+h) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y+h-δ) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb y (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y-δ) (by linarith [hy.1]) (by linarith [hy.2]))
  exact he.trans_eq (by ring)

theorem largeModulus_V10t :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ (X y δ U : ℝ) (h : ℕ),
      4 ≤ X → y ∈ Set.Icc X (2*X) → (h : ℝ) ≤ X → 1 ≤ δ → δ ≤ X/2 → 2 ≤ U →
      (Q : ℝ) ≤ X → ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      ‖V4q χ h y + V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
          Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
        D*(δ*Real.log X + Real.sqrt X*Real.log X/δ +
          (Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) := by
  obtain ⟨E,hE,hbound⟩ := Vt5
  have hT := Vj5
  refine ⟨20+208*E+V38, by positivity, ?_⟩
  intro Q hQ X y δ U h hX hy hhX hδ hδX hU hQX χ hχ
  have hX2 : 2 ≤ X := by linarith
  have hδp : 0 < δ := by linarith
  have hyδ : δ < y := by linarith [hy.1]
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqQ : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogU : 0 ≤ Real.log ((Q : ℝ)*U) := Real.log_nonneg (by nlinarith)
  obtain ⟨c,hc⟩ := hbound χ
  have huns := V1co χ h X y δ hX2 hy hhX hδ hδX
  have hrem := largeModulus_Vja (V7p χ c)
    E χ.modulus Q X y h δ hE.le hq hqQ hQX hX hy hh hhX hδp hδX hc
  have hori := V1wr χ X y h δ hX2 hy hh hhX hδ hδX
  have htail := V1t6 Q hQ χ hχ X y h δ U hX2 hy hh hhX hδp hδX hU
  have hid := V172 χ c y h δ U hδp hyδ hh
  have hn := V1gu (V4q χ h y) _ _ _ _ _ hid
  have hs : ‖V4q χ h y + V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
      Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
      18*(δ*Real.log X)+(208*E)*(Real.sqrt X*Real.log X/δ)+
        V38*((Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) := by linarith
  exact hs.trans (Vwl E (δ*Real.log X) (Real.sqrt X*Real.log X/δ)
    ((Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) hE
    (by positivity) (by positivity) (by positivity))

variable (J : ℕ)

def characterRaw (B : ℕ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∃ X₀ : ℝ,
      ∀ (Q : ℕ),1≤Q → ∀ (K : ℕ) (X h : ℝ),
      X₀≤X → 0<h → h≤X → (Q : ℝ)≤2*(Real.log X)^(J+1) →
      (Q : ℝ)^2/(h/X)≤X^(5/9 : ℝ) →
      Real.log ((Q : ℝ)*(2 : ℝ)^(K+1))≤2*Real.log X →
      ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ∈F,χ.modulus≤Q) →
      (∑ χ∈F,∫ y in X..2*X,
        ‖∑ i∈(V1 χ).V14 ((2 : ℝ)^(K+1)),
          Ve y h ((V1 χ).zeros i)‖^2)≤
        C*h^2*X/(Real.log X)^B

theorem smoothCharacter (B : ℕ) (raw : characterRaw J B) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ, ∀ (Q K : ℕ), 1≤Q → ∀ X h δ : ℝ,
    X₀≤X → 0<h → h≤X/2 → 0<δ → δ≤X/2 → (Q:ℝ)≤2*(Real.log (X/2))^(J+1) →
    (Q:ℝ)^2/(h/X) ≤ X^(5/9:ℝ) → Real.log ((Q:ℝ)*(2:ℝ)^(K+1)) ≤ 2*Real.log (X/2) →
    ∀ χ : PrimitiveComplexCharacter, χ.modulus≤Q →
    (∫ y in X..2*X, ‖V3q (fun u =>
      ∑ i∈(V1 χ).V14 ((2:ℝ)^(K+1)),Ve u h ((V1 χ).zeros i)) δ y‖^2) ≤
      C*h^2*X/(Real.log X)^B := by
  obtain ⟨C,hC,T,hm⟩ := raw
  refine ⟨((2:ℝ)^B+1)*C,by positivity,max (2*T) 4,?_⟩
  intro Q K hQ X h δ hX hh hupper hd hdX hq hscale height χ hχ
  have hX4 : 4≤X := (le_max_right _ _).trans hX
  have hT : 2*T≤X := (le_max_left _ _).trans hX
  have hlog := Real.log_le_log (by linarith : 0<X/2) (by linarith : X/2≤X)
  have hlog0 : 0≤Real.log (X/2) := Real.log_nonneg (by linarith)
  have hq' : (Q:ℝ) ≤ 2*(Real.log X)^(J+1) := hq.trans (by gcongr)
  let f : ℝ → ℂ := fun u => ∑ i∈(V1 χ).V14 ((2:ℝ)^(K+1)),Ve u h ((V1 χ).zeros i)
  apply average_budget f X h δ C B hX4 hd hdX hC.le
    (Vab _ _ _ _ h (by linarith) hh.le)
  · have hc := hm Q hQ K (X/2) h (by linarith) hh hupper hq (scale_half (by linarith) hscale) height
      {χ} (by intro ξ hξ; simpa only [mem_singleton.mp hξ] using hχ)
    simpa only [sum_singleton] using hc
  · have hc := hm Q hQ K X h (by linarith) hh (by linarith) hq' hscale (by linarith)
      {χ} (by intro ξ hξ; simpa only [mem_singleton.mp hξ] using hχ)
    simpa only [sum_singleton] using hc

theorem eventually_half_cutoff :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^J ≤ 2*(Real.log (X/2))^(J+1) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((2:ℝ)^(J+1)),
    eventually_ge_atTop (4:ℝ)] with X hL hX
  have hX0 : 0<X := by linarith
  have hH : 0≤Real.log (X/2) := Real.log_nonneg (by linarith)
  have he : Real.log X = Real.log (X/2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity : X/2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    congr 1; ring
  have hlog : Real.log X ≤ 2 * Real.log (X/2) := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤X/2)
    linarith
  have hLog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hpow := pow_le_pow_left₀ hLog0 hlog (J+1)
  rw [mul_pow] at hpow
  have h1 := mul_le_mul_of_nonneg_left hL (show 0≤(Real.log X)^J by positivity)
  calc (Real.log X)^J ≤ (Real.log (X/2))^(J+1) := by
         have h : (Real.log X)^J * 2^(J+1) ≤ 2^(J+1)*(Real.log (X/2))^(J+1) := by
           refine h1.trans ?_; convert hpow using 1 <;> rw [pow_succ] <;> ring
         exact le_of_mul_le_mul_left
           (by simpa only [mul_comm] using h)
           (by positivity : (0:ℝ)<2^(J+1))
       _ ≤ _ := by linarith [pow_nonneg hH (J+1)]

structure ThinPacket (J B : ℕ) (X Q h : ℝ) (K : ℕ) : Prop where
  X_ge_four : 4 ≤ X
  delta_ge_one : 1 ≤ X^(1/12:ℝ)
  delta_le_half : X^(1/12:ℝ) ≤ X/2
  height_ge_two : 2 ≤ (2:ℝ)^(K+1)
  half_cutoff : Q ≤ 2*(Real.log (X/2))^(J+1)
  height_log : Real.log (Q*(2:ℝ)^(K+1)) ≤ 2*Real.log (X/2)
  scale : Q^2/(h/X) ≤ X^(5/9:ℝ)
  residual : (X^(1/12:ℝ)*Real.log X + Real.sqrt X*Real.log X/X^(1/12:ℝ) +
    Q^2*X^2*Real.log (Q*(2:ℝ)^(K+1))/(X^(1/12:ℝ)*(2:ℝ)^(K+1)))^2 * X ≤
    h^2*X/(Real.log X)^B

theorem eventually_parameters (B : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ Q h : ℝ, 1≤Q → Q≤(Real.log X)^J →
      0<h → Q^2*X^(4/9:ℝ)≤h → ∃ K : ℕ, ThinPacket J B X Q h K := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_half_cutoff J,
    eventual_log_power J (1/2) 8 (by norm_num),
    eventual_log_power (B+2) (1/18) 16 (by norm_num)]
    with X hX hcut hpoly habs
  intro Q h hQ hQx hh hlow
  have x0 : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have hd : X^(1/12:ℝ) ≤ X/2 := by
    calc X^(1/12:ℝ) ≤ Real.sqrt X := by
           rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
         _ ≤ _ := by
           apply Real.sqrt_le_iff.mpr
           exact ⟨by linarith,by nlinarith [mul_nonneg x0.le (by linarith : 0≤X-4)]⟩
  obtain ⟨K,hlo,hhi⟩ := exists_nat_pow_near
    (Real.one_le_rpow x1 (by norm_num : (0:ℝ)≤3/2)) (by norm_num : (1:ℝ)<2)
  let U : ℝ := 2^(K+1)
  have hunit : 2≤U := by
    dsimp [U];rw [pow_succ];nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=K)]
  have h2Q : 8*Q ≤ X^(1/2:ℝ) := by linarith
  have hprod : (8*Q) * X^(3/2:ℝ) ≤ X^2 := by
    calc _ ≤ X^(1/2:ℝ)*X^(3/2:ℝ) := mul_le_mul_of_nonneg_right h2Q (by positivity)
         _ = _ := by rw [← Real.rpow_add x0];norm_num
  have hup : U ≤ 2*X^(3/2:ℝ) := by dsimp [U];rw [pow_succ];linarith
  have hQU : Q*U ≤ (X/2)^2 := by
    have hhq := mul_le_mul_of_nonneg_left hup (by linarith : 0≤Q)
    linarith only [hhq,hprod] -- normalize products below if needed
  have hlog : Real.log (Q*U) ≤ 2*Real.log (X/2) := by
    have he := Real.log_le_log (by positivity : 0<Q*U) hQU
    simpa only [Real.log_pow,Nat.cast_ofNat] using he
  have hlogle := Real.log_le_log (by linarith : 0<X/2) (by linarith : X/2≤X)
  exact ⟨K, hX, Real.one_le_rpow x1 (by norm_num), hd, hunit, hQx.trans hcut,
    hlog, scale_from_lower x0 hh hlow, residual_budget B hX hQ hhi.le (by linarith) hlow habs⟩

def characterMean (B:ℕ) : Prop :=
  ∃C:ℝ,0<C ∧ ∃X₀:ℕ,∀X h:ℕ,
    X₀≤X → 2≤X → 0<h → (h:ℝ)≤(X:ℝ)/2 →
    (((X:ℝ)^(4/9:ℝ)≤(h:ℝ) →
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V42 h y‖^2)≤
        C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^B) ∧
    (∀χ:PrimitiveComplexCharacter,
      (χ.modulus:ℝ)≤(Real.log (X:ℝ))^J →
      (χ.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ) →
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V4q χ h y‖^2)≤
        C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^B))
theorem characters_from_density (B : ℕ) (hnraw : characterRaw J B) (hpraw : principalRaw B) : characterMean J B := by
  obtain ⟨Cn,hCn,Xn,hn⟩ := smoothCharacter J B hnraw
  obtain ⟨Cp,hCp,Xp,hp⟩ := smoothPrincipal B hpraw
  obtain ⟨Dn,hDn,hpn⟩ := largeModulus_V10t
  obtain ⟨Dp,hDp,hpp⟩ := V10s
  obtain ⟨Xa,ha⟩ := Filter.eventually_atTop.1 (eventually_parameters J B)
  let C : ℝ := 2*Cp+2*Cn+24*Dp^2+24*Dn^2+1
  obtain ⟨N,hN⟩ := exists_nat_ge (max (max (max Xn Xp) Xa) 4)
  refine ⟨C,by dsimp [C]; positivity,N,?_⟩
  intro X h hNX hX2 hh hhX
  have hXlarge : max (max (max Xn Xp) Xa) 4≤(X : ℝ) :=
    hN.trans (by exact_mod_cast hNX)
  have hX4 : 4≤(X : ℝ) := (le_max_right _ _).trans hXlarge
  have hXpos : 0<(X : ℝ) := by linarith
  have hXa : Xa≤(X : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hXlarge)
  have hXnp : max Xn Xp≤(X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hXlarge)
  have hXn : Xn≤(X : ℝ) := (le_max_left _ _).trans hXnp
  have hXp : Xp≤(X : ℝ) := (le_max_right _ _).trans hXnp
  have hhr : 0<(h : ℝ) := by exact_mod_cast hh
  have hhXr : (h : ℝ)≤X := by linarith
  have hLX : 1≤Real.log (X : ℝ) := by
    apply (Real.le_log_iff_exp_le hXpos).2
    exact Real.exp_one_lt_three.le.trans (by linarith)
  let M : ℝ := (h : ℝ)^2*(X : ℝ)/(Real.log (X : ℝ))^B
  have hM : 0≤M := by dsimp [M]; positivity
  constructor
  · intro hlower
    have hQpoly : (1 : ℝ)≤(Real.log (X : ℝ))^J := one_le_pow₀ hLX
    obtain ⟨K,p⟩ := ha (X : ℝ) hXa 1 (h : ℝ) (by norm_num) hQpoly hhr
      (by simpa only [one_pow,one_mul] using hlower)
    let δ : ℝ := (X : ℝ)^(1/12 : ℝ)
    let U : ℝ := (2 : ℝ)^(K+1)
    let S := V3b U
    let f : ℝ → ℂ := fun u => ∑ c∈S,Ve u (h : ℝ) c.val.1
    let g : ℝ → ℂ := V3q f δ
    let R : ℝ := δ*Real.log (X : ℝ)+Real.sqrt (X : ℝ)*Real.log (X : ℝ)/δ+
      (X : ℝ)^2*Real.log U/(δ*U)
    have hδp : 0<δ := by dsimp [δ]; linarith [p.delta_ge_one]
    have hlogU : 0≤Real.log U := Real.log_nonneg (by dsimp [U]; linarith [p.height_ge_two])
    have hR : 0≤R := by dsimp [R]; positivity
    have hcont : ContinuousOn f (Set.Icc ((X : ℝ)-δ) (2*(X : ℝ))) :=
      Vab S (fun c => c.val.1) ((X : ℝ)-δ) (2*(X : ℝ)) h
        (by dsimp [δ]; linarith [p.delta_le_half]) hhr.le
    have hg : ContinuousOn g (Set.Icc (X : ℝ) (2*(X : ℝ))) :=
      Vp7 f (X : ℝ) δ hXpos.le hδp.le hcont
    have hmain : (∫ y in (X : ℝ)..2*(X : ℝ),‖g y‖^2)≤Cp*M := by
      have he := hp K (X : ℝ) (h : ℝ) δ hXp hhr hhX hδp p.delta_le_half
        (by simpa only [one_pow] using p.scale)
        (by simpa only [one_mul] using p.height_log)
      apply he.trans_eq
      dsimp [M]
      ring
    have hres : R^2*(X : ℝ)≤12*M := by
      have he : R^2*(X:ℝ) ≤ M := by simpa only [one_pow,one_mul] using p.residual
      linarith
    have hpoint : ∀ y∈Set.Icc (X : ℝ) (2*(X : ℝ)),
        ‖V42 h y+g y‖≤Dp*R := by
      intro y hy
      exact hpp (X : ℝ) y δ U h hX4 hy hhXr p.delta_ge_one p.delta_le_half p.height_ge_two
    have he := V6h.Vmv (V42 h) g (X : ℝ) R M Cp Dp
      hXpos.le hR hDp.le hg hmain hres hpoint
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (2*Cp+24*Dp^2)*M := he
      _ ≤ C*M := mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg Dn]) hM
      _ = _ := by dsimp [M]; ring
  · intro χ hχpoly hlower
    have hQ1 : (1 : ℝ)≤χ.modulus := by exact_mod_cast χ.positive
    obtain ⟨K,p⟩ := ha (X : ℝ) hXa (χ.modulus : ℝ) (h : ℝ) hQ1 hχpoly hhr hlower
    let δ : ℝ := (X : ℝ)^(1/12 : ℝ)
    let U : ℝ := (2 : ℝ)^(K+1)
    let S := (V1 χ).V14 U
    let f : ℝ → ℂ := fun u => ∑ i∈S,Ve u (h : ℝ) ((V1 χ).zeros i)
    let g : ℝ → ℂ := V3q f δ
    let R : ℝ := δ*Real.log (X : ℝ)+Real.sqrt (X : ℝ)*Real.log (X : ℝ)/δ+
      (χ.modulus : ℝ)^2*(X : ℝ)^2*Real.log ((χ.modulus : ℝ)*U)/(δ*U)
    have hδp : 0<δ := by dsimp [δ]; linarith [p.delta_ge_one]
    have hU1 : 1≤U := by dsimp [U]; linarith [p.height_ge_two]
    have hlogU : 0≤Real.log ((χ.modulus : ℝ)*U) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 hU1)
    have hR : 0≤R := by dsimp [R]; positivity
    have hcont : ContinuousOn f (Set.Icc ((X : ℝ)-δ) (2*(X : ℝ))) :=
      Vab S (V1 χ).zeros
        ((X : ℝ)-δ) (2*(X : ℝ)) h (by dsimp [δ]; linarith [p.delta_le_half]) hhr.le
    have hg : ContinuousOn g (Set.Icc (X : ℝ) (2*(X : ℝ))) :=
      Vp7 f (X : ℝ) δ hXpos.le hδp.le hcont
    have hmain : (∫ y in (X : ℝ)..2*(X : ℝ),‖g y‖^2)≤Cn*M := by
      have he := hn χ.modulus K χ.positive (X : ℝ) (h : ℝ) δ hXn hhr hhX hδp
        p.delta_le_half p.half_cutoff p.scale p.height_log χ le_rfl
      apply he.trans_eq
      dsimp [M]
      ring
    have hres : R^2*(X : ℝ)≤12*M := by linarith only [p.residual, hM]
    have hpoint : ∀ y∈Set.Icc (X : ℝ) (2*(X : ℝ)),
        ‖V4q χ h y+g y‖≤Dn*R := by
      intro y hy
      exact hpn χ.modulus χ.positive (X : ℝ) y δ U h hX4 hy hhXr p.delta_ge_one
        p.delta_le_half p.height_ge_two (by
          have hpow : 1 ≤ (X:ℝ)^(4/9:ℝ) :=
            Real.one_le_rpow (by linarith) (by norm_num)
          have hq2 : (χ.modulus:ℝ)^2 ≤ (h:ℝ) :=
            (le_mul_of_one_le_right (sq_nonneg _) hpow).trans hlower
          nlinarith) χ le_rfl
    have he := V6h.Vmv (V4q χ h) g (X : ℝ) R M Cn Dn
      hXpos.le hR hDn.le hg hmain hres hpoint
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (2*Cn+24*Dn^2)*M := he
      _ ≤ C*M := mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg Dp]) hM
      _ = _ := by dsimp [M]; ring

theorem primitive_L1 (A q:ℕ) [NeZero q] (X h:ℕ) (C:ℝ)
    (hC:0≤C) (hlog:1≤Real.log (X:ℝ))
    (hscale:(q:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ))
    (hsmall:(q:ℝ)≤(Real.log (X:ℝ))^J)
    (hprincipal:(∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V42 h y‖^2)≤
      C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^(2*A))
    (hprimitive:∀χ:PrimitiveComplexCharacter,
      (χ.modulus:ℝ)≤(Real.log (X:ℝ))^J →
      (χ.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ) →
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V4q χ h y‖^2)≤
        C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^(2*A)) :
    (∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vbj q h y)≤
      (C+1)*(q.totient:ℝ)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
  have hsingle (χ:DirichletCharacter ℂ q) :
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),
        ‖V3n (V9a h y) (fun k=>(vonMangoldt k:ℂ)) χ.primitiveCharacter‖)≤
        (C+1)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
    by_cases hχ : χ=1
    · subst χ
      simp_rw [V1jt]
      exact V217 (fun r=>(∑k∈Ioc r (r+h),V1n k)-(h:ℂ)) X h A C _ hC (by linarith) hprincipal
    · let p := Vni χ hχ
      have hpq : (p.modulus:ℝ)≤(q:ℝ) := by exact_mod_cast V18g χ hχ
      have hpsmall : (p.modulus:ℝ)≤(Real.log (X:ℝ))^J := hpq.trans hsmall
      have hpscale : (p.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ) := by
        apply le_trans _ hscale
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hpq 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simp_rw [V1ju χ hχ]
      exact V217 (fun r=>∑k∈Ioc r (r+h),Vl p k) X h A C _ hC (by linarith)
        (hprimitive p hpsmall hpscale)
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [V19x]
  apply (sum_le_sum (fun χ _=>hsingle χ)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,hcard]
  ring
set_option maxHeartbeats 1000000 in
theorem progression_L1 (A : ℕ) (H : characterMean J (2*A)) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ (q : ℕ) [NeZero q] (X h : ℕ),
      X₀ ≤ X → 2 ≤ X → 0<h → (h:ℝ)≤(X:ℝ)/2 →
      (q:ℝ)^2*(X:ℝ)^(4/9:ℝ) ≤ (h:ℝ) → (q:ℝ) ≤ (Real.log (X:ℝ))^J →
      (∑ r ∈ Ico X (2*X), V3z.V6v q (Ioc r (r+h))) ≤ C*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
  obtain ⟨C,hC,X₀,hmean⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Vw0 A 1 (by norm_num))
  obtain ⟨P,hP⟩ := eventually_atTop.1
    (V5d.Vqk A 1 (by norm_num))
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (1:ℝ))
  refine ⟨C+3,by positivity,X₀+N+P+M+3,?_⟩
  intro q inst X h hthreshold hX hh hhX hscale hsmall
  have hhXnat : h≤X := by exact_mod_cast (show (h:ℝ)≤(X:ℝ) by linarith)
  rw [V2h.Vdb q h (by omega : X≤2*X)]
  have hX₀ : X₀≤X := by omega
  have hNX : N≤X := by omega
  have hPX : P≤X := by omega
  have hMX : M≤X := by omega
  have hlog : 1≤Real.log (X:ℝ) := by
    have he : Real.exp (1:ℝ)≤(X:ℝ) := hM.le.trans (by exact_mod_cast hMX)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1:ℝ)) he
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hx1 : (1:ℝ)≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hpow : 1≤(X:ℝ)^(4/9:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hqX : q≤X := by
    have hhR : (h:ℝ)≤(X:ℝ) := by exact_mod_cast hhXnat
    have hq2 : (q:ℝ)^2≤(h:ℝ) := (le_mul_of_one_le_right (sq_nonneg _) hpow).trans hscale
    exact_mod_cast (show (q:ℝ)≤(X:ℝ) by nlinarith)
  have hscale1 : (X:ℝ)^(4/9:ℝ)≤(h:ℝ) := by
    apply le_trans _ hscale
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ hq1)
  have hboth := hmean X h hX₀ hX hh hhX
  have hprim := primitive_L1 J A q X h C hC.le hlog hscale hsmall
    (hboth.1 hscale1) hboth.2
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hprimdiv := div_le_div_of_nonneg_right hprim hφ.le
  have he := hN X hNX q (NeZero.pos q) hqX
  have hp := hP X hPX
  simp only [one_mul] at he hp
  have heh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) h)
  have hph := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) h)
  calc
    _ ≤ (∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vaw q h y)+
        2*(h:ℝ)*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ) :=
      V5d.V1cz q X h (by omega) hhXnat
    _ ≤ ((∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vbj q h y)/(q.totient:ℝ)+
        (h:ℝ)*(Real.log (q:ℝ)+2*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ)))+
        2*(h:ℝ)*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ) :=
      (add_le_add) (V17a X h (by omega) hhXnat) le_rfl
    _ ≤ (((C+1)*(q.totient:ℝ)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A)/(q.totient:ℝ)+
        (h:ℝ)*((X:ℝ)/(Real.log (X:ℝ))^A))+
        (h:ℝ)*((X:ℝ)/(Real.log (X:ℝ))^A) := by
      apply add_le_add (add_le_add hprimdiv heh)
      nlinarith only [hph]
    _ = (C+3)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by field_simp; ring

/-- The true zero-density moment, with an arbitrary fixed conductor exponent. -/
theorem characterRaw_true (B : ℕ) : characterRaw J B := by
  obtain ⟨C,hC,Xm,hm⟩ := V93.Full_Vp9 B
  obtain ⟨Xz,hz⟩ := GoldbachPolylogZeroFree.actual_all_zero_gap_polylog (B+6) (J+2)
  refine ⟨C,hC,max (max Xm Xz) (Real.exp 2),?_⟩
  intro Q hQ K X h hX hh hhX hQX hscale hlog F hF
  have hXm : Xm ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXz : Xz ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := (Real.exp_pos 2).trans_le hXe
  have hLX : 2 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hXe
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hheight : (2 : ℝ)^(K+1) ≤ X^2 := by
    have hprod : (Q : ℝ)*(2 : ℝ)^(K+1) ≤ X^2 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).1
      simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
    have he := mul_le_mul_of_nonneg_right hQr (by positivity : 0 ≤ (2 : ℝ)^(K+1))
    nlinarith
  apply hm Q hQ K X h hXm hh hhX hscale hlog F hF _ (fun _ _ => Finset.Subset.refl _)
  intro χ hχ i hi
  have hχQ : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hF χ hχ
  have hχpoly : (χ.modulus : ℝ) ≤ (Real.log X)^(J+2) := by
    apply (hχQ.trans hQX).trans
    have hn : 0 ≤ (Real.log X)^(J+1) := by positivity
    calc
      2*(Real.log X)^(J+1) = (Real.log X)^(J+1)*2 := by ring
      _ ≤ (Real.log X)^(J+1)*Real.log X := mul_le_mul_of_nonneg_left hLX hn
      _ = (Real.log X)^(J+2) := by
        conv_rhs => rw [show J+2 = (J+1)+1 by omega, pow_succ]
  have hγ := ((V1 χ).V2r ((2 : ℝ)^(K+1)) i).mp hi
  exact hz X hXz χ hχpoly i (hγ.trans hheight)

theorem characterMean_true (B : ℕ) : characterMean J B :=
  characters_from_density J B (characterRaw_true J B) (Vqx.Full_Vt4 B)

end
end BeaumontPolylogBoundary

/- Source section: BeaumontSmallModuliBudget.lean -/

namespace BeaumontSmallModuli

end BeaumontSmallModuli

/- Source section: BeaumontSmallModuliPolylog.lean -/

/-!
Small-modulus local Fourier energy for the actual prime logarithmic weight.

The analytic input is the proved short-interval character mean square estimate
in `DynThinWindowExceptions`, valid once q^2 X^(4/9) ≤ h.  The passage to
Fourier energy uses the finite Gallagher inequality from
`LowSkirtFromShortProgressions`.
-/

open Finset Filter MeasureTheory
open scoped BigOperators Topology Interval Classical

namespace BeaumontSmallModuliPolylog
noncomputable section

theorem reducedMax_le_old (q : ℕ) [NeZero q] (I : Finset ℕ) :
    GBSkirtVariance.reducedMax I q ≤ V3z.V6v q I := by
  apply Finset.sup'_le
  intro r _
  split_ifs with hr
  · have he := V3z.V114 I r hr
    change ‖(∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
      GoldbachGRHWindow.primeLog k) -
      (if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0)‖ ≤ _
    rw [if_pos hr]
    exact he
  · exact V3z.Vtd q I

/-- An unconditional dyadic L1 estimate with the public prime-window symbol. -/
theorem progression_L1 (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ (q : ℕ) [NeZero q] (X h : ℕ),
      T ≤ X → 2 ≤ X → 0 < h → (h : ℝ) ≤ (X : ℝ) / 2 →
      (q : ℝ)^2 * (X : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (q : ℝ) ≤ (Real.log (X : ℝ))^J →
      (∑ y ∈ Ico X (2*X), GBSkirtVariance.pointError q h y) ≤
        C * (h : ℝ) * (X : ℝ) / (Real.log (X : ℝ))^A := by
  obtain ⟨C, hC, T, hT⟩ := BeaumontPolylogBoundary.progression_L1 J A
    (BeaumontPolylogBoundary.characterMean_true J (2*A))
  refine ⟨C, hC, T, ?_⟩
  intro q inst X h hTX hX hh hhX hscale hq
  apply le_trans _ (hT q X h hTX hX hh hhX hscale hq)
  apply sum_le_sum
  intro y _
  rw [GBSkirtVariance.pointError, dif_neg (NeZero.ne q)]
  have hi : Icc (y+1) (y+h) = Ioc y (y+h) := by
    ext k
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hi]
  exact reducedMax_le_old q _

/-- A coarse endpoint bound, retaining the true short length h. -/
theorem initial_rows (n Q h : ℕ) (hn : 2 ≤ n) (hh : h ≤ n) :
    (∑ y ∈ range (4*h), GBSkirtVariance.row Q h y) ≤
      4 * (Q : ℝ) * (h : ℝ)^2 * (Real.log (5*(n : ℝ)) + 1) := by
  let B : ℝ := (h : ℝ) * (Real.log (5*(n : ℝ)) + 1)
  have hB : 0 ≤ B := by
    have hp : (1 : ℝ) ≤ 5*(n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 5*n)
    have := Real.log_nonneg hp
    dsimp [B]
    positivity
  have hy' (y : ℕ) (hy : y ∈ range (4*h)) :
      GBSkirtVariance.row Q h y ≤ (Q : ℝ)*B := by
    unfold GBSkirtVariance.row
    apply le_trans (sum_le_sum (g := fun _ => B) ?_) ?_
    · intro q hq
      have hqn : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
      letI : NeZero q := ⟨hqn⟩
      rw [GBSkirtVariance.pointError, dif_neg hqn]
      apply Finset.sup'_le
      intro r _
      split_ifs
      · have hw : GBSkirtVariance.window (5*n) h (y+h) = Icc (y+1) (y+h) := by
          have hy' := mem_range.mp hy
          unfold GBSkirtVariance.window
          congr 1 <;> omega
        have hT := GBSkirtVariance.trivial_window_error (5*n) h (y+h) (by omega) r
        simpa only [hw, Nat.cast_mul, Nat.cast_ofNat] using hT
      · exact hB
    · simp [Nat.card_Icc]
  apply (sum_le_sum hy').trans_eq
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  dsimp [B]
  ring

/-- Complete initial segment bound obtained from dyadic means.  All analytic hypotheses
are the explicit size restrictions of the already proved progression theorem. -/
theorem fullL1_bound (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ,
      2 ≤ n → 0 < h → h ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2 * (n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      GBSkirtVariance.fullL1 n Q h ≤
        4*(Q : ℝ)*(h : ℝ)^2*(Real.log (5*(n : ℝ))+1) +
        2*((n+1 : ℕ) : ℝ)*(C*(Q : ℝ)*(h : ℝ)*3^A/(Real.log (n : ℝ))^A) := by
  obtain ⟨C, hC, T, hT⟩ := progression_L1 J A
  refine ⟨C, hC, T, ?_⟩
  intro n Q h hn hh hhn hTh hcube hscale hQ
  let K : ℝ := C*(Q : ℝ)*(h : ℝ)*3^A/(Real.log (n : ℝ))^A
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 := lt_trans zero_lt_one hn1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlocal (x : ℕ) (hx : 2*h ≤ x) (hxn : x ≤ n) :
      (∑ y ∈ Ico x (2*x), GBSkirtVariance.row Q h y) ≤ (x : ℝ)*K := by
    have hx2 : 2 ≤ x := by omega
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hx1
    have hxnR : (x : ℝ) ≤ n := by exact_mod_cast hxn
    have hhx : 2*(h : ℝ) ≤ x := by exact_mod_cast hx
    have hlog2h : 0 ≤ Real.log (2*(h : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*h))
    have hlogmono : Real.log (2*(h : ℝ)) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) hhx
    have hcubeX : (n : ℝ) ≤ (x : ℝ)^3 :=
      hcube.trans (pow_le_pow_left₀ (by positivity) hhx 3)
    have hlogcompare : Real.log (n : ℝ) ≤ 3*Real.log (x : ℝ) := by
      have he := Real.log_le_log hn0 hcubeX
      simpa only [Real.log_pow, Nat.cast_ofNat] using he
    have hpowcompare := pow_le_pow_left₀ hlogn.le hlogcompare A
    rw [mul_pow] at hpowcompare
    have hsingle (q : ℕ) (hq : q ∈ Icc 1 Q) :
        (∑ y ∈ Ico x (2*x), GBSkirtVariance.pointError q h y) ≤
          C*(h : ℝ)*(x : ℝ)*3^A/(Real.log (n : ℝ))^A := by
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      letI : NeZero q := ⟨by omega⟩
      have hscaleq : (q : ℝ)^2*(x : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) := by
        apply le_trans _ hscale
        gcongr
      have hqlog : (q : ℝ) ≤ (Real.log (x : ℝ))^J := by
        apply (show (q : ℝ) ≤ Q by exact_mod_cast hqQ).trans
        exact hQ.trans (pow_le_pow_left₀ hlog2h hlogmono J)
      have hp := hT q x h (hTh.trans hx) hx2 hh (by linarith) hscaleq hqlog
      apply hp.trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hpowcompare
        (by positivity : 0 ≤ C*(h : ℝ)*(x : ℝ))]
    unfold GBSkirtVariance.row
    rw [sum_comm]
    apply (sum_le_sum hsingle).trans_eq
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc]
    dsimp [K]
    ring
  have hc := GBSkirtVariance.dyadic_cover (GBSkirtVariance.row Q h)
    (GBSkirtVariance.row_nonneg Q h) n (2*h) (by omega) K hK hlocal
  rw [GBSkirtVariance.fullL1_rows]
  apply hc.trans
  exact add_le_add (by
    simpa only [show 2*(2*h) = 4*h by omega] using (initial_rows n Q h hn hhn)) le_rfl

def denominatorError (q n : ℕ) (δ : ℝ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ a : ZMod q, ∫ β in (-δ)..δ,
      ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2

def totalError (n Q : ℕ) (δ : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 Q, denominatorError q n δ

theorem totalError_le_variance (n Q h : ℕ) (δ : ℝ)
    (hh : 0 < h) (hd : 0 ≤ δ) (hwidth : 6*(h : ℝ)*δ ≤ 1) :
    (h : ℝ)^2/4 * totalError n Q δ ≤ GBSkirtVariance.variance n Q h := by
  unfold totalError GBSkirtVariance.variance
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have hqn : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
  letI : NeZero q := ⟨hqn⟩
  rw [denominatorError, dif_neg hqn, GBSkirtVariance.mass, dif_neg hqn]
  exact GBSkirtVariance.denominator_bound n h δ hh hd hwidth

/-- Actual local Fourier mean square, uniformly for every rational center in
the indicated modulus range.  The displayed error consists of the short
endpoint contribution and a logarithmically saving bulk contribution. -/
theorem totalError_bound (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ, ∀ δ : ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      0 ≤ δ → 6*(h : ℝ)*δ ≤ 1 →
      (h : ℝ)^2/4 * totalError n Q δ ≤
        (Q : ℝ)^2*((h : ℝ)*(Real.log (n : ℝ)+1))*
          (4*(Q : ℝ)*(h : ℝ)^2*(Real.log (5*(n : ℝ))+1) +
            2*((n+1 : ℕ) : ℝ)*(C*(Q : ℝ)*(h : ℝ)*3^A/(Real.log (n : ℝ))^A) +
            (Q : ℝ)*2*(h : ℝ)^2*(Real.log (n : ℝ)+1)) +
        (Q : ℝ)^2*((n+1+h : ℕ) : ℝ)*(Real.log (n : ℝ))^2 := by
  obtain ⟨C, hC, T, hT⟩ := fullL1_bound J A
  refine ⟨C, hC, T, ?_⟩
  intro n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw
  have hfull := hT n Q h hn hh hhn hTh hcube hscale hQ
  have hclipped := (GBSkirtVariance.clipped_to_full n Q h hn hhn).trans
    (add_le_add hfull le_rfl)
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  apply (totalError_le_variance n Q h δ hh hd hw).trans
  apply (GBSkirtVariance.variance_of_L1 n Q h hn hQn).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hclipped (by positivity)) le_rfl

end
end BeaumontSmallModuliPolylog

/- Source section: BeaumontSmallModuliBand.lean -/

open Finset Filter MeasureTheory
open scoped BigOperators Topology Interval Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace BeaumontSmallModuliBand
noncomputable section

private theorem norm_sub_sq_le (z w : ℂ) : ‖z-w‖^2 ≤ 2*‖z‖^2+2*‖w‖^2 := by
  have hp := pow_le_pow_left₀ (norm_nonneg (z-w)) (norm_sub_le z w) 2
  nlinarith only [hp, sq_nonneg (‖z‖-‖w‖)]

theorem integral_sub_sq_le (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ β in (-δ)..δ, ‖f β-g β‖^2) ≤
      2*(∫ β in (-δ)..δ, ‖f β‖^2) + 2*(∫ β in (-δ)..δ, ‖g β‖^2) := by
  have hfi : IntervalIntegrable (fun β => ‖f β‖^2) volume (-δ) δ :=
    (hf.norm.pow 2).intervalIntegrable (μ := volume) (-δ) δ
  have hgi : IntervalIntegrable (fun β => ‖g β‖^2) volume (-δ) δ :=
    (hg.norm.pow 2).intervalIntegrable (μ := volume) (-δ) δ
  calc
    _ ≤ ∫ β in (-δ)..δ, 2*‖f β‖^2+2*‖g β‖^2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (((hf.sub hg).norm.pow 2).intervalIntegrable _ _) ((hfi.const_mul 2).add (hgi.const_mul 2))
      intro β _
      exact norm_sub_sq_le _ _
    _ = _ := by
      rw [intervalIntegral.integral_add (hfi.const_mul 2) (hgi.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

def denominatorBandError (q L D : ℕ) (δ : ℝ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ a : ZMod q, ∫ β in (-δ)..δ,
      ‖GoldbachWindow.poly (L+D+2) (GoldbachGRHAnalytic.errorCoeff a) β -
        GoldbachWindow.poly (L+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2

def totalBandError (L D Q : ℕ) (δ : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 Q, denominatorBandError q L D δ

theorem denominatorBandError_le (q L D : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    denominatorBandError q L D δ ≤
      2*BeaumontSmallModuliPolylog.denominatorError q (L+D+1) δ +
      2*BeaumontSmallModuliPolylog.denominatorError q L δ := by
  by_cases hq : q = 0
  · simp [denominatorBandError, BeaumontSmallModuliPolylog.denominatorError, hq]
  letI : NeZero q := ⟨hq⟩
  rw [denominatorBandError, dif_neg hq,
    BeaumontSmallModuliPolylog.denominatorError, dif_neg hq,
    BeaumontSmallModuliPolylog.denominatorError, dif_neg hq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro a _
  exact integral_sub_sq_le _ _
    (by unfold GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop)
    (by unfold GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop) δ hδ

theorem totalBandError_le (L D Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    totalBandError L D Q δ ≤
      2*BeaumontSmallModuliPolylog.totalError (L+D+1) Q δ +
      2*BeaumontSmallModuliPolylog.totalError L Q δ := by
  unfold totalBandError BeaumontSmallModuliPolylog.totalError
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum fun q _ => denominatorBandError_le q L D δ hδ

theorem additiveModel_eq_unitMean (q a : ℕ) [NeZero q] :
    GoldbachGRHWindow.additiveModel q (a : ZMod q) = GoldbachMajorArc.unitMean q a := by
  rw [GoldbachGRHWindow.additiveModel_eq_reduced_sum]
  unfold GoldbachMajorArc.unitMean
  congr 1
  apply sum_congr rfl
  intro r _
  unfold GoldbachMajorArc.phase
  congr 2
  ring

theorem band_error_eq (q a L D : ℕ) [NeZero q] (β : ℝ) :
    GoldbachWindow.poly (L+D+2) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β -
      GoldbachWindow.poly (L+1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β =
        BulkCircle.S L D ((a : ℝ)/q+β) - GoldbachMajorArc.unitMean q a*BulkCircle.U L D β := by
  have hlen : L+D+2 = (L+D+1)+1 := by omega
  rw [hlen, GoldbachGRHAnalytic.shifted_error_eq,
    GoldbachGRHAnalytic.shifted_error_eq, additiveModel_eq_unitMean]
  have hk (n : ℕ) : GoldbachGRHKernel.kernel n β = GoldbachMajorArc.kernel n β := by
    unfold GoldbachGRHKernel.kernel GoldbachWindow.poly GoldbachMajorArc.kernel
    simp only [one_mul]
    rfl
  rw [hk, hk]
  change (GoldbachMajorArc.primeSum (L+D+1) ((a : ℝ)/q+β) -
      GoldbachMajorArc.unitMean q a*GoldbachMajorArc.kernel (L+D+1) β) -
    (GoldbachMajorArc.primeSum L ((a : ℝ)/q+β) -
      GoldbachMajorArc.unitMean q a*GoldbachMajorArc.kernel L β) = _
  unfold BulkCircle.S BulkCircle.U
  ring

end
end BeaumontSmallModuliBand

/- Source section: BeaumontLowModel.lean -/

open Finset Filter MeasureTheory
open scoped Topology Interval Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace BeaumontLowModel
noncomputable section

def mass (L D q a : ℕ) (s : Set ℝ) : ℝ :=
  ∫ β in s, ‖GoldbachMajorArc.unitMean q a * BulkCircle.U L D β‖^2

theorem kernel_eq_old (D : ℕ) (β : ℝ) :
    GoldbachMajorArc.kernel D β = GoldbachGRHKernel.kernel D β := by
  unfold GoldbachGRHKernel.kernel GoldbachWindow.poly GoldbachMajorArc.kernel
  simp only [one_mul]
  rfl

theorem mass_eq (L D q a : ℕ) (s : Set ℝ) :
    mass L D q a s = ‖GoldbachMajorArc.unitMean q a‖^2 *
      ∫ β in s, ‖GoldbachGRHKernel.kernel D β‖^2 := by
  have he (β : ℝ) : ‖GoldbachMajorArc.unitMean q a * BulkCircle.U L D β‖^2 =
      ‖GoldbachMajorArc.unitMean q a‖^2 * ‖GoldbachGRHKernel.kernel D β‖^2 := by
    rw [BulkCircle.shifted_kernel, norm_mul, norm_mul, BulkCircle.norm_phase,
      one_mul, mul_pow, kernel_eq_old]
  unfold mass
  simp_rw [he]
  exact MeasureTheory.integral_const_mul _ _

theorem centered_kernel_mass (D : ℕ) :
    (∫ β in Set.Icc (-(1/2) : ℝ) (1/2), ‖GoldbachGRHKernel.kernel D β‖^2) = (D : ℝ)+1 := by
  let F : ℝ → ℝ := fun β => ‖GoldbachGRHKernel.kernel D β‖^2
  have hp : Function.Periodic F 1 := by
    intro β
    simp only [F, GoldbachGRHKernel.kernel_periodic D β]
  have hi := hp.intervalIntegral_add_eq (-(1/2)) 0
  norm_num only [show (-(1/2) : ℝ)+1 = 1/2 by norm_num, zero_add] at hi
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2)]
  exact hi.trans (GoldbachGRHKernel.full_parseval D)

theorem kernel_mass_le (D : ℕ) (s : Set ℝ)
    (hs : s ⊆ Set.Icc (-(1/2) : ℝ) (1/2)) :
    (∫ β in s, ‖GoldbachGRHKernel.kernel D β‖^2) ≤ (D : ℝ)+1 := by
  rw [← centered_kernel_mass D]
  apply setIntegral_mono_set
    (((GoldbachGRHKernel.kernel_continuous D).norm.pow 2).integrableOn_Icc)
    (Eventually.of_forall fun _ => sq_nonneg _)
  exact Eventually.of_forall hs

theorem kernel_tail_le (D : ℕ) (s : Set ℝ) (r : ℝ) (hr : 0 < r) (hrhalf : r ≤ 1/2)
    (hs : s ⊆ Set.Icc (-(1/2) : ℝ) (1/2))
    (hcut : ∀ β ∈ s, r < |β|) :
    (∫ β in s, ‖GoldbachGRHKernel.kernel D β‖^2) ≤ 1/(2*r) := by
  let F : ℝ → ℝ := fun β => ‖GoldbachGRHKernel.kernel D β‖^2
  let A : Set ℝ := Set.Icc (-(1/2) : ℝ) (1/2)
  let B : Set ℝ := Set.Icc (-r) r
  have hF : Continuous F := (GoldbachGRHKernel.kernel_continuous D).norm.pow 2
  have hBA : B ⊆ A := Set.Icc_subset_Icc (neg_le_neg hrhalf) hrhalf
  have hsub : s ⊆ A \ B := by
    intro β hβ
    refine ⟨hs hβ, ?_⟩
    intro hb
    have hb' : |β| ≤ r := abs_le.mpr hb
    exact (not_lt_of_ge hb') (hcut β hβ)
  have hinner : (∫ β in B, F β) = GoldbachGRHKernel.mass D r := by
    rw [GoldbachGRHKernel.mass, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
  have hfull : (∫ β in A, F β) = (D : ℝ)+1 := centered_kernel_mass D
  have ht : (∫ β in A \ B, F β) ≤ 1/(2*r) := by
    rw [setIntegral_sdiff measurableSet_Icc hF.integrableOn_Icc hBA, hinner, hfull]
    exact (GoldbachGRHKernel.mass_loss D hr hrhalf).2
  apply le_trans _ ht
  apply setIntegral_mono_set (hF.integrableOn_Icc.mono_set Set.sdiff_subset)
    (Eventually.of_forall fun _ => sq_nonneg _)
  exact Eventually.of_forall hsub

theorem mean_sq_le (q a : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖^2 ≤ 4/(q : ℝ) := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (ThinRamanujan.unitMean_sqrt q a hq hc) 2
  apply he.trans_eq
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  norm_num

/-- On one low-denominator packet, its principal model contributes at most
O(D/R) outside the major arcs of cutoff R, including packets with q > R. -/
theorem model_minor_mass_le (L D q a R : ℕ) (hq : 0 < q) (hc : a.Coprime q)
    (hR : 0 < R) (hDR : 2*R ≤ D) (s : Set ℝ)
    (hs : s ⊆ Set.Icc (-(1/2) : ℝ) (1/2))
    (hcut : q ≤ R → ∀ β ∈ s, (R : ℝ)/((q : ℝ)*(D : ℝ)) < |β|) :
    mass L D q a s ≤ 4*((D : ℝ)+1)/(R : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hnon : 0 ≤ ∫ β in s, ‖GoldbachGRHKernel.kernel D β‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [mass_eq]
  by_cases hqR : q ≤ R
  · let r : ℝ := (R : ℝ)/((q : ℝ)*(D : ℝ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hrhalf : r ≤ 1/2 := by
      dsimp [r]
      apply (div_le_iff₀ (mul_pos hq0 hD0)).2
      have hDR' : 2*(R : ℝ) ≤ D := by exact_mod_cast hDR
      nlinarith only [hDR', mul_le_mul_of_nonneg_right hq1 hD0.le]
    have ht := kernel_tail_le D s r hr hrhalf hs (hcut hqR)
    have hm := mul_le_mul (mean_sq_le q a hq hc) ht hnon (by positivity : 0 ≤ 4/(q : ℝ))
    apply hm.trans
    have he : (4/(q : ℝ))*(1/(2*r)) = 2*(D : ℝ)/(R : ℝ) := by
      dsimp [r]
      field_simp
      ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hR0.le
    nlinarith only [Nat.cast_nonneg (α := ℝ) D]
  · have hRq : (R : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hqR))
    have hm := mul_le_mul (mean_sq_le q a hq hc) (kernel_mass_le D s hs)
      hnon (by positivity : 0 ≤ 4/(q : ℝ))
    apply hm.trans
    calc
      _ ≤ (4/(R : ℝ))*((D : ℝ)+1) := by gcongr
      _ = _ := by ring

end
end BeaumontLowModel

/- Source section: BeaumontLowPacket.lean -/

open Finset Filter MeasureTheory
open scoped Topology Interval BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace BeaumontLowPacket
noncomputable section

theorem band_denominator_nonneg (q L D : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ BeaumontSmallModuliBand.denominatorBandError q L D δ := by
  unfold BeaumontSmallModuliBand.denominatorBandError
  split_ifs
  · exact le_rfl
  · apply sum_nonneg
    intro a _
    exact intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _

theorem one_band_error_le (q a L D P : ℕ) (hq : 0 < q) (hqP : q ≤ P)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ β in (-δ)..δ, ‖BulkCircle.S L D ((a : ℝ)/q+β) -
      GoldbachMajorArc.unitMean q a*BulkCircle.U L D β‖^2) ≤
      BeaumontSmallModuliBand.totalBandError L D P δ := by
  letI : NeZero q := ⟨by omega⟩
  have hqmem : q ∈ Icc 1 P := mem_Icc.mpr ⟨hq, hqP⟩
  have hrow : BeaumontSmallModuliBand.denominatorBandError q L D δ ≤
      BeaumontSmallModuliBand.totalBandError L D P δ := by
    exact single_le_sum (fun r _ => band_denominator_nonneg r L D δ hδ) hqmem
  apply le_trans _ hrow
  rw [BeaumontSmallModuliBand.denominatorBandError, dif_neg (NeZero.ne q)]
  have hsingle := Finset.single_le_sum
    (fun b (_ : b ∈ (univ : Finset (ZMod q))) =>
      intervalIntegral.integral_nonneg_of_forall (μ := volume) (by linarith : -δ ≤ δ)
        (fun β => sq_nonneg
          (‖GoldbachWindow.poly (L+D+2) (GoldbachGRHAnalytic.errorCoeff b) β -
            GoldbachWindow.poly (L+1) (GoldbachGRHAnalytic.errorCoeff b) β‖)))
    (mem_univ (a : ZMod q))
  convert hsingle using 1
  apply intervalIntegral.integral_congr
  intro β _
  dsimp only
  rw [BeaumontSmallModuliBand.band_error_eq]

private theorem normsq_le_error (z w : ℂ) : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
  have h := norm_add_le (z-w) w
  rw [sub_add_cancel] at h
  have hp := pow_le_pow_left₀ (norm_nonneg z) h 2
  nlinarith only [hp, sq_nonneg (‖z-w‖-‖w‖)]

/-- A complete local prime-energy bound on one rational packet.  The mask is
the complement of the actual major arcs, and the prime spectrum is the actual
central band, with no prime-power replacement. -/
theorem packet_minor_energy (L D q a R P : ℕ)
    (hq : 0 < q) (hqP : q ≤ P) (ha : a ≤ q) (hc : a.Coprime q)
    (hR : 0 < R) (hDR : 2*R ≤ D) (δ : ℝ) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (B : Set ℝ) (hB : B ⊆ Set.Icc (-δ) δ)
    (hminor : ∀ β ∈ B, (a : ℝ)/q+β ∉ GoldbachBlockGeometry.arcs R D) :
    (∫ β in B, ‖BulkCircle.S L D ((a : ℝ)/q+β)‖^2) ≤
      2*BeaumontSmallModuliBand.totalBandError L D P δ + 8*((D : ℝ)+1)/(R : ℝ) := by
  let F : ℝ → ℂ := fun β => BulkCircle.S L D ((a : ℝ)/q+β)
  let M : ℝ → ℂ := fun β => GoldbachMajorArc.unitMean q a*BulkCircle.U L D β
  have hF : Continuous F := by
    unfold F BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hM : Continuous M := by
    unfold M BulkCircle.U GoldbachMajorArc.kernel GoldbachMajorArc.phase
    fun_prop
  have hiF : IntegrableOn (fun β => ‖F β‖^2) B volume :=
    ((hF.norm.pow 2).integrableOn_Icc).mono_set hB
  have hiM : IntegrableOn (fun β => ‖M β‖^2) B volume :=
    ((hM.norm.pow 2).integrableOn_Icc).mono_set hB
  have hiE : IntegrableOn (fun β => ‖F β-M β‖^2) B volume :=
    (((hF.sub hM).norm.pow 2).integrableOn_Icc).mono_set hB
  have hpoint : ∀ β : ℝ, ‖F β‖^2 ≤ 2*‖F β-M β‖^2+2*‖M β‖^2 :=
    fun β => normsq_le_error _ _
  have hcharge := MeasureTheory.integral_mono hiF ((hiE.const_mul 2).add (hiM.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hcharge
  rw [MeasureTheory.integral_add (hiE.const_mul 2) (hiM.const_mul 2),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hcharge
  have herror : (∫ β in B, ‖F β-M β‖^2) ≤
      BeaumontSmallModuliBand.totalBandError L D P δ := by
    apply le_trans _ (one_band_error_le q a L D P hq hqP δ hδ)
    rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set ((hF.sub hM).norm.pow 2 |>.integrableOn_Icc)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hB)
  have hhalf : B ⊆ Set.Icc (-(1/2) : ℝ) (1/2) :=
    hB.trans (Set.Icc_subset_Icc (neg_le_neg hδhalf) hδhalf)
  have hmodel := BeaumontLowModel.model_minor_mass_le L D q a R hq hc hR hDR B hhalf (by
    intro hqR β hβ
    by_contra hfail
    have hbound : |β| ≤ (R : ℝ)/((q : ℝ)*(D : ℝ)) := le_of_not_gt hfail
    apply hminor β hβ
    refine ⟨q, a, hq, hqR, ha, hc, ?_⟩
    change |(a : ℝ)/q+β-(a : ℝ)/q| ≤ (R : ℝ)/((q : ℝ)*(D : ℝ))
    simpa only [add_sub_cancel_left] using hbound)
  change (∫ β in B, ‖M β‖^2) ≤ 4*((D : ℝ)+1)/(R : ℝ) at hmodel
  change (∫ β in B, ‖F β‖^2) ≤ _
  calc
    _ ≤ 2*(∫ β in B, ‖F β-M β‖^2) + 2*(∫ β in B, ‖M β‖^2) := hcharge
    _ ≤ 2*BeaumontSmallModuliBand.totalBandError L D P δ + 2*(4*((D : ℝ)+1)/(R : ℝ)) :=
      id <| add_le_add (mul_le_mul_of_nonneg_left herror (by norm_num))
        (mul_le_mul_of_nonneg_left hmodel (by norm_num))
    _ = _ := by ring

/-- The preceding packet estimate in the original frequency variable, ready
to be used on a mesh cell. -/
theorem cell_minor_energy (L D q a R P : ℕ)
    (hq : 0 < q) (hqP : q ≤ P) (ha : a ≤ q) (hc : a.Coprime q)
    (hR : 0 < R) (hDR : 2*R ≤ D) (δ l u : ℝ)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2) (hlu : l ≤ u)
    (hl : (a : ℝ)/q-δ ≤ l) (hu : u ≤ (a : ℝ)/q+δ) :
    (∫ t in l..u, (GoldbachBlockGeometry.arcs R D)ᶜ.indicator
      (fun t => ‖BulkCircle.S L D t‖^2) t) ≤
      4*(BeaumontSmallModuliPolylog.totalError (L+D+1) P δ +
        BeaumontSmallModuliPolylog.totalError L P δ) + 8*((D : ℝ)+1)/(R : ℝ) := by
  let c : ℝ := (a : ℝ)/q
  let W : Set ℝ := (GoldbachBlockGeometry.arcs R D)ᶜ
  let V : Set ℝ := (fun β : ℝ => c+β) ⁻¹' W
  let B : Set ℝ := Set.Ioc (l-c) (u-c) ∩ V
  have hW : MeasurableSet W :=
    (GoldbachEstermann.measurable_block_arcs R D).compl
  have hV : MeasurableSet V := hW.preimage (continuous_const.add continuous_id).measurable
  have hB : B ⊆ Set.Icc (-δ) δ := by
    intro β hβ
    have hb := hβ.1
    change l-c < β ∧ β ≤ u-c at hb
    change c-δ ≤ l at hl
    change u ≤ c+δ at hu
    constructor <;> linarith
  have hminor : ∀ β ∈ B, c+β ∉ GoldbachBlockGeometry.arcs R D := by
    intro β hβ
    exact hβ.2
  have he : (∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t) =
      ∫ β in B, ‖BulkCircle.S L D (c+β)‖^2 := by
    have hs := intervalIntegral.integral_comp_add_left
      (f := W.indicator (fun t => ‖BulkCircle.S L D t‖^2)) (a := l-c) (b := u-c) c
    have hs' : (∫ β in (l-c)..(u-c), W.indicator (fun t => ‖BulkCircle.S L D t‖^2) (c+β)) =
        ∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t := by
      simpa only [show c+(l-c) = l by ring, show c+(u-c) = u by ring] using hs
    rw [← hs', intervalIntegral.integral_of_le (sub_le_sub_right hlu c)]
    change (∫ β in Set.Ioc (l-c) (u-c), V.indicator (fun β => ‖BulkCircle.S L D (c+β)‖^2) β) = _
    rw [MeasureTheory.integral_indicator hV, Measure.restrict_restrict hV]
    simp only [B, Set.inter_comm]
  change (∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t) ≤ _
  rw [he]
  have hp := packet_minor_energy L D q a R P hq hqP ha hc hR hDR δ hδ hδhalf B hB hminor
  have hb := BeaumontSmallModuliBand.totalBandError_le L D P δ hδ
  apply hp.trans
  calc
    _ ≤ 2*(2*BeaumontSmallModuliPolylog.totalError (L+D+1) P δ +
        2*BeaumontSmallModuliPolylog.totalError L P δ) + 8*((D : ℝ)+1)/(R : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl
    _ = _ := by ring

end
end BeaumontLowPacket

end

/- Source: BeaumontParameters.lean -/
section

/-! Common parameters and their elementary eventual growth properties. -/

open Filter
open scoped Topology

namespace GoldbachBeaumontParameters

def scale (X : ℕ) : ℕ := 3*X
def logScale (X : ℕ) : ℕ := Nat.log 2 (3*X+2)
def window (X : ℕ) : ℕ := Nat.sqrt X
def denominatorCutoff (X : ℕ) : ℕ := logScale X ^ 1000
def approximationBound (X : ℕ) : ℕ := window X / logScale X ^ 2000
def physicalWindow (X : ℕ) : ℕ := window X / 24
def progressionWindow (X : ℕ) : ℕ := approximationBound X / 24
def lowerFactor (X : ℕ) : ℕ := logScale X ^ 101
def upperFactor (X : ℕ) : ℕ := physicalWindow X / logScale X ^ 100

theorem logScale_pos (X : ℕ) : 0 < logScale X :=
  Nat.log_pos (by decide) (by omega)

theorem logScale_tendsto : Tendsto logScale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b:ℕ)] with X hX
  exact Nat.le_log_of_pow_le (by decide) (by omega)

theorem logScale_le_four_log {X : ℕ} (hX : 4 ≤ X) :
    (logScale X : ℝ) ≤ 4*Real.log X := by
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have harg : 0 < ((3*X+2:ℕ):ℝ) := by positivity
  have hlog := Real.natLog_le_logb (3*X+2) 2
  simp only [Nat.cast_ofNat,Real.logb] at hlog
  have hL : 0 ≤ Real.log ((3*X+2:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1≤3*X+2))
  have htwo := Real.log_two_gt_d9
  have hhalf : Real.log ((3*X+2:ℕ):ℝ)/Real.log 2 ≤
      2*Real.log ((3*X+2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg hL (show 0 ≤ 2*Real.log 2-1 by linarith)]
  have hargle : ((3*X+2:ℕ):ℝ) ≤ (X:ℝ)^2 := by
    have hXr : (4:ℝ) ≤ X := by exact_mod_cast hX
    push_cast
    nlinarith
  have hsq := Real.log_le_log harg hargle
  rw [Real.log_pow] at hsq
  norm_num1 at hsq
  exact (hlog.trans hhalf).trans (by linarith)

theorem eventually_mul_logScale_power_le_rpow (C : ℝ) (hC : 0 ≤ C)
    (k : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, C*(logScale X : ℝ)^k ≤ (X:ℝ)^s := by
  have ht : Tendsto (fun X : ℕ => (Real.log (X:ℝ))^k/(X:ℝ)^s) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hm := ht.const_mul (C*4^k)
  simp only [mul_zero] at hm
  filter_upwards [hm.eventually_lt_const zero_lt_one, eventually_ge_atTop (4:ℕ)]
    with X hsmall hX
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hxsp : 0 < (X:ℝ)^s := Real.rpow_pos_of_pos hXp _
  have hcap := pow_le_pow_left₀ (Nat.cast_nonneg (logScale X))
    (logScale_le_four_log hX) k
  rw [mul_pow] at hcap
  have hsmall' : C*4^k*(Real.log (X:ℝ))^k < (X:ℝ)^s := by
    apply (div_lt_one hxsp).mp
    simpa only [mul_div_assoc] using hsmall
  exact (mul_le_mul_of_nonneg_left hcap hC).trans
    (by nlinarith only [hsmall'])

theorem eventually_logScale_power_le (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, logScale X ^ k ≤ X := by
  filter_upwards [eventually_mul_logScale_power_le_rpow 1 (by norm_num) k 1 (by norm_num)]
    with X hX
  norm_num only [one_mul, Real.rpow_one] at hX
  exact_mod_cast hX

theorem natural_log_margin {X : ℕ} (hX : 0 < X) (hg : 32 ≤ logScale X) :
    1 + Real.log (64*(scale X:ℝ)) ≤ (logScale X:ℝ) := by
  have hN : 0 < (scale X:ℝ) := by dsimp [scale]; positivity
  have hp : scale X < 2^(logScale X+1) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) (3*X+2)
    dsimp [scale,logScale] at *
    omega
  have hlog := Real.log_le_log hN (by exact_mod_cast hp.le : (scale X:ℝ) ≤ (2:ℝ)^(logScale X+1))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h64 : Real.log (64:ℝ) = 6*Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num : (64:ℝ)≠0) hN.ne', h64]
  have htwo : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have hgr : (32:ℝ) ≤ logScale X := by exact_mod_cast hg
  have hm := mul_le_mul_of_nonneg_left htwo (show 0 ≤ (logScale X:ℝ)+7 by positivity)
  nlinarith

end GoldbachBeaumontParameters
end

/- Source: BeaumontLowGrowth.lean -/
section

open Filter
open scoped Topology

namespace BeaumontLowScales
open GoldbachBeaumontParameters

lemma real_le_nat_div (a b : ℕ) (t : ℝ) (hb : 0 < b) (ht : 1 ≤ t)
    (hab : 2*(b : ℝ)*t ≤ (a : ℝ)) : t ≤ ((a/b : ℕ) : ℝ) := by
  have hfloor : (a : ℝ) < (b : ℝ)*(((a/b : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ a hb
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have htwot : 2*t < ((a/b : ℕ) : ℝ)+1 :=
    (mul_lt_mul_iff_right₀ hbr).mp (by nlinarith only [hab,hfloor])
  linarith

lemma window_root_bounds {X : ℕ} (hX : 1 ≤ X) :
    (window X : ℝ) ≤ (X : ℝ)^(1/2 : ℝ) ∧
    (X : ℝ)^(1/2 : ℝ) ≤ 2*(window X : ℝ) := by
  have hH : 1 ≤ window X := Nat.le_sqrt'.mpr (by simpa using hX)
  have hHr : (1 : ℝ) ≤ window X := by exact_mod_cast hH
  have hsq : (window X : ℝ)^2 ≤ (X : ℝ) := by
    exact_mod_cast Nat.sqrt_le' X
  have hsq' : (X : ℝ) < ((window X : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' X
  have hroot := Real.sq_sqrt (Nat.cast_nonneg X)
  have hroot0 := Real.sqrt_nonneg (X : ℝ)
  rw [← Real.sqrt_eq_rpow]
  constructor <;> nlinarith

theorem eventually_divided_window_power (k : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ)^(17/36 : ℝ) ≤ ((window X/(logScale X^k*24) : ℕ) : ℝ) := by
  filter_upwards [eventually_mul_logScale_power_le_rpow 96 (by norm_num)
      k (1/36) (by norm_num), eventually_ge_atTop (1 : ℕ)] with X hsmall hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have ht : 1 ≤ (X : ℝ)^(17/36 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have hg : 0 < logScale X := logScale_pos X
  have hg0 : 0 ≤ (logScale X : ℝ) := by positivity
  have hcap := mul_le_mul_of_nonneg_right hsmall
    (Real.rpow_nonneg hXp.le (17/36 : ℝ))
  rw [← Real.rpow_add hXp] at hcap
  norm_num only [show (1/36 : ℝ)+17/36 = 1/2 by norm_num] at hcap
  have hroot := (window_root_bounds hX).2
  apply real_le_nat_div (window X) (logScale X ^ k * 24)
    ((X : ℝ)^(17/36 : ℝ)) (by positivity) ht (by
      push_cast
      nlinarith only [hcap,hroot])

theorem eventually_progression_power :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ)^(17/36 : ℝ) ≤ (progressionWindow X : ℝ) := by
  simpa only [progressionWindow, approximationBound, Nat.div_div_eq_div_mul] using
    eventually_divided_window_power 2000

end BeaumontLowScales
end

/- Source: BeaumontLowScales.lean -/
section

/-! Specialization of the actual small-modulus error estimate to the common
square-root-window parameters. All estimates are uniform in the two endpoints
of the central prime band. -/

open Filter MeasureTheory
open scoped Topology Interval

namespace BeaumontLowScales

open GoldbachBeaumontParameters

lemma prefix_log_bounds {X n : ℕ} (hX : 100 ≤ X)
    (hg : 32 ≤ logScale X) (hnlo : scale X ≤ 10*n) (hnhi : n ≤ scale X) :
    (logScale X : ℝ) ≤ 8*Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ (logScale X : ℝ) := by
  have hn : 10 ≤ n := by dsimp [scale] at hnlo; omega
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hnX : (X : ℝ) ≤ (n : ℝ)^2 := by
    have hnr : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 3*(X : ℝ) ≤ 10*(n : ℝ) := by exact_mod_cast hnlo
    nlinarith
  have hl := Real.log_le_log hXr hnX
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hglog := logScale_le_four_log (by omega : 4 ≤ X)
  have hupper := natural_log_margin (by omega : 0 < X) hg
  have hn64 : (n : ℝ) ≤ 64*(scale X : ℝ) := by
    have hh : (n : ℝ) ≤ (scale X : ℝ) := by exact_mod_cast hnhi
    have : (0 : ℝ) ≤ scale X := by positivity
    linarith
  have hlogupper := Real.log_le_log hnp hn64
  exact ⟨by linarith, by linarith⟩

end BeaumontLowScales

end

/- Source: BeaumontBilinearWindow.lean -/
section

/-!
Finite geometric and bilinear estimates adapted from the accepted
Conjectures.Goldbach.TypeIiSpacingBound module, main revision 272d7a3.
The short moving-window correlation estimates below are new.
-/

open scoped BigOperators ComplexConjugate

namespace GoldbachBeaumontBilinear

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def cap (H : ℕ) (x : ℝ) : ℝ :=
  if E x = 1 then (H : ℝ) else min (H : ℝ) (2 / ‖1 - E x‖)

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp

lemma E_pow (x : ℝ) (m : ℕ) : E x ^ m = E ((m : ℝ) * x) := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [pow_succ, ih, ← E_add]
    congr 1
    push_cast
    ring

lemma E_sub_conj (x y : ℝ) : E (x - y) = E x * conj (E y) := by
  simp only [E, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma cap_nonneg (H : ℕ) (x : ℝ) : 0 ≤ cap H x := by
  unfold cap
  split_ifs
  · positivity
  · exact le_min (Nat.cast_nonneg _) (div_nonneg (by norm_num) (norm_nonneg _))

lemma sum_Ico_pow_eq_shift (M L : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.Ico M (M + L), z ^ j = z ^ M * ∑ j ∈ Finset.range L, z ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => j - M) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨M + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [← pow_add, Nat.add_sub_of_le hj.1]

lemma norm_sum_range_pow_le (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖∑ j ∈ Finset.range L, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hz1, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

lemma sum_Ico_E_le_cap (M L H : ℕ) (x : ℝ) (hLH : L ≤ H) :
    ‖∑ m ∈ Finset.Ico M (M + L), E ((m : ℝ) * x)‖ ≤ cap H x := by
  have hrw : ∑ m ∈ Finset.Ico M (M + L), E ((m : ℝ) * x)
      = ∑ m ∈ Finset.Ico M (M + L), (E x) ^ m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [E_pow]
  have htriv : ‖∑ m ∈ Finset.Ico M (M + L), (E x) ^ m‖ ≤ (L : ℝ) := by
    rw [sum_Ico_pow_eq_shift, norm_mul, norm_pow, norm_E, one_pow, one_mul]
    calc ‖∑ j ∈ Finset.range L, (E x) ^ j‖
        ≤ ∑ j ∈ Finset.range L, ‖(E x) ^ j‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_pow, norm_E]
  rw [hrw]
  by_cases hx : E x = 1
  · rw [cap, ite_eq_left hx]
    exact htriv.trans (by exact_mod_cast hLH)
  · rw [cap, ite_eq_right hx]
    refine le_min (htriv.trans (by exact_mod_cast hLH)) ?_
    rw [sum_Ico_pow_eq_shift, norm_mul, norm_pow, norm_E, one_pow, one_mul]
    have h := norm_sum_range_pow_le L (norm_E x) hx
    rwa [norm_sub_rev] at h

lemma sum_ite_cutoff (M H c : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Ico M (M + H), (if m ≤ c then f m else 0)
      = ∑ m ∈ Finset.Ico M (min (M + H) (c + 1)), f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, lt_min h2 (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_⟩
    have h4 := lt_of_lt_of_le h2 (min_le_right _ _)
    omega

lemma mul_max_iff (N k l m : ℕ) : (m * k ≤ N ∧ m * l ≤ N) ↔ (m * max k l ≤ N) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total k l with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  · intro h
    exact ⟨le_trans (Nat.mul_le_mul_left m (le_max_left k l)) h,
      le_trans (Nat.mul_le_mul_left m (le_max_right k l)) h⟩

lemma energy_identity {α β : Type*} (s : Finset α) (u : Finset β)
    (b : β → ℂ) (z : α → β → ℂ) :
    ((∑ m ∈ s, ‖∑ n ∈ u, b n * z m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ u, ∑ k ∈ u, b n * (starRingEnd ℂ) (b k) *
        ∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k) := by
  classical
  have hpoint (m : α) :
      (‖∑ n ∈ u, b n * z m n‖ ^ 2 : ℂ) =
        ∑ n ∈ u, ∑ k ∈ u,
          b n * (starRingEnd ℂ) (b k) *
            (z m n * (starRingEnd ℂ) (z m k)) := by
    rw [← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    ring
  push_cast
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]

lemma energy_le_correlations {α β : Type*} (s : Finset α) (u : Finset β)
    (b : β → ℂ) (z : α → β → ℂ) :
    (∑ m ∈ s, ‖∑ n ∈ u, b n * z m n‖ ^ 2) ≤
      ∑ n ∈ u, ∑ k ∈ u, ‖b n‖ * ‖b k‖ *
        ‖∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ := by
  have h := congrArg Complex.re (energy_identity s u b z)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ ‖b n * (starRingEnd ℂ) (b k) *
        ∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ := Complex.re_le_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_conj]

end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear
noncomputable section
open Finset

/-- A further hyperbolic cutoff still leaves one integer interval. -/
lemma two_cutoffs_cap (M H c d j : ℕ) (x : ℝ) :
    ‖∑ m ∈ Ico M (M+H),
      (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)‖ ≤ cap H x := by
  have hsame :
      (∑ m ∈ Ico M (M+H), (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)) =
      ∑ m ∈ Ico M (M+H),
        (if m ≤ min c (if d=0 then M+H else j/d) then E ((m:ℝ)*x) else 0) := by
    apply sum_congr rfl
    intro m hm
    have hmH : m ≤ M+H := (mem_Ico.mp hm).2.le
    have he : (m ≤ c ∧ m*d ≤ j) ↔ m ≤ min c (if d=0 then M+H else j/d) := by
      by_cases hd : d=0
      · simp [hd, hmH]
      · simp only [hd, ↓reduceIte, le_min_iff]
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    simp only [he]
  rw [hsame, sum_ite_cutoff]
  let U := min (M+H) (min c (if d=0 then M+H else j/d)+1)
  by_cases hMU : M ≤ U
  · have he : U = M+(U-M) := (Nat.add_sub_of_le hMU).symm
    change ‖∑ m ∈ Ico M U, E ((m:ℝ)*x)‖ ≤ cap H x
    rw [he]
    exact sum_Ico_E_le_cap _ _ _ _ (by dsimp [U]; omega)
  · have he : Ico M U = ∅ := by rw [Ico_eq_empty]; omega
    change ‖∑ m ∈ Ico M U, E ((m:ℝ)*x)‖ ≤ cap H x
    rw [he, sum_empty, norm_zero]
    exact cap_nonneg _ _

lemma triangle_layer_count (h v : ℕ) :
    ((range h).filter (fun j => v ≤ j)).card = h-v := by
  have he : (range h).filter (fun j => v ≤ j) = Ico v h := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, Nat.card_Ico]

lemma triangle_layers (h v : ℕ) (z : ℂ) :
    ((h-v : ℕ):ℂ)*z = ∑ j ∈ range h, (if v ≤ j then z else 0) := by
  rw [← sum_filter, sum_const, triangle_layer_count, nsmul_eq_mul]

/-- The triangular overlap weight is a sum of interval cutoffs. -/
theorem triangular_geometric_bound (M H c h d : ℕ) (x : ℝ) :
    ‖∑ m ∈ Ico M (M+H),
      (if m ≤ c then ((h-m*d : ℕ):ℂ)*E ((m:ℝ)*x) else 0)‖ ≤
      (h:ℝ)*cap H x := by
  have he (m : ℕ) :
      (if m ≤ c then ((h-m*d : ℕ):ℂ)*E ((m:ℝ)*x) else 0) =
      ∑ j ∈ range h, (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0) := by
    by_cases hm : m ≤ c
    · simp only [hm, ↓reduceIte, true_and]
      exact triangle_layers h (m*d) _
    · simp [hm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range h,
        ‖∑ m ∈ Ico M (M+H),
          (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range h, cap H x :=
      sum_le_sum (fun j _ => two_cutoffs_cap M H c d j x)
    _ = _ := by simp

lemma overlap_count (N h a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    ((range (N+h)).filter (fun u => a ≤ u ∧ u < a+h ∧ b ≤ u ∧ u < b+h)).card
      = h-Nat.dist a b := by
  have he : (range (N+h)).filter
      (fun u => a ≤ u ∧ u < a+h ∧ b ≤ u ∧ u < b+h) =
      Ico (max a b) (min (a+h) (b+h)) := by
    ext u
    simp only [mem_filter, mem_range, mem_Ico, max_le_iff, lt_min_iff]
    omega
  rw [he, Nat.card_Ico]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left (by omega), Nat.dist_eq_sub_of_le hab]
    omega
  · rw [max_eq_left hba, min_eq_right (by omega), Nat.dist_eq_sub_of_le_right hba]
    omega

/-- Column indexed by a product, restricted to an actual moving box. -/
def windowColumn (N h : ℕ) (α : ℝ) (u m k : ℕ) : ℂ :=
  if m*k ≤ N ∧ m*k ≤ u ∧ u < m*k+h then E (α*(m:ℝ)*(k:ℝ)) else 0

theorem window_column_correlation (N h m k l : ℕ) (α : ℝ) :
    (∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)) =
      if m*k ≤ N ∧ m*l ≤ N then
        ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ))))
      else 0 := by
  by_cases hk : m*k ≤ N
  · by_cases hl : m*l ≤ N
    · rw [ite_eq_left ⟨hk,hl⟩]
      have hp (u : ℕ) :
          windowColumn N h α u m k * conj (windowColumn N h α u m l) =
          if m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h then
            E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0 := by
        dsimp [windowColumn]
        by_cases hkU : m*k ≤ u ∧ u < m*k+h
        · by_cases hlU : m*l ≤ u ∧ u < m*l+h
          · simp only [hk,hl,hkU.1,hkU.2,hlU.1,hlU.2, true_and, ↓reduceIte]
            rw [← E_sub_conj]
            congr 1
            ring
          · have hnot : ¬(m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h) := by
              intro h
              exact hlU ⟨h.2.2.1,h.2.2.2⟩
            simp only [hk,hl,hkU.1,hkU.2,true_and,hlU,↓reduceIte,hnot]
            simp
        · have hnot : ¬(m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h) := by
            intro h
            exact hkU ⟨h.1,h.2.1⟩
          simp [hk,hl,hkU,hnot]
      simp_rw [hp]
      rw [←sum_filter, sum_const, overlap_count N h (m*k) (m*l) hk hl,
        Nat.dist_mul_left, nsmul_eq_mul]
    · rw [ite_eq_right (by tauto)]
      apply sum_eq_zero
      intro u hu
      simp [windowColumn, hl]
  · rw [ite_eq_right (by tauto)]
    apply sum_eq_zero
    intro u hu
    simp [windowColumn, hk]

theorem window_gram_bound (N M H h k l : ℕ) (α : ℝ) :
    ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)‖ ≤
      (h:ℝ)*cap H (α*((k:ℝ)-(l:ℝ))) := by
  simp_rw [window_column_correlation]
  have he (m : ℕ) (hm : m ∈ Ico M (M+H)) :
      (m*k ≤ N ∧ m*l ≤ N) ↔
      m ≤ if max k l = 0 then M+H else N / max k l := by
    rw [mul_max_iff]
    by_cases hz : max k l = 0
    · simp only [hz, ↓reduceIte, mul_zero, zero_le]
      exact iff_of_true trivial (mem_Ico.mp hm).2.le
    · simp only [hz, ↓reduceIte]
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).symm
  have hs : (∑ m ∈ Ico M (M+H),
      if m*k ≤ N ∧ m*l ≤ N then
        ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0) =
      ∑ m ∈ Ico M (M+H),
        if m ≤ (if max k l = 0 then M+H else N / max k l) then
          ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0 :=
    sum_congr rfl (fun m hm => if_congr (he m hm) rfl rfl)
  rw [hs]
  exact triangular_geometric_bound M H _ h (Nat.dist k l) _

theorem window_gram_zero_of_far (N M H h k l : ℕ) (α : ℝ)
    (hfar : h ≤ M*Nat.dist k l) :
    (∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)) = 0 := by
  simp_rw [window_column_correlation]
  apply sum_eq_zero
  intro m hm
  have hhm : h ≤ m*Nat.dist k l :=
    hfar.trans (Nat.mul_le_mul_right _ (mem_Ico.mp hm).1)
  simp [Nat.sub_eq_zero_of_le hhm]

end
end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear

/-- Scalar saving from a short-side factor and a denominator both lying
between W and h/W. This is the numerical form of the local Type II bound. -/
theorem rational_scale_saving (d ℓ m q h W L : ℝ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hW : 0 < W) (hW1 : 1 ≤ W)
    (hL : 1 ≤ L) (hWm : W ≤ m) (hWq : W ≤ q)
    (hdm : d*m ≤ h) (hℓm : ℓ ≤ 64*m)
    (hmh : m*W ≤ h) (hqh : q*W ≤ h) :
    (2*(2*d+1)/q+1)*(2*ℓ+4*q*L) ≤ 1024*h*L/W := by
  have hm : 0 < m := hW.trans_le hWm
  have hq : 0 < q := hW.trans_le hWq
  have hh : 0 ≤ h := (mul_nonneg hm.le hW.le).trans hmh
  have hq1 : 1 ≤ q := hW1.trans hWq
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hdW : d*W ≤ h := (mul_le_mul_of_nonneg_left hWm hd).trans hdm
  have hpoly : (4*d+2+q)*(2*ℓ+4*q*L)*W ≤ 1024*h*L*q := by
    calc
      _ ≤ (4*d+3*q)*(128*m+4*q*L)*W := by
        apply mul_le_mul_of_nonneg_right _ hW.le
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 512*(d*m)*W + 16*(d*W)*q*L + 384*(m*W)*q + 12*(q*W)*q*L := by ring
      _ ≤ 512*h*q*L + 16*h*q*L + 384*h*q*L + 12*h*q*L := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · calc
                _ ≤ 512*h*q := by gcongr
                _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
            · gcongr
          · calc
              _ ≤ 384*h*q := by gcongr
              _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
        · gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hh hL0) hq.le]
  apply (le_div_iff₀ hW).mpr
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ = (4*d+2+q)*(2*ℓ+4*q*L)*W := by field_simp; ring
    _ ≤ _ := by nlinarith only [hpoly]

theorem local_energy_log_budget (d ℓ m q h L N U V E : ℝ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hh : 0 < h) (hL : 16 ≤ L)
    (hN : 0 ≤ N) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hWm : L^100 ≤ m) (hWq : L^100 ≤ q)
    (hdm : d*m ≤ h) (hℓm : ℓ ≤ 64*m)
    (hmh : m*L^100 ≤ h) (hqh : q*L^100 ≤ h)
    (hUV : U*V ≤ N*L^50)
    (hE : h^2/4*E ≤ U*(h*(2*(2*d+1)/q+1)*(2*ℓ+4*q*L))*V) :
    E ≤ N/L^40 := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsave := rational_scale_saving d ℓ m q h (L^100) L hd hℓ
    (by positivity) (one_le_pow₀ hL1) hL1 hWm hWq hdm hℓm hmh hqh
  have hcoef : 4096*L^51 ≤ L^60 := by
    have hc : (4096:ℝ) ≤ L^9 := by
      exact (show (4096:ℝ) = 16^3 by norm_num).le.trans
        ((pow_le_pow_left₀ (by norm_num) hL 3).trans
          (pow_le_pow_right₀ hL1 (by norm_num)))
    calc
      _ ≤ L^9*L^51 := by gcongr
      _ = _ := by ring
  have hnum : N*L^50*h*(1024*h*L/L^100) ≤ (h^2/4)*(N/L^40) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*L^100 by positivity)).mp
    have hpow : L^100 = L^40*L^60 := by ring
    calc
      _ = N*h^2*(4096*L^51) := by field_simp; ring
      _ ≤ N*h^2*L^60 := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by rw [hpow]; field_simp
  have hb : h^2/4*E ≤ (h^2/4)*(N/L^40) := by
    calc
      _ ≤ U*(h*(2*(2*d+1)/q+1)*(2*ℓ+4*q*L))*V := hE
      _ = (U*V)*h*((2*(2*d+1)/q+1)*(2*ℓ+4*q*L)) := by ring
      _ ≤ (U*V)*h*(1024*h*L/L^100) :=
        mul_le_mul_of_nonneg_left hsave (by positivity)
      _ ≤ N*L^50*h*(1024*h*L/L^100) := by gcongr
      _ ≤ _ := hnum
  exact (mul_le_mul_iff_right₀ (show 0 < h^2/4 by positivity)).mp hb

end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear
noncomputable section
open Finset

theorem symmetric_weighted_sum_le {β : Type*} (t : Finset β)
    (f : β → ℝ) (K : β → β → ℝ)
    (hK : ∀ n ∈ t, ∀ k ∈ t, 0 ≤ K n k)
    (hsym : ∀ n ∈ t, ∀ k ∈ t, K n k = K k n) :
    (∑ n ∈ t, ∑ k ∈ t, f n * f k * K n k) ≤
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
  have hfirst : (∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    simp only [Finset.mul_sum]
  have hsecond : (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    rw [hsym k hk n hn]
  calc
    _ ≤ ∑ n ∈ t, ∑ k ∈ t,
        (f n ^ 2 * K n k + f k ^ 2 * K n k) / 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro k hk
      nlinarith [mul_nonneg (sq_nonneg (f n - f k)) (hK n hn k hk)]
    _ = ((∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) +
        (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k)) / 2 := by
      simp only [add_div, Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hfirst, hsecond]; ring

/-- Reversing a correlation conjugates it, hence preserves its norm. -/
theorem correlation_norm_symm {α β : Type*} (s : Finset α)
    (z : α → β → ℂ) (n k : β) :
    ‖∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ =
      ‖∑ m ∈ s, z m k * (starRingEnd ℂ) (z m n)‖ := by
  have hc : (∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)) =
      (starRingEnd ℂ) (∑ m ∈ s, z m k * (starRingEnd ℂ) (z m n)) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hc, Complex.norm_conj]

/-- Cauchy in the shorter multiplicative variable, before summing the
physical window locations. The correlation retains both indices. -/
theorem windows_energy_of_row {ι κ υ : Type*}
    (I : Finset ι) (K : Finset κ) (R : Finset υ)
    (a : ι → ℂ) (b : κ → ℂ) (z : υ → ι → κ → ℂ) (C : ℝ)
    (hrow : ∀ k ∈ K, (∑ l ∈ K,
      ‖∑ m ∈ I, ∑ u ∈ R, z u m k * conj (z u m l)‖) ≤ C) :
    (∑ u ∈ R, ‖∑ m ∈ I, a m * ∑ k ∈ K, b k*z u m k‖^2) ≤
      (∑ m ∈ I, ‖a m‖^2)*C*(∑ k ∈ K, ‖b k‖^2) := by
  classical
  let J := I ×ˢ R
  let Z (v : ι × υ) (k : κ) := z v.2 v.1 k
  let F (k l : κ) := ‖∑ v ∈ J, Z v k * conj (Z v l)‖
  have hrow' (k : κ) (hk : k ∈ K) : (∑ l ∈ K, F k l) ≤ C := by
    simpa only [F, J, Z, sum_product] using hrow k hk
  have hSchur := symmetric_weighted_sum_le K (fun k => ‖b k‖) F
    (fun _ _ _ _ => norm_nonneg _)
    (fun k _ l _ => correlation_norm_symm J Z k l)
  have hE : (∑ v ∈ J, ‖∑ k ∈ K, b k*Z v k‖^2) ≤
      C*(∑ k ∈ K, ‖b k‖^2) := by
    apply (energy_le_correlations J K b Z).trans
    apply hSchur.trans
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hrow' k hk) (sq_nonneg ‖b k‖)
  have hA : 0 ≤ ∑ m ∈ I, ‖a m‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ u ∈ R, (∑ m ∈ I, ‖a m‖^2)*
        (∑ m ∈ I, ‖∑ k ∈ K, b k*z u m k‖^2) := by
      apply sum_le_sum
      intro u hu
      calc
        _ ≤ (∑ m ∈ I, ‖a m‖*‖∑ k ∈ K, b k*z u m k‖)^2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          simpa only [norm_mul] using
            norm_sum_le I (fun m => a m*∑ k ∈ K, b k*z u m k)
        _ ≤ _ := sum_mul_sq_le_sq_mul_sq I _ _
    _ = (∑ m ∈ I, ‖a m‖^2)*(∑ v ∈ J, ‖∑ k ∈ K, b k*Z v k‖^2) := by
      rw [←mul_sum]
      congr 1
      dsimp only [J, Z]
      rw [sum_product, sum_comm]
    _ ≤ (∑ m ∈ I, ‖a m‖^2)*(C*(∑ k ∈ K, ‖b k‖^2)) :=
      mul_le_mul_of_nonneg_left hE hA
    _ = _ := by ring

def bilinearCoefficient (I K : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ I, ∑ k ∈ K, if m*k=n then a m*b k else 0

def movingCoefficient (N h : ℕ) (c : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ n ∈ (range (N+1)).filter (fun n => u+1-h ≤ n ∧ n ≤ u), c n

lemma bilinearCoefficient_sum (I K F : Finset ℕ) (a b w : ℕ → ℂ) :
    (∑ n ∈ F, bilinearCoefficient I K a b n * w n) =
      ∑ m ∈ I, ∑ k ∈ K, if m*k ∈ F then a m*b k*w (m*k) else 0 := by
  classical
  calc
    _ = ∑ n ∈ F, ∑ m ∈ I, ∑ k ∈ K,
        if m*k=n then a m*b k*w n else 0 := by
      simp only [bilinearCoefficient, sum_mul, ite_mul, zero_mul]
    _ = ∑ m ∈ I, ∑ k ∈ K, ∑ n ∈ F,
        if m*k=n then a m*b k*w n else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro k hk
      simp only [sum_ite_eq]

theorem moving_bilinearCoefficient (N h u : ℕ) (I K : Finset ℕ)
    (a b : ℕ → ℂ) (α : ℝ) :
    movingCoefficient N h
      (fun n => bilinearCoefficient I K a b n * E (α*(n:ℝ))) u =
      ∑ m ∈ I, a m*∑ k ∈ K, b k*windowColumn N h α u m k := by
  unfold movingCoefficient
  rw [bilinearCoefficient_sum]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have he : (m*k ∈ (range (N+1)).filter (fun n => u+1-h ≤ n ∧ n ≤ u)) ↔
      m*k ≤ N ∧ m*k ≤ u ∧ u < m*k+h := by
    simp only [mem_filter, mem_range]
    omega
  rw [windowColumn]
  simp only [he]
  split_ifs
  · simp only [Nat.cast_mul, mul_assoc]
  · simp

/-- The exact finite moving mean of a hyperbolic bilinear polynomial. -/
theorem moving_bilinear_energy_of_row (N M H h : ℕ) (K : Finset ℕ)
    (a b : ℕ → ℂ) (α C : ℝ)
    (hrow : ∀ k ∈ K, (∑ l ∈ K,
      ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
        windowColumn N h α u m k * conj (windowColumn N h α u m l)‖) ≤ C) :
    (∑ u ∈ range (N+h),
      ‖movingCoefficient N h
        (fun n => bilinearCoefficient (Ico M (M+H)) K a b n * E (α*(n:ℝ))) u‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖a m‖^2)*C*(∑ k ∈ K, ‖b k‖^2) := by
  simp_rw [moving_bilinearCoefficient]
  exact windows_energy_of_row (Ico M (M+H)) K (range (N+h)) a b
    (windowColumn N h α) C hrow

end
end GoldbachBeaumontBilinear

end

/- Source: BeaumontBilinearRationalBase.lean -/
section

/-! Local Fourier energy of an actual bilinear convolution. The two inputs
are the proved finite moving-window Gram calculation and the accepted
rational reciprocal-distance estimate. -/

open Finset MeasureTheory
open scoped BigOperators Interval ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontBilinear
noncomputable section

lemma cap_eq_geometricBound (M : ℕ) (x : ℝ) :
    cap M x = VaughanBilinear.geometricBound M x := rfl

def rationalWindowScale (h M H q : ℕ) : ℝ :=
  (h:ℝ)*(2*((2*(h/M)+1:ℕ):ℝ)/q+1)*
    (2*(H:ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))

theorem window_gram_rational_row (N M H h : ℕ) (hM : 0 < M)
    (K : Finset ℕ) (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (k : ℕ) :
    (∑ l ∈ K, ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)‖) ≤
      rationalWindowScale h M H q := by
  classical
  let S := K.filter (fun l => Nat.dist k l ≤ h/M)
  let F (l : ℕ) := ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
    windowColumn N h α u m k * conj (windowColumn N h α u m l)‖
  have hsum : (∑ l ∈ S, F l) = ∑ l ∈ K, F l := by
    apply sum_subset (filter_subset _ _)
    intro l hl hls
    have hd : h/M < Nat.dist k l := by
      by_contra! h
      exact hls (mem_filter.mpr ⟨hl,h⟩)
    have hd' : h/M+1 ≤ Nat.dist k l := hd
    have hfar : h ≤ M*Nat.dist k l :=
      (Nat.lt_mul_div_succ h hM).le.trans (Nat.mul_le_mul_left M hd')
    dsimp only [F]
    rw [window_gram_zero_of_far N M H h k l α hfar, norm_zero]
  have hspan (l : ℕ) (hl : l ∈ S) :
      (l:ℤ) ∈ Ico ((k:ℤ)-(h/M:ℕ))
        (((k:ℤ)-(h/M:ℕ))+((2*(h/M)+1:ℕ):ℤ)) := by
    have hd := (mem_filter.mp hl).2
    have hlo := Nat.dist_tri_left k l
    have hhi := Nat.dist_tri_left' k l
    apply mem_Ico.mpr
    constructor <;> omega
  have hcap := VaughanBilinear.sum_geometricBound_difference_le
    α a q hq hcop happrox H S (fun l : ℕ => (l:ℤ))
    ((k:ℤ)-(h/M:ℕ)) (2*(h/M)+1) hspan
    (by intro l hl j hj he; dsimp only at he; exact_mod_cast he) (k:ℤ)
  simp only [Int.cast_sub, Int.cast_natCast, ←cap_eq_geometricBound] at hcap
  change (∑ l ∈ K, F l) ≤ _
  rw [←hsum]
  calc
    _ ≤ ∑ l ∈ S, (h:ℝ)*cap H (α*((k:ℝ)-(l:ℝ))) :=
      sum_le_sum (fun l _ => window_gram_bound N M H h k l α)
    _ = (h:ℝ)*(∑ l ∈ S, cap H (α*((k:ℝ)-(l:ℝ)))) := (mul_sum ..).symm
    _ ≤ (h:ℝ)*((2*((2*(h/M)+1:ℕ):ℝ)/q+1)*
        (2*(H:ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) :=
      mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg h)
    _ = _ := by unfold rationalWindowScale; ring

theorem moving_bilinear_rational_energy (N M H h : ℕ) (hM : 0 < M)
    (K : Finset ℕ) (c b : ℕ → ℂ) (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    (∑ u ∈ range (N+h),
      ‖movingCoefficient N h
        (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) u‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖c m‖^2)*rationalWindowScale h M H q*
        (∑ k ∈ K, ‖b k‖^2) :=
  moving_bilinear_energy_of_row N M H h K c b α _
    (fun k _ => window_gram_rational_row N M H h hM K α a q hq hcop happrox k)

lemma moving_eq_gallagher (N h u : ℕ) (b : ℕ → ℂ) :
    GoldbachWindow.moving (N+1) h b u = movingCoefficient N h b u :=
  GoldbachWindow.moving_eq_sum _ _ _ _

lemma moving_at_last_zero (N h : ℕ) (b : ℕ → ℂ) :
    movingCoefficient N h b (N+h) = 0 := by
  unfold movingCoefficient
  have he : (range (N+1)).filter (fun n => N+h+1-h ≤ n ∧ n ≤ N+h) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn
    have hnN := mem_range.mp hn
    omega
  rw [he,sum_empty]

theorem local_bilinear_rational_energy (N M H h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (K : Finset ℕ) (c b : ℕ → ℂ) (α δ : ℝ) (hδ : 0 ≤ δ)
    (hwidth : 6*(h:ℝ)*δ ≤ 1)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    (h:ℝ)^2/4 *
      (∫ t in (-δ)..δ, ‖GoldbachWindow.poly (N+1)
        (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) t‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖c m‖^2)*rationalWindowScale h M H q*
        (∑ k ∈ K, ‖b k‖^2) := by
  have hg := GoldbachWindow.low_frequency_le (N+1) h
    (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) δ hh hδ hwidth
  simp_rw [moving_eq_gallagher] at hg
  have he : N+1+h = (N+h)+1 := by omega
  rw [he,sum_range_succ,moving_at_last_zero,norm_zero,zero_pow (by decide),add_zero] at hg
  exact hg.trans (moving_bilinear_rational_energy N M H h hM K c b α a q hq hcop happrox)

end
end GoldbachBeaumontBilinear
end

/- Source: BeaumontHighTypeII.lean -/
section

open Finset MeasureTheory
open scoped BigOperators Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontHigh
noncomputable section
open GoldbachBeaumontBilinear

def prefixPoly (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (N+1), c n * E (t*(n:ℝ))

lemma prefixPoly_cont (N : ℕ) (c : ℕ → ℂ) : Continuous (prefixPoly N c) := by
  unfold prefixPoly E
  fun_prop

lemma prefixPoly_shift (N : ℕ) (c : ℕ → ℂ) (α t : ℝ) :
    prefixPoly N c (α+t) =
      GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t := by
  unfold prefixPoly GoldbachWindow.poly
  apply sum_congr rfl
  intro n hn
  change c n*E ((α+t)*(n:ℝ)) = c n*E (α*(n:ℝ))*E ((n:ℝ)*t)
  rw [show (α+t)*(n:ℝ) = α*(n:ℝ)+(n:ℝ)*t by ring, E_add]
  ring

/-- Passing from the centered Gallagher integral to one entire mesh cell. -/
lemma prefix_cell_le_centered (N : ℕ) (c : ℕ → ℂ) (α δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ t in α..(α+δ), ‖prefixPoly N c t‖^2) ≤
      ∫ t in (-δ)..δ,
        ‖GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t‖^2 := by
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => ‖prefixPoly N c t‖^2) (a:=0) (b:=δ) α
  simp only [add_zero] at ht
  rw [←ht]
  simp_rw [prefixPoly_shift]
  apply intervalIntegral.integral_mono_interval (by linarith) hδ le_rfl
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hc : Continuous (fun t =>
      ‖GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t‖^2) := by
    unfold GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  exact hc.intervalIntegrable _ _

/-- Uniform local Type II saving with the actual finite convolution coefficients.
The cutoffs in the polynomial may be smaller than the master energy budget N. -/
theorem bilinear_cell_log_saving (K : Finset ℕ) (c b : ℕ → ℂ)
    (Ncut M J h q : ℕ) (α δ g Z : ℝ)
    (hM : 0<M) (hh : 0<h) (hq : 0<q)
    (hδ : 0≤δ) (hwidth : 6*(h:ℝ)*δ≤1)
    (a : ℤ) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hg : 16≤g) (hZ : 0≤Z)
    (hgm : g^100≤(M:ℝ)) (hgq : g^100≤(q:ℝ))
    (hJ : (J:ℝ)≤64*(M:ℝ))
    (hmg : (M:ℝ)*g^100≤h) (hqg : (q:ℝ)*g^100≤h)
    (hlog : 1+Real.log (2*(q:ℝ))≤g)
    (hcoeff : (∑ m ∈ Ico M (M+J), ‖c m‖^2)*
      (∑ k ∈ K, ‖b k‖^2) ≤ Z*g^50) :
    (∫ t in α..(α+δ), ‖prefixPoly Ncut
      (bilinearCoefficient (Ico M (M+J)) K c b) t‖^2) ≤ Z/g^40 := by
  let U : ℝ := ∑ m ∈ Ico M (M+J), ‖c m‖^2
  let V : ℝ := ∑ k ∈ K, ‖b k‖^2
  let ec : ℝ := ∫ t in (-δ)..δ, ‖GoldbachWindow.poly (Ncut+1)
    (fun n => bilinearCoefficient (Ico M (M+J)) K c b n * E (α*(n:ℝ))) t‖^2
  have hU : 0≤U := sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0≤V := sum_nonneg (fun _ _ => sq_nonneg _)
  have he := local_bilinear_rational_energy Ncut M J h hM hh K c b α δ hδ
    hwidth a q hq hcop happrox
  have he' : (h:ℝ)^2/4*ec ≤
      U*((h:ℝ)*(2*(2*(h/M:ℕ)+1)/(q:ℝ)+1)*(2*(J:ℝ)+4*(q:ℝ)*g))*V := by
    apply he.trans
    dsimp only [rationalWindowScale,U,V]
    push_cast
    gcongr
  have hdm : ((h/M:ℕ):ℝ)*(M:ℝ)≤h := by
    exact_mod_cast Nat.div_mul_le_self h M
  have hs := local_energy_log_budget ((h/M:ℕ):ℝ) J M q h g Z U V ec
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hh) hg hZ hU hV
    hgm hgq hdm hJ hmg hqg hcoeff he'
  exact (prefix_cell_le_centered Ncut _ α δ hδ).trans hs

lemma norm_sub_sq_le (z w : ℂ) : ‖z-w‖^2≤2*‖z‖^2+2*‖w‖^2 := by
  have hn := norm_sub_le z w
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

lemma prefix_prime_eq (n : ℕ) (t : ℝ) :
    prefixPoly n (fun k => (GoldbachMajorArc.primeWeight k:ℂ)) t =
      GoldbachMajorArc.primeSum n t := by
  unfold prefixPoly GoldbachMajorArc.primeSum
  apply sum_congr rfl
  intro k hk
  change _ * E (t*(k:ℝ)) = _ * E ((k:ℝ)*t)
  rw [mul_comm t (k:ℝ)]

/-- The elementary prime-power correction, uniform in every shorter initial segment. -/
theorem mangoldt_prime_error (N n : ℕ) (hN : 1≤N) (hnN : n≤N) (t : ℝ) :
    ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t -
      GoldbachMajorArc.primeSum n t‖ ≤ 2*Real.sqrt N*Real.log N := by
  by_cases hn0 : n=0
  · subst n
    simp [prefixPoly,GoldbachMajorArc.primeSum,GoldbachMajorArc.primeWeight]
    positivity
  have hn : 1≤n := by omega
  have hnon (k : ℕ) : 0≤ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k := by
    by_cases hk : k.Prime <;>
      simp [GoldbachMajorArc.primeWeight,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  have he : prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t -
      GoldbachMajorArc.primeSum n t =
      ∑ k ∈ range (n+1), ((ArithmeticFunction.vonMangoldt k-
        GoldbachMajorArc.primeWeight k:ℝ):ℂ)*E (t*(k:ℝ)) := by
    rw [←prefix_prime_eq]
    simp only [prefixPoly,←sum_sub_distrib,Complex.ofReal_sub,sub_mul]
  rw [he]
  calc
    _ ≤ ∑ k ∈ range (n+1),
        ‖((ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k:ℝ):ℂ)*E (t*(k:ℝ))‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ range (n+1),
        (ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k) := by
      simp only [norm_mul,E,Complex.norm_exp_ofReal_mul_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n-Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,GoldbachMajorArc.primeWeight,
        sum_filter,sum_sub_distrib]
    _ ≤ 2*Real.sqrt n*Real.log n := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)
    _ ≤ 2*Real.sqrt N*Real.log N := by
      have hl := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n))
        (show (n:ℝ)≤N by exact_mod_cast hnN)
      have hs := Real.sqrt_le_sqrt (show (n:ℝ)≤N by exact_mod_cast hnN)
      gcongr

/-- Turning the actual Mangoldt initial segment estimate into a prime initial segment estimate. -/
theorem prime_cell_of_mangoldt (N n H : ℕ) (α g : ℝ)
    (hN : 1≤N) (hnN : n≤N) (hH : 0<H) (hg : 16≤g)
    (hlog : Real.log N≤g) (hlarge : 4*g^12≤H)
    (henergy : (∫ t in α..(α+1/(H:ℝ)),
      ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)≤(N:ℝ)/g^10) :
    (∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum n t‖^2)≤4*(N:ℝ)/g^10 := by
  have hgr : 0<g := by linarith
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hNr : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hln : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcorr : (1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2) ≤ (N:ℝ)/g^10 := by
    have hlog2 := pow_le_pow_left₀ hln hlog 2
    apply (le_div_iff₀ (show 0<g^10 by positivity)).mpr
    rw [show (1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2)*g^10 =
      (4*(N:ℝ)*(Real.log N)^2*g^10)/(H:ℝ) by ring]
    apply (div_le_iff₀ hHr).mpr
    have hm := mul_le_mul_of_nonneg_left hlarge hNr
    calc
      _ = 4*(N:ℝ)*(Real.log N)^2*g^10 := by ring
      _ ≤ 4*(N:ℝ)*g^2*g^10 := by gcongr
      _ = (N:ℝ)*(4*g^12) := by ring
      _ ≤ _ := hm
  have hcont : Continuous (fun t => ‖prefixPoly n
      (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) := (prefixPoly_cont ..).norm.pow 2
  have hpc : Continuous (fun t => ‖GoldbachMajorArc.primeSum n t‖^2) := by
    unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hpoint (t : ℝ) : ‖GoldbachMajorArc.primeSum n t‖^2≤
      2*‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2+
        2*(4*(N:ℝ)*(Real.log N)^2) := by
    let z := prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t
    have he := mangoldt_prime_error N n hN hnN t
    have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hs := Real.sq_sqrt hNr
    have hp := norm_sub_sq_le z (z-GoldbachMajorArc.primeSum n t)
    simp only [sub_sub_cancel] at hp
    dsimp only [z] at hp
    nlinarith
  calc
    _ ≤ ∫ t in α..(α+1/(H:ℝ)),
        2*‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2+
          2*(4*(N:ℝ)*(Real.log N)^2) := by
      apply intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hHr]) (hpc.intervalIntegrable _ _)
        ((continuous_const.mul hcont |>.add continuous_const).intervalIntegrable _ _)
      exact fun t _ => hpoint t
    _ = 2*(∫ t in α..(α+1/(H:ℝ)),
        ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)+
          2*((1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2)) := by
      have hc2 : IntervalIntegrable (fun t => 2*‖prefixPoly n
          (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) volume α (α+1/(H:ℝ)) :=
        (hcont.const_mul 2).intervalIntegrable _ _
      have hcc : IntervalIntegrable (fun _ : ℝ => 2*(4*(N:ℝ)*(Real.log N)^2)) volume
          α (α+1/(H:ℝ)) := intervalIntegrable_const
      rw [intervalIntegral.integral_add hc2 hcc,intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ 2*((N:ℝ)/g^10)+2*((N:ℝ)/g^10) := by gcongr
    _ = _ := by ring

/-- The actual central prime band inherits the high-denominator cell saving. -/
theorem band_cell_of_mangoldt (N L D H : ℕ) (α g : ℝ)
    (hN : 1≤N) (hupper : L+D+1≤N) (hH : 0<H) (hg : 16≤g)
    (hlog : Real.log N≤g) (hlarge : 4*g^12≤H)
    (henergy : ∀ n≤N, (∫ t in α..(α+1/(H:ℝ)),
      ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)≤(N:ℝ)/g^10) :
    (∫ t in α..(α+1/(H:ℝ)), ‖BulkCircle.S L D t‖^2)≤(N:ℝ)/g^3 := by
  have hg0 : 0<g := by linarith
  have hg1 : 1≤g := by linarith
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hL : L≤N := by omega
  have htop := prime_cell_of_mangoldt N (L+D+1) H α g hN hupper hH hg hlog hlarge
    (henergy (L+D+1) hupper)
  have hbottom := prime_cell_of_mangoldt N L H α g hN hL hH hg hlog hlarge
    (henergy L hL)
  have hp (n : ℕ) : Continuous (fun t => ‖GoldbachMajorArc.primeSum n t‖^2) := by
    unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hs : Continuous (fun t => ‖BulkCircle.S L D t‖^2) := by
    unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have he : (∫ t in α..(α+1/(H:ℝ)), ‖BulkCircle.S L D t‖^2)≤16*(N:ℝ)/g^10 := by
    calc
      _ ≤ ∫ t in α..(α+1/(H:ℝ)),
          2*‖GoldbachMajorArc.primeSum (L+D+1) t‖^2+
            2*‖GoldbachMajorArc.primeSum L t‖^2 := by
        apply intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hHr])
          (hs.intervalIntegrable _ _) (((hp _).const_mul 2 |>.add ((hp _).const_mul 2)).intervalIntegrable _ _)
        intro t ht
        exact norm_sub_sq_le _ _
      _ = 2*(∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum (L+D+1) t‖^2)+
          2*(∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum L t‖^2) := by
        rw [intervalIntegral.integral_add
          (((hp (L+D+1)).const_mul 2).intervalIntegrable _ _)
          (((hp L).const_mul 2).intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const_mul]
      _ ≤ 2*(4*(N:ℝ)/g^10)+2*(4*(N:ℝ)/g^10) := by gcongr
      _ = _ := by ring
  have hbig : (16:ℝ)≤g^7 :=
    hg.trans (le_self_pow₀ hg1 (by decide : 7≠0))
  apply he.trans
  have hr : (16:ℝ)/g^7≤1 := (div_le_one (by positivity)).2 hbig
  calc
    _ = ((16:ℝ)/g^7)*((N:ℝ)/g^3) := by field_simp <;> ring
    _ ≤ 1*((N:ℝ)/g^3) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := one_mul _

lemma masked_cell_le (W : Set ℝ) (hW : MeasurableSet W) (S : ℝ → ℂ)
    (hS : Continuous S) (a b : ℝ) (hab : a≤b) :
    (∫ t in a..b, W.indicator (fun u => ‖S u‖^2) t)≤
      ∫ t in a..b, ‖S t‖^2 := by
  have hi := (hS.norm.pow 2).intervalIntegrable (μ:=volume) a b
  apply intervalIntegral.integral_mono_on hab
    (show IntervalIntegrable (W.indicator (fun u => ‖S u‖^2)) volume a b from
      ⟨hi.1.indicator hW,hi.2.indicator hW⟩) hi
  intro t ht
  by_cases hw : t∈W <;> simp [hw]

/-- Dirichlet approximation of an arbitrary mesh endpoint in the unit interval. -/
theorem endpoint_approximant (R : ℕ) (hR : 0<R) (α : ℝ)
    (hα : α∈Set.Icc (0:ℝ) 1) :
    ∃ q a : ℕ, 0<q ∧ q≤R ∧ a≤q ∧ a.Coprime q ∧
      |α-(a:ℝ)/q|≤1/((q:ℝ)*(R:ℝ)) := by
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hR
  have hdpos : (0:ℝ)<s.den := Nat.cast_pos.mpr s.pos
  have hRp : (0:ℝ)<R := Nat.cast_pos.mpr hR
  rw [Rat.cast_def,mul_comm ((R:ℝ)+1) (s.den:ℝ)] at hs
  have hclose : |α*s.den-s.num|<1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [←abs_of_pos hdpos,←abs_mul,abs_of_pos hdpos] at h
    rw [sub_mul,div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have hα0 : 0≤α*s.den := mul_nonneg hα.1 hdpos.le
  have hα1 : α*(s.den:ℝ)≤(s.den:ℝ) := by simpa using mul_le_mul_of_nonneg_right hα.2 hdpos.le
  have hnlo : (-1:ℤ)<s.num := by exact_mod_cast (show (-1:ℝ)<s.num by linarith)
  have hnhi : s.num<(s.den:ℤ)+1 := by exact_mod_cast (show (s.num:ℝ)<s.den+1 by linarith)
  have hcast : (s.num.natAbs:ℤ)=s.num := by
    rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs:ℝ)=s.num := by
    calc (s.num.natAbs:ℝ) = ((s.num.natAbs:ℤ):ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z:ℝ)) hcast
  have hle : s.num.natAbs≤ s.den := by
    exact_mod_cast (show (s.num.natAbs:ℤ)≤ s.den by omega)
  rw [←hcast'] at hs
  refine ⟨s.den,s.num.natAbs,s.pos,hd,hle,s.reduced,hs.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  linarith

end
end GoldbachBeaumontHigh

end

/- Source: BeaumontExceptionTransfer.lean -/
section

/-!
Finite outer reduction for L-goldbach-beaumont-one-sided-hole-cluster.
The counting function and window below are literal copies of the frozen task.
The finite squared-error argument is the argument of the accepted
Conjectures.Goldbach.DynExceptionEnergy, specialized to the actual bad set.
-/

namespace GoldbachBeaumont

open Finset

end GoldbachBeaumont

end

/- Source: BeaumontCentralPackage.lean -/
section

/- BEGIN BeaumontMainArc.lean -/

open Finset Filter MeasureTheory
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontMainArc
noncomputable section

def centralWidth (X : ℕ) : ℕ := BulkCircle.length (3 * X)

end
end GoldbachBeaumontMainArc

/- BEGIN BeaumontMajorMinor.lean -/

open Finset Filter MeasureTheory
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachBeaumont GoldbachBeaumontMainArc

namespace GoldbachBeaumontFourier
noncomputable section

end
end GoldbachBeaumontFourier
end

/- Source: BeaumontSampling.lean -/
section

/-!
Sampling proof adapted, without its unrelated rational-window counting portion, from
CGandGameEngineLearner/goldbach-proofs, ThreeQuartersExceptionalDirichletWindows.lean
SHA256 62fd39f29df66b19ea3a98261ba8cd116652d68f13dc8488699abd2008fb55bb.
The original retains the source notice for Clrs17's accepted Parseval proof:
https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138
commit 5ab2bcbb94ec2a8224686cc2cf35f1736f882a64. Apache-2.0.
-/

section
open scoped BigOperators ComplexConjugate

private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace GoldbachBeaumontSampling

private theorem continuous_parseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

end GoldbachBeaumontSampling
end

section
open Set Finset MeasureTheory Filter intervalIntegral
noncomputable section
namespace GoldbachBeaumontSampling

private theorem variation_on_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    F x ≤ F y + ∫ u in l..r, |D u| := by
  have step {a b : ℝ} (ha : l≤a) (hab : a≤b) (hb : b≤r) :
      |F b-F a| ≤ ∫ u in l..r, |D u| := by
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (cD.intervalIntegrable ..)]
    exact (abs_integral_le_integral_abs hab).trans (integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (cD.abs.intervalIntegrable ..))
  rcases le_total y x with h|h
  · linarith [(le_abs_self (F x-F y)).trans (step hy.1 h hx.2)]
  · linarith [(neg_le_abs (F y-F x)).trans (step hx.1 h hy.2)]

private theorem scaled_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x : ℝ} (hx : x ∈ Icc l r) :
    (r-l)*F x ≤ (∫ u in l..r, F u) + (r-l)*(∫ u in l..r, |D u|) := by
  let V := ∫ u in l..r, |D u|
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have h := integral_mono_on (μ:=volume) (hx.1.trans hx.2) (f:=fun _ : ℝ => F x) (g:=fun y => F y+V)
    (continuous_const.intervalIntegrable ..) ((hF.add continuous_const).intervalIntegrable ..)
    (fun _ hy => variation_on_cell dF cD hx hy)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hF.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const] at h
  exact h

/-- Sample anywhere in each of the n equal closed cells; the variation budget
is charged just once across the whole interval. -/
theorem sample_mesh {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {n : ℕ} (hn : 0<n) (t : ℕ→ℝ)
    (h : ∀ j<n, t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n,F (t j)) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1,F x) + ∫ x in (0:ℝ)..1, |D x| := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let b := fun j : ℕ => (j:ℝ)/n
  have width (j : ℕ) : b (j+1)-b j = 1/(n:ℝ) := by dsimp [b];push_cast;ring
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have cell (j : ℕ) (hj : j∈range n) :
      F (t j) ≤ (n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x| := by
    have mem : t j ∈ Icc (b j) (b (j+1)) := by simpa [b] using h j (mem_range.mp hj)
    have z := scaled_cell dF cD mem
    rw [width] at z
    have zz := mul_le_mul_of_nonneg_left z hn0.le
    field_simp at zz
    linarith
  calc
    _ ≤ ∑ j ∈ range n, ((n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x|) :=
      sum_le_sum cell
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,sum_integral_adjacent_intervals (fun _ _ => hF.intervalIntegrable ..),
        sum_integral_adjacent_intervals (fun _ _ => cD.abs.intervalIntegrable ..)]
      simp [b,hn0.ne']

end GoldbachBeaumontSampling
end
end

section
open Set Finset MeasureTheory intervalIntegral Complex
noncomputable section
namespace GoldbachBeaumontSampling

private def c : ℂ := (2*Real.pi:ℝ)*I
def wave (k : ℕ) (t : ℝ) : ℂ := Complex.exp (c * k * (t : ℂ))
def series (n : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (w k : ℂ)*wave k t

theorem wave_eq (k : ℕ) (t : ℝ) :
    wave k t = Complex.exp ((((2*Real.pi*((k:ℝ)*t):ℝ):ℂ))*I) := by
  unfold wave c
  apply congrArg Complex.exp
  push_cast
  ring

theorem energy (n : ℕ) (w : ℕ→ℝ) :
    (∫ t in (0:ℝ)..1, ‖series n w t‖^2) = ∑ k ∈ range (n+1), (w k)^2 := by
  simpa only [series,wave_eq] using continuous_parseval n w

private theorem wave_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (wave k) (wave k t * (c*k)) t := by
  let C := c*(k:ℂ)
  have hd := (Complex.hasDerivAt_exp (C*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul C)
  change HasDerivAt (fun x : ℝ => Complex.exp (C*(x:ℂ))) (Complex.exp (C*(t:ℂ))*C) t
  simpa [C] using! hd.comp_ofReal

theorem series_deriv (n : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    HasDerivAt (series n w) (c * series n (fun k => k*w k) t) t := by
  have h := HasDerivAt.fun_sum (u:=range (n+1)) (fun k _ => (wave_deriv k t).const_mul (w k:ℂ))
  apply h.congr_deriv
  unfold series
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem series_cont (n : ℕ) (w : ℕ→ℝ) : Continuous (series n w) :=
  continuous_iff_continuousAt.mpr (fun t => (series_deriv n w t).continuousAt)

private theorem energy_deriv_abs (n : ℕ) (w : ℕ→ℝ) (hn : 0<n) :
    (∫ t in (0:ℝ)..1, |2 * inner ℝ (series n w t) (c*series n (fun k => k*w k) t)|) ≤
      (4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  let F := series n w
  let G := series n (fun k => k*w k)
  have cF : Continuous F := series_cont ..
  have cG : Continuous G := series_cont ..
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖c‖ = 2*Real.pi := by simp [c]
  have major (t : ℝ) : |2 * inner ℝ (F t) (c*G t)| ≤
      (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hv := abs_real_inner_le_norm (F t) (c*G t)
    rw [norm_mul,hc] at hv
    have key : 2*‖F t‖*‖G t‖ ≤ (n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2 := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp
      nlinarith [sq_nonneg ((n:ℝ)*‖F t‖-‖G t‖)]
    nlinarith only [hv,mul_le_mul_of_nonneg_left key (show (0:ℝ)≤Real.pi by positivity)]
  have ci : Continuous (fun t => |2 * inner ℝ (F t) (c*G t)|) := by fun_prop
  have cj : Continuous (fun t => (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2)) := by fun_prop
  have ii := intervalIntegral.integral_mono (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (ci.intervalIntegrable ..) (cj.intervalIntegrable ..) major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by exact (continuous_const.mul (cF.norm.pow 2)).intervalIntegrable ..)
    (by exact (continuous_const.mul (cG.norm.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ii
  dsimp only [F,G] at ii
  rw [energy,energy] at ii
  have edge : (∑ k ∈ range (n+1), ((k:ℝ)*w k)^2) ≤ (n:ℝ)^2 * ∑ k ∈ range (n+1),(w k)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by have := mem_range.mp hk;omega)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (sq_nonneg _)
  apply ii.trans
  have e := mul_le_mul_of_nonneg_left edge (show 0≤1/(n:ℝ) by positivity)
  have simpN : 1/(n:ℝ)*((n:ℝ)^2*(∑ k ∈ range (n+1),(w k)^2)) = n*(∑ k ∈ range (n+1),(w k)^2) := by field_simp
  rw [simpN] at e
  nlinarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]

/-- A frequency polynomial may be sampled at an arbitrary point in every mesh
cell. The sample locations may depend on the coefficients. -/
theorem sample_series {n : ℕ} (hn : 0<n) (w : ℕ→ℝ) (t : ℕ→ℝ)
    (h : ∀ j<n,t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n, ‖series n w (t j)‖^2) ≤
      (1+4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  have cF := series_cont n w
  have cG := series_cont n (fun k => k*w k)
  have ht := sample_mesh (fun x => (series_deriv n w x).norm_sq)
    (by fun_prop) hn t h
  rw [energy] at ht
  linarith only [ht,energy_deriv_abs n w hn]

end GoldbachBeaumontSampling
end
end

end

/- Source: BeaumontLocalBessel.lean -/
section

/-!
Local Fourier energy by weighted duality.  The mesh sampling estimate is the
accepted Sobolev argument in ThreeQuartersExceptionalDirichletWindows.  It is
applied to the *short frequency interval*, so its scale is the target window
length, rather than the length of the prime polynomial.
-/

open Finset MeasureTheory Set Complex
open scoped BigOperators

namespace GoldbachBeaumontLocalBessel

noncomputable section

def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * GoldbachBeaumontSampling.wave k t

theorem poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (poly N a) := by
  unfold poly GoldbachBeaumontSampling.wave
  fun_prop

theorem poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    poly N a t = GoldbachBeaumontSampling.series N (fun k => (a k).re) t +
      Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t := by
  unfold poly GoldbachBeaumontSampling.series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Complex.re_add_im (a k)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, mul_one]
  ring

theorem poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖poly N a t‖ ^ 2 ≤
      2 * (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ ^ 2 +
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [poly_decompose]
  have h := norm_add_le (GoldbachBeaumontSampling.series N (fun k => (a k).re) t)
    (Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ -
    ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖)]

theorem sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).re) t ht
  have hi := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring

/-- A nonnegative weight with mass at most E in every mesh cell acts on a
degree-N polynomial with norm at most an explicit constant times N E. -/
theorem weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖poly N a u‖ ^ 2 ≤ ‖poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖poly N a u‖ ^ 2)
      volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a u‖ ^ 2) ≤
      E * ‖poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sample_poly hN a t (fun j _ => ht j)) hE

def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)

theorem coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (poly N (coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (GoldbachBeaumontSampling.wave k) := by
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (poly N (coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (coeff f k) *
        (f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) := by
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (coeff f k) * coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast

end
end GoldbachBeaumontLocalBessel

end

/- Source: BeaumontMaskedBessel.lean -/
section

open Finset MeasureTheory Set Complex
open scoped BigOperators

namespace GoldbachBeaumontLocalBessel
noncomputable section

theorem wave_norm (n : ℕ) (t : ℝ) : ‖GoldbachBeaumontSampling.wave n t‖ = 1 := by
  rw [GoldbachBeaumontSampling.wave_eq, Complex.norm_exp]
  simp

theorem wave_add (m n : ℕ) (t : ℝ) :
    GoldbachBeaumontSampling.wave (m+n) t =
      GoldbachBeaumontSampling.wave m t * GoldbachBeaumontSampling.wave n t := by
  unfold GoldbachBeaumontSampling.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_wave (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n t) =
      Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [GoldbachBeaumontSampling.wave_eq, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def maskedCoeff (W : Set ℝ) (P : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, W.indicator
    (fun u => P u * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n u)) t

def shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) : ℂ :=
  W.indicator P t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave y t)

theorem shiftedMask_norm (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) :
    ‖shiftedMask W P y t‖ = W.indicator (fun u => ‖P u‖) t := by
  simp only [shiftedMask, norm_mul, Complex.norm_conj, wave_norm, mul_one]
  by_cases ht : t ∈ W <;> simp [ht]

theorem coeff_shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y k : ℕ) :
    coeff (shiftedMask W P y) k = maskedCoeff W P (y+k) := by
  unfold coeff maskedCoeff
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ W
  · simp only [shiftedMask, Set.indicator_of_mem ht, wave_add, map_mul]
    ring
  · simp [shiftedMask, ht]

theorem shiftedMask_integrable (W : Set ℝ) (hW : MeasurableSet W)
    (P : ℝ → ℂ) (hP : Continuous P) (y : ℕ) (a b : ℝ) :
    IntervalIntegrable (shiftedMask W P y) volume a b := by
  have hi := hP.intervalIntegrable (μ := volume) a b
  have hm : IntervalIntegrable (W.indicator P) volume a b :=
    ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  apply hm.mul_continuousOn
  apply Continuous.continuousOn
  unfold GoldbachBeaumontSampling.wave
  fun_prop

end
end GoldbachBeaumontLocalBessel

end

/- Source: BeaumontFinish.lean -/
section

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumont GoldbachBeaumontMainArc GoldbachBeaumontFourier
open GoldbachBeaumontParameters GoldbachBeaumontLocalBessel

namespace GoldbachBeaumontFinish
noncomputable section

end
end GoldbachBeaumontFinish

end

/- Source: BeaumontHeathBrown.lean -/
section

/-!
Finite Heath--Brown identity and coefficient bounds adapted from
CGandGameEngineLearner/goldbach-proofs, ShortProgressionsMeanTheta.lean,
SHA256 15330d5abe787aaf6554ebf45c92afb4b1754d44e171332573907a7ea24013e7. The original proof attributes the finite identity to
D. Koukoulopoulos, Primes in short arithmetic progressions, arXiv:1405.6592.
The harmonic convolution proof retains its upstream Apache-2.0 notices below.
-/
section

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace GoldbachBeaumontDivisor
private abbrev tau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

/-- Every divisor of ab has a factorization into a divisor of a times one of b.
Counting all pairs only increases the sum. -/
private theorem divisor_product_cover (f : ℕ → ℕ) (a b : ℕ) :
    (∑ d ∈ (a*b).divisors, f d) ≤ ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, f (u*v) := by
  classical
  let S := a.divisors ×ˢ b.divisors
  have hcov : (a*b).divisors ⊆ S.image (fun p : ℕ × ℕ => p.1*p.2) := by
    intro d hd
    obtain ⟨hd,hab⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    apply mem_image.mpr
    exact ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hab⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hab⟩⟩, he.symm⟩
  calc _ ≤ ∑ d ∈ S.image (fun p : ℕ × ℕ => p.1*p.2), f d := sum_le_sum_of_subset hcov
       _ ≤ ∑ p ∈ S, f (p.1*p.2) := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
       _ = _ := Finset.sum_product ..

private theorem tau_submul (k a b : ℕ) : tau k (a*b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
      simp [tau, ha, hb]
  | succ k ih =>
    simp only [tau, pow_succ, ArithmeticFunction.mul_zeta_apply]
    refine (divisor_product_cover _ a b).trans ?_
    rw [sum_mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => ih u v

/-- The usual pointwise coefficient majorant τ_k(n)τ_m(n) ≤ τ_{km}(n),
including repeated prime factors. -/
theorem divisor_tuple_mul_le (k m n : ℕ) : tau k n * tau m n ≤ tau (k*m) n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 1
    · subst n
      have h : (tau m).IsMultiplicative := isMultiplicative_zeta.pow
      simp [h.map_one, tau]
    · simp [tau, hn]
  | succ k ih =>
    rw [Nat.succ_mul, tau, pow_succ, ArithmeticFunction.mul_apply, Finset.sum_mul]
    change _ ≤ (ArithmeticFunction.zeta^(k*m+m)) n
    rw [pow_add, ArithmeticFunction.mul_apply]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hpos : d.2 ≠ 0 := by rintro h; simp [h] at hprod; omega
    simp only [ArithmeticFunction.zeta_apply_ne hpos, mul_one]
    calc
      _ ≤ tau k d.1 * (tau m d.1 * tau m d.2) := by
        apply Nat.mul_le_mul_left
        simpa only [hprod] using tau_submul m d.1 d.2
      _ = (tau k d.1 * tau m d.1) * tau m d.2 := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (ih d.1)

/-- Finite convolution and harmonic-sum bounds adapted from OpenAI's
openai/math, OAI.NumberTheory.EgyptianFractions.DivisorTupleBounds (Apache-2.0),
revision 3344da59991ed94f9ba711217b29c1d760badfa6, via BinaryShiftShortMixedEnergy
in goldbach-proofs, 78cbbee038c13a0f164cbbd96639a17feccb3d87. -/
private lemma sum_divisorsAntidiagonal_le_rectangle (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x

/-- The harmonic norm on an initial interval is submultiplicative for
Dirichlet convolution of nonnegative arithmetic functions. -/
theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      sum_divisorsAntidiagonal_le_rectangle N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

lemma zeta_harmonic_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]

/-- The harmonic sum over ordered `k`-factor tuples has at most the expected
`k` logarithmic factors. -/
theorem divisorTuple_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (tau k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [tau, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := harmonic_convolution_le (ArithmeticFunction.zeta ^ k)
      ArithmeticFunction.zeta N
    rw [zeta_harmonic_sum] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (tau k n : ℝ) / n) *
          (harmonic N : ℝ) := by simpa [tau, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm

/-- Weighted coefficient energy for the critical-line normalization in
Koukoulopoulos Lemma 3.2, for the entire range of real r ≥ 0. -/
theorem critical_divisor_energy (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ ((ArithmeticFunction.zeta ^ m) n : ℝ) * (Real.log n)^r) :
    (∑ n ∈ Icc 1 N, ‖a n‖^2/(n:ℝ)) ≤
      ((Real.log N)^r)^2 * (1+Real.log N)^(m*m) := by
  have hn (n : ℕ) (h : n ∈ Icc 1 N) : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp h).1
  have hlog (n : ℕ) (h : n ∈ Icc 1 N) : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (mem_Icc.mp h).1)
  have hH : (0:ℝ) ≤ (harmonic N : ℝ) := by rw [harmonic, Rat.cast_sum]; positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ((Real.log N)^r)^2 * (((tau (m*m)) n : ℝ) / n) := by
      apply sum_le_sum
      intro n h
      have hh := pow_le_pow_left₀ (norm_nonneg _) (ha n h) 2
      rw [mul_pow] at hh
      have ht : ((tau m n : ℝ))^2 ≤ (tau (m*m) n : ℝ) := by
        exact_mod_cast (by simpa only [pow_two] using divisor_tuple_mul_le m m n :
          (tau m n)^2 ≤ tau (m*m) n)
      have hl := Real.rpow_le_rpow (hlog n h)
        (Real.log_le_log (hn n h) (by exact_mod_cast (mem_Icc.mp h).2 : (n:ℝ) ≤ N)) hr
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (hn n h).le
      refine hh.trans ?_
      rw [mul_comm (((Real.log N)^r)^2) _]
      exact mul_le_mul ht (pow_le_pow_left₀ (Real.rpow_nonneg (hlog n h) _) hl 2)
        (sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((divisorTuple_harmonic_le (m*m) N).trans
      (pow_le_pow_left₀ hH (harmonic_le_one_add_log N) _)) (sq_nonneg _)

end GoldbachBeaumontDivisor

end
section

/-!
# Finite Heath--Brown identity

The coefficient identity at the start of §4 of D. Koukoulopoulos,
*Primes in short arithmetic progressions* (arXiv:1405.6592), before any dyadic
or smooth splitting. A term indexed by `j` below has `2 * (j + 1)` factors.

The truncation convention agrees with `truncateArithmetic` in the local
`goldbach-short-progressions/lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean`.
-/

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GoldbachBeaumontHeathBrown

noncomputable section

/-- Truncate the coefficients of an arithmetic function to `n ≤ H`. -/
def truncate (f : (ArithmeticFunction ℝ)) (H : ℕ) : (ArithmeticFunction ℝ) := ⟨fun n => if n ≤ H then f n else 0, by simp⟩

@[simp]
theorem truncate_apply (f : (ArithmeticFunction ℝ)) (H n : ℕ) : truncate f H n = if n ≤ H then f n else 0 :=
  rfl

private theorem convolution_vanishes_below {f g : (ArithmeticFunction ℝ)} {a b : ℕ}
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a * b, (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 < a
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < b := by
      by_contra! h
      exact (not_le_of_gt hn) (hp' ▸ Nat.mul_le_mul (Nat.le_of_not_gt ha) h)
    rw [hg _ hb, mul_zero]

private theorem power_vanishes_below {f : (ArithmeticFunction ℝ)} {a : ℕ} (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
      intro n hn
      have hn' : n = 0 := by simpa using hn
      simp [hn']
  | succ k ih => simpa only [pow_succ] using convolution_vanishes_below ih hf

/-- The truncated (μ : ArithmeticFunction ℝ)öbius series inverts zeta below the first discarded index.
After taking `k` convolution powers the cutoff becomes `(H + 1)^k`. -/
theorem heathBrown_remainder_vanishes (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    (Λ * (1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)) ^ k) n = 0 := by
  have hinv : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have heq : 1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ) = ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) * (ζ : ArithmeticFunction ℝ) := by
    rw [sub_mul, hinv]
  have hcut : ∀ m < H + 1, ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) m = 0 := by
    intro m hm
    change (μ : ArithmeticFunction ℝ) m - truncate (μ : ArithmeticFunction ℝ) H m = 0
    simp [Nat.le_of_lt_succ hm]
  have hbase (f : (ArithmeticFunction ℝ)) : ∀ m < 1, f m = 0 := by
    intro m hm
    have hm' : m = 0 := by omega
    simp [hm']
  have herror : ∀ m < H + 1, (1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ) : (ArithmeticFunction ℝ)) m = 0 := by
    rw [heq]
    simpa only [mul_one] using convolution_vanishes_below hcut (hbase (ζ : ArithmeticFunction ℝ))
  exact convolution_vanishes_below (hbase Λ) (power_vanishes_below herror k)
    n (by simpa using hn)

/-- The convolution product for the `(j+1)`-st term. -/
def block (H j : ℕ) : (ArithmeticFunction ℝ) := ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ j * (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1)

private theorem alternating_expansion (F : (ArithmeticFunction ℝ)) (k : ℕ) :
    1 - (1 - F) ^ k =
      ∑ j ∈ Finset.range k, ((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * F ^ (j + 1) := by
  rw [sub_eq_add_neg 1 F, add_comm 1 (-F), add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [show 1 - ((∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : (ArithmeticFunction ℝ))) + 1) =
      -(∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : (ArithmeticFunction ℝ))) by abel,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow F (j + 1), pow_succ (-1 : (ArithmeticFunction ℝ)) j]
  ring

private theorem eval_sum {ι : Type*} (S : Finset ι) (f : ι → (ArithmeticFunction ℝ)) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [Finset.sum_insert hi, ih]

private theorem coefficient_apply (k j : ℕ) (f : (ArithmeticFunction ℝ)) (n : ℕ) :
    (((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * f) n =
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * f n := by
  have hcast (z : ℤ) (f : (ArithmeticFunction ℝ)) : ((z : (ArithmeticFunction ℝ)) * f) n = (z : ℝ) * f n := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    rfl
  calc
    _ = (((( (-1 : ℤ) ^ j * (k.choose (j + 1) : ℤ)) : ℤ) : (ArithmeticFunction ℝ)) * f) n := by
      push_cast
      rfl
    _ = _ := by
      rw [hcast]
      push_cast
      rfl

/-- Heath--Brown's finite identity, valid at every `n < (H + 1)^k`, including
`n ≤ H^k` for `k > 0`. The untruncated factors are `log` and `j` copies of zeta. -/
theorem heathBrown_apply (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    Λ n = ∑ j ∈ Finset.range k,
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * block H j n := by
  let F : (ArithmeticFunction ℝ) := truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)
  have hzero : (Λ * (1 - F) ^ k) n = 0 := heathBrown_remainder_vanishes H k n hn
  have hfinite : Λ n = (Λ * (1 - (1 - F) ^ k)) n := by
    rw [mul_sub, mul_one]
    change Λ n = Λ n - (Λ * (1 - F) ^ k) n
    rw [hzero, sub_zero]
  rw [hfinite, alternating_expansion, Finset.mul_sum, eval_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Λ * (((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * F ^ (j + 1)) =
      ((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * (Λ * F ^ (j + 1)) by ring,
    coefficient_apply]
  have hblock : Λ * F ^ (j + 1) = block H j := by
    calc
      _ = (Λ * (ζ : ArithmeticFunction ℝ)) * (ζ : ArithmeticFunction ℝ) ^ j * (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1) := by
        dsimp only [F]
        rw [mul_pow, pow_succ' (ζ : ArithmeticFunction ℝ)]
        ring
      _ = _ := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]; rfl
  rw [hblock]

/-- The zero-based factor list before inserting smooth or dyadic cutoffs. -/
def factor (H j i : ℕ) : (ArithmeticFunction ℝ) := if i = 0 then ArithmeticFunction.log else if i < j + 1 then (ζ : ArithmeticFunction ℝ) else truncate (μ : ArithmeticFunction ℝ) H

/-- Exactly `j+1` non-(μ : ArithmeticFunction ℝ)öbius factors followed by `j+1` truncated (μ : ArithmeticFunction ℝ)öbius factors. -/
theorem block_eq_prod (H j : ℕ) :
    block H j = ∏ i ∈ Finset.range (2 * (j + 1)), factor H j i := by
  rw [two_mul, Finset.prod_range_add, Finset.prod_range_succ' (factor H j)]
  have hfirst : (∏ i ∈ Finset.range j, factor H j (i + 1)) = (ζ : ArithmeticFunction ℝ) ^ j := by
    calc
      _ = ∏ _i ∈ Finset.range j, (ζ : ArithmeticFunction ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hil : i + 1 < j + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        simp [factor, hil]
      _ = _ := by simp
  have hsecond : (∏ i ∈ Finset.range (j + 1), factor H j (j + 1 + i)) =
      (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1) := by
    calc
      _ = ∏ _i ∈ Finset.range (j + 1), truncate (μ : ArithmeticFunction ℝ) H := by
        apply Finset.prod_congr rfl
        intro i _
        simp [factor, show ¬ (j + 1 + i < j + 1) by omega]
      _ = _ := by simp
  rw [hfirst, hsecond]
  simp [block, factor, mul_comm]

/-- Apply the coefficient formula to any finite collection of terms with a complex
weight. In particular the weight may be a Dirichlet character. -/
theorem heathBrown_weighted_sum (H k : ℕ) (S : Finset ℕ) (w : ℕ → ℂ)
    (hS : ∀ n ∈ S, n < (H + 1) ^ k) :
    (∑ n ∈ S, (Λ n : ℂ) * w n) =
      ∑ j ∈ Finset.range k, ((-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)) *
        ∑ n ∈ S, (block H j n : ℂ) * w n := by
  calc
    _ = ∑ n ∈ S, ∑ j ∈ Finset.range k,
        ((-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)) * (block H j n : ℂ) * w n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [heathBrown_apply H k n (hS n hn)]
      push_cast
      rw [Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The cutoff in the paper is the floor of the real `k`-th root of the
coefficient range. -/
def rangeCutoff (X : ℝ) (k : ℕ) : ℕ := ⌊X ^ (1 / (k : ℝ))⌋₊

theorem lt_rangeCutoff_power {X : ℝ} (hX : 0 ≤ X) {k n : ℕ} (hk : 0 < k) (hn : (n : ℝ) ≤ X) :
    n < (rangeCutoff X k + 1) ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hroot : (X ^ (1 / (k : ℝ))) ^ k = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, one_div_mul_cancel hk', Real.rpow_one]
  have hf : X ^ (1 / (k : ℝ)) < (rangeCutoff X k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt := pow_lt_pow_left₀ hf (Real.rpow_nonneg hX _) hk.ne'
  rw [hroot] at hlt
  exact_mod_cast hn.trans_lt hlt

private theorem convolution_pointwise_congr {X n : ℕ} {a b c d : (ArithmeticFunction ℝ)}
    (ha : ∀ m ≤ X, a m = c m) (hb : ∀ m ≤ X, b m = d m) (hn : n ≤ X) :
    (a * b) n = (c * d) n := by
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp', hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : p.1 ∣ n := ⟨p.2, hp'.symm⟩
  have h2 : p.2 ∣ n := ⟨p.1, by simpa only [mul_comm] using hp'.symm⟩
  rw [ha _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h1).trans hn),
    hb _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2).trans hn)]

private theorem product_pointwise_congr {ι : Type*} (S : Finset ι) {X : ℕ} {a b : ι → (ArithmeticFunction ℝ)}
    (h : ∀ i ∈ S, ∀ n ≤ X, a i n = b i n) :
    ∀ n ≤ X, (∏ i ∈ S, a i) n = (∏ i ∈ S, b i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      intro n hn
      simp only [Finset.prod_insert hi]
      exact convolution_pointwise_congr (h i (Finset.mem_insert_self i S))
        (ih fun t ht => h t (Finset.mem_insert_of_mem ht)) hn

/-- Finite localization of a convolution block. Only a partition on coefficients
up to `X` is required. This identity does not assert that a smooth dyadic
partition exists or bound the number of resulting boxes. -/
theorem block_apply_eq_sum_boxes {ι : Type*} (H j X n : ℕ) (hn : n ≤ X)
    (boxes : ℕ → Finset ι) (piece : ℕ → ι → (ArithmeticFunction ℝ))
    (hpiece : ∀ i ∈ Finset.range (2 * (j + 1)), ∀ m ≤ X,
      factor H j i m = (∑ b ∈ boxes i, piece i b) m) :
    let S := Finset.range (2 * (j + 1))
    block H j n = ∑ b ∈ S.pi boxes, (∏ i ∈ S.attach, piece i.1 (b i.1 i.2)) n := by
  dsimp only
  rw [block_eq_prod, product_pointwise_congr _ hpiece n hn, Finset.prod_sum, eval_sum]

end
end GoldbachBeaumontHeathBrown

end
section

namespace GoldbachBeaumontCoefficient

open scoped BigOperators

abbrev AF := ArithmeticFunction ℂ

private theorem convolution_coeff {f g : AF} {a b d e : ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ ((ArithmeticFunction.zeta^a) n : ℝ) * (Real.log n)^d)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ ((ArithmeticFunction.zeta^b) n : ℝ) * (Real.log n)^e)
    (n : ℕ) : ‖(f*g) n‖ ≤ ((ArithmeticFunction.zeta^(a+b)) n : ℝ) * (Real.log n)^(d+e) := by
  simp only [pow_add ArithmeticFunction.zeta, ArithmeticFunction.mul_apply, Nat.cast_sum, Nat.cast_mul]
  calc
    ‖∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2‖ ≤
        ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1 * g p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, (((ArithmeticFunction.zeta^a) p.1 : ℝ) *
        ((ArithmeticFunction.zeta^b) p.2 : ℝ)) * (Real.log n)^(d+e) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hm, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp₁ : 0 < p.1 := Nat.pos_of_ne_zero (fun hp' => hn (by rw [← hm, hp', zero_mul]))
      have hp₂ : 0 < p.2 := Nat.pos_of_ne_zero (fun hp' => hn (by rw [← hm, hp', mul_zero]))
      have h₁ : 1 ≤ (p.1 : ℝ) := by exact_mod_cast hp₁
      have h₂ : 1 ≤ (p.2 : ℝ) := by exact_mod_cast hp₂
      have hm₁ : p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p.2, hm.symm⟩
      have hm₂ : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p.1, by rw [← hm, mul_comm]⟩
      have hl₁ : Real.log (p.1 : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hm₁)
      have hl₂ : Real.log (p.2 : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hm₂)
      have hleft := (hf p.1 hp₁).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg h₁) hl₁ d) (Nat.cast_nonneg _))
      have hright := (hg p.2 hp₂).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg h₂) hl₂ e) (Nat.cast_nonneg _))
      rw [norm_mul, pow_add]
      exact (mul_le_mul hleft hright (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_mul]

/-- The product of finitely many bounded/logarithmic coefficient sequences has
the expected divisor budget and the sum of their logarithmic exponents. -/
theorem convolution_product_coeff {ι : Type*} (s : Finset ι) (f : ι → AF) (d : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ n : ℕ, 1 ≤ n → ‖f i n‖ ≤ (Real.log n)^d i) (n : ℕ) :
    ‖(∏ i ∈ s, f i) n‖ ≤ ((ArithmeticFunction.zeta^s.card) n : ℝ) *
      (Real.log n)^(∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    by_cases hn : n = 1 <;> simp [hn]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm s.card]
    apply convolution_coeff _ (fun n _ => ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) n)
    intro m hm
    simpa [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hm)] using
      hf i (Finset.mem_insert_self _ _) m hm

end GoldbachBeaumontCoefficient
end

namespace GoldbachBeaumontDivisor
open Finset
open scoped BigOperators

/-- Unweighted coefficient energy for an arbitrary bounded/logarithmic
Dirichlet-convolution block. -/
theorem divisor_energy (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ ((ArithmeticFunction.zeta ^ m) n : ℝ) * (Real.log n)^r) :
    (∑ n ∈ Icc 1 N, ‖a n‖^2) ≤
      (N : ℝ) * (((Real.log N)^r)^2 * (1+Real.log N)^(m*m)) := by
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      ‖a n‖^2 ≤ (N : ℝ) * (‖a n‖^2/(n:ℝ)) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    calc
      _ = (n : ℝ) * (‖a n‖^2/(n:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ N) (by positivity)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * (‖a n‖^2/(n:ℝ)) := sum_le_sum hpoint
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, ‖a n‖^2/(n:ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (critical_divisor_energy N m r hr a ha) (Nat.cast_nonneg _)
end GoldbachBeaumontDivisor

namespace GoldbachBeaumontGrouping
open Finset
open scoped BigOperators

/-- Greedy crossing of a product threshold. This is the finite combinatorial
step that creates a Type II block from factors each at most A. -/
theorem exists_subset_prod_between {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {A : ℝ} (hA : 1 ≤ A) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ A)
    (hprod : A ≤ ∏ i ∈ s, v i) :
    ∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ A^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hAeq : A = 1 := le_antisymm (by simpa using hprod) hA
      exact ⟨∅, by simp, by simp [hAeq], by simp [hAeq]⟩
  | insert i s hi ih =>
      by_cases hs : A ≤ ∏ j ∈ s, v j
      · obtain ⟨t, hts, htlo, hthi⟩ := ih
          (fun j hj => hv j (mem_insert_of_mem hj)) hs
        exact ⟨t, hts.trans (subset_insert _ _), htlo, hthi⟩
      · refine ⟨insert i s, subset_rfl, hprod, ?_⟩
        rw [prod_insert hi, pow_two]
        exact mul_le_mul (hv i (mem_insert_self _ _)).2 (le_of_not_ge hs)
          (prod_nonneg (fun j hj => (hv j (mem_insert_of_mem hj)).1))
          (zero_le_one.trans hA)

/-- Either there is a factor grouping in [A,B], or the entire small-factor
product is below A and at most two factors remain. The parameters are abstract;
for the application A is a power of log X and B is sqrt X divided by that power. -/
theorem typeII_or_two_large {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {A B X : ℝ} (hA : 1 ≤ A) (hAB : A^2 ≤ B)
    (hv : ∀ i ∈ s, 1 ≤ v i) (hprod : (∏ i ∈ s, v i) ≤ X)
    (hcube : X < B^3) :
    (∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ B) ∨
      ((∏ i ∈ s.filter (fun i => v i < A), v i) < A ∧
        (s.filter (fun i => B < v i)).card ≤ 2 ∧
        ∀ i ∈ s, v i < A ∨ B < v i) := by
  classical
  by_cases hmid : ∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ B
  · exact Or.inl hmid
  right
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := (sq_nonneg A).trans hAB
  have hgap (i : ι) (hi : i ∈ s) : v i < A ∨ B < v i := by
    by_cases hlo : v i < A
    · exact Or.inl hlo
    · right
      by_contra! hhi
      apply hmid
      exact ⟨{i}, singleton_subset_iff.mpr hi, by simpa using (le_of_not_gt hlo),
        by simpa using hhi⟩
  have hsmall : (∏ i ∈ s.filter (fun i => v i < A), v i) < A := by
    by_contra! h
    obtain ⟨t, hts, htlo, hthi⟩ := exists_subset_prod_between
      (s.filter (fun i => v i < A)) v hA (fun i hi =>
        ⟨zero_le_one.trans (hv i (mem_filter.mp hi).1), (mem_filter.mp hi).2.le⟩) h
    exact hmid ⟨t, hts.trans (filter_subset _ _), htlo, hthi.trans hAB⟩
  have hlarge : (s.filter (fun i => B < v i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨t, hts, htcard⟩ := exists_subset_card_eq (by omega :
      3 ≤ (s.filter (fun i => B < v i)).card)
    have hts' : t ⊆ s := hts.trans (filter_subset _ _)
    have hp : B^3 ≤ ∏ i ∈ t, v i := by
      have h := prod_le_prod₀ (s := t) (f := fun _ => B) (g := v)
        (fun _ _ => hB0) (fun i hi => (mem_filter.mp (hts hi)).2.le)
      simpa [htcard] using h
    have hup : (∏ i ∈ t, v i) ≤ ∏ i ∈ s, v i :=
      prod_le_prod_of_subset_of_one_le₀ hts'
        (fun i hi => zero_le_one.trans (hv i (hts' hi))) (fun i hi _ => hv i hi)
    exact (not_le_of_gt hcube) (hp.trans (hup.trans hprod))
  exact ⟨hsmall, hlarge, hgap⟩

end GoldbachBeaumontGrouping

end

/- Source: BeaumontSharpBoxes.lean -/
section

/-! Sharp dyadic boxes for the finite Heath--Brown identity. Every factor uses
[2^b,2^(b+1)); the Möbius factors retain their exact truncation cutoff. -/

namespace GoldbachBeaumontSharpBoxes
open Finset ArithmeticFunction GoldbachBeaumontHeathBrown
open scoped BigOperators Classical ArithmeticFunction.Moebius
noncomputable section

abbrev AF := ArithmeticFunction ℝ

def indices (X : ℕ) : Finset ℕ := range (Nat.log 2 X + 1)

def piece (f : AF) (b : ℕ) : AF :=
  ⟨fun n => if 2^b ≤ n ∧ n < 2^(b+1) then f n else 0, by
    have hp : 0 < (2 : ℕ)^b := pow_pos (by decide) _
    simp [show ¬ (2 : ℕ)^b ≤ 0 by omega]⟩

@[simp] theorem piece_apply (f : AF) (b n : ℕ) :
    piece f b n = if 2^b ≤ n ∧ n < 2^(b+1) then f n else 0 := rfl

private theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [sum_insert hi, ih]

/-- Exact sharp partition including n=1 and all dyadic endpoints. -/
theorem piece_partition (X : ℕ) (f : AF) {n : ℕ} (hn : n ≤ X) :
    f n = (∑ b ∈ indices X, piece f b) n := by
  by_cases hn0 : n = 0
  · subst n
    simp
  have hj : Nat.log 2 n ∈ indices X := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right hn))
  rw [eval_sum, sum_eq_single (Nat.log 2 n)]
  · simp [Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by decide : 1 < 2) n]
  · intro b hb hbj
    have hnot : ¬ (2^b ≤ n ∧ n < 2^(b+1)) := by
      intro hh
      exact hbj (Nat.log_eq_of_pow_le_of_lt_pow hh.1 hh.2).symm
    simp [hnot]
  · exact fun h => (h hj).elim

theorem piece_partition_supported (X : ℕ) (f : AF)
    (hf : ∀ n > X, f n = 0) : f = ∑ b ∈ indices X, piece f b := by
  ext n
  by_cases hn : n ≤ X
  · exact piece_partition X f hn
  · rw [eval_sum]
    simp [hf n (lt_of_not_ge hn)]

theorem piece_support {f : AF} {b n : ℕ} (h : piece f b n ≠ 0) :
    2^b ≤ n ∧ n < 2^(b+1) := by
  by_contra hh
  simp [hh] at h

def isMobius (j i : ℕ) : Bool := decide (j+1 ≤ i)
def slots (j : ℕ) : Finset ℕ := range (2*(j+1))
abbrev Choice (j : ℕ) := ∀ i ∈ slots j, ℕ

def choices (X H j : ℕ) : Finset (Choice j) :=
  (slots j).pi (fun i => indices (if isMobius j i then H else X))
def boxFactor (H j i b : ℕ) : AF := piece (factor H j i) b
def boxProduct (H j : ℕ) (b : Choice j) : AF :=
  ∏ i ∈ (slots j).attach, boxFactor H j i.1 (b i.1 i.2)

theorem factor_partition (X H j i : ℕ) {n : ℕ} (hn : n ≤ X) :
    factor H j i n =
      (∑ b ∈ indices (if isMobius j i then H else X), boxFactor H j i b) n := by
  by_cases hi : j+1 ≤ i
  · have hi0 : i ≠ 0 := by omega
    have hs : ∀ m > H, factor H j i m = 0 := by
      intro m hm
      simp [factor, hi0, not_lt.mpr hi, not_le.mpr hm]
    simpa [isMobius, hi, boxFactor] using
      congrArg (fun f : AF => f n) (piece_partition_supported H (factor H j i) hs)
  · simpa [isMobius, hi, boxFactor] using piece_partition X (factor H j i) hn

theorem block_partition (X H j : ℕ) {n : ℕ} (hn : n ≤ X) :
    block H j n = ∑ b ∈ choices X H j, boxProduct H j b n := by
  exact block_apply_eq_sum_boxes H j X n hn
    (fun i => indices (if isMobius j i then H else X)) (boxFactor H j)
    (fun i _ m hm => factor_partition X H j i hm)

theorem card_choices_le (X H j : ℕ) (hH : H ≤ X) :
    (choices X H j).card ≤ (Nat.log 2 X+1)^(2*(j+1)) := by
  unfold choices
  rw [card_pi]
  have hcap (i : ℕ) : (if isMobius j i then H else X) ≤ X := by
    split
    · exact hH
    · exact le_rfl
  calc
    _ ≤ ∏ i ∈ slots j, (Nat.log 2 X+1) := prod_le_prod fun i _ => by
      simp only [indices, card_range]
      exact Nat.add_le_add_right (Nat.log_mono_right (hcap i)) 1
    _ = _ := by simp [slots]

/-- The exact finite identity after sharp boxing; the complex weight is
arbitrary, so it includes additive characters and moving-window masks. -/
theorem heathBrown_weighted_sum_boxed (X H k : ℕ) (S : Finset ℕ) (w : ℕ → ℂ)
    (hS : ∀ n ∈ S, n ≤ X) (hX : X < (H+1)^k) :
    (∑ n ∈ S, (vonMangoldt n : ℂ)*w n) =
      ∑ j ∈ range k, ((-1 : ℂ)^j * (k.choose (j+1) : ℂ)) *
        ∑ b ∈ choices X H j, ∑ n ∈ S, (boxProduct H j b n : ℂ)*w n := by
  rw [heathBrown_weighted_sum H k S w (fun n hn => (hS n hn).trans_lt hX)]
  apply sum_congr rfl
  intro j hj
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [block_partition X H j (hS n hn)]
  push_cast
  rw [sum_mul]

/-- Each sharp box scale is at most its own coefficient cutoff. -/
theorem choice_lower_le {X H j : ℕ} {b : Choice j}
    (hb : b ∈ choices X H j) {i : ℕ} (hi : i ∈ slots j)
    (hcap : (if isMobius j i then H else X) ≠ 0) :
    2^(b i hi) ≤ (if isMobius j i then H else X) := by
  have hbi := mem_pi.mp hb i hi
  have hlo : b i hi ≤ Nat.log 2 (if isMobius j i then H else X) :=
    Nat.le_of_lt_succ (mem_range.mp hbi)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlo).trans
    (Nat.pow_log_le_self 2 hcap)

private theorem convolution_coefficient_support {f g : ArithmeticFunction ℝ}
    {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ k : ℕ, f k ≠ 0 → a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)
    (hg : ∀ k : ℕ, g k ≠ 0 → c ≤ (k : ℝ) ∧ (k : ℝ) ≤ d)
    {n : ℕ} (hn : (f * g) n ≠ 0) : a * c ≤ n ∧ (n : ℝ) ≤ b * d := by
  obtain ⟨p, hp, hv⟩ : ∃ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 ≠ 0 := by
    by_contra! h
    exact hn (by rw [ArithmeticFunction.mul_apply]; exact Finset.sum_eq_zero h)
  have hf' := hf p.1 (left_ne_zero_of_mul hv)
  have hg' := hg p.2 (right_ne_zero_of_mul hv)
  have heq : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← heq]
  exact ⟨mul_le_mul hf'.1 hg'.1 hc (Nat.cast_nonneg p.1),
    mul_le_mul hf'.2 hg'.2 (Nat.cast_nonneg p.2) (ha.trans (hf'.1.trans hf'.2))⟩

/-- A nonzero coefficient of a box is supported between the products of the
individual lower and upper endpoints. -/
theorem product_coefficient_support {ι : Type*} (I : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (a b : ι → ℝ)
    (hpos : ∀ i ∈ I, 0 ≤ a i)
    (hf : ∀ i ∈ I, ∀ k : ℕ, f i k ≠ 0 → a i ≤ (k : ℝ) ∧ (k : ℝ) ≤ b i)
    {n : ℕ} (hn : (∏ i ∈ I, f i) n ≠ 0) :
    (∏ i ∈ I, a i) ≤ n ∧ (n : ℝ) ≤ ∏ i ∈ I, b i := by
  classical
  induction I using Finset.induction_on generalizing n with
  | empty =>
      have hn' : n = 1 := by
        by_contra h
        exact hn (by simp [h])
      simp [hn']
  | insert i I hi ih =>
      have he : ∀ t ∈ I, t ∈ insert i I := fun _ => Finset.mem_insert_of_mem
      simp only [Finset.prod_insert hi] at hn ⊢
      exact convolution_coefficient_support (hpos i (Finset.mem_insert_self i I))
        (Finset.prod_nonneg (fun t ht => hpos t (he t ht))) (hf i (Finset.mem_insert_self i I))
        (fun k hk => ih (fun t ht => hpos t (he t ht)) (fun t ht => hf t (he t ht)) hk) hn

/-- Exact support bounds for any subproduct of the sharp dyadic factors. -/
theorem subproduct_support {j H : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    {n : ℕ} (hn : (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n ≠ 0) :
    (∏ i ∈ t, ((2 : ℝ)^(b i.1 i.2))) ≤ n ∧
      (n : ℝ) ≤ ∏ i ∈ t, ((2 : ℝ)^(b i.1 i.2 + 1)) := by
  apply product_coefficient_support t _ _ _ (fun _ _ => by positivity) _ hn
  intro i hi k hk
  have h := piece_support (f := factor H j i.1) hk
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2.le

/-- A contributing box has product of upper dyadic lengths at most 2^(number of slots)
times the coefficient cap. This is the constant lost by grouping upper lengths. -/
theorem contributing_upper_product {j H : ℕ} (b : Choice j) {n : ℕ}
    (hn : boxProduct H j b n ≠ 0) :
    (∏ i ∈ (slots j).attach, ((2 : ℝ)^(b i.1 i.2 + 1))) ≤
      (2 : ℝ)^(2*(j+1)) * n := by
  have hs := subproduct_support b (slots j).attach hn
  simp_rw [pow_succ]
  rw [prod_mul_distrib, prod_const]
  rw [mul_comm]
  have hcard : ((slots j).attach).card = 2*(j+1) := by simp [slots]
  rw [hcard]
  exact mul_le_mul_of_nonneg_left hs.1 (by positivity)

/-- Real arithmetic coefficients as a complex arithmetic function. -/
def complexCoeffs (f : AF) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩
@[simp] theorem complexCoeffs_apply (f : AF) (n : ℕ) :
    complexCoeffs f n = (f n : ℂ) := rfl

theorem complexCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → AF) :
    complexCoeffs (∏ i ∈ s, f i) = ∏ i ∈ s, complexCoeffs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext n
      by_cases h : n = 1 <;> simp [h]
  | insert i s hi ih =>
      simp only [prod_insert hi, ← ih]
      ext n
      simp [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

def logDegree (i : ℕ) : ℕ := if i = 0 then 1 else 0

theorem factor_coeff_bound (H j i b n : ℕ) (hn : 1 ≤ n) :
    ‖complexCoeffs (boxFactor H j i b) n‖ ≤ (Real.log n)^logDegree i := by
  rw [complexCoeffs_apply, Complex.norm_real, Real.norm_eq_abs, boxFactor, piece_apply]
  have hL := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
  split
  · unfold factor logDegree
    split_ifs
    · simp [ArithmeticFunction.log_apply, abs_of_nonneg hL]
    · simp [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hn)]
    · rw [truncate_apply]
      split
      · simpa using (show |((μ n : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (@abs_moebius_le_one n))
      · simp
  · simp only [abs_zero]
    exact pow_nonneg hL _

theorem subproduct_coeff_bound {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (n : ℕ) :
    ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖ ≤
      ((ArithmeticFunction.zeta^t.card) n : ℝ) *
        (Real.log n)^(∑ i ∈ t, logDegree i.1) := by
  change ‖complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n‖ ≤ _
  rw [complexCoeffs_prod]
  exact GoldbachBeaumontCoefficient.convolution_product_coeff t _ _
    (fun i _ n hn => factor_coeff_bound H j i.1 (b i.1 i.2) n hn) n

theorem subproduct_log_degree {j : ℕ} (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) : (∑ i ∈ t, logDegree i.1) ≤ 1 := by
  have h := sum_le_sum_of_subset ht (f := fun i => logDegree i.1)
  have hwhole : (∑ i ∈ (slots j).attach, logDegree i.1) ≤ 1 := by
    rw [sum_attach]
    simp [logDegree, sum_ite_eq', slots]
  exact h.trans hwhole

/-- Exact L2 coefficient budget for any of the two grouped HB factors. -/
theorem subproduct_energy {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (M : ℕ) :
    (∑ n ∈ Icc 1 M, ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖^2) ≤
      (M : ℝ) * (((Real.log M)^(∑ i ∈ t, logDegree i.1))^2 *
        (1+Real.log M)^(t.card*t.card)) := by
  have h := GoldbachBeaumontDivisor.divisor_energy M t.card
    ((∑ i ∈ t, logDegree i.1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    (fun n => ((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)) (by
      intro n hn
      rw [Real.rpow_natCast]
      exact subproduct_coeff_bound b t n)
  simpa only [Real.rpow_natCast] using h

/-- A convenient uniform HB3 budget. It deliberately allows the full six-factor
moment exponent for either grouped coefficient sequence. -/
theorem subproduct_energy_log38 {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Icc 1 M, ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖^2) ≤
      (M : ℝ) * (1+Real.log M)^38 := by
  have he := subproduct_energy (H := H) b t M
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hL : 1 ≤ 1+Real.log (M : ℝ) := by linarith
  have hr := subproduct_log_degree t ht
  have hc : t.card ≤ 6 := by
    apply (card_le_card ht).trans
    rw [card_attach, slots, card_range]
    omega
  have hp : (Real.log (M : ℝ))^(∑ i ∈ t, logDegree i.1) ≤ 1+Real.log M := by
    calc
      _ ≤ (1+Real.log (M : ℝ))^(∑ i ∈ t, logDegree i.1) :=
        pow_le_pow_left₀ hlog (by linarith) _
      _ ≤ (1+Real.log (M : ℝ))^1 := pow_le_pow_right₀ hL hr
      _ = _ := pow_one _
  have hpow : (1+Real.log (M : ℝ))^(t.card*t.card) ≤ (1+Real.log M)^36 :=
    pow_le_pow_right₀ hL (by nlinarith)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  calc
    _ ≤ (1+Real.log (M : ℝ))^2 * (1+Real.log M)^36 :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hlog _) hp 2) hpow
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]

/-- The two coefficient sequences multiply by genuine Dirichlet convolution. -/
theorem split_box_product {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    boxProduct H j b =
      (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) *
      (∏ i ∈ (slots j).attach \ t, boxFactor H j i.1 (b i.1 i.2)) := by
  symm
  rw [mul_comm]
  exact prod_sdiff ht

def upper (j : ℕ) (b : Choice j) (i : {i // i ∈ slots j}) : ℝ :=
  2^(b i.1 i.2 + 1)

/-- The grouping dichotomy for an actual nonzero HB3 box, with its actual sharp
upper lengths. All analytic choices of A and B occur outside this finite result. -/
theorem box_grouping {j H : ℕ} (hj : j < 3) (b : Choice j) {n : ℕ}
    (hn : boxProduct H j b n ≠ 0) {A B X : ℝ}
    (hA : 1 ≤ A) (hAB : A^2 ≤ B) (hnX : (n : ℝ) ≤ X) (hXB : 64*X < B^3) :
    (∃ t ⊆ (slots j).attach,
      A ≤ ∏ i ∈ t, upper j b i ∧ (∏ i ∈ t, upper j b i) ≤ B) ∨
      ((∏ i ∈ (slots j).attach.filter (fun i => upper j b i < A), upper j b i) < A ∧
        ((slots j).attach.filter (fun i => B < upper j b i)).card ≤ 2 ∧
        ∀ i ∈ (slots j).attach, upper j b i < A ∨ B < upper j b i) := by
  have hprod : (∏ i ∈ (slots j).attach, upper j b i) ≤ 64*X := by
    have hs := contributing_upper_product b hn
    have hp : (2 : ℝ)^(2*(j+1)) ≤ 64 := by
      have he : 2*(j+1) ≤ 6 := by omega
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
      norm_num at h ⊢
      exact h
    exact hs.trans (mul_le_mul hp hnX (Nat.cast_nonneg _) (by norm_num))
  exact GoldbachBeaumontGrouping.typeII_or_two_large (slots j).attach (upper j b)
    hA hAB (fun i _ => one_le_pow₀ (by norm_num)) hprod hXB

/-- Under the Möbius cutoff, every large factor of the residual branch is
one of the log/zeta factors. -/
theorem large_box_factor_is_smooth {X H j : ℕ} {b : Choice j}
    (hb : b ∈ choices X H j) (hH : H ≠ 0) {B : ℝ} (hB : 2*(H : ℝ) ≤ B)
    {i : {i // i ∈ slots j}} (hi : B < upper j b i) : i.1 < j+1 := by
  by_contra! hmu
  have hlow := choice_lower_le hb i.2 (by simpa [isMobius, hmu] using hH)
  have hlow' : ((2 : ℝ)^(b i.1 i.2)) ≤ H := by
    exact_mod_cast (by simpa [isMobius, hmu] using hlow : (2 : ℕ)^(b i.1 i.2) ≤ H)
  have hup : upper j b i ≤ 2*(H : ℝ) := by
    dsimp only [upper]
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hlow' (by norm_num)
  exact (not_le_of_gt hi) (hup.trans hB)

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontBoxBilinear.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

/-- Dirichlet convolution agrees exactly with the finite bilinear coefficient
when its two factors have the indicated finite supports. -/
theorem convolution_eq_bilinear (f g : ArithmeticFunction ℂ) (I K : Finset ℕ)
    (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ K, g n = 0) (n : ℕ) :
    (f*g) n = GoldbachBeaumontBilinear.bilinearCoefficient I K f g n := by
  classical
  unfold GoldbachBeaumontBilinear.bilinearCoefficient
  by_cases hn : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero]
    symm
    apply sum_eq_zero
    intro m hm
    apply sum_eq_zero
    intro k hk
    by_cases hmk : m*k = 0
    · rcases Nat.mul_eq_zero.mp hmk with hm0 | hk0
      · simp [hm0]
      · simp [hk0]
    · simp [hmk]
  rw [ArithmeticFunction.mul_apply,
    ← sum_product' I K (fun m k => if m*k=n then f m*g k else 0)]
  have heq : n.divisorsAntidiagonal ∩ (I ×ˢ K) =
      (I ×ˢ K).filter (fun p => p.1*p.2 = n) := by
    ext p
    simp only [mem_inter, Nat.mem_divisorsAntidiagonal, mem_filter]
    simp [hn, and_comm]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal ∩ (I ×ˢ K), f p.1*g p.2 := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have hpair : p ∉ I ×ˢ K := fun h => hnot (mem_inter.mpr ⟨hp,h⟩)
      by_cases hm : p.1 ∈ I
      · have hk : p.2 ∉ K := fun h => hpair (mem_product.mpr ⟨hm,h⟩)
        rw [hg p.2 hk, mul_zero]
      · rw [hf p.1 hm, zero_mul]
    _ = _ := by rw [heq, sum_filter]

def lowerNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  ∏ i ∈ t, 2^(b i.1 i.2)
def upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  ∏ i ∈ t, 2^(b i.1 i.2+1)
def rowLength {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  upperNat b t + 1 - lowerNat b t

def groupedCoeff (H j : ℕ) (b : Choice j) (t : Finset {i // i ∈ slots j}) (n : ℕ) : ℂ :=
  ((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)

theorem lowerNat_pos {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    0 < lowerNat b t := prod_pos (fun _ _ => pow_pos (by decide) _)

theorem upperNat_eq {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    upperNat b t = 2^t.card * lowerNat b t := by
  unfold lowerNat upperNat
  simp_rw [pow_succ]
  rw [prod_mul_distrib, prod_const, mul_comm]

theorem lowerNat_le_upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    lowerNat b t ≤ upperNat b t := by
  rw [upperNat_eq]
  exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

theorem row_endpoint {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    lowerNat b t + rowLength b t = upperNat b t + 1 := by
  have h := lowerNat_le_upperNat b t
  unfold rowLength
  omega

theorem row_width_le {j : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    rowLength b t ≤ 64*lowerNat b t := by
  have hp := lowerNat_pos b t
  have hc : t.card ≤ 6 := by
    apply (card_le_card ht).trans
    rw [card_attach, slots, card_range]
    omega
  have hpow : 2^t.card ≤ (64 : ℕ) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    norm_num at h ⊢
    exact h
  have hu : upperNat b t ≤ 64*lowerNat b t := by
    rw [upperNat_eq]
    exact Nat.mul_le_mul_right _ hpow
  unfold rowLength
  omega

theorem groupedCoeff_support {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) {n : ℕ}
    (hn : groupedCoeff H j b t n ≠ 0) :
    n ∈ Ico (lowerNat b t) (lowerNat b t + rowLength b t) := by
  have hn' : (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n ≠ 0 := by
    intro h
    exact hn (by simp [groupedCoeff,h])
  have hs := subproduct_support b t hn'
  have hL : lowerNat b t ≤ n := by
    unfold lowerNat
    exact_mod_cast hs.1
  have hU : n ≤ upperNat b t := by
    unfold upperNat
    exact_mod_cast hs.2
  rw [row_endpoint]
  exact mem_Ico.mpr ⟨hL, Nat.lt_succ_of_le hU⟩

/-- The exact coefficient identity needed by the actual short-window Type II
estimate. The first row interval has length at most 64 times its start. -/
theorem boxProduct_eq_bilinear {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) (n : ℕ) :
    (boxProduct H j b n : ℂ) =
      GoldbachBeaumontBilinear.bilinearCoefficient
        (Ico (lowerNat b t) (lowerNat b t + rowLength b t))
        (Ico (lowerNat b ((slots j).attach \ t))
          (lowerNat b ((slots j).attach \ t) + rowLength b ((slots j).attach \ t)))
        (groupedCoeff H j b t) (groupedCoeff H j b ((slots j).attach \ t)) n := by
  let f : ArithmeticFunction ℂ := complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2))
  let g : ArithmeticFunction ℂ := complexCoeffs
    (∏ i ∈ (slots j).attach \ t, boxFactor H j i.1 (b i.1 i.2))
  have hf : ∀ m ∉ Ico (lowerNat b t) (lowerNat b t + rowLength b t), f m = 0 := by
    intro m hm
    by_contra h
    exact hm (groupedCoeff_support b t h)
  have hg : ∀ m ∉ Ico (lowerNat b ((slots j).attach \ t))
      (lowerNat b ((slots j).attach \ t) + rowLength b ((slots j).attach \ t)), g m = 0 := by
    intro m hm
    by_contra h
    exact hm (groupedCoeff_support b ((slots j).attach \ t) h)
  have he : (boxProduct H j b n : ℂ) = (f*g) n := by
    rw [split_box_product b t ht]
    simp [f,g,ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [he]
  exact convolution_eq_bilinear f g _ _ hf hg n

/-- The coefficient L2 on the exact row is bounded by the already verified
full initial-interval coefficient energy. -/
theorem row_energy_le {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t + rowLength b t),
      ‖groupedCoeff H j b t n‖^2) ≤
      (upperNat b t : ℝ) *
        (((Real.log (upperNat b t))^(∑ i ∈ t, logDegree i.1))^2 *
          (1+Real.log (upperNat b t))^(t.card*t.card)) := by
  have hsub : Ico (lowerNat b t) (lowerNat b t + rowLength b t) ⊆
      Icc 1 (upperNat b t) := by
    intro n hn
    rw [row_endpoint] at hn
    have hp := lowerNat_pos b t
    have h := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (subproduct_energy (H := H) b t (upperNat b t))

/-- The logarithmic coefficient degree is charged once across both grouped
factors, since only the original slot zero contains a logarithm. -/
theorem complementary_degrees {j : ℕ}
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    (∑ i ∈ t, logDegree i.1) + (∑ i ∈ (slots j).attach \ t, logDegree i.1) ≤ 1 := by
  have he := sum_sdiff ht (f := fun i => logDegree i.1)
  have hh : (∑ i ∈ (slots j).attach, logDegree i.1) ≤ 1 := by
    rw [sum_attach]
    simp [logDegree, sum_ite_eq', slots]
  omega

theorem complementary_card_le_six {j : ℕ} (hj : j < 3)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    t.card + ((slots j).attach \ t).card ≤ 6 := by
  have he := card_sdiff_add_card_eq_card ht
  have hh : ((slots j).attach).card ≤ 6 := by
    rw [card_attach, slots, card_range]
    omega
  omega

/-- Even permitting an empty grouped side, the combined divisor/logarithm
moment exponent of the two coefficients is at most 38. -/
theorem paired_coefficient_exponent_le38 {j : ℕ} (hj : j < 3)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    2*(∑ i ∈ t, logDegree i.1) + t.card*t.card +
      2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
      ((slots j).attach \ t).card*((slots j).attach \ t).card ≤ 38 := by
  have hd := complementary_degrees t ht
  have hc := complementary_card_le_six hj t ht
  have hsq := Nat.mul_le_mul hc hc
  nlinarith

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontBoxAssembly.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

/-- A common logarithmic cap for one actual grouped row. -/
theorem row_energy_common {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) {W : ℕ} (hW : upperNat b t ≤ W) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t n‖^2) ≤
      (upperNat b t : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ t, logDegree i.1) + t.card*t.card) := by
  have hU : 0 < upperNat b t := (lowerNat_pos b t).trans_le (lowerNat_le_upperNat b t)
  have hUr : (0 : ℝ) < upperNat b t := by exact_mod_cast hU
  have hlogU : 0 ≤ Real.log (upperNat b t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hU)
  have hlog : Real.log (upperNat b t : ℝ) ≤ Real.log (W : ℝ) :=
    Real.log_le_log hUr (by exact_mod_cast hW)
  have hlogW : 0 ≤ Real.log (W : ℝ) := hlogU.trans hlog
  have hp := pow_le_pow_left₀ hlogU (show Real.log (upperNat b t : ℝ) ≤ 1+Real.log W by linarith)
    (∑ i ∈ t, logDegree i.1)
  have hp2 := pow_le_pow_left₀ (pow_nonneg hlogU _) hp 2
  have hq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (upperNat b t : ℝ))
    (show 1+Real.log (upperNat b t : ℝ) ≤ 1+Real.log (W : ℝ) by linarith) (t.card*t.card)
  apply (row_energy_le (H := H) b t).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ((1+Real.log W)^(∑ i ∈ t, logDegree i.1))^2 *
        (1+Real.log W)^(t.card*t.card) :=
      mul_le_mul hp2 hq (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The paired L2 bound needed by the actual Type II theorem. -/
theorem paired_row_energy {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) {W : ℕ}
    (htW : upperNat b t ≤ W) (hcW : upperNat b ((slots j).attach \ t) ≤ W) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t n‖^2) *
      (∑ n ∈ Ico (lowerNat b ((slots j).attach \ t))
        (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t)),
        ‖groupedCoeff H j b ((slots j).attach \ t) n‖^2) ≤
      (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) * (1+Real.log W)^38 := by
  have htE := row_energy_common (H := H) b t htW
  have hcE := row_energy_common (H := H) b ((slots j).attach \ t) hcW
  have hW : 1 ≤ W := (lowerNat_pos b t).trans_le
    ((lowerNat_le_upperNat b t).trans htW)
  have hL : 1 ≤ 1+Real.log (W : ℝ) := by
    have := Real.log_nonneg (show 1 ≤ (W : ℝ) by exact_mod_cast hW)
    linarith
  have hbase : 0 ≤ (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) := by positivity
  calc
    _ ≤ ((upperNat b t : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ t, logDegree i.1) + t.card*t.card)) *
      ((upperNat b ((slots j).attach \ t) : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
          ((slots j).attach \ t).card*((slots j).attach \ t).card)) :=
        mul_le_mul htE hcE (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = ((upperNat b t : ℝ) * upperNat b ((slots j).attach \ t)) *
      (1+Real.log W)^((2*(∑ i ∈ t, logDegree i.1) + t.card*t.card) +
        (2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
          ((slots j).attach \ t).card*((slots j).attach \ t).card)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by
        have h := paired_coefficient_exponent_le38 hj t ht
        omega)) hbase

/-- Weighted convolution expansion on arbitrary finite supports. -/
theorem weighted_convolution_sum (f g : ArithmeticFunction ℂ) (I K F : Finset ℕ)
    (w : ℕ → ℂ) (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ K, g n = 0) :
    (∑ n ∈ F, (f*g) n*w n) =
      ∑ m ∈ I, ∑ k ∈ K, if m*k ∈ F then f m*g k*w (m*k) else 0 := by
  simp_rw [convolution_eq_bilinear f g I K hf hg]
  exact GoldbachBeaumontBilinear.bilinearCoefficient_sum I K F f g w

/-- Expanding the remaining two smooth factors after fixing the small product. -/
theorem triple_convolution_sum (f g h : ArithmeticFunction ℂ) (I J K F : Finset ℕ)
    (w : ℕ → ℂ) (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ J, g n = 0)
    (hh : ∀ n ∉ K, h n = 0) :
    (∑ n ∈ F, (f*(g*h)) n*w n) =
      ∑ s ∈ I, ∑ m ∈ J, ∑ k ∈ K,
        if s*(m*k) ∈ F then f s*g m*h k*w (s*(m*k)) else 0 := by
  classical
  let B := (J ×ˢ K).image (fun p : ℕ × ℕ => p.1*p.2)
  have hmem (m : ℕ) (hm : m ∈ J) (k : ℕ) (hk : k ∈ K) : m*k ∈ B :=
    mem_image.mpr ⟨(m,k), mem_product.mpr ⟨hm,hk⟩, rfl⟩
  have hgh : ∀ n ∉ B, (g*h) n = 0 := by
    intro n hn
    rw [convolution_eq_bilinear g h J K hg hh]
    unfold GoldbachBeaumontBilinear.bilinearCoefficient
    apply sum_eq_zero
    intro m hm
    apply sum_eq_zero
    intro k hk
    have hne : m*k ≠ n := by
      intro he
      exact hn (he ▸ hmem m hm k hk)
    simp [hne]
  rw [weighted_convolution_sum f (g*h) I B F w hf hgh]
  apply sum_congr rfl
  intro s hs
  calc
    _ = f s * ∑ v ∈ B, (g*h) v*(if s*v ∈ F then w (s*v) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      split_ifs <;> ring
    _ = f s * ∑ m ∈ J, ∑ k ∈ K,
        if m*k ∈ B then g m*h k*(if s*(m*k) ∈ F then w (s*(m*k)) else 0) else 0 := by
      rw [weighted_convolution_sum g h J K B _ hg hh]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [if_pos (hmem m hm k hk)]
      split_ifs <;> ring

/-- Fixing a positive small product scales the exact integer cutoff endpoints. -/
theorem scaled_product_window (s L N v : ℕ) (hs : 0 < s) :
    s*v ∈ Ioc L N ↔ v ∈ Ioc (L/s) (N/s) := by
  simp only [mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul hs, Nat.le_div_iff_mul_le hs]
  simp only [mul_comm]

/-- The phase has the same frequency after fixing the small product. -/
theorem scaled_phase (s v : ℕ) (α : ℝ) :
    GoldbachBeaumontBilinear.E (α*(s*v : ℕ)) =
      GoldbachBeaumontBilinear.E (((s : ℝ)*α)*(v : ℝ)) := by
  congr 1
  push_cast
  ring

def activeChoices (X H j : ℕ) (F : Finset ℕ) : Finset (Choice j) :=
  (choices X H j).filter (fun b => ∃ n ∈ F, boxProduct H j b n ≠ 0)

theorem card_activeChoices_le (X H j : ℕ) (F : Finset ℕ) (hH : H ≤ X) :
    (activeChoices X H j F).card ≤ (Nat.log 2 X+1)^(2*(j+1)) :=
  (card_le_card (filter_subset _ _)).trans (card_choices_le X H j hH)

/-- The exact boxed HB identity with all identically-zero boxes discarded in
one fixed coefficient band F. The retained family is independent of frequency. -/
theorem heathBrown_weighted_sum_active (X H k : ℕ) (F : Finset ℕ) (w : ℕ → ℂ)
    (hF : ∀ n ∈ F, n ≤ X) (hX : X < (H+1)^k) :
    (∑ n ∈ F, (vonMangoldt n : ℂ)*w n) =
      ∑ j ∈ range k, ((-1 : ℂ)^j * (k.choose (j+1) : ℂ)) *
        ∑ b ∈ activeChoices X H j F, ∑ n ∈ F, (boxProduct H j b n : ℂ)*w n := by
  rw [heathBrown_weighted_sum_boxed X H k F w hF hX]
  apply sum_congr rfl
  intro j hj
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb hba
  apply sum_eq_zero
  intro n hn
  have hz : boxProduct H j b n = 0 := by
    by_contra h
    exact hba (mem_filter.mpr ⟨hb,n,hn,h⟩)
  simp [hz]

theorem paired_upper_eq {j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    upperNat b t * upperNat b ((slots j).attach \ t) = upperNat b (slots j).attach := by
  unfold upperNat
  rw [mul_comm]
  exact prod_sdiff ht

theorem paired_upper_le {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {n X : ℕ} (hn : boxProduct H j b n ≠ 0) (hnX : n ≤ X) :
    upperNat b t * upperNat b ((slots j).attach \ t) ≤ 64*X := by
  rw [paired_upper_eq b t ht]
  have hs := contributing_upper_product b hn
  have hp : (2 : ℝ)^(2*(j+1)) ≤ 64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2*(j+1) ≤ 6)
    norm_num at h ⊢
    exact h
  have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
  have hbound := hs.trans (mul_le_mul hp hnX' (Nat.cast_nonneg _) (by norm_num))
  unfold upperNat
  exact_mod_cast hbound

/-- A complete finite coefficient-energy budget for an actual contributing HB3
box. This is uniform in the selected Type II grouping. -/
theorem contributing_paired_energy {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {n X : ℕ} (hn : boxProduct H j b n ≠ 0) (hnX : n ≤ X) :
    (∑ m ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t m‖^2) *
      (∑ m ∈ Ico (lowerNat b ((slots j).attach \ t))
        (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t)),
        ‖groupedCoeff H j b ((slots j).attach \ t) m‖^2) ≤
      64*(X : ℝ) * (1+Real.log (64*(X : ℝ)))^38 := by
  have hp := paired_upper_le hj b t ht hn hnX
  have htpos : 0 < upperNat b t := (lowerNat_pos b t).trans_le (lowerNat_le_upperNat b t)
  have hcpos : 0 < upperNat b ((slots j).attach \ t) :=
    (lowerNat_pos b _).trans_le (lowerNat_le_upperNat b _)
  have htW : upperNat b t ≤ 64*X := (Nat.le_mul_of_pos_right _ hcpos).trans hp
  have hcW : upperNat b ((slots j).attach \ t) ≤ 64*X :=
    (Nat.le_mul_of_pos_left _ htpos).trans hp
  have he := paired_row_energy (H := H) hj b t ht htW hcW
  have hp' : (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) ≤ 64*(X : ℝ) := by
    exact_mod_cast hp
  apply he.trans
  push_cast
  exact mul_le_mul_of_nonneg_right hp' (by positivity)

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontResidualBoxes.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

def groupAF (H j : ℕ) (b : Choice j) (t : Finset {i // i ∈ slots j}) : ArithmeticFunction ℂ :=
  complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2))
def groupInterval {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : Finset ℕ :=
  Ico (lowerNat b t) (lowerNat b t+rowLength b t)
def slotAF (H j : ℕ) (b : Choice j) (i : {i // i ∈ slots j}) : ArithmeticFunction ℂ :=
  complexCoeffs (boxFactor H j i.1 (b i.1 i.2))
def slotInterval {j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) : Finset ℕ :=
  Ico (2^(b i.1 i.2)) (2^(b i.1 i.2+1))

theorem groupAF_support {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    ∀ n ∉ groupInterval b t, groupAF H j b t n = 0 := by
  intro n hn
  by_contra h
  exact hn (groupedCoeff_support b t h)

theorem slotAF_support {H j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) :
    ∀ n ∉ slotInterval b i, slotAF H j b i n = 0 := by
  intro n hn
  have hz : boxFactor H j i.1 (b i.1 i.2) n = 0 := by
    by_contra h
    exact hn (mem_Ico.mpr (piece_support h))
  simp [slotAF,hz]

theorem mem_groupInterval_pos {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    {n : ℕ} (hn : n ∈ groupInterval b t) : 0 < n :=
  (lowerNat_pos b t).trans_le (mem_Ico.mp hn).1

theorem complexCoeffs_mul (f g : AF) :
    complexCoeffs (f*g) = complexCoeffs f * complexCoeffs g := by
  ext n
  simp [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem complex_box_split {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) :
    complexCoeffs (boxProduct H j b) =
      groupAF H j b t * groupAF H j b ((slots j).attach \ t) := by
  rw [split_box_product b t ht, complexCoeffs_mul]
  rfl

/-- If no large factor remains, the entire contribution is already supported
on the grouped small-product interval. -/
theorem residual_zero_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (hlarge : (slots j).attach \ t = ∅)
    (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, if s ∈ F then groupedCoeff H j b t s*w s else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = 1 := by
    ext n
    by_cases hn : n = 1 <;> simp [groupAF,hlarge,hn]
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  have h := weighted_convolution_sum (groupAF H j b t) (1 : ArithmeticFunction ℂ)
    (groupInterval b t) {1} F w (groupAF_support b t) (by
      intro n hn
      exact ArithmeticFunction.one_apply_ne (by simpa using hn))
  simpa [groupAF,groupedCoeff] using h

/-- Actual one-large-factor residual identity. -/
theorem residual_one_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i : {i // i ∈ slots j})
    (hlarge : (slots j).attach \ t = {i}) (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, ∑ m ∈ slotInterval b i,
        if s*m ∈ F then groupedCoeff H j b t s * slotAF H j b i m * w (s*m) else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = slotAF H j b i := by
    simp [groupAF,hlarge,slotAF]
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  exact weighted_convolution_sum _ _ _ _ F w (groupAF_support b t) (slotAF_support b i)

/-- Actual two-large-factor residual identity. The remaining small factors have
already been grouped into their exact product coefficient at s. -/
theorem residual_two_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i k : {i // i ∈ slots j}) (hik : i ≠ k)
    (hlarge : (slots j).attach \ t = {i,k}) (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, ∑ m ∈ slotInterval b i, ∑ r ∈ slotInterval b k,
        if s*(m*r) ∈ F then
          groupedCoeff H j b t s * slotAF H j b i m * slotAF H j b k r * w (s*(m*r))
        else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = slotAF H j b i * slotAF H j b k := by
    have hnot : i ∉ ({k} : Finset {i // i ∈ slots j}) := by simpa using hik
    simp only [groupAF, hlarge, prod_insert hnot, prod_singleton]
    rw [complexCoeffs_mul]
    rfl
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  exact triple_convolution_sum _ _ _ _ _ _ F w
    (groupAF_support b t) (slotAF_support b i) (slotAF_support b k)

def slotLinear (H j : ℕ) (b : Choice j) (i : {i // i ∈ slots j})
    (L N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ slotInterval b i, if m ∈ Ioc L N then
    slotAF H j b i m * GoldbachBeaumontBilinear.E (α*(m : ℝ)) else 0

def slotRectangle (H j : ℕ) (b : Choice j) (i k : {i // i ∈ slots j})
    (L N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ slotInterval b i, ∑ r ∈ slotInterval b k,
    if m*r ∈ Ioc L N then slotAF H j b i m * slotAF H j b k r *
      GoldbachBeaumontBilinear.E (α*(m*r : ℕ)) else 0

/-- The residual branch with one smooth factor, exact integer scaled endpoints
and the actual scaled additive frequency. -/
theorem residual_one_phase {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i : {i // i ∈ slots j})
    (hlarge : (slots j).attach \ t = {i}) (L N : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc L N, (boxProduct H j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff H j b t s *
        slotLinear H j b i (L/s) (N/s) ((s : ℝ)*α) := by
  rw [residual_one_sum b t ht i hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  unfold slotLinear
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only [scaled_product_window s L N m hs0, scaled_phase s m α]
  split_ifs <;> ring

/-- The residual branch with two smooth factors is an outer sum over positive
small products s of exact rectangles at cutoffs floor(L/s), floor(N/s). -/
theorem residual_two_phase {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i k : {i // i ∈ slots j}) (hik : i ≠ k)
    (hlarge : (slots j).attach \ t = {i,k}) (L N : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc L N, (boxProduct H j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff H j b t s *
        slotRectangle H j b i k (L/s) (N/s) ((s : ℝ)*α) := by
  rw [residual_two_sum b t ht i k hik hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  unfold slotRectangle
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  simp only [scaled_product_window s L N (m*r) hs0, scaled_phase s (m*r) α]
  split_ifs <;> ring

/-- On a smooth slot the sharp box coefficient is exactly 1 or log, without
any additional cutoff weight. -/
theorem smooth_slot_value {H j : ℕ} (b : Choice j) (i : {i // i ∈ slots j})
    (hi : i.1 < j+1) {n : ℕ} (hn : n ∈ slotInterval b i) :
    slotAF H j b i n = if i.1=0 then (Real.log n : ℂ) else 1 := by
  have hpow : 0 < (2 : ℕ)^(b i.1 i.2) := pow_pos (by decide) _
  have hn0 : n ≠ 0 := Nat.ne_of_gt (hpow.trans_le (mem_Ico.mp hn).1)
  have hn' := mem_Ico.mp hn
  unfold slotAF
  rw [complexCoeffs_apply, boxFactor, piece_apply, if_pos hn']
  by_cases hi0 : i.1=0
  · simp only [GoldbachBeaumontHeathBrown.factor, hi0, if_pos rfl, ite_true, ArithmeticFunction.log_apply]
  · simp [GoldbachBeaumontHeathBrown.factor, hi0, hi, ArithmeticFunction.zeta_apply_ne hn0]

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontHBEnergy.lean -/
section

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

def coefficientPolynomial (F : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ F, c n * GoldbachBeaumontBilinear.E (θ*(n : ℝ))

theorem coefficientPolynomial_cont (F : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (coefficientPolynomial F c) := by
  unfold coefficientPolynomial GoldbachBeaumontBilinear.E
  fun_prop

def boxPrefix (H j : ℕ) (b : Choice j) (C : ℕ) (θ : ℝ) : ℂ :=
  coefficientPolynomial (Ioc 0 C) (fun n => (boxProduct H j b n : ℂ)) θ

def mangoldtPrefix (C : ℕ) (θ : ℝ) : ℂ :=
  coefficientPolynomial (Ioc 0 C) (fun n => (vonMangoldt n : ℂ)) θ

theorem norm_finset_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact h.trans hc

theorem integral_finset_sum_sq {ι : Type*} (s : Finset ι) (P : ι → ℝ → ℂ)
    (hP : ∀ i, Continuous (P i)) (a b : ℝ) (hab : a ≤ b) :
    (∫ θ in a..b, ‖∑ i ∈ s, P i θ‖^2) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ θ in a..b, ‖P i θ‖^2 := by
  have hsum : Continuous (fun θ => ∑ i ∈ s, P i θ) :=
    continuous_finsetSum _ (fun i _ => hP i)
  have hsq : Continuous (fun θ => ∑ i ∈ s, ‖P i θ‖^2) :=
    continuous_finsetSum _ (fun i _ => (hP i).norm.pow 2)
  have h := intervalIntegral.integral_mono (μ := volume) hab
    ((hsum.norm.pow 2).intervalIntegrable a b)
    ((continuous_const.mul hsq).intervalIntegrable a b)
    (fun θ => norm_finset_sum_sq s (fun i => P i θ))
  change (∫ θ in a..b, ‖∑ i ∈ s, P i θ‖^2) ≤
    ∫ θ in a..b, (s.card : ℝ)*(∑ i ∈ s, ‖P i θ‖^2) at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s := s) (f := fun i θ => ‖P i θ‖^2)
      (fun i _ => ((hP i).norm.pow 2).intervalIntegrable a b)] at h
  exact h

/-- Exact HB3 cell-energy assembly. All analytic input is the actual cell
energy of each active fixed-band box; there is no proxy coefficient sequence. -/
theorem mangoldt_prefix_energy (N H C : ℕ) (hCN : C ≤ N) (hHN : H ≤ N)
    (hcut : N < (H+1)^3) (g a b : ℝ) (hg : 16 ≤ g) (hab : a ≤ b)
    (hlog : ((Nat.log 2 N+1 : ℕ) : ℝ) ≤ 2*g)
    (hbox : ∀ j < 3, ∀ z ∈ activeChoices N H j (Ioc 0 C),
      (∫ θ in a..b, ‖boxPrefix H j z C θ‖^2) ≤ (N : ℝ)/g^30) :
    (∫ θ in a..b, ‖mangoldtPrefix C θ‖^2) ≤ (N : ℝ)/g^10 := by
  let B : ℝ := (2*g)^6
  let E : ℝ := (N : ℝ)/g^30
  let J := fun j => activeChoices N H j (Ioc 0 C)
  let S := fun (j : ℕ) (θ : ℝ) => ∑ z ∈ J j, boxPrefix H j z C θ
  let c := fun j : ℕ => (-1 : ℂ)^j * ((3 : ℕ).choose (j+1) : ℂ)
  have hg0 : 0 < g := by linarith
  have hB : 0 ≤ B := by positivity
  have hE : 0 ≤ E := by positivity
  have hP (j : ℕ) (z : Choice j) : Continuous (boxPrefix H j z C) :=
    coefficientPolynomial_cont _ _
  have hS (j : ℕ) : Continuous (S j) :=
    continuous_finsetSum _ (fun z _ => hP j z)
  have hcard (j : ℕ) (hj : j < 3) : ((J j).card : ℝ) ≤ B := by
    have hn := card_activeChoices_le N H j (Ioc 0 C) hHN
    have hr : ((J j).card : ℝ) ≤ (((Nat.log 2 N+1 : ℕ) : ℝ))^(2*(j+1)) := by
      exact_mod_cast hn
    have hbase : 1 ≤ ((Nat.log 2 N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 N)
    exact hr.trans ((pow_le_pow_right₀ hbase (by omega : 2*(j+1) ≤ 6)).trans
      (pow_le_pow_left₀ (by positivity) hlog 6))
  have hSE (j : ℕ) (hj : j < 3) :
      (∫ θ in a..b, ‖S j θ‖^2) ≤ B^2*E := by
    have hs := integral_finset_sum_sq (J j) (fun z => boxPrefix H j z C) (hP j) a b hab
    have hsums : (∑ z ∈ J j, ∫ θ in a..b, ‖boxPrefix H j z C θ‖^2) ≤ ((J j).card : ℝ)*E := by
      calc
        _ ≤ ∑ _z ∈ J j, E := sum_le_sum (fun z hz => hbox j hj z hz)
        _ = _ := by simp
    calc
      _ ≤ ((J j).card : ℝ) * ∑ z ∈ J j, ∫ θ in a..b, ‖boxPrefix H j z C θ‖^2 := hs
      _ ≤ ((J j).card : ℝ) * (((J j).card : ℝ)*E) :=
        mul_le_mul_of_nonneg_left hsums (Nat.cast_nonneg _)
      _ = ((J j).card : ℝ)^2*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard j hj) 2) hE
  have hc (j : ℕ) (hj : j ∈ range 3) : ‖c j‖^2 ≤ 9 := by
    have hj' := mem_range.mp hj
    interval_cases j <;> norm_num [c]
  have hsum (θ : ℝ) : mangoldtPrefix C θ = ∑ j ∈ range 3, c j*S j θ := by
    exact heathBrown_weighted_sum_active N H 3 (Ioc 0 C)
      (fun n => GoldbachBeaumontBilinear.E (θ*(n : ℝ)))
      (fun n hn => (mem_Ioc.mp hn).2.trans hCN) hcut
  have hweighted (j : ℕ) (hj : j ∈ range 3) :
      (∫ θ in a..b, ‖c j*S j θ‖^2) ≤ 9*(B^2*E) := by
    have he : (fun θ => ‖c j*S j θ‖^2) = (fun θ => ‖c j‖^2 * ‖S j θ‖^2) := by
      funext θ
      rw [norm_mul, mul_pow]
    rw [he, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hSE j (mem_range.mp hj)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hc j hj) (by positivity))
  have htotal : (∫ θ in a..b, ‖mangoldtPrefix C θ‖^2) ≤ 81*B^2*E := by
    simp_rw [hsum]
    have h := integral_finset_sum_sq (range 3) (fun j θ => c j*S j θ)
      (fun j => continuous_const.mul (hS j)) a b hab
    have hs := sum_le_sum hweighted
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3)
    simp only [card_range, Nat.cast_ofNat] at h
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hm
    exact h.trans (hm.trans_eq (by ring))
  have hbig : (331776 : ℝ) ≤ g^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hg 8
    norm_num at h
    linarith
  have hratio : (331776 : ℝ)/g^8 ≤ 1 := (div_le_one (pow_pos hg0 _)).2 hbig
  apply htotal.trans
  calc
    _ = ((331776 : ℝ)/g^8)*((N : ℝ)/g^10) := by
      dsimp only [B,E]
      field_simp [hg0.ne']
      ring
    _ ≤ 1*((N : ℝ)/g^10) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := one_mul _

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontTypeIIBoxes.lean -/
section

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontHigh
noncomputable section
open GoldbachBeaumontBilinear GoldbachBeaumontSharpBoxes

lemma prefixPoly_eq_coefficientPolynomial (C : ℕ) (c : ℕ → ℂ) (hc : c 0=0) (t : ℝ) :
    prefixPoly C c t = coefficientPolynomial (Ioc 0 C) c t := by
  unfold prefixPoly coefficientPolynomial
  rw [Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le C)]
  simp [hc]

lemma boxPrefix_eq_prefixPoly {HC j : ℕ} (b : Choice j) (C : ℕ) (t : ℝ) :
    boxPrefix HC j b C t = prefixPoly C (fun n => (boxProduct HC j b n:ℂ)) t := by
  symm
  exact prefixPoly_eq_coefficientPolynomial C _ (by simp) t

lemma mangoldtPrefix_eq_prefixPoly (C : ℕ) (t : ℝ) :
    mangoldtPrefix C t = prefixPoly C (fun n => (vonMangoldt n:ℂ)) t := by
  symm
  exact prefixPoly_eq_coefficientPolynomial C _ (by simp) t

lemma cast_upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i∈slots j}) :
    (upperNat b t:ℝ)=∏ i∈t, upper j b i := by
  simp [upperNat,upper]

/-- A selected actual HB3 grouping gives the required local saving. -/
theorem typeII_box_cell {N HC j C h q : ℕ} (hj : j<3) (b : Choice j)
    (hb : b∈activeChoices N HC j (Ioc 0 C)) (hCN : C≤N)
    (t : Finset {i // i∈slots j}) (ht : t⊆(slots j).attach)
    (α δ g : ℝ) (hg : 128≤g) (hh : 0<h) (hq : 0<q)
    (hδ : 0≤δ) (hwidth : 6*(h:ℝ)*δ≤1)
    (a : ℤ) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hlo : g^101≤∏ i∈t, upper j b i)
    (hhi : (∏ i∈t, upper j b i)*g^100≤(h:ℝ))
    (hqlo : g^100≤(q:ℝ)) (hqhi : (q:ℝ)*g^100≤(h:ℝ))
    (hlogq : 1+Real.log (2*(q:ℝ))≤g)
    (hlogN : 1+Real.log (64*(N:ℝ))≤g) :
    (∫ θ in α..(α+δ), ‖boxPrefix HC j b C θ‖^2)≤(N:ℝ)/g^30 := by
  have hg0 : 0<g := by linarith
  have hg1 : 1≤g := by linarith
  obtain ⟨n,hn,hnz⟩ := (mem_filter.mp hb).2
  have hnN := (mem_Ioc.mp hn).2.trans hCN
  have hpair := contributing_paired_energy hj b t ht hnz hnN
  let M := lowerNat b t
  let J := rowLength b t
  let K := Ico (lowerNat b ((slots j).attach \ t))
    (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t))
  have hM : 0<M := lowerNat_pos b t
  have hJ : (J:ℝ)≤64*(M:ℝ) := by exact_mod_cast row_width_le hj b t ht
  have hU : (upperNat b t:ℝ)≤65*(M:ℝ) := by
    have he := row_endpoint b t
    have hlen := row_width_le hj b t ht
    have : upperNat b t≤65*M := by dsimp [M]; omega
    exact_mod_cast this
  have hlow : g^101≤(upperNat b t:ℝ) := by simpa only [cast_upperNat] using hlo
  have hMlow : g^100≤(M:ℝ) := by
    have h65 : (65:ℝ)*g^100≤g^101 := by
      calc
        _ ≤ g*g^100 := mul_le_mul_of_nonneg_right (by linarith : (65:ℝ)≤g) (by positivity)
        _ = _ := by ring
    nlinarith [h65.trans (hlow.trans hU)]
  have hMhi : (M:ℝ)*g^100≤(h:ℝ) := by
    have hu : (M:ℝ)≤(upperNat b t:ℝ) := by exact_mod_cast lowerNat_le_upperNat b t
    have hu' : (upperNat b t:ℝ)*g^100≤(h:ℝ) := by
      simpa only [cast_upperNat] using hhi
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hu'
  have hcoeff :
      (∑ m∈Ico M (M+J), ‖groupedCoeff HC j b t m‖^2)*
      (∑ k∈K, ‖groupedCoeff HC j b ((slots j).attach \ t) k‖^2)≤(N:ℝ)*g^50 := by
    have hlog0 : 0≤1+Real.log (64*(N:ℝ)) := by
      have hN : 1≤N := (mem_Ioc.mp hn).1.trans_le hnN
      have hl := Real.log_nonneg (show (1:ℝ)≤64*(N:ℝ) by exact_mod_cast (by omega : 1≤64*N))
      linarith
    have hc : (64:ℝ)≤g^12 :=
      (show (64:ℝ)≤g by linarith).trans (le_self_pow₀ hg1 (by decide : 12≠0))
    calc
      _ ≤ 64*(N:ℝ)*(1+Real.log (64*(N:ℝ)))^38 := hpair
      _ ≤ 64*(N:ℝ)*g^38 := by gcongr
      _ ≤ g^12*(N:ℝ)*g^38 := by gcongr
      _ = _ := by ring
  have he := bilinear_cell_log_saving K (groupedCoeff HC j b t)
    (groupedCoeff HC j b ((slots j).attach \ t)) C M J h q α δ g N
    hM hh hq hδ hwidth a hcop happrox (by linarith) (Nat.cast_nonneg _)
    hMlow hqlo hJ hMhi hqhi hlogq hcoeff
  have hid (θ : ℝ) : boxPrefix HC j b C θ =
      prefixPoly C (bilinearCoefficient (Ico M (M+J)) K
        (groupedCoeff HC j b t) (groupedCoeff HC j b ((slots j).attach \ t))) θ := by
    rw [boxPrefix_eq_prefixPoly]
    congr 1
    funext n
    exact boxProduct_eq_bilinear b t ht n
  simp_rw [hid]
  exact he.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hg1 (by decide : 30≤40)))

end
end GoldbachBeaumontHigh

end

/- Source: SmoothTransference.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Distinct reduced rational centres have the usual reciprocal-product separation. -/
theorem rational_gap_mul (a b : ℚ) (hne : a ≠ b) :
    1 ≤ (a.den : ℝ) * b.den * |(a : ℝ) - b| := by
  have hcross : a.num * (b.den : ℤ) - b.num * a.den ≠ 0 := by
    intro h
    apply hne
    exact Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h)
  have hi := Int.one_le_abs hcross
  have hr : (1 : ℝ) ≤ |(a.num : ℝ) * b.den - b.num * a.den| := by exact_mod_cast hi
  have ha : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hb : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have heq : (a.num : ℝ) * b.den - b.num * a.den =
      (a.den : ℝ) * b.den * ((a : ℝ) - b) := by
    rw [Rat.cast_def a, Rat.cast_def b]
    field_simp
    <;> ring
  rw [heq, abs_mul, abs_of_pos (mul_pos ha hb)] at hr
  exact hr

/-- Changing the approximant resolves an off-centre rational resonance. -/
theorem exists_transferred_approx (α : ℝ) (a : ℚ)
    (hβ : 0 < |α - (a : ℝ)|)
    (hclose : (a.den : ℝ) ^ 2 * |α - (a : ℝ)| ≤ 1) :
    ∃ b : ℚ,
      |α - (b : ℝ)| ≤ 1 / (b.den : ℝ) ^ 2 ∧
      3 / (4 * ((a.den : ℝ) * |α - (a : ℝ)|)) ≤ b.den ∧
      (b.den : ℝ) ≤ 5 / ((a.den : ℝ) * |α - (a : ℝ)|) := by
  let δ : ℝ := (a.den : ℝ) * |α - (a : ℝ)|
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hq1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hδ : 0 < δ := mul_pos hq hβ
  have hqδ : (a.den : ℝ) * δ ≤ 1 := by dsimp [δ]; nlinarith only [hclose]
  have hδ1 : δ ≤ 1 := by nlinarith only [hqδ, hq1, hδ]
  let K : ℕ := ⌈4 / δ⌉₊
  have hKlo : 4 / δ ≤ (K : ℝ) := Nat.le_ceil _
  have hKhi : (K : ℝ) < 4 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKpos : 0 < K := by
    have h := (div_pos (by norm_num : (0 : ℝ) < 4) hδ).trans_le hKlo
    exact_mod_cast h
  have hδK : 4 ≤ δ * K := by
    have h := (div_le_iff₀ hδ).mp hKlo
    nlinarith only [h]
  have hqK : 4 * (a.den : ℝ) ≤ K := by
    have h1 := mul_le_mul_of_nonneg_left hqδ (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [hδK, h1, hδ]
  obtain ⟨b, hb, hbK⟩ := Real.exists_rat_abs_sub_le_and_den_le α hKpos
  have hr : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have hKnon : (0 : ℝ) ≤ K := by positivity
  have hbscaled : ((K : ℝ) + 1) * b.den * |α - (b : ℝ)| ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1) * b.den)).mp hb
    nlinarith only [h]
  have hne : a ≠ b := by
    intro hab
    subst b
    dsimp [δ] at hδK
    nlinarith only [hδK, hbscaled, mul_nonneg hq.le (abs_nonneg (α - (a : ℝ)))]
  have hgap := rational_gap_mul a b hne
  have htri : |(a : ℝ) - b| ≤ |α - (a : ℝ)| + |α - (b : ℝ)| := by
    have h := abs_sub_le (a : ℝ) α (b : ℝ)
    simpa only [abs_sub_comm (a : ℝ) α] using h
  have htriscale := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (a.den : ℝ) * b.den)
  have herror : 4 * (a.den : ℝ) * b.den * |α - (b : ℝ)| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 4 * (a.den : ℝ) ≤ (K : ℝ) + 1 by linarith)
      (mul_nonneg hr.le (abs_nonneg (α - (b : ℝ))))
    nlinarith only [h, hbscaled]
  have hδr : 3 ≤ 4 * δ * b.den := by
    dsimp [δ]
    nlinarith only [hgap, htriscale, herror]
  refine ⟨b, ?_, ?_, ?_⟩
  · apply hb.trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hr)
    have hbr : (b.den : ℝ) ≤ K := by exact_mod_cast hbK
    nlinarith
  · exact (div_le_iff₀ (by positivity : 0 < 4 * δ)).mpr (by nlinarith only [hδr])
  · have hbr : (b.den : ℝ) ≤ K := by exact_mod_cast hbK
    apply (le_div_iff₀ hδ).mpr
    have hKhi' : (K : ℝ) * δ < 4 + δ := by
      have h := mul_lt_mul_of_pos_right hKhi hδ
      have heq : (4 / δ + 1) * δ = 4 + δ := by field_simp <;> ring
      rw [heq] at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_right hbr hδ.le]

open OAI.Problem337

/-- The cap sum supplied by the accepted Vaughan development, with a common log. -/
theorem hyperbolic_caps_common (α : ℝ) (a : ℚ) (N : ℝ) (M : ℕ)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (haN : (a.den : ℝ) ≤ 5 * N)
    (ha : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) :
    (∑ m ∈ Finset.Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m))) ≤
      8 * ((M : ℝ) + a.den + N / a.den) * (1 + Real.log (10 * N)) := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hq1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hap : |α - (a.num : ℝ) / a.den| ≤ 1 / (a.den : ℝ) ^ 2 := by
    simpa only [Rat.cast_def] using ha
  have h := RationalPhaseSpacing.sum_truncatedInv_hyperbolic_le
    α a.num a.den a.pos (Rat.isCoprime_num_den a) hap N (by linarith) M
  have hlq : 1 + Real.log (2 * (a.den : ℝ)) ≤ 1 + Real.log (10 * N) := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * (a.den : ℝ)) (by linarith : 2 * (a.den : ℝ) ≤ 10 * N)
    linarith
  have hlm : 1 + Real.log ((M : ℝ) + 1) ≤ 1 + Real.log (10 * N) := by
    gcongr
    linarith
  have hl0 : 0 ≤ 1 + Real.log (10 * N) := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    linarith
  calc
    _ ≤ 8 * ((M : ℝ) + a.den) * (1 + Real.log (2 * (a.den : ℝ))) +
        (4 * N / (a.den : ℝ)) * (1 + Real.log ((M : ℝ) + 1)) := h
    _ ≤ 8 * ((M : ℝ) + a.den) * (1 + Real.log (10 * N)) +
        (4 * N / (a.den : ℝ)) * (1 + Real.log (10 * N)) := by gcongr
    _ ≤ _ := by
      have hnq := div_nonneg (show 0 ≤ N by linarith) hq.le
      simp only [mul_div_assoc]
      nlinarith [mul_nonneg hnq hl0]

/-- Scalar peak after Dirichlet transference, including the exact rational centre. -/
def rationalPeak (N q β : ℝ) : ℝ :=
  N / (q * (1 + N * |β|))

theorem rationalPeak_nonneg {N q β : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q) :
    0 ≤ rationalPeak N q β := by
  unfold rationalPeak
  positivity

/-- Diophantine transference gives a decaying peak, rather than a flat N/q bound. -/
theorem hyperbolic_caps_decay (α : ℝ) (a : ℚ) (N R : ℝ) (M : ℕ)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ N)
    (hqR : (a.den : ℝ) ≤ R)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    (∑ m ∈ Finset.Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m))) ≤
      80 * (1 + Real.log (10 * N)) *
        ((M : ℝ) + R + N / R + rationalPeak N a.den (α - (a : ℝ))) := by
  let q : ℝ := a.den
  let β : ℝ := |α - (a : ℝ)|
  let p : ℝ := rationalPeak N q (α - (a : ℝ))
  let L : ℝ := 1 + Real.log (10 * N)
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := by linarith
  have hq : 0 < q := by dsimp [q]; exact_mod_cast a.pos
  have hq1 : 1 ≤ q := by dsimp [q]; exact_mod_cast a.pos
  have hβ : 0 ≤ β := abs_nonneg _
  have hp : 0 ≤ p := rationalPeak_nonneg hN0.le hq.le
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    dsimp [L]; linarith
  have hδ : q * β ≤ 1 / R := by
    have hh := mul_le_mul_of_nonneg_left happrox hq.le
    have heq : q * (1 / (q * R)) = 1 / R := by field_simp <;> ring
    change q * β ≤ q * (1 / (q * R)) at hh
    rw [heq] at hh
    exact hh
  have hclose : q ^ 2 * β ≤ 1 := by
    have hqr : q / R ≤ 1 := (div_le_one hR0).mpr hqR
    have hh := mul_le_mul_of_nonneg_left hδ hq.le
    simp only [div_eq_mul_inv, one_mul] at hqr hh
    nlinarith only [hqr, hh]
  have ha : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by nlinarith only [hclose])
  have hpdef : p * (q * (1 + N * β)) = N := by
    dsimp [p, rationalPeak, β]
    exact div_mul_cancel₀ _ (by positivity)
  have hNR : 0 ≤ N / R := div_nonneg hN0.le hR0.le
  by_cases hnear : N * β ≤ 1
  · have hNq : N / q ≤ 2 * p := by
      apply (div_le_iff₀ hq).mpr
      have hh := mul_le_mul_of_nonneg_left hnear (mul_nonneg hp hq.le)
      nlinarith only [hpdef, hh]
    have hh := hyperbolic_caps_common α a N M hN hM (by linarith) ha
    have hcost : (M : ℝ) + q + N / q ≤
        10 * ((M : ℝ) + R + N / R + p) := by
      have hM0 : (0 : ℝ) ≤ M := by positivity
      nlinarith only [hqR, hNq, hM0, hR0, hNR, hp]
    have hmult := mul_le_mul_of_nonneg_right hcost hL
    dsimp [q, L, p] at *
    nlinarith only [hh, hmult]
  · have hfar : 1 < N * β := lt_of_not_ge hnear
    have hβpos : 0 < β := by nlinarith only [hfar, hN0]
    obtain ⟨b, hb, hbmin, hbmax⟩ := exists_transferred_approx α a hβpos hclose
    have hb0 : (0 : ℝ) < b.den := by exact_mod_cast b.pos
    have hqb : 0 < q * β := mul_pos hq hβpos
    have hNδ : 1 ≤ N * (q * β) := by
      have hh := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hN0.le hβ)
      nlinarith only [hfar, hh]
    have hbinN : (b.den : ℝ) ≤ 5 * N := by
      apply hbmax.trans
      exact (div_le_iff₀ hqb).mpr (by nlinarith only [hNδ])
    have hbpeak : (b.den : ℝ) ≤ 10 * p := by
      apply hbmax.trans
      apply (div_le_iff₀ hqb).mpr
      have hh := mul_le_mul_of_nonneg_left (le_of_lt hfar) (mul_nonneg hp hq.le)
      have hn : N * 1 ≤ N * (2 * p * q * β) := by nlinarith only [hpdef, hh]
      have hh' := (mul_le_mul_iff_right₀ hN0).mp hn
      nlinarith only [hh']
    have hbprod : 3 ≤ 4 * (q * β) * b.den := by
      have hh := (div_le_iff₀ (by positivity : 0 < 4 * (q * β))).mp hbmin
      nlinarith only [hh]
    have hNb : N / (b.den : ℝ) ≤ 2 * N / R := by
      have hrδ : R * (q * β) ≤ 1 := by
        simpa only [mul_comm R] using (le_div_iff₀ hR0).mp hδ
      have hh := mul_le_mul_of_nonneg_left hbprod hR0.le
      have hh' := mul_le_mul_of_nonneg_right hrδ hb0.le
      have hRb : R ≤ 2 * (b.den : ℝ) := by nlinarith only [hh, hh']
      apply (div_le_div_iff₀ hb0 hR0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hRb hN0.le]
    have hh := hyperbolic_caps_common α b N M hN hM hbinN hb
    have hcost : (M : ℝ) + b.den + N / b.den ≤
        10 * ((M : ℝ) + R + N / R + p) := by
      have hM0 : (0 : ℝ) ≤ M := by positivity
      rw [mul_div_assoc] at hNb
      nlinarith only [hbpeak, hNb, hM0, hR0, hNR, hp]
    have hmult := mul_le_mul_of_nonneg_right hcost hL
    dsimp [q, L, p] at *
    nlinarith only [hh, hmult]

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothPeakIntegral.lean -/
section

open MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

/-- The translated Cauchy kernel has uniformly bounded mass on every finite interval. -/
theorem cauchy_kernel_integral {A : ℝ} (hA : 0 < A) (c u v : ℝ) :
    (∫ x in u..v, A ^ 2 / (1 + (A * (x - c)) ^ 2)) ≤ Real.pi * A := by
  have hden (x : ℝ) : (1 + (A * (x - c)) ^ 2) ≠ 0 := by positivity
  have hc : Continuous (fun x : ℝ => A ^ 2 / (1 + (A * (x - c)) ^ 2)) := by
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => A * Real.arctan (A * (x - c)))
      (A ^ 2 / (1 + (A * (x - c)) ^ 2)) x := by
    convert ((((hasDerivAt_id x).sub_const c).const_mul A).arctan.const_mul A) using 1 <;>
      simp only [id_eq, mul_one, sub_zero] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable u v)]
  have hu := Real.neg_pi_div_two_lt_arctan (A * (u - c))
  have hv := Real.arctan_lt_pi_div_two (A * (v - c))
  nlinarith [mul_lt_mul_of_pos_left hu hA, mul_lt_mul_of_pos_left hv hA]

/-- A rational resonance has mass proportional to N/q². -/
theorem rational_peak_integral {N q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (c u v : ℝ) (huv : u ≤ v) :
    (∫ x in u..v, (N / (q * (1 + N * |x - c|))) ^ 2) ≤ Real.pi * N / q ^ 2 := by
  have hden (x : ℝ) : q * (1 + N * |x - c|) ≠ 0 := by positivity
  have hc : Continuous (fun x : ℝ => (N / (q * (1 + N * |x - c|))) ^ 2) := by fun_prop
  have hd (x : ℝ) : (1 + (N * (x - c)) ^ 2) ≠ 0 := by positivity
  have hc' : Continuous (fun x : ℝ => (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2))) := by fun_prop
  have hp (x : ℝ) : (N / (q * (1 + N * |x - c|))) ^ 2 ≤
      (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2)) := by
    have habs := sq_abs (x - c)
    have hdenle : 1 + (N * (x - c)) ^ 2 ≤ (1 + N * |x - c|) ^ 2 := by
      rw [mul_pow, ← habs]
      nlinarith [mul_nonneg hN.le (abs_nonneg (x - c))]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg N)
      (show 0 < 1 + (N * (x - c)) ^ 2 by positivity) hdenle
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (q ^ 2)⁻¹)
    convert hm using 1 <;> field_simp <;> ring
  calc
    _ ≤ ∫ x in u..v, (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2)) :=
      intervalIntegral.integral_mono_on huv (hc.intervalIntegrable u v)
        (hc'.intervalIntegrable u v) (fun x _ => hp x)
    _ = (q ^ 2)⁻¹ * (∫ x in u..v, N ^ 2 / (1 + (N * (x - c)) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (q ^ 2)⁻¹ * (Real.pi * N) :=
      mul_le_mul_of_nonneg_left (cauchy_kernel_integral hN c u v) (by positivity)
    _ = _ := by ring

theorem center_scaled_bounds {q R u v t : ℝ} (hq : 0 < q) (hR : 0 < R)
    {a : ℤ} (ht : t ∈ Set.Icc u v) (he : |t - (a : ℝ) / q| ≤ 1 / (q * R)) :
    q * u - 1 / R ≤ a ∧ (a : ℝ) ≤ q * v + 1 / R := by
  have habs : |q * t - (a : ℝ)| ≤ 1 / R := by
    calc
      _ = q * |t - (a : ℝ) / q| := by
        have heq : q * t - (a : ℝ) = q * (t - (a : ℝ) / q) := by field_simp <;> ring
        rw [heq, abs_mul, abs_of_pos hq]
      _ ≤ q * (1 / (q * R)) := mul_le_mul_of_nonneg_left he hq.le
      _ = 1 / R := by field_simp <;> ring
  have htlo := mul_le_mul_of_nonneg_left ht.1 hq.le
  have hthi := mul_le_mul_of_nonneg_left ht.2 hq.le
  have ha := abs_le.mp habs
  constructor <;> linarith

/-- A cell of width v-u meets at most q(v-u)+3 denominator-q rational neighborhoods. -/
theorem active_centers_card {q R u v : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (S : Finset ℤ)
    (hS : ∀ a ∈ S, ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / (q * R))
    (huv : u ≤ v) : (S.card : ℝ) ≤ q * (v - u) + 3 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := S.min'_mem hne
    have hhi : hi ∈ S := S.max'_mem hne
    have hle : lo ≤ hi := Finset.min'_le S hi hhi
    have hsub : S ⊆ Finset.Icc lo hi := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hc' : (S.card : ℤ) ≤ ((hi + 1 - lo).toNat : ℤ) := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi + 1 - lo)] at hc'
    have hnat : (S.card : ℤ) + lo ≤ hi + 1 := by omega
    have hreal : (S.card : ℝ) + lo ≤ hi + 1 := by exact_mod_cast hnat
    obtain ⟨t, ht, he⟩ := hS lo hlo
    obtain ⟨s, hs, hf⟩ := hS hi hhi
    have hl := (center_scaled_bounds hq (by linarith : 0 < R) ht he).1
    have hh := (center_scaled_bounds hq (by linarith : 0 < R) hs hf).2
    have hRinv : 1 / R ≤ 1 := (div_le_one (by linarith : 0 < R)).mpr hR
    linarith
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have := mul_nonneg hq.le (sub_nonneg.mpr huv)
    linarith

theorem reciprocal_denominator_sums {P R : ℕ} (hP : 0 < P) (hPR : P ≤ R) :
    (∑ q ∈ Finset.Ioc P R, (q : ℝ)⁻¹) ≤ 1 + Real.log R ∧
      (∑ q ∈ Finset.Ioc P R, ((q : ℝ) ^ 2)⁻¹) ≤ (P : ℝ)⁻¹ := by
  constructor
  · calc
      _ ≤ ∑ q ∈ Finset.Icc 1 R, (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have hq' := Finset.mem_Ioc.mp hq
          exact Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩
        · intro q _ _; positivity
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log R
  · exact (sum_Ioc_inv_sq_le_sub (Nat.ne_of_gt hP) hPR).trans
      (sub_le_self _ (by positivity))

/-- The total resonance mass meeting a cell gains either its width or 1/P. -/
theorem active_peaks_integral {N u v : ℝ} (hN : 0 < N) (huv : u ≤ v)
    {P R : ℕ} (hP : 0 < P) (hPR : P ≤ R)
    (S : ℕ → Finset ℤ)
    (hS : ∀ q ∈ Finset.Ioc P R, ∀ a ∈ S q,
      ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)) :
    (∫ t in u..v, ∑ q ∈ Finset.Ioc P R, ∑ a ∈ S q,
      (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) ≤
      Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ)) := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hq (q : ℕ) (hq' : q ∈ Finset.Ioc P R) : (0 : ℝ) < q := by
    have := (Finset.mem_Ioc.mp hq').1
    exact_mod_cast (show 0 < q by omega)
  have hc (q : ℕ) (hq' : q ∈ Finset.Ioc P R) (a : ℤ) :
      Continuous (fun t : ℝ => (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) := by
    have hden (t : ℝ) : (q : ℝ) * (1 + N * |t - (a : ℝ) / q|) ≠ 0 := by
      have := hq q hq'; positivity
    fun_prop
  rw [intervalIntegral.integral_finsetSum
    (fun q hq' => (continuous_finsetSum (S q) (fun a _ => hc q hq' a)).intervalIntegrable u v)]
  have hmass (q : ℕ) (hq' : q ∈ Finset.Ioc P R) :
      (∫ t in u..v, ∑ a ∈ S q,
        (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) ≤
      Real.pi * N * ((v - u) / q + 3 / (q : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hc q hq' a).intervalIntegrable u v)]
    have hcard := active_centers_card (hq q hq') hR (S q) (hS q hq') huv
    calc
      _ ≤ ∑ a ∈ S q, Real.pi * N / (q : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun a _ => rational_peak_integral hN (hq q hq') ((a : ℝ) / q) u v huv)
      _ = (S q).card * (Real.pi * N / (q : ℝ) ^ 2) := by simp
      _ ≤ ((q : ℝ) * (v - u) + 3) * (Real.pi * N / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp <;> ring
  calc
    _ ≤ ∑ q ∈ Finset.Ioc P R, Real.pi * N * ((v - u) / q + 3 / (q : ℝ) ^ 2) :=
      Finset.sum_le_sum hmass
    _ = Real.pi * N * ((v - u) * (∑ q ∈ Finset.Ioc P R, (q : ℝ)⁻¹) +
        3 * (∑ q ∈ Finset.Ioc P R, ((q : ℝ) ^ 2)⁻¹)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ _ := by
      obtain ⟨h1, h2⟩ := reciprocal_denominator_sums hP hPR
      have hh1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr huv)
      have hh2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [div_eq_mul_inv] using add_le_add hh1 hh2

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothBilinear.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

def hyperbolicCaps (N : ℝ) (M : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ Ioc 0 M, RationalPhaseSpacing.truncatedInv (N / m)
    (RationalPhaseSpacing.intDistance (α * m))

theorem hyperbolicCaps_eq_int (N : ℝ) (M : ℕ) (α : ℝ) :
    hyperbolicCaps N M α = ∑ m ∈ Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m)) := by
  unfold hyperbolicCaps
  apply Finset.sum_nbij' (fun d : ℕ => (d : ℤ)) Int.toNat
  · intro d hd
    obtain ⟨hd0, hdA⟩ := Finset.mem_Ioc.mp hd
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hd0, by exact_mod_cast hdA⟩
  · intro d hd
    obtain ⟨hd1, hdA⟩ := Finset.mem_Icc.mp hd
    apply Finset.mem_Ioc.mpr
    omega
  · intro d _; exact Int.toNat_natCast d
  · intro d hd
    exact Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hd).1; omega)
  · intro d _; simp

theorem hyperbolicCaps_nonneg {N : ℝ} (hN : 0 ≤ N) (M : ℕ) (α : ℝ) :
    0 ≤ hyperbolicCaps N M α := by
  apply Finset.sum_nonneg
  intro m _
  exact RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
    (RationalPhaseSpacing.intDistance_nonneg _)

theorem norm_phase_Ioc_mul_le_caps (α : ℝ) (N d A B : ℕ)
    (hAB : A ≤ B) (hB : B ≤ N / d) :
    ‖∑ k ∈ Ioc A B, RealPhase.phase (α * (d * k : ℕ))‖ ≤
      2 * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  have heq : (∑ k ∈ Ioc A B, RealPhase.phase (α * (d * k : ℕ))) =
      (∑ k ∈ Ioc 0 B, RealPhase.phase (α * (d * k : ℕ))) -
      ∑ k ∈ Ioc 0 A, RealPhase.phase (α * (d * k : ℕ)) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using sum_Ioc_consecutive
      (fun k => RealPhase.phase (α * (d * k : ℕ))) (Nat.zero_le A) hAB
  rw [heq]
  have h1 := VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d B hB
  have h2 := VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d A (hAB.trans hB)
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_log_phase_Ioc_mul_le_caps (α : ℝ) (N d A B : ℕ)
    (hN : 1 ≤ N) (hAB : A ≤ B) (hB : B ≤ N / d) :
    ‖∑ k ∈ Ioc A B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))‖ ≤
      4 * Real.log N * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  let C := RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
    (RationalPhaseSpacing.intDistance (α * d))
  have hC : 0 ≤ C := RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
    (RationalPhaseSpacing.intDistance_nonneg _)
  have hprefix (k : ℕ) (hk : k ≤ N / d) :
      ‖∑ j ∈ Ioc 0 k, (Real.log j : ℂ) * RealPhase.phase (α * (d * j : ℕ))‖ ≤
      2 * Real.log N * C := by
    by_cases hk0 : k = 0
    · simp only [hk0, Ioc_self, sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hC
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
    have hlog : Real.log k ≤ Real.log N := Real.log_le_log hkpos
      (by exact_mod_cast hk.trans (Nat.div_le_self N d))
    have hh := Vaughan.log_weighted_sum_norm_le
      (fun j => RealPhase.phase (α * (d * j : ℕ))) k C
      (fun j hj => VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d j (hj.trans hk))
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog hC])
  have heq : (∑ k ∈ Ioc A B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) =
      (∑ k ∈ Ioc 0 B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) -
      ∑ k ∈ Ioc 0 A, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ)) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using sum_Ioc_consecutive
      (fun k => (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) (Nat.zero_le A) hAB
  rw [heq]
  exact (norm_sub_le _ _).trans (by have h1 := hprefix B hB; have h2 := hprefix A (hAB.trans hB); linarith)

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothLocalEnergy.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Only the finitely many rational neighborhoods meeting the cell are retained. -/
def activeCenters (q R : ℕ) (u v : ℝ) : Finset ℤ := by
  classical
  exact (Icc ⌊(q : ℝ) * u - 1 / (R : ℝ)⌋ ⌈(q : ℝ) * v + 1 / (R : ℝ)⌉).filter
    (fun a => ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R))

theorem mem_activeCenters {q R : ℕ} (hq : 0 < q) (hR : 0 < R)
    {u v t : ℝ} {a : ℤ} (ht : t ∈ Set.Icc u v)
    (ha : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)) :
    a ∈ activeCenters q R u v := by
  classical
  have hh := center_scaled_bounds (by exact_mod_cast hq : (0 : ℝ) < q)
    (by exact_mod_cast hR : (0 : ℝ) < R) ht ha
  rw [activeCenters, mem_filter]
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, t, ht, ha⟩
  · have h := (Int.floor_le ((q : ℝ) * u - 1 / (R : ℝ))).trans hh.1
    exact_mod_cast h
  · have h := hh.2.trans (Int.le_ceil ((q : ℝ) * v + 1 / (R : ℝ)))
    exact_mod_cast h

theorem activeCenters_spec (q R : ℕ) (u v : ℝ) (a : ℤ)
    (ha : a ∈ activeCenters q R u v) :
    ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R) := by
  classical
  exact (mem_filter.mp ha).2

set_option maxHeartbeats 400000 in
/-- A smooth bilinear sum has small local energy away from low-denominator wide arcs. -/
theorem masked_smooth_local_energy (F : ℝ → ℂ) (hFcont : Continuous F)
    (T : Set ℝ) (hT : MeasurableSet T) {u v : ℝ} (huv : u ≤ v)
    (N : ℝ) (M P R : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hP : 0 < P) (hPR : P ≤ R)
    (hRN : (R : ℝ) ≤ N)
    (hF : ∀ t ∈ Set.Icc u v, ‖F t‖ ≤ W * hyperbolicCaps N M t)
    (hcover : ∀ t ∈ Set.Icc u v, t ∈ T → ∃ a : ℚ,
      a.den ≤ R ∧ |t - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R) ∧
        (P < a.den ∨ rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R)) :
    let K := 80 * W * (1 + Real.log (10 * N))
    let E := (M : ℝ) + 5 * R + N / R
    (∫ t in u..v, T.indicator (fun t => ‖F t‖ ^ 2) t) ≤
      2 * K ^ 2 * (E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))) := by
  classical
  let K := 80 * W * (1 + Real.log (10 * N))
  let E := (M : ℝ) + 5 * R + N / R
  let G (t : ℝ) := ∑ q ∈ Ioc P R, ∑ a ∈ activeCenters q R u v,
    (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2
  have hN0 : 0 < N := by linarith
  have hRpos : 0 < R := hP.trans_le hPR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRpos
  have hL : 0 ≤ 1 + Real.log (10 * N) := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG0 (t : ℝ) : 0 ≤ G t := by
    apply sum_nonneg; intro q _
    apply sum_nonneg; intro a _
    exact sq_nonneg _
  have hGc : Continuous G := by
    apply continuous_finsetSum
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have := (mem_Ioc.mp hq).1
      exact_mod_cast (show 0 < q by omega)
    apply continuous_finsetSum
    intro a _
    have hden (t : ℝ) : (q : ℝ) * (1 + N * |t - (a : ℝ) / q|) ≠ 0 := by positivity
    fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc u v) :
      T.indicator (fun t => ‖F t‖ ^ 2) t ≤ 2 * K ^ 2 * (E ^ 2 + G t) := by
    by_cases htT : t ∈ T
    · rw [Set.indicator_of_mem htT]
      obtain ⟨a, haR, ha, halow⟩ := hcover t ht htT
      have hanum : a.num ∈ activeCenters a.den R u v :=
        mem_activeCenters a.pos hRpos ht (by simpa only [Rat.cast_def] using ha)
      let p := if P < a.den then rationalPeak N a.den (t - (a : ℝ)) else 0
      have hp : 0 ≤ p := by
        dsimp [p]; split_ifs
        · exact rationalPeak_nonneg hN0.le (by positivity)
        · exact le_rfl
      have hpG : p ^ 2 ≤ G t := by
        by_cases haP : P < a.den
        · have hq : a.den ∈ Ioc P R := mem_Ioc.mpr ⟨haP, haR⟩
          have h1 := single_le_sum
            (fun b (_ : b ∈ activeCenters a.den R u v) => sq_nonneg
              (N / ((a.den : ℝ) * (1 + N * |t - (b : ℝ) / a.den|)))) hanum
          have h2 := single_le_sum (fun q (_ : q ∈ Ioc P R) =>
            sum_nonneg (fun b (_ : b ∈ activeCenters q R u v) => sq_nonneg
              (N / ((q : ℝ) * (1 + N * |t - (b : ℝ) / q|))))) hq
          dsimp [p, rationalPeak]
          simp only [if_pos haP]
          simpa only [Rat.cast_def] using h1.trans h2
        · simp only [p, if_neg haP, zero_pow (by decide : 2 ≠ 0)]
          exact hG0 t
      have hcap := hyperbolic_caps_decay t a N R M hN hM hR1 hRN
        (by exact_mod_cast haR) ha
      rw [← hyperbolicCaps_eq_int] at hcap
      have hbound : ‖F t‖ ≤ K * (E + p) := by
        have hh := (hF t ht).trans (mul_le_mul_of_nonneg_left hcap hW)
        have he : rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R + p := by
          by_cases haP : P < a.den
          · simp only [p, if_pos haP]
            linarith
          · have hh := halow.resolve_left haP
            simpa only [p, if_neg haP, add_zero] using hh
        have heK := mul_le_mul_of_nonneg_left he hK
        dsimp [K, E] at *
        nlinarith only [hh, heK]
      have hs : ‖F t‖ ^ 2 ≤ (K * (E + p)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (add_nonneg hE hp))).mpr hbound
      have hsum : (E + p) ^ 2 ≤ 2 * (E ^ 2 + p ^ 2) := by nlinarith [sq_nonneg (E - p)]
      have hsumK := mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
      have hpGK := mul_le_mul_of_nonneg_left hpG (sq_nonneg K)
      nlinarith only [hs, hsumK, hpGK]
    · rw [Set.indicator_of_notMem htT]
      positivity
  have hFI : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume u v :=
    (hFcont.norm.pow 2).intervalIntegrable u v
  have hTI : IntervalIntegrable (T.indicator (fun t => ‖F t‖ ^ 2)) volume u v :=
    ⟨hFI.1.indicator hT, hFI.2.indicator hT⟩
  have hBI : IntervalIntegrable (fun t => 2 * K ^ 2 * (E ^ 2 + G t)) volume u v :=
    (continuous_const.mul (continuous_const.add hGc)).intervalIntegrable u v
  have hmass := active_peaks_integral hN0 huv hP hPR
    (fun q => activeCenters q R u v) (fun q _ a ha => activeCenters_spec q R u v a ha)
  calc
    _ ≤ ∫ t in u..v, 2 * K ^ 2 * (E ^ 2 + G t) :=
      intervalIntegral.integral_mono_on huv hTI hBI hpoint
    _ = 2 * K ^ 2 * (E ^ 2 * (v - u) + ∫ t in u..v, G t) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (hGc.intervalIntegrable u v),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change E ^ 2 * (v - u) + (∫ t in u..v, G t) ≤ E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))
      have hm : (∫ t in u..v, G t) ≤
          Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ)) := hmass
      linarith only [hm]

/-- A rational centre outside its wide neighborhood contributes only to the error scale. -/
theorem rationalPeak_le_of_separation {N R : ℝ} (hN : 0 ≤ N) (hR : 0 < R)
    (a : ℚ) (t : ℝ) (hsep : 1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  unfold rationalPeak
  apply (div_le_iff₀ (by positivity : 0 < (a.den : ℝ) * (1 + N * |t - (a : ℝ)|))).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 4 * (a.den : ℝ) * R)).mp hsep
  have hn := mul_le_mul_of_nonneg_left hh hN
  nlinarith only [hn, mul_pos hq hR]

/-- Pointwise Dirichlet approximation plus low-centre separation supplies the local cover. -/
theorem dirichlet_cover_of_separation {N : ℝ} (hN : 0 ≤ N) {P R : ℕ}
    (hR : 0 < R) (t : ℝ)
    (hsep : ∀ a : ℚ, a.den ≤ P → 1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    ∃ a : ℚ, a.den ≤ R ∧ |t - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R) ∧
      (P < a.den ∨ rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R) := by
  obtain ⟨a, ha, haR⟩ := Real.exists_rat_abs_sub_le_and_den_le t hR
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨a, haR, ha.trans ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by positivity : 0 < (a.den : ℝ) * R)
    nlinarith only [hq]
  · by_cases hp : P < a.den
    · exact Or.inl hp
    · exact Or.inr (rationalPeak_le_of_separation hN hR0 a t
        (hsep a (le_of_not_gt hp)))

/-- The cell form used after a single rational approximation at the mesh endpoint. -/
theorem smooth_cell_energy_of_separation (F : ℝ → ℂ) (hFcont : Continuous F)
    {u v : ℝ} (huv : u ≤ v) (N : ℝ) (M P R : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hP : 0 < P) (hPR : P ≤ R)
    (hRN : (R : ℝ) ≤ N)
    (hF : ∀ t ∈ Set.Icc u v, ‖F t‖ ≤ W * hyperbolicCaps N M t)
    (hsep : ∀ t ∈ Set.Icc u v, ∀ a : ℚ, a.den ≤ P →
      1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    let K := 80 * W * (1 + Real.log (10 * N))
    let E := (M : ℝ) + 5 * R + N / R
    (∫ t in u..v, ‖F t‖ ^ 2) ≤
      2 * K ^ 2 * (E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))) := by
  have hh := masked_smooth_local_energy F hFcont Set.univ MeasurableSet.univ huv
    N M P R hW hN hM hP hPR hRN hF
    (fun t ht _ => dirichlet_cover_of_separation (by linarith) (hP.trans_le hPR) t (hsep t ht))
  simpa only [Set.indicator_univ] using hh

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothEndpointSeparation.lean -/
section

open Finset

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Multiplication by a small integer cannot turn a high-denominator centre into
one with denominator r when s*r is smaller than the original denominator. -/
theorem scaled_rational_gap (s : ℕ) (hs : 0 < s) (a b : ℚ)
    (hden : s * b.den < a.den) :
    1 ≤ (a.den : ℝ) * b.den * |(s : ℝ) * (a : ℝ) - (b : ℝ)| := by
  have hcross : (s : ℤ) * a.num * b.den - b.num * a.den ≠ 0 := by
    intro hz
    have hd : (a.den : ℤ) ∣ a.num * ((s * b.den : ℕ) : ℤ) := by
      refine ⟨b.num, ?_⟩
      push_cast
      nlinarith only [hz]
    have hd' := (Rat.isCoprime_num_den a).symm.dvd_of_dvd_mul_left hd
    have hdn : a.den ∣ s * b.den := by exact_mod_cast hd'
    have hle := Nat.le_of_dvd (Nat.mul_pos hs b.pos) hdn
    omega
  have hi := Int.one_le_abs hcross
  have hr : (1 : ℝ) ≤ |(s : ℝ) * a.num * b.den - b.num * a.den| := by exact_mod_cast hi
  have ha0 : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hb0 : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have he : (s : ℝ) * a.num * b.den - b.num * a.den =
      (a.den : ℝ) * b.den * ((s : ℝ) * (a : ℝ) - (b : ℝ)) := by
    rw [Rat.cast_def a, Rat.cast_def b]
    field_simp <;> ring
  rw [he, abs_mul, abs_of_pos (mul_pos ha0 hb0)] at hr
  exact hr

/-- A high-denominator endpoint approximation keeps an entire scaled mesh cell
away from every sufficiently small denominator. -/
theorem scaled_cell_separation (s : ℕ) (hs : 0 < s) (a b : ℚ)
    {α θ R H : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hqR : (a.den : ℝ) ≤ R) (hden : s * b.den < a.den)
    (hrR : 2 * (s : ℝ) * b.den ≤ R)
    (hrH : 4 * (s : ℝ) * b.den * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R))
    (hcell : |θ - (s : ℝ) * α| ≤ (s : ℝ) / H) :
    1 / (4 * (b.den : ℝ) * R) ≤ |θ - (b : ℝ)| := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hr : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have hg := scaled_rational_gap s hs a b hden
  have happ : (a.den : ℝ) * R * |α - (a : ℝ)| ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hq hR)).mp happrox
    nlinarith only [h]
  have hperr : 4 * (a.den : ℝ) * b.den * s * |α - (a : ℝ)| ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hrR
      (mul_nonneg (show (0 : ℝ) ≤ 2 * a.den by positivity) (abs_nonneg (α - (a : ℝ))))
    nlinarith only [h, happ]
  have hcoeff : 4 * (s : ℝ) * b.den * a.den ≤ H := by
    exact (mul_le_mul_of_nonneg_left hqR (by positivity)).trans hrH
  have hshift : 4 * (a.den : ℝ) * b.den * |θ - (s : ℝ) * α| ≤ 1 := by
    have h := (le_div_iff₀ hH).mp hcell
    have hh := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (θ - (s : ℝ) * α))
    have hmul : (s : ℝ) * (4 * (a.den : ℝ) * b.den * |θ - (s : ℝ) * α|) ≤ (s : ℝ) * 1 := by
      nlinarith only [h, hh]
    exact (mul_le_mul_iff_right₀ hsR).mp hmul
  have htri : |(s : ℝ) * (a : ℝ) - (b : ℝ)| ≤
      (s : ℝ) * |α - (a : ℝ)| + |θ - (s : ℝ) * α| + |θ - (b : ℝ)| := by
    have h1 := abs_sub_le ((s : ℝ) * (a : ℝ)) ((s : ℝ) * α) (b : ℝ)
    have h2 := abs_sub_le ((s : ℝ) * α) θ (b : ℝ)
    have he : |(s : ℝ) * (a : ℝ) - (s : ℝ) * α| = (s : ℝ) * |α - (a : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hsR, abs_sub_comm]
    rw [he] at h1
    rw [abs_sub_comm ((s : ℝ) * α) θ] at h2
    linarith only [h1, h2]
  have ht := mul_le_mul_of_nonneg_left htri (mul_nonneg hq.le hr.le)
  have hlast : 1 ≤ 4 * (a.den : ℝ) * b.den * |θ - (b : ℝ)| := by
    nlinarith only [hg, ht, hperr, hshift]
  have hlastR := mul_le_mul_of_nonneg_right hqR
    (show 0 ≤ 4 * (b.den : ℝ) * |θ - (b : ℝ)| by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 4 * (b.den : ℝ) * R)).mpr
  nlinarith only [hlast, hlastR]

/-- The public form uses a single cutoff P and works for every scaled low centre. -/
theorem scaled_mesh_low_centres (s P : ℕ) (hs : 0 < s) (a : ℚ)
    {α θ R H : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hPq : P < a.den) (hqR : (a.den : ℝ) ≤ R)
    (hPR : 2 * (P : ℝ) ≤ R) (hPH : 4 * (P : ℝ) * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R))
    (hcell : |θ - (s : ℝ) * α| ≤ (s : ℝ) / H)
    (b : ℚ) (hb : s * b.den ≤ P) :
    1 / (4 * (b.den : ℝ) * R) ≤ |θ - (b : ℝ)| := by
  have hbR : (s : ℝ) * b.den ≤ P := by exact_mod_cast hb
  apply scaled_cell_separation s hs a b hR hH hqR (hb.trans_lt hPq) ?_ ?_ happrox hcell
  · linarith
  · have h := mul_le_mul_of_nonneg_right hbR hR.le
    nlinarith only [h, hPH]

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothRectangle.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

def smoothWeight (b : Bool) (n : ℕ) : ℂ := if b then (Real.log n : ℂ) else 1

def boxWeight (b : Bool) (A B n : ℕ) : ℂ :=
  if A < n ∧ n ≤ B then smoothWeight b n else 0

def rectangleKernel (N L A B C D : ℕ) (e f : Bool) (α : ℝ) (m k : ℕ) : ℂ :=
  boxWeight e A B m * boxWeight f C D k *
    (if L < m*k ∧ m*k ≤ N then RealPhase.phase (α * (m*k : ℕ)) else 0)

def smoothRectangle (N L A B C D : ℕ) (e f : Bool) (α : ℝ) : ℂ :=
  ∑ m ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k

theorem smoothWeight_bound {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (b : Bool) :
    ‖smoothWeight b n‖ ≤ 1 + Real.log N := by
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn.trans hnN)
  cases b
  · simpa [smoothWeight] using (show (1 : ℝ) ≤ 1 + Real.log N by linarith)
  · have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast hnN : (n : ℝ) ≤ N)
    change ‖((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ 1 + Real.log N
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hln]
    linarith

theorem boxWeight_bound {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (b : Bool) (A B : ℕ) : ‖boxWeight b A B n‖ ≤ 1 + Real.log N := by
  unfold boxWeight
  split_ifs
  · exact smoothWeight_bound hn hnN b
  · simp only [norm_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hn.trans hnN)
    linarith

theorem norm_smoothWeight_Ioc_le_caps (α : ℝ) (N d A B : ℕ)
    (hN : 1 ≤ N) (hAB : A ≤ B) (hB : B ≤ N / d) (b : Bool) :
    ‖∑ k ∈ Ioc A B, smoothWeight b k * RealPhase.phase (α * (d*k : ℕ))‖ ≤
      4 * (1 + Real.log N) * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  have hcap : 0 ≤ RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
      (RationalPhaseSpacing.intDistance (α * d)) :=
    RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (RationalPhaseSpacing.intDistance_nonneg _)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  cases b
  · simp only [smoothWeight, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (norm_phase_Ioc_mul_le_caps α N d A B hAB hB).trans
      (by nlinarith [mul_nonneg hl hcap])
  · simp only [smoothWeight, ↓reduceIte]
    exact (norm_log_phase_Ioc_mul_le_caps α N d A B hN hAB hB).trans
      (by nlinarith)

theorem Ioc_min_left_eq (a b : ℕ) : Ioc (min a b) b = Ioc a b := by
  ext k
  simp only [mem_Ioc]
  omega

/-- The product cutoff leaves exactly one finite interval in the smooth factor. -/
theorem smooth_inner_interval (N L C D m : ℕ) (hm : 0 < m) (w : ℕ → ℂ) :
    (∑ k ∈ Ioc 0 N, if C < k ∧ k ≤ D ∧ L < m*k ∧ m*k ≤ N then w k else 0) =
      ∑ k ∈ Ioc (min (max C (L / m)) (min D (N / m))) (min D (N / m)), w k := by
  rw [Ioc_min_left_eq, ← sum_filter]
  congr 1
  ext k
  have hlow : L / m < k ↔ L < m*k := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm k m]
  have hupp : k ≤ N / m ↔ m*k ≤ N := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm k m]
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff, hlow, hupp]
  have hdiv := Nat.div_le_self N m
  constructor
  · intro h
    exact ⟨⟨h.2.1, h.2.2.2.1⟩, h.2.2.1, h.2.2.2.2⟩
  · rintro ⟨⟨hC,hL⟩,hD,hN⟩
    have hkN : k ≤ N := (hupp.mpr hN).trans hdiv
    exact ⟨⟨by omega,hkN⟩,hC,hD,hL,hN⟩

theorem rectangle_inner (N L A B C D : ℕ) (e f : Bool) (α : ℝ)
    {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k) =
      boxWeight e A B m *
        ∑ k ∈ Ioc (min (max C (L/m)) (min D (N/m))) (min D (N/m)),
          smoothWeight f k * RealPhase.phase (α * (m*k : ℕ)) := by
  rw [← smooth_inner_interval N L C D m hm
    (fun k => smoothWeight f k * RealPhase.phase (α * (m*k : ℕ))), mul_sum]
  apply sum_congr rfl
  intro k _
  unfold rectangleKernel boxWeight
  by_cases h1 : A < m ∧ m ≤ B <;> by_cases h2 : C < k ∧ k ≤ D <;>
    by_cases h3 : L < m*k ∧ m*k ≤ N <;> simp [h1,h2,h3, and_assoc, mul_assoc]

/-- Hyperbolic splitting makes at least one variable at most sqrt N. -/
theorem hyperbola_split (N : ℕ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ m k, N < m*k → F m k = 0) :
    (∑ m ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N, F m k) =
      (∑ m ∈ Ioc 0 (Nat.sqrt N), ∑ k ∈ Ioc 0 N, F m k) +
      ∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc (Nat.sqrt N) N, F m k := by
  have hMN := Nat.sqrt_le_self N
  have hsplit := sum_Ioc_consecutive (fun m => ∑ k ∈ Ioc 0 N, F m k)
    (Nat.zero_le (Nat.sqrt N)) hMN
  rw [← hsplit]
  congr 1
  rw [sum_comm]
  symm
  apply sum_subset (Ioc_subset_Ioc_right hMN)
  intro k hk hnot
  apply sum_eq_zero
  intro m hm
  have hk' := mem_Ioc.mp hk
  have hm' := mem_Ioc.mp hm
  have hkl : Nat.sqrt N < k := by
    simp only [mem_Ioc, hk'.1, true_and, not_le] at hnot
    exact hnot
  have hprod := Nat.mul_le_mul (Nat.succ_le_of_lt hm'.1) (Nat.succ_le_of_lt hkl)
  exact hF m k ((Nat.lt_succ_sqrt N).trans_le hprod)

theorem rectangle_swap (N L A B C D : ℕ) (e f : Bool) (α : ℝ) (m k : ℕ) :
    rectangleKernel N L A B C D e f α m k =
      rectangleKernel N L C D A B f e α k m := by
  unfold rectangleKernel
  rw [Nat.mul_comm m k, mul_comm (boxWeight e A B m) (boxWeight f C D k)]

theorem rectangle_restrict_first (N L A B C D M k : ℕ) (e f : Bool) (α : ℝ)
    (hMN : M ≤ N) :
    (∑ m ∈ Ioc M N, rectangleKernel N L A B C D e f α m k) =
      ∑ m ∈ Ioc 0 N, rectangleKernel N L (max A M) B C D e f α m k := by
  have hsub : Ioc M N ⊆ Ioc 0 N := Ioc_subset_Ioc_left (Nat.zero_le M)
  calc
    _ = ∑ m ∈ Ioc M N, rectangleKernel N L (max A M) B C D e f α m k := by
      apply sum_congr rfl
      intro m hm
      have hmM := (mem_Ioc.mp hm).1
      simp only [rectangleKernel,boxWeight,max_lt_iff,hmM,and_true]
    _ = _ := by
      apply sum_subset hsub
      intro m hm hnot
      have hmM : m ≤ M := by
        have hmN := (mem_Ioc.mp hm).2
        simp only [mem_Ioc,hmN,and_true,not_lt] at hnot
        exact hnot
      have hbad : ¬ max A M < m := by omega
      simp [rectangleKernel,boxWeight,hbad]

theorem norm_short_rectangle_le (N L A B C D M : ℕ) (e f : Bool) (α : ℝ)
    (hN : 1 ≤ N) (hMN : M ≤ N) :
    ‖∑ m ∈ Ioc 0 M, ∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k‖ ≤
      4 * (1 + Real.log N) ^ 2 * hyperbolicCaps N M α := by
  have hlog : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, ‖∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 M, 4 * (1 + Real.log N)^2 *
        RationalPhaseSpacing.truncatedInv ((N : ℝ) / m)
          (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m hm
      have hm' := mem_Ioc.mp hm
      rw [rectangle_inner N L A B C D e f α hm'.1, norm_mul]
      have hc := boxWeight_bound (Nat.succ_le_of_lt hm'.1) (hm'.2.trans hMN) e A B
      have hh := norm_smoothWeight_Ioc_le_caps α N m
        (min (max C (L/m)) (min D (N/m))) (min D (N/m)) hN (min_le_right _ _)
        (min_le_right _ _) f
      have hp := mul_le_mul hc hh (norm_nonneg _) hlog
      nlinarith only [hp]
    _ = _ := by rw [hyperbolicCaps,mul_sum]

/-- Complete smooth d2 estimate, including either or both logarithmic factors. -/
theorem norm_smoothRectangle_le_caps (N L A B C D : ℕ) (e f : Bool) (α : ℝ)
    (hN : 1 ≤ N) :
    ‖smoothRectangle N L A B C D e f α‖ ≤
      8 * (1 + Real.log N) ^ 2 * hyperbolicCaps N (Nat.sqrt N) α := by
  unfold smoothRectangle
  rw [hyperbola_split N _ (by
    intro m k hmk
    have hh : ¬m*k ≤ N := not_le.mpr hmk
    simp [rectangleKernel,hh])]
  have hright : (∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc (Nat.sqrt N) N,
      rectangleKernel N L A B C D e f α m k) =
      ∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc 0 N,
        rectangleKernel N L C D (max A (Nat.sqrt N)) B f e α k m := by
    apply sum_congr rfl
    intro k _
    rw [rectangle_restrict_first N L A B C D (Nat.sqrt N) k e f α (Nat.sqrt_le_self N)]
    apply sum_congr rfl
    intro m _
    exact rectangle_swap N L (max A (Nat.sqrt N)) B C D e f α m k
  rw [hright]
  have h1 := norm_short_rectangle_le N L A B C D (Nat.sqrt N) e f α hN (Nat.sqrt_le_self N)
  have h2 := norm_short_rectangle_le N L C D (max A (Nat.sqrt N)) B (Nat.sqrt N) f e α hN (Nat.sqrt_le_self N)
  exact (norm_add_le _ _).trans (by linarith)

theorem continuous_smoothRectangle (N L A B C D : ℕ) (e f : Bool) :
    Continuous (smoothRectangle N L A B C D e f) := by
  unfold smoothRectangle
  apply continuous_finsetSum
  intro m _
  apply continuous_finsetSum
  intro k _
  unfold rectangleKernel
  split_ifs
  · unfold RealPhase.phase
    fun_prop
  · fun_prop

/-- The analytic rectangle agrees with the original finite sharp rectangle,
even when its displayed dyadic endpoints extend beyond the product cutoff. -/
theorem smoothRectangle_eq_Ioc (N L A B C D : ℕ) (e f : Bool) (α : ℝ) :
    smoothRectangle N L A B C D e f α =
      ∑ m ∈ Ioc A B, ∑ k ∈ Ioc C D, if L < m * k ∧ m * k ≤ N then
        smoothWeight e m * smoothWeight f k * RealPhase.phase (α*(m*k : ℕ)) else 0 := by
  classical
  unfold smoothRectangle
  rw [← sum_product', ← sum_product']
  let S := (Ioc 0 N) ×ˢ (Ioc 0 N)
  let T := (Ioc A B) ×ˢ (Ioc C D)
  calc
    _ = ∑ p ∈ S ∩ T, rectangleKernel N L A B C D e f α p.1 p.2 := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have hn : p ∉ T := fun ht => hnot (mem_inter.mpr ⟨hp,ht⟩)
      by_cases hm : A < p.1 ∧ p.1 ≤ B
      · have hk : ¬ (C < p.2 ∧ p.2 ≤ D) := by
          intro hk; exact hn (mem_product.mpr ⟨mem_Ioc.mpr hm,mem_Ioc.mpr hk⟩)
        simp [rectangleKernel,boxWeight,hk]
      · simp [rectangleKernel,boxWeight,hm]
    _ = ∑ p ∈ T, rectangleKernel N L A B C D e f α p.1 p.2 := by
      apply sum_subset inter_subset_right
      intro p hp hnot
      obtain ⟨hm,hk⟩ := mem_product.mp hp
      have hm0 : 0 < p.1 := by have := (mem_Ioc.mp hm).1; omega
      have hk0 : 0 < p.2 := by have := (mem_Ioc.mp hk).1; omega
      by_cases hprod : L < p.1 * p.2 ∧ p.1 * p.2 ≤ N
      · have hmN : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hk0).trans hprod.2
        have hkN : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hm0).trans hprod.2
        exact False.elim (hnot (mem_inter.mpr ⟨mem_product.mpr
          ⟨mem_Ioc.mpr ⟨hm0,hmN⟩,mem_Ioc.mpr ⟨hk0,hkN⟩⟩,hp⟩))
      · simp [rectangleKernel,hprod]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hm,hk⟩ := mem_product.mp hp
      have hm' := mem_Ioc.mp hm
      have hk' := mem_Ioc.mp hk
      simp only [rectangleKernel,boxWeight,if_pos hm',if_pos hk']
      split_ifs <;> simp

/-- A missing smooth factor is represented by the unit coefficient at one. -/
theorem smoothRectangle_one_factor (N L A B : ℕ) (e : Bool) (α : ℝ) :
    smoothRectangle N L A B 0 1 e false α =
      ∑ m ∈ Ioc A B, if m ∈ Ioc L N then
        smoothWeight e m * RealPhase.phase (α*(m : ℝ)) else 0 := by
  rw [smoothRectangle_eq_Ioc]
  simp [show Ioc (0:ℕ) 1 = {1} by decide, smoothWeight, mem_Ioc]

theorem smoothRectangle_zero_factors (N L : ℕ) (α : ℝ) :
    smoothRectangle N L 0 1 0 1 false false α =
      if 1 ∈ Ioc L N then RealPhase.phase α else 0 := by
  rw [smoothRectangle_one_factor]
  simp [show Ioc (0:ℕ) 1 = {1} by decide, smoothWeight]

theorem positive_Ico_eq_Ioc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Ico a b = Ioc (a-1) (b-1) := by
  ext m
  simp only [mem_Ico,mem_Ioc]
  omega

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothRectangleEnergy.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

theorem hyperbolicCaps_mono {N Z : ℝ} (hN : 0 ≤ N) (hNZ : N ≤ Z)
    {M K : ℕ} (hMK : M ≤ K) (α : ℝ) : hyperbolicCaps N M α ≤ hyperbolicCaps Z K α := by
  unfold hyperbolicCaps
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, RationalPhaseSpacing.truncatedInv (Z / m)
        (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m _
      apply RationalPhaseSpacing.truncatedInv_mono_cap
      exact div_le_div_of_nonneg_right hNZ (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hMK)
      (fun m _ _ => RationalPhaseSpacing.truncatedInv_nonneg
        (div_nonneg (hN.trans hNZ) (Nat.cast_nonneg _))
        (RationalPhaseSpacing.intDistance_nonneg _))

/-- Every shorter initial segment is estimated using the same master scale. -/
theorem norm_smoothRectangle_le_master (N Z L A B C D : ℕ) (e f : Bool) (α : ℝ)
    (hZ : 1 ≤ Z) (hNZ : N ≤ Z) :
    ‖smoothRectangle N L A B C D e f α‖ ≤
      8 * (1 + Real.log Z) ^ 2 * hyperbolicCaps Z (Nat.sqrt Z) α := by
  have hcapZ : 0 ≤ hyperbolicCaps Z (Nat.sqrt Z) α := hyperbolicCaps_nonneg (Nat.cast_nonneg _) _ _
  by_cases hN : N = 0
  · subst N
    simp only [smoothRectangle,Ioc_self,sum_empty,norm_zero]
    positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hlogN : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1)
    linarith
  have hlogZ : 0 ≤ 1 + Real.log Z := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Z by exact_mod_cast hZ)
    linarith
  have hlog : 1 + Real.log N ≤ 1 + Real.log Z := by
    have := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)
      (show (N : ℝ) ≤ Z by exact_mod_cast hNZ)
    linarith
  have hpow : 8 * (1 + Real.log N)^2 ≤ 8 * (1 + Real.log Z)^2 := by gcongr
  have hcaps := hyperbolicCaps_mono (Nat.cast_nonneg N)
    (by exact_mod_cast hNZ : (N : ℝ) ≤ Z) (Nat.sqrt_le_sqrt hNZ) α
  exact (norm_smoothRectangle_le_caps N L A B C D e f α hN1).trans
    (mul_le_mul hpow hcaps (hyperbolicCaps_nonneg (Nat.cast_nonneg _) _ _) (by positivity))

/-- The actual d2 rectangle on a scaled cell, including uniform shorter prefixes. -/
theorem smoothRectangle_scaled_cell_energy (N Z L A B C D : ℕ) (e f : Bool)
    (s P Q R : ℕ) (hs : 0 < s) (hZ : 1 ≤ Z) (hNZ : N ≤ Z)
    (hP : 0 < P) (hPR : P ≤ R) (hRZ : R ≤ Z) (hsP : s * P ≤ Q)
    (a : ℚ) {α H : ℝ} (hH : 0 < H) (hQq : Q < a.den)
    (hqR : a.den ≤ R) (hQR : 2 * (Q : ℝ) ≤ R) (hQH : 4 * (Q : ℝ) * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    let K := 640 * (1 + Real.log Z)^2 * (1 + Real.log (10 * (Z : ℝ)))
    let E := (Nat.sqrt Z : ℝ) + 5 * R + (Z : ℝ) / R
    (∫ t in α..α + 1/H, ‖smoothRectangle N L A B C D e f ((s : ℝ)*t)‖^2) ≤
      (s : ℝ)⁻¹ * (2 * K^2 * (E^2 * ((s : ℝ)/H) +
        Real.pi * Z * (((s : ℝ)/H) * (1 + Real.log R) + 3/(P : ℝ)))) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hRpos : 0 < R := hP.trans_le hPR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hRpos
  have huv : (s : ℝ)*α ≤ (s : ℝ)*(α+1/H) := by
    apply mul_le_mul_of_nonneg_left _ hsR.le
    have := one_div_pos.mpr hH
    linarith
  have hsep : ∀ θ ∈ Set.Icc ((s : ℝ)*α) ((s : ℝ)*(α+1/H)),
      ∀ b : ℚ, b.den ≤ P → 1/(4*(b.den : ℝ)*R) ≤ |θ-(b : ℝ)| := by
    intro θ hθ b hb
    have hcell : |θ-(s : ℝ)*α| ≤ (s : ℝ)/H := by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      have hu := hθ.2
      simp only [mul_add, mul_one_div] at hu
      linarith
    apply scaled_mesh_low_centres s Q hs a hR0 hH hQq
      (by exact_mod_cast hqR) hQR hQH happrox hcell b
    exact (Nat.mul_le_mul_left s hb).trans hsP
  have hh := smooth_cell_energy_of_separation (smoothRectangle N L A B C D e f)
    (continuous_smoothRectangle N L A B C D e f) huv Z (Nat.sqrt Z) P R
    (by positivity : 0 ≤ 8 * (1 + Real.log Z)^2)
    (by exact_mod_cast hZ) (by exact_mod_cast Nat.sqrt_le_self Z) hP hPR
    (by exact_mod_cast hRZ)
    (fun θ _ => norm_smoothRectangle_le_master N Z L A B C D e f θ hZ hNZ) hsep
  have hw : (s : ℝ)*(α+1/H)-(s : ℝ)*α = (s : ℝ)/H := by ring
  dsimp only at hh ⊢
  rw [hw] at hh
  rw [intervalIntegral.integral_comp_mul_left
    (fun θ => ‖smoothRectangle N L A B C D e f θ‖^2) (ne_of_gt hsR),smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hsR.le)
  convert hmul using 1 <;> ring

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothScalarBudget.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- The deliberately generous logarithmic margins leave room for every small
HB3 coefficient and every sharp-box summation. -/
theorem scaled_rectangle_scalar_budget {g H N Z s P R M : ℝ}
    (hg : 1000000 ≤ g) (hH : g^5000 ≤ H) (hNlo : H^2 ≤ N) (hNhi : N ≤ 12*H^2)
    (hZ : 0 ≤ Z) (hZN : Z ≤ N) (hs : 1 ≤ s) (hsg : s ≤ g^101)
    (hP : g^899 ≤ P) (hRlo : H/(2*g^2000) ≤ R) (hRhi : R ≤ H)
    (hM : 0 ≤ M) (hMhi : M ≤ 4*H)
    (hlZ0 : 0 ≤ 1+Real.log Z) (hlZ : 1+Real.log Z ≤ g)
    (hl10Z0 : 0 ≤ 1+Real.log (10*Z)) (hl10Z : 1+Real.log (10*Z) ≤ g)
    (hlR0 : 0 ≤ 1+Real.log R) (hlR : 1+Real.log R ≤ g) :
    let K := 640*(1+Real.log Z)^2*(1+Real.log (10*Z))
    let E := M+5*R+Z/R
    s⁻¹*(2*K^2*(E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P))) ≤ N/g^600 := by
  let K := 640*(1+Real.log Z)^2*(1+Real.log (10*Z))
  let E := M+5*R+Z/R
  have hg1 : 1 ≤ g := by linarith
  have hgp : 0 < g := by linarith
  have hHp : 0 < H := (pow_pos hgp 5000).trans_le hH
  have hNp : 0 < N := (sq_pos_of_pos hHp).trans_le hNlo
  have hsp : 0 < s := by linarith
  have hPp : 0 < P := (pow_pos hgp 899).trans_le hP
  have hRp : 0 < R := (div_pos hHp (by positivity : 0 < 2*g^2000)).trans_le hRlo
  have hg2000 : 1 ≤ g^2000 := one_le_pow₀ hg1
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hK : K ≤ 640*g^3 := by
    have hh : (1+Real.log Z)^2*(1+Real.log (10*Z)) ≤ g^2*g := by gcongr
    dsimp [K]
    nlinarith only [hh]
  have hZR : Z/R ≤ 24*H*g^2000 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*g^2000)).mp hRlo
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 12*H by positivity)
    apply (div_le_iff₀ hRp).mpr
    nlinarith only [hZN,hNhi,hh']
  have hE : E ≤ 33*H*g^2000 := by
    have hh := mul_le_mul_of_nonneg_left hg2000 hHp.le
    dsimp [E]
    nlinarith only [hMhi,hRhi,hZR,hh]
  have hHN : H*g^5000 ≤ N :=
    (by nlinarith only [mul_le_mul_of_nonneg_left hH hHp.le] : H*g^5000 ≤ H^2).trans hNlo
  have hmain : H*g^4101 ≤ N/g^899 := by
    apply (le_div_iff₀ (pow_pos hgp 899)).mpr
    convert hHN using 1 <;> ring
  have henergy : E^2*(s/H) ≤ 1089*N/g^899 := by
    have hh : E^2*s ≤ (33*H*g^2000)^2*g^101 :=
      mul_le_mul (pow_le_pow_left₀ hE0 hE 2) hsg (by linarith) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hh hHp.le
    have heq : (33*H*g^2000)^2*g^101/H = 1089*H*g^4101 := by field_simp; ring
    have hh' := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤1089)
    rw [heq] at hdiv
    simpa only [mul_div_assoc] using hdiv.trans (by nlinarith only [hh'])
  have hshort : (s/H)*(1+Real.log R) ≤ 1/g^899 := by
    have hp : g^1001 ≤ H := (pow_le_pow_right₀ hg1 (by norm_num : 1001≤5000)).trans hH
    have hh : (s/H)*(1+Real.log R) ≤ (g^101/H)*g :=
      mul_le_mul (div_le_div_of_nonneg_right hsg hHp.le) hlR hlR0 (by positivity)
    apply hh.trans
    rw [show (g^101/H)*g = g^102/H by ring]
    apply (div_le_div_iff₀ hHp (pow_pos hgp 899)).mpr
    convert hp using 1 <;> ring
  have htail : 3/P ≤ 3/g^899 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hgp 899) hP
  have harc : Real.pi*Z*((s/H)*(1+Real.log R)+3/P) ≤ 16*N/g^899 := by
    have hb : (s/H)*(1+Real.log R)+3/P ≤ 4/g^899 := by
      convert add_le_add hshort htail using 1 <;> ring
    have hπN : Real.pi*Z ≤ 4*N := by
      have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hZ
      nlinarith only [hh,hZN]
    have hh := mul_le_mul hπN hb (by positivity) (by positivity)
    convert hh using 1 <;> ring
  have hbracket : E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P) ≤ 1105*N/g^899 := by
    convert add_le_add henergy harc using 1 <;> ring
  have hKsq : 2*K^2 ≤ 819200*g^6 := by
    have hh := pow_le_pow_left₀ hK0 hK 2
    nlinarith only [hh]
  have hinvs : s⁻¹ ≤ 1 := by
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hs
  have hb0 : 0 ≤ E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P) := by positivity
  have hprod := mul_le_mul hKsq hbracket hb0 (by positivity)
  have hsmall : (905216000:ℝ) ≤ g^293 := by
    have hh : (905216000:ℝ) ≤ g^2 := by nlinarith [sq_nonneg (g-1000000)]
    exact hh.trans (pow_le_pow_right₀ hg1 (by norm_num : 2≤293))
  have hfinal : (819200*g^6)*(1105*N/g^899) ≤ N/g^600 := by
    rw [show (819200*g^6)*(1105*N/g^899) = (905216000*N*g^6)/g^899 by ring]
    apply (div_le_div_iff₀ (pow_pos hgp 899) (pow_pos hgp 600)).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N*g^606 by positivity)
    convert hh using 1 <;> ring
  calc
    _ ≤ 1*(2*K^2*(E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P))) :=
      mul_le_mul_of_nonneg_right hinvs (by positivity)
    _ ≤ (819200*g^6)*(1105*N/g^899) := by simpa only [one_mul] using hprod
    _ ≤ _ := hfinal

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothFiniteCombination.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Finite coefficient Cauchy, followed by the actual cell integral. -/
theorem finite_combination_energy {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) {u v B : ℝ}
    (huv : u ≤ v) (hB : 0 ≤ B)
    (hE : ∀ i ∈ S, (∫ t in u..v, ‖F i t‖^2) ≤ B) :
    (∫ t in u..v, ‖∑ i ∈ S, c i*F i t‖^2) ≤
      (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2) * B := by
  have hp (t : ℝ) : ‖∑ i ∈ S, c i*F i t‖^2 ≤
      (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2) := by
    have hn := norm_sum_le S (fun i => c i*F i t)
    have hs := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ => norm_nonneg _))).mpr hn
    have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖c i*F i t‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,norm_mul,mul_pow] at hc
    simp only [norm_mul] at hs
    exact hs.trans hc
  have hleft : Continuous (fun t => ‖∑ i ∈ S, c i*F i t‖^2) :=
    (continuous_finsetSum S (fun i hi => continuous_const.mul (hF i hi))).norm.pow 2
  have hright : Continuous (fun t => (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2)) :=
    continuous_const.mul (continuous_finsetSum S (fun i hi => continuous_const.mul ((hF i hi).norm.pow 2)))
  have hEach (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => ‖c i‖^2 * ‖F i t‖^2) volume u v :=
    (continuous_const.mul ((hF i hi).norm.pow 2)).intervalIntegrable u v
  calc
    _ ≤ ∫ t in u..v, (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2) :=
      intervalIntegral.integral_mono_on huv (hleft.intervalIntegrable u v)
        (hright.intervalIntegrable u v) (fun t _ => hp t)
    _ = (S.card : ℝ) * ∑ i ∈ S, ‖c i‖^2 * (∫ t in u..v, ‖F i t‖^2) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hEach]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖c i‖^2 * B := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

set_option maxRecDepth 100000 in
/-- The entire small-product coefficient sum still saves 360 logarithmic powers. -/
theorem small_product_combination_saving {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) {u v N g : ℝ}
    (huv : u ≤ v) (hN : 0 ≤ N) (hg : 1 ≤ g)
    (hcard : (S.card : ℝ) ≤ g^101) (hc : (∑ i ∈ S, ‖c i‖^2) ≤ g^139)
    (hE : ∀ i ∈ S, (∫ t in u..v, ‖F i t‖^2) ≤ N/g^600) :
    (∫ t in u..v, ‖∑ i ∈ S, c i*F i t‖^2) ≤ N/g^360 := by
  have hgp : 0 < g := by linarith
  have hNZ : 0 ≤ N/g^600 := by positivity
  have hh := finite_combination_energy S c F hF huv hNZ hE
  have hprod : (S.card : ℝ)*(∑ i ∈ S,‖c i‖^2) ≤ g^240 := by
    have h := mul_le_mul hcard hc (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    convert h using 1 <;> ring
  calc
    _ ≤ (S.card : ℝ)*(∑ i ∈ S,‖c i‖^2)*(N/g^600) := hh
    _ ≤ g^240*(N/g^600) := mul_le_mul_of_nonneg_right hprod hNZ
    _ = _ := by field_simp <;> ring

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothResidualWarm.lean -/
section

/-! Concrete residual API aliases. The underlying identities are the actual
sharp-box convolution identities checked in the finite HB development. -/
namespace GoldbachBeaumontResidualSmooth
export GoldbachBeaumontSharpBoxes (groupAF groupInterval slotAF slotInterval
  groupAF_support slotAF_support mem_groupInterval_pos complexCoeffs_mul
  complex_box_split residual_zero_sum residual_one_sum residual_two_sum
  slotLinear slotRectangle residual_one_phase residual_two_phase smooth_slot_value
  scaled_product_window scaled_phase)
end GoldbachBeaumontResidualSmooth
end

/- Source: SmoothRectangleSaving.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Per-small-product energy with the concrete logarithmic cutoffs used by the proof. -/
theorem rectangle_scaled_saving (C N L A B D F g H R s : ℕ) (e f : Bool)
    (hg : 1000000 ≤ g) (hN : 1 ≤ N) (hCN : C ≤ N)
    (hH : (g : ℝ)^5000 ≤ H) (hNlo : (H : ℝ)^2 ≤ N) (hNhi : (N : ℝ) ≤ 12*(H : ℝ)^2)
    (hRlo : (H : ℝ)/(2*(g : ℝ)^2000) ≤ R) (hRhi : (R : ℝ) ≤ H) (hRN : R ≤ N)
    (hQR : 2*(g : ℝ)^1000 ≤ R) (hQH : 4*(g : ℝ)^1000*R ≤ H)
    (hlog : 1+Real.log (64*(N : ℝ)) ≤ g)
    (hs : 0 < s) (hsg : s ≤ g^101) (a : ℚ)
    (hQq : g^1000 < a.den) (hqR : a.den ≤ R)
    {α : ℝ} (happrox : |α - (a : ℝ)| ≤ 1/((a.den : ℝ)*R)) :
    (∫ t in α..α+1/(H : ℝ), ‖smoothRectangle C L A B D F e f ((s : ℝ)*t)‖^2) ≤
      (N : ℝ)/(g : ℝ)^600 := by
  have hgR : (1000000 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : 1 ≤ g := (by decide : 1 ≤ 1000000).trans hg
  have hg0 : 0 < g := (by decide : 0 < 1000000).trans_le hg
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg0
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hRp : (0 : ℝ) < R := by exact_mod_cast a.pos.trans_le hqR
  have hPR : g^899 ≤ R :=
    ((Nat.pow_le_pow_right hg1 (by norm_num : 899≤1000)).trans hQq.le).trans hqR
  have hsP : s*g^899 ≤ g^1000 := by
    calc
      _ ≤ g^101*g^899 := Nat.mul_le_mul_right _ hsg
      _ = _ := by rw [← pow_add]
  have hlogcap (z : ℝ) (hz : 1≤z) (hzN : z≤64*(N : ℝ)) :
      0≤1+Real.log z ∧ 1+Real.log z≤g := by
    have h0 := Real.log_nonneg hz
    have hh := Real.log_le_log (by linarith : 0<z) hzN
    constructor <;> linarith
  have hnR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrnR : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hlogN := hlogcap N hnR (by linarith only [hnR])
  have hlog10N := hlogcap (10*(N : ℝ)) (by linarith only [hnR])
    (by linarith only [hnR])
  have hlogR := hlogcap R (by exact_mod_cast (show 1 ≤ R from a.pos.trans_le hqR))
    (by linarith only [hnR, hrnR])
  have hsqrt : (Nat.sqrt N : ℝ) ≤ 4*H := by
    have hh : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ 4*(H : ℝ))).mp
    nlinarith only [hh,hNhi,sq_nonneg (H : ℝ)]
  have hcell := smoothRectangle_scaled_cell_energy C N L A B D F e f s (g^899) (g^1000) R
    hs hN hCN (pow_pos hg0 _) hPR hRN hsP a hHp hQq hqR
    (by simpa only [Nat.cast_pow] using hQR) (by simpa only [Nat.cast_pow] using hQH) happrox
  have hbudget := scaled_rectangle_scalar_budget hgR hH hNlo hNhi (Nat.cast_nonneg N) le_rfl
    (show (1 : ℝ) ≤ s by exact_mod_cast (show 1 ≤ s from hs)) (show (s : ℝ) ≤ (g : ℝ)^101 by exact_mod_cast hsg)
    (show (g : ℝ)^899 ≤ (g^899 : ℕ) by norm_cast) hRlo hRhi (Nat.cast_nonneg (Nat.sqrt N)) hsqrt
    hlogN.1 hlogN.2 hlog10N.1 hlog10N.2 hlogR.1 hlogR.2
  exact hcell.trans hbudget

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothResidualNormalization.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337
open GoldbachBeaumontSharpBoxes GoldbachBeaumontSmooth

namespace GoldbachBeaumontResidualSmooth
noncomputable section

theorem E_eq_smooth_phase (x : ℝ) : GoldbachBeaumontBilinear.E x = RealPhase.phase x := by
  unfold GoldbachBeaumontBilinear.E RealPhase.phase
  congr 1
  ring

theorem slotInterval_eq {j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) :
    slotInterval b i = Ioc (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1) :=
  positive_Ico_eq_Ioc (pow_pos (by decide) _) (pow_pos (by decide) _)

theorem slotRectangle_eq_smooth {HC j : ℕ} (b : Choice j)
    (i k : {i // i ∈ slots j}) (hi : i.1 < j+1) (hk : k.1 < j+1)
    (L N : ℕ) (α : ℝ) :
    slotRectangle HC j b i k L N α =
      smoothRectangle N L (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
        (2^(b k.1 k.2)-1) (2^(b k.1 k.2+1)-1) (decide (i.1=0)) (decide (k.1=0)) α := by
  rw [smoothRectangle_eq_Ioc]
  unfold slotRectangle
  rw [slotInterval_eq b i,slotInterval_eq b k]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro r hr
  have hm' : m ∈ slotInterval b i := by rwa [slotInterval_eq]
  have hr' : r ∈ slotInterval b k := by rwa [slotInterval_eq]
  rw [smooth_slot_value b i hi hm',smooth_slot_value b k hk hr',E_eq_smooth_phase]
  simp only [mem_Ioc,smoothWeight,decide_eq_true_eq]

theorem slotLinear_eq_smooth {HC j : ℕ} (b : Choice j)
    (i : {i // i ∈ slots j}) (hi : i.1 < j+1) (L N : ℕ) (α : ℝ) :
    slotLinear HC j b i L N α =
      smoothRectangle N L (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
        0 1 (decide (i.1=0)) false α := by
  rw [smoothRectangle_one_factor]
  unfold slotLinear
  rw [slotInterval_eq b i]
  apply sum_congr rfl
  intro m hm
  have hm' : m ∈ slotInterval b i := by rwa [slotInterval_eq]
  rw [smooth_slot_value b i hi hm',E_eq_smooth_phase]
  simp only [smoothWeight,decide_eq_true_eq]

/-- Empty smooth remainder, padded by the unit coefficient at one twice. -/
theorem residual_zero_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hlarge : (slots j).attach \ t = ∅) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 0 1 0 1 false false ((s : ℝ)*α) := by
  rw [residual_zero_sum b t ht hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  have hdiv : 1 ≤ C/s ↔ s ≤ C := by
    constructor
    · intro h
      have hh := (Nat.le_div_iff_mul_le hs0).mp h
      simpa only [one_mul] using hh
    · intro h
      apply (Nat.le_div_iff_mul_le hs0).mpr
      simpa only [one_mul] using h
  rw [smoothRectangle_zero_factors,E_eq_smooth_phase]
  simp only [mem_Ioc,hs0,true_and,Nat.zero_lt_one,hdiv]
  split_ifs <;> simp [mul_comm α (s : ℝ)]

/-- Exact one-factor and two-factor normalizations use the same finite rectangle API. -/
theorem residual_one_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (i : {i // i ∈ slots j}) (hi : i.1 < j+1)
    (hlarge : (slots j).attach \ t = {i}) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
          0 1 (decide (i.1=0)) false ((s : ℝ)*α) := by
  rw [residual_one_phase b t ht i hlarge]
  apply sum_congr rfl
  intro s hs
  rw [slotLinear_eq_smooth b i hi,Nat.zero_div]

theorem residual_two_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (i k : {i // i ∈ slots j}) (hik : i ≠ k) (hi : i.1 < j+1) (hk : k.1 < j+1)
    (hlarge : (slots j).attach \ t = {i,k}) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
          (2^(b k.1 k.2)-1) (2^(b k.1 k.2+1)-1)
          (decide (i.1=0)) (decide (k.1=0)) ((s : ℝ)*α) := by
  rw [residual_two_phase b t ht i k hik hlarge]
  apply sum_congr rfl
  intro s hs
  rw [slotRectangle_eq_smooth b i k hi hk,Nat.zero_div]

end
end GoldbachBeaumontResidualSmooth
end

/- Source: SmoothResidualEnergy.lean -/
section

open Finset MeasureTheory
open GoldbachBeaumontSharpBoxes GoldbachBeaumontSmooth

namespace GoldbachBeaumontResidualSmooth
noncomputable section

/-- Zero, one and two remaining smooth slots all have one common exact form. -/
theorem residual_rectangle_shape {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hcard : ((slots j).attach \ t).card ≤ 2)
    (hsmooth : ∀ i ∈ (slots j).attach \ t, i.1 < j+1) (C : ℕ) :
    ∃ A B D F : ℕ, ∃ e f : Bool, ∀ θ : ℝ,
      (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (θ*(n : ℝ))) =
        ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
          smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ) := by
  classical
  let S := (slots j).attach \ t
  by_cases hzero : S = ∅
  · exact ⟨0,1,0,1,false,false,fun θ => residual_zero_rectangle b t ht hzero C θ⟩
  by_cases hone : S.card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hone
    have hs : i.1 < j+1 := hsmooth i (by change i∈S; rw [hi]; simp)
    exact ⟨2^(b i.1 i.2)-1,2^(b i.1 i.2+1)-1,0,1,decide (i.1=0),false,
      fun θ => residual_one_rectangle b t ht i hs hi C θ⟩
  · have htwo : S.card = 2 := by
      have hz : S.card ≠ 0 := fun h => hzero (card_eq_zero.mp h)
      change S.card ≤ 2 at hcard
      omega
    obtain ⟨i,k,hik,hikS⟩ := card_eq_two.mp htwo
    have hi : i.1 < j+1 := hsmooth i (by change i∈S; rw [hikS]; simp)
    have hk : k.1 < j+1 := hsmooth k (by change k∈S; rw [hikS]; simp)
    exact ⟨2^(b i.1 i.2)-1,2^(b i.1 i.2+1)-1,
      2^(b k.1 k.2)-1,2^(b k.1 k.2+1)-1,decide (i.1=0),decide (k.1=0),
      fun θ => residual_two_rectangle b t ht i k hik hi hk hikS C θ⟩

set_option maxRecDepth 100000 in
/-- The exact small-product interval has the required cardinality and divisor-moment budget. -/
theorem small_group_budget {HC j N g : ℕ} (hj : j<3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hU : upperNat b t ≤ g^101) (hUN : upperNat b t ≤ N)
    (hlog : 1+Real.log (64*(N : ℝ)) ≤ g) :
    ((groupInterval b t).card : ℝ) ≤ (g : ℝ)^101 ∧
      (∀ s ∈ groupInterval b t, 0<s ∧ s≤g^101) ∧
      (∑ s ∈ groupInterval b t, ‖groupedCoeff HC j b t s‖^2) ≤ (g : ℝ)^139 := by
  have hlow := lowerNat_pos b t
  have hup : 0<upperNat b t := hlow.trans_le (lowerNat_le_upperNat b t)
  have hcard : (groupInterval b t).card ≤ upperNat b t := by
    unfold groupInterval
    rw [row_endpoint,Nat.card_Ico]
    omega
  have hmem : ∀ s ∈ groupInterval b t, 0<s ∧ s≤upperNat b t := by
    intro s hs
    change s∈Ico (lowerNat b t) (lowerNat b t+rowLength b t) at hs
    rw [row_endpoint] at hs
    have hh := mem_Ico.mp hs
    omega
  have hsub : groupInterval b t ⊆ Icc 1 (upperNat b t) := by
    intro s hs
    have hh := hmem s hs
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  have hUreal : (upperNat b t : ℝ) ≤ (g : ℝ)^101 := by exact_mod_cast hU
  have henergy : (∑ s ∈ groupInterval b t, ‖groupedCoeff HC j b t s‖^2) ≤
      (upperNat b t : ℝ)*(1+Real.log (upperNat b t))^38 := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    simpa only [groupedCoeff] using subproduct_energy_log38 (H:=HC) hj b t ht (Nat.succ_le_of_lt hup)
  have hlogU0 : 0≤1+Real.log (upperNat b t : ℝ) := by
    have hh := Real.log_nonneg (show (1 : ℝ)≤upperNat b t by exact_mod_cast hup)
    linarith
  have hlogU : 1+Real.log (upperNat b t : ℝ) ≤ g := by
    have hpos : (0 : ℝ)<upperNat b t := by exact_mod_cast hup
    have hUNr : (upperNat b t : ℝ)≤N := by exact_mod_cast hUN
    have hh := Real.log_le_log hpos (show (upperNat b t : ℝ)≤64*(N : ℝ) by nlinarith)
    linarith
  refine ⟨by exact_mod_cast hcard.trans hU, fun s hs => ⟨(hmem s hs).1,(hmem s hs).2.trans hU⟩, ?_⟩
  have hh := mul_le_mul hUreal (pow_le_pow_left₀ hlogU0 hlogU 38)
    (pow_nonneg hlogU0 _) (by positivity)
  apply henergy.trans
  convert hh using 1 <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Actual unconditional residual HB3-box energy on a high-denominator cell.
The displayed polynomial is definitionally the project's `boxPrefix`. -/
theorem residual_box_cell {HC j C N g H R : ℕ} (hj : j<3) (hCN : C≤N)
    (b : Choice j) (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hU : upperNat b t ≤ g^101) (hUN : upperNat b t ≤ N)
    (hcard : ((slots j).attach \ t).card ≤ 2)
    (hsmooth : ∀ i ∈ (slots j).attach \ t, i.1<j+1)
    (hg : 1000000≤g) (hN : 1≤N)
    (hH : (g : ℝ)^5000 ≤ H) (hNlo : (H : ℝ)^2≤N) (hNhi : (N : ℝ)≤12*(H : ℝ)^2)
    (hRlo : (H : ℝ)/(2*(g : ℝ)^2000)≤R) (hRhi : (R : ℝ)≤H) (hRN : R≤N)
    (hQR : 2*(g : ℝ)^1000≤R) (hQH : 4*(g : ℝ)^1000*R≤H)
    (hlog : 1+Real.log (64*(N : ℝ))≤g)
    (a : ℚ) (hQq : g^1000<a.den) (hqR : a.den≤R) {α : ℝ}
    (happrox : |α-(a : ℝ)|≤1/((a.den : ℝ)*R)) :
    (∫ θ in α..α+1/(H : ℝ),
      ‖∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (θ*(n : ℝ))‖^2) ≤
      (N : ℝ)/(g : ℝ)^30 := by
  obtain ⟨A,B,D,F,e,f,hshape⟩ := residual_rectangle_shape (HC:=HC) b t ht hcard hsmooth C
  obtain ⟨hcardS,hmem,hcoeff⟩ := small_group_budget (HC:=HC) hj b t ht hU hUN hlog
  have hgp : (0 : ℝ)<g := by exact_mod_cast ((by decide : 0 < 1000000).trans_le hg)
  have hg1 : (1 : ℝ)≤g := by exact_mod_cast ((by decide : 1 ≤ 1000000).trans hg)
  have hHp : (0 : ℝ)<H := (pow_pos hgp 5000).trans_le hH
  have huv : α≤α+1/(H : ℝ) := le_add_of_nonneg_right (one_div_nonneg.mpr hHp.le)
  have hEach : ∀ s ∈ groupInterval b t,
      (∫ θ in α..α+1/(H : ℝ), ‖smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)‖^2) ≤
        (N : ℝ)/(g : ℝ)^600 := by
    intro s hs
    exact rectangle_scaled_saving (C/s) N 0 A B D F g H R s e f
      hg hN ((Nat.div_le_self C s).trans hCN) hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
      (hmem s hs).1 (hmem s hs).2 a hQq hqR happrox
  have hFcont (s : ℕ) : Continuous (fun θ => smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)) :=
    (continuous_smoothRectangle (C/s) 0 A B D F e f).comp (continuous_const.mul continuous_id)
  have hh := small_product_combination_saving (groupInterval b t) (groupedCoeff HC j b t)
    (fun s θ => smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)) (fun s _ => hFcont s)
    huv (Nat.cast_nonneg N) hg1 hcardS hcoeff hEach
  calc
    _ = ∫ θ in α..α+1/(H : ℝ), ‖∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)‖^2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [hshape θ]
    _ ≤ (N : ℝ)/(g : ℝ)^360 := hh
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hgp 30)
      (pow_le_pow_right₀ hg1 (by norm_num : 30≤360))

end
end GoldbachBeaumontResidualSmooth
end

/- Source: BeaumontHighScales.lean -/
section

/-! Elementary size conditions for grouping the Heath--Brown factors and
separating the rational approximations in the high-denominator branch. -/

open Filter
open scoped Topology

namespace BeaumontHighScales

open GoldbachBeaumontParameters BeaumontLowScales

theorem eventually_upper_power :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ)^(17/36 : ℝ) ≤ (upperFactor X : ℝ) := by
  simpa only [upperFactor, physicalWindow, Nat.div_div_eq_div_mul, Nat.mul_comm] using
    eventually_divided_window_power 100

theorem rational_separation_scale {X : ℕ} (hg : 2 ≤ logScale X) :
    4*denominatorCutoff X*approximationBound X ≤ window X := by
  have hpow : 4 ≤ logScale X^1000 := by
    calc
      _ ≤ logScale X^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ logScale X) (by norm_num : 2 ≤ 1000)
  have hsq : 4*logScale X^1000 ≤ logScale X^2000 := by
    rw [show 2000 = 1000*2 by norm_num, pow_mul]
    nlinarith
  have hdiv : logScale X^2000*approximationBound X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^2000)
  exact (Nat.mul_le_mul_right (approximationBound X) hsq).trans hdiv

/-- The exact eventual scalar conditions required by the balanced-factor
grouping and by the endpoint Dirichlet split. The third condition is expressed
using a floor, so it can be rewritten directly with `rangeCutoff`. -/
theorem eventually_grouping_geometry :
    ∀ᶠ X : ℕ in atTop,
      lowerFactor X^2 ≤ upperFactor X ∧
      64*scale X < upperFactor X^3 ∧
      2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upperFactor X ∧
      4*denominatorCutoff X*approximationBound X ≤ window X ∧
      2*denominatorCutoff X ≤ approximationBound X := by
  filter_upwards [eventually_upper_power, eventually_progression_power,
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) 202 (17/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 384 (by norm_num) 0 (5/12) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) 0 (5/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) 1000 (17/36) (by norm_num),
      logScale_tendsto.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with X hB hh hA hlarge hroot hQ hg hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX0 : 0 ≤ (X : ℝ) := hXp.le
  have hN : (scale X : ℝ) = 3*(X : ℝ) := by simp [scale]
  have hA' : lowerFactor X^2 ≤ upperFactor X := by
    have ha : (logScale X : ℝ)^202 ≤ (upperFactor X : ℝ) := by
      simpa only [one_mul] using hA.trans hB
    exact_mod_cast (by simpa only [lowerFactor, Nat.cast_pow, ← pow_mul] using ha :
      ((lowerFactor X^2 : ℕ) : ℝ) ≤ (upperFactor X : ℝ))
  have hB0 : 0 ≤ (upperFactor X : ℝ) := by positivity
  have hBcube := pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hB 3
  have hBcube' : (X : ℝ)^(17/12 : ℝ) ≤ (upperFactor X : ℝ)^3 := by
    simpa only [← Real.rpow_mul_natCast hX0, Nat.cast_ofNat, show (17/36 : ℝ)*3 = 17/12 by norm_num] using hBcube
  have hlarge' : 384 ≤ (X : ℝ)^(5/12 : ℝ) := by simpa using hlarge
  have hlargeX := mul_le_mul_of_nonneg_right hlarge' hX0
  have hprod : (X : ℝ)^(5/12 : ℝ)*(X : ℝ) = (X : ℝ)^(17/12 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXp]
    congr 1
    norm_num
  rw [hprod] at hlargeX
  have hcube : 64*scale X < upperFactor X^3 := by
    have h : 192*(X : ℝ) < (upperFactor X : ℝ)^3 := by
      linarith [hlargeX.trans hBcube']
    have hh : 64*(scale X:ℝ)<(upperFactor X:ℝ)^3 := by rw [hN]; nlinarith only [h]
    exact_mod_cast hh
  have hroot' : 6 ≤ (X : ℝ)^(5/36 : ℝ) := by simpa using hroot
  have hrootX := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hX0 (1/3 : ℝ))
  rw [← Real.rpow_add hXp] at hrootX
  norm_num only [show (5/36 : ℝ)+1/3 = 17/36 by norm_num] at hrootX
  have hcut : ((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      3*(X : ℝ)^(1/3 : ℝ) := by
    calc
      _ ≤ (scale X : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
      _ = (3 : ℝ)^(1/3 : ℝ)*(X : ℝ)^(1/3 : ℝ) := by rw [hN,Real.mul_rpow (by norm_num) hX0]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hX0 _)
  have hcut' : 2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upperFactor X := by
    have ht : 2*((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (upperFactor X : ℝ) := by
      linarith [hrootX.trans hB]
    exact_mod_cast ht
  have hQh : denominatorCutoff X ≤ progressionWindow X := by
    exact_mod_cast (by simpa only [one_mul,denominatorCutoff,Nat.cast_pow] using hQ.trans hh :
      (denominatorCutoff X : ℝ) ≤ (progressionWindow X : ℝ))
  have hqR : 2*denominatorCutoff X ≤ approximationBound X := by
    have hr : 24*progressionWindow X ≤ approximationBound X :=
      Nat.mul_div_le (approximationBound X) 24
    omega
  exact ⟨hA',hcube,hcut',rational_separation_scale hg,hqR⟩

set_option maxHeartbeats 100000 in
theorem eventually_auxiliary_geometry :
    ∀ᶠ X : ℕ in atTop,
      0 < physicalWindow X ∧
      (approximationBound X : ℝ)*(logScale X : ℝ)^100 ≤ (physicalWindow X : ℝ) ∧
      4*logScale X^12 ≤ window X ∧
      6*(physicalWindow X : ℝ)/(window X : ℝ) ≤ 1 := by
  filter_upwards [eventually_grouping_geometry,
      logScale_tendsto.eventually_ge_atTop 24] with X hgeom hg
  have hg1 : 1 ≤ logScale X := (by decide : 1 ≤ 24).trans hg
  have hgQ : logScale X ≤ denominatorCutoff X := by
    change logScale X ≤ logScale X^1000
    exact Nat.le_self_pow (n := 1000) (by decide : 1000 ≠ 0) (logScale X)
  have hRH : approximationBound X ≤ window X := Nat.div_le_self _ _
  have hQH : denominatorCutoff X ≤ window X :=
    (Nat.le_mul_of_pos_left (denominatorCutoff X) (by decide : 0 < 2)).trans
      (hgeom.2.2.2.2.trans hRH)
  have hH24 : 24 ≤ window X := hg.trans (hgQ.trans hQH)
  have hHp : 0 < (window X : ℝ) := by
    exact_mod_cast (by decide : 0 < 24).trans_le hH24
  have hphys : 0 < physicalWindow X := Nat.div_pos hH24 (by norm_num)
  have hpow : 24*logScale X^100 ≤ logScale X^2000 := by
    calc
      _ ≤ logScale X*logScale X^100 := Nat.mul_le_mul_right _ hg
      _ = logScale X^101 := (pow_succ' (logScale X) 100).symm
      _ ≤ _ := pow_le_pow_right₀ hg1 (by norm_num : 101 ≤ 2000)
  have hdiv : logScale X^2000*approximationBound X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^2000)
  have hprod : approximationBound X*logScale X^100 ≤ physicalWindow X := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2
    calc
      _ = (24*logScale X^100)*approximationBound X := by ac_rfl
      _ ≤ logScale X^2000*approximationBound X := Nat.mul_le_mul_right _ hpow
      _ ≤ window X := hdiv
  have h12 : 4*logScale X^12 ≤ window X := by
    calc
      _ ≤ logScale X*logScale X^12 := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 24).trans hg)
      _ = logScale X^13 := (pow_succ' (logScale X) 12).symm
      _ ≤ logScale X^1000 := pow_le_pow_right₀ hg1 (by norm_num : 13 ≤ 1000)
      _ ≤ window X := by simpa only [denominatorCutoff] using hQH
  have h24 : 24*(physicalWindow X : ℝ) ≤ (window X : ℝ) := by
    exact_mod_cast Nat.mul_div_le (window X) 24
  refine ⟨hphys, by exact_mod_cast hprod, h12, ?_⟩
  exact (div_le_iff₀ hHp).2 (by
    nlinarith only [h24, (Nat.cast_nonneg (physicalWindow X) : (0 : ℝ) ≤ (physicalWindow X : ℝ))])

end BeaumontHighScales

end

/- Source: BeaumontCompletionBase.lean -/
section

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachBeaumontCompletion
noncomputable section
open GoldbachBeaumontParameters GoldbachBeaumontHeathBrown
open GoldbachBeaumontSharpBoxes GoldbachBeaumontHigh BeaumontHighScales

def mobiusCutoff (X : ℕ) : ℕ := rangeCutoff (scale X:ℝ) 3

lemma mobiusCutoff_bounds {X : ℕ} (hX : 1 ≤ X) :
    0 < mobiusCutoff X ∧ mobiusCutoff X ≤ scale X ∧
      scale X < (mobiusCutoff X+1)^3 := by
  have hN : (1:ℝ) ≤ (scale X:ℝ) := by
    exact_mod_cast (show 1 ≤ scale X by dsimp [scale]; omega)
  have hr : 0 ≤ (scale X:ℝ)^(1/3:ℝ) := by positivity
  have hroot : 1 ≤ (scale X:ℝ)^(1/3:ℝ) := Real.one_le_rpow hN (by norm_num)
  have hcut1 : 1 ≤ mobiusCutoff X := by
    change 1 ≤ ⌊(scale X:ℝ)^(1/(3:ℝ))⌋₊
    exact (Nat.le_floor_iff hr).2 hroot
  have hcutle : (mobiusCutoff X:ℝ) ≤ (scale X:ℝ) := by
    apply (Nat.floor_le hr).trans
    exact Real.rpow_le_self_of_one_le hN (by norm_num)
  exact ⟨hcut1,by exact_mod_cast hcutle,
    lt_rangeCutoff_power (Nat.cast_nonneg _) (by decide : 0 < 3) le_rfl⟩

def reducedRational (a q : ℕ) (hq : 0 < q) (hc : a.Coprime q) : ℚ :=
  Rat.mk' (a:ℤ) q (Nat.ne_of_gt hq) (by simpa using hc)

lemma reducedRational_cast (a q : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
    ((reducedRational a q hq hc):ℝ)=(a:ℝ)/(q:ℝ) := by
  rw [Rat.cast_def]
  simp [reducedRational]

lemma log2_scale_count (X : ℕ) : ((Nat.log 2 (scale X)+1:ℕ):ℝ) ≤ 2*(logScale X:ℝ) := by
  have hm : Nat.log 2 (scale X) ≤ logScale X := Nat.log_mono_right (by dsimp [scale]; omega)
  have hp := logScale_pos X
  exact_mod_cast (by omega : Nat.log 2 (scale X)+1 ≤ 2*logScale X)

end
end GoldbachBeaumontCompletion

end

/- Source: BeaumontHighAssembly.lean -/
section

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachBeaumontCompletion
noncomputable section
open GoldbachBeaumontParameters GoldbachBeaumontHeathBrown
open GoldbachBeaumontSharpBoxes GoldbachBeaumontHigh BeaumontHighScales

end
end GoldbachBeaumontCompletion

end

/- Source: BeaumontResidualCompletion.lean -/
section

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachBeaumontCompletion
noncomputable section
open GoldbachBeaumontParameters GoldbachBeaumontSharpBoxes
open BeaumontHighScales

end
end GoldbachBeaumontCompletion

end

/- Source: BeaumontFinal.lean -/
section

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumontParameters GoldbachBeaumontMainArc GoldbachBeaumontFourier
open GoldbachBeaumontHigh GoldbachBeaumontCompletion BeaumontHighScales

namespace GoldbachBeaumontCompletion
noncomputable section

end
end GoldbachBeaumontCompletion

end

end
end

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Cuts.Task474580c269b155c270797611 at base revision f40eb701. -/

section

/-!
Adapted from `Conjectures.Goldbach.BeaumontOneSidedHoleCluster` (accepted module
L-goldbach-beaumont-one-sided-hole-cluster): the same cell-local minor-arc chain
with every polylog margin exponent scaled by a free parameter `m ≥ 1`.
-/

open Finset Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumontParameters GoldbachBeaumont GoldbachBeaumontMainArc
open GoldbachBeaumontFourier GoldbachBeaumontCompletion GoldbachBeaumontHigh
open GoldbachBeaumontSharpBoxes BeaumontHighScales GoldbachBeaumontFinish

namespace Conjectures.Cuts.Task474580c269b155c270797611_aux

/-! ### Parametric polylog margins (all polylog exponents scaled by `m ≥ 1`).
For `m = 1` these are literally the accepted module's `denominatorCutoff`,
`approximationBound`, `lowerFactor`, `upperFactor`. -/

def denCutM (m X : ℕ) : ℕ := logScale X ^ (1000 * m)
def appBoundM (m X : ℕ) : ℕ := window X / logScale X ^ (2000 * m)
def progWinM (m X : ℕ) : ℕ := appBoundM m X / 24
def lowFacM (m X : ℕ) : ℕ := logScale X ^ (101 * m)
def upFacM (m X : ℕ) : ℕ := physicalWindow X / logScale X ^ (100 * m)
def majCutM (m X : ℕ) : ℕ := logScale X ^ (18 * m)
noncomputable def pktRadM (m X : ℕ) : ℝ :=
  1 / (appBoundM m X : ℝ) + 1 / (window X : ℝ)

/-! ### Interfaces -/

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_typeII_cells`. -/
def typeIICellBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3,
    ∀ b ∈ activeChoices (scale X) (mobiusCutoff X) j (Finset.Ioc 0 C),
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∃ t ⊆ (slots j).attach,
      (lowFacM m X : ℝ) ≤ ∏ i ∈ t, upper j b i ∧
      (∏ i ∈ t, upper j b i) ≤ (upFacM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.residualCells`. -/
def residualCellBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3, ∀ b : Choice j,
    ∀ t ⊆ (slots j).attach,
    upperNat b t ≤ logScale X ^ (101 * m) →
    upperNat b t ≤ scale X →
    ((slots j).attach \ t).card ≤ 2 →
    (∀ i ∈ (slots j).attach \ t, i.1 < j + 1) →
    ∀ α : ℝ, ∀ a : ℚ,
    denCutM m X < a.den →
    a.den ≤ appBoundM m X →
    |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_all_box_cells`. -/
def boxBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3,
    ∀ b ∈ activeChoices (scale X) (mobiusCutoff X) j (Finset.Ioc 0 C),
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_high_band_cells`. -/
def highBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ L D : ℕ,
    L + D + 1 ≤ scale X →
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖BulkCircle.S L D θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (3 * m)

/-- Parametric form of `BeaumontLowScales.eventually_low_denominator_cell`. -/
def lowBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ L D q a j : ℕ,
    scale X ≤ 10 * L →
    L + D + 1 ≤ scale X →
    2 * majCutM m X ≤ D →
    0 < q → q ≤ denCutM m X → a ≤ q → a.Coprime q →
    |(j : ℝ) / (window X : ℝ) - (a : ℝ) / (q : ℝ)| ≤
      1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ.indicator
        (fun t => ‖BulkCircle.S L D t‖ ^ 2) t) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (3 * m)

/-- Parametric version of `BeaumontSmallModuli.energy_charge`: the same three
absorption conditions with the exponents scaled, giving the saving `N / L^K`
for an arbitrary `K`. -/
theorem energy_chargeK (A K : ℕ) (N H Q L D E : ℝ)
    (hN : 0 ≤ N) (hH : 0 < H) (hQ : 0 ≤ Q) (hL : 0 < L)
    (hsmall : 480*Q^3*H*L^(K+2) ≤ N)
    (hbulk : 96*D*Q^3*L^(K+1) ≤ L^A)
    (hdiagonal : 36*Q^2*L^(K+2) ≤ H^2)
    (hE : H^2/4*E ≤
      40*Q^3*H^3*L^2 + 8*D*Q^3*N*H^2*L/L^A + 3*Q^2*N*L^2) :
    E ≤ N/L^K := by
  rw [pow_add] at hsmall hbulk hdiagonal
  have hfirst : (12*L^K)*(40*Q^3*H^3*L^2) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hsmall (sq_nonneg H)
    convert hm using 1 <;> ring
  have hsecond : (12*L^K)*(8*D*Q^3*N*H^2*L/L^A) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hbulk (by positivity : 0 ≤ N*H^2)
    have he : (12*L^K)*(8*D*Q^3*N*H^2*L/L^A) =
        (96*D*Q^3*(L^K*L^1)*(N*H^2))/L^A := by ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < L^A)).2
    convert hm using 1 <;> ring
  have hthird : (12*L^K)*(3*Q^2*N*L^2) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hdiagonal hN
    convert hm using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 12*L^K)
  have hlast : (H^2/4*E)*(12*L^K) ≤ 3*(N*H^2) := by
    nlinarith only [hmul, hfirst, hsecond, hthird]
  apply (le_div_iff₀ (by positivity : 0 < L^K)).2
  apply le_of_mul_le_mul_left (a := 3*H^2) ?_ (by positivity : 0 < 3*H^2)
  nlinarith only [hlast]

/-- Parametric version of `BeaumontSmallModuliPolylog.totalError_small`. -/
theorem totalError_smallK (J A K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ, ∀ δ : ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      0 ≤ δ → 6*(h : ℝ)*δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480*(Q : ℝ)^3*(h : ℝ)*(Real.log (n : ℝ))^(K+2) ≤ (n : ℝ) →
      96*(C*3^A)*(Q : ℝ)^3*(Real.log (n : ℝ))^(K+1) ≤ (Real.log (n : ℝ))^A →
      36*(Q : ℝ)^2*(Real.log (n : ℝ))^(K+2) ≤ (h : ℝ)^2 →
      BeaumontSmallModuliPolylog.totalError n Q δ ≤ (n : ℝ)/(Real.log (n : ℝ))^K := by
  obtain ⟨C,hC,T,hT⟩ := BeaumontSmallModuliPolylog.totalError_bound J A
  refine ⟨C,hC,T,?_⟩
  intro n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
  let L := Real.log (n : ℝ)
  have hL : 16 ≤ L := hlog
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast hh
  have hn1 : ((n+1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  have hn2 : ((n+1+h : ℕ) : ℝ) ≤ 3*(n : ℝ) := by exact_mod_cast (by omega : n+1+h ≤ 3*n)
  have hlogplus : L+1 ≤ 2*L := by linarith
  have hlogfive0 : 0 ≤ Real.log (5*(n : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5*n))
  have hlogfive : Real.log (5*(n : ℝ))+1 ≤ 4*L := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have hf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    dsimp [L] at *
    linarith
  apply energy_chargeK A K (n : ℝ) (h : ℝ) (Q : ℝ) L (C*3^A)
    (BeaumontSmallModuliPolylog.totalError n Q δ) hn0.le hh0 (by positivity) hL0
    hsmall hbulk hdiag
  apply (hT n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw).trans
  calc
    _ ≤ (Q : ℝ)^2*((h : ℝ)*(2*L))*
          (4*(Q : ℝ)*(h : ℝ)^2*(4*L) +
            2*(2*(n : ℝ))*(C*(Q : ℝ)*(h : ℝ)*3^A/L^A) +
            (Q : ℝ)*2*(h : ℝ)^2*(2*L)) +
          (Q : ℝ)^2*(3*(n : ℝ))*L^2 := by
      gcongr
    _ = _ := by ring

/-- The packet radius of the parametric parameters is admissible. -/
theorem pktRadM_bounds (m X : ℕ) (hR : 4 ≤ appBoundM m X) :
    0 ≤ pktRadM m X ∧ pktRadM m X ≤ 1/2 ∧
      6*(progWinM m X : ℝ)*pktRadM m X ≤ 1 := by
  have hRH : appBoundM m X ≤ window X := Nat.div_le_self _ _
  have hRp : 0 < (appBoundM m X : ℝ) :=
    by exact_mod_cast (by omega : 0 < appBoundM m X)
  have hHp : 0 < (window X : ℝ) := by exact_mod_cast (by omega : 0 < window X)
  have hRHr : (appBoundM m X : ℝ) ≤ window X := by exact_mod_cast hRH
  have hR4 : (4 : ℝ) ≤ appBoundM m X := by exact_mod_cast hR
  have hrec : 1/(window X : ℝ) ≤ 1/(appBoundM m X : ℝ) :=
    one_div_le_one_div_of_le hRp hRHr
  have hδ : pktRadM m X ≤ 2/(appBoundM m X : ℝ) := by
    dsimp [pktRadM]
    calc
      1/(appBoundM m X : ℝ)+1/(window X : ℝ) ≤
          1/(appBoundM m X : ℝ)+1/(appBoundM m X : ℝ) := add_le_add le_rfl hrec
      _ = _ := by ring
  have hhR : 24*(progWinM m X : ℝ) ≤ (appBoundM m X : ℝ) := by
    exact_mod_cast Nat.mul_div_le (appBoundM m X) 24
  refine ⟨by unfold pktRadM; positivity, ?_, ?_⟩
  · exact hδ.trans ((div_le_iff₀ hRp).2 (by linarith))
  · calc
      _ ≤ 6*(progWinM m X : ℝ)*(2/(appBoundM m X : ℝ)) := by
        gcongr
      _ ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hRp).2 (by nlinarith)

/-- Parametric version of `BeaumontLowScales.eventually_prefix_error`. -/
theorem prefix_errorM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ n : ℕ, scale X ≤ 10*n → n ≤ scale X →
      BeaumontSmallModuliPolylog.totalError n (denCutM m X) (pktRadM m X) ≤
        (8:ℝ)^(4*m) * (scale X : ℝ) / (logScale X : ℝ)^(4*m) := by
  obtain ⟨C,hC,T,hT⟩ := totalError_smallK (2000*m) (12000*m) (4*m)
  have hgC : ∀ᶠ X : ℕ in Filter.atTop,
      8*(96*(C*3^(12000*m))) ≤ (logScale X : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto).eventually_ge_atTop _
  have hpowM : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ)^(17/36 : ℝ) ≤ (progWinM m X : ℝ) := by
    simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul] using
      BeaumontLowScales.eventually_divided_window_power (2000*m)
  filter_upwards [hpowM,
      logScale_tendsto.eventually_ge_atTop (max 1000000 T),
      eventually_ge_atTop (100 : ℕ), hgC,
      eventually_mul_logScale_power_le_rpow 3 (by norm_num) (2000*m) (1/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1600 (by norm_num) (3006*m) (1/2) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) (1003*m) (17/36) (by norm_num)]
    with X hpow hg hX hgC hAP hEP hDG
  intro n hnlo hnhi
  let g : ℝ := logScale X
  let h : ℝ := progWinM m X
  let L : ℝ := Real.log (n : ℝ)
  have hgN : 1000000 ≤ logScale X := (le_max_left _ _).trans hg
  have hgT : T ≤ logScale X := (le_max_right _ _).trans hg
  have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hgN
  have hg0 : 0 < g := by linarith only [hgR]
  have hg1 : 1 ≤ g := by linarith only [hgR]
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hn : 2 ≤ n := by dsimp [scale] at hnlo; omega
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnlor : 3*(X : ℝ) ≤ 10*(n : ℝ) := by exact_mod_cast hnlo
  have hnhir : (n : ℝ) ≤ 3*(X : ℝ) := by exact_mod_cast hnhi
  obtain ⟨hgL,hLg⟩ := BeaumontLowScales.prefix_log_bounds hX (by omega : 32 ≤ logScale X)
    hnlo hnhi
  change g ≤ 8*L at hgL
  change L ≤ g at hLg
  have hL : 16 ≤ L := by linarith only [hgR,hgL]
  have hL0 : 0 < L := by linarith only [hL]
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hpow1 : 1 ≤ (X : ℝ)^(17/36 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hh1 : 1 ≤ h := hpow1.trans hpow
  have hh0 : 0 < h := by linarith only [hh1]
  have hh : 0 < progWinM m X := by
    have he : (0 : ℝ) < progWinM m X := hh0
    exact_mod_cast he
  have hH10 : 10 ≤ window X := Nat.le_sqrt'.mpr (by norm_num; exact hX)
  have hHsq := Nat.sqrt_le' X
  have hHn : window X ≤ n := by
    dsimp [window] at hH10 hHsq ⊢
    dsimp [scale] at hnlo
    nlinarith only [hH10,hHsq,hnlo]
  have hprogW : progWinM m X ≤ window X :=
    (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hhn : progWinM m X ≤ n := hprogW.trans hHn
  have hQc : (denCutM m X : ℝ) = g^(1000*m) := by
    simp only [denCutM,Nat.cast_pow,g]
  have hQh : (denCutM m X : ℝ) ≤ h := by
    rw [hQc]
    have hmono := pow_le_pow_right₀ hg1 (by omega : 1000*m ≤ 1003*m)
    have hcap : g^(1003*m) ≤ (X : ℝ)^(17/36 : ℝ) := by
      change 6*g^(1003*m) ≤ _ at hDG
      linarith only [hDG,pow_nonneg hg0.le (1003*m)]
    exact hmono.trans (hcap.trans hpow)
  have hQhn : denCutM m X ≤ progWinM m X := by
    have he : (denCutM m X : ℝ) ≤ (progWinM m X : ℝ) := hQh
    exact_mod_cast he
  have hQn : denCutM m X ≤ n := hQhn.trans hhn
  have hgQ : logScale X ≤ denCutM m X := by
    dsimp [denCutM]
    exact Nat.le_self_pow (by omega : 1000*m ≠ 0) _
  have hTh : T ≤ 2*progWinM m X := by
    have := hgT.trans (hgQ.trans hQhn)
    omega
  have hroot := BeaumontLowScales.window_root_bounds (by omega : 1 ≤ X)
  have hhW : h ≤ (window X : ℝ) := by
    change (progWinM m X : ℝ) ≤ (window X : ℝ)
    exact_mod_cast hprogW
  have hhroot : h ≤ (X : ℝ)^(1/2 : ℝ) := hhW.trans hroot.1
  have hcubelow : (X : ℝ)^(1/3 : ℝ) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1/3 : ℝ) ≤ 17/36)).trans hpow
  have hcubeX : (X : ℝ) ≤ h^3 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hXp.le (1/3 : ℝ)) hcubelow 3
    have he : ((X : ℝ)^(1/3 : ℝ))^3 = (X : ℝ) := by
      simpa only [one_div,Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow hXp.le (by norm_num : (3 : ℕ) ≠ 0)
    rwa [he] at hp
  have hcube : (n : ℝ) ≤ (2*h)^3 := by
    nlinarith only [hnhir,hcubeX,pow_nonneg hh0.le 3]
  have hnpow : (n : ℝ)^(4/9 : ℝ) ≤ 3*(X : ℝ)^(4/9 : ℝ) := by
    calc
      _ ≤ (3*(X : ℝ))^(4/9 : ℝ) := Real.rpow_le_rpow hnp.le hnhir (by norm_num)
      _ = (3 : ℝ)^(4/9 : ℝ)*(X : ℝ)^(4/9 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hXp.le _)
  have hAP' := mul_le_mul_of_nonneg_right hAP (Real.rpow_nonneg hXp.le (4/9 : ℝ))
  rw [← Real.rpow_add hXp] at hAP'
  norm_num only [show (1/36 : ℝ)+4/9 = 17/36 by norm_num] at hAP'
  have hg2 : (g^(1000*m))^2 = g^(2000*m) := by
    rw [← pow_mul, show (1000*m)*2 = 2000*m by ring]
  have hg3 : (g^(1000*m))^3 = g^(3000*m) := by
    rw [← pow_mul, show (1000*m)*3 = 3000*m by ring]
  have hg2' : (g^(1003*m))^2 = g^(2006*m) := by
    rw [← pow_mul, show (1003*m)*2 = 2006*m by ring]
  have hpowL : L^(4*m+2) ≤ g^(4*m+2) := pow_le_pow_left₀ hL0.le hLg (4*m+2)
  have hscale : (denCutM m X : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ h := by
    rw [hQc]
    calc
      _ ≤ (g^(1000*m))^2*(3*(X : ℝ)^(4/9 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnpow (by positivity)
      _ = (3*g^(2000*m))*(X : ℝ)^(4/9 : ℝ) := by rw [hg2]; ring
      _ ≤ (X : ℝ)^(17/36 : ℝ) := hAP'
      _ ≤ h := hpow
  have hloghx := Real.log_le_log (Real.rpow_pos_of_pos hXp _) hcubelow
  rw [Real.log_rpow hXp] at hloghx
  have hglog := logScale_le_four_log (by omega : 4 ≤ X)
  change g ≤ _ at hglog
  have hghlog : g ≤ 12*Real.log h := by linarith only [hloghx,hglog]
  have hlogh : 12 ≤ Real.log h := by linarith only [hghlog,hgR]
  have hlog2h := Real.log_le_log hh0 (show h ≤ 2*h by linarith only [hh0])
  have hglog2sq : g ≤ (Real.log (2*h))^2 := by
    nlinarith only [hghlog,hlogh,hlog2h,sq_nonneg (Real.log (2*h)-12)]
  have hQlog : (denCutM m X : ℝ) ≤ (Real.log (2*h))^(2000*m) := by
    rw [hQc]
    have he := pow_le_pow_left₀ hg0.le hglog2sq (1000*m)
    have hkm : 2*(1000*m) = 2000*m := by ring
    simpa only [← pow_mul, hkm] using he
  have hR : 4 ≤ appBoundM m X := by
    have hd : 24*progWinM m X ≤ appBoundM m X := Nat.mul_div_le (appBoundM m X) 24
    omega
  obtain ⟨hδ,hδhalf,hw⟩ := pktRadM_bounds m X hR
  have hsmall : 480*(denCutM m X : ℝ)^3*h*L^(4*m+2) ≤ (n : ℝ) := by
    have hcap := mul_le_mul_of_nonneg_right hEP (Real.rpow_nonneg hXp.le (1/2 : ℝ))
    have hroot_sq : ((X : ℝ)^(1/2 : ℝ))^2 = (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sq_sqrt hXp.le
    have hcap' : 1600*g^(3006*m)*(X : ℝ)^(1/2 : ℝ) ≤ (X : ℝ) := by
      simpa only [g, ← pow_two, hroot_sq] using hcap
    have hexp : g^(3000*m)*g^(4*m+2) ≤ g^(3006*m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hg1 (by omega)
    have h1 : h*L^(4*m+2) ≤ ((X : ℝ)^(1/2 : ℝ))*g^(4*m+2) :=
      mul_le_mul hhroot hpowL (by positivity) (by positivity)
    calc
      _ = 480*(denCutM m X : ℝ)^3*(h*L^(4*m+2)) := by ring
      _ ≤ 480*(g^(1000*m))^3*(((X : ℝ)^(1/2 : ℝ))*g^(4*m+2)) := by
        rw [hQc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 480*(g^(3000*m)*g^(4*m+2))*((X : ℝ)^(1/2 : ℝ)) := by rw [hg3]; ring
      _ ≤ 480*g^(3006*m)*((X : ℝ)^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
          (Real.rpow_nonneg hXp.le _)
      _ ≤ (n : ℝ) := by nlinarith only [hcap',hnlor]
  have hbulk : 96*(C*3^(12000*m))*(denCutM m X : ℝ)^3*L^(4*m+1) ≤ L^(12000*m) := by
    have hgLsq : g ≤ L^2 := by nlinarith only [hgL,hL,sq_nonneg (L-8)]
    have hPcube : (denCutM m X : ℝ)^3 ≤ L^(6000*m) := by
      rw [hQc, hg3]
      have hp := pow_le_pow_left₀ hg0.le hgLsq (3000*m)
      have hkm : 2*(3000*m) = 6000*m := by ring
      simpa only [← pow_mul, hkm] using hp
    have hK : 96*(C*3^(12000*m)) ≤ L := by
      change 8*(96*(C*3^(12000*m))) ≤ g at hgC
      exact le_of_mul_le_mul_left (hgC.trans hgL) (by norm_num : (0 : ℝ) < 8)
    have h1 : 96*(C*3^(12000*m))*(denCutM m X : ℝ)^3 ≤ L*L^(6000*m) :=
      mul_le_mul hK hPcube (by positivity) hL0.le
    calc
      _ = (96*(C*3^(12000*m))*(denCutM m X : ℝ)^3)*L^(4*m+1) := by ring
      _ ≤ (L*L^(6000*m))*L^(4*m+1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L^(6000*m+1)*L^(4*m+1) := by rw [pow_add L (6000*m) 1, pow_one]; ring
      _ = L^((6000*m+1)+(4*m+1)) := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hdiag : 36*(denCutM m X : ℝ)^2*L^(4*m+2) ≤ h^2 := by
    have hbase : 6*g^(1003*m) ≤ h := hDG.trans hpow
    have hexp : g^(2000*m)*g^(4*m+2) ≤ g^(2006*m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hg1 (by omega)
    calc
      _ ≤ 36*(g^(1000*m))^2*g^(4*m+2) := by
        rw [hQc]
        exact mul_le_mul_of_nonneg_left hpowL (by positivity)
      _ = 36*(g^(2000*m)*g^(4*m+2)) := by rw [hg2]; ring
      _ ≤ 36*g^(2006*m) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = (6*g^(1003*m))^2 := by rw [← hg2']; ring
      _ ≤ h^2 := pow_le_pow_left₀ (by positivity) hbase 2
  have herr := hT n (denCutM m X) (progWinM m X) (pktRadM m X)
    hn hh hhn hQn hTh hcube hscale hQlog hδ hw hL hsmall hbulk hdiag
  apply herr.trans
  have hgpow := pow_le_pow_left₀ hg0.le hgL (4*m)
  have hgp : 0 < g^(4*m) := by positivity
  have hLp : 0 < L^(4*m) := by positivity
  apply (div_le_div_iff₀ hLp hgp).2
  have hNn : (n : ℝ) ≤ (scale X : ℝ) := by exact_mod_cast hnhi
  change (n : ℝ)*g^(4*m) ≤ (8:ℝ)^(4*m) * (scale X : ℝ)*L^(4*m)
  calc
    _ ≤ (n : ℝ)*(8*L)^(4*m) := mul_le_mul_of_nonneg_left hgpow hnp.le
    _ ≤ (scale X : ℝ)*(8*L)^(4*m) := mul_le_mul_of_nonneg_right hNn (by positivity)
    _ = _ := by rw [mul_pow]; ring
/-! ### Parametric geometry (adapted from `BeaumontHighScales`) -/

lemma eventually_upper_powerM (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(17/36 : ℝ) ≤ (upFacM m X : ℝ) := by
  simpa only [upFacM, physicalWindow, Nat.div_div_eq_div_mul, Nat.mul_comm] using
    BeaumontLowScales.eventually_divided_window_power (100*m)

lemma eventually_progression_powerM (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(17/36 : ℝ) ≤ (progWinM m X : ℝ) := by
  simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul, Nat.mul_comm] using
    BeaumontLowScales.eventually_divided_window_power (2000*m)

lemma rational_separation_scaleM {X m : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ logScale X) :
    4*denCutM m X*appBoundM m X ≤ window X := by
  dsimp only [denCutM, appBoundM]
  have hpow : 4 ≤ logScale X^(1000*m) := by
    calc
      _ ≤ logScale X^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ logScale X) (by omega : 2 ≤ 1000*m)
  have hsq : 4*logScale X^(1000*m) ≤ logScale X^(2000*m) := by
    have h2 : 4*logScale X^(1000*m) ≤ (logScale X^(1000*m))^2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ hpow
    have h3 : (logScale X^(1000*m))^2 = logScale X^(2000*m) := by
      rw [← pow_mul]; congr 1; omega
    rwa [h3] at h2
  have hdiv : logScale X^(2000*m)*(window X/logScale X^(2000*m)) ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^(2000*m))
  exact (Nat.mul_le_mul_right (window X/logScale X^(2000*m)) hsq).trans hdiv

lemma eventually_grouping_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      lowFacM m X ^ 2 ≤ upFacM m X ∧
      64*scale X < upFacM m X ^ 3 ∧
      2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upFacM m X ∧
      4*denCutM m X*appBoundM m X ≤ window X ∧
      2*denCutM m X ≤ appBoundM m X := by
  filter_upwards [eventually_upper_powerM m,
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) (202*m) (17/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 384 (by norm_num) 0 (5/12) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) 0 (5/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) (1000*m) (17/36) (by norm_num),
      eventually_progression_powerM m,
      logScale_tendsto.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with X hB hApow hlarge hroot hQ hprog hg hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX0 : 0 ≤ (X : ℝ) := hXp.le
  have hN : (scale X : ℝ) = 3*(X : ℝ) := by simp [scale]
  have hA' : lowFacM m X^2 ≤ upFacM m X := by
    have ha : (logScale X : ℝ)^(202*m) ≤ (upFacM m X : ℝ) := by
      simpa only [one_mul] using hApow.trans hB
    have hcast : ((lowFacM m X^2 : ℕ) : ℝ) = (logScale X : ℝ)^(202*m) := by
      simp only [lowFacM, Nat.cast_pow, ← pow_mul]
      rw [show (101*m)*2 = 202*m by omega]
    have h2 : ((lowFacM m X^2 : ℕ) : ℝ) ≤ (upFacM m X : ℝ) := by rw [hcast]; exact ha
    exact_mod_cast h2
  have hB0 : 0 ≤ (upFacM m X : ℝ) := by positivity
  have hBcube := pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hB 3
  have hBcube' : (X : ℝ)^(17/12 : ℝ) ≤ (upFacM m X : ℝ)^3 := by
    simpa only [← Real.rpow_mul_natCast hX0, Nat.cast_ofNat,
      show (17/36 : ℝ)*3 = 17/12 by norm_num] using hBcube
  have hlarge' : 384 ≤ (X : ℝ)^(5/12 : ℝ) := by simpa using hlarge
  have hlargeX := mul_le_mul_of_nonneg_right hlarge' hX0
  have hprod : (X : ℝ)^(5/12 : ℝ)*(X : ℝ) = (X : ℝ)^(17/12 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXp]
    congr 1
    norm_num
  rw [hprod] at hlargeX
  have hcube : 64*scale X < upFacM m X^3 := by
    have h : 192*(X : ℝ) < (upFacM m X : ℝ)^3 := by
      linarith [hlargeX.trans hBcube']
    have hh : 64*(scale X:ℝ)<(upFacM m X:ℝ)^3 := by rw [hN]; nlinarith only [h]
    exact_mod_cast hh
  have hroot' : 6 ≤ (X : ℝ)^(5/36 : ℝ) := by simpa using hroot
  have hrootX := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hX0 (1/3 : ℝ))
  rw [← Real.rpow_add hXp] at hrootX
  norm_num only [show (5/36 : ℝ)+1/3 = 17/36 by norm_num] at hrootX
  have hcut : ((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      3*(X : ℝ)^(1/3 : ℝ) := by
    calc
      _ ≤ (scale X : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
      _ = (3 : ℝ)^(1/3 : ℝ)*(X : ℝ)^(1/3 : ℝ) := by rw [hN,Real.mul_rpow (by norm_num) hX0]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hX0 _)
  have hcut' : 2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upFacM m X := by
    have ht : 2*((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (upFacM m X : ℝ) := by
      linarith [hrootX.trans hB]
    exact_mod_cast ht
  have hQh : denCutM m X ≤ progWinM m X := by
    exact_mod_cast (by simpa only [one_mul,denCutM,Nat.cast_pow] using hQ.trans hprog :
      (denCutM m X : ℝ) ≤ (progWinM m X : ℝ))
  have hqR : 2*denCutM m X ≤ appBoundM m X := by
    have hr : 24*(appBoundM m X/24) ≤ appBoundM m X :=
      Nat.mul_div_le (appBoundM m X) 24
    dsimp only [progWinM] at hQh
    omega
  exact ⟨hA',hcube,hcut',rational_separation_scaleM hm hg,hqR⟩

lemma eventually_aux_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      0 < physicalWindow X ∧
      (appBoundM m X : ℝ)*(logScale X : ℝ)^(100*m) ≤ (physicalWindow X : ℝ) ∧
      4*logScale X^(12*m) ≤ window X ∧
      6*(physicalWindow X : ℝ)/(window X : ℝ) ≤ 1 := by
  filter_upwards [eventually_grouping_geomM m hm,
      eventually_auxiliary_geometry,
      logScale_tendsto.eventually_ge_atTop 24] with X hgeom haux hg
  have hg1 : 1 ≤ logScale X := (by decide : 1 ≤ 24).trans hg
  have hR1 : 1 ≤ appBoundM m X := by
    have hQpos : 0 < denCutM m X := pow_pos (logScale_pos X) _
    have h2 : denCutM m X ≤ appBoundM m X :=
      (Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans hgeom.2.2.2.2
    omega
  have hQH : denCutM m X ≤ window X :=
    ((Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans
      hgeom.2.2.2.2).trans (Nat.div_le_self _ _)
  have hpow : 24*logScale X^(100*m) ≤ logScale X^(2000*m) := by
    calc
      _ ≤ logScale X*logScale X^(100*m) := Nat.mul_le_mul_right _ hg
      _ = logScale X^(100*m+1) := (pow_succ' (logScale X) (100*m)).symm
      _ ≤ _ := pow_le_pow_right₀ hg1 (by omega : 100*m+1 ≤ 2000*m)
  have hdiv : logScale X^(2000*m)*appBoundM m X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^(2000*m))
  have hprod : appBoundM m X*logScale X^(100*m) ≤ physicalWindow X := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2
    calc
      _ = (24*logScale X^(100*m))*appBoundM m X := by ac_rfl
      _ ≤ logScale X^(2000*m)*appBoundM m X := Nat.mul_le_mul_right _ hpow
      _ ≤ window X := hdiv
  have h12 : 4*logScale X^(12*m) ≤ window X := by
    calc
      _ ≤ logScale X*logScale X^(12*m) := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 24).trans hg)
      _ = logScale X^(12*m+1) := (pow_succ' (logScale X) (12*m)).symm
      _ ≤ logScale X^(1000*m) := pow_le_pow_right₀ hg1 (by omega : 12*m+1 ≤ 1000*m)
      _ ≤ window X := by simpa only [denCutM] using hQH
  refine ⟨haux.1, by exact_mod_cast hprod, h12, haux.2.2.2⟩

lemma eventually_residual_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      logScale X ^ (5000*m) ≤ window X ∧
      window X^2 ≤ scale X ∧ scale X ≤ 12*window X^2 ∧
      (window X : ℝ)/(2*(logScale X : ℝ)^(2000*m)) ≤ (appBoundM m X : ℝ) ∧
      appBoundM m X ≤ window X ∧
      1+Real.log (64*(scale X : ℝ)) ≤ (logScale X : ℝ) := by
  filter_upwards [eventually_grouping_geomM m hm, eventually_logScale_power_le (10000*m),
      logScale_tendsto.eventually_ge_atTop 32, eventually_ge_atTop (1 : ℕ)]
    with X hgeom hpower hg hX
  have hgpos : 0 < logScale X := logScale_pos X
  have hgposr : (0 : ℝ) < logScale X := by exact_mod_cast hgpos
  have hH : logScale X^(5000*m) ≤ window X := by
    change logScale X^(5000*m) ≤ Nat.sqrt X
    apply Nat.le_sqrt'.2
    rw [← pow_mul, show (5000*m)*2 = 10000*m by omega]
    exact hpower
  have hH1 : 1 ≤ window X := Nat.le_sqrt'.2 (by simpa using hX)
  have hsq : window X^2 ≤ X := Nat.sqrt_le' X
  have hsuc : X < (window X+1)^2 := Nat.lt_succ_sqrt' X
  have hNlo : window X^2 ≤ scale X :=
    hsq.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hNhi : scale X ≤ 12*window X^2 := by
    have hww : window X ≤ window X^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    change 3*X ≤ 12*window X^2
    nlinarith only [hsuc,hH1,hww]
  have hR1 : 1 ≤ appBoundM m X := by
    have hQpos : 0 < denCutM m X := pow_pos hgpos _
    have h2 : denCutM m X ≤ appBoundM m X :=
      (Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans hgeom.2.2.2.2
    omega
  have hf : (window X : ℝ) < (logScale X : ℝ)^(2000*m)*
      ((appBoundM m X : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (window X)
      (show 0 < logScale X^(2000*m) from pow_pos hgpos (2000*m))
  have hR1r : (1 : ℝ) ≤ appBoundM m X := by exact_mod_cast hR1
  have hden : 0 < (logScale X : ℝ)^(2000*m) := pow_pos hgposr _
  have hRlo : (window X : ℝ)/(2*(logScale X : ℝ)^(2000*m)) ≤ (appBoundM m X : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).2
    have hmul := mul_le_mul_of_nonneg_left
      (show (appBoundM m X : ℝ)+1 ≤ 2*(appBoundM m X : ℝ) by linarith only [hR1r]) hden.le
    calc
      (window X : ℝ) ≤ (logScale X : ℝ)^(2000*m)*(2*(appBoundM m X : ℝ)) := hf.le.trans hmul
      _ = (appBoundM m X : ℝ)*(2*(logScale X : ℝ)^(2000*m)) := by ac_rfl
  exact ⟨hH,hNlo,hNhi,hRlo,Nat.div_le_self _ _, natural_log_margin hX hg⟩

/-! ### The four interfaces -/

theorem typeII_cells (m : ℕ) (hm : 1 ≤ m) : typeIICellBound m := by
  unfold typeIICellBound
  filter_upwards [eventually_aux_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 128, eventually_ge_atTop (1:ℕ)] with X haux hg hX
  intro C hCN j hj b hb α a q hqlo hqhi hc ha ht
  obtain ⟨t,ht,hlo,hhi⟩ := ht
  have hq : 0 < q := (pow_pos (logScale_pos X) (1000*m)).trans hqlo
  have hRp : 0 < (appBoundM m X : ℝ) := by exact_mod_cast hq.trans_le hqhi
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hgL : (128:ℝ) ≤ logScale X := by exact_mod_cast hg
  have hgL1 : (1:ℝ) ≤ logScale X := by linarith
  have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
  have hgR : (128:ℝ) ≤ (logScale X : ℝ)^m := hgL.trans hgmL
  have happ : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply ha.trans
    apply one_div_le_one_div_of_le (by positivity)
    have hh : (q:ℝ) ≤ appBoundM m X := by exact_mod_cast hqhi
    nlinarith only [hh,hqr]
  have hwidth : 6*(physicalWindow X:ℝ)*(1/(window X:ℝ)) ≤ 1 := by
    simpa only [mul_one_div] using haux.2.2.2
  have hlo' : ((logScale X:ℝ)^m)^101 ≤ ∏ i ∈ t, upper j b i := by
    have h1 : ((logScale X:ℝ)^m)^101 = (logScale X:ℝ)^(101*m) := by
      rw [← pow_mul, Nat.mul_comm m 101]
    rw [h1]
    simpa only [lowFacM, Nat.cast_pow] using hlo
  have hbound : (upFacM m X : ℝ)*(logScale X : ℝ)^(100*m) ≤ (physicalWindow X : ℝ) := by
    have hh : upFacM m X*logScale X^(100*m) ≤ physicalWindow X :=
      Nat.div_mul_le_self (physicalWindow X) (logScale X^(100*m))
    exact_mod_cast hh
  have hhi' : (∏ i ∈ t,upper j b i)*((logScale X:ℝ)^m)^100 ≤ (physicalWindow X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hhi (by positivity)).trans hbound
  have hqlo' : ((logScale X:ℝ)^m)^100 ≤ (q:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    have h2 : (logScale X:ℝ)^(100*m) ≤ (logScale X:ℝ)^(1000*m) :=
      pow_le_pow_right₀ hgL1 (by omega : 100*m ≤ 1000*m)
    have h3 : (logScale X:ℝ)^(1000*m) ≤ (q:ℝ) := by
      have h4 : logScale X^(1000*m) ≤ q := hqlo.le
      exact_mod_cast h4
    exact h2.trans h3
  have hqhi' : (q:ℝ)*((logScale X:ℝ)^m)^100 ≤ (physicalWindow X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    have h2 : (q:ℝ) ≤ appBoundM m X := by exact_mod_cast hqhi
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans haux.2.1
  have hlogq : 1+Real.log (2*(q:ℝ)) ≤ (logScale X:ℝ)^m := by
    have hqH : q ≤ window X := hqhi.trans (Nat.div_le_self _ _)
    have hqN : q ≤ scale X := hqH.trans
      ((Nat.sqrt_le_self X).trans (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))
    have hqr' : (q:ℝ) ≤ (scale X:ℝ) := by exact_mod_cast hqN
    have hn := natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)
    have hN0 : (0:ℝ) ≤ scale X := Nat.cast_nonneg _
    have hl := Real.log_le_log (show 0 < 2*(q:ℝ) by positivity)
      (show 2*(q:ℝ) ≤ 64*(scale X:ℝ) by linarith [hqr'])
    linarith only [hn,hl,hgmL]
  have hlogN : 1+Real.log (64*(scale X:ℝ)) ≤ (logScale X:ℝ)^m :=
    (natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)).trans hgmL
  have hlo' : ((logScale X:ℝ)^m)^101 ≤ ∏ i ∈ t, upper j b i := by
    have h1 : ((logScale X:ℝ)^m)^101 = (logScale X:ℝ)^(101*m) := by
      rw [← pow_mul, Nat.mul_comm m 101]
    have h2 : (lowFacM m X : ℝ) = (logScale X : ℝ)^(101*m) := by
      simp only [lowFacM, Nat.cast_pow]
    rw [h1]
    rw [h2] at hlo
    exact hlo
  have hres := typeII_box_cell hj b hb hCN t ht α (1/(window X:ℝ)) ((logScale X:ℝ)^m)
    hgR haux.1 hq (by positivity) hwidth (a:ℤ) hc.isCoprime
    (by simpa using happ) hlo' hhi' hqlo' hqhi' hlogq hlogN
  have h30 : ((logScale X:ℝ)^m)^30 = (logScale X:ℝ)^(30*m) := by
    rw [← pow_mul, Nat.mul_comm m 30]
  simpa only [h30] using hres

theorem residual_cells (m : ℕ) (hm : 1 ≤ m) : residualCellBound m := by
  unfold residualCellBound
  filter_upwards [eventually_grouping_geomM m hm, eventually_residual_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 1000000, eventually_ge_atTop (1:ℕ)]
    with X hgeom hrgeom hg hX
  intro C hCN j hj b t ht hU hUN hcard hsmooth α a hQq hqR happ
  have hN : 1 ≤ scale X := hX.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hRN : appBoundM m X ≤ scale X := hrgeom.2.2.2.2.1.trans
    ((Nat.sqrt_le_self X).trans (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))
  set g : ℕ := logScale X ^ m with hgdef
  have hg' : 1000000 ≤ g := by
    rw [hgdef]
    exact hg.trans (Nat.le_self_pow (by omega : m ≠ 0) (logScale X))
  have gpow : ∀ k : ℕ, ((g : ℝ))^k = (logScale X : ℝ)^(k*m) := by
    intro k
    rw [hgdef, Nat.cast_pow, ← pow_mul, Nat.mul_comm m k]
  have hH : (g:ℝ)^5000 ≤ (window X:ℝ) := by
    rw [gpow 5000]; exact_mod_cast hrgeom.1
  have hNlo : ((window X:ℝ))^2 ≤ (scale X:ℝ) := by exact_mod_cast hrgeom.2.1
  have hNhi : ((scale X:ℝ)) ≤ 12*((window X:ℝ))^2 := by exact_mod_cast hrgeom.2.2.1
  have hRlo : (window X:ℝ)/(2*(g:ℝ)^2000) ≤ (appBoundM m X:ℝ) := by
    rw [gpow 2000]; exact hrgeom.2.2.2.1
  have hRhi : (appBoundM m X:ℝ) ≤ (window X:ℝ) := by
    exact_mod_cast hrgeom.2.2.2.2.1
  have hQR : 2*(g:ℝ)^1000 ≤ (appBoundM m X:ℝ) := by
    rw [gpow 1000]; exact_mod_cast hgeom.2.2.2.2
  have hQH : 4*(g:ℝ)^1000*(appBoundM m X:ℝ) ≤ (window X:ℝ) := by
    rw [gpow 1000]; exact_mod_cast hgeom.2.2.2.1
  have hlog : 1+Real.log (64*(scale X:ℝ)) ≤ (g:ℝ) := by
    have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
      exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
    rw [hgdef, Nat.cast_pow]
    exact hrgeom.2.2.2.2.2.trans hgmL
  have hU' : upperNat b t ≤ g^101 := by
    have h1 : g^101 = logScale X^(101*m) := by rw [hgdef, ← pow_mul, Nat.mul_comm m 101]
    rw [h1]; exact hU
  have hQq' : g^1000 < a.den := by
    have h1 : g^1000 = logScale X^(1000*m) := by rw [hgdef, ← pow_mul, Nat.mul_comm m 1000]
    rw [h1]; exact hQq
  have he := GoldbachBeaumontResidualSmooth.residual_box_cell
    (HC:=mobiusCutoff X) (N:=scale X) (g:=g) (H:=window X) (R:=appBoundM m X)
    hj hCN b t ht hU' hUN hcard hsmooth hg' hN hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
    a hQq' hqR happ
  have h30 : ((g : ℝ))^30 = (logScale X : ℝ)^(30*m) := gpow 30
  simpa only [boxPrefix, coefficientPolynomial, h30] using he

theorem all_box_cells (m : ℕ) (hm : 1 ≤ m)
    (htype : typeIICellBound m) (hres : residualCellBound m) : boxBound m := by
  unfold boxBound
  unfold typeIICellBound at htype
  unfold residualCellBound at hres
  filter_upwards [hres, htype, eventually_grouping_geomM m hm,
    eventually_residual_geomM m hm, eventually_ge_atTop (1:ℕ)]
    with X hres htype hgeom hrgeom hX
  intro C hCN j hj b hb α a q hqlo hqhi hc happ
  have hcut := mobiusCutoff_bounds hX
  obtain ⟨n,hn,hnz⟩ := (mem_filter.mp hb).2
  have hnN := (mem_Ioc.mp hn).2.trans hCN
  have hA : (1:ℝ) ≤ lowFacM m X := by
    exact_mod_cast one_le_pow₀ (logScale_pos X) (n:=101*m)
  have hAB : (lowFacM m X:ℝ)^2 ≤ upFacM m X := by exact_mod_cast hgeom.1
  have hN : (n:ℝ) ≤ scale X := by exact_mod_cast hnN
  have hB : 64*(scale X:ℝ) < (upFacM m X:ℝ)^3 := by exact_mod_cast hgeom.2.1
  rcases box_grouping hj b hnz hA hAB hN hB with hbalanced | hrest
  · exact htype C hCN j hj b hb α a q hqlo hqhi hc happ hbalanced
  let S := (slots j).attach
  let t := S.filter (fun i => upper j b i < (lowFacM m X:ℝ))
  have ht : t ⊆ S := filter_subset _ _
  have hts : upperNat b t ≤ logScale X^(101*m) := by
    have hh : (upperNat b t:ℝ) < (lowFacM m X:ℝ) := by
      simpa only [cast_upperNat] using hrest.1
    exact_mod_cast hh.le
  have hg1 : 1 ≤ logScale X := logScale_pos X
  have htN : upperNat b t ≤ scale X := hts.trans
    ((pow_le_pow_right₀ hg1 (by omega : 101*m ≤ 5000*m)).trans
      (hrgeom.1.trans ((Nat.sqrt_le_self X).trans
        (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))))
  have hcomp (i : {i // i ∈ slots j}) (hi : i ∈ S \ t) :
      (upFacM m X:ℝ) < upper j b i := by
    have hh := mem_sdiff.mp hi
    rcases hrest.2.2 i hh.1 with hs | hb'
    · exact False.elim (hh.2 (mem_filter.mpr ⟨hh.1,hs⟩))
    · exact hb'
  have hcompcard : (S \ t).card ≤ 2 := by
    apply (card_le_card (show S \ t ⊆ S.filter (fun i => (upFacM m X:ℝ) < upper j b i) from
      fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hcomp i hi⟩)).trans hrest.2.1
  have hlarge : ∀ i ∈ S \ t, i.1 < j+1 := by
    intro i hi
    apply large_box_factor_is_smooth (mem_filter.mp hb).1 (Nat.ne_of_gt hcut.1)
      (B:=(upFacM m X:ℝ)) _ (hcomp i hi)
    have hh : 2*mobiusCutoff X ≤ upFacM m X := hgeom.2.2.1
    exact_mod_cast hh
  have hq : 0 < q := (pow_pos (logScale_pos X) (1000*m)).trans hqlo
  let r := reducedRational a q hq hc
  have hrden : r.den=q := rfl
  have hrcast : (r:ℝ)=(a:ℝ)/q := reducedRational_cast a q hq hc
  exact hres C hCN j hj b t ht hts htN hcompcard hlarge α r
    (by simpa only [hrden] using hqlo) (by simpa only [hrden] using hqhi)
    (by simpa only [hrden,hrcast] using happ)

theorem high_cells (m : ℕ) (hm : 1 ≤ m) (hbox : boxBound m) : highBound m := by
  unfold highBound
  unfold boxBound at hbox
  filter_upwards [hbox, eventually_aux_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 128, eventually_ge_atTop (1:ℕ)]
    with X hboxes haux hg hX
  intro L D hupper α a q hqlo hqhi hc happ
  have hcut := mobiusCutoff_bounds hX
  have hHp : 0 < window X := haux.1.trans_le (Nat.div_le_self _ _)
  have hHpR : 0 < (window X:ℝ) := by exact_mod_cast hHp
  have hgL : (128:ℝ) ≤ logScale X := by exact_mod_cast hg
  have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
  have hgR : (16:ℝ) ≤ (logScale X:ℝ)^m := (by linarith : (16:ℝ) ≤ logScale X).trans hgmL
  have hN : 1 ≤ scale X := hX.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hNpos : 0 < (scale X:ℝ) := by exact_mod_cast hN
  have hlog : Real.log (scale X:ℝ) ≤ (logScale X:ℝ)^m := by
    have hn := natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)
    have hh := Real.log_le_log hNpos (show (scale X:ℝ) ≤ 64*(scale X:ℝ) by linarith [hNpos])
    linarith only [hn,hh,hgmL]
  have hlarge : 4*((logScale X:ℝ)^m)^12 ≤ (window X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^12 = (logScale X:ℝ)^(12*m) := by
      rw [← pow_mul, Nat.mul_comm m 12]
    rw [h1]
    exact_mod_cast haux.2.2.1
  have h30 : ((logScale X:ℝ)^m)^30 = (logScale X:ℝ)^(30*m) := by
    rw [← pow_mul, Nat.mul_comm m 30]
  have hlog2 : ((Nat.log 2 (scale X)+1:ℕ):ℝ) ≤ 2*((logScale X:ℝ)^m) :=
    (log2_scale_count X).trans (by linarith [hgmL])
  have hres : (∫ t in α..(α+1/(window X:ℝ)), ‖BulkCircle.S L D t‖^2) ≤
      (scale X:ℝ)/((logScale X:ℝ)^m)^3 :=
    band_cell_of_mangoldt (scale X) L D (window X) α ((logScale X:ℝ)^m)
      hN hupper hHp hgR hlog hlarge (by
        intro C hCN
        have he := mangoldt_prefix_energy (scale X) (mobiusCutoff X) C hCN hcut.2.1 hcut.2.2
          ((logScale X:ℝ)^m) α (α+1/(window X:ℝ)) hgR (by linarith [one_div_pos.mpr hHpR])
          hlog2 (fun j hj b hb =>
            by simpa only [h30] using hboxes C hCN j hj b hb α a q hqlo hqhi hc happ)
        simpa only [mangoldtPrefix_eq_prefixPoly] using he)
  have h3 : ((logScale X:ℝ)^m)^3 = (logScale X:ℝ)^(3*m) := by
    rw [← pow_mul, Nat.mul_comm m 3]
  simpa only [h3] using hres

/-! ### Parametric geometry -/

theorem geometryM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * denCutM m X ≤ appBoundM m X ∧
      4 * denCutM m X * appBoundM m X ≤ window X ∧
      0 < physicalWindow X ∧
      4 * majCutM m X ≤ centralWidth X ∧
      (X : ℝ) ^ (17 / 36 : ℝ) ≤ (progWinM m X : ℝ) ∧
      4 ≤ appBoundM m X ∧
      (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) ^ m := by
  have hprog : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) ^ (17 / 36 : ℝ) ≤ (progWinM m X : ℝ) := by
    simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul] using
      BeaumontLowScales.eventually_divided_window_power (2000 * m)
  have hcut : ∀ᶠ X : ℕ in Filter.atTop, 4 * majCutM m X ≤ centralWidth X := by
    filter_upwards [GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
        384 (by norm_num) (18 * m) 1 (by norm_num)] with X hX
    norm_num only [Real.rpow_one] at hX
    have hXN : 384 * logScale X ^ (18 * m) ≤ X := by exact_mod_cast hX
    change 4 * majCutM m X ≤ 3 * X / 32
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    calc
      4 * majCutM m X * 32 = 128 * logScale X ^ (18 * m) := by dsimp [majCutM]; ring
      _ ≤ 384 * logScale X ^ (18 * m) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ X := hXN
      _ ≤ 3 * X := by omega
  filter_upwards [GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 1000000,
      GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
        1 (by norm_num) (1000 * m) (17 / 36) (by norm_num),
      hprog, hcut, Filter.eventually_ge_atTop (1000000 : ℕ),
      (GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop
        (8 ^ (4 * m + 1) + 8))] with X hg hQ hP hC hX hg8
  have hg1 : 1 ≤ logScale X := by omega
  have hQ' : (denCutM m X : ℝ) ≤ (X : ℝ) ^ (17 / 36 : ℝ) := by
    simpa only [denCutM, Nat.cast_pow, one_mul] using hQ
  have hQh : (denCutM m X : ℝ) ≤ (progWinM m X : ℝ) := hQ'.trans hP
  have hQhn : denCutM m X ≤ progWinM m X := by exact_mod_cast hQh
  have hqr : 2 * denCutM m X ≤ appBoundM m X := by
    have hr : 24 * progWinM m X ≤ appBoundM m X := Nat.mul_div_le (appBoundM m X) 24
    omega
  have hpow' : 4 ≤ logScale X ^ (1000 * m) := by
    calc 4 ≤ logScale X ^ 2 := by nlinarith
      _ ≤ logScale X ^ (1000 * m) := pow_le_pow_right₀ hg1 (by omega)
  have hpow : 4 ≤ denCutM m X := hpow'
  have hsq : 4 * denCutM m X ≤ logScale X ^ (2000 * m) := by
    dsimp [denCutM]
    have h2 : 4 * logScale X ^ (1000 * m) ≤ (logScale X ^ (1000 * m)) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hpow'
    have h3 : (logScale X ^ (1000 * m)) ^ 2 = logScale X ^ (2000 * m) := by
      rw [← pow_mul]; congr 1; omega
    rwa [h3] at h2
  have hdiv : logScale X ^ (2000 * m) * appBoundM m X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X ^ (2000 * m))
  have hQH : 4 * denCutM m X * appBoundM m X ≤ window X :=
    (Nat.mul_le_mul_right (appBoundM m X) hsq).trans hdiv
  have hHp : 24 ≤ window X := Nat.le_sqrt'.mpr (by omega)
  have hphys : 0 < physicalWindow X := Nat.div_pos hHp (by norm_num)
  have hR4 : 4 ≤ appBoundM m X := by omega
  have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) ^ m := by
    have h1 : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) := by exact_mod_cast hg8
    have h2 : (1 : ℝ) ≤ (logScale X : ℝ) := by exact_mod_cast hg1
    calc (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) := h1
      _ ≤ (logScale X : ℝ) ^ m := le_self_pow₀ h2 (by omega)
  exact ⟨hqr, hQH, hphys, hC, hP, hR4, hg8'⟩

/-! ### Parametric major/minor package -/

/-! ### Parametric low-denominator branch -/

theorem low_denominator_cellM (m : ℕ) (hm : 1 ≤ m)
    (hprefix : ∀ᶠ X : ℕ in Filter.atTop, ∀ n : ℕ, scale X ≤ 10 * n → n ≤ scale X →
      BeaumontSmallModuliPolylog.totalError n (denCutM m X) (pktRadM m X) ≤
        (8 : ℝ) ^ (4 * m) * (scale X : ℝ) / (logScale X : ℝ) ^ (4 * m))
    (hpkt : ∀ X : ℕ, 4 ≤ appBoundM m X →
      0 ≤ pktRadM m X ∧ pktRadM m X ≤ 1 / 2 ∧
        6 * (progWinM m X : ℝ) * pktRadM m X ≤ 1) :
    lowBound m := by
  filter_upwards [hprefix, geometryM m hm,
      GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 1000000,
      Filter.eventually_ge_atTop (1 : ℕ)] with X herror hgeom hg hX
  intro L D q a j hL hD hmajor hq hqP ha hc happrox
  obtain ⟨_hqr, _hQH, _hphys, _hcut, _hprog, hR4, hg8⟩ := hgeom
  let g : ℝ := logScale X
  let N : ℝ := scale X
  let H : ℝ := window X
  let R : ℝ := appBoundM m X
  let c : ℝ := (a : ℝ) / (q : ℝ)
  let l : ℝ := (j : ℝ) / H
  let u : ℝ := ((j : ℝ) + 1) / H
  have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
  have hg0 : 0 < g := by linarith only [hgR]
  have hg1 : 1 ≤ g := by linarith only [hgR]
  have hN0 : 0 ≤ N := by positivity
  have hRp : 0 < R := by dsimp [R]; exact_mod_cast (by omega : 0 < appBoundM m X)
  have hRH : appBoundM m X ≤ window X := Nat.div_le_self _ _
  have hHp : 0 < H := by dsimp [H]; exact_mod_cast (by omega : 0 < window X)
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hδ, hδhalf, hw⟩ := hpkt X hR4
  have hinv : 1 / ((q : ℝ) * R) ≤ 1 / R := by
    apply one_div_le_one_div_of_le hRp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) hRp.le]
  have hnear : |l - c| ≤ 1 / R := happrox.trans hinv
  have habs := abs_le.mp hnear
  have hlu : l ≤ u := by
    dsimp [l, u]
    exact div_le_div_of_nonneg_right (by linarith) hHp.le
  have hu_eq : u = l + 1 / H := by dsimp [u, l]; ring
  have hl : c - pktRadM m X ≤ l := by
    have hinvH : 0 ≤ 1 / H := by positivity
    dsimp [pktRadM] at *
    change -(1 / R) ≤ l - c ∧ l - c ≤ 1 / R at habs
    change c - (1 / R + 1 / H) ≤ l
    linarith
  have hu : u ≤ c + pktRadM m X := by
    change u ≤ c + (1 / R + 1 / H)
    rw [hu_eq]
    linarith only [habs.2]
  have hmainpos : 0 < majCutM m X := pow_pos (logScale_pos X) _
  have he := BeaumontLowPacket.cell_minor_energy L D q a (majCutM m X)
    (denCutM m X) hq hqP ha hc hmainpos hmajor (pktRadM m X) l u
    hδ hδhalf hlu hl hu
  have hLhi : L ≤ scale X := by omega
  have hLupper : scale X ≤ 10 * (L + D + 1) := by omega
  have heL := herror L hL hLhi
  have heU := herror (L + D + 1) hLupper hD
  have hDp : (D : ℝ) + 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show D + 1 ≤ scale X by omega)
  have hmaincast : ((majCutM m X : ℕ) : ℝ) = g ^ (18 * m) := by
    simp only [majCutM, Nat.cast_pow, g]
  change (∫ t in l..u, _) ≤ N / g ^ (3 * m)
  apply he.trans
  rw [hmaincast]
  change BeaumontSmallModuliPolylog.totalError L (denCutM m X) (pktRadM m X) ≤
    8 ^ (4 * m) * N / g ^ (4 * m) at heL
  change BeaumontSmallModuliPolylog.totalError (L + D + 1) (denCutM m X) (pktRadM m X) ≤
    8 ^ (4 * m) * N / g ^ (4 * m) at heU
  have hmodel : 8 * ((D : ℝ) + 1) / g ^ (18 * m) ≤ 8 * N / g ^ (4 * m) := by
    calc
      _ ≤ 8 * N / g ^ (18 * m) := div_le_div_of_nonneg_right (by linarith only [hDp]) (by positivity)
      _ ≤ 8 * N / g ^ (4 * m) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hg1 (by omega : 4 * m ≤ 18 * m))
  have hconst : (8 : ℝ) * 8 ^ (4 * m) + 8 ≤ g ^ m := by
    have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ g ^ m := hg8
    have h1 : (8 : ℝ) * 8 ^ (4 * m) = 8 ^ (4 * m + 1) := by
      rw [pow_succ]; ring
    linarith [hg8']
  calc
    _ ≤ 4 * (8 ^ (4 * m) * N / g ^ (4 * m) + 8 ^ (4 * m) * N / g ^ (4 * m)) +
        8 * N / g ^ (4 * m) := by gcongr
    _ = (8 * 8 ^ (4 * m) + 8) * N / g ^ (4 * m) := by ring
    _ ≤ N / g ^ (3 * m) := by
      apply (div_le_div_iff₀ (by positivity : 0 < g ^ (4 * m))
        (by positivity : 0 < g ^ (3 * m))).2
      calc
        _ = (8 * 8 ^ (4 * m) + 8) * (N * g ^ (3 * m)) := by ring
        _ ≤ g ^ m * (N * g ^ (3 * m)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = N * (g ^ m * g ^ (3 * m)) := by ring
        _ = N * g ^ (m + 3 * m) := by rw [← pow_add]
        _ = N * g ^ (4 * m) := by rw [show m + 3 * m = 4 * m by ring]

/-! ### Cell-local minor-arc bound -/

/-! ### Exceptional sets and the single-scale window bound -/

/-! ### Covering a long window by square-root windows -/

theorem log_le_logScale {X M : ℕ} (hX : 0 < X)
    (hM : X ≤ 2 * M) (hg : 4 ≤ logScale M) :
    Real.log (X : ℝ) ≤ (logScale M : ℝ) := by
  set L := logScale M
  have hlt : 3 * M + 2 < 2 ^ (L + 1) := by
    dsimp [L, logScale]
    exact Nat.lt_pow_succ_log_self (by decide) (3 * M + 2)
  have hMpos : 0 < M := by omega
  have hXM : (X : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM
  have hMpos' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have harg : (0 : ℝ) < ((3 * M + 2 : ℕ) : ℝ) := by positivity
  have hstep1 : Real.log (X : ℝ) ≤ Real.log ((3 * M + 2 : ℕ) : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast hX)
    push_cast
    linarith
  have hstep2 : Real.log ((3 * M + 2 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := by
    apply Real.log_le_log harg
    exact_mod_cast hlt.le
  have hstep3 : Real.log ((2 : ℝ) ^ (L + 1)) = ((L : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg
  nlinarith

end Conjectures.Cuts.Task474580c269b155c270797611_aux

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.BinaryShiftOrderTail at base revision f40eb701. -/

section

/- Weighted prime sum from the Goldbach project, revision 5a7853e, adapted there from
PrimeNumberTheoremAnd, IEANTN/Mertens.lean, c39a751132c88b6e8080b74c74023fd95b3d8be0 (Apache-2.0).
The reciprocal sum and prime product arguments are excerpted from Sushaan Kandukoori,
erdos-straus-lean, revision f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660 (Apache-2.0). -/
namespace WeightedTorusJets.Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem prime_log_div_bounded_error :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C := by
  refine ⟨log 4 + 6 + E₁, by positivity [E₁.nonneg], fun x hx => ?_⟩
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  change |E₁p x| ≤ log 4 + 6 + E₁
  have hlog : 0 ≤ log 4 := by positivity
  exact abs_le.mpr
    ⟨by linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx],
     by linarith [E₁Λ.le hx, E₁p.le_E₁Λ x, E₁.nonneg]⟩

end WeightedTorusJets.Mertens
namespace ErdosStraus.PrimeEstimates.Mertens

open Finset Real

/-- The set of primes `p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]

/-- The sum `∑_{p ≤ x} 1/p`. -/
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  (primesUpTo x).sum fun p => 1 / (p : ℝ)

end ErdosStraus.PrimeEstimates.Mertens
namespace ErdosStraus.PrimeEstimates
open Finset

theorem sum_Ioc_eq_prefix_sub (c : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j ∈ Ioc m n, c j) =
      (∑ j ∈ Icc 0 n, c j) - (∑ j ∈ Icc 0 m, c j) := by
  have hsplit : (∑ j ∈ Icc 0 n, c j) =
      (∑ j ∈ Icc 0 m, c j) + (∑ j ∈ Ioc m n, c j) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le n),
      ← Finset.add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le m),
      ← Finset.sum_Ioc_consecutive c (Nat.zero_le m) hmn]
    ring
  linarith
end ErdosStraus.PrimeEstimates
namespace ErdosStraus.PrimeEstimates.Mertens

open Filter MeasureTheory Real Set
open scoped Topology

theorem hasDerivAt_neg_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => -(log t)⁻¹) (x⁻¹ / (log x) ^ 2) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : log x ≠ 0 := (log_pos hx).ne'
  refine ((Real.hasDerivAt_log hx0).inv hl0).neg.congr_deriv ?_
  simp [div_eq_mul_inv]

theorem inv_log_tendsto_zero :
    Tendsto (fun t : ℝ => -(log t)⁻¹) atTop (𝓝 0) := by
  simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

theorem integrableOn_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Ioi x) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero

theorem integral_inv_div_log_sq_Ioi {x : ℝ} (hx : 1 < x) :
    (∫ t in Ioi x, t⁻¹ / (log t) ^ 2) = 1 / log x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹)
    (l := 0) (fun t ht => hasDerivAt_neg_inv_log (hx.trans_le ht))
    (fun t ht => div_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hx.trans ht)).le)
      (sq_nonneg _)) inv_log_tendsto_zero
  simpa using h

theorem integral_interval_sub_Ioi {f : ℝ → ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Ioi a)) (hx : a ≤ x) :
    (∫ t in a..x, f t) - (∫ t in Ioi a, f t) = -(∫ t in Ioi x, f t) := by
  have hdisj : Disjoint (Ioc a x) (Ioi x) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  have h := setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx] at h
  rw [intervalIntegral.integral_of_le hx]
  linarith

end ErdosStraus.PrimeEstimates.Mertens
namespace ErdosStraus.PrimeEstimates.Mertens

open Finset Real
open scoped BigOperators
theorem mertensFirst :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primesUpTo ⌊x⌋₊, log p / p) - log x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨C,hC, fun x hx => ?_⟩
  have heq : primesUpTo ⌊x⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext q
    simp [Nat.mem_primesLE, and_comm]
  rw [heq]
  exact hh x (by linarith)
/-- `B₁(x) = ∑_{p ≤ x} log p / p`. -/
noncomputable def primeLogReciprocal (x : ℝ) : ℝ := ∑ p ∈ primesUpTo ⌊x⌋₊, log p / p

/-- The remainder `R(x) = B₁(x) - log x` in Mertens' first theorem. -/
noncomputable def mertensRemainder (x : ℝ) : ℝ := primeLogReciprocal x - log x

/-- `R(x) = B₁(x) - log x` is bounded on `[2, ∞)`. -/
theorem mertensRemainder_bound :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |mertensRemainder x| ≤ C :=
  mertensFirst

/-- Express `B₁(x)` as a sum over primes up to the given bound. -/
theorem primeLogReciprocal_eq_sum_Icc (x : ℝ) :
    primeLogReciprocal x =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then log (n : ℝ) / n else 0 := by
  rw [primeLogReciprocal, primesUpTo, sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_range, mem_Icc]
  omega

theorem measurable_primeLogReciprocal : Measurable primeLogReciprocal :=
  (measurable_of_countable
    (fun N : ℕ => ∑ p ∈ primesUpTo N, log (p : ℝ) / p)).comp Nat.measurable_floor

theorem measurable_mertensRemainder : Measurable mertensRemainder :=
  measurable_primeLogReciprocal.sub measurable_log

end ErdosStraus.PrimeEstimates.Mertens

/-! ## Mertens' second theorem

Abel summation against `B₁` gives
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`.
Writing `B₁(t) = log t + R(t)` with `R` bounded, the error integral converges
with tail `O(1/log x)`, so `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`.
-/

namespace ErdosStraus.PrimeEstimates.Mertens

open Filter Finset MeasureTheory Real
open scoped BigOperators

/-- A function dominated by `C / (t (log t)²)` has tail integral at most `C / log x`. -/
theorem norm_integral_Ioi_le_div_log {f : ℝ → ℝ} {x C : ℝ} (hx : 1 < x)
    (hbound : ∀ t ∈ Set.Ioi x, ‖f t‖ ≤ C * (t⁻¹ / (log t) ^ 2)) :
    ‖∫ t in Set.Ioi x, f t‖ ≤ C / log x := by
  have hk : IntegrableOn (fun t : ℝ => t⁻¹ / (log t) ^ 2) (Set.Ioi x) volume :=
    integrableOn_inv_div_log_sq_Ioi hx
  have hCk : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi x) volume :=
    hk.const_mul C
  calc
    ‖∫ t in Set.Ioi x, f t‖ ≤ ∫ t in Set.Ioi x, C * (t⁻¹ / (log t) ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hCk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t ht
    _ = C * ∫ t in Set.Ioi x, t⁻¹ / (log t) ^ 2 := by rw [integral_const_mul]
    _ = C / log x := by rw [integral_inv_div_log_sq_Ioi hx]; ring

/-- `(1 / log t)' = -1 / (t (log t)²)`. -/
theorem hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => (log u)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t := by
  convert (hasDerivAt_neg_inv_log ht).neg using 1 <;> first | rfl | (ext u; simp)
/-- Abel summation against `B₁`:
`∑_{p ≤ x} 1/p = B₁(x)/log x + ∫_2^x B₁(t)/(t (log t)²) dt`. -/
theorem primeReciprocalSum_abel {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ =
      primeLogReciprocal x / log x +
        ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime then log (n : ℝ) / n else 0
  let f : ℝ → ℝ := fun u => (log u)⁻¹
  have hderiv : ∀ t : ℝ, 1 < t → deriv f t = -(t⁻¹ / (log t) ^ 2) :=
    fun t ht => (hasDerivAt_inv_log ht).deriv
  have hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hfi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹ / (log t) ^ 2)) (Set.Icc 2 x) := by
      have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
        (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
      refine (((continuousOn_id' _).inv₀ fun t ht => ?_).div (hlog.pow 2) fun t ht => ?_).neg
      · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
      · exact pow_ne_zero 2 (log_pos (by linarith [ht.1])).ne'
    exact hc.integrableOn_Icc.congr_fun
      (fun t ht => (hderiv t (by linarith [ht.1])).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 2) hx hf hfi
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  simp only [Nat.floor_ofNat] at h
  rw [sum_Ioc_eq_prefix_sub (fun n => f n * c n) hfloor] at h
  have hinit : (∑ n ∈ Icc (0 : ℕ) 2, f n * c n) = f 2 * ∑ n ∈ Icc (0 : ℕ) 2, c n := by
    norm_num [c, Finset.sum_Icc_succ_top]
  have hB : ∀ t : ℝ, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) = primeLogReciprocal t :=
    fun t => (primeLogReciprocal_eq_sum_Icc t).symm
  have hsum : (∑ n ∈ Icc 0 ⌊x⌋₊, f n * c n) = primeReciprocalSum ⌊x⌋₊ := by
    unfold primeReciprocalSum primesUpTo
    have hset : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by
      ext n
      simp only [mem_range, mem_Icc]
      omega
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [c, f, hp, if_true]
      field_simp
    · simp [c, hp]
  rw [hinit, hsum] at h
  simp_rw [hB] at h
  rw [← intervalIntegral.integral_of_le hx] at h
  have hint : -(∫ t in (2 : ℝ)..x, deriv f t * primeLogReciprocal t) =
      ∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl0 : log t ≠ 0 := (log_pos ht1).ne'
    simp only [hderiv t ht1]
    field_simp
  have hfx : f x * primeLogReciprocal x = primeLogReciprocal x / log x := by
    simp only [f]; ring
  linarith

/-- The integrand `R(t) / (t (log t)²)` of the remainder in Mertens' second theorem. -/
noncomputable def mertensKernel (t : ℝ) : ℝ := mertensRemainder t * (t⁻¹ / (log t) ^ 2)

theorem measurable_mertensKernel : Measurable mertensKernel :=
  measurable_mertensRemainder.mul (measurable_inv.div (measurable_log.pow_const 2))

/-- `|R(t) / (t (log t)²)| ≤ C / (t (log t)²)` whenever `|R(t)| ≤ C`. -/
theorem norm_mertensKernel_le {C t : ℝ} (ht : 0 ≤ t) (hR : |mertensRemainder t| ≤ C) :
    ‖mertensKernel t‖ ≤ C * (t⁻¹ / (log t) ^ 2) := by
  have hpos : 0 ≤ t⁻¹ / (log t) ^ 2 := by positivity
  rw [Real.norm_eq_abs, mertensKernel, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right hR hpos

/-- The error integral `∫_2^∞ R(t) / (t (log t)²) dt` converges. -/
theorem integrableOn_mertensKernel : IntegrableOn mertensKernel (Set.Ioi 2) := by
  obtain ⟨C, _, hR⟩ := mertensRemainder_bound
  have hg : IntegrableOn (fun t : ℝ => C * (t⁻¹ / (log t) ^ 2)) (Set.Ioi 2) :=
    (integrableOn_inv_div_log_sq_Ioi (by norm_num)).const_mul C
  refine hg.mono' measurable_mertensKernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
  exact norm_mertensKernel_le (by linarith) (hR t ht2)

/-- The constant `B` in `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
noncomputable def mertensSecondConstant : ℝ :=
  1 - log (log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensKernel t

/-- The remainder in Mertens' second theorem:
`∑_{p ≤ x} 1/p - log log x - B = R(x)/log x - ∫_x^∞ R(t)/(t (log t)²) dt`. -/
theorem mertensSecond_error_eq {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant) =
      mertensRemainder x / log x - ∫ t in Set.Ioi x, mertensKernel t := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hlog : ContinuousOn log (Set.Icc 2 x) := fun t ht =>
    (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
  have hK : IntervalIntegrable mertensKernel volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (integrableOn_mertensKernel.mono_set Set.Ioc_subset_Ioi_self)
  have hL : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ((continuousOn_id' _).inv₀ fun t ht => ?_).div hlog fun t ht => ?_
    · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
    · exact (log_pos (by linarith [ht.1])).ne'
  have hsplit : (∫ t in (2 : ℝ)..x, primeLogReciprocal t / (t * (log t) ^ 2)) =
      (∫ t in (2 : ℝ)..x, t⁻¹ / log t) + ∫ t in (2 : ℝ)..x, mertensKernel t := by
    rw [← intervalIntegral.integral_add hL hK]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    simp only [mertensKernel, mertensRemainder]
    field_simp
    ring
  have hloglog : (∫ t in (2 : ℝ)..x, t⁻¹ / log t) = log (log x) - log (log 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hL
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    exact (Real.hasDerivAt_log ht0).log hl0
  have htail := integral_interval_sub_Ioi integrableOn_mertensKernel hx
  have hBx : primeLogReciprocal x / log x = 1 + mertensRemainder x / log x := by
    unfold mertensRemainder
    field_simp
    ring
  rw [primeReciprocalSum_abel hx, hsplit, hloglog, hBx]
  unfold mertensSecondConstant
  linarith

/-- Mertens' second theorem: `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. -/
theorem mertensSecond :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)| ≤ C / log x := by
  obtain ⟨C, hC, hR⟩ := mertensRemainder_bound
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  have hlx : 0 < log x := log_pos (by linarith)
  rw [mertensSecond_error_eq hx]
  have h1 : |mertensRemainder x / log x| ≤ C / log x := by
    rw [abs_div, abs_of_pos hlx]
    exact div_le_div_of_nonneg_right (hR x hx) hlx.le
  have h2 : ‖∫ t in Set.Ioi x, mertensKernel t‖ ≤ C / log x :=
    norm_integral_Ioi_le_div_log (by linarith) fun t ht =>
      norm_mertensKernel_le (by linarith [ht.out]) (hR t (hx.trans ht.out.le))
  rw [Real.norm_eq_abs] at h2
  calc
    _ ≤ |mertensRemainder x / log x| + |∫ t in Set.Ioi x, mertensKernel t| := abs_sub _ _
    _ ≤ C / log x + C / log x := add_le_add h1 h2
    _ = 2 * C / log x := by ring

end ErdosStraus.PrimeEstimates.Mertens

/- The dyadic order decomposition follows Heath-Brown and Puchta, equation (26).
   We establish the cumulative estimate using the common product of Mersenne numbers. -/
namespace Goldbach.OrderTail
open Finset Real ErdosStraus.PrimeEstimates.Mertens

end Goldbach.OrderTail

end

/- Selected declarations adapted from the Apache-2.0-licensed Goldbach module
Conjectures.Goldbach.CentralSieveUpper at base revision f40eb701. -/

section

/-!
The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
The modules are combined for verification with the pinned toolchain. The cutoff and denominator estimates are derived here.
-/

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergOptimal

namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

/-- Complementation turns a sum over multiples among divisors into a divisor sum. -/
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

/-- Inverse of the upper divisor-sum transform, expressed through ordinary
Möbius inversion after complementing divisors. -/
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

/-- The positive finite normalizing sum of the optimal Selberg weights. -/
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

/-- The diagonal coordinates attaining the constrained minimum. -/
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

/-- Selberg weights obtained by upper Möbius inversion. -/
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

/-- The diagonalized main term at the optimal weights is exactly the
reciprocal of the finite Selberg normalizer. -/
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

/-- The Selberg upper-bound sieve with its main term optimized. -/
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

/-- No optimal weight lies above the chosen truncation. -/
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

/-- The upper inverse in the more usual sum-over-multiples form. -/
theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl

/-- Divisor multiples are parametrized by the complementary quotient. -/
theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt

/-- The two Möbius signs from upper inversion collapse on squarefree divisors. -/
theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]

/-- The truncated normalizer on complementary divisors. -/
def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0

/-- Explicit classical formula for the optimal coefficient. In particular,
the sign is the Möbius sign and the remaining factors are nonnegative. -/
theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergWeightBound

namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

/-- Summation over the divisors of a coprime product has no multiplicities. -/
theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

/-- The complementary divisor of a squarefree integer is coprime to it. -/
theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree

/-- Split the finite Selberg normalizer at a divisor of the sieving product. -/
theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h

/-- The positive numerator of an optimal Selberg weight is a subsum of the
normalizer, after splitting into complementary divisor coordinates. -/
theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity

/-- The same bound in the quotient-cutoff form used in the explicit weights. -/
theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd

/-- The normalized explicit optimal-weight expression has absolute value at
most one. This bound is independent of the local sieve dimension. -/
theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergErrorBound

namespace OAI
/-!
# Remainder control for the Selberg square sieve

The estimates here retain the actual local remainder.  In particular no
prime distribution hypothesis is manufactured by passing to square weights.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Problem337.SelbergError

/-- A weighted version of the divisor expansion of the square sieve. -/
theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

/-- Absolute square weights are dominated by the square weights of absolute
values.  This inequality does not assume that the original weights are positive. -/
theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

/-- Exact local remainders can be bounded before any uniform estimate is made. -/
theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

/-- A factorizable local remainder envelope gives the usual weighted L1-square
bound for the square-sieve error. -/
theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

end Problem337.SelbergError

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.DivisorTupleBounds

namespace OAI
/-!
# Elementary summatory bounds for divisor tuples

These finite hyperbola estimates supply logarithmic remainder bounds for
square sieves.  They do not use a prime number theorem.
-/
noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.SelbergError

end Problem337.SelbergError

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.OptimizedSelbergError

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveLocal

namespace OAI
/-!
Finite local arithmetic for a possible binary Goldbach sieve.  These results
count roots of the polynomial `x * (u - x)` and provide its multiplicative local
density.  They do not assert any prime-pair bound or positive density of Goldbach
numbers.
-/

noncomputable section

open scoped BigOperators

namespace Problem337

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.ResidueIntervalCount

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

/-- The exact number of natural numbers below `N` in one residue class. -/
theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

/-- Exact quotient/remainder decomposition for any collection of residues. -/
theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.PeriodicResidueCount

namespace OAI
noncomputable section

namespace Problem337

/-- A periodic predicate has one full period's worth of solutions in each block. -/
theorem periodic_count_mul {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := by
      funext k
      exact hp k
    simp only [hshift, ih]
    ring

/-- Exact quotient-and-remainder formula for a periodic counting function. -/
theorem periodic_count_div_mod {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, periodic_count_mul hp]
  omega

/-- The count on an initial interval differs from its periodic mean by at most the number
of allowed residues in one period. This bound is uniform in the length of the interval. -/
theorem periodic_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (N : ℕ) :
    |(Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hcount := periodic_count_div_mod hp N
  have hrem := Nat.count_monotone p (Nat.mod_lt N hd).le
  have hdiv := Nat.mod_add_div N d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hremR : (Nat.count p (N % d) : ℝ) ≤ Nat.count p d := by exact_mod_cast hrem
  have hmodR : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hdivR : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast hdiv
  have hcountR : (Nat.count p N : ℝ) =
      (N / d : ℕ) * (Nat.count p d : ℝ) + Nat.count p (N % d) := by exact_mod_cast hcount
  have hnonneg : (0 : ℝ) ≤ Nat.count p d := by positivity
  have hterm0 : 0 ≤ ((N % d : ℕ) : ℝ) * Nat.count p d / d := by positivity
  have hterm : ((N % d : ℕ) : ℝ) * Nat.count p d / d ≤ Nat.count p d := by
    apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_right hmodR hnonneg]
  have heq : (Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d =
      Nat.count p (N % d) - ((N % d : ℕ) : ℝ) * Nat.count p d / d := by
    rw [hcountR, ← hdivR]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nat.count p (N % d) by positivity]

/-- Shifting a periodic predicate does not change its mass over a full period. -/
theorem periodic_count_shift_period {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega

/-- Counting a predicate on a shifted natural interval is the same as counting
its translate on an initial interval. -/
theorem filter_Ico_card_eq_count_shift (p : ℕ → Prop) [DecidablePred p]
    (a N : ℕ) :
    ((Finset.Ico a (a + N)).filter p).card =
      Nat.count (fun n => p (a + n)) N := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 N a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl

/-- Sharp periodic discrepancy on any shifted interval: the error is bounded
by one period's mass, independent of both endpoints. -/
theorem periodic_Ico_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter p).card : ℝ) -
      (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hshift : Function.Periodic (fun n => p (a + n)) d := by
    intro n
    simpa only [Nat.add_assoc] using hp (a + n)
  have h := periodic_count_discrepancy hd hshift N
  rw [periodic_count_shift_period hp a] at h
  simpa only [filter_Ico_card_eq_count_shift] using h

/-- The periodic mass of a predicate on residue classes is its finite cardinality. -/
theorem zmod_predicate_period_count (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d =
      (Finset.univ.filter P).card := by
  classical
  simpa [Nat.count_eq_card_filter_range, Nat.div_self (NeZero.pos d)] using
    (card_range_zmod_mem d (Finset.univ.filter P))

/-- Residue classes are equidistributed up to one copy of the allowed set on
any natural interval, without a primality or coprimality assumption. -/
theorem zmod_predicate_Ico_discrepancy (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter (fun n : ℕ => P (n : ZMod d))).card : ℝ) -
      (N : ℝ) * (Finset.univ.filter P).card / d| ≤ (Finset.univ.filter P).card := by
  have hp : Function.Periodic (fun n : ℕ => P (n : ZMod d)) d := by
    intro n
    simp
  have h := periodic_Ico_count_discrepancy (NeZero.pos d) hp a N
  simpa only [zmod_predicate_period_count d P] using h

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveRemainder

namespace OAI
/-!
The exact finite progression error for the binary Goldbach polynomial. No
prime-distribution estimate or sieve-density lower bound is assumed here.
-/

noncomputable section

namespace Problem337

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.PrimePairSieveModel

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.PrimePairSieve

/-- Pushing a finite set through a noninjective map retains the multiplicity
of each image value. In particular, the two ordered Goldbach pairs with
coordinates exchanged must not be identified by the polynomial map. -/
def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma fiberWeight_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

/-- A concrete `BoundingSieve` attached to any polynomial image, with exact
fiber weights rather than an unjustified injectivity assumption. -/
def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fiberWeight_nonneg A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => P.Coprime y)

/-- The exact polynomial divisor count is the remainder term supplied to the
Selberg sieve; no analytic approximation is built into this model. -/
lemma imageSieve_rem (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).rem d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) - ν d * A.card := by
  rw [BoundingSieve.rem, imageSieve_multSum]
  rfl

end Problem337.PrimePairSieve

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveApplication

namespace OAI
/-!
A finite, unconditional Selberg upper bound for ordered prime pairs with the
actual Goldbach local density and explicit root-count error. The analytic
estimates for the optimizing weights and denominator are separate tasks.
-/

noncomputable section
open scoped BigOperators

namespace Problem337

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveRootBounds

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSelbergBound

namespace OAI
noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.GoldbachSelberg

end Problem337.GoldbachSelberg

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SmoothRankin

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

/-- A finite nonnegative sum over smooth numbers is bounded by the finite
Euler product. Only the local prime-power series need to be summable. -/
theorem smooth_sum_le_euler_product
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, f n) ≤ ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := by
  classical
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum N
  calc
    (∑ n ∈ s, f n) = ∑ n ∈ s.subtype (fun n => n ∈ N.smoothNumbers), f n :=
      (Finset.sum_subtype_of_mem f hs).symm
    _ ≤ ∑' n : N.smoothNumbers, f n :=
      hprod.summable.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := hprod.tsum_eq

/-- The elementary exponential weight used in Rankin's tail estimate. -/
theorem rankin_weight_bound {V β : ℝ} {n : ℕ}
    (hβ : 0 ≤ β) (hn : Real.exp V ≤ (n : ℝ)) :
    1 ≤ Real.exp (-β * V) * (n : ℝ) ^ β := by
  have hpow := Real.rpow_le_rpow (le_of_lt (Real.exp_pos V)) hn hβ
  rw [← Real.exp_mul] at hpow
  have h := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos (-β * V)))
  have hid : Real.exp (-β * V) * Real.exp (V * β) = 1 := by
    rw [← Real.exp_add]
    have : -β * V + V * β = 0 := by ring
    rw [this, Real.exp_zero]
  rwa [hid] at h

/-- Rankin's trick followed by a finite Euler product. This form applies to
`f n = τ(n)^r / n`; the local weight then has exponent `-1 + β`. -/
theorem smooth_rankin_bound
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    {V β : ℝ} (hβ : 0 ≤ β)
    (hsum : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers)
    (hlarge : ∀ n ∈ s, Real.exp V ≤ (n : ℝ)) :
    (∑ n ∈ s, f n) ≤ Real.exp (-β * V) *
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β) := by
  have hg : ∀ n : ℕ, 0 ≤ f n * (n : ℝ) ^ β := by
    intro n
    exact mul_nonneg (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) β)
  have hg1 : f 1 * (1 : ℝ) ^ β = 1 := by simp [hf1]
  have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f (m * n) * ((m * n : ℕ) : ℝ) ^ β =
        (f m * (m : ℝ) ^ β) * (f n * (n : ℝ) ^ β) := by
    intro m n hmn
    rw [hmul hmn, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have heuler := smooth_sum_le_euler_product (fun n => f n * (n : ℝ) ^ β)
    hg (by simpa using hg1) hgmul hsum N s hs
  calc
    (∑ n ∈ s, f n) ≤ ∑ n ∈ s, Real.exp (-β * V) * (f n * (n : ℝ) ^ β) := by
      apply Finset.sum_le_sum
      intro n hn
      have h := mul_le_mul_of_nonneg_left (rankin_weight_bound hβ (hlarge n hn)) (hf n)
      nlinarith
    _ = Real.exp (-β * V) * ∑ n ∈ s, f n * (n : ℝ) ^ β := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-β * V) *
        (∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left heuler (le_of_lt (Real.exp_pos _))

/-- The multiplicative weight occurring in divisor harmonic moments. -/
def divisorHarmonicWeight (r n : ℕ) : ℝ :=
  (n.divisors.card : ℝ) ^ r / (n : ℝ)

theorem divisorHarmonicWeight_nonneg (r n : ℕ) : 0 ≤ divisorHarmonicWeight r n := by
  unfold divisorHarmonicWeight
  positivity

theorem divisorHarmonicWeight_one (r : ℕ) : divisorHarmonicWeight r 1 = 1 := by
  simp [divisorHarmonicWeight]

theorem divisorHarmonicWeight_mul (r : ℕ) {m n : ℕ} (h : m.Coprime n) :
    divisorHarmonicWeight r (m * n) = divisorHarmonicWeight r m * divisorHarmonicWeight r n := by
  simp only [divisorHarmonicWeight, h.card_divisors_mul, Nat.cast_mul, mul_pow]
  ring

theorem divisorHarmonicWeight_prime_power (r : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ)
    (β : ℝ) :
    divisorHarmonicWeight r (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β =
      ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ) ^ (β - 1)) ^ j := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hpR j
  simp only [divisorHarmonicWeight, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range, Nat.cast_pow]
  rw [Real.rpow_pow_comm (le_of_lt hpR), Real.rpow_sub_one (ne_of_gt hpow)]
  ring

theorem summable_successor_pow_geometric (r : ℕ) {q : ℝ} (hq : 0 < q) (hqone : q < 1) :
    Summable (fun j : ℕ => ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ j‖) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hqone
  have h := (summable_norm_pow_mul_geometric_of_norm_lt_one r hnorm).comp_injective
    Nat.succ_injective
  have h' := h.mul_right q⁻¹
  apply h'.congr
  intro j
  change ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ (j + 1)‖ * q⁻¹ =
    ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ j‖
  rw [pow_succ, ← mul_assoc, norm_mul, Real.norm_eq_abs q, abs_of_pos hq]
  field_simp

theorem divisorHarmonicWeight_local_summable (r : ℕ) {β : ℝ} (hβ : β < 1)
    {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => ‖divisorHarmonicWeight r (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β‖) := by
  simp_rw [divisorHarmonicWeight_prime_power r hp]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact summable_successor_pow_geometric r (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_lt_one_of_one_lt_of_neg hpR (by linarith))

/-- Concrete smooth initial-interval Rankin estimate for any natural moment order. -/
theorem divisor_smooth_rankin_bound (r : ℕ) {V β : ℝ} (hβ : 0 ≤ β) (hβone : β < 1)
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers)
    (hlarge : ∀ n ∈ s, Real.exp V ≤ (n : ℝ)) :
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤ Real.exp (-β * V) *
      (∏ p ∈ N.primesBelow, ∑' j : ℕ,
        ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ) ^ (β - 1)) ^ j) := by
  have h := smooth_rankin_bound (divisorHarmonicWeight r) (divisorHarmonicWeight_nonneg r)
    (divisorHarmonicWeight_one r) (divisorHarmonicWeight_mul r) hβ
    (divisorHarmonicWeight_local_summable r hβone) N s hs hlarge
  change (∑ n ∈ s, divisorHarmonicWeight r n) ≤ _
  apply h.trans_eq
  apply congrArg (fun x : ℝ => Real.exp (-β * V) * x)
  apply Finset.prod_congr rfl
  intro p hp
  apply tsum_congr
  intro j
  exact divisorHarmonicWeight_prime_power r (Nat.prime_of_mem_primesBelow hp) j β

/-- The unweighted finite Euler-product bound for harmonic divisor moments. -/
theorem divisor_harmonic_sum_le_euler_product (r N : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
      ∏ p ∈ N.primesBelow, ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ)⁻¹) ^ j := by
  have hlarge : ∀ n ∈ s, Real.exp (0 : ℝ) ≤ (n : ℝ) := by
    intro n hn
    rw [Real.exp_zero]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers (hs n hn))
  simpa [Real.rpow_neg_one] using divisor_smooth_rankin_bound r (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    N s hs hlarge

end Problem337

end

end OAI

open Finset

namespace CentralSelberg

theorem prime_log_mass (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- An elementary upper bound for the weighted prime harmonic sum via counting multiples. -/
theorem weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log y := by
  let T := Finset.Ioc 0 y
  have hcnt (p : ℕ) : ((T.filter (p ∣ ·)).card:ℝ) = (y/p:ℕ) := by
    exact_mod_cast Nat.Ioc_filter_dvd_card_eq_div y p
  have hsum : (∑ p ∈ y.primesLE, ((y/p:ℕ):ℝ)*Real.log p) ≤ (y:ℝ)*Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ k ∈ T, if p ∣ k then Real.log p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = ∑ k ∈ T, ∑ p ∈ y.primesLE, if p ∣ k then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ _k ∈ T, Real.log y := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
        rw [← Finset.sum_filter]
        have heq : (y.primesLE.filter (· ∣ k)) = k.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩, fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
        rw [heq]
        exact (prime_log_mass _ hkpos).trans (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
      _ = _ := by simp [T]
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  apply (le_of_mul_le_mul_left (a := (y:ℝ)) ?_ hyR)
  calc
    _ = ∑ p ∈ y.primesLE, (y:ℝ)*(Real.log p/p) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ y.primesLE, 2*(((y/p:ℕ):ℝ)*Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hd : 1 ≤ y/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hdiv : y ≤ 2*((y/p)*p) := by
        have he := Nat.div_add_mod y p
        have hr := Nat.mod_lt y hprime.pos
        have hpq := Nat.mul_le_mul_right p hd
        rw [Nat.mul_comm p] at he
        omega
      have hr : (y:ℝ) ≤ 2*(((y/p:ℕ):ℝ)*p) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      calc
        _ ≤ (2*(((y/p:ℕ):ℝ)*p))*Real.log p :=
          mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

end CentralSelberg

open Finset
namespace CentralSelberg

/-- First logarithmic moment of a finite Euler product. -/
theorem powerset_moment (s : Finset ℕ) (g l : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) =
      (∏ i ∈ s, (1+g i)) * (∑ i ∈ s, g i/(1+g i)*l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : 1+g a ≠ 0 := by have := hg a (Finset.mem_insert_self ..); linarith
    have hi := ih (fun p hp => hg p (mem_insert_of_mem hp))
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hexp : (∑ t ∈ s.powerset, (∏ i ∈ insert a t, g i)*(∑ i ∈ insert a t, l i)) =
        g a*l a * (∏ i ∈ s, (1+g i)) +
        g a * (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) := by
      rw [Finset.prod_one_add s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      ring
    rw [hexp, hi]
    field_simp
    ring

end CentralSelberg

open Finset
open OAI.Problem337
namespace CentralSelberg
noncomputable section

theorem harmonic_product (y : ℕ) :
    Real.log ((y:ℝ)+1) ≤ ∏ p ∈ y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  let S := Finset.Icc 1 y
  have hsm (k : ℕ) (hk : k ∈ S) : k ∈ (y+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  have H := divisor_harmonic_sum_le_euler_product 0 (y+1) S hsm
  simp only [pow_zero, one_mul, one_div] at H
  have hgeo (p : ℕ) (hp : p∈y.primesLE) : (∑' j : ℕ, ((p:ℝ)⁻¹)^j) = (1-(p:ℝ)⁻¹)⁻¹ := by
    apply tsum_geometric_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)
  calc
    _ ≤ (harmonic y:ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ k ∈ S, (k:ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := H.trans_eq (Finset.prod_congr rfl hgeo)

end
end CentralSelberg

open Finset OAI.Problem337
namespace CentralSelberg
noncomputable section

end
end CentralSelberg

open Finset OAI.Problem337
namespace CentralSelberg
noncomputable section

end
end CentralSelberg

open Filter Topology
namespace CentralSelberg

end CentralSelberg

open Finset Filter OAI.Problem337
namespace CentralSelberg
noncomputable section

end
end CentralSelberg

end

section

open scoped BigOperators
open Finset

namespace ThinReservoir

private theorem divisor_weighted_moment (G : Finset ℕ) (u score : ℕ → ℝ)
    (hpos : ∀ p ∈ G, 0 < 1 + u p) :
    (∑ t ∈ G.powerset, (∏ p ∈ t, u p) * ∑ p ∈ t, score p) =
      (∏ p ∈ G, (1 + u p)) * ∑ p ∈ G, u p / (1 + u p) * score p := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert p G hp ih =>
    have hG : ∀ r ∈ G, 0 < 1 + u r := fun r hr => hpos r (mem_insert_of_mem hr)
    have hp' : 0 < 1 + u p := hpos p (mem_insert_self _ _)
    have hstep : (∑ t ∈ G.powerset, (∏ r ∈ insert p t, u r) * ∑ r ∈ insert p t, score r) =
        u p * (score p * (∑ t ∈ G.powerset, ∏ r ∈ t, u r) +
          ∑ t ∈ G.powerset, (∏ r ∈ t, u r) * ∑ r ∈ t, score r) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
      rw [Finset.prod_insert hpt, Finset.sum_insert hpt]
      ring
    rw [Finset.sum_powerset_insert hp, hstep, ← Finset.prod_one_add, ih hG,
      Finset.prod_insert hp, Finset.sum_insert hp]
    field_simp [hp'.ne']
    ring

/-- Divisor subsets retain at least half their product weight up to R when their
mean log divisor is at most half of log R. -/
theorem divisor_weight_cutoff (G : Finset ℕ) (u : ℕ → ℝ) (R : ℕ) (hR : 1 < R)
    (hprime : ∀ p ∈ G, p.Prime) (hu : ∀ p ∈ G, 0 ≤ u p)
    (hbudget : (∑ p ∈ G, u p / (1 + u p) * Real.log (p : ℝ)) ≤ Real.log (R : ℝ) / 2) :
    (∏ p ∈ G, (1 + u p)) / 2 ≤
      ∑ t ∈ G.powerset.filter (fun t => (∏ p ∈ t, p) ≤ R), (∏ p ∈ t, u p) := by
  classical
  let v (t : Finset ℕ) := ∏ p ∈ t, u p
  let d (t : Finset ℕ) := ∏ p ∈ t, p
  let good := G.powerset.filter (fun t => d t ≤ R)
  let bad := G.powerset.filter (fun t => ¬ d t ≤ R)
  let total := ∏ p ∈ G, (1 + u p)
  have hv (t : Finset ℕ) (ht : t ∈ G.powerset) : 0 ≤ v t :=
    Finset.prod_nonneg (fun p hp => hu p (mem_powerset.mp ht hp))
  have hs0 (t : Finset ℕ) (ht : t ∈ G.powerset) : 0 ≤ ∑ p ∈ t, Real.log (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    have h := (hprime p (mem_powerset.mp ht hp)).one_lt
    exact Real.log_nonneg (by exact_mod_cast h.le)
  have hlog (t : Finset ℕ) (ht : t ∈ G.powerset) :
      Real.log (d t : ℝ) = ∑ p ∈ t, Real.log (p : ℝ) := by
    change Real.log (↑(∏ p ∈ t, p) : ℝ) = _
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hprime p (mem_powerset.mp ht hp)).ne_zero
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have htotal : 0 ≤ total := Finset.prod_nonneg fun p hp => by linarith [hu p hp]
  have hbad : (∑ t ∈ bad, v t) * Real.log (R : ℝ) ≤ (total / 2) * Real.log (R : ℝ) := calc
    _ = ∑ t ∈ bad, v t * Real.log (R : ℝ) := Finset.sum_mul ..
    _ ≤ ∑ t ∈ bad, v t * ∑ p ∈ t, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨ht', hbad'⟩ := Finset.mem_filter.mp ht
      have hle : R ≤ d t := (lt_of_not_ge hbad').le
      rw [← hlog t ht']
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast hle))
        (hv t ht')
    _ ≤ ∑ t ∈ G.powerset, v t * ∑ p ∈ t, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t ht _ => mul_nonneg (hv t ht) (hs0 t ht))
    _ = total * ∑ p ∈ G, u p / (1 + u p) * Real.log (p : ℝ) :=
      divisor_weighted_moment G u (fun p => Real.log (p : ℝ)) (fun p hp => by linarith [hu p hp])
    _ ≤ total * (Real.log (R : ℝ) / 2) := mul_le_mul_of_nonneg_left hbudget htotal
    _ = _ := by ring
  have hsplit : (∑ t ∈ good, v t) + (∑ t ∈ bad, v t) = total := by
    change _ = ∏ p ∈ G, (1 + u p)
    rw [Finset.prod_one_add, ← Finset.sum_filter_add_sum_filter_not (s := G.powerset)
      (p := fun t => d t ≤ R)]
  have hbad' := le_of_mul_le_mul_right hbad hlogR
  change total / 2 ≤ ∑ t ∈ good, v t
  linarith only [hsplit, hbad']

end ThinReservoir

end

section

open scoped BigOperators
open Finset

namespace ThinReservoir

theorem prime_divisor_card_log2_le {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  calc
    _ = ∑ _p ∈ n.primeFactors, Real.log 2 := by simp
    _ ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log (by norm_num) (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := CentralSelberg.prime_log_mass n hn

theorem prime_divisor_log_mean_le {n : ℕ} (hn : 0 < n) (hln : 2 ≤ Real.log (n : ℝ))
    (G : Finset ℕ) (hG : G ⊆ n.primeFactors) :
    (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (Real.log (n : ℝ)) + 1 := by
  let L := Real.log (n : ℝ)
  let small := G.filter (fun p => p ≤ ⌊L⌋₊)
  let large := G.filter (fun p => ¬ p ≤ ⌊L⌋₊)
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ ⌊L⌋₊ := (Nat.le_floor_iff hL.le).mpr (by
    change (1 : ℝ) ≤ L
    linarith)
  have hlog_nonneg (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hsmall : (∑ p ∈ small, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log L := calc
    _ ≤ ∑ p ∈ (⌊L⌋₊ : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpG, hpl⟩ := mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨hpl, Nat.prime_of_mem_primeFactors (hG hpG)⟩
      · intro p hp _
        exact div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
          (Nat.cast_nonneg _)
    _ ≤ 2 * Real.log (⌊L⌋₊ : ℕ) := CentralSelberg.weighted_harmonic _ hL1
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < ⌊L⌋₊ by omega)) (Nat.floor_le hL.le))
      (by norm_num)
  have hlarge : (∑ p ∈ large, Real.log (p : ℝ) / (p : ℝ)) ≤ 1 := calc
    _ ≤ ∑ p ∈ large, Real.log (p : ℝ) / L := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpG, hpl⟩ := mem_filter.mp hp
      have hpL : L < (p : ℝ) := (Nat.floor_lt hL.le).mp (lt_of_not_ge hpl)
      exact div_le_div_of_nonneg_left (hlog_nonneg p (hG hpG)) hL hpL.le
    _ = (∑ p ∈ large, Real.log (p : ℝ)) / L := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ G).trans hG) (fun p hp _ => hlog_nonneg p hp)
    _ ≤ L / L := div_le_div_of_nonneg_right (CentralSelberg.prime_log_mass n hn) hL.le
    _ = _ := div_self hL.ne'
  rw [← Finset.sum_filter_add_sum_filter_not G (fun p => p ≤ ⌊L⌋₊)]
  exact add_le_add hsmall hlarge

theorem major_good_divisor_log_budget {Q R n : ℕ}
    (hn : 0 < n) (hln : 2 ≤ Real.log (n : ℝ))
    (hR : 2 * Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (R : ℝ) / 2) :
    let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
    (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (R : ℝ) / 2 := by
  intro G
  refine (prime_divisor_log_mean_le hn hln G ?_).trans hR
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2, hn.ne'⟩

/-- A fixed polylogarithmic cutoff in the band scale meets both arithmetic
constraints for a target with at most twice that logarithm. -/
theorem weighted_major_numeric_conditions {L m n : ℕ} (hL : 4 ≤ L) (hm : 1 ≤ m)
    (hn : 2 ≤ Real.log (n : ℝ)) (hlog : Real.log (n : ℝ) ≤ 2 * (L : ℝ)) :
    let Q := L ^ (18*m)
    4 ≤ Q ∧
      2 * Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (Q : ℝ) / 2 ∧
      2 * Real.log (n : ℝ) ≤ (Q : ℝ) * (Real.log 2)^2 := by
  let Q := L ^ (18*m)
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hl2l : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hl2u : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlogL : 1 ≤ Real.log (L : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hL'
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith
  have hbig : Real.log (Real.log (n : ℝ)) ≤ Real.log 2 + Real.log (L : ℝ) := by
    rw [← Real.log_mul (by norm_num) hLpos.ne']
    exact Real.log_le_log (by linarith) hlog
  have hpow : (L : ℝ)^3 ≤ (Q : ℝ) := by
    change _ ≤ (((L ^ (18*m) : ℕ)) : ℝ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hlogQ : Real.log (Q : ℝ) = (18 * (m : ℝ)) * Real.log (L : ℝ) := by
    change Real.log (((L ^ (18*m) : ℕ)) : ℝ) = _
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    norm_num
  have hQlo : (4 : ℝ) ≤ Q := by
    have hLsq : (16 : ℝ) ≤ (L : ℝ)^2 := by nlinarith
    have hc := mul_le_mul_of_nonneg_left hLsq hLpos.le
    nlinarith only [hL', hc, hpow]
  have hfirst : 2 * Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (Q : ℝ) / 2 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hc := mul_le_mul_of_nonneg_right (show (18 : ℝ) ≤ 18 * (m : ℝ) by linarith)
      (show 0 ≤ Real.log (L : ℝ) by linarith)
    rw [hlogQ]
    linarith only [hbig, hl2u, hlogL, hc]
  have hsecond : 2 * Real.log (n : ℝ) ≤ (Q : ℝ) * (Real.log 2)^2 := by
    have hLsq : (16 : ℝ) ≤ (L : ℝ)^2 := by nlinarith
    have hc := mul_le_mul_of_nonneg_left hLsq hLpos.le
    have hlogSq : (1 / 4 : ℝ) ≤ (Real.log 2)^2 := by nlinarith
    have hmQ := mul_le_mul_of_nonneg_left hlogSq (Nat.cast_nonneg Q)
    nlinarith only [hlog, hc, hpow, hmQ]
  exact ⟨by exact_mod_cast hQlo, hfirst, hsecond⟩

end ThinReservoir

end

section

open scoped BigOperators

namespace ThinReservoir

noncomputable section

private def pairRoots (x : ℕ) : Finset ℕ := insert x {0}
private def tripleRoots (x y : ℕ) : Finset ℕ := insert x (pairRoots y)

private theorem pairRoots_card (x : ℕ) :
    (pairRoots x).card = if x = 0 then 1 else 2 := by
  by_cases hx : x = 0 <;> simp [pairRoots, hx, Finset.card_insert_of_notMem]

private theorem tripleRoots_card (x y : ℕ) :
    (tripleRoots x y).card =
      if x = 0 then (pairRoots y).card else if y = 0 ∨ x = y then 2 else 3 := by
  by_cases hx : x = 0
  · have h : x ∈ pairRoots y := by simp [pairRoots, hx]
    rw [tripleRoots, Finset.card_insert_of_mem h, ite_eq_left hx]
  · by_cases hy : y = 0
    · simp [tripleRoots, pairRoots, hx, hy, Finset.card_insert_of_notMem]
    · by_cases he : x = y
      · have h : x ∈ pairRoots y := by simp [pairRoots, he]
        rw [tripleRoots, Finset.card_insert_of_mem h]
        simp [hy, he, pairRoots_card]
      · have h : x ∉ pairRoots y := by simp [pairRoots, hx, he]
        simp [tripleRoots, hx, hy, he, Finset.card_insert_of_notMem h, pairRoots_card]

/-- Local two-form density associated with the roots 0 and n. -/
def twoLocal (p n : ℕ) : ℝ :=
  let q : ℝ := p
  q * (q - ((pairRoots (n % p)).card : ℝ)) / (q - 1)^2

/-- Local three-form density associated with the roots 0, n and m. -/
def threeLocal (p n m : ℕ) : ℝ :=
  let q : ℝ := p
  q^2 * (q - ((tripleRoots (n % p) (m % p)).card : ℝ)) / (q - 1)^3

private def exactCollision (q : ℝ) (x y : ℕ) : ℝ :=
  if x = y ∧ x ≠ 0 then (q - 1) / (q - 2) else 1

/-- The only extra local factor arises when the two nonzero residues coincide. -/
private theorem local_three_comparison (q : ℝ) (hq : 3 ≤ q) (x y : ℕ) :
    (q - ((tripleRoots x y).card : ℝ)) * (q - 1) ≤
      (q - ((pairRoots x).card : ℝ)) * (q - ((pairRoots y).card : ℝ)) * exactCollision q x y := by
  have hq2 : 0 < q - 2 := by linarith
  by_cases hx : x = 0
  · simp [tripleRoots_card, pairRoots_card, exactCollision, hx, mul_comm]
  · by_cases hy : y = 0
    · simp [tripleRoots_card, pairRoots_card, exactCollision, hx, hy]
    · by_cases he : x = y
      · simp [tripleRoots_card, pairRoots_card, exactCollision, hy, he]
        have h : (q - 2) * (q - 2) * ((q - 1) / (q - 2)) = (q - 2) * (q - 1) := by
          field_simp [hq2.ne']
        rw [h]
      · simp [tripleRoots_card, pairRoots_card, exactCollision, hx, hy, he]
        nlinarith

/-- A factor that also covers the case when both residues vanish. -/
def primeCollision (p d : ℕ) : ℝ :=
  if 2 < p ∧ p ∣ d then 1 + 1 / ((p : ℝ) - 2) else 1

theorem primeCollision_nonneg (p d : ℕ) : 0 ≤ primeCollision p d := by
  unfold primeCollision
  split
  · rename_i h
    have hp : (2 : ℝ) < p := by exact_mod_cast h.1
    positivity
  · norm_num

private theorem twoLocal_nonneg {p n : ℕ} (hp : 2 ≤ p) : 0 ≤ twoLocal p n := by
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hcard : ((pairRoots (n % p)).card : ℝ) ≤ 2 := by
    rw [pairRoots_card]
    split <;> norm_num
  unfold twoLocal
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)

private theorem threeLocal_nonneg {p n m : ℕ} (hp : p.Prime) (hn : Even n) (hm : Even m) :
    0 ≤ threeLocal p n m := by
  by_cases hp2 : p = 2
  · rw [hp2]
    have hn0 := Nat.even_iff.mp hn
    have hm0 := Nat.even_iff.mp hm
    norm_num [threeLocal, hn0, hm0, tripleRoots_card, pairRoots_card]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hcard : ((tripleRoots (n % p) (m % p)).card : ℝ) ≤ 3 := by
      rw [tripleRoots_card]
      split
      · rw [pairRoots_card]
        split <;> norm_num
      · split <;> norm_num
    unfold threeLocal
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)

theorem prime_local_three_le {p n m : ℕ} (hp : p.Prime) (hn : Even n) (hm : Even m)
    (hnm : n ≤ m) : threeLocal p n m ≤ twoLocal p n * twoLocal p m * primeCollision p (m - n) := by
  by_cases hp2 : p = 2
  · rw [hp2]
    have hn0 := Nat.even_iff.mp hn
    have hm0 := Nat.even_iff.mp hm
    norm_num [twoLocal, threeLocal, primeCollision, hn0, hm0, tripleRoots_card, pairRoots_card]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    let q : ℝ := p
    change 3 ≤ q at hq3
    have hq : 0 < q - 1 := by linarith
    have hq2 : 0 < q - 2 := by linarith
    have hc : exactCollision q (n % p) (m % p) ≤ primeCollision p (m - n) := by
      have hp2lt : 2 < p := by omega
      by_cases hdiv : p ∣ m - n
      · rw [primeCollision, ite_eq_left (And.intro hp2lt hdiv), exactCollision]
        change (if n % p = m % p ∧ n % p ≠ 0 then (q - 1) / (q - 2) else 1) ≤
          1 + 1 / (q - 2)
        have he : (q - 1) / (q - 2) = 1 + 1 / (q - 2) := by
          field_simp [hq2.ne']
          ring
        rw [he]
        split
        · exact le_rfl
        · have hpos := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hq2.le
          linarith
      · have hne : n % p ≠ m % p := fun h => hdiv ((Nat.modEq_iff_dvd' hnm).mp h)
        simp [primeCollision, exactCollision, hdiv, hne]
    have hraw := local_three_comparison q hq3 (n % p) (m % p)
    calc
      threeLocal p n m = q^2 / (q - 1)^4 *
          ((q - ((tripleRoots (n % p) (m % p)).card : ℝ)) * (q - 1)) := by
        change q^2 * (q - ((tripleRoots (n % p) (m % p)).card : ℝ)) / (q - 1)^3 = _
        field_simp [hq.ne']
      _ ≤ q^2 / (q - 1)^4 * ((q - ((pairRoots (n % p)).card : ℝ)) *
          (q - ((pairRoots (m % p)).card : ℝ)) * exactCollision q (n % p) (m % p)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = twoLocal p n * twoLocal p m * exactCollision q (n % p) (m % p) := by
        change _ = (q * (q - ((pairRoots (n % p)).card : ℝ)) / (q - 1)^2) *
          (q * (q - ((pairRoots (m % p)).card : ℝ)) / (q - 1)^2) * _
        field_simp [hq.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hc
        (mul_nonneg (twoLocal_nonneg hp.two_le) (twoLocal_nonneg hp.two_le))

theorem truncated_singular_three_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n m : ℕ}
    (hn : Even n) (hm : Even m) (hnm : n ≤ m) :
    (∏ p ∈ P, threeLocal p n m) ≤
      (∏ p ∈ P, twoLocal p n) * (∏ p ∈ P, twoLocal p m) *
        (∏ p ∈ P.filter (fun p => 2 < p ∧ p ∣ m - n), (1 + 1 / ((p : ℝ) - 2))) := by
  calc
    _ ≤ ∏ p ∈ P, twoLocal p n * twoLocal p m * primeCollision p (m - n) :=
      Finset.prod_le_prod₀ (fun p hp => threeLocal_nonneg (hP p hp) hn hm)
        (fun p hp => prime_local_three_le (hP p hp) hn hm hnm)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp [primeCollision, Finset.prod_ite]

theorem truncated_singular_three_le_without_three (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n m : ℕ} (hn : Even n) (hm : Even m) (hnm : n ≤ m) :
    (∏ p ∈ P, threeLocal p n m) ≤
      2 * (∏ p ∈ P, twoLocal p n) * (∏ p ∈ P, twoLocal p m) *
        (∏ p ∈ P.filter (fun p => 3 < p ∧ p ∣ m - n), (1 + 1 / ((p : ℝ) - 2))) := by
  let F := P.filter (fun p => 2 < p ∧ p ∣ m - n)
  let G := P.filter (fun p => 3 < p ∧ p ∣ m - n)
  let a (p : ℕ) := 1 + 1 / ((p : ℝ) - 2)
  have hG : F.erase 3 = G := by
    ext p
    simp only [F, G, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp, h2, hd⟩
      exact ⟨hp, by omega, hd⟩
    · rintro ⟨hp, h3, hd⟩
      exact ⟨by omega, hp, by omega, hd⟩
  have hGn : 0 ≤ ∏ p ∈ G, a p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by
      have hp3 : 3 < p := (Finset.mem_filter.mp hp).2.1
      exact_mod_cast (show 2 < p by omega)
    dsimp [a]
    positivity
  have hprod : (∏ p ∈ F, a p) ≤ 2 * ∏ p ∈ G, a p := by
    by_cases h3 : 3 ∈ F
    · rw [← Finset.prod_erase_mul _ _ h3, hG]
      have ha : a 3 = 2 := by norm_num [a]
      rw [ha, mul_comm]
    · rw [Finset.erase_eq_of_notMem h3] at hG
      rw [hG]
      linarith
  calc
    _ ≤ (∏ p ∈ P, twoLocal p n) * (∏ p ∈ P, twoLocal p m) * ∏ p ∈ F, a p :=
      truncated_singular_three_le P hP hn hm hnm
    _ ≤ (∏ p ∈ P, twoLocal p n) * (∏ p ∈ P, twoLocal p m) *
          (2 * ∏ p ∈ G, a p) := by
      apply mul_le_mul_of_nonneg_left hprod
      exact mul_nonneg (Finset.prod_nonneg fun p hp => twoLocal_nonneg (hP p hp).two_le)
        (Finset.prod_nonneg fun p hp => twoLocal_nonneg (hP p hp).two_le)
    _ = _ := by
      change _ = 2 * (∏ p ∈ P, twoLocal p n) * (∏ p ∈ P, twoLocal p m) * ∏ p ∈ G, a p
      ring

/-- The n-dependent part of the Goldbach singular series, normalized to be at
least one. -/
def targetSingular (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))

private theorem correction_one_le {p : ℕ} (hp : 2 < p) :
    (1 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) := by
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr hpr.le))

theorem targetSingular_one_le (n : ℕ) : 1 ≤ targetSingular n :=
  Finset.one_le_prod₀ (fun _ hp => correction_one_le (Finset.mem_filter.mp hp).2)

private theorem prime_local_two_le {p n : ℕ} (hp : p.Prime) (hn : Even n) :
    twoLocal p n ≤ (if p = 2 then (2 : ℝ) else 1) * primeCollision p n := by
  by_cases hp2 : p = 2
  · rw [hp2]
    norm_num [twoLocal, primeCollision, pairRoots_card, Nat.even_iff.mp hn]
  · have hp2lt : 2 < p := by have := hp.two_le; omega
    let q : ℝ := p
    have hq : 2 < q := by
      change (2 : ℝ) < p
      exact_mod_cast hp2lt
    have hq2 : 0 < q - 2 := by linarith
    have hq1 : 0 < q - 1 := by linarith
    rw [ite_eq_right hp2, one_mul]
    by_cases hdiv : p ∣ n
    · have hm : n % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
      rw [primeCollision, ite_eq_left (And.intro hp2lt hdiv)]
      simp only [twoLocal, hm, pairRoots_card, ite_true, Nat.cast_one]
      change q * (q - 1) / (q - 1)^2 ≤ 1 + 1 / (q - 2)
      calc
        _ = 1 + 1 / (q - 1) := by field_simp [hq1.ne']; ring
        _ ≤ _ := add_le_add_right
          (one_div_le_one_div_of_le hq2 (by linarith : q - 2 ≤ q - 1)) _
    · have hm : n % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hdiv
      simp only [primeCollision, hdiv, and_false, ite_false, twoLocal, pairRoots_card, hm,
        Nat.cast_ofNat]
      apply (div_le_iff₀ (sq_pos_of_pos hq1)).mpr
      nlinarith

/-- A finite two-prime singular product is bounded above by twice the normalized
Goldbach factor, uniformly in the truncation. -/
theorem truncated_singular_two_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : Even n) (hnpos : 0 < n) :
    (∏ p ∈ P, twoLocal p n) ≤ 2 * targetSingular n := by
  let F := P.filter (fun p => 2 < p ∧ p ∣ n)
  let G := n.primeFactors.filter (fun p => 2 < p)
  let a (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 2)
  have hsub : F ⊆ G := by
    intro p hp
    obtain ⟨hpP, hp2, hpd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP p hpP, hpd, hnpos.ne'⟩, hp2⟩
  have hcorr : (∏ p ∈ P, primeCollision p n) ≤ targetSingular n := by
    have hprod : (∏ p ∈ P, primeCollision p n) = ∏ p ∈ F, a p := by
      simp [primeCollision, F, a, Finset.prod_ite]
    rw [hprod]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (correction_one_le (Finset.mem_filter.mp hp).2.1))
      (fun p hp _ => correction_one_le (Finset.mem_filter.mp hp).2)
  have hp2 : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
    by_cases h2 : 2 ∈ P
    · simp [Finset.prod_ite_eq', h2]
    · simp [Finset.prod_ite_eq', h2]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * primeCollision p n :=
      Finset.prod_le_prod₀ (fun p hp => twoLocal_nonneg (hP p hp).two_le)
        (fun p hp => prime_local_two_le (hP p hp) hn)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, primeCollision p n) :=
      Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul hp2 hcorr
      (Finset.prod_nonneg fun p _ => primeCollision_nonneg p n) (by norm_num)

private def pairBase (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)^2

private theorem pairBase_bounds {p : ℕ} (hp : 3 ≤ p) : 0 ≤ pairBase p ∧ pairBase p ≤ 1 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < ((p : ℝ) - 1)^2 := sq_pos_of_pos (by linarith)
  constructor
  · unfold pairBase
    exact sub_nonneg.mpr ((div_le_one hpos).mpr (by nlinarith))
  · unfold pairBase
    exact sub_le_self _ (one_div_nonneg.mpr hpos.le)

private theorem base_prefix_product (k : ℕ) :
    (∏ p ∈ Finset.range (k + 3), (if 3 ≤ p then pairBase p else 1)) =
      ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  induction k with
  | zero =>
    have he : (∏ p ∈ Finset.range (0 + 3), (if 3 ≤ p then pairBase p else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hp))]
    rw [he]
    norm_num
  | succ k ih =>
    rw [show k.succ + 3 = (k + 3) + 1 by omega, Finset.prod_range_succ, ih]
    rw [ite_eq_left (show 3 ≤ k + 3 by omega)]
    unfold pairBase
    push_cast
    have hk : (0 : ℝ) ≤ k := by positivity
    rw [show (k : ℝ) + 3 - 1 = (k : ℝ) + 2 by ring]
    field_simp
    ring

private theorem finset_pair_base_lower (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, pairBase p := by
  let K := S.sup id
  let base (p : ℕ) := if 3 ≤ p then pairBase p else 1
  have hSsub : S ⊆ Finset.range (K+3) := by
    intro p hp
    have h := Finset.le_sup (f := id) hp
    simp only [id] at h
    exact Finset.mem_range.mpr (by omega)
  have hbnd (p : ℕ) : 0 ≤ base p ∧ base p ≤ 1 := by
    by_cases hp : 3 ≤ p
    · simpa [base, hp] using pairBase_bounds hp
    · simp [base, hp]
  calc
    _ ≤ ((K : ℝ) + 2) / (2 * ((K : ℝ) + 1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ = ∏ p ∈ Finset.range (K+3), base p := (base_prefix_product K).symm
    _ ≤ ∏ p ∈ S, base p :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hSsub (fun p _ => (hbnd p).1)
        (fun p _ _ => (hbnd p).2)
    _ = _ := Finset.prod_congr rfl fun p hp => ite_eq_left (hS p hp)

private theorem prime_local_two_factorize {p n : ℕ} (hp : p.Prime) (hn : Even n) :
    twoLocal p n = (if p = 2 then (2 : ℝ) else pairBase p) * primeCollision p n := by
  by_cases hp2 : p = 2
  · rw [hp2]
    norm_num [twoLocal, primeCollision, pairRoots_card, Nat.even_iff.mp hn]
  · have hp3 : 2 < p := by have := hp.two_le; omega
    have hpr : (2 : ℝ) < p := by exact_mod_cast hp3
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h2 : 0 < (p : ℝ) - 2 := by linarith
    rw [ite_eq_right hp2]
    by_cases hdiv : p ∣ n
    · have hr : n % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
      simp only [twoLocal, pairRoots_card, hr, ite_true, Nat.cast_one, primeCollision,
        hp3, hdiv, and_self, pairBase]
      field_simp [h1.ne', h2.ne']
      ring
    · have hr : n % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hdiv
      simp only [twoLocal, pairRoots_card, hr, ite_false, Nat.cast_ofNat, primeCollision,
        hdiv, and_false, mul_one, pairBase]
      field_simp [h1.ne']
      ring

/-- A finite Euler product has a uniform lower bound times its divisor factors. -/
theorem truncated_singular_two_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : Even n) :
    (1 / 2 : ℝ) * (∏ p ∈ P.filter (fun p => 2 < p ∧ p ∣ n), (1 + 1 / ((p : ℝ) - 2))) ≤
      ∏ p ∈ P, twoLocal p n := by
  let base (p : ℕ) : ℝ := if p = 2 then 2 else pairBase p
  have hlocal (p : ℕ) (hp : p ∈ P) :
      0 ≤ (if 2 < p then pairBase p else 1) ∧
        (if 2 < p then pairBase p else 1) ≤ base p := by
    by_cases hp2 : p = 2
    · simp [base, hp2]
    · have h3 : 2 < p := by have := (hP p hp).two_le; omega
      simp only [base, ite_eq_left h3, ite_eq_right hp2, le_refl, and_true]
      exact (pairBase_bounds h3).1
  have hb : (1 / 2 : ℝ) ≤ ∏ p ∈ P, base p := calc
    _ ≤ ∏ p ∈ P.filter (fun p => 2 < p), pairBase p :=
      finset_pair_base_lower _ fun p hp => (Finset.mem_filter.mp hp).2
    _ = ∏ p ∈ P, (if 2 < p then pairBase p else 1) := by
      rw [Finset.prod_ite]
      simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)
  have hprod : (∏ p ∈ P, primeCollision p n) =
      ∏ p ∈ P.filter (fun p => 2 < p ∧ p ∣ n), (1 + 1 / ((p : ℝ) - 2)) := by
    simp [primeCollision, Finset.prod_ite]
  rw [← hprod]
  calc
    _ ≤ (∏ p ∈ P, base p) * (∏ p ∈ P, primeCollision p n) :=
      mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun p _ => primeCollision_nonneg p n)
    _ = ∏ p ∈ P, base p * primeCollision p n := Finset.prod_mul_distrib.symm
    _ = _ := Finset.prod_congr rfl fun p hp => (prime_local_two_factorize (hP p hp) hn).symm

/-- If the cutoff dominates the number of possible prime divisors, the omitted
divisor factors cost at most a factor of two. -/
theorem singular_two_cutoff_lower {Q n : ℕ} (hQ : 4 ≤ Q) (hn : Even n) (hnpos : 0 < n)
    (hcut : (n.primeFactors.card : ℝ) * 2 ≤ (Q : ℝ) * Real.log 2) :
    (1 / 4 : ℝ) * targetSingular n ≤
      ∏ p ∈ (Finset.range (Q+1)).filter Nat.Prime, twoLocal p n := by
  let P := (Finset.range (Q+1)).filter Nat.Prime
  let G := n.primeFactors.filter (fun p => 2 < p)
  let near := G.filter (fun p => p ≤ Q)
  let far := G.filter (fun p => ¬ p ≤ Q)
  let a (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 2)
  have hnear : near = P.filter (fun p => 2 < p ∧ p ∣ n) := by
    ext p
    simp only [near, G, P, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hprime, hdiv, _⟩, htwo⟩, hle⟩
      exact ⟨⟨by omega, hprime⟩, htwo, hdiv⟩
    · rintro ⟨⟨hlt, hprime⟩, htwo, hdiv⟩
      exact ⟨⟨⟨hprime, hdiv, hnpos.ne'⟩, htwo⟩, by omega⟩
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := by linarith
  have hfarLocal (p : ℕ) (hp : p ∈ far) : 0 ≤ a p ∧ a p ≤ Real.exp (2 / (Q : ℝ)) := by
    have hpN : Q < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp' : (Q : ℝ) < p := by exact_mod_cast hpN
    have hhalf : (0 : ℝ) < (Q : ℝ) / 2 := by positivity
    have hden : (Q : ℝ) / 2 ≤ (p : ℝ) - 2 := by linarith
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := hhalf.trans_le hden
    constructor
    · dsimp [a]
      positivity
    · calc
        a p ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
          simpa [a, add_comm] using Real.add_one_le_exp (1 / ((p : ℝ) - 2))
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h := one_div_le_one_div_of_le hhalf hden
          convert h using 1
          field_simp [hQpos.ne']
  have hcard : (far.card : ℝ) ≤ (n.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      ((Finset.filter_subset _ G).trans (Finset.filter_subset _ n.primeFactors))
  have hexp : (far.card : ℝ) * (2 / (Q : ℝ)) ≤ Real.log 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hQpos]
    calc
      _ ≤ (n.primeFactors.card : ℝ) * 2 := mul_le_mul_of_nonneg_right hcard (by norm_num)
      _ ≤ _ := by simpa [mul_comm] using hcut
  have hfar : (∏ p ∈ far, a p) ≤ 2 := calc
    _ ≤ ∏ _p ∈ far, Real.exp (2 / (Q : ℝ)) :=
      Finset.prod_le_prod₀ (fun p hp => (hfarLocal p hp).1) (fun p hp => (hfarLocal p hp).2)
    _ = Real.exp ((far.card : ℝ) * (2 / (Q : ℝ))) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp
    _ = 2 := Real.exp_log (by norm_num)
  have hNearNonneg : 0 ≤ ∏ p ∈ near, a p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (correction_one_le (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hsplit : targetSingular n = (∏ p ∈ near, a p) * (∏ p ∈ far, a p) :=
    (Finset.prod_filter_mul_prod_filter_not G (fun p => p ≤ Q) a).symm
  have hb := truncated_singular_two_lower P (fun p hp => (Finset.mem_filter.mp hp).2) hn
  have hmain : targetSingular n ≤ 2 * ∏ p ∈ near, a p := by
    rw [hsplit, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hfar hNearNonneg
  rw [hnear] at hmain
  exact (by linarith only [hmain, hb] :
    (1 / 4 : ℝ) * targetSingular n ≤ ∏ p ∈ P, twoLocal p n)

/-- The product of the positive local coefficients over the cutoff dwarfs the
full normalized factor, since every excluded-sign local factor is at most one. -/
theorem target_singular_le_positive_divisor_product {Q n : ℕ} (hQ : 4 ≤ Q)
    (hn : Even n) (hnpos : 0 < n)
    (hcut : (n.primeFactors.card : ℝ) * 2 ≤ (Q : ℝ) * Real.log 2) :
    (1 / 4 : ℝ) * targetSingular n ≤
      ∏ p ∈ ((Finset.range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n),
        (1 + 1 / ((p : ℝ) - 1)) := by
  let P := (Finset.range (Q+1)).filter Nat.Prime
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  refine (singular_two_cutoff_lower hQ hn hnpos hcut).trans ?_
  calc
    (∏ p ∈ P, twoLocal p n) ≤
        (∏ p ∈ P, (if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1)) := by
      apply Finset.prod_le_prod₀ (fun p hp => twoLocal_nonneg (hP p hp).two_le)
      intro p hp
      have hpr := hP p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      by_cases hd : p ∣ n
      · have hm : n % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        simp only [twoLocal, pairRoots_card, hm, ite_true, Nat.cast_one, ite_eq_left hd]
        apply le_of_eq
        field_simp
        ring
      · have hm : n % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hd
        simp only [twoLocal, pairRoots_card, hm, ite_false, Nat.cast_ofNat, ite_eq_right hd]
        apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
        nlinarith
    _ = _ := by rw [Finset.prod_ite]; simp [P]

end

end ThinReservoir

end

section

open scoped BigOperators
open Finset

namespace ThinReservoir

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

/- The squarefree reindexing and signed powerset argument below generalize the
arithmetic floor in Conjectures.Goldbach.EstermannAlmostAllPolylog. -/

private theorem major_coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => exact (hs (by simp)).elim
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private theorem major_coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

private theorem major_reindex_denominators (Q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) =
      ∑ t ∈ ((range (Q + 1)).filter Nat.Prime).powerset,
        (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2
  symm
  apply sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hprime ht p hp).pos, le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [major_coefficient_not_squarefree n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply mem_powerset.mpr
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hc := major_coefficient_prime_product n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub, fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [major_coefficient_prime_product n t (hprime ht), Complex.ofReal_re]

private theorem signed_powerset_retains_divisors (n : ℕ) (W : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    (∑ t ∈ G.powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p)) / 3 ≤
      ∑ t ∈ (G ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, mul_one, one_mul,
      Finset.empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    congr 1
    apply prod_congr rfl
    intro p hp
    simp [localCoefficient, badFactor, (hB p (mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hc : 0 ≤ localCoefficient p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [localCoefficient, hp'.2, le_of_lt h]
    have hstep (S : Finset ℕ) (hS : p ∉ S) :
        (∑ t ∈ S.powerset, (∏ r ∈ insert p t, localCoefficient r n) *
          W (d * ∏ r ∈ insert p t, r)) =
          localCoefficient p n * ∑ t ∈ S.powerset, (∏ r ∈ t, localCoefficient r n) *
            W ((d * p) * ∏ r ∈ t, r) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have hpt : p ∉ t := fun h => hS (mem_powerset.mp ht h)
      rw [prod_insert hpt, prod_insert hpt, ← mul_assoc d, mul_assoc (localCoefficient p n)]
    rw [insert_union, sum_powerset_insert hpGB, sum_powerset_insert hp, hstep G hp,
      hstep (G ∪ B) hpGB, add_div, mul_div_assoc]
    exact add_le_add (ih hG' d hd)
      (mul_le_mul_of_nonneg_left (ih hG' (d*p) (Nat.mul_pos hd hp'.1.pos)) hc)

/-- In the signed arithmetic main term, retain the mass of every positive
squarefree divisor rather than only the contribution at q = 1. -/
theorem major_weighted_arithmetic_floor {Q n : ℕ} (hn : Even n) (W : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (hcut : ∀ q, Q < q → W q = 0) :
    let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
    (∑ t ∈ G.powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p)) / 3 ≤
      ∑ q ∈ Icc 1 Q, (coefficient q n).re * W q := by
  classical
  let P := (range (Q+1)).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  change _ / 3 ≤ _
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := mem_filter.mp hp
    have hpr := (mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have h := signed_powerset_retains_divisors n W hnonneg hmono B G hB hG 1 zero_lt_one
  rw [hGB] at h
  rw [major_reindex_denominators Q n W hcut]
  simpa only [one_mul] using h

/-- A lower bound for the signed main term in terms of the retained positive
Euler product and a lower bound for its low-denominator weights. -/
theorem major_floor_of_divisor_log_budget {Q R n : ℕ} (hn : Even n) (hR : 1 < R)
    (W : ℕ → ℝ) (hnonneg : ∀ q, 0 ≤ W q)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i) (hcut : ∀ q, Q < q → W q = 0)
    (J : ℝ) (hJ : 0 ≤ J) (hsmall : ∀ d, 0 < d → d ≤ R → J ≤ W d)
    (hbudget : let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
      (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (R : ℝ) / 2) :
    let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
    J / 6 * (∏ p ∈ G, (1 + localCoefficient p n)) ≤
      ∑ q ∈ Icc 1 Q, (coefficient q n).re * W q := by
  classical
  let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
  let u (p : ℕ) := localCoefficient p n
  let T := G.powerset.filter (fun t => (∏ p ∈ t, p) ≤ R)
  have hpG (p : ℕ) (hp : p ∈ G) : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have hu (p : ℕ) (hp : p ∈ G) : 0 ≤ u p := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hpG p hp).one_lt
    simp [u, localCoefficient, (mem_filter.mp hp).2, hp'.le]
  have hratio (p : ℕ) (hp : p ∈ G) : u p / (1 + u p) * Real.log (p : ℝ) =
      Real.log (p : ℝ) / (p : ℝ) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hpG p hp).one_lt
    have hp1' : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans hp1)
    rw [show u p = 1 / ((p : ℝ) - 1) by simp [u, localCoefficient, (mem_filter.mp hp).2]]
    have h : (1 : ℝ) + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
      ring
    rw [h]
    field_simp
  have hcutoff := divisor_weight_cutoff G u R hR hpG hu (by
    exact (Finset.sum_congr rfl hratio).le.trans hbudget)
  have hP (t : Finset ℕ) (ht : t ∈ G.powerset) : 0 ≤ ∏ p ∈ t, u p :=
    Finset.prod_nonneg (fun p hp => hu p (mem_powerset.mp ht hp))
  have hpositive (t : Finset ℕ) (ht : t ∈ G.powerset) : 0 < ∏ p ∈ t, p :=
    Finset.prod_pos (fun p hp => (hpG p (mem_powerset.mp ht hp)).pos)
  have hretained : J * ((∏ p ∈ G, (1 + u p)) / 2) ≤
      ∑ t ∈ G.powerset, (∏ p ∈ t, u p) * W (∏ p ∈ t, p) := calc
    _ ≤ J * (∑ t ∈ T, ∏ p ∈ t, u p) := mul_le_mul_of_nonneg_left hcutoff hJ
    _ = ∑ t ∈ T, J * ∏ p ∈ t, u p := Finset.mul_sum ..
    _ ≤ ∑ t ∈ T, (∏ p ∈ t, u p) * W (∏ p ∈ t, p) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨ht', htd⟩ := mem_filter.mp ht
      rw [mul_comm J]
      exact mul_le_mul_of_nonneg_left (hsmall _ (hpositive t ht') htd) (hP t ht')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t ht _ => mul_nonneg (hP t ht) (hnonneg _))
  have hmain := major_weighted_arithmetic_floor (Q := Q) hn W hnonneg hmono hcut
  have hdiv := div_le_div_of_nonneg_right hretained (by norm_num : (0 : ℝ) ≤ 3)
  change J / 6 * (∏ p ∈ G, (1 + u p)) ≤ _
  calc
    _ = (J * ((∏ p ∈ G, (1 + u p)) / 2)) / 3 := by ring
    _ ≤ _ := hdiv.trans hmain

open MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

/-- The anchored model retains a fixed portion of the positive divisor
product, after the geometric loss from the displacement of m. -/
theorem anchored_model_weighted_floor (M Q R n m : ℕ)
    (hM : 0 < M) (hR : 1 < R) (hRQ : R ≤ Q)
    (hdis : 2*Q ≤ M) (hmode : m ≤ M) (heven : Even n)
    (hbudget : let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
      (∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (R : ℝ) / 2) :
    let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
    (M : ℝ) / 144 * (∏ p ∈ G, (1 + localCoefficient p n)) -
      4 * Real.sqrt Q * ((M : ℝ) - m) ≤ anchoredModel M Q n m := by
  let W (q : ℕ) := if q ≤ Q then kernelMass M (blockWidth M Q q) else 0
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hwr (q : ℕ) : 0 ≤ blockWidth M Q q := by unfold blockWidth; positivity
  have hn' : 0 ≤ (M : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmode)
  have hnon (q : ℕ) : 0 ≤ W q := by
    dsimp only [W]; split_ifs
    · apply intervalIntegral.integral_nonneg (by linarith [hwr q]); intro t _; exact sq_nonneg _
    · rfl
  have hmono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ Q
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (hwr j)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by exact_mod_cast hi) hMr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hMr.le
    · simp only [W, ite_eq_right hj]; exact hnon i
  have hsmall (d : ℕ) (hd : 0 < d) (hdR : d ≤ R) : (M : ℝ) / 24 ≤ W d := by
    have hdQ := hdR.trans hRQ
    rw [show W d = kernelMass M (blockWidth M Q d) by simp [W, hdQ]]
    apply kernelMass_floor hM
    unfold blockWidth
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
    have hdQr : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
    rw [div_le_div_iff₀ (by positivity) (mul_pos hdr hMr)]
    nlinarith only [mul_le_mul_of_nonneg_right hdQr hMr.le,
      mul_nonneg (show (0 : ℝ) ≤ Q by positivity) hMr.le]
  have hsum := major_floor_of_divisor_log_budget heven hR W hnon hmono
    (by intro q hq; simp [W, not_le.mpr hq]) ((M : ℝ) / 24) (by positivity) hsmall hbudget
  have hdiff (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (coefficient q n).re * W q - (coefficient q n).re *
        (∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re) ≤
      ‖coefficient q n‖ * ((M : ℝ) - m) := by
    have hle : blockWidth M Q q ≤ 1/2 := by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hdis' : 2 * (Q : ℝ) ≤ M := by exact_mod_cast hdis
      unfold blockWidth
      apply (div_le_iff₀ (mul_pos (by linarith) hMr)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hq' hMr.le]
    obtain ⟨hpos,hloss⟩ := GoldbachEstermannKernel.loss_on_interval M m hmode
      (neg_le_neg hle) (by linarith [hwr q] : -(blockWidth M Q q) ≤ blockWidth M Q q) hle
    rw [← mul_sub, show W q = kernelMass M (blockWidth M Q q) by simp [W, (mem_Icc.mp hq).2]]
    exact mul_le_mul (Complex.re_le_norm _) hloss hpos (norm_nonneg _)
  have htot := Finset.sum_le_sum hdiff
  rw [sum_sub_distrib, ← sum_mul] at htot
  have hcoef := mul_le_mul_of_nonneg_right (sum_norm_coefficient_le_sqrt Q n) hn'
  dsimp only at hsum ⊢
  unfold anchoredModel
  linarith only [hsum, htot, hcoef]

/-- Uniform version of the anchored major-arc floor in terms of the same
normalized singular factor used for overlap. -/
theorem anchored_model_target_singular_floor (M Q n m : ℕ)
    (hM : 0 < M) (hQ : 4 ≤ Q) (hdis : 2*Q ≤ M) (hmode : m ≤ M)
    (hn : 0 < n) (heven : Even n) (hln : 2 ≤ Real.log (n : ℝ))
    (hlogQ : 2 * Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (Q : ℝ) / 2)
    (hcutQ : 2 * Real.log (n : ℝ) ≤ (Q : ℝ) * (Real.log 2)^2) :
    (M : ℝ) / 576 * targetSingular n -
      4 * Real.sqrt Q * ((M : ℝ) - m) ≤ anchoredModel M Q n m := by
  let G := ((range (Q+1)).filter Nat.Prime).filter (fun p => p ∣ n)
  have hbudget := major_good_divisor_log_budget (Q := Q) (R := Q) hn hln hlogQ
  have hmodel := anchored_model_weighted_floor M Q Q n m hM (by omega) le_rfl
    hdis hmode heven hbudget
  have hcut : (n.primeFactors.card : ℝ) * 2 ≤ (Q : ℝ) * Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply le_of_mul_le_mul_right _ hlog2
    calc
      _ = 2 * ((n.primeFactors.card : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left (prime_divisor_card_log2_le hn) (by norm_num)
      _ ≤ _ := hcutQ.trans_eq (by ring)
  have hpositive := target_singular_le_positive_divisor_product hQ heven hn hcut
  have he : (∏ p ∈ G, (1 + 1 / ((p : ℝ) - 1))) = ∏ p ∈ G, (1 + localCoefficient p n) :=
    Finset.prod_congr rfl fun p hp => by simp [localCoefficient, (Finset.mem_filter.mp hp).2]
  change (1 / 4 : ℝ) * targetSingular n ≤ ∏ p ∈ G, (1 + 1 / ((p : ℝ) - 1)) at hpositive
  rw [he] at hpositive
  have hscaled := mul_le_mul_of_nonneg_left hpositive (by positivity : 0 ≤ (M : ℝ) / 144)
  dsimp only at hmodel
  linarith only [hscaled, hmodel]

end ThinReservoir

end

section

noncomputable section
open Complex Finset MeasureTheory Filter
open scoped BigOperators Interval Classical Topology

namespace ThinReservoirShortAP
open OAI.Ostmann V1e V82 V6i Vex V9m

/-- The pointwise kernel bounds here follow the verified DyadicCellShortPrimeFloor
argument, using the equivalent explicit formula declarations already in our imports. -/
theorem fixed_increment_weight_bound (X y h : ℝ) (ρ : ℂ)
    (hX : 2 ≤ X) (hy : X/2 ≤ y) (hh : 0 ≤ h)
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖Ve y h ρ‖ ≤ 2*h*X^(ρ.re-1) := by
  have hXp : 0 < X := by linarith
  have hhalf : 0 < X/2 := by positivity
  have hfac : (2 : ℝ)^(1-ρ.re) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 1-ρ.re ≤ 1 by linarith)).trans_eq (Real.rpow_one 2)
  have hweight : (X/2)^(ρ.re-1) ≤ 2*X^(ρ.re-1) := by
    rw [Real.div_rpow hXp.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(ρ.re-1) = 1-ρ.re by ring]
    nlinarith [mul_le_mul_of_nonneg_left hfac
      (show 0 ≤ X^(ρ.re-1) by positivity)]
  rw [Vmc y h ρ hρ0]
  have hb : ∀ u ∈ Set.uIoc y (y+h),
      ‖(u : ℂ)^(ρ-1)‖ ≤ 2*X^(ρ.re-1) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : y ≤ y+h)] at hu
    have hXu : X/2 ≤ u := hy.trans hu.1.le
    have hup : 0 < u := hhalf.trans_le hXu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    simp only [Complex.sub_re, Complex.one_re]
    exact (Real.rpow_le_rpow_of_nonpos hhalf hXu (by linarith : ρ.re-1 ≤ 0)).trans hweight
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [add_sub_cancel_left, abs_of_nonneg hh, mul_assoc, mul_comm,
    mul_left_comm] using hi

theorem smoothed_packet_low_bound {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (X y h δ : ℝ) (hX : 2 ≤ X) (hy : X ≤ y)
    (hh : 0 ≤ h) (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hρ0 : ∀ i ∈ S, 0 < (ρ i).re) (hρ1 : ∀ i ∈ S, (ρ i).re ≤ 1) :
    ‖V3q (fun u => ∑ i ∈ S, Ve u h (ρ i)) δ y‖ ≤
      2*h*(∑ i ∈ S, X^((ρ i).re-1)) := by
  let C := 2*h*(∑ i ∈ S, X^((ρ i).re-1))
  have hb : ∀ u ∈ Set.uIoc (y-δ) y,
      ‖∑ i ∈ S, Ve u h (ρ i)‖ ≤ C := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : y-δ ≤ y)] at hu
    calc
      _ ≤ ∑ i ∈ S, ‖Ve u h (ρ i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, 2*h*X^((ρ i).re-1) := by
        apply sum_le_sum
        intro i hi
        exact fixed_increment_weight_bound X u h (ρ i) hX (by linarith [hu.1])
          hh (hρ0 i hi) (hρ1 i hi)
      _ = C := by simp only [C, mul_sum]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hi' : ‖∫ u in y-δ..y, ∑ i ∈ S, Ve u h (ρ i)‖ ≤ C*δ := by
    simpa only [sub_sub_cancel, abs_of_nonneg hδ.le] using hi
  rw [V3q, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hδ.le]
  calc
    _ ≤ δ⁻¹*(C*δ) := mul_le_mul_of_nonneg_left hi' (by positivity)
    _ = _ := by dsimp [C]; field_simp

theorem integrated_zero_weight_bound (X u : ℝ) (ρ : ℂ)
    (hX : 2 ≤ X) (hu : X/2 ≤ u) (hu3 : u ≤ 3*X)
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) (hγ : 0 < |ρ.im|) :
    ‖Vbb u ρ‖ ≤ 9*X^2*(X^(ρ.re-1)/|ρ.im|^2) := by
  have hXp : 0 < X := by linarith
  have hup : 0 < u := by linarith
  have hp : u^ρ.re ≤ 3*X^ρ.re := by
    calc
      _ ≤ (3*X)^ρ.re := Real.rpow_le_rpow hup.le hu3 hρ0.le
      _ = (3 : ℝ)^ρ.re * X^ρ.re := Real.mul_rpow (by norm_num) hXp.le
      _ ≤ 3*X^ρ.re := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          hρ1).trans_eq (Real.rpow_one 3)
  have hid : X*X^ρ.re = X^2*X^(ρ.re-1) := by
    have he1 : X*X^ρ.re = X^(1+ρ.re) := by
      rw [Real.rpow_add hXp, Real.rpow_one]
    have he2 : X^2*X^(ρ.re-1) = X^((2 : ℝ)+(ρ.re-1)) := by
      rw [Real.rpow_add hXp, Real.rpow_two]
    rw [he1, he2]
    congr 1
    ring
  rw [Vbb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hup.le,
    Vf, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup]
  calc
    _ ≤ (3*X)*((3*X^ρ.re)*(1/|ρ.im|^2)) := by
      exact mul_le_mul hu3 (mul_le_mul hp (Vsc ρ hγ)
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [show (3*X)*((3*X^ρ.re)*(1/|ρ.im|^2)) =
        9*(X*X^ρ.re)/|ρ.im|^2 by ring, hid]; ring

theorem smoothed_packet_high_bound {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (X y h δ : ℝ) (hX : 2 ≤ X) (hy : X ≤ y) (hy2 : y ≤ 2*X)
    (hh : 0 ≤ h) (hhX : h ≤ X) (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hρ0 : ∀ i ∈ S, 0 < (ρ i).re) (hρ1 : ∀ i ∈ S, (ρ i).re ≤ 1)
    (hγ : ∀ i ∈ S, 0 < |(ρ i).im|) :
    ‖V3q (fun u => ∑ i ∈ S, Ve u h (ρ i)) δ y‖ ≤
      (36*X^2/δ)*(∑ i ∈ S, X^((ρ i).re-1)/|(ρ i).im|^2) := by
  rw [← V86.Vgj S ρ y h δ hδ
    (by linarith) hh hρ0]
  let R := 9*X^2*(∑ i ∈ S, X^((ρ i).re-1)/|(ρ i).im|^2)
  have hb (u : ℝ) (hu : X/2 ≤ u) (hu3 : u ≤ 3*X) :
      ‖∑ i ∈ S, Vbb u (ρ i)‖ ≤ R := by
    calc
      _ ≤ ∑ i ∈ S, ‖Vbb u (ρ i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, 9*X^2*(X^((ρ i).re-1)/|(ρ i).im|^2) := by
        apply sum_le_sum
        intro i hi
        exact integrated_zero_weight_bound X u (ρ i) hX hu hu3
          (hρ0 i hi) (hρ1 i hi) (hγ i hi)
      _ = R := by simp only [R, mul_sum]
  have ht := Vun (fun u => ∑ i ∈ S, Vbb u (ρ i))
    y h δ R hδ
    (hb (y+h) (by linarith) (by linarith))
    (hb (y+h-δ) (by linarith) (by linarith))
    (hb y (by linarith) (by linarith))
    (hb (y-δ) (by linarith) (by linarith))
  exact ht.trans_eq (by dsimp [R]; ring)

theorem smoothed_packet_filter_add {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (P : ι → Prop) [DecidablePred P] (y h δ : ℝ)
    (hδ : 0 < δ) (hy : δ < y) (hh : 0 ≤ h)
    (hρ : ∀ i ∈ S, 0 < (ρ i).re) :
    V3q (fun u => ∑ i ∈ S, Ve u h (ρ i)) δ y =
      V3q (fun u => ∑ i ∈ S.filter P, Ve u h (ρ i)) δ y +
      V3q (fun u => ∑ i ∈ S.filter (fun i => ¬ P i),
        Ve u h (ρ i)) δ y := by
  rw [← V86.Vgj S ρ y h δ hδ hy hh hρ,
    ← V86.Vgj (S.filter P) ρ y h δ
      hδ hy hh (fun i hi => hρ i (mem_filter.mp hi).1),
    ← V86.Vgj
      (S.filter (fun i => ¬ P i)) ρ y h δ hδ hy hh
        (fun i hi => hρ i (mem_filter.mp hi).1)]
  have he : (fun u => ∑ i ∈ S, Vbb u (ρ i)) =
      (fun u => (∑ i ∈ S.filter P, Vbb u (ρ i)) +
        ∑ i ∈ S.filter (fun i => ¬ P i), Vbb u (ρ i)) := by
    funext u
    exact (sum_filter_add_sum_filter_not S P (fun i => Vbb u (ρ i))).symm
  rw [he, V1gs]

theorem inverse_square_tail_for_dyadic_range {ι : Type*} (S : Finset ι)
    (w t : ι → ℝ) (K V : ℝ) (N : ℕ) (_hK : 0 ≤ K) (hV : 0 < V)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hlo : ∀ i ∈ S, V ≤ t i)
    (hhi : ∀ i ∈ S, t i ≤ (2 : ℝ)^N * V)
    (hcount : ∀ v ≥ V, (∑ i ∈ S.filter (fun i => t i ≤ v), w i) ≤ K * v^2) :
    (∑ i ∈ S, w i / (t i)^2) ≤ 4 * K * (N + 1) := by
  have block {U : ℝ} (hU : 0 < U) (A : Finset ι)
      (hA : ∀ i ∈ A, U ≤ t i ∧ 0 ≤ w i) (hbudget : (∑ i ∈ A, w i) ≤ K*(2*U)^2) :
      (∑ i ∈ A, w i / (t i)^2) ≤ 4*K := by
    calc
      _ ≤ ∑ i ∈ A, w i / U^2 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ht, hw⟩ := hA i hi
        exact div_le_div_of_nonneg_left hw (sq_pos_of_pos hU)
          (pow_le_pow_left₀ hU.le ht 2)
      _ = (∑ i ∈ A, w i) / U^2 := (sum_div _ _ _).symm
      _ ≤ K*(2*U)^2/U^2 := div_le_div_of_nonneg_right hbudget (sq_nonneg U)
      _ = 4*K := by field_simp; ring
  induction N generalizing S V with
  | zero =>
    have hfit : S.filter (fun i => t i ≤ 2*V) = S := by
      apply filter_eq_self.mpr
      intro i hi
      have ht := hhi i hi
      simp only [pow_zero, one_mul] at ht
      linarith
    have hbudget := hcount (2*V) (by linarith)
    rw [hfit] at hbudget
    simpa using block hV S (fun i hi => ⟨hlo i hi, hw i hi⟩) hbudget
  | succ N ih =>
    let A := S.filter (fun i => t i ≤ 2*V)
    let R := S.filter (fun i => ¬t i ≤ 2*V)
    have hA : (∑ i ∈ A, w i / (t i)^2) ≤ 4*K :=
      block hV A (fun i hi => ⟨hlo i (mem_filter.mp hi).1, hw i (mem_filter.mp hi).1⟩)
        (hcount (2*V) (by linarith))
    have hR : (∑ i ∈ R, w i / (t i)^2) ≤ 4 * K * (N + 1) := by
      apply ih R (2*V) (by positivity)
      · exact fun i hi => hw i (mem_filter.mp hi).1
      · exact fun i hi => le_of_not_ge (mem_filter.mp hi).2
      · intro i hi
        simpa only [pow_succ, mul_assoc] using hhi i (mem_filter.mp hi).1
      · intro v hv
        apply le_trans _ (hcount v (by linarith))
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨hiR, hiv⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨(mem_filter.mp hiR).1, hiv⟩
        · exact fun i hi _ => hw i (mem_filter.mp hi).1
    have he : (∑ i ∈ S, w i / (t i)^2) =
        (∑ i ∈ A, w i / (t i)^2) + (∑ i ∈ R, w i / (t i)^2) :=
      (sum_filter_add_sum_filter_not S (fun i => t i ≤ 2*V)
        (fun i => w i / (t i)^2)).symm
    rw [he]
    push_cast
    linarith

theorem inverse_square_tail {ι : Type*} (S : Finset ι)
    (w t : ι → ℝ) (K V U : ℝ) (hK : 0 ≤ K) (hV : 0 < V) (hVU : V ≤ U)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hlo : ∀ i ∈ S, V ≤ t i)
    (hhi : ∀ i ∈ S, t i ≤ U)
    (hcount : ∀ v ≥ V, v ≤ U → (∑ i ∈ S.filter (fun i => t i ≤ v), w i) ≤ K * v^2) :
    (∑ i ∈ S, w i / (t i)^2) ≤ 4 * K * (2 + Real.log (U / V) / Real.log 2) := by
  have hr : 1 ≤ U/V := (le_div_iff₀ hV).2 (by simpa)
  obtain ⟨N, hNlo, hNhi⟩ := exists_nat_pow_near hr (by norm_num : (1 : ℝ) < 2)
  have hcount' (v : ℝ) (hv : V ≤ v) :
      (∑ i ∈ S.filter (fun i => t i ≤ v), w i) ≤ K * v^2 := by
    by_cases hvU : v ≤ U
    · exact hcount v hv hvU
    · have hUle := le_of_not_ge hvU
      have hsame : S.filter (fun i => t i ≤ v) = S.filter (fun i => t i ≤ U) := by
        apply Finset.ext
        intro a
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1, hhi a h.1⟩, fun h => ⟨h.1, h.2.trans hUle⟩⟩
      rw [hsame]
      exact (hcount U hVU le_rfl).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hV.le.trans hVU) hUle 2) hK)
  have happly := inverse_square_tail_for_dyadic_range S w t K V (N+1)
    hK hV hw hlo (fun i hi => (hhi i hi).trans (le_of_lt ((div_lt_iff₀ hV).1 hNhi)))
    hcount'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : (N : ℝ) ≤ Real.log (U/V) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^N) hNlo
    simpa only [Real.log_pow] using h
  apply happly.trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem smoothed_packet_with_quadratic_tail {ι : Type*} (S : Finset ι)
    (ρ : ι → ℂ) (X y h δ V U W K : ℝ)
    (hX : 2 ≤ X) (hy : y ∈ Set.Icc X (2*X))
    (hh : 0 ≤ h) (hhX : h ≤ X) (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hV : 0 < V) (hVU : V ≤ U) (hK : 0 ≤ K)
    (hρ0 : ∀ i ∈ S, 0 < (ρ i).re) (hρ1 : ∀ i ∈ S, (ρ i).re ≤ 1)
    (hheight : ∀ i ∈ S, |(ρ i).im| ≤ U)
    (hlow : (∑ i ∈ S.filter (fun i => |(ρ i).im| ≤ V), X^((ρ i).re-1)) ≤ W)
    (hhigh : ∀ v ≥ V, v ≤ U →
      (∑ i ∈ S.filter (fun i => ¬ |(ρ i).im| ≤ V ∧ |(ρ i).im| ≤ v),
        X^((ρ i).re-1)) ≤ K*v^2) :
    ‖V3q (fun u => ∑ i ∈ S, Ve u h (ρ i)) δ y‖ ≤
      2*h*W + (36*X^2/δ)*(4*K*(2+Real.log (U/V)/Real.log 2)) := by
  let A := S.filter (fun i => |(ρ i).im| ≤ V)
  let R := S.filter (fun i => ¬ |(ρ i).im| ≤ V)
  have hA := smoothed_packet_low_bound A ρ X y h δ hX hy.1 hh hδ hδX
    (fun i hi => hρ0 i (mem_filter.mp hi).1)
    (fun i hi => hρ1 i (mem_filter.mp hi).1)
  have hA' : ‖V3q (fun u => ∑ i ∈ A, Ve u h (ρ i)) δ y‖ ≤ 2*h*W :=
    hA.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hRh (i : ι) (hi : i ∈ R) : V < |(ρ i).im| :=
    lt_of_not_ge (mem_filter.mp hi).2
  have hR := smoothed_packet_high_bound R ρ X y h δ hX hy.1 hy.2 hh hhX hδ hδX
    (fun i hi => hρ0 i (mem_filter.mp hi).1)
    (fun i hi => hρ1 i (mem_filter.mp hi).1)
    (fun i hi => hV.trans (hRh i hi))
  have hTail := inverse_square_tail R (fun i => X^((ρ i).re-1))
    (fun i => |(ρ i).im|) K V U hK hV hVU
    (fun _ _ => by positivity) (fun i hi => (hRh i hi).le)
    (fun i hi => hheight i (mem_filter.mp hi).1)
    (by intro v hv hvU; simpa only [R, filter_filter, and_comm] using hhigh v hv hvU)
  rw [smoothed_packet_filter_add S ρ (fun i => |(ρ i).im| ≤ V) y h δ hδ
    (by linarith [hy.1]) hh hρ0]
  exact (norm_add_le _ _).trans
    (add_le_add hA' (hR.trans (mul_le_mul_of_nonneg_left hTail (by positivity))))

open V1l Vx ThinBoundary

def firstHeight (X : ℝ) : ℝ := X ^ (27 / 100 : ℝ)
def finalHeight (X : ℝ) : ℝ := X ^ (3 / 5 : ℝ)
def smoothingWidth (X : ℝ) : ℝ := X ^ (147 / 200 : ℝ)

structure Bounds (J : ℕ) (X : ℝ) : Prop where
  scale : 4 ≤ X
  logarithm : 1 ≤ Real.log X
  height : 2 ≤ firstHeight X
  width : 1 ≤ smoothingWidth X
  width_upper : smoothingWidth X ≤ X / 2
  modulus : ∀ Q : ℕ, (Q : ℝ) ≤ (Real.log X)^J → (Q : ℝ) ≤ X
  density : ∀ Q : ℕ, (Q : ℝ) ≤ (Real.log X)^J →
    (Q : ℝ)^2 * firstHeight X ≤ (Real.sqrt X) ^ (5 / 9 : ℝ)
  height_budget : ∀ Q : ℕ, (Q : ℝ) ≤ (Real.log X)^J →
    (Q : ℝ) * finalHeight X ≤ X
  conductor : ∀ Q : ℕ, (Q : ℝ) ≤ (Real.log X)^J →
    (Q : ℝ) ≤ (Real.log (Real.sqrt X))^(J+1)

theorem bounds (J : ℕ) : ∀ᶠ X : ℝ in atTop, Bounds J X := by
  have hheight := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27/100)).eventually_ge_atTop (2:ℝ)
  have hwidth := eventual_log_power 0 (53/200) 2 (by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (2*(2:ℝ)^J)
  filter_upwards [eventually_ge_atTop (4:ℝ), hheight, hwidth, hlog,
    eventual_log_power J (2/5) 1 (by norm_num),
    eventual_log_power (2*J) (7/900) 1 (by norm_num)] with
    X hX hV hδ hL hqU hqV
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hL2 : 1 ≤ (2:ℝ)^J := one_le_pow₀ (by norm_num)
  have hL1 : 1 ≤ Real.log X := by linarith
  have hslog : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hX0.le
  have hqU' : (Real.log X)^J ≤ X^(2/5:ℝ) := by simpa using hqU
  have hqV' : (Real.log X)^(2*J) ≤ X^(7/900:ℝ) := by simpa using hqV
  refine ⟨hX, hL1, hV, Real.one_le_rpow hX1 (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · change X^(147/200:ℝ) ≤ X/2
    have hd : (2 : ℝ) ≤ X^(53/200:ℝ) := by simpa using hδ
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    calc
      X^(147/200:ℝ) * 2 ≤ X^(147/200:ℝ) * X^(53/200:ℝ) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = X := by rw [← Real.rpow_add hX0]; norm_num
  · exact fun Q hQ => hQ.trans (hqU'.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one X)))
  · intro Q hQ
    have hq2 : (Q:ℝ)^2 ≤ (Real.log X)^(2*J) := by
      rw [mul_comm 2 J, pow_mul]
      gcongr
    calc
      (Q:ℝ)^2 * firstHeight X ≤ X^(7/900:ℝ)*X^(27/100:ℝ) :=
        mul_le_mul_of_nonneg_right (hq2.trans hqV') (Real.rpow_nonneg hX0.le _)
      _ = (Real.sqrt X)^(5/9:ℝ) := by
        rw [← Real.rpow_add hX0, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; norm_num
  · intro Q hQ
    calc
      (Q:ℝ) * finalHeight X ≤ X^(2/5:ℝ)*X^(3/5:ℝ) :=
        mul_le_mul_of_nonneg_right (hQ.trans hqU') (Real.rpow_nonneg hX0.le _)
      _ = X := by rw [← Real.rpow_add hX0]; norm_num
  · intro Q hQ
    rw [hslog]
    have hh : (2:ℝ)^J ≤ Real.log X / 2 := by linarith
    refine hQ.trans ?_
    calc
      Real.log X ^ J = (2:ℝ)^J * (Real.log X / 2)^J := by rw [← mul_pow]; ring_nf
      _ ≤ (Real.log X / 2)^J * (Real.log X / 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (Real.log X / 2)^(J+1) := (pow_succ _ _).symm

theorem heights (X : ℝ) (hX : 1 ≤ X) : firstHeight X ≤ finalHeight X :=
  Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

private theorem weight_at_sqrt {X : ℝ} (hX : 0 < X) (s : ℝ) :
    (Real.sqrt X) ^ (2*s-2) = X ^ (s-1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le]
  congr 1
  ring

theorem weighted_zeros (A J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ T : ℝ, 2 ≤ T → T ≤ finalHeight X →
      (∑ c ∈ V3b T, X^(c.val.1.re-1)) ≤
        C*(max 1 (T/firstHeight X))^2/(Real.log X)^A ∧
      ∀ (Q : ℕ), 1 ≤ Q → (Q:ℝ) ≤ (Real.log X)^J →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      (∑ i ∈ (V1 χ).V14 T, X^(((V1 χ).zeros i).re-1)) ≤
        C*(max 1 (T/firstHeight X))^2/(Real.log X)^A := by
  obtain ⟨C₀,hC₀,X₀,hprincipal⟩ := ThinWeights.full_principal_log_weight A
  obtain ⟨C₁,hC₁,X₁,hcharacter⟩ := ThinWeights.full_char_weight A
  obtain ⟨X₂,hzg⟩ := Vqx.Vwg A
  obtain ⟨X₃,hcg⟩ := GoldbachPolylogZeroFree.actual_all_zero_gap_polylog A (J+1)
  let C := (2:ℝ)^A*(C₀+C₁)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [bounds J,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (max (max X₀ X₁) (max X₂ X₃))] with X hB hW
  intro T hT hTU
  let W := Real.sqrt X
  let V := firstHeight X
  have hX : 0 < X := by linarith [hB.scale]
  have hX1 : 1 ≤ X := by linarith [hB.scale]
  have hW₀ : X₀ ≤ W := (le_max_left _ _).trans ((le_max_left _ _).trans hW)
  have hW₁ : X₁ ≤ W := (le_max_right _ _).trans ((le_max_left _ _).trans hW)
  have hW₂ : X₂ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW)
  have hW₃ : X₃ ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans hW)
  have hV : 0 < V := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hB.height
  have hTU' : T ≤ X := by
    exact hTU.trans ((Real.rpow_le_rpow_of_exponent_le hX1
      (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one X))
  have hXW : W^2 = X := Real.sq_sqrt hX.le
  have hL : 2*Real.log W = Real.log X := by
    dsimp [W]
    rw [Real.log_sqrt hX.le]
    ring
  have hL0 : 0 < Real.log X := by linarith [hB.logarithm]
  have hQlog (Q : ℕ) (hQ : 1 ≤ Q) (hTQ : (Q : ℝ) ≤ (Real.log X)^J) :
      Real.log ((Q : ℝ)*T) ≤ 2*Real.log W := by
    have hTpos : 0 < T := by linarith
    have hQpos : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hL]
    exact Real.log_le_log (mul_pos hQpos hTpos)
      ((mul_le_mul_of_nonneg_left hTU hQpos.le).trans (hB.height_budget Q hTQ))
  have hcharge (D : ℝ) (hD : D ≤ C₀+C₁) :
      D*(max 1 (V⁻¹*T))^2/(Real.log W)^A ≤
        C*(max 1 (T/V))^2/(Real.log X)^A := by
    have hlogW : Real.log W = Real.log X/2 := by linarith
    rw [hlogW, div_pow, div_div_eq_mul_div, show V⁻¹*T = T/V by rw [div_eq_mul_inv]; ring]
    change (D*(max 1 (T/V))^2*2^A)/(Real.log X)^A ≤ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [C]
    calc
      D*(max 1 (T/V))^2*2^A = ((2:ℝ)^A*D)*(max 1 (T/V))^2 := by ring
      _ ≤ _ := by gcongr
  constructor
  · have ht : Real.log T ≤ 2*Real.log W := by
      rw [hL]
      exact Real.log_le_log (by linarith) hTU'
    have hVdensity : V ≤ W^(5/9:ℝ) := by
      have hOne : (1:ℝ) ≤ (Real.log X)^J := one_le_pow₀ hB.logarithm
      simpa only [Nat.cast_one, one_pow, one_mul] using (hB.density 1 (by simpa using hOne))
    have hu := hprincipal W T V⁻¹ hW₀ hT (inv_pos.mpr hV)
      (by simpa using hVdensity) ht (V3b T)
      (fun c hc => (V5l _ _).mp hc)
      (fun c hc => ⟨c.property.1.1.le,
        hzg W hW₂ c (hXW ▸ ((V5l T c).mp hc).trans hTU')⟩)
    simpa only [W, V, weight_at_sqrt hX] using (hu.trans (hcharge C₀ (by linarith)))
  · intro Q hQ hTQ χ hχ
    have hχcut : (χ.modulus:ℝ) ≤ (Real.log W)^(J+1) :=
      (show (χ.modulus:ℝ) ≤ Q by exact_mod_cast hχ).trans (hB.conductor Q hTQ)
    have hcUpper (i : ℕ) (hi : i ∈ (V1 χ).V14 T) :
        ((V1 χ).zeros i).re ≤ 1 - V2j A W :=
      hcg W hW₃ χ hχcut i (hXW ▸ (((V1 χ).V2r T i).mp hi).trans hTU')
    have hu := hcharacter Q hQ W T V⁻¹ hW₁ hT (inv_pos.mpr hV)
      (by simpa using hB.density Q hTQ) (hQlog Q hQ hTQ)
      {χ} (fun ξ hξ => (mem_singleton.mp hξ).symm ▸ hχ)
    have hfit : ((V1 χ).V14 T).filter
        (fun i => 0 ≤ ((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re ≤ 1 - V2j A W) =
        (V1 χ).V14 T :=
      filter_eq_self.mpr (fun i hi => ⟨((V1 χ).in_strip i).1.le, hcUpper i hi⟩)
    simp only [W, sum_singleton, hfit, weight_at_sqrt hX] at hu
    exact hu.trans (hcharge C₁ (by linarith))

theorem packet_bound {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (A : ℕ)
    {X y h C : ℝ} {J : ℕ} (hB : Bounds J X) (hy : y ∈ Set.Icc X (2*X))
    (hhlo : X^(37/50:ℝ) ≤ h) (hhhi : h ≤ X) (hC : 0 ≤ C)
    (hρ : ∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re ≤ 1 ∧ |(ρ i).im| ≤ finalHeight X)
    (hw : ∀ T : ℝ, 2 ≤ T → T ≤ finalHeight X →
      (∑ i ∈ S.filter (fun i => |(ρ i).im| ≤ T), X^((ρ i).re-1)) ≤
        C*(max 1 (T/firstHeight X))^2/(Real.log X)^(A+1)) :
    ‖V3q (fun u => ∑ i ∈ S, Ve u h (ρ i)) (smoothingWidth X) y‖ ≤
      (2+144*(2+1/Real.log 2))*C*h/(Real.log X)^A := by
  let V := firstHeight X
  let U := finalHeight X
  let δ := smoothingWidth X
  let L := Real.log X
  have hX : 0 < X := by linarith [hB.scale]
  have hX1 : 1 ≤ X := by linarith [hB.scale]
  have hV : 0 < V := lt_of_lt_of_le (by norm_num) hB.height
  have hδ : 0 < δ := lt_of_lt_of_le (by norm_num) hB.width
  have hVU : V ≤ U := heights X hX1
  have hL : 1 ≤ L := hB.logarithm
  have hL0 : 0 < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh0 : 0 ≤ h := (Real.rpow_nonneg hX.le _).trans hhlo
  let W := C/L^(A+1)
  let K := C/(V^2*L^(A+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlow : (∑ i ∈ S.filter (fun i => |(ρ i).im| ≤ V), X^((ρ i).re-1)) ≤ W := by
    have hb := hw V hB.height hVU
    change _ ≤ C*(max 1 (V/V))^2/L^(A+1) at hb
    simpa only [W, div_self hV.ne', max_self, one_pow, mul_one] using hb
  have hhigh (v : ℝ) (hv : V ≤ v) (hvU : v ≤ U) :
      (∑ i ∈ S.filter (fun i => ¬ |(ρ i).im| ≤ V ∧ |(ρ i).im| ≤ v),
        X^((ρ i).re-1)) ≤ K*v^2 := by
    have ho := hw v (hB.height.trans hv) hvU
    have hvV : 1 ≤ v/V := (le_div_iff₀ hV).2 (by simpa)
    rw [max_eq_right hvV] at ho
    apply le_trans _ (ho.trans_eq ?_)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
      · intro i hi _
        positivity
    · dsimp [K, L]
      rw [div_pow]
      field_simp
  have hpacket := smoothed_packet_with_quadratic_tail S ρ X y h δ V U W K
    (by linarith [hB.scale]) hy hh0 hhhi hδ hB.width_upper hV hVU hK
    (fun i hi => (hρ i hi).1) (fun i hi => (hρ i hi).2.1)
    (fun i hi => (hρ i hi).2.2) hlow hhigh
  have huX : U ≤ X := (Real.rpow_le_rpow_of_exponent_le hX1
    (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hv1 : 1 ≤ V := by linarith [hB.height]
  have hUV : U/V ≤ X := (div_le_iff₀ hV).2 (huX.trans (by nlinarith))
  have hlog : Real.log (U/V) ≤ L :=
    Real.log_le_log (div_pos (hV.trans_le hVU) hV) hUV
  have hf : 2+Real.log (U/V)/Real.log 2 ≤ (2+1/Real.log 2)*L := by
    have hd := div_le_div_of_nonneg_right hlog hlog2.le
    dsimp [L] at hL
    calc
      _ ≤ 2 + L/Real.log 2 := add_le_add_right hd 2
      _ ≤ (2+1/Real.log 2)*L := by nlinarith [show 1 ≤ L from hL, show L/Real.log 2 = (1/Real.log 2)*L by ring]
  have hvolume : X^2/(δ*V^2) ≤ h := by
    have he : δ*V^2 = X^(51/40:ℝ) := by
      dsimp [δ, V, smoothingWidth, firstHeight]
      rw [← Real.rpow_two, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
      norm_num
    rw [he, ← Real.rpow_natCast, ← Real.rpow_sub hX]
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ hhlo
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlower : W ≤ C/L^A := by
    dsimp [W]
    rw [pow_succ]
    exact div_le_div_of_nonneg_left hC (pow_pos hL0 _) (by nlinarith [pow_nonneg hL0.le A])
  apply hpacket.trans
  calc
    _ ≤ 2*h*(C/L^A) + (36*X^2/δ)*(4*K*((2+1/Real.log 2)*L)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlower (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity))
    _ = 2*h*(C/L^A) + 144*(2+1/Real.log 2)*C/L^A*(X^2/(δ*V^2)) := by
      dsimp [K]
      rw [pow_succ L A]
      field_simp
      ring
    _ ≤ 2*h*(C/L^A) + 144*(2+1/Real.log 2)*C/L^A*h := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hvolume
        (show 0 ≤ 144*(2+1/Real.log 2)*C/L^A by positivity)) _
    _ = _ := by ring

theorem formula_budget (A J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ (Real.log X)^J →
      smoothingWidth X * Real.log X +
        Real.sqrt X * Real.log X / smoothingWidth X +
        (Q : ℝ)^2 * X^2 * Real.log ((Q : ℝ) * finalHeight X) /
          (smoothingWidth X * finalHeight X) ≤ 3 * X^(37/50:ℝ)/(Real.log X)^A := by
  filter_upwards [bounds J,
    eventual_log_power (A+1) (1/200) 1 (by norm_num),
    eventual_log_power (A+(2*J+1)) (3/40) 1 (by norm_num)] with X hB hlog₁ hlog₂
  intro Q hQ hq
  let δ := smoothingWidth X
  let U := finalHeight X
  let L := Real.log X
  let B := X^(37/50:ℝ)/L^A
  have hx : 0 < X := by linarith [hB.scale]
  have hx1 : 1 ≤ X := by linarith [hB.scale]
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hB.logarithm
  have hδ : 0 < δ := lt_of_lt_of_le zero_lt_one hB.width
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) (hB.height.trans (heights X hx1))
  have hq0 : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2 : (Q:ℝ)^2 ≤ L^(2*J) := by
    rw [mul_comm 2 J, pow_mul]
    exact pow_le_pow_left₀ hq0.le hq 2
  have hlogq : Real.log ((Q:ℝ)*U) ≤ L := Real.log_le_log (mul_pos hq0 hU)
    (hB.height_budget Q hq)
  have hlogq0 : 0 ≤ Real.log ((Q:ℝ)*U) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ) (by linarith [hB.height.trans (heights X hx1)]))
  have hfirst : δ*L ≤ B := by
    apply (le_div_iff₀ (pow_pos hl _)).2
    calc
      δ*L*L^A = δ*L^(A+1) := by rw [pow_succ]; ring
      _ ≤ δ*X^(1/200:ℝ) := mul_le_mul_of_nonneg_left (by simpa [L] using hlog₁) hδ.le
      _ = _ := by dsimp [δ, smoothingWidth]; rw [← Real.rpow_add hx]; norm_num
  have hsecond : Real.sqrt X*L/δ ≤ B := by
    have hs : Real.sqrt X ≤ δ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/2:ℝ) ≤ 147/200)
    apply le_trans _ hfirst
    apply (div_le_iff₀ hδ).2
    calc
      Real.sqrt X*L ≤ δ*L := mul_le_mul_of_nonneg_right hs hl.le
      _ ≤ δ*L*δ := le_mul_of_one_le_right (by positivity) hB.width
  have hpow : X^2 / (δ*U) = X^(133/200:ℝ) := by
    dsimp [δ, U, smoothingWidth, finalHeight]
    rw [← Real.rpow_add hx, ← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  have hthird : (Q:ℝ)^2*X^2*Real.log ((Q:ℝ)*U)/(δ*U) ≤ B := by
    calc
      _ ≤ L^(2*J)*X^2*L/(δ*U) := by gcongr
      _ = (X^2/(δ*U))*L^(2*J+1) := by rw [pow_succ]; ring
      _ = X^(133/200:ℝ)*L^(2*J+1) := by rw [hpow]
      _ ≤ B := by
        apply (le_div_iff₀ (pow_pos hl _)).2
        calc
          X^(133/200:ℝ)*L^(2*J+1)*L^A = X^(133/200:ℝ)*L^(A+(2*J+1)) := by
            rw [pow_add]; ring
          _ ≤ X^(133/200:ℝ)*X^(3/40:ℝ) :=
            mul_le_mul_of_nonneg_left (by simpa [L] using hlog₂) (by positivity)
          _ = X^(37/50:ℝ) := by rw [← Real.rpow_add hx]; norm_num
  have hs : δ*L + Real.sqrt X*L/δ + (Q:ℝ)^2*X^2*Real.log ((Q:ℝ)*U)/(δ*U) ≤ 3*B := by
    linarith
  simpa only [δ, L, U, B, mul_div_assoc] using hs

open V7e

theorem twisted_windows (A J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (y : ℝ) (h : ℕ),
      y ∈ Set.Icc X (2*X) → X^(37/50:ℝ) ≤ (h:ℝ) → (h:ℝ) ≤ X →
      ‖V42 h y‖ ≤ C*(h:ℝ)/(Real.log X)^A ∧
      ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ (Real.log X)^J →
        ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
          ‖V4q χ h y‖ ≤ C*(h:ℝ)/(Real.log X)^A := by
  obtain ⟨D₀,hD₀,hprincipal⟩ := V86.V10s
  obtain ⟨D₁,hD₁,hprimitive⟩ := BeaumontPolylogBoundary.largeModulus_V10t
  obtain ⟨K,hK,hweight⟩ := weighted_zeros (A+1) J
  let D : ℝ := 2+144*(2+1/Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  let C := 3*(D₀+D₁)+D*K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [bounds J, formula_budget A J, hweight] with X hB hbudget hw
  intro y h hy hlo hhi
  let δ := smoothingWidth X
  let U := finalHeight X
  have hx1 : 1 ≤ X := by linarith [hB.scale]
  have hU : 2 ≤ U := hB.height.trans (heights X hx1)
  have hL : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hB.logarithm
  have hQ1 : (1:ℝ) ≤ (Real.log X)^J := one_le_pow₀ hB.logarithm
  have hB1 := hbudget 1 le_rfl (by simpa using hQ1)
  have hcombine {r p : ℂ} (E : ℝ) (hE : 0 ≤ E) (hE2 : E ≤ D₀+D₁)
      (herr : ‖r+p‖ ≤ E*(3*X^(37/50:ℝ)/(Real.log X)^A))
      (hpacket : ‖p‖ ≤ D*K*(h:ℝ)/(Real.log X)^A) :
      ‖r‖ ≤ C*(h:ℝ)/(Real.log X)^A := by
    calc
      ‖r‖ = ‖(r+p)-p‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖r+p‖+‖p‖ := norm_sub_le _ _
      _ ≤ E*(3*X^(37/50:ℝ)/(Real.log X)^A)+D*K*(h:ℝ)/(Real.log X)^A := by
        exact add_le_add herr hpacket
      _ ≤ E*(3*(h:ℝ)/(Real.log X)^A)+D*K*(h:ℝ)/(Real.log X)^A := by
        gcongr
      _ ≤ (D₀+D₁)*(3*(h:ℝ)/(Real.log X)^A)+D*K*(h:ℝ)/(Real.log X)^A := by
        gcongr
      _ = _ := by dsimp [C]; ring
  constructor
  · have herr := hprincipal X y δ U h hB.scale hy hhi hB.width hB.width_upper hU
    have hpacket := packet_bound (V3b U) (fun c => c.val.1) A hB hy hlo hhi hK.le
      (fun c hc => ⟨c.property.1.1, c.property.1.2.1.le, (V5l _ _).mp hc⟩)
      (by
        intro T hT hTU
        rw [show (V3b U).filter (fun c => |c.val.1.im| ≤ T) = V3b T by
          ext c
          simp only [mem_filter, V5l]
          exact ⟨fun h => h.2, fun h => ⟨h.trans hTU,h⟩⟩]
        exact (hw T hT hTU).1)
    apply hcombine D₀ hD₀.le (by linarith) _ hpacket
    apply herr.trans
    apply mul_le_mul_of_nonneg_left _ hD₀.le
    simpa only [Nat.cast_one, one_pow, one_mul, δ, U] using hB1
  · intro Q hQ hq χ hχ
    have herr := hprimitive Q hQ X y δ U h hB.scale hy hhi hB.width hB.width_upper hU
      (hB.modulus Q hq) χ hχ
    have hpacket := packet_bound ((V1 χ).V14 U) (V1 χ).zeros A hB hy hlo hhi hK.le
      (fun i hi => ⟨((V1 χ).in_strip i).1, ((V1 χ).in_strip i).2.le, ((V1 χ).V2r _ _).mp hi⟩)
      (by
        intro T hT hTU
        rw [show ((V1 χ).V14 U).filter (fun i => |((V1 χ).zeros i).im| ≤ T) = (V1 χ).V14 T by
          ext i
          simp only [mem_filter, ComplexZeroEnumeration.V2r]
          exact ⟨fun h => h.2, fun h => ⟨h.trans hTU,h⟩⟩]
        exact (hw T hT hTU).2 Q hQ hq χ hχ)
    apply hcombine D₁ hD₁.le (by linarith) _ hpacket
    exact herr.trans (mul_le_mul_of_nonneg_left (hbudget Q hQ hq) hD₁.le)

open ArithmeticFunction V2h V5d Vel

theorem prime_windows (A J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∀ y h : ℕ, X ≤ y → y ≤ 2*X → (X:ℝ)^(37/50:ℝ) ≤ (h:ℝ) → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (Real.log (X:ℝ))^J →
      GBSkirtVariance.reducedMax (Ioc y (y+h)) q ≤ C*(h:ℝ)/(Real.log (X:ℝ))^A := by
  obtain ⟨C,hC,htw⟩ := twisted_windows A J
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hb₀ := hcast.eventually (bounds J)
  have htw' := hcast.eventually htw
  have habs := hcast.eventually (eventual_log_power (A+1) (6/25) 17 (by norm_num))
  refine ⟨C+1,by positivity, eventually_atTop.1 ?_⟩
  filter_upwards [hb₀, htw', habs] with X hB htw hsmall
  intro y h hy hy2 hlo hhi q hq hqsmall
  let I := Ioc y (y+h)
  let L := Real.log (X:ℝ)
  let B := C*(h:ℝ)/L^A
  have hX4 : 4 ≤ X := by exact_mod_cast hB.scale
  have hx : (0:ℝ) < X := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hB.logarithm
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq.out
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  obtain ⟨hprincipal,hprimitive⟩ := htw (y:ℝ) h
    ⟨by exact_mod_cast hy, by exact_mod_cast hy2⟩ hlo (by exact_mod_cast hhi)
  have hprim (χ : DirichletCharacter ℂ q) :
      ‖V3n I (fun k => (vonMangoldt k : ℂ)) χ.primitiveCharacter‖ ≤ B := by
    have heq : V9a h (y:ℝ) = I := by simp [V9a, I]
    rw [←heq]
    by_cases hc : χ = 1
    · subst χ
      rw [V1jt]
      exact hprincipal
    · rw [V1ju χ hc]
      exact hprimitive q hq1 hqsmall (Vni χ hc) (V18g χ hc)
  have hsum : V8t q I ≤ (q.totient:ℝ)*B := by
    rw [← V116]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, B := sum_le_sum (fun χ _ => hprim χ)
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        congr 1
        have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
          simpa only [Nat.card_eq_fintype_card] using DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        exact_mod_cast hcard
  have hsub : I ⊆ range (3*X+1) := by
    intro k hk
    have hk' := (mem_Ioc.mp hk).2
    exact mem_range.mpr (by omega)
  have hremove := V1ne (q:=q) (3*X) (by omega) I hsub
  have hpower := V1cp (3*X) (by omega) I hsub
  have hθ := (BeaumontSmallModuliPolylog.reducedMax_le_old q I).trans (V1r7 q I)
  have hψ := V19w (q:=q) I
  have hmain : V8t q I / (q.totient:ℝ) ≤ B := (div_le_iff₀ hφ).2 (by
    rwa [mul_comm])
  have hroot : Real.sqrt ((3*X:ℕ):ℝ) ≤ 2*Real.sqrt (X:ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    have h3 : Real.sqrt 3 ≤ 2 := by
      exact (Real.sqrt_le_iff).2 (by norm_num)
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hlog3 : Real.log ((3*X:ℕ):ℝ) ≤ 2*L := by
    push_cast
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hx.ne']
    have h3 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3≤X by omega))
    linarith
  have hlogq : Real.log (q:ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast hq1) (hB.modulus q hqsmall)
  have hroot1 : 1 ≤ Real.sqrt (X:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ X by exact_mod_cast (show 1≤X by omega))
  have hlog3pos : 0 ≤ Real.log ((3*X:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤3*X by omega))
  have herr : Real.log (q:ℝ)+4*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ) ≤
      (h:ℝ)/L^A := by
    calc
      _ ≤ 17*Real.sqrt (X:ℝ)*L := by
        have ha : (4*Real.sqrt ((3*X:ℕ):ℝ))*Real.log ((3*X:ℕ):ℝ) ≤
            (4*(2*Real.sqrt (X:ℝ)))*(2*L) := by gcongr
        have hb : L ≤ Real.sqrt (X:ℝ)*L := le_mul_of_one_le_left hL0.le hroot1
        linarith
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hL0 _)).2
        calc
          17*Real.sqrt (X:ℝ)*L*L^A = Real.sqrt (X:ℝ)*(17*L^(A+1)) := by rw [pow_succ]; ring
          _ ≤ Real.sqrt (X:ℝ)*(X:ℝ)^(6/25:ℝ) :=
            mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
          _ = (X:ℝ)^(37/50:ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
          _ ≤ _ := hlo
  have hs : GBSkirtVariance.reducedMax I q ≤ B+(h:ℝ)/L^A := by
    linarith only [hθ, hψ, hmain, hremove, hpower, herr]
  apply hs.trans_eq
  dsimp [B, L]
  ring

theorem additive_prefix {q : ℕ} [NeZero q] (a : ZMod q) (y h : ℕ) :
    ‖∑ k ∈ Ioc y (y+h), GoldbachGRHAnalytic.errorCoeff a k‖ ≤
      (q:ℝ)*GBSkirtVariance.reducedMax (Ioc y (y+h)) q + Real.log (q:ℝ) := by
  let I := Ioc y (y+h)
  let E := GBSkirtVariance.reducedMax I q
  have hmove : GoldbachWindow.moving (y+h+1) h (GoldbachGRHAnalytic.errorCoeff a) (y+h) =
      ∑ k ∈ I, GoldbachGRHAnalytic.errorCoeff a k := by
    rw [GoldbachWindow.moving_eq_sum]
    congr 1
    ext k
    simp only [I, mem_filter, mem_range, mem_Ioc]
    omega
  have hwindow : GBSkirtVariance.window (y+h) h (y+h) = I := by
    ext k
    simp only [GBSkirtVariance.window, min_self, I, mem_Icc, mem_Ioc]
    omega
  have hident := GBSkirtVariance.moving_fourier (q:=q) (y+h) h (y+h) a
  rw [hmove, hwindow] at hident
  change ‖∑ k ∈ I, GoldbachGRHAnalytic.errorCoeff a k‖ ≤ _
  rw [hident]
  have hnorm (r : ZMod q) : ‖ZMod.stdAddChar (a*r)‖ = 1 := Circle.norm_coe _
  let error : ZMod q → ℂ := GBSkirtVariance.residueError I GoldbachGRHWindow.primeLog
  have hunit : (∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖error r‖) ≤ (q:ℝ)*E := by
    calc
      _ ≤ ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, E :=
        sum_le_sum (fun r hr => GBSkirtVariance.reduced_le I r (mem_filter.mp hr).2)
      _ = (((univ : Finset (ZMod q)).filter IsUnit).card:ℝ)*E := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (GBSkirtVariance.reduced_nonneg I)
        exact_mod_cast (show ((univ : Finset (ZMod q)).filter IsUnit).card ≤ q by
          simpa using card_filter_le (s:=(univ : Finset (ZMod q))) IsUnit)
  have hnonunit : (∑ r ∈ (univ : Finset (ZMod q)).filter (fun r => ¬IsUnit r),
      ‖error r‖) ≤ Real.log (q:ℝ) := by
    let R := (univ : Finset (ZMod q)).filter (fun r => ¬IsUnit r)
    calc
      _ ≤ ∑ r ∈ R, ∑ k ∈ I.filter (fun k : ℕ => (k:ZMod q) = r),
          ‖GoldbachGRHWindow.primeLog k‖ := by
        apply sum_le_sum
        intro r hr
        have hr' : ¬ IsUnit r := (mem_filter.mp hr).2
        change ‖(∑ k ∈ I.filter (fun k : ℕ => (k:ZMod q)=r), GoldbachGRHWindow.primeLog k) -
          (if IsUnit r then (I.card:ℂ)/(q.totient:ℂ) else 0)‖ ≤ _
        simpa only [ite_eq_right hr', sub_zero] using norm_sum_le
          (I.filter (fun k : ℕ => (k:ZMod q)=r)) GoldbachGRHWindow.primeLog
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q)), ‖GoldbachGRHWindow.primeLog k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]; simp [R]
      _ ≤ _ := GoldbachGRHWindow.primeLog_nonunit_mass_le I
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, hnorm, mul_one]
  change (∑ r : ZMod q, ‖error r‖) ≤ _
  rw [← sum_filter_add_sum_filter_not (s:=(univ : Finset (ZMod q))) (p:=IsUnit)]
  exact add_le_add hunit hnonunit

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

theorem trivial_additive_prefix {q X y h : ℕ} [NeZero q] (a : ℕ)
    (hX : 4 ≤ X) (hy : y ≤ 2*X) (hh : h ≤ X) :
    ‖∑ k ∈ Ioc y (y+h), GoldbachGRHAnalytic.errorCoeff (a : ZMod q) k‖ ≤
      (h:ℝ)*(2*Real.log (X:ℝ)+1) := by
  have hL : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hlog3 : Real.log ((3:ℝ)*X) ≤ 2*Real.log (X:ℝ) := by
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by exact_mod_cast (show X ≠ 0 by omega))]
    have h3 : Real.log 3 ≤ Real.log (X:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 3≤X by omega))
    linarith
  have hModel : ‖GoldbachGRHWindow.additiveModel q (a:ZMod q)‖ ≤ 1 := by
    rw [BeaumontSmallModuliBand.additiveModel_eq_unitMean]
    exact BulkCircle.unitMean_norm q a (NeZero.pos q)
  have hnorm (r : ZMod q) : ‖ZMod.stdAddChar r‖ = 1 := Circle.norm_coe _
  have hp (k : ℕ) (hk : k ∈ Ioc y (y+h)) :
      ‖GoldbachGRHWindow.primeLog k‖ ≤ 2*Real.log (X:ℝ) := by
    have hkX : k ≤ 3*X := by have := (mem_Ioc.mp hk).2; omega
    by_cases hkprime : Nat.Prime k
    · unfold GoldbachGRHWindow.primeLog
      rw [ite_eq_left hkprime, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hkprime.one_lt.le))]
      exact (Real.log_le_log (by exact_mod_cast hkprime.pos)
        (by exact_mod_cast hkX)).trans hlog3
    · simp [GoldbachGRHWindow.primeLog, hkprime, hL]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ Ioc y (y+h), (2*Real.log (X:ℝ)+1) := by
      apply sum_le_sum
      intro k hk
      unfold GoldbachGRHAnalytic.errorCoeff
      apply (norm_sub_le _ _).trans
      rw [norm_mul, hnorm, mul_one]
      exact add_le_add (hp k hk) hModel
    _ = _ := by simp; ring

theorem uniform_additive_prefix (A J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∀ y h Y : ℕ, X ≤ y → y ≤ 2*X → h ≤ Y → Y ≤ X →
        (X:ℝ)^(3/4:ℝ) ≤ (Y:ℝ) → ∀ (q : ℕ) [NeZero q],
        (q:ℝ) ≤ (Real.log (X:ℝ))^J → ∀ a : ℕ,
        ‖∑ k ∈ Ioc y (y+h), GoldbachGRHAnalytic.errorCoeff (a:ZMod q) k‖ ≤
          C*(Y:ℝ)/(Real.log (X:ℝ))^A := by
  obtain ⟨C,hC,T,hAP⟩ := prime_windows (A+J) J
  let cst := C+1
  refine ⟨cst,by dsimp [cst]; positivity, eventually_atTop.1 ?_⟩
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hsmall := hc.eventually (eventual_log_power (A+1) (1/100) 3 (by norm_num))
  filter_upwards [eventually_ge_atTop T, hc.eventually (bounds J), hsmall] with X hX hB hsmall
  intro y h Y hy hy2 hh hYX hYlo q hq hqsmall a
  let L := Real.log (X:ℝ)
  have hx : 0 < (X:ℝ) := by linarith [hB.scale]
  have hx1 : 1 ≤ (X:ℝ) := by linarith [hB.scale]
  have hL1 : 1 ≤ L := hB.logarithm
  have hL : 0 < L := by linarith
  have hlo : L ≤ (Y:ℝ)/L^A := by
    apply (le_div_iff₀ (pow_pos hL _)).2
    have hcomp : (X:ℝ)^(1/100:ℝ) ≤ (X:ℝ)^(3/4:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [mul_comm, ← pow_succ]
    have hp : L^(A+1) ≤ (X:ℝ)^(1/100:ℝ) := by linarith [pow_nonneg hL.le (A+1)]
    exact hp.trans (hcomp.trans hYlo)
  by_cases hlarge : (X:ℝ)^(37/50:ℝ) ≤ (h:ℝ)
  · have hap := hAP X hX y h hy hy2 hlarge (hh.trans hYX) q hqsmall
    have hqlog : Real.log (q:ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast NeZero.pos q) (hB.modulus q hqsmall)
    have hprod : (q:ℝ)*GBSkirtVariance.reducedMax (Ioc y (y+h)) q ≤ C*(Y:ℝ)/L^A := by
      calc
        _ ≤ (q:ℝ)*(C*(h:ℝ)/L^(A+J)) := mul_le_mul_of_nonneg_left hap (by positivity)
        _ ≤ L^J*(C*(Y:ℝ)/L^(A+J)) := by gcongr
        _ = _ := by rw [pow_add]; field_simp
    exact (additive_prefix (a:ZMod q) y h).trans
      ((add_le_add hprod (hqlog.trans hlo)).trans_eq (by dsimp [cst, L]; ring))
  · have hX4 : 4 ≤ X := by exact_mod_cast hB.scale
    have hraw := trivial_additive_prefix (q:=q) a hX4 hy2 (hh.trans hYX)
    have hcmp : (h:ℝ)*(2*L+1) ≤ (Y:ℝ)/L^A := by
      apply (le_div_iff₀ (pow_pos hL _)).2
      calc
        (h:ℝ)*(2*L+1)*L^A ≤ ((X:ℝ)^(37/50:ℝ))*(3*L)*L^A := by
          gcongr
          · exact (lt_of_not_ge hlarge).le
          · linarith
        _ = ((X:ℝ)^(37/50:ℝ))*(3*L^(A+1)) := by rw [pow_succ]; ring
        _ ≤ (X:ℝ)^(37/50:ℝ)*(X:ℝ)^(1/100:ℝ) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (X:ℝ)^(3/4:ℝ) := by rw [← Real.rpow_add hx]; norm_num
        _ ≤ _ := hYlo
    exact hraw.trans (hcmp.trans (by
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [cst]
      nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) Y)]))

private theorem shifted_sum (w : ℕ → ℂ) (y n : ℕ) :
    (∑ j ∈ range n, w (y+1+j)) = ∑ k ∈ Ioc y (y+n), w k := by
  apply sum_bij (fun j _ => y+1+j)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Ioc.mpr (by omega)
  · intro i hi j hj e
    omega
  · intro k hk
    have hk' := mem_Ioc.mp hk
    refine ⟨k-(y+1), mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

private theorem phase_increment_bound (x β : ℝ) :
    ‖GoldbachFourthMoment.phase (x+β) - GoldbachFourthMoment.phase x‖ ≤
      2 * Real.pi * |β| := by
  rw [GoldbachFourthMoment.phase_add, ← mul_sub_one, norm_mul]
  have hnorm : ‖GoldbachFourthMoment.phase x‖ = 1 := by
    simp [GoldbachFourthMoment.phase, Complex.norm_exp]
  rw [hnorm, one_mul]
  have he : GoldbachFourthMoment.phase β = Complex.exp (Complex.I * (2*Real.pi*β:ℝ)) := by
    unfold GoldbachFourthMoment.phase
    congr 1
    ring
  rw [he, OAI.Problem337.norm_exp_phase_sub_one]
  have hs : |Real.sin (Real.pi*β)| ≤ |Real.pi*β| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  nlinarith

theorem band_error_of_prefix (q a y D : ℕ) [NeZero q] (β B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ h ≤ D+1, ‖∑ k ∈ Ioc y (y+h), GoldbachGRHAnalytic.errorCoeff (a:ZMod q) k‖ ≤ B) :
    ‖BulkCircle.S y D ((a:ℝ)/q+β) - GoldbachMajorArc.unitMean q a*BulkCircle.U y D β‖ ≤
      B*(1+(D+1:ℕ)*2*Real.pi*|β|) := by
  let w : ℕ → ℂ := GoldbachGRHAnalytic.errorCoeff (a:ZMod q)
  let s : ℕ → ℂ := fun j => GoldbachFourthMoment.phase (((y+1+j:ℕ):ℝ)*β)
  have hpre : ∀ h ≤ D+1, ‖∑ j ∈ range h, w (y+1+j)‖ ≤ B := by
    intro h hh
    rw [shifted_sum]
    exact hp h hh
  have habel := OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_partial_sum_bound
    (fun j => w (y+1+j)) s D B hpre
  have hs (j : ℕ) : ‖s j‖ = 1 := by simp [s,GoldbachFourthMoment.phase,Complex.norm_exp]
  have hvar (j : ℕ) : ‖s (j+1)-s j‖ ≤ 2*Real.pi*|β| := by
    dsimp [s]
    have he : (((y+1+(j+1):ℕ):ℝ))*β = (((y+1+j:ℕ):ℝ))*β+β := by
      push_cast
      ring
    rw [he]
    exact phase_increment_bound _ _
  have hsum : (∑ j ∈ range D, ‖s (j+1)-s j‖) ≤ (D:ℝ)*(2*Real.pi*|β|) := by
    exact (sum_le_sum (fun j _ => hvar j)).trans (by simp)
  have hsum' : (∑ j ∈ range D, ‖s (j+1)-s j‖) ≤ ((D+1:ℕ):ℝ)*2*Real.pi*|β| := by
    apply hsum.trans
    push_cast
    nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg β)]
  have hm : GoldbachWindow.poly (y+D+2) w β - GoldbachWindow.poly (y+1) w β =
      ∑ j ∈ range (D+1), s j*w (y+1+j) := by
    unfold GoldbachWindow.poly
    rw [show y+D+2 = (y+1)+(D+1) by omega, Finset.sum_range_add, add_sub_cancel_left]
    apply sum_congr rfl
    intro j hj
    exact mul_comm _ _
  rw [← BeaumontSmallModuliBand.band_error_eq]
  change ‖GoldbachWindow.poly (y+D+2) w β-GoldbachWindow.poly (y+1) w β‖ ≤ _
  rw [hm]
  refine habel.trans ?_
  rw [hs]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hsum' 1) hB

theorem uniform_band_error (A J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∀ y D : ℕ, X ≤ y → y ≤ 2*X → D+1 ≤ X →
        (X:ℝ)^(3/4:ℝ) ≤ ((D+1:ℕ):ℝ) → ∀ (q : ℕ) [NeZero q],
        (q:ℝ) ≤ (Real.log (X:ℝ))^J → ∀ (a : ℕ) (β : ℝ),
        ‖BulkCircle.S y D ((a:ℝ)/q+β) - GoldbachMajorArc.unitMean q a*BulkCircle.U y D β‖ ≤
          (C*((D+1:ℕ):ℝ)/(Real.log (X:ℝ))^A) * (1+((D+1:ℕ):ℝ)*2*Real.pi*|β|) := by
  obtain ⟨C,hC,T,ht⟩ := uniform_additive_prefix A J
  refine ⟨C,hC,T,?_⟩
  intro X hX y D hy hy2 hD hDlo q hq hqs a β
  apply band_error_of_prefix q a y D β _ (by positivity)
  exact fun h hh => ht X hX y h (D+1) hy hy2 hh hD hDlo q hqs a

end ThinReservoirShortAP

end

end

section

open Filter
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux
open GoldbachBeaumontParameters

namespace ThinReservoirBandErrors

theorem uniform_errors (A r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ Y : ℕ, T ≤ Y →
      ∀ J : ℕ, Y ≤ J → (J:ℝ)^(3/4:ℝ) ≤ (Y:ℝ) →
      ∀ q a : ℕ, 1 ≤ q → q ≤ majCutM r Y →
      ∀ β : ℝ, |β| ≤ GoldbachMajorArc.blockWidth (Y-1) (majCutM r Y) q →
      ‖BulkCircle.S Y (Y-1) ((a:ℝ)/q+β) -
        GoldbachMajorArc.unitMean q a * BulkCircle.U Y (Y-1) β‖ ≤
          C*(Y:ℝ)/(Real.log (Y:ℝ))^A ∧
      ‖BulkCircle.S J (Y-1) ((a:ℝ)/q+β) -
        GoldbachMajorArc.unitMean q a * BulkCircle.U J (Y-1) β‖ ≤
          C*(Y:ℝ)/(Real.log (Y:ℝ))^A := by
  let k := 18*r+1
  obtain ⟨C,hC,T,hband⟩ := ThinReservoirShortAP.uniform_band_error (A+k) k
  let F := 1+4*Real.pi
  let C' := C*F
  have hF : 0 < F := by dsimp [F]; linarith [Real.pi_pos]
  refine ⟨C',mul_pos hC hF, eventually_atTop.1 ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((4:ℝ)^(18*r))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4:ℕ), hlog] with
    Y hTY hY hhlog
  intro J hJ hpow q a hq hqQ β hβ
  let D := Y-1
  let Q := majCutM r Y
  let L := Real.log (Y:ℝ)
  letI : NeZero q := ⟨by omega⟩
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hY1 : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hD0 : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by dsimp [D]; omega)
  have hDlen : D+1 = Y := by dsimp [D]; omega
  have hY2D : (Y:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast (show Y≤2*D by dsimp [D]; omega)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := lt_of_lt_of_le zero_lt_one hq1
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans hhlog
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQ : (Q:ℝ) ≤ L^k := by
    have hl := logScale_le_four_log hY
    change (logScale Y:ℝ) ≤ 4*L at hl
    calc
      (Q:ℝ) = (logScale Y:ℝ)^(18*r) := by simp [Q,majCutM]
      _ ≤ (4*L)^(18*r) := pow_le_pow_left₀ (Nat.cast_nonneg _) hl _
      _ = (4:ℝ)^(18*r)*L^(18*r) := mul_pow _ _ _
      _ ≤ L*L^(18*r) := mul_le_mul_of_nonneg_right hhlog (by positivity)
      _ = L^k := by dsimp [k]; rw [pow_succ, mul_comm]
  have hqL : (q:ℝ) ≤ L^k := (show (q:ℝ) ≤ Q by exact_mod_cast hqQ).trans hQ
  have hβ' : |β| ≤ L^k/(D:ℝ) := by
    exact hβ.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) Q) hD0
      (le_mul_of_one_le_left hD0.le hq1)).trans (div_le_div_of_nonneg_right hQ hD0.le))
  have hphase : 1+(Y:ℝ)*2*Real.pi*|β| ≤ F*L^k := by
    have hyβ : (Y:ℝ)*|β| ≤ 2*L^k := by
      calc
        _ ≤ (2*(D:ℝ))*(L^k/(D:ℝ)) :=
          mul_le_mul hY2D hβ' (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have hLpow : 1 ≤ L^k := one_le_pow₀ hL1
    have hscaled := mul_le_mul_of_nonneg_left hyβ (show 0 ≤ 2*Real.pi by positivity)
    dsimp [F]
    nlinarith
  have hpiece (B : ℕ) (hB : Y ≤ B) (hp : (B:ℝ)^(3/4:ℝ) ≤ (Y:ℝ)) :
      ‖BulkCircle.S B D ((a:ℝ)/q+β) -
        GoldbachMajorArc.unitMean q a * BulkCircle.U B D β‖ ≤ C'*(Y:ℝ)/L^A := by
    have hBlog : L ≤ Real.log (B:ℝ) :=
      Real.log_le_log hY0 (by exact_mod_cast hB)
    have hqB : (q:ℝ) ≤ (Real.log (B:ℝ))^k :=
      hqL.trans (pow_le_pow_left₀ hL0.le hBlog k)
    have hmain := hband B (hTY.trans hB) B D le_rfl (by omega) (hDlen ▸ hB)
      (by simpa only [hDlen] using hp) q hqB a β
    simp only [hDlen] at hmain
    apply hmain.trans
    calc
      _ ≤ (C*(Y:ℝ)/L^(A+k))*(F*L^k) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
            (pow_le_pow_left₀ hL0.le hBlog _)
        · exact hphase
        · positivity
        · positivity
      _ = _ := by dsimp [C']; rw [pow_add]; field_simp
  have hyPow : (Y:ℝ)^(3/4:ℝ) ≤ (Y:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  exact ⟨hpiece Y le_rfl hyPow, hpiece J hJ hpow⟩

end ThinReservoirBandErrors

end

section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace ThinReservoirMajor

noncomputable section

def mixed (L J D n : ℕ) (t : ℝ) : ℂ :=
  BulkCircle.S L D t * BulkCircle.S J D t * phase (-(n : ℝ) * t)

theorem mixed_continuous (L J D n : ℕ) : Continuous (mixed L J D n) := by
  unfold mixed BulkCircle.S primeSum phase
  fun_prop

theorem band_energy (N L D : ℕ) (hupper : L+D+1 ≤ N) :
    (∫ t in (0:ℝ)..1, ‖BulkCircle.S L D t‖^2) ≤
      ((D : ℝ) + 1) * (Real.log N)^2 := by
  have hpoly (t : ℝ) : BulkCircle.S L D t =
      GoldbachWindow.poly (N+1) (fun k => (BulkCircle.ww L D k:ℂ)) t :=
    BulkCircle.as_mask N L D hupper t
  have hset : (range (N+1)).filter (fun k => L < k ∧ k ≤ L+D+1) =
      Ioc L (L+D+1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  calc
    _ = ∑ k ∈ range (N+1), (BulkCircle.ww L D k)^2 := by
      simp_rw [hpoly]
      rw [GoldbachWindow.parseval]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∑ k ∈ Ioc L (L+D+1), (primeWeight k)^2 := by
      rw [← hset, sum_filter]
      apply sum_congr rfl
      intro k hk
      by_cases h : L < k ∧ k ≤ L+D+1 <;> simp [BulkCircle.ww, h]
    _ ≤ ∑ _k ∈ Ioc L (L+D+1), (Real.log N)^2 := by
      apply sum_le_sum
      intro k hk
      have hkN : k ≤ N := (mem_Ioc.mp hk).2.trans hupper
      by_cases hp : k.Prime
      · rw [primeWeight, ite_eq_left hp]
        exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp.one_le))
          (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hkN)) 2
      · simp [primeWeight, hp, sq_nonneg]
    _ = _ := by simp [Nat.card_Ioc, Nat.add_assoc, nsmul_eq_mul, Nat.cast_add]

theorem remove_phase (q a L J D n m : ℕ) (hn : n = m + (L + 1) + (J + 1)) (t : ℝ) :
    ‖mixed L J D n (GoldbachBlockGeometry.center q a + t) -
      (unitMean q a ^ 2 * phase (-(n : ℝ) * GoldbachBlockGeometry.center q a)) *
        GoldbachEstermannKernel.twisted D m t‖ =
      ‖BulkCircle.S L D ((a : ℝ) / q + t) * BulkCircle.S J D ((a : ℝ) / q + t) -
        (unitMean q a * BulkCircle.U L D t) * (unitMean q a * BulkCircle.U J D t)‖ := by
  let r := GoldbachBlockGeometry.center q a
  have hR : (n : ℝ) = (m : ℝ) + ((L : ℝ) + 1) + ((J : ℝ) + 1) := by exact_mod_cast hn
  have he : phase (((L : ℝ) + 1) * t) * phase (((J : ℝ) + 1) * t) *
      phase (-(n : ℝ) * (r + t)) =
      phase (-(n : ℝ) * r) * phase (-(m : ℝ) * t) := by
    rw [← BulkCircle.phase_add, ← BulkCircle.phase_add, ← BulkCircle.phase_add]
    congr 1
    rw [hR]
    ring
  have hmodel : (unitMean q a * BulkCircle.U L D t) * (unitMean q a * BulkCircle.U J D t) *
      phase (-(n : ℝ) * (r + t)) =
      (unitMean q a ^ 2 * phase (-(n : ℝ) * r)) * GoldbachEstermannKernel.twisted D m t := by
    rw [BulkCircle.shifted_kernel L D t, BulkCircle.shifted_kernel J D t]
    change _ = (_ * _) * ((kernel D t)^2 * phase (-(m : ℝ) * t))
    calc
      _ = unitMean q a ^ 2 * kernel D t ^ 2 *
            (phase (((L : ℝ) + 1) * t) * phase (((J : ℝ) + 1) * t) *
              phase (-(n : ℝ) * (r + t))) := by ring
      _ = _ := by rw [he]; ring
  change ‖BulkCircle.S L D (r + t) * BulkCircle.S J D (r + t) *
    phase (-(n : ℝ) * (r + t)) - _‖ = _
  rw [← hmodel, ← sub_mul, norm_mul, BulkCircle.norm_phase, mul_one]
  rfl

theorem product_error {a b a₀ b₀ : ℂ} {D E : ℝ}
    (ha : ‖a - a₀‖ ≤ E) (hb : ‖b - b₀‖ ≤ E)
    (ha₀ : ‖a₀‖ ≤ D) (hb₀ : ‖b₀‖ ≤ D) (hE : 0 ≤ E) :
    ‖a * b - a₀ * b₀‖ ≤ (2 * D + E) * E := by
  have hbn := norm_add_le (b - b₀) b₀
  rw [sub_add_cancel] at hbn
  have hbn' := hbn.trans (add_le_add hb hb₀)
  rw [show a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) by ring]
  calc
    _ ≤ ‖(a - a₀) * b‖ + ‖a₀ * (b - b₀)‖ := norm_add_le _ _
    _ ≤ E * (E + D) + D * E := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha hbn' (norm_nonneg _) hE)
        (mul_le_mul ha₀ hb (norm_nonneg _) ((norm_nonneg _).trans ha₀))
    _ = _ := by ring

theorem unit_model_bound (q a L D : ℕ) (hq : 0 < q) (t : ℝ) :
    ‖unitMean q a * BulkCircle.U L D t‖ ≤ (D : ℝ) + 1 := by
  rw [BulkCircle.shifted_kernel, norm_mul, norm_mul, BulkCircle.norm_phase, one_mul]
  have h := BulkCircle.unitMean_norm q a hq
  simpa only [one_mul] using mul_le_mul h (BulkCircle.norm_kernel_le D t)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

set_option maxHeartbeats 1000000 in
theorem major_error {Q L J D n m : ℕ} (hD : 0 < D)
    (hn : n = m + (L + 1) + (J + 1)) (hsep : 2 * Q^2 < D)
    {E : ℝ} (hE : 0 ≤ E)
    (happrox : ∀ (q a : ℕ) (t : ℝ), 0 < q → q ≤ Q → |t| ≤ blockWidth D Q q →
      ‖BulkCircle.S L D ((a : ℝ)/q+t) - unitMean q a * BulkCircle.U L D t‖ ≤ E ∧
      ‖BulkCircle.S J D ((a : ℝ)/q+t) - unitMean q a * BulkCircle.U J D t‖ ≤ E) :
    anchoredModel D Q n m -
      (GoldbachBlockGeometry.majorContribution Q D (mixed L J D n)).re ≤
      (Q : ℝ) * ((Q : ℝ) + 1) * (2 * Q / D) * ((2 * ((D : ℝ) + 1) + E) * E) := by
  let C (q a : ℕ) := unitMean q a ^ 2 * phase (-(n : ℝ) * GoldbachBlockGeometry.center q a)
  let K := GoldbachEstermannKernel.twisted D m
  have hC : C 1 0 = C 1 1 := by
    have hU (a : ℕ) : unitMean 1 a = 1 := by rw [unitMean_eq_ram (by simp), ram_one]; simp
    have hz : phase 0 = 1 := by simp [phase]
    have hint : phase (-(n : ℝ)) = 1 := by
      unfold phase
      convert Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ)) using 2
      push_cast
      ring
    simp [C, hU, GoldbachBlockGeometry.center, hz, hint]
  have hF := mixed_continuous L J D n
  have hK : Continuous K := by
    unfold K GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have h := GoldbachBlockGeometry.major_error (mixed L J D n) K hF hK C hC hsep
  have hcoef (q : ℕ) : (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coefficient q n :=
    sum_centers_eq_coefficient q n
  simp_rw [hcoef] at h
  let A : ℝ := (2 * ((D : ℝ) + 1) + E) * E
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hlocal (q a : ℕ) (hq : q ∈ Icc 1 Q) :
      (∫ t in -(GoldbachBlockGeometry.width Q D q)..GoldbachBlockGeometry.width Q D q,
        ‖mixed L J D n (GoldbachBlockGeometry.center q a + t) - C q a * K t‖) ≤
        (2 * (Q : ℝ) / D) * A := by
    have hz : 0 ≤ GoldbachBlockGeometry.width Q D q := GoldbachBlockGeometry.width_nonneg D q
    have hqs := mem_Icc.mp hq
    have hc : Continuous (fun t : ℝ =>
      ‖mixed L J D n (GoldbachBlockGeometry.center q a + t) - C q a * K t‖) :=
      ((hF.comp (continuous_const.add continuous_id)).sub (continuous_const.mul hK)).norm
    calc
      _ ≤ ∫ _t in -(GoldbachBlockGeometry.width Q D q)..GoldbachBlockGeometry.width Q D q, A := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        have hb : |t| ≤ blockWidth D Q q := abs_le.mpr ht
        have hq0 : 0 < q := hqs.1
        obtain ⟨hl, hj⟩ := happrox q a t hq0 hqs.2 hb
        unfold C K A
        rw [remove_phase q a L J D n m hn]
        exact product_error hl hj (unit_model_bound q a L D hq0 t)
          (unit_model_bound q a J D hq0 t) hE
      _ = 2 * GoldbachBlockGeometry.width Q D q * A := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hA
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hqs.1
        unfold GoldbachBlockGeometry.width
        have hwidth : (Q : ℝ) / ((q : ℝ) * D) ≤ (Q : ℝ) / D := by
          apply div_le_div_of_nonneg_left (by positivity) hD'
          nlinarith
        simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left hwidth (by norm_num : (0 : ℝ) ≤ 2)
  have hsum : (∑ q ∈ Icc 1 Q, ∑ a ∈ range (q+1),
      ∫ t in -(GoldbachBlockGeometry.width Q D q)..GoldbachBlockGeometry.width Q D q,
        ‖mixed L J D n (GoldbachBlockGeometry.center q a + t) - C q a * K t‖) ≤
      (Q : ℝ) * ((Q : ℝ) + 1) * (2 * Q / D) * A := by
    have hnon : 0 ≤ (2 * (Q : ℝ) / D) * A := by positivity
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ _a ∈ range (q+1), (2 * (Q : ℝ) / D) * A :=
        sum_le_sum fun q hq => sum_le_sum fun a _ => hlocal q a hq
      _ ≤ ∑ _q ∈ Icc 1 Q, ((Q : ℝ) + 1) * ((2 * (Q : ℝ) / D) * A) := by
        apply sum_le_sum
        intro q hq
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right (mem_Icc.mp hq).2 1) hnon
      _ = _ := by simp [Nat.card_Icc]; ring
  let model := ∑ q ∈ Icc 1 Q, coefficient q n *
    ∫ t in -(blockWidth D Q q)..blockWidth D Q q, GoldbachEstermannKernel.twisted D m t
  have hr := Complex.re_le_norm (model - GoldbachBlockGeometry.majorContribution Q D (mixed L J D n))
  rw [Complex.sub_re, norm_sub_rev] at hr
  rw [← anchoredModel_real D Q n m]
  exact hr.trans (h.trans hsum)

end

end ThinReservoirMajor

end

section

open Finset
open scoped BigOperators

namespace ThinReservoirBlockGeometry

/-- The block with index `i` in the cover starting at `X`. -/
def block (X h i : ℕ) : Finset ℕ := Ioc (X + i * h) (X + i * h + h)

/-- Consecutive right-closed blocks cover the original window. The last block
is allowed to extend past the right endpoint. -/
theorem window_subset_blocks (X H h : ℕ) (hh : 0 < h) :
    Ioc X (X + H) ⊆ (range (H / h + 1)).biUnion (block X h) := by
  intro n hn
  obtain ⟨hnX, hnH⟩ := mem_Ioc.mp hn
  let d := n - X - 1
  let i := d / h
  have hd : d ≤ H := by dsimp [d]; omega
  have hi : i ≤ H / h := Nat.div_le_div_right hd
  have hmod : d % h < h := Nat.mod_lt _ hh
  have hdiv : d % h + i * h = d := Nat.mod_add_div' _ _
  have hdEq : d = n - X - 1 := rfl
  exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_Ioc.mpr ⟨by omega, by omega⟩⟩

theorem block_anchor_bounds {X H h i : ℕ} (hi : i < H / h + 1) (hHX : H ≤ X) (hhX : h ≤ X) :
    X ≤ X + i * h ∧ X + i * h ≤ 2 * X ∧ X + i * h + h ≤ 3 * X := by
  have high : i * h ≤ H :=
    (Nat.mul_le_mul_right h (by omega : i ≤ H / h)).trans (Nat.div_mul_le_self _ _)
  omega

/-- The family of possible block anchors and lengths in one logarithmic stage. -/
def stageWindows (j : ℕ) : Finset (ℕ × ℕ) :=
  (Icc (2 ^ j) (2 * 2 ^ (j + j / 8))).product
    (Icc (Nat.sqrt (2 ^ j)) (Nat.sqrt (2 ^ (j + j / 8))))

theorem card_stageWindows_le {j : ℕ} (hj : 20 ≤ j) :
    (stageWindows j).card ≤ ((2 : ℕ) ^ j) ^ 3 := by
  let Q : ℕ := 2 ^ (j + j / 8)
  have hQ : 1 ≤ Q := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hs := Nat.sqrt_le_self Q
  calc
    _ ≤ (2 * Q + 1) * (Nat.sqrt Q + 1) := by
      change ((Icc (2 ^ j) (2 * Q)).product (Icc (Nat.sqrt (2 ^ j)) (Nat.sqrt Q))).card ≤ _
      rw [product_eq_sprod, card_product, Nat.card_Icc, Nat.card_Icc]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ ≤ (3 * Q) * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    _ = 6 * Q ^ 2 := by ring
    _ ≤ 8 * Q ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ ((j + j / 8) * 2 + 3) := by
      rw [pow_add, pow_mul]
      dsimp [Q]
      ring
    _ ≤ 2 ^ (j * 3) := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
    _ = _ := by rw [pow_mul]

theorem stage_block_mem_windows {j X H i : ℕ} (hXlo : 2 ^ j ≤ X)
    (hXhi : X < 2 ^ (j + j / 8)) (hHhi : H ≤ X) (hi : i < H / Nat.sqrt X + 1) :
    (X + i * Nat.sqrt X, Nat.sqrt X) ∈ stageWindows j := by
  obtain ⟨hlo, hhi, _⟩ := block_anchor_bounds hi hHhi (Nat.sqrt_le_self X)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hXlo.trans hlo,
    hhi.trans (Nat.mul_le_mul_left 2 hXhi.le)⟩,
    mem_Icc.mpr ⟨Nat.sqrt_le_sqrt hXlo, Nat.sqrt_le_sqrt hXhi.le⟩⟩

theorem real_sqrt_div_two_le_nat_sqrt {N X : ℕ} (hX : 0 < X) (hNX : N ≤ X) :
    Real.sqrt (N : ℝ) / 2 ≤ (Nat.sqrt X : ℝ) := by
  have hs : Real.sqrt (X : ℝ) ≤ (Nat.sqrt X : ℝ) + 1 := by
    apply (Real.sqrt_le_left (by positivity)).2
    exact_mod_cast (Nat.lt_succ_sqrt' X).le
  have hmono : Real.sqrt (N : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNX)
  have hpos : (1 : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hX
  linarith

theorem stage_pool_power_bounds {j : ℕ} (hj : 20 ≤ j) :
    let Y := (2 : ℕ) ^ (9 * j / 10)
    4 * Y ≤ 2 ^ j ∧ 2 ^ (j + j / 8) < Y ^ 2 := by
  let Y := (2 : ℕ) ^ (9 * j / 10)
  constructor
  · calc
      4 * Y = 2 ^ (9 * j / 10 + 2) := by rw [pow_add]; simp [Y, Nat.mul_comm]
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  · calc
      2 ^ (j + j / 8) < 2 ^ ((9 * j / 10) * 2) :=
        pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (by omega)
      _ = Y ^ 2 := by rw [pow_mul]

theorem stage_window_geometry {j y h : ℕ} (hj : 20 ≤ j) (hwin : (y, h) ∈ stageWindows j) :
    let Y := (2 : ℕ) ^ (9 * j / 10)
    4 * Y ≤ y ∧ h + 1 ≤ Y ∧ 0 < h ∧ Real.sqrt ((2 ^ j : ℕ) : ℝ) / 2 ≤ (h : ℝ) := by
  obtain ⟨hy, hh⟩ := mem_product.mp hwin
  obtain ⟨hy0, _⟩ := mem_Icc.mp hy
  obtain ⟨hh0, hh1⟩ := mem_Icc.mp hh
  obtain ⟨hpow, hsq⟩ := stage_pool_power_bounds hj
  have hN0 : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  exact ⟨hpow.trans hy0, hh1.trans_lt (Nat.sqrt_lt'.mpr hsq), (Nat.sqrt_pos.mpr hN0).trans_le hh0,
    (real_sqrt_div_two_le_nat_sqrt hN0 le_rfl).trans (by exact_mod_cast hh0)⟩

/-- Any per-block cardinal estimate with a bound linear in the block length
extends to a bound linear in the original window length. -/
theorem window_bad_card_le_of_blocks {X H h : ℕ} (hh : 0 < h) (hhH : h ≤ H)
    (bad : ℕ → Prop) [DecidablePred bad] {rate : ℝ} (hrate : 0 ≤ rate)
    (hblock : ∀ i < H / h + 1, (((block X h i).filter bad).card : ℝ) ≤ rate * h) :
    (((Ioc X (X + H)).filter bad).card : ℝ) ≤ 2 * rate * H := by
  classical
  have hsub : (Ioc X (X + H)).filter bad ⊆
      (range (H / h + 1)).biUnion (fun i => (block X h i).filter bad) := by
    intro n hn
    obtain ⟨hnI, hnB⟩ := mem_filter.mp hn
    obtain ⟨i, hi, hni⟩ := mem_biUnion.mp (window_subset_blocks X H h hh hnI)
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hni, hnB⟩⟩
  have hlength : (H / h + 1) * h ≤ 2 * H := by
    rw [Nat.add_mul, one_mul]
    have ht := Nat.div_mul_le_self H h
    omega
  have hlengthR : ((H / h + 1 : ℕ) : ℝ) * (h : ℝ) ≤ 2 * H := by exact_mod_cast hlength
  calc
    _ ≤ (((range (H / h + 1)).biUnion (fun i => (block X h i).filter bad)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ range (H / h + 1), (((block X h i).filter bad).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := range (H / h + 1))
        (t := fun i => (block X h i).filter bad))
    _ ≤ ∑ _i ∈ range (H / h + 1), rate * (h : ℝ) :=
      sum_le_sum fun i hi => hblock i (mem_range.mp hi)
    _ = rate * (((H / h + 1 : ℕ) : ℝ) * h) := by simp; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlengthR hrate]

/-- The convolution index for the two intervals beginning at `L+1` and
`J+1` stays within `h` of the end of the first interval. -/
theorem block_convolution_geometry {Y h y n : ℕ} (hy : 2 * Y + 1 ≤ y)
    (hh : h + 1 ≤ Y) (hn : n ∈ Icc y (y + h)) :
    let L := Y
    let D := Y - 1
    let J := y - 2 * Y + h - 1
    ∃ m : ℕ, n = m + (L + 1) + (J + 1) ∧ m ≤ D ∧ D - m ≤ h := by
  obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
  refine ⟨Y - h - 1 + (n - y), ?_, ?_, ?_⟩ <;> omega

/-- Specialization of the window extension to `h = X.sqrt` and the desired
inverse-logarithm-square normalization. -/
theorem sqrt_window_bad_card_le {X H : ℕ} (hX : 0 < X) (hH : X ≤ H ^ 2)
    (bad : ℕ → Prop) [DecidablePred bad] {C L : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ i < H / Nat.sqrt X + 1,
      (((block X (Nat.sqrt X) i).filter bad).card : ℝ) ≤ C * (Nat.sqrt X : ℝ) / L ^ 2) :
    (((Ioc X (X + H)).filter bad).card : ℝ) ≤ 2 * C * (H : ℝ) / L ^ 2 := by
  have hhH : Nat.sqrt X ≤ H := Nat.mul_self_le_mul_self_iff.mp
    (by simpa only [← pow_two] using (Nat.sqrt_le' X).trans hH)
  calc
    _ ≤ 2 * (C / L ^ 2) * (H : ℝ) :=
      window_bad_card_le_of_blocks (Nat.sqrt_pos.mpr hX) hhH bad (by positivity)
        (fun i hi => by simpa only [div_mul_eq_mul_div] using hblock i hi)
    _ = _ := by ring

end ThinReservoirBlockGeometry

end

section

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux
open GoldbachBeaumontParameters GoldbachMajorArc

namespace ThinReservoir

private theorem stage_major_natural_geometry {j y h : ℕ} (hj : 100 ≤ j)
    (hw : (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j) :
    let Y : ℕ := 2 ^ (9*j/10)
    let J := y-2*Y+h-1
    Y ≤ J ∧ J^3 ≤ Y^4 ∧ y+h ≤ Y^2 ∧ h^3 ≤ Y^2 := by
  let Y : ℕ := 2 ^ (9*j/10)
  let Z : ℕ := 2 ^ (j+j/8)
  let J := y-2*Y+h-1
  obtain ⟨hy, HH⟩ := Finset.mem_product.mp hw
  have hyZ : y ≤ 2*Z := (Finset.mem_Icc.mp hy).2
  have hhZ : h ≤ Nat.sqrt Z := (Finset.mem_Icc.mp HH).2
  have hz : 0 < Z := pow_pos (by decide) _
  have hhZ' := hhZ.trans (Nat.sqrt_le_self Z)
  obtain ⟨hyY, hhY, _, _⟩ := ThinReservoirBlockGeometry.stage_window_geometry (by omega : 20 ≤ j) hw
  change 4 * Y ≤ y at hyY
  change h+1 ≤ Y at hhY
  change Y ≤ J ∧ J^3 ≤ Y^4 ∧ y+h ≤ Y^2 ∧ h^3 ≤ Y^2
  have hJ : J ≤ y := by dsimp [J]; omega
  have hz2 : 2*Z = 2 ^ (j+j/8+1) := (pow_succ' (2 : ℕ) (j+j/8)).symm
  have hZ3 : (2*Z)^3 ≤ Y^4 := calc
    _ = (2 ^ (j+j/8+1))^3 := by rw [hz2]
    _ = 2 ^ ((j+j/8+1)*3) := by rw [pow_mul]
    _ ≤ 2 ^ ((9*j/10)*4) :=
      pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
    _ = _ := by dsimp [Y]; rw [pow_mul]
  refine ⟨by dsimp [J]; omega, pow_le_pow_left₀ (Nat.zero_le J) (hJ.trans hyZ) 3 |>.trans hZ3,
    ?_, ?_⟩
  · calc
      y+h ≤ 4*Z := by omega
      _ = 2 ^ (j+j/8+2) := by dsimp [Z]; rw [pow_add]; ring
      _ ≤ 2 ^ ((9*j/10)*2) :=
        pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
      _ = _ := by dsimp [Y]; rw [pow_mul]
  · have hs : h^2 ≤ Z := (pow_le_pow_left₀ (Nat.zero_le h) hhZ 2).trans (Nat.sqrt_le' Z)
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    calc
      (h^3)^2 = (h^2)^3 := by ring
      _ ≤ Z^3 := pow_le_pow_left₀ (Nat.zero_le _) hs 3
      _ ≤ (2*Z)^3 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      _ ≤ Y^4 := hZ3
      _ = (Y^2)^2 := by ring

private theorem stage_Y_tendsto : Tendsto (fun j : ℕ => (2 : ℕ)^(9*j/10)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (10*b)] with j hj
  exact (show b ≤ 9*j/10 by omega).trans Nat.lt_two_pow_self.le

private theorem scale_major_error_bounds (r : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop,
      let Q := majCutM r Y
      let D := Y - 1
      let k := 18*r+1
      let E := C*(Y : ℝ)/(Real.log (Y : ℝ))^(3*k+1)
      4 ≤ Y ∧ 4 ≤ logScale Y ∧ 2 ≤ Real.log (Y : ℝ) ∧ 2*Q^2 < D ∧ 0 ≤ E ∧
      (Q : ℝ) * ((Q : ℝ) + 1) * (2 * Q / D) * ((2 * ((D : ℝ) + 1) + E) * E)
        ≤ (Y : ℝ)/4608 ∧
      ∀ h : ℕ, h^3 ≤ Y^2 → 4 * Real.sqrt (Q : ℝ) * (h : ℝ) ≤ (Y : ℝ)/4608 := by
  let k := 18*r+1
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogt := Real.tendsto_log_atTop.comp hcast
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp hcast
  have hsup := (isLittleO_log_rpow_rpow_atTop (s := (1/6 : ℝ)) (k : ℝ)
    (by norm_num)).eventuallyLE
  filter_upwards [eventually_ge_atTop (4 : ℕ), logScale_tendsto.eventually_ge_atTop 4,
    hlogt.eventually_ge_atTop 2, hlogt.eventually_ge_atTop ((4 : ℝ)^(18*r)),
    hlogt.eventually_ge_atTop (110592*C), hroot.eventually_ge_atTop 18432,
    hcast.eventually hsup] with Y hY hL hlog h4r hCLog ha hsmall
  let Q := majCutM r Y
  let D := Y-1
  let l := Real.log (Y : ℝ)
  let a := (Y : ℝ)^(1/6 : ℝ)
  let E := C*(Y : ℝ)/l^(3*k+1)
  change (18432 : ℝ) ≤ a at ha
  change (2 : ℝ) ≤ l at hlog
  change (110592*C : ℝ) ≤ l at hCLog
  change (4 : ℝ)^(18*r) ≤ l at h4r
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hY' : (4 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlpos : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have ha0 : 0 ≤ a := by linarith
  have ha6 : a^6 = (Y : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hQlog : (Q : ℝ) ≤ l^k := calc
    _ = (logScale Y : ℝ)^(18*r) := by simp [Q, majCutM]
    _ ≤ (4*l)^(18*r) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (logScale_le_four_log hY) _
    _ = (4 : ℝ)^(18*r)*l^(18*r) := mul_pow _ _ _
    _ ≤ l*l^(18*r) := mul_le_mul_of_nonneg_right h4r (by positivity)
    _ = _ := by dsimp [k]; rw [pow_succ, mul_comm]
  have hlk : l^k ≤ a := by
    change ‖l ^ (k : ℝ)‖ ≤ ‖a‖ at hsmall
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlpos.le k),
      Real.norm_of_nonneg ha0] at hsmall
    exact hsmall
  have hQa := hQlog.trans hlk
  have hQpos : 0 < Q := by dsimp [Q, majCutM]; exact pow_pos (by omega) _
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
  have hD : 0 < D := by dsimp [D]; omega
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDY : (D : ℝ) + 1 = (Y : ℝ) := by
    change ((Y-1 : ℕ) : ℝ) + 1 = (Y : ℝ)
    rw [Nat.cast_sub (by omega : 1 ≤ Y), Nat.cast_one]
    ring
  have ha4 : 4 ≤ a^4 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 2 ≤ a) 4
    norm_num at hp
    linarith
  have hQ2 : 4*(Q : ℝ)^2 ≤ (Y : ℝ) := calc
    _ ≤ 4*a^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hQa 2) (by norm_num)
    _ ≤ a^4 * a^2 := mul_le_mul_of_nonneg_right ha4 (sq_nonneg a)
    _ = _ := by rw [← ha6]; ring
  have hsep : 2*Q^2 < D := by
    have h : 2*(Q : ℝ)^2 < (D : ℝ) := by linarith
    exact_mod_cast h
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hEY : E ≤ (Y : ℝ) := by
    have hpow : l ≤ l^(3*k+1) := calc
      _ = l^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)
    apply (div_le_iff₀ (pow_pos hlpos _)).2
    have hc : C ≤ l := by linarith
    exact (mul_le_mul_of_nonneg_right (hc.trans hpow) hYpos.le).trans_eq (mul_comm _ _)
  have hwidth : (2*(Q : ℝ))/(D : ℝ) ≤ (4*(Q : ℝ))/(Y : ℝ) := by
    have hhalf : (Y : ℝ)/2 ≤ (D : ℝ) := by linarith
    convert div_le_div_of_nonneg_left (show 0 ≤ 2*(Q : ℝ) by positivity)
      (by positivity : 0 < (Y : ℝ)/2) hhalf using 1
    ring
  have hQcub : (Q : ℝ)^3 ≤ l^(3*k) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQlog 3
    simpa only [← pow_mul, Nat.mul_comm k 3] using h
  change 4 ≤ Y ∧ 4 ≤ logScale Y ∧ 2 ≤ l ∧ 2*Q^2 < D ∧ 0 ≤ E ∧ _ ∧ _
  refine ⟨hY, hL, hlog, hsep, hE0, ?_, ?_⟩
  · calc
      _ ≤ ((Q : ℝ) * (2*(Q : ℝ))) * (4*(Q : ℝ)/(Y : ℝ)) *
          (((3 : ℝ)*(Y : ℝ)) * E) := by
        apply mul_le_mul
        · apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q); linarith
          · exact hwidth
          · positivity
          · positivity
        · apply mul_le_mul_of_nonneg_right _ hE0
          rw [hDY]
          linarith
        · positivity
        · positivity
      _ = 24*(Q : ℝ)^3*E := by field_simp; ring
      _ ≤ 24*l^(3*k)*E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQcub (by norm_num)) hE0
      _ = 24*C*(Y : ℝ)/l := by dsimp [E]; rw [pow_succ]; field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ hlpos).2
        have h := mul_le_mul_of_nonneg_right hCLog hYpos.le
        linarith
  · intro h hh
    have hh' : (h : ℝ)^3 ≤ (Y : ℝ)^2 := by exact_mod_cast hh
    have hha : (h : ℝ) ≤ a^4 := by
      apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg h) (by positivity)
        (by decide : 3 ≠ 0)).mp
      rw [show (a^4)^3 = (a^6)^2 by ring, ha6]
      exact hh'
    have hsqrt : Real.sqrt (Q : ℝ) ≤ (Q : ℝ) := by
      apply (Real.sqrt_le_left (Nat.cast_nonneg Q)).mpr
      have h := mul_le_mul_of_nonneg_right hQ1 (Nat.cast_nonneg (α := ℝ) Q)
      nlinarith only [h]
    calc
      _ ≤ 4*a*a^4 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hsqrt.trans hQa) (by norm_num)
        · exact hha
        · positivity
        · positivity
      _ = 4*a^5 := by ring
      _ ≤ a^6/4608 := by
        have h := mul_le_mul_of_nonneg_right ha (pow_nonneg ha0 5)
        nlinarith only [h]
      _ = _ := by rw [ha6]

/-- Uniform normalized major-arc lower bound on the even targets of a reservoir stage. -/
theorem stage_major_floor (r : ℕ) (hr : 1 ≤ r) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
      let Y : ℕ := 2^(9*j/10)
      let D := Y-1
      let Q := majCutM r Y
      ∀ y h : ℕ, (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j →
        let J := y-2*Y+h-1
        ∀ n ∈ Icc y (y+h), Even n →
          a*(Y : ℝ)*targetSingular n ≤
            (GoldbachBlockGeometry.majorContribution Q D (ThinReservoirMajor.mixed Y J D n)).re := by
  let k := 18*r+1
  obtain ⟨C, hC, T, hBand⟩ := ThinReservoirBandErrors.uniform_errors (3*k+1) r
  refine ⟨1/2304, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℕ),
    stage_Y_tendsto.eventually_ge_atTop T,
    stage_Y_tendsto.eventually (scale_major_error_bounds r C hC)] with j hj hYT hb
  let Y : ℕ := 2^(9*j/10)
  let D := Y-1
  let Q := majCutM r Y
  let E := C*(Y : ℝ)/(Real.log (Y : ℝ))^(3*k+1)
  change 4 ≤ Y ∧ 4 ≤ logScale Y ∧ 2 ≤ Real.log (Y : ℝ) ∧ 2*Q^2 < D ∧ 0 ≤ E ∧
    (Q : ℝ) * ((Q : ℝ) + 1) * (2 * Q / D) * ((2 * ((D : ℝ) + 1) + E) * E)
      ≤ (Y : ℝ)/4608 ∧
    ∀ h : ℕ, h^3 ≤ Y^2 → 4 * Real.sqrt (Q : ℝ) * (h : ℝ) ≤ (Y : ℝ)/4608 at hb
  obtain ⟨hY, hLg, hYlog, hsep, hE, hA, hgeometryLoss⟩ := hb
  change ∀ y h : ℕ, (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j →
    let J := y-2*Y+h-1
    ∀ n ∈ Icc y (y+h), Even n →
      (1/2304 : ℝ)*(Y : ℝ)*targetSingular n ≤
        (GoldbachBlockGeometry.majorContribution Q D (ThinReservoirMajor.mixed Y J D n)).re
  intro y h hw
  let J := y-2*Y+h-1
  change ∀ n ∈ Icc y (y+h), Even n → _
  intro n hn hneven
  have hnBounds := Finset.mem_Icc.mp hn
  obtain ⟨hyY, hhY, _, _⟩ := ThinReservoirBlockGeometry.stage_window_geometry
    (by omega : 20 ≤ j) hw
  change 4*Y ≤ y at hyY
  change h+1 ≤ Y at hhY
  have hg := stage_major_natural_geometry hj hw
  change Y ≤ J ∧ J^3 ≤ Y^4 ∧ y+h ≤ Y^2 ∧ h^3 ≤ Y^2 at hg
  obtain ⟨hYJ, hJpow, hnY2, hhpow⟩ := hg
  obtain ⟨m, hmode, hmD, hmnear⟩ := ThinReservoirBlockGeometry.block_convolution_geometry
    (Y := Y) (by omega) hhY hn
  have hYpos : 0 < Y := by omega
  have hD : 0 < D := by dsimp [D]; omega
  have hnY : Y ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hln : 2 ≤ Real.log (n : ℝ) :=
    hYlog.trans (Real.log_le_log (by exact_mod_cast hYpos) (by exact_mod_cast hnY))
  have hlnUpper : Real.log (n : ℝ) ≤ 2*(logScale Y : ℝ) := calc
    _ ≤ Real.log ((Y : ℝ)^2) := Real.log_le_log
      (by exact_mod_cast hnpos) (by exact_mod_cast hnBounds.2.trans hnY2)
    _ = 2*Real.log (Y : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Conjectures.Cuts.Task474580c269b155c270797611_aux.log_le_logScale hYpos (by omega) hLg)
      (by norm_num)
  obtain ⟨hQ, hQbudget, hQlogs⟩ := weighted_major_numeric_conditions hLg hr hln hlnUpper
  change 4 ≤ Q at hQ
  have hQ2 : Q ≤ Q^2 := by
    calc
      _ = Q^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  have hmajorModel := anchored_model_target_singular_floor D Q n m hD hQ (by omega)
    hmD hnpos hneven hln hQbudget hQlogs
  have hJr : (J : ℝ)^(3/4 : ℝ) ≤ (Y : ℝ) := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg J) _) (Nat.cast_nonneg Y)
      (by decide : 4 ≠ 0)).mp
    have he : ((J : ℝ)^(3/4 : ℝ))^4 = (J : ℝ)^3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg J)]
      norm_num
    rw [he]
    exact_mod_cast hJpow
  have happrox : ∀ (q a : ℕ) (t : ℝ), 0 < q → q ≤ Q → |t| ≤ blockWidth D Q q →
      ‖BulkCircle.S Y D ((a : ℝ)/q+t) - unitMean q a * BulkCircle.U Y D t‖ ≤ E ∧
      ‖BulkCircle.S J D ((a : ℝ)/q+t) - unitMean q a * BulkCircle.U J D t‖ ≤ E := by
    intro q a t hq hqQ ht
    exact hBand Y hYT J hYJ hJr q a hq hqQ t ht
  have hmodelError := ThinReservoirMajor.major_error (Q := Q) (D := D) hD hmode hsep hE happrox
  have hnearR : (D : ℝ) - (m : ℝ) ≤ h := by
    rw [← Nat.cast_sub hmD]
    exact_mod_cast hmnear
  have hloss : 4 * Real.sqrt (Q : ℝ) * ((D : ℝ) - (m : ℝ)) ≤ (Y : ℝ)/4608 :=
    (mul_le_mul_of_nonneg_left hnearR (by positivity)).trans (hgeometryLoss h hhpow)
  have hSm : 1 ≤ targetSingular n := targetSingular_one_le n
  have hDhalf : (Y : ℝ) ≤ 2*(D : ℝ) := by
    exact_mod_cast (show Y ≤ 2*D by dsimp [D]; omega)
  have hDmain : (Y : ℝ)/1152 * targetSingular n ≤ (D : ℝ)/576 * targetSingular n :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hSterm : (Y : ℝ)/2304 ≤ (Y : ℝ)/2304 * targetSingular n :=
    le_mul_of_one_le_right (by positivity) hSm
  change (1/2304 : ℝ)*(Y : ℝ)*targetSingular n ≤
    (GoldbachBlockGeometry.majorContribution Q D (ThinReservoirMajor.mixed Y J D n)).re
  linarith only [hmajorModel, hA, hloss, hDmain, hSterm, hmodelError]

end ThinReservoir

end

section

open Finset OAI.Problem337
open scoped BigOperators Classical ArithmeticFunction.Moebius

namespace ThinReservoirTripleSieve

noncomputable section

def Roots (n m d : ℕ) :=
  {x : ZMod d // x * ((n : ZMod d) - x) * ((m : ZMod d) - x) = 0}

def rootCount (n m d : ℕ) : ℕ := Nat.card (Roots n m d)

def rootsCRT (n m d e : ℕ) (h : d.Coprime e) :
    Roots n m (d * e) ≃ Roots n m d × Roots n m e := by
  let φ := ZMod.chineseRemainder h
  apply (Equiv.subtypeEquiv φ.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((n : ZMod (d * e)) - x) * ((m : ZMod (d * e)) - x) = 0 ↔
    (φ x).1 * ((n : ZMod d) - (φ x).1) * ((m : ZMod d) - (φ x).1) = 0 ∧
      (φ x).2 * ((n : ZMod e) - (φ x).2) * ((m : ZMod e) - (φ x).2) = 0
  have hφ := φ.injective.eq_iff
    (a := x * ((n : ZMod (d * e)) - x) * ((m : ZMod (d * e)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using hφ.symm

theorem rootCount_mul (n m d e : ℕ) (h : d.Coprime e) :
    rootCount n m (d * e) = rootCount n m d * rootCount n m e := by
  unfold rootCount
  rw [Nat.card_congr (rootsCRT n m d e h), Nat.card_prod]

@[simp] theorem rootCount_one (n m : ℕ) : rootCount n m 1 = 1 := by
  unfold rootCount Roots
  have e : {x : ZMod 1 // x * ((n : ZMod 1) - x) * ((m : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

theorem rootCount_prime (n m p : ℕ) (hp : p.Prime) :
    rootCount n m p = ({0, (n : ZMod p), (m : ZMod p)} : Finset (ZMod p)).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter (fun x : ZMod p =>
      x * ((n : ZMod p) - x) * ((m : ZMod p) - x) = 0)) =
      {0, (n : ZMod p), (m : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero, sub_eq_zero,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold rootCount Roots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]

theorem rootCount_prime_le (n m p : ℕ) (hp : p.Prime) : rootCount n m p ≤ 3 := by
  rw [rootCount_prime n m p hp]
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le (n : ZMod p) ({(m : ZMod p)} : Finset (ZMod p))
    simp only [Finset.card_singleton] at h
    omega)

theorem rootCount_prime_pos (n m p : ℕ) (hp : p.Prime) : 0 < rootCount n m p := by
  rw [rootCount_prime n m p hp]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩

def density (n m : ℕ) : ArithmeticFunction ℝ where
  toFun d := (rootCount n m d : ℝ) / (d : ℝ)
  map_zero' := by simp

theorem density_apply (n m d : ℕ) :
    density n m d = (rootCount n m d : ℝ) / (d : ℝ) := rfl

theorem density_multiplicative (n m : ℕ) : (density n m).IsMultiplicative := by
  constructor
  · simp [density_apply]
  · intro d e h
    simp only [density_apply, rootCount_mul n m d e h, Nat.cast_mul, mul_div_mul_comm]

theorem density_prime_bounds (n m p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    0 < density n m p ∧ density n m p < 1 := by
  rw [density_apply]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  refine ⟨div_pos (by exact_mod_cast rootCount_prime_pos n m p hp) hp0, ?_⟩
  rw [div_lt_one hp0]
  exact_mod_cast (rootCount_prime_le n m p hp).trans_lt hp3

def polynomial (n m x : ℕ) : ℕ := x * (n - x) * (m - x)

theorem rootCount_filter (n m d : ℕ) [NeZero d] :
    rootCount n m d = (Finset.univ.filter (fun x : ZMod d =>
      x * ((n : ZMod d) - x) * ((m : ZMod d) - x) = 0)).card := by
  unfold rootCount Roots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rootCount_le (n m d : ℕ) [NeZero d] : rootCount n m d ≤ d := by
  rw [rootCount_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem polynomial_discrepancy (n m d a L : ℕ) [NeZero d]
    (hn : a + L ≤ n) (hm : a + L ≤ m) :
    |(((Ico a (a + L)).filter (fun x => d ∣ polynomial n m x)).card : ℝ) -
      density n m d * L| ≤ rootCount n m d := by
  have hfilter : ((Ico a (a + L)).filter (fun x => d ∣ polynomial n m x)) =
      (Ico a (a + L)).filter (fun x : ℕ =>
        (x : ZMod d) * ((n : ZMod d) - (x : ZMod d)) *
          ((m : ZMod d) - (x : ZMod d)) = 0) := by
    apply Finset.filter_congr
    intro x hx
    have hxn := ((Finset.mem_Ico.mp hx).2.le.trans hn)
    have hxm := ((Finset.mem_Ico.mp hx).2.le.trans hm)
    rw [polynomial, ← Nat.cast_sub hxn, ← Nat.cast_sub hxm, ← Nat.cast_mul,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [density_apply, hfilter, rootCount_filter]
  simpa only [div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((n : ZMod d) - x) * ((m : ZMod d) - x) = 0) a L

def sieve (n m a L P : ℕ) (hP : Squarefree P)
    (hP3 : ∀ p ∈ P.primeFactors, 3 < p) : BoundingSieve :=
  PrimePairSieve.imageSieve (Ico a (a + L)) (polynomial n m) P hP
    (density n m) (density_multiplicative n m)
    (fun p hp hd => (density_prime_bounds n m p hp
      (hP3 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hP.ne_zero⟩))).1)
    (fun p hp hd => (density_prime_bounds n m p hp
      (hP3 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hP.ne_zero⟩))).2)

theorem sieve_rem (n m a L P d : ℕ) (hP : Squarefree P)
    (hP3 : ∀ p ∈ P.primeFactors, 3 < p) [NeZero d] (hn : a + L ≤ n) (hm : a + L ≤ m) :
    |(sieve n m a L P hP hP3).rem d| ≤ rootCount n m d := by
  unfold sieve
  rw [PrimePairSieve.imageSieve_rem, Nat.card_Ico]
  simpa using polynomial_discrepancy n m d a L hn hm

theorem optimal_weighted_mass (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * (d : ℝ)) ≤
      (z : ℝ)^2 := by
  classical
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then (d : ℝ) else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hdz : d ≤ z
      · rw [ite_eq_left hdz]
        have hW : |SelbergOptimal.optimalWeight s z d| ≤ 1 := by
          rw [SelbergOptimal.optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
          convert SelbergOptimal.abs_normalized_complement_le_one s hz
            (Nat.dvd_of_mem_divisors hd) using 1
          unfold SelbergOptimal.complementNormalizer
          congr 1
          ring
        simpa using mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      · rw [ite_eq_right hdz, SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge hdz)]
        simp
    _ = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z), (d : ℝ) :=
      (sum_filter _ _).symm
    _ ≤ ∑ d ∈ Icc 1 z, (d : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩
      · intros
        positivity
    _ ≤ ∑ _d ∈ Icc 1 z, (z : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact_mod_cast (mem_Icc.mp hd).2
    _ = _ := by simp [pow_two]

theorem sifted_upper (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ (a : ℝ) * b) :
    s.siftedSum ≤ s.totalMass / SelbergOptimal.normalizer s z + (z : ℝ)^4 := by
  refine (SelbergOptimal.siftedSum_le s hz).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * (d : ℝ))^2 :=
      SelbergError.errSum_lambdaSquared_le_sq s (SelbergOptimal.optimalWeight s z)
        (fun d => (d : ℝ)) hrem
    _ ≤ ((z : ℝ)^2)^2 := by
      exact pow_le_pow_left₀ (sum_nonneg (by intros; positivity))
        (optimal_weighted_mass s hz) 2
    _ = _ := by ring

def candidates (n m a L : ℕ) : Finset ℕ :=
  (Ico a (a + L)).filter fun p => p.Prime ∧ (n - p).Prime ∧ (m - p).Prime

theorem candidates_finite_bound (n m a L P y z : ℕ) (hP : Squarefree P)
    (hP3 : ∀ p ∈ P.primeFactors, 3 < p) (hPy : ∀ p ∈ P.primeFactors, p ≤ y)
    (ha : y < a) (hn : a + L + y ≤ n) (hm : a + L + y ≤ m) (hz : 1 ≤ z) :
    ((candidates n m a L).card : ℝ) ≤
      (L : ℝ) / SelbergOptimal.normalizer (sieve n m a L P hP hP3) z + (z : ℝ)^4 := by
  let s := sieve n m a L P hP hP3
  have hrem : ∀ a' ∈ s.prodPrimes.divisors, ∀ b' ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a' b')| ≤ (a' : ℝ) * b' := by
    intro a' ha' b' hb'
    let : NeZero a' := ⟨(Nat.pos_of_mem_divisors ha').ne'⟩
    let : NeZero b' := ⟨(Nat.pos_of_mem_divisors hb').ne'⟩
    let : NeZero (Nat.lcm a' b') := ⟨Nat.lcm_ne_zero (NeZero.ne a') (NeZero.ne b')⟩
    refine (sieve_rem n m a L P _ hP hP3 (by omega) (by omega)).trans ?_
    have hnat : rootCount n m (Nat.lcm a' b') ≤ a' * b' :=
      (rootCount_le n m _).trans (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos a') (NeZero.pos b'))
        (Nat.lcm_dvd_mul a' b'))
    exact_mod_cast hnat
  have hmass : s.totalMass = (L : ℝ) := by
    change ((Ico a (a + L)).card : ℝ) = _
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hsum : s.siftedSum =
      (((Ico a (a + L)).filter (fun x => P.Coprime (polynomial n m x))).card : ℝ) := by
    apply PrimePairSieve.imageSieve_siftedSum
  have hcop : candidates n m a L ⊆ (Ico a (a + L)).filter
      (fun x => P.Coprime (polynomial n m x)) := by
    intro x hx
    obtain ⟨hxI, hxp, hnx, hmx⟩ := Finset.mem_filter.mp hx
    have hxL := Finset.mem_Ico.mp hxI
    apply Finset.mem_filter.mpr
    refine ⟨hxI, Nat.coprime_of_dvd ?_⟩
    intro p hp hpP hpol
    have hpy := hPy p (Nat.mem_primeFactors.mpr ⟨hp, hpP, hP.ne_zero⟩)
    have hsmall {q : ℕ} (hq : q.Prime) (hle : y < q) : ¬ p ∣ q := by
      intro h
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
      omega
    rw [polynomial, hp.dvd_mul, hp.dvd_mul] at hpol
    rcases hpol with (hx' | hn') | hm'
    · exact hsmall hxp (by omega) hx'
    · exact hsmall hnx (by omega) hn'
    · exact hsmall hmx (by omega) hm'
  have hcard : ((candidates n m a L).card : ℝ) ≤ s.siftedSum := by
    rw [hsum]
    exact_mod_cast Finset.card_le_card hcop
  calc
    _ ≤ s.siftedSum := hcard
    _ ≤ s.totalMass / SelbergOptimal.normalizer s z + (z : ℝ)^4 :=
      sifted_upper s hz hrem
    _ = _ := by rw [hmass]

theorem truncated_mass (y : ℕ) (hy : 2 ≤ y) (s : Finset ℕ) (hs : s ⊆ y.primesLE)
    (w : ℕ → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hRatio : ∀ p ∈ s, w p / (1 + w p) ≤ 3 / (p : ℝ)) :
    (∏ p ∈ s, (1 + w p)) ≤ 2 *
      ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ y^12 then ∏ p ∈ t, w p else 0 := by
  let W (t : Finset ℕ) : ℝ := ∏ p ∈ t, w p
  let d (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
  let mass : ℝ := ∏ p ∈ s, (1 + w p)
  let kept : ℝ := ∑ t ∈ s.powerset, if d t ≤ y^12 then W t else 0
  change mass ≤ 2 * kept
  have hW (t : Finset ℕ) (ht : t ∈ s.powerset) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => hw p (Finset.mem_powerset.mp ht hp)
  have hP (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primesLE (hs hp)
  have htotal : (∑ t ∈ s.powerset, W t) = mass := (Finset.prod_one_add _).symm
  have hpoint (t : Finset ℕ) (ht : t ∈ s.powerset) :
      (if y^12 < d t then W t else 0) * (12 * Real.log y) ≤ W t * Real.log (d t) := by
    have hpos : 0 < d t := Finset.prod_pos fun p hp =>
      (hP p (Finset.mem_powerset.mp ht hp)).pos
    split
    · rename_i hlarge
      apply mul_le_mul_of_nonneg_left _ (hW t ht)
      have hh := Real.log_le_log (show (0 : ℝ) < ((y^12 : ℕ) : ℝ) by positivity)
        (show ((y^12 : ℕ) : ℝ) ≤ d t by exact_mod_cast hlarge.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hh
    · rw [zero_mul]
      exact mul_nonneg (hW t ht) (Real.log_nonneg (by exact_mod_cast hpos))
  have hlogprod (t : Finset ℕ) (ht : t ∈ s.powerset) :
      Real.log (d t) = ∑ p ∈ t, Real.log (p : ℝ) := by
    unfold d
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p (Finset.mem_powerset.mp ht hp)).ne_zero
  have hratioSum : (∑ p ∈ s, w p / (1 + w p) * Real.log p) ≤ 6 * Real.log y := by
    calc
      _ ≤ ∑ p ∈ s, 3 * (Real.log (p : ℝ) / p) := by
        apply sum_le_sum
        intro p hp
        calc
          _ ≤ (3 / (p : ℝ)) * Real.log p :=
            mul_le_mul_of_nonneg_right (hRatio p hp)
              (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
          _ = _ := by ring
      _ ≤ ∑ p ∈ y.primesLE, 3 * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro p hp _
        have := Real.log_nonneg (show (1 : ℝ) ≤ p by
          exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
        positivity
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [CentralSelberg.weighted_harmonic y (by omega)]
  have hmoment : (∑ t ∈ s.powerset, W t * Real.log (d t)) ≤ mass * (6 * Real.log y) := by
    calc
      _ = ∑ t ∈ s.powerset, W t * ∑ p ∈ t, Real.log (p : ℝ) :=
        sum_congr rfl fun t ht => by rw [hlogprod t ht]
      _ = mass * ∑ p ∈ s, w p / (1 + w p) * Real.log p :=
        CentralSelberg.powerset_moment s w (fun p => Real.log (p : ℝ)) hw
      _ ≤ _ := mul_le_mul_of_nonneg_left hratioSum (Finset.prod_nonneg fun p hp => by
        linarith [hw p hp])
  have hdiff : (∑ t ∈ s.powerset, if y^12 < d t then W t else 0) = mass - kept := by
    rw [← htotal, show kept = _ from rfl, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases ht : d t ≤ y^12
    · simp [ht, not_lt.mpr ht]
    · simp [ht, lt_of_not_ge ht]
  have h := (sum_le_sum hpoint).trans hmoment
  rw [← Finset.sum_mul, hdiff] at h
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  apply (le_of_mul_le_mul_right (a := Real.log (y : ℝ)) ?_ hlog)
  linarith only [h]

theorem normalizer_subsets (s : BoundingSieve) (z : ℕ) :
    SelbergOptimal.normalizer s z =
      ∑ t ∈ s.prodPrimes.primeFactors.powerset,
        if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, s.nu p * (1 - s.nu p)⁻¹ else 0 := by
  let T := s.prodPrimes.primeFactors.powerset
  let index (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
  have prime (t : Finset ℕ) (ht : t ∈ T) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  have hidx (t : Finset ℕ) (ht : t ∈ T) : (index t).primeFactors = t :=
    Nat.primeFactors_prod (prime t ht)
  have hmap : s.prodPrimes.divisors = T.image index := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdP, hP⟩ := Nat.mem_divisors.mp hd
      have hdSq := s.prodPrimes_squarefree.squarefree_of_dvd hdP
      have hsubset := Nat.primeFactors_mono hdP hP
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hsubset,
        Nat.prod_primeFactors_of_squarefree hdSq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, BoundingSieve.prodPrimes_ne_zero⟩
      have h : (∏ p ∈ t, p) ∣ ∏ p ∈ s.prodPrimes.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
      simpa only [index, Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree] using h
  unfold SelbergOptimal.normalizer
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hidx a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hidx b hb)))]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [BoundingSieve.selbergTerms_apply, hidx t ht, index]
  split_ifs
  · rw [s.nu_mult.map_prod_of_prime t (prime t ht), Finset.prod_mul_distrib]
  · rfl

def screen (y : ℕ) : Finset ℕ := y.primesLE.filter (fun p => 3 < p)

def screenProduct (y : ℕ) : ℕ := ∏ p ∈ screen y, p

theorem screen_primeFactors (y : ℕ) : (screenProduct y).primeFactors = screen y :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)

theorem screen_squarefree (y : ℕ) : Squarefree (screenProduct y) := by
  have h := Nat.squarefree_prod_primeFactors (screenProduct y)
  rw [screen_primeFactors] at h
  exact h

theorem screen_primes_gt_three (y p : ℕ) (hp : p ∈ (screenProduct y).primeFactors) : 3 < p := by
  rw [screen_primeFactors] at hp
  exact (Finset.mem_filter.mp hp).2

theorem screen_primes_le (y p : ℕ) (hp : p ∈ (screenProduct y).primeFactors) : p ≤ y := by
  rw [screen_primeFactors] at hp
  exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1

def weight (n m p : ℕ) : ℝ := density n m p * (1 - density n m p)⁻¹

theorem screen_normalizer_mass (n m a L y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ screen y, (1 + weight n m p)) ≤ 2 * SelbergOptimal.normalizer
      (sieve n m a L (screenProduct y) (screen_squarefree y) (screen_primes_gt_three y))
      (y^12) := by
  have hsubset : screen y ⊆ y.primesLE := Finset.filter_subset _ _
  have hweight (p : ℕ) (hp : p ∈ screen y) : 0 ≤ weight n m p := by
    have h := density_prime_bounds n m p (Nat.prime_of_mem_primesLE (hsubset hp))
      (Finset.mem_filter.mp hp).2
    unfold weight
    exact mul_nonneg h.1.le (inv_nonneg.mpr (sub_nonneg.mpr h.2.le))
  have hratio (p : ℕ) (hp : p ∈ screen y) : weight n m p / (1 + weight n m p) ≤ 3 / (p : ℝ) := by
    have hP := Nat.prime_of_mem_primesLE (hsubset hp)
    have h := density_prime_bounds n m p hP (Finset.mem_filter.mp hp).2
    have hden : 1 - density n m p ≠ 0 := by linarith [h.2]
    have heq : weight n m p / (1 + weight n m p) = density n m p := by
      unfold weight
      field_simp
      ring
    rw [heq, density_apply]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rootCount_prime_le n m p hP) (by positivity)
  rw [normalizer_subsets]
  simpa only [sieve, PrimePairSieve.imageSieve, screen_primeFactors, weight] using
    truncated_mass y hy (screen y) hsubset (weight n m) hweight hratio

def inverseEuler (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

theorem inverseEuler_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ inverseEuler p := by
  unfold inverseEuler
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hz : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1) hz, inv_one]
  linarith [inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

theorem harmonic_screen (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ 3 * ∏ p ∈ screen y, inverseEuler p := by
  let omitted := y.primesLE.filter (fun p => ¬3 < p)
  have hsub : omitted ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpY, hgt⟩ := mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE hpY).two_le
    simp only [mem_insert, mem_singleton]
    omega
  have hsmall : (∏ p ∈ omitted, inverseEuler p) ≤ 3 := by
    calc
      _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), inverseEuler p := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        · intro p hp
          exact zero_le_one.trans (inverseEuler_one_le
            (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1))
        · intro p hp _
          apply inverseEuler_one_le
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with h | h <;> rw [h] <;> decide
      _ = _ := by norm_num [inverseEuler]
  have hmain : 0 ≤ ∏ p ∈ screen y, inverseEuler p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (inverseEuler_one_le
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1))
  calc
    _ ≤ ∏ p ∈ y.primesLE, inverseEuler p := CentralSelberg.harmonic_product y
    _ = (∏ p ∈ omitted, inverseEuler p) * ∏ p ∈ screen y, inverseEuler p := by
      exact (Finset.prod_filter_not_mul_prod_filter y.primesLE (fun p => 3 < p) inverseEuler).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hmain

def localFactor (n m p : ℕ) : ℝ :=
  (1 - density n m p) / (1 - (p : ℝ)⁻¹)^3

theorem localFactor_pos (n m p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    0 < localFactor n m p := by
  have h := density_prime_bounds n m p hp hp3
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold localFactor
  exact div_pos (sub_pos.mpr h.2)
    (pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)) _)

theorem screen_normalizer_log (n m a L y : ℕ) (hy : 2 ≤ y) :
    (Real.log ((y : ℝ) + 1))^3 ≤
      54 * (∏ p ∈ screen y, localFactor n m p) *
        SelbergOptimal.normalizer
          (sieve n m a L (screenProduct y) (screen_squarefree y) (screen_primes_gt_three y))
          (y^12) := by
  have hpos : 0 ≤ ∏ p ∈ screen y, localFactor n m p := by
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨hp, hp3⟩ := Finset.mem_filter.mp hp
    exact (localFactor_pos n m p (Nat.prime_of_mem_primesLE hp) hp3).le
  have hmass := screen_normalizer_mass n m a L y hy
  have hlog0 : 0 ≤ Real.log ((y : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg y : (0 : ℝ) ≤ y)])
  have hid :
      (∏ p ∈ screen y, inverseEuler p)^3 =
        (∏ p ∈ screen y, localFactor n m p) * ∏ p ∈ screen y, (1 + weight n m p) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp, hp3⟩ := Finset.mem_filter.mp hp
    have hpP := Nat.prime_of_mem_primesLE hp
    have h := density_prime_bounds n m p hpP hp3
    have hne : (1 - density n m p) ≠ 0 := by linarith [h.2]
    have hpR : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
    have hpinv : 1 - (p : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)).ne'
    unfold inverseEuler localFactor weight
    field_simp
    ring
  calc
    _ ≤ (3 * ∏ p ∈ screen y, inverseEuler p)^3 :=
      pow_le_pow_left₀ hlog0 (harmonic_screen y) 3
    _ = 27 * ((∏ p ∈ screen y, inverseEuler p)^3) := by ring
    _ = 27 * ((∏ p ∈ screen y, localFactor n m p) *
        ∏ p ∈ screen y, (1 + weight n m p)) := by rw [hid]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass hpos) (by norm_num : (0 : ℝ) ≤ 27)
      convert h using 1
      ring

set_option maxHeartbeats 1800000 in
theorem candidates_screen_bound (n m a L y : ℕ) (hy : 2 ≤ y)
    (ha : y < a) (hn : a + L + y ≤ n) (hm : a + L + y ≤ m) :
    ((candidates n m a L).card : ℝ) ≤
      54 * (L : ℝ) * (∏ p ∈ screen y, localFactor n m p) /
        (Real.log ((y : ℝ) + 1))^3 + ((y^12 : ℕ) : ℝ)^4 := by
  let s := sieve n m a L (screenProduct y) (screen_squarefree y) (screen_primes_gt_three y)
  have hy0 : 0 < y := by omega
  have hz : 1 ≤ y^12 := pow_pos hy0 _
  have hnormPos := SelbergOptimal.normalizer_pos s hz
  have hlog : 0 < (Real.log ((y : ℝ) + 1))^3 := by
    apply pow_pos
    apply Real.log_pos
    have h : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have h := screen_normalizer_log n m a L y hy
  have hmain : (L : ℝ) / SelbergOptimal.normalizer s (y^12) ≤
      54 * (L : ℝ) * (∏ p ∈ screen y, localFactor n m p) /
        (Real.log ((y : ℝ) + 1))^3 := by
    apply (div_le_div_iff₀ hnormPos hlog).mpr
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    convert hh using 1 <;> ring
  exact (candidates_finite_bound n m a L (screenProduct y) y (y^12)
    (screen_squarefree y) (screen_primes_gt_three y) (screen_primes_le y)
    ha hn hm hz).trans (add_le_add hmain le_rfl)

end

end ThinReservoirTripleSieve

end

section

open scoped BigOperators

namespace ThinReservoir

open ErdosStraus.PrimeEstimates.Mertens

private theorem primeFactors_card_mul_log_le {d : ℕ} (hd : 0 < d) :
    (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log d := by
  have hpow : (2 : ℕ) ^ d.primeFactors.card ≤ d := calc
    _ = ∏ _p ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have hreal : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal

private theorem prime_collision_factor_le_exp {p : ℕ} (hp : 4 ≤ p) :
    1 + 1 / ((p : ℝ) - 2) ≤ Real.exp (1 / (p : ℝ) + 4 / (p : ℝ)^2) := by
  let t : ℝ := p
  have ht : 4 ≤ t := by
    change (4 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t - 2 := by linarith
  have hden : 0 < t ^ 2 * (t - 2) := mul_pos (sq_pos_of_pos ht0) ht2
  have h : 1 / (t - 2) ≤ 1 / t + 4 / t^2 := by
    apply le_of_mul_le_mul_right _ hden
    have left_mul : (1 / (t - 2)) * (t ^ 2 * (t - 2)) = t ^ 2 := by
      field_simp [ht2.ne']
    have right_mul : (1 / t + 4 / t^2) * (t ^ 2 * (t - 2)) =
        t * (t - 2) + 4 * (t - 2) := by
      field_simp [ht0.ne']
    rw [left_mul, right_mul]
    nlinarith
  calc
    _ ≤ 1 + (1 / t + 4 / t^2) := by gcongr
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (1 / t + 4 / t^2)

/-- The collision factors for the prime divisors of any positive difference.
The maximum handles small differences and suffices uniformly when the difference
is at most the outer scale. -/
theorem collision_divisor_product_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
      (∏ p ∈ d.primeFactors.filter (fun p => 3 < p), (1 + 1 / ((p : ℝ) - 2))) ≤
        C * Real.log (max 2 (Real.log (d : ℝ))) := by
  obtain ⟨M, hM, hmertens⟩ := mertensSecond
  let Z : ℝ := ∑' j : ℕ, 1 / (j : ℝ)^2
  let D : ℝ := mertensSecondConstant + M / Real.log 2 + 1 / Real.log 2 + 4 * Z
  refine ⟨Real.exp D, Real.exp_pos _, ?_⟩
  intro d hd
  let L : ℝ := max 2 (Real.log (d : ℝ))
  let P := d.primeFactors.filter (fun p => 3 < p)
  have hL2 : (2 : ℝ) ≤ L := le_max_left _ _
  have hLpos : 0 < L := by linarith
  have hL : Real.log (d : ℝ) ≤ L := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hcard : ((d.primeFactors.card : ℝ) / L) ≤ 1 / Real.log 2 := by
    apply (div_le_div_iff₀ hLpos hlog2).2
    simpa only [one_mul] using (primeFactors_card_mul_log_le hd).trans hL
  have hprimeSumSmall : (∑ p ∈ P.filter (fun p => p ≤ ⌊L⌋₊), 1 / (p : ℝ)) ≤
      primeReciprocalSum ⌊L⌋₊ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_primesUpTo.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2⟩
    · intro p _ _
      positivity
  have hprimeSumLarge : (∑ p ∈ P.filter (fun p => ¬ p ≤ ⌊L⌋₊), 1 / (p : ℝ)) ≤
      1 / Real.log 2 := calc
    _ ≤ ∑ _p ∈ P.filter (fun p => ¬ p ≤ ⌊L⌋₊), 1 / L := by
      apply Finset.sum_le_sum
      intro p hp
      have hpL : L < (p : ℝ) := (Nat.floor_lt hLpos.le).mp
        (lt_of_not_ge (Finset.mem_filter.mp hp).2)
      exact one_div_le_one_div_of_le hLpos hpL.le
    _ = ((P.filter (fun p => ¬ p ≤ ⌊L⌋₊)).card : ℝ) / L := by
      simp [div_eq_mul_inv]
    _ ≤ ((d.primeFactors.card : ℝ) / L) := by
      apply div_le_div_of_nonneg_right _ hLpos.le
      exact_mod_cast Finset.card_le_card
        ((Finset.filter_subset _ P).trans (Finset.filter_subset _ d.primeFactors))
    _ ≤ _ := hcard
  have hrecip : (∑ p ∈ P, 1 / (p : ℝ)) ≤
      primeReciprocalSum ⌊L⌋₊ + 1 / Real.log 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ ⌊L⌋₊)]
    exact add_le_add hprimeSumSmall hprimeSumLarge
  have hMbound : primeReciprocalSum ⌊L⌋₊ ≤
      Real.log (Real.log L) + mertensSecondConstant + M / Real.log 2 := by
    have h := (abs_le.mp (hmertens L hL2)).2
    have hn := div_le_div_of_nonneg_left hM.le hlog2 (Real.log_le_log (by norm_num) hL2)
    linarith only [h, hn]
  have hz : (∑ p ∈ P, 1 / (p : ℝ)^2) ≤ Z := by
    exact ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)).sum_le_tsum P
      (fun p hp => by positivity)
  have hsum : (∑ p ∈ P, (1 / (p : ℝ) + 4 / (p : ℝ)^2)) ≤ Real.log (Real.log L) + D := by
    rw [Finset.sum_add_distrib]
    simp_rw [← mul_one_div (4 : ℝ)]
    rw [← Finset.mul_sum]
    dsimp [D]
    linarith only [hrecip, hMbound, hz]
  have hfactor_pos : ∀ p ∈ P, 0 ≤ 1 + 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
    have hp4r : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  change (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 2))) ≤ Real.exp D * Real.log L
  calc
    _ ≤ ∏ p ∈ P, Real.exp (1 / (p : ℝ) + 4 / (p : ℝ)^2) :=
      Finset.prod_le_prod₀ hfactor_pos (fun p hp => prime_collision_factor_le_exp
        (Finset.mem_filter.mp hp).2)
    _ = Real.exp (∑ p ∈ P, (1 / (p : ℝ) + 4 / (p : ℝ)^2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (Real.log L) + D) := Real.exp_le_exp.mpr hsum
    _ = _ := by rw [Real.exp_add, Real.exp_log hlogL, mul_comm]

/-- Uniform collision-product bound for all positive differences up to `X`. -/
theorem collision_divisor_product_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (d : ℕ), 0 < d → (d : ℝ) ≤ X → 2 ≤ Real.log X →
      (∏ p ∈ d.primeFactors.filter (fun p => 3 < p), (1 + 1 / ((p : ℝ) - 2))) ≤
        C * Real.log (Real.log X) := by
  obtain ⟨C, hC, hprod⟩ := collision_divisor_product_loglog
  refine ⟨C, hC, fun X d hd hdX hX => (hprod d hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  exact max_le hX (Real.log_le_log (by exact_mod_cast hd) hdX)

/-- The uniform bound also applies to any truncation of the divisor product. -/
theorem collision_product_truncation_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (d : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) → 0 < d → (d : ℝ) ≤ X → 2 ≤ Real.log X →
      (∏ p ∈ P.filter (fun p => 3 < p ∧ p ∣ d), (1 + 1 / ((p : ℝ) - 2))) ≤
        C * Real.log (Real.log X) := by
  obtain ⟨C, hC, hbound⟩ := collision_divisor_product_uniform
  refine ⟨C, hC, ?_⟩
  intro X d P hP hd hdX hX
  have hsub : P.filter (fun p => 3 < p ∧ p ∣ d) ⊆ d.primeFactors.filter (fun p => 3 < p) := by
    intro p hp
    obtain ⟨hpP, hp3, hpd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP p hpP, hpd, hd.ne'⟩, hp3⟩
  have hone {p : ℕ} (hp : 3 < p) : 1 ≤ 1 + 1 / ((p : ℝ) - 2) := by
    have hp' : (3 : ℝ) < p := by exact_mod_cast hp
    have hpos : 0 < (p : ℝ) - 2 := by linarith
    exact le_add_of_nonneg_right (one_div_nonneg.mpr hpos.le)
  exact (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p hp => zero_le_one.trans (hone (Finset.mem_filter.mp hp).2.1))
    (fun p hp _ => hone (Finset.mem_filter.mp hp).2)).trans (hbound X d hd hdX hX)

end ThinReservoir

end

section

open Finset MeasureTheory
open scoped BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace ThinReservoirConvolution

noncomputable section

private theorem mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

theorem finite_coefficient (u v : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N) :
    (∫ t in (0 : ℝ)..1,
      (∑ k ∈ range (N+1), (u k : ℂ) * phase ((k:ℝ)*t)) *
      (∑ j ∈ range (N+1), (v j : ℂ) * phase ((j:ℝ)*t)) *
      phase (-(n:ℝ)*t)) =
      ∑ k ∈ range (N+1), if k ≤ n then (u k : ℂ) * (v (n-k) : ℂ) else 0 := by
  let I := range (N+1)
  let term (k j : ℕ) (t : ℝ) :=
    ((u k : ℂ) * (v j : ℂ)) * phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, phase]; fun_prop
  have hpoint (t : ℝ) :
      (∑ k ∈ I, (u k : ℂ) * phase ((k:ℝ)*t)) *
      (∑ j ∈ I, (v j : ℂ) * phase ((j:ℝ)*t)) * phase (-(n:ℝ)*t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  change (∫ t in (0 : ℝ)..1,
    (∑ k ∈ I, (u k:ℂ) * phase ((k:ℝ)*t)) *
    (∑ j ∈ I, (v j:ℂ) * phase ((j:ℝ)*t)) * phase (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  simp only [term, intervalIntegral.integral_const_mul, mode, mul_ite, mul_one, mul_zero]
  by_cases hkn : k ≤ n
  · have heq (j : ℕ) : (k : ℤ) + j - n = 0 ↔ j = n-k := by omega
    have hj : n-k ∈ I := mem_range.mpr (by unfold I at *; omega)
    simp [heq, hkn, hj]
  · have heq (j : ℕ) : (k : ℤ) + j - n ≠ 0 := by omega
    simp [heq, hkn]

def primePool (L D : ℕ) : Finset ℕ := (Ioc L (L+D+1)).filter Nat.Prime

def neighbors (L D n : ℕ) : Finset ℕ :=
  (primePool L D).filter fun p => (n-p).Prime

theorem weight_nonneg_le (P D p N : ℕ) (hpN : p ≤ N) :
    0 ≤ BulkCircle.ww P D p ∧ BulkCircle.ww P D p ≤ Real.log N := by
  unfold BulkCircle.ww
  split_ifs
  · refine ⟨BulkCircle.pw_pos _, ?_⟩
    by_cases hp : p.Prime
    · rw [primeWeight, ite_eq_left hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpN)
    · simp [primeWeight, hp, Real.log_natCast_nonneg N]
  · exact ⟨le_rfl, Real.log_natCast_nonneg N⟩

theorem full_re_le_neighbors (L J D N n : ℕ) (hL : L+D+1≤N)
    (hJ : J+D+1≤N) (hn : n ≤ N) :
    (∫ t in (0 : ℝ)..1, BulkCircle.S L D t * BulkCircle.S J D t *
      phase (-(n : ℝ)*t)).re ≤ (neighbors L D n).card * (Real.log N)^2 := by
  simp_rw [BulkCircle.as_mask N L D hL, BulkCircle.as_mask N J D hJ]
  rw [finite_coefficient (BulkCircle.ww L D) (BulkCircle.ww J D) N n hn, Complex.re_sum]
  have hs : neighbors L D n ⊆ range (N+1) := by
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_range.mpr (by omega)
  calc
    _ ≤ ∑ p ∈ range (N+1), if p ∈ neighbors L D n then (Real.log N)^2 else 0 := by
      apply sum_le_sum
      intro p hp
      have hpN : p ≤ N := Nat.le_of_lt_succ (mem_range.mp hp)
      by_cases hp' : p ≤ n
      · simp only [hp', ite_true, ← Complex.ofReal_mul, Complex.ofReal_re]
        by_cases h : p ∈ neighbors L D n
        · rw [ite_eq_left h, sq]
          have hpw := weight_nonneg_le L D p N hpN
          have hnw := weight_nonneg_le J D (n-p) N ((Nat.sub_le n p).trans hn)
          exact mul_le_mul hpw.2 hnw.2 hnw.1 (Real.log_natCast_nonneg N)
        · rw [ite_eq_right h]
          unfold neighbors primePool at h
          simp only [mem_filter, mem_Ioc] at h
          by_cases hq : L<p ∧ p≤L+D+1 ∧ p.Prime
          · have hnp : ¬ (n-p).Prime := fun hc => h ⟨⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩,hc⟩
            simp [BulkCircle.ww, primeWeight, hnp]
          · have hzero : BulkCircle.ww L D p = 0 := by
              unfold BulkCircle.ww
              split_ifs with hbound
              · have hnp : ¬ p.Prime := fun hc => hq ⟨hbound.1,hbound.2,hc⟩
                simp [primeWeight, hnp]
              · rfl
            simp [hzero]
      · simp only [ite_eq_right hp', Complex.zero_re]
        split_ifs <;> positivity
    _ = _ := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
      simp [nsmul_eq_mul]

end

end ThinReservoirConvolution

end

section

open Finset Filter
open scoped BigOperators Topology
open ThinReservoirTripleSieve

namespace ThinReservoirOverlap

noncomputable section

theorem count_mod (p n m : ℕ) (hp : p.Prime) :
    rootCount n m p = (insert (n % p) (insert (m % p) ({0} : Finset ℕ))).card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let roots : Finset (ZMod p) := {0, (n : ZMod p), (m : ZMod p)}
  have hcard : (roots.image ZMod.val).card = roots.card :=
    Finset.card_image_of_injective roots (ZMod.val_injective p)
  have heq : roots.image ZMod.val = insert (n % p) (insert (m % p) ({0} : Finset ℕ)) := by
    unfold roots
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [ZMod.val_natCast, ZMod.val_zero]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [rootCount_prime n m p hp, ← hcard, heq]

theorem localFactor_eq (n m p : ℕ) (hp : p.Prime) :
    localFactor n m p = ThinReservoir.threeLocal p n m := by
  unfold localFactor
  rw [density_apply, count_mod p n m hp]
  let r : ℝ := ↑(insert (n % p) (insert (m % p) ({0} : Finset ℕ))).card
  change (1 - r / p) / (1 - (p : ℝ)⁻¹)^3 = (p : ℝ)^2 * ((p : ℝ) - r) / ((p : ℝ)-1)^3
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hd : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
  rw [hd]
  field_simp

theorem twoFactor_nonneg (n p : ℕ) (hp : p.Prime) : 0 ≤ ThinReservoir.twoLocal p n := by
  have h : (insert (n % p) ({0} : Finset ℕ)).card ≤ p :=
    (Finset.card_insert_le _ _).trans (by simpa using hp.two_le)
  unfold ThinReservoir.twoLocal
  have hrat : (0 : ℝ) ≤ (p : ℝ) - ↑(insert (n % p) ({0} : Finset ℕ)).card :=
    sub_nonneg.mpr (by exact_mod_cast h)
  change 0 ≤ (p : ℝ) * ((p : ℝ) - ↑(insert (n % p) ({0} : Finset ℕ)).card) / ((p : ℝ)-1)^2
  exact div_nonneg (mul_nonneg (by positivity) hrat) (sq_nonneg _)

theorem factor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (n m y : ℕ), 0 < n → n < m → Even n → Even m →
      (m-n : ℕ) ≤ X → 2 ≤ Real.log X →
      (∏ p ∈ screen y, localFactor n m p) ≤
        C * Real.log (Real.log X) * ThinReservoir.targetSingular n * ThinReservoir.targetSingular m := by
  obtain ⟨C, hC, hcollision⟩ := ThinReservoir.collision_product_truncation_uniform
  refine ⟨8*C, by positivity, ?_⟩
  intro X n m y hn hnm hnEven hmEven hdiff hX
  let P := screen y
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hf := ThinReservoir.truncated_singular_three_le_without_three P hp hnEven hmEven hnm.le
  have hnProd := ThinReservoir.truncated_singular_two_le P hp hnEven hn
  have hmProd := ThinReservoir.truncated_singular_two_le P hp hmEven (hn.trans hnm)
  have hCProd := hcollision X (m-n) P hp (by omega) hdiff hX
  have hpM : 0 ≤ ∏ p ∈ P, ThinReservoir.twoLocal p m :=
    Finset.prod_nonneg fun p hpP => twoFactor_nonneg m p (hp p hpP)
  have hSn : 0 ≤ ThinReservoir.targetSingular n :=
    zero_le_one.trans (ThinReservoir.targetSingular_one_le n)
  have hSm : 0 ≤ ThinReservoir.targetSingular m :=
    zero_le_one.trans (ThinReservoir.targetSingular_one_le m)
  have hcollision0 : 0 ≤ ∏ p ∈ P.filter (fun p => 3 < p ∧ p ∣ m - n),
      (1 + 1 / ((p : ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    have h : (3 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    have hp2 : 0 < (p : ℝ) - 2 := by linarith
    positivity
  calc
    _ = ∏ p ∈ P, ThinReservoir.threeLocal p n m :=
      Finset.prod_congr rfl (fun p hpP => localFactor_eq n m p (hp p hpP))
    _ ≤ _ := hf
    _ ≤ (2 * (2 * ThinReservoir.targetSingular n) * (2 * ThinReservoir.targetSingular m)) *
        (C * Real.log (Real.log X)) := by
      apply mul_le_mul _ hCProd hcollision0 (by positivity)
      apply mul_le_mul _ hmProd hpM (by positivity)
      exact mul_le_mul_of_nonneg_left hnProd (by norm_num)
    _ = _ := by ring

theorem scale_parameters :
    ∀ᶠ j : ℕ in atTop,
      let N := (2 : ℕ)^j
      let Y := (2 : ℕ)^(9*j/10)
      let z := (2 : ℕ)^(j/200)
      2 ≤ z ∧ z+1 ≤ Y ∧ 1 ≤ Real.log (Real.log N) ∧
      Real.log N / 400 ≤ Real.log ((z : ℝ)+1) ∧
      ((z^12 : ℕ) : ℝ)^4 ≤ (Y : ℝ)/(Real.log N)^3 := by
  have ht : Tendsto (fun j : ℕ => (((2 : ℕ)^j : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : 0 < (1/4 : ℝ))).bound
    (by norm_num : 0 < (1 : ℝ))
  filter_upwards [eventually_ge_atTop (400:ℕ), ht.eventually hsmall,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (Real.exp 1)] with j hj hsmall' hlog
  let N := (2 : ℕ)^j
  let Y := (2 : ℕ)^(9*j/10)
  let z := (2 : ℕ)^(j/200)
  let l := Real.log (N : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hl : 0 < l := by
    apply Real.log_pos
    have hN2 : 2 ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : 1 ≤ j)
    exact_mod_cast (show 1 < N by omega)
  have hloglog : 1 ≤ Real.log l := by
    have hh := Real.log_le_log (Real.exp_pos (1 : ℝ)) hlog
    rwa [Real.log_exp] at hh
  have hz2 : 2 ≤ z := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : 1 ≤ j/200)
  have hzY : z < Y := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (by omega)
  refine ⟨hz2, Nat.succ_le_of_lt hzY, hloglog, ?_, ?_⟩
  · have hlogz := Real.log_le_log (show (0 : ℝ) < z by exact_mod_cast hz)
      (show (z : ℝ) ≤ (z : ℝ) + 1 by linarith)
    have hj400 : (j : ℝ) ≤ 400 * (j/200 : ℕ) := by
      exact_mod_cast (show j ≤ 400 * (j/200) by omega)
    have hp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hj400 hp
    simp only [z, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlogz ⊢
    linarith
  · have hYsq : N ≤ Y^2 := by
      dsimp [N,Y]
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
    have hzPow : (z^12)^4 * (z^12)^4 ≤ Y := by
      dsimp [z,Y]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      norm_num
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
    have hsmallY : l^3 ≤ Real.sqrt (Y : ℝ) := by
      change ‖l ^ (3 : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1/4 : ℝ)‖ at hsmall'
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsmall'
      refine hsmall'.trans ?_
      have hNr : (N : ℝ) ≤ (Y : ℝ)^2 := by exact_mod_cast hYsq
      calc
        _ ≤ ((Y : ℝ)^2) ^ (1/4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hNr (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.sqrt_eq_rpow]
          norm_num
    have hzsmall : ((z^12 : ℕ) : ℝ)^4 ≤ Real.sqrt (Y : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast (by simpa only [pow_two] using hzPow)
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    calc
      _ ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
        mul_le_mul hzsmall hsmallY (by positivity) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)

theorem uniform_overlap :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      let N := (2 : ℕ)^j
      let Y := (2 : ℕ)^(9*j/10)
      ∀ n m : ℕ, 4*Y ≤ n → n < m → m ≤ N^2 → Even n → Even m →
      ((candidates n m (Y+1) Y).card : ℝ) ≤
        K * (Y : ℝ) * Real.log (Real.log N) / (Real.log N)^3 *
          ThinReservoir.targetSingular n * ThinReservoir.targetSingular m := by
  obtain ⟨C,hC,hfactor⟩ := factor_bound
  refine ⟨108 * (400:ℝ)^3 * C + 1, by positivity, ?_⟩
  filter_upwards [scale_parameters, eventually_ge_atTop (400:ℕ)] with j hj hlarge
  let N := (2 : ℕ)^j
  let Y := (2 : ℕ)^(9*j/10)
  let z := (2 : ℕ)^(j/200)
  let l := Real.log (N : ℝ)
  let e := Real.log l
  obtain ⟨hz2,hzY,he,hlogz,herr⟩ := hj
  dsimp only
  intro n m hn hnm hm hne hme
  let S := ThinReservoir.targetSingular n
  let T := ThinReservoir.targetSingular m
  have hS : 1 ≤ S := ThinReservoir.targetSingular_one_le n
  have hT : 1 ≤ T := ThinReservoir.targetSingular_one_le m
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hl : 1 ≤ l := by
    have hjR : (400 : ℝ) ≤ j := by exact_mod_cast hlarge
    have h2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh := mul_le_mul h2 (le_refl (j:ℝ)) (by positivity) (by linarith : 0 ≤ Real.log 2)
    dsimp [l,N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith only [hh,hjR]
  have hl0 : 0 < l := by linarith
  have heL : 1 ≤ e := he
  have hlsq : Real.log ((N : ℝ)^2) = 2*l := by rw [Real.log_pow]; norm_num [l]
  have hell : Real.log (Real.log ((N : ℝ)^2)) ≤ 2*e := by
    rw [hlsq, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hl0.ne']
    have h2 := Real.log_two_lt_d9
    linarith
  have hdiff : ((m-n : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    exact_mod_cast (Nat.sub_le m n).trans hm
  have hposn : 0 < n := by omega
  have hF := hfactor ((N:ℝ)^2) n m z hposn hnm hne hme hdiff (by rw [hlsq]; linarith)
  have hsF : (∏ p ∈ screen z, localFactor n m p) ≤ 2*C*e*S*T := by
    refine hF.trans ?_
    have hb := mul_le_mul_of_nonneg_left hell hC.le
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ S)) (by linarith : 0 ≤ T)
    convert hh using 1
    ring
  have hscreen := candidates_screen_bound n m (Y+1) Y z hz2 (by omega)
    (by omega) (by omega)
  have hlogz0 : 0 < Real.log ((z : ℝ)+1) := by
    have hpos : 0 < l/400 := by positivity
    exact hpos.trans_le hlogz
  have hD : (l/400)^3 ≤ (Real.log ((z : ℝ)+1))^3 :=
    pow_le_pow_left₀ (by positivity) hlogz 3
  have hmain : 54*(Y:ℝ)*(∏ p ∈ screen z, localFactor n m p) /
      (Real.log ((z:ℝ)+1))^3 ≤ (108*(400:ℝ)^3*C)*(Y:ℝ)*e*S*T/l^3 := by
    calc
      _ ≤ 54*(Y:ℝ)*(2*C*e*S*T) / (Real.log ((z:ℝ)+1))^3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsF (by positivity)) (by positivity)
      _ ≤ 54*(Y:ℝ)*(2*C*e*S*T) / (l/400)^3 :=
        div_le_div_of_nonneg_left
          (by
            have h1 : 0 ≤ S := by linarith
            have h2 : 0 ≤ T := by linarith
            have h3 : 0 ≤ e := by linarith
            positivity) (by positivity) hD
      _ = _ := by ring
  have hprod : 1 ≤ e*S*T := by
    have h1 : 1 ≤ e*S := by simpa only [one_mul, mul_one] using
      (mul_le_mul heL hS (by norm_num : (0:ℝ)≤1) (by linarith : 0≤e))
    simpa only [one_mul, mul_one] using
      (mul_le_mul h1 hT (by norm_num : (0:ℝ)≤1) (by positivity : 0 ≤ e*S))
  have hsmall : ((z^12 : ℕ) : ℝ)^4 ≤ (Y:ℝ)*e*S*T/l^3 := by
    refine herr.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa only [mul_one, mul_assoc] using
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg Y : (0:ℝ)≤Y)
  exact hscreen.trans ((add_le_add hmain hsmall).trans_eq (by ring))

theorem neighbors_inter_eq (Y n m : ℕ) (hY : 0 < Y) :
    ThinReservoirConvolution.neighbors Y (Y-1) n ∩
      ThinReservoirConvolution.neighbors Y (Y-1) m =
        candidates n m (Y+1) Y := by
  ext p
  simp only [mem_inter, ThinReservoirConvolution.neighbors, ThinReservoirConvolution.primePool,
    candidates, mem_filter, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨⟨⟨hpI,hp⟩,hn⟩,⟨_,hm⟩⟩
    exact ⟨⟨by omega,by omega⟩,hp,hn,hm⟩
  · rintro ⟨hpI,hp,hn,hm⟩
    have hb : Y < p ∧ p ≤ Y+(Y-1)+1 := ⟨by omega,by omega⟩
    exact ⟨⟨⟨hb,hp⟩,hn⟩,⟨⟨hb,hp⟩,hm⟩⟩

theorem uniform_neighbors_overlap :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      let N := (2 : ℕ)^j
      let Y := (2 : ℕ)^(9*j/10)
      ∀ n m : ℕ, 4*Y ≤ n → 4*Y ≤ m → n ≤ N^2 → m ≤ N^2 → n ≠ m →
        Even n → Even m →
        ((ThinReservoirConvolution.neighbors Y (Y-1) n ∩
          ThinReservoirConvolution.neighbors Y (Y-1) m).card : ℝ) ≤
          K * (Y : ℝ) * Real.log (Real.log N) / (Real.log N)^3 *
            ThinReservoir.targetSingular n * ThinReservoir.targetSingular m := by
  obtain ⟨K,hK,h⟩ := uniform_overlap
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with j hj
  let Y := (2 : ℕ)^(9*j/10)
  have hY : 0 < Y := by dsimp [Y]; positivity
  dsimp only
  intro n m hn hm hnN hmN hne hnEven hmEven
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · rw [neighbors_inter_eq Y n m hY]
    exact hj n m hn hnm hmN hnEven hmEven
  · rw [Finset.inter_comm, neighbors_inter_eq Y m n hY]
    have hf := hj m n hm hmn hnN hmEven hnEven
    exact hf.trans_eq (by ring)

end

end ThinReservoirOverlap

end

section

open Filter Finset
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux
open GoldbachBeaumontParameters

namespace ThinReservoirPool

noncomputable def logMass (Y : ℕ) : ℝ :=
  ∑ p ∈ ThinReservoirConvolution.primePool Y (Y-1), Real.log (p:ℝ)

private theorem S_zero (Y : ℕ) : BulkCircle.S Y (Y-1) 0 = (logMass Y:ℂ) := by
  let D := Y-1
  let N := Y+D+1
  let P := ThinReservoirConvolution.primePool Y D
  rw [BulkCircle.as_mask N Y D le_rfl]
  simp only [mul_zero, GoldbachMajorArc.phase, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, logMass, Complex.ofReal_sum]
  have hs : (range (N+1)).filter (fun p => p ∈ P) = P := by
    ext p
    simp only [mem_filter, mem_range]
    have hh (hp : p ∈ P) : p < N+1 :=
      Nat.lt_succ_of_le ((mem_Ioc.mp (mem_filter.mp hp).1).2)
    exact ⟨fun h => h.2, fun h => ⟨hh h, h⟩⟩
  change (∑ p ∈ range (N+1), (BulkCircle.ww Y D p:ℂ)) = ∑ p ∈ P, (Real.log (p:ℝ):ℂ)
  rw [←hs, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : p ∈ P
  · obtain ⟨hI, hprime⟩ := mem_filter.mp h
    have hband : Y<p ∧ p≤Y+D+1 := mem_Ioc.mp hI
    simp [BulkCircle.ww, GoldbachMajorArc.primeWeight, hband, hprime, h]
  · by_cases hband : Y<p ∧ p≤Y+D+1
    · have hprime : ¬p.Prime := fun hprime => h (mem_filter.mpr ⟨mem_Ioc.mpr hband,hprime⟩)
      simp [BulkCircle.ww, GoldbachMajorArc.primeWeight, hband, hprime, h]
    · simp [BulkCircle.ww, hband, h]

private theorem U_zero (Y : ℕ) (hY : 0 < Y) : BulkCircle.U Y (Y-1) 0 = (Y:ℂ) := by
  rw [BulkCircle.shifted_kernel]
  have hlen : (Y-1)+1=Y := by omega
  simp [GoldbachMajorArc.phase, GoldbachMajorArc.kernel, hlen]

private theorem unitMean_zero : GoldbachMajorArc.unitMean 1 0 = 1 := by
  simp [GoldbachMajorArc.unitMean, GoldbachMajorArc.phase, Finset.range_one]

theorem eventual_log_mass :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)/2 ≤ logMass Y ∧ logMass Y ≤ 2*(Y:ℝ) := by
  obtain ⟨C,hC,T,hband⟩ := ThinReservoirBandErrors.uniform_errors 1 1
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (2:ℕ),
    hlogt.eventually_ge_atTop (2*C)] with Y hT hY hlog
  have hYpos : 0 < Y := by omega
  have hYr : 0 < (Y:ℝ) := by exact_mod_cast hYpos
  have hYr1 : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hq : 1 ≤ majCutM 1 Y :=
    one_le_pow₀ (Nat.succ_le_of_lt (logScale_pos Y))
  have hpow : (Y:ℝ)^(3/4:ℝ) ≤ (Y:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hYr1 (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have he := (hband Y hT Y le_rfl hpow 1 0 le_rfl hq 0 (by
    simp only [abs_zero, GoldbachMajorArc.blockWidth]; positivity)).1
  have he' : |logMass Y-(Y:ℝ)| ≤ C*(Y:ℝ)/Real.log (Y:ℝ) := by
    simpa only [Nat.cast_zero, Nat.cast_one, zero_div, add_zero, S_zero, U_zero Y hYpos,
      unitMean_zero, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, pow_one] using he
  change 2*C ≤ Real.log (Y:ℝ) at hlog
  have hL : 0 < Real.log (Y:ℝ) := by linarith
  have hbudget : C*(Y:ℝ)/Real.log (Y:ℝ) ≤ (Y:ℝ)/2 := by
    apply (div_le_iff₀ hL).2
    nlinarith [mul_le_mul_of_nonneg_right hlog hYr.le]
  have ha := abs_le.mp (he'.trans hbudget)
  constructor <;> linarith

private theorem scale_tendsto : Tendsto (fun j : ℕ => (2:ℕ)^(9*j/10)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (10*B)] with j hj
  exact B.lt_two_pow_self.le.trans (pow_le_pow_right₀ (by decide) (by omega))

theorem eventual_card :
    ∀ᶠ j : ℕ in atTop,
      let N := (2:ℕ)^j
      let Y := (2:ℕ)^(9*j/10)
      let P := ThinReservoirConvolution.primePool Y (Y-1)
      (Y:ℝ)/(4*Real.log (N:ℝ)) ≤ (P.card:ℝ) ∧
      (P.card:ℝ) ≤ 4*(Y:ℝ)/Real.log (N:ℝ) := by
  filter_upwards [eventually_ge_atTop (20:ℕ), scale_tendsto.eventually eventual_log_mass] with
    j hj hmass
  let N := (2:ℕ)^j
  let Y := (2:ℕ)^(9*j/10)
  let P := ThinReservoirConvolution.primePool Y (Y-1)
  let L := Real.log (N:ℝ)
  change (Y:ℝ)/(4*L) ≤ (P.card:ℝ) ∧ (P.card:ℝ) ≤ 4*(Y:ℝ)/L
  change (Y:ℝ)/2 ≤ logMass Y ∧ logMass Y ≤ 2*(Y:ℝ) at hmass
  have hyN : Y ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  have hy0 : 0 < Y := pow_pos (by decide) _
  have hyR : 0 < (Y:ℝ) := by exact_mod_cast hy0
  have hLlog : L = (j:ℝ)*Real.log 2 := by simp [L,N,Real.log_pow]
  have hYlog : Real.log (Y:ℝ) = (↑(9*j/10:ℕ):ℝ)*Real.log 2 := by simp [Y,Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjR : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1≤j by omega)
  have hL0 : 0 < L := by
    rw [hLlog]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hjR) hlog2
  have hlo : L/2 ≤ Real.log (Y:ℝ) := by
    have hj' : (j:ℝ) ≤ 2*(↑(9*j/10:ℕ):ℝ) := by
      exact_mod_cast (show j ≤ 2*(9*j/10) by omega)
    rw [hLlog,hYlog]
    linarith [mul_le_mul_of_nonneg_right hj' hlog2.le]
  have hlogY : Real.log (Y:ℝ) ≤ L :=
    Real.log_le_log hyR (by exact_mod_cast hyN)
  have hlog2L : Real.log 2 ≤ L := by
    rw [hLlog]
    nlinarith [mul_le_mul_of_nonneg_right hjR hlog2.le]
  have hhi : Real.log (2*(Y:ℝ)) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hyR.ne']
    linarith
  have hbound (p : ℕ) (hp : p ∈ P) : L/2 ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ 2*L := by
    have hI := mem_Ioc.mp (mem_filter.mp hp).1
    have hlen : Y+(Y-1)+1=2*Y := by omega
    have hpreal : (Y:ℝ) ≤ (p:ℝ) := by exact_mod_cast hI.1.le
    have hppos : 0 < (p:ℝ) := hyR.trans_le hpreal
    have hupper : (p:ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast (hlen ▸ hI.2)
    exact ⟨hlo.trans (Real.log_le_log hyR hpreal),
      (Real.log_le_log hppos hupper).trans hhi⟩
  have hsumlo : (P.card:ℝ)*(L/2) ≤ logMass Y := by
    change _ ≤ ∑ p ∈ P, _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp => (hbound p hp).1)
  have hsumhi : logMass Y ≤ (P.card:ℝ)*(2*L) := by
    change (∑ p ∈ P, _) ≤ _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp => (hbound p hp).2)
  constructor
  · apply (div_le_iff₀ (by positivity : 0<4*L)).2
    linarith [hmass.1, hsumhi]
  · apply (le_div_iff₀ hL0).2
    linarith [hmass.2, hsumlo]

end ThinReservoirPool

end

section

open Filter
open scoped Topology

namespace ThinReservoir

/-- Fixed powers of the logarithm are eventually dominated by the candidate scale
and by the minimum allowed window length. -/
theorem eventually_stage_growth {a D K : ℝ} (ha : 0 < a) (hD : 0 < D) (hK : 0 < K) :
    ∀ᶠ N : ℝ in atTop, let L := Real.log N
      1 ≤ L ∧ 1 ≤ Real.log L ∧
      4 * (K * L * Real.log L + 1) ^ 2 ≤ D * N^a / L ∧
      2 * (L / Real.log L) ≤ Real.sqrt N / L ^ 2 := by
  have hD' : 0 < D / (4 * (K + 1)^2) := by positivity
  have h5 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) ha).bound hD'
  have h3 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : 0 < (1/2 : ℝ))).bound
    (by norm_num : 0 < (1/2 : ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    h5, h3] with N hN hLbig h5N h3N
  let L := Real.log N
  let ell := Real.log L
  have hN0 : 0 < N := by linarith
  have hL : 1 ≤ L := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL0 : 0 < L := by linarith
  have hell : 1 ≤ ell := by
    have h := Real.log_le_log (Real.exp_pos (1:ℝ)) hLbig
    simpa [ell, L] using h
  have hell0 : 0 < ell := by linarith
  have hellL : ell ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
  have h5N' : L ^ (5 : ℕ) ≤ (D / (4 * (K + 1)^2)) * N^a := by
    change ‖L ^ (5 : ℝ)‖ ≤ _ at h5N
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5N
    exact h5N
  have h3N' : L ^ (3 : ℕ) ≤ (1/2 : ℝ) * Real.sqrt N := by
    change ‖L ^ (3 : ℝ)‖ ≤ _ at h3N
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3N
    rwa [Real.sqrt_eq_rpow]
  have h5num : 4 * (K + 1)^2 * L^5 ≤ D * N^a := by
    have hdiv : L ^ 5 ≤ D * N ^ a / (4 * (K + 1)^2) := by
      simpa only [div_mul_eq_mul_div] using h5N'
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 4 * (K + 1)^2)).mp hdiv
  have hsample : K * L * ell + 1 ≤ (K + 1) * L^2 := calc
    _ ≤ K * L * L + L^2 := add_le_add (mul_le_mul_of_nonneg_left hellL (by positivity))
      (one_le_pow₀ hL)
    _ = _ := by ring
  have hcoll : 4 * (K * L * ell + 1)^2 ≤ D * N^a / L := by
    apply (le_div_iff₀ hL0).2
    calc
      _ ≤ 4 * ((K + 1) * L^2)^2 * L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsample _) (by norm_num)) hL0.le
      _ = 4 * (K + 1)^2 * L^5 := by ring
      _ ≤ _ := h5num
  refine ⟨hL, hell, hcoll, ?_⟩
  have hdiv : L / ell ≤ L := (div_le_iff₀ hell0).2 (by nlinarith only [hL, hell])
  apply (le_div_iff₀ (by positivity : 0 < L^2)).2
  calc
    _ ≤ (2 * L) * L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity)
    _ = 2 * L^3 := by ring
    _ ≤ _ := by linarith only [h3N']

/-- A cutoff rounded up from `H/L²` provides the window size and final error
budgets required by the finite-stage selection theorem. -/
theorem stage_window_cutoff {L H : ℝ} (hL : 0 < L) (hH : 1 ≤ H / L ^ 2) :
    H ≤ L^2 * (⌈H / L^2⌉₊ : ℝ) ∧
      2 * (⌈H / L^2⌉₊ : ℝ) ≤ 4 * (H / L^2) := by
  constructor
  · have h := (div_le_iff₀ (by positivity : 0 < L^2)).mp (Nat.le_ceil (H / L^2))
    simpa only [mul_comm] using h
  · have h := Nat.ceil_lt_add_one (le_trans (by norm_num : (0:ℝ) ≤ 1) hH)
    linarith only [h, hH]

end ThinReservoir

end

section

open scoped BigOperators

namespace ThinReservoir

variable {α : Type*} [Fintype α] [DecidableEq α]

def hitCount {k : ℕ} (U : Finset α) (f : Fin k → α) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => f i ∈ U)).card

/-- Exact unnormalized exponential moment over all ordered samples. -/
theorem sample_exp_sum (k : ℕ) (U : Finset α) (rate : ℝ) :
    (∑ f : Fin k → α, Real.exp (-rate * (hitCount U f : ℝ))) =
      ((Fintype.card α : ℝ) - (1 - Real.exp (-rate)) * (U.card : ℝ)) ^ k := by
  classical
  let term (p : α) : ℝ := if p ∈ U then Real.exp (-rate) else 1
  have hhit (f : Fin k → α) :
      (∑ i : Fin k, if f i ∈ U then (1 : ℝ) else 0) = (hitCount U f : ℝ) := by
    have h : (∑ i : Fin k, if f i ∈ U then (1 : ℕ) else 0) = hitCount U f := by
      simp [hitCount]
    exact_mod_cast h
  have hprod (f : Fin k → α) :
      Real.exp (-rate * (hitCount U f : ℝ)) = ∏ i : Fin k, term (f i) := by
    rw [← hhit, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : f i ∈ U <;> simp [term, h]
  have hterm : (∑ p : α, term p) =
      (Fintype.card α : ℝ) - (1 - Real.exp (-rate)) * (U.card : ℝ) := by
    have h (p : α) : term p = 1 - if p ∈ U then 1 - Real.exp (-rate) else 0 := by
      by_cases hp : p ∈ U <;> simp [term, hp]
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite]
    simp [mul_comm]
    ring
  calc
    _ = ∑ f : Fin k → α, ∏ i : Fin k, term (f i) := Finset.sum_congr rfl fun f _ => hprod f
    _ = (∑ p : α, term p) ^ k := by
      simpa using (Finset.sum_pow' (Finset.univ : Finset α) term k).symm
    _ = _ := by rw [hterm]

/-- Exponential lower-tail bound, with the sample space counted rather than normalized. -/
theorem sample_lower_tail [Nonempty α] (k : ℕ) (U : Finset α) (limit : ℝ) {rate : ℝ}
    (hrate : 0 ≤ rate) :
    (((Finset.univ : Finset (Fin k → α)).filter
      (fun f => (hitCount U f : ℝ) ≤ limit)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ k *
        Real.exp (rate * limit -
          (1 - Real.exp (-rate)) * (k : ℝ) * (U.card : ℝ) / (Fintype.card α : ℝ)) := by
  classical
  let bad : Finset (Fin k → α) := Finset.univ.filter (fun f => (hitCount U f : ℝ) ≤ limit)
  let L : ℝ := Fintype.card α
  let delta : ℝ := (1 - Real.exp (-rate)) * (U.card : ℝ) / L
  change (bad.card : ℝ) ≤ L ^ k *
    Real.exp (rate * limit - (1 - Real.exp (-rate)) * (k : ℝ) * (U.card : ℝ) / L)
  have hL : 0 < L := by
    change 0 < (Fintype.card α : ℝ)
    exact_mod_cast Fintype.card_pos (α := α)
  have hU : (U.card : ℝ) ≤ L := by
    change (U.card : ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast Finset.card_le_univ U
  have htail : (bad.card : ℝ) * Real.exp (-rate * limit) ≤
      ∑ f : Fin k → α, Real.exp (-rate * (hitCount U f : ℝ)) := calc
    _ = ∑ _f ∈ bad, Real.exp (-rate * limit) := by simp
    _ ≤ ∑ f ∈ bad, Real.exp (-rate * (hitCount U f : ℝ)) := by
      apply Finset.sum_le_sum
      intro f hf
      have hle := (Finset.mem_filter.mp hf).2
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hrate))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Real.exp_nonneg _
  have hexp : 0 ≤ 1 - Real.exp (-rate) := by
    apply sub_nonneg.mpr
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (neg_nonpos.mpr hrate))
  have hbase : 0 ≤ 1 - delta := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hL).mpr
    have hle : 1 - Real.exp (-rate) ≤ 1 := by linarith [Real.exp_pos (-rate)]
    simpa only [one_mul] using
      (mul_le_mul hle hU (show 0 ≤ (U.card : ℝ) by positivity) (by norm_num : (0 : ℝ) ≤ 1))
  have hbound : (1 - delta) ^ k ≤ Real.exp (-((k : ℝ) * delta)) := calc
    _ ≤ (Real.exp (-delta)) ^ k :=
      pow_le_pow_left₀ hbase (by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-delta)) k
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hrewrite : L - (1 - Real.exp (-rate)) * (U.card : ℝ) = L * (1 - delta) := by
    dsimp [delta]
    field_simp [ne_of_gt hL]
  have hmarkov : (bad.card : ℝ) * Real.exp (-rate * limit) ≤
      L ^ k * Real.exp (-((k : ℝ) * delta)) := calc
    _ ≤ _ := htail
    _ = (L - (1 - Real.exp (-rate)) * (U.card : ℝ)) ^ k := sample_exp_sum k U rate
    _ = L ^ k * (1 - delta) ^ k := by rw [hrewrite, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (pow_nonneg hL.le k)
  calc
    (bad.card : ℝ) = (bad.card : ℝ) * Real.exp (-rate * limit) * Real.exp (rate * limit) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ (L ^ k * Real.exp (-((k : ℝ) * delta))) * Real.exp (rate * limit) :=
      mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [delta]
      ring

/-- Pairs of coincident sample positions form a small portion of the sample space. -/
theorem sample_collision_bound (k : ℕ) :
    ((Finset.univ : Finset (Fin k → α)).filter (fun f => ¬ Function.Injective f)).card ≤
      k ^ 2 * Fintype.card α ^ (k - 1) := by
  classical
  let equalAt (p : Fin k × Fin k) : Finset (Fin k → α) :=
    if p.1 = p.2 then ∅ else Finset.univ.filter (fun f => f p.1 = f p.2)
  have count_pair (p : Fin k × Fin k) : (equalAt p).card ≤ Fintype.card α ^ (k - 1) := by
    by_cases hij : p.1 = p.2
    · simp [equalAt, hij]
    · simp only [equalAt, ite_eq_right hij]
      let Restrict : {f : Fin k → α // f p.1 = f p.2} → {t : Fin k // t ≠ p.2} → α :=
        fun f t => f.val t.val
      have hinj : Function.Injective Restrict := by
        intro f g h
        apply Subtype.ext
        funext t
        by_cases ht : t = p.2
        · subst t
          exact f.property.symm.trans ((congrFun h ⟨p.1, hij⟩).trans g.property)
        · exact congrFun h ⟨t, ht⟩
      have hcoords : Fintype.card {t : Fin k // t ≠ p.2} = k - 1 := by
        rw [Fintype.card_subtype_compl (fun t : Fin k => t = p.2), Fintype.card_subtype_eq]
        simp
      calc
        _ = Fintype.card {f : Fin k → α // f p.1 = f p.2} :=
          (Fintype.card_subtype (fun f : Fin k → α => f p.1 = f p.2)).symm
        _ ≤ Fintype.card ({t : Fin k // t ≠ p.2} → α) :=
          Fintype.card_le_of_injective Restrict hinj
        _ = _ := by rw [Fintype.card_fun, hcoords]
  have hsub : ((Finset.univ : Finset (Fin k → α)).filter (fun f => ¬ Function.Injective f)) ⊆
      (Finset.univ : Finset (Fin k × Fin k)).biUnion equalAt := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hf'
    push Not at hf'
    obtain ⟨i, j, heq, hne⟩ := hf'
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp [equalAt, hne, heq]⟩
  calc
    _ ≤ ((Finset.univ : Finset (Fin k × Fin k)).biUnion equalAt).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin k × Fin k, (equalAt p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin k × Fin k, Fintype.card α ^ (k - 1) :=
      Finset.sum_le_sum (fun p _ => count_pair p)
    _ = _ := by simp [pow_two]

end ThinReservoir

end

section

open scoped BigOperators

namespace ThinReservoir

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Count the mass of a weighted family by its incidence on the union of the family. -/
theorem weighted_union_square (I : Finset ι) (neighbors : ι → Finset α) (weight : ι → ℝ)
    (hweight : ∀ i ∈ I, 0 ≤ weight i ∧ weight i ≤ 1)
    {overlap : ℝ} (hoverlap_nonneg : 0 ≤ overlap)
    (hoverlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ) ≤ overlap) :
    let mass := ∑ i ∈ I, weight i * ((neighbors i).card : ℝ)
    mass ^ 2 ≤ ((I.biUnion neighbors).card : ℝ) * (mass + (I.card : ℝ)^2 * overlap) := by
  classical
  let U := I.biUnion neighbors
  let A (i : ι) (v : α) : ℝ := if v ∈ neighbors i then weight i else 0
  let mass := ∑ i ∈ I, weight i * ((neighbors i).card : ℝ)
  change mass ^ 2 ≤ (U.card : ℝ) * (mass + (I.card : ℝ)^2 * overlap)
  have sub (i : ι) (hi : i ∈ I) : neighbors i ⊆ U :=
    fun v hv => Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
  have sum_row (i : ι) (hi : i ∈ I) : ∑ v ∈ U, A i v = weight i * (neighbors i).card := by
    calc
      ∑ v ∈ U, A i v = ∑ v ∈ neighbors i, A i v := by
        symm
        apply Finset.sum_subset (sub i hi)
        intro v _ hv
        simp [A, hv]
      _ = weight i * (neighbors i).card := by
        simp [A, mul_comm]
  have sum_pair (i : ι) (hi : i ∈ I) (j : ι) :
      ∑ v ∈ U, A i v * A j v = weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ) := by
    calc
      ∑ v ∈ U, A i v * A j v = ∑ v ∈ neighbors i ∩ neighbors j, A i v * A j v := by
        symm
        apply Finset.sum_subset (fun v hv => sub i hi (Finset.mem_inter.mp hv).1)
        intro v _ hv
        simp only [Finset.mem_inter, not_and_or] at hv
        rcases hv with hv | hv <;> simp [A, hv]
      _ = ∑ _v ∈ neighbors i ∩ neighbors j, weight i * weight j := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [A, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2]
      _ = weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ) := by
        simp [mul_comm]
  have mass_eq : ∑ v ∈ U, ∑ i ∈ I, A i v = mass := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl sum_row
  have energy_eq : ∑ v ∈ U, (∑ i ∈ I, A i v)^2 =
      ∑ i ∈ I, ∑ j ∈ I, weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ) := by
    calc
      ∑ v ∈ U, (∑ i ∈ I, A i v)^2 = ∑ v ∈ U, ∑ i ∈ I, ∑ j ∈ I, A i v * A j v := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i ∈ I, ∑ v ∈ U, ∑ j ∈ I, A i v * A j v := Finset.sum_comm
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ v ∈ U, A i v * A j v := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_congr rfl (fun j _ => sum_pair i hi j)
  have energy_le : (∑ i ∈ I, ∑ j ∈ I,
      weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ)) ≤
      mass + (I.card : ℝ)^2 * overlap := by
    calc
      _ ≤ ∑ i ∈ I, (weight i * ((neighbors i).card : ℝ) + (I.card : ℝ) * overlap) := by
        apply Finset.sum_le_sum
        intro i hi
        let f (j : ι) := weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ)
        change (∑ j ∈ I, f j) ≤ _
        rw [← Finset.sum_erase_add _ _ hi]
        have diag : f i ≤ weight i * ((neighbors i).card : ℝ) := by
          simp only [f, Finset.inter_self]
          have hw : weight i * weight i ≤ weight i := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hweight i hi).2 (hweight i hi).1
          exact mul_le_mul_of_nonneg_right hw (by positivity)
        have off : (∑ j ∈ I.erase i, f j) ≤ (I.card : ℝ) * overlap := calc
          _ ≤ ∑ _j ∈ I.erase i, overlap := Finset.sum_le_sum fun j hj =>
            hoverlap i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
          _ = ((I.erase i).card : ℝ) * overlap := by simp
          _ ≤ (I.card : ℝ) * overlap := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_erase_le) hoverlap_nonneg
        linarith only [diag, off]
      _ = mass + (I.card : ℝ)^2 * overlap := by
        rw [Finset.sum_add_distrib]
        simp [mass, pow_two, mul_assoc]
  have hcs : (∑ v ∈ U, ∑ i ∈ I, A i v)^2 ≤
      (U.card : ℝ) * ∑ v ∈ U, (∑ i ∈ I, A i v)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun v => ∑ i ∈ I, A i v)
  rw [mass_eq, energy_eq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left energy_le (by positivity))

/-- If the weighted degree is at least `degree` and the total overlap per row
is at most `ratio * degree`, the union has at least the indicated size. -/
theorem weighted_union_card_lower (I : Finset ι) (neighbors : ι → Finset α) (weight : ι → ℝ)
    (hweight : ∀ i ∈ I, 0 ≤ weight i ∧ weight i ≤ 1)
    {degree overlap ratio : ℝ} (hdegree_pos : 0 < degree)
    (hdegree : ∀ i ∈ I, degree ≤ weight i * ((neighbors i).card : ℝ))
    (hoverlap_nonneg : 0 ≤ overlap) (hratio : 0 ≤ ratio)
    (hoverlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      weight i * weight j * ((neighbors i ∩ neighbors j).card : ℝ) ≤ overlap)
    (hrow_overlap : (I.card : ℝ) * overlap ≤ ratio * degree) :
    (I.card : ℝ) * degree ≤ (1 + ratio) * ((I.biUnion neighbors).card : ℝ) := by
  classical
  by_cases hI : I.Nonempty
  · let mass := ∑ i ∈ I, weight i * ((neighbors i).card : ℝ)
    have hmass : (I.card : ℝ) * degree ≤ mass := by
      simpa [mass] using (Finset.sum_le_sum hdegree)
    have hmass_pos : 0 < mass := lt_of_lt_of_le
      (mul_pos (by exact_mod_cast hI.card_pos) hdegree_pos) hmass
    have htail : (I.card : ℝ)^2 * overlap ≤ ratio * mass := calc
      _ = (I.card : ℝ) * ((I.card : ℝ) * overlap) := by ring
      _ ≤ (I.card : ℝ) * (ratio * degree) :=
        mul_le_mul_of_nonneg_left hrow_overlap (by positivity)
      _ = ratio * ((I.card : ℝ) * degree) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hratio
    have h := weighted_union_square I neighbors weight hweight hoverlap_nonneg hoverlap
    change mass ^ 2 ≤ ((I.biUnion neighbors).card : ℝ) * (mass + (I.card : ℝ)^2 * overlap) at h
    have hmul : mass * mass ≤ (1 + ratio) * ((I.biUnion neighbors).card : ℝ) * mass := calc
      _ = mass ^ 2 := by ring
      _ ≤ _ := h
      _ ≤ ((I.biUnion neighbors).card : ℝ) * (mass + ratio * mass) :=
        mul_le_mul_of_nonneg_left (add_le_add_right htail mass) (by positivity)
      _ = _ := by ring
    exact hmass.trans (le_of_mul_le_mul_right hmul hmass_pos)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

/-- Normalize each degree and each overlap by the positive singular factors. -/
theorem singular_union_card_lower (I : Finset ι) (neighbors : ι → Finset α) (singular : ι → ℝ)
    (hsingular : ∀ i ∈ I, 1 ≤ singular i)
    {degree overlap ratio : ℝ} (hdegree_pos : 0 < degree)
    (hdegree : ∀ i ∈ I, degree * singular i ≤ ((neighbors i).card : ℝ))
    (hoverlap_nonneg : 0 ≤ overlap) (hratio : 0 ≤ ratio)
    (hoverlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ((neighbors i ∩ neighbors j).card : ℝ) ≤ overlap * singular i * singular j)
    (hrow_overlap : (I.card : ℝ) * overlap ≤ ratio * degree) :
    (I.card : ℝ) * degree ≤ (1 + ratio) * ((I.biUnion neighbors).card : ℝ) := by
  refine weighted_union_card_lower I neighbors (fun i => (singular i)⁻¹) ?_ hdegree_pos
    ?_ hoverlap_nonneg hratio ?_ hrow_overlap
  · intro i hi
    have hs := hsingular i hi
    constructor
    · exact inv_nonneg.mpr (by linarith)
    · exact inv_le_one_of_one_le₀ hs
  · intro i hi
    have hs : 0 < singular i := by linarith [hsingular i hi]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hs).2 (hdegree i hi)
  · intro i hi j hj hij
    have hs : 0 < singular i := by linarith [hsingular i hi]
    have ht : 0 < singular j := by linarith [hsingular j hj]
    rw [← mul_inv, inv_mul_eq_div]
    exact (div_le_iff₀ (mul_pos hs ht)).2 (by simpa [mul_assoc] using hoverlap i hi j hj hij)

end ThinReservoir

end

section

open scoped BigOperators

namespace ThinReservoirGoodTuples

variable {α : Type*} [DecidableEq α]

private def consEmbedding (a : α) : List α ↪ List α where
  toFun := List.cons a
  inj' := fun _ _ h => (List.cons.inj h).2

/-- The ordered tuples obtained by repeatedly keeping the partners compatible with the new head. -/
def goodTuples (rel : α → α → Prop) [DecidableRel rel] : ℕ → Finset α → Finset (List α)
  | 0, _ => {[]}
  | r + 1, T => T.biUnion fun a =>
      (goodTuples rel r (T.filter (rel a))).map (consEmbedding a)

theorem mem_goodTuples (rel : α → α → Prop) [DecidableRel rel]
    (r : ℕ) (T : Finset α) (l : List α) :
    l ∈ goodTuples rel r T ↔ l.length = r ∧ (∀ a ∈ l, a ∈ T) ∧ l.Pairwise rel := by
  induction r generalizing T l with
  | zero =>
      cases l <;> simp [goodTuples]
  | succ r ih =>
      constructor
      · intro hl
        obtain ⟨a, ha, hla⟩ := Finset.mem_biUnion.mp hl
        obtain ⟨m, hm, heq⟩ := Finset.mem_map.mp hla
        have hm' := (ih (T.filter (rel a)) m).mp hm
        change a :: m = l at heq
        subst l
        refine ⟨by simp [hm'.1], ?_, List.pairwise_cons.mpr ⟨?_, hm'.2.2⟩⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact (Finset.mem_filter.mp (hm'.2.1 b hb)).1
        · intro b hb
          exact (Finset.mem_filter.mp (hm'.2.1 b hb)).2
      · rintro ⟨hl, hT, hp⟩
        cases l with
        | nil => simp at hl
        | cons a m =>
            obtain ⟨ham, hm⟩ := List.pairwise_cons.mp hp
            refine Finset.mem_biUnion.mpr ⟨a, hT a (by simp), Finset.mem_map.mpr ⟨m, ?_, rfl⟩⟩
            refine (ih (T.filter (rel a)) m).mpr ⟨by simpa using hl, ?_, hm⟩
            intro b hb
            exact Finset.mem_filter.mpr ⟨hT b (List.mem_cons_of_mem a hb), ham b hb⟩

private theorem card_goodTuples_succ (rel : α → α → Prop) [DecidableRel rel]
    (r : ℕ) (T : Finset α) :
    (goodTuples rel (r + 1) T).card = ∑ a ∈ T, (goodTuples rel r (T.filter (rel a))).card := by
  rw [goodTuples, Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr ?_
    intro l hla hlb
    obtain ⟨la, _, hea⟩ := Finset.mem_map.mp hla
    obtain ⟨lb, _, heb⟩ := Finset.mem_map.mp hlb
    apply hab
    exact List.cons.inj (hea.trans heb.symm) |>.1

/-- The supply of compatible tuples is at least `k ^ r` if one can afford to delete
at most `d` partners at each of the `r` stages and still leave `k` choices. -/
theorem pow_le_card_goodTuples (rel : α → α → Prop) [DecidableRel rel]
    (S : Finset α) (d : ℕ) (hd : ∀ a ∈ S, (S.filter fun b => ¬ rel a b).card ≤ d)
    (r k : ℕ) (hk : k + r * d ≤ S.card) :
    k ^ r ≤ (goodTuples rel r S).card := by
  suffices h : ∀ (r : ℕ) (T : Finset α), T ⊆ S → k + r * d ≤ T.card →
      k ^ r ≤ (goodTuples rel r T).card from h r S (Finset.Subset.rfl) hk
  intro r
  induction r with
  | zero => simp [goodTuples]
  | succ r ih =>
      intro T hTS hT
      have hnext (a : α) (ha : a ∈ T) : k ^ r ≤ (goodTuples rel r (T.filter (rel a))).card := by
        have hd' : (T.filter fun b => ¬ rel a b).card ≤ d :=
          (Finset.card_le_card fun _ hb =>
            Finset.mem_filter.mpr ⟨hTS (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩).trans
            (hd a (hTS ha))
        have hsplit := Finset.card_filter_add_card_filter_not (s := T) (rel a)
        rw [Nat.succ_mul] at hT
        exact ih _ ((Finset.filter_subset _ _).trans hTS) (by omega)
      calc
        k ^ (r + 1) = k * k ^ r := by rw [pow_succ, Nat.mul_comm]
        _ ≤ T.card * k ^ r := Nat.mul_le_mul_right _ (by omega)
        _ = ∑ _a ∈ T, k ^ r := (Finset.sum_const_nat (fun _ _ => rfl)).symm
        _ ≤ (goodTuples rel (r + 1) T).card := by
          rw [card_goodTuples_succ]
          exact Finset.sum_le_sum hnext

/-- Pairwise compatibility can only decrease the number of ordered lists of fixed length. -/
theorem card_goodTuples_le_pow (rel : α → α → Prop) [DecidableRel rel]
    (r : ℕ) (T : Finset α) : (goodTuples rel r T).card ≤ T.card ^ r := by
  induction r generalizing T with
  | zero => simp [goodTuples]
  | succ r ih =>
      rw [card_goodTuples_succ, pow_succ, Nat.mul_comm]
      calc
        _ ≤ ∑ _a ∈ T, T.card ^ r := by
          apply Finset.sum_le_sum
          intro a _
          exact (ih _).trans (Nat.pow_le_pow_left (Finset.card_filter_le _ _) r)
        _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

end ThinReservoirGoodTuples

end

section

open scoped BigOperators

namespace ThinReservoirWindowCount

open ThinReservoirGoodTuples

variable {α σ τ : Type*} [DecidableEq α]

private theorem sum_card_filter_swap (S : Finset σ) (T : Finset τ)
    (hit : σ → τ → Prop) [DecidableRel hit] :
    (∑ s ∈ S, ((T.filter (hit s)).card : ℝ)) =
      ∑ t ∈ T, ((S.filter fun s => hit s t).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Nat.cast_ite, Nat.cast_zero,
    Finset.sum_filter]
  exact Finset.sum_comm

/-- Double counting bounds the proportion of failing samples from the count of
bad tuples in each failing sample and the count of bad samples for each tuple. -/
theorem window_failure_proportion_le (rel : α → α → Prop) [DecidableRel rel]
    (Ω F : Finset σ) (hF : F ⊆ Ω) (W : Finset α) (bad : σ → Finset α)
    (hbad : ∀ s ∈ F, bad s ⊆ W) (r k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 ≤ δ)
    (hfail : ∀ s ∈ F, k ^ r ≤ (goodTuples rel r (bad s)).card)
    (htail : ∀ t ∈ goodTuples rel r W,
      ((Ω.filter fun s => t ∈ goodTuples rel r (bad s)).card : ℝ) ≤ δ * Ω.card) :
    (F.card : ℝ) / Ω.card ≤ δ * ((W.card : ℝ) / k) ^ r := by
  classical
  let T := goodTuples rel r W
  let hit (s : σ) (t : List α) : Prop := t ∈ goodTuples rel r (bad s)
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hΩ : Ω.Nonempty
  · have hΩR : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
    have hrow (s : σ) (hs : s ∈ F) : T.filter (hit s) = goodTuples rel r (bad s) := by
      ext t
      rw [Finset.mem_filter]
      refine ⟨And.right, ?_⟩
      intro ht
      refine ⟨?_, ht⟩
      obtain ⟨hlen, hmem, hpair⟩ := (mem_goodTuples rel r (bad s) t).mp ht
      exact (mem_goodTuples rel r W t).mpr ⟨hlen, fun a ha => hbad s hs (hmem a ha), hpair⟩
    have hcount : (F.card : ℝ) * (k : ℝ)^r ≤ (W.card : ℝ)^r * (δ * Ω.card) := by
      calc
        (F.card : ℝ) * (k : ℝ)^r = ∑ _s ∈ F, (k : ℝ)^r := by simp
        _ ≤ ∑ s ∈ F, ((T.filter (hit s)).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [hrow s hs]
          exact_mod_cast hfail s hs
        _ = ∑ t ∈ T, ((F.filter fun s => hit s t).card : ℝ) := sum_card_filter_swap F T hit
        _ ≤ ∑ _t ∈ T, δ * Ω.card := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hsub : F.filter (fun s => hit s t) ⊆ Ω.filter (fun s => hit s t) := by
            intro s hs
            obtain ⟨hsF, hst⟩ := Finset.mem_filter.mp hs
            exact Finset.mem_filter.mpr ⟨hF hsF, hst⟩
          have hc : ((F.filter fun s => hit s t).card : ℝ) ≤
              ((Ω.filter fun s => hit s t).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact hc.trans (htail t ht)
        _ = (T.card : ℝ) * (δ * Ω.card) := by simp
        _ ≤ (W.card : ℝ)^r * (δ * Ω.card) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ (Nat.cast_nonneg _))
          exact_mod_cast card_goodTuples_le_pow rel r W
    rw [div_pow]
    apply (div_le_iff₀ hΩR).2
    rw [show δ * ((W.card : ℝ)^r / (k : ℝ)^r) * (Ω.card : ℝ) =
      ((W.card : ℝ)^r * (δ * Ω.card)) / (k : ℝ)^r by ring]
    exact (le_div_iff₀ (pow_pos hkR _)).2 hcount
  · rw [Finset.not_nonempty_iff_eq_empty.mp hΩ]
    simp only [Finset.card_empty, Nat.cast_zero, div_zero]
    exact mul_nonneg hδ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hkR.le) _)

/-- A sample fails when its bad set contains at least `2*k` targets.  The
compatibility budget guarantees `k^r` ordered bad tuples in that sample. -/
theorem window_large_bad_proportion_le (rel : α → α → Prop) [DecidableRel rel]
    (Ω : Finset σ) (W : Finset α) (bad : σ → Finset α)
    (hbad : ∀ s ∈ Ω, bad s ⊆ W) (r k d : ℕ) (hk : 0 < k) (hd : r * d ≤ k)
    (hcompat : ∀ a ∈ W, (W.filter fun b => ¬ rel a b).card ≤ d)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (htail : ∀ t ∈ goodTuples rel r W,
      ((Ω.filter fun s => t ∈ goodTuples rel r (bad s)).card : ℝ) ≤ δ * Ω.card) :
    (((Ω.filter fun s => 2 * k ≤ (bad s).card).card : ℝ) / Ω.card) ≤
      δ * ((W.card : ℝ) / k) ^ r := by
  classical
  refine window_failure_proportion_le rel Ω _ (Finset.filter_subset _ _) W bad
    (fun s hs => hbad s (Finset.mem_filter.mp hs).1) r k hk δ hδ ?_ htail
  intro s hs
  have hsΩ := (Finset.mem_filter.mp hs).1
  have hsW := hbad s hsΩ
  refine pow_le_card_goodTuples rel (bad s) d ?_ r k (by have hh := (Finset.mem_filter.mp hs).2; omega)
  intro a ha
  apply le_trans (Finset.card_le_card ?_) (hcompat a (hsW ha))
  intro b hb
  obtain ⟨hb', hrel⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hsW hb', hrel⟩

end ThinReservoirWindowCount

end

section

open scoped BigOperators

namespace ThinReservoir

open ThinReservoirGoodTuples ThinReservoirWindowCount

variable {P ι ω : Type*} [DecidableEq P]

private theorem hitCount_biUnion_le (I : Finset ι) (neighbors : ι → Finset P)
    {samples : ℕ} (f : Fin samples → P) :
    hitCount (I.biUnion neighbors) f ≤ ∑ x ∈ I, hitCount (neighbors x) f := by
  classical
  let hit (x : ι) := Finset.univ.filter (fun j : Fin samples => f j ∈ neighbors x)
  have heq : Finset.univ.filter (fun j : Fin samples => f j ∈ I.biUnion neighbors) =
      I.biUnion hit := by
    ext j
    simp [hit]
  simp only [hitCount, heq]
  exact Finset.card_biUnion_le

variable [Fintype P] [DecidableEq ι]

/-- A finite sample simultaneously meets each window's allowed failure count
if the total budget for collisions and failing windows is strictly below one. -/
theorem stage_exists_sample [Nonempty P] (windows : Finset ω) (W : ω → Finset ι)
    (neighbors : ι → Finset P) (singular : ι → ℝ) (samples r : ℕ) (cutoff : ω → ℕ)
    (hcutoff : ∀ w ∈ windows, 0 < cutoff w) (hr : ∀ w ∈ windows, r ≤ cutoff w)
    {degree overlap ratio target rate δ : ℝ} (hdegree_pos : 0 < degree)
    (hoverlap_nonneg : 0 ≤ overlap) (hratio : 0 ≤ ratio) (hrate : 0 ≤ rate)
    (hδ : 0 ≤ δ) (hrow : (r : ℝ) * overlap ≤ ratio * degree)
    (hsingular : ∀ w ∈ windows, ∀ x ∈ W w, 1 ≤ singular x)
    (hdegree : ∀ w ∈ windows, ∀ x ∈ W w,
      degree * singular x ≤ ((neighbors x).card : ℝ))
    (hoverlap : ∀ w ∈ windows, ∀ x ∈ W w, ∀ y ∈ W w, x ≠ y →
      ((neighbors x ∩ neighbors y).card : ℝ) ≤ overlap * singular x * singular y)
    (htail : Real.exp (rate * ((r : ℝ) * target) -
      ((1 - Real.exp (-rate)) * (samples : ℝ) / (Fintype.card P : ℝ)) *
        ((r : ℝ) * degree / (1 + ratio))) ≤ δ)
    (hbudget : ((samples ^ 2 * Fintype.card P ^ (samples - 1) : ℕ) : ℝ) /
        (Fintype.card P : ℝ) ^ samples +
      ∑ w ∈ windows, δ * (((W w).card : ℝ) / cutoff w) ^ r < 1) :
    ∃ f : Fin samples → P, Function.Injective f ∧ ∀ w ∈ windows,
      ((W w).filter fun x => (hitCount (neighbors x) f : ℝ) ≤ target).card < 2 * cutoff w := by
  classical
  let Ω : Finset (Fin samples → P) := Finset.univ
  let bad (w : ω) (f : Fin samples → P) :=
    (W w).filter fun x => (hitCount (neighbors x) f : ℝ) ≤ target
  let fails (w : ω) := Ω.filter (fun f => 2 * cutoff w ≤ (bad w f).card)
  let collision := Ω.filter (fun f => ¬ Function.Injective f)
  let invalid := collision ∪ windows.biUnion fails
  let rel (x y : ι) := x ≠ y
  let damping : ℝ := (1 - Real.exp (-rate)) * (samples : ℝ) / (Fintype.card P : ℝ)
  have hdamping : 0 ≤ damping := by
    have he : Real.exp (-rate) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -rate ≤ 0 by linarith)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hΩ : (Ω.card : ℝ) = (Fintype.card P : ℝ) ^ samples := by
    simp [Ω]
  have hΩpos : 0 < (Ω.card : ℝ) := by
    rw [hΩ]
    exact pow_pos (by exact_mod_cast Fintype.card_pos (α := P)) _
  have htuple (w : ω) (hw : w ∈ windows) (l : List ι) (hl : l ∈ goodTuples rel r (W w)) :
      ((Ω.filter fun f => l ∈ goodTuples rel r (bad w f)).card : ℝ) ≤ δ * Ω.card := by
    let I := l.toFinset
    let U := I.biUnion neighbors
    obtain ⟨hlen, hmem, hpair⟩ := (mem_goodTuples rel r (W w) l).mp hl
    have hIcard : I.card = r := (List.toFinset_card_of_nodup hpair).trans hlen
    have hIW (x : ι) (hx : x ∈ I) : x ∈ W w := hmem x (List.mem_toFinset.mp hx)
    have hU : (r : ℝ) * degree / (1 + ratio) ≤ (U.card : ℝ) := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + ratio)).2
      have h := singular_union_card_lower I neighbors singular
        (fun x hx => hsingular w hw x (hIW x hx)) hdegree_pos
        (fun x hx => hdegree w hw x (hIW x hx)) hoverlap_nonneg hratio
        (fun x hx y hy hne => hoverlap w hw x (hIW x hx) y (hIW y hy) hne)
        (by simpa only [hIcard] using hrow)
      simpa [hIcard, U, mul_comm] using h
    have hsub : Ω.filter (fun f => l ∈ goodTuples rel r (bad w f)) ⊆
        Ω.filter (fun f => (hitCount U f : ℝ) ≤ (r : ℝ) * target) := by
      intro f hf
      obtain ⟨hfΩ, hfl⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hfΩ, ?_⟩
      have hbad := ((mem_goodTuples rel r (bad w f) l).mp hfl).2.1
      calc
        (hitCount U f : ℝ) ≤ ∑ x ∈ I, (hitCount (neighbors x) f : ℝ) := by
          exact_mod_cast hitCount_biUnion_le I neighbors f
        _ ≤ ∑ _x ∈ I, target := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact (Finset.mem_filter.mp (hbad x (List.mem_toFinset.mp hx))).2
        _ = (r : ℝ) * target := by simp [hIcard]
    have hprob : Real.exp (rate * ((r : ℝ) * target) - damping * (U.card : ℝ)) ≤ δ :=
      (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hU hdamping) _)).trans htail
    calc
      ((Ω.filter fun f => l ∈ goodTuples rel r (bad w f)).card : ℝ) ≤
          ((Ω.filter fun f => (hitCount U f : ℝ) ≤ (r : ℝ) * target).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Ω.card : ℝ) * Real.exp (rate * ((r : ℝ) * target) - damping * (U.card : ℝ)) := by
        rw [hΩ]
        simpa only [Ω, damping, div_mul_eq_mul_div] using
          (sample_lower_tail samples U ((r : ℝ) * target) hrate)
      _ ≤ δ * Ω.card := by
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left hprob hΩpos.le
  have hwindow (w : ω) (hw : w ∈ windows) :
      ((fails w).card : ℝ) / Ω.card ≤ δ * (((W w).card : ℝ) / cutoff w)^r := by
    refine window_large_bad_proportion_le rel Ω (W w) (bad w)
      (fun _ _ => Finset.filter_subset _ _) r (cutoff w) 1 (hcutoff w hw)
      (by simpa using hr w hw) ?_ δ hδ
      (htuple w hw)
    intro x _
    calc
      ((W w).filter fun b => ¬ rel x b).card ≤ ({x} : Finset ι).card := by
        apply Finset.card_le_card
        intro b hb
        exact Finset.mem_singleton.mpr (not_not.mp (Finset.mem_filter.mp hb).2).symm
      _ = 1 := Finset.card_singleton _
  have hcollision : (collision.card : ℝ) / Ω.card ≤
      ((samples ^ 2 * Fintype.card P ^ (samples - 1) : ℕ) : ℝ) / (Fintype.card P : ℝ) ^ samples := by
    rw [← hΩ]
    apply div_le_div_of_nonneg_right _ hΩpos.le
    exact_mod_cast sample_collision_bound (α := P) samples
  have hunion : (invalid.card : ℝ) ≤ (collision.card : ℝ) + ∑ w ∈ windows, ((fails w).card : ℝ) := by
    exact_mod_cast (Finset.card_union_le collision (windows.biUnion fails)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le collision.card)
  have hinvalid : (invalid.card : ℝ) / Ω.card < 1 := calc
    _ ≤ ((collision.card : ℝ) + ∑ w ∈ windows, ((fails w).card : ℝ)) / Ω.card :=
      div_le_div_of_nonneg_right hunion hΩpos.le
    _ = (collision.card : ℝ) / Ω.card + ∑ w ∈ windows, ((fails w).card : ℝ) / Ω.card := by
      rw [add_div, Finset.sum_div]
    _ < 1 := (add_le_add hcollision (Finset.sum_le_sum hwindow)).trans_lt hbudget
  have hlt : invalid.card < Ω.card := by
    have h := (div_lt_iff₀ hΩpos).mp hinvalid
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨f, hfΩ, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, ?_, ?_⟩
  · by_contra hninj
    exact hf (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfΩ, hninj⟩))
  · intro w hw
    apply lt_of_not_ge
    intro hfail
    exact hf (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w, hw, Finset.mem_filter.mpr ⟨hfΩ, hfail⟩⟩))

end ThinReservoir

end

section

open scoped BigOperators

namespace ThinReservoir

variable {P ι ω : Type*} [Fintype P] [Nonempty P] [DecidableEq P] [DecidableEq ι]

/-- Logarithmic parameters for one finite reservoir stage. `L` is the logarithm
of the reference scale and `Y` is the length of the candidate prime interval. -/
theorem stage_exists_logarithmic (windows : Finset ω) (W : ω → Finset ι)
    (neighbors : ι → Finset P) (singular : ι → ℝ) (cutoff : ω → ℕ)
    {L Y A B C K ratio : ℝ} (hY : 0 < Y) (hL : 1 ≤ L) (hell : 1 ≤ Real.log L)
    (hA : 0 < A) (hB : 0 ≤ B) (hK : 0 < K) (hratio : 0 ≤ ratio)
    (hOverRatio : 2 * B ≤ ratio * A) (hKS : 24 * C * (1 + ratio) ≤ A * K)
    (hpool : (Fintype.card P : ℝ) ≤ C * Y / L)
    (hcollision : 4 * (K * L * Real.log L + 1) ^ 2 ≤ (Fintype.card P : ℝ))
    (hwindowNumber : (windows.card : ℝ) ≤ Real.exp (3 * L))
    (hcut : ∀ w ∈ windows, 2 * (L / Real.log L) ≤ (cutoff w : ℝ))
    (hwindowSize : ∀ w ∈ windows, ((W w).card : ℝ) ≤ L ^ 2 * (cutoff w : ℝ))
    (hsingular : ∀ w ∈ windows, ∀ x ∈ W w, 1 ≤ singular x)
    (hdegree : ∀ w ∈ windows, ∀ x ∈ W w,
      A * Y / L ^ 2 * singular x ≤ ((neighbors x).card : ℝ))
    (hoverlap : ∀ w ∈ windows, ∀ x ∈ W w, ∀ y ∈ W w, x ≠ y →
      ((neighbors x ∩ neighbors y).card : ℝ) ≤
        (B * Y * Real.log L / L ^ 3) * singular x * singular y) :
    ∃ f : Fin ⌈K * L * Real.log L⌉₊ → P, Function.Injective f ∧ ∀ w ∈ windows,
      ((W w).filter fun x => (hitCount (neighbors x) f : ℝ) ≤ Real.log L).card < 2 * cutoff w := by
  classical
  let ell := Real.log L
  let cP : ℝ := Fintype.card P
  let samples := ⌈K * L * ell⌉₊
  let r := ⌈L / ell⌉₊
  let degree := A * Y / L ^ 2
  let overlap := B * Y * ell / L ^ 3
  let δ := Real.exp (-10 * (r : ℝ) * ell)
  have hL0 : 0 < L := by linarith
  have hell0 : 0 < ell := by linarith only [hell]
  have hratio0 : 0 < 1 + ratio := by linarith
  have hcP : 0 < cP := Nat.cast_pos.mpr (Fintype.card_pos (α := P))
  have hsamples : K * L * ell ≤ (samples : ℝ) := Nat.le_ceil _
  have hsample_up : (samples : ℝ) ≤ K * L * ell + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * L * ell)).le
  have hsample0 : 0 < (samples : ℝ) := lt_of_lt_of_le (by positivity) hsamples
  have hrlo : L / ell ≤ (r : ℝ) := Nat.le_ceil _
  have hrone : 1 ≤ L / ell := by
    apply (le_div_iff₀ hell0).2
    dsimp [ell]
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hrhi : (r : ℝ) ≤ 2 * (L / ell) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / ell)
    change (r : ℝ) < L / ell + 1 at h
    linarith
  have hrProd : L ≤ (r : ℝ) * ell := (div_le_iff₀ hell0).mp hrlo
  have hrow : (r : ℝ) * overlap ≤ ratio * degree := calc
    _ ≤ (2 * (L / ell)) * overlap := mul_le_mul_of_nonneg_right hrhi (by positivity)
    _ = (2 * B) * (Y / L ^ 2) := by dsimp [overlap]; field_simp
    _ ≤ (ratio * A) * (Y / L ^ 2) := mul_le_mul_of_nonneg_right hOverRatio (by positivity)
    _ = _ := by dsimp [degree]; ring
  have hcPup : cP * L ≤ C * Y := (le_div_iff₀ hL0).mp hpool
  have hsA : 24 * C * (1 + ratio) * L * ell ≤ A * (samples : ℝ) := calc
    _ ≤ (A * K) * L * ell :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hL0.le) hell0.le
    _ = A * (K * L * ell) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsamples hA.le
  have hmain_num : 24 * ell * (1 + ratio) * (cP * L ^ 2) ≤ A * (samples : ℝ) * Y := calc
    _ = (cP * L) * (24 * ell * (1 + ratio) * L) := by ring
    _ ≤ (C * Y) * (24 * ell * (1 + ratio) * L) :=
      mul_le_mul_of_nonneg_right hcPup (by positivity)
    _ = (24 * C * (1 + ratio) * L * ell) * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsA hY.le
  have hmain_quot : 24 * ell * (1 + ratio) ≤ A * (samples : ℝ) * Y / (cP * L ^ 2) :=
    (le_div_iff₀ (by positivity)).2 hmain_num
  have hexp_inv : Real.exp (-1 : ℝ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_half : (1/2 : ℝ) ≤ 1 - Real.exp (-1 : ℝ) := by linarith
  have hmain : 12 * ell ≤ ((1 - Real.exp (-1 : ℝ)) * (samples : ℝ) / cP) *
      (degree / (1 + ratio)) := calc
    _ = ((1/2 : ℝ) * (24 * ell * (1 + ratio))) / (1 + ratio) := by field_simp; ring
    _ ≤ (1 - Real.exp (-1 : ℝ)) * (A * (samples : ℝ) * Y / (cP * L ^ 2)) / (1 + ratio) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hexp_half hmain_quot (by positivity) (by linarith)) hratio0.le
    _ = _ := by dsimp [degree]; field_simp
  have htail : Real.exp (1 * ((r : ℝ) * ell) -
      ((1 - Real.exp (-1 : ℝ)) * (samples : ℝ) / cP) * ((r : ℝ) * degree / (1 + ratio))) ≤ δ := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg r : 0 ≤ (r : ℝ))
    have heq : ((1 - Real.exp (-1 : ℝ)) * (samples : ℝ) / cP) * ((r : ℝ) * degree / (1 + ratio)) =
        (r : ℝ) * (((1 - Real.exp (-1 : ℝ)) * (samples : ℝ) / cP) * (degree / (1 + ratio))) := by ring
    rw [heq]
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)) hell0.le]
  have hfail (w : ω) (hw : w ∈ windows) : δ * (((W w).card : ℝ) / cutoff w)^r ≤
      Real.exp (-8 * L) := by
    have hcutpos : 0 < (cutoff w : ℝ) := lt_of_lt_of_le (by positivity) (hcut w hw)
    have hdiv : ((W w).card : ℝ) / cutoff w ≤ L ^ 2 := (div_le_iff₀ hcutpos).2 (hwindowSize w hw)
    have hp : (L ^ 2) ^ r = Real.exp (2 * (r : ℝ) * ell) := by
      rw [← Real.exp_log hL0]
      simp only [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      _ ≤ δ * (L ^ 2)^r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hdiv _) (Real.exp_nonneg _)
      _ = Real.exp (-8 * (r : ℝ) * ell) := by
        rw [hp]
        dsimp [δ]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hrProd])
  have hsum : (∑ w ∈ windows, δ * (((W w).card : ℝ) / cutoff w)^r) ≤ 1/6 := calc
    _ ≤ ∑ _w ∈ windows, Real.exp (-8 * L) := Finset.sum_le_sum hfail
    _ = (windows.card : ℝ) * Real.exp (-8 * L) := by simp
    _ ≤ Real.exp (3 * L) * Real.exp (-8 * L) := mul_le_mul_of_nonneg_right hwindowNumber (Real.exp_nonneg _)
    _ = Real.exp (-5 * L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ 1/6 := by
      rw [show -5 * L = -(5 * L) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num : (0 : ℝ) < 6)
      linarith [Real.add_one_le_exp (5 * L)]
  have hsamples_nat : 0 < samples := Nat.cast_pos.mp hsample0
  have hcollision_budget : ((samples ^ 2 * Fintype.card P ^ (samples - 1) : ℕ) : ℝ) /
      cP ^ samples ≤ 1/4 := by
    push_cast
    change (samples : ℝ) ^ 2 * cP ^ (samples - 1) / cP ^ samples ≤ 1/4
    have hpow : cP ^ samples = cP ^ (samples - 1) * cP := by
      conv_lhs => rw [show samples = samples - 1 + 1 by omega, pow_succ]
    rw [hpow]
    apply (div_le_iff₀ (by positivity)).2
    have hcoll : 4 * (samples : ℝ)^2 ≤ cP := calc
      _ ≤ 4 * (K * L * ell + 1)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsample_up _) (by norm_num)
      _ ≤ _ := hcollision
    have h := mul_le_mul_of_nonneg_right hcoll (pow_nonneg hcP.le (samples - 1))
    linarith only [h]
  have hrcut (w : ω) (hw : w ∈ windows) : r ≤ cutoff w :=
    Nat.cast_le.mp (hrhi.trans (hcut w hw))
  have hcut_nat (w : ω) (hw : w ∈ windows) : 0 < cutoff w :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < 2 * (L / ell)) (hcut w hw))
  exact stage_exists_sample windows W neighbors singular samples r cutoff hcut_nat hrcut
    (by positivity : 0 < degree) (by positivity : 0 ≤ overlap) hratio (by norm_num : (0 : ℝ) ≤ 1)
    (Real.exp_nonneg _) hrow hsingular hdegree hoverlap htail (by linarith only [hsum, hcollision_budget])

end ThinReservoir

end

section

open Filter Finset
open scoped Topology BigOperators

namespace ThinReservoirStageAssembly

open ThinReservoir ThinReservoirBlockGeometry

def poolScale (j : ℕ) : ℕ := 2 ^ (9 * j / 10)

def poolPrimes (j : ℕ) : Finset ℕ := (Ioc (poolScale j) (2 * poolScale j)).filter Nat.Prime

def stageEvenTargets (w : ℕ × ℕ) : Finset ℕ := (Ioc w.1 (w.1 + w.2)).filter Even

def primeNeighbors (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter fun p => Nat.Prime (n - p)

def stageWitnesses (D : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun p => p ∈ D ∧ Nat.Prime (n - p)

noncomputable def stageExceptions (D : Finset ℕ) (c : ℝ) (X H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (X + H)).filter fun n =>
    Even n ∧ ((stageWitnesses D n).card : ℝ) < c * Real.log (Real.log (X : ℝ))

private def poolEmbedding (P : Finset ℕ) : P ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

private def neighbors (P : Finset ℕ) (n : ℕ) : Finset P :=
  Finset.univ.filter fun p => Nat.Prime (n - (p : ℕ))

private theorem map_neighbors (P : Finset ℕ) (n : ℕ) :
    (neighbors P n).map (poolEmbedding P) = primeNeighbors P n := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact mem_filter.mpr ⟨q.property, (mem_filter.mp hq).2⟩
  · intro hp
    obtain ⟨hpP, hpPrime⟩ := mem_filter.mp hp
    exact mem_map.mpr ⟨⟨p, hpP⟩, mem_filter.mpr ⟨mem_univ _, hpPrime⟩, rfl⟩

private theorem card_neighbors (P : Finset ℕ) (n : ℕ) :
    (neighbors P n).card = (primeNeighbors P n).card := by
  rw [← map_neighbors, card_map]

private theorem card_neighbors_inter (P : Finset ℕ) (n m : ℕ) :
    (neighbors P n ∩ neighbors P m).card = (primeNeighbors P n ∩ primeNeighbors P m).card := by
  rw [← map_neighbors P n, ← map_neighbors P m, ← map_inter, card_map]

private theorem stageWitnesses_eq_filter {D : Finset ℕ} (hDpos : ∀ p ∈ D, 0 < p) (n : ℕ) :
    stageWitnesses D n = primeNeighbors D n := by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr (mem_filter.mp hp).2
  · intro hp
    obtain ⟨hpD, hprime⟩ := mem_filter.mp hp
    have hlt : p < n := Nat.sub_pos_iff_lt.mp hprime.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hDpos p hpD, hlt.le⟩, hpD, hprime⟩

private theorem sample_card_witnesses {P : Finset ℕ} (hPpos : ∀ p ∈ P, 0 < p) {s : ℕ}
    (f : Fin s → P) (hf : Function.Injective f) (n : ℕ) :
    let D := Finset.univ.image fun t => (f t : ℕ)
    (stageWitnesses D n).card = hitCount (neighbors P n) f := by
  classical
  let g : Fin s → ℕ := fun t => (f t : ℕ)
  let D := Finset.univ.image g
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  have hD : D ⊆ P := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact (f i).property
  have heq : primeNeighbors D n = (Finset.univ.filter (fun t => f t ∈ neighbors P n)).image g := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpD, hpPrime⟩ := mem_filter.mp hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hpD
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hpPrime⟩⟩, rfl⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      obtain ⟨hiU, hiN⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i, hiU, rfl⟩, (mem_filter.mp hiN).2⟩
  change (stageWitnesses D n).card = _
  rw [stageWitnesses_eq_filter (fun p hp => hPpos p (hD hp)), heq, card_image_of_injective _ hg]
  rfl

private theorem eventually_half_sqrt_cut :
    ∀ᶠ N : ℝ in atTop, let L := Real.log N
      1 ≤ L → 1 ≤ Real.log L → 2 * (L / Real.log L) ≤ (Real.sqrt N / 2) / L ^ 2 := by
  have hg := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : 0 < (1/2 : ℝ))).bound
    (by norm_num : 0 < (1/4 : ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ), hg] with N hN h
  dsimp only
  let L := Real.log N
  intro hL hell
  have hN0 : 0 ≤ N := by linarith
  have hL0 : 0 < L := by linarith
  have hell0 : 0 < Real.log L := by linarith
  have hlogcubed : L ^ (3 : ℕ) ≤ (1/4 : ℝ) * Real.sqrt N := by
    change ‖L ^ (3 : ℝ)‖ ≤ _ at h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0 _),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rwa [Real.sqrt_eq_rpow]
  have hdiv : L / Real.log L ≤ L := (div_le_iff₀ hell0).2 (by nlinarith only [hL, hell])
  apply (le_div_iff₀ (by positivity : 0 < L ^ 2)).2
  calc
    _ ≤ (2 * L) * L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity)
    _ = 2 * L^3 := by ring
    _ ≤ _ := by linarith only [hlogcubed]

private theorem card_bad_block_le {w : ℕ × ℕ} {W : Finset ℕ}
    (bad : ℕ → Prop) [DecidablePred bad] :
    (((stageEvenTargets w).filter bad).card : ℝ) ≤
      (((stageEvenTargets w \ W).card : ℕ) : ℝ) + ((W.filter bad).card : ℝ) := by
  classical
  have hsub : (stageEvenTargets w).filter bad ⊆ (stageEvenTargets w \ W) ∪ W.filter bad := by
    intro x hx
    obtain ⟨hxw, hxb⟩ := mem_filter.mp hx
    by_cases hxW : x ∈ W
    · exact mem_union_right _ (mem_filter.mpr ⟨hxW, hxb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxw, hxW⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- The analytic degree, exceptional-row, and shared-degree estimates imply
a single finite prime reservoir for all windows based in the stage. -/
theorem eventually_stage_assembly {A B C D E : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hD : 0 < D) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      ∀ (W : (ℕ × ℕ) → Finset ℕ) (S : ℕ → ℝ),
      let N := (2 : ℕ) ^ j
      let Y := poolScale j
      let P := poolPrimes j
      let L := Real.log (N : ℝ)
      D * (Y : ℝ) / L ≤ (P.card : ℝ) → (P.card : ℝ) ≤ C * (Y : ℝ) / L →
      (∀ w ∈ stageWindows j, W w ⊆ stageEvenTargets w) →
      (∀ w ∈ stageWindows j, (((stageEvenTargets w \ W w).card : ℕ) : ℝ) ≤ E * (w.2 : ℝ) / L^2) →
      (∀ w ∈ stageWindows j, ∀ n ∈ W w, 1 ≤ S n) →
      (∀ w ∈ stageWindows j, ∀ n ∈ W w,
        A * (Y : ℝ) / L^2 * S n ≤ ((primeNeighbors P n).card : ℝ)) →
      (∀ w ∈ stageWindows j, ∀ n ∈ W w, ∀ m ∈ W w, n ≠ m →
        ((primeNeighbors P n ∩ primeNeighbors P m).card : ℝ) ≤
          (B * (Y : ℝ) * Real.log L / L^3) * S n * S m) →
      ∃ T : Finset ℕ, T ⊆ P ∧ (T.card : ℝ) ≤ K * (j : ℝ) * Real.log (j : ℝ) ∧
        ∀ X H : ℕ, N ≤ X → X < 2 ^ (j + j / 8) → X ≤ H^2 → H ≤ X →
          ((stageExceptions T (1/2) X H).card : ℝ) ≤ 8 * (E + 4) * (H : ℝ) / (Real.log (X : ℝ))^2 := by
  classical
  let ratio : ℝ := 2 * B / A
  let K₀ : ℝ := 24 * C * (1 + ratio) / A + 1
  have hratio : 0 ≤ ratio := by positivity
  have hK₀ : 0 < K₀ := by positivity
  have hOverRatio : 2 * B ≤ ratio * A := by dsimp [ratio]; field_simp; rfl
  have hK₀eq : A * K₀ = 24 * C * (1 + ratio) + A := calc
    _ = A * (24 * C * (1 + ratio) / A) + A := by dsimp [K₀]; ring
    _ = _ := by rw [mul_div_cancel₀ _ hA.ne']
  have hKS : 24 * C * (1 + ratio) ≤ A * K₀ := by rw [hK₀eq]; linarith
  refine ⟨K₀ + 1, by positivity, ?_⟩
  have hNlim : Tendsto (fun j : ℕ => ((2 : ℕ)^j : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hg := hNlim.eventually (eventually_stage_growth (a := 1/2) (by norm_num) hD hK₀)
  have hhg := hNlim.eventually eventually_half_sqrt_cut
  filter_upwards [eventually_ge_atTop (20:ℕ), hg, hhg] with j hj hjGrowth hjHalf
  intro W S
  dsimp only
  intro Plo Phi hW hFew hSing hDeg hOverlap
  let N : ℕ := 2 ^ j
  let Y := poolScale j
  let P := poolPrimes j
  let L := Real.log (N : ℝ)
  change D * (Y : ℝ) / L ≤ (P.card : ℝ) at Plo
  change (P.card : ℝ) ≤ C * (Y : ℝ) / L at Phi
  simp only [← Nat.cast_pow] at hjGrowth hjHalf
  change 1 ≤ L ∧ 1 ≤ Real.log L ∧
    4 * (K₀ * L * Real.log L + 1)^2 ≤ D * (N : ℝ) ^ (1/2 : ℝ) / L ∧ _ at hjGrowth
  change 1 ≤ L → 1 ≤ Real.log L → 2 * (L / Real.log L) ≤ (Real.sqrt (N : ℝ) / 2) / L^2 at hjHalf
  obtain ⟨hL, hell, hGrowth, _⟩ := hjGrowth
  have hL0 : 0 < L := by linarith
  have hell0 : 0 < Real.log L := by linarith
  have hcutSmall := hjHalf hL hell
  have hY0 : 0 < (Y : ℝ) := by dsimp [Y, poolScale]; positivity
  have hP0 : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) Plo
  have : Nonempty (P : Type) := nonempty_coe_sort.mpr
    (card_pos.mp (by exact_mod_cast hP0))
  have hNpos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hN2 : (N : ℝ) ^ (1/2 : ℝ) ≤ (Y : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_left hY0.le).2
    obtain ⟨hPow, hPow'⟩ := stage_pool_power_bounds hj
    have hNQ : N ≤ 2 ^ (j + j / 8) := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
    have hNY : N ≤ Y ^ 2 := hNQ.trans hPow'.le
    exact_mod_cast hNY
  have hCollision : 4 * (K₀ * L * Real.log L + 1)^2 ≤ (Fintype.card P : ℝ) := by
    simpa only [Fintype.card_coe] using hGrowth.trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hD.le) hL0.le).trans Plo)
  have hCount : ((stageWindows j).card : ℝ) ≤ Real.exp (3 * L) := by
    have h := card_stageWindows_le hj
    have heq : (N : ℝ)^3 = Real.exp (3 * L) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      rw [show Real.exp L = N from Real.exp_log hNpos]
    rw [← heq]
    exact_mod_cast h
  let cutoff (w : ℕ × ℕ) : ℕ := ⌈(w.2 : ℝ) / L^2⌉₊
  have hratioL : 1 ≤ L / Real.log L := by
    apply (le_div_iff₀ hell0).2
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hcut0 (w : ℕ × ℕ) (hw : w ∈ stageWindows j) : 2 * (L / Real.log L) ≤ (w.2 : ℝ) / L^2 :=
    hcutSmall.trans (div_le_div_of_nonneg_right (stage_window_geometry hj hw).2.2.2 (sq_nonneg L))
  have hcut (w : ℕ × ℕ) (hw : w ∈ stageWindows j) : 2 * (L / Real.log L) ≤ (cutoff w : ℝ) :=
    (hcut0 w hw).trans (Nat.le_ceil _)
  have hcutBounds (w : ℕ × ℕ) (hw : w ∈ stageWindows j) :
      (w.2 : ℝ) ≤ L^2 * (cutoff w : ℝ) ∧ 2 * (cutoff w : ℝ) ≤ 4 * ((w.2 : ℝ) / L^2) := by
    refine stage_window_cutoff hL0 ?_
    linarith only [hcut0 w hw, hratioL]
  have hWSize (w : ℕ × ℕ) (hw : w ∈ stageWindows j) : ((W w).card : ℝ) ≤ L^2 * (cutoff w : ℝ) := by
    apply le_trans _ (hcutBounds w hw).1
    have h : (W w).card ≤ (Ioc w.1 (w.1 + w.2)).card :=
      card_le_card ((hW w hw).trans (filter_subset _ _))
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  obtain ⟨f, hf, hSample⟩ := stage_exists_logarithmic (stageWindows j) W (neighbors P) S cutoff
    hY0 hL hell hA hB hK₀ hratio hOverRatio hKS
    (by simpa only [Fintype.card_coe] using Phi) hCollision hCount hcut hWSize hSing
    (fun w hw n hn => by rw [card_neighbors]; exact hDeg w hw n hn)
    (fun w hw n hn m hm hne => by rw [card_neighbors_inter]; exact hOverlap w hw n hn m hm hne)
  let g : Fin ⌈K₀ * L * Real.log L⌉₊ → ℕ := fun i => (f i : ℕ)
  let T := Finset.univ.image g
  have hgInjective : Function.Injective g := Subtype.val_injective.comp hf
  have hT : T ⊆ P := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact (f i).property
  have hPpos : ∀ p ∈ P, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hSampleCard (n : ℕ) : (stageWitnesses T n).card = hitCount (neighbors P n) f :=
    sample_card_witnesses hPpos f hf n
  have hTCard : T.card = ⌈K₀ * L * Real.log L⌉₊ := by
    rw [card_image_of_injective _ hgInjective]
    simp
  have hLogN : L = (j : ℝ) * Real.log 2 := by simp [L, N, Real.log_pow]
  have hLog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLj : L ≤ (j : ℝ) := by
    rw [hLogN]
    simpa using mul_le_mul_of_nonneg_left hLog2 (Nat.cast_nonneg j : 0 ≤ (j : ℝ))
  have hellj : Real.log L ≤ Real.log (j : ℝ) := Real.log_le_log hL0 hLj
  have hTick : 1 ≤ (j : ℝ) * Real.log (j : ℝ) := by
    have hj1 : 1 ≤ (j : ℝ) := hL.trans hLj
    have hl1 : 1 ≤ Real.log (j : ℝ) := hell.trans hellj
    exact one_le_mul_of_one_le_of_one_le hj1 hl1
  have hTSize : (T.card : ℝ) ≤ (K₀ + 1) * (j : ℝ) * Real.log (j : ℝ) := calc
    _ ≤ K₀ * L * Real.log L + 1 := by
      rw [hTCard]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀ * L * Real.log L)).le
    _ ≤ K₀ * (j : ℝ) * Real.log (j : ℝ) + (j : ℝ) * Real.log (j : ℝ) := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hLj hK₀.le) hellj hell0.le (by positivity)) hTick
    _ = _ := by ring
  refine ⟨T, hT, hTSize, ?_⟩
  intro X H hNX hXhi hHlo hHhi
  have hNXr : (N : ℝ) ≤ X := by exact_mod_cast hNX
  have hXpos : 0 < X := by exact_mod_cast (hNpos.trans_le hNXr)
  have hLlogX : L ≤ Real.log (X : ℝ) := Real.log_le_log hNpos hNXr
  have hLogXpos : 0 < Real.log (X : ℝ) := hL0.trans_le hLlogX
  have hXlogUpper : Real.log (X : ℝ) ≤ 2 * L := by
    have hxR : (X : ℝ) ≤ (2 : ℝ) ^ (j + j / 8) := by exact_mod_cast hXhi.le
    have h := Real.log_le_log (by positivity : 0 < (X : ℝ)) hxR
    rw [Real.log_pow] at h
    have hjR : ((j + j / 8 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : j + j / 8 ≤ 2 * j)
    rw [hLogN]
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hjR (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))])
  have hLogLogX : (1/2 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log L := by
    have h := Real.log_le_log hLogXpos hXlogUpper
    rw [Real.log_mul (by norm_num) hL0.ne'] at h
    linarith only [h, hLog2, hell]
  let low (n : ℕ) : Prop := ((stageWitnesses T n).card : ℝ) < (1/2 : ℝ) * Real.log (Real.log (X : ℝ))
  let bad (n : ℕ) : Prop := Even n ∧ low n
  have hBlockBound (i : ℕ) (hi : i < H / Nat.sqrt X + 1) :
      (((block X (Nat.sqrt X) i).filter bad).card : ℝ) ≤ (E + 4) * (Nat.sqrt X : ℝ) / L^2 := by
    let w : ℕ × ℕ := (X + i * Nat.sqrt X, Nat.sqrt X)
    have hwin : w ∈ stageWindows j := stage_block_mem_windows hNX hXhi hHhi hi
    have hSampleW : (((W w).filter fun n => (hitCount (neighbors P n) f : ℝ) ≤ Real.log L).card : ℝ) ≤
        4 * ((w.2 : ℝ) / L^2) := by
      have h : (((W w).filter fun n => (hitCount (neighbors P n) f : ℝ) ≤ Real.log L).card : ℝ) ≤
          2 * (cutoff w : ℝ) := by exact_mod_cast (hSample w hwin).le
      exact h.trans (hcutBounds w hwin).2
    have hLow : ((W w).filter low).card ≤
        ((W w).filter fun n => (hitCount (neighbors P n) f : ℝ) ≤ Real.log L).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnW, hnLow⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hnW, ?_⟩
      change ((stageWitnesses T n).card : ℝ) < _ at hnLow
      rw [← hSampleCard]
      exact hnLow.le.trans hLogLogX
    have hEq : (block X (Nat.sqrt X) i).filter bad = (stageEvenTargets w).filter low := by
      ext n
      simp [bad, block, stageEvenTargets, w, and_assoc]
    rw [hEq]
    calc
      _ ≤ (((stageEvenTargets w \ W w).card : ℕ) : ℝ) + (((W w).filter low).card : ℝ) :=
        card_bad_block_le low
      _ ≤ E * (w.2 : ℝ) / L^2 + 4 * ((w.2 : ℝ) / L^2) := by
        exact add_le_add (hFew w hwin) ((by exact_mod_cast hLow : (((W w).filter low).card : ℝ) ≤ _).trans hSampleW)
      _ = _ := by dsimp [w]; ring
  have hLong := sqrt_window_bad_card_le hXpos hHlo bad (by positivity : 0 ≤ E + 4) hBlockBound
  have hRatioDenom : (Real.log (X : ℝ))^2 ≤ 4 * L^2 := by
    nlinarith only [pow_le_pow_left₀ hLogXpos.le hXlogUpper 2]
  change (((Ioc X (X + H)).filter bad).card : ℝ) ≤ _
  refine hLong.trans ?_
  apply (div_le_div_iff₀ (by positivity : 0 < L^2) (by positivity : 0 < ((Real.log (X : ℝ))^2))).2
  have h := mul_le_mul_of_nonneg_left hRatioDenom (show 0 ≤ 2 * (E + 4) * (H : ℝ) by positivity)
  nlinarith only [h]

end ThinReservoirStageAssembly

end

section

open Filter MeasureTheory
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux
open GoldbachBeaumontParameters

namespace ThinReservoirMinor

noncomputable abbrev band (Y : ℕ) : ℝ → ℂ := BulkCircle.S Y (Y - 1)

def major (m Y : ℕ) : Set ℝ :=
  GoldbachBlockGeometry.arcs (majCutM m Y) (Y - 1)

noncomputable def minorEnergy (m Y : ℕ) : ℝ → ℝ :=
  (major m Y)ᶜ.indicator (fun t => ‖band Y t‖ ^ 2)

theorem major_measurable (m Y : ℕ) : MeasurableSet (major m Y) :=
  GoldbachEstermann.measurable_block_arcs _ _

theorem band_continuous (Y : ℕ) : Continuous (band Y) := by
  unfold band BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
  fun_prop

theorem minorEnergy_nonneg (m Y : ℕ) (x : ℝ) : 0 ≤ minorEnergy m Y x := by
  by_cases hx : x ∈ (major m Y)ᶜ <;> simp [minorEnergy, hx]

theorem minorEnergy_integrable (m Y : ℕ) (a b : ℝ) :
    IntervalIntegrable (minorEnergy m Y) volume a b := by
  have h := ((band_continuous Y).norm.pow 2).intervalIntegrable
    (μ := volume) a b
  exact ⟨h.1.indicator (major_measurable m Y).compl,
    h.2.indicator (major_measurable m Y).compl⟩

theorem grid (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Y : ℕ in atTop, ∀ j < Nat.sqrt Y,
      (∫ t in ((j : ℝ) / (Nat.sqrt Y : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt Y : ℝ)),
        minorEnergy m Y t) ≤ (3 * Y : ℝ) / (logScale Y : ℝ) ^ (3 * m) := by
  have high := high_cells m hm
    (all_box_cells m hm (typeII_cells m hm) (residual_cells m hm))
  have low := low_denominator_cellM m hm (prefix_errorM m hm) (pktRadM_bounds m)
  filter_upwards [high, low, geometryM m hm, eventually_ge_atTop (1 : ℕ)] with
    Y hhigh hlow hgeometry hY
  intro j hj
  obtain ⟨_, _, _, hcut, _, hR4, _⟩ := hgeometry
  have hRpos : 0 < appBoundM m Y := by omega
  have hHp : 0 < window Y := hRpos.trans_le (Nat.div_le_self _ _)
  have hHr : 0 < (window Y : ℝ) := by exact_mod_cast hHp
  have hD : 2 * majCutM m Y ≤ Y - 1 := by
    change 4 * majCutM m Y ≤ 3 * Y / 32 at hcut
    omega
  have hupper : Y + (Y - 1) + 1 ≤ scale Y := by
    unfold scale
    omega
  have hL : scale Y ≤ 10 * Y := by
    unfold scale
    omega
  let α : ℝ := (j : ℝ) / (window Y : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [α]; positivity, (div_le_one hHr).2 ?_⟩
    exact_mod_cast hj.le
  obtain ⟨q, a, hq, hqR, ha, hc, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant (appBoundM m Y) hRpos α hα
  by_cases hqsmall : q ≤ denCutM m Y
  · simpa only [minorEnergy, major, band, scale, window, Nat.cast_mul,
      Nat.cast_ofNat] using hlow Y (Y - 1) q a j hL hupper hD hq hqsmall ha hc happ
  · have he := hhigh Y (Y - 1) hupper α a q (Nat.lt_of_not_ge hqsmall) hqR hc happ
    have hmask := GoldbachBeaumontHigh.masked_cell_le (major m Y)ᶜ
      (major_measurable m Y).compl (band Y) (band_continuous Y)
      α (α + 1 / (window Y : ℝ)) (by linarith [one_div_pos.mpr hHr])
    have hend : α + 1 / (window Y : ℝ) = ((j : ℝ) + 1) / (window Y : ℝ) := by
      dsimp [α]
      ring
    have hresult := hmask.trans he
    rw [hend] at hresult
    simpa only [minorEnergy, α, scale, window, Nat.cast_mul, Nat.cast_ofNat] using hresult

private theorem grid_interval
    (f : ℝ → ℝ) (hfp : ∀ t, 0 ≤ f t)
    (hfi : ∀ a b, IntervalIntegrable f volume a b)
    (P : ℕ) (hP : 0 < P) (E : ℝ) (hE : 0 ≤ E)
    (hgrid : ∀ j < P, (∫ t in ((j : ℝ) / (P : ℝ))..(((j : ℝ) + 1) / (P : ℝ)),
      f t) ≤ E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : b - a ≤ 1 / (P : ℝ)) :
    (∫ t in a..b, f t) ≤ 2 * E := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    simp [hE]
  have hPr : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  let j : ℕ := ⌊a * (P : ℝ)⌋₊
  have hf0 : (j : ℝ) ≤ a * (P : ℝ) := Nat.floor_le (mul_nonneg ha hPr.le)
  have hf1 : a * (P : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjr : (j : ℝ) < (P : ℝ) := hf0.trans_lt (by
    simpa using mul_lt_mul_of_pos_right (hlt.trans_le hb) hPr)
  have hj : j < P := by exact_mod_cast hjr
  let left : ℝ := (j : ℝ) / (P : ℝ)
  let mid : ℝ := ((j : ℝ) + 1) / (P : ℝ)
  let right : ℝ := ((j : ℝ) + 2) / (P : ℝ)
  have hleft : left ≤ a := (div_le_iff₀ hPr).2 hf0
  have hmid : a < mid := (lt_div_iff₀ hPr).2 hf1
  have hright : b ≤ right := by
    have hrew : right = mid + 1 / (P : ℝ) := by dsimp [right, mid]; ring
    linarith
  have hmono {u v u' v' : ℝ} (hu : u' ≤ u) (huv : u ≤ v) (hv : v ≤ v') :
      (∫ t in u..v, f t) ≤ ∫ t in u'..v', f t :=
    intervalIntegral.integral_mono_interval hu huv hv
      (Filter.Eventually.of_forall hfp) (hfi u' v')
  by_cases hbm : b ≤ mid
  · exact (le_trans (hmono hleft hab hbm) (hgrid j hj)).trans (by linarith)
  · have hmb : mid < b := lt_of_not_ge hbm
    have hjnext : j + 1 < P := by
      have hmP : mid < 1 := hmb.trans_le hb
      have hval : (j : ℝ) + 1 < (P : ℝ) := by
        simpa [mid, div_lt_one hPr] using hmP
      exact_mod_cast hval
    have hfirst := (hmono hleft hmid.le le_rfl).trans (hgrid j hj)
    have hnext : (∫ t in mid..right, f t) ≤ E := by
      simpa only [mid, right, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using hgrid (j + 1) hjnext
    have hlast := (hmono le_rfl hmb.le hright).trans hnext
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi a mid) (hfi mid b)]
    linarith

theorem interval_bound (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Y : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      b - a ≤ 1 / (Nat.sqrt Y : ℝ) →
      (∫ t in a..b, minorEnergy m Y t) ≤
        2 * ((3 * Y : ℝ) / (logScale Y : ℝ) ^ (3 * m)) := by
  filter_upwards [grid m hm, eventually_ge_atTop (1 : ℕ)] with Y hgrid hY
  intro a b ha hab hb hlen
  apply grid_interval (minorEnergy m Y) (minorEnergy_nonneg m Y)
    (minorEnergy_integrable m Y) (Nat.sqrt Y) (Nat.sqrt_pos.2 hY)
    ((3 * Y : ℝ) / (logScale Y : ℝ) ^ (3 * m)) (by positivity) hgrid ha hab hb hlen

end ThinReservoirMinor

end

section

open scoped BigOperators
open Finset MeasureTheory

namespace ThinReservoir

open GoldbachBeaumontLocalBessel

private theorem integral_cauchy_schwarz {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ t, f t * g t ∂μ)^2 ≤ (∫ t, f t^2 ∂μ) * (∫ t, g t^2 ∂μ) := by
  have conj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg conj hf0 hg0
    (by simpa using hf) (by simpa using hg)
  have hp (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_natCast x 2
  simp only [hp, ← Real.sqrt_eq_rpow] at h
  have nonneg : 0 ≤ ∫ t, f t * g t ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [hf0, hg0] with t a b using mul_nonneg a b)
  refine (pow_le_pow_left₀ nonneg h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Local concentration of one factor and total energy of the other control
the squared minor-arc coefficients in any window of the mesh's length. -/
theorem masked_mixed_window_bessel (N y : ℕ) (hN : 0 < N)
    (W : Set ℝ) (hW : MeasurableSet W) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (E G : ℝ) (hE : 0 ≤ E)
    (hlocal : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖f u‖^2) t) ≤ E)
    (hglobal : (∫ t in (0 : ℝ)..1, ‖g t‖^2) ≤ G) :
    (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W (fun t => f t * g t) n‖^2) ≤
      2 * (1 + 4 * Real.pi) * (N : ℝ) * E * G := by
  let v := shiftedMask W (fun t => f t * g t) y
  let T := poly N (coeff v)
  let A : ℝ := ∑ k ∈ range (N+1), ‖coeff v k‖^2
  let K : ℝ := 2 * (1 + 4 * Real.pi) * (N : ℝ)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let a : ℝ → ℝ := W.indicator (fun t => ‖f t‖ * ‖T t‖)
  let b : ℝ → ℝ := fun t => ‖g t‖
  let w : ℝ → ℝ := W.indicator (fun t => ‖f t‖^2)
  have hv (l r : ℝ) : IntervalIntegrable v volume l r :=
    shiftedMask_integrable W hW _ (hf.mul hg) y l r
  have hT : Continuous T := poly_cont _ _
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw (l r : ℝ) : IntervalIntegrable w volume l r := by
    have h := (hf.norm.pow 2).intervalIntegrable (μ := volume) l r
    exact ⟨h.1.indicator hW, h.2.indicator hW⟩
  have hw0 (t : ℝ) : 0 ≤ w t := by
    by_cases ht : t ∈ W <;> simp [w, ht]
  have ha0 (t : ℝ) : 0 ≤ a t := by
    by_cases ht : t ∈ W <;> simp [a, ht, mul_nonneg]
  have hb0 (t : ℝ) : 0 ≤ b t := norm_nonneg _
  have hcont_mem {u : ℝ → ℝ} (hu : Continuous u) : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
      ((hu.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have haLp : MemLp a 2 μ := (hcont_mem (hf.norm.mul hT.norm)).indicator hW.nullMeasurableSet
  have hbLp : MemLp b 2 μ := hcont_mem hg.norm
  have hpoint (t : ℝ) : ‖v t * (starRingEnd ℂ) (T t)‖ = a t * b t := by
    rw [norm_mul, Complex.norm_conj]
    change ‖shiftedMask W (fun t => f t * g t) y t‖ * ‖T t‖ = a t * b t
    rw [shiftedMask_norm]
    by_cases ht : t ∈ W <;> simp [a, b, ht, mul_right_comm]
  have hsq (t : ℝ) : a t^2 = w t * ‖T t‖^2 := by
    by_cases ht : t ∈ W <;> simp [a, w, ht, mul_pow]
  have hfirst : A ≤ ∫ t, a t * b t ∂μ := by
    have hd := coefficient_duality N v (hv 0 1)
    have hn : ‖((A : ℝ) : ℂ)‖ = A := by simp [Complex.norm_real, abs_of_nonneg hA]
    calc
      A = ‖((A : ℝ) : ℂ)‖ := hn.symm
      _ = ‖∫ t in (0 : ℝ)..1, v t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖v t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = _ := by rw [intervalIntegral.integral_of_le zero_le_one]; simp_rw [hpoint, μ]
  have hweighted : (∫ t, a t^2 ∂μ) ≤ E * (K * A) := by
    simp_rw [hsq, μ]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact weighted_poly_energy hN (coeff v) w E hw0 hE hw hlocal
  have henergy : (∫ t, b t^2 ∂μ) ≤ G := by
    simpa only [μ, b, intervalIntegral.integral_of_le zero_le_one] using hglobal
  have hB : 0 ≤ ∫ t, b t^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hG : 0 ≤ G := hB.trans henergy
  have hcomp : A^2 ≤ E * (K * A) * G := calc
    _ ≤ (∫ t, a t * b t ∂μ)^2 := pow_le_pow_left₀ hA hfirst 2
    _ ≤ (∫ t, a t^2 ∂μ) * (∫ t, b t^2 ∂μ) :=
      integral_cauchy_schwarz (Filter.Eventually.of_forall ha0) (Filter.Eventually.of_forall hb0)
        haLp hbLp
    _ ≤ _ := mul_le_mul hweighted henergy hB (by positivity)
  have hab : A ≤ K * E * G := by
    by_cases ha : A = 0
    · rw [ha]
      positivity
    · have ha' : 0 < A := lt_of_le_of_ne hA (Ne.symm ha)
      apply le_of_mul_le_mul_right _ ha'
      calc
        _ = A^2 := by ring
        _ ≤ _ := hcomp
        _ = _ := by ring
  have hshift : (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W (fun t => f t * g t) n‖^2) = A := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show y + N + 1 - y = N + 1 by omega]
    simp only [A, v, coeff_shiftedMask]
  rw [hshift]
  exact hab

end ThinReservoir

end

section

open Filter Finset MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumontParameters GoldbachBeaumontLocalBessel

namespace ThinReservoirMinorEnergy

noncomputable def coefficient (r Y J n : ℕ) : ℂ :=
  maskedCoeff (ThinReservoirMinor.major r Y)ᶜ
    (fun t => BulkCircle.S Y (Y-1) t * BulkCircle.S J (Y-1) t) n

theorem coefficient_eq (r Y J n : ℕ) :
    coefficient r Y J n =
      ∫ t in (0:ℝ)..1, (ThinReservoirMinor.major r Y)ᶜ.indicator
        (ThinReservoirMajor.mixed Y J (Y-1) n) t := by
  unfold coefficient maskedCoeff ThinReservoirMajor.mixed
  simp_rw [conj_wave, GoldbachMajorArc.phase]

private theorem pool_scale_tendsto :
    Tendsto (fun j : ℕ => (2:ℕ)^(9*j/10)) atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [eventually_ge_atTop (10*d)] with j hj
  exact d.lt_two_pow_self.le.trans (pow_le_pow_right₀ (by decide) (by omega))

/-- Choosing a larger fixed arc parameter strengthens the local minor-arc logarithmic saving. -/
theorem eventual_energy (A r : ℕ) (hr : 1 ≤ r) (hAr : A+2 ≤ 3*r) :
    ∀ᶠ j : ℕ in atTop,
      let N := (2:ℕ)^j
      let Y := (2:ℕ)^(9*j/10)
      ∀ y h J M : ℕ, Nat.sqrt Y ≤ h → J+Y ≤ M → M ≤ N^2 →
      (∑ n ∈ Icc y (y+h), ‖coefficient r Y J n‖^2) ≤
        (48*(1+4*Real.pi)*(2:ℝ)^(A+2)) * (h:ℝ) * (Y:ℝ)^2 /
          (Real.log (N:ℝ))^A := by
  filter_upwards [eventually_ge_atTop (20:ℕ),
    pool_scale_tendsto.eventually (ThinReservoirMinor.interval_bound r hr),
    (logScale_tendsto.comp pool_scale_tendsto).eventually_ge_atTop 32] with j hj hlocal hbig
  dsimp only
  intro y h J M hh hM hMN
  let N := (2:ℕ)^j
  let Y := (2:ℕ)^(9*j/10)
  let D := Y-1
  let L := Real.log (N:ℝ)
  let g := (logScale Y:ℝ)
  let E := 2*((3*Y:ℝ)/g^(3*r))
  let W := (ThinReservoirMinor.major r Y)ᶜ
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hNr : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hsqrt : 0 < Nat.sqrt Y := Nat.sqrt_pos.mpr hY
  have hsqrtr : 0 < (Nat.sqrt Y:ℝ) := by exact_mod_cast hsqrt
  have hh0 : 0 < h := hsqrt.trans_le hh
  have hhr : 0 < (h:ℝ) := by exact_mod_cast hh0
  have hDlen : D+1=Y := by dsimp [D]; omega
  have hg1 : 1 ≤ g := by
    have : 1 ≤ logScale Y := (by decide : 1≤32).trans hbig
    change (1:ℝ) ≤ (logScale Y:ℝ)
    exact_mod_cast this
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLN : L = (j:ℝ)*Real.log 2 := by simp [L, N, Real.log_pow]
  have hLY : Real.log (Y:ℝ) = (↑(9*j/10:ℕ):ℝ)*Real.log 2 := by simp [Y, Real.log_pow]
  have hL0 : 0 < L := by rw [hLN]; positivity
  have hLLY : L ≤ 2*Real.log (Y:ℝ) := by
    have hjcap : (j:ℝ) ≤ 2*(↑(9*j/10:ℕ):ℝ) := by
      exact_mod_cast (show j ≤ 2*(9*j/10) by omega)
    rw [hLN, hLY]
    nlinarith [mul_le_mul_of_nonneg_right hjcap hlog2.le]
  have hYlog : Real.log (Y:ℝ) ≤ g := by
    have margin := natural_log_margin hY hbig
    have harg : (Y:ℝ) ≤ 64*(scale Y:ℝ) := by
      simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    linarith [Real.log_le_log hY0 harg]
  have hLbig : L ≤ 2*g := hLLY.trans (mul_le_mul_of_nonneg_left hYlog (by norm_num))
  have hpow : L^(A+2) ≤ (2:ℝ)^(A+2)*g^(3*r) := by
    calc
      _ ≤ (2*g)^(A+2) := pow_le_pow_left₀ hL0.le hLbig _
      _ = (2:ℝ)^(A+2)*g^(A+2) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg1 hAr) (by positivity)
  have hratio : L^2/g^(3*r) ≤ (2:ℝ)^(A+2)/L^A := by
    apply (div_le_div_iff₀ (pow_pos hg0 _) (pow_pos hL0 _)).2
    rw [← pow_add, add_comm 2 A]
    exact hpow
  have hmesh : ∀ i < h,
      (∫ t in ((i:ℝ)/h)..(((i:ℝ)+1)/h),
        W.indicator (fun u => ‖BulkCircle.S Y D u‖^2) t) ≤ E := by
    intro i hi
    have hi' : (i:ℝ)+1 ≤ (h:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have hwidth : ((i:ℝ)+1)/h-(i:ℝ)/h = 1/(h:ℝ) := by ring
    have hhalf : (Nat.sqrt Y:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    exact hlocal _ _ (by positivity) (div_le_div_of_nonneg_right (by linarith) hhr.le)
      ((div_le_one hhr).2 hi') (hwidth ▸ (one_div_le_one_div_of_le hsqrtr hhalf))
  have hgenergy : (∫ t in (0:ℝ)..1, ‖BulkCircle.S J D t‖^2) ≤ 4*(Y:ℝ)*L^2 := by
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1≤M by omega)
    have hlogM : Real.log (M:ℝ) ≤ 2*L := by
      have ht : (M:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hMN
      simpa only [L, Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hM0 ht
    have h := ThinReservoirMajor.band_energy M J D (by omega)
    have hd : (D:ℝ)+1=(Y:ℝ) := by exact_mod_cast hDlen
    apply h.trans
    rw [hd]
    calc
      _ ≤ (Y:ℝ)*(2*L)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hM1) hlogM 2) hY0.le
      _ = _ := by ring
  have hcont (B : ℕ) : Continuous (BulkCircle.S B D) := by
    unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hestimate := ThinReservoir.masked_mixed_window_bessel h y hh0 W
    (ThinReservoirMinor.major_measurable r Y).compl (BulkCircle.S Y D) (BulkCircle.S J D)
    (hcont Y) (hcont J) E (4*(Y:ℝ)*L^2) (by dsimp [E]; positivity) hmesh hgenergy
  change (∑ n ∈ Icc y (y+h), ‖coefficient r Y J n‖^2) ≤
    (48*(1+4*Real.pi)*(2:ℝ)^(A+2)) * (h:ℝ) * (Y:ℝ)^2 / L^A
  apply hestimate.trans
  calc
    _ = (48*(1+4*Real.pi)*(h:ℝ)*(Y:ℝ)^2)*(L^2/g^(3*r)) := by
      dsimp [E]
      ring
    _ ≤ (48*(1+4*Real.pi)*(h:ℝ)*(Y:ℝ)^2)*((2:ℝ)^(A+2)/L^A) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

end ThinReservoirMinorEnergy

end

section

open Finset
open scoped BigOperators Classical

namespace ThinReservoirSupplyTransfer

theorem degree_of_small_minor
    {a Y σ L : ℝ} {degree : ℕ} {full major minor : ℂ}
    (ha : 0 < a) (hY : 0 < Y) (hσ : 1 ≤ σ) (hL : 0 < L)
    (hsplit : full = major + minor)
    (hmajor : a*Y*σ ≤ major.re) (hfull : full.re ≤ (degree:ℝ)*L^2)
    (hminor : ‖minor‖ ≤ a*Y/2) :
    a*Y*σ/(2*L^2) ≤ (degree:ℝ) := by
  have hreal : -‖minor‖ ≤ minor.re :=
    (neg_le_neg (Complex.abs_re_le_norm minor)).trans (neg_abs_le _)
  have hσ' : a*Y/2 ≤ (a*Y/2)*σ :=
    le_mul_of_one_le_right (by positivity) hσ
  rw [hsplit, Complex.add_re] at hfull
  apply (div_le_iff₀ (by positivity : 0 < 2*L^2)).2
  nlinarith only [hσ', hmajor, hfull, hminor, hreal]

noncomputable def lowDegree (window : Finset ℕ) (degree : ℕ → ℕ)
    (σ : ℕ → ℝ) (a Y L : ℝ) : Finset ℕ :=
  window.filter (fun n => Even n ∧ (degree n:ℝ) < a*Y*σ n/(2*L^2))

theorem exception_bound
    (window : Finset ℕ) (degree : ℕ → ℕ) (σ : ℕ → ℝ)
    (full major minor : ℕ → ℂ) (a Y C L ℓ h : ℝ) (A : ℕ)
    (ha : 0 < a) (hY : 0 < Y) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hsplit : ∀ n ∈ window, Even n → full n = major n + minor n)
    (hσ : ∀ n ∈ window, Even n → 1 ≤ σ n)
    (hmajor : ∀ n ∈ window, Even n → a*Y*σ n ≤ (major n).re)
    (hfull : ∀ n ∈ window, Even n → (full n).re ≤ (degree n:ℝ)*L^2)
    (henergy : (∑ n ∈ window, ‖minor n‖^2) ≤ C*h*Y^2/ℓ^A) :
    ((lowDegree window degree σ a Y L).card:ℝ) ≤ (4*C/a^2)*h/ℓ^A := by
  let bad := lowDegree window degree σ a Y L
  have hbad : bad ⊆ window := filter_subset _ _
  have hcut : ∀ n ∈ bad, (a*Y/2)^2 ≤ ‖minor n‖^2 := by
    intro n hn
    obtain ⟨hwin,heven,hlt⟩ := mem_filter.mp hn
    have hnorm : a*Y/2 < ‖minor n‖ := by
      apply lt_of_not_ge
      intro hh
      exact hlt.not_ge (degree_of_small_minor ha hY (hσ n hwin heven) hL
        (hsplit n hwin heven) (hmajor n hwin heven) (hfull n hwin heven) hh)
    exact pow_le_pow_left₀ (by positivity) hnorm.le 2
  have hmul : (bad.card:ℝ)*(a*Y/2)^2 ≤ C*h*Y^2/ℓ^A := calc
    _ = ∑ n ∈ bad, (a*Y/2)^2 := by simp
    _ ≤ ∑ n ∈ bad, ‖minor n‖^2 := sum_le_sum hcut
    _ ≤ ∑ n ∈ window, ‖minor n‖^2 :=
      sum_le_sum_of_subset_of_nonneg hbad (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := henergy
  have hthreshold : 0 < (a*Y/2)^2 := by positivity
  apply ((le_div_iff₀ hthreshold).2 hmul).trans_eq
  field_simp
  norm_num

end ThinReservoirSupplyTransfer

end

section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux

namespace ThinReservoirStageSupply

noncomputable section

def majorAt (r Y y h n : ℕ) : ℂ :=
  GoldbachBlockGeometry.majorContribution (majCutM r Y) (Y-1)
    (ThinReservoirMajor.mixed Y (y-2*Y+h-1) (Y-1) n)

theorem stage_target_le_base_sq {j y h : ℕ} (hj : 20 ≤ j)
    (hwindow : (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j) :
    y + h ≤ ((2 : ℕ)^j)^2 := by
  let Q := (2 : ℕ)^(j+j/8)
  obtain ⟨hy,hh⟩ := Finset.mem_product.mp hwindow
  have hy' : y ≤ 2*Q := (Finset.mem_Icc.mp hy).2
  have hh' : h ≤ Q := (Finset.mem_Icc.mp hh).2.trans (Nat.sqrt_le_self _)
  calc
    _ ≤ 4*Q := by omega
    _ = 2^(j+j/8+2) := by dsimp [Q]; rw [pow_add]; ring
    _ ≤ 2^(j*2) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
    _ = _ := pow_mul _ _ _

theorem major_minor_split (r Y y h n : ℕ) :
    (∫ t in (0:ℝ)..1, ThinReservoirMajor.mixed Y (y-2*Y+h-1) (Y-1) n t) =
      majorAt r Y y h n + ThinReservoirMinorEnergy.coefficient r Y (y-2*Y+h-1) n := by
  rw [ThinReservoirMinorEnergy.coefficient_eq]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (ThinReservoirMinor.major_measurable r Y)
    ((ThinReservoirMajor.mixed_continuous Y (y-2*Y+h-1) (Y-1) n).intervalIntegrable 0 1)).symm

theorem from_major {a : ℝ} (ha : 0 < a)
    (hmajor : ∀ᶠ j : ℕ in atTop, let Y := (2 : ℕ)^(9*j/10)
      ∀ y h : ℕ, (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j →
      ∀ n ∈ Icc y (y+h), Even n →
        a*(Y:ℝ)*ThinReservoir.targetSingular n ≤ (majorAt 2 Y y h n).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      let N := (2:ℕ)^j
      let Y := (2:ℕ)^(9*j/10)
      ∀ y h : ℕ, (y,h) ∈ ThinReservoirBlockGeometry.stageWindows j →
      (((Ioc y (y+h)).filter (fun n => Even n ∧
        ((ThinReservoirConvolution.neighbors Y (Y-1) n).card:ℝ) <
          (a/8)*(Y:ℝ)*ThinReservoir.targetSingular n/(Real.log (N:ℝ))^2)).card:ℝ) ≤
      C*(h:ℝ)/(Real.log (N:ℝ))^2 := by
  let C₀ := 48*(1+4*Real.pi)*(2:ℝ)^(2+2)
  refine ⟨4*C₀/a^2, by dsimp [C₀]; positivity, ?_⟩
  filter_upwards [hmajor, ThinReservoirMinorEnergy.eventual_energy 2 2 (by decide) (by decide),
    eventually_ge_atTop (20:ℕ)] with j hm hn hj
  let N := (2 : ℕ)^j
  let Y := (2 : ℕ)^(9*j/10)
  let M := N^2
  let l := Real.log (N : ℝ)
  dsimp only
  intro y h hwindow
  let J := y-2*Y+h-1
  let W := Ioc y (y+h)
  let degree : ℕ → ℕ := fun n => (ThinReservoirConvolution.neighbors Y (Y-1) n).card
  let full : ℕ → ℂ := fun n =>
    ∫ t in (0:ℝ)..1, ThinReservoirMajor.mixed Y J (Y-1) n t
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hYle : Y ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  have hNr : 1 < (N : ℝ) := by
    exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega : 0 < j))
  have hl : 0 < l := Real.log_pos hNr
  have hMlog : Real.log (M : ℝ) = 2*l := by
    dsimp [M,l]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hsqrt : Nat.sqrt Y ≤ h := by
    have hh := (mem_Icc.mp (Finset.mem_product.mp hwindow).2).1
    exact (Nat.sqrt_le_sqrt hYle).trans hh
  have hNwindow : y+h ≤ M := stage_target_le_base_sq hj hwindow
  have hgeom := ThinReservoirBlockGeometry.stage_window_geometry hj hwindow
  have hJ : J+Y ≤ M := by
    have hYh : h + 1 ≤ Y := hgeom.2.1
    dsimp [J]
    omega
  have hlowband : Y+(Y-1)+1 ≤ M := by
    have hy : 4*Y ≤ y := hgeom.1
    omega
  have hband : J+(Y-1)+1 ≤ M := by omega
  have hSub : W ⊆ Icc y (y+h) := fun n hn => mem_Icc.mpr
    ⟨(mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2⟩
  have henergy : (∑ n ∈ W, ‖ThinReservoirMinorEnergy.coefficient 2 Y J n‖^2) ≤
      C₀*(h:ℝ)*(Y:ℝ)^2/l^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)).trans
      (hn y h J M hsqrt hJ le_rfl)
  have h := ThinReservoirSupplyTransfer.exception_bound W degree ThinReservoir.targetSingular
    full (majorAt 2 Y y h) (ThinReservoirMinorEnergy.coefficient 2 Y J)
    a (Y:ℝ) C₀ (Real.log (M:ℝ)) l (h:ℝ) 2 ha (by positivity)
    (by rw [hMlog]; positivity) hl (fun n _ _ => major_minor_split 2 Y y h n)
    (fun n _ _ => ThinReservoir.targetSingular_one_le n)
    (fun n hn he => hm y h hwindow n (hSub hn) he)
    (fun n hn _ => ThinReservoirConvolution.full_re_le_neighbors Y J (Y-1) M n hlowband hband
      ((mem_Ioc.mp hn).2.trans hNwindow)) henergy
  have hthreshold (n : ℕ) : a*(Y:ℝ)*ThinReservoir.targetSingular n /
      (2*(Real.log (M:ℝ))^2) = (a/8)*(Y:ℝ)*ThinReservoir.targetSingular n/l^2 := by
    rw [hMlog]
    ring
  simpa only [ThinReservoirSupplyTransfer.lowDegree, hthreshold, degree, W] using h

end

end ThinReservoirStageSupply

end

section

namespace ThinPrimeReservoirProof

open Finset Filter
open scoped Classical Topology

private def scaleExponent : ℕ → ℕ
  | 0 => 16
  | k + 1 => scaleExponent k + scaleExponent k / 8

private theorem scaleExponent_ge (k : ℕ) : 16 ≤ scaleExponent k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [scaleExponent]
    exact ih.trans (Nat.le_add_right _ _)

private theorem scaleExponent_step (k : ℕ) :
    scaleExponent k + 2 ≤ scaleExponent (k + 1) := by
  have hk := scaleExponent_ge k
  rw [scaleExponent]
  omega

private theorem scaleExponent_growth (k : ℕ) :
    scaleExponent k ≤ 16 * (scaleExponent (k + 1) - scaleExponent k) := by
  have hk := scaleExponent_ge k
  rw [scaleExponent]
  omega

private theorem scaleExponent_sum (k : ℕ) :
    ∑ j ∈ range (k + 1), scaleExponent j ≤ 17 * scaleExponent k := by
  induction k with
  | zero => simp [scaleExponent]
  | succ k ih =>
    rw [sum_range_succ]
    have hg := scaleExponent_growth k
    have hstep := scaleExponent_step k
    omega

private def start (k : ℕ) : ℕ := 2 ^ scaleExponent k

private def supportFloor (k : ℕ) : ℕ := 2 ^ (scaleExponent k / 2)

private theorem start_strictMono : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold start
  apply pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
  have hk := scaleExponent_step k
  omega

private theorem supportFloor_strictMono : StrictMono supportFloor := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold supportFloor
  apply pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
  have hk := scaleExponent_step k
  omega

private theorem exists_stage {f : ℕ → ℕ} (hf : StrictMono f) {X : ℕ} (hX : f 0 ≤ X) :
    ∃ k, f k ≤ X ∧ X < f (k + 1) := by
  classical
  have hlarge : ∃ j : ℕ, X < f j :=
    ⟨X + 1, (Nat.lt_succ_self X).trans_le (hf.id_le _)⟩
  rcases hj : Nat.find hlarge with _ | k
  · exact (not_lt_of_ge hX (hj ▸ Nat.find_spec hlarge)).elim
  · refine ⟨k, ?_, hj ▸ Nat.find_spec hlarge⟩
    exact not_lt.mp (Nat.find_min hlarge (by rw [hj]; omega))

private theorem log_ge_eight {X : ℕ} (hX : start 0 ≤ X) : (8 : ℝ) ≤ Real.log X := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hs : (2 : ℝ) ^ 16 ≤ (X : ℝ) := by exact_mod_cast hX
  have hh := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ 16) hs
  rw [Real.log_pow] at hh
  push_cast at hh
  linarith

private theorem scaleExponent_le_log {X k : ℕ} (hX : start 0 ≤ X)
    (hsmall : supportFloor k ≤ X) :
    (scaleExponent k : ℝ) ≤ 5 * Real.log X := by
  have hsmallR : (2 : ℝ) ^ (scaleExponent k / 2) ≤ (X : ℝ) := by
    exact_mod_cast hsmall
  have hhalf := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (scaleExponent k / 2)) hsmallR
  rw [Real.log_pow] at hhalf
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : scaleExponent k ≤ 2 * (scaleExponent k / 2) + 1 := by omega
  have hn' : (scaleExponent k : ℝ) ≤ 2 * ((scaleExponent k / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hlog2
    (Nat.cast_nonneg (scaleExponent k / 2) : (0 : ℝ) ≤ ↑(scaleExponent k / 2))
  have hlarge := log_ge_eight hX
  linarith

private def reservoirOf (D : ℕ → Finset ℕ) : Set ℕ :=
  {p | ∃ k, p ∈ D k}

private noncomputable def witnessSet (B : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun p => p ∈ B ∧ Nat.Prime (n - p)

private noncomputable def exceptional (B : Set ℕ) (c : ℝ) (X H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (X + H)).filter fun n =>
    Even n ∧ ((witnessSet B n).card : ℝ) < c * Real.log (Real.log X)

private theorem exceptional_antitone {B B' : Set ℕ} (h : B ⊆ B')
    (c : ℝ) (X H : ℕ) : exceptional B' c X H ⊆ exceptional B c X H := by
  classical
  intro n hn
  simp only [exceptional, mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, lt_of_le_of_lt ?_ hn.2.2⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  simp only [witnessSet, mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, hp.2.2⟩

private theorem support_in_initial_blocks (D : ℕ → Finset ℕ)
    (hD : ∀ k, ∀ p ∈ D k, supportFloor k ≤ p) {X k : ℕ}
    (hnext : X < supportFloor (k + 1)) :
    ((Icc 1 X).filter (fun p => p ∈ reservoirOf D)) ⊆ (range (k + 1)).biUnion D := by
  classical
  intro p hp
  have hpFilter := Finset.mem_filter.mp hp
  have hpX := (Finset.mem_Icc.mp hpFilter.1).2
  obtain ⟨j, hpj⟩ := (show ∃ j, p ∈ D j from hpFilter.2)
  refine mem_biUnion.mpr ⟨j, mem_range.mpr ?_, hpj⟩
  by_contra! hj
  have hfloor := supportFloor_strictMono.monotone hj
  exact (not_lt_of_ge ((hfloor.trans (hD j p hpj)).trans hpX)) hnext

private theorem reservoir_size (D : ℕ → Finset ℕ) {A : ℝ} (hA : 0 < A)
    (hD : ∀ k, ∀ p ∈ D k, supportFloor k ≤ p)
    (hcard : ∀ k, ((D k).card : ℝ) ≤ A * (scaleExponent k : ℝ) * Real.log (scaleExponent k))
    {X : ℕ} (hX : start 0 ≤ X) :
    (((Icc 1 X).filter (fun p => p ∈ reservoirOf D)).card : ℝ) ≤
      (170 * A) * Real.log X * Real.log (Real.log X) := by
  classical
  obtain ⟨k, hk, hk'⟩ := exists_stage supportFloor_strictMono
    ((by decide : supportFloor 0 ≤ start 0).trans hX)
  have hLX : 8 ≤ Real.log (X : ℝ) := log_ge_eight hX
  have hllX : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
  have hscale : ∀ j ∈ range (k + 1), (scaleExponent j : ℝ) ≤ 5 * Real.log X := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact scaleExponent_le_log hX ((supportFloor_strictMono.monotone hjk).trans hk)
  have hlogs : ∀ j ∈ range (k + 1),
      Real.log (scaleExponent j : ℝ) ≤ 2 * Real.log (Real.log X) := by
    intro j hj
    have hpos : 0 < (scaleExponent j : ℝ) := by
      exact_mod_cast (show 0 < scaleExponent j from (by decide : 0 < 16).trans_le
        (scaleExponent_ge j))
    have hf := Real.log_le_log hpos (hscale j hj)
    rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by linarith : Real.log (X : ℝ) ≠ 0)] at hf
    have hs := Real.log_le_log (by norm_num : (0 : ℝ) < 5) (show 5 ≤ Real.log (X : ℝ) by linarith)
    linarith
  have hsum : ∑ j ∈ range (k + 1), (scaleExponent j : ℝ) ≤ 17 * (scaleExponent k : ℝ) := by
    exact_mod_cast scaleExponent_sum k
  have hcount : (((Icc 1 X).filter (fun p => p ∈ reservoirOf D)).card : ℝ) ≤
      ∑ j ∈ range (k + 1), ((D j).card : ℝ) := by
    exact_mod_cast (card_le_card (support_in_initial_blocks D hD hk')).trans
      (card_biUnion_le (s := range (k + 1)) (t := D))
  calc
    _ ≤ ∑ j ∈ range (k + 1), ((D j).card : ℝ) := hcount
    _ ≤ (A * (2 * Real.log (Real.log X))) * ∑ j ∈ range (k + 1), (scaleExponent j : ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      refine (hcard j).trans ?_
      calc
        _ ≤ (A * (scaleExponent j : ℝ)) * (2 * Real.log (Real.log X)) :=
          mul_le_mul_of_nonneg_left (hlogs j hj) (by positivity)
        _ = _ := by ring
    _ ≤ (A * (2 * Real.log (Real.log X))) * (17 * (scaleExponent k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (A * (2 * Real.log (Real.log X))) * (17 * (5 * Real.log X)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (scaleExponent_le_log hX hk) (by norm_num)) (by positivity)
    _ = _ := by ring

private theorem glue_blocks {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (T : ℕ)
    (hblocks : ∀ k, ∃ D : Finset ℕ,
      (∀ p ∈ D, Nat.Prime p ∧ supportFloor k ≤ p) ∧
      ((D.card : ℝ) ≤ A * (scaleExponent k : ℝ) * Real.log (scaleExponent k)) ∧
      ∀ X H : ℕ, T ≤ X → start k ≤ X → X < start (k + 1) → X ≤ H ^ 2 → H ≤ X →
        ((exceptional (D : Set ℕ) c X H).card : ℝ) ≤ A * (H : ℝ) / (Real.log X) ^ 2) :
    ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T : ℕ,
      ∀ X : ℕ, T ≤ X →
        (((Icc 1 X).filter (fun p => p ∈ B)).card : ℝ) ≤ C * Real.log X * Real.log (Real.log X) ∧
        ∀ H : ℕ, X ≤ H ^ 2 → H ≤ X →
          ((exceptional B c X H).card : ℝ) ≤ C * (H : ℝ) / (Real.log X) ^ 2 := by
  classical
  choose D hD using hblocks
  refine ⟨reservoirOf D, ?_, 170 * A, c, by positivity, hc, max T (start 0), ?_⟩
  · rintro p ⟨k, hp⟩
    exact ((hD k).1 p hp).1
  intro X hX
  have hX₀ := (le_max_right T (start 0)).trans hX
  have hXT := (le_max_left T (start 0)).trans hX
  refine ⟨reservoir_size D hA (fun k p hp => ((hD k).1 p hp).2)
    (fun k => (hD k).2.1) hX₀, ?_⟩
  intro H hH hHX
  obtain ⟨k, hk, hk'⟩ := exists_stage start_strictMono hX₀
  calc
    _ ≤ ((exceptional (D k : Set ℕ) c X H).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      exact exceptional_antitone
        (show (D k : Set ℕ) ⊆ reservoirOf D from fun p hp => ⟨k, hp⟩) c X H
    _ ≤ A * (H : ℝ) / (Real.log X) ^ 2 := (hD k).2.2 X H hXT hk hk' hH hHX
    _ ≤ (170 * A) * (H : ℝ) / (Real.log X) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (sq_nonneg _)

open ThinReservoirStageAssembly
open ThinReservoirBlockGeometry

private theorem stage_pool_eq (j : ℕ) :
    ThinReservoirConvolution.primePool (poolScale j) (poolScale j-1) = poolPrimes j := by
  have hY : 0 < poolScale j := by unfold poolScale; positivity
  unfold ThinReservoirConvolution.primePool poolPrimes
  rw [show poolScale j + (poolScale j-1) + 1 = 2*poolScale j by omega]

private theorem stage_neighbors_eq (j n : ℕ) :
    primeNeighbors (poolPrimes j) n =
      ThinReservoirConvolution.neighbors (poolScale j) (poolScale j-1) n := by
  unfold ThinReservoirConvolution.neighbors primeNeighbors
  rw [stage_pool_eq]

private theorem exact_stage_exceptions (D : Finset ℕ) (c : ℝ) (X H : ℕ) :
    stageExceptions D c X H = exceptional (D : Set ℕ) c X H := by
  have hW (n : ℕ) : stageWitnesses D n = witnessSet (D : Set ℕ) n := by
    unfold stageWitnesses witnessSet
    congr
  unfold stageExceptions exceptional
  apply Finset.filter_congr
  intro n _
  rw [hW]

private theorem choose_stage_blocks {a : ℝ} (ha : 0 < a)
    (hmajor : ∀ᶠ j : ℕ in atTop, let Y := poolScale j
      ∀ y h : ℕ, (y,h) ∈ stageWindows j →
      ∀ n ∈ Icc y (y+h), Even n →
        a*(Y:ℝ)*ThinReservoir.targetSingular n ≤
          (ThinReservoirStageSupply.majorAt 2 Y y h n).re) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j : ℕ in atTop, ∃ D : Finset ℕ,
      D ⊆ poolPrimes j ∧ (D.card:ℝ) ≤ A*(j:ℝ)*Real.log j ∧
      ∀ X H : ℕ, 2^j ≤ X → X < 2^(j+j/8) → X ≤ H^2 → H ≤ X →
        ((exceptional (D : Set ℕ) (1/2) X H).card:ℝ) ≤ A*(H:ℝ)/(Real.log X)^2 := by
  obtain ⟨E,hE,hSupply⟩ := ThinReservoirStageSupply.from_major ha hmajor
  obtain ⟨B,hB,hOverlap⟩ := ThinReservoirOverlap.uniform_neighbors_overlap
  obtain ⟨K,hK,hStage⟩ := eventually_stage_assembly
    (A := a/8) (B := B) (C := 4) (D := 1/4) (E := E)
    (by positivity) hB.le (by norm_num) (by norm_num) hE.le
  let A := max K (8*(E+4))
  refine ⟨A, hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hSupply,hOverlap,ThinReservoirPool.eventual_card,hStage,
    eventually_ge_atTop (20:ℕ)] with j hs ho hp ht hj
  let N := (2:ℕ)^j
  let Y := poolScale j
  let l := Real.log (N:ℝ)
  let S := ThinReservoir.targetSingular
  let degree : ℕ → ℕ := fun n => (primeNeighbors (poolPrimes j) n).card
  let W (w : ℕ × ℕ) : Finset ℕ := (stageEvenTargets w).filter fun n =>
    (a/8) * (Y:ℝ) * S n/l^2 ≤ (degree n:ℝ)
  have hPoolLo : (1/4:ℝ) * Y / l ≤ ((poolPrimes j).card:ℝ) := by
    rw [← stage_pool_eq j]
    calc
      _ = (Y:ℝ)/(4*l) := by ring
      _ ≤ _ := hp.1
  have hPoolHi : ((poolPrimes j).card:ℝ) ≤ 4*(Y:ℝ)/l := by
    rw [← stage_pool_eq j]
    exact hp.2
  have hW (w : ℕ × ℕ) : W w ⊆ stageEvenTargets w := Finset.filter_subset _ _
  have hFew (w : ℕ × ℕ) (hw : w ∈ stageWindows j) :
      (((stageEvenTargets w \ W w).card : ℕ) : ℝ) ≤ E*(w.2:ℝ)/l^2 := by
    have hId : stageEvenTargets w \ W w = (Ioc w.1 (w.1+w.2)).filter (fun n => Even n ∧
        ((ThinReservoirConvolution.neighbors (poolScale j) (poolScale j-1) n).card:ℝ) <
          (a/8) * (Y:ℝ) * S n/l^2) := by
      ext n
      constructor
      · intro h
        obtain ⟨hstage, hbad⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hI, he⟩ := Finset.mem_filter.mp hstage
        refine Finset.mem_filter.mpr ⟨hI, he, lt_of_not_ge fun hge => hbad ?_⟩
        exact Finset.mem_filter.mpr ⟨hstage, by simpa only [degree, stage_neighbors_eq j] using hge⟩
      · intro h
        obtain ⟨hI, he, hlt⟩ := Finset.mem_filter.mp h
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hI, he⟩, fun hw => hlt.not_ge ?_⟩
        simpa only [degree, stage_neighbors_eq j] using (Finset.mem_filter.mp hw).2
    rw [hId]
    exact hs w.1 w.2 hw
  have hDeg (w : ℕ × ℕ) (n : ℕ) (hn : n ∈ W w) :
      (a/8) * (Y:ℝ)/l^2 * S n ≤ (degree n:ℝ) := by
    have h := (mem_filter.mp hn).2
    simpa only [div_mul_eq_mul_div] using h
  have hOver (w : ℕ × ℕ) (hw : w ∈ stageWindows j) (n : ℕ) (hn : n ∈ W w)
      (m : ℕ) (hm : m ∈ W w) (hne : n ≠ m) :
      ((primeNeighbors (poolPrimes j) n ∩ primeNeighbors (poolPrimes j) m).card:ℝ) ≤
        (B*(Y:ℝ)*Real.log l/l^3) * S n * S m := by
    have hns := mem_filter.mp (hW w hn)
    have hms := mem_filter.mp (hW w hm)
    have hy := (stage_window_geometry hj hw).1
    have hmax := ThinReservoirStageSupply.stage_target_le_base_sq hj hw
    simp only [stage_neighbors_eq j]
    exact ho n m (hy.trans (mem_Ioc.mp hns.1).1.le) (hy.trans (mem_Ioc.mp hms.1).1.le)
      ((mem_Ioc.mp hns.1).2.trans hmax) ((mem_Ioc.mp hms.1).2.trans hmax) hne hns.2 hms.2
  obtain ⟨D,hD,hsize,hwindow⟩ := ht W S hPoolLo hPoolHi
    (fun w _ => hW w) hFew (fun _ _ n _ => ThinReservoir.targetSingular_one_le n)
    (fun w _ n hn => hDeg w n hn) hOver
  refine ⟨D,hD, hsize.trans ?_, ?_⟩
  · have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.log_nonneg hj1)
  · intro X H hXlo hXhi hHX hHX'
    rw [← exact_stage_exceptions]
    exact (hwindow X H hXlo hXhi hHX hHX').trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _))

private theorem exponent_tendsto : Tendsto scaleExponent atTop atTop := by
  have hm : StrictMono scaleExponent := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (by omega : scaleExponent k < scaleExponent k + 2) (scaleExponent_step k)
  exact tendsto_atTop_mono hm.id_le tendsto_id

private theorem solve_from_major {a : ℝ} (ha : 0 < a)
    (hmajor : ∀ᶠ j : ℕ in atTop, let Y := poolScale j
      ∀ y h : ℕ, (y,h) ∈ stageWindows j →
      ∀ n ∈ Icc y (y+h), Even n →
        a*(Y:ℝ)*ThinReservoir.targetSingular n ≤
          (ThinReservoirStageSupply.majorAt 2 Y y h n).re) :
    ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T : ℕ,
      ∀ X : ℕ, T ≤ X →
        (((Icc 1 X).filter (fun p => p ∈ B)).card : ℝ) ≤ C*Real.log X*Real.log (Real.log X) ∧
        ∀ H : ℕ, X ≤ H^2 → H ≤ X →
          ((exceptional B c X H).card:ℝ) ≤ C*(H:ℝ)/(Real.log X)^2 := by
  obtain ⟨A,hA,hstage⟩ := choose_stage_blocks ha hmajor
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (exponent_tendsto.eventually hstage)
  apply glue_blocks hA (c := 1/2) (by norm_num) (start k₀)
  intro k
  by_cases hk : k₀ ≤ k
  · obtain ⟨D,hD,hCard,hWindows⟩ := hk₀ k hk
    refine ⟨D, ?_, hCard, ?_⟩
    · intro p hp
      have hpool := Finset.mem_filter.mp (hD hp)
      refine ⟨hpool.2, ?_⟩
      have hlow : supportFloor k ≤ poolScale (scaleExponent k) :=
        pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
      exact hlow.trans (Finset.mem_Ioc.mp hpool.1).1.le
    · intro X H _ hX hlo hHX hH
      apply hWindows X H hX ?_ hHX hH
      rwa [← scaleExponent]
  · refine ⟨∅, by simp, ?_, ?_⟩
    · simp only [card_empty, Nat.cast_zero]
      have h : (1:ℝ) ≤ scaleExponent k := by
        exact_mod_cast (show 1 ≤ scaleExponent k by have := scaleExponent_ge k; omega)
      have h' := Real.log_nonneg h
      positivity
    · intro X H hX _ hClash _ _
      have hLt : k+1 ≤ k₀ := by omega
      have h := start_strictMono.monotone hLt
      exact False.elim ((not_lt_of_ge (h.trans hX)) hClash)

end ThinPrimeReservoirProof

/-! The scale selection adapts Dai and Pan, Additive complements of primes
(doi:10.4064/aa162-3-1). The unbalanced candidate estimate uses the verified
Beaumont and Estermann Fourier infrastructure, with the local minor-cell
estimates of goldbach-proofs #4622 and #3797. The short-progression argument
extends the zero-density and pointwise smoothing inputs used in #3775 and
#3746. The triple sieve uses the verified Selberg optimizer and divisor
estimates in Conjectures.Goldbach.CentralSieveUpper. -/

theorem Conjectures.Goldbach.ThinPrimeReservoir :
    (by
      classical
      exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        (((Finset.Icc 1 X).filter (fun p => p ∈ B)).card : ℝ) ≤ C*Real.log (X : ℝ)*Real.log (Real.log (X : ℝ)) ∧
        ∀ H : ℕ, X ≤ H^2 → H ≤ X →
          let small := fun n : ℕ => (((Finset.Icc 1 n).filter (fun p => p ∈ B ∧ Nat.Prime (n-p))).card : ℝ) < c*Real.log (Real.log (X : ℝ))
          (((Finset.Ioc X (X+H)).filter (fun n => Even n ∧ small n)).card : ℝ) ≤ C*(H : ℝ)/(Real.log (X : ℝ))^2) := by
  classical
  obtain ⟨a,ha,hm⟩ := ThinReservoir.stage_major_floor 2 (by decide)
  obtain ⟨B,hB,C,c,hC,hc,T,hT⟩ := ThinPrimeReservoirProof.solve_from_major ha hm
  refine ⟨B,hB,C,c,hC,hc,T,?_⟩
  intro X hX
  obtain ⟨hsize,hwindow⟩ := hT X hX
  refine ⟨hsize,?_⟩
  intro H hHX hH
  dsimp only
  calc
    _ = ((ThinPrimeReservoirProof.exceptional B c X H).card:ℝ) := by congr 1
    _ ≤ _ := hwindow H hHX hH

end

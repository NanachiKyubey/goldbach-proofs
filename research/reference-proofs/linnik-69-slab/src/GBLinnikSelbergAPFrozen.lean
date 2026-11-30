import GBLinnikSelbergAPCutoffCaps
import GBLinnikSelbergAPTailAbsorb
import GBLinnikSelbergUniformMoment0
import GBLinnikSelbergFixedMoment2

open Finset
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikSelbergAPFrozen
open GBLinnikSelbergAPExplicit GBLinnikSelbergFiniteMellin
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikSelbergAPCutoffCaps

theorem shifted_AP {q N h : ℕ} [NeZero q] (hcop : h.Coprime q)
    (hGRH : rightNonvanishing) (hN : 10^22≤N) (hqN : q≤N) (hh : h≤N)
    (hshift : shift N h ≤ 101/800) :
    |(∑ n ∈ support N h, if q∣n+h then (Λ n)*weightNat N h n else 0) -
        mainMass N h/(q.totient:ℝ)| ≤
      (Czero q + 1/40)*Real.sqrt N := by
  have hn : 0<N := by omega
  have hn' : (10:ℝ)^22≤N := by exact_mod_cast hN
  have hd0 : 0≤shift N h := by unfold shift; positivity
  have hM₀ := GBLinnikSelbergUniformMoment0.uniform hd0 hshift
  have hM₂ := GBLinnikSelbergMellinMoment2Shift.uniform_of_fixed
    GBLinnikSelbergFixedMoment2.fixed_cap hd0 hshift
  have h := GBLinnikSelbergAPExplicit.shifted_AP hcop hGRH hn
    (GBLinnikSelbergAPTailAbsorb.log_large hn') hqN hh hM₀ hM₂
  exact h.trans (by linarith only [GBLinnikSelbergAPTailAbsorb.absorb hn'])

theorem shifted_AP_at_cutoff {r : Row} (hr : r∈rows)
    {q N h : ℕ} [NeZero q] (hcop : h.Coprime q)
    (hGRH : rightNonvanishing) (hN : 10^22≤N) (hqN : q≤N) (hq : q≤r.z^2)
    (hh : h≤N) (hshift : shift N h ≤ 101/800) :
    |(∑ n ∈ support N h, if q∣n+h then (Λ n)*weightNat N h n else 0) -
        mainMass N h/(q.totient:ℝ)| ≤
      (r.cap:ℝ)*Real.sqrt N := by
  exact (shifted_AP hcop hGRH hN hqN hh hshift).trans
    (mul_le_mul_of_nonneg_right (zero_cap_add hr hq) (Real.sqrt_nonneg N))

end GBLinnikSelbergAPFrozen
#print axioms GBLinnikSelbergAPFrozen.shifted_AP_at_cutoff

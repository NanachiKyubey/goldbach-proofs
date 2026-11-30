import GBLinnikMinorRationalResult

open Real MeasureTheory Set
namespace GBLinnikMinorRationalCaps
open GBLinnikMGlobPointwise GBLinnikMajorAnalyticCompletedZeros GBLinnikSlabs
open GBLinnikCircle GBLinnikPrimePower GBLinnikPaperInterface
noncomputable section

private def Row.geomOK (r : Row) : Prop := 8*r.D*r.q^2 < r.lo
private instance geomDecidable (r : Row) : Decidable r.geomOK := by unfold Row.geomOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem geom_check : rows.all (fun r => decide r.geomOK) = true := by decide +kernel

theorem row_disjoint {N : ℕ} {r : Row} (hr : r∈rows) (hlo : r.lo≤N) :
    8*((r.D:ℝ)/(N:ℝ))*(r.q:ℝ)^2<1 := by
  have hb : r.geomOK := of_decide_eq_true (List.all_eq_true.mp geom_check r hr)
  have hb' : 8*r.D*r.q^2<N := lt_of_lt_of_le (show 8*r.D*r.q^2<r.lo from hb) hlo
  have hn : (0:ℝ)<N := by exact_mod_cast (Nat.zero_le _).trans_lt hb'
  have he : 8*((r.D:ℝ)/(N:ℝ))*(r.q:ℝ)^2 = 8*(r.D:ℝ)*(r.q:ℝ)^2/(N:ℝ) := by ring
  rw [he]
  apply (div_lt_one hn).mpr
  exact_mod_cast hb'

theorem prime_minor_row_frozen (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hsl : slab N≤139)
    {r : Row} (hr : r∈rows) (hlo : r.lo≤N) (hhi : N≤r.hi) {θ : ℝ}
    (hθ : θ∈Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major r.q ((r.D:ℝ)/(N:ℝ))) :
    ‖primeSpectrum N primeLog θ‖^2/(2*E2 N) ≤ ((8000/7576:ℚ)^2*r.oldS2 : ℚ) :=
  prime_minor_row hGRH hN hsl hr hlo hhi (row_disjoint hr hlo) hθ hminor

#print axioms prime_minor_row_frozen
end
end GBLinnikMinorRationalCaps

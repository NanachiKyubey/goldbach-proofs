import GBLinnikAngularFiniteEnvelope
open Finset
namespace GBLinnikAngularFiniteRadii
open GBLinnikMajorAnalyticCompactGeometryPull

def aSet (q : ℕ) : Finset ℕ := (range q).filter (fun a => q.Coprime a)

def cutSet (Q : ℕ) : Finset ℕ :=
  (Icc 3 Q).filter (fun q => Odd q ∧ Squarefree q)

def qCharge (K d q : ℕ) : ℚ :=
  (∑ a ∈ aSet q, envQ K d q a)/((q.totient:ℚ)^2)

theorem qCharge_sound {N K d q : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hq : 3≤q) (hq' : q≤2000) (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    (∑ a ∈ aSet q, angularMean N K d q a)/((q.totient:ℝ)^2) ≤ (qCharge K d q : ℝ) := by
  unfold qCharge
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => envelope_sound hN hK hd hq hq' hC)
    (sq_nonneg _)

theorem sum_charge_sound {N K d Q : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hQ : Q≤2000) (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) (b : ℕ→ℚ)
    (hb : ∀ q∈cutSet Q, qCharge K d q ≤ b q) :
    (∑ q ∈ cutSet Q, (∑ a ∈ aSet q, angularMean N K d q a)/((q.totient:ℝ)^2)) ≤
      ((∑ q ∈ cutSet Q, b q):ℚ) := by
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact (qCharge_sound hN hK hd hl (hu.trans hQ) hC).trans ((Rat.cast_le (K:=ℝ)).mpr (hb q hq))
end GBLinnikAngularFiniteRadii

import GBLinnikWeilDecay
import GBLinnikWeilLogWeight

open MeasureTheory Set
namespace GBLinnikWeilTailCombined
open GBLinnikWeilExponentialTail GBLinnikWeilDecay GBLinnikWeilLogWeight

theorem envelope_nonneg (δ T : ℝ) : 0 ≤ envelope δ T := by
  unfold envelope
  exact div_nonneg (num_pos _ _).le (Real.sqrt_nonneg _)

theorem endpoint_upper_tail {α b c logY T : ℝ}
    (hα : 0 ≤ α) (hα' : α < Real.pi/2) (hT : 0<T) (hTα : 1 ≤ T*α)
    (hc : 0≤c) (hY : 0<logY) :
    let δ := Real.pi/2-α
    (∫ s in Ioi (0:ℝ), envelope δ (T+s)*weight b c logY (T+s)) ≤
       envelope δ T * (weight b c logY T/δ + 1/(T*logY*δ^2)) := by
  dsimp only
  refine GBLinnikWeilUpperTail.tail_bound (by linarith) hT hY
    (envelope_nonneg _ _) (weight_nonneg _ _ _ hY)
    (fun s => envelope (Real.pi/2-α) (T+s)) (fun s => weight b c logY (T+s))
    (fun _ _ => envelope_nonneg _ _) (fun _ _ => weight_nonneg _ _ _ hY) ?_ ?_
  · intro s hs
    have hαπ : α ≤ Real.pi := by linarith [Real.pi_pos]
    exact endpoint_exp_decay hα hαπ hT.le hTα hs.le
  · intro s hs
    exact weight_step hY hT hs.le hc

#print axioms endpoint_upper_tail
end GBLinnikWeilTailCombined

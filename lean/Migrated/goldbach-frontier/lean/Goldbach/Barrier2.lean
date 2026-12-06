import Goldbach.Barrier2Counting
import Goldbach.Barrier2Smooth
import Goldbach.BarrierGRH

/-! # A dilution barrier with deterministic prefix control and exact small values -/

namespace Goldbach

/-- The same weight has no Goldbach pair at `N`, has error at most `7 log N` on every
prefix, agrees with `primeLog` up to the adaptive cutoff, and satisfies the first barrier's
character and exponential estimates and the Abel summation bounds. -/
theorem dilution_barrier_exact : Barrier2Statement := by
  intro N hN
  obtain ⟨σ, hc, he⟩ := Barrier2.exists_good N hN
  exact ⟨Barrier2.weight N σ, Barrier2.weight_basic N σ, fun n => (Barrier2.weight_majorant N σ n).2,
    fun _ hy => Barrier2.weight_prefix hy σ, fun _ hn => Barrier2.weight_exact hN σ hn,
    hc, he, Barrier2.weight_smooth hN σ, Barrier2.weight_mertens hN σ⟩

/-- The new weight also yields the original GRH-strength character-sum corollary. -/
theorem dilution_barrier_exact_grh : BarrierGRHStatement := by
  apply barrier_grh_of
  intro N hN
  obtain ⟨w, hw, _, _, _, hc, he, _, _⟩ := dilution_barrier_exact N hN
  exact ⟨w, hw, hc, he⟩

end Goldbach

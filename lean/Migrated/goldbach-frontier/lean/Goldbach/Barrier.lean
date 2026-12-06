import Goldbach.BarrierHoeffding
import Goldbach.BarrierWeight
import Goldbach.BarrierDecompose
import Goldbach.BarrierTail
import Goldbach.BarrierCount
import Goldbach.BarrierMain
import Goldbach.BarrierGRH

/-!
# The dilution barrier: a no-go theorem for binary Goldbach at one `N`

Final assembly of modules B1–B5 proved against the interface statements in `Goldbach.BarrierDefs`.

For every `N ≥ 17` there is a weight `w` supported on the primes below `N`, with `0 ≤ w ≤ 3 log p`
and no pair `a + b = N` carrying weight on both members, whose character sums (every modulus up to
`N²`) and exponential sums (a `1/N³` net) differ from those of the primes by at most
`26 √(y+1) log N` on every prefix `y ≤ N`. Under GRH for Dirichlet L-functions the weight itself has
character sums of GRH strength. So no argument that uses only such statistics, and only properties
inherited by weights below `3Λ`, can prove Goldbach at `N`.
-/

namespace Goldbach

/-- **Dilution barrier.** A prime-supported weight with no Goldbach pair at `N` and the primes'
character and exponential sums to square-root accuracy. No hypothesis. -/
theorem dilution_barrier : BarrierStatement :=
  barrier_main_of barrier_weight_basic_of
    (barrier_tail_of barrier_hoeffding_of barrier_decompose_of) barrier_char_count_of

/-- **Dilution barrier under GRH.** The same weight has character sums of GRH strength. -/
theorem dilution_barrier_grh : BarrierGRHStatement :=
  barrier_grh_of dilution_barrier

end Goldbach

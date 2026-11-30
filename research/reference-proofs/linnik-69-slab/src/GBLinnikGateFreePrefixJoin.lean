import GBLinnikGateFreeRoundedPrefix
import GBLinnikPureDir7WideChecks

namespace GBLinnikGateFree

theorem roundSchedule_append {B d : ℕ} (a z : List (List ℕ)) :
    roundSchedule B d (a++z) = a.foldr (roundList d) (roundSchedule B d z) := by
  simp only [roundSchedule,List.foldr_append]

theorem checked_prefix_join {B d l m : ℕ} {v u : List ℕ} {rows a z : List (List ℕ)}
    (hrows : rows = a++z) (hc : roundSchedule B d z = u)
    (hcheck : GBLinnikPureDir7.Wide.natCmp l m (a.foldr (roundList d) u) v = true) :
    GBLinnikPureDir7.Wide.natCmp l m (roundSchedule B d rows) v = true := by
  rw [hrows,roundSchedule_append,hc]
  exact hcheck

end GBLinnikGateFree
#print axioms GBLinnikGateFree.checked_prefix_join

import GBLinnikDir14GridCache
import GBLinnikDir14MomentBound
import GBLinnikPureDir7WideChecks

namespace GBLinnikNumericASCII
open GBLinnikPureDir7.Wide (natCmp natCmp_read)

/-- Check a whole finite upper vector using a single integer comparator;
length hypotheses rule out truncation by zipWith. -/
theorem map_le_read {n : Nat} {f : Nat → Nat} {W : List Nat}
    (hW : W.length=n) (hn : natCmp 1 1 ((List.range n).map f) W=true)
    (j : Fin n) : f j.val ≤ W.getD j.val 0 := by
  have hx : j.val < ((List.range n).map f).length := by simpa using j.isLt
  have hy : j.val < W.length := hW.symm ▸ j.isLt
  have hh := natCmp_read (j:=j.val) hx hy hn
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range j.isLt,
    Option.map_some,Option.getD_some,mul_one,one_mul] using hh

end GBLinnikNumericASCII

namespace GBLinnikDir14
open GBLinnikPureDir7.Wide (natCmp)
open GBLinnikGateFree

/-- Pure integer order checking certifies directed rounding of the stored
weight vector, not numeric equality with one specific original grid. -/
theorem weightCert_of_packed_upper {B : ℕ} {t : ℚ} {p : ℚ×ℚ} {W : List ℕ} {P : List (ℚ×ℚ)}
    (hp : 0≤p.1 ∧ p.1≤1 ∧ |p.2|≤1/9)
    (hP : (List.range (2^(B+1))).map (boundsPair (2^(B+1)))=P)
    (hW : W.length=2^(B+1))
    (hUp : natCmp 1 1 (P.map (cachedCompWeight p.1 p.2 t)) W=true) :
    weightCert B t p W := by
  have hG := gridWeight_eq_cache (w:=p.1) (e:=p.2) (t:=t) hP rfl
  rw [←hG] at hUp
  exact ⟨hp,hW,fun j => GBLinnikNumericASCII.map_le_read hW hUp j⟩

end GBLinnikDir14
#print axioms GBLinnikDir14.weightCert_of_packed_upper

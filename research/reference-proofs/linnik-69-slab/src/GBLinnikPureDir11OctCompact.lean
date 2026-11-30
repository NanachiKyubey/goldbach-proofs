import GBLinnikPureDir11OctActual
import GBLinnikPureDir7WideScalar
import GBLinnikPolygonCasesAll

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikWeilExpCertificate
namespace GBLinnikPureDir7.Wide11Oct

structure ExactScalars where
  x : ℚ
  a : ℕ
  e : ℕ
  d : ℕ

def cellCheck (k : Fin 54) (n : ℕ) (r : Array Layer) (eps : Array ℚ) (v : ExactScalars) : Prop :=
  0 ≤ v.x ∧ (v.a:ℚ)/10^8 ≤ qSum (v.x/128) 24 ∧
  (M.getD k.val 0*1411)*((10^8:ℕ)^128)*(10^v.d:ℕ) ≤ v.a^128*v.e ∧
  ∀ j : Fin n, 0≤eps[j.val]! ∧
      (v.e:ℚ)/10^v.d ≤ eps[j.val]!*rateQ^(j.val+(28-n)) ∧
      v.x+(7/20:ℚ)*(j.val+(28-n):ℕ) ≤ (143/20:ℚ)*(84+(k.val:ℚ))*(r[j.val]!.hs ⟨11,by decide⟩).c

instance (k : Fin 54) (n : ℕ) (r : Array Layer) (eps : Array ℚ) (v : ExactScalars) :
    Decidable (cellCheck k n r eps v) := by unfold cellCheck; infer_instance

lemma prob11_exact : probabilityWeight (⟨11,by decide⟩ : Fin 28) = (1/1411:ℝ) := by
  norm_num [probabilityWeight,probabilityWeightQ,weightNumerators]

theorem actual_of_cell {k : Fin 54} {n : ℕ} {r : Array Layer} {eps : Array ℚ} {v : ExactScalars}
    (h : cellCheck k n r eps v) (N : ℕ) (hL : slab N=86+k.val) (j : Fin n)
    (A : ℝ) (Mset : Set ℝ) (hM : MeasurableSet Mset) :
    (volume ((Ioc (-A) (1-A) \ Mset) ∩ directionBad N r[j.val]! ⟨11,by decide⟩)).toReal
    ≤ (eps[j.val]!:ℝ) * probabilityWeight ⟨11,by decide⟩ := by
  obtain ⟨hx,hA,hK,hJ⟩ := h
  obtain ⟨hE,hE',hZ⟩ := hJ j
  apply actual_probability k N hL _ A Mset hM
  rw [prob11_exact]
  have hc := GBLinnikPureDir7.Wide.coefficient_from_exact v.d (M.getD k.val 0) v.a v.e (j.val+(28-n))
    _ _ v.x hE hE' hZ hx hA hK
  push_cast at hc
  exact hc

end GBLinnikPureDir7.Wide11Oct
#print axioms GBLinnikPureDir7.Wide11Oct.actual_of_cell

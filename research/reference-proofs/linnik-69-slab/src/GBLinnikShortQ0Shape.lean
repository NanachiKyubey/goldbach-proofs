import GBLinnikShortAxisActualShape

open Finset
noncomputable section
namespace GBLinnikShortQ0Shape
open GBLinnikShortAxisActualShape GBLinnikDirectionMomentLink GBLinnikTransfer
open GBLinnikWeights GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikPolygon.Rational

def coeffs (L : ℕ) (t : ℚ) : List ℚ :=
  t/3 :: 2*t/3 :: List.replicate (L-4) t ++ [2*t/3]

theorem coeffs_length (L : ℕ) (t : ℚ) (hL : 4≤L) :
    (coeffs L t).length=L-1 := by
  simp only [coeffs,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
  omega

theorem coeffs_nonneg_bound (L : ℕ) {t : ℚ} (h₀ : 0≤t) (h₁ : t≤54/25) :
    ∀ a∈coeffs L t, 0≤a ∧ a≤54/25 := by
  intro z hz
  simp only [coeffs,List.mem_cons,List.mem_append,List.mem_replicate,List.mem_nil_iff,or_false] at hz
  rcases hz with ((h|h|h)|h)
  · rw [h]; constructor <;> linarith
  · rw [h]; constructor <;> linarith
  · rw [h.2]; exact ⟨h₀,h₁⟩
  · rw [h]; constructor <;> linarith

theorem coeffs_entry {L : ℕ} (hL : 4≤L) (t : ℚ) (i : ℕ) (hi : i<L) :
    (coeffs L t ++ [t/3])[i]! = t*wQ L (i+1) := by
  rcases i with _|i
  · have h0 : 1≠L := by omega
    simp [coeffs,wQ,h0]
    ring
  rcases i with _|i
  · have h0 : 2≠L := by omega
    simp [coeffs,wQ,h0]
    ring
  simp only [coeffs,List.cons_append,List.getElem!_cons_succ]
  let tail : List ℚ := List.replicate (L-4) t ++ [2*t/3,t/3]
  have te : (List.replicate (L-4) t ++ [2*t/3]) ++ [t/3]=tail := by
    simp [tail,List.append_assoc]
  rw [te]
  have hi' : i+2<L := hi
  have ih : i<tail.length := by
    simp only [tail,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  by_cases hm : i < L-4
  · have hn : ¬ ((i+2+1=1) ∨ (i+2+1=L)) := by omega
    have hn' : ¬ ((i+2+1=2) ∨ (i+2+1+1=L)) := by omega
    rw [getElem!_pos tail i ih]
    change (List.replicate (L-4) t ++ [2*t/3,t/3])[i] = _
    rw [List.getElem_append_left (by simpa only [List.length_replicate] using hm),List.getElem_replicate]
    rw [wQ,ite_eq_right (by omega),ite_eq_right (by omega),mul_one]
  · have hg : L - 4 ≤ i := by omega
    rw [getElem!_pos tail i ih]
    change (List.replicate (L-4) t ++ [2*t/3,t/3])[i] = _
    rw [List.getElem_append_right (by simpa only [List.length_replicate] using hg)]
    by_cases hx : i=L-4
    · have h0 : i+3≠L := by omega
      have h1 : i+4=L := by omega
      have h2 : i+3≠1 := by omega
      have h3 : i+3≠2 := by omega
      simp only [List.length_replicate,hx,Nat.sub_self,List.getElem_cons_zero]
      rw [wQ,ite_eq_right (by omega),ite_eq_left (by omega)]
      ring
    · have hx' : i-(L-4)=1 := by omega
      have h0 : i+3=L := by omega
      simp [List.length_replicate,hx',wQ,show i.succ.succ+1=i+3 by omega,h0]
      ring

theorem signal_shape {L : ℕ} (hL : 4≤L) (t : ℚ) (x : ℝ) :
    axisSignal (t/3) 1 (coeffs L t) x = (t:ℝ)*signal L 1 0 x := by
  rw [coeffSum]
  have hlen : (coeffs L t ++ [t/3]).length=L := by
    simp only [List.length_append,List.length_singleton,coeffs_length L t hL]
    omega
  rw [hlen]
  unfold signal
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := congrArg (fun z : ℚ => (z:ℝ)) (coeffs_entry hL t i.val i.isLt)
  push_cast at he
  rw [wQ_cast] at he
  rw [he]
  unfold rawCos dirProj
  rw [cos_phase_fract,show 1+i.val=i.val+1 by omega]
  ring

theorem axisValue (N : ℕ) (r : Layer) (hL : 4≤slab N) (t : ℚ) (x : ℝ) :
    axisSignal (t/3) 1 (coeffs (slab N) t) x =
      ((t:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r 0 x := by
  have ha : ((r.hs (0:Fin 28)).a:ℝ)=1 := by
    norm_num [Layer.hs,normals]
  have hb : ((r.hs (0:Fin 28)).b:ℝ)=0 := by
    norm_num [Layer.hs,normals]
  have h := actual_projection N r (0:Fin 28) x hL
  simp only [RH.real,ha,hb] at h
  rw [signal_shape hL,←h]
  ring

#print axioms axisValue
end GBLinnikShortQ0Shape

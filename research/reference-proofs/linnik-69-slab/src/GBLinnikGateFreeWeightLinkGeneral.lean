import GBLinnikPureDir7FP
namespace GBLinnikGateFree
open GBLinnikPureDir7
def readRaw {B : ℕ} (w : List ℕ) (j : Fin (2^(B+1))) : ℕ := w.getD j.val 0
def rawCap (B : ℕ) (p q a : ℚ) (w : List ℕ) : Prop :=
  ∀ j : Fin (2^(B+1)), FP.fixedGridTransferWeight p q a (2^(B+1)) j.val ≤ readRaw w j

theorem read_range_cache {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) (w : List ℕ)
    (h : (List.range n).map f = w) : f j = w.getD j 0 := by
  have hc := congrArg (fun l : List ℕ => l.getD j 0) h
  change ((List.range n).map f).getD j 0 = w.getD j 0 at hc
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some] using hc

theorem rawCap_of_eq {B : ℕ} {p q a : ℚ} {w : List ℕ}
    (h : (List.range (2^(B+1))).map (FP.fixedGridTransferWeight p q a (2^(B+1))) = w) :
    rawCap B p q a w ∧ w.length = 2^(B+1) := by
  refine ⟨fun j => ?_, ?_⟩
  · exact le_of_eq (read_range_cache j.isLt _ _ h)
  · exact (congrArg List.length h).symm.trans (by rw [List.length_map,List.length_range])

theorem cap_fp_sound {B : ℕ} {p q a : ℚ} {w : List ℕ}
    (hB : 2 < 2^(B+1)) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    (ha : 0 ≤ a) (ha' : a ≤ 16) (h : rawCap B p q a w) :
    ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/(2:ℝ)^(B+1) ≤ x →
      x ≤ ((j.val:ℝ)+1)/(2:ℝ)^(B+1) →
      Real.exp ((a:ℝ)*((p:ℝ)*Real.cos (2*Real.pi*x)+(q:ℝ)*Real.sin (2*Real.pi*x))) ≤
        2*((readRaw w j:ℝ)/((2^60:ℕ):ℝ)) := by
  intro j x hx hx'
  have hL : FP.gridPhase (2^(B+1)) j.val ≤ 2*Real.pi*x := by
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hU : 2*Real.pi*x ≤ FP.gridPhase (2^(B+1)) (j.val+1) := by
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  have hcap := FP.fixedGridTransferWeight_sound p q hpq ha ha' hB j.isLt hL hU
  have hraw : (FP.fixedGridTransferWeight p q a (2^(B+1)) j.val:ℝ) ≤ readRaw w j := by
    exact_mod_cast h j
  have hfinal : Real.exp ((a:ℝ)*((p:ℝ)*Real.cos (2*Real.pi*x)+(q:ℝ)*Real.sin (2*Real.pi*x)))/2 ≤
      (readRaw w j:ℝ)/((2^60:ℕ):ℝ) := by
    refine hcap.trans ?_
    change (_:ℝ)/((2^60:ℕ):ℝ) ≤ _
    exact div_le_div_of_nonneg_right hraw (by positivity)
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hfinal

end GBLinnikGateFree


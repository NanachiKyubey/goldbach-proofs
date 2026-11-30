import GBLinnikPureDir7FP
import GBLinnikPureDir7RawData

open GBLinnikTransfer MeasureTheory
namespace GBLinnikPureDir7
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def p : ℚ := 12/37
def q : ℚ := 35/37
def t : ℚ := 43/5
def BScale : ℕ := 2^60

noncomputable def osc (a : ℚ) (x : ℝ) : ℝ :=
  Real.exp ((a:ℝ)*FP.dirProj (p:ℝ) (q:ℝ) (2*Real.pi*x))

noncomputable def oscillators (n : ℕ) : List (ℝ → ℝ) :=
  [osc (t/3),osc (2*t/3)] ++ List.replicate n (osc t) ++ [osc (2*t/3),osc (t/3)]

noncomputable def moment (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, orbitProduct (oscillators n) x

def rawCap (a : ℚ) (w : List ℕ) : Prop :=
  ∀ j : Fin (2^9), FP.fixedGridTransferWeight p q a 512 j.val ≤ read512 w j

private theorem osc_cont (a : ℚ) : Continuous (osc a) := by
  unfold osc FP.dirProj
  fun_prop

private theorem osc_period (a : ℚ) : Function.Periodic (osc a) 1 := by
  intro x
  unfold osc FP.dirProj
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem cap_sound {a : ℚ} {w : List ℕ} (ha : 0 ≤ a) (ha' : a ≤ 16) (h : rawCap a w) :
    Continuous (osc a) ∧ Function.Periodic (osc a) 1 ∧ (∀ x, 0 ≤ osc a x) ∧
    ∀ (j : Fin (2^9)) (x : ℝ), (j.val:ℝ)/512 ≤ x →
      x ≤ ((j.val:ℝ)+1)/512 → osc a x ≤ 2*((read512 w j:ℝ)/BScale) := by
  refine ⟨osc_cont a,osc_period a,fun _ => (Real.exp_pos _).le, ?_⟩
  intro j x hx hx'
  have hL : FP.gridPhase 512 j.val ≤ 2*Real.pi*x := by
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hU : 2*Real.pi*x ≤ FP.gridPhase 512 (j.val+1) := by
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  have hcap := FP.fixedGridTransferWeight_sound p q (by norm_num [p,q])
    ha ha' (by decide : 2<512) (show j.val<512 from j.isLt) hL hU
  have hraw : (FP.fixedGridTransferWeight p q a 512 j.val:ℝ) ≤ read512 w j := by exact_mod_cast h j
  have hfinal : osc a x/2 ≤ (read512 w j:ℝ)/BScale := by
    refine hcap.trans ?_
    change (_:ℝ)/((2^60:ℕ):ℝ) ≤ _
    unfold BScale
    exact div_le_div_of_nonneg_right hraw (by positivity)
  linarith

/-- Soundness of every representative pure Chernoff moment, independently
    of how its literal weights and product bound are checked. -/
theorem moment_certified {n U : ℕ}
    (h1 : rawCap (t/3) w1) (h2 : rawCap (2*t/3) w2) (h3 : rawCap t w3)
    (hU : (listSchedule (weights n)).sum ≤ U * BScale^(weights n).length * 512) :
    moment n ≤ U := by
  have H1 := cap_sound (by norm_num [t] : 0 ≤ t/3)
    (by norm_num [t] : t/3 ≤ 16) h1
  have H2 := cap_sound (by norm_num [t] : 0 ≤ 2*t/3)
    (by norm_num [t] : 2*t/3 ≤ 16) h2
  have H3 := cap_sound (by norm_num [t] : 0 ≤ t)
    (by norm_num [t] : t ≤ 16) h3
  unfold moment
  apply listTransfer_bound (d:=BScale) (ws:=weights n) (by decide) _ _ hU
  · intro w hw
    have e1 : w1.length=512 := by decide +kernel
    have e2 : w2.length=512 := by decide +kernel
    have e3 : w3.length=512 := by decide +kernel
    simp only [weights,List.cons_append,List.nil_append,List.mem_cons,List.mem_append,
      List.mem_replicate,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | ⟨_,h⟩ | h | h <;> subst w <;> assumption
  · unfold weights oscillators
    simp only [List.cons_append,List.nil_append]
    refine List.Forall₂.cons H1 (List.Forall₂.cons H2 ?_)
    clear hU
    induction n with
    | zero =>
      exact List.Forall₂.cons H2 (List.Forall₂.cons H1 List.Forall₂.nil)
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append]
      exact List.Forall₂.cons H3 ih

end GBLinnikPureDir7

#print axioms GBLinnikPureDir7.moment_certified

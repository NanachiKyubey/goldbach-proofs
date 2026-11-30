import GBLinnikGateFreeRawGeneral
namespace GBLinnikGateFree
open GBLinnikTransfer MeasureTheory

def scale : ℕ := 2^60
def weights (n : ℕ) (v₁ v₂ v₃ : List ℕ) : List (List ℕ) :=
  v₁ :: v₂ :: List.replicate n v₃ ++ [v₂,v₁]

noncomputable def osc (p q a : ℚ) (x : ℝ) : ℝ :=
  Real.exp ((a:ℝ)*((p:ℝ)*Real.cos (2*Real.pi*x)+(q:ℝ)*Real.sin (2*Real.pi*x)))

noncomputable def oscillators (p q t : ℚ) (n : ℕ) : List (ℝ → ℝ) :=
  [osc p q (t/3),osc p q (2*t/3)] ++ List.replicate n (osc p q t) ++ [osc p q (2*t/3),osc p q (t/3)]

noncomputable def moment (p q t : ℚ) (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, orbitProduct (oscillators p q t n) x

private theorem osc_cont (p q a : ℚ) : Continuous (osc p q a) := by
  unfold osc
  fun_prop

private theorem osc_period (p q a : ℚ) : Function.Periodic (osc p q a) 1 := by
  intro x
  unfold osc
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

def cap (B : ℕ) (p q a : ℚ) (w : List ℕ) : Prop :=
    ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/(2:ℝ)^(B+1) ≤ x →
      x ≤ ((j.val:ℝ)+1)/(2:ℝ)^(B+1) → osc p q a x ≤ 2*((readPow w j:ℝ)/scale)

private theorem cap_sound {B : ℕ} {p q a : ℚ} {w : List ℕ} (h : cap B p q a w) :
    Continuous (osc p q a) ∧ Function.Periodic (osc p q a) 1 ∧ (∀ x, 0 ≤ osc p q a x) ∧
    ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/(2:ℝ)^(B+1) ≤ x →
      x ≤ ((j.val:ℝ)+1)/(2:ℝ)^(B+1) → osc p q a x ≤ 2*((readPow w j:ℝ)/scale) :=
  ⟨osc_cont p q a,osc_period p q a,fun _ => (Real.exp_pos _).le,h⟩

/-- Abstract lists keep the analytic elaboration independent of cache size. -/
theorem moment_certified {B n U : ℕ} {p q t : ℚ} {v₁ v₂ v₃ : List ℕ}
    (h1 : cap B p q (t/3) v₁ ∧ v₁.length = 2^(B+1))
    (h2 : cap B p q (2*t/3) v₂ ∧ v₂.length = 2^(B+1))
    (h3 : cap B p q t v₃ ∧ v₃.length = 2^(B+1))
    (hU : (listSchedule B (weights n v₁ v₂ v₃)).sum ≤
      U * scale^(weights n v₁ v₂ v₃).length * 2^(B+1)) :
    moment p q t n ≤ U := by
  have H1 := cap_sound h1.1
  have H2 := cap_sound h2.1
  have H3 := cap_sound h3.1
  unfold moment
  apply listTransfer_bound (B:=B) (d:=scale) (ws:=weights n v₁ v₂ v₃) (by decide) _ _ hU
  · intro w hw
    simp only [weights,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at hw
    rcases hw with (h | h | ⟨_,h⟩) | (h | h)
    · subst w; exact h1.2
    · subst w; exact h2.2
    · subst w; exact h3.2
    · subst w; exact h2.2
    · subst w; exact h1.2
  · unfold weights oscillators
    simp only [List.cons_append,List.nil_append]
    refine List.Forall₂.cons H1 (List.Forall₂.cons H2 ?_)
    clear hU
    induction n with
    | zero => exact List.Forall₂.cons H2 (List.Forall₂.cons H1 List.Forall₂.nil)
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append]
      exact List.Forall₂.cons H3 ih

end GBLinnikGateFree


import GBLinnikDir6HighLink
import GBLinnikTransferAxisAnalytic

open Finset MeasureTheory Set
namespace GBLinnikDir6
open GBLinnikTransfer GBLinnikGateFree GBLinnikDirectionMomentLink

abbrev OscSpec := ℚ×List ℕ

noncomputable def guardedOsc (p q : ℚ) (s : ℕ) (a : ℚ) (x : ℝ) : ℝ :=
  osc p q a ((2:ℝ)^s*x)

def readSpec (e : OscSpec) (v : RunState) : ℕ := e.2.getD v.1 0

noncomputable def guardedRows (p q : ℚ) : ℕ → List OscSpec → List RunRow
  | _, [] => []
  | s, w::ws => (guardedOsc p q s w.1, fun v => (readSpec w v:ℝ)/scale) ::
    guardedRows p q (s+1) ws

private theorem guardedOsc_bound {B M s : ℕ} {p q : ℚ} {e : OscSpec}
    {x : ℝ} (hx : 0≤x) (hs : 0<s) {v : RunState}
    (hv : correctRun (B+1) M (B+1+s-1) (bitPrefix (B+1+s-1) (2*x)) v)
    (h : cap B p q e.1 e.2) :
    guardedOsc p q s e.1 x ≤ 2*((readSpec e v:ℝ)/scale) := by
  have hv' := runState_phase_window hs hx hv
  have hv0 : v.1<2^(B+1) := by
    rw [hv.1]
    exact Nat.mod_lt _ (by positivity)
  let j : Fin (2^(B+1)) := ⟨v.1,hv0⟩
  have ht := h j (Int.fract ((2:ℝ)^s*x)) hv'.1 hv'.2.le
  unfold guardedOsc osc at ht ⊢
  rw [←cos_phase_fract,←sin_phase_fract] at ht
  exact ht

private theorem good {B M s : ℕ} {p q : ℚ} {cs : List OscSpec} {x : ℝ}
    (hx : 0≤x) (hs : 0<s) (h : ∀ e∈cs, cap B p q e.1 e.2) :
    RunGood (B+1) M x s (guardedRows p q s cs) := by
  induction cs generalizing s with
  | nil => trivial
  | cons a as ih =>
    refine ⟨⟨Real.exp_nonneg _, fun v hv => ?_⟩,ih (by omega) (fun e he => h e (List.mem_cons_of_mem _ he))⟩
    exact guardedOsc_bound hx hs hv (h a (by simp))

private theorem rows_len (p q : ℚ) (s : ℕ) (cs : List OscSpec) :
    (guardedRows p q s cs).length=cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons e es ih => simp [guardedRows,ih]

private theorem rows_nonneg (p q : ℚ) (cs : List OscSpec) (s : ℕ) :
    ∀ e∈guardedRows p q s cs, ∀ v, 0≤e.2 v := by
  induction cs generalizing s with
  | nil => simp [guardedRows]
  | cons x xs ih =>
    intro e he v
    simp only [guardedRows,List.mem_cons] at he
    rcases he with (rfl|he)
    · dsimp only
      positivity
    · exact ih _ _ he _

private theorem rows_match (B M K : ℕ) (p q : ℚ) (cs : List OscSpec) (s t : ℕ) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ (q.2 j : ℝ)/scale)
      (runRows B M K s ((guardedRows p q t cs).map Prod.snd)) (runRows B M K s (cs.map readSpec)) := by
  induction cs generalizing s t with
  | nil => exact .nil
  | cons a as ih =>
    rw [guardedRows,List.map_cons,List.map_cons,runRows,runRows]
    exact .cons ⟨rfl,fun j => ⟨by positivity,le_rfl⟩⟩ (ih _ _)

noncomputable def guardedSignal (p q last : ℚ) : ℕ → List OscSpec → ℝ → ℝ
  | s, [] => fun x => (last:ℝ)*dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^s*x))
  | s, a::as => fun x => (a.1:ℝ)*dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^s*x)) +
      guardedSignal p q last (s+1) as x

private theorem signal_cont (p q last : ℚ) (s : ℕ) (cs : List OscSpec) :
    Continuous (guardedSignal p q last s cs) := by
  induction cs generalizing s with
  | nil => unfold guardedSignal dirProj; fun_prop
  | cons a as ih =>
    have h : Continuous (fun x : ℝ => (a.1:ℝ)*dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^s*x))) := by unfold dirProj; fun_prop
    exact h.add (ih _)

private theorem prod_signal (p q last : ℚ) (s : ℕ) (cs : List OscSpec) (x : ℝ) :
    runProd (guardedRows p q s cs) (fun y => (scale:ℝ)*guardedOsc p q (s+cs.length) last y) x =
      (scale:ℝ)*Real.exp (guardedSignal p q last s cs x) := by
  induction cs generalizing s with
  | nil =>
    simp [guardedRows,runProd,guardedSignal,guardedOsc,osc,dirProj]
  | cons a as ih =>
    simp only [guardedRows,runProd,List.map_cons,List.prod_cons,List.length_cons,guardedSignal]
    rw [show s+(as.length+1)=s+1+as.length by omega,mul_assoc]
    have hh := ih (s+1)
    unfold runProd at hh
    rw [hh,Real.exp_add]
    unfold guardedOsc osc dirProj
    ring

theorem guardedIntegral_bound {B M K U : ℕ} {p q : ℚ} (cs : List OscSpec) (last : OscSpec)
    (hBM : B+1≤M) (hC : ∀ e∈cs, cap B p q e.1 e.2) (hLast : cap B p q last.1 last.2)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Ico 0 1)
    (hret : ∀ x∈E, ∀ k≤K, ¬extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (hn : (∑ j∈range (2^(B+1)), guardedScheduleNat scale
      (runRows (B+1) M K 1 (cs.map readSpec)) (fun v => 2*readSpec last v) (runInit (B+1) j))
      ≤ U*scale*2^(B+1)) :
    (∫ x in E, Real.exp (guardedSignal p q last.1 1 cs x)) ≤ U := by
  let xs := guardedRows p q 1 cs
  let f := fun x => (scale:ℝ)*guardedOsc p q (1+cs.length) last.1 x
  let F := fun v => (2:ℝ)*readSpec last v
  have heq : runProd xs f = fun x => (scale:ℝ)*Real.exp (guardedSignal p q last.1 1 cs x) :=
    funext (prod_signal p q last.1 1 cs)
  have hCP : Continuous (fun x => (scale:ℝ)*Real.exp (guardedSignal p q last.1 1 cs x)) :=
    continuous_const.mul (Real.continuous_exp.comp (signal_cont p q last.1 1 cs))
  have hI : Integrable (runProd xs f) (volume.restrict E) := by
    rw [heq]
    exact (hCP.continuousOn.integrableOn_Icc : IntegrableOn _ (Icc (0:ℝ) 1) volume).mono_set
      (hsub.trans Ico_subset_Icc_self)
  have hF : ∀ x∈E, ∀ v, correctRun (B+1) M (B+1+xs.length)
      (bitPrefix (B+1+xs.length) (2*x)) v → f x≤F v := by
    intro x hx v hv
    have hEq : B+1+(1+cs.length)-1=B+1+xs.length := by rw [rows_len]; omega
    have h := guardedOsc_bound (hsub hx).1 (by omega : 0<1+cs.length) (hEq.symm ▸ hv) hLast
    have hp : (0:ℝ)<scale := by norm_num [scale]
    have hu := mul_le_mul_of_nonneg_left h hp.le
    dsimp [f,F]
    convert hu using 1
    field_simp
  have hh := runIntegral_le_int (B:=B+1) (M:=M) (K:=K) (d:=scale) (U:=U*scale) (by omega) hBM (by decide)
    xs f F (fun v => 2*readSpec last v) (cs.map readSpec) hE hsub hret hI
    (rows_nonneg p q cs 1) (fun _ => by dsimp [F]; positivity)
    (fun x hx => good (hsub hx).1 (by norm_num) hC)
    (fun _ _ => by dsimp [f,guardedOsc,osc]; positivity) hF
    (rows_match _ _ _ _ _ _ 1 1) (fun _ => by dsimp [F]; push_cast; rfl) hn
  rw [heq,integral_const_mul] at hh
  rw [Nat.cast_mul,mul_comm (U:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num [scale])

end GBLinnikDir6
#print axioms GBLinnikDir6.guardedIntegral_bound

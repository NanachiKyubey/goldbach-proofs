import GBLinnikDir14MomentBound
import GBLinnikPureDir7WideTail
open Finset
noncomputable section
namespace GBLinnikDir14
open GBLinnikTransfer GBLinnikGateFree

abbrev Grid (B : ℕ) := Fin (2^(B+1))
def Lft (B : ℕ) := nextB (B+1) false
def Rgt (B : ℕ) := nextB (B+1) true

theorem schedule_mono {σ : Type*} (l r : σ→σ) (ws : List (σ→ℝ))
    (hw : ∀ w∈ws, ∀ j, 0≤w j) (f g : σ→ℝ) (hp : ∀ j, f j≤g j) :
    ∀ j, schedule l r ws f j≤schedule l r ws g j := by
  induction ws with
  | nil => exact hp
  | cons w ws ih =>
    exact step_mono l r w _ _ (hw _ (List.mem_cons_self ..))
      (ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)))

theorem schedule_scale {σ : Type*} (l r : σ→σ) (ws : List (σ→ℝ)) (f : σ→ℝ) (a : ℝ) :
    schedule l r ws (fun i => a*f i) = fun j => a*schedule l r ws f j := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [schedule, ih]
    funext j
    unfold step
    ring

/-- Reuse one positive eigenvector regardless of the number of left/right
boundary oscillators. Every boundary row stays in its actual order. -/
theorem bounded_CW {B K n n0 : ℕ} {t : ℚ}
    (hB : 2<2^(B+1)) (ht : 0≤t) (ht' : t≤16)
    (pre post : List (List ℕ)) (w : List ℕ)
    (hW : List.Forall₂ (weightCert B t) (coeffs K) (pre++List.replicate (n+n0) w++post))
    (v : Grid B → ℝ) (lam Q : ℝ) (hl : 0≤lam)
    (hp : ∀ j, iterate (Lft B) (Rgt B) (row w) n0
        (schedule (Lft B) (Rgt B) (post.map (row (B:=B))) (fun _=>1)) j ≤ v j)
    (hs : ∀ j, step (Lft B) (Rgt B) (row w) v j ≤ lam*v j)
    (hq : (∑ j, schedule (Lft B) (Rgt B) (pre.map (row (B:=B))) v j)/(2:ℝ)^(B+1) ≤ Q) :
    ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x ≤ lam^n*Q := by
  unfold oscillators
  generalize hc : coeffs K=cs at hW ⊢
  generalize hw : pre++List.replicate (n+n0) w++post=ws at hW
  have hcert : List.Forall₂ (fun g (u : Grid B→ℝ) =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x,0≤g x) ∧ (∀ j,0≤u j) ∧
       ∀ j x, (j.val:ℝ)/2^(B+1)≤x → x≤((j.val:ℝ)+1)/2^(B+1) → g x≤2*u j)
      (cs.map (osc t)) (ws.map (row (B:=B))) := by
    clear hc hw hp hs hq
    induction hW with
    | nil => exact List.Forall₂.nil
    | cons h g ih =>
      obtain ⟨a,b,c,d⟩ := osc_cert hB ht ht' h
      exact List.Forall₂.cons ⟨a,b,c,fun j => by unfold row; positivity,d⟩ ih
  have h0 := orbitIntegral_le hcert
  refine h0.trans ?_
  rw [←hw]
  simp only [List.map_append,List.map_replicate, schedule_append,schedule_rep]
  let l := Lft B
  let r := Rgt B
  let P := pre.map (row (B:=B))
  let v0 := schedule l r (post.map (row (B:=B))) (fun _ => 1)
  change (∑ j, schedule l r P (iterate l r (row w) (n+n0) v0) j)/(2:ℝ)^(B+1) ≤ _
  have hnonneg (u : Grid B→ℝ) (hu : u∈P) (j : Grid B) : 0≤u j := by
    obtain ⟨W,_,rfl⟩ := List.mem_map.mp hu
    unfold row
    positivity
  have hh := pureTail_observable l r (row w) v0 v n0 lam hl (fun j => by unfold row; positivity)
    hp hs (fun f => ∑ j, schedule l r P f j)
    (fun f g h => sum_le_sum fun j _ => schedule_mono l r P hnonneg f g h j)
    (fun a g _ => by rw [schedule_scale,←mul_sum]) n
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq (pow_nonneg hl _))

end GBLinnikDir14
#print axioms GBLinnikDir14.bounded_CW

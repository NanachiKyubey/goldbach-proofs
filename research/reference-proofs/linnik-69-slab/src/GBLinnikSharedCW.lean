import GBLinnikDir14CWLoad
open Finset
noncomputable section
namespace GBLinnikSharedCW
open GBLinnikTransfer GBLinnikGateFree GBLinnikDir14
open GBLinnikPureDir7.Wide (natCmp natCmp_read)

def OrbitDominated (B : ℕ) (g : ℝ→ℝ) (u : Grid B→ℝ) : Prop :=
  Continuous g ∧ Function.Periodic g 1 ∧ (∀ x,0≤g x) ∧ (∀ j,0≤u j) ∧
    ∀ j x, (j.val:ℝ)/2^(B+1)≤x → x≤((j.val:ℝ)+1)/2^(B+1) → g x≤2*u j

theorem bounded_CW {B n n0 : ℕ} (fs : List (ℝ→ℝ))
    (pre post : List (List ℕ)) (w : List ℕ)
    (hW : List.Forall₂ (OrbitDominated B) fs ((pre++List.replicate (n+n0) w++post).map (row (B:=B))))
    (v : Grid B → ℝ) (lam Q : ℝ) (hl : 0≤lam)
    (hp : ∀ j, iterate (Lft B) (Rgt B) (row w) n0
        (schedule (Lft B) (Rgt B) (post.map (row (B:=B))) (fun _=>1)) j ≤ v j)
    (hs : ∀ j, step (Lft B) (Rgt B) (row w) v j ≤ lam*v j)
    (hq : (∑ j, schedule (Lft B) (Rgt B) (pre.map (row (B:=B))) v j)/(2:ℝ)^(B+1) ≤ Q) :
    ∫ x in (0:ℝ)..1, orbitProduct fs x ≤ lam^n*Q := by
  have h0 := orbitIntegral_le (show List.Forall₂ _ _ _ from hW)
  refine h0.trans ?_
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

theorem bounded_CW_of_nat {B n n0 : ℕ} (fs : List (ℝ→ℝ))
    (pre post : List (List ℕ)) (w V : List ℕ)
    (hW : List.Forall₂ (OrbitDominated B) fs ((pre++List.replicate (n+n0) w++post).map (row (B:=B))))
    (hlp : ∀ u∈pre, u.length=2^(B+1)) (hlq : ∀ u∈post, u.length=2^(B+1))
    (hlw : w.length=2^(B+1)) (hlv : V.length=2^(B+1))
    (μN μD lamN lamD Q0 beta : ℕ) (hμD : 0<μD) (hlamD : 0<lamD)
    (hP : natCmp μD (μN*scale^(n0+post.length)) (listSchedule B (List.replicate n0 w++post)) V=true)
    (hEig : natCmp lamD (lamN*scale) (listStep w V) V=true)
    (hQ : (pre.foldr listStep V).sum ≤ Q0*scale^pre.length*2^(B+1))
    (hb : μN*Q0≤μD*beta) :
    ∫ x in (0:ℝ)..1, orbitProduct fs x ≤ ((lamN:ℝ)/lamD)^n*beta := by
  let μ : ℝ := (μN:ℝ)/μD
  let lam : ℝ := (lamN:ℝ)/lamD
  let v₀ : Grid B→ℝ := fun j => (readPow V j:ℝ)
  let v : Grid B→ℝ := fun j => μ*v₀ j
  have hdR : 0<(scale:ℝ) := by norm_num [scale]
  have hμR : 0<(μD:ℝ) := by exact_mod_cast hμD
  have hlamR : 0<(lamD:ℝ) := by exact_mod_cast hlamD
  have hμ : 0≤μ := by unfold μ; positivity
  have hlam : 0≤lam := by unfold lam; positivity
  have hPrefix : ∀ j, iterate (Lft B) (Rgt B) (row w) n0
        (schedule (Lft B) (Rgt B) (post.map (row (B:=B))) (fun _=>1)) j ≤ v j := by
    intro j
    let xs := List.replicate n0 w ++ post
    have hxs : ∀ u∈xs, u.length=2^(B+1) := by
      intro u hu
      rcases List.mem_append.mp hu with h|h
      · rw [(List.mem_replicate.mp h).2]; exact hlw
      · exact hlq u h
    have hsize : (listSchedule B xs).length=2^(B+1) := listSchedule_length hxs
    have hcomp := natCmp_read (by rw [hsize]; exact j.isLt) (by rw [hlv]; exact j.isLt) hP
    have hcast := (Nat.cast_le (α:=ℝ)).mpr hcomp
    have hx := listSchedule_cast hxs hdR.ne' j
    change schedule (Lft B) (Rgt B) (xs.map (row (B:=B))) (fun _=>1) j = _ at hx
    have he : xs.length=n0+post.length := by simp [xs]
    rw [he] at hx
    simp only [xs,List.map_append,List.map_replicate,schedule_append,schedule_rep] at hx
    rw [hx]
    apply (div_le_iff₀ (pow_pos hdR _)).mpr
    unfold v μ v₀
    rw [show (μN:ℝ)/μD * (readPow V j:ℝ)*(scale:ℝ)^(n0+post.length) =
        ((μN:ℝ)*(scale:ℝ)^(n0+post.length)*(readPow V j:ℝ))/μD by ring]
    apply (le_div_iff₀ hμR).mpr
    simpa [readPow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hcast
  have hEig' (j : Grid B) : step (Lft B) (Rgt B) (row w) v j ≤ lam*v j := by
    have hcomp := natCmp_read
      (by rw [listStep_length w V hlw hlv]; exact j.isLt) (by rw [hlv]; exact j.isLt) hEig
    have hc := (Nat.cast_le (α:=ℝ)).mpr hcomp
    have ha : step (Lft B) (Rgt B) (row w) v₀ j ≤ lam*v₀ j := by
      have hx := fold_apply [w] V (by intro u hu; simpa using (List.mem_singleton.mp hu) ▸ hlw) hlv j
      simp only [List.map_cons,List.map_nil,schedule,List.foldr_cons,List.foldr_nil,List.length_cons,
        List.length_nil,zero_add,pow_one] at hx
      change step (Lft B) (Rgt B) (row w) v₀ j = _ at hx
      rw [hx]
      unfold lam v₀
      rw [div_mul_eq_mul_div]
      exact (div_le_div_iff₀ hdR hlamR).mpr
        (by simpa [readPow,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using hc)
    have he : step (Lft B) (Rgt B) (row w) v j =
        μ*step (Lft B) (Rgt B) (row w) v₀ j := by unfold step v; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left ha hμ).trans_eq (by unfold v; ring)
  have hAvg0 : (∑ j, schedule (Lft B) (Rgt B) (pre.map (row (B:=B))) v₀ j)/(2:ℝ)^(B+1)≤Q0 := by
    have hs (j : Grid B) := fold_apply pre V hlp hlv j
    simp_rw [show v₀ = (fun j : Grid B => (readPow V j:ℝ)) from rfl,hs]
    rw [←sum_div,←Nat.cast_sum,readPow_sum _ (fold_len pre V hlp hlv),div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hQ :
      (pre.foldr listStep V).sum ≤ Q0*(scale^pre.length*2^(B+1)))
  have hAvg : (∑ j, schedule (Lft B) (Rgt B) (pre.map (row (B:=B))) v j)/(2:ℝ)^(B+1)≤(beta:ℝ) := by
    change (∑ j, schedule (Lft B) (Rgt B) (pre.map (row (B:=B))) (fun j=>μ*v₀ j) j)/(2:ℝ)^(B+1)≤_
    rw [schedule_scale,←mul_sum,mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left hAvg0 hμ).trans
    unfold μ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hμR).mpr
    exact_mod_cast (show μN*Q0≤beta*μD by simpa only [Nat.mul_comm beta μD] using hb)
  exact bounded_CW fs pre post w hW v lam beta hlam hPrefix hEig' hAvg

end GBLinnikSharedCW

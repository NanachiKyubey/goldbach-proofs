import GBLinnikGatedAxisWide
import GBLinnikGatedFastHalf
import GBLinnikGatedAxisHalfLink

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikGatedAxisWide
open GBLinnikTransfer GBLinnikGatedFast

theorem weight_mirror (a : ℚ) {H j : ℕ} (hj : j<2*H) :
    wideWeightI a H (2*H-1-j) = wideWeightI a H j := by
  have ha : 2*H-(2*H-1-j)-1=j := by omega
  have hb : 2*H-1-j=2*H-j-1 := by omega
  have he : axisPhase H (2*H-1-j) = axisPhase H j := by
    unfold axisPhase
    rw [ha,hb,min_comm]
  simp only [wideWeightI,axisCapQ,he]

def wideHalf (B : ℕ) (a : ℚ) : List ℕ := (List.range (2^B)).map (wideWeightI a (2^B))

theorem wideHalf_len (B : ℕ) (a : ℚ) : (wideHalf B a).length=2^B := by
  simp only [wideHalf,List.length_map,List.length_range]

theorem wideHalf_mirror (H : ℕ) (a : ℚ) :
    ((List.range (2*H)).map (wideWeightI a H)) =
      mirrorList ((List.range H).map (wideWeightI a H)) := by
  let f := wideWeightI a H
  let A := (List.range (2*H)).map f
  let b := (List.range H).map f
  have hLa : A.length=2*H := by simp [A]
  have hLb : b.length=H := by simp [b]
  have hL : (mirrorList b).length=2*H := by rw [mirrorList_length,hLb]
  change A=mirrorList b
  apply List.ext_getElem (hLa.trans hL.symm)
  intro i hi hi'
  have hiN : i<2*H := by simpa only [hLa] using hi
  rw [←List.getD_eq_getElem _ _ hi,←List.getD_eq_getElem _ _ hi']
  have hval : A.getD i 0 = f i := range_map_getD _ _ _ hiN
  rw [hval]
  by_cases hj : i<H
  · rw [mirror_head _ (by simpa only [hLb] using hj)]
    exact (range_map_getD _ _ _ hj).symm
  · let k := 2*H-1-i
    have hk : k<H := by unfold k; omega
    have hindex : 2*b.length-1-k=i := by rw [hLb]; unfold k; omega
    have he := mirror_end b (j:=k) (by simpa only [hLb] using hk)
    rw [hindex] at he
    rw [he]
    have hw : b.getD k 0 = f k := range_map_getD _ _ _ hk
    rw [hw]
    exact (weight_mirror a hiN).symm

def wideFull (B : ℕ) (a : ℚ) : List ℕ := mirrorList (wideHalf B a)

theorem wideFull_get {B : ℕ} (a : ℚ) {j : ℕ} (h : j<2^(B+1)) :
    (wideFull B a).getD j 0 = wideWeightI a (2^B) j := by
  unfold wideFull wideHalf
  rw [←wideHalf_mirror]
  apply range_map_getD
  simpa only [pow_succ,mul_comm (2^B) 2] using h

theorem guard_scale {σ : Type*} (xs : List (Guards σ × (σ→ℝ))) (f : σ→ℝ)
    (c : ℝ) (v : σ) :
    guardedSchedule xs (fun j => c*f j) v = c*guardedSchedule xs f v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨G,w⟩ := x
    simp only [guardedSchedule]
    cases h₁ : G.left v <;> cases h₂ : G.right v <;>
      simp [orZero,h₁,h₂,ih] <;> ring

theorem scaled_nat {σ : Type*} (d : ℕ) (hd : 0<d)
    {xs : List (Guards σ × (σ→ℝ))} {ys : List (Guards σ × (σ→ℕ))}
    {f : σ→ℝ} {F : σ→ℕ}
    (h : List.Forall₂ (fun p q => p.1=q.1 ∧ ∀ j,0≤p.2 j ∧ p.2 j≤(q.2 j:ℝ)/d) xs ys)
    (hf : ∀ j, f j≤(F j:ℝ)/d) (v : σ) :
    guardedSchedule xs f v ≤ (guardedScheduleNat d ys F v:ℝ)/d := by
  have he : (0:ℝ)<d := by exact_mod_cast hd
  apply (le_div_iff₀ he).2
  rw [mul_comm,←guard_scale]
  exact guarded_le_nat d hd h
    (fun j => by rw [mul_comm]; exact (le_div_iff₀ he).mp (hf j)) v

#print axioms scaled_nat

theorem guarded_nat_valid {σ : Type*} (d : ℕ) (hd : 0<d) (V : σ→Prop)
    {xs : List (Guards σ × (σ→ℝ))} {ys : List (Guards σ × (σ→ℕ))}
    {f : σ→ℝ} {F : σ→ℕ}
    (h : List.Forall₂ (fun p q => p.1=q.1 ∧ ∀ j,V j→0≤p.2 j ∧ p.2 j≤(q.2 j:ℝ)/d) xs ys)
    (hc : ∀ p∈xs, ∀ j k, V j → p.1.left j=some k ∨ p.1.right j=some k → V k)
    (hf : ∀ j,V j→f j≤F j) (v : σ) (hv : V v) :
    guardedSchedule xs f v ≤ guardedScheduleNat d ys F v := by
  induction h generalizing v with
  | nil => exact hf _ hv
  | @cons p q xs ys hp hxy ih =>
    rcases p with ⟨G,w⟩
    rcases q with ⟨D,W⟩
    have he : G=D := hp.1
    subst D
    have hsub : ∀ p∈xs, ∀ j k, V j→p.1.left j=some k ∨ p.1.right j=some k→V k :=
      fun p hp => hc p (by simp [hp])
    rw [guardedSchedule,guardedScheduleNat]
    have ho (o : Option σ) (hx : ∀ k,o=some k→V k) :
        orZero (guardedSchedule xs f) o ≤ ((orZero (guardedScheduleNat d ys F) o : ℕ):ℝ) := by
      cases o with
      | none => norm_num [orZero]
      | some j => exact ih hsub _ (hx j rfl)
    have hl := ho (G.left v) (fun k hk => hc (G,w) (by simp) _ _ hv (Or.inl hk))
    have hr := ho (G.right v) (fun k hk => hc (G,w) (by simp) _ _ hv (Or.inr hk))
    have hu := (mul_le_mul_of_nonneg_left (add_le_add hl hr) (hp.2 v hv).1).trans
      (mul_le_mul_of_nonneg_right (hp.2 v hv).2 (by positivity))
    refine hu.trans ?_
    rw [div_mul_eq_mul_div]
    exact_mod_cast div_le_ceilDiv
      (W v*(orZero (guardedScheduleNat d ys F) (G.left v) +
        orZero (guardedScheduleNat d ys F) (G.right v))) d hd

theorem axis_nat_bound (B M K : ℕ) (cs : List ℚ) (last : ℚ) (v : RunState)
    (hv : tableValid (B+1) (M-(B+1)+1) v) :
  guardedSchedule (runRows (B+1) M K 1 (cs.map (win B))) (fun v => 2*win B last v) v ≤
    (guardedScheduleNat axisScale (runRows (B+1) M K 1
      ((cs.map (wideFull B)).map (fun w v => w.getD v.1 0)))
      (fun v => ((wideFull B last).map (2*·)).getD v.1 0) v : ℝ)/axisScale := by
  let bs := B+1
  let R := M-bs+1
  let V := tableValid bs R
  have hd : (0:ℝ)<axisScale := by norm_num [axisScale]
  have hRows (s : ℕ) :
      List.Forall₂ (fun (p : Guards RunState × (RunState→ℝ)) (q : Guards RunState × (RunState→ℕ)) =>
        p.1=q.1 ∧ ∀ j : RunState,V j→0≤p.2 j ∧ p.2 j≤(q.2 j:ℝ)/axisScale)
      (runRows bs M K s (cs.map (win B)))
      (runRows bs M K s ((cs.map (wideFull B)).map (fun w v => w.getD v.1 0))) := by
    induction cs generalizing s with
    | nil => exact .nil
    | cons a as ih =>
      simp only [List.map_cons,runRows]
      refine .cons ⟨rfl,fun j hj => ?_⟩ (ih _)
      dsimp only [win]
      rw [wideFull_get a hj.1]
      exact ⟨by positivity,le_rfl⟩
  have hC (p : Guards RunState × (RunState→ℝ))
      (hp : p∈runRows bs M K 1 (cs.map (win B))) (j k : RunState) (hj : V j)
      (hk : p.1.left j=some k ∨ p.1.right j=some k) : V k :=
    (GBLinnikGatedForward.mem_runSet).mp (GBLinnikGatedForward.rows_closed bs M K 1 _ p hp
      j ((GBLinnikGatedForward.mem_runSet).mpr hj) k hk)
  apply (le_div_iff₀ hd).2
  rw [mul_comm,←guard_scale]
  refine guarded_nat_valid axisScale (by norm_num [axisScale]) V (hRows 1) hC ?_ v hv
  intro j hj
  have hjL : j.1 < (wideFull B last).length := by
    unfold wideFull
    rw [mirrorList_length,wideHalf_len,←show (2:ℕ)^(B+1)=2*2^B by rw [pow_succ,mul_comm]]
    exact hj.1
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hjL),
    List.getElem_map,←List.getD_eq_getElem _ _ hjL,wideFull_get _ hj.1]
  unfold win
  push_cast
  field_simp
  exact le_rfl

theorem fast_sum_match {B R : ℕ} {u : Fast} {F : RunState→ℕ} (hu : u.valid B R F) :
    u.main.sum = ∑ j∈range (2^B), F (runInit B j) := by
  have h1 : List.ofFn (fun j : Fin (2^B) => u.main.getD j.val 0) = u.main := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,hu.1]
    · intro j hj hk
      rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hk]
  rw [←h1,List.sum_ofFn,Fin.sum_univ_eq_sum_range (fun j => u.main.getD j 0) (2^B)]
  apply sum_congr rfl
  exact fun j hj => hu.2.1 j (mem_range.mp hj)

theorem wide_half_integral {B M K : ℕ} (hB : 1≤B) (hM : B+1≤M)
    (cs : List ℚ) (last : ℚ) (hc : ∀ a∈cs,0≤a ∧ a≤54/25)
    (hl : 0≤last ∧ last≤54/25)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Ico 0 1)
    (hret : ∀ x∈E, ∀ k≤K, ¬ extremeCylinder M (Int.fract ((2:ℝ)^k*x))) :
    let R := M-(B+1)+1
    let seed := Half.ofList R ((wideHalf B last).map (2*·))
    let total := 2*(Half.backward R axisScale K 1 (cs.map (wideHalf B)) seed).main.sum
    (∫ x in E, Real.exp (axisSignal last 1 cs x)) ≤ (total:ℝ)/((axisScale:ℝ)*(2:ℝ)^(B+1)) := by
  intro R seed total
  let B' := B+1
  let ws := cs.map (wideHalf B)
  let fullSeed := (wideFull B last).map (2*·)
  have hp : (2:ℕ)^(B+1)=2*2^B := by rw [pow_succ,mul_comm]
  have hp' : 0<(2:ℕ)^B := by positivity
  have h2 : 2≤(2:ℕ)^B := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B≠0)
    rw [pow_succ]
    have q : 0<(2:ℕ)^b := by positivity
    omega
  have he : (2:ℕ)^B%2=0 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B≠0)
    simp [pow_succ]
  have hL : seed.main.length=2^B := by simp [seed,Half.ofList,wideHalf_len]
  have hW : ∀ w∈ws,w.length=2^B := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact wideHalf_len B a
  have hi : seed.inflate=Fast.ofList R fullSeed := by
    unfold seed fullSeed wideFull
    rw [Half.ofList_inflate _ _ (by simp [wideHalf_len,hp']),mirrorList_map]
  have hmap : ws.map mirrorList = cs.map (wideFull B) := by
    unfold ws wideFull
    rw [List.map_map]
    rfl
  have hnum : total = (Fast.backward (2^(B+1)) R axisScale K 1 (cs.map (wideFull B))
      (Fast.ofList R fullSeed)).main.sum := by
    unfold total
    rw [backward_sum_inflate 1 ws seed h2 he hL hW,←hp,hmap,hi]
  have hn : fullSeed.length=2^(B+1) := by
    simp [fullSeed,wideFull,mirrorList_length,wideHalf_len,hp]
  have hws : ∀ w∈cs.map (wideFull B),w.length=2^(B+1) := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    simp [wideFull,mirrorList_length,wideHalf_len,hp]
  rw [hnum,fast_sum_match (Fast.backward_valid (B:=B) (M:=M) (d:=axisScale) (K:=K) 1
    (cs.map (wideFull B)) fullSeed hn hws),Nat.cast_sum]
  have H := wide_restricted_integral hM cs last hc hl hE hsub hret
  refine H.trans ?_
  rw [←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_div]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hv : tableValid (B+1) R (runInit (B+1) j) := by
    unfold runInit
    refine ⟨hj',?_,fun a => by simp [a]⟩
    split <;> (unfold R; omega)
  exact axis_nat_bound B M K cs last _ hv

#print axioms wide_half_integral
end GBLinnikGatedAxisWide

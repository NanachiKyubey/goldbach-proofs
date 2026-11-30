import GBLinnikPureDir7WideTail
import GBLinnikPureDir8WideWitness

open Finset GBLinnikTransfer GBLinnikGateFree
namespace GBLinnikPureDir7.Wide8

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
abbrev I := Fin (2^(9+1))
def l := nextB 10 false
def r := nextB 10 true
noncomputable def mu : ℝ := (muNum:ℝ)/muDen
noncomputable def lam : ℝ := (lambdaNum:ℝ)/lambdaDen
noncomputable def vr (i : I) : ℝ := (readPow V i : ℝ)
noncomputable def vc (i : I) : ℝ := mu * vr i
noncomputable def Q : ℝ := mu * (Qv:ℝ)
lemma hd : (0:ℝ) < d := by norm_num [d]
lemma hmd : (0:ℝ) < muDen := by norm_num [muDen]
lemma hld : (0:ℝ) < lambdaDen := by norm_num [lambdaDen]
lemma hmu : 0≤mu := by unfold mu; positivity
lemma hlam : 0≤lam := by unfold lam; positivity
lemma hdScale : scale = d := rfl

lemma checkedPrefixLength : ∀ w ∈ prefixRows, w.length = 2^(9+1) := by
  intro w hw
  simp only [prefixRows,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with ⟨_,rfl⟩ | rfl | rfl
  · exact lenW3
  · exact lenW2
  · exact lenW1

lemma checkedPrefixLength' : prefixRows.length = n0+2 := by
  simp [prefixRows]

lemma prefReal (j : I) : 
    iterate l r (row W3) n0 (step l r (row W2) (step l r (row W1) (fun _=>1))) j ≤ vc j := by
  have hj : j.val < (GBLinnikGateFree.listSchedule 9 prefixRows).length := by
    rw [GBLinnikGateFree.listSchedule_length (B:=9) checkedPrefixLength]
    exact j.isLt
  have hj' : j.val < V.length := by rw [lenV]; exact j.isLt
  have h := GBLinnikPureDir7.Wide.natCmp_read hj hj' hPrefix
  have hc := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_pow] at hc
  have hCast := GBLinnikGateFree.listSchedule_cast (B:=9) checkedPrefixLength hd.ne' j
  have hs :
    schedule l r (prefixRows.map (fun w i => (readPow w i:ℝ)/d)) (fun _ => 1) j =
    iterate l r (row W3) n0 (step l r (row W2) (step l r (row W1) (fun _=>1))) j := by
    simp only [prefixRows,List.map_append,List.map_replicate,List.map_cons,List.map_nil,schedule_append,schedule_rep,schedule]
    rfl
  change schedule l r (prefixRows.map (fun w i => (readPow w i:ℝ)/d)) (fun _ => 1) j = _ at hCast
  rw [hs,checkedPrefixLength'] at hCast
  rw [hCast]
  unfold vc vr mu readPow
  apply (div_le_iff₀ (pow_pos hd _)).mpr
  rw [show (muNum:ℝ)/muDen * (V.getD j.val 0:ℝ) * (d:ℝ)^(n0+2) =
      (muNum:ℝ)*((d:ℝ)^(n0+2))*(V.getD j.val 0:ℝ)/muDen by ring]
  apply (le_div_iff₀ hmd).mpr
  exact hc

lemma step_read {a b : List ℕ} (ha : a.length=1024) (hb : b.length=1024)
    (e : ℝ) (he : e ≠ 0) (j : I) :
    step l r (row a) (fun i : I => (readPow b i:ℝ)/e) j =
      (readPow (GBLinnikGateFree.listStep a b) j:ℝ) / ((d:ℝ)*e) := by
  rw [readPow_listStep a b ha hb j]
  simp only [step,row,hdScale,Nat.cast_mul,Nat.cast_add,l,r]
  field_simp [hd.ne', he]

lemma eigRealUnscaled (j : I) : step l r (row W3) vr j ≤ lam*vr j := by
  have h := GBLinnikPureDir7.Wide.natCmp_read
    (by rw [GBLinnikGateFree.listStep_length (B:=9) W3 V lenW3 lenV]; exact j.isLt)
    (by rw [lenV]; exact j.isLt) hEig
  have hc := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul] at hc
  have hs := step_read lenW3 lenV 1 one_ne_zero j
  simp only [div_one,mul_one] at hs
  change step l r (row W3) (fun i => (readPow V i:ℝ)) j ≤ _
  rw [hs]
  unfold lam vr readPow
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff₀ hd hld).mpr (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hc)

lemma eigReal (j : I) : step l r (row W3) vc j ≤ lam*vc j := by
  have hs : step l r (row W3) vc j = mu*step l r (row W3) vr j := by unfold vc step; ring
  rw [hs,vc,mul_left_comm lam]
  exact mul_le_mul_of_nonneg_left (eigRealUnscaled j) hmu

lemma outerRealUnscaled :
    (∑ j, step l r (row W1) (step l r (row W2) vr) j) /(2:ℝ)^10 ≤ Qv := by
  have h₁ : (GBLinnikGateFree.listStep W2 V).length = 1024 :=
    GBLinnikGateFree.listStep_length (B:=9) W2 V lenW2 lenV
  have h₂ : (GBLinnikGateFree.listStep W1 (GBLinnikGateFree.listStep W2 V)).length = 1024 :=
    GBLinnikGateFree.listStep_length (B:=9) _ _ lenW1 h₁
  have hs : step l r (row W2) vr = fun j : I =>
      (readPow (GBLinnikGateFree.listStep W2 V) j:ℝ)/d := by
    funext j
    change step l r (row W2) (fun i : I => (readPow V i:ℝ)) j = _
    simpa only [div_one,mul_one] using step_read lenW2 lenV 1 one_ne_zero j
  rw [hs]
  simp_rw [step_read lenW1 h₁ _ hd.ne']
  rw [← Finset.sum_div,← Nat.cast_sum,readPow_sum _ h₂,div_div]
  apply (div_le_iff₀ (mul_pos (mul_pos hd hd) (by positivity))).mpr
  have hc := (Nat.cast_le (α:=ℝ)).mpr hOuter
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [pow_two] at hc
  simpa only [mul_assoc,show (2:ℝ)^10=1024 by norm_num] using hc

lemma outerReal : (∑ j, step l r (row W1) (step l r (row W2) vc) j) /(2:ℝ)^10 ≤ Q := by
  have hh (w : List ℕ) (f : I→ℝ) (j : I) :
      step l r (row w) (fun i => mu*f i) j = mu*step l r (row w) f j := by unfold step; ring
  have he : step l r (row W2) vc = fun j => mu*step l r (row W2) vr j := funext (hh W2 vr)
  simp_rw [he,hh,← Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left outerRealUnscaled hmu

theorem cwMoment (n : ℕ) (h1 : cap 9 (7/25) (24/25) (10/3) W1)
    (h2 : cap 9 (7/25) (24/25) (2*10/3) W2)
    (h3 : cap 9 (7/25) (24/25) 10 W3) :
    GBLinnikGateFree.moment (7/25) (24/25) 10 (n+n0) ≤ lam^n*Q :=
  moment_le_cw h1 h2 h3 hlam prefReal eigReal outerReal

end GBLinnikPureDir7.Wide8
#print axioms GBLinnikPureDir7.Wide8.cwMoment

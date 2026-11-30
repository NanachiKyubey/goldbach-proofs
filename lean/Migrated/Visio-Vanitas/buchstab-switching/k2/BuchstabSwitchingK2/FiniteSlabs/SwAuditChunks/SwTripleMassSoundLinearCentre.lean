import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundCentre
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStripsA
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

private def centreTick (c : FiniteCellCert) : ℤ :=
  ((⟨(LOG2_LO22/10000 : ℕ),SW18_NAT⟩ : RatQ).div ⟨c.bNum,c.bDen⟩).to18Lo

private theorem linearCentre_spec (c : FiniteCellCert) (eval : ℕ → RatQ × ProfOut)
    (K f fq lq cut : ℕ) (inc : Bool) {ctr : ℤ}
    (hc : groupCentreFromProfsRounded c (eval 0 :: (List.range' 1 K).map eval) f fq lq cut inc =
      (true,ctr)) :
    let s0 := groupSharpFromProfRounded (eval 0).2 f fq lq cut inc
    let scores := (List.range' 1 K).map (fun i => scaledProfileCentre f fq lq cut inc (eval i))
    (∀ i ≤ K, (eval i).2.ok = true) ∧ (∀ s ∈ scores, s ≤ s0) ∧
    ctr = ((s0 - mulLoN (centreTick c).toNat (scores.map (s0 - ·)).sum : ℕ) : ℤ) := by
  intro s0 scores
  cases K with
  | zero =>
    have h : ((eval 0).2.ok, (s0:ℤ)) = (true,ctr) := hc
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have he : i = 0 := by omega
      rw [he]; exact congrArg Prod.fst h
    · simp [scores]
    · simpa [scores,mulLoN] using (congrArg Prod.snd h).symm
  | succ n =>
    let ps := (List.range' 1 (n+1)).map eval
    let r := groupCentreFromProfsRounded.checkRest f fq lq cut inc s0 ps (eval 0).2.ok 0
    have h : (r.1 && bleInt 0 (centreTick c), ((s0-mulLoN (centreTick c).toNat r.2 : ℕ):ℤ)) = (true,ctr) := hc
    have hr : r.1 = true := ((Bool.and_eq_true _ _).mp (congrArg Prod.fst h)).1
    obtain ⟨hh,ht⟩ := checkRestRounded_spec f fq lq cut inc s0 ps (eval 0).2.ok 0
    obtain ⟨h0,hs⟩ := hh.mp hr
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases hi0 : i=0
      · simpa only [hi0] using h0
      · exact (hs (eval i) (List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨by omega, by omega⟩,rfl⟩)).1
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact (hs (eval i) (List.mem_map.mpr ⟨i,hi,rfl⟩)).2
    · have hv : r.2 = (scores.map (s0 - ·)).sum := by simpa only [ps,scores,List.map_map,Function.comp_def,Nat.zero_add] using ht
      have he := congrArg Prod.snd h
      change ((s0-mulLoN (centreTick c).toNat r.2 : ℕ):ℤ) = ctr at he
      rw [hv] at he
      exact he.symm

theorem linearCentre_ok (c : FiniteCellCert) (eval : ℕ → RatQ × ProfOut)
    (K f fq lq cut : ℕ) (inc : Bool) {ctr : ℤ}
    (hc : groupCentreFromProfsRounded c (eval 0 :: (List.range' 1 K).map eval) f fq lq cut inc =
      (true,ctr)) : (∀ i ≤ K, (eval i).2.ok = true) ∧ 0 ≤ ctr := by
  obtain ⟨hok,_,hv⟩ := linearCentre_spec c eval K f fq lq cut inc hc
  exact ⟨hok,hv ▸ Int.natCast_nonneg _⟩

private theorem range_map_sum (g : ℕ → ℝ) (a n : ℕ) :
    ((List.range' a n).map g).sum = ∑ i ∈ Finset.range n, g (a+i) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.sum_cons,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm (g a)]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by congr 1; omega)

theorem linearCentre_weighted_le (c : FiniteCellCert) (eval : ℕ → RatQ × ProfOut)
    (K f fq lq cut : ℕ) (inc : Bool) {ctr : ℤ} {L : ℝ} (A : ℕ → ℝ)
    (hc : groupCentreFromProfsRounded c (eval 0 :: (List.range' 1 K).map eval) f fq lq cut inc =
      (true,ctr))
    (hbW : 0 < c.bDen) (hL : 0 < L) (hLb : L ≤ (⟨c.bNum,c.bDen⟩ : RatQ).val)
    (hK : (K:ℝ)*Real.log 2 ≤ L)
    (hb : A 0 ≤ (groupSharpFromProfRounded (eval 0).2 f fq lq cut inc : ℝ)/S18N)
    (hr : ∀ i, 1 ≤ i → i ≤ K → A i ≤ (scaledProfileCentre f fq lq cut inc (eval i):ℝ)/S18N) :
    ∑ i ∈ Finset.range (K+1), linearProfileCoeff K L i * A i ≤ (ctr:ℝ)/S18N := by
  let w := Real.log 2 / L
  let s0 := groupSharpFromProfRounded (eval 0).2 f fq lq cut inc
  let score := fun i => scaledProfileCentre f fq lq cut inc (eval i)
  let scores := (List.range' 1 K).map score
  have hW : 0 ≤ w := div_nonneg (Real.log_nonneg (by norm_num)) hL.le
  have hbase : 0 ≤ 1-(K:ℝ)*w := by
    dsimp [w]; rw [sub_nonneg,← mul_div_assoc,div_le_one hL]; exact hK
  obtain ⟨_,hs,hctr⟩ := linearCentre_spec c eval K f fq lq cut inc hc
  have ht := profileCentre_tick_le (bQ:=⟨c.bNum,c.bDen⟩) hbW hL hLb
  have hcast (t : ℤ) : (t.toNat:ℝ) = max 0 (t:ℝ) := by
    cases t with
    | ofNat n => simp
    | negSucc n => simp; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have htick : ((centreTick c).toNat:ℝ)/S18N ≤ w := by rw [hcast]; exact ht
  have hcombine := weightedProfileCentre_le s0 (centreTick c).toNat scores htick hs
  have he : (scores.map (fun s : ℕ => w*((s:ℝ)/S18N))).sum =
      ∑ i ∈ Finset.range K, w*((score (i+1):ℝ)/S18N) := by
    simp only [scores,List.map_map,Function.comp_def,range_map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm 1 i])
  rw [he,show scores.length = K by simp [scores]] at hcombine
  rw [hctr,Int.cast_natCast]
  apply le_trans _ hcombine
  rw [Finset.sum_range_succ',add_comm]
  simp only [linearProfileCoeff,Nat.add_one_ne_zero,↓reduceIte]
  apply add_le_add (mul_le_mul_of_nonneg_left hb hbase)
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (hr (i+1) (by omega) (Finset.mem_range.mp hi)) hW)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

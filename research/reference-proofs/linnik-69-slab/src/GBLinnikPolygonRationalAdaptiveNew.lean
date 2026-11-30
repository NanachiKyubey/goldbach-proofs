import GBLinnikPolygonRational
namespace GBLinnikPolygon.Rational
open Enclosure
theorem checking_adaptive {ι : Type*} [Fintype ι] (hs : ι → RH) (zs : ι → Cert ι)
    (p q : ℕ) (n : ι → ℕ) (hn : ∀ i, 0 < n i) (H B : ℚ) (x y : ℝ)
    (hlo : ∃ i, (hs i).b < 0) (hhi : ∃ i, 0 < (hs i).b)
    (hv : inside (fun i => (hs i).real) ⟨x,y⟩)
    (hrows : ∀ i, RowChecks hs i (zs i) p q (n i) H B) :
    clip p q x y ≤ H ∧ R ⟨x,y⟩ ≤ B := by
  let rs := fun i => (hs i).real
  have lo' : ∃ i, (rs i).b < 0 := hlo.imp fun i h => by simpa only [rs,RH.real,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr h
  have hi' : ∃ i, 0 < (rs i).b := hhi.imp fun i h => by simpa only [rs,RH.real,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr h
  obtain ⟨i,j,l,u,hl,hu,hi,hj,hil,hju,he,he'⟩ := active_endpoints rs x y lo' hi' hv
  have h (i : ι) (v : Pt) (hn' : (rs i).b ≠ 0)
      (hvi : eval (rs i) v = (rs i).c) (hvin : inside rs v) :
      clip p q v.x v.y ≤ H ∧ R v ≤ B := by
    rcases hrows i with hzero | ⟨hc,hsub⟩
    · exact (hn' (by simp [rs,RH.real,hzero])).elim
    let z := zs i
    obtain ⟨ha,hb,h₁,h₂,hl',hu'⟩ := hc
    have ha₁ : eval (rs i) z.lo.real = (rs i).c := by
      simpa [rs,RH.real] using congrArg (fun x:ℚ => (x:ℝ)) ha
    have hb₁ : eval (rs i) z.hi.real = (rs i).c := by
      simpa [rs,RH.real] using congrArg (fun x:ℚ => (x:ℝ)) hb
    have h₁' : (rs z.j).c ≤ eval (rs z.j) z.lo.real := by
      simpa only [rs,coe_ee,RH.real] using (Rat.cast_le (K:=ℝ)).mpr h₁
    have h₂' : (rs z.k).c ≤ eval (rs z.k) z.hi.real := by
      simpa only [rs,coe_ee,RH.real] using (Rat.cast_le (K:=ℝ)).mpr h₂
    have hl₁ : crossSlope (rs i) (rs z.j) / (rs i).b < 0 := by
      simpa only [rs,← coe_slope,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr hl'
    have hu₁ : 0 < crossSlope (rs i) (rs z.k) / (rs i).b := by
      simpa only [rs,← coe_slope,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr hu'
    rcases hsub with hE | hC
    · exact (support_empty_from_witnesses rs i z.j z.k z.lo.real z.hi.real v hn'
        ha₁ hb₁ h₁' h₂' hl₁ hu₁ (by simpa only [RP.real] using (Rat.cast_lt (K:=ℝ)).mpr hE) hvin hvi).elim
    · obtain ⟨t,ht,hs'⟩ := support_segment_from_witnesses rs i z.j z.k
        z.lo.real z.hi.real v hn' ha₁ hb₁ h₁' h₂' hl₁ hu₁ hvin hvi
      obtain ⟨k,hk,t',ht',he⟩ := fraction_subdivision z.lo.real z.hi.real (n i) (hn i) t ht
      have hsum := hC ⟨k,hk⟩
      have h₃ := (Rat.cast_le (K:=ℝ)).mpr hsum.1
      have h₄ := (Rat.cast_le (K:=ℝ)).mpr hsum.2
      simp only [coe_cc,coe_aa,coe_mm,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,
        Rat.cast_one] at h₃ h₄
      have hm := on_segment p q (mix z.lo.real z.hi.real ((k:ℝ)/n i))
        (mix z.lo.real z.hi.real (((k:ℝ)+1)/n i)) t' ht'
      rw [he,hs'] at hm
      exact ⟨hm.1.trans h₃,hm.2.trans h₄⟩
  exact ⟨(clip_vertical p q x y l u hl hu).trans (max_le (h i ⟨x,l⟩ hi.ne he hil).1 (h j ⟨x,u⟩ hj.ne' he' hju).1),
    (vertical_R x y l u hl hu).trans (max_le (h i ⟨x,l⟩ hi.ne he hil).2 (h j ⟨x,u⟩ hj.ne' he' hju).2)⟩


end GBLinnikPolygon.Rational

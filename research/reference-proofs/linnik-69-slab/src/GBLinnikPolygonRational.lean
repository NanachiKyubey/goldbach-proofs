import GBLinnikPolygonEnclosure

namespace GBLinnikPolygon.Rational
open Enclosure

structure RP where
  x : ℚ
  y : ℚ

structure RH where
  a : ℚ
  b : ℚ
  c : ℚ

def RP.real (p : RP) : Pt := ⟨p.x,p.y⟩
def RH.real (h : RH) : Halfplane := ⟨h.a,h.b,h.c⟩
def RR (c : ℚ) (p : RP) : ℚ := (p.x-c)^2+p.y^2
def AA (c s : ℚ) (a b : RP) : ℚ := min 1 (max (RR c a) (RR c b) / s)
def CC (p q : ℕ) (a b : RP) : ℚ := (AA 0 1 a b)^p * (AA (1/5) (16/25) a b)^q

def mm (a b : RP) (t : ℚ) : RP :=
  ⟨(1-t)*a.x+t*b.x,(1-t)*a.y+t*b.y⟩

def ee (h : RH) (v : RP) : ℚ := h.a*v.x+h.b*v.y

def slope (h w : RH) : ℚ := (w.a*h.b - w.b*h.a) / h.b

@[simp] theorem coe_mm (a b : RP) (t : ℚ) :
    (mm a b t).real = mix a.real b.real t := by
  apply Pt.ext <;> simp [RP.real,mm,mix]

@[simp] theorem coe_rr (c : ℚ) (v : RP) : (RR c v : ℝ) = r c v.real := by
  simp [RR,r,RP.real]

@[simp] theorem coe_aa (c s : ℚ) (a b : RP) : (AA c s a b : ℝ) = A c s a.real b.real := by
  simp [AA,A]

@[simp] theorem coe_cc (p q : ℕ) (a b : RP) : (CC p q a b : ℝ) = charge p q a.real b.real := by
  simp [CC,charge]

@[simp] theorem coe_ee (h : RH) (p : RP) : (ee h p : ℝ) = eval h.real p.real := by
  simp [ee,eval,RH.real,RP.real]

@[simp] theorem coe_slope (h w : RH) :
    (slope h w : ℝ) = crossSlope h.real w.real / h.real.b := by
  simp [slope,crossSlope,RH.real]

structure Cert (ι : Type*) where
  j : ι
  k : ι
  lo : RP
  hi : RP

/-- Intersection of the proposed support and a witness line. The checker
does not trust this computation: it rechecks equalities and signs. -/
def meet (h w : RH) : RP :=
  let x := (w.c * h.b - w.b * h.c) / (w.a*h.b-w.b*h.a)
  ⟨x,(h.c-h.a*x)/h.b⟩

def ofIndices {ι : Type*} (hs : ι → RH) (i j k : ι) : Cert ι :=
  ⟨j,k,meet (hs i) (hs j), meet (hs i) (hs k)⟩

def SupportChecks {ι : Type*} (hs : ι → RH) (i : ι) (z : Cert ι) : Prop :=
  ee (hs i) z.lo = (hs i).c ∧ ee (hs i) z.hi = (hs i).c ∧
    (hs z.j).c ≤ ee (hs z.j) z.lo ∧ (hs z.k).c ≤ ee (hs z.k) z.hi ∧
    slope (hs i) (hs z.j) < 0 ∧ 0 < slope (hs i) (hs z.k)

instance {ι : Type*} (hs : ι → RH) (i : ι) (z : Cert ι) :
    Decidable (SupportChecks hs i z) := by unfold SupportChecks; infer_instance

def SubChecks (p q n : ℕ) (a b : RP) (H B : ℚ) : Prop :=
  ∀ j : Fin n,
    let l := mm a b ((j.val:ℚ)/n)
    let u := mm a b (((j.val:ℚ)+1)/n)
    CC p q l u ≤ H ∧ AA 0 1 l u ≤ B

instance (p q n : ℕ) (a b : RP) (H B : ℚ) :
    Decidable (SubChecks p q n a b H B) := by unfold SubChecks; infer_instance

def RowChecks {ι : Type*} (hs : ι → RH) (i : ι) (z : Cert ι)
    (p q n : ℕ) (H B : ℚ) : Prop :=
  (hs i).b = 0 ∨
    (SupportChecks hs i z ∧ (z.hi.x < z.lo.x ∨ SubChecks p q n z.lo z.hi H B))

instance {ι : Type*} (hs : ι → RH) (i : ι) (z : Cert ι)
    (p q n : ℕ) (H B : ℚ) : Decidable (RowChecks hs i z p q n H B) := by
  unfold RowChecks
  infer_instance

theorem checking {ι : Type*} [Fintype ι] (hs : ι → RH) (zs : ι → Cert ι)
    (p q n : ℕ) (hn : 0 < n) (H B : ℚ) (x y : ℝ)
    (hlo : ∃ i, (hs i).b < 0) (hhi : ∃ i, 0 < (hs i).b)
    (hv : inside (fun i => (hs i).real) ⟨x,y⟩)
    (hrows : ∀ i, RowChecks hs i (zs i) p q n H B) :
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
      obtain ⟨k,hk,t',ht',he⟩ := fraction_subdivision z.lo.real z.hi.real n hn t ht
      have hsum := hC ⟨k,hk⟩
      have h₃ := (Rat.cast_le (K:=ℝ)).mpr hsum.1
      have h₄ := (Rat.cast_le (K:=ℝ)).mpr hsum.2
      simp only [coe_cc,coe_aa,coe_mm,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,
        Rat.cast_one] at h₃ h₄
      have hm := on_segment p q (mix z.lo.real z.hi.real ((k:ℝ)/n))
        (mix z.lo.real z.hi.real (((k:ℝ)+1)/n)) t' ht'
      rw [he,hs'] at hm
      exact ⟨hm.1.trans h₃,hm.2.trans h₄⟩
  exact ⟨(clip_vertical p q x y l u hl hu).trans (max_le (h i ⟨x,l⟩ hi.ne he hil).1 (h j ⟨x,u⟩ hj.ne' he' hju).1),
    (vertical_R x y l u hl hu).trans (max_le (h i ⟨x,l⟩ hi.ne he hil).2 (h j ⟨x,u⟩ hj.ne' he' hju).2)⟩

end GBLinnikPolygon.Rational

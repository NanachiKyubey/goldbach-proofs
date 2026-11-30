import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.Ring

namespace T1528Ranges

structure Band where
  al : Int
  ah : Int
  bl : Int
  bh : Int
  deriving DecidableEq, Repr

def Fit (t : Band) (a b : ℝ) : Prop :=
  (t.al : ℝ) ≤ 1000*a ∧ 1000*a ≤ (t.ah : ℝ) ∧
  (t.bl : ℝ) ≤ 1000*b ∧ 1000*b ≤ (t.bh : ℝ)

private def far (t : Band) : Int := max (-t.bl) t.bh
private def near (t : Band) : Int := max 0 (max t.bl (-t.bh))

def valid (t : Band) : Bool :=
  decide (0 ≤ t.al ∧ 0 ≤ t.ah ∧ t.bl ≤ t.bh ∧
    t.al^2+(far t)^2 ≤ 1000000 ∧ 1000000 ≤ t.ah^2+(near t)^2)

private def coverFrom (lo hi : Int) : List Band → Bool
  | [] => false
  | t::ts => valid t && decide (t.bl ≤ lo ∧ lo ≤ t.bh) &&
      (decide (hi ≤ t.bh) || coverFrom t.bh hi ts)

def covered (positive : Bool) (bs : List Band) : Bool :=
  if positive then coverFrom 0 708 (bs.filter fun t => decide (0 ≤ t.bl))
  else coverFrom (-708) 708 bs

private theorem range_hit {lo hi : Int} {v : ℝ} {bs : List Band}
    (check : coverFrom lo hi bs = true) (L : (lo : ℝ) ≤ v) (U : v ≤ (hi : ℝ)) :
    ∃ t ∈ bs, valid t = true ∧ (t.bl : ℝ) ≤ v ∧ v ≤ (t.bh : ℝ) := by
  induction bs generalizing lo with
  | nil => simp [coverFrom] at check
  | cons t ts ih =>
    simp only [coverFrom,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨ht, hl, _⟩, step⟩ := check
    by_cases hv : v ≤ (t.bh : ℝ)
    · exact ⟨t,List.mem_cons_self,ht,(show (t.bl : ℝ) ≤ (lo : ℝ) by exact_mod_cast hl).trans L,hv⟩
    · rcases step with hh|hs
      · exact False.elim (hv (U.trans (by exact_mod_cast hh)))
      · obtain ⟨q,hq,hq'⟩ := ih hs (le_of_not_ge hv)
        exact ⟨q,List.mem_cons_of_mem _ hq,hq'⟩

private theorem unit_fit {t : Band} {a b : ℝ}
    (check : valid t = true) (hunit : a^2+b^2=1) (hnorm : |b|≤a)
    (hbl : (t.bl : ℝ) ≤ 1000*b) (hbh : 1000*b ≤ (t.bh : ℝ)) : Fit t a b := by
  simp only [valid,decide_eq_true_eq] at check
  obtain ⟨_,hap,_,hl,hh⟩ := check
  have sqsum : (1000*a)^2+(1000*b)^2=1000000 := by nlinarith only [hunit]
  have hlo : (t.al : ℝ)^2+((far t : Int) : ℝ)^2 ≤ 1000000 := by exact_mod_cast hl
  have hhi : (1000000 : ℝ) ≤ (t.ah : ℝ)^2+((near t : Int) : ℝ)^2 := by exact_mod_cast hh
  have ff : |1000*b| ≤ ((far t : Int) : ℝ) := by
    have h1 : -(t.bl : ℝ) ≤ ((far t : Int) : ℝ) := by exact_mod_cast le_max_left (-t.bl) t.bh
    have h2 : (t.bh : ℝ) ≤ ((far t : Int) : ℝ) := by exact_mod_cast le_max_right (-t.bl) t.bh
    exact abs_le.mpr ⟨by linarith, hbh.trans h2⟩
  have nn : ((near t : Int) : ℝ) ≤ |1000*b| := by
    unfold near
    push_cast
    exact max_le (abs_nonneg _) (max_le (hbl.trans (le_abs_self _))
      ((neg_le_neg hbh).trans (neg_le_abs _)))
  have hn0 : (0 : ℝ) ≤ ((near t : Int) : ℝ) := by exact_mod_cast le_max_left 0 (max t.bl (-t.bh))
  have p := mul_self_le_mul_self (abs_nonneg _) ff
  have q := mul_self_le_mul_self hn0 nn
  have ha : 0 ≤ 1000*a := mul_nonneg (by norm_num) ((abs_nonneg b).trans hnorm)
  have h0 : (0:ℝ) ≤ (t.ah : ℝ) := by exact_mod_cast hap
  refine ⟨?_,?_,hbl,hbh⟩
  · by_contra! hn
    have h := mul_self_lt_mul_self ha hn
    nlinarith only [p,h,sq_abs (1000*b),hlo,sqsum]
  · by_contra! hn
    have h := mul_self_lt_mul_self h0 hn
    nlinarith only [q,h,sq_abs (1000*b),hhi,sqsum]

theorem exists_fit (positive : Bool) (bs : List Band) {a b : ℝ}
    (check : covered positive bs = true) (hunit : a^2+b^2=1) (hnorm : |b|≤a)
    (hpos : positive=true → 0≤b) :
    ∃ t ∈ bs, (positive=true → 0≤t.bl) ∧ Fit t a b := by
  have hsq := mul_self_le_mul_self (abs_nonneg b) hnorm
  have ab : |1000*b| ≤ 708 := by
    by_contra! hn
    have k := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤708) hn
    nlinarith only [k,hsq,hunit,sq_abs b,sq_abs (1000*b)]
  obtain ⟨hl,hu⟩ := abs_le.mp ab
  cases positive with
  | false =>
    simp only [covered,Bool.false_eq_true,↓reduceIte] at check
    obtain ⟨t,ht,hb,h₁,h₂⟩ := range_hit (v := 1000*b) check (by simpa using hl) (by simpa using hu)
    exact ⟨t,ht,by simp,unit_fit hb hunit hnorm h₁ h₂⟩
  | true =>
    simp only [covered,↓reduceIte] at check
    have hb0 := hpos rfl
    obtain ⟨t,ht,hb,h₁,h₂⟩ := range_hit (v := 1000*b) check (by simpa using (mul_nonneg (by norm_num : (0:ℝ)≤1000) hb0)) (by simpa using hu)
    obtain ⟨hmem,hbl⟩ := List.mem_filter.mp ht
    exact ⟨t,hmem,fun _ => of_decide_eq_true hbl,unit_fit hb hunit hnorm h₁ h₂⟩

end T1528Ranges

namespace T1528Gen
open T1528Ranges

def coveredSign (s : Int) (bs : List Band) : Bool :=
  if s > 0 then covered true bs
  else if s < 0 then covered true (bs.map fun t => ⟨t.al, t.ah, -t.bh, -t.bl⟩)
  else covered false bs

private theorem fit_neg {t : Band} {a b : ℝ} (h : Fit ⟨t.al, t.ah, -t.bh, -t.bl⟩ a (-b)) : Fit t a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Int.cast_neg] at h3 h4
  exact ⟨h1, h2, by linarith only [h4], by linarith only [h3]⟩

theorem exists_fit_sign (s : Int) (bs : List Band) {a b : ℝ}
    (check : coveredSign s bs = true) (hunit : a^2+b^2=1) (hnorm : |b| ≤ a)
    (hs : (0 < s → 0 ≤ b) ∧ (s < 0 → b ≤ 0)) :
    ∃ t ∈ bs, Fit t a b := by
  unfold coveredSign at check
  split_ifs at check with h1 h2
  · obtain ⟨t, ht, _, hf⟩ := exists_fit true bs check hunit hnorm (fun _ => hs.1 h1)
    exact ⟨t, ht, hf⟩
  · have hu' : a^2+(-b)^2=1 := by nlinarith only [hunit]
    have hn' : |-b| ≤ a := by rwa [abs_neg]
    obtain ⟨t, ht, _, hf⟩ := exists_fit true _ check hu' hn' (fun _ => by linarith only [hs.2 h2])
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact ⟨t0, ht0, fit_neg hf⟩
  · obtain ⟨t, ht, _, hf⟩ := exists_fit false bs check hunit hnorm (by simp)
    exact ⟨t, ht, hf⟩

end T1528Gen

namespace IntervalSep

structure I where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr, Inhabited

def I.Holds (i : I) (x : ℝ) : Prop := (i.lo : ℝ) ≤ x ∧ x ≤ (i.hi : ℝ)
def I.ends (i : I) : List ℤ := [i.lo,i.hi]
def I.mul (a b : I) : I :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def I.add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def I.sub (a b : I) : I := ⟨a.lo-b.hi,a.hi-b.lo⟩
def I.minabs (a : I) : ℤ := max 0 (max a.lo (-a.hi))

def dirs (a b : ℤ) : List (ℤ × ℤ) := [(a,b),(-b,a),(-a,-b),(b,-a)]
def axes (a b : I) : List (ℤ × ℤ) := a.ends.flatMap fun u => b.ends.flatMap fun v => dirs u v

private theorem end_upper (i : I) {x : ℝ} (hx : i.Holds x) (w : ℝ) :
    ∃ u ∈ i.ends, x*w ≤ (u:ℝ)*w := by
  by_cases hw : 0 ≤ w
  · exact ⟨i.hi,by simp [I.ends],mul_le_mul_of_nonneg_right hx.2 hw⟩
  · exact ⟨i.lo,by simp [I.ends],mul_le_mul_of_nonpos_right hx.1 (le_of_lt (lt_of_not_ge hw))⟩

private theorem corner (A B : I) {a b : ℝ} (ha : A.Holds a) (hb : B.Holds b) (x y : ℝ) :
    ∃ i ∈ A.ends, ∃ j ∈ B.ends, a*x+b*y ≤ (i:ℝ)*x+(j:ℝ)*y := by
  obtain ⟨i,hi,hi'⟩ := end_upper A ha x
  obtain ⟨j,hj,hj'⟩ := end_upper B hb y
  exact ⟨i,hi,j,hj,add_le_add hi' hj'⟩

theorem corner_projection (A B : I) {a b : ℝ} (ha : A.Holds a) (hb : B.Holds b) (x y : ℝ) :
    (∃ z ∈ axes A B, |a*x+b*y| ≤ (z.1:ℝ)*x+(z.2:ℝ)*y) ∧
    (∃ z ∈ axes A B, |-b*x+a*y| ≤ (z.1:ℝ)*x+(z.2:ℝ)*y) := by
  have mem {i j} (hi : i ∈ A.ends) (hj : j ∈ B.ends) {z} (hz : z ∈ dirs i j) :
      z ∈ axes A B := List.mem_flatMap.mpr ⟨_,hi,List.mem_flatMap.mpr ⟨_,hj,hz⟩⟩
  constructor
  · by_cases h : 0 ≤ a*x+b*y
    · obtain ⟨i,hi,j,hj,hw⟩ := corner A B ha hb x y
      exact ⟨(i,j),mem hi hj (by simp [dirs]),by simpa only [abs_of_nonneg h] using hw⟩
    · obtain ⟨i,hi,j,hj,hw⟩ := corner A B ha hb (-x) (-y)
      refine ⟨(-i,-j),mem hi hj (by simp [dirs]),?_⟩
      simp only [Int.cast_neg,abs_of_neg (lt_of_not_ge h)]; linarith only [hw]
  · by_cases h : 0 ≤ -b*x+a*y
    · obtain ⟨i,hi,j,hj,hw⟩ := corner A B ha hb y (-x)
      refine ⟨(-j,i),mem hi hj (by simp [dirs]),?_⟩
      simp only [Int.cast_neg,abs_of_nonneg h]; linarith only [hw]
    · obtain ⟨i,hi,j,hj,hw⟩ := corner A B ha hb (-y) x
      refine ⟨(j,-i),mem hi hj (by simp [dirs]),?_⟩
      simp only [Int.cast_neg,abs_of_neg (lt_of_not_ge h)]; linarith only [hw]

end IntervalSep

namespace NF

def nmin (a b : Nat) : Nat := cond (Nat.ble a b) a b
def nmax (a b : Nat) : Nat := cond (Nat.ble a b) b a
def nlt (a b : Nat) : Bool := Nat.ble (Nat.succ a) b

structure Band where
  al : Nat
  ah : Nat
  bl : Nat
  bh : Nat
  deriving DecidableEq, Repr

structure Oct where
  xl : Nat
  xh : Nat
  sl : Nat
  sh : Nat
  yl : Nat
  yh : Nat
  tl : Nat
  th : Nat
  deriving DecidableEq, Repr

def T1 : Nat := 50000
def T2 : Nat := 100000

def close2 (o : Oct) : Oct :=
  let xl := o.xl; let xh := o.xh; let sl := o.sl; let sh := o.sh
  let yl := o.yl; let yh := o.yh; let tl := o.tl; let th := o.th
  { xl := nmax (nmax (Nat.add xl xl) (Nat.sub (Nat.add sl tl) T1))
               (nmax (Nat.sub (Nat.add (Nat.add tl tl) (Nat.add yl yl)) T2) (Nat.sub (Nat.add sl sl) (Nat.add yh yh)))
    xh := nmin (nmin (Nat.add xh xh) (Nat.sub (Nat.add (Nat.add yh yh) (Nat.add th th)) T2))
               (nmin (Nat.sub (Nat.add sh th) T1) (Nat.sub (Nat.add sh sh) (Nat.add yl yl)))
    sl := nmax (nmax (Nat.add sl sl) (Nat.add (Nat.add xl xl) (Nat.add yl yl)))
               (nmax (Nat.sub (Nat.add (Nat.mul 4 xl) T2) (Nat.add th th))
                     (Nat.sub (Nat.add (Nat.add tl tl) (Nat.mul 4 yl)) T2))
    sh := nmin (nmin (Nat.add sh sh) (Nat.sub (Nat.add (Nat.mul 4 yh) (Nat.add th th)) T2))
               (nmin (Nat.add (Nat.add xh xh) (Nat.add yh yh))
                     (Nat.sub (Nat.add (Nat.mul 4 xh) T2) (Nat.add tl tl)))
    yl := nmax (nmax (Nat.add yl yl) (Nat.sub (Nat.add sl T1) th))
               (nmax (Nat.sub (Nat.add (Nat.add xl xl) T2) (Nat.add th th)) (Nat.sub (Nat.add sl sl) (Nat.add xh xh)))
    yh := nmin (nmin (Nat.add yh yh) (Nat.sub (Nat.add sh T1) tl))
               (nmin (Nat.sub (Nat.add sh sh) (Nat.add xl xl)) (Nat.sub (Nat.add (Nat.add xh xh) T2) (Nat.add tl tl)))
    tl := nmax (nmax (Nat.add tl tl) (Nat.sub (Nat.add T2 (Nat.add xl xl)) (Nat.add yh yh)))
               (nmax (Nat.sub (Nat.add T2 (Nat.add sl sl)) (Nat.mul 4 yh)) (Nat.sub (Nat.add T2 (Nat.mul 4 xl)) (Nat.add sh sh)))
    th := nmin (nmin (Nat.add th th) (Nat.sub (Nat.add T2 (Nat.add sh sh)) (Nat.mul 4 yl)))
               (nmin (Nat.sub (Nat.add T2 (Nat.add xh xh)) (Nat.add yl yl)) (Nat.sub (Nat.add T2 (Nat.mul 4 xh)) (Nat.add sl sl))) }

def empty (o : Oct) : Bool :=
  nlt o.xh o.xl || nlt o.sh o.sl || nlt o.yh o.yl || nlt o.th o.tl

def join (p q : Oct) : Oct :=
  ⟨nmin p.xl q.xl, nmax p.xh q.xh, nmin p.sl q.sl, nmax p.sh q.sh,
   nmin p.yl q.yl, nmax p.yh q.yh, nmin p.tl q.tl, nmax p.th q.th⟩

def hull (p q : Band) : Band := ⟨nmin p.al q.al, nmax p.ah q.ah, nmin p.bl q.bl, nmax p.bh q.bh⟩

def bb (u v : Nat) : Nat := Nat.sub (Nat.add (Nat.mul u v) 2000000) (Nat.mul 1000 (Nat.add u v))

def ab (a v : Nat) : Nat := Nat.sub (Nat.add (Nat.mul a v) 2000000) (Nat.mul 1000 a)

def gap (t q : Band) : Nat :=
  let bd := nmin (nmin (bb t.bl q.bl) (bb t.bl q.bh)) (nmin (bb t.bh q.bl) (bb t.bh q.bh))
  let p1 := Nat.sub (Nat.add (Nat.mul t.al q.al) bd) 1000000
  let ad0 := ab t.al q.bl; let ad1 := ab t.al q.bh; let ad2 := ab t.ah q.bl; let ad3 := ab t.ah q.bh
  let bc0 := ab q.al t.bl; let bc1 := ab q.al t.bh; let bc2 := ab q.ah t.bl; let bc3 := ab q.ah t.bh
  let adlo := nmin (nmin ad0 ad1) (nmin ad2 ad3); let adhi := nmax (nmax ad0 ad1) (nmax ad2 ad3)
  let bclo := nmin (nmin bc0 bc1) (nmin bc2 bc3); let bchi := nmax (nmax bc0 bc1) (nmax bc2 bc3)
  let p2 := nmax (Nat.sub adlo bchi) (Nat.sub bclo adhi)
  nmax 2000000 (Nat.add 1000000 (Nat.add p1 p2))

def sec (al be pi pj ni nj g : Nat) : Bool :=
  nlt (Nat.add (Nat.mul al pi) (Nat.mul be pj)) (Nat.add g (Nat.add (Nat.mul al ni) (Nat.mul be nj)))

def corner (a b' : Nat) (P R : Oct) (g : Nat) : Bool :=
  
  let p0 := R.xh; let p1 := R.sh; let p2 := R.yh; let p3 := P.th
  let p4 := P.xh; let p5 := P.sh; let p6 := P.yh; let p7 := R.th
  let n0 := P.xl; let n1 := P.sl; let n2 := P.yl; let n3 := R.tl
  let n4 := R.xl; let n5 := R.sl; let n6 := R.yl; let n7 := P.tl
  let pos := Nat.ble 1000 b'
  let m := cond pos (Nat.sub b' 1000) (Nat.sub 1000 b')
  let small := Nat.ble m a
  
  let even := cond small pos (!pos)
  let al := cond small (cond pos (Nat.sub a m) m) (cond pos a (Nat.sub m a))
  let be := cond small (cond pos m (Nat.sub a m)) (cond pos (Nat.sub m a) a)
  cond even
    (sec al be p0 p1 n0 n1 g && sec al be p2 p3 n2 n3 g && sec al be p4 p5 n4 n5 g && sec al be p6 p7 n6 n7 g)
    (sec al be p1 p2 n1 n2 g && sec al be p3 p4 n3 n4 g && sec al be p5 p6 n5 n6 g && sec al be p7 p0 n7 n0 g)

def pair (t : Band) (P : Oct) (q : Band) (R : Oct) : Bool :=
  let g := Nat.mul 10 (gap t q)
  corner t.al t.bl P R g && corner t.al t.bh P R g && corner t.ah t.bl P R g && corner t.ah t.bh P R g &&
  corner q.al q.bl P R g && corner q.al q.bh P R g && corner q.ah q.bl P R g && corner q.ah q.bh P R g

end NF

namespace NF

theorem nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · simp only [Bool.cond_false]
    have : ¬ a ≤ b := Nat.not_le_of_not_ble_eq_true (by rw [h]; decide)
    omega
  · simp only [Bool.cond_true]
    have : a ≤ b := Nat.le_of_ble_eq_true h
    omega

theorem nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b
  · simp only [Bool.cond_false]
    have : ¬ a ≤ b := Nat.not_le_of_not_ble_eq_true (by rw [h]; decide)
    omega
  · simp only [Bool.cond_true]
    have : a ≤ b := Nat.le_of_ble_eq_true h
    omega

theorem nlt_eq (a b : Nat) : nlt a b = true ↔ a < b := by
  unfold nlt
  constructor
  · intro h; exact Nat.le_of_ble_eq_true h
  · intro h; exact Nat.ble_eq.mpr h

theorem cast_nmin (a b : Nat) : ((nmin a b : Nat) : ℝ) = min (a : ℝ) b := by
  rw [nmin_eq, Nat.cast_min]

theorem cast_nmax (a b : Nat) : ((nmax a b : Nat) : ℝ) = max (a : ℝ) b := by
  rw [nmax_eq, Nat.cast_max]

theorem sub_le_of {a b : Nat} {r : ℝ} (h : (a : ℝ) - b ≤ r) (hr : 0 ≤ r) :
    ((Nat.sub a b : Nat) : ℝ) ≤ r := by
  rcases le_or_gt b a with hab | hab
  · have : ((Nat.sub a b : Nat) : ℝ) = (a : ℝ) - b := by
      rw [show Nat.sub a b = a - b from rfl, Nat.cast_sub hab]
    linarith
  · have : Nat.sub a b = 0 := by show a - b = 0; omega
    rw [this, Nat.cast_zero]; exact hr

theorem le_sub_of {a b : Nat} {r : ℝ} (h : r ≤ (a : ℝ) - b) (hr : 0 ≤ r) :
    r ≤ ((Nat.sub a b : Nat) : ℝ) := by
  have hab : b ≤ a := by
    have : (b : ℝ) ≤ a := by linarith
    exact_mod_cast this
  rw [show Nat.sub a b = a - b from rfl, Nat.cast_sub hab]
  exact h

theorem cast_add' (a b : Nat) : ((Nat.add a b : Nat) : ℝ) = (a : ℝ) + b := by
  show ((a + b : Nat) : ℝ) = _; push_cast; ring

theorem cast_mul' (a b : Nat) : ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * b := by
  show ((a * b : Nat) : ℝ) = _; push_cast; ring

def Fit (t : Band) (a b : ℝ) : Prop :=
  (t.al : ℝ) ≤ 1000*a ∧ 1000*a ≤ (t.ah : ℝ) ∧ (t.bl : ℝ) ≤ 1000*b + 1000 ∧ 1000*b + 1000 ≤ (t.bh : ℝ)

def Holds (o : Oct) (X Y T : ℝ) : Prop :=
  (o.xl : ℝ) ≤ X ∧ X ≤ (o.xh : ℝ) ∧ (o.sl : ℝ) ≤ X+Y ∧ X+Y ≤ (o.sh : ℝ) ∧
  (o.yl : ℝ) ≤ Y ∧ Y ≤ (o.yh : ℝ) ∧ (o.tl : ℝ) ≤ X-Y+T ∧ X-Y+T ≤ (o.th : ℝ)

theorem T1_eq : ((T1 : Nat) : ℝ) = 50000 := by norm_num [T1]
theorem T2_eq : ((T2 : Nat) : ℝ) = 100000 := by norm_num [T2]

set_option maxHeartbeats 4000000 in
theorem close2_sound {o : Oct} {X Y : ℝ} (h : Holds o X Y 50000) :
    Holds (close2 o) (2*X) (2*Y) 100000 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have x0 : (0:ℝ) ≤ X := le_trans (Nat.cast_nonneg _) h1
  have y0 : (0:ℝ) ≤ Y := le_trans (Nat.cast_nonneg _) h5
  have t0 : (0:ℝ) ≤ X-Y+50000 := le_trans (Nat.cast_nonneg _) h7
  have T1r := T1_eq
  have T2r := T2_eq
  have m4 (a : Nat) : ((Nat.mul 4 a : Nat) : ℝ) = 4 * (a : ℝ) := by rw [cast_mul']; norm_num
  simp only [Holds, close2, cast_nmin, cast_nmax, le_min_iff, max_le_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
          ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  
  · rw [cast_add']; linarith
  · exact sub_le_of (by rw [cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact le_sub_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add']; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add', cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · rw [cast_add', cast_add', cast_add']; linarith
  · exact sub_le_of (by rw [cast_add', m4, cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add', m4]; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact le_sub_of (by rw [cast_add', m4, cast_add']; linarith) (by linarith)
  · rw [cast_add', cast_add', cast_add']; linarith
  · exact le_sub_of (by rw [cast_add', m4, cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact sub_le_of (by rw [cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact le_sub_of (by rw [cast_add']; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add', cast_add']; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact sub_le_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', cast_add', m4]; linarith) (by linarith)
  · exact sub_le_of (by rw [cast_add', m4, cast_add']; linarith) (by linarith)
  
  · rw [cast_add']; linarith
  · exact le_sub_of (by rw [cast_add', cast_add', m4]; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add', cast_add', cast_add']; linarith) (by linarith)
  · exact le_sub_of (by rw [cast_add', m4, cast_add']; linarith) (by linarith)

theorem empty_sound {o : Oct} {X Y T : ℝ} (he : empty o = true) (h : Holds o X Y T) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [empty, Bool.or_eq_true, nlt_eq] at he
  rcases he with ((he | he) | he) | he
  · have : (o.xh : ℝ) < o.xl := by exact_mod_cast he
    linarith
  · have : (o.sh : ℝ) < o.sl := by exact_mod_cast he
    linarith
  · have : (o.yh : ℝ) < o.yl := by exact_mod_cast he
    linarith
  · have : (o.th : ℝ) < o.tl := by exact_mod_cast he
    linarith

theorem hull_fit_left {p q : Band} {a b : ℝ} (h : Fit p a b) : Fit (hull p q) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Fit, hull, cast_nmin, cast_nmax]
  exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _), (min_le_left _ _).trans h3,
    h4.trans (le_max_left _ _)⟩

theorem hull_fit_right {p q : Band} {a b : ℝ} (h : Fit q a b) : Fit (hull p q) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Fit, hull, cast_nmin, cast_nmax]
  exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _), (min_le_right _ _).trans h3,
    h4.trans (le_max_right _ _)⟩

theorem join_left {p q : Oct} {X Y T : ℝ} (h : Holds p X Y T) : Holds (join p q) X Y T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [Holds, join, cast_nmin, cast_nmax]
  exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _), (min_le_left _ _).trans h3,
    h4.trans (le_max_left _ _), (min_le_left _ _).trans h5, h6.trans (le_max_left _ _),
    (min_le_left _ _).trans h7, h8.trans (le_max_left _ _)⟩

theorem join_right {p q : Oct} {X Y T : ℝ} (h : Holds q X Y T) : Holds (join p q) X Y T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [Holds, join, cast_nmin, cast_nmax]
  exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _), (min_le_right _ _).trans h3,
    h4.trans (le_max_right _ _), (min_le_right _ _).trans h5, h6.trans (le_max_right _ _),
    (min_le_right _ _).trans h7, h8.trans (le_max_right _ _)⟩

abbrev Frame := Band × Oct

def Live (f : Frame) (x y a b : ℝ) : Prop :=
  Fit f.1 a b ∧ Holds f.2 (2*(10000*x)) (2*(10000*y)) 100000

def Seen (bank : List Frame) (x y a b : ℝ) : Prop := ∃ f ∈ bank, Live f x y a b

def fjoin (p q : Frame) : Frame := (hull p.1 q.1, join p.2 q.2)

theorem live_join_left {p q : Frame} {x y a b : ℝ} (h : Live p x y a b) : Live (fjoin p q) x y a b :=
  ⟨hull_fit_left h.1, join_left h.2⟩

theorem live_join_right {p q : Frame} {x y a b : ℝ} (h : Live q x y a b) : Live (fjoin p q) x y a b :=
  ⟨hull_fit_right h.1, join_right h.2⟩

def consume : Nat → Frame → List Frame → Option (Frame × List Frame)
  | 0, acc, rest => some (acc, rest)
  | _ + 1, _, [] => none
  | n + 1, acc, f :: rest => consume n (fjoin acc f) rest

theorem consume_live {x y a b : ℝ} (n : Nat) (acc : Frame) (rest : List Frame)
    (g : Frame) (tail : List Frame) (ok : consume n acc rest = some (g, tail))
    (seen : Seen (acc :: rest) x y a b) : Live g x y a b ∨ Seen tail x y a b := by
  induction n generalizing acc rest with
  | zero =>
    simp only [consume, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨f, hf, h⟩ := seen
    rcases List.mem_cons.mp hf with rfl | hr
    · exact Or.inl h
    · exact Or.inr ⟨f, hr, h⟩
  | succ n ih =>
    cases rest with
    | nil => simp [consume] at ok
    | cons f rest =>
      apply ih (fjoin acc f) rest ok
      obtain ⟨s, hs, h⟩ := seen
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨fjoin s f, List.mem_cons_self, live_join_left h⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨fjoin acc s, List.mem_cons_self, live_join_right h⟩
      · exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

def grouped : List Nat → List Frame → Option (List Frame)
  | [], [] => some []
  | [], _ :: _ => none
  | 0 :: _, _ => none
  | (_ + 1) :: _, [] => none
  | (n + 1) :: lens, f :: rest =>
    match consume n f rest with
    | some (g, tail) =>
      match grouped lens tail with
      | some gs => some (g :: gs)
      | none => none
    | none => none

theorem grouped_live {x y a b : ℝ} (lens : List Nat) (bank out : List Frame)
    (ok : grouped lens bank = some out) (seen : Seen bank x y a b) : Seen out x y a b := by
  induction lens generalizing bank out with
  | nil =>
    cases bank with
    | nil => obtain ⟨f, hf, _⟩ := seen; simp at hf
    | cons => simp [grouped] at ok
  | cons n lens ih =>
    cases n with
    | zero => simp [grouped] at ok
    | succ n =>
      cases bank with
      | nil => simp [grouped] at ok
      | cons f rest =>
        cases h1 : consume n f rest with
        | none => simp [grouped, h1] at ok
        | some p =>
          rcases p with ⟨g, tail⟩
          cases h2 : grouped lens tail with
          | none => simp [grouped, h1, h2] at ok
          | some gs =>
            have hout : out = g :: gs := by simpa [grouped, h1, h2] using ok.symm
            subst out
            rcases consume_live n f rest g tail h1 seen with live | rem
            · exact ⟨g, List.mem_cons_self, live⟩
            obtain ⟨s, hs, h⟩ := ih tail gs h2 rem
            exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

private theorem end_lower {l h x w : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    l * w ≤ x * w ∨ h * w ≤ x * w := by
  rcases le_total 0 w with hw | hw
  · exact Or.inl (mul_le_mul_of_nonneg_right hl hw)
  · exact Or.inr (mul_le_mul_of_nonpos_right hh hw)

private theorem end_upper' {l h x w : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    x * w ≤ l * w ∨ x * w ≤ h * w := by
  rcases le_total 0 w with hw | hw
  · exact Or.inr (mul_le_mul_of_nonneg_right hh hw)
  · exact Or.inl (mul_le_mul_of_nonpos_right hl hw)

theorem corner_min {ul uh vl vh u v : ℝ} (h1 : ul ≤ u) (h2 : u ≤ uh) (h3 : vl ≤ v) (h4 : v ≤ vh) :
    min (min (ul*vl) (ul*vh)) (min (uh*vl) (uh*vh)) ≤ u*v := by
  have key : ul*vl ≤ u*v ∨ ul*vh ≤ u*v ∨ uh*vl ≤ u*v ∨ uh*vh ≤ u*v := by
    rcases end_lower (w := v) h1 h2 with e | e
    · rcases end_lower (w := ul) h3 h4 with f | f
      · left; linarith [mul_comm vl ul, mul_comm v ul]
      · right; left; linarith [mul_comm vh ul, mul_comm v ul]
    · rcases end_lower (w := uh) h3 h4 with f | f
      · right; right; left; linarith [mul_comm vl uh, mul_comm v uh]
      · right; right; right; linarith [mul_comm vh uh, mul_comm v uh]
  rcases key with k | k | k | k
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans k)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans k)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans k)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans k)

theorem corner_max {ul uh vl vh u v : ℝ} (h1 : ul ≤ u) (h2 : u ≤ uh) (h3 : vl ≤ v) (h4 : v ≤ vh) :
    u*v ≤ max (max (ul*vl) (ul*vh)) (max (uh*vl) (uh*vh)) := by
  have key : u*v ≤ ul*vl ∨ u*v ≤ ul*vh ∨ u*v ≤ uh*vl ∨ u*v ≤ uh*vh := by
    rcases end_upper' (w := v) h1 h2 with e | e
    · rcases end_upper' (w := ul) h3 h4 with f | f
      · left; linarith [mul_comm vl ul, mul_comm v ul]
      · right; left; linarith [mul_comm vh ul, mul_comm v ul]
    · rcases end_upper' (w := uh) h3 h4 with f | f
      · right; right; left; linarith [mul_comm vl uh, mul_comm v uh]
      · right; right; right; linarith [mul_comm vh uh, mul_comm v uh]
  rcases key with k | k | k | k
  · exact k.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact k.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact k.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact k.trans ((le_max_right _ _).trans (le_max_right _ _))

end NF

namespace NF

theorem bb_le {u v : Nat} {r : ℝ} (hr : ((u:ℝ)-1000)*((v:ℝ)-1000) + 1000000 ≤ r) (h0 : 0 ≤ r) :
    ((bb u v : Nat) : ℝ) ≤ r := by
  unfold bb
  apply sub_le_of _ h0
  rw [cast_add', cast_mul', cast_mul', cast_add']
  push_cast
  linarith [hr, show ((u:ℝ)-1000)*((v:ℝ)-1000) = (u:ℝ)*v - 1000*u - 1000*v + 1000000 by ring]

theorem le_bb (u v : Nat) : ((u:ℝ)-1000)*((v:ℝ)-1000) + 1000000 ≤ ((bb u v : Nat) : ℝ) := by
  unfold bb
  rcases le_or_gt (Nat.mul 1000 (Nat.add u v)) (Nat.add (Nat.mul u v) 2000000) with h | h
  · rw [show Nat.sub (Nat.add (Nat.mul u v) 2000000) (Nat.mul 1000 (Nat.add u v)) =
        (Nat.add (Nat.mul u v) 2000000) - (Nat.mul 1000 (Nat.add u v)) from rfl, Nat.cast_sub h,
      cast_add', cast_mul', cast_mul', cast_add']
    push_cast; nlinarith
  · have : (((Nat.add (Nat.mul u v) 2000000) : Nat) : ℝ) < ((Nat.mul 1000 (Nat.add u v) : Nat) : ℝ) := by
      exact_mod_cast h
    rw [cast_add', cast_mul', cast_mul', cast_add'] at this
    have h0 : (0:ℝ) ≤ ((Nat.sub (Nat.add (Nat.mul u v) 2000000) (Nat.mul 1000 (Nat.add u v)) : Nat) : ℝ) :=
      Nat.cast_nonneg _
    push_cast at this
    nlinarith

theorem ab_le {a v : Nat} {r : ℝ} (hr : (a:ℝ)*((v:ℝ)-1000) + 2000000 ≤ r) (h0 : 0 ≤ r) :
    ((ab a v : Nat) : ℝ) ≤ r := by
  unfold ab
  apply sub_le_of _ h0
  rw [cast_add', cast_mul', cast_mul']
  push_cast; nlinarith [hr]

theorem le_ab (a v : Nat) : (a:ℝ)*((v:ℝ)-1000) + 2000000 ≤ ((ab a v : Nat) : ℝ) := by
  unfold ab
  rcases le_or_gt (Nat.mul 1000 a) (Nat.add (Nat.mul a v) 2000000) with h | h
  · rw [show Nat.sub (Nat.add (Nat.mul a v) 2000000) (Nat.mul 1000 a) =
        (Nat.add (Nat.mul a v) 2000000) - (Nat.mul 1000 a) from rfl, Nat.cast_sub h,
      cast_add', cast_mul', cast_mul']
    push_cast; nlinarith
  · have : (((Nat.add (Nat.mul a v) 2000000) : Nat) : ℝ) < ((Nat.mul 1000 a : Nat) : ℝ) := by
      exact_mod_cast h
    rw [cast_add', cast_mul', cast_mul'] at this
    have h0 : (0:ℝ) ≤ ((Nat.sub (Nat.add (Nat.mul a v) 2000000) (Nat.mul 1000 a) : Nat) : ℝ) :=
      Nat.cast_nonneg _
    push_cast at this
    nlinarith

private theorem unit_l1' (a b c d : ℝ) (h : a^2+b^2=1) (k : c^2+d^2=1) :
    1 ≤ |a*c+b*d|+|a*d-b*c| := by
  have eq : (a*c+b*d)^2+(a*d-b*c)^2=1 := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by ring
      _ = 1 := by rw [h,k]; norm_num
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < 1+(|a*c+b*d|+|a*d-b*c|) by positivity)
  nlinarith only [eq,hh,sq_abs (a*c+b*d),sq_abs (a*d-b*c),mul_nonneg (abs_nonneg (a*c+b*d)) (abs_nonneg (a*d-b*c))]

private theorem abs_le_one_of {a b : ℝ} (h : a^2+b^2=1) : |a| ≤ 1 ∧ |b| ≤ 1 := by
  constructor
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a+1), sq_nonneg (a-1)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b+1), sq_nonneg (b-1)]

set_option maxHeartbeats 4000000 in
theorem gap_le {t q : Band} {a b c d : ℝ} (ht : Fit t a b) (hq : Fit q c d)
    (u : a^2+b^2=1) (w : c^2+d^2=1) :
    ((gap t q : Nat) : ℝ) ≤ 1000000*(1+|a*c+b*d|+|a*d-b*c|) := by
  obtain ⟨ta1, ta2, tb1, tb2⟩ := ht
  obtain ⟨qa1, qa2, qb1, qb2⟩ := hq
  obtain ⟨ha, hb⟩ := abs_le_one_of u
  obtain ⟨hc, hd⟩ := abs_le_one_of w
  rw [abs_le] at ha hb hc hd
  set A := 1000*a; set B := 1000*b + 1000; set C := 1000*c; set D := 1000*d + 1000
  
  have eAC : 1000000*(a*c) = A*C := by simp only [A, C]; ring
  have eBD : 1000000*(b*d) = (B-1000)*(D-1000) := by simp only [B, D]; ring
  have eAD : 1000000*(a*d) = A*(D-1000) := by simp only [A, D]; ring
  have eBC : 1000000*(b*c) = C*(B-1000) := by simp only [B, C]; ring
  
  have bdmin : ((nmin (nmin (bb t.bl q.bl) (bb t.bl q.bh)) (nmin (bb t.bh q.bl) (bb t.bh q.bh)) : Nat) : ℝ)
      ≤ (B-1000)*(D-1000) + 1000000 := by
    have cm := corner_min (u := B - 1000) (v := D - 1000) (ul := (t.bl:ℝ) - 1000) (uh := (t.bh:ℝ) - 1000)
      (vl := (q.bl:ℝ) - 1000) (vh := (q.bh:ℝ) - 1000) (by linarith) (by linarith) (by linarith) (by linarith)
    have hpos : 0 ≤ (B-1000)*(D-1000) + 1000000 := by
      have : (B-1000)*(D-1000) = 1000000*(b*d) := by rw [eBD]
      nlinarith [abs_le.mpr hb, abs_le.mpr hd, abs_mul b d, abs_nonneg (b*d)]
    simp only [cast_nmin]
    rcases min_le_iff.mp cm with k | k <;> rcases min_le_iff.mp k with k | k
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (bb_le (by linarith) hpos))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (bb_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (bb_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (bb_le (by linarith) hpos))
  have p1le : ((Nat.sub (Nat.add (Nat.mul t.al q.al)
      (nmin (nmin (bb t.bl q.bl) (bb t.bl q.bh)) (nmin (bb t.bh q.bl) (bb t.bh q.bh)))) 1000000 : Nat) : ℝ)
      ≤ |A*C + (B-1000)*(D-1000)| := by
    apply sub_le_of _ (abs_nonneg _)
    rw [cast_add', cast_mul']
    have hac : (t.al:ℝ)*(q.al:ℝ) ≤ A*C :=
      mul_le_mul ta1 qa1 (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg t.al : (0:ℝ) ≤ t.al)])
    push_cast
    linarith [le_abs_self (A*C + (B-1000)*(D-1000))]
  
  have adlo : ((nmin (nmin (ab t.al q.bl) (ab t.al q.bh)) (nmin (ab t.ah q.bl) (ab t.ah q.bh)) : Nat) : ℝ)
      ≤ A*(D-1000) + 2000000 := by
    have cm := corner_min (u := A) (v := D - 1000) (ul := (t.al:ℝ)) (uh := (t.ah:ℝ))
      (vl := (q.bl:ℝ) - 1000) (vh := (q.bh:ℝ) - 1000) ta1 ta2 (by linarith) (by linarith)
    have hpos : 0 ≤ A*(D-1000) + 2000000 := by
      have : A*(D-1000) = 1000000*(a*d) := by rw [eAD]
      nlinarith [abs_le.mpr ha, abs_le.mpr hd, abs_mul a d, abs_nonneg (a*d)]
    simp only [cast_nmin]
    rcases min_le_iff.mp cm with k | k <;> rcases min_le_iff.mp k with k | k
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (ab_le (by linarith) hpos))
  have adhi : A*(D-1000) + 2000000 ≤
      ((nmax (nmax (ab t.al q.bl) (ab t.al q.bh)) (nmax (ab t.ah q.bl) (ab t.ah q.bh)) : Nat) : ℝ) := by
    have cm := corner_max (u := A) (v := D - 1000) (ul := (t.al:ℝ)) (uh := (t.ah:ℝ))
      (vl := (q.bl:ℝ) - 1000) (vh := (q.bh:ℝ) - 1000) ta1 ta2 (by linarith) (by linarith)
    simp only [cast_nmax]
    rcases le_max_iff.mp cm with k | k <;> rcases le_max_iff.mp k with k | k
    · exact (by linarith [le_ab t.al q.bl] : _ ≤ ((ab t.al q.bl : Nat):ℝ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (by linarith [le_ab t.al q.bh] : _ ≤ ((ab t.al q.bh : Nat):ℝ)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (by linarith [le_ab t.ah q.bl] : _ ≤ ((ab t.ah q.bl : Nat):ℝ)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (by linarith [le_ab t.ah q.bh] : _ ≤ ((ab t.ah q.bh : Nat):ℝ)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have bclo : ((nmin (nmin (ab q.al t.bl) (ab q.al t.bh)) (nmin (ab q.ah t.bl) (ab q.ah t.bh)) : Nat) : ℝ)
      ≤ C*(B-1000) + 2000000 := by
    have cm := corner_min (u := C) (v := B - 1000) (ul := (q.al:ℝ)) (uh := (q.ah:ℝ))
      (vl := (t.bl:ℝ) - 1000) (vh := (t.bh:ℝ) - 1000) qa1 qa2 (by linarith) (by linarith)
    have hpos : 0 ≤ C*(B-1000) + 2000000 := by
      have : C*(B-1000) = 1000000*(b*c) := by rw [eBC]
      nlinarith [abs_le.mpr hb, abs_le.mpr hc, abs_mul b c, abs_nonneg (b*c)]
    simp only [cast_nmin]
    rcases min_le_iff.mp cm with k | k <;> rcases min_le_iff.mp k with k | k
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (ab_le (by linarith) hpos))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (ab_le (by linarith) hpos))
  have bchi : C*(B-1000) + 2000000 ≤
      ((nmax (nmax (ab q.al t.bl) (ab q.al t.bh)) (nmax (ab q.ah t.bl) (ab q.ah t.bh)) : Nat) : ℝ) := by
    have cm := corner_max (u := C) (v := B - 1000) (ul := (q.al:ℝ)) (uh := (q.ah:ℝ))
      (vl := (t.bl:ℝ) - 1000) (vh := (t.bh:ℝ) - 1000) qa1 qa2 (by linarith) (by linarith)
    simp only [cast_nmax]
    rcases le_max_iff.mp cm with k | k <;> rcases le_max_iff.mp k with k | k
    · exact (by linarith [le_ab q.al t.bl] : _ ≤ ((ab q.al t.bl : Nat):ℝ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (by linarith [le_ab q.al t.bh] : _ ≤ ((ab q.al t.bh : Nat):ℝ)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (by linarith [le_ab q.ah t.bl] : _ ≤ ((ab q.ah t.bl : Nat):ℝ)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (by linarith [le_ab q.ah t.bh] : _ ≤ ((ab q.ah t.bh : Nat):ℝ)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have p2le : ((nmax (Nat.sub (nmin (nmin (ab t.al q.bl) (ab t.al q.bh)) (nmin (ab t.ah q.bl) (ab t.ah q.bh)))
        (nmax (nmax (ab q.al t.bl) (ab q.al t.bh)) (nmax (ab q.ah t.bl) (ab q.ah t.bh))))
      (Nat.sub (nmin (nmin (ab q.al t.bl) (ab q.al t.bh)) (nmin (ab q.ah t.bl) (ab q.ah t.bh)))
        (nmax (nmax (ab t.al q.bl) (ab t.al q.bh)) (nmax (ab t.ah q.bl) (ab t.ah q.bh)))) : Nat) : ℝ)
      ≤ |A*(D-1000) - C*(B-1000)| := by
    rw [cast_nmax]
    apply max_le
    · exact sub_le_of (by linarith [le_abs_self (A*(D-1000) - C*(B-1000))]) (abs_nonneg _)
    · exact sub_le_of (by linarith [neg_abs_le (A*(D-1000) - C*(B-1000))]) (abs_nonneg _)
  have l1 := unit_l1' a b c d u w
  have e1 : |A*C + (B-1000)*(D-1000)| = 1000000*|a*c+b*d| := by
    rw [← eAC, ← eBD, ← mul_add, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1000000)]
  have e2 : |A*(D-1000) - C*(B-1000)| = 1000000*|a*d-b*c| := by
    rw [← eAD, ← eBC, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1000000)]
  unfold gap
  simp only []
  rw [cast_nmax]
  apply max_le
  · norm_num; nlinarith [l1]
  · rw [cast_add', cast_add']
    push_cast
    linarith [p1le, p2le, e1, e2]

end NF

namespace NF

def Sep (a b c d dx dy : ℝ) : Prop :=
  let g := (1+|a*c+b*d|+|a*d-b*c|)/2
  g ≤ |a*dx+b*dy| ∨ g ≤ |-b*dx+a*dy| ∨ g ≤ |c*dx+d*dy| ∨ g ≤ |-d*dx+c*dy|

theorem sec_sound {al be pi pj ni nj g : Nat} {u v : ℝ} (hs : sec al be pi pj ni nj g = true)
    (hu : u ≤ (pi:ℝ) - ni) (hv : v ≤ (pj:ℝ) - nj) : (al:ℝ)*u + (be:ℝ)*v < g := by
  unfold sec at hs
  rw [nlt_eq] at hs
  have hs' : ((Nat.add (Nat.mul al pi) (Nat.mul be pj) : Nat) : ℝ) <
      ((Nat.add g (Nat.add (Nat.mul al ni) (Nat.mul be nj)) : Nat) : ℝ) := by exact_mod_cast hs
  simp only [cast_add', cast_mul'] at hs'
  have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg al)
  have h2 := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg be)
  nlinarith

theorem fin4 {g : ℝ} {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (e1 : x1 < g) (e2 : x2 < g) (e3 : x3 < g) (e4 : x4 < g)
    (h1 : y1 = x1) (h2 : y2 = x2) (h3 : y3 = x3) (h4 : y4 = x4) : y1 < g ∧ y2 < g ∧ y3 < g ∧ y4 < g :=
  ⟨h1 ▸ e1, h2 ▸ e2, h3 ▸ e3, h4 ▸ e4⟩

set_option maxHeartbeats 4000000 in
theorem corner_sound {a b' : Nat} {P R : Oct} {g : Nat} {DX DY : ℝ}
    (hc : corner a b' P R g = true)
    (G0 : DX ≤ (R.xh:ℝ) - P.xl) (G1 : DX+DY ≤ (R.sh:ℝ) - P.sl) (G2 : DY ≤ (R.yh:ℝ) - P.yl)
    (G3 : -DX+DY ≤ (P.th:ℝ) - R.tl) (G4 : -DX ≤ (P.xh:ℝ) - R.xl) (G5 : -DX-DY ≤ (P.sh:ℝ) - R.sl)
    (G6 : -DY ≤ (P.yh:ℝ) - R.yl) (G7 : DX-DY ≤ (R.th:ℝ) - P.tl) :
    (a:ℝ)*DX + ((b':ℝ)-1000)*DY < g ∧ -((b':ℝ)-1000)*DX + (a:ℝ)*DY < g ∧
    -(a:ℝ)*DX - ((b':ℝ)-1000)*DY < g ∧ ((b':ℝ)-1000)*DX - (a:ℝ)*DY < g := by
  unfold corner at hc
  simp only [] at hc
  rcases Bool.eq_false_or_eq_true (Nat.ble 1000 b') with hpos | hpos
  · have hb : 1000 ≤ b' := Nat.le_of_ble_eq_true hpos
    have hm : (((Nat.sub b' 1000 : Nat)) : ℝ) = (b':ℝ) - 1000 := by
      rw [show Nat.sub b' 1000 = b' - 1000 from rfl, Nat.cast_sub hb]; norm_num
    rw [hpos] at hc
    simp only [Bool.cond_true] at hc
    rcases Bool.eq_false_or_eq_true (Nat.ble (Nat.sub b' 1000) a) with hsm | hsm
    · have hle : Nat.sub b' 1000 ≤ a := Nat.le_of_ble_eq_true hsm
      have hal : ((Nat.sub a (Nat.sub b' 1000) : Nat) : ℝ) = (a:ℝ) - ((b':ℝ) - 1000) := by
        rw [show Nat.sub a (Nat.sub b' 1000) = a - (Nat.sub b' 1000) from rfl, Nat.cast_sub hle, hm]
      rw [hsm] at hc
      simp only [Bool.cond_true, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨s0, s2⟩, s4⟩, s6⟩ := hc
      have e0 := sec_sound s0 G0 G1
      have e2 := sec_sound s2 G2 G3
      have e4 := sec_sound s4 G4 G5
      have e6 := sec_sound s6 G6 G7
      rw [hal, hm] at e0 e2 e4 e6
      exact fin4 e0 e2 e4 e6 (by ring) (by ring) (by ring) (by ring)
    · have hgt : ¬ Nat.sub b' 1000 ≤ a := Nat.not_le_of_not_ble_eq_true (by rw [hsm]; decide)
      have hbe : ((Nat.sub (Nat.sub b' 1000) a : Nat) : ℝ) = ((b':ℝ) - 1000) - a := by
        rw [show Nat.sub (Nat.sub b' 1000) a = (Nat.sub b' 1000) - a from rfl, Nat.cast_sub (by omega), hm]
      rw [hsm] at hc
      simp only [Bool.cond_false, Bool.not_true, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨s1, s3⟩, s5⟩, s7⟩ := hc
      have e1 := sec_sound s1 G1 G2
      have e3 := sec_sound s3 G3 G4
      have e5 := sec_sound s5 G5 G6
      have e7 := sec_sound s7 G7 G0
      rw [hbe] at e1 e3 e5 e7
      exact fin4 e1 e3 e5 e7 (by ring) (by ring) (by ring) (by ring)
  · have hb : ¬ 1000 ≤ b' := Nat.not_le_of_not_ble_eq_true (by rw [hpos]; decide)
    have hm : (((Nat.sub 1000 b' : Nat)) : ℝ) = 1000 - (b':ℝ) := by
      rw [show Nat.sub 1000 b' = 1000 - b' from rfl, Nat.cast_sub (by omega)]; norm_num
    rw [hpos] at hc
    simp only [Bool.cond_false] at hc
    rcases Bool.eq_false_or_eq_true (Nat.ble (Nat.sub 1000 b') a) with hsm | hsm
    · have hle : Nat.sub 1000 b' ≤ a := Nat.le_of_ble_eq_true hsm
      have hbe : ((Nat.sub a (Nat.sub 1000 b') : Nat) : ℝ) = (a:ℝ) - (1000 - (b':ℝ)) := by
        rw [show Nat.sub a (Nat.sub 1000 b') = a - (Nat.sub 1000 b') from rfl, Nat.cast_sub hle, hm]
      rw [hsm] at hc
      simp only [Bool.cond_true, Bool.not_false, Bool.cond_false, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨s1, s3⟩, s5⟩, s7⟩ := hc
      have e1 := sec_sound s1 G1 G2
      have e3 := sec_sound s3 G3 G4
      have e5 := sec_sound s5 G5 G6
      have e7 := sec_sound s7 G7 G0
      rw [hm, hbe] at e1 e3 e5 e7
      exact fin4 e7 e1 e3 e5 (by ring) (by ring) (by ring) (by ring)
    · have hgt : ¬ Nat.sub 1000 b' ≤ a := Nat.not_le_of_not_ble_eq_true (by rw [hsm]; decide)
      have hal : ((Nat.sub (Nat.sub 1000 b') a : Nat) : ℝ) = (1000 - (b':ℝ)) - a := by
        rw [show Nat.sub (Nat.sub 1000 b') a = (Nat.sub 1000 b') - a from rfl, Nat.cast_sub (by omega), hm]
      rw [hsm] at hc
      simp only [Bool.cond_false, Bool.not_false, Bool.cond_true, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨s0, s2⟩, s4⟩, s6⟩ := hc
      have e0 := sec_sound s0 G0 G1
      have e2 := sec_sound s2 G2 G3
      have e4 := sec_sound s4 G4 G5
      have e6 := sec_sound s6 G6 G7
      rw [hal] at e0 e2 e4 e6
      exact fin4 e6 e0 e2 e4 (by ring) (by ring) (by ring) (by ring)

end NF

namespace NF

set_option maxHeartbeats 4000000 in
theorem axes_sound {t : Band} {P R : Oct} {g : Nat} {DX DY : ℝ}
    (h1 : corner t.al t.bl P R g = true) (h2 : corner t.al t.bh P R g = true)
    (h3 : corner t.ah t.bl P R g = true) (h4 : corner t.ah t.bh P R g = true)
    (G0 : DX ≤ (R.xh:ℝ) - P.xl) (G1 : DX+DY ≤ (R.sh:ℝ) - P.sl) (G2 : DY ≤ (R.yh:ℝ) - P.yl)
    (G3 : -DX+DY ≤ (P.th:ℝ) - R.tl) (G4 : -DX ≤ (P.xh:ℝ) - R.xl) (G5 : -DX-DY ≤ (P.sh:ℝ) - R.sl)
    (G6 : -DY ≤ (P.yh:ℝ) - R.yl) (G7 : DX-DY ≤ (R.th:ℝ) - P.tl) :
    ∀ z ∈ IntervalSep.axes ⟨(t.al:ℤ), (t.ah:ℤ)⟩ ⟨(t.bl:ℤ) - 1000, (t.bh:ℤ) - 1000⟩,
      (z.1:ℝ)*DX + (z.2:ℝ)*DY < g := by
  have k1 := corner_sound h1 G0 G1 G2 G3 G4 G5 G6 G7
  have k2 := corner_sound h2 G0 G1 G2 G3 G4 G5 G6 G7
  have k3 := corner_sound h3 G0 G1 G2 G3 G4 G5 G6 G7
  have k4 := corner_sound h4 G0 G1 G2 G3 G4 G5 G6 G7
  intro z hz
  simp only [IntervalSep.axes, IntervalSep.I.ends, IntervalSep.dirs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with ((((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))) | ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)))
  all_goals
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, neg_sub]
    first
    | linarith [k1.1, k1.2.1, k1.2.2.1, k1.2.2.2]
    | linarith [k2.1, k2.2.1, k2.2.2.1, k2.2.2.2]
    | linarith [k3.1, k3.2.1, k3.2.2.1, k3.2.2.2]
    | linarith [k4.1, k4.2.1, k4.2.2.1, k4.2.2.2]

set_option maxHeartbeats 4000000 in
theorem pair_sound {t q : Band} {P R : Oct} {a b c d xi yi xj yj : ℝ}
    (ht : Fit t a b) (hq : Fit q c d) (u : a^2+b^2=1) (w : c^2+d^2=1)
    (hP : Holds P (2*(10000*xi)) (2*(10000*yi)) 100000)
    (hR : Holds R (2*(10000*xj)) (2*(10000*yj)) 100000)
    (sep : Sep a b c d (xj-xi) (yj-yi))
    (hg : pair t P q R = true) : False := by
  unfold pair at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hg
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hR
  set DX := 2*(10000*xj) - 2*(10000*xi) with hDX
  set DY := 2*(10000*yj) - 2*(10000*yi) with hDY
  have G0 : DX ≤ (R.xh:ℝ) - P.xl := by linarith
  have G1 : DX+DY ≤ (R.sh:ℝ) - P.sl := by linarith
  have G2 : DY ≤ (R.yh:ℝ) - P.yl := by linarith
  have G3 : -DX+DY ≤ (P.th:ℝ) - R.tl := by linarith
  have G4 : -DX ≤ (P.xh:ℝ) - R.xl := by linarith
  have G5 : -DX-DY ≤ (P.sh:ℝ) - R.sl := by linarith
  have G6 : -DY ≤ (P.yh:ℝ) - R.yl := by linarith
  have G7 : DX-DY ≤ (R.th:ℝ) - P.tl := by linarith
  have gl := gap_le ht hq u w
  have hgv : ((Nat.mul 10 (gap t q) : Nat) : ℝ) = 10 * ((gap t q : Nat) : ℝ) := by
    rw [cast_mul']; norm_num
  have axT := axes_sound c1 c2 c3 c4 G0 G1 G2 G3 G4 G5 G6 G7
  have axQ := axes_sound c5 c6 c7 c8 G0 G1 G2 G3 G4 G5 G6 G7
  rw [hgv] at axT axQ
  obtain ⟨ta1, ta2, tb1, tb2⟩ := ht
  obtain ⟨qa1, qa2, qb1, qb2⟩ := hq
  have hA : (⟨(t.al:ℤ), (t.ah:ℤ)⟩ : IntervalSep.I).Holds (1000*a) := by
    constructor <;> push_cast <;> linarith
  have hB : (⟨(t.bl:ℤ) - 1000, (t.bh:ℤ) - 1000⟩ : IntervalSep.I).Holds (1000*b) := by
    constructor <;> push_cast <;> linarith
  have hC : (⟨(q.al:ℤ), (q.ah:ℤ)⟩ : IntervalSep.I).Holds (1000*c) := by
    constructor <;> push_cast <;> linarith
  have hD : (⟨(q.bl:ℤ) - 1000, (q.bh:ℤ) - 1000⟩ : IntervalSep.I).Holds (1000*d) := by
    constructor <;> push_cast <;> linarith
  obtain ⟨cpA, cpB⟩ := IntervalSep.corner_projection _ _ hA hB (xj-xi) (yj-yi)
  obtain ⟨cpC, cpD⟩ := IntervalSep.corner_projection _ _ hC hD (xj-xi) (yj-yi)
  have scale (z : ℤ × ℤ) : (z.1:ℝ)*DX + (z.2:ℝ)*DY = 20000*((z.1:ℝ)*(xj-xi) + (z.2:ℝ)*(yj-yi)) := by
    rw [hDX, hDY]; ring
  set gs := (1+|a*c+b*d|+|a*d-b*c|)/2 with hgs
  have l10 : 10 * ((gap t q : Nat) : ℝ) ≤ 20000000 * gs := by rw [hgs]; linarith
  have abs1000 (v : ℝ) : |1000*v| = 1000*|v| := by
    rw [abs_mul]; norm_num
  rcases sep with s | s | s | s
  · obtain ⟨z, hz, hzle⟩ := cpA
    have e := axT z hz
    rw [scale] at e
    have h' : |1000*a*(xj-xi) + 1000*b*(yj-yi)| = 1000*|a*(xj-xi)+b*(yj-yi)| := by
      rw [← abs1000]; ring_nf
    rw [h'] at hzle
    linarith
  · obtain ⟨z, hz, hzle⟩ := cpB
    have e := axT z hz
    rw [scale] at e
    have h' : |-(1000*b)*(xj-xi) + 1000*a*(yj-yi)| = 1000*|-b*(xj-xi)+a*(yj-yi)| := by
      rw [← abs1000]; ring_nf
    rw [h'] at hzle
    linarith
  · obtain ⟨z, hz, hzle⟩ := cpC
    have e := axQ z hz
    rw [scale] at e
    have h' : |1000*c*(xj-xi) + 1000*d*(yj-yi)| = 1000*|c*(xj-xi)+d*(yj-yi)| := by
      rw [← abs1000]; ring_nf
    rw [h'] at hzle
    linarith
  · obtain ⟨z, hz, hzle⟩ := cpD
    have e := axQ z hz
    rw [scale] at e
    have h' : |-(1000*d)*(xj-xi) + 1000*c*(yj-yi)| = 1000*|-d*(xj-xi)+c*(yj-yi)| := by
      rw [← abs1000]; ring_nf
    rw [h'] at hzle
    linarith

end NF

namespace NF

abbrev Row := Band × Oct

def RowsSeen (rows : List Row) (x y a b : ℝ) : Prop :=
  ∃ r ∈ rows, Fit r.1 a b ∧ Holds r.2 (10000*x) (10000*y) 50000

def bankOf (rows : List Row) : List Frame := rows.map fun r => (r.1, close2 r.2)

theorem seen_bankOf {rows : List Row} {x y a b : ℝ} (h : RowsSeen rows x y a b) :
    Seen (bankOf rows) x y a b := by
  obtain ⟨r, hr, hf, hh⟩ := h
  exact ⟨(r.1, close2 r.2), List.mem_map.mpr ⟨r, hr, rfl⟩, hf, close2_sound hh⟩

def excludes (q : Band) (o : Oct) (gs : List Frame) : Bool :=
  let c := close2 o
  empty c || gs.all (fun f => pair q c f.1 f.2)

theorem excludes_sound {q : Band} {o : Oct} {gs : List Frame} {xi yi ai bi xj yj aj bj : ℝ}
    (u : ai^2+bi^2=1) (v : aj^2+bj^2=1) (fit : Fit q ai bi) (obs : Seen gs xj yj aj bj)
    (sep : Sep ai bi aj bj (xj-xi) (yj-yi)) (e : excludes q o gs = true) :
    ¬ Holds o (10000*xi) (10000*yi) 50000 := by
  intro hh
  have hc := close2_sound hh
  unfold excludes at e
  simp only [Bool.or_eq_true] at e
  rcases e with he | he
  · exact empty_sound he hc
  · obtain ⟨f, hf, ff, fh⟩ := obs
    exact pair_sound fit ff u v hc fh sep (List.all_eq_true.mp he f hf)

def excludesGrouped (q : Band) (o : Oct) (bank : List Frame) (lens : List Nat) : Bool :=
  match grouped lens bank with
  | some gs => excludes q o gs
  | none => false

theorem excludesGrouped_sound {q : Band} {o : Oct} {bank : List Frame} {lens : List Nat}
    {xi yi ai bi xj yj aj bj : ℝ}
    (u : ai^2+bi^2=1) (v : aj^2+bj^2=1) (fit : Fit q ai bi) (obs : Seen bank xj yj aj bj)
    (sep : Sep ai bi aj bj (xj-xi) (yj-yi)) (e : excludesGrouped q o bank lens = true) :
    ¬ Holds o (10000*xi) (10000*yi) 50000 := by
  unfold excludesGrouped at e
  split at e
  next gs ok => exact excludes_sound u v fit (grouped_live lens bank gs ok obs) sep e
  next => simp at e

def setB (o : Oct) (k v : Nat) : Oct :=
  match k with
  | 0 => { o with xl := nmax o.xl v }
  | 1 => { o with xh := nmin o.xh v }
  | 2 => { o with sl := nmax o.sl v }
  | 3 => { o with sh := nmin o.sh v }
  | 4 => { o with yl := nmax o.yl v }
  | 5 => { o with yh := nmin o.yh v }
  | 6 => { o with tl := nmax o.tl v }
  | 7 => { o with th := nmin o.th v }
  | _ => o

def rev (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | _ => 8

theorem cut_sound {o : Oct} {X Y T : ℝ} {k v : Nat} (hk : k < 8) (hh : Holds o X Y T)
    (he : ¬ Holds (setB o (rev k) v) X Y T) : Holds (setB o k v) X Y T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hh
  interval_cases k <;> simp only [setB, rev, Holds, cast_nmin, cast_nmax, max_le_iff, le_min_iff] at he ⊢
  · have hv : (v:ℝ) ≤ X := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, ⟨h2, hc.le⟩, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, hv⟩, h2, h3, h4, h5, h6, h7, h8⟩
  · have hv : X ≤ (v:ℝ) := by
      by_contra hc; rw [not_le] at hc; exact he ⟨⟨h1, hc.le⟩, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, ⟨h2, hv⟩, h3, h4, h5, h6, h7, h8⟩
  · have hv : (v:ℝ) ≤ X+Y := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, h3, ⟨h4, hc.le⟩, h5, h6, h7, h8⟩
    exact ⟨h1, h2, ⟨h3, hv⟩, h4, h5, h6, h7, h8⟩
  · have hv : X+Y ≤ (v:ℝ) := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, ⟨h3, hc.le⟩, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, ⟨h4, hv⟩, h5, h6, h7, h8⟩
  · have hv : (v:ℝ) ≤ Y := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, h3, h4, h5, ⟨h6, hc.le⟩, h7, h8⟩
    exact ⟨h1, h2, h3, h4, ⟨h5, hv⟩, h6, h7, h8⟩
  · have hv : Y ≤ (v:ℝ) := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, h3, h4, ⟨h5, hc.le⟩, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, ⟨h6, hv⟩, h7, h8⟩
  · have hv : (v:ℝ) ≤ X-Y+T := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, h3, h4, h5, h6, h7, ⟨h8, hc.le⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, ⟨h7, hv⟩, h8⟩
  · have hv : X-Y+T ≤ (v:ℝ) := by
      by_contra hc; rw [not_le] at hc; exact he ⟨h1, h2, h3, h4, h5, h6, ⟨h7, hc.le⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, ⟨h8, hv⟩⟩

structure GAct where
  src : Nat
  k : Nat
  v : Nat
  lens : List Nat

def grun (test : Nat → List Nat → Oct → Bool) (o : Oct) : List GAct → Option Oct
  | [] => some o
  | act :: more =>
    cond (Nat.ble (Nat.succ act.k) 8)
      (grun test (cond (test act.src act.lens (setB o (rev act.k) act.v)) (setB o act.k act.v) o) more)
      (cond (test act.src act.lens o) none (grun test o more))

theorem grun_sound {test : Nat → List Nat → Oct → Bool} {X Y T : ℝ}
    (safe : ∀ s lens o, test s lens o = true → ¬ Holds o X Y T)
    (acts : List GAct) (o : Oct) (hh : Holds o X Y T) :
    ∃ final, grun test o acts = some final ∧ Holds final X Y T := by
  induction acts generalizing o with
  | nil => exact ⟨o, rfl, hh⟩
  | cons act rest ih =>
    simp only [grun]
    rcases Bool.eq_false_or_eq_true (Nat.ble (Nat.succ act.k) 8) with hk | hk
    · rw [hk, Bool.cond_true]
      apply ih
      rcases Bool.eq_false_or_eq_true (test act.src act.lens (setB o (rev act.k) act.v)) with ht | ht
      · rw [ht, Bool.cond_true]
        exact cut_sound (Nat.le_of_ble_eq_true hk) hh (safe _ _ _ ht)
      · rw [ht, Bool.cond_false]; exact hh
    · rw [hk, Bool.cond_false]
      have he : test act.src act.lens o = false :=
        Bool.eq_false_iff.mpr (fun ht => safe _ _ _ ht hh)
      rw [he, Bool.cond_false]
      exact ih o hh

def nth : List (List Frame) → Nat → Option (List Frame)
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, n + 1 => nth bs n

theorem nth_mem : ∀ {bs : List (List Frame)} {n : Nat} {b : List Frame}, nth bs n = some b → b ∈ bs
  | [], _, _, h => by simp [nth] at h
  | c :: cs, 0, b, h => by simp only [nth, Option.some.injEq] at h; subst h; exact List.mem_cons_self
  | c :: cs, n + 1, b, h => List.mem_cons_of_mem _ (nth_mem (bs := cs) (n := n) h)

def gtest (q : Band) (banks : List (List Frame)) (src : Nat) (lens : List Nat) (o : Oct) : Bool :=
  match nth banks src with
  | some bk => excludesGrouped q o bk lens
  | none => false

def stepRows (banks : List (List Frame)) : List Row → List (List GAct) → List Row
  | [], _ => []
  | r :: rs, [] => r :: stepRows banks rs []
  | r :: rs, as :: ass =>
    match grun (gtest r.1 banks) r.2 as with
    | some h => (r.1, h) :: stepRows banks rs ass
    | none => stepRows banks rs ass

def Partners (banks : List (List Frame)) (x y a b : ℝ) : Prop :=
  ∀ bk ∈ banks, ∃ xp yp ap bp : ℝ, ap^2+bp^2=1 ∧ Seen bk xp yp ap bp ∧ Sep a b ap bp (xp-x) (yp-y)

theorem partners_nil {x y a b : ℝ} : Partners [] x y a b := by
  intro bk hbk; simp at hbk

theorem partners_cons {rows : List Row} {rest : List (List Frame)} {x y a b xp yp ap bp : ℝ}
    (up : ap^2+bp^2=1) (hs : RowsSeen rows xp yp ap bp) (sep : Sep a b ap bp (xp-x) (yp-y))
    (hr : Partners rest x y a b) : Partners (bankOf rows :: rest) x y a b := by
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hm
  · exact ⟨xp, yp, ap, bp, up, seen_bankOf hs, sep⟩
  · exact hr bk hm

theorem gtest_safe {banks : List (List Frame)} {q : Band} {x y a b : ℝ}
    (u : a^2+b^2=1) (hp : Partners banks x y a b) (fit : Fit q a b) :
    ∀ s lens o, gtest q banks s lens o = true → ¬ Holds o (10000*x) (10000*y) 50000 := by
  intro s lens o e
  unfold gtest at e
  split at e
  next bk hb =>
    obtain ⟨xp, yp, ap, bp, up, obs, sep⟩ := hp bk (nth_mem hb)
    exact excludesGrouped_sound u up fit obs sep e
  next => simp at e

theorem stepRows_sound {banks : List (List Frame)} {x y a b : ℝ}
    (u : a^2+b^2=1) (hp : Partners banks x y a b) :
    ∀ (rows : List Row) (acts : List (List GAct)),
      RowsSeen rows x y a b → RowsSeen (stepRows banks rows acts) x y a b := by
  intro rows
  induction rows with
  | nil => intro _ h; obtain ⟨r, hr, _⟩ := h; simp at hr
  | cons r rs ih =>
    intro acts h
    obtain ⟨s, hs, hf, hh⟩ := h
    rcases List.mem_cons.mp hs with rfl | hm
    · cases acts with
      | nil => exact ⟨s, List.mem_cons_self, hf, hh⟩
      | cons as ass =>
        obtain ⟨final, hfin, hfh⟩ := grun_sound (gtest_safe u hp hf) as s.2 hh
        simp only [stepRows, hfin]
        exact ⟨(s.1, final), List.mem_cons_self, hf, hfh⟩
    · have tail : RowsSeen rs x y a b := ⟨s, hm, hf, hh⟩
      cases acts with
      | nil =>
        obtain ⟨t, ht, htf, hth⟩ := ih [] tail
        exact ⟨t, List.mem_cons_of_mem _ ht, htf, hth⟩
      | cons as ass =>
        obtain ⟨t, ht, htf, hth⟩ := ih ass tail
        simp only [stepRows]
        split
        · exact ⟨t, List.mem_cons_of_mem _ ht, htf, hth⟩
        · exact ⟨t, ht, htf, hth⟩

theorem stage_sound {banks : List (List Frame)} {rows out : List Row} {acts : List (List GAct)}
    {x y a b : ℝ} (u : a^2+b^2=1) (hp : Partners banks x y a b)
    (h : RowsSeen rows x y a b) (eq : stepRows banks rows acts = out) : RowsSeen out x y a b :=
  eq ▸ stepRows_sound u hp rows acts h

theorem rows_nil {x y a b : ℝ} (h : RowsSeen [] x y a b) : False := by
  obtain ⟨r, hr, _⟩ := h; simp at hr

def binWall (t : Band) : Nat :=
  nmax 5000 (Nat.mul 5 (Nat.add t.al (nmax (Nat.sub t.bl 1000) (Nat.sub 1000 t.bh))))

def startW (B : Oct) (w : Nat) : Oct :=
  ⟨nmax w B.xl, nmin (Nat.sub 46610 w) B.xh,
   nmax B.sl (Nat.add (nmax w B.xl) (nmax w B.yl)),
   nmin B.sh (Nat.add (nmin (Nat.sub 46610 w) B.xh) (nmin (Nat.sub 46610 w) B.yh)),
   nmax w B.yl, nmin (Nat.sub 46610 w) B.yh,
   nmax B.tl (Nat.sub (Nat.add (nmax w B.xl) 50000) (nmin (Nat.sub 46610 w) B.yh)),
   nmin B.th (Nat.sub (Nat.add (nmin (Nat.sub 46610 w) B.xh) 50000) (nmax w B.yl))⟩

theorem binWall_le {t : Band} {A C : ℝ} (ht : Fit t A C) (hw1 : 1 ≤ A + |C|) :
    ((binWall t : Nat) : ℝ) ≤ 10000*(A+|C|)/2 := by
  obtain ⟨ha, _, hb₁, hb₂⟩ := ht
  have near : ((nmax (Nat.sub t.bl 1000) (Nat.sub 1000 t.bh) : Nat) : ℝ) ≤ 1000*|C| := by
    rw [cast_nmax]
    apply max_le
    · exact sub_le_of (by push_cast; linarith [le_abs_self C]) (by positivity)
    · exact sub_le_of (by push_cast; linarith [neg_abs_le C]) (by positivity)
  unfold binWall
  rw [cast_nmax]
  apply max_le
  · push_cast; linarith
  · rw [cast_mul', cast_add']; push_cast; linarith

set_option maxHeartbeats 2000000 in
theorem startW_sound {B : Oct} {w : Nat} {X Y W : ℝ} (hB : Holds B X Y 50000) (hw : (w:ℝ) ≤ W)
    (h0 : 0 ≤ W) (wXL : W ≤ X) (wXH : W ≤ 46610-X) (wYL : W ≤ Y) (wYH : W ≤ 46610-Y) :
    Holds (startW B w) X Y 50000 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  have x0 : (0:ℝ) ≤ X := by linarith
  have y0 : (0:ℝ) ≤ Y := by linarith
  have xl1 : ((nmax w B.xl : Nat) : ℝ) ≤ X := by rw [cast_nmax]; exact max_le (by linarith) b1
  have xh1 : X ≤ ((nmin (Nat.sub 46610 w) B.xh : Nat) : ℝ) := by
    rw [cast_nmin]; exact le_min (le_sub_of (by push_cast; linarith) x0) b2
  have yl1 : ((nmax w B.yl : Nat) : ℝ) ≤ Y := by rw [cast_nmax]; exact max_le (by linarith) b5
  have yh1 : Y ≤ ((nmin (Nat.sub 46610 w) B.yh : Nat) : ℝ) := by
    rw [cast_nmin]; exact le_min (le_sub_of (by push_cast; linarith) y0) b6
  refine ⟨xl1, xh1, ?_, ?_, yl1, yh1, ?_, ?_⟩
  · show ((nmax B.sl (Nat.add (nmax w B.xl) (nmax w B.yl)) : Nat) : ℝ) ≤ X+Y
    rw [cast_nmax]; exact max_le b3 (by rw [cast_add']; linarith)
  · show X+Y ≤ ((nmin B.sh (Nat.add (nmin (Nat.sub 46610 w) B.xh) (nmin (Nat.sub 46610 w) B.yh)) : Nat) : ℝ)
    rw [cast_nmin]; exact le_min b4 (by rw [cast_add']; linarith)
  · show ((nmax B.tl (Nat.sub (Nat.add (nmax w B.xl) 50000) (nmin (Nat.sub 46610 w) B.yh)) : Nat) : ℝ) ≤ X-Y+50000
    rw [cast_nmax]; exact max_le b7 (sub_le_of (by rw [cast_add']; push_cast; linarith) (by linarith))
  · show X-Y+50000 ≤ ((nmin B.th (Nat.sub (Nat.add (nmin (Nat.sub 46610 w) B.xh) 50000) (nmax w B.yl)) : Nat) : ℝ)
    rw [cast_nmin]; exact le_min b8 (le_sub_of (by rw [cast_add']; push_cast; linarith) (by linarith))

def initRows (B : Oct) (bs : List Band) : List Row :=
  (bs.map fun t => (t, startW B (binWall t))).filter fun r => !empty (close2 r.2)

theorem initRows_sound {B : Oct} {bs : List Band} {x y a b : ℝ}
    (hB : Holds B (10000*x) (10000*y) 50000) (ang : ∃ t ∈ bs, Fit t a b) (hw1 : 1 ≤ a + |b|)
    (wXL : 10000*(a+|b|)/2 ≤ 10000*x) (wXH : 10000*(a+|b|)/2 ≤ 46610-10000*x)
    (wYL : 10000*(a+|b|)/2 ≤ 10000*y) (wYH : 10000*(a+|b|)/2 ≤ 46610-10000*y) :
    RowsSeen (initRows B bs) x y a b := by
  obtain ⟨t, ht, hf⟩ := ang
  have hh := startW_sound hB (binWall_le hf hw1) (by positivity) wXL wXH wYL wYH
  refine ⟨(t, startW B (binWall t)), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩, hf, hh⟩
  cases he : empty (close2 (startW B (binWall t))) with
  | false => rfl
  | true => exact absurd (close2_sound hh) (fun hc => empty_sound he hc)

def toR (t : Band) : T1528Ranges.Band := ⟨t.al, t.ah, (t.bl:ℤ) - 1000, (t.bh:ℤ) - 1000⟩

theorem fit_of_toR {t : Band} {a b : ℝ} (h : T1528Ranges.Fit (toR t) a b) : Fit t a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [toR, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] at h1 h2 h3 h4
  exact ⟨h1, h2, by linarith, by linarith⟩

theorem exists_fit_nf (s : Int) (bs : List Band) {a b : ℝ}
    (check : T1528Gen.coveredSign s (bs.map toR) = true) (hunit : a^2+b^2=1) (hnorm : |b| ≤ a)
    (hs : (0 < s → 0 ≤ b) ∧ (s < 0 → b ≤ 0)) : ∃ t ∈ bs, Fit t a b := by
  obtain ⟨t, ht, hf⟩ := T1528Gen.exists_fit_sign s _ check hunit hnorm hs
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact ⟨t0, ht0, fit_of_toR hf⟩

end NF

namespace T1528Data

open NF

def R (q : Band) (a b c d e f g h : Nat) : Row := (q, ⟨a, b, c, d, e, f, g, h⟩)

def A (src k v : Nat) (lens : List Nat) : GAct := ⟨src, k, v, lens⟩

def b0 : Band := ⟨706,720,292,306⟩

def b1 : Band := ⟨719,735,306,321⟩

def b2 : Band := ⟨734,748,321,336⟩

def b3 : Band := ⟨747,761,336,351⟩

def b4 : Band := ⟨760,773,351,365⟩

def b5 : Band := ⟨772,785,365,380⟩

def b6 : Band := ⟨784,797,380,395⟩

def b7 : Band := ⟨796,808,395,410⟩

def b8 : Band := ⟨807,818,410,424⟩

def b9 : Band := ⟨817,828,424,439⟩

def b10 : Band := ⟨827,838,439,454⟩

def b11 : Band := ⟨837,848,454,469⟩

def b12 : Band := ⟨847,856,469,483⟩

def b13 : Band := ⟨855,865,483,498⟩

def b14 : Band := ⟨864,874,498,513⟩

def b15 : Band := ⟨873,882,513,528⟩

def b16 : Band := ⟨881,889,528,542⟩

def b17 : Band := ⟨888,897,542,557⟩

def b18 : Band := ⟨896,904,557,572⟩

def b19 : Band := ⟨903,911,572,587⟩

def b20 : Band := ⟨910,917,587,601⟩

def b21 : Band := ⟨916,924,601,616⟩

def b22 : Band := ⟨923,930,616,631⟩

def b23 : Band := ⟨929,936,631,646⟩

def b24 : Band := ⟨935,941,646,660⟩

def b25 : Band := ⟨940,946,660,675⟩

def b26 : Band := ⟨945,951,675,690⟩

def b27 : Band := ⟨950,956,690,705⟩

def b28 : Band := ⟨955,960,705,719⟩

def b29 : Band := ⟨959,964,719,734⟩

def b30 : Band := ⟨963,968,734,749⟩

def b31 : Band := ⟨967,972,749,764⟩

def b32 : Band := ⟨971,976,764,778⟩

def b33 : Band := ⟨975,979,778,793⟩

def b34 : Band := ⟨978,982,793,808⟩

def b35 : Band := ⟨981,985,808,823⟩

def b36 : Band := ⟨984,987,823,837⟩

def b37 : Band := ⟨986,989,837,852⟩

def b38 : Band := ⟨988,992,852,867⟩

def b39 : Band := ⟨991,994,867,882⟩

def b40 : Band := ⟨993,995,882,896⟩

def b41 : Band := ⟨994,997,896,911⟩

def b42 : Band := ⟨996,998,911,926⟩

def b43 : Band := ⟨997,999,926,941⟩

def b44 : Band := ⟨998,999,941,955⟩

def b45 : Band := ⟨998,1000,955,970⟩

def b46 : Band := ⟨999,1000,970,985⟩

def b47 : Band := ⟨999,1001,985,1000⟩

def b48 : Band := ⟨999,1001,1000,1014⟩

def b49 : Band := ⟨999,1000,1014,1029⟩

def b50 : Band := ⟨999,1000,1029,1044⟩

def b51 : Band := ⟨998,1000,1044,1059⟩

def b52 : Band := ⟨997,999,1059,1073⟩

def b53 : Band := ⟨996,998,1073,1088⟩

def b54 : Band := ⟨994,997,1088,1103⟩

def b55 : Band := ⟨993,995,1103,1118⟩

def b56 : Band := ⟨991,994,1118,1132⟩

def b57 : Band := ⟨989,992,1132,1147⟩

def b58 : Band := ⟨986,990,1147,1162⟩

def b59 : Band := ⟨984,987,1162,1177⟩

def b60 : Band := ⟨981,985,1177,1191⟩

def b61 : Band := ⟨978,982,1191,1206⟩

def b62 : Band := ⟨975,979,1206,1221⟩

def b63 : Band := ⟨971,976,1221,1236⟩

def b64 : Band := ⟨968,972,1236,1250⟩

def b65 : Band := ⟨964,969,1250,1265⟩

def b66 : Band := ⟨960,965,1265,1280⟩

def b67 : Band := ⟨955,961,1280,1295⟩

def b68 : Band := ⟨951,956,1295,1309⟩

def b69 : Band := ⟨946,952,1309,1324⟩

def b70 : Band := ⟨940,947,1324,1339⟩

def b71 : Band := ⟨935,941,1339,1354⟩

def b72 : Band := ⟨929,936,1354,1368⟩

def b73 : Band := ⟨923,930,1368,1383⟩

def b74 : Band := ⟨917,924,1383,1398⟩

def b75 : Band := ⟨910,918,1398,1413⟩

def b76 : Band := ⟨904,911,1413,1427⟩

def b77 : Band := ⟨897,905,1427,1442⟩

def b78 : Band := ⟨889,898,1442,1457⟩

def b79 : Band := ⟨881,890,1457,1472⟩

def b80 : Band := ⟨873,882,1472,1486⟩

def b81 : Band := ⟨865,874,1486,1501⟩

def b82 : Band := ⟨856,866,1501,1516⟩

def b83 : Band := ⟨847,857,1516,1531⟩

def b84 : Band := ⟨838,848,1531,1545⟩

def b85 : Band := ⟨828,839,1545,1560⟩

def b86 : Band := ⟨818,829,1560,1575⟩

def b87 : Band := ⟨807,819,1575,1590⟩

def b88 : Band := ⟨796,808,1590,1604⟩

def b89 : Band := ⟨785,797,1604,1619⟩

def b90 : Band := ⟨773,786,1619,1634⟩

def b91 : Band := ⟨760,774,1634,1649⟩

def b92 : Band := ⟨748,761,1649,1663⟩

def b93 : Band := ⟨735,749,1663,1678⟩

def b94 : Band := ⟨720,736,1678,1693⟩

def b95 : Band := ⟨706,721,1693,1708⟩

def bandsAll : List Band := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91,b92,b93,b94,b95]

theorem cover_bandsAll : T1528Gen.coveredSign (0) (bandsAll.map toR) = true := by decide +kernel

def bandsPos : List Band := [b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91,b92,b93,b94,b95]

theorem cover_bandsPos : T1528Gen.coveredSign (1) (bandsPos.map toR) = true := by decide +kernel

def box0 : Oct := ⟨4925,12825,0,200000,4925,12825,0,200000⟩

def r0v0c0 : List Row := [R b0 7000 12825 14000 25650 7000 12825 44175 55825, R b1 6990 12825 13980 25650 6990 12825 44165 55835, R b2 6990 12825 13980 25650 6990 12825 44165 55835, R b3 6980 12825 13960 25650 6980 12825 44155 55845, R b4 6975 12825 13950 25650 6975 12825 44150 55850, R b5 6960 12825 13920 25650 6960 12825 44135 55865, R b6 6945 12825 13890 25650 6945 12825 44120 55880, R b7 6930 12825 13860 25650 6930 12825 44105 55895, R b8 6915 12825 13830 25650 6915 12825 44090 55910, R b9 6890 12825 13780 25650 6890 12825 44065 55935, R b10 6865 12825 13730 25650 6865 12825 44040 55960, R b11 6840 12825 13680 25650 6840 12825 44015 55985]

def r0v0c1 : List Row := [R b12 6820 12825 13640 25650 6820 12825 43995 56005, R b13 6785 12825 13570 25650 6785 12825 43960 56040, R b14 6755 12825 13510 25650 6755 12825 43930 56070, R b15 6725 12825 13450 25650 6725 12825 43900 56100, R b16 6695 12825 13390 25650 6695 12825 43870 56130, R b17 6655 12825 13310 25650 6655 12825 43830 56170, R b18 6620 12825 13240 25650 6620 12825 43795 56205, R b19 6580 12825 13160 25650 6580 12825 43755 56245, R b20 6545 12825 13090 25650 6545 12825 43720 56280, R b21 6500 12825 13000 25650 6500 12825 43675 56325, R b22 6460 12825 12920 25650 6460 12825 43635 56365, R b23 6415 12825 12830 25650 6415 12825 43590 56410]

def r0v0c2 : List Row := [R b24 6375 12825 12750 25650 6375 12825 43550 56450, R b25 6325 12825 12650 25650 6325 12825 43500 56500, R b26 6275 12825 12550 25650 6275 12825 43450 56550, R b27 6225 12825 12450 25650 6225 12825 43400 56600, R b28 6180 12825 12360 25650 6180 12825 43355 56645, R b29 6125 12825 12250 25650 6125 12825 43300 56700, R b30 6070 12825 12140 25650 6070 12825 43245 56755, R b31 6015 12825 12030 25650 6015 12825 43190 56810, R b32 5965 12825 11930 25650 5965 12825 43140 56860, R b33 5910 12825 11820 25650 5910 12825 43085 56915, R b34 5850 12825 11700 25650 5850 12825 43025 56975, R b35 5790 12825 11580 25650 5790 12825 42965 57035]

def r0v0c3 : List Row := [R b36 5735 12825 11470 25650 5735 12825 42910 57090, R b37 5670 12825 11340 25650 5670 12825 42845 57155, R b38 5605 12825 11210 25650 5605 12825 42780 57220, R b39 5545 12825 11090 25650 5545 12825 42720 57280, R b40 5485 12825 10970 25650 5485 12825 42660 57340, R b41 5415 12825 10830 25650 5415 12825 42590 57410, R b42 5350 12825 10700 25650 5350 12825 42525 57475, R b43 5280 12825 10560 25650 5280 12825 42455 57545, R b44 5215 12825 10430 25650 5215 12825 42390 57610, R b45 5140 12825 10280 25650 5140 12825 42315 57685, R b46 5070 12825 10140 25650 5070 12825 42245 57755, R b47 5000 12825 10000 25650 5000 12825 42175 57825]

def r0v0c4 : List Row := [R b48 5000 12825 10000 25650 5000 12825 42175 57825, R b49 5065 12825 10130 25650 5065 12825 42240 57760, R b50 5140 12825 10280 25650 5140 12825 42315 57685, R b51 5210 12825 10420 25650 5210 12825 42385 57615, R b52 5280 12825 10560 25650 5280 12825 42455 57545, R b53 5345 12825 10690 25650 5345 12825 42520 57480, R b54 5410 12825 10820 25650 5410 12825 42585 57415, R b55 5480 12825 10960 25650 5480 12825 42655 57345, R b56 5545 12825 11090 25650 5545 12825 42720 57280, R b57 5605 12825 11210 25650 5605 12825 42780 57220, R b58 5665 12825 11330 25650 5665 12825 42840 57160, R b59 5730 12825 11460 25650 5730 12825 42905 57095]

def r0v0c5 : List Row := [R b60 5790 12825 11580 25650 5790 12825 42965 57035, R b61 5845 12825 11690 25650 5845 12825 43020 56980, R b62 5905 12825 11810 25650 5905 12825 43080 56920, R b63 5960 12825 11920 25650 5960 12825 43135 56865, R b64 6020 12825 12040 25650 6020 12825 43195 56805, R b65 6070 12825 12140 25650 6070 12825 43245 56755, R b66 6125 12825 12250 25650 6125 12825 43300 56700, R b67 6175 12825 12350 25650 6175 12825 43350 56650, R b68 6230 12825 12460 25650 6230 12825 43405 56595, R b69 6275 12825 12550 25650 6275 12825 43450 56550, R b70 6320 12825 12640 25650 6320 12825 43495 56505, R b71 6370 12825 12740 25650 6370 12825 43545 56455]

def r0v0c6 : List Row := [R b72 6415 12825 12830 25650 6415 12825 43590 56410, R b73 6455 12825 12910 25650 6455 12825 43630 56370, R b74 6500 12825 13000 25650 6500 12825 43675 56325, R b75 6540 12825 13080 25650 6540 12825 43715 56285, R b76 6585 12825 13170 25650 6585 12825 43760 56240, R b77 6620 12825 13240 25650 6620 12825 43795 56205, R b78 6655 12825 13310 25650 6655 12825 43830 56170, R b79 6690 12825 13380 25650 6690 12825 43865 56135, R b80 6725 12825 13450 25650 6725 12825 43900 56100, R b81 6755 12825 13510 25650 6755 12825 43930 56070, R b82 6785 12825 13570 25650 6785 12825 43960 56040, R b83 6815 12825 13630 25650 6815 12825 43990 56010]

def r0v0c7 : List Row := [R b84 6845 12825 13690 25650 6845 12825 44020 55980, R b85 6865 12825 13730 25650 6865 12825 44040 55960, R b86 6890 12825 13780 25650 6890 12825 44065 55935, R b87 6910 12825 13820 25650 6910 12825 44085 55915, R b88 6930 12825 13860 25650 6930 12825 44105 55895, R b89 6945 12825 13890 25650 6945 12825 44120 55880, R b90 6960 12825 13920 25650 6960 12825 44135 55865, R b91 6970 12825 13940 25650 6970 12825 44145 55855, R b92 6985 12825 13970 25650 6985 12825 44160 55840, R b93 6990 12825 13980 25650 6990 12825 44165 55835, R b94 6990 12825 13980 25650 6990 12825 44165 55835, R b95 6995 12825 13990 25650 6995 12825 44170 55830]

def r0v0 : List Row := r0v0c0 ++ r0v0c1 ++ r0v0c2 ++ r0v0c3 ++ r0v0c4 ++ r0v0c5 ++ r0v0c6 ++ r0v0c7

theorem init0 : initRows box0 bandsAll = r0v0 := by decide +kernel

def box1 : Oct := ⟨33785,41685,0,200000,4925,12825,0,200000⟩

def r1v0c0 : List Row := [R b0 33785 39610 40785 52435 7000 12825 70960 82610, R b1 33785 39620 40775 52445 6990 12825 70960 82630, R b2 33785 39620 40775 52445 6990 12825 70960 82630, R b3 33785 39630 40765 52455 6980 12825 70960 82650, R b4 33785 39635 40760 52460 6975 12825 70960 82660, R b5 33785 39650 40745 52475 6960 12825 70960 82690, R b6 33785 39665 40730 52490 6945 12825 70960 82720, R b7 33785 39680 40715 52505 6930 12825 70960 82750, R b8 33785 39695 40700 52520 6915 12825 70960 82780, R b9 33785 39720 40675 52545 6890 12825 70960 82830, R b10 33785 39745 40650 52570 6865 12825 70960 82880, R b11 33785 39770 40625 52595 6840 12825 70960 82930]

def r1v0c1 : List Row := [R b12 33785 39790 40605 52615 6820 12825 70960 82970, R b13 33785 39825 40570 52650 6785 12825 70960 83040, R b14 33785 39855 40540 52680 6755 12825 70960 83100, R b15 33785 39885 40510 52710 6725 12825 70960 83160, R b16 33785 39915 40480 52740 6695 12825 70960 83220, R b17 33785 39955 40440 52780 6655 12825 70960 83300, R b18 33785 39990 40405 52815 6620 12825 70960 83370, R b19 33785 40030 40365 52855 6580 12825 70960 83450, R b20 33785 40065 40330 52890 6545 12825 70960 83520, R b21 33785 40110 40285 52935 6500 12825 70960 83610, R b22 33785 40150 40245 52975 6460 12825 70960 83690, R b23 33785 40195 40200 53020 6415 12825 70960 83780]

def r1v0c2 : List Row := [R b24 33785 40235 40160 53060 6375 12825 70960 83860, R b25 33785 40285 40110 53110 6325 12825 70960 83960, R b26 33785 40335 40060 53160 6275 12825 70960 84060, R b27 33785 40385 40010 53210 6225 12825 70960 84160, R b28 33785 40430 39965 53255 6180 12825 70960 84250, R b29 33785 40485 39910 53310 6125 12825 70960 84360, R b30 33785 40540 39855 53365 6070 12825 70960 84470, R b31 33785 40595 39800 53420 6015 12825 70960 84580, R b32 33785 40645 39750 53470 5965 12825 70960 84680, R b33 33785 40700 39695 53525 5910 12825 70960 84790, R b34 33785 40760 39635 53585 5850 12825 70960 84910, R b35 33785 40820 39575 53645 5790 12825 70960 85030]

def r1v0c3 : List Row := [R b36 33785 40875 39520 53700 5735 12825 70960 85140, R b37 33785 40940 39455 53765 5670 12825 70960 85270, R b38 33785 41005 39390 53830 5605 12825 70960 85400, R b39 33785 41065 39330 53890 5545 12825 70960 85520, R b40 33785 41125 39270 53950 5485 12825 70960 85640, R b41 33785 41195 39200 54020 5415 12825 70960 85780, R b42 33785 41260 39135 54085 5350 12825 70960 85910, R b43 33785 41330 39065 54155 5280 12825 70960 86050, R b44 33785 41395 39000 54220 5215 12825 70960 86180, R b45 33785 41470 38925 54295 5140 12825 70960 86330, R b46 33785 41540 38855 54365 5070 12825 70960 86470, R b47 33785 41610 38785 54435 5000 12825 70960 86610]

def r1v0c4 : List Row := [R b48 33785 41610 38785 54435 5000 12825 70960 86610, R b49 33785 41545 38850 54370 5065 12825 70960 86480, R b50 33785 41470 38925 54295 5140 12825 70960 86330, R b51 33785 41400 38995 54225 5210 12825 70960 86190, R b52 33785 41330 39065 54155 5280 12825 70960 86050, R b53 33785 41265 39130 54090 5345 12825 70960 85920, R b54 33785 41200 39195 54025 5410 12825 70960 85790, R b55 33785 41130 39265 53955 5480 12825 70960 85650, R b56 33785 41065 39330 53890 5545 12825 70960 85520, R b57 33785 41005 39390 53830 5605 12825 70960 85400, R b58 33785 40945 39450 53770 5665 12825 70960 85280, R b59 33785 40880 39515 53705 5730 12825 70960 85150]

def r1v0c5 : List Row := [R b60 33785 40820 39575 53645 5790 12825 70960 85030, R b61 33785 40765 39630 53590 5845 12825 70960 84920, R b62 33785 40705 39690 53530 5905 12825 70960 84800, R b63 33785 40650 39745 53475 5960 12825 70960 84690, R b64 33785 40590 39805 53415 6020 12825 70960 84570, R b65 33785 40540 39855 53365 6070 12825 70960 84470, R b66 33785 40485 39910 53310 6125 12825 70960 84360, R b67 33785 40435 39960 53260 6175 12825 70960 84260, R b68 33785 40380 40015 53205 6230 12825 70960 84150, R b69 33785 40335 40060 53160 6275 12825 70960 84060, R b70 33785 40290 40105 53115 6320 12825 70960 83970, R b71 33785 40240 40155 53065 6370 12825 70960 83870]

def r1v0c6 : List Row := [R b72 33785 40195 40200 53020 6415 12825 70960 83780, R b73 33785 40155 40240 52980 6455 12825 70960 83700, R b74 33785 40110 40285 52935 6500 12825 70960 83610, R b75 33785 40070 40325 52895 6540 12825 70960 83530, R b76 33785 40025 40370 52850 6585 12825 70960 83440, R b77 33785 39990 40405 52815 6620 12825 70960 83370, R b78 33785 39955 40440 52780 6655 12825 70960 83300, R b79 33785 39920 40475 52745 6690 12825 70960 83230, R b80 33785 39885 40510 52710 6725 12825 70960 83160, R b81 33785 39855 40540 52680 6755 12825 70960 83100, R b82 33785 39825 40570 52650 6785 12825 70960 83040, R b83 33785 39795 40600 52620 6815 12825 70960 82980]

def r1v0c7 : List Row := [R b84 33785 39765 40630 52590 6845 12825 70960 82920, R b85 33785 39745 40650 52570 6865 12825 70960 82880, R b86 33785 39720 40675 52545 6890 12825 70960 82830, R b87 33785 39700 40695 52525 6910 12825 70960 82790, R b88 33785 39680 40715 52505 6930 12825 70960 82750, R b89 33785 39665 40730 52490 6945 12825 70960 82720, R b90 33785 39650 40745 52475 6960 12825 70960 82690, R b91 33785 39640 40755 52465 6970 12825 70960 82670, R b92 33785 39625 40770 52450 6985 12825 70960 82640, R b93 33785 39620 40775 52445 6990 12825 70960 82630, R b94 33785 39620 40775 52445 6990 12825 70960 82630, R b95 33785 39615 40780 52440 6995 12825 70960 82620]

def r1v0 : List Row := r1v0c0 ++ r1v0c1 ++ r1v0c2 ++ r1v0c3 ++ r1v0c4 ++ r1v0c5 ++ r1v0c6 ++ r1v0c7

theorem init1 : initRows box1 bandsAll = r1v0 := by decide +kernel

def box2 : Oct := ⟨4925,12825,0,200000,33785,41685,0,200000⟩

def r2v0c0 : List Row := [R b0 7000 12825 40785 52435 33785 39610 17390 29040, R b1 6990 12825 40775 52445 33785 39620 17370 29040, R b2 6990 12825 40775 52445 33785 39620 17370 29040, R b3 6980 12825 40765 52455 33785 39630 17350 29040, R b4 6975 12825 40760 52460 33785 39635 17340 29040, R b5 6960 12825 40745 52475 33785 39650 17310 29040, R b6 6945 12825 40730 52490 33785 39665 17280 29040, R b7 6930 12825 40715 52505 33785 39680 17250 29040, R b8 6915 12825 40700 52520 33785 39695 17220 29040, R b9 6890 12825 40675 52545 33785 39720 17170 29040, R b10 6865 12825 40650 52570 33785 39745 17120 29040, R b11 6840 12825 40625 52595 33785 39770 17070 29040]

def r2v0c1 : List Row := [R b12 6820 12825 40605 52615 33785 39790 17030 29040, R b13 6785 12825 40570 52650 33785 39825 16960 29040, R b14 6755 12825 40540 52680 33785 39855 16900 29040, R b15 6725 12825 40510 52710 33785 39885 16840 29040, R b16 6695 12825 40480 52740 33785 39915 16780 29040, R b17 6655 12825 40440 52780 33785 39955 16700 29040, R b18 6620 12825 40405 52815 33785 39990 16630 29040, R b19 6580 12825 40365 52855 33785 40030 16550 29040, R b20 6545 12825 40330 52890 33785 40065 16480 29040, R b21 6500 12825 40285 52935 33785 40110 16390 29040, R b22 6460 12825 40245 52975 33785 40150 16310 29040, R b23 6415 12825 40200 53020 33785 40195 16220 29040]

def r2v0c2 : List Row := [R b24 6375 12825 40160 53060 33785 40235 16140 29040, R b25 6325 12825 40110 53110 33785 40285 16040 29040, R b26 6275 12825 40060 53160 33785 40335 15940 29040, R b27 6225 12825 40010 53210 33785 40385 15840 29040, R b28 6180 12825 39965 53255 33785 40430 15750 29040, R b29 6125 12825 39910 53310 33785 40485 15640 29040, R b30 6070 12825 39855 53365 33785 40540 15530 29040, R b31 6015 12825 39800 53420 33785 40595 15420 29040, R b32 5965 12825 39750 53470 33785 40645 15320 29040, R b33 5910 12825 39695 53525 33785 40700 15210 29040, R b34 5850 12825 39635 53585 33785 40760 15090 29040, R b35 5790 12825 39575 53645 33785 40820 14970 29040]

def r2v0c3 : List Row := [R b36 5735 12825 39520 53700 33785 40875 14860 29040, R b37 5670 12825 39455 53765 33785 40940 14730 29040, R b38 5605 12825 39390 53830 33785 41005 14600 29040, R b39 5545 12825 39330 53890 33785 41065 14480 29040, R b40 5485 12825 39270 53950 33785 41125 14360 29040, R b41 5415 12825 39200 54020 33785 41195 14220 29040, R b42 5350 12825 39135 54085 33785 41260 14090 29040, R b43 5280 12825 39065 54155 33785 41330 13950 29040, R b44 5215 12825 39000 54220 33785 41395 13820 29040, R b45 5140 12825 38925 54295 33785 41470 13670 29040, R b46 5070 12825 38855 54365 33785 41540 13530 29040, R b47 5000 12825 38785 54435 33785 41610 13390 29040]

def r2v0c4 : List Row := [R b48 5000 12825 38785 54435 33785 41610 13390 29040, R b49 5065 12825 38850 54370 33785 41545 13520 29040, R b50 5140 12825 38925 54295 33785 41470 13670 29040, R b51 5210 12825 38995 54225 33785 41400 13810 29040, R b52 5280 12825 39065 54155 33785 41330 13950 29040, R b53 5345 12825 39130 54090 33785 41265 14080 29040, R b54 5410 12825 39195 54025 33785 41200 14210 29040, R b55 5480 12825 39265 53955 33785 41130 14350 29040, R b56 5545 12825 39330 53890 33785 41065 14480 29040, R b57 5605 12825 39390 53830 33785 41005 14600 29040, R b58 5665 12825 39450 53770 33785 40945 14720 29040, R b59 5730 12825 39515 53705 33785 40880 14850 29040]

def r2v0c5 : List Row := [R b60 5790 12825 39575 53645 33785 40820 14970 29040, R b61 5845 12825 39630 53590 33785 40765 15080 29040, R b62 5905 12825 39690 53530 33785 40705 15200 29040, R b63 5960 12825 39745 53475 33785 40650 15310 29040, R b64 6020 12825 39805 53415 33785 40590 15430 29040, R b65 6070 12825 39855 53365 33785 40540 15530 29040, R b66 6125 12825 39910 53310 33785 40485 15640 29040, R b67 6175 12825 39960 53260 33785 40435 15740 29040, R b68 6230 12825 40015 53205 33785 40380 15850 29040, R b69 6275 12825 40060 53160 33785 40335 15940 29040, R b70 6320 12825 40105 53115 33785 40290 16030 29040, R b71 6370 12825 40155 53065 33785 40240 16130 29040]

def r2v0c6 : List Row := [R b72 6415 12825 40200 53020 33785 40195 16220 29040, R b73 6455 12825 40240 52980 33785 40155 16300 29040, R b74 6500 12825 40285 52935 33785 40110 16390 29040, R b75 6540 12825 40325 52895 33785 40070 16470 29040, R b76 6585 12825 40370 52850 33785 40025 16560 29040, R b77 6620 12825 40405 52815 33785 39990 16630 29040, R b78 6655 12825 40440 52780 33785 39955 16700 29040, R b79 6690 12825 40475 52745 33785 39920 16770 29040, R b80 6725 12825 40510 52710 33785 39885 16840 29040, R b81 6755 12825 40540 52680 33785 39855 16900 29040, R b82 6785 12825 40570 52650 33785 39825 16960 29040, R b83 6815 12825 40600 52620 33785 39795 17020 29040]

def r2v0c7 : List Row := [R b84 6845 12825 40630 52590 33785 39765 17080 29040, R b85 6865 12825 40650 52570 33785 39745 17120 29040, R b86 6890 12825 40675 52545 33785 39720 17170 29040, R b87 6910 12825 40695 52525 33785 39700 17210 29040, R b88 6930 12825 40715 52505 33785 39680 17250 29040, R b89 6945 12825 40730 52490 33785 39665 17280 29040, R b90 6960 12825 40745 52475 33785 39650 17310 29040, R b91 6970 12825 40755 52465 33785 39640 17330 29040, R b92 6985 12825 40770 52450 33785 39625 17360 29040, R b93 6990 12825 40775 52445 33785 39620 17370 29040, R b94 6990 12825 40775 52445 33785 39620 17370 29040, R b95 6995 12825 40780 52440 33785 39615 17380 29040]

def r2v0 : List Row := r2v0c0 ++ r2v0c1 ++ r2v0c2 ++ r2v0c3 ++ r2v0c4 ++ r2v0c5 ++ r2v0c6 ++ r2v0c7

theorem init2 : initRows box2 bandsAll = r2v0 := by decide +kernel

def box3 : Oct := ⟨33785,41685,0,200000,33785,41685,0,200000⟩

def r3v0c0 : List Row := [R b0 33785 39610 67570 79220 33785 39610 44175 55825, R b1 33785 39620 67570 79240 33785 39620 44165 55835, R b2 33785 39620 67570 79240 33785 39620 44165 55835, R b3 33785 39630 67570 79260 33785 39630 44155 55845, R b4 33785 39635 67570 79270 33785 39635 44150 55850, R b5 33785 39650 67570 79300 33785 39650 44135 55865, R b6 33785 39665 67570 79330 33785 39665 44120 55880, R b7 33785 39680 67570 79360 33785 39680 44105 55895, R b8 33785 39695 67570 79390 33785 39695 44090 55910, R b9 33785 39720 67570 79440 33785 39720 44065 55935, R b10 33785 39745 67570 79490 33785 39745 44040 55960, R b11 33785 39770 67570 79540 33785 39770 44015 55985]

def r3v0c1 : List Row := [R b12 33785 39790 67570 79580 33785 39790 43995 56005, R b13 33785 39825 67570 79650 33785 39825 43960 56040, R b14 33785 39855 67570 79710 33785 39855 43930 56070, R b15 33785 39885 67570 79770 33785 39885 43900 56100, R b16 33785 39915 67570 79830 33785 39915 43870 56130, R b17 33785 39955 67570 79910 33785 39955 43830 56170, R b18 33785 39990 67570 79980 33785 39990 43795 56205, R b19 33785 40030 67570 80060 33785 40030 43755 56245, R b20 33785 40065 67570 80130 33785 40065 43720 56280, R b21 33785 40110 67570 80220 33785 40110 43675 56325, R b22 33785 40150 67570 80300 33785 40150 43635 56365, R b23 33785 40195 67570 80390 33785 40195 43590 56410]

def r3v0c2 : List Row := [R b24 33785 40235 67570 80470 33785 40235 43550 56450, R b25 33785 40285 67570 80570 33785 40285 43500 56500, R b26 33785 40335 67570 80670 33785 40335 43450 56550, R b27 33785 40385 67570 80770 33785 40385 43400 56600, R b28 33785 40430 67570 80860 33785 40430 43355 56645, R b29 33785 40485 67570 80970 33785 40485 43300 56700, R b30 33785 40540 67570 81080 33785 40540 43245 56755, R b31 33785 40595 67570 81190 33785 40595 43190 56810, R b32 33785 40645 67570 81290 33785 40645 43140 56860, R b33 33785 40700 67570 81400 33785 40700 43085 56915, R b34 33785 40760 67570 81520 33785 40760 43025 56975, R b35 33785 40820 67570 81640 33785 40820 42965 57035]

def r3v0c3 : List Row := [R b36 33785 40875 67570 81750 33785 40875 42910 57090, R b37 33785 40940 67570 81880 33785 40940 42845 57155, R b38 33785 41005 67570 82010 33785 41005 42780 57220, R b39 33785 41065 67570 82130 33785 41065 42720 57280, R b40 33785 41125 67570 82250 33785 41125 42660 57340, R b41 33785 41195 67570 82390 33785 41195 42590 57410, R b42 33785 41260 67570 82520 33785 41260 42525 57475, R b43 33785 41330 67570 82660 33785 41330 42455 57545, R b44 33785 41395 67570 82790 33785 41395 42390 57610, R b45 33785 41470 67570 82940 33785 41470 42315 57685, R b46 33785 41540 67570 83080 33785 41540 42245 57755, R b47 33785 41610 67570 83220 33785 41610 42175 57825]

def r3v0c4 : List Row := [R b48 33785 41610 67570 83220 33785 41610 42175 57825, R b49 33785 41545 67570 83090 33785 41545 42240 57760, R b50 33785 41470 67570 82940 33785 41470 42315 57685, R b51 33785 41400 67570 82800 33785 41400 42385 57615, R b52 33785 41330 67570 82660 33785 41330 42455 57545, R b53 33785 41265 67570 82530 33785 41265 42520 57480, R b54 33785 41200 67570 82400 33785 41200 42585 57415, R b55 33785 41130 67570 82260 33785 41130 42655 57345, R b56 33785 41065 67570 82130 33785 41065 42720 57280, R b57 33785 41005 67570 82010 33785 41005 42780 57220, R b58 33785 40945 67570 81890 33785 40945 42840 57160, R b59 33785 40880 67570 81760 33785 40880 42905 57095]

def r3v0c5 : List Row := [R b60 33785 40820 67570 81640 33785 40820 42965 57035, R b61 33785 40765 67570 81530 33785 40765 43020 56980, R b62 33785 40705 67570 81410 33785 40705 43080 56920, R b63 33785 40650 67570 81300 33785 40650 43135 56865, R b64 33785 40590 67570 81180 33785 40590 43195 56805, R b65 33785 40540 67570 81080 33785 40540 43245 56755, R b66 33785 40485 67570 80970 33785 40485 43300 56700, R b67 33785 40435 67570 80870 33785 40435 43350 56650, R b68 33785 40380 67570 80760 33785 40380 43405 56595, R b69 33785 40335 67570 80670 33785 40335 43450 56550, R b70 33785 40290 67570 80580 33785 40290 43495 56505, R b71 33785 40240 67570 80480 33785 40240 43545 56455]

def r3v0c6 : List Row := [R b72 33785 40195 67570 80390 33785 40195 43590 56410, R b73 33785 40155 67570 80310 33785 40155 43630 56370, R b74 33785 40110 67570 80220 33785 40110 43675 56325, R b75 33785 40070 67570 80140 33785 40070 43715 56285, R b76 33785 40025 67570 80050 33785 40025 43760 56240, R b77 33785 39990 67570 79980 33785 39990 43795 56205, R b78 33785 39955 67570 79910 33785 39955 43830 56170, R b79 33785 39920 67570 79840 33785 39920 43865 56135, R b80 33785 39885 67570 79770 33785 39885 43900 56100, R b81 33785 39855 67570 79710 33785 39855 43930 56070, R b82 33785 39825 67570 79650 33785 39825 43960 56040, R b83 33785 39795 67570 79590 33785 39795 43990 56010]

def r3v0c7 : List Row := [R b84 33785 39765 67570 79530 33785 39765 44020 55980, R b85 33785 39745 67570 79490 33785 39745 44040 55960, R b86 33785 39720 67570 79440 33785 39720 44065 55935, R b87 33785 39700 67570 79400 33785 39700 44085 55915, R b88 33785 39680 67570 79360 33785 39680 44105 55895, R b89 33785 39665 67570 79330 33785 39665 44120 55880, R b90 33785 39650 67570 79300 33785 39650 44135 55865, R b91 33785 39640 67570 79280 33785 39640 44145 55855, R b92 33785 39625 67570 79250 33785 39625 44160 55840, R b93 33785 39620 67570 79240 33785 39620 44165 55835, R b94 33785 39620 67570 79240 33785 39620 44165 55835, R b95 33785 39615 67570 79230 33785 39615 44170 55830]

def r3v0 : List Row := r3v0c0 ++ r3v0c1 ++ r3v0c2 ++ r3v0c3 ++ r3v0c4 ++ r3v0c5 ++ r3v0c6 ++ r3v0c7

theorem init3 : initRows box3 bandsAll = r3v0 := by decide +kernel

def box4 : Oct := ⟨12825,19879,0,200000,4925,14035,0,200000⟩

def r4v0c0 : List Row := [R b0 12825 19879 19825 33914 7000 14035 48790 62879, R b1 12825 19879 19815 33914 6990 14035 48790 62889, R b2 12825 19879 19815 33914 6990 14035 48790 62889, R b3 12825 19879 19805 33914 6980 14035 48790 62899, R b4 12825 19879 19800 33914 6975 14035 48790 62904, R b5 12825 19879 19785 33914 6960 14035 48790 62919, R b6 12825 19879 19770 33914 6945 14035 48790 62934, R b7 12825 19879 19755 33914 6930 14035 48790 62949, R b8 12825 19879 19740 33914 6915 14035 48790 62964, R b9 12825 19879 19715 33914 6890 14035 48790 62989, R b10 12825 19879 19690 33914 6865 14035 48790 63014, R b11 12825 19879 19665 33914 6840 14035 48790 63039]

def r4v0c1 : List Row := [R b12 12825 19879 19645 33914 6820 14035 48790 63059, R b13 12825 19879 19610 33914 6785 14035 48790 63094, R b14 12825 19879 19580 33914 6755 14035 48790 63124, R b15 12825 19879 19550 33914 6725 14035 48790 63154, R b16 12825 19879 19520 33914 6695 14035 48790 63184, R b17 12825 19879 19480 33914 6655 14035 48790 63224, R b18 12825 19879 19445 33914 6620 14035 48790 63259, R b19 12825 19879 19405 33914 6580 14035 48790 63299, R b20 12825 19879 19370 33914 6545 14035 48790 63334, R b21 12825 19879 19325 33914 6500 14035 48790 63379, R b22 12825 19879 19285 33914 6460 14035 48790 63419, R b23 12825 19879 19240 33914 6415 14035 48790 63464]

def r4v0c2 : List Row := [R b24 12825 19879 19200 33914 6375 14035 48790 63504, R b25 12825 19879 19150 33914 6325 14035 48790 63554, R b26 12825 19879 19100 33914 6275 14035 48790 63604, R b27 12825 19879 19050 33914 6225 14035 48790 63654, R b28 12825 19879 19005 33914 6180 14035 48790 63699, R b29 12825 19879 18950 33914 6125 14035 48790 63754, R b30 12825 19879 18895 33914 6070 14035 48790 63809, R b31 12825 19879 18840 33914 6015 14035 48790 63864, R b32 12825 19879 18790 33914 5965 14035 48790 63914, R b33 12825 19879 18735 33914 5910 14035 48790 63969, R b34 12825 19879 18675 33914 5850 14035 48790 64029, R b35 12825 19879 18615 33914 5790 14035 48790 64089]

def r4v0c3 : List Row := [R b36 12825 19879 18560 33914 5735 14035 48790 64144, R b37 12825 19879 18495 33914 5670 14035 48790 64209, R b38 12825 19879 18430 33914 5605 14035 48790 64274, R b39 12825 19879 18370 33914 5545 14035 48790 64334, R b40 12825 19879 18310 33914 5485 14035 48790 64394, R b41 12825 19879 18240 33914 5415 14035 48790 64464, R b42 12825 19879 18175 33914 5350 14035 48790 64529, R b43 12825 19879 18105 33914 5280 14035 48790 64599, R b44 12825 19879 18040 33914 5215 14035 48790 64664, R b45 12825 19879 17965 33914 5140 14035 48790 64739, R b46 12825 19879 17895 33914 5070 14035 48790 64809, R b47 12825 19879 17825 33914 5000 14035 48790 64879]

def r4v0c4 : List Row := [R b48 12825 19879 17825 33914 5000 14035 48790 64879, R b49 12825 19879 17890 33914 5065 14035 48790 64814, R b50 12825 19879 17965 33914 5140 14035 48790 64739, R b51 12825 19879 18035 33914 5210 14035 48790 64669, R b52 12825 19879 18105 33914 5280 14035 48790 64599, R b53 12825 19879 18170 33914 5345 14035 48790 64534, R b54 12825 19879 18235 33914 5410 14035 48790 64469, R b55 12825 19879 18305 33914 5480 14035 48790 64399, R b56 12825 19879 18370 33914 5545 14035 48790 64334, R b57 12825 19879 18430 33914 5605 14035 48790 64274, R b58 12825 19879 18490 33914 5665 14035 48790 64214, R b59 12825 19879 18555 33914 5730 14035 48790 64149]

def r4v0c5 : List Row := [R b60 12825 19879 18615 33914 5790 14035 48790 64089, R b61 12825 19879 18670 33914 5845 14035 48790 64034, R b62 12825 19879 18730 33914 5905 14035 48790 63974, R b63 12825 19879 18785 33914 5960 14035 48790 63919, R b64 12825 19879 18845 33914 6020 14035 48790 63859, R b65 12825 19879 18895 33914 6070 14035 48790 63809, R b66 12825 19879 18950 33914 6125 14035 48790 63754, R b67 12825 19879 19000 33914 6175 14035 48790 63704, R b68 12825 19879 19055 33914 6230 14035 48790 63649, R b69 12825 19879 19100 33914 6275 14035 48790 63604, R b70 12825 19879 19145 33914 6320 14035 48790 63559, R b71 12825 19879 19195 33914 6370 14035 48790 63509]

def r4v0c6 : List Row := [R b72 12825 19879 19240 33914 6415 14035 48790 63464, R b73 12825 19879 19280 33914 6455 14035 48790 63424, R b74 12825 19879 19325 33914 6500 14035 48790 63379, R b75 12825 19879 19365 33914 6540 14035 48790 63339, R b76 12825 19879 19410 33914 6585 14035 48790 63294, R b77 12825 19879 19445 33914 6620 14035 48790 63259, R b78 12825 19879 19480 33914 6655 14035 48790 63224, R b79 12825 19879 19515 33914 6690 14035 48790 63189, R b80 12825 19879 19550 33914 6725 14035 48790 63154, R b81 12825 19879 19580 33914 6755 14035 48790 63124, R b82 12825 19879 19610 33914 6785 14035 48790 63094, R b83 12825 19879 19640 33914 6815 14035 48790 63064]

def r4v0c7 : List Row := [R b84 12825 19879 19670 33914 6845 14035 48790 63034, R b85 12825 19879 19690 33914 6865 14035 48790 63014, R b86 12825 19879 19715 33914 6890 14035 48790 62989, R b87 12825 19879 19735 33914 6910 14035 48790 62969, R b88 12825 19879 19755 33914 6930 14035 48790 62949, R b89 12825 19879 19770 33914 6945 14035 48790 62934, R b90 12825 19879 19785 33914 6960 14035 48790 62919, R b91 12825 19879 19795 33914 6970 14035 48790 62909, R b92 12825 19879 19810 33914 6985 14035 48790 62894, R b93 12825 19879 19815 33914 6990 14035 48790 62889, R b94 12825 19879 19815 33914 6990 14035 48790 62889, R b95 12825 19879 19820 33914 6995 14035 48790 62884]

def r4v0 : List Row := r4v0c0 ++ r4v0c1 ++ r4v0c2 ++ r4v0c3 ++ r4v0c4 ++ r4v0c5 ++ r4v0c6 ++ r4v0c7

theorem init4 : initRows box4 bandsAll = r4v0 := by decide +kernel

def box5 : Oct := ⟨12825,19879,0,200000,32575,41685,0,200000⟩

def r5v0c0 : List Row := [R b0 12825 19879 45400 59489 32575 39610 23215 37304, R b1 12825 19879 45400 59499 32575 39620 23205 37304, R b2 12825 19879 45400 59499 32575 39620 23205 37304, R b3 12825 19879 45400 59509 32575 39630 23195 37304, R b4 12825 19879 45400 59514 32575 39635 23190 37304, R b5 12825 19879 45400 59529 32575 39650 23175 37304, R b6 12825 19879 45400 59544 32575 39665 23160 37304, R b7 12825 19879 45400 59559 32575 39680 23145 37304, R b8 12825 19879 45400 59574 32575 39695 23130 37304, R b9 12825 19879 45400 59599 32575 39720 23105 37304, R b10 12825 19879 45400 59624 32575 39745 23080 37304, R b11 12825 19879 45400 59649 32575 39770 23055 37304]

def r5v0c1 : List Row := [R b12 12825 19879 45400 59669 32575 39790 23035 37304, R b13 12825 19879 45400 59704 32575 39825 23000 37304, R b14 12825 19879 45400 59734 32575 39855 22970 37304, R b15 12825 19879 45400 59764 32575 39885 22940 37304, R b16 12825 19879 45400 59794 32575 39915 22910 37304, R b17 12825 19879 45400 59834 32575 39955 22870 37304, R b18 12825 19879 45400 59869 32575 39990 22835 37304, R b19 12825 19879 45400 59909 32575 40030 22795 37304, R b20 12825 19879 45400 59944 32575 40065 22760 37304, R b21 12825 19879 45400 59989 32575 40110 22715 37304, R b22 12825 19879 45400 60029 32575 40150 22675 37304, R b23 12825 19879 45400 60074 32575 40195 22630 37304]

def r5v0c2 : List Row := [R b24 12825 19879 45400 60114 32575 40235 22590 37304, R b25 12825 19879 45400 60164 32575 40285 22540 37304, R b26 12825 19879 45400 60214 32575 40335 22490 37304, R b27 12825 19879 45400 60264 32575 40385 22440 37304, R b28 12825 19879 45400 60309 32575 40430 22395 37304, R b29 12825 19879 45400 60364 32575 40485 22340 37304, R b30 12825 19879 45400 60419 32575 40540 22285 37304, R b31 12825 19879 45400 60474 32575 40595 22230 37304, R b32 12825 19879 45400 60524 32575 40645 22180 37304, R b33 12825 19879 45400 60579 32575 40700 22125 37304, R b34 12825 19879 45400 60639 32575 40760 22065 37304, R b35 12825 19879 45400 60699 32575 40820 22005 37304]

def r5v0c3 : List Row := [R b36 12825 19879 45400 60754 32575 40875 21950 37304, R b37 12825 19879 45400 60819 32575 40940 21885 37304, R b38 12825 19879 45400 60884 32575 41005 21820 37304, R b39 12825 19879 45400 60944 32575 41065 21760 37304, R b40 12825 19879 45400 61004 32575 41125 21700 37304, R b41 12825 19879 45400 61074 32575 41195 21630 37304, R b42 12825 19879 45400 61139 32575 41260 21565 37304, R b43 12825 19879 45400 61209 32575 41330 21495 37304, R b44 12825 19879 45400 61274 32575 41395 21430 37304, R b45 12825 19879 45400 61349 32575 41470 21355 37304, R b46 12825 19879 45400 61419 32575 41540 21285 37304, R b47 12825 19879 45400 61489 32575 41610 21215 37304]

def r5v0c4 : List Row := [R b48 12825 19879 45400 61489 32575 41610 21215 37304, R b49 12825 19879 45400 61424 32575 41545 21280 37304, R b50 12825 19879 45400 61349 32575 41470 21355 37304, R b51 12825 19879 45400 61279 32575 41400 21425 37304, R b52 12825 19879 45400 61209 32575 41330 21495 37304, R b53 12825 19879 45400 61144 32575 41265 21560 37304, R b54 12825 19879 45400 61079 32575 41200 21625 37304, R b55 12825 19879 45400 61009 32575 41130 21695 37304, R b56 12825 19879 45400 60944 32575 41065 21760 37304, R b57 12825 19879 45400 60884 32575 41005 21820 37304, R b58 12825 19879 45400 60824 32575 40945 21880 37304, R b59 12825 19879 45400 60759 32575 40880 21945 37304]

def r5v0c5 : List Row := [R b60 12825 19879 45400 60699 32575 40820 22005 37304, R b61 12825 19879 45400 60644 32575 40765 22060 37304, R b62 12825 19879 45400 60584 32575 40705 22120 37304, R b63 12825 19879 45400 60529 32575 40650 22175 37304, R b64 12825 19879 45400 60469 32575 40590 22235 37304, R b65 12825 19879 45400 60419 32575 40540 22285 37304, R b66 12825 19879 45400 60364 32575 40485 22340 37304, R b67 12825 19879 45400 60314 32575 40435 22390 37304, R b68 12825 19879 45400 60259 32575 40380 22445 37304, R b69 12825 19879 45400 60214 32575 40335 22490 37304, R b70 12825 19879 45400 60169 32575 40290 22535 37304, R b71 12825 19879 45400 60119 32575 40240 22585 37304]

def r5v0c6 : List Row := [R b72 12825 19879 45400 60074 32575 40195 22630 37304, R b73 12825 19879 45400 60034 32575 40155 22670 37304, R b74 12825 19879 45400 59989 32575 40110 22715 37304, R b75 12825 19879 45400 59949 32575 40070 22755 37304, R b76 12825 19879 45400 59904 32575 40025 22800 37304, R b77 12825 19879 45400 59869 32575 39990 22835 37304, R b78 12825 19879 45400 59834 32575 39955 22870 37304, R b79 12825 19879 45400 59799 32575 39920 22905 37304, R b80 12825 19879 45400 59764 32575 39885 22940 37304, R b81 12825 19879 45400 59734 32575 39855 22970 37304, R b82 12825 19879 45400 59704 32575 39825 23000 37304, R b83 12825 19879 45400 59674 32575 39795 23030 37304]

def r5v0c7 : List Row := [R b84 12825 19879 45400 59644 32575 39765 23060 37304, R b85 12825 19879 45400 59624 32575 39745 23080 37304, R b86 12825 19879 45400 59599 32575 39720 23105 37304, R b87 12825 19879 45400 59579 32575 39700 23125 37304, R b88 12825 19879 45400 59559 32575 39680 23145 37304, R b89 12825 19879 45400 59544 32575 39665 23160 37304, R b90 12825 19879 45400 59529 32575 39650 23175 37304, R b91 12825 19879 45400 59519 32575 39640 23185 37304, R b92 12825 19879 45400 59504 32575 39625 23200 37304, R b93 12825 19879 45400 59499 32575 39620 23205 37304, R b94 12825 19879 45400 59499 32575 39620 23205 37304, R b95 12825 19879 45400 59494 32575 39615 23210 37304]

def r5v0 : List Row := r5v0c0 ++ r5v0c1 ++ r5v0c2 ++ r5v0c3 ++ r5v0c4 ++ r5v0c5 ++ r5v0c6 ++ r5v0c7

theorem init5 : initRows box5 bandsAll = r5v0 := by decide +kernel

def box6 : Oct := ⟨32575,41685,0,200000,12825,19879,0,200000⟩

def r6v0c0 : List Row := [R b0 32575 39610 45400 59489 12825 19879 62696 76785, R b1 32575 39620 45400 59499 12825 19879 62696 76795, R b2 32575 39620 45400 59499 12825 19879 62696 76795, R b3 32575 39630 45400 59509 12825 19879 62696 76805, R b4 32575 39635 45400 59514 12825 19879 62696 76810, R b5 32575 39650 45400 59529 12825 19879 62696 76825, R b6 32575 39665 45400 59544 12825 19879 62696 76840, R b7 32575 39680 45400 59559 12825 19879 62696 76855, R b8 32575 39695 45400 59574 12825 19879 62696 76870, R b9 32575 39720 45400 59599 12825 19879 62696 76895, R b10 32575 39745 45400 59624 12825 19879 62696 76920, R b11 32575 39770 45400 59649 12825 19879 62696 76945]

def r6v0c1 : List Row := [R b12 32575 39790 45400 59669 12825 19879 62696 76965, R b13 32575 39825 45400 59704 12825 19879 62696 77000, R b14 32575 39855 45400 59734 12825 19879 62696 77030, R b15 32575 39885 45400 59764 12825 19879 62696 77060, R b16 32575 39915 45400 59794 12825 19879 62696 77090, R b17 32575 39955 45400 59834 12825 19879 62696 77130, R b18 32575 39990 45400 59869 12825 19879 62696 77165, R b19 32575 40030 45400 59909 12825 19879 62696 77205, R b20 32575 40065 45400 59944 12825 19879 62696 77240, R b21 32575 40110 45400 59989 12825 19879 62696 77285, R b22 32575 40150 45400 60029 12825 19879 62696 77325, R b23 32575 40195 45400 60074 12825 19879 62696 77370]

def r6v0c2 : List Row := [R b24 32575 40235 45400 60114 12825 19879 62696 77410, R b25 32575 40285 45400 60164 12825 19879 62696 77460, R b26 32575 40335 45400 60214 12825 19879 62696 77510, R b27 32575 40385 45400 60264 12825 19879 62696 77560, R b28 32575 40430 45400 60309 12825 19879 62696 77605, R b29 32575 40485 45400 60364 12825 19879 62696 77660, R b30 32575 40540 45400 60419 12825 19879 62696 77715, R b31 32575 40595 45400 60474 12825 19879 62696 77770, R b32 32575 40645 45400 60524 12825 19879 62696 77820, R b33 32575 40700 45400 60579 12825 19879 62696 77875, R b34 32575 40760 45400 60639 12825 19879 62696 77935, R b35 32575 40820 45400 60699 12825 19879 62696 77995]

def r6v0c3 : List Row := [R b36 32575 40875 45400 60754 12825 19879 62696 78050, R b37 32575 40940 45400 60819 12825 19879 62696 78115, R b38 32575 41005 45400 60884 12825 19879 62696 78180, R b39 32575 41065 45400 60944 12825 19879 62696 78240, R b40 32575 41125 45400 61004 12825 19879 62696 78300, R b41 32575 41195 45400 61074 12825 19879 62696 78370, R b42 32575 41260 45400 61139 12825 19879 62696 78435, R b43 32575 41330 45400 61209 12825 19879 62696 78505, R b44 32575 41395 45400 61274 12825 19879 62696 78570, R b45 32575 41470 45400 61349 12825 19879 62696 78645, R b46 32575 41540 45400 61419 12825 19879 62696 78715, R b47 32575 41610 45400 61489 12825 19879 62696 78785]

def r6v0c4 : List Row := [R b48 32575 41610 45400 61489 12825 19879 62696 78785, R b49 32575 41545 45400 61424 12825 19879 62696 78720, R b50 32575 41470 45400 61349 12825 19879 62696 78645, R b51 32575 41400 45400 61279 12825 19879 62696 78575, R b52 32575 41330 45400 61209 12825 19879 62696 78505, R b53 32575 41265 45400 61144 12825 19879 62696 78440, R b54 32575 41200 45400 61079 12825 19879 62696 78375, R b55 32575 41130 45400 61009 12825 19879 62696 78305, R b56 32575 41065 45400 60944 12825 19879 62696 78240, R b57 32575 41005 45400 60884 12825 19879 62696 78180, R b58 32575 40945 45400 60824 12825 19879 62696 78120, R b59 32575 40880 45400 60759 12825 19879 62696 78055]

def r6v0c5 : List Row := [R b60 32575 40820 45400 60699 12825 19879 62696 77995, R b61 32575 40765 45400 60644 12825 19879 62696 77940, R b62 32575 40705 45400 60584 12825 19879 62696 77880, R b63 32575 40650 45400 60529 12825 19879 62696 77825, R b64 32575 40590 45400 60469 12825 19879 62696 77765, R b65 32575 40540 45400 60419 12825 19879 62696 77715, R b66 32575 40485 45400 60364 12825 19879 62696 77660, R b67 32575 40435 45400 60314 12825 19879 62696 77610, R b68 32575 40380 45400 60259 12825 19879 62696 77555, R b69 32575 40335 45400 60214 12825 19879 62696 77510, R b70 32575 40290 45400 60169 12825 19879 62696 77465, R b71 32575 40240 45400 60119 12825 19879 62696 77415]

def r6v0c6 : List Row := [R b72 32575 40195 45400 60074 12825 19879 62696 77370, R b73 32575 40155 45400 60034 12825 19879 62696 77330, R b74 32575 40110 45400 59989 12825 19879 62696 77285, R b75 32575 40070 45400 59949 12825 19879 62696 77245, R b76 32575 40025 45400 59904 12825 19879 62696 77200, R b77 32575 39990 45400 59869 12825 19879 62696 77165, R b78 32575 39955 45400 59834 12825 19879 62696 77130, R b79 32575 39920 45400 59799 12825 19879 62696 77095, R b80 32575 39885 45400 59764 12825 19879 62696 77060, R b81 32575 39855 45400 59734 12825 19879 62696 77030, R b82 32575 39825 45400 59704 12825 19879 62696 77000, R b83 32575 39795 45400 59674 12825 19879 62696 76970]

def r6v0c7 : List Row := [R b84 32575 39765 45400 59644 12825 19879 62696 76940, R b85 32575 39745 45400 59624 12825 19879 62696 76920, R b86 32575 39720 45400 59599 12825 19879 62696 76895, R b87 32575 39700 45400 59579 12825 19879 62696 76875, R b88 32575 39680 45400 59559 12825 19879 62696 76855, R b89 32575 39665 45400 59544 12825 19879 62696 76840, R b90 32575 39650 45400 59529 12825 19879 62696 76825, R b91 32575 39640 45400 59519 12825 19879 62696 76815, R b92 32575 39625 45400 59504 12825 19879 62696 76800, R b93 32575 39620 45400 59499 12825 19879 62696 76795, R b94 32575 39620 45400 59499 12825 19879 62696 76795, R b95 32575 39615 45400 59494 12825 19879 62696 76790]

def r6v0 : List Row := r6v0c0 ++ r6v0c1 ++ r6v0c2 ++ r6v0c3 ++ r6v0c4 ++ r6v0c5 ++ r6v0c6 ++ r6v0c7

theorem init6 : initRows box6 bandsAll = r6v0 := by decide +kernel

def box7 : Oct := ⟨19878,26732,0,200000,4925,14225,0,200000⟩

def r7v0c0 : List Row := [R b0 19878 26732 26878 40957 7000 14225 55653 69732, R b1 19878 26732 26868 40957 6990 14225 55653 69742, R b2 19878 26732 26868 40957 6990 14225 55653 69742, R b3 19878 26732 26858 40957 6980 14225 55653 69752, R b4 19878 26732 26853 40957 6975 14225 55653 69757, R b5 19878 26732 26838 40957 6960 14225 55653 69772, R b6 19878 26732 26823 40957 6945 14225 55653 69787, R b7 19878 26732 26808 40957 6930 14225 55653 69802, R b8 19878 26732 26793 40957 6915 14225 55653 69817, R b9 19878 26732 26768 40957 6890 14225 55653 69842, R b10 19878 26732 26743 40957 6865 14225 55653 69867, R b11 19878 26732 26718 40957 6840 14225 55653 69892]

def r7v0c1 : List Row := [R b12 19878 26732 26698 40957 6820 14225 55653 69912, R b13 19878 26732 26663 40957 6785 14225 55653 69947, R b14 19878 26732 26633 40957 6755 14225 55653 69977, R b15 19878 26732 26603 40957 6725 14225 55653 70007, R b16 19878 26732 26573 40957 6695 14225 55653 70037, R b17 19878 26732 26533 40957 6655 14225 55653 70077, R b18 19878 26732 26498 40957 6620 14225 55653 70112, R b19 19878 26732 26458 40957 6580 14225 55653 70152, R b20 19878 26732 26423 40957 6545 14225 55653 70187, R b21 19878 26732 26378 40957 6500 14225 55653 70232, R b22 19878 26732 26338 40957 6460 14225 55653 70272, R b23 19878 26732 26293 40957 6415 14225 55653 70317]

def r7v0c2 : List Row := [R b24 19878 26732 26253 40957 6375 14225 55653 70357, R b25 19878 26732 26203 40957 6325 14225 55653 70407, R b26 19878 26732 26153 40957 6275 14225 55653 70457, R b27 19878 26732 26103 40957 6225 14225 55653 70507, R b28 19878 26732 26058 40957 6180 14225 55653 70552, R b29 19878 26732 26003 40957 6125 14225 55653 70607, R b30 19878 26732 25948 40957 6070 14225 55653 70662, R b31 19878 26732 25893 40957 6015 14225 55653 70717, R b32 19878 26732 25843 40957 5965 14225 55653 70767, R b33 19878 26732 25788 40957 5910 14225 55653 70822, R b34 19878 26732 25728 40957 5850 14225 55653 70882, R b35 19878 26732 25668 40957 5790 14225 55653 70942]

def r7v0c3 : List Row := [R b36 19878 26732 25613 40957 5735 14225 55653 70997, R b37 19878 26732 25548 40957 5670 14225 55653 71062, R b38 19878 26732 25483 40957 5605 14225 55653 71127, R b39 19878 26732 25423 40957 5545 14225 55653 71187, R b40 19878 26732 25363 40957 5485 14225 55653 71247, R b41 19878 26732 25293 40957 5415 14225 55653 71317, R b42 19878 26732 25228 40957 5350 14225 55653 71382, R b43 19878 26732 25158 40957 5280 14225 55653 71452, R b44 19878 26732 25093 40957 5215 14225 55653 71517, R b45 19878 26732 25018 40957 5140 14225 55653 71592, R b46 19878 26732 24948 40957 5070 14225 55653 71662, R b47 19878 26732 24878 40957 5000 14225 55653 71732]

def r7v0c4 : List Row := [R b48 19878 26732 24878 40957 5000 14225 55653 71732, R b49 19878 26732 24943 40957 5065 14225 55653 71667, R b50 19878 26732 25018 40957 5140 14225 55653 71592, R b51 19878 26732 25088 40957 5210 14225 55653 71522, R b52 19878 26732 25158 40957 5280 14225 55653 71452, R b53 19878 26732 25223 40957 5345 14225 55653 71387, R b54 19878 26732 25288 40957 5410 14225 55653 71322, R b55 19878 26732 25358 40957 5480 14225 55653 71252, R b56 19878 26732 25423 40957 5545 14225 55653 71187, R b57 19878 26732 25483 40957 5605 14225 55653 71127, R b58 19878 26732 25543 40957 5665 14225 55653 71067, R b59 19878 26732 25608 40957 5730 14225 55653 71002]

def r7v0c5 : List Row := [R b60 19878 26732 25668 40957 5790 14225 55653 70942, R b61 19878 26732 25723 40957 5845 14225 55653 70887, R b62 19878 26732 25783 40957 5905 14225 55653 70827, R b63 19878 26732 25838 40957 5960 14225 55653 70772, R b64 19878 26732 25898 40957 6020 14225 55653 70712, R b65 19878 26732 25948 40957 6070 14225 55653 70662, R b66 19878 26732 26003 40957 6125 14225 55653 70607, R b67 19878 26732 26053 40957 6175 14225 55653 70557, R b68 19878 26732 26108 40957 6230 14225 55653 70502, R b69 19878 26732 26153 40957 6275 14225 55653 70457, R b70 19878 26732 26198 40957 6320 14225 55653 70412, R b71 19878 26732 26248 40957 6370 14225 55653 70362]

def r7v0c6 : List Row := [R b72 19878 26732 26293 40957 6415 14225 55653 70317, R b73 19878 26732 26333 40957 6455 14225 55653 70277, R b74 19878 26732 26378 40957 6500 14225 55653 70232, R b75 19878 26732 26418 40957 6540 14225 55653 70192, R b76 19878 26732 26463 40957 6585 14225 55653 70147, R b77 19878 26732 26498 40957 6620 14225 55653 70112, R b78 19878 26732 26533 40957 6655 14225 55653 70077, R b79 19878 26732 26568 40957 6690 14225 55653 70042, R b80 19878 26732 26603 40957 6725 14225 55653 70007, R b81 19878 26732 26633 40957 6755 14225 55653 69977, R b82 19878 26732 26663 40957 6785 14225 55653 69947, R b83 19878 26732 26693 40957 6815 14225 55653 69917]

def r7v0c7 : List Row := [R b84 19878 26732 26723 40957 6845 14225 55653 69887, R b85 19878 26732 26743 40957 6865 14225 55653 69867, R b86 19878 26732 26768 40957 6890 14225 55653 69842, R b87 19878 26732 26788 40957 6910 14225 55653 69822, R b88 19878 26732 26808 40957 6930 14225 55653 69802, R b89 19878 26732 26823 40957 6945 14225 55653 69787, R b90 19878 26732 26838 40957 6960 14225 55653 69772, R b91 19878 26732 26848 40957 6970 14225 55653 69762, R b92 19878 26732 26863 40957 6985 14225 55653 69747, R b93 19878 26732 26868 40957 6990 14225 55653 69742, R b94 19878 26732 26868 40957 6990 14225 55653 69742, R b95 19878 26732 26873 40957 6995 14225 55653 69737]

def r7v0 : List Row := r7v0c0 ++ r7v0c1 ++ r7v0c2 ++ r7v0c3 ++ r7v0c4 ++ r7v0c5 ++ r7v0c6 ++ r7v0c7

theorem init7 : initRows box7 bandsAll = r7v0 := by decide +kernel

def box8 : Oct := ⟨19878,26732,0,200000,32385,41685,0,200000⟩

def r8v0c0 : List Row := [R b0 19878 26732 52263 66342 32385 39610 30268 44347, R b1 19878 26732 52263 66352 32385 39620 30258 44347, R b2 19878 26732 52263 66352 32385 39620 30258 44347, R b3 19878 26732 52263 66362 32385 39630 30248 44347, R b4 19878 26732 52263 66367 32385 39635 30243 44347, R b5 19878 26732 52263 66382 32385 39650 30228 44347, R b6 19878 26732 52263 66397 32385 39665 30213 44347, R b7 19878 26732 52263 66412 32385 39680 30198 44347, R b8 19878 26732 52263 66427 32385 39695 30183 44347, R b9 19878 26732 52263 66452 32385 39720 30158 44347, R b10 19878 26732 52263 66477 32385 39745 30133 44347, R b11 19878 26732 52263 66502 32385 39770 30108 44347]

def r8v0c1 : List Row := [R b12 19878 26732 52263 66522 32385 39790 30088 44347, R b13 19878 26732 52263 66557 32385 39825 30053 44347, R b14 19878 26732 52263 66587 32385 39855 30023 44347, R b15 19878 26732 52263 66617 32385 39885 29993 44347, R b16 19878 26732 52263 66647 32385 39915 29963 44347, R b17 19878 26732 52263 66687 32385 39955 29923 44347, R b18 19878 26732 52263 66722 32385 39990 29888 44347, R b19 19878 26732 52263 66762 32385 40030 29848 44347, R b20 19878 26732 52263 66797 32385 40065 29813 44347, R b21 19878 26732 52263 66842 32385 40110 29768 44347, R b22 19878 26732 52263 66882 32385 40150 29728 44347, R b23 19878 26732 52263 66927 32385 40195 29683 44347]

def r8v0c2 : List Row := [R b24 19878 26732 52263 66967 32385 40235 29643 44347, R b25 19878 26732 52263 67017 32385 40285 29593 44347, R b26 19878 26732 52263 67067 32385 40335 29543 44347, R b27 19878 26732 52263 67117 32385 40385 29493 44347, R b28 19878 26732 52263 67162 32385 40430 29448 44347, R b29 19878 26732 52263 67217 32385 40485 29393 44347, R b30 19878 26732 52263 67272 32385 40540 29338 44347, R b31 19878 26732 52263 67327 32385 40595 29283 44347, R b32 19878 26732 52263 67377 32385 40645 29233 44347, R b33 19878 26732 52263 67432 32385 40700 29178 44347, R b34 19878 26732 52263 67492 32385 40760 29118 44347, R b35 19878 26732 52263 67552 32385 40820 29058 44347]

def r8v0c3 : List Row := [R b36 19878 26732 52263 67607 32385 40875 29003 44347, R b37 19878 26732 52263 67672 32385 40940 28938 44347, R b38 19878 26732 52263 67737 32385 41005 28873 44347, R b39 19878 26732 52263 67797 32385 41065 28813 44347, R b40 19878 26732 52263 67857 32385 41125 28753 44347, R b41 19878 26732 52263 67927 32385 41195 28683 44347, R b42 19878 26732 52263 67992 32385 41260 28618 44347, R b43 19878 26732 52263 68062 32385 41330 28548 44347, R b44 19878 26732 52263 68127 32385 41395 28483 44347, R b45 19878 26732 52263 68202 32385 41470 28408 44347, R b46 19878 26732 52263 68272 32385 41540 28338 44347, R b47 19878 26732 52263 68342 32385 41610 28268 44347]

def r8v0c4 : List Row := [R b48 19878 26732 52263 68342 32385 41610 28268 44347, R b49 19878 26732 52263 68277 32385 41545 28333 44347, R b50 19878 26732 52263 68202 32385 41470 28408 44347, R b51 19878 26732 52263 68132 32385 41400 28478 44347, R b52 19878 26732 52263 68062 32385 41330 28548 44347, R b53 19878 26732 52263 67997 32385 41265 28613 44347, R b54 19878 26732 52263 67932 32385 41200 28678 44347, R b55 19878 26732 52263 67862 32385 41130 28748 44347, R b56 19878 26732 52263 67797 32385 41065 28813 44347, R b57 19878 26732 52263 67737 32385 41005 28873 44347, R b58 19878 26732 52263 67677 32385 40945 28933 44347, R b59 19878 26732 52263 67612 32385 40880 28998 44347]

def r8v0c5 : List Row := [R b60 19878 26732 52263 67552 32385 40820 29058 44347, R b61 19878 26732 52263 67497 32385 40765 29113 44347, R b62 19878 26732 52263 67437 32385 40705 29173 44347, R b63 19878 26732 52263 67382 32385 40650 29228 44347, R b64 19878 26732 52263 67322 32385 40590 29288 44347, R b65 19878 26732 52263 67272 32385 40540 29338 44347, R b66 19878 26732 52263 67217 32385 40485 29393 44347, R b67 19878 26732 52263 67167 32385 40435 29443 44347, R b68 19878 26732 52263 67112 32385 40380 29498 44347, R b69 19878 26732 52263 67067 32385 40335 29543 44347, R b70 19878 26732 52263 67022 32385 40290 29588 44347, R b71 19878 26732 52263 66972 32385 40240 29638 44347]

def r8v0c6 : List Row := [R b72 19878 26732 52263 66927 32385 40195 29683 44347, R b73 19878 26732 52263 66887 32385 40155 29723 44347, R b74 19878 26732 52263 66842 32385 40110 29768 44347, R b75 19878 26732 52263 66802 32385 40070 29808 44347, R b76 19878 26732 52263 66757 32385 40025 29853 44347, R b77 19878 26732 52263 66722 32385 39990 29888 44347, R b78 19878 26732 52263 66687 32385 39955 29923 44347, R b79 19878 26732 52263 66652 32385 39920 29958 44347, R b80 19878 26732 52263 66617 32385 39885 29993 44347, R b81 19878 26732 52263 66587 32385 39855 30023 44347, R b82 19878 26732 52263 66557 32385 39825 30053 44347, R b83 19878 26732 52263 66527 32385 39795 30083 44347]

def r8v0c7 : List Row := [R b84 19878 26732 52263 66497 32385 39765 30113 44347, R b85 19878 26732 52263 66477 32385 39745 30133 44347, R b86 19878 26732 52263 66452 32385 39720 30158 44347, R b87 19878 26732 52263 66432 32385 39700 30178 44347, R b88 19878 26732 52263 66412 32385 39680 30198 44347, R b89 19878 26732 52263 66397 32385 39665 30213 44347, R b90 19878 26732 52263 66382 32385 39650 30228 44347, R b91 19878 26732 52263 66372 32385 39640 30238 44347, R b92 19878 26732 52263 66357 32385 39625 30253 44347, R b93 19878 26732 52263 66352 32385 39620 30258 44347, R b94 19878 26732 52263 66352 32385 39620 30258 44347, R b95 19878 26732 52263 66347 32385 39615 30263 44347]

def r8v0 : List Row := r8v0c0 ++ r8v0c1 ++ r8v0c2 ++ r8v0c3 ++ r8v0c4 ++ r8v0c5 ++ r8v0c6 ++ r8v0c7

theorem init8 : initRows box8 bandsAll = r8v0 := by decide +kernel

def box9 : Oct := ⟨4925,14225,0,200000,19878,26732,0,200000⟩

def r9v0c0 : List Row := [R b0 7000 14225 26878 40957 19878 26732 30268 44347, R b1 6990 14225 26868 40957 19878 26732 30258 44347, R b2 6990 14225 26868 40957 19878 26732 30258 44347, R b3 6980 14225 26858 40957 19878 26732 30248 44347, R b4 6975 14225 26853 40957 19878 26732 30243 44347, R b5 6960 14225 26838 40957 19878 26732 30228 44347, R b6 6945 14225 26823 40957 19878 26732 30213 44347, R b7 6930 14225 26808 40957 19878 26732 30198 44347, R b8 6915 14225 26793 40957 19878 26732 30183 44347, R b9 6890 14225 26768 40957 19878 26732 30158 44347, R b10 6865 14225 26743 40957 19878 26732 30133 44347, R b11 6840 14225 26718 40957 19878 26732 30108 44347]

def r9v0c1 : List Row := [R b12 6820 14225 26698 40957 19878 26732 30088 44347, R b13 6785 14225 26663 40957 19878 26732 30053 44347, R b14 6755 14225 26633 40957 19878 26732 30023 44347, R b15 6725 14225 26603 40957 19878 26732 29993 44347, R b16 6695 14225 26573 40957 19878 26732 29963 44347, R b17 6655 14225 26533 40957 19878 26732 29923 44347, R b18 6620 14225 26498 40957 19878 26732 29888 44347, R b19 6580 14225 26458 40957 19878 26732 29848 44347, R b20 6545 14225 26423 40957 19878 26732 29813 44347, R b21 6500 14225 26378 40957 19878 26732 29768 44347, R b22 6460 14225 26338 40957 19878 26732 29728 44347, R b23 6415 14225 26293 40957 19878 26732 29683 44347]

def r9v0c2 : List Row := [R b24 6375 14225 26253 40957 19878 26732 29643 44347, R b25 6325 14225 26203 40957 19878 26732 29593 44347, R b26 6275 14225 26153 40957 19878 26732 29543 44347, R b27 6225 14225 26103 40957 19878 26732 29493 44347, R b28 6180 14225 26058 40957 19878 26732 29448 44347, R b29 6125 14225 26003 40957 19878 26732 29393 44347, R b30 6070 14225 25948 40957 19878 26732 29338 44347, R b31 6015 14225 25893 40957 19878 26732 29283 44347, R b32 5965 14225 25843 40957 19878 26732 29233 44347, R b33 5910 14225 25788 40957 19878 26732 29178 44347, R b34 5850 14225 25728 40957 19878 26732 29118 44347, R b35 5790 14225 25668 40957 19878 26732 29058 44347]

def r9v0c3 : List Row := [R b36 5735 14225 25613 40957 19878 26732 29003 44347, R b37 5670 14225 25548 40957 19878 26732 28938 44347, R b38 5605 14225 25483 40957 19878 26732 28873 44347, R b39 5545 14225 25423 40957 19878 26732 28813 44347, R b40 5485 14225 25363 40957 19878 26732 28753 44347, R b41 5415 14225 25293 40957 19878 26732 28683 44347, R b42 5350 14225 25228 40957 19878 26732 28618 44347, R b43 5280 14225 25158 40957 19878 26732 28548 44347, R b44 5215 14225 25093 40957 19878 26732 28483 44347, R b45 5140 14225 25018 40957 19878 26732 28408 44347, R b46 5070 14225 24948 40957 19878 26732 28338 44347, R b47 5000 14225 24878 40957 19878 26732 28268 44347]

def r9v0c4 : List Row := [R b48 5000 14225 24878 40957 19878 26732 28268 44347, R b49 5065 14225 24943 40957 19878 26732 28333 44347, R b50 5140 14225 25018 40957 19878 26732 28408 44347, R b51 5210 14225 25088 40957 19878 26732 28478 44347, R b52 5280 14225 25158 40957 19878 26732 28548 44347, R b53 5345 14225 25223 40957 19878 26732 28613 44347, R b54 5410 14225 25288 40957 19878 26732 28678 44347, R b55 5480 14225 25358 40957 19878 26732 28748 44347, R b56 5545 14225 25423 40957 19878 26732 28813 44347, R b57 5605 14225 25483 40957 19878 26732 28873 44347, R b58 5665 14225 25543 40957 19878 26732 28933 44347, R b59 5730 14225 25608 40957 19878 26732 28998 44347]

def r9v0c5 : List Row := [R b60 5790 14225 25668 40957 19878 26732 29058 44347, R b61 5845 14225 25723 40957 19878 26732 29113 44347, R b62 5905 14225 25783 40957 19878 26732 29173 44347, R b63 5960 14225 25838 40957 19878 26732 29228 44347, R b64 6020 14225 25898 40957 19878 26732 29288 44347, R b65 6070 14225 25948 40957 19878 26732 29338 44347, R b66 6125 14225 26003 40957 19878 26732 29393 44347, R b67 6175 14225 26053 40957 19878 26732 29443 44347, R b68 6230 14225 26108 40957 19878 26732 29498 44347, R b69 6275 14225 26153 40957 19878 26732 29543 44347, R b70 6320 14225 26198 40957 19878 26732 29588 44347, R b71 6370 14225 26248 40957 19878 26732 29638 44347]

def r9v0c6 : List Row := [R b72 6415 14225 26293 40957 19878 26732 29683 44347, R b73 6455 14225 26333 40957 19878 26732 29723 44347, R b74 6500 14225 26378 40957 19878 26732 29768 44347, R b75 6540 14225 26418 40957 19878 26732 29808 44347, R b76 6585 14225 26463 40957 19878 26732 29853 44347, R b77 6620 14225 26498 40957 19878 26732 29888 44347, R b78 6655 14225 26533 40957 19878 26732 29923 44347, R b79 6690 14225 26568 40957 19878 26732 29958 44347, R b80 6725 14225 26603 40957 19878 26732 29993 44347, R b81 6755 14225 26633 40957 19878 26732 30023 44347, R b82 6785 14225 26663 40957 19878 26732 30053 44347, R b83 6815 14225 26693 40957 19878 26732 30083 44347]

def r9v0c7 : List Row := [R b84 6845 14225 26723 40957 19878 26732 30113 44347, R b85 6865 14225 26743 40957 19878 26732 30133 44347, R b86 6890 14225 26768 40957 19878 26732 30158 44347, R b87 6910 14225 26788 40957 19878 26732 30178 44347, R b88 6930 14225 26808 40957 19878 26732 30198 44347, R b89 6945 14225 26823 40957 19878 26732 30213 44347, R b90 6960 14225 26838 40957 19878 26732 30228 44347, R b91 6970 14225 26848 40957 19878 26732 30238 44347, R b92 6985 14225 26863 40957 19878 26732 30253 44347, R b93 6990 14225 26868 40957 19878 26732 30258 44347, R b94 6990 14225 26868 40957 19878 26732 30258 44347, R b95 6995 14225 26873 40957 19878 26732 30263 44347]

def r9v0 : List Row := r9v0c0 ++ r9v0c1 ++ r9v0c2 ++ r9v0c3 ++ r9v0c4 ++ r9v0c5 ++ r9v0c6 ++ r9v0c7

theorem init9 : initRows box9 bandsAll = r9v0 := by decide +kernel

def box10 : Oct := ⟨32385,41685,0,200000,19878,26732,0,200000⟩

def r10v0c0 : List Row := [R b0 32385 39610 52263 66342 19878 26732 55653 69732, R b1 32385 39620 52263 66352 19878 26732 55653 69742, R b2 32385 39620 52263 66352 19878 26732 55653 69742, R b3 32385 39630 52263 66362 19878 26732 55653 69752, R b4 32385 39635 52263 66367 19878 26732 55653 69757, R b5 32385 39650 52263 66382 19878 26732 55653 69772, R b6 32385 39665 52263 66397 19878 26732 55653 69787, R b7 32385 39680 52263 66412 19878 26732 55653 69802, R b8 32385 39695 52263 66427 19878 26732 55653 69817, R b9 32385 39720 52263 66452 19878 26732 55653 69842, R b10 32385 39745 52263 66477 19878 26732 55653 69867, R b11 32385 39770 52263 66502 19878 26732 55653 69892]

def r10v0c1 : List Row := [R b12 32385 39790 52263 66522 19878 26732 55653 69912, R b13 32385 39825 52263 66557 19878 26732 55653 69947, R b14 32385 39855 52263 66587 19878 26732 55653 69977, R b15 32385 39885 52263 66617 19878 26732 55653 70007, R b16 32385 39915 52263 66647 19878 26732 55653 70037, R b17 32385 39955 52263 66687 19878 26732 55653 70077, R b18 32385 39990 52263 66722 19878 26732 55653 70112, R b19 32385 40030 52263 66762 19878 26732 55653 70152, R b20 32385 40065 52263 66797 19878 26732 55653 70187, R b21 32385 40110 52263 66842 19878 26732 55653 70232, R b22 32385 40150 52263 66882 19878 26732 55653 70272, R b23 32385 40195 52263 66927 19878 26732 55653 70317]

def r10v0c2 : List Row := [R b24 32385 40235 52263 66967 19878 26732 55653 70357, R b25 32385 40285 52263 67017 19878 26732 55653 70407, R b26 32385 40335 52263 67067 19878 26732 55653 70457, R b27 32385 40385 52263 67117 19878 26732 55653 70507, R b28 32385 40430 52263 67162 19878 26732 55653 70552, R b29 32385 40485 52263 67217 19878 26732 55653 70607, R b30 32385 40540 52263 67272 19878 26732 55653 70662, R b31 32385 40595 52263 67327 19878 26732 55653 70717, R b32 32385 40645 52263 67377 19878 26732 55653 70767, R b33 32385 40700 52263 67432 19878 26732 55653 70822, R b34 32385 40760 52263 67492 19878 26732 55653 70882, R b35 32385 40820 52263 67552 19878 26732 55653 70942]

def r10v0c3 : List Row := [R b36 32385 40875 52263 67607 19878 26732 55653 70997, R b37 32385 40940 52263 67672 19878 26732 55653 71062, R b38 32385 41005 52263 67737 19878 26732 55653 71127, R b39 32385 41065 52263 67797 19878 26732 55653 71187, R b40 32385 41125 52263 67857 19878 26732 55653 71247, R b41 32385 41195 52263 67927 19878 26732 55653 71317, R b42 32385 41260 52263 67992 19878 26732 55653 71382, R b43 32385 41330 52263 68062 19878 26732 55653 71452, R b44 32385 41395 52263 68127 19878 26732 55653 71517, R b45 32385 41470 52263 68202 19878 26732 55653 71592, R b46 32385 41540 52263 68272 19878 26732 55653 71662, R b47 32385 41610 52263 68342 19878 26732 55653 71732]

def r10v0c4 : List Row := [R b48 32385 41610 52263 68342 19878 26732 55653 71732, R b49 32385 41545 52263 68277 19878 26732 55653 71667, R b50 32385 41470 52263 68202 19878 26732 55653 71592, R b51 32385 41400 52263 68132 19878 26732 55653 71522, R b52 32385 41330 52263 68062 19878 26732 55653 71452, R b53 32385 41265 52263 67997 19878 26732 55653 71387, R b54 32385 41200 52263 67932 19878 26732 55653 71322, R b55 32385 41130 52263 67862 19878 26732 55653 71252, R b56 32385 41065 52263 67797 19878 26732 55653 71187, R b57 32385 41005 52263 67737 19878 26732 55653 71127, R b58 32385 40945 52263 67677 19878 26732 55653 71067, R b59 32385 40880 52263 67612 19878 26732 55653 71002]

def r10v0c5 : List Row := [R b60 32385 40820 52263 67552 19878 26732 55653 70942, R b61 32385 40765 52263 67497 19878 26732 55653 70887, R b62 32385 40705 52263 67437 19878 26732 55653 70827, R b63 32385 40650 52263 67382 19878 26732 55653 70772, R b64 32385 40590 52263 67322 19878 26732 55653 70712, R b65 32385 40540 52263 67272 19878 26732 55653 70662, R b66 32385 40485 52263 67217 19878 26732 55653 70607, R b67 32385 40435 52263 67167 19878 26732 55653 70557, R b68 32385 40380 52263 67112 19878 26732 55653 70502, R b69 32385 40335 52263 67067 19878 26732 55653 70457, R b70 32385 40290 52263 67022 19878 26732 55653 70412, R b71 32385 40240 52263 66972 19878 26732 55653 70362]

def r10v0c6 : List Row := [R b72 32385 40195 52263 66927 19878 26732 55653 70317, R b73 32385 40155 52263 66887 19878 26732 55653 70277, R b74 32385 40110 52263 66842 19878 26732 55653 70232, R b75 32385 40070 52263 66802 19878 26732 55653 70192, R b76 32385 40025 52263 66757 19878 26732 55653 70147, R b77 32385 39990 52263 66722 19878 26732 55653 70112, R b78 32385 39955 52263 66687 19878 26732 55653 70077, R b79 32385 39920 52263 66652 19878 26732 55653 70042, R b80 32385 39885 52263 66617 19878 26732 55653 70007, R b81 32385 39855 52263 66587 19878 26732 55653 69977, R b82 32385 39825 52263 66557 19878 26732 55653 69947, R b83 32385 39795 52263 66527 19878 26732 55653 69917]

def r10v0c7 : List Row := [R b84 32385 39765 52263 66497 19878 26732 55653 69887, R b85 32385 39745 52263 66477 19878 26732 55653 69867, R b86 32385 39720 52263 66452 19878 26732 55653 69842, R b87 32385 39700 52263 66432 19878 26732 55653 69822, R b88 32385 39680 52263 66412 19878 26732 55653 69802, R b89 32385 39665 52263 66397 19878 26732 55653 69787, R b90 32385 39650 52263 66382 19878 26732 55653 69772, R b91 32385 39640 52263 66372 19878 26732 55653 69762, R b92 32385 39625 52263 66357 19878 26732 55653 69747, R b93 32385 39620 52263 66352 19878 26732 55653 69742, R b94 32385 39620 52263 66352 19878 26732 55653 69742, R b95 32385 39615 52263 66347 19878 26732 55653 69737]

def r10v0 : List Row := r10v0c0 ++ r10v0c1 ++ r10v0c2 ++ r10v0c3 ++ r10v0c4 ++ r10v0c5 ++ r10v0c6 ++ r10v0c7

theorem init10 : initRows box10 bandsAll = r10v0 := by decide +kernel

def box11 : Oct := ⟨4925,14035,0,200000,26731,33785,0,200000⟩

def r11v0c0 : List Row := [R b0 7000 14035 33731 47820 26731 33785 23215 37304, R b1 6990 14035 33721 47820 26731 33785 23205 37304, R b2 6990 14035 33721 47820 26731 33785 23205 37304, R b3 6980 14035 33711 47820 26731 33785 23195 37304, R b4 6975 14035 33706 47820 26731 33785 23190 37304, R b5 6960 14035 33691 47820 26731 33785 23175 37304, R b6 6945 14035 33676 47820 26731 33785 23160 37304, R b7 6930 14035 33661 47820 26731 33785 23145 37304, R b8 6915 14035 33646 47820 26731 33785 23130 37304, R b9 6890 14035 33621 47820 26731 33785 23105 37304, R b10 6865 14035 33596 47820 26731 33785 23080 37304, R b11 6840 14035 33571 47820 26731 33785 23055 37304]

def r11v0c1 : List Row := [R b12 6820 14035 33551 47820 26731 33785 23035 37304, R b13 6785 14035 33516 47820 26731 33785 23000 37304, R b14 6755 14035 33486 47820 26731 33785 22970 37304, R b15 6725 14035 33456 47820 26731 33785 22940 37304, R b16 6695 14035 33426 47820 26731 33785 22910 37304, R b17 6655 14035 33386 47820 26731 33785 22870 37304, R b18 6620 14035 33351 47820 26731 33785 22835 37304, R b19 6580 14035 33311 47820 26731 33785 22795 37304, R b20 6545 14035 33276 47820 26731 33785 22760 37304, R b21 6500 14035 33231 47820 26731 33785 22715 37304, R b22 6460 14035 33191 47820 26731 33785 22675 37304, R b23 6415 14035 33146 47820 26731 33785 22630 37304]

def r11v0c2 : List Row := [R b24 6375 14035 33106 47820 26731 33785 22590 37304, R b25 6325 14035 33056 47820 26731 33785 22540 37304, R b26 6275 14035 33006 47820 26731 33785 22490 37304, R b27 6225 14035 32956 47820 26731 33785 22440 37304, R b28 6180 14035 32911 47820 26731 33785 22395 37304, R b29 6125 14035 32856 47820 26731 33785 22340 37304, R b30 6070 14035 32801 47820 26731 33785 22285 37304, R b31 6015 14035 32746 47820 26731 33785 22230 37304, R b32 5965 14035 32696 47820 26731 33785 22180 37304, R b33 5910 14035 32641 47820 26731 33785 22125 37304, R b34 5850 14035 32581 47820 26731 33785 22065 37304, R b35 5790 14035 32521 47820 26731 33785 22005 37304]

def r11v0c3 : List Row := [R b36 5735 14035 32466 47820 26731 33785 21950 37304, R b37 5670 14035 32401 47820 26731 33785 21885 37304, R b38 5605 14035 32336 47820 26731 33785 21820 37304, R b39 5545 14035 32276 47820 26731 33785 21760 37304, R b40 5485 14035 32216 47820 26731 33785 21700 37304, R b41 5415 14035 32146 47820 26731 33785 21630 37304, R b42 5350 14035 32081 47820 26731 33785 21565 37304, R b43 5280 14035 32011 47820 26731 33785 21495 37304, R b44 5215 14035 31946 47820 26731 33785 21430 37304, R b45 5140 14035 31871 47820 26731 33785 21355 37304, R b46 5070 14035 31801 47820 26731 33785 21285 37304, R b47 5000 14035 31731 47820 26731 33785 21215 37304]

def r11v0c4 : List Row := [R b48 5000 14035 31731 47820 26731 33785 21215 37304, R b49 5065 14035 31796 47820 26731 33785 21280 37304, R b50 5140 14035 31871 47820 26731 33785 21355 37304, R b51 5210 14035 31941 47820 26731 33785 21425 37304, R b52 5280 14035 32011 47820 26731 33785 21495 37304, R b53 5345 14035 32076 47820 26731 33785 21560 37304, R b54 5410 14035 32141 47820 26731 33785 21625 37304, R b55 5480 14035 32211 47820 26731 33785 21695 37304, R b56 5545 14035 32276 47820 26731 33785 21760 37304, R b57 5605 14035 32336 47820 26731 33785 21820 37304, R b58 5665 14035 32396 47820 26731 33785 21880 37304, R b59 5730 14035 32461 47820 26731 33785 21945 37304]

def r11v0c5 : List Row := [R b60 5790 14035 32521 47820 26731 33785 22005 37304, R b61 5845 14035 32576 47820 26731 33785 22060 37304, R b62 5905 14035 32636 47820 26731 33785 22120 37304, R b63 5960 14035 32691 47820 26731 33785 22175 37304, R b64 6020 14035 32751 47820 26731 33785 22235 37304, R b65 6070 14035 32801 47820 26731 33785 22285 37304, R b66 6125 14035 32856 47820 26731 33785 22340 37304, R b67 6175 14035 32906 47820 26731 33785 22390 37304, R b68 6230 14035 32961 47820 26731 33785 22445 37304, R b69 6275 14035 33006 47820 26731 33785 22490 37304, R b70 6320 14035 33051 47820 26731 33785 22535 37304, R b71 6370 14035 33101 47820 26731 33785 22585 37304]

def r11v0c6 : List Row := [R b72 6415 14035 33146 47820 26731 33785 22630 37304, R b73 6455 14035 33186 47820 26731 33785 22670 37304, R b74 6500 14035 33231 47820 26731 33785 22715 37304, R b75 6540 14035 33271 47820 26731 33785 22755 37304, R b76 6585 14035 33316 47820 26731 33785 22800 37304, R b77 6620 14035 33351 47820 26731 33785 22835 37304, R b78 6655 14035 33386 47820 26731 33785 22870 37304, R b79 6690 14035 33421 47820 26731 33785 22905 37304, R b80 6725 14035 33456 47820 26731 33785 22940 37304, R b81 6755 14035 33486 47820 26731 33785 22970 37304, R b82 6785 14035 33516 47820 26731 33785 23000 37304, R b83 6815 14035 33546 47820 26731 33785 23030 37304]

def r11v0c7 : List Row := [R b84 6845 14035 33576 47820 26731 33785 23060 37304, R b85 6865 14035 33596 47820 26731 33785 23080 37304, R b86 6890 14035 33621 47820 26731 33785 23105 37304, R b87 6910 14035 33641 47820 26731 33785 23125 37304, R b88 6930 14035 33661 47820 26731 33785 23145 37304, R b89 6945 14035 33676 47820 26731 33785 23160 37304, R b90 6960 14035 33691 47820 26731 33785 23175 37304, R b91 6970 14035 33701 47820 26731 33785 23185 37304, R b92 6985 14035 33716 47820 26731 33785 23200 37304, R b93 6990 14035 33721 47820 26731 33785 23205 37304, R b94 6990 14035 33721 47820 26731 33785 23205 37304, R b95 6995 14035 33726 47820 26731 33785 23210 37304]

def r11v0 : List Row := r11v0c0 ++ r11v0c1 ++ r11v0c2 ++ r11v0c3 ++ r11v0c4 ++ r11v0c5 ++ r11v0c6 ++ r11v0c7

theorem init11 : initRows box11 bandsAll = r11v0 := by decide +kernel

def box12 : Oct := ⟨32575,41685,0,200000,26731,33785,0,200000⟩

def r12v0c0 : List Row := [R b0 32575 39610 59306 73395 26731 33785 48790 62879, R b1 32575 39620 59306 73405 26731 33785 48790 62889, R b2 32575 39620 59306 73405 26731 33785 48790 62889, R b3 32575 39630 59306 73415 26731 33785 48790 62899, R b4 32575 39635 59306 73420 26731 33785 48790 62904, R b5 32575 39650 59306 73435 26731 33785 48790 62919, R b6 32575 39665 59306 73450 26731 33785 48790 62934, R b7 32575 39680 59306 73465 26731 33785 48790 62949, R b8 32575 39695 59306 73480 26731 33785 48790 62964, R b9 32575 39720 59306 73505 26731 33785 48790 62989, R b10 32575 39745 59306 73530 26731 33785 48790 63014, R b11 32575 39770 59306 73555 26731 33785 48790 63039]

def r12v0c1 : List Row := [R b12 32575 39790 59306 73575 26731 33785 48790 63059, R b13 32575 39825 59306 73610 26731 33785 48790 63094, R b14 32575 39855 59306 73640 26731 33785 48790 63124, R b15 32575 39885 59306 73670 26731 33785 48790 63154, R b16 32575 39915 59306 73700 26731 33785 48790 63184, R b17 32575 39955 59306 73740 26731 33785 48790 63224, R b18 32575 39990 59306 73775 26731 33785 48790 63259, R b19 32575 40030 59306 73815 26731 33785 48790 63299, R b20 32575 40065 59306 73850 26731 33785 48790 63334, R b21 32575 40110 59306 73895 26731 33785 48790 63379, R b22 32575 40150 59306 73935 26731 33785 48790 63419, R b23 32575 40195 59306 73980 26731 33785 48790 63464]

def r12v0c2 : List Row := [R b24 32575 40235 59306 74020 26731 33785 48790 63504, R b25 32575 40285 59306 74070 26731 33785 48790 63554, R b26 32575 40335 59306 74120 26731 33785 48790 63604, R b27 32575 40385 59306 74170 26731 33785 48790 63654, R b28 32575 40430 59306 74215 26731 33785 48790 63699, R b29 32575 40485 59306 74270 26731 33785 48790 63754, R b30 32575 40540 59306 74325 26731 33785 48790 63809, R b31 32575 40595 59306 74380 26731 33785 48790 63864, R b32 32575 40645 59306 74430 26731 33785 48790 63914, R b33 32575 40700 59306 74485 26731 33785 48790 63969, R b34 32575 40760 59306 74545 26731 33785 48790 64029, R b35 32575 40820 59306 74605 26731 33785 48790 64089]

def r12v0c3 : List Row := [R b36 32575 40875 59306 74660 26731 33785 48790 64144, R b37 32575 40940 59306 74725 26731 33785 48790 64209, R b38 32575 41005 59306 74790 26731 33785 48790 64274, R b39 32575 41065 59306 74850 26731 33785 48790 64334, R b40 32575 41125 59306 74910 26731 33785 48790 64394, R b41 32575 41195 59306 74980 26731 33785 48790 64464, R b42 32575 41260 59306 75045 26731 33785 48790 64529, R b43 32575 41330 59306 75115 26731 33785 48790 64599, R b44 32575 41395 59306 75180 26731 33785 48790 64664, R b45 32575 41470 59306 75255 26731 33785 48790 64739, R b46 32575 41540 59306 75325 26731 33785 48790 64809, R b47 32575 41610 59306 75395 26731 33785 48790 64879]

def r12v0c4 : List Row := [R b48 32575 41610 59306 75395 26731 33785 48790 64879, R b49 32575 41545 59306 75330 26731 33785 48790 64814, R b50 32575 41470 59306 75255 26731 33785 48790 64739, R b51 32575 41400 59306 75185 26731 33785 48790 64669, R b52 32575 41330 59306 75115 26731 33785 48790 64599, R b53 32575 41265 59306 75050 26731 33785 48790 64534, R b54 32575 41200 59306 74985 26731 33785 48790 64469, R b55 32575 41130 59306 74915 26731 33785 48790 64399, R b56 32575 41065 59306 74850 26731 33785 48790 64334, R b57 32575 41005 59306 74790 26731 33785 48790 64274, R b58 32575 40945 59306 74730 26731 33785 48790 64214, R b59 32575 40880 59306 74665 26731 33785 48790 64149]

def r12v0c5 : List Row := [R b60 32575 40820 59306 74605 26731 33785 48790 64089, R b61 32575 40765 59306 74550 26731 33785 48790 64034, R b62 32575 40705 59306 74490 26731 33785 48790 63974, R b63 32575 40650 59306 74435 26731 33785 48790 63919, R b64 32575 40590 59306 74375 26731 33785 48790 63859, R b65 32575 40540 59306 74325 26731 33785 48790 63809, R b66 32575 40485 59306 74270 26731 33785 48790 63754, R b67 32575 40435 59306 74220 26731 33785 48790 63704, R b68 32575 40380 59306 74165 26731 33785 48790 63649, R b69 32575 40335 59306 74120 26731 33785 48790 63604, R b70 32575 40290 59306 74075 26731 33785 48790 63559, R b71 32575 40240 59306 74025 26731 33785 48790 63509]

def r12v0c6 : List Row := [R b72 32575 40195 59306 73980 26731 33785 48790 63464, R b73 32575 40155 59306 73940 26731 33785 48790 63424, R b74 32575 40110 59306 73895 26731 33785 48790 63379, R b75 32575 40070 59306 73855 26731 33785 48790 63339, R b76 32575 40025 59306 73810 26731 33785 48790 63294, R b77 32575 39990 59306 73775 26731 33785 48790 63259, R b78 32575 39955 59306 73740 26731 33785 48790 63224, R b79 32575 39920 59306 73705 26731 33785 48790 63189, R b80 32575 39885 59306 73670 26731 33785 48790 63154, R b81 32575 39855 59306 73640 26731 33785 48790 63124, R b82 32575 39825 59306 73610 26731 33785 48790 63094, R b83 32575 39795 59306 73580 26731 33785 48790 63064]

def r12v0c7 : List Row := [R b84 32575 39765 59306 73550 26731 33785 48790 63034, R b85 32575 39745 59306 73530 26731 33785 48790 63014, R b86 32575 39720 59306 73505 26731 33785 48790 62989, R b87 32575 39700 59306 73485 26731 33785 48790 62969, R b88 32575 39680 59306 73465 26731 33785 48790 62949, R b89 32575 39665 59306 73450 26731 33785 48790 62934, R b90 32575 39650 59306 73435 26731 33785 48790 62919, R b91 32575 39640 59306 73425 26731 33785 48790 62909, R b92 32575 39625 59306 73410 26731 33785 48790 62894, R b93 32575 39620 59306 73405 26731 33785 48790 62889, R b94 32575 39620 59306 73405 26731 33785 48790 62889, R b95 32575 39615 59306 73400 26731 33785 48790 62884]

def r12v0 : List Row := r12v0c0 ++ r12v0c1 ++ r12v0c2 ++ r12v0c3 ++ r12v0c4 ++ r12v0c5 ++ r12v0c6 ++ r12v0c7

theorem init12 : initRows box12 bandsAll = r12v0 := by decide +kernel

def box13 : Oct := ⟨18800,23305,0,46610,23305,26705,0,50000⟩

def r13v0c0 : List Row := [R b48 18800 23305 42105 46610 23305 26705 42095 50000, R b49 18800 23305 42105 46610 23305 26705 42095 50000, R b50 18800 23305 42105 46610 23305 26705 42095 50000, R b51 18800 23305 42105 46610 23305 26705 42095 50000, R b52 18800 23305 42105 46610 23305 26705 42095 50000, R b53 18800 23305 42105 46610 23305 26705 42095 50000, R b54 18800 23305 42105 46610 23305 26705 42095 50000, R b55 18800 23305 42105 46610 23305 26705 42095 50000, R b56 18800 23305 42105 46610 23305 26705 42095 50000, R b57 18800 23305 42105 46610 23305 26705 42095 50000, R b58 18800 23305 42105 46610 23305 26705 42095 50000, R b59 18800 23305 42105 46610 23305 26705 42095 50000]

def r13v0c1 : List Row := [R b60 18800 23305 42105 46610 23305 26705 42095 50000, R b61 18800 23305 42105 46610 23305 26705 42095 50000, R b62 18800 23305 42105 46610 23305 26705 42095 50000, R b63 18800 23305 42105 46610 23305 26705 42095 50000, R b64 18800 23305 42105 46610 23305 26705 42095 50000, R b65 18800 23305 42105 46610 23305 26705 42095 50000, R b66 18800 23305 42105 46610 23305 26705 42095 50000, R b67 18800 23305 42105 46610 23305 26705 42095 50000, R b68 18800 23305 42105 46610 23305 26705 42095 50000, R b69 18800 23305 42105 46610 23305 26705 42095 50000, R b70 18800 23305 42105 46610 23305 26705 42095 50000, R b71 18800 23305 42105 46610 23305 26705 42095 50000]

def r13v0c2 : List Row := [R b72 18800 23305 42105 46610 23305 26705 42095 50000, R b73 18800 23305 42105 46610 23305 26705 42095 50000, R b74 18800 23305 42105 46610 23305 26705 42095 50000, R b75 18800 23305 42105 46610 23305 26705 42095 50000, R b76 18800 23305 42105 46610 23305 26705 42095 50000, R b77 18800 23305 42105 46610 23305 26705 42095 50000, R b78 18800 23305 42105 46610 23305 26705 42095 50000, R b79 18800 23305 42105 46610 23305 26705 42095 50000, R b80 18800 23305 42105 46610 23305 26705 42095 50000, R b81 18800 23305 42105 46610 23305 26705 42095 50000, R b82 18800 23305 42105 46610 23305 26705 42095 50000, R b83 18800 23305 42105 46610 23305 26705 42095 50000]

def r13v0c3 : List Row := [R b84 18800 23305 42105 46610 23305 26705 42095 50000, R b85 18800 23305 42105 46610 23305 26705 42095 50000, R b86 18800 23305 42105 46610 23305 26705 42095 50000, R b87 18800 23305 42105 46610 23305 26705 42095 50000, R b88 18800 23305 42105 46610 23305 26705 42095 50000, R b89 18800 23305 42105 46610 23305 26705 42095 50000, R b90 18800 23305 42105 46610 23305 26705 42095 50000, R b91 18800 23305 42105 46610 23305 26705 42095 50000, R b92 18800 23305 42105 46610 23305 26705 42095 50000, R b93 18800 23305 42105 46610 23305 26705 42095 50000, R b94 18800 23305 42105 46610 23305 26705 42095 50000, R b95 18800 23305 42105 46610 23305 26705 42095 50000]

def r13v0 : List Row := r13v0c0 ++ r13v0c1 ++ r13v0c2 ++ r13v0c3

theorem init13 : initRows box13 bandsPos = r13v0 := by decide +kernel

def box14 : Oct := ⟨19905,26705,0,46610,14225,23305,50000,200000⟩

def r14v0c0 : List Row := [R b0 19905 26705 34130 46610 14225 23305 50000 62480, R b1 19905 26705 34130 46610 14225 23305 50000 62480, R b2 19905 26705 34130 46610 14225 23305 50000 62480, R b3 19905 26705 34130 46610 14225 23305 50000 62480, R b4 19905 26705 34130 46610 14225 23305 50000 62480, R b5 19905 26705 34130 46610 14225 23305 50000 62480, R b6 19905 26705 34130 46610 14225 23305 50000 62480, R b7 19905 26705 34130 46610 14225 23305 50000 62480, R b8 19905 26705 34130 46610 14225 23305 50000 62480, R b9 19905 26705 34130 46610 14225 23305 50000 62480, R b10 19905 26705 34130 46610 14225 23305 50000 62480, R b11 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c1 : List Row := [R b12 19905 26705 34130 46610 14225 23305 50000 62480, R b13 19905 26705 34130 46610 14225 23305 50000 62480, R b14 19905 26705 34130 46610 14225 23305 50000 62480, R b15 19905 26705 34130 46610 14225 23305 50000 62480, R b16 19905 26705 34130 46610 14225 23305 50000 62480, R b17 19905 26705 34130 46610 14225 23305 50000 62480, R b18 19905 26705 34130 46610 14225 23305 50000 62480, R b19 19905 26705 34130 46610 14225 23305 50000 62480, R b20 19905 26705 34130 46610 14225 23305 50000 62480, R b21 19905 26705 34130 46610 14225 23305 50000 62480, R b22 19905 26705 34130 46610 14225 23305 50000 62480, R b23 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c2 : List Row := [R b24 19905 26705 34130 46610 14225 23305 50000 62480, R b25 19905 26705 34130 46610 14225 23305 50000 62480, R b26 19905 26705 34130 46610 14225 23305 50000 62480, R b27 19905 26705 34130 46610 14225 23305 50000 62480, R b28 19905 26705 34130 46610 14225 23305 50000 62480, R b29 19905 26705 34130 46610 14225 23305 50000 62480, R b30 19905 26705 34130 46610 14225 23305 50000 62480, R b31 19905 26705 34130 46610 14225 23305 50000 62480, R b32 19905 26705 34130 46610 14225 23305 50000 62480, R b33 19905 26705 34130 46610 14225 23305 50000 62480, R b34 19905 26705 34130 46610 14225 23305 50000 62480, R b35 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c3 : List Row := [R b36 19905 26705 34130 46610 14225 23305 50000 62480, R b37 19905 26705 34130 46610 14225 23305 50000 62480, R b38 19905 26705 34130 46610 14225 23305 50000 62480, R b39 19905 26705 34130 46610 14225 23305 50000 62480, R b40 19905 26705 34130 46610 14225 23305 50000 62480, R b41 19905 26705 34130 46610 14225 23305 50000 62480, R b42 19905 26705 34130 46610 14225 23305 50000 62480, R b43 19905 26705 34130 46610 14225 23305 50000 62480, R b44 19905 26705 34130 46610 14225 23305 50000 62480, R b45 19905 26705 34130 46610 14225 23305 50000 62480, R b46 19905 26705 34130 46610 14225 23305 50000 62480, R b47 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c4 : List Row := [R b48 19905 26705 34130 46610 14225 23305 50000 62480, R b49 19905 26705 34130 46610 14225 23305 50000 62480, R b50 19905 26705 34130 46610 14225 23305 50000 62480, R b51 19905 26705 34130 46610 14225 23305 50000 62480, R b52 19905 26705 34130 46610 14225 23305 50000 62480, R b53 19905 26705 34130 46610 14225 23305 50000 62480, R b54 19905 26705 34130 46610 14225 23305 50000 62480, R b55 19905 26705 34130 46610 14225 23305 50000 62480, R b56 19905 26705 34130 46610 14225 23305 50000 62480, R b57 19905 26705 34130 46610 14225 23305 50000 62480, R b58 19905 26705 34130 46610 14225 23305 50000 62480, R b59 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c5 : List Row := [R b60 19905 26705 34130 46610 14225 23305 50000 62480, R b61 19905 26705 34130 46610 14225 23305 50000 62480, R b62 19905 26705 34130 46610 14225 23305 50000 62480, R b63 19905 26705 34130 46610 14225 23305 50000 62480, R b64 19905 26705 34130 46610 14225 23305 50000 62480, R b65 19905 26705 34130 46610 14225 23305 50000 62480, R b66 19905 26705 34130 46610 14225 23305 50000 62480, R b67 19905 26705 34130 46610 14225 23305 50000 62480, R b68 19905 26705 34130 46610 14225 23305 50000 62480, R b69 19905 26705 34130 46610 14225 23305 50000 62480, R b70 19905 26705 34130 46610 14225 23305 50000 62480, R b71 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c6 : List Row := [R b72 19905 26705 34130 46610 14225 23305 50000 62480, R b73 19905 26705 34130 46610 14225 23305 50000 62480, R b74 19905 26705 34130 46610 14225 23305 50000 62480, R b75 19905 26705 34130 46610 14225 23305 50000 62480, R b76 19905 26705 34130 46610 14225 23305 50000 62480, R b77 19905 26705 34130 46610 14225 23305 50000 62480, R b78 19905 26705 34130 46610 14225 23305 50000 62480, R b79 19905 26705 34130 46610 14225 23305 50000 62480, R b80 19905 26705 34130 46610 14225 23305 50000 62480, R b81 19905 26705 34130 46610 14225 23305 50000 62480, R b82 19905 26705 34130 46610 14225 23305 50000 62480, R b83 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0c7 : List Row := [R b84 19905 26705 34130 46610 14225 23305 50000 62480, R b85 19905 26705 34130 46610 14225 23305 50000 62480, R b86 19905 26705 34130 46610 14225 23305 50000 62480, R b87 19905 26705 34130 46610 14225 23305 50000 62480, R b88 19905 26705 34130 46610 14225 23305 50000 62480, R b89 19905 26705 34130 46610 14225 23305 50000 62480, R b90 19905 26705 34130 46610 14225 23305 50000 62480, R b91 19905 26705 34130 46610 14225 23305 50000 62480, R b92 19905 26705 34130 46610 14225 23305 50000 62480, R b93 19905 26705 34130 46610 14225 23305 50000 62480, R b94 19905 26705 34130 46610 14225 23305 50000 62480, R b95 19905 26705 34130 46610 14225 23305 50000 62480]

def r14v0 : List Row := r14v0c0 ++ r14v0c1 ++ r14v0c2 ++ r14v0c3 ++ r14v0c4 ++ r14v0c5 ++ r14v0c6 ++ r14v0c7

theorem init14 : initRows box14 bandsAll = r14v0 := by decide +kernel

def box15 : Oct := ⟨19905,26705,46610,200000,27800,32385,0,50000⟩

def r15v0c0 : List Row := [R b48 19905 26705 47705 59090 27800 32385 37520 48905, R b49 19905 26705 47705 59090 27800 32385 37520 48905, R b50 19905 26705 47705 59090 27800 32385 37520 48905, R b51 19905 26705 47705 59090 27800 32385 37520 48905, R b52 19905 26705 47705 59090 27800 32385 37520 48905, R b53 19905 26705 47705 59090 27800 32385 37520 48905, R b54 19905 26705 47705 59090 27800 32385 37520 48905, R b55 19905 26705 47705 59090 27800 32385 37520 48905, R b56 19905 26705 47705 59090 27800 32385 37520 48905, R b57 19905 26705 47705 59090 27800 32385 37520 48905, R b58 19905 26705 47705 59090 27800 32385 37520 48905, R b59 19905 26705 47705 59090 27800 32385 37520 48905]

def r15v0c1 : List Row := [R b60 19905 26705 47705 59090 27800 32385 37520 48905, R b61 19905 26705 47705 59090 27800 32385 37520 48905, R b62 19905 26705 47705 59090 27800 32385 37520 48905, R b63 19905 26705 47705 59090 27800 32385 37520 48905, R b64 19905 26705 47705 59090 27800 32385 37520 48905, R b65 19905 26705 47705 59090 27800 32385 37520 48905, R b66 19905 26705 47705 59090 27800 32385 37520 48905, R b67 19905 26705 47705 59090 27800 32385 37520 48905, R b68 19905 26705 47705 59090 27800 32385 37520 48905, R b69 19905 26705 47705 59090 27800 32385 37520 48905, R b70 19905 26705 47705 59090 27800 32385 37520 48905, R b71 19905 26705 47705 59090 27800 32385 37520 48905]

def r15v0c2 : List Row := [R b72 19905 26705 47705 59090 27800 32385 37520 48905, R b73 19905 26705 47705 59090 27800 32385 37520 48905, R b74 19905 26705 47705 59090 27800 32385 37520 48905, R b75 19905 26705 47705 59090 27800 32385 37520 48905, R b76 19905 26705 47705 59090 27800 32385 37520 48905, R b77 19905 26705 47705 59090 27800 32385 37520 48905, R b78 19905 26705 47705 59090 27800 32385 37520 48905, R b79 19905 26705 47705 59090 27800 32385 37520 48905, R b80 19905 26705 47705 59090 27800 32385 37520 48905, R b81 19905 26705 47705 59090 27800 32385 37520 48905, R b82 19905 26705 47705 59090 27800 32385 37520 48905, R b83 19905 26705 47705 59090 27800 32385 37520 48905]

def r15v0c3 : List Row := [R b84 19905 26705 47705 59090 27800 32385 37520 48905, R b85 19905 26705 47705 59090 27800 32385 37520 48905, R b86 19905 26705 47705 59090 27800 32385 37520 48905, R b87 19905 26705 47705 59090 27800 32385 37520 48905, R b88 19905 26705 47705 59090 27800 32385 37520 48905, R b89 19905 26705 47705 59090 27800 32385 37520 48905, R b90 19905 26705 47705 59090 27800 32385 37520 48905, R b91 19905 26705 47705 59090 27800 32385 37520 48905, R b92 19905 26705 47705 59090 27800 32385 37520 48905, R b93 19905 26705 47705 59090 27800 32385 37520 48905, R b94 19905 26705 47705 59090 27800 32385 37520 48905, R b95 19905 26705 47705 59090 27800 32385 37520 48905]

def r15v0 : List Row := r15v0c0 ++ r15v0c1 ++ r15v0c2 ++ r15v0c3

theorem init15 : initRows box15 bandsPos = r15v0 := by decide +kernel

def box16 : Oct := ⟨23305,32385,46610,200000,19905,26705,50000,200000⟩

def r16v0c0 : List Row := [R b0 23305 32385 46610 59090 19905 26705 50000 62480, R b1 23305 32385 46610 59090 19905 26705 50000 62480, R b2 23305 32385 46610 59090 19905 26705 50000 62480, R b3 23305 32385 46610 59090 19905 26705 50000 62480, R b4 23305 32385 46610 59090 19905 26705 50000 62480, R b5 23305 32385 46610 59090 19905 26705 50000 62480, R b6 23305 32385 46610 59090 19905 26705 50000 62480, R b7 23305 32385 46610 59090 19905 26705 50000 62480, R b8 23305 32385 46610 59090 19905 26705 50000 62480, R b9 23305 32385 46610 59090 19905 26705 50000 62480, R b10 23305 32385 46610 59090 19905 26705 50000 62480, R b11 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c1 : List Row := [R b12 23305 32385 46610 59090 19905 26705 50000 62480, R b13 23305 32385 46610 59090 19905 26705 50000 62480, R b14 23305 32385 46610 59090 19905 26705 50000 62480, R b15 23305 32385 46610 59090 19905 26705 50000 62480, R b16 23305 32385 46610 59090 19905 26705 50000 62480, R b17 23305 32385 46610 59090 19905 26705 50000 62480, R b18 23305 32385 46610 59090 19905 26705 50000 62480, R b19 23305 32385 46610 59090 19905 26705 50000 62480, R b20 23305 32385 46610 59090 19905 26705 50000 62480, R b21 23305 32385 46610 59090 19905 26705 50000 62480, R b22 23305 32385 46610 59090 19905 26705 50000 62480, R b23 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c2 : List Row := [R b24 23305 32385 46610 59090 19905 26705 50000 62480, R b25 23305 32385 46610 59090 19905 26705 50000 62480, R b26 23305 32385 46610 59090 19905 26705 50000 62480, R b27 23305 32385 46610 59090 19905 26705 50000 62480, R b28 23305 32385 46610 59090 19905 26705 50000 62480, R b29 23305 32385 46610 59090 19905 26705 50000 62480, R b30 23305 32385 46610 59090 19905 26705 50000 62480, R b31 23305 32385 46610 59090 19905 26705 50000 62480, R b32 23305 32385 46610 59090 19905 26705 50000 62480, R b33 23305 32385 46610 59090 19905 26705 50000 62480, R b34 23305 32385 46610 59090 19905 26705 50000 62480, R b35 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c3 : List Row := [R b36 23305 32385 46610 59090 19905 26705 50000 62480, R b37 23305 32385 46610 59090 19905 26705 50000 62480, R b38 23305 32385 46610 59090 19905 26705 50000 62480, R b39 23305 32385 46610 59090 19905 26705 50000 62480, R b40 23305 32385 46610 59090 19905 26705 50000 62480, R b41 23305 32385 46610 59090 19905 26705 50000 62480, R b42 23305 32385 46610 59090 19905 26705 50000 62480, R b43 23305 32385 46610 59090 19905 26705 50000 62480, R b44 23305 32385 46610 59090 19905 26705 50000 62480, R b45 23305 32385 46610 59090 19905 26705 50000 62480, R b46 23305 32385 46610 59090 19905 26705 50000 62480, R b47 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c4 : List Row := [R b48 23305 32385 46610 59090 19905 26705 50000 62480, R b49 23305 32385 46610 59090 19905 26705 50000 62480, R b50 23305 32385 46610 59090 19905 26705 50000 62480, R b51 23305 32385 46610 59090 19905 26705 50000 62480, R b52 23305 32385 46610 59090 19905 26705 50000 62480, R b53 23305 32385 46610 59090 19905 26705 50000 62480, R b54 23305 32385 46610 59090 19905 26705 50000 62480, R b55 23305 32385 46610 59090 19905 26705 50000 62480, R b56 23305 32385 46610 59090 19905 26705 50000 62480, R b57 23305 32385 46610 59090 19905 26705 50000 62480, R b58 23305 32385 46610 59090 19905 26705 50000 62480, R b59 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c5 : List Row := [R b60 23305 32385 46610 59090 19905 26705 50000 62480, R b61 23305 32385 46610 59090 19905 26705 50000 62480, R b62 23305 32385 46610 59090 19905 26705 50000 62480, R b63 23305 32385 46610 59090 19905 26705 50000 62480, R b64 23305 32385 46610 59090 19905 26705 50000 62480, R b65 23305 32385 46610 59090 19905 26705 50000 62480, R b66 23305 32385 46610 59090 19905 26705 50000 62480, R b67 23305 32385 46610 59090 19905 26705 50000 62480, R b68 23305 32385 46610 59090 19905 26705 50000 62480, R b69 23305 32385 46610 59090 19905 26705 50000 62480, R b70 23305 32385 46610 59090 19905 26705 50000 62480, R b71 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c6 : List Row := [R b72 23305 32385 46610 59090 19905 26705 50000 62480, R b73 23305 32385 46610 59090 19905 26705 50000 62480, R b74 23305 32385 46610 59090 19905 26705 50000 62480, R b75 23305 32385 46610 59090 19905 26705 50000 62480, R b76 23305 32385 46610 59090 19905 26705 50000 62480, R b77 23305 32385 46610 59090 19905 26705 50000 62480, R b78 23305 32385 46610 59090 19905 26705 50000 62480, R b79 23305 32385 46610 59090 19905 26705 50000 62480, R b80 23305 32385 46610 59090 19905 26705 50000 62480, R b81 23305 32385 46610 59090 19905 26705 50000 62480, R b82 23305 32385 46610 59090 19905 26705 50000 62480, R b83 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0c7 : List Row := [R b84 23305 32385 46610 59090 19905 26705 50000 62480, R b85 23305 32385 46610 59090 19905 26705 50000 62480, R b86 23305 32385 46610 59090 19905 26705 50000 62480, R b87 23305 32385 46610 59090 19905 26705 50000 62480, R b88 23305 32385 46610 59090 19905 26705 50000 62480, R b89 23305 32385 46610 59090 19905 26705 50000 62480, R b90 23305 32385 46610 59090 19905 26705 50000 62480, R b91 23305 32385 46610 59090 19905 26705 50000 62480, R b92 23305 32385 46610 59090 19905 26705 50000 62480, R b93 23305 32385 46610 59090 19905 26705 50000 62480, R b94 23305 32385 46610 59090 19905 26705 50000 62480, R b95 23305 32385 46610 59090 19905 26705 50000 62480]

def r16v0 : List Row := r16v0c0 ++ r16v0c1 ++ r16v0c2 ++ r16v0c3 ++ r16v0c4 ++ r16v0c5 ++ r16v0c6 ++ r16v0c7

theorem init16 : initRows box16 bandsAll = r16v0 := by decide +kernel

def a0c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a0c1 : List (List GAct) := [[], [], [A 0 4 33824 [3,3,2,1,1,1,1,1,1,2,4,11,25,22,11,6,1]], [A 0 4 33840 [3,3,2,2,1,1,1,1,1,2,4,13,29,18,9,5,1]], [], [A 0 4 33888 [4,3,2,2,1,1,1,1,1,2,4,13,30,17,9,5]], [], [], [], [], [], []]

def a0c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a0c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [A 0 4 34304 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,24,9,6,4,3,2,2,2,1,1]], [A 0 4 34240 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,24,9,6,4,3,2,2,2,1,1]]]

def a0c4 : List (List GAct) := [[A 0 2 39296 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,6,24,8,5,4,3,2,2,2,1,1,1,1]], [A 0 4 34384 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,24,8,5,4,3,2,2,2,1,1,1,1,1]], [A 0 4 34496 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,22,7,5,4,3,2,2,1,1,1,1,1,1,1,1]], [A 0 4 34560 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,23,7,5,3,3,2,2,2,1,1,1,1,1,1,1,1]], [A 0 4 34640 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,5,6,10,19,6,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34688 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,26,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34720 [1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,7,12,17,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34784 [1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,14,15,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34816 [1,1,1,1,1,1,1,2,2,3,3,4,6,9,27,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34832 [1,1,1,1,1,1,2,2,3,3,5,7,11,24,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34816 [1,1,1,1,2,2,3,3,4,6,9,17,13,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34832 [1,1,1,2,2,3,3,4,6,9,17,14,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a0c5 : List (List GAct) := [[A 0 4 34832 [1,1,2,2,3,3,5,7,11,28,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34800 [1,2,2,3,3,5,7,11,29,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34784 [2,2,3,4,5,7,12,29,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34736 [2,2,3,4,6,9,16,22,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 34720 [2,3,4,5,8,13,29,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 4 34672 [2,3,4,6,9,16,25,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 4 34624 [3,4,5,8,13,33,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 4 34560 [3,4,6,9,16,28,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 4 34512 [3,4,6,10,18,25,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 0 4 34464 [3,4,6,10,19,25,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3]], [A 0 4 34384 [4,5,8,14,26,12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1]], [A 0 4 34336 [4,6,9,17,24,10,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1]]]

def a0c6 : List (List GAct) := [[A 0 4 34288 [4,6,10,19,22,9,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3]], [A 0 4 34224 [4,6,10,19,22,10,3,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2]], [A 0 4 34192 [4,6,10,20,21,11,3,1,1,1,1,1,1,1,1,1,2,2,2,3,3]], [A 0 2 40656 [5,7,13,29,17,4,2,1,1,1,1,1,1,2,2,2,3,3,1]], [A 0 4 34080 [5,8,14,25,16,7,2,1,1,1,1,1,1,1,2,2,2,3,3]], [A 0 4 34032 [5,8,14,25,16,7,3,1,1,1,1,1,1,2,2,2,3,3]], [A 0 4 34000 [5,8,15,25,16,7,3,1,1,1,1,1,1,2,2,2,3,2]], [A 0 4 33952 [5,8,15,24,16,8,3,2,1,1,1,1,1,2,2,3,3]], [A 0 4 33920 [5,8,15,24,17,8,3,1,1,1,1,1,1,2,2,3,3]], [A 0 4 33888 [5,8,16,24,17,8,3,1,1,1,1,1,1,2,2,3,2]], [A 0 4 33856 [5,8,16,24,17,8,3,2,1,1,1,1,1,2,2,3,1]], [A 0 4 33824 [5,8,16,24,17,8,4,2,1,1,1,1,1,2,2,3]]]

def a0c7 : List (List GAct) := [[A 0 4 33808 [4,7,14,23,17,12,4,2,2,1,1,1,1,2,2,3]]]

def a0 : List (List GAct) := a0c0 ++ a0c1 ++ a0c2 ++ a0c3 ++ a0c4 ++ a0c5 ++ a0c6 ++ a0c7

def r2v1c0 : List Row := [R b0 7000 12825 40785 52435 33785 39610 17390 29040, R b1 6990 12825 40775 52445 33785 39620 17370 29040, R b2 6990 12825 40775 52445 33785 39620 17370 29040, R b3 6980 12825 40765 52455 33785 39630 17350 29040, R b4 6975 12825 40760 52460 33785 39635 17340 29040, R b5 6960 12825 40745 52475 33785 39650 17310 29040, R b6 6945 12825 40730 52490 33785 39665 17280 29040, R b7 6930 12825 40715 52505 33785 39680 17250 29040, R b8 6915 12825 40700 52520 33785 39695 17220 29040, R b9 6890 12825 40675 52545 33785 39720 17170 29040, R b10 6865 12825 40650 52570 33785 39745 17120 29040, R b11 6840 12825 40625 52595 33785 39770 17070 29040]

def r2v1c1 : List Row := [R b12 6820 12825 40605 52615 33785 39790 17030 29040, R b13 6785 12825 40570 52650 33785 39825 16960 29040, R b14 6755 12825 40540 52680 33824 39855 16900 29040, R b15 6725 12825 40510 52710 33840 39885 16840 29040, R b16 6695 12825 40480 52740 33785 39915 16780 29040, R b17 6655 12825 40440 52780 33888 39955 16700 29040, R b18 6620 12825 40405 52815 33785 39990 16630 29040, R b19 6580 12825 40365 52855 33785 40030 16550 29040, R b20 6545 12825 40330 52890 33785 40065 16480 29040, R b21 6500 12825 40285 52935 33785 40110 16390 29040, R b22 6460 12825 40245 52975 33785 40150 16310 29040, R b23 6415 12825 40200 53020 33785 40195 16220 29040]

def r2v1c2 : List Row := [R b24 6375 12825 40160 53060 33785 40235 16140 29040, R b25 6325 12825 40110 53110 33785 40285 16040 29040, R b26 6275 12825 40060 53160 33785 40335 15940 29040, R b27 6225 12825 40010 53210 33785 40385 15840 29040, R b28 6180 12825 39965 53255 33785 40430 15750 29040, R b29 6125 12825 39910 53310 33785 40485 15640 29040, R b30 6070 12825 39855 53365 33785 40540 15530 29040, R b31 6015 12825 39800 53420 33785 40595 15420 29040, R b32 5965 12825 39750 53470 33785 40645 15320 29040, R b33 5910 12825 39695 53525 33785 40700 15210 29040, R b34 5850 12825 39635 53585 33785 40760 15090 29040, R b35 5790 12825 39575 53645 33785 40820 14970 29040]

def r2v1c3 : List Row := [R b36 5735 12825 39520 53700 33785 40875 14860 29040, R b37 5670 12825 39455 53765 33785 40940 14730 29040, R b38 5605 12825 39390 53830 33785 41005 14600 29040, R b39 5545 12825 39330 53890 33785 41065 14480 29040, R b40 5485 12825 39270 53950 33785 41125 14360 29040, R b41 5415 12825 39200 54020 33785 41195 14220 29040, R b42 5350 12825 39135 54085 33785 41260 14090 29040, R b43 5280 12825 39065 54155 33785 41330 13950 29040, R b44 5215 12825 39000 54220 33785 41395 13820 29040, R b45 5140 12825 38925 54295 33785 41470 13670 29040, R b46 5070 12825 38855 54365 34304 41540 13530 29040, R b47 5000 12825 38785 54435 34240 41610 13390 29040]

def r2v1c4 : List Row := [R b48 5000 12825 39296 54435 33785 41610 13390 29040, R b49 5065 12825 38850 54370 34384 41545 13520 29040, R b50 5140 12825 38925 54295 34496 41470 13670 29040, R b51 5210 12825 38995 54225 34560 41400 13810 29040, R b52 5280 12825 39065 54155 34640 41330 13950 29040, R b53 5345 12825 39130 54090 34688 41265 14080 29040, R b54 5410 12825 39195 54025 34720 41200 14210 29040, R b55 5480 12825 39265 53955 34784 41130 14350 29040, R b56 5545 12825 39330 53890 34816 41065 14480 29040, R b57 5605 12825 39390 53830 34832 41005 14600 29040, R b58 5665 12825 39450 53770 34816 40945 14720 29040, R b59 5730 12825 39515 53705 34832 40880 14850 29040]

def r2v1c5 : List Row := [R b60 5790 12825 39575 53645 34832 40820 14970 29040, R b61 5845 12825 39630 53590 34800 40765 15080 29040, R b62 5905 12825 39690 53530 34784 40705 15200 29040, R b63 5960 12825 39745 53475 34736 40650 15310 29040, R b64 6020 12825 39805 53415 34720 40590 15430 29040, R b65 6070 12825 39855 53365 34672 40540 15530 29040, R b66 6125 12825 39910 53310 34624 40485 15640 29040, R b67 6175 12825 39960 53260 34560 40435 15740 29040, R b68 6230 12825 40015 53205 34512 40380 15850 29040, R b69 6275 12825 40060 53160 34464 40335 15940 29040, R b70 6320 12825 40105 53115 34384 40290 16030 29040, R b71 6370 12825 40155 53065 34336 40240 16130 29040]

def r2v1c6 : List Row := [R b72 6415 12825 40200 53020 34288 40195 16220 29040, R b73 6455 12825 40240 52980 34224 40155 16300 29040, R b74 6500 12825 40285 52935 34192 40110 16390 29040, R b75 6540 12825 40656 52895 33785 40070 16470 29040, R b76 6585 12825 40370 52850 34080 40025 16560 29040, R b77 6620 12825 40405 52815 34032 39990 16630 29040, R b78 6655 12825 40440 52780 34000 39955 16700 29040, R b79 6690 12825 40475 52745 33952 39920 16770 29040, R b80 6725 12825 40510 52710 33920 39885 16840 29040, R b81 6755 12825 40540 52680 33888 39855 16900 29040, R b82 6785 12825 40570 52650 33856 39825 16960 29040, R b83 6815 12825 40600 52620 33824 39795 17020 29040]

def r2v1c7 : List Row := [R b84 6845 12825 40630 52590 33808 39765 17080 29040, R b85 6865 12825 40650 52570 33785 39745 17120 29040, R b86 6890 12825 40675 52545 33785 39720 17170 29040, R b87 6910 12825 40695 52525 33785 39700 17210 29040, R b88 6930 12825 40715 52505 33785 39680 17250 29040, R b89 6945 12825 40730 52490 33785 39665 17280 29040, R b90 6960 12825 40745 52475 33785 39650 17310 29040, R b91 6970 12825 40755 52465 33785 39640 17330 29040, R b92 6985 12825 40770 52450 33785 39625 17360 29040, R b93 6990 12825 40775 52445 33785 39620 17370 29040, R b94 6990 12825 40775 52445 33785 39620 17370 29040, R b95 6995 12825 40780 52440 33785 39615 17380 29040]

def r2v1 : List Row := r2v1c0 ++ r2v1c1 ++ r2v1c2 ++ r2v1c3 ++ r2v1c4 ++ r2v1c5 ++ r2v1c6 ++ r2v1c7

theorem st0 : stepRows [bankOf r11v0] r2v0 a0 = r2v1 := by decide +kernel

def a1c0 : List (List GAct) := [[A 0 2 22064 [1,1,1,1,1,2,3,4,6,8,10,10,10,13,11,7,3,2,1,1]], [A 0 2 22016 [1,1,1,1,1,1,2,3,4,6,8,11,9,10,13,11,7,3,2,1]], [A 0 2 22000 [1,1,1,1,1,1,1,2,3,4,6,8,10,9,9,13,12,7,4,2]], [A 0 2 21936 [2,1,1,1,1,1,2,2,3,5,7,10,9,9,12,13,10,5,2]], [A 0 2 21904 [2,1,1,1,1,1,1,2,3,4,6,8,10,8,9,13,13,8,4]], [A 0 2 21872 [2,1,1,1,1,1,1,1,1,2,3,4,6,9,8,7,9,13,13,8,4]], [A 0 2 21824 [2,2,1,1,1,1,1,1,1,2,3,5,7,9,7,7,10,14,13,6,2]], [A 0 2 21776 [3,2,1,1,1,1,1,1,2,3,4,6,8,8,6,8,13,15,8,4]], [A 0 2 21728 [3,2,1,1,1,1,1,1,1,2,3,4,6,8,7,6,8,13,15,9,3]], [A 0 2 21664 [4,2,1,1,1,1,1,1,1,2,3,5,7,7,7,6,9,15,14,7,1]], [A 0 2 21616 [4,2,2,1,1,1,1,1,1,2,3,5,7,7,6,6,9,15,14,7,1]], [A 0 2 21552 [4,3,2,1,1,1,1,1,1,2,3,5,6,7,6,5,8,14,16,8,1]]]

def a1c1 : List (List GAct) := [[A 0 2 21520 [5,3,2,1,1,1,1,1,2,3,5,6,6,6,4,7,13,17,10,2]], [A 0 2 21456 [5,3,2,1,1,1,1,1,1,1,2,3,4,5,6,5,4,6,11,17,12,4]], [A 0 2 21408 [5,3,2,2,1,1,1,1,1,1,2,3,4,5,5,5,4,5,10,17,13,5]], [A 0 2 21344 [6,3,2,2,1,1,1,1,1,1,2,3,4,5,5,5,4,6,13,18,10,2]], [A 0 2 21312 [6,4,2,2,1,1,1,1,1,1,2,3,4,5,5,4,3,5,10,18,12,5]], [A 0 2 21232 [6,4,3,2,1,1,1,1,1,1,2,3,4,4,5,4,3,4,9,17,14,6]], [A 0 2 21184 [6,4,3,2,1,1,1,1,1,1,1,2,3,3,4,4,4,3,3,6,14,17,10,1]], [A 0 2 21120 [6,5,3,2,1,1,1,1,1,1,1,2,2,3,4,4,4,3,2,5,12,19,11,2]], [A 0 2 21088 [7,5,3,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,2,4,11,20,11,3]], [A 0 2 21008 [7,5,3,2,2,1,1,1,1,1,1,2,2,3,3,3,3,3,2,3,7,17,15,8]], [A 0 2 20976 [7,5,4,2,2,1,1,1,1,1,1,1,2,2,3,3,3,3,2,2,4,11,20,12,2]], [A 0 2 20896 [7,5,4,3,2,1,1,2,1,1,2,2,3,3,3,3,2,2,4,12,19,12,2]]]

def a1c2 : List (List GAct) := [[A 0 2 20864 [7,6,4,3,2,1,1,1,1,1,1,1,2,2,3,3,3,2,2,2,5,15,17,10,1]], [A 0 2 20800 [7,6,4,3,2,1,1,1,1,1,1,1,1,2,2,2,3,3,2,2,2,5,15,17,10,1]], [A 0 2 20752 [7,6,4,3,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,3,10,20,12,4]], [A 0 2 20688 [8,6,4,3,2,2,1,1,2,1,1,1,1,2,2,2,2,2,2,1,1,3,10,19,12,5]], [A 0 2 20640 [8,6,5,3,2,2,1,1,2,1,1,1,2,2,2,2,2,2,1,1,3,11,19,12,4]], [A 0 2 20576 [8,6,5,3,3,2,1,1,2,1,1,1,1,2,2,2,2,2,1,1,3,11,19,12,4]], [A 0 2 20528 [8,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,3,11,18,12,5]], [A 0 2 20480 [8,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,20,12,7]], [A 0 2 20432 [8,7,5,4,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,19,13,7]], [A 0 2 20384 [8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,18,12,8]], [A 0 2 20336 [8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,18,14,10,2]], [A 0 2 20272 [8,7,6,4,3,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,9,17,12,9]]]

def a1c3 : List (List GAct) := [[A 0 2 20240 [8,7,6,4,3,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,2,10,17,12,8]], [A 0 2 20192 [7,7,6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,18,12,10,3]], [A 0 2 20128 [7,7,6,5,4,3,2,1,1,1,1,2,1,1,1,1,1,1,1,1,6,17,12,9,4]], [A 0 2 20080 [7,7,6,5,4,3,2,2,1,1,1,2,1,1,1,1,1,1,2,12,14,11,8,2]], [A 0 2 20064 [7,7,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,6,16,11,9,6]], [A 0 2 20000 [7,6,6,5,4,4,3,2,1,1,1,1,2,1,1,1,1,2,12,13,10,8,4]], [A 0 2 19968 [6,6,6,5,4,4,3,2,2,1,1,1,1,2,1,1,1,1,7,15,10,8,7,1]], [A 0 2 19920 [6,6,6,5,5,4,3,2,2,2,1,1,2,1,1,3,16,11,8,7,4]], [A 0 2 19904 [6,6,6,5,4,4,3,3,2,2,1,1,1,2,1,2,15,10,8,7,6,1]], [A 0 0 14704 [6,6,6,5,4,4,3,3,2,2,1,1,1,1,2,3,3,3,3,4,5,6,7,7,6,2]], [A 0 0 14752 [5,5,5,5,5,4,4,3,2,2,2,1,1,1,1,3,2,2,2,3,3,4,5,5,7,6,6,2]], [A 0 0 14832 [5,5,5,5,4,4,3,3,3,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,2,3,3,4,5,6,5,5,4]]]

def a1c4 : List (List GAct) := [[A 0 0 14800 [5,5,5,5,5,4,4,3,3,2,2,2,1,1,2,1,1,1,1,1,1,1,2,2,2,3,4,4,5,6,5,5,2]], [A 0 0 14736 [5,6,6,6,5,5,4,4,3,2,3,1,1,1,1,1,1,1,2,2,2,3,4,5,6,6,5,5]], [A 0 0 14656 [6,7,7,6,6,5,5,4,3,2,1,1,1,1,2,2,2,3,4,5,6,6,6,5]], [A 0 0 14592 [7,7,7,7,7,6,5,3,1,2,1,1,1,1,2,2,3,3,4,5,6,7,6,2]], [A 0 0 14544 [7,8,8,8,7,6,4,1,1,1,2,1,1,1,1,2,2,3,4,5,6,7,7,3]], [A 0 0 14480 [8,9,9,8,7,6,2,1,1,1,2,1,1,1,2,2,3,4,5,6,7,7,3]], [A 0 0 14432 [8,9,9,9,8,5,1,1,1,1,1,2,1,1,1,2,2,3,4,5,6,7,7,2]], [A 0 0 14384 [9,10,10,9,9,1,1,1,1,1,1,1,2,1,1,1,2,2,3,4,5,6,8,7]], [A 0 0 14320 [9,10,10,9,9,2,1,1,1,1,1,2,2,1,2,2,3,4,5,6,8,7]], [A 0 0 14272 [9,10,10,10,8,1,1,1,1,1,1,1,1,2,2,2,2,3,4,5,6,8,7]], [A 0 0 14208 [10,11,10,10,6,1,1,1,1,1,1,1,1,2,2,2,2,3,4,5,6,8,7]], [A 0 0 14160 [10,11,11,10,5,2,1,1,1,2,2,2,2,2,2,3,4,5,7,8,5]]]

def a1c5 : List (List GAct) := [[A 0 0 14112 [10,11,11,11,5,1,1,1,1,2,2,2,3,2,2,3,4,5,7,9,3]], [A 0 0 14064 [10,11,11,11,4,1,1,1,1,1,2,2,2,3,2,2,3,4,5,7,8,4], A 0 2 21552 [3,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,10,5,4,4,4,4,3,3]], [A 0 0 14016 [10,11,11,11,4,1,1,1,1,2,2,2,2,3,3,3,4,5,7,8,4], A 0 2 21664 [3,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,5,4,4,4,3,3,3,1]], [A 0 0 13968 [10,11,11,11,4,1,1,1,1,2,2,2,2,3,3,2,3,4,6,7,9], A 0 2 21776 [3,3,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,8,4,4,4,3,3,3,3,2]], [A 0 0 13936 [10,12,12,12,2,1,1,1,2,2,3,3,4,3,3,4,6,8,7], A 0 2 21888 [3,3,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,4,4,4,3,3,3,3,3]], [A 0 0 13872 [11,12,12,11,2,1,1,1,2,2,3,3,4,3,3,4,6,8,7], A 0 2 22000 [3,3,3,3,4,4,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,8,4,4,3,3,3,3,3,3]], [A 0 0 13824 [11,12,12,11,2,1,1,1,2,2,3,3,4,4,3,5,6,8,5], A 0 2 22096 [3,3,3,3,3,4,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,9,4,3,3,3,3,3,3,3]], [A 0 0 13776 [11,12,12,10,2,1,1,1,1,2,3,3,4,4,4,4,5,7,9], A 0 2 22208 [3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,8,3,3,3,3,3,3,2,2,2,1]], [A 0 0 13744 [11,12,13,10,2,1,1,2,2,3,4,4,4,4,4,6,8,5], A 0 2 22320 [2,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,8,3,3,3,2,2,2,2,2,2,2,2]], [A 0 0 13680 [11,12,13,10,2,1,1,2,3,3,4,4,5,4,5,7,9], A 0 2 22400 [2,2,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,8,3,3,2,2,2,2,2,2,2,2,2]], [A 0 0 13632 [11,12,13,10,2,1,1,2,3,4,4,4,5,4,5,7,8], A 0 2 22496 [2,2,2,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,2,2,2,2,2,2,2,2,2,2,2,1]], [A 0 0 13600 [11,12,13,9,2,1,1,1,2,3,4,5,6,5,5,7,8,1], A 0 2 22592 [2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,2,2,2,2,2,2,2,2,2,2,2]]]

def a1c6 : List (List GAct) := [[A 0 0 13552 [11,12,13,9,2,1,1,1,2,3,4,5,6,5,5,6,8,2], A 0 2 22688 [2,2,2,2,2,2,2,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1]], [A 0 0 13504 [11,12,13,9,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 0 2 22752 [1,1,2,2,2,2,2,2,2,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13472 [10,12,13,10,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 0 2 22848 [1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13424 [10,12,13,10,2,1,1,1,2,3,5,6,7,6,6,7,4], A 0 2 22896 [1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,3,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13392 [10,12,14,9,2,1,1,1,2,3,5,6,7,6,6,7,4], A 0 2 22880 [1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2,2,3,3,3,4,5,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13344 [10,12,14,9,2,1,1,1,2,3,5,6,7,7,6,7,3], A 0 2 22816 [1,2,2,2,2,3,3,3,3,3,4,4,3,3,3,3,3,5,5,6,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13296 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,7,5], A 0 2 22768 [2,2,2,3,3,3,4,4,4,4,4,4,4,4,6,6,7,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13264 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,6,6], A 0 2 22688 [2,2,3,3,4,4,4,5,5,5,5,5,7,8,9,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 13232 [10,12,14,9,2,1,1,1,2,4,6,8,8,7,7,4], A 0 2 22640 [2,3,3,4,4,5,5,5,6,6,7,8,10,7,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 13184 [10,12,14,9,2,1,1,2,3,5,7,8,8,7,7], A 0 2 22608 [2,3,3,4,5,5,6,6,6,6,10,10,8,5,3,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 6 49104 [10,12,14,8,3,1,1,2,3,5,8,9,8,7,5], A 0 0 13136 [10,12,14,9,2,1,1,2,3,5,8,9,8,8,4], A 0 2 22576 [2,3,3,4,5,5,6,6,7,7,10,11,7,5,2,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 13104 [9,12,14,9,3,1,1,2,3,6,8,9,8,8,3], A 0 2 22528 [2,3,4,4,5,6,7,7,8,12,11,7,5,2,2,1,1,1,1,1,1,1,2,2]]]

def a1c7 : List (List GAct) := [[A 0 6 49040 [9,12,14,9,3,1,1,2,4,6,9,9,8,8,1], A 0 0 13072 [9,12,14,9,3,1,1,2,4,6,9,9,8,8,1], A 0 2 22496 [2,3,4,5,6,7,7,8,12,12,9,5,3,2,1,1,1,1,1,1,1,2,2]], [A 0 0 13024 [9,12,14,9,3,1,1,2,4,7,9,10,9,6], A 0 2 22448 [2,3,4,5,6,7,8,9,14,11,8,4,3,2,1,1,1,1,1,1,2,2]], [A 0 0 12992 [9,12,14,9,3,1,1,2,4,7,10,10,9,5], A 0 2 22432 [2,3,4,5,6,7,8,9,14,11,8,5,3,2,1,1,1,1,1,1,1,2]], [A 0 0 12944 [9,12,14,9,3,1,1,2,4,7,10,10,9,5], A 0 2 22384 [2,3,4,5,6,7,8,10,13,12,8,5,3,2,1,1,1,1,1,1,2]], [A 0 0 12928 [8,11,13,10,4,1,1,1,2,4,7,10,10,9,5], A 0 2 22352 [2,3,4,5,6,8,9,10,13,11,8,5,3,2,1,1,1,1,1,1,1]], [A 0 0 12880 [8,11,13,10,4,1,1,1,2,4,8,11,10,10,2], A 0 2 22304 [2,3,4,5,6,8,9,11,12,12,8,5,3,2,1,1,1,1,1,1]], [A 0 0 12848 [8,11,13,10,4,1,1,1,2,4,8,11,11,10,1], A 0 2 22288 [2,2,3,4,5,7,8,10,14,12,10,6,4,2,2,1,1,1,1,1]], [A 0 2 22240 [1,2,2,3,4,6,7,9,11,12,12,10,6,4,2,1,1,1,1,1]], [A 0 2 22192 [1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1,1]], [A 0 2 22160 [1,1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1]], [A 0 2 22128 [1,1,1,2,2,3,4,6,8,10,11,10,12,10,7,3,2,1,1,1]], [A 0 2 22080 [1,1,1,1,2,3,4,5,7,9,11,11,12,12,8,4,2,1,1]]]

def a1 : List (List GAct) := a1c0 ++ a1c1 ++ a1c2 ++ a1c3 ++ a1c4 ++ a1c5 ++ a1c6 ++ a1c7

def r4v1c0 : List Row := [R b0 12825 19879 22064 33914 7000 14035 48790 62879, R b1 12825 19879 22016 33914 6990 14035 48790 62889, R b2 12825 19879 22000 33914 6990 14035 48790 62889, R b3 12825 19879 21936 33914 6980 14035 48790 62899, R b4 12825 19879 21904 33914 6975 14035 48790 62904, R b5 12825 19879 21872 33914 6960 14035 48790 62919, R b6 12825 19879 21824 33914 6945 14035 48790 62934, R b7 12825 19879 21776 33914 6930 14035 48790 62949, R b8 12825 19879 21728 33914 6915 14035 48790 62964, R b9 12825 19879 21664 33914 6890 14035 48790 62989, R b10 12825 19879 21616 33914 6865 14035 48790 63014, R b11 12825 19879 21552 33914 6840 14035 48790 63039]

def r4v1c1 : List Row := [R b12 12825 19879 21520 33914 6820 14035 48790 63059, R b13 12825 19879 21456 33914 6785 14035 48790 63094, R b14 12825 19879 21408 33914 6755 14035 48790 63124, R b15 12825 19879 21344 33914 6725 14035 48790 63154, R b16 12825 19879 21312 33914 6695 14035 48790 63184, R b17 12825 19879 21232 33914 6655 14035 48790 63224, R b18 12825 19879 21184 33914 6620 14035 48790 63259, R b19 12825 19879 21120 33914 6580 14035 48790 63299, R b20 12825 19879 21088 33914 6545 14035 48790 63334, R b21 12825 19879 21008 33914 6500 14035 48790 63379, R b22 12825 19879 20976 33914 6460 14035 48790 63419, R b23 12825 19879 20896 33914 6415 14035 48790 63464]

def r4v1c2 : List Row := [R b24 12825 19879 20864 33914 6375 14035 48790 63504, R b25 12825 19879 20800 33914 6325 14035 48790 63554, R b26 12825 19879 20752 33914 6275 14035 48790 63604, R b27 12825 19879 20688 33914 6225 14035 48790 63654, R b28 12825 19879 20640 33914 6180 14035 48790 63699, R b29 12825 19879 20576 33914 6125 14035 48790 63754, R b30 12825 19879 20528 33914 6070 14035 48790 63809, R b31 12825 19879 20480 33914 6015 14035 48790 63864, R b32 12825 19879 20432 33914 5965 14035 48790 63914, R b33 12825 19879 20384 33914 5910 14035 48790 63969, R b34 12825 19879 20336 33914 5850 14035 48790 64029, R b35 12825 19879 20272 33914 5790 14035 48790 64089]

def r4v1c3 : List Row := [R b36 12825 19879 20240 33914 5735 14035 48790 64144, R b37 12825 19879 20192 33914 5670 14035 48790 64209, R b38 12825 19879 20128 33914 5605 14035 48790 64274, R b39 12825 19879 20080 33914 5545 14035 48790 64334, R b40 12825 19879 20064 33914 5485 14035 48790 64394, R b41 12825 19879 20000 33914 5415 14035 48790 64464, R b42 12825 19879 19968 33914 5350 14035 48790 64529, R b43 12825 19879 19920 33914 5280 14035 48790 64599, R b44 12825 19879 19904 33914 5215 14035 48790 64664, R b45 14704 19879 17965 33914 5140 14035 48790 64739, R b46 14752 19879 17895 33914 5070 14035 48790 64809, R b47 14832 19879 17825 33914 5000 14035 48790 64879]

def r4v1c4 : List Row := [R b48 14800 19879 17825 33914 5000 14035 48790 64879, R b49 14736 19879 17890 33914 5065 14035 48790 64814, R b50 14656 19879 17965 33914 5140 14035 48790 64739, R b51 14592 19879 18035 33914 5210 14035 48790 64669, R b52 14544 19879 18105 33914 5280 14035 48790 64599, R b53 14480 19879 18170 33914 5345 14035 48790 64534, R b54 14432 19879 18235 33914 5410 14035 48790 64469, R b55 14384 19879 18305 33914 5480 14035 48790 64399, R b56 14320 19879 18370 33914 5545 14035 48790 64334, R b57 14272 19879 18430 33914 5605 14035 48790 64274, R b58 14208 19879 18490 33914 5665 14035 48790 64214, R b59 14160 19879 18555 33914 5730 14035 48790 64149]

def r4v1c5 : List Row := [R b60 14112 19879 18615 33914 5790 14035 48790 64089, R b61 14064 19879 21552 33914 5845 14035 48790 64034, R b62 14016 19879 21664 33914 5905 14035 48790 63974, R b63 13968 19879 21776 33914 5960 14035 48790 63919, R b64 13936 19879 21888 33914 6020 14035 48790 63859, R b65 13872 19879 22000 33914 6070 14035 48790 63809, R b66 13824 19879 22096 33914 6125 14035 48790 63754, R b67 13776 19879 22208 33914 6175 14035 48790 63704, R b68 13744 19879 22320 33914 6230 14035 48790 63649, R b69 13680 19879 22400 33914 6275 14035 48790 63604, R b70 13632 19879 22496 33914 6320 14035 48790 63559, R b71 13600 19879 22592 33914 6370 14035 48790 63509]

def r4v1c6 : List Row := [R b72 13552 19879 22688 33914 6415 14035 48790 63464, R b73 13504 19879 22752 33914 6455 14035 48790 63424, R b74 13472 19879 22848 33914 6500 14035 48790 63379, R b75 13424 19879 22896 33914 6540 14035 48790 63339, R b76 13392 19879 22880 33914 6585 14035 48790 63294, R b77 13344 19879 22816 33914 6620 14035 48790 63259, R b78 13296 19879 22768 33914 6655 14035 48790 63224, R b79 13264 19879 22688 33914 6690 14035 48790 63189, R b80 13232 19879 22640 33914 6725 14035 48790 63154, R b81 13184 19879 22608 33914 6755 14035 48790 63124, R b82 13136 19879 22576 33914 6785 14035 49104 63094, R b83 13104 19879 22528 33914 6815 14035 48790 63064]

def r4v1c7 : List Row := [R b84 13072 19879 22496 33914 6845 14035 49040 63034, R b85 13024 19879 22448 33914 6865 14035 48790 63014, R b86 12992 19879 22432 33914 6890 14035 48790 62989, R b87 12944 19879 22384 33914 6910 14035 48790 62969, R b88 12928 19879 22352 33914 6930 14035 48790 62949, R b89 12880 19879 22304 33914 6945 14035 48790 62934, R b90 12848 19879 22288 33914 6960 14035 48790 62919, R b91 12825 19879 22240 33914 6970 14035 48790 62909, R b92 12825 19879 22192 33914 6985 14035 48790 62894, R b93 12825 19879 22160 33914 6990 14035 48790 62889, R b94 12825 19879 22128 33914 6990 14035 48790 62889, R b95 12825 19879 22080 33914 6995 14035 48790 62884]

def r4v1 : List Row := r4v1c0 ++ r4v1c1 ++ r4v1c2 ++ r4v1c3 ++ r4v1c4 ++ r4v1c5 ++ r4v1c6 ++ r4v1c7

theorem st1 : stepRows [bankOf r0v0] r4v0 a1 = r4v1 := by decide +kernel

def a2c0 : List (List GAct) := [[A 0 6 25472 [1,2,3,6,10,13,11,14,12,8,5,3,2,2,1,1,1,1], A 1 2 47616 [1,1,1,1,2,2,4,6,10,12,11,12,9,7,5,4,2,2,1,1,1,1]], [A 0 6 25504 [1,1,2,3,6,10,12,11,14,12,8,5,3,3,2,1,1,1], A 1 2 47584 [1,1,1,1,1,1,2,3,5,8,12,10,11,11,9,6,4,3,2,2,1,1]], [A 0 6 25568 [1,1,1,2,3,6,10,12,12,12,12,8,5,4,2,2,1,1,1], A 1 2 47568 [1,1,1,1,1,1,1,2,3,5,9,12,10,11,11,8,6,5,3,2,1,1]], [A 0 6 25568 [1,1,1,2,3,5,9,12,12,14,12,8,6,4,2,2,1,1], A 1 2 47536 [2,1,1,1,1,1,2,3,5,8,12,10,12,11,9,6,5,3,2,1]], [A 0 6 25632 [1,1,1,1,2,3,5,9,12,13,12,12,8,6,4,3,2,1], A 1 2 47520 [2,1,1,1,1,1,1,2,3,5,9,12,12,13,11,8,6,4,3]], [A 0 6 25664 [1,1,1,1,1,2,3,5,9,12,13,12,11,8,6,4,3,2,1], A 0 0 12832 [10,11,11,8,5,2,1,1,3,8,14,11,9,2], A 1 2 47520 [2,1,1,1,1,1,1,1,2,3,5,9,11,12,13,11,8,6,4,3]], [A 0 6 25712 [1,1,1,1,1,1,2,3,5,8,11,13,11,11,9,6,4,3,2,2], A 1 2 47504 [2,2,1,1,1,1,1,1,2,3,5,9,11,13,13,11,8,6,4,1]], [A 0 6 25728 [1,1,1,1,1,1,1,2,4,6,10,12,15,11,9,7,5,3,3,2], A 0 0 12912 [9,10,11,8,5,3,1,1,1,3,8,14,12,9,1], A 1 2 47504 [3,2,1,1,1,1,1,1,2,3,6,10,11,14,12,10,8,6,3]], [A 0 6 25776 [2,1,1,1,1,1,1,2,4,6,10,12,13,11,9,7,5,4,3,2], A 0 0 12960 [9,9,11,9,5,3,1,1,1,3,9,14,11,9,1], A 1 2 47504 [3,2,1,1,1,1,1,1,2,3,5,9,11,15,13,10,8,6,3]], [A 0 6 25808 [2,1,1,1,1,1,1,1,2,4,6,10,12,12,10,9,7,5,4,3,2,1], A 0 0 12976 [9,9,10,9,6,3,1,1,1,3,9,14,12,9], A 1 2 47504 [3,2,1,1,1,1,1,1,1,2,3,6,10,11,15,12,10,8,6,1]], [A 0 6 25840 [2,1,1,1,1,1,1,1,1,2,4,6,10,12,11,10,9,7,5,4,3,2,1], A 0 0 13024 [8,9,10,9,6,3,2,1,1,3,9,14,12,9], A 1 2 47536 [4,2,1,1,1,1,1,1,1,1,2,4,7,10,12,13,12,9,7,5,1]], [A 0 6 25872 [2,1,1,1,1,1,1,1,1,1,2,5,7,11,12,9,10,8,7,5,4,3,2], A 0 0 13056 [8,9,9,9,6,4,2,1,1,4,11,14,11,7], A 1 2 47536 [4,3,1,1,1,1,1,1,1,2,4,7,10,13,13,11,10,7,5]]]

def a2c1 : List (List GAct) := [[A 0 6 25920 [2,2,1,1,1,1,1,1,1,2,4,5,9,12,11,9,9,7,5,4,3,3,2], A 0 0 13120 [7,8,9,9,7,4,2,1,1,1,4,11,14,11,7], A 1 2 47584 [4,3,2,1,1,1,1,1,1,2,4,7,10,14,13,11,9,7,4]], [A 0 6 25936 [2,2,1,1,1,1,1,1,1,1,2,4,5,9,11,10,8,9,7,6,4,3,3,2,1], A 0 0 13136 [7,8,8,8,7,5,3,1,1,1,4,12,13,11,7], A 1 2 47584 [5,3,2,1,1,1,1,1,1,2,4,7,10,16,12,11,9,7,2]], [A 0 6 26000 [2,1,1,1,1,1,1,1,1,1,1,1,2,4,5,9,10,9,7,8,7,6,5,4,3,2,2], A 0 0 13168 [7,7,8,8,7,5,3,2,1,2,7,14,13,10,2], A 1 2 47616 [5,3,2,1,1,1,1,1,1,1,2,4,7,10,17,12,10,9,7,1]], [A 0 6 26032 [2,2,1,1,1,1,1,1,1,1,1,1,2,4,6,10,8,8,7,8,7,6,5,3,3,2,2,1], A 0 0 13216 [7,7,8,8,7,5,3,1,1,1,2,7,14,13,10,2], A 1 2 47648 [5,3,2,2,1,1,1,1,1,1,2,4,7,11,15,12,10,9,7,1]], [A 0 6 26112 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,6,9,7,7,5,6,7,6,5,4,3,3,3,2,2], A 0 0 13264 [8,7,7,8,7,5,3,1,1,1,2,7,14,13,10,2], A 1 2 47696 [5,3,3,2,1,1,1,1,1,1,2,4,7,11,14,11,11,9,7,1]], [A 0 6 26144 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,6,8,6,5,4,5,6,6,6,5,4,3,3,2,2,2,1], A 0 0 13296 [8,6,7,8,7,5,3,2,1,1,2,7,14,13,10,2], A 1 2 47728 [5,4,2,2,1,1,1,1,1,2,2,4,7,11,13,11,10,9,7,2]], [A 0 6 26208 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,7,6,5,4,4,3,4,5,5,5,5,4,3,3,2,2,2,2,1], A 0 0 13344 [8,6,7,7,6,5,4,2,1,1,1,2,7,14,13,11,1], A 1 2 47792 [5,4,3,2,1,1,1,1,1,2,2,4,8,12,11,11,10,9,7,1]], [A 0 6 26240 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,6,5,4,3,3,3,2,3,3,4,5,5,4,4,3,3,2,2,2,2,1,1,1], A 0 0 13376 [8,6,6,7,6,5,4,3,1,1,1,2,8,14,13,10,1], A 1 2 47824 [5,4,3,2,1,1,1,1,1,1,2,2,5,9,14,10,10,10,8,6]], [A 0 6 26304 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,5,4,3,2,2,2,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1], A 0 0 13424 [8,6,6,6,6,6,4,3,1,1,1,2,8,14,13,10,1], A 1 2 47888 [6,4,3,2,1,1,1,1,1,1,2,3,6,10,12,10,10,9,8,5]], [A 0 6 26256 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,2,2,2,2,2,1,1,1,1,1,1], A 0 0 13456 [8,6,5,6,6,5,5,3,2,1,1,2,8,14,13,10,1], A 1 2 47936 [6,4,3,2,2,1,1,1,1,2,2,4,8,13,9,9,9,9,8,2]], [A 0 6 26176 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,7,4,3,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,1,1,1], A 0 0 13504 [8,6,5,6,6,5,4,3,2,1,1,1,2,8,13,13,11,1], A 1 2 48016 [6,4,3,2,2,1,1,1,1,1,1,2,3,6,10,10,8,9,9,8,7,1]], [A 0 6 26080 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,4,6,3,3,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,3,3,3,2,2,2,2,2,1,1], A 0 0 13536 [9,6,5,5,6,5,4,3,2,1,1,1,3,12,13,12,8], A 1 2 48064 [6,4,3,2,2,1,1,1,1,1,1,2,3,6,9,9,8,8,9,8,7,4]]]

def a2c2 : List (List GAct) := [[A 0 6 26000 [2,2,2,2,2,2,2,2,2,2,2,5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,3,3,2,2,2,2,2,1], A 0 0 13600 [9,6,5,5,6,5,4,3,2,1,1,1,2,9,13,12,11,1], A 1 2 48144 [6,4,3,2,2,2,1,1,1,1,1,2,4,7,8,8,7,8,8,8,7,5]], [A 0 6 25904 [2,2,2,2,2,2,2,2,2,2,2,5,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,3,3,3,2,2,2,2], A 0 0 13632 [9,7,5,5,5,4,4,3,2,2,1,1,3,12,13,12,8], A 1 2 48208 [6,4,3,3,2,2,1,1,1,1,1,2,4,7,7,7,6,7,8,8,8,7]], [A 0 6 25808 [2,2,2,2,2,2,2,2,2,2,3,6,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,3,3,3,3,2,2,1], A 0 0 13680 [9,7,5,4,5,4,4,3,3,2,1,1,3,12,13,12,8], A 1 2 48304 [5,4,4,3,2,2,1,1,1,1,1,1,2,4,5,5,5,5,5,6,7,7,7,7,5]], [A 0 6 25712 [2,2,2,2,2,2,2,2,3,3,4,7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,4,3,3,3,2,2], A 0 0 13728 [9,7,5,4,4,5,4,3,2,2,1,1,1,3,13,13,12,7], A 1 2 48384 [5,4,4,3,2,2,1,1,1,1,1,1,1,3,4,4,4,4,4,4,4,5,6,7,7,7,6]], [A 0 6 25616 [2,2,2,2,3,3,3,3,3,5,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,5,4,4,4,3,3,3,2,1], A 0 0 13776 [9,7,5,4,4,5,4,3,2,2,1,1,1,3,13,12,12,8], A 1 2 48480 [5,4,4,3,2,2,1,1,1,1,1,1,1,1,3,2,2,2,2,2,2,2,2,2,2,3,3,4,5,6,6,6,6,6]], [A 0 6 25504 [3,3,3,3,3,3,3,4,9,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,4,4,3,3,3,2], A 0 0 13824 [9,7,5,4,3,4,3,3,3,2,2,1,1,1,3,12,12,12,9], A 1 2 48560 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,5,6,6,6,3]], [A 0 6 25392 [3,3,3,3,3,3,3,4,8,3,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,4,4,3,3,3,2], A 0 0 13856 [9,7,5,4,3,4,3,3,3,2,2,1,1,1,4,12,12,12,8], A 1 2 48512 [6,4,4,3,3,2,2,2,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,6,6,6,2]], [A 0 6 25296 [3,3,3,3,3,3,4,4,9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,4,4,3,3,3,1], A 0 0 13904 [9,7,6,4,3,3,4,3,3,2,2,1,1,4,12,12,12,8], A 1 2 48448 [6,5,4,4,3,3,3,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,6,6,7,7,3]], [A 0 6 25184 [3,3,3,3,4,4,4,5,7,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,4,4,4,3,3,1], A 0 0 13968 [9,7,6,4,3,3,3,3,2,2,2,1,1,1,1,3,12,12,11,10], A 1 2 48384 [6,6,5,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,6,7,7,7,3]], [A 0 6 25088 [3,3,3,4,4,4,5,8,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,4,5,5,5,5,4,4,3,3,1], A 0 0 14000 [9,7,6,4,3,2,3,3,2,2,2,2,1,1,1,4,11,11,11,10,1]], [A 0 6 24960 [3,3,4,4,4,4,5,10,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,5,4,4,4,2], A 0 0 14048 [9,7,6,4,3,3,3,3,2,2,2,1,1,1,2,9,11,11,11,5]], [A 0 6 24848 [3,4,4,4,4,5,6,8,1,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,5,4,4,4,2], A 0 0 14112 [9,7,6,4,3,3,2,3,2,2,2,1,1,1,1,1,4,11,11,11,10,1]]]

def a2c3 : List (List GAct) := [[A 0 0 14160 [9,7,6,4,4,3,2,2,2,2,2,1,1,1,1,2,10,11,11,11,4]], [A 0 0 14208 [9,7,6,5,3,3,2,2,3,2,1,1,1,1,1,1,5,10,10,11,10,2]], [A 0 0 14256 [9,7,6,5,3,3,2,2,2,2,1,1,1,1,1,1,1,5,10,10,10,10,3]], [A 0 0 14304 [8,8,6,5,4,3,2,2,2,2,1,1,1,1,1,2,9,9,10,10,9]], [A 0 0 14384 [8,8,6,5,4,3,2,2,1,2,1,1,1,1,1,1,1,6,9,9,10,9,5]], [A 0 0 14416 [7,8,6,5,4,3,2,2,1,1,1,2,1,1,1,1,1,2,8,9,9,10,8,3]], [A 0 0 14480 [7,7,6,5,4,3,3,2,2,1,1,1,2,1,1,1,1,7,8,9,9,9,6]], [A 0 0 14528 [7,7,6,5,4,3,3,2,2,1,1,1,1,2,1,1,3,7,8,9,9,8,5]], [A 0 0 14608 [6,7,6,5,4,3,3,2,2,1,1,1,1,1,1,2,1,1,5,7,8,9,8,7,4]], [A 0 0 14640 [6,6,7,5,4,4,3,2,2,2,1,1,1,1,2,4,5,7,8,8,7,6,4]], [A 0 0 14720 [5,6,6,6,4,4,3,2,2,2,1,1,1,1,1,1,1,3,3,4,6,7,7,7,6,5,1]], [A 0 0 14784 [5,5,6,6,5,4,3,2,2,2,1,1,1,1,1,1,1,2,2,2,3,4,6,6,6,6,5,5,2]]]

def a2c4 : List (List GAct) := [[A 0 0 14848 [5,5,6,6,4,4,3,2,2,2,2,1,1,1,1,1,1,2,1,1,1,2,3,4,5,6,6,5,5,5,3]], [A 0 0 14784 [5,6,6,6,5,4,3,3,2,2,2,2,1,2,1,1,1,2,3,4,5,6,6,6,5,5,2]], [A 0 0 14736 [6,6,7,6,5,4,4,3,3,2,3,2,1,2,2,3,5,6,6,6,6,6,2]], [A 0 0 14704 [6,7,7,6,5,4,4,4,3,2,1,1,2,1,2,3,4,5,6,6,6,6,5]], [A 0 0 14688 [6,7,7,6,6,5,4,4,3,1,1,1,2,1,2,3,4,5,6,6,6,6,4]], [A 0 0 14672 [7,8,7,6,6,5,4,4,1,1,1,1,1,2,1,2,3,4,5,6,6,6,6,3]], [A 0 0 14640 [7,8,8,7,6,5,5,2,1,1,1,1,1,2,2,3,4,5,6,6,6,6,3]], [A 0 0 14640 [7,8,8,7,6,6,5,1,1,1,1,1,1,1,2,2,3,4,5,5,6,6,7,2]], [A 0 0 14624 [8,8,8,7,6,6,4,1,1,1,1,1,1,1,2,2,2,3,4,5,6,6,7,5]], [A 0 0 14608 [8,8,8,7,7,6,3,1,1,1,1,1,1,1,1,3,2,3,3,4,5,6,7,7,1]], [A 0 0 14608 [8,8,8,7,7,7,2,1,1,1,1,1,1,1,1,2,2,2,2,3,4,4,5,6,7,4]], [A 0 0 14608 [8,8,8,8,7,7,2,1,1,1,1,2,2,2,2,2,2,3,3,4,5,6,7,4]]]

def a2c5 : List (List GAct) := [[A 0 0 14496 [8,9,9,8,8,5,1,1,1,1,1,2,2,2,3,2,2,3,3,4,5,6,7,3]], [A 0 6 23840 [9,12,18,7,2,1,1,1,2,2,2,2,3,2,3,4,5,6,6,7,1], A 0 0 14208 [10,10,10,10,7,1,1,1,1,1,2,2,2,3,2,2,3,4,5,6,8,5]], [A 0 0 13968 [11,12,12,11,2,1,1,1,2,2,2,2,3,3,3,4,5,7,9,3], A 1 2 47296 [14,20,12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,6,9,8]], [A 0 6 23952 [9,13,19,5,2,1,1,2,2,2,2,2,3,2,2,3,4,5,6,7,4], A 0 0 13760 [11,13,13,9,2,1,1,1,2,2,2,2,3,3,3,4,5,7,9,3], A 1 2 47280 [13,19,13,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,7,10,3]], [A 0 6 24048 [9,13,18,6,2,1,1,1,2,2,3,2,2,2,2,2,3,4,5,6,7,3], A 0 0 13648 [12,13,14,8,1,1,1,1,2,2,3,3,4,3,4,5,7,9,3], A 1 2 47296 [13,18,14,3,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,3,5,7,10,2]], [A 0 6 24096 [9,13,18,6,2,1,1,2,2,3,3,2,3,2,2,2,3,4,5,6,7], A 0 0 13456 [13,14,15,5,1,1,1,1,2,2,3,3,4,3,4,5,7,10,2], A 1 2 47280 [13,18,14,3,1,1,1,2,2,2,1,1,1,1,1,1,1,2,1,2,3,5,7,10,2]], [A 0 6 24160 [9,14,17,6,2,1,1,2,2,3,3,3,2,2,2,2,3,4,5,6,7], A 0 0 13328 [13,15,16,3,1,1,1,1,2,2,3,3,4,4,4,6,8,9], A 1 2 47296 [13,17,14,4,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,7,10]], [A 0 6 24224 [9,14,17,5,2,1,1,1,2,3,3,3,2,2,2,2,1,2,3,4,5,6,6], A 0 0 13184 [14,16,14,3,1,1,1,1,2,3,3,4,4,4,5,7,10,3], A 1 2 47280 [12,16,15,4,2,1,2,2,2,2,2,2,1,1,1,1,1,1,2,2,3,5,7,9]], [A 0 6 24320 [9,14,16,6,1,2,1,1,2,3,3,3,3,2,2,2,1,2,2,3,4,5,6,3], A 0 0 13152 [14,16,14,3,1,1,1,1,2,3,3,4,4,4,4,6,9,6], A 1 2 47296 [12,16,15,4,2,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,3,5,7,8]], [A 0 6 24368 [9,14,16,6,1,2,1,1,2,3,3,3,3,2,1,2,1,1,1,1,2,3,4,5,6,3], A 0 0 13024 [14,17,13,3,1,1,1,2,2,3,4,4,5,5,6,9,6], A 1 2 47280 [12,16,15,5,1,2,2,2,2,2,2,2,2,1,1,1,2,1,2,3,5,7,8]], [A 0 6 24432 [9,14,16,6,1,2,1,1,2,3,4,4,3,2,1,1,1,1,1,1,2,2,3,4,5,6], A 0 0 12928 [15,18,12,2,1,1,1,2,3,4,4,4,5,5,7,10,2], A 1 2 47296 [11,15,16,5,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,3,5,7,6]], [A 0 6 24496 [9,15,15,6,1,2,1,2,3,4,4,4,2,1,1,1,1,1,1,1,1,2,3,4,5,6], A 0 0 12896 [14,18,12,3,1,1,1,2,3,4,4,5,5,6,8,9], A 1 2 47296 [11,15,16,5,2,2,2,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,7,5]]]

def a2c6 : List (List GAct) := [[A 0 6 24528 [9,15,15,6,2,2,2,3,4,5,4,2,1,1,1,1,1,1,1,2,2,3,4,6,3], A 0 0 12832 [15,18,11,3,1,1,1,2,3,4,5,5,6,6,9,6], A 1 2 47296 [11,15,16,5,2,2,3,3,3,3,2,2,2,1,1,1,1,1,1,2,3,5,7,4]], [A 0 6 24560 [9,15,15,6,2,2,3,5,5,5,3,1,2,1,1,1,1,2,2,3,4,6,2], A 1 2 47296 [11,14,16,6,3,3,3,3,3,3,2,2,1,1,1,1,1,1,1,2,3,5,7,3]], [A 0 6 24624 [9,15,15,6,2,2,3,5,6,5,3,1,1,1,1,1,1,1,1,2,3,4,6,2], A 1 2 47312 [10,14,16,7,3,3,3,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,7,2]], [A 0 6 24656 [9,15,15,6,2,3,4,6,6,4,2,1,1,1,1,1,1,1,1,2,3,4,6,1], A 1 2 47296 [10,14,16,7,3,3,3,4,4,3,2,2,1,1,1,1,1,2,2,3,5,7,1]], [A 0 6 24704 [9,16,14,6,3,3,6,7,6,3,1,1,1,1,1,1,1,2,2,3,5,4], A 1 2 47328 [10,13,16,7,4,3,4,4,4,3,2,2,1,1,1,1,1,1,1,2,3,5,7]], [A 0 6 24736 [9,16,14,6,3,4,7,8,5,2,1,1,1,1,1,1,1,2,3,4,6], A 1 2 47312 [10,13,16,8,3,3,4,4,4,4,3,2,1,1,1,1,1,1,2,3,5,6]], [A 0 6 24784 [9,16,14,6,3,4,7,8,5,3,1,1,1,1,1,1,1,1,2,3,5,3], A 1 2 47328 [9,13,16,8,4,3,4,4,4,4,3,2,1,1,1,1,1,1,1,2,3,5,5]], [A 0 6 24816 [9,16,14,7,5,7,9,6,3,1,1,1,1,1,1,1,2,2,4,5], A 1 2 47328 [9,12,16,9,4,4,5,5,4,4,2,2,1,1,1,1,1,1,2,3,5,4], A 2 7 34560 [24,5,2,1,1,1,1,1,1,2,2,3,4]], [A 0 6 24848 [9,16,14,7,6,9,9,5,2,1,1,1,1,1,1,1,2,3,4,3], A 1 2 47344 [8,12,17,9,4,4,5,5,5,4,2,2,1,1,1,1,1,1,2,3,5,3], A 2 7 34608 [25,5,2,1,1,1,1,1,2,2,3,4]], [A 0 6 24880 [8,15,15,8,7,10,8,4,3,1,1,1,1,1,1,1,2,3,5,1], A 1 2 47344 [8,11,17,9,5,4,5,6,5,4,3,1,1,1,1,1,1,1,2,3,5,2], A 2 7 34640 [25,5,3,1,1,1,1,1,2,2,3,3]], [A 0 6 24928 [8,15,15,8,7,10,8,5,3,1,1,1,1,1,1,1,2,3,5], A 1 2 47360 [8,11,16,10,5,5,6,6,5,4,2,1,1,1,1,1,1,1,2,3,5,1], A 2 7 34672 [25,5,3,2,1,1,1,1,2,2,3,2]], [A 0 6 24960 [8,15,15,8,8,11,8,4,2,2,1,1,1,1,1,1,2,3,4], A 1 2 47376 [7,10,16,11,6,5,6,6,5,4,3,1,1,1,1,1,1,1,2,3,5], A 2 7 34720 [26,5,3,2,1,1,1,1,2,2,3,1]]]

def a2c7 : List (List GAct) := [[A 0 6 25008 [7,14,15,9,6,10,10,6,3,2,1,1,1,1,1,1,2,3,3], A 1 2 47392 [7,10,15,11,6,5,6,7,6,4,2,2,1,1,1,1,1,1,2,3,4], A 2 7 34752 [26,6,3,2,1,1,1,1,2,3,2]], [A 0 6 25024 [7,13,15,10,7,12,9,5,3,2,1,1,1,1,1,2,3,3], A 1 2 47408 [6,9,14,12,7,5,6,7,6,5,3,2,1,1,1,1,1,1,2,3,3], A 2 7 34800 [26,6,3,2,1,1,1,1,1,2,3,1]], [A 0 6 25088 [7,13,15,10,7,12,9,5,3,2,1,1,1,1,1,1,2,3,2], A 1 2 47424 [6,8,13,13,7,5,6,7,7,5,3,2,1,1,1,1,1,1,1,2,3,2], A 2 7 34816 [27,6,3,2,1,1,1,1,1,2,3]], [A 0 6 25104 [6,12,15,11,8,13,9,5,3,2,1,1,1,1,1,1,2,3,1], A 1 2 47440 [5,7,11,14,9,6,7,8,7,4,3,2,1,1,1,1,1,1,1,2,3,1], A 2 7 34848 [27,7,3,2,1,1,1,1,1,2,2]], [A 0 6 25168 [6,11,15,11,9,13,9,6,3,2,1,1,1,1,1,1,2,3], A 1 2 47472 [5,7,10,14,9,7,7,8,7,5,3,2,1,1,1,1,1,1,1,2,3], A 2 7 34864 [27,7,3,2,1,1,1,1,1,2,2]], [A 0 6 25216 [5,10,14,12,9,13,10,6,4,2,1,1,1,1,1,1,1,2,2], A 1 2 47472 [4,6,9,14,11,8,8,9,6,5,3,2,1,1,1,1,1,1,1,2,2], A 2 7 34896 [27,7,3,2,1,1,1,1,1,1,2,1]], [A 0 6 25264 [4,8,13,13,9,11,12,8,4,3,1,1,1,1,1,1,1,1,2,1], A 1 2 47504 [3,5,7,11,13,8,7,9,8,6,4,3,2,1,1,1,1,1,1,1,2,1], A 2 7 34896 [27,8,3,2,1,1,1,1,1,1,1,1]], [A 0 6 25296 [4,7,13,13,10,12,12,7,5,3,1,1,1,1,1,1,1,1,2], A 1 2 47520 [3,4,6,9,13,10,8,9,9,6,4,3,2,1,1,1,1,1,1,1,1,2], A 2 7 34912 [28,8,3,2,1,1,1,1,1,1,1]], [A 0 6 25344 [3,6,12,13,11,10,13,9,5,3,2,2,1,1,1,1,1,1,1], A 1 2 47536 [2,3,5,7,12,12,9,9,10,7,5,3,3,2,1,1,1,1,1,1,1]], [A 0 6 25376 [2,4,8,12,13,11,13,11,7,4,2,2,1,1,1,1,1,1,1], A 1 2 47552 [2,3,4,6,10,13,9,9,11,8,6,4,2,2,1,1,1,1,1,1,1]], [A 0 6 25408 [2,3,6,11,13,10,11,12,9,6,3,2,2,1,1,1,1,1,1], A 1 2 47600 [1,1,2,3,4,6,10,12,9,9,10,8,6,4,3,2,1,1,1,1,1,1]], [A 0 6 25440 [2,3,5,10,13,11,12,13,9,6,3,2,2,1,1,1,1,1], A 1 2 47616 [1,1,1,2,2,3,5,8,13,10,10,11,8,6,4,3,2,1,1,1,1,1,1]]]

def a2 : List (List GAct) := a2c0 ++ a2c1 ++ a2c2 ++ a2c3 ++ a2c4 ++ a2c5 ++ a2c6 ++ a2c7

def r5v1c0 : List Row := [R b0 12825 19879 47616 59489 32575 39610 25472 37304, R b1 12825 19879 47584 59499 32575 39620 25504 37304, R b2 12825 19879 47568 59499 32575 39620 25568 37304, R b3 12825 19879 47536 59509 32575 39630 25568 37304, R b4 12825 19879 47520 59514 32575 39635 25632 37304, R b5 12832 19879 47520 59529 32575 39650 25664 37304, R b6 12825 19879 47504 59544 32575 39665 25712 37304, R b7 12912 19879 47504 59559 32575 39680 25728 37304, R b8 12960 19879 47504 59574 32575 39695 25776 37304, R b9 12976 19879 47504 59599 32575 39720 25808 37304, R b10 13024 19879 47536 59624 32575 39745 25840 37304, R b11 13056 19879 47536 59649 32575 39770 25872 37304]

def r5v1c1 : List Row := [R b12 13120 19879 47584 59669 32575 39790 25920 37304, R b13 13136 19879 47584 59704 32575 39825 25936 37304, R b14 13168 19879 47616 59734 32575 39855 26000 37304, R b15 13216 19879 47648 59764 32575 39885 26032 37304, R b16 13264 19879 47696 59794 32575 39915 26112 37304, R b17 13296 19879 47728 59834 32575 39955 26144 37304, R b18 13344 19879 47792 59869 32575 39990 26208 37304, R b19 13376 19879 47824 59909 32575 40030 26240 37304, R b20 13424 19879 47888 59944 32575 40065 26304 37304, R b21 13456 19879 47936 59989 32575 40110 26256 37304, R b22 13504 19879 48016 60029 32575 40150 26176 37304, R b23 13536 19879 48064 60074 32575 40195 26080 37304]

def r5v1c2 : List Row := [R b24 13600 19879 48144 60114 32575 40235 26000 37304, R b25 13632 19879 48208 60164 32575 40285 25904 37304, R b26 13680 19879 48304 60214 32575 40335 25808 37304, R b27 13728 19879 48384 60264 32575 40385 25712 37304, R b28 13776 19879 48480 60309 32575 40430 25616 37304, R b29 13824 19879 48560 60364 32575 40485 25504 37304, R b30 13856 19879 48512 60419 32575 40540 25392 37304, R b31 13904 19879 48448 60474 32575 40595 25296 37304, R b32 13968 19879 48384 60524 32575 40645 25184 37304, R b33 14000 19879 45400 60579 32575 40700 25088 37304, R b34 14048 19879 45400 60639 32575 40760 24960 37304, R b35 14112 19879 45400 60699 32575 40820 24848 37304]

def r5v1c3 : List Row := [R b36 14160 19879 45400 60754 32575 40875 21950 37304, R b37 14208 19879 45400 60819 32575 40940 21885 37304, R b38 14256 19879 45400 60884 32575 41005 21820 37304, R b39 14304 19879 45400 60944 32575 41065 21760 37304, R b40 14384 19879 45400 61004 32575 41125 21700 37304, R b41 14416 19879 45400 61074 32575 41195 21630 37304, R b42 14480 19879 45400 61139 32575 41260 21565 37304, R b43 14528 19879 45400 61209 32575 41330 21495 37304, R b44 14608 19879 45400 61274 32575 41395 21430 37304, R b45 14640 19879 45400 61349 32575 41470 21355 37304, R b46 14720 19879 45400 61419 32575 41540 21285 37304, R b47 14784 19879 45400 61489 32575 41610 21215 37304]

def r5v1c4 : List Row := [R b48 14848 19879 45400 61489 32575 41610 21215 37304, R b49 14784 19879 45400 61424 32575 41545 21280 37304, R b50 14736 19879 45400 61349 32575 41470 21355 37304, R b51 14704 19879 45400 61279 32575 41400 21425 37304, R b52 14688 19879 45400 61209 32575 41330 21495 37304, R b53 14672 19879 45400 61144 32575 41265 21560 37304, R b54 14640 19879 45400 61079 32575 41200 21625 37304, R b55 14640 19879 45400 61009 32575 41130 21695 37304, R b56 14624 19879 45400 60944 32575 41065 21760 37304, R b57 14608 19879 45400 60884 32575 41005 21820 37304, R b58 14608 19879 45400 60824 32575 40945 21880 37304, R b59 14608 19879 45400 60759 32575 40880 21945 37304]

def r5v1c5 : List Row := [R b60 14496 19879 45400 60699 32575 40820 22005 37304, R b61 14208 19879 45400 60644 32575 40765 23840 37304, R b62 13968 19879 47296 60584 32575 40705 22120 37304, R b63 13760 19879 47280 60529 32575 40650 23952 37304, R b64 13648 19879 47296 60469 32575 40590 24048 37304, R b65 13456 19879 47280 60419 32575 40540 24096 37304, R b66 13328 19879 47296 60364 32575 40485 24160 37304, R b67 13184 19879 47280 60314 32575 40435 24224 37304, R b68 13152 19879 47296 60259 32575 40380 24320 37304, R b69 13024 19879 47280 60214 32575 40335 24368 37304, R b70 12928 19879 47296 60169 32575 40290 24432 37304, R b71 12896 19879 47296 60119 32575 40240 24496 37304]

def r5v1c6 : List Row := [R b72 12832 19879 47296 60074 32575 40195 24528 37304, R b73 12825 19879 47296 60034 32575 40155 24560 37304, R b74 12825 19879 47312 59989 32575 40110 24624 37304, R b75 12825 19879 47296 59949 32575 40070 24656 37304, R b76 12825 19879 47328 59904 32575 40025 24704 37304, R b77 12825 19879 47312 59869 32575 39990 24736 37304, R b78 12825 19879 47328 59834 32575 39955 24784 37304, R b79 12825 19879 47328 59799 32575 39920 24816 34560, R b80 12825 19879 47344 59764 32575 39885 24848 34608, R b81 12825 19879 47344 59734 32575 39855 24880 34640, R b82 12825 19879 47360 59704 32575 39825 24928 34672, R b83 12825 19879 47376 59674 32575 39795 24960 34720]

def r5v1c7 : List Row := [R b84 12825 19879 47392 59644 32575 39765 25008 34752, R b85 12825 19879 47408 59624 32575 39745 25024 34800, R b86 12825 19879 47424 59599 32575 39720 25088 34816, R b87 12825 19879 47440 59579 32575 39700 25104 34848, R b88 12825 19879 47472 59559 32575 39680 25168 34864, R b89 12825 19879 47472 59544 32575 39665 25216 34896, R b90 12825 19879 47504 59529 32575 39650 25264 34896, R b91 12825 19879 47520 59519 32575 39640 25296 34912, R b92 12825 19879 47536 59504 32575 39625 25344 37304, R b93 12825 19879 47552 59499 32575 39620 25376 37304, R b94 12825 19879 47600 59499 32575 39620 25408 37304, R b95 12825 19879 47616 59494 32575 39615 25440 37304]

def r5v1 : List Row := r5v1c0 ++ r5v1c1 ++ r5v1c2 ++ r5v1c3 ++ r5v1c4 ++ r5v1c5 ++ r5v1c6 ++ r5v1c7

theorem st2 : stepRows [bankOf r2v1, bankOf r11v0, bankOf r15v0] r5v0 a2 = r5v1 := by decide +kernel

def a3c0 : List (List GAct) := [[A 0 7 74544 [1,1,1,1,1,2,3,4,6,8,10,10,10,13,11,7,3,2,1,1]], [A 0 7 74592 [1,1,1,1,1,1,2,3,4,6,8,11,9,10,13,11,7,3,2,1]], [A 0 7 74608 [1,1,1,1,1,1,1,2,3,4,6,8,10,9,9,13,12,7,4,2]], [A 0 7 74672 [2,1,1,1,1,1,2,2,3,5,7,10,9,9,12,13,10,5,2]], [A 0 7 74704 [2,1,1,1,1,1,1,2,3,4,6,8,10,8,9,13,13,8,4]], [A 0 7 74736 [2,1,1,1,1,1,1,1,1,2,3,4,6,9,8,7,9,13,13,8,4]], [A 0 7 74784 [2,2,1,1,1,1,1,1,1,2,3,5,7,9,7,7,10,14,13,6,2]], [A 0 7 74832 [3,2,1,1,1,1,1,1,2,3,4,6,8,8,6,8,13,14,9,4]], [A 0 7 74880 [3,2,1,1,1,1,1,1,1,2,3,4,6,8,7,6,8,13,15,9,3]], [A 0 7 74944 [4,2,1,1,1,1,1,1,1,2,3,5,7,7,7,6,9,15,14,7,1]], [A 0 7 74992 [4,2,2,1,1,1,1,1,1,2,3,5,7,7,6,6,9,15,14,7,1]], [A 0 7 75056 [4,3,2,1,1,1,1,1,1,2,3,5,6,7,6,5,8,14,16,8,1]]]

def a3c1 : List (List GAct) := [[A 0 7 75088 [5,3,2,1,1,1,1,1,2,3,5,6,6,6,4,7,13,17,10,2]], [A 0 7 75152 [5,3,2,1,1,1,1,1,1,1,2,3,4,5,6,5,4,5,10,17,12,6]], [A 0 7 75216 [5,4,2,1,1,1,1,1,1,1,2,3,4,5,6,5,4,6,12,18,10,3]], [A 0 7 75264 [6,3,2,2,1,1,1,1,1,1,2,3,4,5,5,5,4,6,13,18,10,2]], [A 0 7 75296 [6,4,2,2,1,1,1,1,1,1,2,3,4,5,5,4,3,5,10,18,12,5]], [A 0 7 75376 [6,4,3,2,1,1,1,1,1,1,2,3,4,4,4,4,4,4,9,17,14,6]], [A 0 7 75424 [6,4,3,2,1,1,1,1,1,1,1,2,3,3,4,4,4,3,3,6,14,17,10,1]], [A 0 7 75488 [6,5,3,2,1,1,1,1,1,1,1,2,2,3,4,4,4,3,2,5,12,19,11,2]], [A 0 7 75520 [7,5,3,2,1,1,1,1,1,1,1,2,2,3,3,4,3,3,3,4,11,20,11,3]], [A 0 7 75600 [7,5,3,2,2,1,1,1,1,1,1,2,2,3,3,3,3,3,2,3,7,17,15,8]], [A 0 7 75632 [7,5,4,2,2,1,1,1,1,1,1,1,2,2,3,3,3,3,2,2,4,11,20,12,2]], [A 0 7 75712 [7,5,4,3,2,1,1,2,1,1,2,2,3,3,3,3,2,2,4,12,19,12,2]]]

def a3c2 : List (List GAct) := [[A 0 4 12896 [11,7,5,5,5,4,4,3,2,1,1,2,9,18,15,4], A 0 7 75744 [7,6,4,3,2,1,1,1,1,1,1,1,2,2,3,3,3,2,2,2,5,15,17,10,1]], [A 0 4 12928 [11,7,5,5,5,4,4,3,2,1,1,3,12,18,14,1], A 0 7 75808 [7,6,4,3,2,1,1,1,1,1,1,1,1,2,2,2,2,3,2,2,2,3,10,20,12,4]], [A 0 4 13008 [11,7,5,5,5,4,3,3,2,1,1,1,3,12,17,15,1], A 0 7 75856 [7,6,4,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,3,10,20,12,4]], [A 0 4 13088 [11,8,5,5,5,4,3,2,2,1,1,1,3,13,17,14,1], A 0 7 75936 [8,6,4,3,2,2,1,1,2,1,1,1,2,2,2,2,2,2,2,1,3,11,19,12,4]], [A 0 4 13216 [11,8,5,4,4,4,3,3,2,2,1,1,3,13,16,14,2], A 0 7 75968 [8,6,5,3,2,2,1,1,2,1,1,1,2,2,2,2,2,2,1,1,3,11,19,12,4]], [A 0 4 13312 [10,8,5,4,4,4,3,3,2,2,1,1,1,3,14,15,14,2], A 0 7 76032 [8,6,5,3,3,2,1,1,2,1,1,1,1,2,2,2,2,2,1,1,3,11,19,12,4]], [A 0 4 13440 [10,8,5,4,4,4,3,3,2,2,1,1,1,3,14,15,13,3], A 0 7 76080 [8,6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,2,8,20,13,6]], [A 0 4 13568 [10,8,5,4,3,4,3,3,2,2,1,1,1,1,3,14,14,13,4], A 0 7 76128 [8,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,20,12,7]], [A 0 4 13760 [10,7,6,4,3,3,4,2,2,2,2,1,1,1,3,13,13,12,7], A 0 7 76176 [8,7,5,4,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,19,13,7]], [A 0 4 13936 [9,8,6,4,3,3,3,2,2,2,2,1,1,1,1,4,12,12,12,8], A 0 7 76224 [8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,18,12,8]], [A 0 4 14160 [9,7,6,4,3,2,2,3,2,2,2,2,1,1,1,1,4,10,10,11,10,3], A 0 7 76272 [8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,18,14,10,2]], [A 0 4 14416 [8,7,6,4,3,3,2,2,2,1,2,2,2,1,1,1,1,4,8,9,9,9,9]]]

def a3c3 : List (List GAct) := [[A 0 4 14496 [8,7,6,4,3,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,3,8,8,8,9,9,4]], [A 0 4 14512 [7,7,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,7,8,9,9,7]], [A 0 4 14528 [7,7,6,5,4,3,2,1,1,1,1,2,1,1,1,1,1,1,1,1,5,7,7,8,9,9,3]], [A 0 4 14544 [7,7,6,5,4,3,2,2,1,1,1,2,1,1,1,1,1,1,2,6,7,7,8,9,8,2]], [A 0 4 14576 [7,7,6,5,4,3,2,2,2,1,1,2,1,1,1,1,1,2,6,6,7,8,8,8,4]], [A 0 4 14576 [7,7,6,5,4,3,3,2,1,1,1,1,2,1,1,1,1,3,5,6,6,7,8,8,6]], [A 0 4 14608 [6,6,6,5,5,4,3,2,2,1,1,1,2,1,1,1,3,5,5,6,7,8,8,7]], [A 0 4 14640 [6,6,6,5,5,4,3,2,2,2,1,1,2,1,1,3,4,4,5,6,7,8,7,5]], [A 0 2 47632 [7,7,6,6,5,5,4,5,2,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,5,6,7,1], A 0 4 14688 [6,6,6,5,4,4,3,3,2,2,1,1,1,2,1,2,3,4,5,6,7,8,7,6,1]], [A 0 2 47568 [7,7,7,6,5,5,4,6,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,5], A 0 4 14704 [6,6,6,5,4,4,3,3,2,2,1,1,1,1,2,3,3,3,4,5,6,7,7,6,5]], [A 0 2 47488 [8,8,7,6,6,5,5,3,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,7], A 0 4 14752 [5,5,5,5,5,4,4,3,2,2,2,1,1,1,1,3,2,2,2,3,3,4,5,6,7,6,5,2]], [A 0 2 47424 [8,8,7,7,6,6,7,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,7], A 0 4 14832 [5,5,5,5,4,4,3,3,3,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,2,3,4,4,5,6,5,5,3]]]

def a3c4 : List (List GAct) := [[A 0 4 14800 [5,5,5,5,5,4,4,3,3,2,2,2,1,1,2,1,1,1,1,1,1,1,2,2,2,3,4,4,5,6,5,5,2]], [A 0 4 14736 [5,6,6,6,5,5,4,4,3,2,3,1,1,1,1,1,1,1,2,2,2,3,4,5,6,6,5,5]], [A 0 4 14656 [6,7,7,6,6,5,5,4,3,2,1,1,1,1,2,2,2,3,4,5,6,6,6,5]], [A 0 4 14592 [7,7,7,7,7,6,5,3,1,2,1,1,1,1,2,2,3,3,4,5,6,7,6,2], A 0 7 76336 [4,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,1,1,1,14,8,6,5,5,5,3]], [A 0 4 14544 [7,8,8,8,7,6,4,1,1,1,2,1,1,1,1,2,2,3,4,5,6,7,7,3]], [A 0 4 14480 [8,9,9,8,7,6,2,1,1,1,2,1,1,1,2,2,3,4,5,6,7,7,3]], [A 0 4 14432 [8,9,9,9,8,5,1,1,1,1,1,2,1,1,1,2,2,3,4,5,6,7,7,2], A 0 7 75936 [4,4,5,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,9,8,6,5,5,4,4,3]], [A 0 4 14384 [9,10,10,9,9,1,1,1,1,1,1,1,2,1,1,1,2,2,3,4,5,6,8,7], A 0 7 75792 [4,4,5,4,4,4,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,8,8,6,5,5,4,4,3]], [A 0 4 14320 [9,10,10,9,9,2,1,1,1,1,1,2,2,1,2,2,3,4,5,6,8,7]], [A 0 4 14272 [9,10,10,10,8,1,1,1,1,1,1,1,1,2,2,2,2,3,4,5,6,8,7], A 0 7 75536 [4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,12,6,5,5,4,4,4,1]], [A 0 4 14208 [10,11,10,10,6,1,1,1,1,1,1,1,1,2,2,2,2,3,4,5,6,8,7], A 0 7 75424 [4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,10,6,5,4,4,4,4,2]], [A 0 4 14160 [10,11,11,10,5,2,1,1,1,2,2,2,2,2,2,3,4,5,7,8,5], A 0 7 75296 [4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,11,6,5,4,4,4,4,1]]]

def a3c5 : List (List GAct) := [[A 0 4 14112 [10,11,11,11,5,1,1,1,1,2,2,2,3,2,2,3,4,5,7,9,3], A 0 7 75168 [4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,9,5,5,4,4,4,4,1]], [A 0 4 14064 [10,11,11,11,4,1,1,1,1,1,2,2,2,3,2,2,3,4,5,7,8,4], A 0 7 75072 [3,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,10,5,5,4,4,4,3,3]], [A 0 4 14016 [10,11,11,11,4,1,1,1,1,2,2,2,2,3,3,3,4,5,7,8,4], A 0 7 74944 [3,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,10,5,4,4,4,3,3,3,1]], [A 0 4 13968 [10,11,11,11,4,1,1,1,1,2,2,2,2,3,3,2,3,4,6,7,9], A 0 7 74832 [3,3,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,4,4,4,3,3,3,3,2]], [A 0 4 13936 [10,12,12,12,2,1,1,1,2,2,3,3,4,3,3,4,6,8,7], A 0 7 74720 [3,3,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,4,4,4,3,3,3,3,3]], [A 0 4 13872 [11,12,12,11,2,1,1,1,2,2,3,3,4,3,3,4,6,8,7], A 0 7 74624 [3,3,3,4,4,4,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,8,4,4,3,3,3,3,3,3]], [A 0 4 13824 [11,12,12,11,2,1,1,1,2,2,3,3,4,4,3,5,6,8,5], A 0 7 74512 [3,3,3,3,3,4,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,9,4,3,3,3,3,3,3,3]], [A 0 4 13776 [11,12,12,10,2,1,1,1,1,2,3,3,4,4,4,4,5,7,9], A 0 7 74400 [3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,8,3,3,3,3,3,2,2,2,2,2]], [A 0 4 13744 [11,12,13,10,2,1,1,2,2,3,4,4,4,4,4,6,8,5], A 0 7 74304 [2,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,8,3,3,3,2,2,2,2,2,2,2,1]], [A 0 4 13680 [11,12,13,10,2,1,1,2,3,3,4,4,5,4,5,7,9], A 0 7 74208 [2,2,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,6,3,3,2,2,2,2,2,2,2,2,2]], [A 0 4 13632 [11,12,13,10,2,1,1,2,3,4,4,4,5,4,5,7,8], A 0 7 74112 [2,2,2,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,2,2,2,2,2,2,2,2,2,2,2,1]], [A 0 4 13600 [11,12,13,9,2,1,1,1,2,3,4,5,6,5,5,7,8,1], A 0 7 74016 [2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,2,2,2,2,2,2,2,2,2,2,2]]]

def a3c6 : List (List GAct) := [[A 0 4 13552 [11,12,13,9,2,1,1,1,2,3,4,5,6,5,5,6,8,2], A 0 7 73936 [2,2,2,2,2,2,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1]], [A 0 4 13504 [11,12,13,9,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 0 7 73856 [1,1,2,2,2,2,2,2,2,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13472 [10,12,13,10,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 0 7 73760 [1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13424 [10,12,13,10,2,1,1,1,2,3,5,6,7,6,6,7,4], A 0 7 73712 [1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,3,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13392 [10,12,14,9,2,1,1,1,2,3,5,6,7,6,6,7,4], A 0 7 73728 [1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2,2,2,3,3,4,5,6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13344 [10,12,14,9,2,1,1,1,2,3,5,6,7,7,6,7,3], A 0 7 73808 [2,2,2,2,3,3,3,3,3,4,4,4,3,3,3,3,5,5,6,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13296 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,7,5], A 0 7 73840 [2,2,2,3,3,3,4,4,4,4,4,4,4,4,6,6,7,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 13264 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,6,6], A 0 7 73920 [2,2,3,3,4,4,4,5,5,5,5,5,7,8,9,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 4 13232 [10,12,14,9,2,1,1,1,2,4,6,8,8,7,7,4], A 0 7 73968 [2,3,3,4,4,5,5,5,6,6,7,8,10,7,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 4 13184 [10,12,14,9,2,1,1,2,3,5,7,8,8,7,7], A 0 7 74016 [2,3,3,4,5,5,6,6,6,6,10,10,8,5,3,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 4 13136 [10,12,14,9,2,1,1,2,3,5,8,9,8,7,5], A 0 7 74032 [2,3,3,4,5,5,6,6,7,7,10,11,7,5,2,1,1,1,1,1,1,1,1,1,2,2]], [A 0 4 13104 [9,12,14,9,3,1,1,2,3,6,8,9,8,8,3], A 0 7 74080 [2,3,3,4,5,6,7,7,8,12,11,8,5,2,1,1,1,1,1,1,1,1,1,2,2]]]

def a3c7 : List (List GAct) := [[A 0 4 13072 [9,12,14,9,3,1,1,2,4,6,9,9,8,8,1], A 0 7 74112 [2,3,4,5,6,7,7,8,12,12,9,5,3,2,1,1,1,1,1,1,1,2,2]], [A 0 4 13024 [9,12,14,9,3,1,1,2,4,7,9,10,9,6], A 0 7 74160 [2,3,4,5,6,7,8,9,14,11,8,4,3,2,1,1,1,1,1,1,2,2]], [A 0 4 12992 [9,12,14,9,3,1,1,2,4,7,10,10,9,5], A 0 7 74176 [2,3,4,5,6,7,8,9,14,11,8,5,3,2,1,1,1,1,1,1,1,2]], [A 0 4 12944 [9,12,14,9,3,1,1,2,4,7,10,10,9,5], A 0 7 74224 [2,3,4,5,6,7,8,10,13,11,9,5,3,2,1,1,1,1,1,1,2]], [A 0 4 12928 [8,11,13,10,4,1,1,1,2,4,7,10,10,9,5], A 0 7 74256 [2,3,4,5,6,8,9,10,12,12,8,5,3,2,1,1,1,1,1,1,1]], [A 0 4 12880 [8,11,13,10,4,1,1,1,2,4,8,11,10,10,2], A 0 7 74304 [2,3,4,5,6,8,9,11,12,12,8,5,3,2,1,1,1,1,1,1]], [A 0 4 12848 [8,11,13,10,4,1,1,1,2,4,8,11,11,10,1], A 0 7 74320 [2,2,3,4,5,7,8,10,14,12,10,6,4,2,2,1,1,1,1,1]], [A 0 7 74384 [1,2,3,4,5,7,9,10,14,12,11,7,4,2,1,1,1,1,1]], [A 0 7 74416 [1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1,1]], [A 0 7 74448 [1,1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1]], [A 0 7 74480 [1,1,1,2,2,3,4,6,8,10,11,10,12,10,7,3,2,1,1,1]], [A 0 7 74528 [1,1,1,1,2,3,4,5,7,9,11,11,12,12,8,4,2,1,1]]]

def a3 : List (List GAct) := a3c0 ++ a3c1 ++ a3c2 ++ a3c3 ++ a3c4 ++ a3c5 ++ a3c6 ++ a3c7

def r6v1c0 : List Row := [R b0 32575 39610 45400 59489 12825 19879 62696 74544, R b1 32575 39620 45400 59499 12825 19879 62696 74592, R b2 32575 39620 45400 59499 12825 19879 62696 74608, R b3 32575 39630 45400 59509 12825 19879 62696 74672, R b4 32575 39635 45400 59514 12825 19879 62696 74704, R b5 32575 39650 45400 59529 12825 19879 62696 74736, R b6 32575 39665 45400 59544 12825 19879 62696 74784, R b7 32575 39680 45400 59559 12825 19879 62696 74832, R b8 32575 39695 45400 59574 12825 19879 62696 74880, R b9 32575 39720 45400 59599 12825 19879 62696 74944, R b10 32575 39745 45400 59624 12825 19879 62696 74992, R b11 32575 39770 45400 59649 12825 19879 62696 75056]

def r6v1c1 : List Row := [R b12 32575 39790 45400 59669 12825 19879 62696 75088, R b13 32575 39825 45400 59704 12825 19879 62696 75152, R b14 32575 39855 45400 59734 12825 19879 62696 75216, R b15 32575 39885 45400 59764 12825 19879 62696 75264, R b16 32575 39915 45400 59794 12825 19879 62696 75296, R b17 32575 39955 45400 59834 12825 19879 62696 75376, R b18 32575 39990 45400 59869 12825 19879 62696 75424, R b19 32575 40030 45400 59909 12825 19879 62696 75488, R b20 32575 40065 45400 59944 12825 19879 62696 75520, R b21 32575 40110 45400 59989 12825 19879 62696 75600, R b22 32575 40150 45400 60029 12825 19879 62696 75632, R b23 32575 40195 45400 60074 12825 19879 62696 75712]

def r6v1c2 : List Row := [R b24 32575 40235 45400 60114 12896 19879 62696 75744, R b25 32575 40285 45400 60164 12928 19879 62696 75808, R b26 32575 40335 45400 60214 13008 19879 62696 75856, R b27 32575 40385 45400 60264 13088 19879 62696 75936, R b28 32575 40430 45400 60309 13216 19879 62696 75968, R b29 32575 40485 45400 60364 13312 19879 62696 76032, R b30 32575 40540 45400 60419 13440 19879 62696 76080, R b31 32575 40595 45400 60474 13568 19879 62696 76128, R b32 32575 40645 45400 60524 13760 19879 62696 76176, R b33 32575 40700 45400 60579 13936 19879 62696 76224, R b34 32575 40760 45400 60639 14160 19879 62696 76272, R b35 32575 40820 45400 60699 14416 19879 62696 77995]

def r6v1c3 : List Row := [R b36 32575 40875 45400 60754 14496 19879 62696 78050, R b37 32575 40940 45400 60819 14512 19879 62696 78115, R b38 32575 41005 45400 60884 14528 19879 62696 78180, R b39 32575 41065 45400 60944 14544 19879 62696 78240, R b40 32575 41125 45400 61004 14576 19879 62696 78300, R b41 32575 41195 45400 61074 14576 19879 62696 78370, R b42 32575 41260 45400 61139 14608 19879 62696 78435, R b43 32575 41330 45400 61209 14640 19879 62696 78505, R b44 32575 41395 47632 61274 14688 19879 62696 78570, R b45 32575 41470 47568 61349 14704 19879 62696 78645, R b46 32575 41540 47488 61419 14752 19879 62696 78715, R b47 32575 41610 47424 61489 14832 19879 62696 78785]

def r6v1c4 : List Row := [R b48 32575 41610 45400 61489 14800 19879 62696 78785, R b49 32575 41545 45400 61424 14736 19879 62696 78720, R b50 32575 41470 45400 61349 14656 19879 62696 78645, R b51 32575 41400 45400 61279 14592 19879 62696 76336, R b52 32575 41330 45400 61209 14544 19879 62696 78505, R b53 32575 41265 45400 61144 14480 19879 62696 78440, R b54 32575 41200 45400 61079 14432 19879 62696 75936, R b55 32575 41130 45400 61009 14384 19879 62696 75792, R b56 32575 41065 45400 60944 14320 19879 62696 78240, R b57 32575 41005 45400 60884 14272 19879 62696 75536, R b58 32575 40945 45400 60824 14208 19879 62696 75424, R b59 32575 40880 45400 60759 14160 19879 62696 75296]

def r6v1c5 : List Row := [R b60 32575 40820 45400 60699 14112 19879 62696 75168, R b61 32575 40765 45400 60644 14064 19879 62696 75072, R b62 32575 40705 45400 60584 14016 19879 62696 74944, R b63 32575 40650 45400 60529 13968 19879 62696 74832, R b64 32575 40590 45400 60469 13936 19879 62696 74720, R b65 32575 40540 45400 60419 13872 19879 62696 74624, R b66 32575 40485 45400 60364 13824 19879 62696 74512, R b67 32575 40435 45400 60314 13776 19879 62696 74400, R b68 32575 40380 45400 60259 13744 19879 62696 74304, R b69 32575 40335 45400 60214 13680 19879 62696 74208, R b70 32575 40290 45400 60169 13632 19879 62696 74112, R b71 32575 40240 45400 60119 13600 19879 62696 74016]

def r6v1c6 : List Row := [R b72 32575 40195 45400 60074 13552 19879 62696 73936, R b73 32575 40155 45400 60034 13504 19879 62696 73856, R b74 32575 40110 45400 59989 13472 19879 62696 73760, R b75 32575 40070 45400 59949 13424 19879 62696 73712, R b76 32575 40025 45400 59904 13392 19879 62696 73728, R b77 32575 39990 45400 59869 13344 19879 62696 73808, R b78 32575 39955 45400 59834 13296 19879 62696 73840, R b79 32575 39920 45400 59799 13264 19879 62696 73920, R b80 32575 39885 45400 59764 13232 19879 62696 73968, R b81 32575 39855 45400 59734 13184 19879 62696 74016, R b82 32575 39825 45400 59704 13136 19879 62696 74032, R b83 32575 39795 45400 59674 13104 19879 62696 74080]

def r6v1c7 : List Row := [R b84 32575 39765 45400 59644 13072 19879 62696 74112, R b85 32575 39745 45400 59624 13024 19879 62696 74160, R b86 32575 39720 45400 59599 12992 19879 62696 74176, R b87 32575 39700 45400 59579 12944 19879 62696 74224, R b88 32575 39680 45400 59559 12928 19879 62696 74256, R b89 32575 39665 45400 59544 12880 19879 62696 74304, R b90 32575 39650 45400 59529 12848 19879 62696 74320, R b91 32575 39640 45400 59519 12825 19879 62696 74384, R b92 32575 39625 45400 59504 12825 19879 62696 74416, R b93 32575 39620 45400 59499 12825 19879 62696 74448, R b94 32575 39620 45400 59499 12825 19879 62696 74480, R b95 32575 39615 45400 59494 12825 19879 62696 74528]

def r6v1 : List Row := r6v1c0 ++ r6v1c1 ++ r6v1c2 ++ r6v1c3 ++ r6v1c4 ++ r6v1c5 ++ r6v1c6 ++ r6v1c7

theorem st3 : stepRows [bankOf r1v0] r6v0 a3 = r6v1 := by decide +kernel

def a4c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], [A 0 2 26736 [3,2,1,1,1,1,1,1,2,3,7,51,13,6,3]]]

def a4c1 : List (List GAct) := [[A 0 2 26736 [3,2,2,1,1,1,1,1,2,4,10,46,13,6,3]], [A 0 2 26720 [3,2,2,1,1,1,1,1,2,3,7,50,13,6,3]], [A 0 0 19984 [3,2,2,2,1,1,1,1,1,2,4,9,13,20,19,9,5,1]], [A 0 0 20016 [3,3,2,2,1,1,1,1,1,2,5,9,13,20,18,8,5,1]], [A 0 2 26736 [3,3,2,2,1,1,1,1,1,2,4,13,38,13,7,4]], [A 0 2 26736 [3,3,2,2,1,1,1,1,1,1,2,4,15,35,13,7,4]], [A 0 0 20144 [3,3,2,2,1,1,1,1,1,1,1,1,3,8,10,16,22,10,6,3]], [A 0 2 26752 [3,3,2,2,2,1,1,1,1,1,1,2,5,46,13,7,5]], [A 0 2 26768 [3,3,2,2,2,1,1,1,1,1,1,1,2,5,44,14,7,5]], [A 0 2 26752 [3,3,2,2,2,1,1,1,1,1,1,1,1,2,6,42,13,7,5,1]], [A 0 2 26784 [3,3,2,2,2,1,1,1,1,1,1,1,1,1,2,6,40,14,7,5,1]], [A 0 2 26784 [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,2,6,39,13,7,5,2]]]

def a4c2 : List (List GAct) := [[A 0 2 26800 [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,7,36,14,7,5,2]], [A 0 2 26800 [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,34,13,7,5,3]], [A 0 2 26816 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,32,14,7,5,3]], [A 0 2 26816 [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,38,13,7,5,3,1]], [A 0 2 26848 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,36,13,7,5,3,2]], [A 0 2 26832 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,33,13,7,5,3,3]], [A 0 2 26832 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,32,13,7,5,3,2,1]], [A 0 2 26816 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,33,13,7,5,3,2,2]], [A 0 2 26800 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,30,13,7,4,3,2,2,1]], [A 0 2 26784 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,31,12,7,5,3,2,2,2]], [A 0 2 26752 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,28,12,7,5,3,2,2,1,1]], [A 0 2 26704 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,21,12,7,5,3,2,2,1,1,1]]]

def a4c3 : List (List GAct) := [[A 0 2 26672 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,29,11,7,5,3,2,2,1,1,1,1]], [A 0 2 26592 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,26,11,7,5,3,2,2,1,1,1,1,1]], [A 0 2 26512 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,28,11,7,4,3,2,2,1,1,1,1,1,1]], [A 0 2 26448 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,24,11,7,4,3,2,2,1,1,1,1,1,1,1]], [A 0 2 26368 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,22,10,7,4,3,2,2,2,1,1,1,1,1,1]], [A 0 2 26240 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,9,18,10,6,5,3,3,2,1,1,1,1,1,1,1,1]], [A 0 2 26144 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,5,6,24,10,6,4,3,3,2,1,1,1,1,1,1,1,1,1]], [A 0 2 26000 [1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,7,23,9,6,5,3,3,2,1,1,1,1,1,1,1,1,1,1]], [A 0 2 25888 [1,1,1,1,1,1,1,1,2,2,2,3,4,5,7,25,9,6,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 25728 [1,1,1,1,1,1,1,2,2,2,3,4,5,8,24,8,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 25568 [1,1,1,1,1,1,2,2,3,4,5,7,12,16,7,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 25392 [1,1,1,1,2,2,3,4,5,7,12,17,7,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a4c4 : List (List GAct) := [[A 0 2 25392 [1,1,1,2,2,3,3,4,6,10,23,7,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 25520 [1,1,1,2,2,3,3,4,6,10,24,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [], [], [], [], [], [], [], [], [], []]

def a4c5 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a4c6 : List (List GAct) := [[], [], [], [], [], [], [A 0 2 27072 [3,5,8,15,28,15,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 27008 [4,6,10,22,23,11,3,2,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 26976 [4,6,11,24,29,5,2,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 2 26944 [4,6,11,25,29,5,2,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 26928 [4,6,11,26,28,5,2,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 0 20064 [4,7,13,18,25,11,4,2,1,1,1,1,1,1,1,2,2,1]]]

def a4c7 : List (List GAct) := [[A 0 2 26864 [4,7,13,30,23,5,2,1,1,1,1,1,1,1,2,2,1]], [A 0 0 19936 [4,7,14,19,25,11,4,2,1,1,1,1,1,2,2,1]], [A 0 0 19920 [4,7,14,19,25,11,4,2,1,1,1,1,1,1,2,2]]]

def a4 : List (List GAct) := a4c0 ++ a4c1 ++ a4c2 ++ a4c3 ++ a4c4 ++ a4c5 ++ a4c6 ++ a4c7

def r7v1c0 : List Row := [R b0 19878 26732 26878 40957 7000 14225 55653 69732, R b1 19878 26732 26868 40957 6990 14225 55653 69742, R b2 19878 26732 26868 40957 6990 14225 55653 69742, R b3 19878 26732 26858 40957 6980 14225 55653 69752, R b4 19878 26732 26853 40957 6975 14225 55653 69757, R b5 19878 26732 26838 40957 6960 14225 55653 69772, R b6 19878 26732 26823 40957 6945 14225 55653 69787, R b7 19878 26732 26808 40957 6930 14225 55653 69802, R b8 19878 26732 26793 40957 6915 14225 55653 69817, R b9 19878 26732 26768 40957 6890 14225 55653 69842, R b10 19878 26732 26743 40957 6865 14225 55653 69867, R b11 19878 26732 26736 40957 6840 14225 55653 69892]

def r7v1c1 : List Row := [R b12 19878 26732 26736 40957 6820 14225 55653 69912, R b13 19878 26732 26720 40957 6785 14225 55653 69947, R b14 19984 26732 26633 40957 6755 14225 55653 69977, R b15 20016 26732 26603 40957 6725 14225 55653 70007, R b16 19878 26732 26736 40957 6695 14225 55653 70037, R b17 19878 26732 26736 40957 6655 14225 55653 70077, R b18 20144 26732 26498 40957 6620 14225 55653 70112, R b19 19878 26732 26752 40957 6580 14225 55653 70152, R b20 19878 26732 26768 40957 6545 14225 55653 70187, R b21 19878 26732 26752 40957 6500 14225 55653 70232, R b22 19878 26732 26784 40957 6460 14225 55653 70272, R b23 19878 26732 26784 40957 6415 14225 55653 70317]

def r7v1c2 : List Row := [R b24 19878 26732 26800 40957 6375 14225 55653 70357, R b25 19878 26732 26800 40957 6325 14225 55653 70407, R b26 19878 26732 26816 40957 6275 14225 55653 70457, R b27 19878 26732 26816 40957 6225 14225 55653 70507, R b28 19878 26732 26848 40957 6180 14225 55653 70552, R b29 19878 26732 26832 40957 6125 14225 55653 70607, R b30 19878 26732 26832 40957 6070 14225 55653 70662, R b31 19878 26732 26816 40957 6015 14225 55653 70717, R b32 19878 26732 26800 40957 5965 14225 55653 70767, R b33 19878 26732 26784 40957 5910 14225 55653 70822, R b34 19878 26732 26752 40957 5850 14225 55653 70882, R b35 19878 26732 26704 40957 5790 14225 55653 70942]

def r7v1c3 : List Row := [R b36 19878 26732 26672 40957 5735 14225 55653 70997, R b37 19878 26732 26592 40957 5670 14225 55653 71062, R b38 19878 26732 26512 40957 5605 14225 55653 71127, R b39 19878 26732 26448 40957 5545 14225 55653 71187, R b40 19878 26732 26368 40957 5485 14225 55653 71247, R b41 19878 26732 26240 40957 5415 14225 55653 71317, R b42 19878 26732 26144 40957 5350 14225 55653 71382, R b43 19878 26732 26000 40957 5280 14225 55653 71452, R b44 19878 26732 25888 40957 5215 14225 55653 71517, R b45 19878 26732 25728 40957 5140 14225 55653 71592, R b46 19878 26732 25568 40957 5070 14225 55653 71662, R b47 19878 26732 25392 40957 5000 14225 55653 71732]

def r7v1c4 : List Row := [R b48 19878 26732 25392 40957 5000 14225 55653 71732, R b49 19878 26732 25520 40957 5065 14225 55653 71667, R b50 19878 26732 25018 40957 5140 14225 55653 71592, R b51 19878 26732 25088 40957 5210 14225 55653 71522, R b52 19878 26732 25158 40957 5280 14225 55653 71452, R b53 19878 26732 25223 40957 5345 14225 55653 71387, R b54 19878 26732 25288 40957 5410 14225 55653 71322, R b55 19878 26732 25358 40957 5480 14225 55653 71252, R b56 19878 26732 25423 40957 5545 14225 55653 71187, R b57 19878 26732 25483 40957 5605 14225 55653 71127, R b58 19878 26732 25543 40957 5665 14225 55653 71067, R b59 19878 26732 25608 40957 5730 14225 55653 71002]

def r7v1c5 : List Row := [R b60 19878 26732 25668 40957 5790 14225 55653 70942, R b61 19878 26732 25723 40957 5845 14225 55653 70887, R b62 19878 26732 25783 40957 5905 14225 55653 70827, R b63 19878 26732 25838 40957 5960 14225 55653 70772, R b64 19878 26732 25898 40957 6020 14225 55653 70712, R b65 19878 26732 25948 40957 6070 14225 55653 70662, R b66 19878 26732 26003 40957 6125 14225 55653 70607, R b67 19878 26732 26053 40957 6175 14225 55653 70557, R b68 19878 26732 26108 40957 6230 14225 55653 70502, R b69 19878 26732 26153 40957 6275 14225 55653 70457, R b70 19878 26732 26198 40957 6320 14225 55653 70412, R b71 19878 26732 26248 40957 6370 14225 55653 70362]

def r7v1c6 : List Row := [R b72 19878 26732 26293 40957 6415 14225 55653 70317, R b73 19878 26732 26333 40957 6455 14225 55653 70277, R b74 19878 26732 26378 40957 6500 14225 55653 70232, R b75 19878 26732 26418 40957 6540 14225 55653 70192, R b76 19878 26732 26463 40957 6585 14225 55653 70147, R b77 19878 26732 26498 40957 6620 14225 55653 70112, R b78 19878 26732 27072 40957 6655 14225 55653 70077, R b79 19878 26732 27008 40957 6690 14225 55653 70042, R b80 19878 26732 26976 40957 6725 14225 55653 70007, R b81 19878 26732 26944 40957 6755 14225 55653 69977, R b82 19878 26732 26928 40957 6785 14225 55653 69947, R b83 20064 26732 26693 40957 6815 14225 55653 69917]

def r7v1c7 : List Row := [R b84 19878 26732 26864 40957 6845 14225 55653 69887, R b85 19936 26732 26743 40957 6865 14225 55653 69867, R b86 19920 26732 26768 40957 6890 14225 55653 69842, R b87 19878 26732 26788 40957 6910 14225 55653 69822, R b88 19878 26732 26808 40957 6930 14225 55653 69802, R b89 19878 26732 26823 40957 6945 14225 55653 69787, R b90 19878 26732 26838 40957 6960 14225 55653 69772, R b91 19878 26732 26848 40957 6970 14225 55653 69762, R b92 19878 26732 26863 40957 6985 14225 55653 69747, R b93 19878 26732 26868 40957 6990 14225 55653 69742, R b94 19878 26732 26868 40957 6990 14225 55653 69742, R b95 19878 26732 26873 40957 6995 14225 55653 69737]

def r7v1 : List Row := r7v1c0 ++ r7v1c1 ++ r7v1c2 ++ r7v1c3 ++ r7v1c4 ++ r7v1c5 ++ r7v1c6 ++ r7v1c7

theorem st4 : stepRows [bankOf r4v1] r7v0 a4 = r7v1 := by decide +kernel

def a5c0 : List (List GAct) := [[A 0 6 32240 [1,1,1,2,3,6,15,20,20,8,5,3,2,2,1,1,1,1,1,1,1], A 1 7 41776 [30,9,4,2,1,1,1]], [A 0 6 32288 [1,1,1,1,1,2,4,9,13,21,16,8,4,3,2,2,1,1,1,1,1,1,1], A 1 7 41776 [30,9,4,2,1,1,1]], [A 0 0 21680 [1,1,1,1,1,1,2,3,6,11,8,7,10,9,5,10,6,4,3,3,2,1], A 1 7 41664 [26,11,5,3,1,1,1]], [A 0 0 21648 [1,1,1,1,1,1,1,2,4,8,14,7,10,10,6,10,6,4,3,3,2], A 1 7 41536 [26,11,5,3,1,1,1]], [A 0 0 21664 [1,1,1,1,1,1,1,1,2,4,8,14,7,11,9,10,8,6,4,3,2], A 1 7 41408 [25,12,5,3,1,1,1]], [A 0 0 21616 [2,2,1,1,1,1,2,3,6,12,5,8,12,9,11,8,5,4,3], A 1 7 41296 [24,12,6,3,1,1,1]], [A 0 0 21616 [2,1,1,1,1,1,1,2,3,6,11,6,9,13,9,11,7,5,4,2], A 1 7 41168 [23,13,6,3,1,1,1]], [A 0 0 21616 [3,1,1,1,1,1,2,2,4,9,11,9,14,8,11,8,5,4,1], A 1 7 41056 [22,13,6,3,2,1,1]], [A 0 6 32208 [3,2,1,1,1,1,2,3,8,11,22,16,9,6,4,4,2], A 1 7 40928 [22,13,6,3,2,1,1]], [A 0 0 21648 [3,2,1,1,1,1,1,1,2,3,7,13,9,15,9,11,7,5,4], A 1 7 40848 [21,14,6,3,2,1,1]], [A 0 0 21680 [3,2,2,1,1,1,1,1,2,4,8,10,9,15,9,11,7,5,4], A 1 7 40736 [20,14,6,4,2,1,1]], [A 0 0 21680 [4,2,2,1,1,1,1,2,3,7,12,9,16,9,11,7,6,2], A 1 7 40640 [19,14,7,3,2,1,1,1]]]

def a5c1 : List (List GAct) := [[A 0 0 21728 [4,3,2,1,1,1,1,2,3,7,11,9,16,9,11,7,6,2], A 1 4 36192 [18,14,7,4,2,1,1,1]], [A 0 0 21744 [4,3,2,1,1,1,1,1,2,4,7,9,9,16,9,11,7,6,2], A 1 7 40464 [18,14,7,4,2,1,1,1]], [A 0 0 21792 [4,3,2,1,1,1,1,1,1,2,4,7,8,9,16,9,10,7,6,3], A 1 7 40368 [16,14,8,4,3,1,1,1]], [A 0 0 21808 [4,3,2,2,1,1,1,1,2,4,6,9,9,16,9,10,7,6,3], A 1 7 40288 [16,14,8,4,3,1,1,1]], [A 0 0 21856 [4,3,2,2,1,1,1,1,1,2,4,6,8,9,16,9,10,7,6,3], A 1 7 40208 [15,14,9,4,3,1,1,1]], [A 0 0 21904 [4,3,3,2,1,1,1,1,1,2,4,6,7,8,17,9,10,7,6,3], A 1 7 40144 [14,14,9,5,3,1,1,1]], [A 0 0 21984 [4,3,3,2,1,1,1,1,1,1,2,3,5,8,7,18,9,9,7,6,4], A 1 4 36672 [13,14,10,5,3,1,1,1]], [A 0 0 22000 [4,3,3,2,2,1,1,1,1,2,3,4,7,2,7,18,9,9,7,6,4], A 1 7 39984 [12,13,10,6,3,2,1,1]], [A 0 0 22080 [4,3,3,2,2,1,1,1,1,1,1,2,2,4,7,3,10,15,11,8,6,5,3], A 1 7 39920 [11,13,11,6,3,2,1,1]], [A 0 0 22112 [4,3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,4,5,17,10,9,7,5,5,2], A 1 7 39856 [10,12,11,6,4,2,1,1,1]], [A 0 0 22192 [4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,4,5,4,15,11,9,7,5,5,4], A 1 7 39792 [9,12,12,6,4,2,1,1,1]], [A 0 0 22208 [4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,2,4,4,4,16,11,8,6,5,5,5], A 1 7 39728 [8,11,12,7,4,2,2,1,1]]]

def a5c2 : List (List GAct) := [[A 0 0 22208 [4,3,3,3,2,2,2,2,1,1,1,1,1,1,3,5,2,8,16,9,8,6,5,5,2], A 1 7 39664 [7,11,12,8,4,2,2,1,1]], [A 0 0 22224 [4,3,3,3,2,2,2,2,1,1,1,1,1,2,3,5,5,18,10,8,6,5,5,3], A 1 7 39616 [6,10,12,9,4,3,2,1,1]], [A 0 0 22272 [4,3,3,3,2,2,2,2,1,1,1,1,1,1,2,3,4,5,17,11,7,6,5,4,4,1], A 1 7 39568 [5,9,12,9,5,3,2,1,1,1]], [A 0 0 22304 [4,3,3,3,2,2,2,2,2,1,1,1,1,1,2,3,3,5,17,10,7,5,5,4,4,3], A 1 4 37216 [4,8,11,11,6,3,2,1,1,1]], [A 0 0 22336 [4,3,3,3,2,3,3,2,1,1,1,1,1,2,3,3,5,17,10,7,5,5,4,4,3], A 1 7 39472 [3,7,11,12,6,3,2,2,1,1]], [A 0 0 22368 [4,3,3,3,2,2,2,3,2,1,1,1,1,1,2,3,2,5,17,10,6,5,4,4,4,4,1], A 1 7 39440 [2,5,10,13,7,4,3,2,1,1]], [A 0 0 22432 [3,3,3,2,2,2,2,2,3,2,1,1,1,1,1,1,2,4,3,17,10,6,5,4,4,3,4,4], A 1 7 39408 [1,3,7,11,11,6,3,2,2,1,1]], [A 0 0 22480 [3,3,2,2,2,2,2,2,3,2,2,1,1,1,1,1,1,2,3,2,12,12,7,5,4,3,3,3,3,3,3], A 1 7 39392 [1,3,7,12,11,5,3,2,2,1,1]], [A 0 0 22544 [3,3,2,2,2,2,2,2,3,2,2,1,1,1,1,1,1,1,3,1,1,6,14,9,5,4,3,3,3,3,3,3,3], A 1 7 39376 [1,3,8,13,10,5,3,2,1,1,1]], [A 0 6 32208 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,1,4,21,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 1 7 39360 [1,3,8,14,9,5,3,2,1,1,1]], [A 0 6 32112 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,1,9,18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 1 7 39344 [1,3,9,15,8,5,3,2,1,1]], [A 0 6 32000 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,1,5,21,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39328 [1,4,10,14,8,4,3,2,1,1]]]

def a5c3 : List (List GAct) := [[A 0 6 31920 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,1,1,2,23,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39312 [2,7,14,10,6,4,2,1,1,1]], [A 0 0 22736 [2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2,2,2,1,1,1,1,2,16,9,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39296 [1,5,13,12,7,4,2,2,1,1]], [A 0 0 22672 [2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,1,2,5,13,9,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39280 [1,5,13,12,7,4,2,2,1,1]], [A 0 0 22640 [2,2,2,1,1,1,1,1,1,2,2,2,2,3,3,3,3,1,1,2,9,11,8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39264 [2,8,16,9,5,3,2,2,1]], [A 0 0 22592 [2,2,2,1,1,1,1,1,2,2,2,2,3,3,4,4,2,3,16,9,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39232 [2,8,16,8,5,3,2,2,1,1]], [A 0 0 22528 [2,2,2,1,2,1,1,2,2,2,2,3,3,4,4,2,3,16,9,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 7 39216 [1,6,16,10,5,4,2,2,1,1]], [A 0 0 22464 [2,2,2,2,2,2,2,2,2,3,3,4,5,2,3,16,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 1 7 39184 [1,6,17,9,5,4,2,2,1,1]], [A 0 0 22400 [2,2,2,2,2,2,2,2,2,3,3,4,5,2,3,16,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 1 7 39168 [2,10,14,8,5,3,2,2,1,1]], [A 0 0 22352 [2,2,2,2,2,2,2,2,2,3,3,4,5,2,3,5,11,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 1 7 39120 [1,7,16,9,5,3,2,2,1,1,1]], [A 0 0 22272 [2,2,2,2,2,2,2,2,2,3,3,4,5,2,3,5,11,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 1 7 39120 [3,14,11,7,4,3,2,2,1,1]], [A 0 0 22208 [2,2,2,2,2,2,2,2,2,3,3,4,5,2,3,5,12,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 1 7 39088 [4,17,9,6,4,3,2,1,1,1]], [A 0 0 22128 [2,2,2,2,2,2,2,2,2,3,4,5,3,2,3,5,12,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1], A 1 7 39056 [21,9,6,4,2,2,1,1,1,1]]]

def a5c4 : List (List GAct) := [[A 0 0 22096 [3,2,2,2,2,2,2,3,3,4,5,3,3,5,14,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2], A 1 7 39024 [21,9,5,4,3,2,1,1,1,1]], [A 0 0 22080 [3,3,2,2,3,3,4,5,6,3,5,8,8,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3], A 1 7 39040 [21,9,5,4,3,2,1,1,1,1]], [A 0 0 22080 [3,3,3,3,3,4,5,7,5,8,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,1], A 1 7 39040 [21,8,5,4,3,2,1,1,1,1,1]], [A 0 0 22064 [3,3,3,4,4,5,7,5,8,13,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,2], A 1 7 39056 [21,8,5,4,3,2,1,1,1,1,1]], [A 0 0 22048 [4,4,4,5,6,9,8,15,5,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3], A 1 7 39056 [21,8,5,4,2,2,1,1,1,1,1,1]], [A 0 0 22016 [4,4,5,5,7,8,10,12,5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4], A 1 7 39088 [21,8,5,3,3,2,1,1,1,1,1,1]], [A 0 0 21984 [4,5,5,7,10,10,14,4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,1], A 1 7 39104 [21,7,5,4,3,2,1,1,1,1,1,1]], [A 0 0 21952 [5,5,6,8,9,13,7,5,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,2], A 1 7 39120 [21,7,5,3,3,2,2,1,1,1,1,1]], [A 0 0 21920 [5,6,7,10,11,13,6,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,3], A 1 7 39136 [21,7,5,3,3,2,2,1,1,1,1,1]], [A 0 0 21888 [5,6,8,11,13,9,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,2], A 1 7 39168 [22,6,4,3,3,2,2,1,1,1,1,1,1]], [A 0 0 21840 [6,7,9,11,15,5,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,3], A 1 7 39200 [22,6,4,3,3,2,2,1,1,1,1,1,1]], [A 0 0 21808 [6,7,10,11,15,4,4,4,2,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,1], A 1 7 39216 [22,6,4,3,2,2,2,1,1,1,1,1,1,1]]]

def a5c5 : List (List GAct) := [[A 0 0 21776 [6,8,11,13,12,4,4,4,2,3,2,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4], A 1 7 39248 [22,5,4,3,2,2,2,1,1,1,1,1,1,1,1]], [A 0 0 21728 [7,9,13,17,6,4,5,2,3,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,2], A 1 7 39280 [22,5,4,3,2,2,2,1,1,1,1,1,1,1,1]], [A 0 0 21680 [7,9,14,16,6,4,4,3,3,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,2], A 1 7 39312 [22,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21632 [7,10,15,15,5,4,4,2,2,3,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,3], A 1 7 39360 [22,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21584 [8,11,14,14,5,4,4,2,2,3,1,1,1,1,1,1,1,1,1,2,2,3,4,5,4], A 1 7 39392 [22,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 6 30992 [8,11,14,32,3,1,1,1,1,1,1,1,1,2,2,3,4,5,4], A 1 7 39440 [22,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21472 [8,12,15,12,5,4,4,2,1,4,2,1,1,1,1,1,1,1,2,2,3,4,5,4], A 1 7 39488 [22,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21408 [9,13,16,10,5,4,4,1,1,4,2,1,1,1,1,1,1,1,2,2,3,4,6,3], A 1 7 39536 [22,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21360 [9,13,16,11,5,4,4,1,4,3,1,1,1,1,1,2,2,3,4,5,5], A 1 7 39584 [22,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21312 [9,14,18,9,5,5,2,1,3,4,1,1,1,1,1,1,2,2,3,4,6,3], A 1 4 36416 [17,3,2,1,1,1,1,2,3,3,3,3,3,3,2]], [A 0 0 21232 [10,15,18,8,5,5,2,4,4,1,1,1,1,2,2,3,4,6,4], A 1 7 39728 [23,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21200 [10,16,17,8,5,5,2,4,4,2,1,1,1,2,2,3,5,7,1], A 1 4 36288 [18,4,2,1,1,1,1,2,3,3,3,3,3,3]]]

def a5c6 : List (List GAct) := [[A 0 0 21200 [10,16,17,8,5,5,2,4,4,2,1,1,1,1,2,3,4,6,4], A 1 7 39888 [23,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21168 [10,17,16,8,6,5,2,5,3,2,1,1,1,1,2,3,4,6,3], A 1 4 36208 [19,4,2,1,1,1,1,1,2,2,2,2,2,2,3,3]], [A 0 0 21168 [10,17,16,8,6,5,2,5,3,2,1,1,1,1,1,2,3,4,7,1], A 1 7 40128 [24,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 21152 [10,17,16,8,6,5,2,5,4,2,1,1,1,1,2,3,4,6,2], A 1 4 36128 [20,4,2,2,1,1,1,1,2,2,2,2,2,2,2,2]], [A 0 0 21152 [10,17,15,9,6,5,3,5,3,2,1,1,1,1,1,2,3,4,7], A 1 7 40448 [25,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 21152 [10,17,15,9,6,5,3,5,4,2,1,1,1,1,1,2,3,5,5], A 1 7 40608 [25,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 0 21168 [10,17,15,9,6,5,3,5,4,2,1,1,1,1,1,1,2,3,5,4], A 1 4 35984 [22,5,3,2,1,1,1,1,1,1,1,1,1,2,2,2,1]], [A 0 0 21168 [10,17,14,9,6,6,3,6,4,2,1,1,1,1,1,1,2,3,5,3], A 1 4 35840 [23,6,3,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 0 21184 [9,16,15,10,7,5,3,6,4,2,1,1,1,1,1,1,1,2,3,5,2], A 1 4 35712 [25,6,2,1,1,1,1,1,1,1,2,2,2,2]], [A 0 0 21184 [9,16,14,10,7,6,3,6,5,2,1,1,1,1,1,1,1,2,4,5], A 1 4 35616 [26,6,2,1,1,1,1,1,1,2,2,2,2]], [A 0 0 21200 [9,16,14,10,7,6,3,6,5,3,1,1,1,1,1,1,1,2,4,4], A 1 4 35520 [27,5,2,1,1,1,1,1,1,1,2,2,3]], [A 0 0 21216 [8,14,14,10,8,7,4,7,5,2,2,1,1,1,1,1,2,3,5], A 1 4 35424 [28,5,2,1,1,1,1,1,1,1,2,2,2]]]

def a5c7 : List (List GAct) := [[A 0 0 21248 [8,14,14,10,8,7,4,7,5,3,1,1,1,1,1,1,1,2,3,4], A 1 4 35344 [28,6,2,1,1,1,1,1,1,2,2,2]], [A 0 0 21264 [7,12,17,10,8,7,4,7,6,3,1,1,1,1,1,1,1,2,4,2], A 1 4 35264 [28,6,3,1,1,1,1,1,1,2,2,1]], [A 0 6 31584 [7,13,24,23,9,4,2,1,1,1,1,1,1,2,3,3], A 0 0 21296 [7,12,17,10,8,7,4,7,6,3,2,1,1,1,1,1,2,3,3], A 1 4 35216 [28,6,3,2,1,1,1,1,2,2,1]], [A 0 0 21328 [6,10,17,10,9,8,4,8,6,3,2,1,1,1,1,1,2,2,4], A 1 4 35152 [29,6,3,2,1,1,1,1,2,2]], [A 0 0 21360 [6,9,16,10,9,8,5,8,7,4,2,1,1,1,1,1,2,3,2], A 1 4 35104 [29,6,3,2,1,1,1,1,1,2,1]], [A 0 0 21392 [5,8,14,10,9,8,8,4,8,6,3,2,1,1,1,1,1,2,3,1], A 1 4 35056 [29,7,3,2,1,1,1,1,1,2]], [A 0 0 21456 [4,6,11,15,9,8,8,4,8,6,4,2,1,1,1,1,1,1,2,3], A 1 4 35040 [29,7,3,2,1,1,1,1,1,1,1]], [A 0 0 21488 [3,5,9,15,9,8,8,6,8,7,4,3,2,1,1,1,1,2,2,1], A 1 4 34992 [29,7,3,2,1,1,1,1,1,1,1]], [A 0 0 21552 [3,4,7,13,9,8,8,8,5,9,6,4,2,2,1,1,1,1,2,2], A 1 4 34976 [29,8,3,2,1,1,1,1,1,1]], [A 0 0 21600 [2,3,5,9,15,7,8,7,6,4,9,6,3,2,2,1,1,1,1,1,2,1], A 1 4 34960 [30,8,3,2,1,1,1,1,1]], [A 0 0 21680 [1,1,2,3,5,9,15,7,7,7,5,3,9,6,4,2,2,1,1,1,1,1,1,1,1], A 1 4 34960 [30,8,4,2,1,1,1,1]], [A 0 0 21744 [1,1,1,1,2,3,5,10,12,6,7,7,6,3,9,6,4,3,2,1,1,1,1,1,1,1], A 1 4 34960 [30,8,4,2,1,1,1,1]]]

def a5 : List (List GAct) := a5c0 ++ a5c1 ++ a5c2 ++ a5c3 ++ a5c4 ++ a5c5 ++ a5c6 ++ a5c7

def r8v1c0 : List Row := [R b0 19878 26732 52263 66342 32385 39610 32240 41776, R b1 19878 26732 52263 66352 32385 39620 32288 41776, R b2 21680 26732 52263 66352 32385 39620 30258 41664, R b3 21648 26732 52263 66362 32385 39630 30248 41536, R b4 21664 26732 52263 66367 32385 39635 30243 41408, R b5 21616 26732 52263 66382 32385 39650 30228 41296, R b6 21616 26732 52263 66397 32385 39665 30213 41168, R b7 21616 26732 52263 66412 32385 39680 30198 41056, R b8 19878 26732 52263 66427 32385 39695 32208 40928, R b9 21648 26732 52263 66452 32385 39720 30158 40848, R b10 21680 26732 52263 66477 32385 39745 30133 40736, R b11 21680 26732 52263 66502 32385 39770 30108 40640]

def r8v1c1 : List Row := [R b12 21728 26732 52263 66522 36192 39790 30088 44347, R b13 21744 26732 52263 66557 32385 39825 30053 40464, R b14 21792 26732 52263 66587 32385 39855 30023 40368, R b15 21808 26732 52263 66617 32385 39885 29993 40288, R b16 21856 26732 52263 66647 32385 39915 29963 40208, R b17 21904 26732 52263 66687 32385 39955 29923 40144, R b18 21984 26732 52263 66722 36672 39990 29888 44347, R b19 22000 26732 52263 66762 32385 40030 29848 39984, R b20 22080 26732 52263 66797 32385 40065 29813 39920, R b21 22112 26732 52263 66842 32385 40110 29768 39856, R b22 22192 26732 52263 66882 32385 40150 29728 39792, R b23 22208 26732 52263 66927 32385 40195 29683 39728]

def r8v1c2 : List Row := [R b24 22208 26732 52263 66967 32385 40235 29643 39664, R b25 22224 26732 52263 67017 32385 40285 29593 39616, R b26 22272 26732 52263 67067 32385 40335 29543 39568, R b27 22304 26732 52263 67117 37216 40385 29493 44347, R b28 22336 26732 52263 67162 32385 40430 29448 39472, R b29 22368 26732 52263 67217 32385 40485 29393 39440, R b30 22432 26732 52263 67272 32385 40540 29338 39408, R b31 22480 26732 52263 67327 32385 40595 29283 39392, R b32 22544 26732 52263 67377 32385 40645 29233 39376, R b33 19878 26732 52263 67432 32385 40700 32208 39360, R b34 19878 26732 52263 67492 32385 40760 32112 39344, R b35 19878 26732 52263 67552 32385 40820 32000 39328]

def r8v1c3 : List Row := [R b36 19878 26732 52263 67607 32385 40875 31920 39312, R b37 22736 26732 52263 67672 32385 40940 28938 39296, R b38 22672 26732 52263 67737 32385 41005 28873 39280, R b39 22640 26732 52263 67797 32385 41065 28813 39264, R b40 22592 26732 52263 67857 32385 41125 28753 39232, R b41 22528 26732 52263 67927 32385 41195 28683 39216, R b42 22464 26732 52263 67992 32385 41260 28618 39184, R b43 22400 26732 52263 68062 32385 41330 28548 39168, R b44 22352 26732 52263 68127 32385 41395 28483 39120, R b45 22272 26732 52263 68202 32385 41470 28408 39120, R b46 22208 26732 52263 68272 32385 41540 28338 39088, R b47 22128 26732 52263 68342 32385 41610 28268 39056]

def r8v1c4 : List Row := [R b48 22096 26732 52263 68342 32385 41610 28268 39024, R b49 22080 26732 52263 68277 32385 41545 28333 39040, R b50 22080 26732 52263 68202 32385 41470 28408 39040, R b51 22064 26732 52263 68132 32385 41400 28478 39056, R b52 22048 26732 52263 68062 32385 41330 28548 39056, R b53 22016 26732 52263 67997 32385 41265 28613 39088, R b54 21984 26732 52263 67932 32385 41200 28678 39104, R b55 21952 26732 52263 67862 32385 41130 28748 39120, R b56 21920 26732 52263 67797 32385 41065 28813 39136, R b57 21888 26732 52263 67737 32385 41005 28873 39168, R b58 21840 26732 52263 67677 32385 40945 28933 39200, R b59 21808 26732 52263 67612 32385 40880 28998 39216]

def r8v1c5 : List Row := [R b60 21776 26732 52263 67552 32385 40820 29058 39248, R b61 21728 26732 52263 67497 32385 40765 29113 39280, R b62 21680 26732 52263 67437 32385 40705 29173 39312, R b63 21632 26732 52263 67382 32385 40650 29228 39360, R b64 21584 26732 52263 67322 32385 40590 29288 39392, R b65 19878 26732 52263 67272 32385 40540 30992 39440, R b66 21472 26732 52263 67217 32385 40485 29393 39488, R b67 21408 26732 52263 67167 32385 40435 29443 39536, R b68 21360 26732 52263 67112 32385 40380 29498 39584, R b69 21312 26732 52263 67067 36416 40335 29543 44347, R b70 21232 26732 52263 67022 32385 40290 29588 39728, R b71 21200 26732 52263 66972 36288 40240 29638 44347]

def r8v1c6 : List Row := [R b72 21200 26732 52263 66927 32385 40195 29683 39888, R b73 21168 26732 52263 66887 36208 40155 29723 44347, R b74 21168 26732 52263 66842 32385 40110 29768 40128, R b75 21152 26732 52263 66802 36128 40070 29808 44347, R b76 21152 26732 52263 66757 32385 40025 29853 40448, R b77 21152 26732 52263 66722 32385 39990 29888 40608, R b78 21168 26732 52263 66687 35984 39955 29923 44347, R b79 21168 26732 52263 66652 35840 39920 29958 44347, R b80 21184 26732 52263 66617 35712 39885 29993 44347, R b81 21184 26732 52263 66587 35616 39855 30023 44347, R b82 21200 26732 52263 66557 35520 39825 30053 44347, R b83 21216 26732 52263 66527 35424 39795 30083 44347]

def r8v1c7 : List Row := [R b84 21248 26732 52263 66497 35344 39765 30113 44347, R b85 21264 26732 52263 66477 35264 39745 30133 44347, R b86 21296 26732 52263 66452 35216 39720 31584 44347, R b87 21328 26732 52263 66432 35152 39700 30178 44347, R b88 21360 26732 52263 66412 35104 39680 30198 44347, R b89 21392 26732 52263 66397 35056 39665 30213 44347, R b90 21456 26732 52263 66382 35040 39650 30228 44347, R b91 21488 26732 52263 66372 34992 39640 30238 44347, R b92 21552 26732 52263 66357 34976 39625 30253 44347, R b93 21600 26732 52263 66352 34960 39620 30258 44347, R b94 21680 26732 52263 66352 34960 39620 30258 44347, R b95 21744 26732 52263 66347 34960 39615 30263 44347]

def r8v1 : List Row := r8v1c0 ++ r8v1c1 ++ r8v1c2 ++ r8v1c3 ++ r8v1c4 ++ r8v1c5 ++ r8v1c6 ++ r8v1c7

theorem st5 : stepRows [bankOf r5v1, bankOf r15v0] r8v0 a5 = r8v1 := by decide +kernel

def a6c0 : List (List GAct) := [[A 0 7 43072 [14,7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 12944 [14,7,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1], A 0 7 42992 [13,7,5,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42848 [12,7,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42720 [11,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42608 [10,6,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42512 [9,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42432 [9,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42352 [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42288 [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42240 [7,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 7 42208 [6,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 12784 [13,8,6,5,5,5,3,2,1]]]

def a6c1 : List (List GAct) := [[A 0 7 42128 [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 1 12736 [12,8,6,6,5,5,3,2,1]], [A 0 7 42096 [4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 1 12672 [11,8,6,6,5,5,4,2,1]], [A 0 7 42080 [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2]], [A 0 1 12624 [10,7,6,6,5,5,4,3,1,1]], [A 0 7 42080 [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,2]], [A 0 1 12560 [8,7,6,5,5,5,5,3,2,1,1]], [A 0 7 42096 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3]], [A 0 1 12512 [4,7,6,5,5,5,5,5,3,1,1,1]], [A 0 7 42144 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,4,1]], [A 0 7 42176 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,4,3]]]

def a6c2 : List (List GAct) := [[A 0 7 42192 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,2]], [A 0 7 42224 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,5,1]], [A 0 7 42272 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6]], [A 0 7 42304 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6,1]], [A 0 7 42352 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6,4]], [A 0 7 42400 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,5,6,2]], [A 0 7 42448 [1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6,6]], [A 0 7 42496 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6,7,1]], [A 0 7 42544 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,3]], [A 0 7 42608 [1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,5]], [A 0 7 42672 [1,1,1,1,1,1,1,2,2,2,2,3,4,4,5,7,8,2]], [A 0 7 42720 [1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,8,6]]]

def a6c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a6c4 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a6c5 : List (List GAct) := [[], [], [], [], [], [], [A 0 7 44080 [13,3,2,1,1,1,2,4,7,11,3]], [A 0 1 13968 [13,4,1,1,1,1,1,2,3,6,10,5]], [A 0 7 44096 [14,3,2,1,1,1,1,2,4,7,12]], [A 0 1 13984 [14,4,1,1,1,1,1,1,2,4,7,11]], [A 0 7 44096 [15,4,1,1,1,1,1,1,2,4,7,10]], [A 0 7 44096 [15,4,2,1,1,1,1,1,2,4,7,9]]]

def a6c6 : List (List GAct) := [[A 0 7 44096 [15,5,2,1,1,1,1,1,2,4,7,8]], [A 0 7 44096 [16,5,2,1,1,1,1,1,2,4,7,7]], [A 0 7 44096 [16,5,2,1,1,1,1,1,1,2,4,8,5]], [A 0 1 13968 [16,5,3,1,1,1,1,1,1,2,4,8,4]], [A 0 7 44080 [17,5,2,2,1,1,1,1,1,2,4,8,3]], [A 0 1 13952 [17,5,3,1,1,1,1,1,1,2,4,7,4]], [A 0 1 13936 [17,6,3,1,1,1,1,1,1,2,4,8,2]], [A 0 1 13920 [17,6,3,2,1,1,1,1,2,3,6,5]], [A 0 7 44032 [18,6,3,2,1,1,1,1,2,3,6,4]], [A 0 1 13888 [18,6,3,2,1,1,1,1,2,3,5,5]], [A 0 7 43984 [18,7,3,2,1,1,1,1,2,3,5,4]], [A 0 7 43952 [18,7,4,2,1,1,1,1,2,3,6,2]]]

def a6c7 : List (List GAct) := [[A 0 7 43920 [18,7,4,2,2,1,1,1,2,3,6,1]], [A 0 1 13760 [18,7,4,2,2,1,1,1,1,2,4,5]], [A 0 7 43840 [18,7,4,3,2,1,1,1,1,2,4,4]], [A 0 1 13680 [18,7,4,3,2,1,1,1,1,1,2,5,2]], [A 0 7 43744 [18,7,4,3,2,1,1,1,1,1,1,3,5]], [A 0 1 13568 [17,8,5,3,2,1,1,1,1,1,2,4,2]], [A 0 7 43616 [17,8,5,3,2,2,1,1,1,1,2,4,1]], [A 0 1 13424 [17,8,5,3,2,2,1,1,1,1,1,2,4]], [A 0 7 43472 [16,8,5,3,2,2,2,1,1,1,1,1,2,3]], [A 0 1 13264 [16,8,5,3,2,2,2,1,1,1,1,1,1,2,2]], [A 0 1 13168 [15,8,5,3,3,2,2,1,1,1,1,1,1,1,2,1]], [A 0 7 43184 [15,7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,2]]]

def a6 : List (List GAct) := a6c0 ++ a6c1 ++ a6c2 ++ a6c3 ++ a6c4 ++ a6c5 ++ a6c6 ++ a6c7

def r9v1c0 : List Row := [R b0 7000 14225 26878 40957 19878 26732 30268 43072, R b1 6990 12944 26868 40957 19878 26732 30258 42992, R b2 6990 14225 26868 40957 19878 26732 30258 42848, R b3 6980 14225 26858 40957 19878 26732 30248 42720, R b4 6975 14225 26853 40957 19878 26732 30243 42608, R b5 6960 14225 26838 40957 19878 26732 30228 42512, R b6 6945 14225 26823 40957 19878 26732 30213 42432, R b7 6930 14225 26808 40957 19878 26732 30198 42352, R b8 6915 14225 26793 40957 19878 26732 30183 42288, R b9 6890 14225 26768 40957 19878 26732 30158 42240, R b10 6865 14225 26743 40957 19878 26732 30133 42208, R b11 6840 12784 26718 40957 19878 26732 30108 44347]

def r9v1c1 : List Row := [R b12 6820 14225 26698 40957 19878 26732 30088 42128, R b13 6785 12736 26663 40957 19878 26732 30053 44347, R b14 6755 14225 26633 40957 19878 26732 30023 42096, R b15 6725 12672 26603 40957 19878 26732 29993 44347, R b16 6695 14225 26573 40957 19878 26732 29963 42080, R b17 6655 12624 26533 40957 19878 26732 29923 44347, R b18 6620 14225 26498 40957 19878 26732 29888 42080, R b19 6580 12560 26458 40957 19878 26732 29848 44347, R b20 6545 14225 26423 40957 19878 26732 29813 42096, R b21 6500 12512 26378 40957 19878 26732 29768 44347, R b22 6460 14225 26338 40957 19878 26732 29728 42144, R b23 6415 14225 26293 40957 19878 26732 29683 42176]

def r9v1c2 : List Row := [R b24 6375 14225 26253 40957 19878 26732 29643 42192, R b25 6325 14225 26203 40957 19878 26732 29593 42224, R b26 6275 14225 26153 40957 19878 26732 29543 42272, R b27 6225 14225 26103 40957 19878 26732 29493 42304, R b28 6180 14225 26058 40957 19878 26732 29448 42352, R b29 6125 14225 26003 40957 19878 26732 29393 42400, R b30 6070 14225 25948 40957 19878 26732 29338 42448, R b31 6015 14225 25893 40957 19878 26732 29283 42496, R b32 5965 14225 25843 40957 19878 26732 29233 42544, R b33 5910 14225 25788 40957 19878 26732 29178 42608, R b34 5850 14225 25728 40957 19878 26732 29118 42672, R b35 5790 14225 25668 40957 19878 26732 29058 42720]

def r9v1c3 : List Row := [R b36 5735 14225 25613 40957 19878 26732 29003 44347, R b37 5670 14225 25548 40957 19878 26732 28938 44347, R b38 5605 14225 25483 40957 19878 26732 28873 44347, R b39 5545 14225 25423 40957 19878 26732 28813 44347, R b40 5485 14225 25363 40957 19878 26732 28753 44347, R b41 5415 14225 25293 40957 19878 26732 28683 44347, R b42 5350 14225 25228 40957 19878 26732 28618 44347, R b43 5280 14225 25158 40957 19878 26732 28548 44347, R b44 5215 14225 25093 40957 19878 26732 28483 44347, R b45 5140 14225 25018 40957 19878 26732 28408 44347, R b46 5070 14225 24948 40957 19878 26732 28338 44347, R b47 5000 14225 24878 40957 19878 26732 28268 44347]

def r9v1c4 : List Row := [R b48 5000 14225 24878 40957 19878 26732 28268 44347, R b49 5065 14225 24943 40957 19878 26732 28333 44347, R b50 5140 14225 25018 40957 19878 26732 28408 44347, R b51 5210 14225 25088 40957 19878 26732 28478 44347, R b52 5280 14225 25158 40957 19878 26732 28548 44347, R b53 5345 14225 25223 40957 19878 26732 28613 44347, R b54 5410 14225 25288 40957 19878 26732 28678 44347, R b55 5480 14225 25358 40957 19878 26732 28748 44347, R b56 5545 14225 25423 40957 19878 26732 28813 44347, R b57 5605 14225 25483 40957 19878 26732 28873 44347, R b58 5665 14225 25543 40957 19878 26732 28933 44347, R b59 5730 14225 25608 40957 19878 26732 28998 44347]

def r9v1c5 : List Row := [R b60 5790 14225 25668 40957 19878 26732 29058 44347, R b61 5845 14225 25723 40957 19878 26732 29113 44347, R b62 5905 14225 25783 40957 19878 26732 29173 44347, R b63 5960 14225 25838 40957 19878 26732 29228 44347, R b64 6020 14225 25898 40957 19878 26732 29288 44347, R b65 6070 14225 25948 40957 19878 26732 29338 44347, R b66 6125 14225 26003 40957 19878 26732 29393 44080, R b67 6175 13968 26053 40957 19878 26732 29443 44347, R b68 6230 14225 26108 40957 19878 26732 29498 44096, R b69 6275 13984 26153 40957 19878 26732 29543 44347, R b70 6320 14225 26198 40957 19878 26732 29588 44096, R b71 6370 14225 26248 40957 19878 26732 29638 44096]

def r9v1c6 : List Row := [R b72 6415 14225 26293 40957 19878 26732 29683 44096, R b73 6455 14225 26333 40957 19878 26732 29723 44096, R b74 6500 14225 26378 40957 19878 26732 29768 44096, R b75 6540 13968 26418 40957 19878 26732 29808 44347, R b76 6585 14225 26463 40957 19878 26732 29853 44080, R b77 6620 13952 26498 40957 19878 26732 29888 44347, R b78 6655 13936 26533 40957 19878 26732 29923 44347, R b79 6690 13920 26568 40957 19878 26732 29958 44347, R b80 6725 14225 26603 40957 19878 26732 29993 44032, R b81 6755 13888 26633 40957 19878 26732 30023 44347, R b82 6785 14225 26663 40957 19878 26732 30053 43984, R b83 6815 14225 26693 40957 19878 26732 30083 43952]

def r9v1c7 : List Row := [R b84 6845 14225 26723 40957 19878 26732 30113 43920, R b85 6865 13760 26743 40957 19878 26732 30133 44347, R b86 6890 14225 26768 40957 19878 26732 30158 43840, R b87 6910 13680 26788 40957 19878 26732 30178 44347, R b88 6930 14225 26808 40957 19878 26732 30198 43744, R b89 6945 13568 26823 40957 19878 26732 30213 44347, R b90 6960 14225 26838 40957 19878 26732 30228 43616, R b91 6970 13424 26848 40957 19878 26732 30238 44347, R b92 6985 14225 26863 40957 19878 26732 30253 43472, R b93 6990 13264 26868 40957 19878 26732 30258 44347, R b94 6990 13168 26868 40957 19878 26732 30258 44347, R b95 6995 14225 26873 40957 19878 26732 30263 43184]

def r9v1 : List Row := r9v1c0 ++ r9v1c1 ++ r9v1c2 ++ r9v1c3 ++ r9v1c4 ++ r9v1c5 ++ r9v1c6 ++ r9v1c7

theorem st6 : stepRows [bankOf r13v0] r9v0 a6 = r9v1 := by decide +kernel

def a7c0 : List (List GAct) := [[A 0 2 54144 [1,1,1,1,1,2,3,4,6,7,8,7,7,7,6,14,8,4,3,1,1,1,1,1], A 2 0 33664 [2,2,2,3,3,4,5,6,9,19,10,6,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 54064 [1,1,1,1,1,1,2,3,4,6,7,7,7,7,7,6,14,8,5,3,2,1,1], A 2 0 33744 [1,2,1,1,1,1,1,1,1,1,2,2,2,3,4,6,9,18,9,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 54048 [1,1,1,1,1,1,2,3,4,6,7,7,7,7,7,7,14,8,5,3,2,1], A 2 0 33728 [2,2,1,1,1,1,1,1,1,1,2,2,2,3,4,6,10,17,9,5,4,3,3,2,2,2,2,1,1,1,1,1,1]], [A 0 2 54032 [1,1,1,1,1,1,1,2,2,3,5,6,7,7,6,7,7,16,10,5,3,2,1], A 2 0 33648 [2,3,1,1,1,1,1,1,1,2,2,3,4,5,9,19,10,7,5,4,3,3,2,2,2,2]], [A 0 2 54000 [2,1,1,1,1,1,1,2,3,4,5,6,7,7,7,7,8,14,9,5,3,1], A 2 0 33584 [3,3,1,1,1,1,1,1,2,2,3,4,6,10,19,10,7,5,4,3,3,3,3]], [], [], [], [], [], [], []]

def a7c1 : List (List GAct) := [[], [], [A 1 5 26704 [3,3,2,1,1,1,1,1,1,1,2,2,4,7,11,17,14,11,8,5]], [A 1 5 26672 [3,3,2,2,1,1,1,1,1,2,3,5,8,12,18,13,10,7,3]], [A 1 5 26640 [4,3,2,2,1,1,1,1,1,2,3,5,9,13,16,13,10,7,2]], [A 1 5 26624 [4,3,2,2,1,1,1,1,1,2,3,4,8,12,17,13,10,7,4]], [A 1 5 26544 [4,3,2,2,1,1,1,1,1,1,1,2,3,5,9,15,15,12,9,6,2]], [A 1 5 26544 [4,3,2,2,2,1,1,1,1,1,2,3,5,9,17,14,12,9,6,1]], [A 1 5 26480 [4,3,2,2,2,1,1,1,1,1,1,2,3,5,9,19,14,11,8,5,1]], [A 1 3 66576 [4,3,2,2,2,1,1,1,1,1,1,1,2,5,45,13,7,4]], [], []]

def a7c2 : List (List GAct) := [[A 0 2 54032 [7,5,4,3,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,7,16,15,10,1], A 1 5 26240 [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,4,7,14,14,12,10,6,4], A 2 6 58336 [7,7,13,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,6,6], A 2 0 33040 [13,6,3,1,1,1,1,1,2,4,12,25,22,4]], [A 0 4 20480 [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,4,7,8,14,19,10,5,4,1], A 1 5 26208 [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,5,9,18,13,11,7,5,2]], [A 0 4 20544 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,7,8,16,15,8,5,4,1], A 1 5 26128 [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,9,17,12,11,7,5,3]], [A 0 4 20592 [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,6,7,10,21,11,6,4,3], A 1 5 26048 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,9,16,12,10,7,5,3,1]], [A 0 4 20656 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,6,7,15,16,9,5,4,2], A 1 5 25968 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,9,15,12,10,7,4,3,2]], [A 0 4 20704 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,6,7,13,18,9,6,4,3], A 1 5 25936 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,12,13,11,9,6,4,3,2]], [A 0 4 20752 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,6,7,16,14,8,5,3,2,1], A 1 5 25888 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,10,15,12,10,6,5,3,2,1]], [A 0 4 20800 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,6,6,14,16,8,5,4,3,2], A 1 5 25856 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,17,11,10,7,5,3,3,2]], [A 0 4 20848 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,6,6,17,13,7,4,3,2,2,1], A 1 5 25808 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,13,13,11,9,6,4,3,2,2]], [A 0 4 20880 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,6,6,17,12,7,4,3,2,2,2]], [A 0 4 20896 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,6,6,17,12,7,5,3,2,2,1,1]], [A 0 4 20912 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,6,6,17,12,7,4,3,2,2,1,1,1], A 1 5 25808 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,10,13,11,10,6,4,3,2,2,2]]]

def a7c3 : List (List GAct) := [[A 0 2 55584 [4,4,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,5,9,6,6,6,5,5,5,2], A 0 4 20928 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,6,30,11,6,4,3,2,2,1,1,1,1], A 1 5 25792 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,20,10,10,7,5,3,2,2,2,1], A 2 0 33248 [20,11,3,2,1,1,2,11,13,15,17]], [A 0 4 20928 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,6,6,6,19,10,6,4,3,2,1,1,1,1,1,1], A 1 5 25824 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,12,10,10,6,4,3,3,2,2,1]], [A 0 4 20912 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,6,7,18,10,6,4,3,2,2,1,1,1,1,1,1], A 1 5 25856 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,18,10,10,7,4,3,3,2,2,1]], [A 0 7 70160 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,6,29,10,6,4,3,2,2,1,1,1,1,1,1,1], A 1 5 25872 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,18,10,10,6,5,3,3,2,2,1], A 1 6 57200 [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,16,9,8,7,6,5,4,3]], [A 0 7 70240 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,31,10,7,4,3,2,2,2,1,1,1,1,1,1], A 1 5 25888 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,15,9,10,7,4,3,3,2,2,1,1], A 1 6 57264 [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,15,8,8,7,6,5,5,3]], [A 0 7 70368 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,27,9,6,4,3,2,2,2,1,1,1,1,1,1,1], A 1 5 25952 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,15,9,9,7,5,3,3,2,2,1,1], A 1 6 57312 [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,14,8,8,7,6,5,4,4,1]], [A 0 7 70464 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,5,30,10,6,4,3,3,2,1,1,1,1,1,1,1,1,1], A 1 5 25984 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,16,9,9,7,5,3,3,2,2,1,1], A 1 6 57376 [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,8,8,7,7,7,6,5,4,4,1]], [A 0 7 70608 [1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,11,21,9,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1], A 1 5 26032 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,5,13,9,9,7,5,3,3,2,2,1,1], A 1 6 57424 [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,12,7,7,7,6,5,4,4,3]], [A 0 7 70720 [1,1,1,1,1,1,1,1,2,2,2,3,4,5,9,25,8,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1], A 1 5 26064 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,12,8,9,7,5,3,3,2,2,1,1,1], A 1 6 57488 [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,12,7,7,6,6,5,4,4,3,1]], [A 0 7 70896 [1,1,1,1,1,1,1,2,2,3,3,4,6,12,20,8,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1], A 1 5 26144 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,12,8,9,7,5,3,3,2,2,1,1,1], A 1 6 57520 [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,6,7,6,6,6,6,5,5,4,3,2]], [A 0 2 56032 [4,4,4,4,4,4,4,4,4,4,4,10,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,2], A 0 7 71040 [1,1,1,1,1,1,2,2,3,4,5,7,28,7,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 1 5 26208 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,12,8,9,7,5,3,3,2,2,1,1,1], A 2 0 33280 [20,18,6,1,2,1,1,2,3,4,7,10,14,7]], [A 0 2 55968 [4,4,4,4,5,5,5,5,5,5,8,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3], A 0 7 71216 [1,1,1,1,2,2,3,3,5,7,13,19,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 1 5 26272 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,12,7,8,8,5,4,3,2,2,1,1,1], A 2 0 33248 [20,19,7,3,1,2,3,4,7,10,14,6]]]

def a7c4 : List (List GAct) := [[A 0 7 71216 [1,1,1,2,2,3,3,4,6,10,25,6,5,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 1 5 26224 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,6,12,7,8,7,5,4,3,2,2,1,1,1,1], A 1 6 57664 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,11,5,5,5,5,5,4,4,3,3,2,2], A 2 0 33232 [13,10,7,5,4,3,2,2,1,2,1,1,2,4,8,13,17,1]], [A 1 5 26128 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,13,6,7,7,5,4,3,2,2,1,1,1,1,1,1], A 1 6 57696 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,11,4,4,5,4,4,4,4,4,3,3,2,2], A 2 0 33200 [13,10,8,6,4,4,2,3,1,2,4,7,13,17,2]], [A 1 5 26016 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,11,5,6,7,5,4,3,2,2,1,1,1,1,1,1,1,1], A 1 6 57744 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,11,4,4,4,4,4,4,4,3,3,3,2,2,2], A 2 0 33168 [14,11,8,6,5,4,4,2,4,8,14,16]], [A 1 5 25952 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,8,13,5,6,6,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25872 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,5,6,10,9,4,5,6,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25824 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,7,13,6,4,5,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25792 [1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,7,12,6,5,4,4,5,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25744 [1,1,1,1,1,1,1,2,2,2,3,4,5,7,12,8,5,3,4,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25712 [1,1,1,1,1,1,1,2,2,3,3,4,6,9,13,4,4,3,3,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25696 [1,1,1,1,1,1,2,2,3,4,5,7,12,9,3,4,3,2,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25696 [1,1,1,1,2,2,2,3,4,5,8,14,6,3,2,3,2,2,2,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25680 [1,1,1,2,2,3,3,4,6,9,14,4,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a7c5 : List (List GAct) := [[A 1 5 25696 [1,1,2,2,3,3,5,7,11,12,2,2,2,2,2,1,2,2,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25712 [1,2,2,2,3,4,6,9,15,4,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25728 [2,2,3,4,5,7,12,11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 25936 [2,3,4,5,8,13,11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,2,1,2,1,1,2,2,2,2,2,2,1]], [A 1 5 25984 [3,4,5,7,12,14,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,1]], [A 1 3 66384 [2,3,4,6,9,16,25,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 1 3 66384 [3,4,5,8,13,33,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 1 3 66384 [3,4,6,9,16,28,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 1 3 66384 [3,4,6,10,18,26,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 3 66400 [3,5,7,12,25,15,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2], A 1 6 55872 [8,11,17,10,3,2,2,2,2,2,2,2,2,1,1,1,2,1,1,1,2,2,3,4,5,6,1]], [A 1 3 66416 [4,5,8,14,37,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3], A 1 6 55824 [8,11,17,10,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,5,6]], [A 1 3 66416 [4,6,9,17,33,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1], A 1 5 26608 [8,11,18,9,3,2,2,2,3,3,2,2,2,1,1,1,1,1,1,1,1,2,2,3,4,5,5]]]

def a7c6 : List (List GAct) := [[A 1 3 66432 [4,6,10,19,30,4,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2], A 1 5 26672 [8,12,19,7,3,2,2,3,3,3,2,2,2,1,1,1,1,1,1,1,1,2,2,3,4,5,4]], [A 1 3 66448 [4,6,10,19,31,4,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2], A 2 0 32640 [14,17,25,10,3,2,1,1,1,1,1,2,4,7,7]], [A 1 3 66432 [4,6,10,20,30,4,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3], A 2 0 32640 [13,16,24,12,4,2,1,1,1,1,1,1,2,4,8,5]], [A 1 3 66464 [5,7,13,29,17,4,2,1,1,1,1,1,1,1,2,2,2,3,3], A 2 0 32640 [13,16,24,13,4,2,1,1,1,1,1,1,2,4,8,4]], [A 1 3 66464 [5,8,14,45,4,2,1,1,1,1,1,2,2,2,3,3,1], A 2 0 32656 [13,16,24,13,5,2,1,1,1,1,1,1,2,4,8,3]], [A 0 7 69504 [3,5,8,14,42,5,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 3 66464 [5,8,14,45,4,2,1,1,1,1,1,1,2,2,2,3,3], A 2 0 32656 [12,15,23,15,5,3,1,1,1,1,1,1,2,4,7,4]], [A 0 7 69536 [3,5,8,15,42,5,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 3 66464 [5,8,15,45,4,2,1,1,1,1,1,1,1,2,2,3,3], A 2 0 32672 [12,15,23,16,5,3,1,1,1,1,1,1,2,4,8,2]], [A 0 7 69600 [4,6,10,21,33,5,2,1,1,1,1,1,1,1,1,1,1,2,2,1], A 1 3 66480 [5,8,15,45,5,2,1,1,1,1,1,1,2,2,3,3], A 2 0 32688 [12,15,23,16,6,3,1,1,1,1,1,2,3,6,5]], [A 0 7 69648 [4,6,11,24,29,5,2,1,1,1,1,1,1,1,1,1,2,2,2], A 1 3 66480 [5,8,15,46,5,2,1,1,1,1,1,2,2,3,3], A 2 0 32688 [11,14,22,18,7,3,2,1,1,1,2,3,5,6]], [A 0 4 20176 [4,6,11,17,27,12,4,2,1,1,1,1,1,1,1,2,2,2], A 1 3 66480 [5,8,16,45,5,2,1,1,1,1,1,1,2,2,3,2], A 2 0 32720 [12,16,25,14,6,3,2,1,1,1,2,3,5,5]], [A 0 4 20128 [4,6,11,17,27,12,4,2,1,1,1,1,1,1,1,1,2,2,1], A 1 3 66480 [5,8,16,45,5,3,1,1,1,1,1,1,2,2,3,1], A 2 0 32752 [11,14,22,18,7,4,2,1,1,1,1,1,2,4,7]], [A 0 4 20064 [4,7,13,18,34,5,2,2,1,1,1,1,1,1,2,2,1], A 2 0 32784 [11,14,21,19,7,4,2,1,1,1,1,1,2,3,6,2]]]

def a7c7 : List (List GAct) := [[A 0 4 20016 [4,7,13,18,34,6,2,1,1,1,1,1,1,1,2,2,1], A 2 0 32800 [10,13,19,22,8,4,3,2,1,1,1,2,4,6]], [A 0 4 19936 [4,7,14,19,33,6,2,1,1,1,1,1,1,2,2,1], A 2 0 32848 [9,11,16,26,9,5,3,2,1,1,1,1,2,4,5]], [A 0 4 19920 [4,7,14,19,33,6,3,1,1,1,1,1,1,2,2], A 2 0 32896 [8,10,14,26,11,6,3,2,2,1,1,1,1,2,4,4]], [A 2 0 32928 [7,9,12,21,17,7,4,3,2,1,1,1,1,2,4,4]], [A 2 6 56256 [9,18,29,13,6,4,2,2,1,1,1,1,1,3,5]], [A 2 0 33040 [6,7,9,14,25,10,5,3,3,2,1,1,1,1,2,4,2]], [A 2 6 56384 [7,14,30,15,7,5,3,2,2,1,1,1,1,2,4,1]], [A 2 0 33184 [4,5,6,8,12,24,10,6,4,3,2,1,1,1,1,1,1,2,4]], [A 2 6 56528 [5,9,22,24,10,5,4,3,2,2,1,1,1,1,1,2,3]], [A 2 0 33344 [3,3,4,4,5,7,12,22,9,6,4,3,2,2,1,1,1,1,1,1,2,2]], [A 2 0 33440 [2,2,2,2,3,3,4,5,8,15,16,8,5,4,3,2,2,1,1,1,1,1,1,1,2,1]], [A 2 6 56816 [3,4,8,20,22,10,6,4,3,2,2,2,1,1,1,1,1,1,1,1,2]]]

def a7 : List (List GAct) := a7c0 ++ a7c1 ++ a7c2 ++ a7c3 ++ a7c4 ++ a7c5 ++ a7c6 ++ a7c7

def r10v1c0 : List Row := [R b0 33664 39610 54144 66342 19878 26732 55653 69732, R b1 33744 39620 54064 66352 19878 26732 55653 69742, R b2 33728 39620 54048 66352 19878 26732 55653 69742, R b3 33648 39630 54032 66362 19878 26732 55653 69752, R b4 33584 39635 54000 66367 19878 26732 55653 69757, R b5 32385 39650 52263 66382 19878 26732 55653 69772, R b6 32385 39665 52263 66397 19878 26732 55653 69787, R b7 32385 39680 52263 66412 19878 26732 55653 69802, R b8 32385 39695 52263 66427 19878 26732 55653 69817, R b9 32385 39720 52263 66452 19878 26732 55653 69842, R b10 32385 39745 52263 66477 19878 26732 55653 69867, R b11 32385 39770 52263 66502 19878 26732 55653 69892]

def r10v1c1 : List Row := [R b12 32385 39790 52263 66522 19878 26732 55653 69912, R b13 32385 39825 52263 66557 19878 26732 55653 69947, R b14 32385 39855 52263 66587 19878 26704 55653 69977, R b15 32385 39885 52263 66617 19878 26672 55653 70007, R b16 32385 39915 52263 66647 19878 26640 55653 70037, R b17 32385 39955 52263 66687 19878 26624 55653 70077, R b18 32385 39990 52263 66722 19878 26544 55653 70112, R b19 32385 40030 52263 66762 19878 26544 55653 70152, R b20 32385 40065 52263 66797 19878 26480 55653 70187, R b21 32385 40110 52263 66576 19878 26732 55653 70232, R b22 32385 40150 52263 66882 19878 26732 55653 70272, R b23 32385 40195 52263 66927 19878 26732 55653 70317]

def r10v1c2 : List Row := [R b24 33040 40235 54032 66967 19878 26240 58336 70357, R b25 32385 40285 52263 67017 20480 26208 55653 70407, R b26 32385 40335 52263 67067 20544 26128 55653 70457, R b27 32385 40385 52263 67117 20592 26048 55653 70507, R b28 32385 40430 52263 67162 20656 25968 55653 70552, R b29 32385 40485 52263 67217 20704 25936 55653 70607, R b30 32385 40540 52263 67272 20752 25888 55653 70662, R b31 32385 40595 52263 67327 20800 25856 55653 70717, R b32 32385 40645 52263 67377 20848 25808 55653 70767, R b33 32385 40700 52263 67432 20880 26732 55653 70822, R b34 32385 40760 52263 67492 20896 26732 55653 70882, R b35 32385 40820 52263 67552 20912 25808 55653 70942]

def r10v1c3 : List Row := [R b36 33248 40875 55584 67607 20928 25792 55653 70997, R b37 32385 40940 52263 67672 20928 25824 55653 71062, R b38 32385 41005 52263 67737 20912 25856 55653 71127, R b39 32385 41065 52263 67797 19878 25872 57200 70160, R b40 32385 41125 52263 67857 19878 25888 57264 70240, R b41 32385 41195 52263 67927 19878 25952 57312 70368, R b42 32385 41260 52263 67992 19878 25984 57376 70464, R b43 32385 41330 52263 68062 19878 26032 57424 70608, R b44 32385 41395 52263 68127 19878 26064 57488 70720, R b45 32385 41470 52263 68202 19878 26144 57520 70896, R b46 33280 41540 56032 68272 19878 26208 55653 71040, R b47 33248 41610 55968 68342 19878 26272 55653 71216]

def r10v1c4 : List Row := [R b48 33232 41610 52263 68342 19878 26224 57664 71216, R b49 33200 41545 52263 68277 19878 26128 57696 71667, R b50 33168 41470 52263 68202 19878 26016 57744 71592, R b51 32385 41400 52263 68132 19878 25952 55653 71522, R b52 32385 41330 52263 68062 19878 25872 55653 71452, R b53 32385 41265 52263 67997 19878 25824 55653 71387, R b54 32385 41200 52263 67932 19878 25792 55653 71322, R b55 32385 41130 52263 67862 19878 25744 55653 71252, R b56 32385 41065 52263 67797 19878 25712 55653 71187, R b57 32385 41005 52263 67737 19878 25696 55653 71127, R b58 32385 40945 52263 67677 19878 25696 55653 71067, R b59 32385 40880 52263 67612 19878 25680 55653 71002]

def r10v1c5 : List Row := [R b60 32385 40820 52263 67552 19878 25696 55653 70942, R b61 32385 40765 52263 67497 19878 25712 55653 70887, R b62 32385 40705 52263 67437 19878 25728 55653 70827, R b63 32385 40650 52263 67382 19878 25936 55653 70772, R b64 32385 40590 52263 67322 19878 25984 55653 70712, R b65 32385 40540 52263 66384 19878 26732 55653 70662, R b66 32385 40485 52263 66384 19878 26732 55653 70607, R b67 32385 40435 52263 66384 19878 26732 55653 70557, R b68 32385 40380 52263 66384 19878 26732 55653 70502, R b69 32385 40335 52263 66400 19878 26732 55872 70457, R b70 32385 40290 52263 66416 19878 26732 55824 70412, R b71 32385 40240 52263 66416 19878 26608 55653 70362]

def r10v1c6 : List Row := [R b72 32385 40195 52263 66432 19878 26672 55653 70317, R b73 32640 40155 52263 66448 19878 26732 55653 70277, R b74 32640 40110 52263 66432 19878 26732 55653 70232, R b75 32640 40070 52263 66464 19878 26732 55653 70192, R b76 32656 40025 52263 66464 19878 26732 55653 70147, R b77 32656 39990 52263 66464 19878 26732 55653 69504, R b78 32672 39955 52263 66464 19878 26732 55653 69536, R b79 32688 39920 52263 66480 19878 26732 55653 69600, R b80 32688 39885 52263 66480 19878 26732 55653 69648, R b81 32720 39855 52263 66480 20176 26732 55653 69977, R b82 32752 39825 52263 66480 20128 26732 55653 69947, R b83 32784 39795 52263 66527 20064 26732 55653 69917]

def r10v1c7 : List Row := [R b84 32800 39765 52263 66497 20016 26732 55653 69887, R b85 32848 39745 52263 66477 19936 26732 55653 69867, R b86 32896 39720 52263 66452 19920 26732 55653 69842, R b87 32928 39700 52263 66432 19878 26732 55653 69822, R b88 32385 39680 52263 66412 19878 26732 56256 69802, R b89 33040 39665 52263 66397 19878 26732 55653 69787, R b90 32385 39650 52263 66382 19878 26732 56384 69772, R b91 33184 39640 52263 66372 19878 26732 55653 69762, R b92 32385 39625 52263 66357 19878 26732 56528 69747, R b93 33344 39620 52263 66352 19878 26732 55653 69742, R b94 33440 39620 52263 66352 19878 26732 55653 69742, R b95 32385 39615 52263 66347 19878 26732 56816 69737]

def r10v1 : List Row := r10v1c0 ++ r10v1c1 ++ r10v1c2 ++ r10v1c3 ++ r10v1c4 ++ r10v1c5 ++ r10v1c6 ++ r10v1c7

theorem st7 : stepRows [bankOf r6v1, bankOf r12v0, bankOf r16v0] r10v0 a7 = r10v1 := by decide +kernel

def a8c0 : List (List GAct) := [[A 0 2 34656 [2,4,6,13,16,21,13,7,4,2,2,1,1,1,1,1,1], A 1 7 36064 [21,19,5,2,1]], [A 0 2 34720 [2,4,5,10,15,21,15,8,4,3,2,1,1,1,1,1,1,1], A 0 4 26816 [1,1,1,1,1,2,4,7,11,11,10,11,13,9,5,3,2,1,1,1], A 1 7 36208 [24,18,5,1]], [A 0 2 34864 [1,1,2,5,6,15,15,18,12,6,4,2,2,1,1,1,1,1,1,1], A 0 4 26816 [1,1,1,1,1,1,2,4,8,11,11,12,13,11,7,5,3,2,1], A 1 7 36208 [24,14,6,2,1,1]], [A 0 2 34960 [1,1,2,4,4,9,15,18,15,9,5,3,2,1,1,1,1,1,1,1,1], A 0 4 26816 [1,1,1,1,1,1,2,3,6,10,12,11,12,13,9,6,3,2,1], A 1 7 36208 [24,14,6,2,1,1]], [A 0 2 35072 [1,1,1,2,4,4,9,14,17,15,9,5,3,2,1,1,1,1,1,1,1,1,1], A 0 4 26848 [1,1,1,1,1,1,1,2,3,6,10,11,12,13,13,8,5,3,2,1], A 1 7 36160 [24,14,6,2,1,1]], [A 0 2 35152 [1,1,1,1,2,4,3,7,16,15,15,10,5,3,2,2,1,1,1,1,1,1,1,1], A 0 4 26848 [2,1,1,1,1,1,1,2,4,7,10,11,13,15,11,7,5,3], A 1 7 36160 [24,14,6,2,1,1]], [A 0 2 35232 [1,1,1,1,1,2,4,3,7,15,14,15,10,5,3,2,2,1,1,1,1,1,1,1,1,1], A 0 4 26880 [2,1,1,1,1,1,1,1,2,4,7,10,11,13,15,11,7,4,3], A 1 7 36128 [23,14,6,3,1,1]], [A 0 2 35312 [1,1,1,1,1,1,2,3,1,3,8,13,13,15,10,6,3,2,2,1,1,1,1,1,1,1,1,1], A 0 4 26880 [2,1,1,1,1,1,1,1,2,3,6,9,11,14,16,11,8,5,2], A 1 7 36096 [22,14,7,3,1,1]], [A 0 2 35392 [1,1,1,1,1,1,1,2,2,1,1,2,6,15,12,15,10,6,3,2,2,1,1,1,1,1,1,1,1,1,1], A 0 4 26896 [2,2,1,1,1,1,1,1,2,3,6,9,12,15,15,11,7,5,1], A 1 7 36064 [22,14,7,3,1,1]], [A 0 2 35440 [1,1,1,1,1,1,1,1,2,1,1,1,1,2,6,14,11,15,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1], A 0 4 26928 [3,2,1,1,1,1,1,1,2,3,6,9,11,15,15,11,7,5,1], A 1 7 36032 [21,14,7,3,2,1]], [A 0 2 35472 [1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,6,13,10,15,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1], A 0 4 26960 [3,2,1,1,1,1,1,1,1,1,2,4,7,10,12,16,13,9,6,4], A 1 7 36000 [20,14,8,3,2,1]], [A 0 2 35504 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,11,10,15,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1], A 0 4 26976 [3,2,2,1,1,1,1,1,2,2,4,7,10,13,17,13,9,5,2], A 1 7 35968 [19,14,8,4,2,1]]]

def a8c1 : List (List GAct) := [[A 0 2 35552 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,10,9,15,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27008 [3,3,2,1,1,1,1,1,2,2,4,7,11,16,16,12,8,5], A 1 7 35904 [18,14,8,4,2,1,1]], [A 0 2 35552 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,9,8,14,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27024 [4,2,2,1,1,1,1,1,1,2,2,4,7,11,17,15,11,8,5], A 1 7 35888 [17,14,8,5,2,1,1]], [A 0 2 35552 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,8,8,14,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27072 [4,3,2,1,1,1,1,1,1,2,2,4,7,11,17,15,11,8,4], A 1 7 35840 [15,14,9,5,3,1,1]], [A 0 2 35568 [1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,10,3,7,14,12,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27104 [4,3,2,2,1,1,1,1,2,2,3,6,10,16,16,12,8,6], A 1 7 35776 [14,13,10,5,3,2,1]], [A 0 2 35584 [1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,3,10,4,10,15,8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27136 [4,3,2,2,1,1,1,1,1,2,3,5,9,12,17,14,10,7,1], A 1 7 35712 [13,13,10,6,3,2,1]], [A 0 2 35568 [1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,7,7,6,14,11,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27168 [4,3,3,2,1,1,1,1,1,2,3,5,9,14,16,13,10,6,1], A 1 7 35680 [11,12,10,7,4,2,1,1]], [A 0 2 35552 [1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,6,8,6,14,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27232 [4,3,3,2,1,1,1,1,1,1,1,2,2,5,9,15,16,12,9,6,1], A 1 7 35600 [10,11,10,7,5,2,1,1,1]], [A 0 2 35536 [1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,5,9,6,14,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27248 [5,3,3,2,1,1,1,1,1,1,2,4,6,10,19,14,11,8,3], A 1 7 35552 [8,10,10,8,5,3,2,1,1]], [A 0 2 35520 [1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,4,8,2,6,15,10,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27312 [5,3,3,2,2,1,1,1,1,1,2,3,5,9,19,14,11,8,5], A 1 7 35472 [6,9,10,8,6,4,2,1,1,1]], [A 0 2 35472 [1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,4,7,3,5,14,11,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27344 [5,4,3,2,2,1,1,1,1,1,2,4,6,11,18,13,11,8,2], A 1 7 35424 [4,7,9,9,7,5,3,2,1,1]], [A 0 2 35456 [1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,3,6,5,5,14,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27424 [5,4,3,2,2,1,1,1,1,1,1,2,3,5,10,19,13,11,8,3], A 1 7 35328 [2,4,6,8,8,7,5,3,2,1,1,1]], [A 0 2 35408 [1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,4,7,2,6,16,9,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 4 27456 [5,4,3,2,2,1,1,1,1,1,1,1,2,4,7,14,15,13,10,7,1], A 1 7 35328 [1,2,4,6,8,8,7,5,4,2,1]]]

def a8c2 : List (List GAct) := [[A 0 4 27520 [5,4,3,2,2,2,1,1,1,1,1,1,2,4,7,16,14,12,8,6,3], A 1 7 35328 [1,2,4,7,9,9,7,5,3,1]], [A 0 4 27568 [5,4,3,2,2,2,1,1,1,1,1,1,1,2,4,8,19,13,11,7,6,1], A 1 7 35344 [1,2,5,8,10,9,7,5,1]], [A 0 4 27632 [5,4,3,2,2,2,1,1,1,1,1,1,1,1,3,4,9,18,13,10,7,5,1], A 1 7 35328 [1,2,5,8,10,10,7,5]], [A 0 4 27696 [5,4,3,3,2,2,1,1,1,1,1,1,1,1,3,4,9,17,13,10,6,5,2], A 1 7 35328 [1,2,5,9,11,10,7,3]], [A 0 4 27760 [5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,3,5,11,15,12,9,6,5,2], A 1 7 35312 [1,3,6,10,12,10,6]], [A 0 4 27824 [5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,5,10,15,12,9,6,5,4], A 1 7 35296 [1,3,7,11,12,10,4]], [A 0 4 27888 [5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,2,5,10,14,12,9,6,5,4], A 1 7 35280 [1,3,7,12,13,10,2]], [A 0 4 27968 [5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,4,9,15,12,8,6,4,4,2], A 1 7 35248 [1,3,8,13,14,9]], [A 0 4 28048 [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,13,12,10,7,5,4,4,3], A 1 7 35200 [1,3,8,13,14,9]], [A 0 4 28112 [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,15,12,8,5,4,4,3,3], A 1 7 35168 [1,3,8,14,15,7]], [A 0 4 28192 [4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,10,13,11,7,5,4,3,3,3,2]], [A 0 4 28272 [4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,11,12,10,7,4,3,3,3,3,3,1]]]

def a8c3 : List (List GAct) := [[A 0 4 28336 [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,13,10,7,4,3,3,2,2,2,2,2,2]], [A 0 4 28400 [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,16,10,6,5,3,3,2,2,2,2,2,2,2]], [A 0 4 28464 [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,13,10,6,4,3,2,2,2,1,1,1,1,1,1,1,2,2,1]], [A 0 4 28544 [2,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,10,8,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28544 [2,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,13,9,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28464 [2,3,3,3,2,2,2,2,2,2,2,2,2,2,2,3,1,1,2,15,9,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28416 [2,3,4,2,2,2,2,2,2,3,3,3,3,3,1,1,2,15,9,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28352 [2,3,4,2,2,2,2,2,3,3,4,3,3,1,1,1,2,15,9,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28304 [2,3,4,2,2,2,2,2,3,4,4,3,3,1,2,3,13,8,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28224 [2,3,4,2,2,2,2,2,3,4,4,3,3,1,2,3,13,8,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28160 [2,3,4,2,2,2,2,2,3,4,4,4,2,1,2,3,13,8,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28096 [2,3,4,2,2,2,2,2,3,4,4,4,2,2,2,3,12,8,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]]]

def a8c4 : List (List GAct) := [[A 0 4 28080 [2,3,4,2,2,2,3,3,3,4,4,4,2,3,5,9,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 4 28096 [3,4,4,3,3,3,4,5,5,2,3,5,11,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 4 28128 [3,4,4,3,4,4,6,6,4,6,11,6,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 4 28144 [3,4,4,4,4,5,7,5,6,13,6,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 4 28144 [3,5,4,5,5,8,6,8,11,5,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 4 28144 [3,5,5,5,7,8,7,15,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 33552 [4,6,5,6,8,7,11,14,4,2,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 4 28144 [4,6,6,7,9,9,14,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 4 28128 [4,6,6,8,10,12,7,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 4 28112 [4,6,7,8,10,15,5,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 4 28080 [5,6,7,9,9,14,5,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 0 4 28064 [5,6,7,9,10,12,4,4,4,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]]]

def a8c5 : List (List GAct) := [[A 0 4 28048 [5,6,7,9,11,11,4,4,4,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 0 7 34752 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,6,5,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33856 [5,7,10,14,27,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 0 4 27984 [6,7,8,11,14,5,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2], A 1 7 34512 [1,1,1,1,1,1,2,2,2,16,7,6,5,2]], [A 0 4 27936 [6,7,9,12,13,4,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3], A 1 7 34496 [1,1,1,1,1,1,2,2,2,16,7,5,5,3]], [A 0 4 27904 [6,7,9,12,12,4,3,3,3,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4], A 1 7 34480 [1,1,1,1,1,2,2,2,3,14,7,5,4,4]], [A 0 4 27856 [6,7,9,13,11,4,3,3,3,2,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4], A 1 7 34464 [1,1,1,1,1,1,2,2,3,15,6,5,4,4,1]], [A 0 4 27808 [6,7,9,13,11,3,2,2,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,1], A 1 7 34464 [1,1,1,1,1,2,2,2,3,14,6,5,4,3,2]], [A 0 4 27728 [6,8,10,16,7,3,2,2,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2], A 1 7 34496 [1,1,1,1,2,2,2,3,4,12,5,4,4,3,3]], [A 0 4 27680 [6,8,11,17,6,2,2,3,3,3,2,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3], A 1 7 34480 [1,1,1,1,1,2,2,3,3,13,5,4,4,3,3,1]], [A 0 4 27632 [6,8,11,17,5,2,2,2,2,3,2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3], A 1 7 34496 [1,1,1,1,2,2,2,3,4,12,5,4,3,3,3,1]], [A 0 4 27568 [6,8,11,17,5,2,2,2,2,3,3,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3], A 1 7 34512 [1,1,1,1,2,2,3,3,4,11,4,4,3,3,3,2]], [A 0 4 27504 [6,8,12,16,5,2,2,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4], A 1 7 34528 [1,1,1,1,2,2,3,3,4,11,4,3,3,3,3,2,1]]]

def a8c6 : List (List GAct) := [[A 0 4 27456 [6,9,13,15,5,2,2,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4], A 1 7 34528 [1,1,1,1,2,2,3,4,5,9,4,3,3,3,2,2,2]], [A 0 4 27392 [6,9,13,14,5,3,2,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4], A 1 7 34544 [1,1,1,1,2,2,3,4,5,9,3,3,3,2,2,2,2,2]], [A 0 4 27344 [6,9,14,14,5,2,3,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4], A 1 7 34544 [1,1,1,1,2,2,3,4,5,9,3,2,2,2,2,2,2,2,2]], [A 0 2 33840 [9,16,26,19,5,2,1,1,1,1,1,2,2,3,4,3], A 0 4 27264 [7,10,15,12,4,2,3,3,4,4,3,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,5], A 1 7 34592 [1,1,1,1,2,2,3,4,5,10,2,2,2,2,2,2,2,2,2]], [A 0 2 33856 [10,17,44,4,2,1,1,1,1,1,2,2,3,4,3], A 0 4 27248 [6,9,14,13,5,3,3,4,4,4,3,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,4], A 1 7 34560 [1,1,1,2,2,3,4,5,10,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33872 [10,17,29,14,5,2,1,1,1,1,1,1,2,2,3,5,1], A 0 4 27152 [7,10,16,11,5,3,4,4,4,4,3,2,1,1,2,1,1,1,1,2,2,3,4,4], A 1 7 34624 [1,1,1,2,2,3,4,5,6,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33872 [10,17,29,14,6,2,1,1,1,1,1,2,2,3,5,1], A 0 4 27136 [6,9,15,13,5,3,4,4,4,4,3,3,2,1,1,1,1,1,1,1,1,2,2,3,4,2], A 1 7 34608 [1,1,1,2,2,3,4,5,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33872 [10,18,29,14,6,2,1,1,1,1,1,2,2,3,5], A 0 4 27088 [6,9,15,13,5,3,4,5,5,4,3,2,2,1,1,1,1,1,1,1,2,2,3,4,2], A 1 7 34640 [1,1,2,2,3,4,5,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33888 [10,18,29,14,6,2,2,1,1,1,1,2,3,4,2], A 0 4 27072 [6,9,15,12,6,3,4,5,5,5,3,2,2,1,1,1,1,1,1,1,1,2,3,4,2], A 1 7 34720 [2,3,4,5,7,10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33920 [9,17,29,16,6,3,1,1,1,1,1,1,2,3,5], A 0 4 27024 [6,9,15,12,6,4,5,5,5,4,3,3,1,1,1,1,1,1,1,1,1,2,3,4,1], A 1 7 34816 [4,5,6,8,9,3,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33936 [9,17,28,16,7,3,2,1,1,1,1,1,2,3,4], A 1 7 34912 [1,2,2,3,4,5,6,10,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 33968 [9,17,28,17,7,2,1,1,1,1,1,1,1,2,3,4], A 1 7 35008 [3,4,5,7,8,7,2,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a8c7 : List (List GAct) := [[A 0 2 34000 [9,17,28,17,7,3,1,1,1,1,1,1,1,2,3,3], A 1 7 35104 [5,6,8,10,6,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 34000 [8,16,27,19,8,3,2,1,1,1,1,1,1,2,4,1], A 1 7 35200 [7,8,10,10,3,1,1,1,1,1,1,1,1,1,1]], [A 0 2 34032 [8,16,27,19,9,3,2,1,1,1,1,1,2,3,2], A 1 7 35296 [8,10,16,4,2,1,1,1,1,1,1,1,1]], [A 0 2 34048 [8,15,26,20,10,4,2,1,1,1,1,1,2,4], A 1 7 35392 [10,12,14,4,1,1,1,1,1,1,1,1]], [A 0 2 34096 [7,14,24,22,11,4,2,2,1,1,1,1,2,3,1], A 1 7 35488 [12,14,11,4,1,1,1,1,1,1,1]], [A 0 2 34128 [7,13,23,23,12,5,2,1,1,1,1,1,2,3,1], A 1 7 35584 [13,16,10,3,1,1,1,1,1,1]], [A 0 2 34176 [6,12,19,26,13,6,3,2,1,1,1,1,2,3], A 1 7 35680 [15,22,5,2,1,1,1,1]], [A 0 2 34224 [5,10,21,26,13,7,3,2,1,1,1,1,2,3], A 1 7 35776 [16,21,5,2,1,1,1,1]], [A 0 2 34320 [5,9,21,26,14,7,3,2,1,1,1,1,1,2,2], A 1 7 35872 [18,20,5,2,1,1,1]], [A 0 2 34384 [4,7,15,21,20,12,5,3,2,1,1,1,1,2,1], A 1 7 35968 [19,20,5,2,1,1]], [A 0 2 34464 [4,7,14,19,21,11,6,3,2,2,1,1,1,1,1,2], A 0 4 26816 [1,1,2,3,6,11,12,10,9,11,11,7,4,2,1,1,1,1,1,1]], [A 0 2 34544 [3,7,11,15,23,14,8,4,2,2,1,1,1,1,1,1,1], A 0 4 26816 [1,1,1,2,3,6,11,12,9,9,11,11,7,4,3,1,1,1,1,1]]]

def a8 : List (List GAct) := a8c0 ++ a8c1 ++ a8c2 ++ a8c3 ++ a8c4 ++ a8c5 ++ a8c6 ++ a8c7

def r11v1c0 : List Row := [R b0 7000 14035 34656 47820 26731 33785 23215 36064, R b1 6990 14035 34720 47820 26816 33785 23205 36208, R b2 6990 14035 34864 47820 26816 33785 23205 36208, R b3 6980 14035 34960 47820 26816 33785 23195 36208, R b4 6975 14035 35072 47820 26848 33785 23190 36160, R b5 6960 14035 35152 47820 26848 33785 23175 36160, R b6 6945 14035 35232 47820 26880 33785 23160 36128, R b7 6930 14035 35312 47820 26880 33785 23145 36096, R b8 6915 14035 35392 47820 26896 33785 23130 36064, R b9 6890 14035 35440 47820 26928 33785 23105 36032, R b10 6865 14035 35472 47820 26960 33785 23080 36000, R b11 6840 14035 35504 47820 26976 33785 23055 35968]

def r11v1c1 : List Row := [R b12 6820 14035 35552 47820 27008 33785 23035 35904, R b13 6785 14035 35552 47820 27024 33785 23000 35888, R b14 6755 14035 35552 47820 27072 33785 22970 35840, R b15 6725 14035 35568 47820 27104 33785 22940 35776, R b16 6695 14035 35584 47820 27136 33785 22910 35712, R b17 6655 14035 35568 47820 27168 33785 22870 35680, R b18 6620 14035 35552 47820 27232 33785 22835 35600, R b19 6580 14035 35536 47820 27248 33785 22795 35552, R b20 6545 14035 35520 47820 27312 33785 22760 35472, R b21 6500 14035 35472 47820 27344 33785 22715 35424, R b22 6460 14035 35456 47820 27424 33785 22675 35328, R b23 6415 14035 35408 47820 27456 33785 22630 35328]

def r11v1c2 : List Row := [R b24 6375 14035 33106 47820 27520 33785 22590 35328, R b25 6325 14035 33056 47820 27568 33785 22540 35344, R b26 6275 14035 33006 47820 27632 33785 22490 35328, R b27 6225 14035 32956 47820 27696 33785 22440 35328, R b28 6180 14035 32911 47820 27760 33785 22395 35312, R b29 6125 14035 32856 47820 27824 33785 22340 35296, R b30 6070 14035 32801 47820 27888 33785 22285 35280, R b31 6015 14035 32746 47820 27968 33785 22230 35248, R b32 5965 14035 32696 47820 28048 33785 22180 35200, R b33 5910 14035 32641 47820 28112 33785 22125 35168, R b34 5850 14035 32581 47820 28192 33785 22065 37304, R b35 5790 14035 32521 47820 28272 33785 22005 37304]

def r11v1c3 : List Row := [R b36 5735 14035 32466 47820 28336 33785 21950 37304, R b37 5670 14035 32401 47820 28400 33785 21885 37304, R b38 5605 14035 32336 47820 28464 33785 21820 37304, R b39 5545 14035 32276 47820 28544 33785 21760 37304, R b40 5485 14035 32216 47820 28544 33785 21700 37304, R b41 5415 14035 32146 47820 28464 33785 21630 37304, R b42 5350 14035 32081 47820 28416 33785 21565 37304, R b43 5280 14035 32011 47820 28352 33785 21495 37304, R b44 5215 14035 31946 47820 28304 33785 21430 37304, R b45 5140 14035 31871 47820 28224 33785 21355 37304, R b46 5070 14035 31801 47820 28160 33785 21285 37304, R b47 5000 14035 31731 47820 28096 33785 21215 37304]

def r11v1c4 : List Row := [R b48 5000 14035 31731 47820 28080 33785 21215 37304, R b49 5065 14035 31796 47820 28096 33785 21280 37304, R b50 5140 14035 31871 47820 28128 33785 21355 37304, R b51 5210 14035 31941 47820 28144 33785 21425 37304, R b52 5280 14035 32011 47820 28144 33785 21495 37304, R b53 5345 14035 32076 47820 28144 33785 21560 37304, R b54 5410 14035 33552 47820 26731 33785 21625 37304, R b55 5480 14035 32211 47820 28144 33785 21695 37304, R b56 5545 14035 32276 47820 28128 33785 21760 37304, R b57 5605 14035 32336 47820 28112 33785 21820 37304, R b58 5665 14035 32396 47820 28080 33785 21880 37304, R b59 5730 14035 32461 47820 28064 33785 21945 37304]

def r11v1c5 : List Row := [R b60 5790 14035 32521 47820 28048 33785 22005 34752, R b61 5845 14035 33856 47820 26731 33785 22060 37304, R b62 5905 14035 32636 47820 27984 33785 22120 34512, R b63 5960 14035 32691 47820 27936 33785 22175 34496, R b64 6020 14035 32751 47820 27904 33785 22235 34480, R b65 6070 14035 32801 47820 27856 33785 22285 34464, R b66 6125 14035 32856 47820 27808 33785 22340 34464, R b67 6175 14035 32906 47820 27728 33785 22390 34496, R b68 6230 14035 32961 47820 27680 33785 22445 34480, R b69 6275 14035 33006 47820 27632 33785 22490 34496, R b70 6320 14035 33051 47820 27568 33785 22535 34512, R b71 6370 14035 33101 47820 27504 33785 22585 34528]

def r11v1c6 : List Row := [R b72 6415 14035 33146 47820 27456 33785 22630 34528, R b73 6455 14035 33186 47820 27392 33785 22670 34544, R b74 6500 14035 33231 47820 27344 33785 22715 34544, R b75 6540 14035 33840 47820 27264 33785 22755 34592, R b76 6585 14035 33856 47820 27248 33785 22800 34560, R b77 6620 14035 33872 47820 27152 33785 22835 34624, R b78 6655 14035 33872 47820 27136 33785 22870 34608, R b79 6690 14035 33872 47820 27088 33785 22905 34640, R b80 6725 14035 33888 47820 27072 33785 22940 34720, R b81 6755 14035 33920 47820 27024 33785 22970 34816, R b82 6785 14035 33936 47820 26731 33785 23000 34912, R b83 6815 14035 33968 47820 26731 33785 23030 35008]

def r11v1c7 : List Row := [R b84 6845 14035 34000 47820 26731 33785 23060 35104, R b85 6865 14035 34000 47820 26731 33785 23080 35200, R b86 6890 14035 34032 47820 26731 33785 23105 35296, R b87 6910 14035 34048 47820 26731 33785 23125 35392, R b88 6930 14035 34096 47820 26731 33785 23145 35488, R b89 6945 14035 34128 47820 26731 33785 23160 35584, R b90 6960 14035 34176 47820 26731 33785 23175 35680, R b91 6970 14035 34224 47820 26731 33785 23185 35776, R b92 6985 14035 34320 47820 26731 33785 23200 35872, R b93 6990 14035 34384 47820 26731 33785 23205 35968, R b94 6990 14035 34464 47820 26816 33785 23205 37304, R b95 6995 14035 34544 47820 26816 33785 23210 37304]

def r11v1 : List Row := r11v1c0 ++ r11v1c1 ++ r11v1c2 ++ r11v1c3 ++ r11v1c4 ++ r11v1c5 ++ r11v1c6 ++ r11v1c7

theorem st8 : stepRows [bankOf r9v1, bankOf r13v0] r11v0 a8 = r11v1 := by decide +kernel

def a9c0 : List (List GAct) := [[A 0 3 71136 [1,2,3,6,10,13,11,11,10,8,6,4,3,2,2,1,1,1,1]], [A 0 3 71104 [1,1,2,3,6,10,12,11,11,10,8,6,5,3,2,2,1,1,1]], [A 0 3 71040 [1,1,1,2,3,6,10,12,11,12,10,8,6,4,3,2,2,1,1]], [A 0 3 71040 [1,1,1,2,3,5,9,12,12,13,10,8,6,4,3,2,2,1,1]], [A 0 3 70976 [1,1,1,1,2,3,5,9,12,12,12,10,8,6,4,3,3,2,1]], [A 0 3 70944 [1,1,1,1,1,2,3,5,9,12,11,12,9,8,6,5,3,3,2,1], A 0 5 33776 [10,11,11,8,5,2,1,1,3,8,14,11,9,2]], [A 0 3 70896 [1,1,1,1,1,1,2,3,5,8,11,12,11,9,8,6,5,4,3,2,1], A 0 5 33744 [9,10,11,9,5,2,1,1,1,3,8,14,11,9,2]], [A 0 3 70880 [1,1,1,1,1,1,1,2,4,6,10,12,14,10,8,7,5,4,3,2,2], A 0 5 33696 [9,10,11,8,5,3,1,1,1,3,8,14,12,9,1]], [A 0 3 70832 [2,1,1,1,1,1,1,2,4,6,10,12,13,9,8,7,5,4,3,3,2], A 0 5 33648 [9,9,11,9,5,3,1,1,1,3,9,14,11,9,1]], [A 0 3 70800 [2,1,1,1,1,1,1,1,2,4,6,10,12,12,9,8,7,5,4,3,3,2], A 0 5 33632 [8,9,10,9,6,3,2,1,1,3,9,14,12,9]], [A 0 3 70768 [2,1,1,1,1,1,1,1,1,2,4,6,10,12,11,8,7,7,6,4,4,3,2], A 0 5 33584 [8,9,10,9,6,3,2,1,1,3,9,14,12,9]], [A 0 3 70736 [2,1,1,1,1,1,1,1,1,1,2,4,6,10,12,10,8,7,6,6,5,4,3,2], A 0 5 33552 [8,9,9,9,6,4,2,1,1,4,11,14,11,7]]]

def a9c1 : List (List GAct) := [[A 0 3 70688 [2,2,1,1,1,1,1,1,1,2,3,5,8,12,11,8,7,6,6,5,4,3,3,2], A 0 5 33504 [7,8,9,9,7,4,2,1,1,1,4,11,14,11,7]], [A 0 3 70672 [2,2,1,1,1,1,1,1,1,1,2,4,5,9,11,10,7,7,6,6,5,4,3,3,2], A 0 5 33472 [7,8,8,8,7,5,3,1,1,1,4,12,13,11,7]], [A 0 3 70608 [2,1,1,1,1,1,1,1,1,1,1,1,1,3,4,7,10,9,7,6,6,6,5,5,4,3,3,2,2], A 0 5 33440 [7,7,8,8,7,5,3,2,1,1,4,12,13,11,7]], [A 0 3 70576 [2,2,1,1,1,1,1,1,1,1,1,1,2,4,6,10,8,8,6,6,6,5,5,4,4,3,2,2,1], A 0 5 33392 [7,7,8,8,7,5,3,1,1,1,1,4,12,13,12,6]], [A 0 3 70528 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,6,9,7,7,5,5,5,5,5,4,4,3,3,3,2,2], A 0 6 49232 [8,7,7,7,7,5,3,2,1,1,2,7,14,13,10,2]], [A 0 3 70496 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,7,7,6,6,4,4,4,4,4,4,4,4,3,3,3,2,2,2], A 0 6 49248 [8,6,7,8,7,5,3,2,1,1,2,7,14,13,11,1]], [A 0 3 70416 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,7,6,5,4,4,3,3,3,4,4,4,4,3,3,3,3,2,2,2,2,1], A 0 6 49296 [8,6,7,8,6,5,4,2,1,1,2,8,14,13,10,1]], [A 0 3 70384 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,6,5,4,3,3,3,2,2,2,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1], A 0 6 49344 [8,6,6,7,6,5,4,3,1,1,1,2,8,14,13,10,1]], [A 0 3 70320 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,5,4,3,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1], A 0 6 49392 [8,6,6,6,6,6,4,3,1,1,1,2,8,14,13,10,1]], [A 0 3 70368 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1], A 0 6 49424 [8,6,5,6,6,5,4,3,2,1,1,1,2,8,13,13,11,1]], [A 0 3 70448 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,7,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1], A 0 6 49472 [8,6,5,6,6,5,4,3,2,1,1,1,2,8,13,13,11,1]], [A 0 3 70528 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,6,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,2,3,2,2,2,2,2,2,1,1], A 0 5 33072 [9,6,5,5,6,5,4,3,2,1,1,1,3,11,13,12,9]]]

def a9c2 : List (List GAct) := [[A 0 3 70608 [2,2,2,2,2,2,2,2,2,2,2,5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,2,2,2,2,2,1], A 0 5 33008 [9,6,5,5,6,5,4,3,2,1,1,1,2,9,13,12,11,1]], [A 0 3 70704 [2,2,2,2,2,2,2,2,2,2,2,5,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2], A 0 5 32976 [9,7,5,5,5,4,4,3,2,2,1,1,3,12,13,12,8]], [A 0 3 70816 [2,2,2,2,2,2,2,2,2,2,3,6,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,2,2,2], A 0 5 32928 [9,7,5,4,5,4,4,3,2,2,1,1,1,3,12,13,12,8]], [A 0 3 70912 [2,2,2,2,2,2,2,2,3,3,4,7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,2,1], A 0 5 32880 [9,7,5,4,4,5,4,3,2,2,1,1,1,3,13,13,12,7]], [A 0 3 70992 [2,2,2,2,3,3,3,3,3,5,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,2,1], A 0 5 32832 [9,7,5,4,4,5,4,3,2,2,1,1,1,3,13,12,12,8]], [A 0 3 71104 [3,3,3,3,3,3,3,4,9,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3], A 0 5 32800 [9,7,5,4,4,4,4,3,3,2,1,1,1,3,12,12,12,9]], [A 0 3 71216 [3,3,3,3,3,3,3,4,8,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,1], A 0 5 32752 [9,7,5,4,3,4,3,3,3,2,2,1,1,1,4,12,12,12,8]], [A 0 3 71328 [3,3,3,3,3,3,4,4,9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,4,4,4,3,3,3], A 0 5 32704 [9,7,6,4,3,3,4,3,3,2,1,1,1,1,4,12,12,12,8]], [A 0 3 71424 [3,3,3,3,4,4,4,5,7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,4,4,4,4,3,3,2], A 0 5 32656 [9,7,6,4,3,3,4,3,2,2,2,1,1,1,4,12,12,11,9]], [A 0 3 71536 [3,3,3,4,4,4,5,8,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,3], A 0 5 32608 [9,7,6,4,3,2,3,3,2,2,2,2,1,1,1,4,11,11,11,10,1]], [A 0 3 71664 [3,3,4,4,4,4,5,10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,3,1], A 0 5 32560 [9,7,6,4,3,3,3,3,2,2,2,1,1,1,1,4,11,11,11,10,1]], [A 0 3 71776 [3,4,4,4,4,5,6,8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,4], A 0 5 32512 [9,7,6,4,3,3,2,3,2,2,2,2,1,1,2,10,11,11,11,4]]]

def a9c3 : List (List GAct) := [[A 0 3 71888 [4,4,4,4,5,5,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,4], A 0 5 32448 [9,7,6,4,4,3,2,2,2,2,2,1,1,1,1,2,10,11,11,11,4]], [A 0 3 72016 [4,4,4,4,5,5,7,7,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,4], A 0 5 32400 [9,7,6,5,3,3,2,2,3,2,1,1,1,1,1,1,5,10,10,11,10,2]], [A 0 3 72144 [4,4,4,5,5,6,9,4,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,4], A 0 5 32352 [9,7,6,5,3,3,2,2,2,2,1,1,1,1,1,1,1,5,10,10,10,10,3]], [A 0 3 72272 [4,4,5,5,5,6,10,3,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,4,4,5,4,4,3], A 0 5 32304 [9,8,6,4,4,3,2,2,2,2,1,1,1,1,1,2,9,9,10,10,9]], [A 0 3 72384 [4,4,5,5,6,7,11,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,4,4,5,4,4,2], A 0 5 32240 [9,7,6,5,4,3,2,2,1,2,2,1,1,1,1,2,9,9,10,10,9]], [A 0 5 32192 [7,8,6,5,4,3,2,2,1,1,1,2,1,1,1,1,1,1,6,8,9,9,9,7]], [A 0 5 32128 [7,7,6,5,4,3,3,2,2,1,1,1,2,1,1,1,1,7,8,8,9,8,8]], [A 0 5 32080 [7,7,6,5,4,3,3,2,2,1,1,1,1,2,1,1,3,6,7,8,8,8,7,2]], [A 0 5 32000 [6,7,6,5,4,3,3,2,2,1,1,1,1,1,1,2,1,1,5,5,6,7,7,7,7,4]], [A 0 5 31968 [6,6,7,5,4,4,3,2,2,2,1,1,1,1,2,4,4,5,6,6,7,7,6,4]], [A 0 5 31888 [5,6,6,6,4,4,3,2,2,2,1,1,1,1,1,1,1,3,3,3,4,5,5,6,6,6,6,2]], [A 0 5 31824 [5,5,5,6,5,4,3,2,2,2,2,1,1,1,1,1,1,2,1,2,2,2,3,3,4,4,5,5,5,5,5,1]]]

def a9c4 : List (List GAct) := [[A 0 5 31776 [5,5,5,6,5,4,3,2,2,2,2,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,3,3,4,4,5,5,5,5,2]], [A 0 5 31840 [5,6,6,6,5,4,3,3,2,2,2,2,2,1,1,1,1,1,1,2,2,3,3,4,4,5,5,5,5,4]], [A 0 5 31888 [6,6,7,6,5,4,4,3,3,3,2,2,1,1,1,2,2,3,3,4,4,5,5,6,6,2]], [A 0 5 31936 [6,7,7,6,5,5,4,4,3,2,1,2,1,1,1,2,2,3,3,4,5,5,6,6,5]], [A 0 5 31968 [7,8,7,6,6,5,4,4,2,1,1,2,1,1,2,2,3,3,4,5,5,6,6,5]], [A 0 5 32000 [7,8,8,7,6,5,5,3,1,1,1,2,1,1,2,2,3,3,4,5,6,6,6,3]], [A 0 5 32016 [7,8,8,7,6,5,5,2,1,1,1,1,1,2,1,1,1,2,2,3,4,5,5,6,6,5]], [A 0 5 32032 [8,9,8,7,6,6,4,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,6,6,7,2]], [A 0 5 32064 [8,9,8,7,7,6,3,1,1,1,1,1,1,1,2,1,1,2,2,3,4,5,6,7,7,1]], [A 0 5 32080 [8,9,8,8,7,7,2,1,1,1,1,1,1,1,2,1,1,2,2,3,4,5,6,7,7]], [A 0 5 32096 [9,9,8,8,7,6,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,3,4,5,6,7,7]], [A 0 5 32112 [9,9,9,8,8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,6,7,5]]]

def a9c5 : List (List GAct) := [[A 0 5 32128 [9,9,9,8,8,4,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,3,4,5,6,7,4]], [A 0 5 32400 [10,10,10,10,7,1,1,1,1,1,2,2,2,3,2,2,3,4,5,6,8,5]], [A 0 5 32640 [11,12,12,11,2,1,1,1,1,2,2,2,2,3,2,3,4,5,7,9,3]], [A 0 5 32864 [11,13,13,9,2,1,1,1,2,2,2,2,4,3,3,4,6,8,9]], [A 0 5 32960 [12,13,14,8,1,1,1,1,2,2,3,3,4,3,4,5,7,9,3]], [A 0 3 72704 [10,15,18,5,1,1,2,2,2,2,2,1,1,1,1,2,1,1,2,3,4,5,7,7], A 0 5 33168 [13,14,15,5,1,1,1,1,2,2,3,3,4,4,4,6,8,9]], [A 0 3 72624 [10,15,17,5,2,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,5,7,5], A 0 5 33280 [13,15,16,3,1,1,1,1,2,2,3,3,4,4,4,6,8,9]], [A 0 3 72592 [10,15,17,5,2,1,2,2,2,2,2,2,1,1,1,1,2,1,1,2,3,4,5,7,5], A 0 5 33424 [14,16,14,3,1,1,1,1,2,3,3,4,4,4,5,7,10,3]], [A 0 3 72512 [10,16,16,5,2,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,5,6,7], A 0 5 33472 [14,16,14,3,1,1,1,2,2,3,4,4,4,4,5,8,10]], [A 0 3 72480 [10,16,16,5,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,2,3,4,5,7,3], A 0 5 33584 [14,17,13,3,1,1,1,2,2,3,4,4,5,5,6,9,6]], [A 0 3 72416 [10,16,16,5,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,3,4,5,7,2], A 0 5 33680 [14,17,13,3,1,1,1,2,3,4,4,4,5,5,7,10,2]], [A 0 3 72352 [10,16,16,5,2,2,2,2,3,3,2,2,2,1,1,1,1,1,1,1,2,3,4,6,7], A 0 5 33728 [15,18,12,2,1,1,1,2,3,4,5,5,5,6,9,7]]]

def a9c6 : List (List GAct) := [[A 0 3 72304 [10,17,15,5,2,2,3,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,4,6,6], A 0 5 33776 [15,18,11,3,1,1,1,2,3,4,5,5,6,6,9,6]], [A 0 3 72256 [10,17,15,5,3,2,3,3,3,3,2,2,2,1,1,1,1,1,1,2,3,4,6,5]], [A 0 3 72192 [10,17,15,5,3,3,3,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,4,6,4]], [A 0 3 72160 [10,17,15,5,3,3,4,4,4,3,2,2,1,1,1,1,1,1,2,3,4,6,3]], [A 0 3 72080 [10,17,15,5,3,3,4,4,4,3,3,2,1,1,1,1,1,1,2,3,4,6,2]], [A 0 3 72048 [10,17,14,6,3,3,4,4,4,4,3,2,1,1,1,1,1,1,2,3,4,6,1]], [A 0 3 71984 [10,17,14,6,3,3,4,4,4,4,3,2,1,1,1,1,1,1,1,2,3,4,6]], [A 0 3 71920 [9,16,15,7,4,4,5,5,4,3,2,2,1,1,1,1,1,1,2,3,4,5]], [A 0 3 71872 [9,16,15,7,4,4,5,5,5,3,2,2,1,1,1,1,1,1,2,3,5,3]], [A 0 3 71824 [9,16,15,7,4,5,6,5,5,3,2,1,1,1,1,1,1,1,2,3,5,2]], [A 0 3 71776 [9,16,14,8,4,5,6,6,5,3,2,1,1,1,1,1,1,1,2,3,5,1]], [A 0 3 71712 [8,15,15,8,5,5,6,6,5,4,2,1,1,1,1,1,1,1,2,3,5]]]

def a9c7 : List (List GAct) := [[A 0 3 71648 [8,15,15,8,5,6,7,6,5,3,2,1,1,1,1,1,1,1,2,3,4]], [A 0 3 71600 [7,13,15,10,6,6,7,7,5,3,2,1,1,1,1,1,1,1,2,3,3]], [A 0 3 71552 [7,13,15,10,6,6,7,7,5,4,2,1,1,1,1,1,1,1,2,3,2]], [A 0 3 71504 [6,12,15,11,7,7,8,7,5,3,2,1,1,1,1,1,1,1,2,3,1]], [A 0 3 71440 [6,11,15,11,7,7,8,8,5,3,2,2,1,1,1,1,1,1,2,3]], [A 0 3 71392 [5,10,14,12,8,7,9,8,5,4,2,2,1,1,1,1,1,1,2,2]], [A 0 3 71344 [4,8,13,13,9,7,8,9,6,4,3,2,1,1,1,1,1,1,1,2,1]], [A 0 3 71312 [3,6,12,13,10,8,9,9,7,4,3,2,1,1,1,1,1,1,1,1,2]], [A 0 3 71264 [3,6,12,13,11,9,10,9,6,4,3,2,1,1,1,1,1,1,1,1]], [A 0 3 71248 [2,4,8,12,13,9,9,10,8,6,4,2,2,1,1,1,1,1,1,1]], [A 0 3 71200 [2,3,6,11,13,10,9,11,8,6,4,3,2,2,1,1,1,1,1,1]], [A 0 3 71168 [2,3,5,10,13,11,10,11,9,6,5,3,2,1,1,1,1,1,1]]]

def a9 : List (List GAct) := a9c0 ++ a9c1 ++ a9c2 ++ a9c3 ++ a9c4 ++ a9c5 ++ a9c6 ++ a9c7

def r12v1c0 : List Row := [R b0 32575 39610 59306 71136 26731 33785 48790 62879, R b1 32575 39620 59306 71104 26731 33785 48790 62889, R b2 32575 39620 59306 71040 26731 33785 48790 62889, R b3 32575 39630 59306 71040 26731 33785 48790 62899, R b4 32575 39635 59306 70976 26731 33785 48790 62904, R b5 32575 39650 59306 70944 26731 33776 48790 62919, R b6 32575 39665 59306 70896 26731 33744 48790 62934, R b7 32575 39680 59306 70880 26731 33696 48790 62949, R b8 32575 39695 59306 70832 26731 33648 48790 62964, R b9 32575 39720 59306 70800 26731 33632 48790 62989, R b10 32575 39745 59306 70768 26731 33584 48790 63014, R b11 32575 39770 59306 70736 26731 33552 48790 63039]

def r12v1c1 : List Row := [R b12 32575 39790 59306 70688 26731 33504 48790 63059, R b13 32575 39825 59306 70672 26731 33472 48790 63094, R b14 32575 39855 59306 70608 26731 33440 48790 63124, R b15 32575 39885 59306 70576 26731 33392 48790 63154, R b16 32575 39915 59306 70528 26731 33785 49232 63184, R b17 32575 39955 59306 70496 26731 33785 49248 63224, R b18 32575 39990 59306 70416 26731 33785 49296 63259, R b19 32575 40030 59306 70384 26731 33785 49344 63299, R b20 32575 40065 59306 70320 26731 33785 49392 63334, R b21 32575 40110 59306 70368 26731 33785 49424 63379, R b22 32575 40150 59306 70448 26731 33785 49472 63419, R b23 32575 40195 59306 70528 26731 33072 48790 63464]

def r12v1c2 : List Row := [R b24 32575 40235 59306 70608 26731 33008 48790 63504, R b25 32575 40285 59306 70704 26731 32976 48790 63554, R b26 32575 40335 59306 70816 26731 32928 48790 63604, R b27 32575 40385 59306 70912 26731 32880 48790 63654, R b28 32575 40430 59306 70992 26731 32832 48790 63699, R b29 32575 40485 59306 71104 26731 32800 48790 63754, R b30 32575 40540 59306 71216 26731 32752 48790 63809, R b31 32575 40595 59306 71328 26731 32704 48790 63864, R b32 32575 40645 59306 71424 26731 32656 48790 63914, R b33 32575 40700 59306 71536 26731 32608 48790 63969, R b34 32575 40760 59306 71664 26731 32560 48790 64029, R b35 32575 40820 59306 71776 26731 32512 48790 64089]

def r12v1c3 : List Row := [R b36 32575 40875 59306 71888 26731 32448 48790 64144, R b37 32575 40940 59306 72016 26731 32400 48790 64209, R b38 32575 41005 59306 72144 26731 32352 48790 64274, R b39 32575 41065 59306 72272 26731 32304 48790 64334, R b40 32575 41125 59306 72384 26731 32240 48790 64394, R b41 32575 41195 59306 74980 26731 32192 48790 64464, R b42 32575 41260 59306 75045 26731 32128 48790 64529, R b43 32575 41330 59306 75115 26731 32080 48790 64599, R b44 32575 41395 59306 75180 26731 32000 48790 64664, R b45 32575 41470 59306 75255 26731 31968 48790 64739, R b46 32575 41540 59306 75325 26731 31888 48790 64809, R b47 32575 41610 59306 75395 26731 31824 48790 64879]

def r12v1c4 : List Row := [R b48 32575 41610 59306 75395 26731 31776 48790 64879, R b49 32575 41545 59306 75330 26731 31840 48790 64814, R b50 32575 41470 59306 75255 26731 31888 48790 64739, R b51 32575 41400 59306 75185 26731 31936 48790 64669, R b52 32575 41330 59306 75115 26731 31968 48790 64599, R b53 32575 41265 59306 75050 26731 32000 48790 64534, R b54 32575 41200 59306 74985 26731 32016 48790 64469, R b55 32575 41130 59306 74915 26731 32032 48790 64399, R b56 32575 41065 59306 74850 26731 32064 48790 64334, R b57 32575 41005 59306 74790 26731 32080 48790 64274, R b58 32575 40945 59306 74730 26731 32096 48790 64214, R b59 32575 40880 59306 74665 26731 32112 48790 64149]

def r12v1c5 : List Row := [R b60 32575 40820 59306 74605 26731 32128 48790 64089, R b61 32575 40765 59306 74550 26731 32400 48790 64034, R b62 32575 40705 59306 74490 26731 32640 48790 63974, R b63 32575 40650 59306 74435 26731 32864 48790 63919, R b64 32575 40590 59306 74375 26731 32960 48790 63859, R b65 32575 40540 59306 72704 26731 33168 48790 63809, R b66 32575 40485 59306 72624 26731 33280 48790 63754, R b67 32575 40435 59306 72592 26731 33424 48790 63704, R b68 32575 40380 59306 72512 26731 33472 48790 63649, R b69 32575 40335 59306 72480 26731 33584 48790 63604, R b70 32575 40290 59306 72416 26731 33680 48790 63559, R b71 32575 40240 59306 72352 26731 33728 48790 63509]

def r12v1c6 : List Row := [R b72 32575 40195 59306 72304 26731 33776 48790 63464, R b73 32575 40155 59306 72256 26731 33785 48790 63424, R b74 32575 40110 59306 72192 26731 33785 48790 63379, R b75 32575 40070 59306 72160 26731 33785 48790 63339, R b76 32575 40025 59306 72080 26731 33785 48790 63294, R b77 32575 39990 59306 72048 26731 33785 48790 63259, R b78 32575 39955 59306 71984 26731 33785 48790 63224, R b79 32575 39920 59306 71920 26731 33785 48790 63189, R b80 32575 39885 59306 71872 26731 33785 48790 63154, R b81 32575 39855 59306 71824 26731 33785 48790 63124, R b82 32575 39825 59306 71776 26731 33785 48790 63094, R b83 32575 39795 59306 71712 26731 33785 48790 63064]

def r12v1c7 : List Row := [R b84 32575 39765 59306 71648 26731 33785 48790 63034, R b85 32575 39745 59306 71600 26731 33785 48790 63014, R b86 32575 39720 59306 71552 26731 33785 48790 62989, R b87 32575 39700 59306 71504 26731 33785 48790 62969, R b88 32575 39680 59306 71440 26731 33785 48790 62949, R b89 32575 39665 59306 71392 26731 33785 48790 62934, R b90 32575 39650 59306 71344 26731 33785 48790 62919, R b91 32575 39640 59306 71312 26731 33785 48790 62909, R b92 32575 39625 59306 71264 26731 33785 48790 62894, R b93 32575 39620 59306 71248 26731 33785 48790 62889, R b94 32575 39620 59306 71200 26731 33785 48790 62889, R b95 32575 39615 59306 71168 26731 33785 48790 62884]

def r12v1 : List Row := r12v1c0 ++ r12v1c1 ++ r12v1c2 ++ r12v1c3 ++ r12v1c4 ++ r12v1c5 ++ r12v1c6 ++ r12v1c7

theorem st9 : stepRows [bankOf r3v0] r12v0 a9 = r12v1 := by decide +kernel

def a10c0 : List (List GAct) := [[A 0 5 23584 [16,7,5,4,3,2,2,2,1,1,1,1,1,1,1], A 0 7 45760 [17,8,5,4,3,2,2,1,1,1,1,1,1,1]], [A 0 1 19088 [17,8,5,4,3,2,2,1,1,1,1,1,1,1], A 0 6 45216 [16,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 5 23600 [16,7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1], A 0 7 45776 [17,7,5,4,3,2,2,1,1,1,1,1,1,1,1]], [A 0 3 42400 [16,6,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 5 23616 [16,6,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1], A 0 7 45792 [17,7,5,3,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 1 19120 [18,6,5,3,3,2,2,1,1,1,1,1,1,1,1,1], A 0 6 45168 [16,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 5 23664 [16,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 7 45840 [18,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 42480 [16,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 5 23696 [16,5,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 7 45872 [18,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 19200 [18,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 6 45072 [16,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 5 23776 [16,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 7 45936 [18,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 42608 [16,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a10c1 : List (List GAct) := [[A 0 5 23872 [16,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 7 45984 [18,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 19328 [18,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 6 44864 [16,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 42816 [16,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 42912 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43008 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43136 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 3 43296 [17,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 3 43504 [18,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2], A 0 7 46288 [21,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43696 [18,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2], A 0 7 46336 [21,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 19696 [18,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 43888 [19,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3]], [A 0 1 19776 [18,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44080 [19,3,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4]], [A 0 1 19840 [18,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44240 [20,3,2,1,1,1,1,1,1,2,2,2,3,3,4,1]]]

def a10c2 : List (List GAct) := [[A 0 1 19904 [18,6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44384 [20,4,1,1,1,1,1,1,1,2,2,2,3,4,4]], [A 0 1 19984 [18,6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44528 [21,4,1,1,1,1,1,1,2,2,3,3,4,3]], [A 0 1 20064 [18,6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44608 [21,4,2,1,1,1,1,1,2,2,3,4,5]], [A 0 1 20144 [18,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44736 [21,5,2,1,1,1,1,1,2,2,3,4,4]], [A 0 1 20208 [19,6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44816 [22,4,2,1,1,1,1,1,2,2,3,4,4]], [A 0 1 20304 [19,6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44896 [22,5,2,1,1,1,1,1,2,2,3,4,3]], [A 0 1 20384 [19,7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 44944 [22,5,2,1,1,1,1,1,1,2,2,3,4,2]], [A 0 1 20480 [19,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45024 [22,5,3,1,1,1,1,1,1,2,3,4,3]], [A 0 1 20576 [20,7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45072 [23,5,3,1,1,1,1,1,1,2,3,4,2]], [A 0 1 20672 [20,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45120 [23,6,2,2,1,1,1,1,1,2,3,4,1]], [A 0 1 20768 [20,8,6,2,1,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45136 [23,6,2,2,1,1,1,1,1,1,2,3,4]], [A 0 1 20848 [21,8,6,2,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45184 [23,7,2,2,1,1,1,1,1,2,3,4]]]

def a10c3 : List (List GAct) := [[A 0 1 20944 [21,8,6,2,1,1,1,1,1,1,1,1,1,1,1], A 0 3 45200 [23,7,3,2,1,1,1,1,1,2,3,3]], [A 0 1 21040 [21,8,6,3,1,1,1,1,1,1,1,1,1,1], A 0 3 45216 [23,7,3,2,1,1,1,1,1,1,2,3,2]], [A 0 1 21120 [21,9,6,3,1,1,1,1,1,1,1,1,1], A 0 3 45216 [23,8,3,2,1,1,1,1,1,1,2,3,1]], [A 0 1 21216 [22,9,7,2,1,1,1,1,1,1,1,1], A 0 3 45216 [23,8,4,2,1,1,1,1,1,1,2,3]], [A 0 1 21312 [22,9,7,3,1,1,1,1,1,1,1], A 0 3 45216 [24,8,3,2,1,1,1,1,1,1,1,2,2]], [A 0 1 21408 [22,10,7,3,1,1,1,1,1,1], A 0 3 45216 [24,8,4,2,1,1,1,1,1,1,1,2,1]], [A 0 1 21488 [22,10,7,3,2,1,1,1,1], A 0 3 45216 [24,8,4,2,1,1,1,1,1,1,1,1,2]], [A 0 1 21584 [22,10,7,4,2,1,1,1], A 0 3 45216 [24,9,4,2,1,1,1,1,1,1,1,1,1], A 0 7 48272 [36,6,2,1,1,1,1]], [A 0 1 21680 [23,10,8,3,2,1,1], A 0 3 45216 [24,9,4,3,1,1,1,1,1,1,1,1]], [A 0 1 21760 [23,11,8,3,2,1], A 0 3 45216 [25,9,4,2,2,1,1,1,1,1,1], A 0 7 48448 [33,9,3,1,1,1]], [A 0 1 21760 [23,11,8,3,2,1], A 0 3 45184 [25,9,5,2,2,1,1,1,1,1], A 0 7 48448 [33,9,3,1,1,1]], [A 0 1 21760 [23,12,8,3,1,1], A 0 3 45184 [25,9,5,3,2,1,1,1,1], A 0 7 48448 [33,9,3,1,1,1]]]

def a10 : List (List GAct) := a10c0 ++ a10c1 ++ a10c2 ++ a10c3

def r13v1c0 : List Row := [R b48 18800 23305 42105 46610 23305 23584 42095 45760, R b49 18800 19088 42105 46610 23305 26705 45216 50000, R b50 18800 23305 42105 46610 23305 23600 42095 45776, R b51 18800 23305 42105 42400 23305 26705 42095 50000, R b52 18800 23305 42105 46610 23305 23616 42095 45792, R b53 18800 19120 42105 46610 23305 26705 45168 50000, R b54 18800 23305 42105 46610 23305 23664 42095 45840, R b55 18800 23305 42105 42480 23305 26705 42095 50000, R b56 18800 23305 42105 46610 23305 23696 42095 45872, R b57 18800 19200 42105 46610 23305 26705 45072 50000, R b58 18800 23305 42105 46610 23305 23776 42095 45936, R b59 18800 23305 42105 42608 23305 26705 42095 50000]

def r13v1c1 : List Row := [R b60 18800 23305 42105 46610 23305 23872 42095 45984, R b61 18800 19328 42105 46610 23305 26705 44864 50000, R b62 18800 23305 42105 42816 23305 26705 42095 50000, R b63 18800 23305 42105 42912 23305 26705 42095 50000, R b64 18800 23305 42105 43008 23305 26705 42095 50000, R b65 18800 23305 42105 43136 23305 26705 42095 50000, R b66 18800 23305 42105 43296 23305 26705 42095 50000, R b67 18800 23305 42105 43504 23305 26705 42095 46288, R b68 18800 23305 42105 43696 23305 26705 42095 46336, R b69 18800 19696 42105 43888 23305 26705 42095 50000, R b70 18800 19776 42105 44080 23305 26705 42095 50000, R b71 18800 19840 42105 44240 23305 26705 42095 50000]

def r13v1c2 : List Row := [R b72 18800 19904 42105 44384 23305 26705 42095 50000, R b73 18800 19984 42105 44528 23305 26705 42095 50000, R b74 18800 20064 42105 44608 23305 26705 42095 50000, R b75 18800 20144 42105 44736 23305 26705 42095 50000, R b76 18800 20208 42105 44816 23305 26705 42095 50000, R b77 18800 20304 42105 44896 23305 26705 42095 50000, R b78 18800 20384 42105 44944 23305 26705 42095 50000, R b79 18800 20480 42105 45024 23305 26705 42095 50000, R b80 18800 20576 42105 45072 23305 26705 42095 50000, R b81 18800 20672 42105 45120 23305 26705 42095 50000, R b82 18800 20768 42105 45136 23305 26705 42095 50000, R b83 18800 20848 42105 45184 23305 26705 42095 50000]

def r13v1c3 : List Row := [R b84 18800 20944 42105 45200 23305 26705 42095 50000, R b85 18800 21040 42105 45216 23305 26705 42095 50000, R b86 18800 21120 42105 45216 23305 26705 42095 50000, R b87 18800 21216 42105 45216 23305 26705 42095 50000, R b88 18800 21312 42105 45216 23305 26705 42095 50000, R b89 18800 21408 42105 45216 23305 26705 42095 50000, R b90 18800 21488 42105 45216 23305 26705 42095 50000, R b91 18800 21584 42105 45216 23305 26705 42095 48272, R b92 18800 21680 42105 45216 23305 26705 42095 50000, R b93 18800 21760 42105 45216 23305 26705 42095 48448, R b94 18800 21760 42105 45184 23305 26705 42095 48448, R b95 18800 21760 42105 45184 23305 26705 42095 48448]

def r13v1 : List Row := r13v1c0 ++ r13v1c1 ++ r13v1c2 ++ r13v1c3

theorem st10 : stepRows [bankOf r15v0] r13v0 a10 = r13v1 := by decide +kernel

def a11c0 : List (List GAct) := [[A 0 2 35808 [1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,9,8,15,9,4,3,2,2], A 2 6 55856 [21,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 2 35696 [2,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,7,9,8,7,14,7,4,3,2], A 2 6 55920 [20,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 2 35632 [2,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,8,9,8,16,9,5,3,2], A 2 6 56032 [20,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 2 35552 [3,1,1,1,1,1,1,1,1,2,2,3,3,4,5,7,8,8,8,17,9,5,4], A 2 6 56112 [20,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 2 35472 [3,2,1,1,1,1,1,1,2,2,3,3,4,5,7,8,9,9,16,10,5,2], A 2 6 56192 [20,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 35408 [4,2,1,1,1,1,1,2,2,3,3,4,6,7,7,8,9,17,10,6,1], A 2 6 56256 [19,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 2 35360 [4,2,1,1,1,1,1,1,2,2,3,4,5,7,7,7,8,9,16,9,5], A 2 6 56320 [19,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 2 35296 [4,3,1,1,1,1,1,1,2,2,3,4,5,6,7,7,8,10,17,9,3], A 2 6 56400 [19,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1]], [A 0 2 35248 [5,2,2,1,1,1,1,1,2,2,3,4,6,6,6,7,9,10,16,9,2], A 2 6 56464 [19,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 2 35184 [5,3,2,1,1,1,1,2,2,3,4,6,6,6,7,9,11,17,8,1], A 2 6 56512 [19,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 0 2 35168 [5,3,2,1,1,1,1,1,2,2,3,4,5,6,6,6,8,11,18,9,1], A 2 6 56560 [19,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 0 2 35104 [6,3,2,1,1,1,1,1,2,2,3,4,5,6,6,7,10,20,12,3], A 2 6 56608 [18,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]]]

def a11c1 : List (List GAct) := [[A 2 6 56672 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14240 [4,3,2,1,1,1,1,1,2,3,6,11,9,6,10,14,10,7,4], A 2 6 56736 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14288 [4,3,2,1,1,1,1,1,1,2,2,4,9,10,7,7,14,12,8,6], A 2 6 56832 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14288 [4,3,2,2,1,1,1,1,2,2,4,8,10,6,6,12,13,10,7,1], A 2 6 56912 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14336 [5,3,2,2,1,1,1,1,1,2,3,6,9,8,5,8,14,11,8,5], A 2 6 57008 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14368 [5,3,2,2,1,1,1,1,1,1,2,2,5,8,8,5,5,11,13,10,7,2], A 2 6 57056 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14416 [5,3,3,2,1,1,1,1,1,1,2,2,4,7,7,5,4,6,14,11,9,6], A 2 6 57152 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14416 [5,4,3,2,1,1,1,1,1,2,2,4,7,7,5,4,6,14,11,9,6], A 2 6 57184 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14464 [5,4,3,2,2,1,1,1,1,1,1,2,3,6,7,5,4,4,11,12,10,8,2], A 2 6 57280 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14480 [5,4,3,2,2,1,1,1,1,1,1,2,2,4,6,6,4,4,5,13,12,9,7], A 2 6 57312 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14528 [5,4,3,3,2,1,1,1,1,1,1,2,2,4,5,5,4,2,3,5,13,11,9,7,1], A 2 6 57376 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14544 [6,4,3,3,2,1,1,1,1,1,1,2,2,4,5,5,3,2,3,4,12,12,10,7,1], A 2 6 57424 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]]]

def a11c2 : List (List GAct) := [[A 1 4 14592 [6,4,3,3,2,2,1,1,1,1,1,1,1,2,3,4,4,3,2,2,2,2,7,12,11,9,6], A 2 6 57488 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14608 [6,4,4,3,2,2,1,1,1,1,1,1,1,2,3,4,4,3,2,1,1,2,4,12,11,10,8,1], A 2 6 57520 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14608 [6,5,4,3,2,2,1,1,1,1,1,2,2,3,4,3,3,2,1,1,2,4,12,11,10,8,1], A 2 6 57520 [17,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 14608 [6,5,4,3,3,2,2,1,1,2,1,2,3,3,3,3,2,1,1,2,4,12,11,10,8,1], A 2 6 57536 [17,6,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 1 4 14624 [6,5,4,4,3,2,2,1,2,2,2,3,3,3,2,2,1,1,2,5,12,11,10,8], A 2 6 57568 [16,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 1 4 14608 [7,6,4,4,3,2,1,2,2,2,3,3,3,2,2,1,1,2,6,11,11,10,8], A 2 6 57552 [16,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,3,4,1]], [A 1 4 14608 [7,6,5,4,3,2,2,2,3,3,3,3,2,1,1,1,2,6,11,11,10,8], A 2 6 57536 [16,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,3,4,1]], [A 1 4 14608 [7,6,5,4,3,3,2,3,2,3,3,2,2,1,1,1,2,7,11,11,10,7], A 2 6 57520 [15,7,3,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4]], [A 1 4 14624 [7,6,5,5,4,3,2,3,2,2,2,2,2,1,1,1,2,7,11,11,10,7], A 2 6 57536 [15,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 1 4 14624 [7,7,6,5,4,2,3,3,2,2,2,2,1,1,1,2,8,11,11,10,6], A 2 6 57536 [15,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 1 4 14624 [8,7,6,5,4,2,3,3,2,2,2,1,1,1,1,2,9,11,11,10,5], A 2 6 57504 [14,7,3,2,1,1,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 1 4 14640 [8,7,6,5,4,3,2,3,2,2,2,1,1,1,1,2,9,10,10,10,7], A 2 6 57504 [14,7,3,2,1,1,1,1,1,1,1,1,1,1,2,2,3,5]]]

def a11c3 : List (List GAct) := [[A 1 4 14656 [8,7,6,5,4,3,2,3,2,2,2,1,1,1,1,2,9,10,10,10,7], A 2 6 57504 [14,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,3]], [A 1 4 14656 [8,7,7,6,4,3,3,2,2,2,1,1,1,1,2,8,9,10,10,9], A 2 6 57456 [13,8,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,3]], [A 1 4 14656 [8,8,7,6,4,3,2,3,1,1,1,1,1,1,2,8,9,10,10,9,1], A 2 6 57424 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,2]], [A 1 4 14672 [8,8,7,6,5,3,2,2,1,1,1,1,1,1,2,7,9,10,10,9,2], A 2 6 57408 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,2,4,5]], [A 1 4 14704 [8,8,7,7,5,3,2,2,1,1,1,1,1,1,3,7,8,9,10,9,2], A 2 6 57408 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,4]], [A 1 4 14704 [8,8,8,7,5,3,2,2,1,1,1,1,1,4,7,8,9,10,9,1], A 2 6 57344 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 1 4 14720 [9,8,8,7,5,3,2,2,1,1,1,2,5,7,8,9,9,9], A 2 6 57312 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 1 4 14736 [9,9,8,7,5,3,2,2,1,1,2,5,6,7,9,9,9,2], A 2 6 57264 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 1 4 14768 [9,9,8,7,5,3,2,2,1,1,2,4,5,6,8,9,9,6], A 2 6 57248 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 1 4 14768 [9,9,9,7,5,3,2,2,1,3,4,5,6,7,9,9,6], A 2 6 57168 [13,7,3,2,1,1,1,1,1,1,1,1,1,2,3,5,4]], [A 1 4 14800 [9,9,9,7,5,3,2,1,1,3,2,3,4,5,7,8,9,9], A 2 6 57136 [13,7,3,2,1,1,1,1,1,1,1,1,1,2,3,5,4]], [A 1 4 14880 [8,9,9,8,5,3,2,1,1,1,2,1,1,2,2,3,4,5,7,8,8,6], A 2 6 57152 [13,7,3,2,1,1,1,1,1,1,1,1,1,2,3,5,4]]]

def a11c4 : List (List GAct) := [[A 1 4 14864 [9,9,9,8,5,3,2,1,1,2,1,1,1,2,2,3,4,5,7,8,8,5], A 2 6 57056 [13,7,3,2,1,1,1,1,1,1,1,1,2,3,4,5,1]], [A 1 4 14800 [9,9,10,8,6,3,2,2,1,1,1,2,2,3,4,5,7,8,9,4], A 2 6 56912 [13,7,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,2]], [A 0 2 34944 [14,11,9,6,4,2,1,1,1,23,19,5], A 1 4 14768 [9,10,10,8,6,4,2,2,1,2,2,3,4,6,8,9,9,1], A 2 6 55712 [15,7,4,2,2,1,1,1,1,1,1,1,1,2,2,3,3]], [A 0 2 35008 [14,11,8,6,4,2,1,1,1,1,1,21,18,7], A 2 6 55376 [18,6,3,2,1,1,1,1,1,1,1,1,1,2,3,3,2]], [A 0 2 35072 [14,11,8,6,4,2,1,1,1,1,1,1,20,18,7], A 2 6 55360 [18,5,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,1]], [A 0 2 35136 [13,11,8,6,4,3,1,1,1,1,1,1,1,19,17,8], A 2 6 55328 [18,5,3,2,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 0 2 35200 [13,11,8,6,4,3,1,1,1,1,1,1,1,1,17,17,9], A 2 6 55280 [19,5,3,2,1,1,1,1,1,1,1,1,2,3,4,2]], [A 0 2 35280 [13,10,8,6,4,3,2,1,1,1,1,1,1,1,1,16,16,10], A 2 6 55280 [19,5,3,1,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 0 2 35344 [12,10,8,6,5,3,2,1,1,1,1,1,1,1,1,15,15,12], A 2 6 55248 [19,5,2,2,1,1,1,1,1,1,1,1,1,2,3,4,2]], [A 0 2 35392 [12,10,8,6,5,3,2,1,1,1,1,1,1,1,1,1,14,14,13], A 2 6 55200 [19,5,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,1]], [A 0 2 35456 [11,10,8,6,5,3,2,1,1,1,1,1,1,1,1,1,1,2,12,13,12,2], A 2 6 55152 [19,4,2,2,1,1,1,1,1,1,1,1,1,2,3,5,2]], [A 0 2 35520 [11,10,8,6,4,3,2,2,1,1,1,1,1,1,1,1,2,2,11,12,12,3], A 2 6 55136 [20,4,2,1,1,1,1,1,1,1,1,1,1,2,3,5,2]]]

def a11c5 : List (List GAct) := [[A 0 2 35584 [11,9,8,6,5,3,2,2,1,1,1,1,1,1,1,2,2,11,11,11,6], A 2 6 55104 [20,4,2,1,1,1,1,1,1,1,1,1,1,2,3,5,2]], [A 0 2 35632 [10,9,8,6,5,3,3,2,1,1,1,1,1,1,2,2,2,10,10,11,7], A 2 6 55056 [20,4,2,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 0 2 35696 [10,9,7,6,5,4,2,2,1,1,1,1,1,1,1,2,2,2,2,8,9,10,9], A 2 6 55024 [20,4,2,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 0 2 35744 [10,9,7,6,5,4,2,2,1,1,1,1,1,1,2,2,2,2,8,8,9,10,2], A 2 6 54976 [20,3,2,2,1,1,1,1,1,1,1,1,2,3,5,3]], [A 0 2 35808 [9,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,2,3,7,8,9,9,3], A 1 4 14768 [8,10,12,12,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,7,7,5], A 2 6 54960 [21,3,2,1,1,1,1,1,1,1,1,1,2,4,6,1]], [A 0 2 35856 [9,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,3,3,10,8,8,9], A 1 4 14752 [8,10,12,12,5,2,1,2,2,2,2,2,1,1,1,1,2,2,2,4,6,7,7,2], A 2 6 54912 [21,3,1,1,1,1,1,1,1,1,1,1,1,2,4,6,1]], [A 0 2 35904 [9,8,7,6,5,4,3,2,2,1,1,1,1,2,2,2,3,3,9,7,7,8,3], A 1 4 14784 [7,9,12,12,7,2,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,3,5,7,6,5], A 2 6 54864 [21,3,1,1,1,1,1,1,1,1,1,1,1,2,4,7]], [A 0 2 35952 [8,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,3,3,4,7,6,6,7,6], A 1 4 14784 [7,9,12,12,7,2,1,2,2,2,2,2,2,1,1,1,1,2,2,2,4,6,6,6,2], A 2 6 54816 [21,3,1,1,1,1,1,1,1,1,1,1,1,2,4,7]], [A 0 2 36016 [8,7,7,6,5,4,3,2,2,1,1,1,1,1,1,2,2,3,3,4,7,5,6,6,8], A 1 4 14816 [7,9,12,12,7,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,4,5,6,6,2], A 2 6 54800 [21,3,1,1,1,1,1,1,1,1,1,1,2,4,7,1]], [A 0 2 36048 [8,7,6,6,5,4,3,3,2,1,1,1,1,1,2,2,3,3,4,7,5,5,6,7,3], A 1 4 14816 [7,9,12,13,6,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,4,6,5,6,1], A 2 6 54736 [22,3,1,1,1,1,1,1,1,1,1,2,4,7,1]], [A 0 2 36096 [7,7,6,6,5,4,3,3,2,2,1,1,1,1,2,2,3,3,4,7,4,4,4,5,6,3], A 1 4 14848 [6,8,11,13,8,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,4,5,5,5,2], A 2 5 18704 [25,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 6 54672 [22,3,1,1,1,1,1,1,1,1,2,3,6,4]], [A 0 2 36144 [7,7,6,5,5,4,3,3,2,2,1,1,1,1,1,2,2,3,4,3,5,4,3,3,4,5,6,3], A 1 4 14864 [6,8,11,13,8,3,2,2,3,3,3,2,2,1,1,1,1,1,2,2,3,5,4,5,4], A 2 6 54656 [22,3,1,1,1,1,1,1,1,1,2,3,6,4]]]

def a11c6 : List (List GAct) := [[A 0 2 36192 [7,6,6,5,5,4,3,3,2,2,2,1,1,1,1,2,2,3,4,3,5,4,3,3,3,4,5,6], A 1 4 14880 [6,8,11,13,8,3,2,3,3,3,3,2,2,2,1,1,1,2,2,3,4,4,4,5], A 2 6 54608 [22,3,2,1,1,1,1,1,1,2,4,7,2]], [A 0 2 36224 [6,6,5,5,5,4,4,3,3,2,2,1,1,1,1,2,2,3,4,2,5,4,3,3,2,2,3,4,5,3], A 1 4 14896 [5,7,10,12,11,4,2,3,3,3,3,3,2,2,1,1,1,1,2,2,4,4,4,4,2], A 2 6 54560 [23,3,1,1,1,1,1,1,1,2,4,8,1]], [A 0 2 36272 [6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,2,2,3,4,2,6,3,2,2,2,1,1,2,2,3,4,5,1], A 1 4 14928 [5,7,9,12,11,4,2,3,3,3,3,3,2,2,1,1,1,1,1,1,1,2,3,3,3,3,4,2], A 2 0 20400 [23,4,1,1,1,1,1,1,2,4,8,1]], [A 0 2 36288 [6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,2,3,4,4,6,4,2,2,2,1,1,1,1,1,2,2,3,4,3], A 1 4 14928 [5,6,9,12,12,5,3,3,4,4,3,3,2,1,1,1,1,2,2,3,3,3,3,4,1], A 2 6 54464 [23,4,2,1,1,1,1,2,4,8,1]], [A 0 2 36240 [6,5,5,5,5,4,4,4,3,2,2,2,2,3,5,4,7,4,3,2,1,1,1,1,1,2,2,3,4,3], A 1 4 14944 [5,6,9,12,12,5,3,3,4,4,3,3,2,2,1,1,1,1,1,1,2,2,2,2,3,3,3], A 2 0 20352 [23,4,2,1,1,1,1,2,4,8,1]], [A 0 2 36176 [6,5,5,5,5,5,4,4,3,3,2,4,5,5,8,4,3,2,1,1,1,1,1,2,2,3,5,1], A 1 4 14912 [4,6,8,11,13,6,3,4,4,4,4,3,2,2,1,1,1,1,2,2,2,2,2,3,3,2], A 2 5 19248 [28,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 6 54384 [23,4,2,2,1,1,2,4,8,1]], [A 0 2 36144 [6,5,5,5,5,5,4,4,4,3,4,6,5,8,5,3,2,1,1,1,1,2,2,3,4,2], A 1 4 14912 [4,5,8,11,13,6,4,4,4,5,4,3,2,2,1,1,1,1,2,2,2,2,2,2,3,2], A 2 5 19344 [28,4,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 6 54384 [23,4,2,2,1,1,1,2,5,7]], [A 0 2 36096 [6,5,5,5,5,5,5,5,4,5,7,5,8,5,3,2,1,1,1,1,2,2,3,5], A 1 4 14912 [4,5,7,10,13,8,4,4,5,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 2 5 19440 [29,3,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 6 54384 [23,4,2,2,2,1,1,2,5,6]], [A 0 2 36048 [5,5,5,6,5,5,5,5,5,7,7,3,9,5,2,2,1,1,1,1,2,3,4,2], A 1 4 14912 [3,5,7,10,13,8,4,4,5,5,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1], A 2 5 19520 [29,4,1,1,1,1,1,1,1,1,1,2,2,2], A 2 6 54448 [23,4,2,1,1,1,1,2,1,3,7,2]], [A 0 2 36016 [5,5,5,6,6,6,5,5,5,8,6,10,5,3,2,1,1,1,1,2,3,4,1], A 1 4 14864 [3,4,6,9,13,10,6,5,6,6,5,3,2,1,2,2,1,1,1,1,1,1,1,2,2,2], A 2 5 19616 [30,4,1,1,1,1,1,1,1,1,2,2,2], A 2 6 54464 [22,5,2,2,1,1,2,1,2,5,5], A 3 3 44736 [5,6,9,15,39,5,2,1,1,1,1,1,1,2,2,3,2]], [A 0 2 35984 [5,5,5,6,6,6,6,6,8,7,3,10,5,3,1,1,1,1,1,1,2,3,4], A 1 4 14704 [4,5,8,12,14,10,9,8,5,3,4,1,1,1,1,1,1,1,1,2,2,2], A 2 5 19696 [30,4,2,1,1,1,1,1,1,2,2,2], A 2 6 54512 [22,5,3,1,1,1,1,2,8,4], A 3 3 44800 [5,6,9,16,38,5,3,1,1,1,1,1,1,2,3,3]], [A 0 2 35936 [5,5,5,6,6,6,6,6,9,7,11,6,3,2,1,1,1,1,2,3,4], A 1 4 14576 [4,6,9,14,14,11,10,7,4,4,2,1,1,1,1,1,2,2,2], A 2 5 19776 [31,4,2,1,1,1,1,1,2,2,2], A 2 6 54528 [22,5,3,1,1,1,1,1,3,10], A 3 3 44880 [5,6,10,18,35,6,3,1,1,1,1,1,2,2,3,1]]]

def a11c7 : List (List GAct) := [[A 0 2 35936 [5,5,5,6,6,6,6,6,9,7,11,7,3,1,1,1,1,1,1,2,3,3], A 1 4 14496 [4,6,9,14,17,12,9,6,3,3,2,1,1,1,1,1,2,2,2], A 2 5 19840 [31,4,2,1,1,1,1,1,1,2,2,1], A 2 6 54608 [22,6,3,1,1,1,1,1,4,8], A 3 3 44928 [4,6,9,16,39,6,3,2,1,1,1,1,2,3,2]], [A 0 2 35888 [5,5,5,6,6,6,6,7,11,6,11,6,3,2,1,1,1,1,2,3,2], A 1 4 14368 [4,6,10,15,17,12,9,6,5,2,1,1,1,1,2,2,2], A 2 5 19904 [31,5,2,1,1,1,1,1,2,2,1], A 2 6 54640 [22,6,3,2,1,1,1,3,9], A 3 3 44992 [4,6,9,17,38,6,3,2,1,1,1,1,1,2,3,1]], [A 0 2 35872 [4,5,5,5,6,6,7,7,11,6,12,6,3,2,1,1,1,1,1,2,3,1], A 1 4 14352 [4,6,10,15,17,12,9,6,5,2,1,1,1,1,1,2,2,1], A 2 5 19936 [31,5,2,1,1,1,1,1,1,2,2], A 2 0 20288 [22,6,3,2,1,1,1,1,4,7], A 3 3 45008 [4,6,9,17,38,7,3,2,1,1,1,1,1,2,3]], [A 0 2 35856 [4,4,5,5,5,6,6,7,8,9,5,11,6,3,2,1,1,1,1,1,2,3], A 1 4 14304 [4,6,10,16,16,11,10,6,5,2,1,1,1,1,1,1,2,2], A 2 5 19968 [32,5,2,1,1,1,1,1,1,2,1], A 2 0 20320 [22,6,3,2,1,1,1,1,1,5,5], A 3 3 45040 [4,5,8,15,42,7,3,2,1,1,1,1,1,1,2,2]], [A 0 2 35872 [3,4,4,4,5,5,6,6,7,7,9,5,11,6,3,1,1,1,1,1,1,1,2,2], A 2 5 20000 [32,5,3,1,1,1,1,1,1,2], A 2 0 20400 [22,6,3,2,1,1,1,1,1,1,4,5], A 3 3 45072 [3,5,7,13,31,17,6,3,2,1,1,1,1,1,2,2]], [A 0 2 35856 [3,3,4,4,5,5,6,6,7,8,8,5,12,6,3,2,1,1,1,1,1,1,2,1], A 2 6 55040 [22,6,3,2,1,1,1,1,1,1,1,5,3], A 3 3 45104 [3,4,7,12,28,21,7,3,2,1,1,1,1,1,1,2,1]], [A 0 2 35840 [3,3,3,4,4,5,5,6,7,7,10,6,12,7,3,2,1,1,1,1,1,1,1,2], A 2 6 55152 [22,5,3,2,1,1,1,1,1,1,1,1,2,6], A 3 3 45088 [2,3,5,8,15,42,8,3,2,1,1,1,1,1,1,1,1]], [A 0 2 35856 [2,3,3,3,4,4,5,5,6,7,8,8,5,13,7,3,2,1,1,1,1,1,1,1,1], A 2 6 55280 [21,6,3,2,1,1,1,1,1,1,1,1,1,2,5]], [A 0 2 35888 [2,2,2,3,3,3,4,4,5,6,6,7,9,6,13,8,4,2,1,1,1,1,1,1,1], A 2 0 20640 [21,6,3,2,1,1,1,1,1,1,1,1,1,1,3,3]], [A 0 2 35888 [1,1,2,2,2,2,3,3,3,4,4,5,6,7,9,7,14,8,4,2,1,1,1,1,1,1,1], A 2 6 55520 [21,6,3,2,1,1,1,1,1,1,1,1,1,1,1,3,2]], [A 0 2 35936 [1,1,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,6,7,7,5,13,7,4,2,2,1,1,1,1,1]], [A 0 2 35888 [1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,5,6,8,8,6,13,8,4,3,1,1,1,1,1], A 2 0 20816 [21,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2]]]

def a11 : List (List GAct) := a11c0 ++ a11c1 ++ a11c2 ++ a11c3 ++ a11c4 ++ a11c5 ++ a11c6 ++ a11c7

def r14v1c0 : List Row := [R b0 19905 26705 35808 46610 14225 23305 55856 62480, R b1 19905 26705 35696 46610 14225 23305 55920 62480, R b2 19905 26705 35632 46610 14225 23305 56032 62480, R b3 19905 26705 35552 46610 14225 23305 56112 62480, R b4 19905 26705 35472 46610 14225 23305 56192 62480, R b5 19905 26705 35408 46610 14225 23305 56256 62480, R b6 19905 26705 35360 46610 14225 23305 56320 62480, R b7 19905 26705 35296 46610 14225 23305 56400 62480, R b8 19905 26705 35248 46610 14225 23305 56464 62480, R b9 19905 26705 35184 46610 14225 23305 56512 62480, R b10 19905 26705 35168 46610 14225 23305 56560 62480, R b11 19905 26705 35104 46610 14225 23305 56608 62480]

def r14v1c1 : List Row := [R b12 19905 26705 34130 46610 14225 23305 56672 62480, R b13 19905 26705 34130 46610 14240 23305 56736 62480, R b14 19905 26705 34130 46610 14288 23305 56832 62480, R b15 19905 26705 34130 46610 14288 23305 56912 62480, R b16 19905 26705 34130 46610 14336 23305 57008 62480, R b17 19905 26705 34130 46610 14368 23305 57056 62480, R b18 19905 26705 34130 46610 14416 23305 57152 62480, R b19 19905 26705 34130 46610 14416 23305 57184 62480, R b20 19905 26705 34130 46610 14464 23305 57280 62480, R b21 19905 26705 34130 46610 14480 23305 57312 62480, R b22 19905 26705 34130 46610 14528 23305 57376 62480, R b23 19905 26705 34130 46610 14544 23305 57424 62480]

def r14v1c2 : List Row := [R b24 19905 26705 34130 46610 14592 23305 57488 62480, R b25 19905 26705 34130 46610 14608 23305 57520 62480, R b26 19905 26705 34130 46610 14608 23305 57520 62480, R b27 19905 26705 34130 46610 14608 23305 57536 62480, R b28 19905 26705 34130 46610 14624 23305 57568 62480, R b29 19905 26705 34130 46610 14608 23305 57552 62480, R b30 19905 26705 34130 46610 14608 23305 57536 62480, R b31 19905 26705 34130 46610 14608 23305 57520 62480, R b32 19905 26705 34130 46610 14624 23305 57536 62480, R b33 19905 26705 34130 46610 14624 23305 57536 62480, R b34 19905 26705 34130 46610 14624 23305 57504 62480, R b35 19905 26705 34130 46610 14640 23305 57504 62480]

def r14v1c3 : List Row := [R b36 19905 26705 34130 46610 14656 23305 57504 62480, R b37 19905 26705 34130 46610 14656 23305 57456 62480, R b38 19905 26705 34130 46610 14656 23305 57424 62480, R b39 19905 26705 34130 46610 14672 23305 57408 62480, R b40 19905 26705 34130 46610 14704 23305 57408 62480, R b41 19905 26705 34130 46610 14704 23305 57344 62480, R b42 19905 26705 34130 46610 14720 23305 57312 62480, R b43 19905 26705 34130 46610 14736 23305 57264 62480, R b44 19905 26705 34130 46610 14768 23305 57248 62480, R b45 19905 26705 34130 46610 14768 23305 57168 62480, R b46 19905 26705 34130 46610 14800 23305 57136 62480, R b47 19905 26705 34130 46610 14880 23305 57152 62480]

def r14v1c4 : List Row := [R b48 19905 26705 34130 46610 14864 23305 57056 62480, R b49 19905 26705 34130 46610 14800 23305 56912 62480, R b50 19905 26705 34944 46610 14768 23305 55712 62480, R b51 19905 26705 35008 46610 14225 23305 55376 62480, R b52 19905 26705 35072 46610 14225 23305 55360 62480, R b53 19905 26705 35136 46610 14225 23305 55328 62480, R b54 19905 26705 35200 46610 14225 23305 55280 62480, R b55 19905 26705 35280 46610 14225 23305 55280 62480, R b56 19905 26705 35344 46610 14225 23305 55248 62480, R b57 19905 26705 35392 46610 14225 23305 55200 62480, R b58 19905 26705 35456 46610 14225 23305 55152 62480, R b59 19905 26705 35520 46610 14225 23305 55136 62480]

def r14v1c5 : List Row := [R b60 19905 26705 35584 46610 14225 23305 55104 62480, R b61 19905 26705 35632 46610 14225 23305 55056 62480, R b62 19905 26705 35696 46610 14225 23305 55024 62480, R b63 19905 26705 35744 46610 14225 23305 54976 62480, R b64 19905 26705 35808 46610 14768 23305 54960 62480, R b65 19905 26705 35856 46610 14752 23305 54912 62480, R b66 19905 26705 35904 46610 14784 23305 54864 62480, R b67 19905 26705 35952 46610 14784 23305 54816 62480, R b68 19905 26705 36016 46610 14816 23305 54800 62480, R b69 19905 26705 36048 46610 14816 23305 54736 62480, R b70 19905 26705 36096 46610 14848 18704 54672 62480, R b71 19905 26705 36144 46610 14864 23305 54656 62480]

def r14v1c6 : List Row := [R b72 19905 26705 36192 46610 14880 23305 54608 62480, R b73 19905 26705 36224 46610 14896 23305 54560 62480, R b74 20400 26705 36272 46610 14928 23305 50000 62480, R b75 19905 26705 36288 46610 14928 23305 54464 62480, R b76 20352 26705 36240 46610 14944 23305 50000 62480, R b77 19905 26705 36176 46610 14912 19248 54384 62480, R b78 19905 26705 36144 46610 14912 19344 54384 62480, R b79 19905 26705 36096 46610 14912 19440 54384 62480, R b80 19905 26705 36048 46610 14912 19520 54448 62480, R b81 19905 26705 36016 44736 14864 19616 54464 62480, R b82 19905 26705 35984 44800 14704 19696 54512 62480, R b83 19905 26705 35936 44880 14576 19776 54528 62480]

def r14v1c7 : List Row := [R b84 19905 26705 35936 44928 14496 19840 54608 62480, R b85 19905 26705 35888 44992 14368 19904 54640 62480, R b86 20288 26705 35872 45008 14352 19936 50000 62480, R b87 20320 26705 35856 45040 14304 19968 50000 62480, R b88 20400 26705 35872 45072 14225 20000 50000 62480, R b89 19905 26705 35856 45104 14225 23305 55040 62480, R b90 19905 26705 35840 45088 14225 23305 55152 62480, R b91 19905 26705 35856 46610 14225 23305 55280 62480, R b92 20640 26705 35888 46610 14225 23305 50000 62480, R b93 19905 26705 35888 46610 14225 23305 55520 62480, R b94 19905 26705 35936 46610 14225 23305 50000 62480, R b95 20816 26705 35888 46610 14225 23305 50000 62480]

def r14v1 : List Row := r14v1c0 ++ r14v1c1 ++ r14v1c2 ++ r14v1c3 ++ r14v1c4 ++ r14v1c5 ++ r14v1c6 ++ r14v1c7

theorem st11 : stepRows [bankOf r4v1, bankOf r7v1, bankOf r13v1, bankOf r16v0] r14v0 a11 = r14v1 := by decide +kernel

def a12c0 : List (List GAct) := [[A 1 3 58400 [19,27,3,1,2,4,7,10,12,11], A 2 8 0 [16,8,6,4,4,3,3,2,2]], [A 1 5 31744 [9,8,8,6,5,4,3,2,2,2,1,2,3,6,9,11,10,5], A 2 8 0 [16,8,6,4,3,3,2,2,2,2]], [A 1 5 31760 [9,9,8,7,5,4,3,2,2,2,2,4,7,10,11,9,2], A 2 8 0 [16,7,6,4,3,3,2,2,2,2,1]], [A 1 5 31760 [9,9,8,7,5,4,3,3,1,1,2,2,3,6,9,11,9,4], A 2 8 0 [16,7,5,4,3,3,2,2,2,2,2]], [A 1 5 31744 [9,9,8,7,6,4,4,2,1,1,2,2,3,5,8,11,9,5], A 2 8 0 [16,7,5,4,3,3,2,2,2,2,2]], [A 1 5 31744 [8,9,8,7,6,5,4,2,1,1,1,2,2,3,6,8,10,9,4], A 2 8 0 [16,6,5,4,3,3,2,2,2,2,2,1]], [A 1 5 31728 [8,9,8,7,6,5,4,1,1,1,1,1,1,1,1,2,3,5,8,10,9,4], A 2 8 0 [16,6,4,4,3,3,2,2,2,2,2,2]], [A 1 5 31728 [8,9,8,8,7,5,3,1,1,1,1,1,1,1,2,2,4,6,8,9,8,2], A 2 8 0 [16,6,4,3,3,2,2,2,2,2,2,2,2]], [A 1 5 31728 [8,9,9,8,7,5,3,1,1,1,1,1,1,2,2,3,5,7,9,8,5], A 2 8 0 [16,5,4,3,3,2,2,2,2,2,2,2,1,1,1]], [A 1 5 31712 [8,9,9,8,7,6,2,1,1,1,1,1,1,1,1,2,2,4,6,8,8,8,1], A 2 8 0 [16,5,4,3,2,2,2,2,2,2,2,1,1,1,1,1,1]], [A 1 5 31712 [8,9,9,8,7,6,2,1,1,1,1,1,1,1,1,2,2,3,5,7,8,8,4], A 2 8 0 [16,4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31696 [8,9,9,8,7,6,2,1,1,1,1,1,1,1,1,1,1,2,2,3,5,7,8,7,3], A 2 8 0 [16,4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a12c1 : List (List GAct) := [[A 1 5 31696 [8,9,9,8,8,6,1,1,2,2,1,1,1,1,1,2,1,2,3,5,7,8,7,2], A 2 8 0 [16,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31696 [7,8,9,9,8,7,2,2,2,2,1,1,1,1,1,1,1,2,3,4,6,7,7,4], A 2 8 0 [16,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31680 [7,8,9,9,8,7,2,2,2,2,1,1,1,1,1,1,1,1,2,3,4,6,7,7,3], A 2 8 0 [16,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31696 [7,8,9,9,8,7,2,2,2,2,2,1,1,1,1,1,1,1,1,2,3,5,7,7,6], A 2 0 26640 [17,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 7 45120 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31680 [7,8,9,9,9,7,2,3,2,2,2,1,1,1,1,1,1,1,2,3,5,6,6,6,1], A 2 6 44912 [17,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 4 31488 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 5 31696 [7,8,9,9,9,7,3,3,3,2,2,1,1,1,1,1,1,2,3,5,6,6,6], A 2 0 26512 [18,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 58048 [17,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 1 5 31680 [7,8,9,9,9,7,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,6,6,4], A 2 0 26464 [18,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 57904 [17,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 1 5 31696 [7,8,9,10,9,7,4,3,3,2,2,1,1,1,1,1,1,1,2,3,5,5,5,5], A 2 0 26384 [19,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 7 45712 [18,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 5 31696 [6,8,9,10,10,7,4,4,3,2,2,1,1,1,1,1,1,2,3,5,5,5,5], A 2 0 26320 [19,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 57488 [18,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2]], [A 1 5 31712 [6,8,9,10,10,8,5,4,3,2,1,1,1,1,1,1,1,2,3,4,5,5,5], A 2 0 26240 [20,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 4 30608 [19,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,1]], [A 1 3 58416 [16,24,10,5,5,4,2,1,1,1,1,1,1,1,2,3,5,8,5], A 1 5 31712 [6,8,9,10,10,8,5,5,3,2,1,1,1,1,1,1,1,2,3,4,4,5,5], A 2 0 26144 [21,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 57120 [19,3,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4]], [A 1 5 31728 [6,8,9,10,10,9,6,5,3,2,1,1,1,1,1,1,2,3,4,4,5,4], A 2 0 26064 [21,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 56944 [20,3,2,1,1,1,1,1,1,2,2,2,3,3,4,1]]]

def a12c2 : List (List GAct) := [[A 1 5 31744 [6,7,9,10,11,9,6,5,4,2,1,1,1,1,1,1,2,3,3,4,4,5], A 2 0 25984 [22,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 56816 [20,4,1,1,1,1,1,1,1,2,2,2,3,4,4]], [A 1 5 31744 [6,7,9,10,11,10,7,5,3,2,1,1,1,1,1,1,2,3,3,4,4,4], A 2 0 25904 [23,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 56672 [21,4,1,1,1,1,1,1,2,2,3,3,4,3]], [A 1 5 31728 [5,7,9,10,11,10,7,6,4,2,1,1,1,1,1,1,2,2,3,3,4,4,1], A 2 0 25824 [23,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 2 56592 [21,4,2,1,1,1,1,1,2,2,3,4,5]], [A 1 5 31744 [5,7,9,10,11,11,8,6,3,2,1,1,1,1,2,2,2,2,3,3,4,2], A 2 0 25728 [24,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 2 56448 [22,4,2,1,1,1,1,2,2,3,4,5]], [A 1 5 31712 [5,6,8,10,11,12,8,7,4,2,1,1,1,1,1,1,1,2,2,2,3,3,4], A 2 0 25664 [25,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56384 [22,4,2,1,1,1,1,1,2,2,3,4,4]], [A 1 5 31728 [5,6,8,10,11,13,8,7,4,2,1,1,1,1,1,1,1,1,1,2,2,2,3,3,1], A 2 0 25568 [25,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56304 [22,5,2,1,1,1,1,1,2,2,3,4,3]], [A 1 5 31712 [4,6,7,9,11,13,9,8,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3], A 2 0 25504 [26,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56240 [22,5,2,1,1,1,1,1,1,2,2,3,4,2]], [A 0 6 38400 [12,20,11,6,4,4,4,1,1,4,3,3,2,1,1,1,1,1,2,2,4,7,1], A 1 5 31696 [5,6,8,10,11,13,9,7,4,2,1,1,1,1,1,2,1,2,2,2,3,3,1], A 2 0 25424 [27,4,2,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56176 [22,5,3,1,1,1,1,1,1,2,3,4,3]], [A 0 6 38448 [12,20,10,6,4,4,4,2,1,4,4,3,2,1,1,1,1,1,1,2,3,6,3], A 1 5 31664 [4,6,7,9,11,14,10,8,4,2,2,1,1,1,1,1,1,1,1,1,2,2,3,3], A 2 0 25360 [27,5,2,1,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56112 [23,5,3,1,1,1,1,1,2,2,3,5]], [A 0 6 38448 [11,19,11,7,5,5,4,1,5,4,3,2,1,1,1,1,1,2,3,5,4], A 1 5 31664 [4,5,7,9,10,12,10,9,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 2 0 25280 [28,5,2,1,1,1,1,1,1,1,1,2,2,1], A 2 2 56080 [23,6,2,2,1,1,1,1,1,2,3,4,1]], [A 0 6 38480 [11,19,11,7,5,5,4,1,5,4,3,2,2,1,1,1,1,2,2,4,5], A 1 3 58336 [11,22,15,10,9,5,3,2,2,1,1,1,1,2,2,4,5], A 1 5 31680 [4,5,7,9,11,13,11,9,5,3,2,1,2,1,1,1,1,1,1,2,2,3,1], A 2 0 25200 [29,5,2,1,1,1,1,1,1,1,1,2,2], A 2 2 56048 [23,6,2,2,1,1,1,1,1,1,2,3,4]], [A 0 6 38512 [10,18,11,8,5,5,5,2,5,4,3,2,1,1,1,1,1,1,2,3,5,2], A 1 3 58320 [11,22,15,11,9,5,3,2,2,1,1,1,1,2,3,5,2], A 1 5 31696 [4,5,7,9,11,14,12,8,5,3,2,2,2,1,1,1,1,1,2,2,3], A 2 0 25104 [29,5,2,1,1,1,1,1,1,1,1,2,2], A 2 2 56016 [23,7,2,2,1,1,1,1,1,2,3,4]]]

def a12c3 : List (List GAct) := [[A 0 6 38544 [10,18,11,8,5,6,4,2,6,4,3,2,1,1,1,1,1,1,2,3,6], A 1 3 58288 [10,23,15,11,9,6,3,2,2,1,1,1,2,2,4,4], A 1 5 31696 [3,5,6,8,10,12,14,10,6,4,3,2,2,1,1,1,1,1,2,2,2], A 2 0 25040 [30,5,2,1,1,1,1,1,1,1,2,2], A 2 2 56000 [23,7,3,2,1,1,1,1,1,2,3,3]], [A 0 6 38576 [9,17,11,8,6,6,5,2,6,4,3,2,2,1,1,1,1,1,2,3,5], A 1 3 58256 [10,23,15,11,9,6,3,2,2,1,1,1,1,1,2,3,5], A 1 5 31712 [3,4,6,8,10,12,15,11,6,4,3,2,2,1,1,1,1,1,2,2,1], A 2 0 24944 [31,5,2,1,1,1,1,1,1,1,2,1], A 2 2 55984 [23,7,3,2,1,1,1,1,1,1,2,3,2]], [A 0 6 38624 [8,15,13,9,6,6,5,2,6,4,3,2,2,1,1,1,1,1,1,2,3,4], A 1 3 58192 [9,24,15,12,9,5,4,2,2,1,1,1,1,1,2,3,4], A 1 5 31712 [3,4,6,8,10,12,14,11,7,5,3,2,2,1,1,1,1,1,2,2], A 2 0 24880 [31,6,2,1,1,1,1,1,1,1,2], A 2 2 55984 [23,8,3,2,1,1,1,1,1,1,2,3,1]], [A 0 6 38640 [8,14,14,9,7,6,4,3,6,4,3,2,2,1,1,1,1,1,2,3,4], A 1 3 58176 [8,16,20,14,9,6,4,3,2,1,1,1,1,1,2,3,4], A 1 5 31728 [3,4,6,8,10,12,14,12,7,5,3,2,2,1,1,1,1,2,2], A 2 0 24800 [32,5,2,1,1,1,1,1,1,1,1,1], A 2 2 55984 [23,8,3,2,1,1,1,1,1,1,1,2,3]], [A 0 6 38704 [7,12,17,9,7,7,4,6,5,4,3,2,1,1,1,1,1,2,3,3], A 1 3 58112 [7,14,21,15,10,6,4,3,2,1,1,1,1,1,1,2,3,3], A 1 5 31712 [3,4,6,8,10,12,14,12,8,5,3,2,2,1,1,1,1,1,2], A 2 0 24736 [32,6,3,1,1,1,1,1,1,1], A 2 2 55968 [24,8,3,2,1,1,1,1,1,1,1,2,2]], [A 0 6 38736 [6,11,18,9,8,7,4,6,5,4,3,2,2,1,1,1,1,2,3,2], A 1 3 58080 [7,13,21,16,10,6,4,3,2,2,1,1,1,1,1,2,3,2], A 1 5 31728 [2,3,5,7,9,11,14,12,11,7,4,3,2,1,1,1,1,2], A 2 0 24656 [33,6,2,1,1,1,1,1,1,1], A 2 2 55968 [24,8,4,2,1,1,1,1,1,1,1,2,1]], [A 0 6 38816 [5,9,16,8,8,7,7,4,6,5,4,3,2,1,1,1,1,1,1,2,4], A 1 3 58016 [6,11,22,16,10,7,5,3,2,2,1,1,1,1,1,1,2,4], A 1 5 31696 [2,3,4,6,8,10,13,12,12,8,6,3,2,1,1,1,1,1,1,1], A 2 0 24624 [33,6,3,1,1,1,1,1,1], A 2 2 55968 [24,8,4,2,1,1,1,1,1,1,1,1,2]], [A 0 6 38880 [4,7,14,11,8,8,7,5,6,5,4,3,2,2,1,1,1,1,1,2,3], A 1 3 57952 [5,9,21,16,11,8,5,4,3,2,2,1,1,1,1,1,2,3], A 1 5 31696 [2,3,4,5,7,10,12,13,12,9,6,4,3,1,1,1,1,1,1], A 2 0 24544 [34,6,3,1,1,1,1,1], A 2 2 55968 [24,9,4,2,1,1,1,1,1,1,1,1,1]], [A 0 6 38944 [4,6,11,15,8,8,8,5,6,5,3,3,2,2,1,1,1,1,1,1,2,2], A 1 3 57872 [4,7,22,16,11,9,6,4,3,2,2,1,1,1,1,1,1,2,2], A 1 5 31680 [1,2,3,4,6,8,10,13,11,12,9,6,4,2,1,1,1,1,1], A 2 0 24496 [34,7,3,1,1,1,1], A 2 2 55968 [24,9,4,3,1,1,1,1,1,1,1,1]], [A 0 6 39008 [3,4,7,14,8,8,8,8,5,5,5,4,3,2,2,1,1,1,1,1,1,2,2], A 1 3 57808 [4,6,23,16,11,8,6,4,3,2,2,1,1,1,1,1,1,1,2,2], A 1 5 31664 [1,1,2,3,4,6,8,10,12,11,12,9,7,4,2,1,1,1,1], A 2 0 24448 [35,6,3,2,1,1], A 2 2 55984 [25,9,4,2,2,1,1,1,1,1,1]], [A 0 6 39104 [3,3,5,10,15,8,8,7,5,5,5,4,3,2,2,1,1,1,1,1,1,1,1,1,2], A 1 3 57712 [3,5,9,21,16,9,7,5,4,3,2,2,1,1,1,1,1,1,1,2,1], A 1 5 31632 [1,1,1,2,3,4,6,8,10,11,10,12,10,7,4,2,2,1,1], A 2 0 24480 [35,6,3,2,1,1], A 2 2 56016 [25,9,5,2,2,1,1,1,1,1]], [A 0 6 39184 [2,2,3,5,10,14,8,9,7,5,5,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1], A 1 3 57600 [2,4,5,22,15,9,8,6,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2], A 1 5 31616 [1,1,1,1,2,3,4,6,8,11,10,10,12,10,8,3,2,2,1], A 2 0 24496 [35,7,3,1,1,1], A 2 2 56016 [25,9,5,3,2,1,1,1,1]]]

def a12 : List (List GAct) := a12c0 ++ a12c1 ++ a12c2 ++ a12c3

def r15v1c0 : List Row := [R b63 26640 26705 47705 59090 27800 31696 37520 45120, R b64 19905 26705 47705 59090 31488 31680 44912 48905, R b65 26512 26705 58048 59090 27800 31696 37520 48905, R b66 26464 26705 57904 59090 27800 31680 37520 48905, R b67 26384 26705 47705 59090 27800 31696 37520 45712, R b68 26320 26705 57488 59090 27800 31696 37520 48905, R b69 26240 26705 47705 59090 30608 31712 37520 48905, R b70 26144 26705 57120 58416 27800 31712 37520 48905, R b71 26064 26705 56944 59090 27800 31728 37520 48905, R b72 25984 26705 56816 59090 27800 31744 37520 48905, R b73 25904 26705 56672 59090 27800 31744 37520 48905, R b74 25824 26705 56592 59090 27800 31728 37520 48905]

def r15v1c1 : List Row := [R b75 25728 26705 56448 59090 27800 31744 37520 48905, R b76 25664 26705 56384 59090 27800 31712 37520 48905, R b77 25568 26705 56304 59090 27800 31728 37520 48905, R b78 25504 26705 56240 59090 27800 31712 37520 48905, R b79 25424 26705 56176 59090 27800 31696 38400 48905, R b80 25360 26705 56112 59090 27800 31664 38448 48905, R b81 25280 26705 56080 59090 27800 31664 38448 48905, R b82 25200 26705 56048 58336 27800 31680 38480 48905, R b83 25104 26705 56016 58320 27800 31696 38512 48905, R b84 25040 26705 56000 58288 27800 31696 38544 48905, R b85 24944 26705 55984 58256 27800 31712 38576 48905, R b86 24880 26705 55984 58192 27800 31712 38624 48905]

def r15v1c2 : List Row := [R b87 24800 26705 55984 58176 27800 31728 38640 48905, R b88 24736 26705 55968 58112 27800 31712 38704 48905, R b89 24656 26705 55968 58080 27800 31728 38736 48905, R b90 24624 26705 55968 58016 27800 31696 38816 48905, R b91 24544 26705 55968 57952 27800 31696 38880 48905, R b92 24496 26705 55968 57872 27800 31680 38944 48905, R b93 24448 26705 55984 57808 27800 31664 39008 48905, R b94 24480 26705 56016 57712 27800 31632 39104 48905, R b95 24496 26705 56016 57600 27800 31616 39184 48905]

def r15v1 : List Row := r15v1c0 ++ r15v1c1 ++ r15v1c2

theorem st12 : stepRows [bankOf r5v1, bankOf r8v1, bankOf r13v1] r15v0 a12 = r15v1 := by decide +kernel

def a13c0 : List (List GAct) := [[A 2 3 57344 [1,1,1,1,2,3,6,10,15,8,7,6,3,2,4,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1], A 3 0 26496 [33,7,4,2,1,1], A 4 2 49456 [2,1,1,1,1,1,1,1,2,3,6,18,25,12,7,4,3,2,2,2,1], A 5 6 56576 [11,6,4,3,2,1,1,1,1,1,1,1]], [A 2 3 57296 [1,1,1,1,1,2,3,5,9,15,7,8,6,4,2,4,4,3,3,2,2,2,2,1,1,1,1,1,1,1,1], A 3 0 26480 [33,8,3,2,1,1], A 4 2 49344 [2,1,1,1,1,1,1,1,2,3,6,19,25,12,7,5,3,3,2], A 5 6 56688 [10,6,4,3,2,1,1,1,1,1,1,1,1]], [A 2 3 57312 [1,1,1,1,1,1,2,3,5,9,14,8,8,6,4,5,4,4,3,3,2,2,2,2,2,1,1], A 3 0 26528 [33,8,4,2,1], A 4 2 49248 [3,1,1,1,1,1,1,2,3,7,22,23,12,7,5,4,2], A 5 6 56832 [10,6,4,3,2,1,1,1,1,1,1,1,1]], [A 2 3 57344 [1,1,1,1,1,1,1,2,4,6,10,12,10,7,5,4,5,4,4,3,3,3,2,2,2,1], A 3 0 26592 [31,9,4,2,1,1], A 4 2 49168 [3,1,1,1,1,1,1,2,3,7,24,22,12,8,5,4], A 5 6 56944 [9,6,4,3,2,2,1,1,1,1,1,1,1]], [A 2 3 57328 [1,1,1,1,1,1,1,1,2,4,7,10,10,10,7,5,4,5,4,4,4,3,3,3,2,1], A 3 0 26656 [28,11,4,3,1,1], A 4 2 49120 [3,2,1,1,1,1,2,3,7,29,19,12,8,5,2], A 5 6 57072 [9,6,4,3,2,1,1,1,1,1,1,1,1,1]], [A 2 3 57376 [2,2,1,1,1,1,2,3,5,9,14,11,7,6,6,5,5,4,4,3,3,1], A 3 0 26720 [27,11,5,3,1,1], A 4 2 49088 [3,2,1,1,1,1,1,2,4,11,26,18,12,7,5,1], A 5 6 57168 [8,6,4,3,2,2,1,1,1,1,1,1,1,1]], [A 3 0 26832 [27,11,5,3,1,1], A 4 2 49072 [4,2,1,1,1,1,1,2,5,17,29,15,9,6,2], A 5 5 24944 [19,7,3,2,1,1], A 5 6 57280 [8,6,4,3,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 26944 [26,11,5,3,2,1], A 4 2 49056 [4,2,1,1,1,1,1,2,4,14,30,16,10,7,2], A 5 6 57392 [8,5,4,3,2,2,1,1,1,1,1,1,1,1,1]], [A 3 0 27072 [26,11,5,3,2,1], A 4 2 49088 [4,2,1,1,1,1,1,1,2,6,30,20,13,8,5], A 5 6 57504 [8,5,4,3,2,2,1,1,1,1,1,1,1,1,1]], [A 3 0 27152 [25,12,5,3,2,1], A 4 2 49088 [4,2,1,1,1,1,1,1,2,6,30,20,13,9,4], A 5 6 57584 [7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27248 [25,12,5,3,2,1], A 4 2 49136 [4,2,2,1,1,1,1,1,3,11,25,19,13,8,4], A 5 6 57680 [7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27344 [25,11,6,3,2,1], A 4 2 49184 [4,3,1,1,1,1,1,1,3,11,24,19,13,9,4], A 5 6 57776 [7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1]]]

def a13c1 : List (List GAct) := [[A 3 0 27472 [24,12,6,3,1,1,1], A 4 2 49232 [5,2,2,1,1,1,1,3,12,26,17,13,9,3], A 5 6 57872 [7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27552 [23,12,6,3,2,1,1], A 4 2 49264 [5,3,2,1,1,1,3,12,30,16,11,8,3], A 5 6 57952 [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27648 [23,11,7,3,2,1,1], A 4 2 49360 [5,3,2,1,1,1,2,7,29,18,13,9,5], A 5 6 58032 [6,4,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27744 [22,11,7,4,2,1,1], A 4 2 49488 [5,3,2,1,1,1,1,3,12,24,16,12,9,6], A 5 6 58128 [6,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27840 [22,11,7,4,2,1,1], A 4 2 49632 [5,3,2,1,1,1,1,2,6,28,16,12,9,7,2], A 5 6 58208 [6,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 27920 [21,11,7,4,2,1,1,1], A 4 2 49744 [4,3,2,1,1,1,1,1,1,2,8,26,15,12,9,7,2], A 5 6 58272 [6,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28016 [21,11,7,4,2,1,1,1], A 4 2 49872 [4,3,2,1,1,1,1,1,1,1,4,30,14,11,9,7,5], A 5 6 58352 [6,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28096 [20,11,7,4,3,1,1,1], A 4 2 49984 [4,3,2,1,1,1,1,1,1,1,2,9,24,12,11,9,7,6], A 5 6 58416 [6,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 61248 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,6,8,13,8,9,8,7,5,4,3,3], A 3 0 28176 [20,11,7,4,3,1,1,1], A 4 2 50112 [4,3,2,1,1,1,1,1,1,1,2,6,26,12,10,9,7,6,2], A 4 4 19968 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,10,24,3,3,3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2], A 5 6 58496 [6,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 61136 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,8,13,9,7,8,7,6,4,4,3,3,1], A 3 0 28224 [19,11,7,5,3,1,1,1], A 4 2 50192 [4,3,2,1,1,1,1,1,1,1,2,5,27,11,9,8,7,6,5], A 4 4 20064 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,7,27,3,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 5 6 58544 [6,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60992 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,3,8,11,7,6,7,7,6,5,4,3,3,2,2], A 3 0 28288 [19,11,7,5,3,1,1,1], A 4 2 50304 [4,3,2,1,1,1,1,1,1,1,2,4,28,10,9,8,6,6,5,2], A 4 4 20160 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,5,29,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2], A 5 6 58608 [6,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60848 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,6,9,6,4,5,6,6,5,5,4,3,3,2,2,2,1], A 3 0 28352 [19,11,7,5,2,2,1,1], A 4 2 50416 [4,3,2,1,1,1,1,1,1,1,2,3,11,18,9,8,7,7,6,5,4], A 4 4 20272 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,4,30,3,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 5 6 58672 [5,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]]]

def a13c2 : List (List GAct) := [[A 3 0 28416 [18,11,8,5,2,2,1,1], A 4 2 50512 [4,3,2,1,1,1,1,1,1,1,2,3,9,20,8,7,7,6,5,5,5,3], A 5 6 58720 [5,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28464 [17,11,8,5,3,2,1,1], A 4 2 50592 [4,2,2,1,1,1,1,1,1,1,1,2,3,7,22,7,6,6,6,5,5,5,5,1], A 5 6 58768 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28512 [17,11,8,5,3,2,1,1], A 4 2 50672 [4,2,2,1,1,1,1,1,1,1,1,2,3,6,23,6,5,5,5,6,5,4,5,5], A 5 6 58816 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28560 [16,11,9,5,3,2,1,1], A 4 2 50768 [4,2,2,1,1,1,1,1,1,1,1,2,3,4,25,4,4,4,4,4,5,4,4,4,4,5], A 5 6 58848 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28624 [15,11,9,5,3,2,1,1,1], A 4 2 50864 [3,3,2,1,1,1,1,1,1,1,2,2,3,7,21,3,3,3,3,3,3,4,4,4,4,4,4,4], A 5 6 58912 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28656 [15,11,9,5,3,2,1,1,1], A 4 2 50928 [3,2,2,1,1,1,1,1,1,1,1,2,2,3,6,22,2,2,2,2,2,2,2,3,3,3,4,3,3,3,4,4,2], A 5 6 58928 [5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60768 [2,2,2,3,3,3,3,4,4,9,4,3,2,2,1,1,1,1,1,1,2,2,3,4,4,5,4,4,4,3,3,3,3], A 3 0 28688 [14,11,9,6,3,2,1,1,1], A 4 2 50992 [3,2,2,1,1,1,1,1,1,1,1,2,3,4,15,11,3,2,3,2,3,3,3,4,4,3,3,3,4,4,2], A 5 6 58960 [4,4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60816 [3,3,3,3,3,4,4,5,10,3,2,2,1,1,1,1,1,1,1,2,2,3,4,4,5,5,4,4,3,3,3,2], A 3 0 28736 [13,11,10,6,3,2,1,1,1], A 4 2 51072 [3,2,2,1,1,1,1,1,1,1,1,2,3,4,13,13,2,1,1,1,2,1,1,2,2,2,2,3,3,4,3,3,3,3,4,3], A 5 6 59008 [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60864 [3,3,3,4,4,5,5,11,3,2,2,1,1,1,1,1,1,2,2,3,4,4,5,5,5,4,4,3,3,1], A 3 0 28784 [11,11,10,7,3,2,2,1,1], A 4 2 51088 [3,3,2,1,1,1,1,1,1,2,3,4,7,20,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,3,4,4,1], A 5 6 59040 [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 7 60928 [4,4,4,5,5,6,11,3,2,2,1,1,1,1,1,2,2,3,4,5,5,5,5,4,4,4,2], A 3 0 28816 [10,11,10,7,4,2,2,1,1], A 4 2 50928 [4,3,2,2,2,2,4,6,25,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,4,4,5,3], A 5 6 59040 [3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28848 [9,10,11,7,4,3,2,1,1], A 4 2 50784 [5,4,3,3,5,8,22,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4,4,4,5,5,2], A 5 6 59024 [2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28864 [7,10,10,9,5,3,2,1,1], A 4 2 50720 [5,4,4,4,7,26,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,4,5,6,3], A 5 6 59040 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a13c3 : List (List GAct) := [[A 3 0 28912 [5,8,9,10,6,4,2,1,1,1,1], A 4 2 50672 [5,4,4,5,9,23,1,1,1,1,1,1,2,2,2,3,3,4,5,5,5,6,3], A 5 6 59040 [1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 0 28928 [3,7,8,9,9,5,2,2,1,1,1], A 4 2 50624 [6,5,5,8,26,1,1,1,1,1,1,1,1,2,2,3,3,4,5,5,5,6,3], A 5 6 59040 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 0 28912 [2,7,8,9,9,5,3,2,1,1,1], A 4 2 50560 [6,5,6,10,23,1,1,1,1,1,1,2,2,2,3,4,5,5,5,6,6], A 5 6 58928 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 0 28896 [1,5,7,8,9,7,4,3,2,1,1], A 4 2 50496 [6,6,7,13,18,1,1,1,1,1,2,2,2,3,4,5,6,6,7,4], A 5 6 58832 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,1]], [A 3 0 28880 [1,5,7,8,9,7,4,3,2,1,1], A 4 2 50448 [7,7,9,27,1,1,1,1,1,2,2,2,3,4,5,6,6,7,4], A 5 6 58736 [1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3]], [A 3 0 28848 [1,5,6,7,9,8,5,3,2,1,1], A 4 2 50384 [7,7,10,26,1,1,1,1,1,2,2,3,3,4,5,6,6,8,2], A 5 6 58624 [1,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2,2,3,2]], [A 3 0 28816 [3,5,6,8,10,6,4,3,2,1], A 4 2 50320 [7,8,12,23,1,1,1,1,1,2,2,3,4,5,6,6,7,6], A 5 6 58512 [1,1,1,1,2,2,2,2,2,2,3,3,2,2,3,3,1]], [A 3 0 28800 [2,5,6,7,9,8,4,3,2,1,1], A 4 2 50256 [8,9,15,18,1,1,1,1,1,2,2,3,4,5,6,7,8,4], A 5 6 58384 [1,1,1,2,2,2,2,2,3,3,3,3,3,4,1]], [A 1 1 31840 [9,8,7,6,6,4,2,1,2,1,1,1,4,6,9,10,10,9], A 3 0 28784 [3,4,5,7,9,8,5,3,2,2], A 4 2 50192 [8,9,16,17,1,1,1,1,1,2,2,3,4,5,7,7,9,2], A 5 6 58272 [1,1,1,2,2,2,2,3,3,3,3,3,4,3]], [A 1 1 31840 [9,8,7,7,6,4,2,2,2,2,4,6,9,10,10,8], A 3 0 28752 [3,4,5,6,8,9,5,3,3,2], A 4 2 50128 [8,10,19,14,1,1,1,1,2,2,3,4,6,7,8,9], A 5 6 58144 [1,1,2,2,2,2,3,3,4,4,4,5]], [A 1 1 31808 [9,8,7,7,6,4,2,2,1,1,2,3,4,7,9,10,9,5], A 3 0 28752 [1,2,3,4,5,7,9,7,4,3,2,1], A 4 2 50064 [9,11,30,1,1,1,1,1,2,2,3,4,6,7,8,9], A 5 6 58016 [1,1,2,2,2,3,3,4,4,4,5,2]], [A 1 1 31728 [8,8,7,7,6,4,3,2,1,1,2,1,2,3,5,7,9,9,8,3], A 3 0 28720 [1,1,2,2,3,4,6,8,8,5,3,3,2], A 4 2 49984 [9,12,30,1,1,1,1,2,3,4,6,7,8,9,2], A 5 6 57888 [1,1,2,2,3,3,4,4,4,5,4]]]

def a13c4 : List (List GAct) := [[A 1 1 31728 [9,8,7,7,6,4,3,2,1,2,1,1,2,3,5,7,9,9,8,2], A 3 0 28688 [2,1,1,2,3,4,6,8,8,5,4,2,2], A 4 2 49920 [10,13,28,1,1,1,2,2,3,4,6,8,9,8], A 5 6 57760 [1,1,2,2,3,3,4,5,5,6,1]], [A 0 7 61744 [15,11,8,6,4,2,1,1,24,20,4], A 1 1 31792 [9,9,8,9,6,4,2,2,1,1,2,3,5,7,9,9,9,1], A 3 0 28640 [3,1,1,2,3,4,6,9,7,5,3,2,2], A 4 2 49856 [10,13,28,1,1,1,1,2,3,4,6,8,9,9], A 5 5 22416 [5,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57632 [1,1,2,3,3,4,5,5,6,3]], [A 1 1 31824 [9,9,8,9,6,4,3,1,2,1,2,3,5,7,9,9,9], A 3 0 28592 [3,1,1,1,2,3,4,6,9,7,5,3,2,1], A 4 2 49792 [10,14,27,1,1,1,1,2,3,4,6,8,9,9], A 5 5 22448 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57488 [1,2,3,3,4,5,6,6,3]], [A 0 7 61600 [14,11,8,6,4,2,1,1,1,1,1,21,18,7], A 1 1 31840 [9,9,9,9,6,4,3,1,2,2,3,5,7,9,10,8], A 3 0 28560 [4,1,1,1,2,3,4,6,9,6,5,3,2,1], A 4 2 49760 [10,14,28,1,1,1,2,2,3,4,6,8,9,7], A 5 5 22496 [5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57376 [1,1,2,3,4,5,6,6,5]], [A 0 7 61536 [14,11,8,6,4,2,1,1,1,1,1,1,20,18,7], A 1 1 31840 [9,9,9,10,6,4,2,1,1,2,2,3,5,7,9,10,7], A 3 0 28512 [5,1,1,2,3,4,6,9,6,5,3,2,1], A 4 2 49712 [10,15,28,1,1,1,2,2,3,5,7,8,10,3], A 5 5 22512 [4,4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57264 [1,2,3,3,5,6,6,7]], [A 0 7 61472 [13,11,8,6,4,3,1,1,1,1,1,1,1,19,17,8], A 1 1 31840 [9,9,9,10,7,4,1,1,1,1,2,2,3,5,7,9,10,6], A 3 0 28464 [6,1,1,2,3,4,6,9,6,4,3,3], A 4 2 49664 [11,16,26,1,1,1,1,2,3,4,6,8,9,7], A 5 5 22528 [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57168 [1,2,3,4,5,6,7,5]], [A 0 7 61408 [13,11,8,6,4,3,1,1,1,1,1,1,1,1,17,17,9], A 1 1 31856 [9,9,9,10,7,4,1,1,1,1,1,2,2,4,6,8,10,9,2], A 3 0 28432 [7,1,1,1,2,3,5,8,7,5,4,3,1], A 4 2 49648 [11,16,24,2,1,1,1,1,1,1,2,3,5,7,8,10,2], A 5 5 22576 [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 57072 [1,2,3,4,5,6,7,5]], [A 0 7 61328 [13,10,8,6,4,3,2,1,1,1,1,1,1,1,1,16,16,10], A 1 1 31840 [9,9,9,10,8,3,1,1,1,1,1,1,2,2,3,5,8,9,9,4], A 3 0 28400 [7,1,1,1,2,3,5,7,8,5,4,3,1], A 4 2 49600 [11,16,24,2,1,1,1,1,1,1,2,3,5,7,8,10,2], A 5 5 22592 [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56976 [1,2,3,4,5,6,7,5]], [A 0 7 61264 [12,10,8,6,5,3,2,1,1,1,1,1,1,1,1,15,15,12], A 1 1 31840 [9,9,10,10,7,3,1,1,1,1,1,1,2,2,3,5,8,9,9,4], A 3 0 28368 [8,1,1,1,2,3,5,8,7,5,3,3,1], A 4 2 49568 [11,16,24,3,1,2,1,1,1,2,3,5,7,8,10,1], A 5 5 22624 [3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56896 [1,2,3,4,5,7,8,3]], [A 0 7 61216 [12,10,8,6,5,3,2,1,1,1,1,1,1,1,1,1,14,14,13], A 1 1 31840 [9,9,10,10,8,2,1,1,1,1,1,1,1,3,3,4,7,9,9,6], A 3 0 28336 [9,1,1,1,2,3,5,8,6,5,3,3,1], A 4 2 49520 [11,17,23,3,2,2,1,1,2,3,4,6,8,10,3], A 5 5 22656 [3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56784 [1,2,3,4,6,7,9,1]], [A 0 7 61152 [11,10,8,6,5,3,2,1,1,1,1,1,1,1,1,1,1,2,15,13,11], A 1 1 31824 [8,9,10,11,8,2,1,1,1,1,1,1,1,2,3,3,5,7,9,8,4], A 3 0 28320 [9,2,1,1,1,2,4,6,7,5,4,3,3], A 4 2 49504 [11,17,23,4,2,1,1,1,1,1,2,3,5,7,8,9], A 5 5 22688 [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56688 [1,2,3,4,6,7,9,1]], [A 0 7 61088 [11,10,8,6,4,3,2,2,1,1,1,1,1,1,1,1,2,2,14,13,11], A 1 1 31808 [8,9,10,11,8,2,1,1,1,1,2,2,2,3,3,5,7,8,8,4], A 3 0 28288 [10,2,1,1,2,3,5,8,5,4,3,3,1], A 4 2 49488 [11,17,23,4,2,1,1,1,1,1,1,2,3,5,7,9,7], A 5 5 22720 [2,2,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56608 [1,2,3,4,6,7,9,1]]]

def a13c5 : List (List GAct) := [[A 0 7 61024 [11,9,8,6,5,3,2,2,1,1,1,1,1,1,1,1,2,2,13,12,11,2], A 1 1 31792 [8,9,10,11,8,2,1,1,1,1,2,2,2,2,3,3,5,7,9,8,1], A 3 0 28256 [10,2,1,1,1,2,3,5,8,5,4,3,3], A 4 2 49456 [11,17,23,5,2,1,1,1,1,1,1,2,3,5,7,9,6], A 5 5 22736 [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56496 [1,2,3,5,7,8,7]], [A 0 7 60976 [10,9,8,6,5,3,3,2,1,1,1,1,1,1,2,2,2,13,11,11,3], A 1 1 31792 [8,9,10,11,9,1,1,1,1,2,2,2,2,3,3,4,6,8,8,5], A 3 0 28240 [10,3,1,1,1,2,3,5,7,5,4,3,2,1], A 4 2 49440 [11,17,23,5,3,1,1,1,1,1,2,3,5,6,8,8], A 5 5 22784 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56416 [1,2,3,5,7,8,7]], [A 0 7 60912 [10,9,7,6,5,4,2,2,1,1,1,1,1,1,1,2,2,2,2,11,10,10,5], A 1 1 31776 [8,9,10,11,9,1,1,1,2,2,2,2,2,3,2,4,6,7,8,6], A 3 0 28208 [11,3,1,1,1,2,3,5,6,4,4,3,3,1], A 4 2 49408 [11,18,22,6,3,2,1,1,1,2,3,5,6,8,7], A 5 5 22816 [2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56368 [1,1,2,3,5,7,8,6]], [A 0 7 60864 [10,9,7,6,5,4,2,2,1,1,1,1,1,1,2,2,2,2,11,9,9,8], A 1 1 31760 [8,9,10,11,8,2,1,1,2,2,2,2,2,3,2,3,5,7,7,7,2], A 3 0 28208 [11,3,1,1,1,1,1,2,4,7,4,4,3,3,2], A 4 2 49392 [11,18,22,6,3,1,1,1,1,1,1,1,2,4,5,7,9,2], A 5 5 22864 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 5 6 56368 [1,1,1,2,3,4,6,8,7]], [A 0 7 60800 [9,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,2,3,10,8,9,9], A 1 1 31728 [7,8,9,11,10,3,1,1,2,2,3,3,2,2,2,3,4,6,7,7,3], A 3 0 28176 [12,3,1,1,1,1,2,3,6,5,4,3,3,2,1], A 4 2 49376 [11,18,22,6,4,1,2,1,1,1,2,3,5,6,9,4], A 5 5 22880 [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 5 6 56336 [1,1,1,1,2,3,5,6,8,5]], [A 0 7 60752 [9,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,3,3,10,7,8,9,1], A 1 1 31712 [7,8,9,11,10,2,1,1,1,2,2,3,3,2,1,2,3,3,4,6,7,6,2], A 3 0 28176 [12,3,1,1,1,1,1,2,3,6,4,3,3,2,2,2,1], A 4 2 49376 [11,18,22,7,3,2,1,1,1,1,1,2,3,5,6,9,3], A 5 5 22928 [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 5 6 56336 [1,1,1,1,1,2,3,4,6,8,5]], [A 0 7 60704 [9,8,7,6,5,4,3,2,2,1,1,1,1,2,2,2,3,3,9,7,7,8,3], A 1 1 31696 [7,8,9,11,10,3,1,1,2,3,3,3,2,1,2,3,3,4,6,6,6,2], A 3 0 28160 [13,3,2,1,1,1,2,3,6,4,3,3,2,2,2], A 4 2 49360 [10,17,24,7,4,2,1,1,1,1,1,1,2,4,5,7,8], A 5 5 22976 [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 5 6 56304 [2,1,1,1,1,1,2,3,5,7,9]], [A 0 7 60656 [8,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,3,3,4,7,6,6,7,6], A 1 1 31664 [6,8,9,10,10,4,1,1,1,2,3,3,3,2,1,1,2,2,2,3,4,6,6,6], A 3 0 28160 [13,4,1,1,1,1,1,2,3,5,3,3,2,2,2,2,2], A 4 2 49344 [10,17,24,7,4,2,1,1,1,1,1,1,2,3,4,6,9,2], A 5 5 23040 [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 5 6 56272 [2,2,2,1,1,2,3,5,6,9]], [A 0 7 60592 [8,7,7,6,5,4,3,2,2,1,1,1,1,1,1,2,2,3,3,4,7,5,6,6,8], A 1 1 31632 [6,7,8,10,11,5,1,1,1,2,3,3,3,2,2,2,2,2,2,3,5,5,5,5], A 3 0 28144 [14,3,2,1,1,1,1,2,4,4,3,2,2,2,2,2,2], A 4 2 49344 [10,17,24,8,4,2,1,1,1,1,1,1,2,3,4,6,8,2], A 5 5 23104 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 5 6 56272 [3,2,1,1,1,1,2,3,5,6,8]], [A 0 7 60560 [8,7,6,6,5,4,3,3,2,1,1,1,1,1,2,2,3,3,4,7,5,5,5,6,5], A 1 1 31616 [6,7,8,10,11,5,1,1,1,2,3,3,3,3,2,1,2,1,1,1,2,3,5,5,5,4], A 3 0 28128 [14,4,1,1,1,1,1,1,2,4,3,3,2,2,2,2,2,2], A 4 2 49328 [10,17,24,8,5,2,1,1,1,1,1,1,2,3,4,6,9], A 5 5 23184 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 56224 [4,2,1,1,1,1,2,3,5,6,7]], [A 0 7 60512 [7,7,6,6,5,4,3,3,2,2,1,1,1,1,2,2,3,3,4,7,4,4,4,5,6,3], A 1 1 31584 [6,7,8,10,11,5,1,1,1,2,3,4,4,2,2,1,1,1,1,1,1,2,3,4,4,4,5,1], A 3 0 28128 [15,4,1,1,1,1,1,1,2,4,3,2,2,2,2,1,1,1,1,1,1], A 4 2 49328 [10,17,24,8,5,3,1,1,1,1,1,1,2,3,4,6,8], A 5 5 23248 [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 56192 [4,2,2,1,1,1,2,4,5,7,4]], [A 0 7 60464 [7,7,6,5,5,4,3,3,2,2,1,1,1,1,1,2,2,3,4,5,5,4,3,3,4,5,6,1], A 1 1 31568 [5,6,8,9,11,7,2,1,2,3,4,4,3,2,2,1,1,1,1,1,1,2,3,4,4,4,4], A 3 0 28128 [15,4,2,1,1,1,1,1,2,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49328 [10,17,24,9,5,3,1,1,1,1,1,1,2,2,3,5,8,2], A 5 5 23312 [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 56176 [5,2,2,1,1,1,2,4,5,7,3]]]

def a13c6 : List (List GAct) := [[A 0 7 60416 [7,6,6,5,5,4,3,3,2,2,2,1,1,1,1,2,2,3,4,5,5,3,3,3,3,4,5,5], A 1 1 31552 [5,6,7,9,11,8,2,1,2,3,4,5,3,3,1,1,1,1,1,1,1,2,3,4,4,4,3], A 3 0 28144 [15,5,2,1,1,1,1,1,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49328 [9,16,25,10,6,3,1,1,1,1,1,1,2,2,3,5,7,2], A 5 5 23376 [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 5 6 56192 [5,2,2,1,1,1,1,2,4,5,8,1]], [A 0 7 60384 [6,6,5,5,5,4,4,3,3,2,2,1,1,1,1,2,2,3,4,5,5,3,3,2,2,3,3,4,6], A 1 1 31552 [5,6,7,9,11,8,3,3,4,5,4,4,2,1,1,1,1,1,2,3,4,3,3,4,1], A 3 0 28144 [16,5,2,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49344 [9,15,26,10,6,3,2,1,1,1,1,1,1,1,2,3,4,7,2], A 5 5 23472 [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 5 6 56160 [6,2,2,2,1,2,3,4,6,5]], [A 0 7 60336 [6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,2,2,3,4,5,5,3,2,2,1,1,2,2,3,4,5,1], A 1 1 31536 [4,6,7,8,11,10,3,3,5,6,4,3,2,1,1,1,1,1,1,2,3,3,3,3,4], A 3 0 28080 [16,5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49360 [9,15,26,10,7,3,1,1,1,1,1,1,1,1,1,2,3,5,7], A 5 5 23504 [9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 5 6 56144 [6,2,1,1,1,1,1,1,1,2,3,4,7,2]], [A 0 7 60320 [6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,2,2,3,4,5,5,3,2,2,1,1,1,1,1,1,2,2,3,4,3], A 1 1 31536 [4,5,7,8,10,11,4,3,5,6,5,3,2,1,1,1,1,1,1,2,3,2,2,3,3,2], A 3 0 27952 [18,5,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49280 [9,15,26,11,7,3,2,2,2,1,1,2,3,5,7], A 5 5 23600 [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 5 6 56048 [7,2,2,1,2,1,2,3,4,6,3]], [A 0 7 60368 [6,5,5,5,5,4,4,4,3,2,2,2,2,3,5,6,6,4,2,2,1,1,1,1,1,2,2,3,4,3], A 1 1 31552 [4,5,7,8,10,11,5,5,7,6,3,2,1,1,1,1,1,1,1,2,2,2,2,2,3,3], A 3 0 27856 [19,6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49264 [9,15,26,12,7,3,2,2,1,1,1,1,2,3,5,6], A 5 5 23648 [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 5 6 56016 [7,3,1,1,1,1,1,1,2,3,4,6,2]], [A 0 7 60432 [6,5,5,5,5,5,4,4,3,3,2,4,5,5,8,4,3,2,1,1,1,1,1,2,2,3,5,1], A 1 1 31584 [4,5,6,8,10,12,5,6,8,5,3,2,1,1,1,1,1,1,2,2,2,2,2,3,3], A 3 0 27728 [21,8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49216 [9,14,27,13,7,4,3,1,1,1,1,2,3,5,5], A 5 5 23728 [11,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 55952 [7,3,2,1,1,1,1,1,2,2,3,5,4]], [A 0 7 60464 [6,5,5,5,5,5,4,4,4,3,4,6,5,8,5,3,2,1,1,1,1,2,2,3,4,2], A 1 1 31584 [4,5,6,8,10,12,5,6,8,6,3,2,1,1,1,1,1,1,1,2,1,1,1,2,2,2,3], A 3 0 27584 [24,7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 4 2 49200 [8,13,29,13,7,4,3,1,1,1,1,1,2,3,6,3], A 5 5 23776 [11,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 55920 [7,3,2,1,1,1,1,1,1,1,1,2,2,4,5]], [A 0 7 60528 [6,5,6,5,5,5,5,5,4,6,8,9,5,4,2,1,1,1,1,2,2,3,5], A 1 1 31616 [3,4,6,7,10,12,7,6,9,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1], A 4 2 49184 [7,6,7,13,17,11,4,6,4,2,2,1,1,1,1,2,3,6,2], A 5 5 23888 [12,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 55904 [7,4,2,1,1,1,2,1,1,1,2,3,4,3]], [A 0 7 60560 [5,5,5,6,5,5,5,5,5,7,7,10,5,3,2,1,1,1,1,1,2,3,4,2], A 1 1 31616 [3,4,6,7,10,12,8,7,9,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 4 2 49184 [6,5,6,10,19,14,5,7,4,2,1,1,1,1,1,2,3,6,2], A 5 5 23968 [12,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2], A 5 6 55904 [8,4,2,1,1,2,2,1,1,2,3,5,1]], [A 0 7 60592 [5,5,5,6,6,6,5,5,5,8,6,10,5,3,1,1,1,1,1,1,2,3,4,1], A 1 1 31744 [3,4,6,8,11,13,9,10,7,4,2,3,2,1,1,1,1,1,1,1,1,2,2,2], A 4 2 49168 [6,5,6,10,19,14,6,7,4,2,1,1,1,1,1,2,3,5,2], A 5 5 24144 [13,5,2,1,1,1,1,1,1,1,1,1,1,2,1], A 5 6 55872 [8,4,2,2,2,2,1,1,1,2,3,5]], [A 0 7 60624 [5,5,5,6,6,6,6,6,8,7,11,6,3,2,1,1,1,1,1,2,3,4], A 1 1 31904 [4,5,7,10,14,15,10,7,4,2,4,2,1,1,1,1,1,1,2,2,2], A 4 2 49168 [6,5,5,9,18,16,7,7,4,2,1,1,1,1,1,1,2,3,6], A 5 5 24352 [14,5,2,1,1,1,1,1,1,1,1,1,2,1], A 5 6 55888 [9,4,2,2,2,2,1,1,1,2,3,4]], [A 0 7 60672 [5,5,5,6,6,6,6,6,9,7,11,6,3,2,1,1,1,1,2,3,4], A 1 1 32032 [4,6,8,11,15,14,10,7,4,4,2,1,1,1,1,1,2,2,2], A 4 2 49184 [6,5,5,9,18,16,7,8,4,2,1,1,1,1,1,1,2,4,4], A 5 5 24544 [16,4,2,1,1,1,1,1,1,1,1,1,2], A 5 6 55872 [9,5,2,2,2,2,1,1,2,3,4]]]

def a13c7 : List (List GAct) := [[A 0 7 60688 [5,5,5,6,6,6,6,6,9,7,11,7,3,2,1,1,1,1,2,3,3], A 1 1 32112 [4,6,8,12,16,13,10,7,4,3,2,1,1,1,1,1,2,2,2], A 4 2 49200 [5,5,5,7,14,15,12,6,7,3,2,1,1,1,1,1,1,2,4,3], A 5 5 24688 [16,5,2,1,1,1,1,1,1,1,1,2], A 5 6 55904 [9,5,3,2,1,2,2,1,1,2,4,1]], [A 0 7 60720 [5,5,5,6,6,6,6,7,11,12,8,4,2,2,1,1,1,1,2,3,2], A 1 1 32240 [4,6,9,13,17,12,10,7,5,2,2,1,1,1,2,2,2], A 4 2 49200 [5,4,4,5,10,19,14,7,8,4,2,1,1,1,1,1,2,3,4], A 5 5 24880 [17,5,2,1,1,1,1,1,1,1,2], A 5 6 55904 [10,5,3,2,2,2,1,1,2,4,1]], [A 0 7 60736 [4,5,5,5,6,6,7,7,11,6,12,6,3,2,1,1,1,1,1,2,3,1], A 1 1 32272 [4,6,9,13,17,12,10,7,5,3,1,1,1,1,1,2,2,1], A 4 2 49216 [5,4,4,5,10,19,15,7,7,4,2,1,1,1,1,1,1,2,3,3], A 5 5 25008 [18,5,2,1,1,1,1,1,1,2], A 5 6 55952 [10,5,3,2,1,1,1,1,2,1,2,4]], [A 0 7 60768 [4,4,5,5,5,6,6,7,9,9,13,7,3,2,2,1,1,1,1,2,3], A 1 1 32304 [3,5,8,12,17,13,11,8,6,3,1,1,1,1,1,1,2,2], A 4 2 49216 [4,4,3,4,6,12,18,12,7,7,4,2,1,1,1,1,1,2,3,3], A 5 5 25136 [19,5,2,1,1,1,1,1,2], A 5 6 55952 [10,5,4,2,1,1,1,2,2,2,3]], [A 0 7 60752 [4,4,4,5,5,6,6,7,8,10,13,8,4,2,1,1,1,1,1,1,2,2], A 1 1 32352 [3,5,8,12,17,13,11,9,6,3,1,1,1,1,1,1,2,1], A 4 2 49248 [4,3,3,3,4,8,17,18,8,9,4,2,2,1,1,1,2,3,3], A 5 5 25232 [19,5,2,1,1,1,1,1,2], A 5 6 56048 [10,6,3,2,1,1,1,1,1,2,1,2,2]], [A 4 2 49280 [3,3,3,2,3,5,9,18,16,8,8,4,2,1,1,1,1,1,2,3,2], A 5 5 25360 [20,5,2,1,1,1,1,1,1], A 5 6 56080 [10,6,4,2,1,1,1,1,2,1,2,2]], [A 4 2 49360 [3,2,2,2,2,2,3,5,10,19,13,8,7,4,2,2,1,1,1,1,1,2,3], A 5 5 25424 [20,5,3,1,1,1,1,1], A 5 6 56160 [10,6,4,2,1,1,1,1,1,1,2,2,1]], [A 2 3 57728 [4,7,13,16,8,7,7,2,1,5,4,3,3,2,2,1,1,1,1,1,1,1,2,3], A 4 2 49392 [2,2,2,1,1,1,1,1,1,2,3,6,12,16,13,10,6,3,2,1,1,1,1,1,1,2,3], A 5 5 25440 [21,5,2,2,1,1,1], A 5 6 56160 [11,6,4,2,1,1,1,1,1,2,3]], [A 0 7 60720 [2,2,2,3,3,3,4,4,5,6,6,7,9,6,13,8,4,2,1,1,1,1,1,1,1], A 2 3 57664 [4,6,11,16,8,8,8,3,2,5,4,3,3,2,2,1,1,1,1,1,1,1,2,2], A 4 2 49440 [2,2,1,1,1,1,1,1,1,1,1,1,3,5,10,18,14,10,6,3,2,2,1,1,1,1,1,2,2], A 5 5 25408 [21,5,2,1,1,1,1,1], A 5 6 56272 [11,6,4,2,1,1,1,1,1,1,2,2]], [A 2 3 57600 [3,4,7,12,15,8,8,6,2,5,4,3,3,2,2,2,1,1,1,1,1,1,2,2], A 3 0 26512 [33,6,3,2,1,1,1,1], A 4 2 49520 [2,2,2,2,3,4,9,26,16,9,6,3,2,1,1,1,1,1,1,2,2], A 5 5 25376 [21,5,2,1,1,1,1,1], A 5 6 56304 [11,6,4,3,2,1,1,1,1,3]], [A 2 3 57504 [3,3,5,9,13,8,8,8,6,2,5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,2], A 3 0 26512 [33,7,3,1,1,1,1,1], A 4 2 49616 [1,1,1,1,1,1,1,1,1,2,3,6,17,24,11,7,4,2,2,1,1,1,1,1,1,1,2], A 5 5 25344 [21,5,2,2,1,1,1], A 5 6 56400 [11,6,4,3,2,1,1,1,1,2,1]], [A 2 3 57440 [2,2,3,5,9,13,7,9,7,6,3,5,4,3,3,2,2,2,1,1,1,1,1,1,1,2], A 3 0 26496 [33,7,3,2,1,1,1], A 4 2 49568 [1,1,1,1,1,1,1,1,1,1,2,3,7,22,20,10,6,4,3,2,2,1,1,1,2], A 5 6 56464 [11,7,4,2,2,1,1,1,1,1,2]]]

def a13 : List (List GAct) := a13c0 ++ a13c1 ++ a13c2 ++ a13c3 ++ a13c4 ++ a13c5 ++ a13c6 ++ a13c7

def r16v1c0 : List Row := [R b0 26496 32385 49456 57344 19905 26705 56576 62480, R b1 26480 32385 49344 57296 19905 26705 56688 62480, R b2 26528 32385 49248 57312 19905 26705 56832 62480, R b3 26592 32385 49168 57344 19905 26705 56944 62480, R b4 26656 32385 49120 57328 19905 26705 57072 62480, R b5 26720 32385 49088 57376 19905 26705 57168 62480, R b6 26832 32385 49072 59090 19905 24944 57280 62480, R b7 26944 32385 49056 59090 19905 26705 57392 62480, R b8 27072 32385 49088 59090 19905 26705 57504 62480, R b9 27152 32385 49088 59090 19905 26705 57584 62480, R b10 27248 32385 49136 59090 19905 26705 57680 62480, R b11 27344 32385 49184 59090 19905 26705 57776 62480]

def r16v1c1 : List Row := [R b12 27472 32385 49232 59090 19905 26705 57872 62480, R b13 27552 32385 49264 59090 19905 26705 57952 62480, R b14 27648 32385 49360 59090 19905 26705 58032 62480, R b15 27744 32385 49488 59090 19905 26705 58128 62480, R b16 27840 32385 49632 59090 19905 26705 58208 62480, R b17 27920 32385 49744 59090 19905 26705 58272 62480, R b18 28016 32385 49872 59090 19905 26705 58352 62480, R b19 28096 32385 49984 59090 19905 26705 58416 62480, R b20 28176 32385 50112 59090 19968 26705 58496 61248, R b21 28224 32385 50192 59090 20064 26705 58544 61136, R b22 28288 32385 50304 59090 20160 26705 58608 60992, R b23 28352 32385 50416 59090 20272 26705 58672 60848]

def r16v1c2 : List Row := [R b24 28416 32385 50512 59090 19905 26705 58720 62480, R b25 28464 32385 50592 59090 19905 26705 58768 62480, R b26 28512 32385 50672 59090 19905 26705 58816 62480, R b27 28560 32385 50768 59090 19905 26705 58848 62480, R b28 28624 32385 50864 59090 19905 26705 58912 62480, R b29 28656 32385 50928 59090 19905 26705 58928 62480, R b30 28688 32385 50992 59090 19905 26705 58960 60768, R b31 28736 32385 51072 59090 19905 26705 59008 60816, R b32 28784 32385 51088 59090 19905 26705 59040 60864, R b33 28816 32385 50928 59090 19905 26705 59040 60928, R b34 28848 32385 50784 59090 19905 26705 59024 62480, R b35 28864 32385 50720 59090 19905 26705 59040 62480]

def r16v1c3 : List Row := [R b36 28912 32385 50672 59090 19905 26705 59040 62480, R b37 28928 32385 50624 59090 19905 26705 59040 62480, R b38 28912 32385 50560 59090 19905 26705 58928 62480, R b39 28896 32385 50496 59090 19905 26705 58832 62480, R b40 28880 32385 50448 59090 19905 26705 58736 62480, R b41 28848 32385 50384 59090 19905 26705 58624 62480, R b42 28816 32385 50320 59090 19905 26705 58512 62480, R b43 28800 32385 50256 59090 19905 26705 58384 62480, R b44 28784 31840 50192 59090 19905 26705 58272 62480, R b45 28752 31840 50128 59090 19905 26705 58144 62480, R b46 28752 31808 50064 59090 19905 26705 58016 62480, R b47 28720 31728 49984 59090 19905 26705 57888 62480]

def r16v1c4 : List Row := [R b48 28688 31728 49920 59090 19905 26705 57760 62480, R b49 28640 31792 49856 59090 19905 22416 57632 61744, R b50 28592 31824 49792 59090 19905 22448 57488 62480, R b51 28560 31840 49760 59090 19905 22496 57376 61600, R b52 28512 31840 49712 59090 19905 22512 57264 61536, R b53 28464 31840 49664 59090 19905 22528 57168 61472, R b54 28432 31856 49648 59090 19905 22576 57072 61408, R b55 28400 31840 49600 59090 19905 22592 56976 61328, R b56 28368 31840 49568 59090 19905 22624 56896 61264, R b57 28336 31840 49520 59090 19905 22656 56784 61216, R b58 28320 31824 49504 59090 19905 22688 56688 61152, R b59 28288 31808 49488 59090 19905 22720 56608 61088]

def r16v1c5 : List Row := [R b60 28256 31792 49456 59090 19905 22736 56496 61024, R b61 28240 31792 49440 59090 19905 22784 56416 60976, R b62 28208 31776 49408 59090 19905 22816 56368 60912, R b63 28208 31760 49392 59090 19905 22864 56368 60864, R b64 28176 31728 49376 59090 19905 22880 56336 60800, R b65 28176 31712 49376 59090 19905 22928 56336 60752, R b66 28160 31696 49360 59090 19905 22976 56304 60704, R b67 28160 31664 49344 59090 19905 23040 56272 60656, R b68 28144 31632 49344 59090 19905 23104 56272 60592, R b69 28128 31616 49328 59090 19905 23184 56224 60560, R b70 28128 31584 49328 59090 19905 23248 56192 60512, R b71 28128 31568 49328 59090 19905 23312 56176 60464]

def r16v1c6 : List Row := [R b72 28144 31552 49328 59090 19905 23376 56192 60416, R b73 28144 31552 49344 59090 19905 23472 56160 60384, R b74 28080 31536 49360 59090 19905 23504 56144 60336, R b75 27952 31536 49280 59090 19905 23600 56048 60320, R b76 27856 31552 49264 59090 19905 23648 56016 60368, R b77 27728 31584 49216 59090 19905 23728 55952 60432, R b78 27584 31584 49200 59090 19905 23776 55920 60464, R b79 23305 31616 49184 59090 19905 23888 55904 60528, R b80 23305 31616 49184 59090 19905 23968 55904 60560, R b81 23305 31744 49168 59090 19905 24144 55872 60592, R b82 23305 31904 49168 59090 19905 24352 55888 60624, R b83 23305 32032 49184 59090 19905 24544 55872 60672]

def r16v1c7 : List Row := [R b84 23305 32112 49200 59090 19905 24688 55904 60688, R b85 23305 32240 49200 59090 19905 24880 55904 60720, R b86 23305 32272 49216 59090 19905 25008 55952 60736, R b87 23305 32304 49216 59090 19905 25136 55952 60768, R b88 23305 32352 49248 59090 19905 25232 56048 60752, R b89 23305 32385 49280 59090 19905 25360 56080 62480, R b90 23305 32385 49360 59090 19905 25424 56160 62480, R b91 23305 32385 49392 57728 19905 25440 56160 62480, R b92 23305 32385 49440 57664 19905 25408 56272 60720, R b93 26512 32385 49520 57600 19905 25376 56304 62480, R b94 26512 32385 49616 57504 19905 25344 56400 62480, R b95 26496 32385 49568 57440 19905 26705 56464 62480]

def r16v1 : List Row := r16v1c0 ++ r16v1c1 ++ r16v1c2 ++ r16v1c3 ++ r16v1c4 ++ r16v1c5 ++ r16v1c6 ++ r16v1c7

theorem st13 : stepRows [bankOf r6v1, bankOf r10v1, bankOf r12v1, bankOf r13v1, bankOf r14v1, bankOf r15v1] r16v0 a13 = r16v1 := by decide +kernel

def a14c0 : List (List GAct) := [[A 1 3 57136 [1,1,1,1,2,4,8,17,39,11,8,2,1], A 2 2 48336 [2,3,5,9,12,15,10,9,7,5,4,3,2,1,1,1,1,1,1,1,1,1,1]], [A 1 3 57152 [1,1,1,1,2,3,6,12,42,15,8,3,1], A 2 2 48432 [2,2,3,5,10,16,14,8,8,6,4,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 0 13808 [10,9,12,9,5,2,1,1,3,7,13,14,10], A 1 3 57232 [1,1,1,2,2,4,8,18,40,10,7,2], A 2 2 48560 [1,1,2,3,6,11,14,13,8,7,6,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13792 [10,9,12,9,5,2,1,1,3,7,13,14,10], A 1 3 57312 [2,2,2,3,6,12,42,15,9,3], A 2 2 48608 [1,1,2,3,5,10,14,11,8,7,7,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 0 13776 [10,9,12,9,5,2,1,1,3,8,15,13,8], A 1 3 57280 [1,1,1,2,2,3,6,13,40,16,8,3], A 2 2 48704 [1,1,1,1,2,3,5,10,12,10,8,7,6,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13776 [10,9,12,9,5,2,1,1,3,8,15,13,8], A 1 3 57248 [1,1,1,1,2,2,3,6,12,40,16,8,3], A 2 2 48768 [1,1,1,1,2,3,4,8,9,11,9,6,6,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13760 [10,9,11,9,5,2,1,1,1,3,8,15,14,7], A 1 3 57232 [1,1,1,1,1,2,2,3,6,13,40,14,8,3], A 2 2 48848 [1,1,1,1,1,1,2,3,5,8,10,9,8,5,6,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 0 13776 [10,9,11,8,5,3,1,1,1,3,8,16,14,6], A 1 3 57216 [2,1,1,1,1,2,3,4,8,20,32,12,7,2], A 2 2 48896 [1,1,1,1,1,1,1,2,3,5,7,10,8,7,5,5,6,5,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 0 13776 [10,9,10,9,5,3,1,1,1,3,9,17,13,5], A 1 3 57184 [2,1,1,1,1,1,2,2,3,6,13,38,14,8,3], A 2 2 48960 [2,1,1,1,1,1,1,2,3,5,6,9,8,6,5,5,5,5,5,4,3,3,2,2,2,1,1,1,1,1,1,2]], [A 0 0 13776 [10,9,10,8,6,3,1,1,1,4,10,17,13,3], A 1 3 57200 [2,1,1,1,1,1,1,2,2,3,6,13,40,13,7,2], A 2 2 49008 [2,1,1,1,1,1,1,1,2,2,4,7,7,7,6,5,4,4,5,5,4,4,3,3,2,2,2,2,1,1,1,2,2]], [A 0 0 13792 [10,9,10,8,5,3,2,1,1,4,11,17,13,2], A 1 3 57184 [2,1,1,1,1,1,1,1,1,2,2,4,8,21,28,12,7,2], A 2 2 49072 [2,2,1,1,1,1,1,1,1,2,2,5,4,5,7,5,4,4,3,4,4,4,5,4,3,3,2,2,2,2,2,1,1,1,2,2]], [A 0 0 13792 [10,9,9,8,6,3,2,1,2,6,15,16,9], A 1 3 57216 [2,1,1,1,1,1,1,1,1,2,2,3,6,14,36,13,8,2], A 2 2 49104 [2,2,2,1,1,1,1,1,1,2,3,6,2,6,6,5,4,3,2,3,3,4,4,4,4,3,3,3,2,2,2,2,2,2,2]]]

def a14c1 : List (List GAct) := [[A 0 0 13840 [10,8,8,8,6,4,2,1,1,1,4,11,17,13,2], A 1 3 57200 [2,2,2,1,1,1,1,1,2,2,3,6,14,34,14,8,2], A 2 2 49152 [2,2,2,1,1,1,1,1,1,2,2,4,4,3,5,5,4,3,3,2,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,2,2,2]], [A 0 0 13840 [10,8,7,8,6,4,3,1,1,1,4,11,18,13,1], A 1 3 57232 [3,2,2,1,1,1,1,1,2,2,3,6,15,33,13,8,2], A 2 2 49184 [2,2,2,2,1,1,1,1,1,1,2,3,5,2,5,4,4,3,2,2,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,2,2,1]], [A 0 0 13856 [10,8,7,8,6,4,2,1,1,1,1,4,12,17,13,1], A 1 3 57248 [3,2,2,2,1,1,1,1,1,2,2,4,9,35,17,10,3], A 2 2 49200 [3,2,2,2,1,1,1,1,1,2,3,5,1,3,4,4,3,2,2,2,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,2,2]], [A 0 0 13872 [10,8,7,8,6,4,3,1,1,2,7,17,16,6], A 1 3 57280 [3,2,2,2,2,1,1,1,1,2,2,4,9,37,16,9,2], A 2 2 49184 [3,3,2,2,2,1,1,2,3,4,1,1,3,4,3,3,2,2,2,1,1,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,3,2,2,2,3,1]], [A 0 0 13904 [9,8,7,8,6,4,3,2,1,2,7,17,16,6], A 1 3 57280 [3,3,2,2,2,1,1,1,1,1,2,3,6,18,28,13,8,1], A 2 2 49152 [3,3,3,2,2,2,3,5,1,2,4,3,3,3,2,2,2,1,1,1,1,1,1,2,2,3,3,4,4,4,4,3,3,3,3,3,3,1]], [A 0 0 13920 [9,8,7,7,6,5,3,1,1,1,2,7,18,16,5], A 1 3 57344 [4,3,3,2,2,1,1,1,2,2,4,10,34,16,9,2], A 2 2 49104 [4,4,3,3,3,5,2,2,3,3,3,3,2,2,2,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,4,3,3,3,3,2]], [A 1 3 57360 [4,3,3,2,2,1,1,1,1,2,2,4,10,33,15,10,2]], [A 1 3 57408 [4,3,3,3,2,1,1,1,1,2,2,4,11,31,15,10,2]], [A 1 3 57408 [4,3,3,3,2,2,1,1,1,1,1,2,4,11,30,15,10,2]], [A 1 3 57472 [4,4,3,3,2,2,1,1,1,1,2,3,8,34,15,10,2]], [A 1 3 57504 [4,4,4,3,2,2,1,1,1,1,2,3,8,33,15,10,2]], [A 1 3 57552 [4,4,4,3,3,2,1,1,1,2,2,5,18,25,12,8,1]]]

def a14c2 : List (List GAct) := [[A 1 3 57568 [4,4,4,3,3,2,1,1,1,1,1,2,3,9,30,15,10,2]], [A 1 3 57616 [4,4,4,4,3,2,1,1,1,1,1,1,2,5,21,23,13,5]], [A 1 3 57664 [4,4,4,4,3,2,2,1,1,1,1,2,3,10,27,14,10,3]], [A 1 3 57712 [4,4,4,4,3,3,2,1,1,1,1,2,4,16,24,12,9,1]], [A 1 3 57744 [4,4,4,4,3,3,2,1,1,1,1,1,2,4,19,22,11,8,1]], [A 1 3 57808 [5,4,4,4,4,2,2,1,1,1,1,1,2,5,31,14,11,3]], [A 1 3 57856 [4,4,5,4,4,3,2,1,1,1,1,1,2,5,29,14,11,4]], [A 1 3 57904 [4,4,5,4,4,3,2,2,1,1,1,1,2,5,27,15,11,4]], [A 1 3 57952 [4,4,5,5,4,3,2,2,1,1,1,1,2,6,25,14,11,5]], [A 1 3 58000 [4,4,5,5,4,4,2,2,1,1,1,1,3,29,14,11,5]], [A 1 3 58048 [4,4,5,5,4,4,3,2,1,1,1,1,3,28,14,11,5]], [A 1 3 58096 [4,4,5,5,5,4,3,2,1,1,1,2,8,23,12,11,5]]]

def a14c3 : List (List GAct) := [[A 1 3 58144 [4,4,5,5,5,4,3,2,2,1,1,3,30,12,10,5]], [A 1 3 58176 [4,4,5,5,5,4,3,2,2,1,1,1,2,28,12,11,6]], [A 1 3 58224 [4,4,5,5,5,4,4,2,2,1,1,1,3,26,12,11,6]], [A 1 3 58256 [4,4,5,5,5,4,4,3,2,1,1,1,3,25,11,11,6,1]], [A 1 3 58288 [3,3,4,5,5,5,4,3,3,2,1,1,1,7,19,11,7,8,4]], [A 1 3 58320 [3,3,4,4,5,5,4,4,3,2,1,1,1,1,19,12,8,9,5,2]], [A 1 3 58368 [3,3,4,4,5,5,5,4,3,2,1,1,1,2,21,10,7,8,5,2]], [A 1 3 58384 [2,2,3,4,4,4,5,4,4,3,2,2,1,1,1,1,20,10,7,8,5,3]], [A 1 3 58416 [2,2,3,3,4,4,4,4,4,4,3,2,2,1,1,4,15,9,7,9,5,3,1]], [A 1 3 58432 [2,2,2,3,3,4,4,4,4,4,3,2,2,2,1,1,1,3,14,8,6,5,8,4,3,1]], [A 1 3 58464 [1,1,1,2,2,3,3,4,4,4,4,4,3,2,2,2,1,1,1,15,9,6,4,8,4,3,2]], [A 1 3 58464 [1,1,1,1,2,2,2,3,3,3,4,4,4,3,3,2,2,1,1,1,1,1,1,13,8,5,4,3,7,4,2,2,1]]]

def a14c4 : List (List GAct) := [[A 1 3 58416 [1,1,1,1,1,2,2,2,3,3,3,4,4,3,3,3,2,2,1,1,1,1,1,1,13,7,5,4,3,7,4,2,2,1,1]], [A 1 3 58288 [1,1,1,1,1,1,2,2,3,3,3,4,4,4,3,3,2,2,2,1,1,1,1,1,1,12,7,4,4,3,7,4,2,2,1,1]], [A 1 3 58208 [1,1,1,1,2,2,3,3,4,4,4,4,4,3,3,3,2,2,2,4,9,7,4,4,3,7,4,2,2,1]], [A 1 3 58144 [1,1,1,2,2,3,3,4,4,5,5,4,4,4,3,3,4,9,7,4,4,3,7,4,2,2,1]], [A 1 3 58080 [2,2,2,3,3,4,5,5,5,5,5,4,4,4,9,7,5,4,8,4,3,2,1]], [A 1 3 58000 [2,2,2,3,4,4,5,6,6,5,5,5,3,9,7,5,5,8,4,3,2,1]], [A 1 3 57920 [2,2,2,3,4,5,6,6,6,6,5,5,1,3,8,5,5,4,8,4,3,2,1]], [A 1 3 57840 [2,2,3,4,5,6,6,7,6,6,6,1,1,10,5,5,4,8,4,3,2]], [A 1 3 57760 [2,2,3,4,5,6,7,7,7,7,4,1,6,7,5,5,8,5,3,2]], [A 1 3 57696 [2,2,3,4,5,6,7,8,8,7,3,1,10,5,4,4,8,4,3,2]], [A 1 3 57616 [2,2,3,4,5,6,7,8,8,8,3,1,10,5,4,4,7,4,3,2]], [A 1 3 57536 [2,2,3,4,5,7,8,8,9,7,2,1,10,5,4,3,7,4,3,2]]]

def a14c5 : List (List GAct) := [[A 1 3 57440 [2,2,3,4,6,7,8,9,9,6,2,1,10,4,4,3,7,4,3,2]], [A 1 3 57360 [2,2,3,4,6,7,8,9,10,5,2,1,1,6,4,4,4,8,5,3,2], A 2 2 47568 [19,23,5,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,7,9,8]], [A 0 0 14576 [8,9,9,8,8,5,1,1,1,1,2,2,2,2,3,3,2,3,4,5,6,7,4], A 1 3 57280 [2,3,4,5,6,8,9,10,8,3,1,1,1,8,4,4,3,7,4,3,2]], [A 0 0 14512 [9,9,9,9,9,3,1,1,1,2,2,2,3,4,3,3,4,5,6,7,4], A 1 3 57200 [2,2,3,4,6,7,9,10,10,5,2,1,1,7,4,4,3,7,4,3,2], A 2 2 47584 [19,22,6,2,1,2,2,2,2,1,1,1,1,2,2,3,4,6,9,8]], [A 0 0 14496 [9,10,10,9,8,2,1,1,1,2,2,3,3,4,3,3,4,5,6,7,3], A 1 3 57104 [2,2,3,4,6,7,9,10,11,4,2,1,1,1,6,4,4,3,7,4,3,2]], [A 0 0 14432 [9,10,10,10,8,1,1,1,1,2,2,3,3,4,3,3,4,5,7,8,1], A 1 3 57040 [2,2,3,4,6,7,9,10,11,5,2,1,1,1,6,3,4,3,7,4,3,2], A 2 2 47600 [18,23,6,2,2,2,2,2,2,2,1,1,1,2,1,2,3,5,7,10,2]], [A 0 0 14400 [9,10,10,10,8,1,1,1,1,2,2,3,3,5,3,3,4,5,7,8], A 1 3 56928 [2,2,3,4,6,7,9,10,11,5,2,1,1,1,1,6,3,3,3,7,4,3,2], A 2 2 47632 [18,22,7,2,2,2,2,3,2,2,1,1,1,1,1,1,1,2,3,5,7,10]], [A 0 0 14336 [10,11,11,11,4,1,1,1,2,2,3,4,4,4,3,4,6,7,7], A 1 3 56848 [2,2,3,4,6,7,9,10,11,5,2,2,1,1,1,5,3,3,2,7,4,3,2,1], A 2 2 47632 [18,22,7,3,3,3,3,2,2,1,1,1,1,1,1,1,2,3,5,7,9]], [A 0 0 14336 [10,11,11,11,4,1,1,1,2,2,3,4,4,4,4,4,5,7,7], A 1 3 56752 [2,2,3,4,5,7,9,10,12,5,3,2,1,1,1,5,3,3,7,4,3,2,2], A 2 2 47632 [17,22,8,3,3,3,3,3,2,2,1,1,1,1,1,2,3,5,7,8]], [A 0 0 14272 [10,11,11,12,3,1,1,1,2,3,3,4,4,5,4,5,6,8,2], A 1 3 56672 [2,2,3,4,5,7,9,10,12,5,3,2,1,1,1,1,5,2,3,7,4,3,2,2], A 2 2 47616 [17,22,8,4,4,4,3,3,2,1,1,1,1,1,2,3,5,7,7]], [A 0 0 14240 [10,11,12,12,2,1,1,1,2,3,4,4,6,5,4,6,8,4], A 1 3 56576 [1,1,2,2,3,4,6,7,9,11,10,4,2,2,1,1,1,1,1,4,2,2,2,6,4,3,2,2], A 2 2 47632 [17,22,8,4,4,4,4,3,1,1,1,1,1,1,1,1,2,3,5,8,4]], [A 0 0 14208 [10,12,12,11,2,1,1,1,2,3,4,5,6,5,5,6,8,2], A 1 3 56480 [1,1,2,2,3,4,5,7,9,11,11,4,3,2,1,1,1,1,1,4,2,2,7,4,2,2,2,1], A 2 2 47632 [16,22,9,4,5,5,4,2,2,1,1,1,1,1,1,2,3,5,8,3]]]

def a14c6 : List (List GAct) := [[A 0 0 14176 [10,12,12,11,2,1,1,1,2,3,4,5,6,5,5,6,8,2], A 1 3 56384 [1,1,1,2,2,3,4,6,7,9,11,9,4,3,2,1,1,1,1,1,1,3,1,1,2,6,4,3,2,1,1,1], A 2 2 47616 [16,22,10,5,5,5,4,2,1,1,1,1,1,1,2,3,5,7,4]], [A 0 0 14144 [10,12,13,10,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 1 3 56288 [1,1,1,1,2,3,4,5,6,8,9,11,6,3,2,2,1,1,1,1,1,1,1,3,1,1,1,6,4,2,2,1,1,1,1], A 2 2 47616 [16,22,10,5,6,5,4,2,1,1,1,1,1,1,2,3,5,7,3]], [A 0 0 14128 [10,12,13,10,2,1,1,1,2,3,4,5,6,6,5,6,8,1], A 1 3 56192 [1,1,1,1,2,2,3,4,5,7,8,10,10,4,3,2,2,1,1,1,1,1,1,1,2,1,1,1,6,3,2,2,1,1,1,1,1], A 2 2 47616 [15,22,11,6,6,6,4,2,1,1,1,1,1,1,2,3,5,8]], [A 0 0 14080 [10,12,13,10,2,1,1,1,2,3,5,6,7,6,6,7,4], A 1 3 56192 [1,1,1,1,2,2,3,4,6,7,9,11,9,4,3,3,2,2,2,3,1,1,6,3,2,2,1,1,1,1,1], A 2 2 47600 [15,22,11,6,7,6,3,2,1,1,1,1,1,1,1,2,4,6,5]], [A 0 0 14080 [10,12,13,10,2,1,1,1,2,4,5,6,7,6,6,7,3], A 1 3 56144 [1,1,1,1,2,2,3,4,6,8,10,13,7,4,3,3,2,2,3,2,7,3,2,1,1,1,1,1,1], A 2 2 47616 [15,22,12,7,8,5,3,2,1,1,1,1,1,2,3,5,7]], [A 0 0 14032 [10,12,14,9,2,1,1,2,3,5,6,7,7,6,7,4], A 1 3 56144 [1,1,1,1,2,3,4,5,7,9,12,11,6,4,3,3,4,1,7,3,2,1,1,1,1,1,1], A 2 2 47584 [15,22,12,8,8,5,3,2,1,1,1,1,1,2,3,5,6], A 3 7 32880 [1,1,1,1,1,1,1,1,1,1,1,1,5,2,2,2,2,3,4,1]], [A 0 0 14016 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,7,5], A 1 3 56160 [1,1,1,1,2,3,4,5,7,10,13,11,6,5,4,4,7,3,2,1,1,1,1,1,1], A 2 2 47600 [14,22,13,8,8,5,3,2,1,1,1,1,1,1,2,3,5,5], A 3 7 32800 [1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,2,3,3]], [A 0 0 14000 [10,12,14,9,2,1,1,1,2,4,6,7,8,7,7,5], A 1 1 18640 [10,17,19,13,9,5,3,1,1,1,1,1,1,1,2,3,5,3], A 1 3 56160 [1,1,1,1,2,3,4,6,8,11,16,8,6,5,5,7,3,2,1,1,1,1,1,1], A 2 2 47616 [14,22,13,9,8,5,3,2,1,1,1,1,1,1,2,3,5,4], A 3 7 32736 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,2,2,2,2,3,3]], [A 0 0 13984 [10,13,14,8,2,1,1,2,3,5,7,8,8,7,7], A 1 1 18656 [10,17,19,13,9,6,3,1,1,1,1,1,1,1,2,3,5,2], A 1 3 56160 [1,1,1,1,2,3,4,6,8,12,17,8,6,5,3,7,3,2,1,1,1,1,1,1], A 2 2 47616 [13,22,14,9,9,5,3,2,1,1,1,1,1,1,2,3,5,3], A 3 7 32656 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,2,2,2]], [A 0 0 13952 [10,13,15,7,2,1,1,2,3,5,7,8,8,7,7], A 1 1 18672 [10,17,18,13,10,6,3,2,1,1,1,1,1,1,2,3,5,1], A 1 3 56176 [1,1,1,1,2,3,4,6,9,13,17,9,7,4,8,2,2,1,1,1,1,1,1], A 2 2 47600 [13,22,15,10,9,5,3,2,1,1,1,1,2,3,5,3], A 3 7 32672 [1,1,1,1,1,1,1,1,1,1,1,2,2,4,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 0 13936 [10,13,15,7,2,1,1,2,3,5,8,9,8,8,4], A 1 1 18688 [9,16,19,14,10,6,4,2,1,1,1,1,1,1,2,3,5], A 1 3 56208 [1,1,1,1,2,3,4,6,9,14,18,9,7,3,7,2,2,1,1,1,1,1,1], A 2 2 47616 [12,21,15,10,9,6,4,2,1,1,1,1,1,2,3,5,2], A 3 7 32752 [3,3,3,3,3,4,2,1,1,1,1,1,1,1,2,2,1]], [A 0 0 13936 [10,12,15,8,2,1,1,1,3,5,7,9,8,8,6], A 1 1 18704 [9,15,19,14,10,7,4,2,1,1,1,1,1,1,1,2,4,3], A 1 3 56224 [1,1,1,1,2,3,4,6,10,15,17,9,8,8,2,1,1,1,1,1,1,1,1], A 2 2 47648 [12,21,15,11,9,6,3,2,1,1,1,1,1,1,1,2,4,4], A 3 7 32848 [4,4,4,4,4,2,1,1,1,1,1,1,2,2,1]]]

def a14c7 : List (List GAct) := [[A 0 0 13920 [10,12,15,8,2,1,1,2,4,7,9,9,8,8], A 1 1 18720 [8,14,19,15,11,8,4,2,1,1,1,1,1,1,2,3,4], A 1 3 56256 [1,1,1,2,3,4,6,10,16,18,10,7,8,2,1,1,1,1,1,1,1], A 2 2 47664 [11,19,17,12,9,6,4,2,1,1,1,1,1,1,1,2,4,3], A 3 7 32928 [6,6,7,3,1,1,1,1,1,1,2,2,1]], [A 0 0 13904 [9,12,14,9,3,1,1,2,4,7,9,9,9,7], A 1 1 18736 [8,14,18,15,11,8,5,2,1,1,1,1,1,1,1,2,3,3], A 1 3 56304 [1,1,1,2,3,4,7,11,18,16,11,5,7,2,1,1,1,1,1,1,1], A 2 2 47680 [10,16,19,13,10,6,4,2,2,1,1,1,1,1,2,3,4], A 3 7 32992 [7,7,6,2,1,1,1,1,1,1,1,2,2]], [A 0 0 13888 [9,12,15,8,3,1,1,2,4,7,10,10,9,5], A 1 1 18736 [7,13,18,15,11,9,5,3,2,1,1,1,1,1,1,2,3,2], A 1 3 56368 [1,1,1,2,3,5,8,13,23,14,9,8,1,1,1,1,1,1,1,1], A 2 2 47712 [10,16,19,14,10,6,4,2,2,1,1,1,1,1,2,3,3], A 3 7 33056 [8,8,5,2,1,1,1,1,1,1,2,2]], [A 0 0 13888 [9,12,14,9,3,1,1,2,4,7,10,10,9,5], A 1 1 18752 [6,12,17,15,11,10,7,3,2,1,1,1,1,1,1,1,2,3,1], A 1 3 56432 [1,1,1,2,3,5,8,13,24,14,8,8,2,1,1,1,1,1,1], A 2 2 47712 [9,15,20,15,10,6,4,3,2,1,1,1,1,2,3,3], A 3 7 33120 [9,9,4,2,1,1,1,1,1,1,2,1]], [A 0 0 13888 [9,12,14,8,3,1,1,1,2,4,7,10,10,9,5], A 1 1 18736 [6,11,17,14,11,11,7,4,2,2,1,1,1,1,1,1,2,3], A 1 3 56512 [1,1,1,2,3,5,8,14,27,15,6,6,2,1,1,1,1,1], A 2 2 47744 [8,16,20,15,10,7,4,2,2,1,1,1,1,1,2,3,2], A 3 7 33184 [11,10,3,2,1,1,1,1,1,2]], [A 0 0 13872 [8,11,14,9,4,1,1,1,2,4,8,11,10,10,2], A 1 1 18752 [5,9,16,15,12,11,9,5,2,2,1,1,1,1,1,1,2,2], A 1 3 56608 [1,1,1,2,3,6,10,18,24,14,9,2,1,1,1,1,1], A 2 2 47776 [8,16,20,15,10,7,4,3,2,1,1,1,1,2,3,2], A 3 7 33248 [12,9,4,2,1,1,1,1,2]], [A 0 0 13872 [9,11,14,9,3,1,1,1,2,4,8,11,10,10,2], A 1 1 18736 [4,8,14,15,13,11,10,6,3,2,1,1,1,1,1,1,1,2,1], A 1 3 56704 [1,1,1,2,3,6,10,20,24,13,8,3,1,1,1,1], A 2 2 47824 [7,17,20,15,10,7,4,3,2,1,1,1,1,1,2,4], A 3 7 33280 [12,10,3,2,1,1,1,1,1,1]], [A 0 0 13856 [9,11,14,9,3,1,1,1,2,5,9,12,11,8], A 1 1 18736 [4,7,13,15,13,11,11,6,4,2,2,1,1,1,1,1,1,2], A 1 3 56816 [1,1,2,3,5,9,18,28,14,9,2,1,1,1,1], A 2 2 47872 [6,15,21,16,10,7,5,3,2,2,1,1,1,1,2,3], A 3 7 33328 [13,9,4,2,1,1,1,1,1]], [A 0 0 13856 [9,11,14,9,3,1,1,1,2,5,9,13,11,7], A 1 3 56896 [1,1,2,3,6,10,22,25,12,9,2,1,1,1], A 2 2 47920 [6,14,21,16,10,8,5,3,2,2,1,1,1,1,1,3,1]], [A 0 0 13840 [9,11,14,8,4,1,1,1,2,5,10,13,11,6], A 1 3 56976 [1,1,1,2,4,7,14,35,16,10,3,1,1], A 2 2 48000 [5,11,19,19,11,8,6,4,2,2,1,1,1,1,1,2,2]], [A 1 3 57072 [1,1,1,2,4,7,14,39,14,9,3,1], A 2 2 48096 [4,6,13,19,15,10,7,5,3,3,2,1,1,1,1,1,1,2,1]], [A 1 3 57152 [1,1,1,2,4,7,15,38,14,9,3,1], A 2 2 48224 [3,4,8,9,17,14,10,7,5,4,3,2,1,1,1,1,1,1,1,1,2]]]

def a14 : List (List GAct) := a14c0 ++ a14c1 ++ a14c2 ++ a14c3 ++ a14c4 ++ a14c5 ++ a14c6 ++ a14c7

def r5v2c0 : List Row := [R b0 12825 19879 48336 57136 32575 39610 25472 37304, R b1 12825 19879 48432 57152 32575 39620 25504 37304, R b2 13808 19879 48560 57232 32575 39620 25568 37304, R b3 13792 19879 48608 57312 32575 39630 25568 37304, R b4 13776 19879 48704 57280 32575 39635 25632 37304, R b5 13776 19879 48768 57248 32575 39650 25664 37304, R b6 13760 19879 48848 57232 32575 39665 25712 37304, R b7 13776 19879 48896 57216 32575 39680 25728 37304, R b8 13776 19879 48960 57184 32575 39695 25776 37304, R b9 13776 19879 49008 57200 32575 39720 25808 37304, R b10 13792 19879 49072 57184 32575 39745 25840 37304, R b11 13792 19879 49104 57216 32575 39770 25872 37304]

def r5v2c1 : List Row := [R b12 13840 19879 49152 57200 32575 39790 25920 37304, R b13 13840 19879 49184 57232 32575 39825 25936 37304, R b14 13856 19879 49200 57248 32575 39855 26000 37304, R b15 13872 19879 49184 57280 32575 39885 26032 37304, R b16 13904 19879 49152 57280 32575 39915 26112 37304, R b17 13920 19879 49104 57344 32575 39955 26144 37304, R b18 13344 19879 47792 57360 32575 39990 26208 37304, R b19 13376 19879 47824 57408 32575 40030 26240 37304, R b20 13424 19879 47888 57408 32575 40065 26304 37304, R b21 13456 19879 47936 57472 32575 40110 26256 37304, R b22 13504 19879 48016 57504 32575 40150 26176 37304, R b23 13536 19879 48064 57552 32575 40195 26080 37304]

def r5v2c2 : List Row := [R b24 13600 19879 48144 57568 32575 40235 26000 37304, R b25 13632 19879 48208 57616 32575 40285 25904 37304, R b26 13680 19879 48304 57664 32575 40335 25808 37304, R b27 13728 19879 48384 57712 32575 40385 25712 37304, R b28 13776 19879 48480 57744 32575 40430 25616 37304, R b29 13824 19879 48560 57808 32575 40485 25504 37304, R b30 13856 19879 48512 57856 32575 40540 25392 37304, R b31 13904 19879 48448 57904 32575 40595 25296 37304, R b32 13968 19879 48384 57952 32575 40645 25184 37304, R b33 14000 19879 45400 58000 32575 40700 25088 37304, R b34 14048 19879 45400 58048 32575 40760 24960 37304, R b35 14112 19879 45400 58096 32575 40820 24848 37304]

def r5v2c3 : List Row := [R b36 14160 19879 45400 58144 32575 40875 21950 37304, R b37 14208 19879 45400 58176 32575 40940 21885 37304, R b38 14256 19879 45400 58224 32575 41005 21820 37304, R b39 14304 19879 45400 58256 32575 41065 21760 37304, R b40 14384 19879 45400 58288 32575 41125 21700 37304, R b41 14416 19879 45400 58320 32575 41195 21630 37304, R b42 14480 19879 45400 58368 32575 41260 21565 37304, R b43 14528 19879 45400 58384 32575 41330 21495 37304, R b44 14608 19879 45400 58416 32575 41395 21430 37304, R b45 14640 19879 45400 58432 32575 41470 21355 37304, R b46 14720 19879 45400 58464 32575 41540 21285 37304, R b47 14784 19879 45400 58464 32575 41610 21215 37304]

def r5v2c4 : List Row := [R b48 14848 19879 45400 58416 32575 41610 21215 37304, R b49 14784 19879 45400 58288 32575 41545 21280 37304, R b50 14736 19879 45400 58208 32575 41470 21355 37304, R b51 14704 19879 45400 58144 32575 41400 21425 37304, R b52 14688 19879 45400 58080 32575 41330 21495 37304, R b53 14672 19879 45400 58000 32575 41265 21560 37304, R b54 14640 19879 45400 57920 32575 41200 21625 37304, R b55 14640 19879 45400 57840 32575 41130 21695 37304, R b56 14624 19879 45400 57760 32575 41065 21760 37304, R b57 14608 19879 45400 57696 32575 41005 21820 37304, R b58 14608 19879 45400 57616 32575 40945 21880 37304, R b59 14608 19879 45400 57536 32575 40880 21945 37304]

def r5v2c5 : List Row := [R b60 14496 19879 45400 57440 32575 40820 22005 37304, R b61 14208 19879 47568 57360 32575 40765 23840 37304, R b62 14576 19879 47296 57280 32575 40705 22120 37304, R b63 14512 19879 47584 57200 32575 40650 23952 37304, R b64 14496 19879 47296 57104 32575 40590 24048 37304, R b65 14432 19879 47600 57040 32575 40540 24096 37304, R b66 14400 19879 47632 56928 32575 40485 24160 37304, R b67 14336 19879 47632 56848 32575 40435 24224 37304, R b68 14336 19879 47632 56752 32575 40380 24320 37304, R b69 14272 19879 47616 56672 32575 40335 24368 37304, R b70 14240 19879 47632 56576 32575 40290 24432 37304, R b71 14208 19879 47632 56480 32575 40240 24496 37304]

def r5v2c6 : List Row := [R b72 14176 19879 47616 56384 32575 40195 24528 37304, R b73 14144 19879 47616 56288 32575 40155 24560 37304, R b74 14128 19879 47616 56192 32575 40110 24624 37304, R b75 14080 19879 47600 56192 32575 40070 24656 37304, R b76 14080 19879 47616 56144 32575 40025 24704 37304, R b77 14032 19879 47584 56144 32575 39990 24736 32880, R b78 14016 19879 47600 56160 32575 39955 24784 32800, R b79 14000 18640 47616 56160 32575 39920 24816 32736, R b80 13984 18656 47616 56160 32575 39885 24848 32656, R b81 13952 18672 47600 56176 32575 39855 24880 32672, R b82 13936 18688 47616 56208 32575 39825 24928 32752, R b83 13936 18704 47648 56224 32575 39795 24960 32848]

def r5v2c7 : List Row := [R b84 13920 18720 47664 56256 32575 39765 25008 32928, R b85 13904 18736 47680 56304 32575 39745 25024 32992, R b86 13888 18736 47712 56368 32575 39720 25088 33056, R b87 13888 18752 47712 56432 32575 39700 25104 33120, R b88 13888 18736 47744 56512 32575 39680 25168 33184, R b89 13872 18752 47776 56608 32575 39665 25216 33248, R b90 13872 18736 47824 56704 32575 39650 25264 33280, R b91 13856 18736 47872 56816 32575 39640 25296 33328, R b92 13856 19879 47920 56896 32575 39625 25344 37304, R b93 13840 19879 48000 56976 32575 39620 25376 37304, R b94 12825 19879 48096 57072 32575 39620 25408 37304, R b95 12825 19879 48224 57152 32575 39615 25440 37304]

def r5v2 : List Row := r5v2c0 ++ r5v2c1 ++ r5v2c2 ++ r5v2c3 ++ r5v2c4 ++ r5v2c5 ++ r5v2c6 ++ r5v2c7

theorem st14 : stepRows [bankOf r2v1, bankOf r8v1, bankOf r11v1, bankOf r15v1] r5v1 a14 = r5v2 := by decide +kernel

def a15c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a15c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a15c2 : List (List GAct) := [[], [], [], [], [A 1 2 47760 [1,1,1,1,1,1,1,1,1,1,2,2,3,3,3,3,5,6,4,2,5,5,11,6,4,3,2,2,1,1,1,1,1,1,1,2,2,2,1,1]], [A 1 2 48000 [2,2,2,2,2,2,3,4,4,7,8,4,5,6,12,6,4,3,2,1,1,1,1,1,1,1,1,2,2,2,1,1]], [A 1 2 48336 [3,3,3,3,5,5,9,8,4,6,14,7,4,3,2,2,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 48672 [4,4,4,6,7,15,6,7,12,6,4,3,2,1,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 49168 [5,6,8,16,7,9,14,7,4,3,2,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 49616 [5,7,10,21,10,13,7,4,2,2,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 50176 [5,6,9,28,10,11,6,3,2,2,1,1,1,1,1,1,1,1,2,3,1]], [A 1 2 50816 [4,6,8,18,17,14,7,4,3,1,1,1,1,1,1,1,1,1,2,3,1]]]

def a15c3 : List (List GAct) := [[A 1 0 36528 [4,6,8,14,22,14,7,4,2,1,1,1,1,1,1,1,1,1,2,3,1]], [], [], [], [], [], [], [], [], [], [], []]

def a15c4 : List (List GAct) := [[A 1 2 51552 [6,9,16,24,12,6,4,2,2,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 51344 [6,9,17,24,11,6,3,3,2,1,1,1,1,1,1,1,1,2,3,2]], [A 1 2 51104 [6,10,20,20,10,6,3,3,2,1,1,1,1,1,1,1,1,2,3,3]], [A 1 2 50896 [7,12,27,9,10,5,4,3,2,2,1,1,1,1,1,1,1,2,3,3]], [A 1 0 36176 [7,12,28,8,9,6,4,2,2,1,1,1,1,1,1,1,1,1,1,2,3,3]], [A 1 0 36016 [8,14,29,13,5,4,2,2,2,1,1,1,1,1,1,1,1,1,2,4,2]], [A 1 0 35856 [8,15,28,13,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,2,4,2]], [A 1 0 35712 [7,14,25,7,11,5,3,2,2,2,1,1,1,1,1,1,1,1,1,2,3,4]], [A 1 0 35552 [6,13,24,9,11,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,3,1]], [A 1 0 35392 [5,10,21,14,13,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,3,1]], [A 1 0 35136 [4,9,19,16,4,11,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2]], [A 0 5 18544 [5,1,1,1,1,2,2,3,4,6,9,15,6,6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 1 6 70256 [5,11,17,14,6,2,2,1,1,3,4,3,3,3,3,3,2,3,2,1,1,1,1,3,1]]]

def a15c5 : List (List GAct) := [[A 0 5 18560 [5,1,1,2,2,3,4,5,8,15,7,7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 1 6 69968 [5,11,20,14,7,8,4,3,3,3,3,3,2,1,1,1,1,1,1,2,2]], [A 0 5 18608 [5,1,2,2,3,4,6,9,15,6,6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2], A 1 6 69584 [5,11,24,13,12,4,3,3,4,4,2,2,1,1,1,1,1,2,2]], [A 0 5 18640 [5,2,2,3,4,6,9,16,5,6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3], A 1 6 69264 [5,12,26,12,11,4,4,4,4,3,1,1,1,1,1,1,1,2,2]], [A 0 5 18688 [5,2,3,4,6,9,17,6,6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3], A 1 6 68960 [6,14,26,10,11,3,4,4,4,3,1,1,1,1,1,1,1,3,1]], [A 1 6 68832 [6,15,25,9,4,2,1,1,3,3,3,4,5,3,2,1,1,1,1,1,1,3,1]]]

def a15 : List (List GAct) := a15c0 ++ a15c1 ++ a15c2 ++ a15c3 ++ a15c4 ++ a15c5

def r6v2c0 : List Row := [R b0 32575 39610 45400 59489 12825 19879 62696 74544, R b1 32575 39620 45400 59499 12825 19879 62696 74592, R b2 32575 39620 45400 59499 12825 19879 62696 74608, R b3 32575 39630 45400 59509 12825 19879 62696 74672, R b4 32575 39635 45400 59514 12825 19879 62696 74704, R b5 32575 39650 45400 59529 12825 19879 62696 74736, R b6 32575 39665 45400 59544 12825 19879 62696 74784, R b7 32575 39680 45400 59559 12825 19879 62696 74832, R b8 32575 39695 45400 59574 12825 19879 62696 74880, R b9 32575 39720 45400 59599 12825 19879 62696 74944, R b10 32575 39745 45400 59624 12825 19879 62696 74992, R b11 32575 39770 45400 59649 12825 19879 62696 75056]

def r6v2c1 : List Row := [R b12 32575 39790 45400 59669 12825 19879 62696 75088, R b13 32575 39825 45400 59704 12825 19879 62696 75152, R b14 32575 39855 45400 59734 12825 19879 62696 75216, R b15 32575 39885 45400 59764 12825 19879 62696 75264, R b16 32575 39915 45400 59794 12825 19879 62696 75296, R b17 32575 39955 45400 59834 12825 19879 62696 75376, R b18 32575 39990 45400 59869 12825 19879 62696 75424, R b19 32575 40030 45400 59909 12825 19879 62696 75488, R b20 32575 40065 45400 59944 12825 19879 62696 75520, R b21 32575 40110 45400 59989 12825 19879 62696 75600, R b22 32575 40150 45400 60029 12825 19879 62696 75632, R b23 32575 40195 45400 60074 12825 19879 62696 75712]

def r6v2c2 : List Row := [R b24 32575 40235 45400 60114 12896 19879 62696 75744, R b25 32575 40285 45400 60164 12928 19879 62696 75808, R b26 32575 40335 45400 60214 13008 19879 62696 75856, R b27 32575 40385 45400 60264 13088 19879 62696 75936, R b28 32575 40430 47760 60309 13216 19879 62696 75968, R b29 32575 40485 48000 60364 13312 19879 62696 76032, R b30 32575 40540 48336 60419 13440 19879 62696 76080, R b31 32575 40595 48672 60474 13568 19879 62696 76128, R b32 32575 40645 49168 60524 13760 19879 62696 76176, R b33 32575 40700 49616 60579 13936 19879 62696 76224, R b34 32575 40760 50176 60639 14160 19879 62696 76272, R b35 32575 40820 50816 60699 14416 19879 62696 77995]

def r6v2c3 : List Row := [R b36 36528 40875 45400 60754 14496 19879 62696 78050, R b37 32575 40940 45400 60819 14512 19879 62696 78115, R b38 32575 41005 45400 60884 14528 19879 62696 78180, R b39 32575 41065 45400 60944 14544 19879 62696 78240, R b40 32575 41125 45400 61004 14576 19879 62696 78300, R b41 32575 41195 45400 61074 14576 19879 62696 78370, R b42 32575 41260 45400 61139 14608 19879 62696 78435, R b43 32575 41330 45400 61209 14640 19879 62696 78505, R b44 32575 41395 47632 61274 14688 19879 62696 78570, R b45 32575 41470 47568 61349 14704 19879 62696 78645, R b46 32575 41540 47488 61419 14752 19879 62696 78715, R b47 32575 41610 47424 61489 14832 19879 62696 78785]

def r6v2c4 : List Row := [R b48 32575 41610 51552 61489 14800 19879 62696 78785, R b49 32575 41545 51344 61424 14736 19879 62696 78720, R b50 32575 41470 51104 61349 14656 19879 62696 78645, R b51 32575 41400 50896 61279 14592 19879 62696 76336, R b52 36176 41330 45400 61209 14544 19879 62696 78505, R b53 36016 41265 45400 61144 14480 19879 62696 78440, R b54 35856 41200 45400 61079 14432 19879 62696 75936, R b55 35712 41130 45400 61009 14384 19879 62696 75792, R b56 35552 41065 45400 60944 14320 19879 62696 78240, R b57 35392 41005 45400 60884 14272 19879 62696 75536, R b58 35136 40945 45400 60824 14208 19879 62696 75424, R b59 32575 40880 45400 60759 14160 18544 70256 75296]

def r6v2c5 : List Row := [R b60 32575 40820 45400 60699 14112 18560 69968 75168, R b61 32575 40765 45400 60644 14064 18608 69584 75072, R b62 32575 40705 45400 60584 14016 18640 69264 74944, R b63 32575 40650 45400 60529 13968 18688 68960 74832, R b64 32575 40590 45400 60469 13936 19879 68832 74720, R b65 32575 40540 45400 60419 13872 19879 62696 74624, R b66 32575 40485 45400 60364 13824 19879 62696 74512, R b67 32575 40435 45400 60314 13776 19879 62696 74400, R b68 32575 40380 45400 60259 13744 19879 62696 74304, R b69 32575 40335 45400 60214 13680 19879 62696 74208, R b70 32575 40290 45400 60169 13632 19879 62696 74112, R b71 32575 40240 45400 60119 13600 19879 62696 74016]

def r6v2c6 : List Row := [R b72 32575 40195 45400 60074 13552 19879 62696 73936, R b73 32575 40155 45400 60034 13504 19879 62696 73856, R b74 32575 40110 45400 59989 13472 19879 62696 73760, R b75 32575 40070 45400 59949 13424 19879 62696 73712, R b76 32575 40025 45400 59904 13392 19879 62696 73728, R b77 32575 39990 45400 59869 13344 19879 62696 73808, R b78 32575 39955 45400 59834 13296 19879 62696 73840, R b79 32575 39920 45400 59799 13264 19879 62696 73920, R b80 32575 39885 45400 59764 13232 19879 62696 73968, R b81 32575 39855 45400 59734 13184 19879 62696 74016, R b82 32575 39825 45400 59704 13136 19879 62696 74032, R b83 32575 39795 45400 59674 13104 19879 62696 74080]

def r6v2c7 : List Row := [R b84 32575 39765 45400 59644 13072 19879 62696 74112, R b85 32575 39745 45400 59624 13024 19879 62696 74160, R b86 32575 39720 45400 59599 12992 19879 62696 74176, R b87 32575 39700 45400 59579 12944 19879 62696 74224, R b88 32575 39680 45400 59559 12928 19879 62696 74256, R b89 32575 39665 45400 59544 12880 19879 62696 74304, R b90 32575 39650 45400 59529 12848 19879 62696 74320, R b91 32575 39640 45400 59519 12825 19879 62696 74384, R b92 32575 39625 45400 59504 12825 19879 62696 74416, R b93 32575 39620 45400 59499 12825 19879 62696 74448, R b94 32575 39620 45400 59499 12825 19879 62696 74480, R b95 32575 39615 45400 59494 12825 19879 62696 74528]

def r6v2 : List Row := r6v2c0 ++ r6v2c1 ++ r6v2c2 ++ r6v2c3 ++ r6v2c4 ++ r6v2c5 ++ r6v2c6 ++ r6v2c7

theorem st15 : stepRows [bankOf r10v1, bankOf r16v1] r6v1 a15 = r6v2 := by decide +kernel

def a16c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a16c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a16c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a16c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], [A 0 0 22752 [3,4,5,5,1,1,1,1,1,2,3,4,2,1,1,2,3,6,15,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]]]

def a16c4 : List (List GAct) := [[A 0 0 22736 [3,4,5,6,1,1,2,2,3,4,2,2,3,5,18,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 0 22736 [3,4,5,6,2,2,3,4,4,3,5,19,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 22752 [3,4,6,5,3,3,5,4,4,7,17,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 0 22752 [4,5,7,3,4,5,5,5,10,13,4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 0 22768 [4,6,7,4,5,7,7,20,3,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 0 22752 [4,6,8,5,7,6,11,13,3,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 0 22752 [4,6,8,5,8,8,20,3,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 0 22752 [5,7,6,6,9,11,15,3,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 0 22736 [5,8,5,7,8,12,14,2,2,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 0 22720 [5,8,6,8,8,16,9,2,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 0 0 22688 [6,9,7,11,15,8,5,2,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 0 0 22672 [6,9,8,10,16,7,5,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]]]

def a16c5 : List (List GAct) := [[A 0 0 22640 [6,10,9,10,15,6,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 0 0 22608 [6,10,10,10,13,5,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 0 0 22576 [7,11,12,14,7,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4]], [A 0 0 22528 [7,11,12,14,7,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,2]], [A 0 0 22496 [7,11,13,15,5,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4]], [A 0 0 22448 [8,10,13,14,5,3,3,3,2,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 0 0 22400 [8,10,13,14,5,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 0 0 22336 [8,10,13,13,5,2,2,2,2,2,2,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 0 0 22304 [9,10,13,13,4,2,2,2,2,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 0 0 22240 [9,11,14,20,10,5,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 0 6 31888 [9,11,14,21,10,5,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 0 0 22112 [10,13,19,20,7,3,1,1,1,1,1,1,1,1,1,2,2,3,4,4]]]

def a16c6 : List (List GAct) := [[A 0 6 31872 [10,13,20,20,7,3,1,1,1,1,1,1,1,1,2,2,3,4,4]], [A 0 0 21984 [10,14,21,19,7,3,1,1,1,1,1,1,2,2,3,4,5]], [A 0 6 31856 [10,14,21,19,7,3,1,1,1,1,1,1,1,2,2,3,4,4]], [A 0 0 21888 [11,15,22,18,8,2,1,1,1,1,1,2,2,3,5,3]], [A 0 6 31856 [11,16,22,18,7,3,1,1,1,1,1,2,3,4,5]], [A 0 6 31872 [11,16,22,18,7,3,1,1,1,1,1,1,2,3,4,4]], [A 0 0 21840 [11,16,22,18,8,3,1,1,1,1,1,2,2,3,5,1]], [A 0 0 21792 [11,16,22,19,7,3,2,1,1,1,1,2,3,5,2]], [A 0 0 21776 [11,17,23,18,7,3,2,1,1,1,2,3,4,3]], [A 0 0 21792 [10,16,21,20,8,3,2,1,1,1,1,1,1,2,3,5]], [A 0 0 21792 [10,16,21,21,8,3,2,1,1,1,1,1,2,3,5]], [A 0 0 21792 [10,16,21,21,9,3,2,1,1,1,1,1,2,3,4]]]

def a16c7 : List (List GAct) := [[A 0 0 21808 [10,15,20,22,10,3,2,1,1,1,1,1,1,2,3,3]], [A 0 0 21824 [9,14,19,24,11,4,2,1,1,1,1,1,1,2,3,2]], [A 0 6 32112 [9,14,18,24,11,5,2,1,1,1,1,1,1,2,3,2]], [A 0 6 32144 [8,13,16,24,14,6,2,1,1,1,1,1,1,1,2,3,1]], [A 0 0 21872 [8,12,15,24,15,6,3,2,1,1,1,1,1,1,2,3]], [A 0 0 21888 [7,11,15,21,18,8,3,2,1,1,1,1,1,1,2,3]], [A 0 0 21920 [7,11,15,21,18,8,4,2,1,1,1,1,1,2,3]], [A 0 6 32320 [6,12,15,20,18,9,4,2,1,1,1,1,1,1,2,2]], [A 0 0 22016 [6,12,15,20,18,9,4,2,2,1,1,1,1,2,2]], [A 0 0 22064 [6,12,15,19,19,9,4,3,2,1,1,1,1,1,2]], [A 0 0 22144 [5,11,17,18,19,9,5,3,2,1,1,1,1,1,2]], [A 0 0 22240 [4,9,13,12,21,15,7,4,2,2,1,1,1,1,1,1,1]]]

def a16 : List (List GAct) := a16c0 ++ a16c1 ++ a16c2 ++ a16c3 ++ a16c4 ++ a16c5 ++ a16c6 ++ a16c7

def r8v2c0 : List Row := [R b0 19878 26732 52263 66342 32385 39610 32240 41776, R b1 19878 26732 52263 66352 32385 39620 32288 41776, R b2 21680 26732 52263 66352 32385 39620 30258 41664, R b3 21648 26732 52263 66362 32385 39630 30248 41536, R b4 21664 26732 52263 66367 32385 39635 30243 41408, R b5 21616 26732 52263 66382 32385 39650 30228 41296, R b6 21616 26732 52263 66397 32385 39665 30213 41168, R b7 21616 26732 52263 66412 32385 39680 30198 41056, R b8 19878 26732 52263 66427 32385 39695 32208 40928, R b9 21648 26732 52263 66452 32385 39720 30158 40848, R b10 21680 26732 52263 66477 32385 39745 30133 40736, R b11 21680 26732 52263 66502 32385 39770 30108 40640]

def r8v2c1 : List Row := [R b12 21728 26732 52263 66522 36192 39790 30088 44347, R b13 21744 26732 52263 66557 32385 39825 30053 40464, R b14 21792 26732 52263 66587 32385 39855 30023 40368, R b15 21808 26732 52263 66617 32385 39885 29993 40288, R b16 21856 26732 52263 66647 32385 39915 29963 40208, R b17 21904 26732 52263 66687 32385 39955 29923 40144, R b18 21984 26732 52263 66722 36672 39990 29888 44347, R b19 22000 26732 52263 66762 32385 40030 29848 39984, R b20 22080 26732 52263 66797 32385 40065 29813 39920, R b21 22112 26732 52263 66842 32385 40110 29768 39856, R b22 22192 26732 52263 66882 32385 40150 29728 39792, R b23 22208 26732 52263 66927 32385 40195 29683 39728]

def r8v2c2 : List Row := [R b24 22208 26732 52263 66967 32385 40235 29643 39664, R b25 22224 26732 52263 67017 32385 40285 29593 39616, R b26 22272 26732 52263 67067 32385 40335 29543 39568, R b27 22304 26732 52263 67117 37216 40385 29493 44347, R b28 22336 26732 52263 67162 32385 40430 29448 39472, R b29 22368 26732 52263 67217 32385 40485 29393 39440, R b30 22432 26732 52263 67272 32385 40540 29338 39408, R b31 22480 26732 52263 67327 32385 40595 29283 39392, R b32 22544 26732 52263 67377 32385 40645 29233 39376, R b33 19878 26732 52263 67432 32385 40700 32208 39360, R b34 19878 26732 52263 67492 32385 40760 32112 39344, R b35 19878 26732 52263 67552 32385 40820 32000 39328]

def r8v2c3 : List Row := [R b36 19878 26732 52263 67607 32385 40875 31920 39312, R b37 22736 26732 52263 67672 32385 40940 28938 39296, R b38 22672 26732 52263 67737 32385 41005 28873 39280, R b39 22640 26732 52263 67797 32385 41065 28813 39264, R b40 22592 26732 52263 67857 32385 41125 28753 39232, R b41 22528 26732 52263 67927 32385 41195 28683 39216, R b42 22464 26732 52263 67992 32385 41260 28618 39184, R b43 22400 26732 52263 68062 32385 41330 28548 39168, R b44 22352 26732 52263 68127 32385 41395 28483 39120, R b45 22272 26732 52263 68202 32385 41470 28408 39120, R b46 22208 26732 52263 68272 32385 41540 28338 39088, R b47 22752 26732 52263 68342 32385 41610 28268 39056]

def r8v2c4 : List Row := [R b48 22736 26732 52263 68342 32385 41610 28268 39024, R b49 22736 26732 52263 68277 32385 41545 28333 39040, R b50 22752 26732 52263 68202 32385 41470 28408 39040, R b51 22752 26732 52263 68132 32385 41400 28478 39056, R b52 22768 26732 52263 68062 32385 41330 28548 39056, R b53 22752 26732 52263 67997 32385 41265 28613 39088, R b54 22752 26732 52263 67932 32385 41200 28678 39104, R b55 22752 26732 52263 67862 32385 41130 28748 39120, R b56 22736 26732 52263 67797 32385 41065 28813 39136, R b57 22720 26732 52263 67737 32385 41005 28873 39168, R b58 22688 26732 52263 67677 32385 40945 28933 39200, R b59 22672 26732 52263 67612 32385 40880 28998 39216]

def r8v2c5 : List Row := [R b60 22640 26732 52263 67552 32385 40820 29058 39248, R b61 22608 26732 52263 67497 32385 40765 29113 39280, R b62 22576 26732 52263 67437 32385 40705 29173 39312, R b63 22528 26732 52263 67382 32385 40650 29228 39360, R b64 22496 26732 52263 67322 32385 40590 29288 39392, R b65 22448 26732 52263 67272 32385 40540 30992 39440, R b66 22400 26732 52263 67217 32385 40485 29393 39488, R b67 22336 26732 52263 67167 32385 40435 29443 39536, R b68 22304 26732 52263 67112 32385 40380 29498 39584, R b69 22240 26732 52263 67067 36416 40335 29543 44347, R b70 21232 26732 52263 67022 32385 40290 31888 39728, R b71 22112 26732 52263 66972 36288 40240 29638 44347]

def r8v2c6 : List Row := [R b72 21200 26732 52263 66927 32385 40195 31872 39888, R b73 21984 26732 52263 66887 36208 40155 29723 44347, R b74 21168 26732 52263 66842 32385 40110 31856 40128, R b75 21888 26732 52263 66802 36128 40070 29808 44347, R b76 21152 26732 52263 66757 32385 40025 31856 40448, R b77 21152 26732 52263 66722 32385 39990 31872 40608, R b78 21840 26732 52263 66687 35984 39955 29923 44347, R b79 21792 26732 52263 66652 35840 39920 29958 44347, R b80 21776 26732 52263 66617 35712 39885 29993 44347, R b81 21792 26732 52263 66587 35616 39855 30023 44347, R b82 21792 26732 52263 66557 35520 39825 30053 44347, R b83 21792 26732 52263 66527 35424 39795 30083 44347]

def r8v2c7 : List Row := [R b84 21808 26732 52263 66497 35344 39765 30113 44347, R b85 21824 26732 52263 66477 35264 39745 30133 44347, R b86 21296 26732 52263 66452 35216 39720 32112 44347, R b87 21328 26732 52263 66432 35152 39700 32144 44347, R b88 21872 26732 52263 66412 35104 39680 30198 44347, R b89 21888 26732 52263 66397 35056 39665 30213 44347, R b90 21920 26732 52263 66382 35040 39650 30228 44347, R b91 21488 26732 52263 66372 34992 39640 32320 44347, R b92 22016 26732 52263 66357 34976 39625 30253 44347, R b93 22064 26732 52263 66352 34960 39620 30258 44347, R b94 22144 26732 52263 66352 34960 39620 30258 44347, R b95 22240 26732 52263 66347 34960 39615 30263 44347]

def r8v2 : List Row := r8v2c0 ++ r8v2c1 ++ r8v2c2 ++ r8v2c3 ++ r8v2c4 ++ r8v2c5 ++ r8v2c6 ++ r8v2c7

theorem st16 : stepRows [bankOf r5v2] r8v1 a16 = r8v2 := by decide +kernel

def a17c0 : List (List GAct) := [[A 0 7 41664 [25,8,4,2,2,1,1,1,1,1,1,1]], [A 0 1 11424 [24,8,4,2,2,1,1,1,1,1,1,1,1]], [A 0 7 41424 [24,8,4,2,2,1,1,1,1,1,1,1,1]], [A 0 7 41296 [23,8,4,2,2,1,1,1,1,1,1,1,1,1]], [A 0 7 41184 [23,8,4,2,2,1,1,1,1,1,1,1,1,1]], [A 0 7 41088 [22,8,4,3,2,1,1,1,1,1,1,1,1,1]], [], [], [], [], [], []]

def a17c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a17c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a17c3 : List (List GAct) := [[A 0 7 39824 [10,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 7 39840 [10,6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [], [], [], [], [], [], [], [], [], []]

def a17c4 : List (List GAct) := [[], [A 0 7 40080 [7,3,2,2,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1]], [A 0 7 40128 [8,3,2,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1]], [A 0 1 10080 [8,3,2,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1]], [A 0 7 40256 [9,3,2,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1]], [A 0 1 10192 [10,2,2,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,3,2,1,1,1,1]], [A 0 7 40368 [10,2,2,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,3,2,1,1,1,1]], [A 0 1 10288 [10,2,1,3,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,2,1,1,1,1]], [A 0 7 40464 [10,2,1,3,3,3,3,2,2,1,1,1,1,1,1,1,2,2,2,2,1,1,1,1]], [A 0 1 10400 [11,1,1,3,3,3,3,2,2,1,1,1,1,1,1,1,2,2,2,2,1,1,1,1]], [A 0 7 40576 [12,1,3,3,2,3,2,2,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]], [A 0 1 10496 [12,1,3,3,2,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]]]

def a17c5 : List (List GAct) := [[A 0 7 40672 [12,1,3,3,2,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]], [A 0 1 10608 [12,2,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]], [A 0 7 40784 [13,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1]], [A 0 1 10704 [14,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1]], [A 0 7 40864 [14,4,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1]], [A 0 1 10800 [15,4,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1]], [A 0 7 40976 [16,4,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1]], [A 0 1 10928 [17,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 7 41104 [18,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 1 11056 [18,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 7 41264 [19,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 1 11216 [20,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2]]]

def a17c6 : List (List GAct) := [[A 0 7 41424 [21,4,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3]], [A 0 1 11392 [22,4,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1]], [A 0 7 41584 [23,4,1,1,1,1,1,1,1,1,1,1,2,2,2,3,2]], [A 0 1 11552 [23,4,2,1,1,1,1,1,1,1,2,2,2,3,3]], [A 0 7 41744 [24,4,2,1,1,1,1,1,1,2,2,3,4,1]], [A 0 1 11712 [25,4,2,1,1,1,1,1,2,2,3,4,1]], [A 0 1 11792 [25,5,1,1,1,1,1,1,2,2,3,5]], [A 0 7 41984 [26,4,2,1,1,1,1,2,2,3,5]], [A 0 7 42032 [26,5,2,1,1,1,1,2,3,4,2]], [A 0 1 11968 [27,4,2,1,1,1,1,2,3,4,2]], [A 0 7 42128 [27,5,2,1,1,1,1,2,3,5]], [A 0 7 42160 [27,5,2,2,1,1,1,2,3,4]]]

def a17c7 : List (List GAct) := [[A 0 7 42160 [27,5,2,2,1,1,1,1,2,3,3]], [A 0 1 12064 [27,5,3,2,1,1,1,1,2,4,1]], [A 0 7 42176 [27,6,2,1,1,1,1,1,1,1,2,4]], [A 0 1 12032 [27,6,3,1,1,1,1,1,1,1,2,3]], [A 0 7 42112 [27,6,3,1,1,1,1,1,1,1,1,3,1]], [A 0 1 11984 [27,6,3,2,1,1,1,1,2,2,2]], [A 0 7 42080 [27,6,3,2,1,1,1,1,1,2,3]], [A 0 1 11920 [26,7,3,2,1,1,1,1,1,2,3]], [A 0 7 42000 [26,7,4,2,1,1,1,1,1,3,1]], [A 0 7 41936 [26,7,4,2,1,1,1,1,1,2,2]], [A 0 7 41856 [25,8,4,2,2,1,1,1,1,2,1]], [A 0 1 11648 [25,8,4,2,2,1,1,1,1,1,2]]]

def a17 : List (List GAct) := a17c0 ++ a17c1 ++ a17c2 ++ a17c3 ++ a17c4 ++ a17c5 ++ a17c6 ++ a17c7

def r9v2c0 : List Row := [R b0 7000 14225 26878 40957 19878 26732 30268 41664, R b1 6990 11424 26868 40957 19878 26732 30258 42992, R b2 6990 14225 26868 40957 19878 26732 30258 41424, R b3 6980 14225 26858 40957 19878 26732 30248 41296, R b4 6975 14225 26853 40957 19878 26732 30243 41184, R b5 6960 14225 26838 40957 19878 26732 30228 41088, R b6 6945 14225 26823 40957 19878 26732 30213 42432, R b7 6930 14225 26808 40957 19878 26732 30198 42352, R b8 6915 14225 26793 40957 19878 26732 30183 42288, R b9 6890 14225 26768 40957 19878 26732 30158 42240, R b10 6865 14225 26743 40957 19878 26732 30133 42208, R b11 6840 12784 26718 40957 19878 26732 30108 44347]

def r9v2c1 : List Row := [R b12 6820 14225 26698 40957 19878 26732 30088 42128, R b13 6785 12736 26663 40957 19878 26732 30053 44347, R b14 6755 14225 26633 40957 19878 26732 30023 42096, R b15 6725 12672 26603 40957 19878 26732 29993 44347, R b16 6695 14225 26573 40957 19878 26732 29963 42080, R b17 6655 12624 26533 40957 19878 26732 29923 44347, R b18 6620 14225 26498 40957 19878 26732 29888 42080, R b19 6580 12560 26458 40957 19878 26732 29848 44347, R b20 6545 14225 26423 40957 19878 26732 29813 42096, R b21 6500 12512 26378 40957 19878 26732 29768 44347, R b22 6460 14225 26338 40957 19878 26732 29728 42144, R b23 6415 14225 26293 40957 19878 26732 29683 42176]

def r9v2c2 : List Row := [R b24 6375 14225 26253 40957 19878 26732 29643 42192, R b25 6325 14225 26203 40957 19878 26732 29593 42224, R b26 6275 14225 26153 40957 19878 26732 29543 42272, R b27 6225 14225 26103 40957 19878 26732 29493 42304, R b28 6180 14225 26058 40957 19878 26732 29448 42352, R b29 6125 14225 26003 40957 19878 26732 29393 42400, R b30 6070 14225 25948 40957 19878 26732 29338 42448, R b31 6015 14225 25893 40957 19878 26732 29283 42496, R b32 5965 14225 25843 40957 19878 26732 29233 42544, R b33 5910 14225 25788 40957 19878 26732 29178 42608, R b34 5850 14225 25728 40957 19878 26732 29118 42672, R b35 5790 14225 25668 40957 19878 26732 29058 42720]

def r9v2c3 : List Row := [R b36 5735 14225 25613 40957 19878 26732 29003 39824, R b37 5670 14225 25548 40957 19878 26732 28938 39840, R b38 5605 14225 25483 40957 19878 26732 28873 44347, R b39 5545 14225 25423 40957 19878 26732 28813 44347, R b40 5485 14225 25363 40957 19878 26732 28753 44347, R b41 5415 14225 25293 40957 19878 26732 28683 44347, R b42 5350 14225 25228 40957 19878 26732 28618 44347, R b43 5280 14225 25158 40957 19878 26732 28548 44347, R b44 5215 14225 25093 40957 19878 26732 28483 44347, R b45 5140 14225 25018 40957 19878 26732 28408 44347, R b46 5070 14225 24948 40957 19878 26732 28338 44347, R b47 5000 14225 24878 40957 19878 26732 28268 44347]

def r9v2c4 : List Row := [R b48 5000 14225 24878 40957 19878 26732 28268 44347, R b49 5065 14225 24943 40957 19878 26732 28333 40080, R b50 5140 14225 25018 40957 19878 26732 28408 40128, R b51 5210 10080 25088 40957 19878 26732 28478 44347, R b52 5280 14225 25158 40957 19878 26732 28548 40256, R b53 5345 10192 25223 40957 19878 26732 28613 44347, R b54 5410 14225 25288 40957 19878 26732 28678 40368, R b55 5480 10288 25358 40957 19878 26732 28748 44347, R b56 5545 14225 25423 40957 19878 26732 28813 40464, R b57 5605 10400 25483 40957 19878 26732 28873 44347, R b58 5665 14225 25543 40957 19878 26732 28933 40576, R b59 5730 10496 25608 40957 19878 26732 28998 44347]

def r9v2c5 : List Row := [R b60 5790 14225 25668 40957 19878 26732 29058 40672, R b61 5845 10608 25723 40957 19878 26732 29113 44347, R b62 5905 14225 25783 40957 19878 26732 29173 40784, R b63 5960 10704 25838 40957 19878 26732 29228 44347, R b64 6020 14225 25898 40957 19878 26732 29288 40864, R b65 6070 10800 25948 40957 19878 26732 29338 44347, R b66 6125 14225 26003 40957 19878 26732 29393 40976, R b67 6175 10928 26053 40957 19878 26732 29443 44347, R b68 6230 14225 26108 40957 19878 26732 29498 41104, R b69 6275 11056 26153 40957 19878 26732 29543 44347, R b70 6320 14225 26198 40957 19878 26732 29588 41264, R b71 6370 11216 26248 40957 19878 26732 29638 44096]

def r9v2c6 : List Row := [R b72 6415 14225 26293 40957 19878 26732 29683 41424, R b73 6455 11392 26333 40957 19878 26732 29723 44096, R b74 6500 14225 26378 40957 19878 26732 29768 41584, R b75 6540 11552 26418 40957 19878 26732 29808 44347, R b76 6585 14225 26463 40957 19878 26732 29853 41744, R b77 6620 11712 26498 40957 19878 26732 29888 44347, R b78 6655 11792 26533 40957 19878 26732 29923 44347, R b79 6690 13920 26568 40957 19878 26732 29958 41984, R b80 6725 14225 26603 40957 19878 26732 29993 42032, R b81 6755 11968 26633 40957 19878 26732 30023 44347, R b82 6785 14225 26663 40957 19878 26732 30053 42128, R b83 6815 14225 26693 40957 19878 26732 30083 42160]

def r9v2c7 : List Row := [R b84 6845 14225 26723 40957 19878 26732 30113 42160, R b85 6865 12064 26743 40957 19878 26732 30133 44347, R b86 6890 14225 26768 40957 19878 26732 30158 42176, R b87 6910 12032 26788 40957 19878 26732 30178 44347, R b88 6930 14225 26808 40957 19878 26732 30198 42112, R b89 6945 11984 26823 40957 19878 26732 30213 44347, R b90 6960 14225 26838 40957 19878 26732 30228 42080, R b91 6970 11920 26848 40957 19878 26732 30238 44347, R b92 6985 14225 26863 40957 19878 26732 30253 42000, R b93 6990 13264 26868 40957 19878 26732 30258 41936, R b94 6990 13168 26868 40957 19878 26732 30258 41856, R b95 6995 11648 26873 40957 19878 26732 30263 43184]

def r9v2 : List Row := r9v2c0 ++ r9v2c1 ++ r9v2c2 ++ r9v2c3 ++ r9v2c4 ++ r9v2c5 ++ r9v2c6 ++ r9v2c7

theorem st17 : stepRows [bankOf r13v1] r9v1 a17 = r9v2 := by decide +kernel

def a18c0 : List (List GAct) := [[A 1 6 59984 [1,1,1,1,1,1,2,2,3,4,6,10,8,8,8,6,3,9,7,5,4,2,2,1]], [A 1 6 60032 [2,1,1,1,1,1,2,3,4,6,6,13,9,9,5,3,9,8,5,4,2,1]], [A 1 6 59968 [2,1,1,1,1,1,1,2,3,4,6,10,8,9,10,5,9,8,6,4,3,1]], [A 1 6 59760 [2,2,1,1,1,1,2,3,4,6,10,8,10,10,5,9,8,6,4,2,1]], [A 1 6 59600 [2,2,1,1,1,1,2,3,3,5,7,13,11,10,5,10,8,6,4,1]], [A 2 2 62592 [1,1,3,3,2,3,4,8,17,11,6,4,3,3,2,3,2,1,1,1,1,1,1,1,2,2,3,3,2,1]], [A 2 2 62672 [1,1,1,1,3,2,2,3,4,8,16,11,6,4,3,3,2,3,2,1,1,1,1,1,1,1,2,2,3,3,2,1]], [A 2 2 62768 [1,1,1,1,1,2,2,1,1,2,3,5,11,14,9,5,3,3,2,2,2,2,2,1,1,1,1,1,1,1,2,2,3,2,2,1,1]], [A 2 0 36512 [3,2,1,1,1,2,4,11,43,11,7,5,4,1]], [A 1 3 66432 [2,2,1,1,1,1,1,2,4,10,50,12,6,3], A 1 5 26720 [2,2,1,1,1,1,2,3,7,21,23,14,10,5,3], A 2 0 36576 [3,2,1,1,1,1,2,5,23,29,11,7,5,4,1]], [A 1 5 26640 [2,2,1,1,1,1,1,1,2,4,11,31,16,12,6,4], A 2 0 36784 [3,2,1,1,1,1,1,2,5,39,18,8,5,4,4,1]], [A 1 5 26624 [3,2,1,1,1,1,1,1,2,5,16,27,15,11,6,3], A 2 0 36880 [3,2,1,1,1,1,1,2,5,38,18,8,6,4,4,1]]]

def a18c1 : List (List GAct) := [[A 1 5 26544 [3,2,1,1,1,1,1,1,1,2,5,19,25,15,10,5,3], A 2 0 37136 [3,2,1,1,1,1,1,1,2,5,42,14,7,5,4,4,2]], [A 1 5 26512 [3,2,1,1,1,1,1,1,1,2,4,12,27,16,12,7,4], A 2 0 37312 [3,2,1,1,1,1,1,1,1,2,6,40,13,6,5,4,4,4]], [A 1 5 26416 [2,2,2,1,1,1,1,1,1,1,1,3,7,33,16,12,6,4,1], A 2 0 37600 [2,2,1,1,1,1,1,1,1,1,1,2,9,33,13,7,4,3,3,3,3,3]], [A 1 5 26368 [3,2,1,1,1,1,1,1,1,1,1,2,5,20,22,14,10,6,3], A 2 0 37808 [2,1,1,1,1,1,1,1,1,1,1,1,1,4,34,14,8,4,3,3,3,2,3,3,1]], [A 1 5 26304 [3,2,1,1,1,1,1,1,1,1,1,1,2,5,19,22,14,10,5,4], A 2 0 38032 [2,1,1,1,1,1,1,1,1,1,1,1,1,3,16,23,11,7,3,2,2,2,2,2,2,2,2,3]], [A 1 5 26224 [2,2,2,1,1,1,1,1,1,1,1,1,1,2,5,34,16,11,6,4,2], A 2 0 38240 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,10,24,12,7,5,3,2,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 1 5 26128 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,10,26,16,11,6,4,2], A 2 0 38432 [2,1,1,1,1,1,1,1,1,1,1,1,1,2,10,23,12,6,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 1 5 26096 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,31,15,11,6,4,3], A 2 0 38480 [2,1,1,1,1,1,1,1,1,1,2,2,5,27,12,7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 1 5 25984 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,29,15,11,6,4,3,1], A 2 0 38576 [2,2,2,2,2,2,3,7,25,12,6,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 25920 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,27,15,10,6,4,3,2], A 2 0 38608 [2,2,2,2,2,3,3,14,18,11,6,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 25824 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,26,15,10,6,4,3,2], A 2 0 38688 [3,2,2,3,3,4,22,14,8,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 25744 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,13,21,14,9,5,4,3,2], A 2 0 38736 [3,3,3,4,5,25,12,6,5,3,3,3,2,1,1,1,1,1,1,1,1,1,2,2,3,3]]]

def a18c2 : List (List GAct) := [[], [A 2 2 60112 [2,2,2,2,2,2,3,3,4,9,10,7,5,6,8,8,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 2 2 60176 [2,2,2,2,3,3,3,4,8,11,7,5,5,7,8,5,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 2 2 60208 [2,2,2,3,3,3,4,5,14,7,5,4,6,7,7,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 2 2 60288 [2,2,3,3,3,4,5,10,8,6,4,4,5,6,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 2 2 60304 [3,3,3,4,4,5,12,8,5,4,4,5,6,7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 2 2 60336 [3,3,3,4,5,6,17,5,4,3,4,5,6,7,3,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 2 2 60368 [3,3,4,5,6,13,7,5,3,3,3,5,5,6,5,2,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 2 2 60384 [4,4,5,6,8,14,5,3,2,2,3,4,5,6,5,2,1,1,1,1,1,1,1,1,1,1,2,3,3]], [A 2 2 60400 [4,4,5,6,9,14,4,3,2,2,3,4,4,6,5,3,1,1,1,1,1,1,1,1,1,1,2,3,3]], [A 2 2 60384 [4,5,6,8,19,4,3,2,2,3,3,3,5,6,4,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 2 2 60368 [5,5,7,9,16,4,2,2,1,1,2,3,3,4,5,6,3,1,1,1,1,1,1,1,1,2,2,3,3]]]

def a18c3 : List (List GAct) := [[], [A 2 2 60320 [6,7,9,21,3,2,1,1,1,1,1,1,2,2,2,3,4,6,4,1,1,1,1,1,1,1,2,2,3,4,1]], [A 2 2 60256 [6,7,9,21,3,2,1,1,1,1,1,1,1,1,2,2,2,4,6,4,2,1,1,1,1,1,2,2,3,4,2]], [], [], [], [], [], [], [], [A 0 2 57168 [7,7,8,4,4,7,16,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,3,3,4,5,5], A 1 0 34544 [10,7,4,2,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,17,4,3,2,2,5,8,10,1]], [A 0 2 57072 [7,8,9,5,8,16,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,3,3,4,5,5], A 1 6 61936 [9,7,4,2,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,17,4,2,2,1,2,3,6,9,6]]]

def a18c4 : List (List GAct) := [[A 0 2 56992 [7,8,9,6,9,15,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4,5,3], A 1 5 26192 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,7,28,7,5,4,3,2,2,1,1,1,1,1], A 1 6 61968 [9,7,4,2,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,15,4,2,2,1,1,1,1,1,2,4,7,9,2]], [A 0 2 56896 [7,8,9,6,9,15,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,1], A 1 6 61824 [9,7,4,2,1,3,2,2,1,1,1,1,1,1,1,1,1,2,2,4,14,3,2,1,1,1,1,1,1,1,2,4,7,9,1]], [A 0 2 56800 [7,8,9,6,9,15,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,1], A 1 6 61600 [8,7,4,3,1,3,3,2,2,2,2,2,2,3,16,4,2,1,2,1,1,1,1,2,4,7,9,1]], [A 2 0 38000 [9,16,28,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,2,3,4,6,3]], [A 2 0 37968 [10,18,26,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2,2,3,5,7]], [A 2 0 37904 [11,20,24,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2,2,3,5,8]], [A 2 0 37840 [11,21,24,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2,3,4,6,5]], [A 2 0 37776 [12,23,21,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,2,3,5,8,1]], [A 2 0 37712 [12,24,21,1,1,1,1,1,1,1,1,1,2,2,3,3,2,3,5,8,2]], [A 2 0 37648 [13,26,19,1,1,1,1,1,1,1,1,2,2,3,3,3,4,6,7]], [A 2 0 37568 [13,27,19,1,1,1,1,1,1,1,2,2,3,3,3,4,6,7]], [A 2 0 37520 [13,34,12,2,1,1,1,1,1,2,2,3,3,3,4,7,6]]]

def a18c5 : List (List GAct) := [[A 2 0 37440 [13,45,3,1,1,1,1,1,2,2,3,3,3,4,7,6]], [A 2 0 37392 [13,46,3,1,1,1,1,1,2,2,3,3,3,5,8,3]], [A 2 0 37328 [14,46,3,1,1,1,1,2,2,3,3,3,5,8,3]], [A 1 5 25776 [2,2,3,4,7,12,17,7,6,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 0 37264 [13,48,3,1,1,1,1,2,2,3,2,3,4,7,5]], [A 1 5 25792 [2,3,4,6,10,20,9,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 0 37216 [13,49,3,1,1,1,1,2,3,3,2,4,6,7]], [A 1 5 25840 [2,3,4,6,11,20,8,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 0 37152 [13,49,3,1,1,1,1,1,2,3,2,2,3,5,8,1]], [A 1 5 25888 [3,4,6,10,19,11,6,4,3,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 0 37120 [13,34,16,3,1,1,1,1,1,2,2,2,2,3,5,8,1]], [A 1 5 25952 [3,4,6,10,20,11,7,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2], A 2 0 37024 [13,30,21,3,1,1,1,1,2,2,2,2,3,5,8,1]], [A 1 5 25984 [3,4,6,11,21,10,7,3,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2], A 2 0 36992 [13,28,23,3,2,1,1,1,2,2,2,2,3,5,8]], [A 1 5 26048 [3,4,7,12,19,10,7,3,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1], A 2 0 36944 [12,26,27,3,2,1,1,1,1,1,1,1,1,1,2,3,5,7]], [A 1 5 26128 [4,5,9,17,15,8,5,3,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3], A 2 0 36896 [11,23,31,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,6]], [A 1 5 26176 [4,6,10,21,13,8,4,5,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,1], A 2 0 36816 [11,23,32,4,2,1,1,1,1,1,1,1,1,2,3,5,6]]]

def a18c6 : List (List GAct) := [[A 1 5 26240 [4,6,11,22,12,8,4,5,2,1,1,1,1,1,1,1,1,1,2,2,2,2,3,2], A 2 0 36704 [11,23,33,4,2,1,1,1,1,1,1,1,2,3,5,6]], [A 1 5 26304 [4,6,11,24,14,8,6,2,1,1,1,1,1,1,1,1,2,2,2,3,3,1], A 2 0 36592 [11,23,34,5,2,1,1,1,1,1,2,3,5,6]], [A 1 5 26336 [5,7,14,22,13,8,5,2,1,1,1,1,1,1,1,2,2,2,3,3,1], A 2 0 36496 [11,23,35,5,2,1,1,1,1,2,3,5,6]], [A 1 5 26400 [5,7,14,22,13,8,5,2,1,1,1,1,1,1,1,2,2,2,3,3,1], A 2 0 36368 [11,23,36,5,2,1,1,1,2,3,5,6]], [A 1 5 26432 [5,8,16,22,13,8,4,2,1,1,1,1,1,1,2,2,2,3,3], A 2 0 36272 [11,23,37,5,2,1,1,2,3,5,6]], [A 1 5 26480 [5,8,16,22,13,8,4,2,1,1,1,1,1,1,2,2,2,3,3], A 2 0 36224 [11,23,38,5,1,1,1,1,2,3,5,5]], [A 1 5 26512 [5,8,16,23,13,10,3,1,1,1,1,1,1,1,2,2,2,3,2], A 2 0 36192 [10,21,41,5,1,1,1,1,1,2,3,5,4]], [A 1 5 26560 [5,8,17,23,14,9,3,2,1,1,1,1,1,2,2,3,3], A 2 0 36144 [10,20,43,4,1,1,1,1,1,1,2,3,6,2]], [A 1 5 26592 [5,8,17,24,14,9,3,1,1,1,1,1,1,1,2,2,3,2], A 2 0 36112 [10,20,43,4,2,1,1,1,1,1,2,4,6]], [A 1 5 26640 [5,8,18,25,14,8,3,2,1,1,1,1,2,2,3,2], A 2 0 36096 [9,18,46,4,2,1,1,1,1,1,2,3,5,2]], [A 1 5 26656 [5,8,18,26,14,7,3,2,1,1,1,1,1,2,2,3,1], A 2 0 36080 [9,17,47,5,2,1,1,1,1,1,1,2,4,4]], [A 1 5 26688 [5,8,18,27,14,7,3,2,1,1,1,1,1,2,2,3], A 2 0 36064 [8,16,49,5,2,1,1,1,1,1,1,2,3,5]]]

def a18c7 : List (List GAct) := [[A 1 5 26720 [5,8,18,27,14,7,4,2,1,1,1,1,2,2,3], A 2 0 36048 [7,14,52,5,2,1,1,1,1,1,1,1,2,4,3]], [A 2 0 36048 [7,13,53,5,3,1,1,1,1,1,1,1,2,4,2], A 2 2 60160 [6,8,12,18,9,5,3,3,2,2,2,2,2,2,1,1,1,1,1,1,8,5,1]], [A 2 0 36064 [6,12,55,6,3,1,1,1,1,1,1,2,4,2], A 2 2 60352 [6,8,12,18,9,5,4,3,2,2,2,3,2,1,1,1,1,1,1,1,7,5,1]], [A 2 0 36064 [6,11,56,6,3,2,1,1,1,1,2,3,3], A 2 2 60544 [6,8,11,19,10,5,4,3,3,2,3,2,1,1,1,1,1,1,1,2,6,4,1]], [A 2 0 36096 [5,9,23,35,7,3,2,1,1,1,1,1,2,4,1], A 2 2 60736 [5,7,10,20,11,6,4,3,3,3,3,1,1,1,1,1,1,1,1,2,6,4,1]], [A 2 0 36112 [5,9,23,35,7,3,2,2,1,1,1,2,4,1], A 2 2 60912 [5,7,10,20,11,6,4,3,3,3,3,2,1,1,1,1,1,1,2,6,4,1]], [A 2 0 36176 [4,7,16,44,8,4,2,1,1,1,1,1,2,4]], [A 2 0 36240 [3,5,11,52,8,4,2,1,1,1,1,1,2,3,1]], [A 2 0 36336 [3,4,8,22,32,9,4,3,2,1,1,1,1,1,2,2]], [A 2 0 36400 [2,3,5,11,48,9,4,3,2,1,1,1,1,1,2,2]], [A 2 0 36496 [1,1,2,3,6,15,40,9,4,3,2,1,1,1,1,1,1,1,2,1]], [A 2 0 36576 [1,1,1,1,2,4,9,48,10,4,3,2,1,1,1,1,1,1,1,1,2]]]

def a18 : List (List GAct) := a18c0 ++ a18c1 ++ a18c2 ++ a18c3 ++ a18c4 ++ a18c5 ++ a18c6 ++ a18c7

def r10v2c0 : List Row := [R b0 33664 39610 54144 66342 19878 26732 59984 69732, R b1 33744 39620 54064 66352 19878 26732 60032 69742, R b2 33728 39620 54048 66352 19878 26732 59968 69742, R b3 33648 39630 54032 66362 19878 26732 59760 69752, R b4 33584 39635 54000 66367 19878 26732 59600 69757, R b5 32385 39650 62592 66382 19878 26732 55653 69772, R b6 32385 39665 62672 66397 19878 26732 55653 69787, R b7 32385 39680 62768 66412 19878 26732 55653 69802, R b8 36512 39695 52263 66427 19878 26732 55653 69817, R b9 36576 39720 52263 66432 19878 26720 55653 69842, R b10 36784 39745 52263 66477 19878 26640 55653 69867, R b11 36880 39770 52263 66502 19878 26624 55653 69892]

def r10v2c1 : List Row := [R b12 37136 39790 52263 66522 19878 26544 55653 69912, R b13 37312 39825 52263 66557 19878 26512 55653 69947, R b14 37600 39855 52263 66587 19878 26416 55653 69977, R b15 37808 39885 52263 66617 19878 26368 55653 70007, R b16 38032 39915 52263 66647 19878 26304 55653 70037, R b17 38240 39955 52263 66687 19878 26224 55653 70077, R b18 38432 39990 52263 66722 19878 26128 55653 70112, R b19 38480 40030 52263 66762 19878 26096 55653 70152, R b20 38576 40065 52263 66797 19878 25984 55653 70187, R b21 38608 40110 52263 66576 19878 25920 55653 70232, R b22 38688 40150 52263 66882 19878 25824 55653 70272, R b23 38736 40195 52263 66927 19878 25744 55653 70317]

def r10v2c2 : List Row := [R b24 33040 40235 54032 66967 19878 26240 58336 70357, R b25 32385 40285 60112 67017 20480 26208 55653 70407, R b26 32385 40335 60176 67067 20544 26128 55653 70457, R b27 32385 40385 60208 67117 20592 26048 55653 70507, R b28 32385 40430 60288 67162 20656 25968 55653 70552, R b29 32385 40485 60304 67217 20704 25936 55653 70607, R b30 32385 40540 60336 67272 20752 25888 55653 70662, R b31 32385 40595 60368 67327 20800 25856 55653 70717, R b32 32385 40645 60384 67377 20848 25808 55653 70767, R b33 32385 40700 60400 67432 20880 26732 55653 70822, R b34 32385 40760 60384 67492 20896 26732 55653 70882, R b35 32385 40820 60368 67552 20912 25808 55653 70942]

def r10v2c3 : List Row := [R b36 33248 40875 55584 67607 20928 25792 55653 70997, R b37 32385 40940 60320 67672 20928 25824 55653 71062, R b38 32385 41005 60256 67737 20912 25856 55653 71127, R b39 32385 41065 52263 67797 19878 25872 57200 70160, R b40 32385 41125 52263 67857 19878 25888 57264 70240, R b41 32385 41195 52263 67927 19878 25952 57312 70368, R b42 32385 41260 52263 67992 19878 25984 57376 70464, R b43 32385 41330 52263 68062 19878 26032 57424 70608, R b44 32385 41395 52263 68127 19878 26064 57488 70720, R b45 32385 41470 52263 68202 19878 26144 57520 70896, R b46 34544 41540 57168 68272 19878 26208 55653 71040, R b47 33248 41610 57072 68342 19878 26272 61936 71216]

def r10v2c4 : List Row := [R b48 33232 41610 56992 68342 19878 26192 61968 71216, R b49 33200 41545 56896 68277 19878 26128 61824 71667, R b50 33168 41470 56800 68202 19878 26016 61600 71592, R b51 38000 41400 52263 68132 19878 25952 55653 71522, R b52 37968 41330 52263 68062 19878 25872 55653 71452, R b53 37904 41265 52263 67997 19878 25824 55653 71387, R b54 37840 41200 52263 67932 19878 25792 55653 71322, R b55 37776 41130 52263 67862 19878 25744 55653 71252, R b56 37712 41065 52263 67797 19878 25712 55653 71187, R b57 37648 41005 52263 67737 19878 25696 55653 71127, R b58 37568 40945 52263 67677 19878 25696 55653 71067, R b59 37520 40880 52263 67612 19878 25680 55653 71002]

def r10v2c5 : List Row := [R b60 37440 40820 52263 67552 19878 25696 55653 70942, R b61 37392 40765 52263 67497 19878 25712 55653 70887, R b62 37328 40705 52263 67437 19878 25728 55653 70827, R b63 37264 40650 52263 67382 19878 25776 55653 70772, R b64 37216 40590 52263 67322 19878 25792 55653 70712, R b65 37152 40540 52263 66384 19878 25840 55653 70662, R b66 37120 40485 52263 66384 19878 25888 55653 70607, R b67 37024 40435 52263 66384 19878 25952 55653 70557, R b68 36992 40380 52263 66384 19878 25984 55653 70502, R b69 36944 40335 52263 66400 19878 26048 55872 70457, R b70 36896 40290 52263 66416 19878 26128 55824 70412, R b71 36816 40240 52263 66416 19878 26176 55653 70362]

def r10v2c6 : List Row := [R b72 36704 40195 52263 66432 19878 26240 55653 70317, R b73 36592 40155 52263 66448 19878 26304 55653 70277, R b74 36496 40110 52263 66432 19878 26336 55653 70232, R b75 36368 40070 52263 66464 19878 26400 55653 70192, R b76 36272 40025 52263 66464 19878 26432 55653 70147, R b77 36224 39990 52263 66464 19878 26480 55653 69504, R b78 36192 39955 52263 66464 19878 26512 55653 69536, R b79 36144 39920 52263 66480 19878 26560 55653 69600, R b80 36112 39885 52263 66480 19878 26592 55653 69648, R b81 36096 39855 52263 66480 20176 26640 55653 69977, R b82 36080 39825 52263 66480 20128 26656 55653 69947, R b83 36064 39795 52263 66527 20064 26688 55653 69917]

def r10v2c7 : List Row := [R b84 36048 39765 52263 66497 20016 26720 55653 69887, R b85 36048 39745 60160 66477 19936 26732 55653 69867, R b86 36064 39720 60352 66452 19920 26732 55653 69842, R b87 36064 39700 60544 66432 19878 26732 55653 69822, R b88 36096 39680 60736 66412 19878 26732 56256 69802, R b89 36112 39665 60912 66397 19878 26732 55653 69787, R b90 36176 39650 52263 66382 19878 26732 56384 69772, R b91 36240 39640 52263 66372 19878 26732 55653 69762, R b92 36336 39625 52263 66357 19878 26732 56528 69747, R b93 36400 39620 52263 66352 19878 26732 55653 69742, R b94 36496 39620 52263 66352 19878 26732 55653 69742, R b95 36576 39615 52263 66347 19878 26732 56816 69737]

def r10v2 : List Row := r10v2c0 ++ r10v2c1 ++ r10v2c2 ++ r10v2c3 ++ r10v2c4 ++ r10v2c5 ++ r10v2c6 ++ r10v2c7

theorem st18 : stepRows [bankOf r6v2, bankOf r12v1, bankOf r16v1] r10v1 a18 = r10v2 := by decide +kernel

def a19c0 : List (List GAct) := [[A 1 2 35984 [3,3,2,3,3,8,16,4,6,6,18,7,4,2,2,1,1,1,1,1,1,1,1,1], A 1 4 27376 [1,1,1,1,2,3,5,9,12,11,10,12,12,7,4,2,1,1,1], A 2 7 34496 [36,7,2,1,1,1]], [A 1 4 27296 [1,1,1,1,1,2,3,5,10,12,10,10,13,11,7,4,2,1,1], A 2 7 34624 [37,7,3,1]], [A 1 4 27296 [1,1,1,1,1,1,2,3,6,10,12,11,12,14,9,5,3,2,1], A 2 7 34624 [37,7,2,1,1]], [A 1 4 27296 [1,1,1,1,1,1,1,2,3,6,10,11,11,12,14,10,5,3,2], A 2 7 34592 [37,7,2,1,1]], [A 1 4 27312 [1,1,1,1,1,1,1,1,2,4,7,11,11,13,15,12,7,4,2], A 2 7 34544 [37,7,2,1,1]], [A 1 4 27312 [2,1,1,1,1,1,1,2,3,5,9,11,11,13,15,10,6,3], A 2 7 34512 [37,7,2,1,1]], [A 1 4 27328 [2,1,1,1,1,1,1,1,1,2,4,8,11,11,13,16,11,6,4], A 2 7 34480 [36,8,2,1,1]], [A 1 4 27344 [2,2,1,1,1,1,1,1,1,2,4,7,10,11,14,17,11,6,3], A 2 7 34432 [36,8,2,1,1]], [A 1 4 27360 [3,2,1,1,1,1,1,1,2,3,6,10,11,15,17,11,7,3], A 2 7 34384 [36,8,2,1,1]], [A 1 4 27376 [3,2,1,1,1,1,1,1,1,2,4,7,10,11,15,16,11,6,2], A 2 7 34352 [35,8,3,1,1]], [A 1 4 27392 [3,2,2,1,1,1,1,1,1,2,4,7,10,12,15,16,10,6,1], A 2 7 34304 [35,8,3,1,1]], [A 1 4 27408 [4,2,2,1,1,1,1,1,1,2,4,7,10,13,17,15,9,5], A 2 7 34272 [35,8,3,1,1]]]

def a19c1 : List (List GAct) := [[A 1 4 27456 [4,3,2,1,1,1,1,1,1,2,4,7,10,14,18,14,9,3], A 2 7 34176 [34,9,3,1,1]], [A 1 4 27472 [4,3,2,1,1,1,1,1,1,1,2,4,7,10,15,19,13,8,2], A 2 7 34160 [34,9,3,1,1]], [A 1 4 27504 [4,3,2,1,1,1,1,1,1,1,1,1,3,5,9,12,17,16,10,6], A 2 7 34096 [33,9,3,2,1]], [A 1 4 27536 [5,3,2,1,1,1,1,1,1,1,1,2,4,7,11,17,17,12,8], A 2 7 34032 [32,10,3,2,1]], [A 1 4 27568 [5,3,3,2,1,1,1,1,1,2,3,6,10,17,18,13,8,1], A 2 7 33968 [32,10,3,2,1]], [A 1 4 27584 [5,4,2,2,1,1,1,1,1,2,2,4,8,12,19,16,11,4], A 2 7 33936 [32,10,3,2,1]], [A 1 4 27648 [5,4,3,2,1,1,1,1,1,2,2,4,7,11,19,16,11,5], A 2 7 33840 [31,10,4,1,1,1]], [A 1 4 27664 [6,4,3,2,1,1,1,1,2,2,4,7,12,20,16,11,3], A 2 7 33792 [31,10,4,1,1,1]], [A 1 4 27712 [6,4,3,2,2,1,1,1,2,3,5,9,18,18,13,8], A 2 7 33696 [30,11,4,1,1,1]], [A 1 4 27744 [6,4,3,2,2,1,1,1,1,2,3,5,9,19,18,13,6], A 2 7 33648 [29,11,4,2,1,1]], [A 1 4 27824 [6,4,3,2,2,1,1,1,1,1,1,2,2,5,9,19,17,13,6], A 2 7 33552 [29,11,4,2,1,1]], [A 1 4 27824 [6,5,3,3,2,1,1,1,1,2,3,6,11,21,16,11,3], A 2 7 33504 [29,11,4,2,1,1]]]

def a19c2 : List (List GAct) := [[A 1 4 27856 [6,5,3,3,2,1,1,1,1,1,2,3,6,11,21,16,11,2], A 2 7 33408 [28,12,4,2,1,1]], [A 1 4 27888 [6,5,3,3,2,2,1,1,1,1,2,3,6,12,19,15,11,3], A 2 7 33344 [28,12,4,2,1,1]], [A 1 4 27936 [6,5,3,3,2,2,1,1,1,1,1,2,2,5,10,20,15,11,5], A 2 7 33264 [28,12,4,2,1,1]], [A 1 4 27952 [6,5,4,3,2,2,1,1,1,1,1,2,4,8,20,16,12,7], A 2 7 33200 [27,12,5,2,1,1]], [A 1 4 28000 [6,5,4,3,2,2,1,1,1,1,1,1,3,5,11,19,15,11,4], A 2 7 33104 [27,12,5,2,1,1]], [], [], [], [], [], [], []]

def a19c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [A 1 4 28928 [3,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,3,10,7,7,6,4,3,3,3,3,3,3]], [A 1 4 28976 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,3,10,6,6,5,4,3,3,2,2,2,2,2,3,2]]]

def a19c4 : List (List GAct) := [[A 1 4 29024 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,4,9,6,6,5,4,3,2,2,2,2,2,2,2,3,1]], [A 1 4 29056 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,8,5,6,5,3,3,2,2,2,1,2,1,2,2,2,3,1]], [A 1 4 29104 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,10,5,5,4,4,3,2,2,2,1,1,1,1,1,1,1,2,2,3,2]], [A 1 4 29136 [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,7,6,5,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 4 29168 [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,6,6,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 4 29200 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,6,4,5,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 4 29216 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,2,6,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 1 4 29248 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,6,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1]], [A 1 4 29216 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,6,4,1,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1]], [A 1 4 29168 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,6,5,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1]], [A 1 4 29120 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,3,3,4,6,7,1,2,3,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1]], [A 1 4 29072 [2,2,2,2,2,2,2,2,2,2,2,3,3,4,6,9,2,2,2,2,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1]]]

def a19c5 : List (List GAct) := [[A 1 4 29024 [3,3,3,3,3,3,3,4,5,6,10,3,5,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,3]], [A 0 3 44896 [18,14,8,5,2,1,1,1,1,2,2,3,12,17,9], A 1 4 28976 [2,2,2,2,2,2,2,2,3,3,4,5,7,9,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2], A 2 7 32048 [19,6,5,3,3,2,2,1,1,1,1,1,1,1,1]], [A 0 3 44832 [17,14,9,5,2,1,1,1,1,2,2,3,11,14,13], A 1 4 28960 [4,4,4,4,5,5,6,9,7,2,7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3], A 2 7 32096 [20,5,4,4,3,2,2,1,1,1,1,1,1,1,1]], [A 0 3 44784 [17,13,9,5,2,1,1,1,1,1,2,2,3,3,10,16,9], A 1 4 28896 [4,4,5,5,6,7,10,7,2,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,3], A 2 7 32128 [20,5,4,3,3,2,2,2,1,1,1,1,1,1,1]], [A 0 3 44720 [16,14,9,5,2,1,1,1,1,1,2,2,3,3,9,13,13], A 1 4 28864 [4,5,5,5,6,8,12,5,8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4], A 2 7 32160 [20,5,4,3,3,2,2,2,1,1,1,1,1,1,1]], [A 0 3 44672 [16,13,9,5,3,1,1,1,1,1,2,2,3,4,8,12,14], A 1 4 28816 [5,5,5,6,7,10,9,4,8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4], A 2 7 32208 [21,5,4,3,3,2,2,1,1,1,1,1,1,1,1]], [A 0 3 44608 [15,13,9,5,3,2,1,1,1,1,2,2,3,4,7,10,13,4], A 1 4 28800 [5,5,6,6,8,11,7,3,8,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5], A 2 7 32256 [21,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 3 44560 [15,13,9,5,3,2,1,1,1,1,2,2,3,4,6,8,12,8], A 1 4 28736 [5,5,6,7,9,12,6,8,8,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,3], A 2 7 32320 [22,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 3 44512 [15,13,9,5,3,2,1,1,1,2,2,3,4,5,6,11,12,1], A 1 4 28704 [5,6,6,8,10,11,5,8,7,3,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,3], A 2 7 32352 [22,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 3 44464 [14,13,9,6,3,2,1,1,1,2,2,3,4,5,5,9,12,4], A 1 4 28672 [5,6,7,8,11,10,5,8,7,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5], A 2 7 32416 [23,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1]], [A 0 3 44416 [14,12,9,6,4,2,1,1,1,2,2,3,4,5,4,6,11,9], A 1 4 28608 [5,6,7,9,13,9,8,8,5,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5], A 2 7 32480 [24,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44368 [13,12,9,6,4,2,1,1,1,1,2,2,3,4,5,3,4,10,10,3], A 1 4 28576 [5,6,7,9,13,10,8,8,4,2,1,1,1,1,1,1,1,1,2,2,3,4,5], A 2 7 32544 [24,4,3,2,2,2,2,1,1,1,1,1,1,1,1,1]]]

def a19c6 : List (List GAct) := [[A 0 3 44320 [13,12,9,6,4,2,1,1,1,1,2,3,4,5,4,3,6,11,8], A 1 4 28544 [5,6,7,9,14,9,9,8,4,2,1,1,1,1,1,1,1,1,2,2,3,5,3], A 2 7 32592 [25,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44288 [12,12,9,6,4,2,2,1,1,1,2,3,4,5,4,3,5,9,10,1], A 1 2 34944 [7,8,15,13,9,16,4,2,1,1,1,1,1,1,1,2,2,3,5,3], A 1 4 28480 [6,7,8,11,13,8,9,8,3,2,1,1,1,1,1,2,2,3,4,5], A 2 7 32672 [25,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44240 [12,11,9,6,4,3,2,1,1,1,2,3,4,5,4,3,4,8,9,4], A 1 4 28464 [6,7,8,11,13,8,9,9,3,1,1,1,1,1,1,1,1,2,3,4,5], A 2 7 32736 [26,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44208 [11,11,9,7,4,3,2,1,1,1,2,3,4,6,4,3,4,8,8,4], A 1 4 28400 [6,7,9,13,13,7,9,8,3,2,1,1,1,1,1,2,3,4,5], A 2 7 32816 [26,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44160 [11,11,9,7,4,3,1,1,1,1,1,2,3,4,6,4,3,3,7,9,5], A 1 2 34960 [7,9,17,14,8,16,4,2,1,1,1,1,1,2,3,4,5], A 1 4 28368 [6,7,9,13,13,8,10,7,3,2,1,1,1,1,2,3,4,5], A 2 7 32864 [27,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44128 [10,11,9,7,4,3,2,1,1,1,2,3,4,6,5,3,3,6,10,5], A 1 2 34960 [7,9,18,13,8,16,5,2,1,1,1,1,1,2,3,5,3], A 1 4 28336 [6,7,9,13,13,8,9,8,3,2,1,1,1,1,2,3,4,5], A 2 7 32944 [27,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44096 [10,10,9,7,5,3,2,1,1,1,2,3,4,6,5,3,3,5,10,6], A 1 4 28320 [5,7,9,13,13,9,9,8,4,2,1,1,1,1,2,3,4,4], A 2 7 33040 [28,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44064 [9,10,9,7,5,3,2,1,1,1,1,2,3,4,6,5,4,3,5,9,6], A 1 4 28288 [5,7,9,13,14,9,9,8,4,2,1,1,1,1,2,3,4,3], A 2 7 33120 [29,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44032 [9,10,8,7,5,4,2,1,1,1,1,2,3,5,7,5,4,4,10,7], A 1 4 28272 [5,6,8,12,14,9,9,8,6,2,2,1,1,1,2,3,4,3], A 2 7 33200 [29,5,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 44000 [8,9,8,7,5,4,3,2,1,1,1,2,3,5,7,5,4,3,7,7,4], A 1 4 28272 [4,5,7,10,14,10,7,8,7,5,2,2,1,1,1,1,2,2,3,3,1], A 2 7 33296 [30,4,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43968 [8,9,8,7,5,4,3,2,1,1,1,2,3,5,7,5,4,3,7,7,4], A 1 4 28288 [3,4,5,7,11,13,7,5,6,6,5,4,3,2,1,1,1,1,1,1,1,2,2,2,2], A 2 7 33392 [30,5,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43936 [7,8,8,7,5,4,3,2,2,1,1,1,2,3,5,8,5,4,4,9,5,2], A 1 2 35104 [6,8,17,13,11,17,6,2,1,1,1,1,1,1,1,2,4,3], A 1 4 28208 [3,4,6,8,12,11,6,5,6,6,6,4,3,2,2,1,1,1,1,1,1,2,2,2], A 2 7 33488 [31,5,2,1,1,1,1,1,1,1,1,1,1]]]

def a19c7 : List (List GAct) := [[A 0 3 43904 [7,8,8,7,5,4,3,2,2,1,1,1,2,3,5,8,5,5,5,8,4,2], A 1 2 35152 [6,8,17,13,11,18,6,2,1,1,1,1,1,1,2,3,4], A 1 4 28128 [3,4,6,8,13,11,6,6,7,7,5,3,2,2,2,1,1,1,1,1,1,2,2,1], A 2 7 33568 [31,5,2,1,1,1,1,1,1,1,1,1,1]], [A 0 3 43888 [6,8,7,7,6,4,3,2,2,1,1,1,1,2,3,5,8,6,5,6,7,4,1], A 1 2 35184 [6,8,16,12,12,19,6,3,1,1,1,1,1,1,2,4,2], A 1 4 28032 [3,4,6,8,14,10,7,7,7,7,5,3,2,2,1,1,1,1,1,1,2,2,1], A 2 7 33680 [32,5,2,1,1,1,1,1,1,1,1,1]], [A 0 3 43872 [6,7,7,7,5,5,4,2,2,1,1,1,1,2,4,6,8,6,5,8,4,4], A 1 2 35232 [6,7,14,11,12,22,7,3,1,1,1,1,1,1,2,3,3], A 1 4 27952 [3,4,6,9,15,9,7,7,8,7,5,3,2,2,1,1,1,1,1,2,2], A 2 7 33792 [32,6,2,1,1,1,1,1,1,1,1]], [A 0 3 43856 [6,7,7,6,5,5,4,3,2,1,1,1,1,2,4,7,8,6,5,8,4,3], A 1 2 35264 [6,7,14,11,12,22,7,3,2,1,1,1,1,2,2,4], A 1 4 27872 [3,4,6,9,15,9,7,8,8,7,5,3,2,1,1,1,1,1,1,2,2], A 2 7 33904 [33,6,2,1,1,1,1,1,1,1]], [A 0 3 43824 [5,6,6,6,6,5,4,3,2,2,1,1,1,1,2,4,7,8,6,5,7,4,3,1], A 1 2 35312 [6,6,13,13,12,22,7,4,2,1,1,1,1,2,3,2], A 1 4 27792 [3,4,6,9,15,9,7,8,9,7,5,3,2,2,1,1,1,1,2,1], A 2 7 34016 [34,5,2,1,1,1,1,1,1,1]], [A 1 2 35360 [6,6,12,14,11,23,7,4,2,1,1,1,1,2,3,2], A 1 4 27712 [2,3,5,7,12,13,9,8,9,8,6,3,2,2,1,1,1,1,1,2], A 2 7 34144 [34,6,2,1,1,1,1,1,1]], [A 1 2 35440 [6,5,10,17,10,9,17,6,3,2,1,1,1,1,1,1,2,3], A 1 4 27648 [2,3,5,7,12,12,9,8,9,9,6,4,2,2,1,1,1,1,1,1], A 2 7 34272 [35,6,2,1,1,1,1,1]], [A 1 2 35488 [6,5,9,18,10,9,17,7,3,2,1,1,1,1,1,2,3], A 1 4 27584 [2,3,4,7,11,13,9,8,10,9,7,4,2,2,1,1,1,1,1], A 2 7 34368 [36,6,2,1,1,1,1]], [A 1 2 35568 [6,5,9,18,9,9,18,7,3,2,2,1,1,1,1,2,2], A 1 4 27504 [1,2,3,5,8,14,11,9,10,11,8,5,2,2,1,1,1,1,1], A 2 7 34416 [36,6,2,1,1,1,1]], [A 1 2 35648 [6,5,8,19,8,8,19,7,4,2,2,1,1,1,1,2,2], A 1 4 27440 [1,2,3,4,7,13,12,10,10,11,9,5,3,2,1,1,1,1], A 2 7 34448 [36,6,2,1,1,1,1]], [A 1 2 35744 [5,3,3,7,17,6,7,7,18,7,4,2,2,1,1,1,1,1,2,1], A 2 7 34448 [36,6,2,1,1,1,1]], [A 1 2 35856 [4,2,3,2,5,13,9,5,7,21,8,4,3,2,1,1,1,1,1,1,2], A 2 7 34448 [36,6,2,1,1,1,1]]]

def a19 : List (List GAct) := a19c0 ++ a19c1 ++ a19c2 ++ a19c3 ++ a19c4 ++ a19c5 ++ a19c6 ++ a19c7

def r11v2c0 : List Row := [R b0 7000 14035 35984 47820 27376 33785 23215 34496, R b1 6990 14035 34720 47820 27296 33785 23205 34624, R b2 6990 14035 34864 47820 27296 33785 23205 34624, R b3 6980 14035 34960 47820 27296 33785 23195 34592, R b4 6975 14035 35072 47820 27312 33785 23190 34544, R b5 6960 14035 35152 47820 27312 33785 23175 34512, R b6 6945 14035 35232 47820 27328 33785 23160 34480, R b7 6930 14035 35312 47820 27344 33785 23145 34432, R b8 6915 14035 35392 47820 27360 33785 23130 34384, R b9 6890 14035 35440 47820 27376 33785 23105 34352, R b10 6865 14035 35472 47820 27392 33785 23080 34304, R b11 6840 14035 35504 47820 27408 33785 23055 34272]

def r11v2c1 : List Row := [R b12 6820 14035 35552 47820 27456 33785 23035 34176, R b13 6785 14035 35552 47820 27472 33785 23000 34160, R b14 6755 14035 35552 47820 27504 33785 22970 34096, R b15 6725 14035 35568 47820 27536 33785 22940 34032, R b16 6695 14035 35584 47820 27568 33785 22910 33968, R b17 6655 14035 35568 47820 27584 33785 22870 33936, R b18 6620 14035 35552 47820 27648 33785 22835 33840, R b19 6580 14035 35536 47820 27664 33785 22795 33792, R b20 6545 14035 35520 47820 27712 33785 22760 33696, R b21 6500 14035 35472 47820 27744 33785 22715 33648, R b22 6460 14035 35456 47820 27824 33785 22675 33552, R b23 6415 14035 35408 47820 27824 33785 22630 33504]

def r11v2c2 : List Row := [R b24 6375 14035 33106 47820 27856 33785 22590 33408, R b25 6325 14035 33056 47820 27888 33785 22540 33344, R b26 6275 14035 33006 47820 27936 33785 22490 33264, R b27 6225 14035 32956 47820 27952 33785 22440 33200, R b28 6180 14035 32911 47820 28000 33785 22395 33104, R b29 6125 14035 32856 47820 27824 33785 22340 35296, R b30 6070 14035 32801 47820 27888 33785 22285 35280, R b31 6015 14035 32746 47820 27968 33785 22230 35248, R b32 5965 14035 32696 47820 28048 33785 22180 35200, R b33 5910 14035 32641 47820 28112 33785 22125 35168, R b34 5850 14035 32581 47820 28192 33785 22065 37304, R b35 5790 14035 32521 47820 28272 33785 22005 37304]

def r11v2c3 : List Row := [R b36 5735 14035 32466 47820 28336 33785 21950 37304, R b37 5670 14035 32401 47820 28400 33785 21885 37304, R b38 5605 14035 32336 47820 28464 33785 21820 37304, R b39 5545 14035 32276 47820 28544 33785 21760 37304, R b40 5485 14035 32216 47820 28544 33785 21700 37304, R b41 5415 14035 32146 47820 28464 33785 21630 37304, R b42 5350 14035 32081 47820 28416 33785 21565 37304, R b43 5280 14035 32011 47820 28352 33785 21495 37304, R b44 5215 14035 31946 47820 28304 33785 21430 37304, R b45 5140 14035 31871 47820 28224 33785 21355 37304, R b46 5070 14035 31801 47820 28928 33785 21285 37304, R b47 5000 14035 31731 47820 28976 33785 21215 37304]

def r11v2c4 : List Row := [R b48 5000 14035 31731 47820 29024 33785 21215 37304, R b49 5065 14035 31796 47820 29056 33785 21280 37304, R b50 5140 14035 31871 47820 29104 33785 21355 37304, R b51 5210 14035 31941 47820 29136 33785 21425 37304, R b52 5280 14035 32011 47820 29168 33785 21495 37304, R b53 5345 14035 32076 47820 29200 33785 21560 37304, R b54 5410 14035 33552 47820 29216 33785 21625 37304, R b55 5480 14035 32211 47820 29248 33785 21695 37304, R b56 5545 14035 32276 47820 29216 33785 21760 37304, R b57 5605 14035 32336 47820 29168 33785 21820 37304, R b58 5665 14035 32396 47820 29120 33785 21880 37304, R b59 5730 14035 32461 47820 29072 33785 21945 37304]

def r11v2c5 : List Row := [R b60 5790 14035 32521 47820 29024 33785 22005 34752, R b61 5845 14035 33856 44896 28976 33785 22060 32048, R b62 5905 14035 32636 44832 28960 33785 22120 32096, R b63 5960 14035 32691 44784 28896 33785 22175 32128, R b64 6020 14035 32751 44720 28864 33785 22235 32160, R b65 6070 14035 32801 44672 28816 33785 22285 32208, R b66 6125 14035 32856 44608 28800 33785 22340 32256, R b67 6175 14035 32906 44560 28736 33785 22390 32320, R b68 6230 14035 32961 44512 28704 33785 22445 32352, R b69 6275 14035 33006 44464 28672 33785 22490 32416, R b70 6320 14035 33051 44416 28608 33785 22535 32480, R b71 6370 14035 33101 44368 28576 33785 22585 32544]

def r11v2c6 : List Row := [R b72 6415 14035 33146 44320 28544 33785 22630 32592, R b73 6455 14035 34944 44288 28480 33785 22670 32672, R b74 6500 14035 33231 44240 28464 33785 22715 32736, R b75 6540 14035 33840 44208 28400 33785 22755 32816, R b76 6585 14035 34960 44160 28368 33785 22800 32864, R b77 6620 14035 34960 44128 28336 33785 22835 32944, R b78 6655 14035 33872 44096 28320 33785 22870 33040, R b79 6690 14035 33872 44064 28288 33785 22905 33120, R b80 6725 14035 33888 44032 28272 33785 22940 33200, R b81 6755 14035 33920 44000 28272 33785 22970 33296, R b82 6785 14035 33936 43968 28288 33785 23000 33392, R b83 6815 14035 35104 43936 28208 33785 23030 33488]

def r11v2c7 : List Row := [R b84 6845 14035 35152 43904 28128 33785 23060 33568, R b85 6865 14035 35184 43888 28032 33785 23080 33680, R b86 6890 14035 35232 43872 27952 33785 23105 33792, R b87 6910 14035 35264 43856 27872 33785 23125 33904, R b88 6930 14035 35312 43824 27792 33785 23145 34016, R b89 6945 14035 35360 47820 27712 33785 23160 34144, R b90 6960 14035 35440 47820 27648 33785 23175 34272, R b91 6970 14035 35488 47820 27584 33785 23185 34368, R b92 6985 14035 35568 47820 27504 33785 23200 34416, R b93 6990 14035 35648 47820 27440 33785 23205 34448, R b94 6990 14035 35744 47820 26816 33785 23205 34448, R b95 6995 14035 35856 47820 26816 33785 23210 34448]

def r11v2 : List Row := r11v2c0 ++ r11v2c1 ++ r11v2c2 ++ r11v2c3 ++ r11v2c4 ++ r11v2c5 ++ r11v2c6 ++ r11v2c7

theorem st19 : stepRows [bankOf r5v2, bankOf r9v2, bankOf r13v1] r11v1 a19 = r11v2 := by decide +kernel

def a20c0 : List (List GAct) := [[A 0 6 52032 [11,5,3,2,1,1,1,1,1,1,1,1,1,1,2]], [A 0 6 52128 [10,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 6 52240 [10,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 6 52336 [10,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 6 52448 [10,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 6 52528 [9,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 6 52672 [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 6 52832 [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 0 6 52976 [8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 0 6 53072 [8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 6 53200 [8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 6 53312 [8,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]]]

def a20c1 : List (List GAct) := [[A 0 6 53456 [7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 6 53552 [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3]], [A 0 6 53648 [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 6 53760 [6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 6 54112 [6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,2]], [A 0 6 54384 [6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 0 6 54592 [6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,2,1,1]], [A 0 6 54512 [6,4,2,2,1,1,1,1,1,1,1,1,2,2,3,1,1,1,1]], [A 0 6 54464 [6,4,3,2,2,2,2,2,2,3,2,1,1,1]], [A 0 6 54336 [6,4,3,2,2,2,2,2,2,3,2,1,1,1]], [A 0 6 54240 [6,4,2,2,2,2,2,2,2,3,2,1,1,1,1]], [A 0 6 54192 [6,4,3,2,2,2,2,3,4,2,1,1,1]]]

def a20c2 : List (List GAct) := [[A 0 6 54192 [7,4,3,3,3,3,4,2,1,1,1,1]], [A 0 6 54160 [7,5,4,3,3,4,3,1,1,1,1]], [A 0 6 54144 [7,5,4,4,4,4,2,1,1,1]], [A 0 6 54128 [8,5,4,5,5,2,1,1,1,1]], [A 0 6 54128 [8,6,5,6,3,2,1,1,1]], [A 0 6 54096 [9,6,5,6,3,1,1,1,1]], [A 0 6 54096 [9,6,6,5,3,1,1,1,1]], [A 0 6 54096 [9,7,7,4,2,1,1,1,1]], [A 0 6 54096 [9,7,7,4,2,1,1,1,1]], [A 0 6 54112 [10,7,7,4,2,1,1,1]], [], []]

def a20c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a20c4 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a20c5 : List (List GAct) := [[], [], [], [A 0 0 36032 [4,2,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 36000 [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 35904 [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 35824 [5,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 35728 [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 0 35680 [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1]], [A 0 0 35568 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1]], [A 0 0 35472 [6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1]], [A 0 0 35392 [7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1]]]

def a20c6 : List (List GAct) := [[A 0 0 35296 [8,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1]], [A 0 6 51440 [8,3,1,1,1,1,1,1,1,1,1,2,2,2,3,4]], [A 0 0 35168 [9,3,1,1,1,1,1,1,1,1,2,2,3,2,2,2]], [A 0 0 35088 [10,3,1,1,1,1,1,1,1,2,2,3,2,2,2]], [A 0 0 35056 [10,3,2,1,1,1,1,1,2,2,3,2,2,1,1]], [A 0 6 51216 [10,4,2,1,1,1,1,2,2,3,5,1]], [A 0 6 51168 [11,3,2,1,1,1,1,2,2,4,5]], [A 0 0 34928 [11,4,2,1,1,1,1,2,3,2,1,1,1,1,1]], [A 0 0 34912 [11,4,2,2,1,1,1,2,2,2,1,1,1,1,1]], [A 0 0 34896 [11,4,2,2,1,1,1,2,2,1,1,1,1,1,1,1]], [A 0 6 51120 [11,4,2,2,1,1,1,1,2,3,5]], [A 0 6 51120 [12,4,2,2,2,1,1,2,4,3]]]

def a20c7 : List (List GAct) := [[A 0 6 51152 [12,4,2,1,1,1,1,2,1,2,4,2]], [A 0 6 51184 [12,4,2,1,1,1,1,1,2,2,3,3]], [A 0 6 51232 [12,4,3,1,1,1,1,1,2,2,4,1]], [A 0 6 51232 [12,5,2,2,1,1,1,2,6,1]], [A 0 6 51296 [12,5,3,1,1,1,1,1,3,5]], [A 0 6 51344 [12,5,3,2,1,1,1,2,6]], [A 0 6 51408 [12,5,3,2,1,1,1,1,2,5]], [A 0 6 51488 [12,5,3,2,1,1,1,1,1,2,4]], [A 0 6 51584 [12,5,3,2,1,1,1,1,1,1,3,2]], [A 0 6 51680 [12,5,3,2,1,1,1,1,1,1,1,4]], [A 0 6 51792 [11,5,3,2,1,1,1,1,1,1,1,1,1,3]], [A 0 6 51920 [11,5,3,2,1,1,1,1,1,1,1,1,1,2,1]]]

def a20 : List (List GAct) := a20c0 ++ a20c1 ++ a20c2 ++ a20c3 ++ a20c4 ++ a20c5 ++ a20c6 ++ a20c7

def r12v2c0 : List Row := [R b0 32575 39610 59306 71136 26731 33785 52032 62879, R b1 32575 39620 59306 71104 26731 33785 52128 62889, R b2 32575 39620 59306 71040 26731 33785 52240 62889, R b3 32575 39630 59306 71040 26731 33785 52336 62899, R b4 32575 39635 59306 70976 26731 33785 52448 62904, R b5 32575 39650 59306 70944 26731 33776 52528 62919, R b6 32575 39665 59306 70896 26731 33744 52672 62934, R b7 32575 39680 59306 70880 26731 33696 52832 62949, R b8 32575 39695 59306 70832 26731 33648 52976 62964, R b9 32575 39720 59306 70800 26731 33632 53072 62989, R b10 32575 39745 59306 70768 26731 33584 53200 63014, R b11 32575 39770 59306 70736 26731 33552 53312 63039]

def r12v2c1 : List Row := [R b12 32575 39790 59306 70688 26731 33504 53456 63059, R b13 32575 39825 59306 70672 26731 33472 53552 63094, R b14 32575 39855 59306 70608 26731 33440 53648 63124, R b15 32575 39885 59306 70576 26731 33392 53760 63154, R b16 32575 39915 59306 70528 26731 33785 54112 63184, R b17 32575 39955 59306 70496 26731 33785 54384 63224, R b18 32575 39990 59306 70416 26731 33785 54592 63259, R b19 32575 40030 59306 70384 26731 33785 54512 63299, R b20 32575 40065 59306 70320 26731 33785 54464 63334, R b21 32575 40110 59306 70368 26731 33785 54336 63379, R b22 32575 40150 59306 70448 26731 33785 54240 63419, R b23 32575 40195 59306 70528 26731 33072 54192 63464]

def r12v2c2 : List Row := [R b24 32575 40235 59306 70608 26731 33008 54192 63504, R b25 32575 40285 59306 70704 26731 32976 54160 63554, R b26 32575 40335 59306 70816 26731 32928 54144 63604, R b27 32575 40385 59306 70912 26731 32880 54128 63654, R b28 32575 40430 59306 70992 26731 32832 54128 63699, R b29 32575 40485 59306 71104 26731 32800 54096 63754, R b30 32575 40540 59306 71216 26731 32752 54096 63809, R b31 32575 40595 59306 71328 26731 32704 54096 63864, R b32 32575 40645 59306 71424 26731 32656 54096 63914, R b33 32575 40700 59306 71536 26731 32608 54112 63969, R b34 32575 40760 59306 71664 26731 32560 48790 64029, R b35 32575 40820 59306 71776 26731 32512 48790 64089]

def r12v2c3 : List Row := [R b36 32575 40875 59306 71888 26731 32448 48790 64144, R b37 32575 40940 59306 72016 26731 32400 48790 64209, R b38 32575 41005 59306 72144 26731 32352 48790 64274, R b39 32575 41065 59306 72272 26731 32304 48790 64334, R b40 32575 41125 59306 72384 26731 32240 48790 64394, R b41 32575 41195 59306 74980 26731 32192 48790 64464, R b42 32575 41260 59306 75045 26731 32128 48790 64529, R b43 32575 41330 59306 75115 26731 32080 48790 64599, R b44 32575 41395 59306 75180 26731 32000 48790 64664, R b45 32575 41470 59306 75255 26731 31968 48790 64739, R b46 32575 41540 59306 75325 26731 31888 48790 64809, R b47 32575 41610 59306 75395 26731 31824 48790 64879]

def r12v2c4 : List Row := [R b48 32575 41610 59306 75395 26731 31776 48790 64879, R b49 32575 41545 59306 75330 26731 31840 48790 64814, R b50 32575 41470 59306 75255 26731 31888 48790 64739, R b51 32575 41400 59306 75185 26731 31936 48790 64669, R b52 32575 41330 59306 75115 26731 31968 48790 64599, R b53 32575 41265 59306 75050 26731 32000 48790 64534, R b54 32575 41200 59306 74985 26731 32016 48790 64469, R b55 32575 41130 59306 74915 26731 32032 48790 64399, R b56 32575 41065 59306 74850 26731 32064 48790 64334, R b57 32575 41005 59306 74790 26731 32080 48790 64274, R b58 32575 40945 59306 74730 26731 32096 48790 64214, R b59 32575 40880 59306 74665 26731 32112 48790 64149]

def r12v2c5 : List Row := [R b60 32575 40820 59306 74605 26731 32128 48790 64089, R b61 32575 40765 59306 74550 26731 32400 48790 64034, R b62 32575 40705 59306 74490 26731 32640 48790 63974, R b63 36032 40650 59306 74435 26731 32864 48790 63919, R b64 36000 40590 59306 74375 26731 32960 48790 63859, R b65 35904 40540 59306 72704 26731 33168 48790 63809, R b66 35824 40485 59306 72624 26731 33280 48790 63754, R b67 35728 40435 59306 72592 26731 33424 48790 63704, R b68 35680 40380 59306 72512 26731 33472 48790 63649, R b69 35568 40335 59306 72480 26731 33584 48790 63604, R b70 35472 40290 59306 72416 26731 33680 48790 63559, R b71 35392 40240 59306 72352 26731 33728 48790 63509]

def r12v2c6 : List Row := [R b72 35296 40195 59306 72304 26731 33776 48790 63464, R b73 32575 40155 59306 72256 26731 33785 51440 63424, R b74 35168 40110 59306 72192 26731 33785 48790 63379, R b75 35088 40070 59306 72160 26731 33785 48790 63339, R b76 35056 40025 59306 72080 26731 33785 48790 63294, R b77 32575 39990 59306 72048 26731 33785 51216 63259, R b78 32575 39955 59306 71984 26731 33785 51168 63224, R b79 34928 39920 59306 71920 26731 33785 48790 63189, R b80 34912 39885 59306 71872 26731 33785 48790 63154, R b81 34896 39855 59306 71824 26731 33785 48790 63124, R b82 32575 39825 59306 71776 26731 33785 51120 63094, R b83 32575 39795 59306 71712 26731 33785 51120 63064]

def r12v2c7 : List Row := [R b84 32575 39765 59306 71648 26731 33785 51152 63034, R b85 32575 39745 59306 71600 26731 33785 51184 63014, R b86 32575 39720 59306 71552 26731 33785 51232 62989, R b87 32575 39700 59306 71504 26731 33785 51232 62969, R b88 32575 39680 59306 71440 26731 33785 51296 62949, R b89 32575 39665 59306 71392 26731 33785 51344 62934, R b90 32575 39650 59306 71344 26731 33785 51408 62919, R b91 32575 39640 59306 71312 26731 33785 51488 62909, R b92 32575 39625 59306 71264 26731 33785 51584 62894, R b93 32575 39620 59306 71248 26731 33785 51680 62889, R b94 32575 39620 59306 71200 26731 33785 51792 62889, R b95 32575 39615 59306 71168 26731 33785 51920 62884]

def r12v2 : List Row := r12v2c0 ++ r12v2c1 ++ r12v2c2 ++ r12v2c3 ++ r12v2c4 ++ r12v2c5 ++ r12v2c6 ++ r12v2c7

theorem st20 : stepRows [bankOf r15v1] r12v1 a20 = r12v2 := by decide +kernel

def a21c0 : List (List GAct) := [[A 0 8 0 [9,6,4,4,4,4,2]], [A 0 8 0 [8,6,4,4,4,4,3]], [A 0 8 0 [8,6,4,4,3,4,4]], [A 0 8 0 [7,5,4,4,3,3,3,4]], [A 0 8 0 [7,5,4,3,3,3,3,4,1]], [A 0 8 0 [7,5,4,3,3,3,3,4,1]], [A 0 8 0 [6,5,4,3,3,3,3,3,3]], [A 0 8 0 [6,4,4,3,3,3,3,3,4]], [A 0 8 0 [5,4,3,3,2,2,2,2,3,3,4]], [A 0 8 0 [5,4,3,3,2,2,2,2,2,3,3,2]], [A 0 8 0 [4,3,3,2,2,2,2,2,2,2,2,2,3,2]], [A 0 8 0 [4,3,2,2,2,2,2,2,2,2,2,2,3,3]]]

def a21c1 : List (List GAct) := [[A 0 8 0 [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,3,1]], [A 0 8 0 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3]], [A 0 8 0 [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [], [], [], [], [A 0 6 44768 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 0 6 44576 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 0 6 44368 [6,2,1,1,1,1,1,1,1,1,1,2,2,3,4,5]], [A 0 3 43440 [6,2,1,1,1,1,1,1,1,1,2,2,3,4,5,1]], [A 0 5 24800 [7,2,1,1,1,1,1,1,1,2,2,3,4,6]]]

def a21c2 : List (List GAct) := [[A 0 5 24928 [7,3,1,1,1,1,1,1,2,2,3,4,6]], [A 0 5 25088 [8,3,1,1,1,1,1,2,2,3,4,6]], [A 0 5 25120 [8,3,1,1,1,1,1,1,2,2,3,4,5]], [A 0 5 25280 [9,3,1,1,1,1,1,2,2,3,5,4]], [A 0 5 25344 [9,3,2,1,1,1,1,2,3,4,6]], [A 0 5 25408 [9,3,2,1,1,1,1,1,2,3,4,5]], [A 0 5 25424 [9,3,2,1,1,1,1,1,1,2,3,5,3]], [A 0 5 25504 [10,3,2,1,1,1,1,1,2,3,5,3]], [A 0 5 25520 [10,4,2,1,1,1,1,1,2,3,5,2]], [A 0 5 25552 [11,4,1,1,1,1,1,1,1,2,3,5,1]], [A 0 5 25552 [11,4,2,1,1,1,1,1,1,2,3,5]], [A 0 5 25600 [11,4,2,1,1,1,1,1,1,2,3,5]]]

def a21c3 : List (List GAct) := [[A 0 5 25584 [12,4,2,1,1,1,1,1,1,2,3,4]], [A 0 5 25616 [12,5,2,1,1,1,1,1,1,2,4,2]], [A 0 5 25600 [12,5,2,1,1,1,1,1,1,2,3,3]], [A 0 5 25584 [12,5,3,1,1,1,1,1,2,2,4]], [A 0 3 44320 [13,5,2,2,1,1,1,1,1,2,3,1]], [A 0 5 25504 [13,5,3,2,1,1,1,1,2,3,1]], [A 0 5 25440 [13,5,3,2,1,1,1,1,1,2,3]], [A 0 5 25408 [13,6,3,2,1,1,1,1,2,3]], [A 0 5 25344 [13,6,3,2,1,1,1,1,1,2,2]], [A 0 5 25280 [13,6,3,2,1,1,1,1,1,1,2,1]], [A 0 6 43632 [13,6,3,2,2,1,1,1,1,1,2]], [A 0 6 43712 [13,6,3,2,2,1,1,1,1,1,1,1]]]

def a21 : List (List GAct) := a21c0 ++ a21c1 ++ a21c2 ++ a21c3

def r13v2c0 : List Row := [R b63 18800 23305 42105 42912 23305 26705 42095 50000, R b64 18800 23305 42105 43008 23305 26705 42095 50000, R b65 18800 23305 42105 43136 23305 26705 42095 50000, R b66 18800 23305 42105 43296 23305 26705 42095 50000, R b67 18800 23305 42105 43504 23305 26705 44768 46288, R b68 18800 23305 42105 43696 23305 26705 44576 46336, R b69 18800 19696 42105 43888 23305 26705 44368 50000, R b70 18800 19776 42105 43440 23305 26705 42095 50000, R b71 18800 19840 42105 44240 23305 24800 42095 50000, R b72 18800 19904 42105 44384 23305 24928 42095 50000, R b73 18800 19984 42105 44528 23305 25088 42095 50000, R b74 18800 20064 42105 44608 23305 25120 42095 50000]

def r13v2c1 : List Row := [R b75 18800 20144 42105 44736 23305 25280 42095 50000, R b76 18800 20208 42105 44816 23305 25344 42095 50000, R b77 18800 20304 42105 44896 23305 25408 42095 50000, R b78 18800 20384 42105 44944 23305 25424 42095 50000, R b79 18800 20480 42105 45024 23305 25504 42095 50000, R b80 18800 20576 42105 45072 23305 25520 42095 50000, R b81 18800 20672 42105 45120 23305 25552 42095 50000, R b82 18800 20768 42105 45136 23305 25552 42095 50000, R b83 18800 20848 42105 45184 23305 25600 42095 50000, R b84 18800 20944 42105 45200 23305 25584 42095 50000, R b85 18800 21040 42105 45216 23305 25616 42095 50000, R b86 18800 21120 42105 45216 23305 25600 42095 50000]

def r13v2c2 : List Row := [R b87 18800 21216 42105 45216 23305 25584 42095 50000, R b88 18800 21312 42105 44320 23305 26705 42095 50000, R b89 18800 21408 42105 45216 23305 25504 42095 50000, R b90 18800 21488 42105 45216 23305 25440 42095 50000, R b91 18800 21584 42105 45216 23305 25408 42095 48272, R b92 18800 21680 42105 45216 23305 25344 42095 50000, R b93 18800 21760 42105 45216 23305 25280 42095 48448, R b94 18800 21760 42105 45184 23305 26705 43632 48448, R b95 18800 21760 42105 45184 23305 26705 43712 48448]

def r13v2 : List Row := r13v2c0 ++ r13v2c1 ++ r13v2c2

theorem st21 : stepRows [bankOf r15v1] r13v1 a21 = r13v2 := by decide +kernel

def a22c0 : List (List GAct) := [[A 1 2 37360 [2,3,5,10,13,12,11,8,7,5,5,3,3,2,2,1,1,1,1,1]], [A 1 0 22784 [2,3,4,4,5,5,6,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]], [A 1 2 39760 [3,4,3,3,4,4,5,5,5,4,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2]], [A 1 0 22960 [4,3,2,2,3,3,4,4,5,4,4,3,2,2,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,2]], [A 1 2 39904 [5,2,1,2,2,2,2,3,3,4,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,4,4,4,3,1]], [A 1 0 23088 [5,2,1,1,1,1,1,2,2,2,3,3,4,4,3,3,3,2,2,1,1,1,1,1,1,1,2,2,2,3,3,4,4,4,5,5,4,4,2]], [A 1 2 39920 [5,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,2,2,3,3,4,4,5,5,5,5,5,2]], [A 1 0 23104 [6,2,1,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,2,2,2,2,2,3,4,4,5,6,6,6,6,3]], [A 1 2 39728 [7,2,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,3,3,3,4,5,6,6,7,7,6]], [A 1 0 23088 [7,3,1,1,1,1,1,2,2,3,3,4,4,4,4,3,3,3,3,4,5,6,7,7,7,7]], [A 1 2 39616 [7,3,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,3,4,5,6,7,8,8,7,1]], [A 1 0 23072 [8,3,2,1,1,1,1,2,2,3,4,4,4,4,3,3,4,4,5,6,7,8,8,8]]]

def a22c1 : List (List GAct) := [[A 1 2 39504 [8,3,2,1,1,1,1,1,2,2,3,4,4,4,4,4,4,4,5,7,8,9,9,5]], [A 1 0 23088 [9,4,1,1,1,1,1,2,2,3,4,4,4,4,4,5,5,6,8,9,9,9]], [A 1 2 39440 [9,4,2,1,1,1,1,1,2,2,3,4,4,4,4,4,5,6,7,9,10,10,2]], [A 1 0 23136 [9,4,2,2,1,1,1,2,3,3,4,5,4,4,5,6,8,10,11,11]], [A 1 2 39392 [9,4,2,2,1,1,1,1,1,2,3,3,4,4,4,4,4,6,8,10,11,11]], [A 1 0 23184 [10,5,2,1,1,1,1,1,2,3,3,4,4,4,4,4,6,8,11,12,9]], [A 1 2 39344 [10,4,3,1,1,1,1,1,1,2,2,3,4,4,4,4,4,6,9,11,13,7]], [A 1 2 39264 [10,5,3,2,1,1,1,2,2,3,4,4,4,4,4,7,9,12,13,5]], [A 1 0 23280 [10,6,3,2,1,1,1,1,2,3,3,4,4,4,4,4,8,11,13,11]], [], [], []]

def a22c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a22c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a22c4 : List (List GAct) := [[], [A 1 4 14848 [9,9,9,8,6,3,2,2,1,1,1,2,4,7,11,11,9,1], A 2 2 38064 [5,3,2,1,1,1,1,1,1,1,1,1,1,2,3,5,3]], [A 0 2 35776 [11,10,8,6,4,3,2,2,1,1,1,20,16,11], A 1 4 14800 [9,10,10,8,6,3,3,2,1,2,3,5,7,10,11,6], A 2 6 58240 [4,3,2,1,1,1,1,1,1,1,1,1,1,2,3,4,5]], [A 0 2 35584 [12,10,8,6,4,3,2,1,1,1,1,1,17,15,13,1], A 1 4 14768 [9,10,10,9,6,4,1,1,2,2,2,4,6,8,11,10,1], A 2 0 22880 [4,3,2,1,1,1,1,1,1,1,1,1,2,2,3,6,2]], [A 0 2 35696 [11,10,8,6,4,3,2,2,1,1,1,1,1,16,14,13,2], A 1 4 14768 [9,10,11,9,6,4,1,1,2,1,2,3,5,7,10,10,5], A 2 6 58016 [3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,5]], [A 0 2 35792 [11,9,8,6,4,3,3,2,1,1,1,1,1,15,12,12,6], A 1 4 14768 [9,10,11,9,6,3,1,1,1,1,2,1,2,3,5,8,11,10,2], A 2 0 22672 [3,3,2,2,1,1,1,1,1,1,1,1,2,3,5,5]], [A 0 2 35872 [10,9,8,6,5,3,2,2,1,1,1,1,1,1,1,14,11,12,7], A 1 4 14768 [9,10,11,9,7,3,1,1,1,1,2,2,3,5,7,10,10,4], A 2 6 57792 [3,3,2,2,1,1,1,1,1,1,1,2,2,4,7,1]], [A 0 2 36016 [10,9,7,6,5,4,2,2,1,1,1,1,1,1,1,2,11,10,11,10], A 1 4 14784 [9,10,11,9,7,3,1,1,1,1,1,2,2,3,5,8,10,9,3], A 2 0 22480 [3,3,2,2,1,1,1,1,1,1,1,2,3,5,6]], [A 0 2 36096 [9,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,10,9,10,10,2], A 1 4 14800 [9,10,11,10,7,2,1,1,1,1,1,1,2,1,2,3,5,8,9,9,2], A 2 6 57600 [3,3,2,2,1,1,1,1,1,1,1,2,3,5,6]], [A 0 2 36176 [9,8,7,6,5,4,3,2,1,1,1,1,1,1,1,2,2,9,8,9,9,6], A 1 4 14800 [9,10,11,10,7,2,1,1,1,1,1,1,1,2,2,3,5,8,9,8,3], A 2 0 22272 [3,3,2,1,1,1,1,1,1,1,1,1,2,3,5,6]], [A 0 2 36240 [9,8,7,6,5,4,3,2,1,1,1,1,1,1,2,2,2,8,7,8,8,9], A 1 4 14816 [8,10,11,10,8,2,1,1,1,1,1,1,1,1,2,2,3,5,8,8,8,3], A 2 6 57344 [3,2,2,2,1,1,1,1,1,1,1,2,3,5,5,2]], [A 0 2 36352 [8,7,7,6,5,4,3,2,2,1,1,1,1,1,1,2,2,3,6,5,6,7,7,8], A 1 4 14848 [8,10,11,10,8,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,8,9,8], A 2 0 22112 [3,2,2,2,1,1,1,1,1,1,1,2,2,4,7,2]]]

def a22c5 : List (List GAct) := [[A 0 2 36432 [8,7,6,6,5,4,3,3,2,1,1,1,1,1,1,2,2,3,6,4,5,6,6,7,5], A 1 4 14848 [8,10,11,10,8,2,1,1,1,1,1,1,1,1,1,1,2,2,3,5,8,8,7,2], A 2 6 57120 [2,1,2,2,2,1,1,1,1,1,1,1,1,1,2,3,5,5]], [A 0 2 36496 [7,7,6,5,5,4,3,3,2,2,1,1,1,1,1,1,2,2,3,5,4,4,4,6,6,7,3], A 1 4 14864 [8,9,11,11,8,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,8,8,7,1], A 2 0 21680 [2,2,2,2,2,1,1,1,1,1,1,1,1,2,3,5,5]], [A 0 2 36576 [7,6,6,5,5,4,3,3,2,2,2,1,1,1,1,2,2,3,4,2,3,2,3,3,5,5,6,7], A 2 0 21648 [3,2,2,2,1,2,1,1,1,1,1,1,2,3,6,4]], [A 0 2 36640 [7,6,6,5,5,4,3,3,2,2,2,1,1,1,1,2,2,3,4,1,4,1,1,2,2,3,4,4,5,6,3], A 2 6 56640 [3,2,2,2,1,2,1,1,1,1,1,2,3,5,6]], [A 0 2 36736 [6,6,5,5,4,4,4,3,2,2,2,2,1,1,1,1,2,2,3,4,4,4,3,4,4,5,5,6,1], A 2 0 21664 [4,2,2,2,2,1,1,1,1,1,2,3,6,5]], [A 0 2 36784 [6,5,5,5,4,4,3,3,3,2,2,2,1,1,1,1,1,2,2,3,4,2,5,2,2,3,4,4,4,5,5], A 2 0 21648 [5,2,2,1,1,1,1,1,1,1,1,2,3,6,5]], [A 0 2 36848 [6,5,5,5,4,4,3,3,3,2,2,2,1,1,1,1,1,2,2,3,4,2,4,2,2,2,3,3,3,3,4,5,3], A 2 0 21632 [6,2,2,2,1,1,1,1,2,3,6,6]], [A 0 2 36896 [5,5,5,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,2,3,4,2,1,4,2,2,1,1,1,2,2,2,2,3,3,4,5,1], A 2 0 21616 [6,2,2,1,1,1,1,1,1,2,3,6,6]], [A 0 2 36896 [5,5,5,4,4,4,3,3,3,3,2,2,2,1,1,1,2,3,4,3,1,4,3,1,1,1,1,1,2,2,2,2,2,3,3,4,3], A 2 0 21568 [6,3,1,1,1,1,1,1,1,2,3,6,6]], [A 0 2 36864 [5,5,4,4,4,4,4,3,3,3,2,2,2,1,1,2,3,4,4,1,4,2,2,1,1,1,1,1,2,2,2,2,2,3,3,4,2], A 2 6 56128 [7,2,1,1,1,1,1,1,1,2,3,6,6]], [A 0 2 36848 [5,5,4,4,4,4,4,3,3,3,2,2,2,2,2,3,4,4,1,5,2,2,1,1,1,1,1,2,2,2,2,2,3,3,4,1], A 2 0 21424 [8,2,1,1,1,1,1,1,2,4,7,4]], [A 0 2 36816 [5,5,4,4,4,4,4,4,3,3,3,2,2,3,4,6,1,5,3,2,1,1,1,1,1,1,1,1,2,2,2,3,3,4,1], A 2 6 55920 [8,2,1,1,1,1,1,1,2,4,8,3]]]

def a22c6 : List (List GAct) := [[A 0 2 36816 [5,4,4,4,4,4,4,4,3,3,3,3,2,3,5,5,1,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4], A 2 6 55824 [9,2,1,1,1,1,1,2,4,8,3]], [A 0 2 36784 [5,4,4,4,4,4,4,4,4,3,3,2,2,4,5,4,1,6,3,1,2,1,1,1,1,1,1,1,1,1,1,2,2,3,3,3], A 2 6 55728 [9,3,1,1,1,1,2,4,8,3]], [A 0 2 36752 [4,4,4,4,4,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,2,3,4,3,6,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,1], A 2 6 55664 [9,3,1,1,1,1,2,4,8,3]], [A 0 2 36656 [5,4,4,4,4,4,4,4,4,4,4,4,6,5,2,6,4,2,2,1,1,1,1,1,1,1,1,2,2,3,4,1], A 2 6 55552 [10,3,2,1,2,4,8,3]], [A 0 2 36592 [5,4,4,4,4,4,4,4,4,3,3,3,3,5,6,2,7,4,3,2,1,1,1,1,1,1,2,2,3,4,1], A 2 6 55568 [9,3,2,1,1,1,2,4,8,2]], [A 0 2 36512 [5,5,5,5,5,5,5,5,4,4,7,6,8,5,3,1,1,1,1,1,1,1,2,2,3,4,1], A 2 6 55472 [10,3,2,1,1,2,4,8,2]], [A 0 2 36448 [5,5,5,5,5,5,5,5,5,6,8,3,8,5,3,1,1,1,1,1,1,1,2,2,3,4], A 2 6 55472 [10,3,2,1,2,2,4,8,1]], [A 0 2 36384 [5,5,5,5,5,5,5,5,5,7,8,3,8,5,3,1,1,1,1,1,1,2,2,3,4], A 2 6 55472 [10,3,1,2,2,2,3,7,3]], [A 0 2 36336 [4,5,5,5,5,6,6,6,6,10,4,9,6,3,1,1,1,1,1,1,2,2,3,3], A 2 6 55520 [10,3,2,1,1,1,2,2,5,6]], [A 0 2 36256 [5,5,5,5,6,6,6,6,6,9,4,10,5,3,1,1,1,1,1,1,2,3,4], A 2 5 18528 [15,3,2,1,1,1,1,2,3,4], A 2 6 55504 [10,3,2,1,1,1,2,4,7,2]], [A 0 2 36176 [5,5,5,6,6,6,7,7,11,5,10,5,3,1,1,1,1,1,1,2,2,3,2], A 2 5 18576 [15,4,1,1,1,1,1,1,2,3,3], A 2 6 55536 [10,4,2,1,1,1,2,5,7]], [A 0 2 36064 [5,5,5,6,6,7,7,7,11,4,11,5,3,2,1,1,1,1,2,3,3], A 2 5 18656 [16,4,2,1,1,1,2,3,3], A 2 6 55536 [10,4,2,1,1,1,1,3,9,1]]]

def a22c7 : List (List GAct) := [[A 0 2 36032 [4,5,5,6,7,7,8,7,10,4,11,6,2,2,1,1,1,1,1,2,3,2], A 2 5 18704 [16,4,2,1,1,1,2,3,3], A 2 6 55600 [10,4,2,1,1,1,1,2,5,6]], [A 0 2 35936 [4,5,5,6,7,8,8,7,9,5,11,5,3,2,1,1,1,1,2,3,2], A 2 5 18752 [16,4,2,1,1,1,1,2,3,2], A 2 6 55616 [10,4,2,2,1,1,1,2,8,2]], [A 0 2 35920 [4,5,5,6,7,8,9,7,9,4,11,6,2,2,1,1,1,1,1,2,3,1], A 2 5 18752 [16,4,2,1,1,1,1,1,2,3,1], A 2 6 55728 [10,4,2,2,1,1,1,1,2,7,2]], [A 0 2 35872 [4,5,5,6,7,8,9,7,9,5,11,6,2,2,1,1,1,1,1,2,3], A 2 5 18784 [16,4,2,1,1,1,1,1,1,2,3], A 2 6 55776 [10,4,2,2,1,1,1,1,1,3,7]], [A 2 5 18816 [16,5,2,1,1,1,1,1,1,2,2], A 2 6 55888 [10,4,2,2,1,1,1,1,1,1,4,5]], [A 2 5 18848 [16,5,2,2,1,1,1,1,2,2], A 2 6 56000 [10,4,2,2,1,1,1,1,1,1,1,5,3]], [A 2 6 56112 [10,4,2,2,1,1,1,1,1,1,1,3,5]], [A 2 6 56240 [10,4,2,2,1,1,1,1,1,1,1,1,3,4]], [A 2 6 56368 [10,4,2,2,1,1,1,1,1,1,1,1,1,4,2]], [A 2 6 56480 [9,4,3,2,1,1,1,1,1,1,1,1,1,2,4]], [A 2 6 56608 [9,4,3,1,1,1,1,1,1,1,1,1,1,1,1,3,2]], [A 0 2 35936 [1,1,1,1,1,2,2,3,4,5,6,8,8,8,7,5,13,8,4,2,2,1,1,1,1], A 2 6 56720 [9,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3]]]

def a22 : List (List GAct) := a22c0 ++ a22c1 ++ a22c2 ++ a22c3 ++ a22c4 ++ a22c5 ++ a22c6 ++ a22c7

def r14v2c0 : List Row := [R b0 19905 26705 37360 46610 14225 23305 55856 62480, R b1 22784 26705 35696 46610 14225 23305 55920 62480, R b2 19905 26705 39760 46610 14225 23305 56032 62480, R b3 22960 26705 35552 46610 14225 23305 56112 62480, R b4 19905 26705 39904 46610 14225 23305 56192 62480, R b5 23088 26705 35408 46610 14225 23305 56256 62480, R b6 19905 26705 39920 46610 14225 23305 56320 62480, R b7 23104 26705 35296 46610 14225 23305 56400 62480, R b8 19905 26705 39728 46610 14225 23305 56464 62480, R b9 23088 26705 35184 46610 14225 23305 56512 62480, R b10 19905 26705 39616 46610 14225 23305 56560 62480, R b11 23072 26705 35104 46610 14225 23305 56608 62480]

def r14v2c1 : List Row := [R b12 19905 26705 39504 46610 14225 23305 56672 62480, R b13 23088 26705 34130 46610 14240 23305 56736 62480, R b14 19905 26705 39440 46610 14288 23305 56832 62480, R b15 23136 26705 34130 46610 14288 23305 56912 62480, R b16 19905 26705 39392 46610 14336 23305 57008 62480, R b17 23184 26705 34130 46610 14368 23305 57056 62480, R b18 19905 26705 39344 46610 14416 23305 57152 62480, R b19 19905 26705 39264 46610 14416 23305 57184 62480, R b20 23280 26705 34130 46610 14464 23305 57280 62480, R b21 19905 26705 34130 46610 14480 23305 57312 62480, R b22 19905 26705 34130 46610 14528 23305 57376 62480, R b23 19905 26705 34130 46610 14544 23305 57424 62480]

def r14v2c2 : List Row := [R b24 19905 26705 34130 46610 14592 23305 57488 62480, R b25 19905 26705 34130 46610 14608 23305 57520 62480, R b26 19905 26705 34130 46610 14608 23305 57520 62480, R b27 19905 26705 34130 46610 14608 23305 57536 62480, R b28 19905 26705 34130 46610 14624 23305 57568 62480, R b29 19905 26705 34130 46610 14608 23305 57552 62480, R b30 19905 26705 34130 46610 14608 23305 57536 62480, R b31 19905 26705 34130 46610 14608 23305 57520 62480, R b32 19905 26705 34130 46610 14624 23305 57536 62480, R b33 19905 26705 34130 46610 14624 23305 57536 62480, R b34 19905 26705 34130 46610 14624 23305 57504 62480, R b35 19905 26705 34130 46610 14640 23305 57504 62480]

def r14v2c3 : List Row := [R b36 19905 26705 34130 46610 14656 23305 57504 62480, R b37 19905 26705 34130 46610 14656 23305 57456 62480, R b38 19905 26705 34130 46610 14656 23305 57424 62480, R b39 19905 26705 34130 46610 14672 23305 57408 62480, R b40 19905 26705 34130 46610 14704 23305 57408 62480, R b41 19905 26705 34130 46610 14704 23305 57344 62480, R b42 19905 26705 34130 46610 14720 23305 57312 62480, R b43 19905 26705 34130 46610 14736 23305 57264 62480, R b44 19905 26705 34130 46610 14768 23305 57248 62480, R b45 19905 26705 34130 46610 14768 23305 57168 62480, R b46 19905 26705 34130 46610 14800 23305 57136 62480, R b47 19905 26705 34130 46610 14880 23305 57152 62480]

def r14v2c4 : List Row := [R b48 19905 26705 34130 46610 14864 23305 57056 62480, R b49 19905 26705 38064 46610 14848 23305 56912 62480, R b50 19905 26705 35776 46610 14800 23305 58240 62480, R b51 22880 26705 35584 46610 14768 23305 55376 62480, R b52 19905 26705 35696 46610 14768 23305 58016 62480, R b53 22672 26705 35792 46610 14768 23305 55328 62480, R b54 19905 26705 35872 46610 14768 23305 57792 62480, R b55 22480 26705 36016 46610 14784 23305 55280 62480, R b56 19905 26705 36096 46610 14800 23305 57600 62480, R b57 22272 26705 36176 46610 14800 23305 55200 62480, R b58 19905 26705 36240 46610 14816 23305 57344 62480, R b59 22112 26705 36352 46610 14848 23305 55136 62480]

def r14v2c5 : List Row := [R b60 19905 26705 36432 46610 14848 23305 57120 62480, R b61 21680 26705 36496 46610 14864 23305 55056 62480, R b62 21648 26705 36576 46610 14225 23305 55024 62480, R b63 19905 26705 36640 46610 14225 23305 56640 62480, R b64 21664 26705 36736 46610 14768 23305 54960 62480, R b65 21648 26705 36784 46610 14752 23305 54912 62480, R b66 21632 26705 36848 46610 14784 23305 54864 62480, R b67 21616 26705 36896 46610 14784 23305 54816 62480, R b68 21568 26705 36896 46610 14816 23305 54800 62480, R b69 19905 26705 36864 46610 14816 23305 56128 62480, R b70 21424 26705 36848 46610 14848 18704 54672 62480, R b71 19905 26705 36816 46610 14864 23305 55920 62480]

def r14v2c6 : List Row := [R b72 19905 26705 36816 46610 14880 23305 55824 62480, R b73 19905 26705 36784 46610 14896 23305 55728 62480, R b74 20400 26705 36752 46610 14928 23305 55664 62480, R b75 19905 26705 36656 46610 14928 23305 55552 62480, R b76 20352 26705 36592 46610 14944 23305 55568 62480, R b77 19905 26705 36512 46610 14912 19248 55472 62480, R b78 19905 26705 36448 46610 14912 19344 55472 62480, R b79 19905 26705 36384 46610 14912 19440 55472 62480, R b80 19905 26705 36336 46610 14912 19520 55520 62480, R b81 19905 26705 36256 44736 14864 18528 55504 62480, R b82 19905 26705 36176 44800 14704 18576 55536 62480, R b83 19905 26705 36064 44880 14576 18656 55536 62480]

def r14v2c7 : List Row := [R b84 19905 26705 36032 44928 14496 18704 55600 62480, R b85 19905 26705 35936 44992 14368 18752 55616 62480, R b86 20288 26705 35920 45008 14352 18752 55728 62480, R b87 20320 26705 35872 45040 14304 18784 55776 62480, R b88 20400 26705 35872 45072 14225 18816 55888 62480, R b89 19905 26705 35856 45104 14225 18848 56000 62480, R b90 19905 26705 35840 45088 14225 23305 56112 62480, R b91 19905 26705 35856 46610 14225 23305 56240 62480, R b92 20640 26705 35888 46610 14225 23305 56368 62480, R b93 19905 26705 35888 46610 14225 23305 56480 62480, R b94 19905 26705 35936 46610 14225 23305 56608 62480, R b95 20816 26705 35936 46610 14225 23305 56720 62480]

def r14v2 : List Row := r14v2c0 ++ r14v2c1 ++ r14v2c2 ++ r14v2c3 ++ r14v2c4 ++ r14v2c5 ++ r14v2c6 ++ r14v2c7

theorem st22 : stepRows [bankOf r4v1, bankOf r7v1, bankOf r13v2] r14v1 a22 = r14v2 := by decide +kernel

def a23c0 : List (List GAct) := [[A 0 8 0 [17,23,7,3,2,2,2,2,2,1,2,2,3,5,8,11,4]], [A 0 8 0 [16,23,7,2,2,2,3,3,2,2,2,2,2,4,6,9,9]], [A 0 5 31456 [15,23,8,2,2,2,2,2,2,2,2,1,1,2,2,3,5,8,11,1], A 0 6 45200 [16,23,7,2,2,2,2,2,2,2,1,1,1,1,1,1,2,3,5,8,12]], [A 0 5 31424 [15,23,8,2,2,2,3,3,2,2,1,1,1,1,1,1,2,3,5,8,10], A 1 0 26592 [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 5 31424 [15,23,8,2,2,3,3,3,2,2,1,1,1,1,1,2,2,4,6,9,5], A 1 0 26512 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]], [A 0 5 31392 [14,23,9,2,3,3,3,3,3,2,1,1,1,1,1,1,2,3,5,8,7], A 1 0 26464 [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 5 31408 [14,23,9,3,3,4,4,3,2,2,1,1,1,1,1,2,3,5,8,6], A 0 6 44992 [17,22,7,3,3,4,4,3,2,2,1,1,1,1,2,3,6,10,4], A 1 0 26384 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1]], [A 0 5 31376 [14,23,9,3,4,4,4,3,2,1,1,1,1,1,1,1,2,3,5,8,5], A 0 6 44960 [17,21,8,3,4,4,4,3,2,1,1,1,1,1,1,1,2,4,7,10], A 1 0 26320 [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 0 5 31376 [14,23,9,3,4,5,4,4,2,1,1,1,1,1,1,2,3,5,9,3], A 0 6 44928 [17,21,8,3,4,5,4,3,2,1,1,1,1,1,1,1,2,4,7,9], A 1 0 26256 [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 5 31376 [13,23,10,4,5,5,5,3,2,1,1,1,1,1,2,3,5,9,2], A 0 6 44896 [17,21,8,4,5,5,4,3,2,1,1,1,1,1,1,2,4,8,7], A 1 0 26192 [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]], [A 0 5 31376 [13,23,10,4,6,6,4,3,2,1,1,1,1,1,2,3,6,9], A 0 6 44864 [16,22,8,4,6,5,4,3,2,1,1,1,1,1,1,3,5,10,2], A 1 0 26112 [9,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2]], [A 0 5 31376 [13,23,10,5,6,6,4,3,2,1,1,1,1,1,2,3,6,8], A 0 6 44832 [16,22,9,6,6,5,3,2,2,1,1,1,1,1,2,4,7,7], A 1 0 26064 [9,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3]]]

def a23c1 : List (List GAct) := [[A 0 5 31376 [12,23,11,5,7,6,5,2,2,1,1,1,1,1,2,3,6,7], A 0 6 44784 [16,22,9,7,6,5,3,2,2,1,1,1,1,2,3,6,9], A 1 0 25984 [10,3,1,1,1,1,1,1,1,1,1,1,2,2,2,3,1]], [A 0 5 31360 [12,23,11,6,8,6,4,2,2,1,1,1,1,1,2,4,7,4], A 0 6 44784 [16,22,9,8,6,5,3,2,2,1,1,1,1,2,3,6,8], A 1 0 25936 [11,3,1,1,1,1,1,1,1,1,1,2,2,2,3,1]], [A 0 5 31376 [12,23,11,6,9,6,4,2,2,1,1,1,1,2,3,6,6], A 0 6 44736 [16,21,10,8,6,5,4,2,2,1,1,1,2,3,6,8], A 1 0 25872 [11,4,1,1,1,1,1,1,1,1,2,2,2,3,1]], [A 0 5 31344 [11,22,12,7,9,6,4,3,1,1,1,1,1,1,1,2,4,7,2], A 0 6 44768 [15,20,11,6,6,5,4,3,2,2,1,1,1,1,1,2,4,8,3], A 1 0 25856 [12,3,1,1,1,1,1,1,1,1,1,2,2,2,3]], [A 0 5 31312 [11,22,12,7,9,7,4,2,2,1,1,1,1,1,1,2,4,7,1], A 0 6 44768 [15,20,11,7,6,5,4,3,2,2,1,1,1,1,2,3,6,6], A 1 0 25792 [12,4,2,1,1,1,1,1,1,2,2,3,2]], [A 0 5 31296 [10,21,14,8,9,7,4,2,2,1,1,1,1,1,2,3,6,3], A 0 6 44800 [14,20,12,7,6,6,4,3,2,2,1,1,1,1,2,4,8,2], A 1 0 25776 [13,4,2,1,1,1,1,1,2,2,2,3]], [A 0 5 31296 [10,21,14,8,9,7,4,3,2,1,1,1,1,2,3,5,4], A 0 6 44816 [14,19,13,8,6,6,4,3,2,2,1,1,1,1,2,4,9], A 1 0 25744 [13,4,2,1,1,1,1,1,1,2,2,3,1]], [A 0 5 31280 [9,20,15,9,10,7,4,3,2,1,1,1,1,2,3,6,2], A 0 6 44880 [13,19,13,8,6,6,5,3,2,2,1,1,1,1,2,3,7,3], A 1 0 25728 [14,4,2,1,1,1,1,1,2,2,3,1]], [A 0 5 31232 [9,20,15,10,9,7,4,3,2,1,1,1,1,1,2,3,5,2], A 0 6 44944 [12,19,13,9,6,6,5,3,2,2,1,1,1,1,1,1,2,5,6], A 1 0 25712 [14,5,2,1,1,1,1,1,2,2,3]], [A 0 5 31216 [8,16,18,11,10,7,5,3,2,1,1,1,1,2,3,5,2], A 0 6 45008 [11,19,13,9,6,6,5,4,3,2,1,1,1,1,1,2,4,7]], [A 0 5 31184 [8,15,18,11,10,8,5,3,2,1,1,1,1,1,2,3,5,1], A 0 6 45088 [10,19,13,9,6,6,5,4,3,2,2,1,1,1,1,1,2,4,6]], [A 0 5 31120 [7,13,19,12,10,8,5,4,2,2,1,1,1,1,1,2,3,4], A 0 6 45184 [9,18,14,10,6,6,5,4,3,2,2,1,1,1,1,1,1,1,3,6,1]]]

def a23c2 : List (List GAct) := [[A 0 5 31088 [6,11,19,12,10,9,6,4,3,2,1,1,1,1,1,2,3,4], A 0 6 45248 [8,17,14,9,6,6,6,5,3,3,2,1,1,1,1,1,1,1,2,4,4]], [A 0 5 31040 [5,10,19,13,11,9,6,4,3,2,1,1,1,1,1,1,2,3,3], A 0 6 45344 [7,15,15,9,6,6,5,5,4,3,2,2,2,1,1,1,1,1,1,2,4,3]], [A 0 5 30992 [5,9,19,13,11,9,7,4,3,2,2,1,1,1,1,1,2,4,1], A 0 6 45424 [6,12,15,11,7,5,5,5,4,4,3,2,2,1,1,1,1,1,1,1,2,5,1]], [A 0 5 30928 [4,7,17,16,12,9,7,5,3,2,2,1,1,1,1,1,1,2,4], A 0 6 45536 [5,10,16,11,8,5,5,5,5,3,3,2,2,1,1,1,1,1,1,1,1,1,2,5]], [A 0 5 30864 [3,5,10,17,13,9,8,7,5,3,2,2,1,1,1,1,1,1,1,2,3], A 0 6 45632 [4,7,16,12,8,5,5,5,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,2,4]], [A 0 5 30800 [2,5,8,17,14,10,8,7,5,4,2,2,2,1,1,1,1,1,2,3], A 0 0 25856 [3,6,14,13,9,5,4,4,5,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,2,3]], [A 0 5 30704 [2,3,5,13,15,14,8,7,6,4,3,2,2,2,1,1,1,1,1,1,2,2], A 0 0 25920 [2,4,8,15,11,7,4,4,4,4,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,3,1]], [A 0 6 45984 [2,2,4,7,14,10,7,4,3,4,4,4,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,3]], [A 0 6 46112 [1,1,1,2,3,6,13,10,7,4,3,3,3,4,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]]]

def a23 : List (List GAct) := a23c0 ++ a23c1 ++ a23c2

def r15v2c0 : List Row := [R b65 26512 26705 58048 59090 27800 31456 45200 48905, R b66 26592 26705 57904 59090 27800 31424 37520 48905, R b67 26512 26705 47705 59090 27800 31424 37520 45712, R b68 26464 26705 57488 59090 27800 31392 37520 48905, R b69 26384 26705 47705 59090 30608 31408 44992 48905, R b70 26320 26705 57120 58416 27800 31376 44960 48905, R b71 26256 26705 56944 59090 27800 31376 44928 48905, R b72 26192 26705 56816 59090 27800 31376 44896 48905, R b73 26112 26705 56672 59090 27800 31376 44864 48905, R b74 26064 26705 56592 59090 27800 31376 44832 48905, R b75 25984 26705 56448 59090 27800 31376 44784 48905, R b76 25936 26705 56384 59090 27800 31360 44784 48905]

def r15v2c1 : List Row := [R b77 25872 26705 56304 59090 27800 31376 44736 48905, R b78 25856 26705 56240 59090 27800 31344 44768 48905, R b79 25792 26705 56176 59090 27800 31312 44768 48905, R b80 25776 26705 56112 59090 27800 31296 44800 48905, R b81 25744 26705 56080 59090 27800 31296 44816 48905, R b82 25728 26705 56048 58336 27800 31280 44880 48905, R b83 25712 26705 56016 58320 27800 31232 44944 48905, R b84 25040 26705 56000 58288 27800 31216 45008 48905, R b85 24944 26705 55984 58256 27800 31184 45088 48905, R b86 24880 26705 55984 58192 27800 31120 45184 48905, R b87 24800 26705 55984 58176 27800 31088 45248 48905, R b88 24736 26705 55968 58112 27800 31040 45344 48905]

def r15v2c2 : List Row := [R b89 24656 26705 55968 58080 27800 30992 45424 48905, R b90 24624 26705 55968 58016 27800 30928 45536 48905, R b91 24544 26705 55968 57952 27800 30864 45632 48905, R b92 25856 26705 55968 57872 27800 30800 38944 48905, R b93 25920 26705 55984 57808 27800 30704 39008 48905, R b94 24480 26705 56016 57712 27800 31632 45984 48905, R b95 24496 26705 56016 57600 27800 31616 46112 48905]

def r15v2 : List Row := r15v2c0 ++ r15v2c1 ++ r15v2c2

theorem st23 : stepRows [bankOf r8v2, bankOf r13v2] r15v1 a23 = r15v2 := by decide +kernel

def a24c0 : List (List GAct) := [[A 2 2 49824 [10,11,48,10,5,3,2,1,1,1,1,1,1,1], A 3 6 58752 [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 49888 [9,12,47,11,5,3,2,1,1,1,1,1,1,1], A 3 6 58848 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,2]], [A 2 2 50000 [8,13,46,11,5,3,2,2,1,1,1,1,1,1], A 3 6 58992 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,2]], [A 2 2 50128 [7,12,22,28,10,5,3,2,1,1,1,1,1,1,1], A 3 6 59104 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50256 [6,10,13,36,12,5,3,2,2,1,1,1,1,1,1,1], A 3 6 59232 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50368 [5,9,8,41,12,6,3,2,2,1,1,1,1,1,1,1,1], A 3 6 59344 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50480 [4,7,10,20,26,10,5,3,2,1,1,1,1,1,1,1,1,1], A 3 6 59440 [3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50592 [3,5,8,9,36,12,6,4,2,2,1,1,1,1,1,1,1,1,1], A 3 6 59552 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50704 [4,5,7,7,38,12,6,4,2,2,1,1,1,1,1,1,1,1,1], A 3 6 59648 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50800 [4,4,6,7,14,27,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1], A 3 6 59728 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50896 [4,4,5,8,13,27,11,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 59808 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]], [A 2 2 50992 [4,3,4,5,5,11,28,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1], A 3 6 59888 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1]]]

def a24c1 : List (List GAct) := [[A 2 2 51072 [4,3,3,4,7,10,28,11,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1], A 3 6 59968 [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2]], [A 2 2 51120 [4,4,3,4,6,9,27,12,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60016 [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2]], [A 2 2 51184 [4,4,3,4,6,8,27,12,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60080 [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2]], [A 2 2 51248 [4,4,3,3,7,7,27,13,7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60128 [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2]], [A 2 2 51312 [4,4,3,3,7,6,27,13,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60192 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2]], [A 0 1 31344 [2,2,1,1,1,1,1,1,1,1,1,1,1,3,9,6,12,11,10,9,7,5,4,3,2], A 2 2 51392 [4,4,3,3,6,2,16,22,10,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60240 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2]], [A 0 1 31216 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,8,11,11,9,9,7,6,4,3,3,1], A 2 2 51488 [4,4,3,3,5,2,3,32,12,7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60288 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2,1]], [A 0 1 31104 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7,7,10,11,8,9,7,6,4,4,3,2,1], A 2 2 51584 [4,4,3,3,4,3,5,31,12,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1], A 3 6 60352 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,2,1]], [A 0 1 30880 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,7,7,8,8,6,7,7,6,5,4,3,3,2,2,2], A 2 4 20816 [4,5,5,7,36,12,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [4,3,3,2,2,2,2,3,4,3,3]], [A 0 1 30656 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,6,5,6,6,5,4,4,5,6,6,5,4,3,3,2,2,2,1,1,1], A 2 7 59520 [4,5,4,4,4,10,30,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [3,3,3,2,2,3,3,4,5,3]], [A 0 1 30400 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,1,3,4,4,3,3,3,2,2,2,2,3,3,4,4,4,4,3,3,2,2,2,2,2,1,1,1,1,1], A 2 4 21456 [4,4,4,4,5,4,36,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [9,8,8,6]], [A 0 7 60064 [1,1,1,1,1,1,1,1,1,1,1,2,2,3,6,8,5,4,3,2,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,1,1,1], A 3 8 0 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,4,1]]]

def a24c2 : List (List GAct) := [[A 0 1 30368 [1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,2,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4,4,3,3,3,2,2,2,2,2,1,1,1], A 0 3 51968 [7,8,8,2,3,2,3,2,2,2,2,1,1,1,1,1,1,1,1,1,2,3,4,6,7,8,7,7,2], A 2 8 0 [4,5,4,4,4,1,5,34,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 1 30416 [2,1,1,1,1,1,1,1,1,2,2,3,4,4,4,2,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,3,3,2,2,2,2,2,1], A 0 3 52016 [7,9,8,2,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,3,4,6,8,8,7,7,1], A 2 8 0 [4,5,4,4,4,1,4,35,11,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 30464 [2,2,2,2,2,2,3,4,5,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4,4,4,4,3,3,3,3,2,2,1], A 0 3 52080 [8,10,7,5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,3,5,7,8,8,8,5], A 2 8 0 [4,5,4,4,4,2,8,30,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 1 30512 [3,2,2,2,2,3,4,6,3,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,4,4,3,3,3,1], A 2 7 58912 [4,5,5,5,2,2,8,30,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [7,7,7,9,1]], [A 0 1 30560 [3,3,3,3,4,6,5,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,5,4,4,3,3], A 2 7 58976 [4,5,5,5,2,3,23,17,9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [7,7,7,9,1]], [A 0 1 30608 [4,3,4,4,6,6,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5,5,5,5,4,4,4,2], A 2 7 59056 [4,5,5,6,3,9,29,9,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [6,6,6,8,5]], [A 0 1 30672 [4,4,5,6,8,5,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,5,6,6,5,5,4,4,1], A 2 7 59184 [5,6,6,4,4,35,10,6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [5,5,6,7,8]], [A 0 1 30720 [5,5,6,8,6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,5,6,6,6,5,5,3], A 2 7 59264 [5,6,6,4,5,34,9,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [5,5,5,6,8,2]], [A 0 1 30784 [5,5,6,9,8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,6,6,6,6,5,5,1], A 2 7 59392 [5,6,7,5,13,23,10,6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [4,4,5,5,7,6]], [A 0 1 30880 [4,5,5,8,9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,5,6,6,6,5,5,4], A 2 7 59600 [5,7,8,6,32,9,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [2,3,3,3,3,4,6,7]], [A 0 1 30976 [4,4,5,7,11,5,1,1,1,2,1,1,2,1,1,1,1,2,2,3,4,5,6,6,6,5,5,3], A 2 4 21152 [6,7,8,8,28,9,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 3 8 0 [4,4,4,4,5,6,4]], [A 2 0 30640 [5,6,7,5,8,29,9,6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a24c3 : List (List GAct) := [[A 2 0 30656 [5,7,7,6,35,9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30656 [5,7,8,7,33,9,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30608 [5,7,8,7,33,9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30560 [6,7,8,8,32,8,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30528 [6,7,8,8,32,8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30464 [6,7,8,8,32,8,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30416 [6,8,7,8,32,8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30368 [6,8,7,8,32,8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30304 [6,8,7,8,32,8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30240 [6,8,7,9,31,8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30176 [6,8,7,9,31,8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 30112 [6,8,7,9,32,7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2]]]

def a24c4 : List (List GAct) := [[A 2 0 30048 [6,8,7,9,32,7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2]], [A 2 0 29984 [6,8,7,9,32,7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 29920 [6,8,7,9,32,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 2 0 29840 [6,8,7,9,32,7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2]], [A 2 0 29792 [6,8,7,9,31,7,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 2 0 29760 [6,8,7,10,31,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 2 0 29680 [6,8,7,10,31,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 51104 [12,14,31,3,1,1,1,1,2,2,2,2,2,1,2,1,1,2,2,2,2,3,4,2]], [A 2 0 29632 [6,8,7,10,31,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 51024 [13,15,30,3,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,4,3]], [A 2 0 29584 [6,8,7,10,31,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 50960 [13,16,30,2,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,5,2]], [A 2 0 29504 [6,8,7,10,31,7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 50896 [13,16,31,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,5,2], A 3 6 58048 [1,1,2,3,5,8,11]], [A 2 0 29440 [6,8,7,10,31,6,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 50816 [14,18,29,1,1,1,2,2,2,2,2,2,2,2,2,2,3,4,5], A 3 6 57936 [1,1,2,3,5,8,11]], [A 2 0 29376 [6,9,7,12,33,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 50736 [14,18,29,1,1,1,2,2,2,2,2,2,2,2,2,2,3,4,5], A 3 6 57824 [1,1,2,3,5,9,10]]]

def a24c5 : List (List GAct) := [[A 2 0 29312 [6,9,7,13,32,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2], A 2 2 50672 [14,19,28,1,1,1,2,2,2,2,2,2,2,2,2,3,3,5,3], A 3 6 57696 [1,2,3,5,8,12]], [A 2 0 29232 [6,9,7,13,33,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 50640 [14,19,28,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,5,3], A 3 6 57568 [1,2,3,5,9,11]], [A 0 3 54128 [22,18,7,1,1,1,1,2,2,2,2,2,3,6,10,16], A 2 0 29168 [6,9,8,14,31,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 2 50592 [14,19,28,2,1,1,1,2,2,2,2,2,2,2,2,2,3,4,5], A 3 5 22416 [1,1,1,1,1,2,2,2,3,4,6,7], A 3 6 57440 [1,2,3,6,10,9]], [A 0 3 54128 [21,18,8,1,1,1,1,2,2,2,2,2,2,4,6,12,11], A 1 0 29152 [16,7,5,4,1], A 2 2 50592 [14,19,28,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4], A 3 5 22480 [1,1,1,1,1,2,2,3,3,5,8,3], A 3 6 57360 [1,2,3,6,10,9]], [A 0 3 54096 [21,18,8,1,1,1,2,2,2,3,2,2,3,5,9,14,2], A 1 0 29152 [16,7,5,4,1], A 2 2 50560 [14,20,27,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4], A 3 5 22496 [1,1,1,1,1,2,2,2,3,4,6,7], A 3 6 57328 [1,1,2,3,6,11,7]], [A 0 3 54096 [20,18,8,2,1,1,2,2,3,3,2,2,3,5,9,14,1], A 1 0 29168 [1,15,6,5,4,2], A 2 2 50528 [14,20,27,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,2], A 3 5 22544 [1,1,1,1,1,1,2,2,3,4,6,8], A 3 6 57344 [1,1,1,2,3,6,11,6]], [A 0 3 54080 [19,18,9,2,1,1,2,2,3,3,2,2,2,4,6,11,9], A 1 0 29216 [1,1,14,6,4,3,3,1], A 2 2 50464 [14,21,27,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,2], A 3 5 22560 [2,1,1,1,1,1,2,2,3,4,6,7], A 3 6 57360 [1,1,1,1,2,4,7,13,1]], [A 0 3 54080 [19,17,10,2,1,1,2,3,3,3,2,2,2,3,4,8,14], A 1 0 29232 [1,1,1,13,5,4,3,3,2], A 2 2 50368 [15,23,25,4,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,3], A 3 5 22608 [2,1,1,1,1,1,2,2,3,4,7,6], A 3 6 57376 [1,1,1,1,1,2,3,6,11,4]], [A 0 3 54048 [18,16,11,2,1,1,1,2,3,3,3,2,2,1,1,2,3,5,10,9], A 1 0 29264 [2,1,1,12,5,3,3,3,3], A 2 2 50304 [15,24,25,4,2,1,1,1,1,1,1,1,1,1,2,2,2,3,5,3], A 3 5 22624 [3,1,1,1,1,1,2,2,3,5,8,3], A 3 6 57376 [2,1,1,1,1,2,4,7,12]], [A 0 3 54064 [17,16,11,3,1,1,1,2,3,3,3,2,2,1,1,1,2,3,5,10,8], A 1 0 29280 [2,1,1,1,11,4,3,3,2,2,2,1], A 2 2 50240 [15,25,25,4,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,5,2], A 3 5 22656 [3,2,1,1,1,1,1,2,2,4,6,7], A 3 6 57392 [2,1,1,1,1,1,2,3,6,12,1]], [A 0 3 54048 [16,15,11,5,1,1,1,2,3,3,3,2,2,1,1,1,1,1,1,2,3,7,12,1], A 1 0 29328 [2,1,1,1,1,10,4,2,2,2,2,2,2,1], A 2 2 50192 [15,26,25,4,1,1,1,1,1,1,1,1,1,1,1,2,2,2,4,5], A 3 5 22688 [4,2,1,1,1,1,2,2,4,6,7], A 3 6 57424 [2,1,1,1,1,1,1,2,3,6,12]], [A 0 3 54064 [15,15,12,5,2,2,3,3,3,3,2,2,1,1,1,1,2,3,6,11,3], A 1 0 29360 [2,2,1,1,1,9,3,2,2,1,1,1,1,1,1,1,1,1,1], A 2 2 50112 [16,50,5,2,1,1,1,1,1,1,1,1,2,2,3,5,3], A 3 5 22720 [4,2,1,1,1,1,1,2,3,4,7,4], A 3 6 57440 [3,1,1,1,1,1,1,1,2,4,9,6]]]

def a24c6 : List (List GAct) := [[A 0 3 54080 [15,14,12,6,2,2,4,3,3,3,2,2,1,1,1,1,2,3,6,11,2], A 1 0 29408 [3,2,1,1,1,7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 50032 [16,51,5,2,1,1,1,1,1,1,1,2,2,3,5,3], A 3 5 22752 [4,2,2,1,1,1,1,2,3,5,8,1], A 3 6 57456 [3,2,1,1,1,1,1,2,3,7,9]], [A 0 3 54096 [14,13,12,7,3,3,3,3,3,3,2,2,1,1,1,1,1,2,3,6,12], A 1 0 29392 [3,2,2,1,8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49952 [17,51,5,2,1,1,1,1,1,1,2,2,3,5,3], A 3 5 22800 [5,3,1,1,1,1,1,2,4,7,5], A 3 6 57440 [4,2,1,1,1,1,1,2,4,9,5]], [A 0 3 54080 [13,12,12,8,4,3,3,3,3,3,3,2,1,1,1,1,1,2,3,6,11], A 1 0 29360 [4,3,9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49888 [17,51,5,2,1,1,1,1,1,1,2,2,3,5,3], A 3 5 22800 [5,3,2,1,1,1,2,3,5,8], A 3 6 57424 [4,2,1,1,1,1,1,1,2,4,10,3]], [A 0 3 54112 [12,12,11,8,5,3,3,3,3,3,3,2,2,1,1,1,1,1,2,4,8,7], A 1 0 29264 [6,10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49808 [17,52,5,2,1,1,1,1,1,1,1,2,3,5,3], A 3 5 22848 [6,3,2,1,1,1,2,3,6,6], A 3 6 57360 [5,2,1,1,1,1,1,1,2,5,11]], [A 0 3 54080 [11,11,11,8,5,5,3,3,3,3,3,3,2,1,1,1,1,1,2,4,8,6], A 1 0 29216 [7,9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49760 [17,52,6,2,1,1,1,1,1,1,2,2,4,5], A 3 5 22848 [7,3,2,1,1,2,3,6,6], A 3 6 57344 [5,3,1,1,1,1,1,2,5,11]], [A 0 3 54112 [10,10,10,9,6,4,3,3,3,3,3,3,3,2,1,1,1,1,2,4,8,6], A 1 0 29136 [8,9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49712 [17,53,5,2,1,1,1,1,1,1,2,2,4,5], A 3 5 22848 [7,3,1,1,1,1,1,2,3,6,5], A 3 6 57312 [5,3,2,1,1,1,2,4,11,1]], [A 0 3 54064 [10,9,9,9,6,4,3,3,3,3,3,3,3,2,2,1,1,1,1,1,1,2,4,9,3], A 1 0 29072 [16,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49680 [16,54,5,2,2,1,1,1,1,1,1,2,3,5,1], A 3 5 22848 [7,3,2,1,1,1,1,2,4,7,2], A 3 6 57296 [6,3,1,1,1,1,2,4,11,1]], [A 0 3 54096 [8,9,8,9,7,4,2,3,2,3,3,3,3,3,3,2,2,1,1,1,1,2,4,9,3], A 1 0 29008 [16,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 49616 [16,54,6,3,1,1,1,1,1,1,2,3,5,1], A 3 5 22864 [8,3,1,1,1,1,1,1,2,4,7,1], A 3 6 57264 [6,3,2,1,1,2,4,11,1]], [A 0 3 54080 [8,8,7,7,7,5,3,2,2,2,2,2,3,3,3,3,3,2,2,1,1,1,1,1,2,4,9,2], A 1 0 28960 [17,3,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 49568 [16,55,6,2,2,1,1,1,1,2,3,5,1], A 3 5 22832 [8,3,2,1,1,1,1,1,2,4,7], A 3 6 57296 [6,3,2,1,1,1,2,4,11]], [A 0 3 54096 [6,6,6,6,6,6,4,3,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,2,2,2,1,1,1,1,1,1,2,5,6,3], A 1 0 28896 [17,3,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 49488 [17,55,6,3,2,1,1,1,2,4,4], A 3 5 22848 [8,4,1,1,1,1,1,1,2,4,6,1], A 3 6 57312 [6,3,2,1,1,1,1,2,5,9]], [A 0 3 54000 [6,6,6,6,6,6,4,3,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,2,2,1,1,1,1,1,1,2,5,6,2], A 1 0 28848 [18,3,1,1,1,1,1,1,1,1,1,1,2], A 2 2 49472 [17,55,6,3,2,1,1,1,2,3,5], A 3 5 22800 [8,4,2,1,1,1,1,2,3,5,3], A 3 6 57360 [6,3,2,1,1,1,1,1,2,6,7]], [A 0 3 53952 [5,6,6,5,5,6,5,3,2,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,2,2,2,1,1,1,1,1,2,5,5,2], A 1 0 28800 [18,3,1,1,1,1,1,1,1,1,1,1,2], A 2 2 49408 [18,54,6,3,2,1,1,1,1,2,4,3], A 3 5 22768 [9,4,2,1,1,1,2,3,4,4], A 3 6 57392 [6,4,2,1,1,1,1,1,3,10,1]]]

def a24c7 : List (List GAct) := [[A 0 3 53856 [5,5,5,5,5,6,6,4,2,2,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3,2,2,2,1,1,1,1,1,1,2,5,5,1], A 1 0 28752 [19,3,1,1,1,1,1,1,1,1,1,2], A 2 2 49408 [18,54,7,3,1,1,1,1,1,1,2,4,2], A 3 5 22720 [9,4,2,1,1,1,2,3,4,4], A 3 6 57472 [6,3,2,1,1,1,1,1,1,1,3,10]], [A 0 3 53824 [5,5,5,5,5,6,5,4,3,2,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,2,2,2,1,1,1,1,2,4,5,2], A 1 0 28688 [19,4,1,1,1,1,1,1,1,1,2], A 2 2 49392 [18,55,7,3,2,1,1,1,2,3,3], A 3 5 22672 [9,4,2,1,1,1,1,1,2,4,5], A 3 6 57536 [5,3,2,2,1,1,1,1,1,1,1,4,8]], [A 0 3 53728 [5,5,5,5,5,6,5,4,3,2,1,1,1,1,1,1,1,2,2,2,3,3,4,3,3,2,2,2,1,1,1,1,1,3,5,3], A 1 0 28672 [20,3,1,1,1,1,1,1,1,1,2], A 2 2 49408 [17,55,7,3,2,1,1,1,1,1,2,4,1], A 3 5 22592 [9,4,2,2,1,1,1,1,3,3,4], A 3 6 57616 [5,3,2,2,1,1,1,1,1,1,1,2,7,3]], [A 0 3 53680 [4,4,5,5,4,5,6,5,3,2,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,3,2,2,2,1,1,1,2,6,3], A 1 0 28624 [20,4,1,1,1,1,1,1,1,2], A 2 2 49424 [17,55,8,3,2,1,1,1,1,1,2,4], A 3 5 22528 [9,4,2,2,1,1,1,1,2,4,4], A 3 6 57696 [5,3,2,1,1,1,1,1,1,1,1,1,1,3,8]], [A 0 3 53552 [4,4,5,5,4,5,6,5,3,2,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,3,2,2,2,1,1,1,1,2,5,3], A 1 6 57616 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,6,3,2,2], A 2 0 28688 [12,20,44,6,3,1,1,1,1,1,1,1,2,2], A 2 2 49440 [17,55,8,3,2,1,1,1,1,1,2,3,1], A 3 5 22416 [8,4,2,2,1,1,1,1,1,1,1,3,2,3], A 3 6 57808 [5,3,2,1,1,1,1,1,1,1,1,1,1,1,4,6]], [A 0 3 53488 [4,4,4,4,4,4,4,6,4,3,2,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,3,3,2,2,1,1,1,1,3,5,1], A 1 6 57824 [1,1,1,1,1,1,1,1,2,2,2,2,3,4,3,2,1,1,1,2], A 2 0 28768 [13,22,41,7,2,1,1,1,1,1,1,1,2,2], A 2 2 49440 [17,55,8,4,2,1,1,1,1,2,3,1], A 3 6 57936 [4,3,2,2,1,1,1,1,1,1,1,1,1,1,2,4,4]], [A 0 3 53376 [4,4,4,4,4,4,4,6,4,3,2,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,3,3,2,2,2,1,1,1,3,5], A 1 6 57856 [2,2,2,2,3,3,4,5,2,2,1,1,1,1,1,1], A 2 0 28784 [13,21,42,7,3,1,1,1,1,1,1,1,2,1], A 2 2 49488 [16,56,8,4,2,1,1,1,1,1,2,3], A 3 6 58032 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,3,6]], [A 0 3 53360 [3,4,4,4,4,4,4,5,5,3,3,2,1,1,1,1,1,1,1,2,2,3,4,4,4,4,3,3,2,2,2,2,4,3], A 2 2 49504 [13,18,41,9,4,2,1,1,1,1,2,3], A 3 6 58128 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4]], [A 0 1 31632 [3,5,7,9,14,14,13,10,6,4,2,2,1,1,1,1,1,2], A 2 2 49536 [13,18,41,9,4,2,1,1,1,1,1,2,2], A 3 6 58256 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4]], [A 2 2 49584 [12,15,45,9,4,2,2,1,1,1,2,2], A 3 6 58368 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4]], [A 2 2 49680 [11,13,47,9,4,3,2,1,1,1,1,1,2], A 3 6 58496 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,2]], [A 2 2 49728 [11,12,47,10,5,2,2,1,1,1,1,1,1,1], A 3 6 58624 [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,3]]]

def a24 : List (List GAct) := a24c0 ++ a24c1 ++ a24c2 ++ a24c3 ++ a24c4 ++ a24c5 ++ a24c6 ++ a24c7

def r16v2c0 : List Row := [R b0 26496 32385 49824 57344 19905 26705 58752 62480, R b1 26480 32385 49888 57296 19905 26705 58848 62480, R b2 26528 32385 50000 57312 19905 26705 58992 62480, R b3 26592 32385 50128 57344 19905 26705 59104 62480, R b4 26656 32385 50256 57328 19905 26705 59232 62480, R b5 26720 32385 50368 57376 19905 26705 59344 62480, R b6 26832 32385 50480 59090 19905 24944 59440 62480, R b7 26944 32385 50592 59090 19905 26705 59552 62480, R b8 27072 32385 50704 59090 19905 26705 59648 62480, R b9 27152 32385 50800 59090 19905 26705 59728 62480, R b10 27248 32385 50896 59090 19905 26705 59808 62480, R b11 27344 32385 50992 59090 19905 26705 59888 62480]

def r16v2c1 : List Row := [R b12 27472 32385 51072 59090 19905 26705 59968 62480, R b13 27552 32385 51120 59090 19905 26705 60016 62480, R b14 27648 32385 51184 59090 19905 26705 60080 62480, R b15 27744 32385 51248 59090 19905 26705 60128 62480, R b16 27840 32385 51312 59090 19905 26705 60192 62480, R b17 27920 31344 51392 59090 19905 26705 60240 62480, R b18 28016 31216 51488 59090 19905 26705 60288 62480, R b19 28096 31104 51584 59090 19905 26705 60352 62480, R b35 30640 32385 50720 59090 19905 26705 59040 62480, R b36 30656 32385 50672 59090 19905 26705 59040 62480, R b37 30656 32385 50624 59090 19905 26705 59040 62480, R b38 30608 32385 50560 59090 19905 26705 58928 62480]

def r16v2c2 : List Row := [R b39 30560 32385 50496 59090 19905 26705 58832 62480, R b40 30528 32385 50448 59090 19905 26705 58736 62480, R b41 30464 32385 50384 59090 19905 26705 58624 62480, R b42 30416 32385 50320 59090 19905 26705 58512 62480, R b43 30368 32385 50256 59090 19905 26705 58384 62480, R b44 30304 31840 50192 59090 19905 26705 58272 62480, R b45 30240 31840 50128 59090 19905 26705 58144 62480, R b46 30176 31808 50064 59090 19905 26705 58016 62480, R b47 30112 31728 49984 59090 19905 26705 57888 62480, R b48 30048 31728 49920 59090 19905 26705 57760 62480, R b49 29984 31792 49856 59090 19905 22416 57632 61744, R b50 29920 31824 49792 59090 19905 22448 57488 62480]

def r16v2c3 : List Row := [R b51 29840 31840 49760 59090 19905 22496 57376 61600, R b52 29792 31840 49712 59090 19905 22512 57264 61536, R b53 29760 31840 49664 59090 19905 22528 57168 61472, R b54 29680 31856 51104 59090 19905 22576 57072 61408, R b55 29632 31840 51024 59090 19905 22592 56976 61328, R b56 29584 31840 50960 59090 19905 22624 56896 61264, R b57 29504 31840 50896 59090 19905 22656 58048 61216, R b58 29440 31824 50816 59090 19905 22688 57936 61152, R b59 29376 31808 50736 59090 19905 22720 57824 61088, R b60 29312 31792 50672 59090 19905 22736 57696 61024, R b61 29232 31792 50640 59090 19905 22784 57568 60976, R b62 29168 31776 50592 54128 19905 22416 57440 60912]

def r16v2c4 : List Row := [R b63 29152 31760 50592 54128 19905 22480 57360 60864, R b64 29152 31728 50560 54096 19905 22496 57328 60800, R b65 29168 31712 50528 54096 19905 22544 57344 60752, R b66 29216 31696 50464 54080 19905 22560 57360 60704, R b67 29232 31664 50368 54080 19905 22608 57376 60656, R b68 29264 31632 50304 54048 19905 22624 57376 60592, R b69 29280 31616 50240 54064 19905 22656 57392 60560, R b70 29328 31584 50192 54048 19905 22688 57424 60512, R b71 29360 31568 50112 54064 19905 22720 57440 60464, R b72 29408 31552 50032 54080 19905 22752 57456 60416, R b73 29392 31552 49952 54096 19905 22800 57440 60384, R b74 29360 31536 49888 54080 19905 22800 57424 60336]

def r16v2c5 : List Row := [R b75 29264 31536 49808 54112 19905 22848 57360 60320, R b76 29216 31552 49760 54080 19905 22848 57344 60368, R b77 29136 31584 49712 54112 19905 22848 57312 60432, R b78 29072 31584 49680 54064 19905 22848 57296 60464, R b79 29008 31616 49616 54096 19905 22864 57264 60528, R b80 28960 31616 49568 54080 19905 22832 57296 60560, R b81 28896 31744 49488 54096 19905 22848 57312 60592, R b82 28848 31904 49472 54000 19905 22800 57360 60624, R b83 28800 32032 49408 53952 19905 22768 57392 60672, R b84 28752 32112 49408 53856 19905 22720 57472 60688, R b85 28688 32240 49392 53824 19905 22672 57536 60720, R b86 28672 32272 49408 53728 19905 22592 57616 60736]

def r16v2c6 : List Row := [R b87 28624 32304 49424 53680 19905 22528 57696 60768, R b88 28688 32352 49440 53552 19905 22416 57808 60752, R b89 28768 32385 49440 53488 19905 25360 57936 62480, R b90 28784 32385 49488 53376 19905 25424 58032 62480, R b91 23305 32385 49504 53360 19905 25440 58128 62480, R b92 23305 31632 49536 57664 19905 25408 58256 60720, R b93 26512 32385 49584 57600 19905 25376 58368 62480, R b94 26512 32385 49680 57504 19905 25344 58496 62480, R b95 26496 32385 49728 57440 19905 26705 58624 62480]

def r16v2 : List Row := r16v2c0 ++ r16v2c1 ++ r16v2c2 ++ r16v2c3 ++ r16v2c4 ++ r16v2c5 ++ r16v2c6

theorem st24 : stepRows [bankOf r10v2, bankOf r13v2, bankOf r14v2, bankOf r15v2] r16v1 a24 = r16v2 := by decide +kernel

def a25c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a25c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a25c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a25c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [A 0 4 37136 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,2,2,1,1,1,1,2,1,2,3,16,9,10,6,4,3,2,1,1,1,1,1,1]], [A 0 4 37088 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,3,2,1,1,1,2,1,2,3,5,11,9,10,6,4,3,2,1,1,1,1,1,1]], [A 0 4 37008 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,4,1,1,1,1,2,1,2,3,5,12,9,9,6,4,3,2,1,1,1,1,1,1]]]

def a25c4 : List (List GAct) := [[A 0 4 37024 [1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,3,4,1,1,1,2,1,2,3,5,12,9,9,6,4,3,2,1,1,1,1,1,1,1]], [A 0 4 37104 [1,1,1,1,1,1,1,1,1,1,2,2,3,3,4,4,2,2,2,3,5,14,8,9,6,4,3,2,1,1,1,1,1,1,1,1]], [A 0 4 37184 [1,1,1,1,1,1,1,1,2,2,3,3,4,3,4,3,3,5,15,8,9,6,4,3,2,2,1,1,1,1,1,1,1]], [A 0 4 37248 [1,1,1,1,1,1,1,1,2,2,3,4,5,3,3,4,5,9,13,9,6,5,3,2,2,1,1,1,1,1,1,1,1]], [A 0 4 37296 [1,1,1,1,1,1,1,2,2,3,4,5,3,3,3,5,8,10,6,9,6,4,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 4 37328 [1,1,1,1,1,1,2,2,3,4,5,3,3,3,5,9,9,7,8,6,4,3,3,2,1,1,1,1,1,1,1,1,1]], [A 0 4 37344 [1,1,1,1,1,2,2,3,4,6,3,4,3,6,10,13,8,5,4,3,3,2,2,1,1,1,1,1,1,1,1]], [A 0 4 37376 [1,1,1,1,2,2,3,4,6,3,3,3,4,8,9,10,7,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 4 37408 [1,1,1,1,2,2,3,4,6,3,3,3,4,8,8,11,7,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 4 37424 [1,1,1,2,2,3,4,6,4,3,3,4,8,8,10,2,6,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1]], [A 0 4 37440 [1,1,1,2,2,3,4,6,4,3,3,5,10,4,11,2,5,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 37456 [1,1,2,2,3,4,6,5,4,4,7,8,13,1,6,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]]]

def a25c5 : List (List GAct) := [[A 0 4 37472 [1,1,2,2,3,5,6,4,4,4,7,8,13,1,6,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]], [A 0 4 37472 [1,2,2,3,5,6,5,4,4,8,6,11,4,6,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 37488 [2,2,3,4,6,6,4,4,7,7,2,10,3,1,6,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]], [A 0 2 43440 [2,2,3,4,7,11,7,9,2,10,3,1,6,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]]

def a25 : List (List GAct) := a25c0 ++ a25c1 ++ a25c2 ++ a25c3 ++ a25c4 ++ a25c5

def r2v2c0 : List Row := [R b0 7000 12825 40785 52435 33785 39610 17390 29040, R b1 6990 12825 40775 52445 33785 39620 17370 29040, R b2 6990 12825 40775 52445 33785 39620 17370 29040, R b3 6980 12825 40765 52455 33785 39630 17350 29040, R b4 6975 12825 40760 52460 33785 39635 17340 29040, R b5 6960 12825 40745 52475 33785 39650 17310 29040, R b6 6945 12825 40730 52490 33785 39665 17280 29040, R b7 6930 12825 40715 52505 33785 39680 17250 29040, R b8 6915 12825 40700 52520 33785 39695 17220 29040, R b9 6890 12825 40675 52545 33785 39720 17170 29040, R b10 6865 12825 40650 52570 33785 39745 17120 29040, R b11 6840 12825 40625 52595 33785 39770 17070 29040]

def r2v2c1 : List Row := [R b12 6820 12825 40605 52615 33785 39790 17030 29040, R b13 6785 12825 40570 52650 33785 39825 16960 29040, R b14 6755 12825 40540 52680 33824 39855 16900 29040, R b15 6725 12825 40510 52710 33840 39885 16840 29040, R b16 6695 12825 40480 52740 33785 39915 16780 29040, R b17 6655 12825 40440 52780 33888 39955 16700 29040, R b18 6620 12825 40405 52815 33785 39990 16630 29040, R b19 6580 12825 40365 52855 33785 40030 16550 29040, R b20 6545 12825 40330 52890 33785 40065 16480 29040, R b21 6500 12825 40285 52935 33785 40110 16390 29040, R b22 6460 12825 40245 52975 33785 40150 16310 29040, R b23 6415 12825 40200 53020 33785 40195 16220 29040]

def r2v2c2 : List Row := [R b24 6375 12825 40160 53060 33785 40235 16140 29040, R b25 6325 12825 40110 53110 33785 40285 16040 29040, R b26 6275 12825 40060 53160 33785 40335 15940 29040, R b27 6225 12825 40010 53210 33785 40385 15840 29040, R b28 6180 12825 39965 53255 33785 40430 15750 29040, R b29 6125 12825 39910 53310 33785 40485 15640 29040, R b30 6070 12825 39855 53365 33785 40540 15530 29040, R b31 6015 12825 39800 53420 33785 40595 15420 29040, R b32 5965 12825 39750 53470 33785 40645 15320 29040, R b33 5910 12825 39695 53525 33785 40700 15210 29040, R b34 5850 12825 39635 53585 33785 40760 15090 29040, R b35 5790 12825 39575 53645 33785 40820 14970 29040]

def r2v2c3 : List Row := [R b36 5735 12825 39520 53700 33785 40875 14860 29040, R b37 5670 12825 39455 53765 33785 40940 14730 29040, R b38 5605 12825 39390 53830 33785 41005 14600 29040, R b39 5545 12825 39330 53890 33785 41065 14480 29040, R b40 5485 12825 39270 53950 33785 41125 14360 29040, R b41 5415 12825 39200 54020 33785 41195 14220 29040, R b42 5350 12825 39135 54085 33785 41260 14090 29040, R b43 5280 12825 39065 54155 33785 41330 13950 29040, R b44 5215 12825 39000 54220 33785 41395 13820 29040, R b45 5140 12825 38925 54295 37136 41470 13670 29040, R b46 5070 12825 38855 54365 37088 41540 13530 29040, R b47 5000 12825 38785 54435 37008 41610 13390 29040]

def r2v2c4 : List Row := [R b48 5000 12825 39296 54435 37024 41610 13390 29040, R b49 5065 12825 38850 54370 37104 41545 13520 29040, R b50 5140 12825 38925 54295 37184 41470 13670 29040, R b51 5210 12825 38995 54225 37248 41400 13810 29040, R b52 5280 12825 39065 54155 37296 41330 13950 29040, R b53 5345 12825 39130 54090 37328 41265 14080 29040, R b54 5410 12825 39195 54025 37344 41200 14210 29040, R b55 5480 12825 39265 53955 37376 41130 14350 29040, R b56 5545 12825 39330 53890 37408 41065 14480 29040, R b57 5605 12825 39390 53830 37424 41005 14600 29040, R b58 5665 12825 39450 53770 37440 40945 14720 29040, R b59 5730 12825 39515 53705 37456 40880 14850 29040]

def r2v2c5 : List Row := [R b60 5790 12825 39575 53645 37472 40820 14970 29040, R b61 5845 12825 39630 53590 37472 40765 15080 29040, R b62 5905 12825 39690 53530 37488 40705 15200 29040, R b63 5960 12825 43440 53475 34736 40650 15310 29040, R b64 6020 12825 39805 53415 34720 40590 15430 29040, R b65 6070 12825 39855 53365 34672 40540 15530 29040, R b66 6125 12825 39910 53310 34624 40485 15640 29040, R b67 6175 12825 39960 53260 34560 40435 15740 29040, R b68 6230 12825 40015 53205 34512 40380 15850 29040, R b69 6275 12825 40060 53160 34464 40335 15940 29040, R b70 6320 12825 40105 53115 34384 40290 16030 29040, R b71 6370 12825 40155 53065 34336 40240 16130 29040]

def r2v2c6 : List Row := [R b72 6415 12825 40200 53020 34288 40195 16220 29040, R b73 6455 12825 40240 52980 34224 40155 16300 29040, R b74 6500 12825 40285 52935 34192 40110 16390 29040, R b75 6540 12825 40656 52895 33785 40070 16470 29040, R b76 6585 12825 40370 52850 34080 40025 16560 29040, R b77 6620 12825 40405 52815 34032 39990 16630 29040, R b78 6655 12825 40440 52780 34000 39955 16700 29040, R b79 6690 12825 40475 52745 33952 39920 16770 29040, R b80 6725 12825 40510 52710 33920 39885 16840 29040, R b81 6755 12825 40540 52680 33888 39855 16900 29040, R b82 6785 12825 40570 52650 33856 39825 16960 29040, R b83 6815 12825 40600 52620 33824 39795 17020 29040]

def r2v2c7 : List Row := [R b84 6845 12825 40630 52590 33808 39765 17080 29040, R b85 6865 12825 40650 52570 33785 39745 17120 29040, R b86 6890 12825 40675 52545 33785 39720 17170 29040, R b87 6910 12825 40695 52525 33785 39700 17210 29040, R b88 6930 12825 40715 52505 33785 39680 17250 29040, R b89 6945 12825 40730 52490 33785 39665 17280 29040, R b90 6960 12825 40745 52475 33785 39650 17310 29040, R b91 6970 12825 40755 52465 33785 39640 17330 29040, R b92 6985 12825 40770 52450 33785 39625 17360 29040, R b93 6990 12825 40775 52445 33785 39620 17370 29040, R b94 6990 12825 40775 52445 33785 39620 17370 29040, R b95 6995 12825 40780 52440 33785 39615 17380 29040]

def r2v2 : List Row := r2v2c0 ++ r2v2c1 ++ r2v2c2 ++ r2v2c3 ++ r2v2c4 ++ r2v2c5 ++ r2v2c6 ++ r2v2c7

theorem st25 : stepRows [bankOf r11v2] r2v1 a25 = r2v2 := by decide +kernel

def a26c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a26c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a26c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a26c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a26c4 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a26c5 : List (List GAct) := [[], [A 0 0 14848 [7,8,7,7,6,6,4,3,1,1,1,2,2,2,2,3,2,1,1,1,2,2,3,4,4,5,6,3]], [], [], [A 1 2 47872 [18,21,6,2,2,1,2,2,2,2,2,1,1,1,1,1,2,3,6,10,10]], [A 0 0 14688 [8,9,9,9,8,3,2,1,1,1,2,2,3,3,3,2,1,1,2,2,3,4,5,6,6]], [A 0 0 14656 [9,9,9,9,9,3,1,1,2,2,3,3,3,3,2,2,2,3,4,5,6,6]], [A 0 0 14608 [9,10,10,9,8,2,1,1,2,2,3,3,4,3,3,2,3,4,5,6,6], A 1 2 47920 [17,20,8,2,3,3,3,3,3,2,1,1,1,2,2,4,7,12,2]], [A 0 0 14592 [9,10,10,10,7,2,1,1,1,2,3,3,4,4,3,2,3,4,5,7,5], A 1 2 47968 [17,20,8,2,3,3,4,3,3,2,1,1,1,1,1,2,4,7,11,2]], [A 0 0 14528 [9,10,10,10,7,2,1,1,2,2,3,4,4,5,4,4,5,7,6], A 1 2 47968 [16,20,9,2,3,3,4,4,3,2,1,1,1,1,2,3,5,9,7]], [A 0 0 14496 [9,10,11,11,6,1,1,1,2,3,4,4,4,5,4,5,6,7,2], A 1 2 48000 [15,20,9,3,3,4,4,4,3,2,1,1,1,1,2,2,4,7,10]], [A 0 0 14464 [9,10,11,11,6,1,1,1,2,3,4,5,6,5,4,6,7,4], A 1 2 48016 [15,19,10,3,4,5,5,3,3,1,1,1,1,1,2,3,5,9,5]]]

def a26c6 : List (List GAct) := [[A 0 0 14416 [9,11,11,12,4,1,1,1,2,3,4,5,5,5,4,5,7,6], A 1 2 48032 [15,19,10,3,4,5,5,4,2,2,1,1,1,1,2,2,4,8,7]], [A 0 0 14368 [10,11,12,11,3,1,1,1,2,3,4,5,6,6,5,6,8,1], A 1 2 48064 [14,19,11,3,5,6,5,3,2,2,1,1,1,1,1,2,3,6,10]], [A 0 0 14336 [10,11,12,11,3,1,1,1,2,3,4,5,6,6,5,6,8,1], A 1 2 48080 [14,18,11,4,5,6,5,4,2,2,1,1,1,1,1,2,3,6,9]], [A 0 0 14288 [10,11,12,11,3,1,1,1,2,3,5,6,7,6,5,7,5], A 1 2 48096 [13,18,12,4,6,7,5,3,2,2,1,1,1,1,2,2,4,8,4]], [A 0 0 14288 [10,11,12,11,3,1,1,1,2,3,5,6,6,6,5,6,7], A 1 2 48128 [13,18,12,4,6,7,5,4,2,2,1,1,1,1,1,2,3,6,7]], [A 0 0 14224 [10,12,13,10,2,1,1,1,2,3,5,6,7,7,6,7,3], A 1 2 48160 [12,17,13,5,7,7,5,4,2,2,1,1,1,1,2,3,6,7]], [A 0 0 14192 [10,12,13,10,2,1,1,2,3,5,7,7,7,6,7,3], A 1 2 48240 [11,18,13,5,7,7,6,4,2,2,1,1,1,1,1,2,3,6,5]], [A 0 0 14176 [10,12,13,9,3,1,1,2,3,5,7,8,7,7,7,1], A 1 2 48288 [10,17,14,6,8,8,5,4,2,2,1,1,1,1,1,2,3,6,4]], [A 0 0 14160 [10,12,13,9,3,1,1,2,3,5,7,8,8,7,7], A 1 2 48336 [10,16,15,6,8,8,6,4,2,2,1,1,1,1,2,3,6,4]], [A 0 0 14128 [10,12,14,9,2,1,1,1,2,4,6,8,8,7,7,4], A 1 2 48336 [9,15,16,7,9,8,6,4,2,2,1,1,1,2,3,5,5]], [A 0 0 14096 [10,12,14,9,2,1,1,2,3,5,8,9,8,7,5], A 1 2 48368 [8,16,15,8,9,8,6,4,3,1,1,1,1,1,2,3,5,4]], [A 0 0 14096 [9,12,14,9,3,1,1,2,4,6,8,9,8,8,2], A 1 2 48384 [8,16,15,8,10,8,6,4,2,2,1,1,1,1,2,3,6,2]]]

def a26c7 : List (List GAct) := [[A 0 0 14096 [9,12,14,9,3,1,1,2,3,6,8,9,9,8,2], A 1 2 48416 [7,17,15,8,10,8,6,4,3,2,1,1,1,1,2,3,6,1]], [A 0 0 14064 [9,12,14,9,3,1,1,2,4,7,9,10,9,6], A 1 2 48464 [7,16,15,9,9,8,6,4,3,2,1,1,1,1,1,1,2,3,6]], [A 1 2 48528 [6,13,14,11,8,8,7,5,4,3,2,1,1,1,1,1,2,4,4]], [A 1 2 48560 [5,11,13,13,8,8,7,6,4,3,2,2,1,1,1,1,1,2,4,3]], [A 1 2 48624 [4,9,12,14,9,8,7,6,5,3,2,2,1,1,1,1,1,1,1,2,5,1]], [A 1 2 48688 [3,6,14,14,9,9,7,6,5,4,2,2,2,1,1,1,1,1,2,4,2]], [A 1 2 48784 [2,4,9,12,14,9,7,7,6,4,3,2,2,2,1,1,1,1,1,1,2,4,1]], [A 1 2 48880 [1,1,3,6,13,13,9,8,7,6,5,4,3,2,2,1,1,1,1,1,1,1,2,4]]]

def a26 : List (List GAct) := a26c0 ++ a26c1 ++ a26c2 ++ a26c3 ++ a26c4 ++ a26c5 ++ a26c6 ++ a26c7

def r5v3c0 : List Row := [R b0 12825 19879 48336 57136 32575 39610 25472 37304, R b1 12825 19879 48432 57152 32575 39620 25504 37304, R b2 13808 19879 48560 57232 32575 39620 25568 37304, R b3 13792 19879 48608 57312 32575 39630 25568 37304, R b4 13776 19879 48704 57280 32575 39635 25632 37304, R b5 13776 19879 48768 57248 32575 39650 25664 37304, R b6 13760 19879 48848 57232 32575 39665 25712 37304, R b7 13776 19879 48896 57216 32575 39680 25728 37304, R b8 13776 19879 48960 57184 32575 39695 25776 37304, R b9 13776 19879 49008 57200 32575 39720 25808 37304, R b10 13792 19879 49072 57184 32575 39745 25840 37304, R b11 13792 19879 49104 57216 32575 39770 25872 37304]

def r5v3c1 : List Row := [R b12 13840 19879 49152 57200 32575 39790 25920 37304, R b13 13840 19879 49184 57232 32575 39825 25936 37304, R b14 13856 19879 49200 57248 32575 39855 26000 37304, R b15 13872 19879 49184 57280 32575 39885 26032 37304, R b16 13904 19879 49152 57280 32575 39915 26112 37304, R b17 13920 19879 49104 57344 32575 39955 26144 37304, R b18 13344 19879 47792 57360 32575 39990 26208 37304, R b19 13376 19879 47824 57408 32575 40030 26240 37304, R b20 13424 19879 47888 57408 32575 40065 26304 37304, R b21 13456 19879 47936 57472 32575 40110 26256 37304, R b22 13504 19879 48016 57504 32575 40150 26176 37304, R b23 13536 19879 48064 57552 32575 40195 26080 37304]

def r5v3c2 : List Row := [R b24 13600 19879 48144 57568 32575 40235 26000 37304, R b25 13632 19879 48208 57616 32575 40285 25904 37304, R b26 13680 19879 48304 57664 32575 40335 25808 37304, R b27 13728 19879 48384 57712 32575 40385 25712 37304, R b28 13776 19879 48480 57744 32575 40430 25616 37304, R b29 13824 19879 48560 57808 32575 40485 25504 37304, R b30 13856 19879 48512 57856 32575 40540 25392 37304, R b31 13904 19879 48448 57904 32575 40595 25296 37304, R b32 13968 19879 48384 57952 32575 40645 25184 37304, R b33 14000 19879 45400 58000 32575 40700 25088 37304, R b34 14048 19879 45400 58048 32575 40760 24960 37304, R b35 14112 19879 45400 58096 32575 40820 24848 37304]

def r5v3c3 : List Row := [R b36 14160 19879 45400 58144 32575 40875 21950 37304, R b37 14208 19879 45400 58176 32575 40940 21885 37304, R b38 14256 19879 45400 58224 32575 41005 21820 37304, R b39 14304 19879 45400 58256 32575 41065 21760 37304, R b40 14384 19879 45400 58288 32575 41125 21700 37304, R b41 14416 19879 45400 58320 32575 41195 21630 37304, R b42 14480 19879 45400 58368 32575 41260 21565 37304, R b43 14528 19879 45400 58384 32575 41330 21495 37304, R b44 14608 19879 45400 58416 32575 41395 21430 37304, R b45 14640 19879 45400 58432 32575 41470 21355 37304, R b46 14720 19879 45400 58464 32575 41540 21285 37304, R b47 14784 19879 45400 58464 32575 41610 21215 37304]

def r5v3c4 : List Row := [R b48 14848 19879 45400 58416 32575 41610 21215 37304, R b49 14784 19879 45400 58288 32575 41545 21280 37304, R b50 14736 19879 45400 58208 32575 41470 21355 37304, R b51 14704 19879 45400 58144 32575 41400 21425 37304, R b52 14688 19879 45400 58080 32575 41330 21495 37304, R b53 14672 19879 45400 58000 32575 41265 21560 37304, R b54 14640 19879 45400 57920 32575 41200 21625 37304, R b55 14640 19879 45400 57840 32575 41130 21695 37304, R b56 14624 19879 45400 57760 32575 41065 21760 37304, R b57 14608 19879 45400 57696 32575 41005 21820 37304, R b58 14608 19879 45400 57616 32575 40945 21880 37304, R b59 14608 19879 45400 57536 32575 40880 21945 37304]

def r5v3c5 : List Row := [R b60 14496 19879 45400 57440 32575 40820 22005 37304, R b61 14848 19879 47568 57360 32575 40765 23840 37304, R b62 14576 19879 47296 57280 32575 40705 22120 37304, R b63 14512 19879 47584 57200 32575 40650 23952 37304, R b64 14496 19879 47872 57104 32575 40590 24048 37304, R b65 14688 19879 47600 57040 32575 40540 24096 37304, R b66 14656 19879 47632 56928 32575 40485 24160 37304, R b67 14608 19879 47920 56848 32575 40435 24224 37304, R b68 14592 19879 47968 56752 32575 40380 24320 37304, R b69 14528 19879 47968 56672 32575 40335 24368 37304, R b70 14496 19879 48000 56576 32575 40290 24432 37304, R b71 14464 19879 48016 56480 32575 40240 24496 37304]

def r5v3c6 : List Row := [R b72 14416 19879 48032 56384 32575 40195 24528 37304, R b73 14368 19879 48064 56288 32575 40155 24560 37304, R b74 14336 19879 48080 56192 32575 40110 24624 37304, R b75 14288 19879 48096 56192 32575 40070 24656 37304, R b76 14288 19879 48128 56144 32575 40025 24704 37304, R b77 14224 19879 48160 56144 32575 39990 24736 32880, R b78 14192 19879 48240 56160 32575 39955 24784 32800, R b79 14176 18640 48288 56160 32575 39920 24816 32736, R b80 14160 18656 48336 56160 32575 39885 24848 32656, R b81 14128 18672 48336 56176 32575 39855 24880 32672, R b82 14096 18688 48368 56208 32575 39825 24928 32752, R b83 14096 18704 48384 56224 32575 39795 24960 32848]

def r5v3c7 : List Row := [R b84 14096 18720 48416 56256 32575 39765 25008 32928, R b85 14064 18736 48464 56304 32575 39745 25024 32992, R b86 13888 18736 48528 56368 32575 39720 25088 33056, R b87 13888 18752 48560 56432 32575 39700 25104 33120, R b88 13888 18736 48624 56512 32575 39680 25168 33184, R b89 13872 18752 48688 56608 32575 39665 25216 33248, R b90 13872 18736 48784 56704 32575 39650 25264 33280, R b91 13856 18736 48880 56816 32575 39640 25296 33328, R b92 13856 19879 47920 56896 32575 39625 25344 37304, R b93 13840 19879 48000 56976 32575 39620 25376 37304, R b94 12825 19879 48096 57072 32575 39620 25408 37304, R b95 12825 19879 48224 57152 32575 39615 25440 37304]

def r5v3 : List Row := r5v3c0 ++ r5v3c1 ++ r5v3c2 ++ r5v3c3 ++ r5v3c4 ++ r5v3c5 ++ r5v3c6 ++ r5v3c7

theorem st26 : stepRows [bankOf r2v2, bankOf r11v2] r5v2 a26 = r5v3 := by decide +kernel

def a27c0 : List (List GAct) := [[A 3 6 71744 [6,8,6,12,8,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3]], [A 3 6 71872 [5,6,9,12,8,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 6 72016 [4,5,8,3,12,7,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 6 72144 [3,4,5,8,11,8,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 0 35088 [5,15,11,8,11,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 0 35200 [4,16,10,8,11,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 0 35312 [3,10,7,10,8,11,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 3 0 35424 [3,8,9,9,8,11,7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 1 3 55440 [3,1,1,1,6,9,3,1,4,4,1,2,3,3,7,16,8,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2], A 3 6 72592 [1,1,2,2,3,5,6,9,8,9,8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 3 55424 [3,1,1,1,4,10,4,1,3,5,1,2,3,2,5,11,12,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 3 6 72608 [2,2,2,3,5,6,8,8,9,8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 3 55408 [3,1,1,1,3,10,5,1,3,5,1,2,3,2,5,11,12,6,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 3 6 72624 [2,2,2,3,5,6,8,8,8,8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 1 3 55392 [3,2,2,8,7,2,1,3,5,1,2,3,2,5,10,12,6,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,1], A 3 6 72656 [2,2,3,3,6,4,8,8,8,8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2]]]

def a27c1 : List (List GAct) := [[A 1 3 55360 [3,2,2,6,7,4,1,3,5,2,4,2,5,10,12,6,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,1], A 3 6 72720 [2,2,3,3,5,5,8,8,7,9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 1 3 55376 [3,2,2,5,7,5,1,3,5,1,1,4,1,3,8,14,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 3 6 72736 [2,3,3,3,6,3,7,7,7,6,8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 0 35984 [3,4,12,1,7,7,12,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 3 0 36048 [3,4,10,3,7,7,12,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 3 0 36112 [4,5,11,7,6,4,10,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 3 0 36160 [4,5,11,6,6,5,10,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]], [A 3 0 36208 [4,5,11,6,5,5,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1]], [A 3 0 36240 [4,5,11,6,4,5,11,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36288 [4,6,10,5,3,4,4,10,6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36320 [4,6,10,5,3,3,4,10,6,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36352 [4,6,10,5,2,1,2,3,2,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36384 [4,6,10,4,3,1,1,4,2,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2]]]

def a27c2 : List (List GAct) := [[A 3 0 36544 [4,6,10,4,3,1,1,4,2,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36608 [4,6,10,4,3,1,1,4,2,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36752 [4,6,9,1,4,3,1,2,3,2,10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 3 0 36912 [4,6,9,1,4,3,1,2,4,11,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3]], [A 0 4 14464 [8,6,5,3,2,2,1,1,2,1,1,1,1,2,2,2,2,2,2,1,3,11,11,11,11,2], A 3 2 53456 [2,2,2,2,3,3,3,3,5,5,4,3,2,1,1,1,4,2,3,5,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14448 [8,6,5,3,3,2,1,2,1,1,1,1,2,2,2,2,2,2,1,3,11,11,12,11,1], A 3 2 53488 [2,2,2,2,3,3,3,3,5,5,4,2,2,1,1,1,1,3,2,2,3,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14464 [8,6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,2,8,12,13,11,3], A 3 2 53584 [2,2,2,2,3,3,3,3,4,4,4,3,2,2,1,1,1,3,2,1,2,3,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14464 [8,6,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,8,12,14,11,2], A 3 2 53632 [2,2,2,2,3,3,4,2,3,4,4,3,2,1,1,1,1,1,1,3,2,1,1,2,4,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14464 [8,7,5,4,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,13,14,10,1], A 3 2 53664 [2,2,2,2,3,3,4,2,3,4,3,3,2,2,2,1,1,1,3,2,1,2,3,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14464 [8,7,5,4,3,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,3,12,15,12,7], A 3 2 53664 [2,2,2,3,3,4,4,3,4,4,3,2,2,1,1,1,1,3,2,2,3,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 0 4 14480 [8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,15,13,9,1], A 3 0 39232 [2,2,2,3,3,4,4,4,4,4,3,2,2,2,1,3,2,2,4,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], []]

def a27c3 : List (List GAct) := [[], [A 3 2 53776 [2,2,3,3,4,5,1,4,4,4,4,3,3,4,4,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]], [A 3 2 53792 [2,3,3,4,5,3,4,6,4,4,4,4,6,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 2 53840 [2,3,3,4,5,3,4,6,4,4,4,4,6,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 2 53904 [2,3,3,4,6,2,4,5,5,5,4,4,8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 2 53872 [3,3,4,5,5,4,6,5,5,5,8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 2 53936 [3,3,4,6,4,4,5,6,6,5,8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 3 2 53984 [3,3,4,6,4,5,6,6,6,8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [], [], [], []]

def a27c4 : List (List GAct) := [[], [], [], [], [A 0 4 14816 [6,6,6,6,6,5,5,4,3,1,1,1,1,2,2,4,7,8,7,6,6,3]], [A 0 4 14784 [6,7,7,7,6,6,5,4,1,1,1,1,2,2,4,7,8,7,6,6,2]], [A 0 4 14768 [8,9,9,8,7,5,2,1,1,1,1,1,2,2,4,7,11,9,8]], [A 0 4 14752 [9,10,9,8,7,5,1,1,1,1,1,1,2,2,4,7,11,10,6]], [A 0 4 14720 [7,8,8,8,7,7,3,1,1,1,1,1,1,2,2,3,5,8,7,7,7,1], A 1 5 16464 [5,7,7,6,7,1,1,1,8,3,1,5,8,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,1], A 3 6 73664 [6,8,6,7,5,4,2,1,1,2,1,1,1,1,1,1,4,4,3,2,2,2,2,2,2,3,3,4]], [A 0 4 14688 [11,11,11,9,5,1,1,1,1,1,1,1,1,2,2,3,5,9,11,9], A 1 5 16496 [6,7,7,7,6,2,8,3,1,6,8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,1], A 3 6 73648 [6,8,6,7,5,4,2,1,1,1,2,1,1,1,1,1,4,4,3,2,2,1,1,1,1,1,2,2,3,3,3]], [A 0 4 14624 [12,12,11,10,3,1,1,1,1,1,1,2,3,3,5,8,12,9], A 1 5 16512 [6,6,6,6,7,2,1,1,8,3,1,7,8,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,1], A 3 6 73648 [6,8,6,8,5,3,2,1,2,1,2,1,1,1,1,4,3,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,3,2]], [A 0 4 14576 [13,13,12,9,1,1,1,1,1,1,1,2,2,3,3,5,9,13,5], A 1 5 16544 [6,13,8,6,2,9,2,1,8,8,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,2], A 3 6 73568 [6,9,5,8,6,4,2,2,2,3,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,1]]]

def a27c5 : List (List GAct) := [[A 0 4 14480 [14,14,13,6,1,1,1,1,1,2,2,2,3,3,4,7,11,10], A 1 5 16576 [7,12,9,5,2,9,2,2,9,7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,2], A 3 6 73392 [7,10,3,10,5,5,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,3,4]], [A 0 4 14352 [15,16,14,3,1,1,1,1,2,2,2,3,3,3,5,8,11,5], A 1 5 16608 [7,10,8,8,2,9,2,2,10,7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,2], A 3 6 73152 [8,12,11,4,7,6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 0 4 14224 [14,15,15,4,1,1,1,2,2,2,2,3,3,3,5,7,10,6], A 1 3 57344 [7,14,12,2,9,2,3,10,6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,3], A 3 6 72896 [8,12,10,4,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 0 4 14080 [12,13,13,8,2,1,1,1,2,2,2,2,4,3,3,4,6,8,9], A 1 5 16688 [8,9,10,6,2,9,3,12,7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,3], A 3 6 72560 [10,10,11,3,10,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,4,6]], [A 0 4 14000 [11,13,13,9,2,1,1,1,2,2,3,3,4,3,4,5,7,9,3], A 1 5 16704 [8,8,10,7,2,9,3,12,7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,3], A 3 6 72192 [12,8,11,3,10,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,5,4]], [A 1 3 57296 [8,16,9,2,9,3,13,7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,3], A 3 6 71648 [14,6,12,3,10,3,3,1,1,1,1,1,1,1,2,2,2,3,5,7,2]], [A 1 3 57280 [9,15,9,3,9,3,14,6,2,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,4], A 3 6 71408 [15,7,11,3,9,3,3,1,1,1,1,1,1,1,2,2,2,3,5,8,1]], [A 1 3 57296 [9,15,9,3,9,4,16,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,5,4], A 3 6 71104 [16,9,10,11,3,3,1,1,1,1,1,1,2,2,3,5,8,3]], [A 1 3 57280 [9,15,9,4,9,7,14,3,1,1,1,1,1,1,1,1,1,1,1,2,2,4,7], A 3 6 70944 [17,9,10,11,5,2,1,1,1,1,2,2,3,5,8,3]], [A 1 3 57296 [10,14,9,4,9,8,14,3,1,1,1,1,1,1,1,1,1,1,2,2,4,7], A 3 6 70752 [18,9,10,10,5,2,1,1,1,1,1,1,2,3,5,8,3]], [A 1 3 57312 [10,14,9,5,9,19,5,2,1,1,1,1,1,1,1,1,2,3,5,5], A 3 6 70592 [18,9,10,11,4,2,1,1,1,1,1,1,2,3,5,8,3]], [A 1 3 57312 [10,14,9,6,9,19,5,1,1,1,1,1,1,1,1,1,2,3,5,5], A 3 6 70432 [19,9,11,10,4,2,1,1,1,1,1,2,3,5,8,3]]]

def a27c6 : List (List GAct) := [[A 3 6 70336 [18,7,13,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,7,2]], [A 3 6 70144 [19,8,12,7,4,3,3,2,1,1,1,2,3,5,7,3]], [A 3 6 70080 [19,8,13,7,5,4,2,2,1,1,2,3,7,7]], [A 3 6 70000 [19,8,13,8,6,3,2,1,1,1,1,2,4,8,4]], [A 3 6 70000 [19,8,13,9,6,3,1,1,1,1,1,1,2,5,7,3]], [A 3 6 69936 [19,8,13,10,6,3,1,1,1,1,1,1,3,7,6]], [A 3 6 69904 [19,8,13,11,6,3,1,1,1,1,1,2,5,6,3]], [A 3 6 69904 [19,7,13,12,6,3,1,1,1,1,1,2,5,6,3]], [A 2 2 46432 [5,7,9,7,9,7,6,8,3,2,2,2,2,2,2,1,1,1,1,1,1,3,3,4,5,2], A 3 6 69920 [19,8,13,12,6,3,1,1,1,1,2,5,6,3]], [A 2 2 46496 [4,6,8,6,8,7,6,5,8,3,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,3,3,3,4,3], A 3 6 69952 [19,8,13,12,6,3,2,1,1,2,4,7,3]], [A 2 2 46560 [3,4,6,8,5,7,6,5,4,4,6,3,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3], A 3 6 70064 [17,9,14,12,6,3,2,1,1,1,1,3,7,4]], [A 2 2 46592 [2,3,4,6,6,4,6,6,4,4,3,3,7,3,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,3,2,2,2,4], A 3 6 70112 [17,9,14,12,6,3,2,1,1,1,1,2,5,7]]]

def a27c7 : List (List GAct) := [[A 2 2 46624 [2,3,4,5,7,3,5,5,4,4,3,3,3,7,3,1,1,1,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,2,3], A 3 6 70224 [16,9,14,13,6,4,2,1,1,1,1,2,5,6]], [A 2 2 46528 [2,2,3,4,5,5,3,5,5,5,4,3,3,9,3,2,2,3,1,2,2,2,2,2,1,1,2,2,1,1,1,1,1,1,2,3], A 3 6 70288 [16,8,14,13,7,3,2,1,1,1,1,1,1,3,6,3]], [A 2 2 46432 [1,2,2,3,4,6,3,4,6,6,5,5,5,8,3,3,3,2,3,3,3,1,2,1,1,1,1,1,1,1,1,1,2,2], A 3 6 70384 [15,8,14,13,7,4,2,1,1,1,1,1,1,1,3,5,3]], [A 3 6 70496 [14,6,14,15,7,4,2,2,1,1,1,1,1,1,1,3,7]], [A 3 6 70640 [13,7,14,15,7,4,2,2,1,1,1,1,1,1,1,2,4,4]], [A 3 6 70752 [12,8,14,15,7,4,2,2,1,1,1,1,1,1,1,1,2,4,3]], [A 3 6 70896 [11,9,13,7,11,6,3,2,2,1,1,1,1,1,1,1,1,1,2,6]], [A 3 6 71024 [10,10,13,7,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,3,4]], [A 3 6 71184 [9,11,13,7,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,4]], [A 3 6 71328 [8,12,13,7,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,4]], [A 3 6 71456 [7,11,2,13,7,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,4]], [A 3 6 71616 [6,9,5,12,8,10,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2]]]

def a27 : List (List GAct) := a27c0 ++ a27c1 ++ a27c2 ++ a27c3 ++ a27c4 ++ a27c5 ++ a27c6 ++ a27c7

def r6v3c0 : List Row := [R b0 32575 39610 45400 59489 12825 19879 71744 74544, R b1 32575 39620 45400 59499 12825 19879 71872 74592, R b2 32575 39620 45400 59499 12825 19879 72016 74608, R b3 32575 39630 45400 59509 12825 19879 72144 74672, R b4 35088 39635 45400 59514 12825 19879 62696 74704, R b5 35200 39650 45400 59529 12825 19879 62696 74736, R b6 35312 39665 45400 59544 12825 19879 62696 74784, R b7 35424 39680 45400 59559 12825 19879 62696 74832, R b8 32575 39695 45400 55440 12825 19879 72592 74880, R b9 32575 39720 45400 55424 12825 19879 72608 74944, R b10 32575 39745 45400 55408 12825 19879 72624 74992, R b11 32575 39770 45400 55392 12825 19879 72656 75056]

def r6v3c1 : List Row := [R b12 32575 39790 45400 55360 12825 19879 72720 75088, R b13 32575 39825 45400 55376 12825 19879 72736 75152, R b14 35984 39855 45400 59734 12825 19879 62696 75216, R b15 36048 39885 45400 59764 12825 19879 62696 75264, R b16 36112 39915 45400 59794 12825 19879 62696 75296, R b17 36160 39955 45400 59834 12825 19879 62696 75376, R b18 36208 39990 45400 59869 12825 19879 62696 75424, R b19 36240 40030 45400 59909 12825 19879 62696 75488, R b20 36288 40065 45400 59944 12825 19879 62696 75520, R b21 36320 40110 45400 59989 12825 19879 62696 75600, R b22 36352 40150 45400 60029 12825 19879 62696 75632, R b23 36384 40195 45400 60074 12825 19879 62696 75712]

def r6v3c2 : List Row := [R b24 36544 40235 45400 60114 12896 19879 62696 75744, R b25 36608 40285 45400 60164 12928 19879 62696 75808, R b26 36752 40335 45400 60214 13008 19879 62696 75856, R b27 36912 40385 45400 60264 13088 19879 62696 75936, R b28 32575 40430 53456 60309 14464 19879 62696 75968, R b29 32575 40485 53488 60364 14448 19879 62696 76032, R b30 32575 40540 53584 60419 14464 19879 62696 76080, R b31 32575 40595 53632 60474 14464 19879 62696 76128, R b32 32575 40645 53664 60524 14464 19879 62696 76176, R b33 32575 40700 53664 60579 14464 19879 62696 76224, R b34 39232 40760 50176 60639 14480 19879 62696 76272, R b35 32575 40820 50816 60699 14416 19879 62696 77995]

def r6v3c3 : List Row := [R b36 36528 40875 45400 60754 14496 19879 62696 78050, R b37 32575 40940 53776 60819 14512 19879 62696 78115, R b38 32575 41005 53792 60884 14528 19879 62696 78180, R b39 32575 41065 53840 60944 14544 19879 62696 78240, R b40 32575 41125 53904 61004 14576 19879 62696 78300, R b41 32575 41195 53872 61074 14576 19879 62696 78370, R b42 32575 41260 53936 61139 14608 19879 62696 78435, R b43 32575 41330 53984 61209 14640 19879 62696 78505, R b44 32575 41395 47632 61274 14688 19879 62696 78570, R b45 32575 41470 47568 61349 14704 19879 62696 78645, R b46 32575 41540 47488 61419 14752 19879 62696 78715, R b47 32575 41610 47424 61489 14832 19879 62696 78785]

def r6v3c4 : List Row := [R b48 32575 41610 51552 61489 14800 19879 62696 78785, R b49 32575 41545 51344 61424 14736 19879 62696 78720, R b50 32575 41470 51104 61349 14656 19879 62696 78645, R b51 32575 41400 50896 61279 14592 19879 62696 76336, R b52 36176 41330 45400 61209 14816 19879 62696 78505, R b53 36016 41265 45400 61144 14784 19879 62696 78440, R b54 35856 41200 45400 61079 14768 19879 62696 75936, R b55 35712 41130 45400 61009 14752 19879 62696 75792, R b56 35552 41065 45400 60944 14720 16464 73664 78240, R b57 35392 41005 45400 60884 14688 16496 73648 75536, R b58 35136 40945 45400 60824 14624 16512 73648 75424, R b59 32575 40880 45400 60759 14576 16544 73568 75296]

def r6v3c5 : List Row := [R b60 32575 40820 45400 60699 14480 16576 73392 75168, R b61 32575 40765 45400 60644 14352 16608 73152 75072, R b62 32575 40705 45400 57344 14224 18640 72896 74944, R b63 32575 40650 45400 60529 14080 16688 72560 74832, R b64 32575 40590 45400 60469 14000 16704 72192 74720, R b65 32575 40540 45400 57296 13872 19879 71648 74624, R b66 32575 40485 45400 57280 13824 19879 71408 74512, R b67 32575 40435 45400 57296 13776 19879 71104 74400, R b68 32575 40380 45400 57280 13744 19879 70944 74304, R b69 32575 40335 45400 57296 13680 19879 70752 74208, R b70 32575 40290 45400 57312 13632 19879 70592 74112, R b71 32575 40240 45400 57312 13600 19879 70432 74016]

def r6v3c6 : List Row := [R b72 32575 40195 45400 60074 13552 19879 70336 73936, R b73 32575 40155 45400 60034 13504 19879 70144 73856, R b74 32575 40110 45400 59989 13472 19879 70080 73760, R b75 32575 40070 45400 59949 13424 19879 70000 73712, R b76 32575 40025 45400 59904 13392 19879 70000 73728, R b77 32575 39990 45400 59869 13344 19879 69936 73808, R b78 32575 39955 45400 59834 13296 19879 69904 73840, R b79 32575 39920 45400 59799 13264 19879 69904 73920, R b80 32575 39885 46432 59764 13232 19879 69920 73968, R b81 32575 39855 46496 59734 13184 19879 69952 74016, R b82 32575 39825 46560 59704 13136 19879 70064 74032, R b83 32575 39795 46592 59674 13104 19879 70112 74080]

def r6v3c7 : List Row := [R b84 32575 39765 46624 59644 13072 19879 70224 74112, R b85 32575 39745 46528 59624 13024 19879 70288 74160, R b86 32575 39720 46432 59599 12992 19879 70384 74176, R b87 32575 39700 45400 59579 12944 19879 70496 74224, R b88 32575 39680 45400 59559 12928 19879 70640 74256, R b89 32575 39665 45400 59544 12880 19879 70752 74304, R b90 32575 39650 45400 59529 12848 19879 70896 74320, R b91 32575 39640 45400 59519 12825 19879 71024 74384, R b92 32575 39625 45400 59504 12825 19879 71184 74416, R b93 32575 39620 45400 59499 12825 19879 71328 74448, R b94 32575 39620 45400 59499 12825 19879 71456 74480, R b95 32575 39615 45400 59494 12825 19879 71616 74528]

def r6v3 : List Row := r6v3c0 ++ r6v3c1 ++ r6v3c2 ++ r6v3c3 ++ r6v3c4 ++ r6v3c5 ++ r6v3c6 ++ r6v3c7

theorem st27 : stepRows [bankOf r1v0, bankOf r10v2, bankOf r14v2, bankOf r16v2] r6v2 a27 = r6v3 := by decide +kernel

def a28c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a28c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a28c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a28c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a28c4 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a28c5 : List (List GAct) := [[], [], [], [A 0 0 22864 [6,10,10,10,15,9,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2,3]], [A 0 0 22832 [6,10,10,10,15,9,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2,3,1]], [A 0 0 22784 [6,11,12,12,14,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3,3]], [A 0 0 22720 [7,11,12,13,11,7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3,3]], [A 0 0 22672 [7,11,12,14,9,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3,3]], [A 0 0 22608 [7,11,12,15,7,5,5,3,3,2,1,1,1,1,1,1,1,1,2,2,3,4,3,4]], [A 0 0 22560 [7,11,15,16,12,4,4,1,1,1,1,1,1,1,1,1,1,2,3,3,5,4]], [A 0 6 32192 [8,10,15,17,12,4,3,2,1,1,1,1,1,1,1,2,2,3,4,3,4]], [A 0 0 22432 [8,10,15,17,13,6,3,1,1,1,1,1,1,2,2,3,4,4,3]]]

def a28c6 : List (List GAct) := [[A 0 6 32192 [8,10,15,17,13,6,3,1,1,1,1,1,1,2,2,3,4,4,3]], [A 0 0 22336 [9,11,14,18,13,6,3,1,1,1,1,1,2,3,4,4,4]], [A 0 6 32224 [9,11,14,18,13,5,3,2,1,1,1,1,2,2,3,5,4,1]], [A 0 0 22272 [9,12,15,19,11,5,3,2,1,1,1,2,2,3,5,4,1]], [A 0 6 32272 [9,12,14,19,12,6,3,1,1,1,1,1,2,3,4,3,4]], [A 0 6 32304 [9,12,14,18,13,6,3,2,1,1,1,1,1,2,3,5,4]], [A 0 0 22288 [8,11,14,17,15,7,3,2,1,1,1,1,1,2,2,4,3,3]], [A 0 0 22288 [8,11,14,17,15,7,4,1,1,1,1,1,1,1,2,3,4,3,1]], [A 0 0 22288 [8,11,14,17,15,8,4,1,1,1,1,1,1,1,2,3,3,2,2]], [A 0 6 32448 [8,11,14,16,16,8,4,2,1,1,1,1,1,1,2,3,2,2,2]], [A 0 0 22320 [7,11,15,16,16,8,4,2,1,1,1,1,1,1,1,2,4,2,2]], [A 0 6 32528 [7,11,15,16,16,8,5,2,1,1,1,1,1,1,1,2,3,2,2]]]

def a28c7 : List (List GAct) := [[A 0 0 22352 [7,11,15,16,16,9,4,2,2,1,1,1,1,1,2,3,2,2]], [A 0 6 32624 [6,12,15,15,16,10,4,3,1,1,1,1,1,1,1,2,2,2,2]]]

def a28 : List (List GAct) := a28c0 ++ a28c1 ++ a28c2 ++ a28c3 ++ a28c4 ++ a28c5 ++ a28c6 ++ a28c7

def r8v3c0 : List Row := [R b0 19878 26732 52263 66342 32385 39610 32240 41776, R b1 19878 26732 52263 66352 32385 39620 32288 41776, R b2 21680 26732 52263 66352 32385 39620 30258 41664, R b3 21648 26732 52263 66362 32385 39630 30248 41536, R b4 21664 26732 52263 66367 32385 39635 30243 41408, R b5 21616 26732 52263 66382 32385 39650 30228 41296, R b6 21616 26732 52263 66397 32385 39665 30213 41168, R b7 21616 26732 52263 66412 32385 39680 30198 41056, R b8 19878 26732 52263 66427 32385 39695 32208 40928, R b9 21648 26732 52263 66452 32385 39720 30158 40848, R b10 21680 26732 52263 66477 32385 39745 30133 40736, R b11 21680 26732 52263 66502 32385 39770 30108 40640]

def r8v3c1 : List Row := [R b12 21728 26732 52263 66522 36192 39790 30088 44347, R b13 21744 26732 52263 66557 32385 39825 30053 40464, R b14 21792 26732 52263 66587 32385 39855 30023 40368, R b15 21808 26732 52263 66617 32385 39885 29993 40288, R b16 21856 26732 52263 66647 32385 39915 29963 40208, R b17 21904 26732 52263 66687 32385 39955 29923 40144, R b18 21984 26732 52263 66722 36672 39990 29888 44347, R b19 22000 26732 52263 66762 32385 40030 29848 39984, R b20 22080 26732 52263 66797 32385 40065 29813 39920, R b21 22112 26732 52263 66842 32385 40110 29768 39856, R b22 22192 26732 52263 66882 32385 40150 29728 39792, R b23 22208 26732 52263 66927 32385 40195 29683 39728]

def r8v3c2 : List Row := [R b24 22208 26732 52263 66967 32385 40235 29643 39664, R b25 22224 26732 52263 67017 32385 40285 29593 39616, R b26 22272 26732 52263 67067 32385 40335 29543 39568, R b27 22304 26732 52263 67117 37216 40385 29493 44347, R b28 22336 26732 52263 67162 32385 40430 29448 39472, R b29 22368 26732 52263 67217 32385 40485 29393 39440, R b30 22432 26732 52263 67272 32385 40540 29338 39408, R b31 22480 26732 52263 67327 32385 40595 29283 39392, R b32 22544 26732 52263 67377 32385 40645 29233 39376, R b33 19878 26732 52263 67432 32385 40700 32208 39360, R b34 19878 26732 52263 67492 32385 40760 32112 39344, R b35 19878 26732 52263 67552 32385 40820 32000 39328]

def r8v3c3 : List Row := [R b36 19878 26732 52263 67607 32385 40875 31920 39312, R b37 22736 26732 52263 67672 32385 40940 28938 39296, R b38 22672 26732 52263 67737 32385 41005 28873 39280, R b39 22640 26732 52263 67797 32385 41065 28813 39264, R b40 22592 26732 52263 67857 32385 41125 28753 39232, R b41 22528 26732 52263 67927 32385 41195 28683 39216, R b42 22464 26732 52263 67992 32385 41260 28618 39184, R b43 22400 26732 52263 68062 32385 41330 28548 39168, R b44 22352 26732 52263 68127 32385 41395 28483 39120, R b45 22272 26732 52263 68202 32385 41470 28408 39120, R b46 22208 26732 52263 68272 32385 41540 28338 39088, R b47 22752 26732 52263 68342 32385 41610 28268 39056]

def r8v3c4 : List Row := [R b48 22736 26732 52263 68342 32385 41610 28268 39024, R b49 22736 26732 52263 68277 32385 41545 28333 39040, R b50 22752 26732 52263 68202 32385 41470 28408 39040, R b51 22752 26732 52263 68132 32385 41400 28478 39056, R b52 22768 26732 52263 68062 32385 41330 28548 39056, R b53 22752 26732 52263 67997 32385 41265 28613 39088, R b54 22752 26732 52263 67932 32385 41200 28678 39104, R b55 22752 26732 52263 67862 32385 41130 28748 39120, R b56 22736 26732 52263 67797 32385 41065 28813 39136, R b57 22720 26732 52263 67737 32385 41005 28873 39168, R b58 22688 26732 52263 67677 32385 40945 28933 39200, R b59 22672 26732 52263 67612 32385 40880 28998 39216]

def r8v3c5 : List Row := [R b60 22640 26732 52263 67552 32385 40820 29058 39248, R b61 22608 26732 52263 67497 32385 40765 29113 39280, R b62 22576 26732 52263 67437 32385 40705 29173 39312, R b63 22864 26732 52263 67382 32385 40650 29228 39360, R b64 22832 26732 52263 67322 32385 40590 29288 39392, R b65 22784 26732 52263 67272 32385 40540 30992 39440, R b66 22720 26732 52263 67217 32385 40485 29393 39488, R b67 22672 26732 52263 67167 32385 40435 29443 39536, R b68 22608 26732 52263 67112 32385 40380 29498 39584, R b69 22560 26732 52263 67067 36416 40335 29543 44347, R b70 21232 26732 52263 67022 32385 40290 32192 39728, R b71 22432 26732 52263 66972 36288 40240 29638 44347]

def r8v3c6 : List Row := [R b72 21200 26732 52263 66927 32385 40195 32192 39888, R b73 22336 26732 52263 66887 36208 40155 29723 44347, R b74 21168 26732 52263 66842 32385 40110 32224 40128, R b75 22272 26732 52263 66802 36128 40070 29808 44347, R b76 21152 26732 52263 66757 32385 40025 32272 40448, R b77 21152 26732 52263 66722 32385 39990 32304 40608, R b78 22288 26732 52263 66687 35984 39955 29923 44347, R b79 22288 26732 52263 66652 35840 39920 29958 44347, R b80 22288 26732 52263 66617 35712 39885 29993 44347, R b81 21792 26732 52263 66587 35616 39855 32448 44347, R b82 22320 26732 52263 66557 35520 39825 30053 44347, R b83 21792 26732 52263 66527 35424 39795 32528 44347]

def r8v3c7 : List Row := [R b84 22352 26732 52263 66497 35344 39765 30113 44347, R b85 21824 26732 52263 66477 35264 39745 32624 44347, R b86 21296 26732 52263 66452 35216 39720 32112 44347, R b87 21328 26732 52263 66432 35152 39700 32144 44347, R b88 21872 26732 52263 66412 35104 39680 30198 44347, R b89 21888 26732 52263 66397 35056 39665 30213 44347, R b90 21920 26732 52263 66382 35040 39650 30228 44347, R b91 21488 26732 52263 66372 34992 39640 32320 44347, R b92 22016 26732 52263 66357 34976 39625 30253 44347, R b93 22064 26732 52263 66352 34960 39620 30258 44347, R b94 22144 26732 52263 66352 34960 39620 30258 44347, R b95 22240 26732 52263 66347 34960 39615 30263 44347]

def r8v3 : List Row := r8v3c0 ++ r8v3c1 ++ r8v3c2 ++ r8v3c3 ++ r8v3c4 ++ r8v3c5 ++ r8v3c6 ++ r8v3c7

theorem st28 : stepRows [bankOf r5v3] r8v2 a28 = r8v3 := by decide +kernel

def a29c0 : List (List GAct) := [[A 1 5 24192 [5,6,10,13,16,14,9,5,3,2,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 63104 [11,13,20,10,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1]], [A 1 5 24096 [4,5,7,12,10,18,11,7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,2], A 2 2 63216 [10,13,21,10,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 1 5 23984 [3,3,3,5,8,12,12,15,8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 2 63360 [8,12,22,11,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 1 5 23904 [2,2,1,1,1,1,2,3,5,9,7,7,11,10,5,7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 6 65696 [6,29,12,9,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2]], [A 1 3 63440 [2,4,9,19,11,16,7,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 8 0 [3,7,10,22,11,7,4,2,2,1,1,1,1,1,1,1,2,2,2]], [A 1 6 65776 [2,4,10,18,12,16,5,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [5,27,14,9,6,3,2,2,2,1,1,1,1,1,2,2,2]], [A 1 5 23680 [2,3,6,23,9,18,7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 8 0 [9,27,12,9,6,3,3,2,2,2,3,3]], [A 1 6 66000 [2,2,5,14,11,10,17,6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [9,27,12,9,6,4,3,2,3,3,3]], [A 1 5 23536 [2,2,3,8,14,5,8,18,7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [11,12,20,11,7,5,4,3,4,4]], [A 1 5 23488 [2,2,2,5,16,7,7,17,8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [12,11,20,11,8,5,4,4,4,2]], [A 1 5 23440 [2,3,3,8,14,4,7,17,8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [13,10,20,11,8,5,4,4,5,1]], [A 1 5 23408 [3,3,4,12,12,6,16,9,6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [13,10,19,11,8,5,4,4,5,2]]]

def a29c1 : List (List GAct) := [[A 1 5 23344 [3,3,3,8,15,3,8,18,6,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [15,9,19,11,8,5,5,5,4]], [A 1 5 23328 [3,3,3,7,16,3,7,18,6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [14,9,19,11,8,6,5,5,4]], [A 1 5 23296 [3,3,3,7,17,3,9,16,5,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [15,8,18,11,8,6,5,5,5]], [A 1 5 23280 [3,3,4,8,16,5,15,10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [14,8,18,11,9,6,5,6,4]], [A 1 5 23264 [3,3,4,7,17,5,16,9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 8 0 [14,6,16,10,10,7,5,5,6,2]], [A 1 5 23248 [3,3,4,7,17,4,13,12,7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 8 0 [14,6,16,10,9,7,6,5,6,2]], [A 1 5 23248 [3,4,4,8,15,4,14,11,7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 8 0 [13,7,15,10,9,8,5,5,6,3]], [A 1 5 23232 [3,4,5,9,13,4,14,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1], A 2 8 0 [10,10,14,10,9,8,6,5,6,3]], [A 1 5 23232 [4,4,5,10,11,4,15,10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3], A 2 8 0 [10,10,14,10,9,8,6,5,7,2]], [A 1 5 23232 [4,4,5,9,12,4,14,11,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3], A 2 8 0 [9,11,13,10,8,7,6,5,6,6]], [A 1 5 23232 [4,4,5,9,12,4,15,10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 8 0 [9,11,12,10,8,7,6,5,5,6,2]], [A 1 5 23248 [4,5,6,13,6,3,12,13,4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 8 0 [9,11,11,10,7,7,6,5,5,6,4]]]

def a29c2 : List (List GAct) := [[A 1 3 63472 [4,5,6,11,8,4,16,9,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2], A 2 8 0 [8,12,10,10,7,6,6,5,5,6,6]], [A 1 5 23264 [4,5,6,11,7,1,3,13,12,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1], A 2 8 0 [10,10,10,9,6,6,6,5,4,4,6,5]], [A 1 5 23280 [4,5,6,10,8,1,3,13,12,3,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3], A 2 8 0 [10,10,10,9,6,5,5,5,4,4,5,6,2]], [A 1 5 23312 [4,5,6,9,8,2,3,14,11,3,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3], A 2 8 0 [9,11,9,8,5,4,4,4,5,4,4,4,5,5]], [A 1 5 23312 [4,5,7,13,5,3,15,10,3,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3], A 2 8 0 [9,11,8,8,4,4,3,3,4,4,4,4,4,5,6]], [A 1 5 23360 [4,5,7,12,6,2,11,14,4,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3], A 2 8 0 [9,11,6,7,5,3,3,2,2,3,3,4,4,3,3,4,5,4]], [A 1 5 23392 [5,6,8,13,2,2,11,14,4,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1], A 2 8 0 [8,12,5,6,5,3,3,2,2,1,1,1,2,2,3,4,3,3,3,4,4,4]], [A 1 5 23424 [5,6,8,13,2,1,6,18,5,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23440 [5,6,8,12,3,1,6,18,5,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23472 [5,6,8,11,4,11,16,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23520 [5,6,8,10,5,5,19,6,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23568 [5,6,9,10,4,3,20,6,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]]]

def a29c3 : List (List GAct) := [[A 1 5 23600 [5,6,5,5,3,2,2,1,1,1,1,1,1,1,2,4,18,5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23648 [5,6,9,11,3,1,4,19,5,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23712 [5,6,9,11,3,1,2,21,5,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23744 [5,5,4,4,4,3,2,2,2,2,1,1,2,4,13,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23792 [5,5,5,4,5,3,3,3,1,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23856 [5,6,5,6,4,4,3,1,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,1]], [A 1 5 23920 [5,6,6,6,5,4,2,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 23984 [5,6,6,7,5,5,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 24032 [5,7,7,7,6,2,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 24112 [5,7,8,8,6,2,3,15,8,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 24176 [6,8,11,9,2,3,5,17,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 24256 [6,8,11,9,2,3,6,16,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]]]

def a29c4 : List (List GAct) := [[A 1 5 24272 [6,8,12,8,3,5,20,3,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2]], [A 1 5 24288 [6,8,12,8,4,7,17,3,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 1 5 24288 [6,9,14,5,6,22,3,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3]], [A 1 5 24304 [7,10,16,6,23,3,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4]], [A 1 5 24304 [7,11,16,9,19,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,1]], [A 1 5 24320 [7,11,16,10,18,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,1]], [A 1 5 24336 [8,13,13,12,16,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5]], [A 1 5 24352 [8,13,13,13,15,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]], [A 1 5 24384 [8,14,12,15,13,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,1]], [A 1 5 24416 [9,15,10,16,12,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,3]], [A 1 5 24448 [9,16,10,27,1,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,2]], [A 1 5 24480 [10,18,13,21,1,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,4]]]

def a29c5 : List (List GAct) := [[A 1 5 24512 [10,18,15,20,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,3]], [A 1 5 24560 [10,19,17,17,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5]], [A 1 5 24608 [11,21,22,9,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,5]], [A 1 5 24656 [11,22,30,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,4]], [A 1 5 24688 [11,23,29,5,2,1,1,1,1,1,1,1,1,1,2,2,3,5,5], A 2 0 38576 [18,21,8,2,1,1,1,1,2,3,3,3,4,5,8]], [A 1 5 24752 [12,22,30,5,1,1,1,1,1,1,1,1,1,1,2,2,3,5,5], A 2 0 38544 [18,21,8,2,1,1,1,1,1,2,3,3,3,3,5,8]], [A 1 5 24800 [12,22,30,5,1,1,1,1,1,1,1,1,1,1,2,2,3,5,5], A 2 0 38512 [17,22,8,2,1,1,1,1,1,1,2,2,2,3,3,4,7,3]], [A 1 5 24864 [13,21,30,5,1,1,1,1,1,1,1,1,1,2,2,3,5,6], A 2 0 38464 [17,22,9,2,1,1,1,1,1,1,2,2,2,2,2,3,5,7]], [A 1 5 24912 [13,21,30,6,1,1,1,1,1,1,1,1,2,2,3,5,6], A 2 0 38432 [17,23,9,2,1,1,1,1,1,1,2,2,2,2,2,3,5,6]], [A 1 5 24976 [14,20,30,6,1,1,1,1,1,1,1,1,2,3,4,6,3], A 2 0 38400 [16,23,10,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,5,5]], [A 1 5 25040 [14,20,30,6,2,1,1,1,1,1,1,2,3,4,6,3], A 2 0 38368 [15,24,10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,7]], [A 1 5 25088 [14,20,30,7,2,1,1,1,1,1,2,3,4,6,3], A 2 0 38288 [15,26,10,3,2,1,1,1,1,1,1,1,1,1,1,1,2,3,5,4]]]

def a29c6 : List (List GAct) := [[A 1 5 25120 [14,20,30,7,2,1,1,1,1,1,2,3,4,6,3], A 2 0 38192 [15,28,9,3,2,2,1,1,1,1,1,1,1,1,2,3,5,4]], [A 0 2 60432 [11,13,11,19,8,4,2,1,1,1,1,2,4,3,4,6,5], A 1 5 25168 [15,19,30,7,3,1,1,1,1,1,2,3,5,7], A 1 6 63024 [26,22,16,6,2,1,2,1,2,5,11,2], A 2 0 38112 [16,30,8,3,2,1,1,1,1,1,1,1,2,2,4,7]], [A 0 2 60352 [10,12,11,19,9,4,2,2,1,1,1,1,2,3,2,3,4,6,3], A 1 5 25168 [15,19,29,8,3,1,1,1,1,1,2,3,4,7,1], A 1 6 63040 [25,20,18,7,2,1,1,1,1,1,1,3,7,8], A 2 0 38080 [16,30,8,4,2,1,1,1,1,1,1,1,2,3,5,4]], [A 0 2 60224 [10,12,11,18,10,4,3,2,1,1,1,1,2,2,1,2,3,4,6,2], A 1 5 25216 [15,19,29,9,3,1,1,1,1,1,2,3,5,6], A 1 6 62992 [23,18,22,7,2,1,1,1,2,1,2,5,11], A 2 0 38016 [16,32,8,4,2,1,1,1,1,1,2,3,5,4]], [A 0 2 60144 [9,12,11,18,10,5,3,2,1,1,1,1,1,2,1,1,1,2,3,4,6,1], A 1 5 25232 [15,19,29,9,3,2,1,1,1,2,3,5,6], A 1 6 63008 [22,19,22,7,2,1,1,1,1,1,1,1,2,6,9]], [A 0 2 60064 [9,12,11,18,10,5,3,2,2,1,1,1,2,2,1,1,2,3,4,6], A 1 5 25232 [15,19,29,9,3,2,1,1,1,1,2,3,5,5], A 1 6 62992 [21,20,22,7,3,1,1,1,1,2,5,12]], [A 0 2 60048 [9,12,11,18,10,6,3,2,2,2,1,1,2,1,1,1,2,3,4,5], A 1 5 25232 [15,19,28,7,5,3,1,1,1,1,1,2,3,6,3], A 1 6 63040 [21,20,22,7,3,2,1,1,1,2,6,10]], [A 0 2 60000 [9,12,11,18,11,5,4,3,2,2,1,1,2,1,1,2,3,4,4], A 1 5 25232 [15,19,28,7,6,2,1,1,1,1,1,1,2,4,7], A 1 6 63056 [20,19,24,7,3,2,1,1,1,1,3,10,4]], [A 0 2 60000 [9,11,12,17,11,6,4,3,2,2,1,1,1,2,1,1,2,3,5,2], A 1 5 25216 [14,20,28,7,6,2,1,1,1,1,1,1,1,2,4,6], A 1 6 63088 [20,19,24,8,3,2,1,1,1,2,7,8]], [A 0 2 60016 [8,11,12,17,12,6,4,3,2,2,1,1,1,1,2,1,1,2,3,5,1], A 1 5 25200 [14,20,28,7,6,3,1,1,1,1,1,1,2,3,6,1], A 1 6 63152 [20,19,24,8,3,2,2,1,1,2,7,7]], [A 0 2 60032 [8,11,12,17,12,6,4,3,3,2,1,1,1,1,2,1,1,2,3,5], A 1 5 25184 [14,20,28,8,6,3,1,1,1,1,1,1,2,4,5], A 1 6 63232 [20,19,24,8,3,2,2,1,1,1,3,11,1]], [A 0 2 60032 [8,11,12,17,12,6,4,3,3,2,1,1,1,1,1,2,2,2,3,4], A 1 5 25152 [13,21,28,8,6,3,1,1,1,1,1,1,1,2,4,4], A 1 6 63312 [20,19,24,8,4,2,1,1,1,1,1,3,11]]]

def a29c7 : List (List GAct) := [[A 0 2 60064 [8,11,12,16,13,6,4,3,3,2,2,1,1,1,2,3,2,4,2], A 1 5 25136 [13,21,28,8,7,3,1,1,1,1,1,1,2,3,5], A 1 6 63408 [20,19,24,8,4,2,2,1,1,1,1,3,10]], [A 1 3 64864 [13,21,28,8,7,3,2,1,1,1,1,2,3,5], A 1 6 63520 [21,19,23,8,4,2,2,1,1,1,1,1,4,8]], [A 1 5 25072 [13,21,27,9,7,3,2,1,1,1,1,2,3,5], A 1 0 37008 [23,18,22,8,4,2,2,1,1,1,1,1,1,4,7]], [A 1 5 25024 [12,22,26,10,7,4,2,1,1,1,1,1,2,4,2], A 1 0 37184 [26,20,18,7,4,2,2,1,1,1,1,1,1,1,4,6]], [A 1 5 24960 [12,22,26,10,7,4,2,1,1,1,1,1,2,4,2], A 1 0 37360 [29,26,11,6,4,2,2,1,1,1,1,1,1,1,3,6]], [A 1 5 24928 [12,22,25,11,7,4,2,2,1,1,1,2,4,2], A 1 0 37520 [30,25,11,6,4,2,2,1,1,1,1,1,1,1,1,4,4]], [A 1 5 24832 [11,23,24,11,8,4,2,2,1,1,1,1,1,3,3]], [A 1 5 24752 [10,24,23,12,8,4,2,2,1,1,1,1,1,2,4]], [A 1 5 24640 [9,25,21,13,8,4,3,2,1,1,1,1,1,1,2,3]], [A 1 5 24544 [8,26,20,13,8,5,3,2,1,1,1,1,1,1,1,3,1]], [A 1 5 24432 [7,22,16,17,8,7,4,2,2,1,1,1,1,1,1,1,2,2]], [A 1 5 24304 [6,16,12,17,14,9,5,3,2,1,1,1,1,1,1,1,1,1,2,1]]]

def a29 : List (List GAct) := a29c0 ++ a29c1 ++ a29c2 ++ a29c3 ++ a29c4 ++ a29c5 ++ a29c6 ++ a29c7

def r10v3c0 : List Row := [R b0 33664 39610 63104 66342 19878 24192 59984 69732, R b1 33744 39620 63216 66352 19878 24096 60032 69742, R b2 33728 39620 63360 66352 19878 23984 59968 69742, R b3 33648 39630 54032 66362 19878 23904 65696 69752, R b31 32385 40595 60368 67327 20800 23424 55653 70717, R b32 32385 40645 60384 67377 20848 23440 55653 70767, R b33 32385 40700 60400 67432 20880 23472 55653 70822, R b34 32385 40760 60384 67492 20896 23520 55653 70882, R b35 32385 40820 60368 67552 20912 23568 55653 70942, R b36 33248 40875 55584 67607 20928 23600 55653 70997, R b37 32385 40940 60320 67672 20928 23648 55653 71062, R b38 32385 41005 60256 67737 20912 23712 55653 71127]

def r10v3c1 : List Row := [R b39 32385 41065 52263 67797 19878 23744 57200 70160, R b40 32385 41125 52263 67857 19878 23792 57264 70240, R b41 32385 41195 52263 67927 19878 23856 57312 70368, R b42 32385 41260 52263 67992 19878 23920 57376 70464, R b43 32385 41330 52263 68062 19878 23984 57424 70608, R b44 32385 41395 52263 68127 19878 24032 57488 70720, R b45 32385 41470 52263 68202 19878 24112 57520 70896, R b46 34544 41540 57168 68272 19878 24176 55653 71040, R b47 33248 41610 57072 68342 19878 24256 61936 71216, R b48 33232 41610 56992 68342 19878 24272 61968 71216, R b49 33200 41545 56896 68277 19878 24288 61824 71667, R b50 33168 41470 56800 68202 19878 24288 61600 71592]

def r10v3c2 : List Row := [R b51 38000 41400 52263 68132 19878 24304 55653 71522, R b52 37968 41330 52263 68062 19878 24304 55653 71452, R b53 37904 41265 52263 67997 19878 24320 55653 71387, R b54 37840 41200 52263 67932 19878 24336 55653 71322, R b55 37776 41130 52263 67862 19878 24352 55653 71252, R b56 37712 41065 52263 67797 19878 24384 55653 71187, R b57 37648 41005 52263 67737 19878 24416 55653 71127, R b58 37568 40945 52263 67677 19878 24448 55653 71067, R b59 37520 40880 52263 67612 19878 24480 55653 71002, R b60 37440 40820 52263 67552 19878 24512 55653 70942, R b61 37392 40765 52263 67497 19878 24560 55653 70887, R b62 37328 40705 52263 67437 19878 24608 55653 70827]

def r10v3c3 : List Row := [R b63 37264 40650 52263 67382 19878 24656 55653 70772, R b64 38576 40590 52263 67322 19878 24688 55653 70712, R b65 38544 40540 52263 66384 19878 24752 55653 70662, R b66 38512 40485 52263 66384 19878 24800 55653 70607, R b67 38464 40435 52263 66384 19878 24864 55653 70557, R b68 38432 40380 52263 66384 19878 24912 55653 70502, R b69 38400 40335 52263 66400 19878 24976 55872 70457, R b70 38368 40290 52263 66416 19878 25040 55824 70412, R b71 38288 40240 52263 66416 19878 25088 55653 70362, R b72 38192 40195 52263 66432 19878 25120 55653 70317, R b73 38112 40155 60432 66448 19878 25168 63024 70277, R b74 38080 40110 60352 66432 19878 25168 63040 70232]

def r10v3c4 : List Row := [R b75 38016 40070 60224 66464 19878 25216 62992 70192, R b76 36272 40025 60144 66464 19878 25232 63008 70147, R b77 36224 39990 60064 66464 19878 25232 62992 69504, R b78 36192 39955 60048 66464 19878 25232 63040 69536, R b79 36144 39920 60000 66480 19878 25232 63056 69600, R b80 36112 39885 60000 66480 19878 25216 63088 69648, R b81 36096 39855 60016 66480 20176 25200 63152 69977, R b82 36080 39825 60032 66480 20128 25184 63232 69947, R b83 36064 39795 60032 66527 20064 25152 63312 69917, R b84 36048 39765 60064 66497 20016 25136 63408 69887, R b85 36048 39745 60160 64864 19936 26732 63520 69867, R b86 37008 39720 60352 66452 19920 25072 55653 69842]

def r10v3c5 : List Row := [R b87 37184 39700 60544 66432 19878 25024 55653 69822, R b88 37360 39680 60736 66412 19878 24960 56256 69802, R b89 37520 39665 60912 66397 19878 24928 55653 69787, R b90 36176 39650 52263 66382 19878 24832 56384 69772, R b91 36240 39640 52263 66372 19878 24752 55653 69762, R b92 36336 39625 52263 66357 19878 24640 56528 69747, R b93 36400 39620 52263 66352 19878 24544 55653 69742, R b94 36496 39620 52263 66352 19878 24432 55653 69742, R b95 36576 39615 52263 66347 19878 24304 56816 69737]

def r10v3 : List Row := r10v3c0 ++ r10v3c1 ++ r10v3c2 ++ r10v3c3 ++ r10v3c4 ++ r10v3c5

theorem st29 : stepRows [bankOf r6v3, bankOf r12v2, bankOf r16v2] r10v2 a29 = r10v3 := by decide +kernel

def a30c0 : List (List GAct) := [[A 0 8 0 [2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4]], [], [], [], [], [], [], [], [], [], [], []]

def a30c1 : List (List GAct) := [[], [], [], [], [], [], [A 0 6 43632 [9,4,1,1,1,1,1,1,1,2,3,5,1]], [A 0 6 43616 [9,4,2,1,1,1,1,1,1,2,3,5]], [A 0 6 43568 [10,4,2,1,1,1,1,1,2,3,5]], [A 0 6 43568 [10,4,2,1,1,1,1,1,1,2,3,4]], [A 0 3 44032 [10,4,3,1,1,1,1,1,1,2,4,2]], [A 0 5 25232 [11,4,2,1,1,1,1,1,1,2,3,3]]]

def a30c2 : List (List GAct) := [[A 0 5 25216 [11,5,2,1,1,1,1,1,2,2,4]], [A 0 6 43648 [11,5,2,2,1,1,1,1,1,2,3,1]], [A 0 3 43920 [11,5,3,2,1,1,1,1,2,3,1]], [A 0 5 25072 [12,5,3,1,1,1,1,1,1,2,3]], [A 0 5 25024 [12,5,3,2,1,1,1,1,2,3]], [A 0 6 43840 [12,5,3,2,1,1,1,1,1,2,2]], [A 0 3 43696 [12,5,3,2,1,1,1,1,1,1,2,1]], [A 0 6 44000 [12,5,3,2,2,1,1,1,1,1,1,1]], [A 0 6 44112 [12,6,3,2,1,1,1,1,1,1,1,1]]]

def a30 : List (List GAct) := a30c0 ++ a30c1 ++ a30c2

def r13v3c0 : List Row := [R b64 18800 23305 42105 43008 23305 26705 42095 50000, R b65 18800 23305 42105 43136 23305 26705 42095 50000, R b66 18800 23305 42105 43296 23305 26705 42095 50000, R b67 18800 23305 42105 43504 23305 26705 44768 46288, R b68 18800 23305 42105 43696 23305 26705 44576 46336, R b69 18800 19696 42105 43888 23305 26705 44368 50000, R b70 18800 19776 42105 43440 23305 26705 42095 50000, R b71 18800 19840 42105 44240 23305 24800 42095 50000, R b72 18800 19904 42105 44384 23305 24928 42095 50000, R b73 18800 19984 42105 44528 23305 25088 42095 50000, R b74 18800 20064 42105 44608 23305 25120 42095 50000, R b75 18800 20144 42105 44736 23305 25280 42095 50000]

def r13v3c1 : List Row := [R b76 18800 20208 42105 44816 23305 25344 42095 50000, R b77 18800 20304 42105 44896 23305 25408 42095 50000, R b78 18800 20384 42105 44944 23305 25424 42095 50000, R b79 18800 20480 42105 45024 23305 25504 42095 50000, R b80 18800 20576 42105 45072 23305 25520 42095 50000, R b81 18800 20672 42105 45120 23305 25552 43632 50000, R b82 18800 20768 42105 45136 23305 25552 43616 50000, R b83 18800 20848 42105 45184 23305 25600 43568 50000, R b84 18800 20944 42105 45200 23305 25584 43568 50000, R b85 18800 21040 42105 44032 23305 25616 42095 50000, R b86 18800 21120 42105 45216 23305 25232 42095 50000, R b87 18800 21216 42105 45216 23305 25216 42095 50000]

def r13v3c2 : List Row := [R b88 18800 21312 42105 44320 23305 26705 43648 50000, R b89 18800 21408 42105 43920 23305 25504 42095 50000, R b90 18800 21488 42105 45216 23305 25072 42095 50000, R b91 18800 21584 42105 45216 23305 25024 42095 48272, R b92 18800 21680 42105 45216 23305 25344 43840 50000, R b93 18800 21760 42105 43696 23305 25280 42095 48448, R b94 18800 21760 42105 45184 23305 26705 44000 48448, R b95 18800 21760 42105 45184 23305 26705 44112 48448]

def r13v3 : List Row := r13v3c0 ++ r13v3c1 ++ r13v3c2

theorem st30 : stepRows [bankOf r15v2] r13v2 a30 = r13v3 := by decide +kernel

def a31c0 : List (List GAct) := [[], [], [A 0 5 31312 [14,23,8,2,2,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,4,7,10,3]], [A 0 5 31280 [14,22,9,2,2,1,2,2,2,2,2,1,1,1,2,1,1,1,1,1,1,2,4,7,10,2]], [A 0 5 31296 [14,22,9,2,3,2,3,3,2,2,1,2,2,1,1,1,1,2,3,6,8,6], A 0 6 45200 [15,22,8,2,2,2,2,3,3,2,2,2,2,1,1,1,1,2,4,7,10,2]], [A 0 5 31264 [13,22,10,2,3,2,3,3,3,2,3,1,1,1,1,1,1,1,2,4,7,9,1], A 0 6 45184 [15,22,8,2,3,3,3,3,3,2,2,1,1,1,1,1,2,2,4,7,10]], [A 0 5 31264 [13,22,10,2,3,3,4,3,3,3,2,1,1,1,1,1,1,2,4,6,9,1], A 0 6 45168 [15,22,8,2,3,3,3,4,3,3,2,1,1,1,1,1,2,4,7,10]], [A 0 5 31264 [13,22,10,3,3,4,4,4,4,2,1,1,1,1,1,2,4,6,9,1], A 0 6 45136 [15,22,8,3,3,4,4,4,3,2,1,1,1,1,1,2,3,6,9,3]], [A 0 5 31248 [12,22,11,3,4,5,4,4,3,2,1,1,1,1,1,2,3,6,8,2], A 0 6 45120 [15,21,9,3,3,4,5,3,3,2,2,1,1,1,1,2,3,6,9,2]], [A 0 5 31216 [12,21,11,4,4,5,5,4,3,2,1,1,1,1,1,2,3,5,8,2], A 0 6 45120 [14,21,10,3,4,5,4,3,3,2,1,1,1,1,1,1,2,3,6,9,1]], [A 0 5 31216 [12,21,11,4,5,5,5,4,3,2,1,1,1,1,2,3,5,7,3], A 0 6 45088 [14,21,10,4,5,5,4,4,3,1,1,1,1,1,1,2,4,6,8]], [A 0 5 31184 [11,21,12,4,5,6,5,4,3,2,1,1,1,1,2,3,4,6,4], A 0 6 45104 [14,21,10,4,5,5,4,4,3,2,1,1,1,1,2,3,5,8,2]]]

def a31c1 : List (List GAct) := [[A 0 5 31184 [11,21,12,5,6,7,5,4,2,1,1,1,1,2,3,4,6,4], A 0 6 45072 [14,21,10,5,6,5,4,4,2,2,1,1,1,2,3,5,8,2]], [A 0 5 31120 [10,20,13,5,5,6,6,4,3,2,1,1,1,1,1,2,3,4,7,1], A 0 6 45152 [13,20,11,5,6,5,4,4,3,2,1,1,1,1,1,2,4,5,7]], [A 0 5 31088 [10,19,14,5,6,7,5,4,3,2,1,1,1,1,1,2,3,3,6,2], A 0 6 45152 [13,20,12,5,5,5,4,4,3,2,1,1,1,1,1,1,2,4,5,6]], [A 0 5 31072 [9,19,14,6,7,7,5,4,3,2,1,1,1,1,2,3,3,5,3], A 0 6 45184 [12,20,12,6,5,5,4,4,3,2,2,1,1,1,1,2,4,4,7]], [A 0 5 31040 [9,18,15,6,7,7,5,4,3,2,1,1,1,1,1,2,3,3,5,2], A 0 6 45216 [11,19,13,7,5,5,4,4,3,2,2,1,1,1,1,1,2,4,4,6]], [A 0 6 45280 [10,18,14,7,5,5,4,4,3,3,2,1,1,1,1,1,1,2,3,3,6,1]], [A 0 6 45344 [10,17,14,7,5,4,4,4,4,3,2,2,1,1,1,1,1,1,2,2,1,3,6]]]

def a31 : List (List GAct) := a31c0 ++ a31c1

def r15v3c0 : List Row := [R b65 26512 26705 58048 59090 27800 31456 45200 48905, R b66 26592 26705 57904 59090 27800 31424 37520 48905, R b67 26512 26705 47705 59090 27800 31312 37520 45712, R b68 26464 26705 57488 59090 27800 31280 37520 48905, R b69 26384 26705 47705 59090 30608 31296 45200 48905, R b70 26320 26705 57120 58416 27800 31264 45184 48905, R b71 26256 26705 56944 59090 27800 31264 45168 48905, R b72 26192 26705 56816 59090 27800 31264 45136 48905, R b73 26112 26705 56672 59090 27800 31248 45120 48905, R b74 26064 26705 56592 59090 27800 31216 45120 48905, R b75 25984 26705 56448 59090 27800 31216 45088 48905, R b76 25936 26705 56384 59090 27800 31184 45104 48905]

def r15v3c1 : List Row := [R b77 25872 26705 56304 59090 27800 31184 45072 48905, R b78 25856 26705 56240 59090 27800 31120 45152 48905, R b79 25792 26705 56176 59090 27800 31088 45152 48905, R b80 25776 26705 56112 59090 27800 31072 45184 48905, R b81 25744 26705 56080 59090 27800 31040 45216 48905, R b82 25728 26705 56048 58336 27800 31280 45280 48905, R b83 25712 26705 56016 58320 27800 31232 45344 48905, R b84 25040 26705 56000 58288 27800 31216 45008 48905, R b85 24944 26705 55984 58256 27800 31184 45088 48905, R b86 24880 26705 55984 58192 27800 31120 45184 48905, R b87 24800 26705 55984 58176 27800 31088 45248 48905, R b88 24736 26705 55968 58112 27800 31040 45344 48905]

def r15v3c2 : List Row := [R b89 24656 26705 55968 58080 27800 30992 45424 48905, R b90 24624 26705 55968 58016 27800 30928 45536 48905, R b91 24544 26705 55968 57952 27800 30864 45632 48905, R b92 25856 26705 55968 57872 27800 30800 38944 48905, R b93 25920 26705 55984 57808 27800 30704 39008 48905, R b94 24480 26705 56016 57712 27800 31632 45984 48905, R b95 24496 26705 56016 57600 27800 31616 46112 48905]

def r15v3 : List Row := r15v3c0 ++ r15v3c1 ++ r15v3c2

theorem st31 : stepRows [bankOf r8v3] r15v2 a31 = r15v3 := by decide +kernel

def a32c0 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a32c1 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a32c2 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a32c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a32c4 : List (List GAct) := [[], [], [], [], [], [], [A 1 0 29552 [1,1,1,1,13,7,5,3], A 2 6 57712 [1,1,1,1,1,1,1,2,4,7,11]], [A 1 0 29616 [1,1,1,1,1,12,6,4,4,1], A 2 6 57760 [2,1,1,1,1,1,1,2,4,7,10]], [A 0 3 53296 [4,11,5,4,3,3,3,2,2,2,1,1,1,1,1,2,5,12,6], A 1 0 29664 [1,1,1,1,1,1,10,4,4,4,3,1], A 2 5 22368 [3,2,1,1,1,1,1,2,3,4,7,5], A 2 6 57792 [2,2,1,1,1,1,1,2,4,7,9]], [A 0 3 53296 [4,11,5,4,3,3,3,3,2,2,1,1,1,1,2,4,10,9], A 1 0 29728 [1,1,1,1,1,1,1,8,3,3,3,3,2,2,1], A 2 5 22384 [3,2,2,1,1,1,1,2,4,5,8,1], A 2 6 57824 [3,2,1,1,1,1,1,2,4,7,8]], [A 0 3 53264 [4,10,5,4,3,3,3,3,2,2,2,1,1,1,1,2,5,13,4], A 1 0 29776 [1,1,1,1,1,1,1,8,2,2,2,2,2,2,1,2,2], A 2 5 22384 [4,2,1,1,1,1,1,2,3,4,7,4], A 2 6 57856 [3,2,1,1,1,1,1,1,2,4,7,7]], [A 0 3 53216 [4,10,5,4,3,3,3,3,3,2,2,1,1,1,1,2,4,11,6], A 1 0 29824 [1,1,1,1,1,1,1,1,6,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22368 [4,2,1,1,1,1,1,1,1,3,3,5,7], A 2 6 57904 [4,2,1,1,1,1,1,1,2,4,7,6]]]

def a32c5 : List (List GAct) := [[A 0 3 53200 [4,10,5,3,3,3,3,3,3,2,2,2,1,1,1,1,2,5,15], A 1 0 29776 [3,2,2,2,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22368 [5,2,1,1,1,1,1,1,2,3,4,7,2], A 2 6 57888 [4,2,1,1,1,1,1,1,1,3,4,8,3]], [A 0 3 53120 [4,10,5,3,2,2,3,3,3,3,2,2,1,1,1,1,1,1,1,3,9,8], A 1 0 29712 [4,3,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22352 [5,3,1,1,1,1,1,2,2,3,6,5], A 2 6 57856 [4,3,1,1,1,1,1,1,3,4,8,3]], [A 0 3 53088 [4,9,5,3,2,2,3,3,3,3,3,2,2,1,1,1,1,1,2,6,12], A 1 0 29632 [6,8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22336 [5,3,2,1,1,1,1,2,3,4,7,1], A 2 6 57808 [5,3,1,1,1,1,1,3,3,6,6]], [A 0 3 53008 [4,9,5,2,2,2,2,2,3,3,3,2,2,2,1,1,1,1,1,1,1,2,6,11], A 1 0 29568 [7,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22320 [6,3,2,1,1,2,2,2,4,7,1], A 2 6 57808 [5,3,2,1,1,1,2,3,4,9]], [A 0 3 52944 [4,9,5,2,2,2,2,2,3,3,3,3,2,2,1,1,1,1,1,1,1,2,7,9], A 1 0 29472 [9,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22288 [6,3,2,1,1,1,2,1,2,3,6,3], A 2 6 57776 [5,3,2,1,1,1,2,2,2,5,7]], [A 0 3 52848 [4,9,5,2,2,2,2,2,3,3,3,3,2,2,2,1,1,1,1,1,1,3,9,5], A 1 0 29392 [10,6,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1], A 2 5 22208 [6,3,2,1,1,1,1,1,1,1,1,2,4,6], A 2 6 57824 [5,3,2,1,1,1,1,1,2,2,3,7,2]], [A 0 3 52736 [4,8,5,3,2,1,2,2,2,2,3,3,3,2,2,2,1,1,1,1,1,1,1,3,10,3], A 1 6 57952 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,5,4]], [A 0 3 52608 [4,8,5,3,2,1,2,2,2,2,2,3,2,2,2,2,2,1,1,1,1,1,1,1,1,3,10,2], A 1 6 58336 [1,1,1,1,1,1,1,1,1,1,2,2,7,3,3,3,2]], [A 0 3 52480 [4,8,5,2,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,7,5], A 1 6 58720 [1,1,1,1,1,1,1,2,2,2,3,3,2,1,1,1,1,1,1,1,2,2]], [A 0 3 52352 [4,8,5,2,1,1,1,1,1,2,2,2,2,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,3,10], A 1 6 58768 [2,2,2,3,3,4,2,3,1,1,1,1,1,1,1,1,1,1,1]]]

def a32 : List (List GAct) := a32c0 ++ a32c1 ++ a32c2 ++ a32c3 ++ a32c4 ++ a32c5

def r16v3c0 : List Row := [R b0 26496 32385 49824 57344 19905 26705 58752 62480, R b1 26480 32385 49888 57296 19905 26705 58848 62480, R b2 26528 32385 50000 57312 19905 26705 58992 62480, R b3 26592 32385 50128 57344 19905 26705 59104 62480, R b4 26656 32385 50256 57328 19905 26705 59232 62480, R b5 26720 32385 50368 57376 19905 26705 59344 62480, R b6 26832 32385 50480 59090 19905 24944 59440 62480, R b7 26944 32385 50592 59090 19905 26705 59552 62480, R b8 27072 32385 50704 59090 19905 26705 59648 62480, R b9 27152 32385 50800 59090 19905 26705 59728 62480, R b10 27248 32385 50896 59090 19905 26705 59808 62480, R b11 27344 32385 50992 59090 19905 26705 59888 62480]

def r16v3c1 : List Row := [R b12 27472 32385 51072 59090 19905 26705 59968 62480, R b13 27552 32385 51120 59090 19905 26705 60016 62480, R b14 27648 32385 51184 59090 19905 26705 60080 62480, R b15 27744 32385 51248 59090 19905 26705 60128 62480, R b16 27840 32385 51312 59090 19905 26705 60192 62480, R b17 27920 31344 51392 59090 19905 26705 60240 62480, R b18 28016 31216 51488 59090 19905 26705 60288 62480, R b19 28096 31104 51584 59090 19905 26705 60352 62480, R b35 30640 32385 50720 59090 19905 26705 59040 62480, R b36 30656 32385 50672 59090 19905 26705 59040 62480, R b37 30656 32385 50624 59090 19905 26705 59040 62480, R b38 30608 32385 50560 59090 19905 26705 58928 62480]

def r16v3c2 : List Row := [R b39 30560 32385 50496 59090 19905 26705 58832 62480, R b40 30528 32385 50448 59090 19905 26705 58736 62480, R b41 30464 32385 50384 59090 19905 26705 58624 62480, R b42 30416 32385 50320 59090 19905 26705 58512 62480, R b43 30368 32385 50256 59090 19905 26705 58384 62480, R b44 30304 31840 50192 59090 19905 26705 58272 62480, R b45 30240 31840 50128 59090 19905 26705 58144 62480, R b46 30176 31808 50064 59090 19905 26705 58016 62480, R b47 30112 31728 49984 59090 19905 26705 57888 62480, R b48 30048 31728 49920 59090 19905 26705 57760 62480, R b49 29984 31792 49856 59090 19905 22416 57632 61744, R b50 29920 31824 49792 59090 19905 22448 57488 62480]

def r16v3c3 : List Row := [R b51 29840 31840 49760 59090 19905 22496 57376 61600, R b52 29792 31840 49712 59090 19905 22512 57264 61536, R b53 29760 31840 49664 59090 19905 22528 57168 61472, R b54 29680 31856 51104 59090 19905 22576 57072 61408, R b55 29632 31840 51024 59090 19905 22592 56976 61328, R b56 29584 31840 50960 59090 19905 22624 56896 61264, R b57 29504 31840 50896 59090 19905 22656 58048 61216, R b58 29440 31824 50816 59090 19905 22688 57936 61152, R b59 29376 31808 50736 59090 19905 22720 57824 61088, R b60 29312 31792 50672 59090 19905 22736 57696 61024, R b61 29232 31792 50640 59090 19905 22784 57568 60976, R b62 29168 31776 50592 54128 19905 22416 57440 60912]

def r16v3c4 : List Row := [R b63 29152 31760 50592 54128 19905 22480 57360 60864, R b64 29152 31728 50560 54096 19905 22496 57328 60800, R b65 29168 31712 50528 54096 19905 22544 57344 60752, R b66 29216 31696 50464 54080 19905 22560 57360 60704, R b67 29232 31664 50368 54080 19905 22608 57376 60656, R b68 29264 31632 50304 54048 19905 22624 57376 60592, R b69 29552 31616 50240 54064 19905 22656 57712 60560, R b70 29616 31584 50192 54048 19905 22688 57760 60512, R b71 29664 31568 50112 53296 19905 22368 57792 60464, R b72 29728 31552 50032 53296 19905 22384 57824 60416, R b73 29776 31552 49952 53264 19905 22384 57856 60384, R b74 29824 31536 49888 53216 19905 22368 57904 60336]

def r16v3c5 : List Row := [R b75 29776 31536 49808 53200 19905 22368 57888 60320, R b76 29712 31552 49760 53120 19905 22352 57856 60368, R b77 29632 31584 49712 53088 19905 22336 57808 60432, R b78 29568 31584 49680 53008 19905 22320 57808 60464, R b79 29472 31616 49616 52944 19905 22288 57776 60528, R b80 29392 31616 49568 52848 19905 22208 57824 60560, R b81 28896 31744 49488 52736 19905 22848 57952 60592, R b82 28848 31904 49472 52608 19905 22800 58336 60624, R b83 28800 32032 49408 52480 19905 22768 58720 60672, R b84 28752 32112 49408 52352 19905 22720 58768 60688, R b85 28688 32240 49392 53824 19905 22672 57536 60720, R b86 28672 32272 49408 53728 19905 22592 57616 60736]

def r16v3c6 : List Row := [R b87 28624 32304 49424 53680 19905 22528 57696 60768, R b88 28688 32352 49440 53552 19905 22416 57808 60752, R b89 28768 32385 49440 53488 19905 25360 57936 62480, R b90 28784 32385 49488 53376 19905 25424 58032 62480, R b91 23305 32385 49504 53360 19905 25440 58128 62480, R b92 23305 31632 49536 57664 19905 25408 58256 60720, R b93 26512 32385 49584 57600 19905 25376 58368 62480, R b94 26512 32385 49680 57504 19905 25344 58496 62480, R b95 26496 32385 49728 57440 19905 26705 58624 62480]

def r16v3 : List Row := r16v3c0 ++ r16v3c1 ++ r16v3c2 ++ r16v3c3 ++ r16v3c4 ++ r16v3c5 ++ r16v3c6

theorem st32 : stepRows [bankOf r10v3, bankOf r13v3, bankOf r15v3] r16v2 a32 = r16v3 := by decide +kernel

def a33c0 : List (List GAct) := [[A 0 4 15056 [1,1,1,1,2,2,3,5,7,9,11,11,12,12,9,5,2,2]], [A 0 0 38160 [2,1,1,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,7,7,9,11,10,6,1]], [A 0 4 15008 [1,1,1,1,1,1,1,2,3,4,6,8,10,9,9,13,12,7,4,2]], [A 0 0 38224 [3,2,1,1,1,1,2,2,2,3,3,4,5,5,6,6,8,10,13,11,6,1]], [A 0 4 14928 [2,1,1,1,1,1,1,2,3,4,6,8,10,8,9,12,11,9,5,1]], [A 0 4 14912 [2,1,1,1,1,1,1,1,1,2,3,4,6,9,8,7,9,12,11,9,5,1]], [A 0 4 14880 [2,2,1,1,1,1,1,1,1,2,3,5,7,9,7,7,10,13,12,7,3]], [A 0 4 14848 [3,2,1,1,1,1,1,1,2,3,4,6,8,8,6,8,13,13,9,5]], [A 0 2 54080 [4,3,2,1,1,1,1,1,2,2,3,4,5,6,7,7,10,15,14,7]], [A 0 2 54032 [5,3,2,1,1,1,1,1,2,2,3,4,5,6,7,7,11,16,13,5]], [A 0 2 54000 [5,3,2,1,1,1,1,1,2,2,3,4,5,6,6,5,7,13,16,11,1]], [A 0 2 53936 [6,3,2,1,1,1,1,1,2,2,3,4,5,6,6,6,10,16,15,5]]]

def a33c1 : List (List GAct) := [[A 0 2 53904 [6,3,2,2,1,1,1,1,2,2,3,4,5,7,5,6,11,17,14,3]], [A 0 2 53872 [6,4,2,2,1,1,1,1,2,2,3,4,5,6,5,5,9,16,16,5]], [A 0 4 14640 [5,3,2,2,1,1,1,1,1,1,2,3,4,5,6,5,4,6,12,17,11,3]], [A 0 4 14624 [6,3,2,2,1,1,1,1,1,1,2,3,4,5,5,5,4,6,13,18,10,2]], [A 0 4 14624 [6,4,2,2,1,1,1,1,1,1,2,3,4,5,5,4,3,5,10,17,13,5]], [A 0 4 14576 [6,4,3,2,1,1,1,1,1,1,2,3,4,4,5,4,3,4,9,17,14,6]], [A 0 4 14576 [6,4,3,2,1,1,1,1,1,1,1,2,3,3,4,4,4,3,2,5,12,19,11,2]], [A 0 4 14544 [6,5,3,2,1,1,1,1,1,1,1,2,2,3,4,4,4,3,2,5,12,19,11,2]], [A 0 4 14544 [7,5,3,2,1,1,1,1,1,1,1,2,2,3,3,4,4,3,2,4,11,19,12,3]], [A 0 4 14512 [7,5,3,2,2,1,1,1,1,1,1,1,2,3,3,3,3,3,3,3,7,17,15,8]], [A 0 4 14512 [7,5,4,2,2,1,1,1,1,1,1,1,2,2,3,3,3,3,2,2,4,11,19,12,3]], [A 0 4 14496 [7,5,4,3,2,1,1,1,1,1,1,1,2,2,3,3,3,3,2,2,5,14,17,11,1]]]

def a33c2 : List (List GAct) := [[A 0 4 14496 [7,6,4,3,2,1,1,1,1,1,1,1,2,2,2,3,3,2,2,2,4,12,19,12,2]], [A 0 4 14480 [7,6,4,3,2,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,10,20,12,4]], [A 0 4 14480 [7,6,4,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,3,10,20,12,4]], [A 0 4 14464 [8,6,4,3,2,2,1,1,2,1,1,1,1,2,2,2,2,2,2,1,1,3,10,19,12,5]], [], [], [], [], [], [], [], []]

def a33c3 : List (List GAct) := [[], [], [], [], [], [], [], [], [], [], [], []]

def a33c4 : List (List GAct) := [[], [], [], [], [], [], [], [], [A 0 4 15152 [5,5,6,6,5,5,5,4,3,3,2,1,1,1,1,1,2,5,8,6,6,5,5,5]], [A 0 4 15200 [6,7,7,6,6,5,4,4,3,1,1,1,1,1,1,1,2,6,9,8,7,6,3]], [A 0 4 15248 [6,7,7,6,6,5,4,4,3,1,1,1,1,1,1,1,2,4,10,8,7,6,4]], [A 0 4 15296 [6,7,7,6,6,5,4,4,3,1,1,1,1,1,1,2,2,5,9,7,7,6,4]]]

def a33c5 : List (List GAct) := [[A 0 4 15312 [6,7,7,7,6,5,5,4,1,1,1,1,1,2,2,2,3,10,8,7,6,4]], [A 0 4 15296 [7,7,7,7,6,6,5,3,1,1,1,1,2,2,2,2,6,9,8,7,6]], [A 0 4 15280 [7,8,8,8,7,6,4,1,1,1,2,2,2,2,3,8,9,8,7,2]], [A 0 4 15216 [8,9,9,8,7,6,1,1,1,1,2,2,2,3,3,7,9,8,8,1]], [A 0 4 15168 [9,10,10,9,7,3,1,1,1,2,2,3,3,3,7,10,9,6]], [A 0 4 14976 [11,12,11,10,3,1,1,1,1,2,2,3,3,3,6,11,11,4]], [A 0 4 14912 [12,13,12,9,2,1,1,1,2,2,3,3,3,5,9,12,6]], [A 0 4 14800 [13,14,13,7,1,1,1,1,2,2,3,3,4,5,8,13,5]], [A 0 4 14752 [14,15,14,4,1,1,1,2,2,3,4,4,5,7,12,7]], [A 0 4 14656 [15,16,13,3,1,1,1,2,2,3,4,4,5,7,11,8]], [A 0 4 14560 [16,17,12,2,1,1,1,2,3,4,4,4,5,7,11,6]], [A 0 4 14480 [17,18,10,2,1,1,1,2,3,4,5,5,6,8,13]]]

def a33c6 : List (List GAct) := [[A 0 4 14416 [17,19,9,2,1,1,1,2,3,4,5,5,6,8,12,1]], [A 0 4 14272 [16,19,10,2,1,1,1,2,3,4,5,5,6,7,10,4]], [A 0 4 14208 [15,18,11,3,1,1,1,2,3,4,5,6,6,8,11,1], A 2 2 50496 [13,11,12,10,5,2,1,1,1,2,1,1,1,1,1,1,1,2,3,2,3,5,1]], [A 0 4 14112 [15,18,11,3,1,1,1,2,3,5,6,6,7,8,9], A 2 2 50048 [15,10,12,10,6,2,1,3,2,1,1,1,1,2,3,2,4,5]], [A 0 4 14128 [14,17,12,4,1,1,1,2,3,5,6,6,7,8,9], A 2 6 71808 [10,10,15,10,6,4,2,2,2,1,1,1,1,1,2,2,2,3,4,2]], [A 0 4 14016 [14,17,12,4,1,1,1,2,3,5,6,7,7,8,8], A 2 2 49680 [15,11,12,10,6,3,3,2,1,1,1,1,2,2,2,3,4,2]], [A 0 4 13952 [13,16,13,5,1,1,1,2,4,6,7,7,8,9,3], A 2 6 71568 [11,9,16,10,7,3,4,2,1,1,1,1,1,3,1,2,4,4]], [A 0 4 13936 [13,16,13,4,1,1,1,1,2,4,6,7,7,8,9,3], A 2 2 49424 [15,11,13,10,6,3,3,1,1,1,1,1,1,3,1,2,4,4]], [A 0 4 13952 [13,16,13,4,1,1,1,1,2,4,6,8,7,8,9,2], A 1 7 71056 [3,1,9,5,1,11,7,5,2,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2], A 2 8 0 [13,7,17,11,8,6,4,4,3,5,3]], [A 0 4 13952 [13,16,13,4,1,1,1,1,2,4,6,8,7,8,10,1], A 1 1 35088 [3,1,9,4,2,12,7,5,2,2,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,2], A 2 8 0 [20,19,13,6,5,3,4,1,3,4,3]], [A 0 4 14080 [13,17,12,4,1,1,1,1,2,4,6,8,7,8,10,1], A 1 7 71024 [3,1,9,5,2,12,7,5,3,2,2,4,2,1,1,1,1,1,1,1,1,1,2,1], A 2 8 0 [12,8,18,12,8,6,4,2,2,4,5]], [A 0 4 14160 [13,17,12,4,1,1,1,1,3,5,7,9,7,9,6], A 1 1 35152 [3,1,10,4,2,13,7,5,3,3,4,2,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [20,21,14,7,5,3,2,3,6]]]

def a33c7 : List (List GAct) := [[A 0 4 14400 [13,17,12,4,1,1,1,2,3,6,8,8,8,11,1], A 1 3 49536 [4,10,5,13,9,6,4,3,3,1,1,1,1,1,1,1,1,2,2], A 2 8 0 [20,25,13,10,5,5,3]], [A 0 4 14528 [12,16,13,5,1,1,1,2,4,7,9,7,8,10], A 1 1 35056 [3,1,10,6,13,9,6,4,3,3,1,1,1,1,1,1,1,2,2], A 2 8 0 [25,23,13,9,7,4]], [A 0 4 14816 [9,12,14,9,3,1,1,2,4,7,9,7,8,10]], [A 0 4 15200 [5,6,8,10,11,5,2,1,1,2,4,7,8,7,6,6,4,3]], [A 0 4 15424 [2,3,4,5,6,8,9,8,3,2,4,8,8,7,6,3,2,1,1,1,1,1,1,1,1]], [A 0 4 15360 [2,3,4,5,6,8,9,8,5,6,9,8,7,5,3,2,1,1,1,1,1,1]], [A 0 0 37712 [3,3,4,4,4,4,4,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,5,9,3]], [A 0 4 15264 [1,2,3,4,5,7,8,10,10,10,10,9,6,4,2,1,1,1,1,1]], [A 0 4 15216 [1,1,2,3,4,5,7,9,11,13,11,11,7,4,2,2,1,1,1]], [A 0 4 15168 [1,1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1]], [A 0 0 38080 [1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,4,3,4,4,5,7,8,7,5,2,1]], [A 0 2 54608 [1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,4,5,5,6,7,9,9,4,3,1]]]

def a33 : List (List GAct) := a33c0 ++ a33c1 ++ a33c2 ++ a33c3 ++ a33c4 ++ a33c5 ++ a33c6 ++ a33c7

def r6v4c0 : List Row := [R b0 32575 39610 45400 59489 15056 19879 71744 74544, R b1 38160 39620 45400 59499 12825 19879 71872 74592, R b2 32575 39620 45400 59499 15008 19879 72016 74608, R b3 38224 39630 45400 59509 12825 19879 72144 74672, R b4 35088 39635 45400 59514 14928 19879 62696 74704, R b5 35200 39650 45400 59529 14912 19879 62696 74736, R b6 35312 39665 45400 59544 14880 19879 62696 74784, R b7 35424 39680 45400 59559 14848 19879 62696 74832, R b8 32575 39695 54080 55440 12825 19879 72592 74880, R b9 32575 39720 54032 55424 12825 19879 72608 74944, R b10 32575 39745 54000 55408 12825 19879 72624 74992, R b11 32575 39770 53936 55392 12825 19879 72656 75056]

def r6v4c1 : List Row := [R b12 32575 39790 53904 55360 12825 19879 72720 75088, R b13 32575 39825 53872 55376 12825 19879 72736 75152, R b14 35984 39855 45400 59734 14640 19879 62696 75216, R b15 36048 39885 45400 59764 14624 19879 62696 75264, R b16 36112 39915 45400 59794 14624 19879 62696 75296, R b17 36160 39955 45400 59834 14576 19879 62696 75376, R b18 36208 39990 45400 59869 14576 19879 62696 75424, R b19 36240 40030 45400 59909 14544 19879 62696 75488, R b20 36288 40065 45400 59944 14544 19879 62696 75520, R b21 36320 40110 45400 59989 14512 19879 62696 75600, R b22 36352 40150 45400 60029 14512 19879 62696 75632, R b23 36384 40195 45400 60074 14496 19879 62696 75712]

def r6v4c2 : List Row := [R b24 36544 40235 45400 60114 14496 19879 62696 75744, R b25 36608 40285 45400 60164 14480 19879 62696 75808, R b26 36752 40335 45400 60214 14480 19879 62696 75856, R b27 36912 40385 45400 60264 14464 19879 62696 75936, R b28 32575 40430 53456 60309 14464 19879 62696 75968, R b29 32575 40485 53488 60364 14448 19879 62696 76032, R b30 32575 40540 53584 60419 14464 19879 62696 76080, R b31 32575 40595 53632 60474 14464 19879 62696 76128, R b32 32575 40645 53664 60524 14464 19879 62696 76176, R b33 32575 40700 53664 60579 14464 19879 62696 76224, R b34 39232 40760 50176 60639 14480 19879 62696 76272, R b35 32575 40820 50816 60699 14416 19879 62696 77995]

def r6v4c3 : List Row := [R b36 36528 40875 45400 60754 14496 19879 62696 78050, R b37 32575 40940 53776 60819 14512 19879 62696 78115, R b38 32575 41005 53792 60884 14528 19879 62696 78180, R b39 32575 41065 53840 60944 14544 19879 62696 78240, R b40 32575 41125 53904 61004 14576 19879 62696 78300, R b41 32575 41195 53872 61074 14576 19879 62696 78370, R b42 32575 41260 53936 61139 14608 19879 62696 78435, R b43 32575 41330 53984 61209 14640 19879 62696 78505, R b44 32575 41395 47632 61274 14688 19879 62696 78570, R b45 32575 41470 47568 61349 14704 19879 62696 78645, R b46 32575 41540 47488 61419 14752 19879 62696 78715, R b47 32575 41610 47424 61489 14832 19879 62696 78785]

def r6v4c4 : List Row := [R b48 32575 41610 51552 61489 14800 19879 62696 78785, R b49 32575 41545 51344 61424 14736 19879 62696 78720, R b50 32575 41470 51104 61349 14656 19879 62696 78645, R b51 32575 41400 50896 61279 14592 19879 62696 76336, R b52 36176 41330 45400 61209 14816 19879 62696 78505, R b53 36016 41265 45400 61144 14784 19879 62696 78440, R b54 35856 41200 45400 61079 14768 19879 62696 75936, R b55 35712 41130 45400 61009 14752 19879 62696 75792, R b56 35552 41065 45400 60944 15152 16464 73664 78240, R b57 35392 41005 45400 60884 15200 16496 73648 75536, R b58 35136 40945 45400 60824 15248 16512 73648 75424, R b59 32575 40880 45400 60759 15296 16544 73568 75296]

def r6v4c5 : List Row := [R b60 32575 40820 45400 60699 15312 16576 73392 75168, R b61 32575 40765 45400 60644 15296 16608 73152 75072, R b62 32575 40705 45400 57344 15280 18640 72896 74944, R b63 32575 40650 45400 60529 15216 16688 72560 74832, R b64 32575 40590 45400 60469 15168 16704 72192 74720, R b65 32575 40540 45400 57296 14976 19879 71648 74624, R b66 32575 40485 45400 57280 14912 19879 71408 74512, R b67 32575 40435 45400 57296 14800 19879 71104 74400, R b68 32575 40380 45400 57280 14752 19879 70944 74304, R b69 32575 40335 45400 57296 14656 19879 70752 74208, R b70 32575 40290 45400 57312 14560 19879 70592 74112, R b71 32575 40240 45400 57312 14480 19879 70432 74016]

def r6v4c6 : List Row := [R b72 32575 40195 45400 60074 14416 19879 70336 73936, R b73 32575 40155 45400 60034 14272 19879 70144 73856, R b74 32575 40110 50496 59989 14208 19879 70080 73760, R b75 32575 40070 50048 59949 14112 19879 70000 73712, R b76 32575 40025 45400 59904 14128 19879 71808 73728, R b77 32575 39990 49680 59869 14016 19879 69936 73808, R b78 32575 39955 45400 59834 13952 19879 71568 73840, R b79 32575 39920 49424 59799 13936 19879 69904 73920, R b86 32575 39720 46432 59599 14816 19879 70384 74176, R b87 32575 39700 45400 59579 15200 19879 70496 74224, R b88 32575 39680 45400 59559 15424 19879 70640 74256, R b89 32575 39665 45400 59544 15360 19879 70752 74304]

def r6v4c7 : List Row := [R b90 37712 39650 45400 59529 12848 19879 70896 74320, R b91 32575 39640 45400 59519 15264 19879 71024 74384, R b92 32575 39625 45400 59504 15216 19879 71184 74416, R b93 32575 39620 45400 59499 15168 19879 71328 74448, R b94 38080 39620 45400 59499 12825 19879 71456 74480, R b95 32575 39615 54608 59494 12825 19879 71616 74528]

def r6v4 : List Row := r6v4c0 ++ r6v4c1 ++ r6v4c2 ++ r6v4c3 ++ r6v4c4 ++ r6v4c5 ++ r6v4c6 ++ r6v4c7

theorem st33 : stepRows [bankOf r1v0, bankOf r10v3, bankOf r16v3] r6v3 a33 = r6v4 := by decide +kernel

def a34c0 : List (List GAct) := [[A 0 8 0 [4,1,2,3,4,7,11,12,5,21,8,2,7,3]], [A 0 8 0 [4,1,1,2,6,7,11,12,5,22,8,2,9]], [A 0 8 0 [4,1,1,2,6,7,12,11,6,22,8,8,2]], [A 0 8 0 [4,2,2,6,7,12,11,7,21,8,9,1]], [A 0 8 0 [8,8,6,5,8,9,12,19,9,6]], [A 0 8 0 [8,8,6,5,8,9,12,19,9,6]], [A 0 8 0 [8,8,6,5,6,10,10,19,8,10]], [A 0 8 0 [7,7,7,5,5,4,9,11,19,8,8]], [A 0 8 0 [7,7,7,5,5,4,9,10,19,7,10]], [A 0 8 0 [6,6,6,6,5,6,6,3,11,11,8,6,6,4]], [A 0 8 0 [7,6,6,6,5,5,2,7,10,17,9,10]], [A 0 8 0 [6,6,6,6,5,6,1,8,8,16,12,10]]]

def a34c1 : List (List GAct) := [[A 0 8 0 [3,3,3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,5,8,8,5,5,3,4,3,3]], [A 0 8 0 [3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,3,3,9,7,6,5,4,3,4,3,3]], [A 0 8 0 [3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,8,6,6,4,4,3,2,4,2,3,1]], [A 0 8 0 [3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,2,8,5,7,4,4,3,3,1,3,2,3,2]], [A 0 8 0 [2,2,2,2,2,2,2,3,2,2,2,3,3,3,3,1,2,3,3,7,4,4,6,4,3,3,3,2,3,2,3,2]], [A 0 8 0 [2,2,2,2,2,2,2,3,3,3,3,3,3,3,2,3,3,1,8,4,6,4,3,2,2,2,2,2,1,3,2,3,2]], [A 0 8 0 [2,2,2,2,2,2,2,3,3,3,3,3,3,3,1,2,3,3,7,3,3,5,3,2,2,2,2,1,1,2,1,1,1,3,1,1,2,2,1]], [A 0 8 0 [4,3,4,4,4,3,3,3,7,1,2,6,2,6,4,7,6,6,5,7,3]], [A 0 8 0 [4,3,3,4,3,3,3,3,3,6,1,2,6,1,5,3,5,9,8,5,6,4]], [A 0 8 0 [4,3,3,4,4,3,3,3,4,4,1,2,6,2,6,5,9,8,6,6,4]], [A 0 8 0 [4,3,3,4,4,4,3,4,6,2,7,3,4,1,3,4,8,8,5,6,4]], [A 0 8 0 [4,3,4,4,4,4,4,5,3,3,6,3,4,1,2,3,8,7,6,2,6,4]]]

def a34c2 : List (List GAct) := [[A 0 8 0 [4,4,6,5,4,4,5,3,3,6,4,5,5,11,7,4,6,4]], [A 0 8 0 [4,4,6,5,5,5,6,4,5,5,4,4,10,8,5,7,3]], [A 0 8 0 [4,4,6,5,5,5,6,4,5,6,2,4,9,9,6,7,3]], [A 0 8 0 [4,4,6,5,5,6,5,5,4,6,2,4,9,9,6,7,3]], [A 0 8 0 [4,4,6,6,6,7,5,6,7,2,3,9,9,6,7,3]], [A 0 8 0 [4,4,6,6,6,7,5,6,7,2,2,2,8,9,6,7,3]], [A 0 8 0 [4,4,6,6,6,7,6,5,7,2,2,1,7,7,7,3,7,3]], [A 0 8 0 [4,4,6,6,6,7,6,5,7,1,2,2,6,5,8,5,7,3]], [A 0 8 0 [4,4,6,6,6,7,6,5,7,1,2,2,5,4,6,6,3,7,3]], [A 0 8 0 [4,4,6,6,7,8,7,6,3,1,2,2,5,4,5,6,4,7,3]], [A 0 8 0 [4,4,6,6,7,8,7,6,3,1,2,1,1,3,5,3,5,6,2,7,3]], [A 0 8 0 [4,4,6,6,6,8,7,5,4,1,1,2,1,1,3,4,2,2,3,4,5,1,6,4]]]

def a34c3 : List (List GAct) := [[A 0 8 0 [4,4,6,6,6,8,7,5,4,1,1,1,1,1,1,3,4,2,1,1,2,2,3,4,2,5,5]], [A 0 8 0 [4,4,6,6,7,8,7,7,5,5,6,5,5,5,6,4]], [A 0 8 0 [4,4,6,6,6,7,6,5,8,5,7,4,4,5,3,6,4]], [A 0 8 0 [4,4,6,6,6,7,6,5,9,4,6,4,3,3,4,3,6,4]], [A 0 8 0 [4,4,6,5,6,7,6,6,8,5,6,2,2,2,2,2,4,3,6,4]], [A 0 8 0 [4,4,6,5,6,7,6,6,8,5,6,3,1,2,1,1,2,2,3,2,5,5]], [A 0 7 63440 [4,3,4,5,5,5,7,6,5,8,5,6,3,1,1,1,1,1,1,1,1,3,3,5,5], A 1 8 0 [34,34,10,11,7]], [A 0 7 63472 [4,3,4,4,5,5,6,5,7,8,5,6,3,2,1,1,1,1,1,1,1,1,2,3,4,6], A 1 8 0 [34,33,10,9,10]], [A 0 1 38624 [4,3,3,4,5,5,6,5,6,5,8,5,6,2,1,1,1,1,2,1,1,2,3,5,5], A 0 2 63248 [10,13,13,8,9,5,6,3,2,1,1,2,1,1,2,3,5,5], A 1 8 0 [29,36,7,3,3,5,9,4]], [A 0 7 63504 [4,3,3,4,4,5,5,7,6,5,8,5,6,2,2,1,1,1,1,1,1,2,2,1,4,6], A 1 8 0 [34,33,8,6,10,5]], [A 0 7 63472 [4,2,3,5,4,5,5,7,6,5,7,5,6,3,2,1,1,1,1,2,2,2,1,4,6], A 1 8 0 [34,32,9,6,9,6]], [A 0 7 63328 [4,2,3,5,4,5,5,7,6,5,7,5,6,3,2,1,1,1,1,1,3,1,1,1,4,6], A 1 8 0 [34,33,10,9,10]]]

def a34c4 : List (List GAct) := [[A 0 7 63376 [4,2,3,5,4,4,5,6,5,6,7,6,7,3,2,2,1,1,1,3,1,1,1,4,6], A 1 8 0 [34,33,9,8,12]], [A 0 4 25072 [4,3,3,4,5,6,7,7,6,7,7,6,3,2,2,1,1,1,2,1,1,1,4,6], A 0 7 63216 [4,2,2,6,4,4,5,7,6,5,6,6,7,3,2,2,1,1,1,1,2,1,1,1,4,6], A 1 8 0 [34,35,13,14]], [A 0 4 25104 [4,3,3,4,5,5,7,7,6,7,7,7,4,2,2,1,1,2,2,1,4,6], A 0 7 63136 [4,2,2,6,4,4,5,7,6,5,6,6,7,4,2,2,1,1,1,2,2,1,3,5,2], A 1 8 0 [34,35,14,13]], [A 0 8 0 [4,2,2,6,4,4,5,7,7,6,4,6,8,3,2,2,1,1,1,1,1,1,2,3,5,2]], [A 0 8 0 [4,2,2,6,4,4,5,7,7,6,4,7,7,4,3,2,2,1,2,1,3,5,2]], [A 0 8 0 [4,2,2,6,4,5,5,7,8,5,9,8,4,3,3,2,2,1,3,6,1]], [A 0 8 0 [4,2,2,6,4,5,5,7,8,5,9,8,5,3,3,2,2,3,6,1]], [A 0 8 0 [4,2,2,6,4,5,6,6,8,4,3,8,8,5,4,3,2,2,6,2]], [A 0 8 0 [4,1,2,2,5,4,5,6,7,8,3,2,10,8,6,2,4,1,2,6,2]], [A 0 8 0 [4,1,2,2,5,4,5,6,7,8,3,2,10,9,6,5,1,2,7,1]], [A 0 8 0 [4,1,1,1,1,6,2,3,3,3,4,6,4,5,3,1,7,6,6,5,3,4,1,3,6,1]], [A 0 8 0 [4,1,1,2,6,4,5,6,8,7,3,1,9,8,5,3,2,2,2,1,3,1,1,3,2]]]

def a34c5 : List (List GAct) := [[A 0 8 0 [4,1,1,2,6,4,5,7,9,5,2,1,1,11,8,5,3,3,2,3,7]], [A 0 8 0 [4,1,1,2,6,4,5,7,9,5,2,1,1,12,9,5,5,1,4,6]], [A 0 8 0 [4,1,1,2,6,4,5,7,10,4,2,1,1,12,9,5,6,4,6]], [A 0 8 0 [4,1,1,2,6,4,6,9,10,3,1,1,9,9,5,4,3,2,2,2,1,3,2]], [A 0 8 0 [4,1,1,2,6,5,6,10,9,2,1,1,11,9,5,3,4,3,2,5]], [A 0 8 0 [4,1,1,2,6,5,7,10,8,3,2,13,9,5,4,4,6]], [A 0 8 0 [4,1,1,2,6,5,8,12,5,3,2,13,9,5,4,4,6]], [A 0 8 0 [4,1,1,2,6,6,9,15,3,2,14,10,5,2,6,4]], [A 0 8 0 [4,1,1,2,6,6,10,14,4,16,10,6,7,3]]]

def a34 : List (List GAct) := a34c0 ++ a34c1 ++ a34c2 ++ a34c3 ++ a34c4 ++ a34c5

def r10v4 : List Row := []

theorem st34 : stepRows [bankOf r6v4, bankOf r12v2] r10v3 a34 = r10v4 := by decide +kernel

end T1528Data

namespace T1528Data
open NF

theorem width_one' (a b : ℝ) (hn : a^2 + b^2 = 1) (ha : |b| ≤ a) : 1 ≤ a + |b| := by
  have hb := abs_nonneg b
  have hp := mul_nonneg (hb.trans ha) hb
  nlinarith [sq_abs b]

end T1528Data

open NF T1528Data in
set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Task7126c861af9bab35f1523746 : have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ := (13000 : ℕ); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ), (∀ (x10 : Fin (17 : ℕ)), x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x10| ≤ x8 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x6 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x7 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10) ∧ x4 x10 (x6 x10 + (3 / 400 : ℝ)) (x7 x10 + (3 / 400 : ℝ))) → (0 : ℝ) ≤ x9 (13 : Fin (17 : ℕ)) ∧ (4661 / 2000 : ℝ) ≤ x7 (13 : Fin (17 : ℕ)) ∧ (47 / 25 : ℝ) ≤ x6 (13 : Fin (17 : ℕ)) ∧ (0 : ℝ) ≤ x9 (15 : Fin (17 : ℕ)) ∧ (139 / 50 : ℝ) ≤ x7 (15 : Fin (17 : ℕ)) → (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) → False := by
  dsimp only
  intro x y a b hbox hb hsep
  obtain ⟨hsign13, hy13, hx13, hsign15, hy15⟩ := hb
  have hunitK (k : Fin 17) : (a k)^2 + (b k)^2 = 1 := (hbox k).1
  have hsepK (k l : Fin 17) (h : k ≠ l) : Sep (a k) (b k) (a l) (b l) (x l - x k) (y l - y k) := hsep k l h
  have o0v0 : RowsSeen r0v0 (x 0) (y 0) (a 0) (b 0) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 0
    norm_num at c
    casesm* _ ∧ _
    rw [← init0]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box0] <;> linarith
  have o1v0 : RowsSeen r1v0 (x 1) (y 1) (a 1) (b 1) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 1
    norm_num at c
    casesm* _ ∧ _
    rw [← init1]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box1] <;> linarith
  have o2v0 : RowsSeen r2v0 (x 2) (y 2) (a 2) (b 2) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 2
    norm_num at c
    casesm* _ ∧ _
    rw [← init2]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box2] <;> linarith
  have o3v0 : RowsSeen r3v0 (x 3) (y 3) (a 3) (b 3) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 3
    norm_num at c
    casesm* _ ∧ _
    rw [← init3]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box3] <;> linarith
  have o4v0 : RowsSeen r4v0 (x 4) (y 4) (a 4) (b 4) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 4
    norm_num at c
    casesm* _ ∧ _
    rw [← init4]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box4] <;> linarith
  have o5v0 : RowsSeen r5v0 (x 5) (y 5) (a 5) (b 5) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 5
    norm_num at c
    casesm* _ ∧ _
    rw [← init5]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box5] <;> linarith
  have o6v0 : RowsSeen r6v0 (x 6) (y 6) (a 6) (b 6) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 6
    norm_num at c
    casesm* _ ∧ _
    rw [← init6]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box6] <;> linarith
  have o7v0 : RowsSeen r7v0 (x 7) (y 7) (a 7) (b 7) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 7
    norm_num at c
    casesm* _ ∧ _
    rw [← init7]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box7] <;> linarith
  have o8v0 : RowsSeen r8v0 (x 8) (y 8) (a 8) (b 8) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 8
    norm_num at c
    casesm* _ ∧ _
    rw [← init8]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box8] <;> linarith
  have o9v0 : RowsSeen r9v0 (x 9) (y 9) (a 9) (b 9) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 9
    norm_num at c
    casesm* _ ∧ _
    rw [← init9]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box9] <;> linarith
  have o10v0 : RowsSeen r10v0 (x 10) (y 10) (a 10) (b 10) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 10
    norm_num at c
    casesm* _ ∧ _
    rw [← init10]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box10] <;> linarith
  have o11v0 : RowsSeen r11v0 (x 11) (y 11) (a 11) (b 11) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 11
    norm_num at c
    casesm* _ ∧ _
    rw [← init11]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box11] <;> linarith
  have o12v0 : RowsSeen r12v0 (x 12) (y 12) (a 12) (b 12) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 12
    norm_num at c
    casesm* _ ∧ _
    rw [← init12]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box12] <;> linarith
  have o13v0 : RowsSeen r13v0 (x 13) (y 13) (a 13) (b 13) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 13
    norm_num at c
    casesm* _ ∧ _
    rw [← init13]
    refine initRows_sound ?_ (exists_fit_nf (1) bandsPos cover_bandsPos hu hn ⟨fun _ => hsign13, fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box13] <;> linarith
  have o14v0 : RowsSeen r14v0 (x 14) (y 14) (a 14) (b 14) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 14
    norm_num at c
    casesm* _ ∧ _
    rw [← init14]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box14] <;> linarith
  have o15v0 : RowsSeen r15v0 (x 15) (y 15) (a 15) (b 15) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 15
    norm_num at c
    casesm* _ ∧ _
    rw [← init15]
    refine initRows_sound ?_ (exists_fit_nf (1) bandsPos cover_bandsPos hu hn ⟨fun _ => hsign15, fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box15] <;> linarith
  have o16v0 : RowsSeen r16v0 (x 16) (y 16) (a 16) (b 16) := by
    obtain ⟨hu, hn, w1, w2, w3, w4, c⟩ := hbox 16
    norm_num at c
    casesm* _ ∧ _
    rw [← init16]
    refine initRows_sound ?_ (exists_fit_nf (0) bandsAll cover_bandsAll hu hn ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩)
      (width_one' _ _ hu hn) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [box16] <;> linarith
  have o2v1 := stage_sound (hunitK 2) (partners_cons (hunitK 11) o11v0 (hsepK 2 11 (by decide)) partners_nil) o2v0 st0
  have o4v1 := stage_sound (hunitK 4) (partners_cons (hunitK 0) o0v0 (hsepK 4 0 (by decide)) partners_nil) o4v0 st1
  have o5v1 := stage_sound (hunitK 5) (partners_cons (hunitK 2) o2v1 (hsepK 5 2 (by decide)) (partners_cons (hunitK 11) o11v0 (hsepK 5 11 (by decide)) (partners_cons (hunitK 15) o15v0 (hsepK 5 15 (by decide)) partners_nil))) o5v0 st2
  have o6v1 := stage_sound (hunitK 6) (partners_cons (hunitK 1) o1v0 (hsepK 6 1 (by decide)) partners_nil) o6v0 st3
  have o7v1 := stage_sound (hunitK 7) (partners_cons (hunitK 4) o4v1 (hsepK 7 4 (by decide)) partners_nil) o7v0 st4
  have o8v1 := stage_sound (hunitK 8) (partners_cons (hunitK 5) o5v1 (hsepK 8 5 (by decide)) (partners_cons (hunitK 15) o15v0 (hsepK 8 15 (by decide)) partners_nil)) o8v0 st5
  have o9v1 := stage_sound (hunitK 9) (partners_cons (hunitK 13) o13v0 (hsepK 9 13 (by decide)) partners_nil) o9v0 st6
  have o10v1 := stage_sound (hunitK 10) (partners_cons (hunitK 6) o6v1 (hsepK 10 6 (by decide)) (partners_cons (hunitK 12) o12v0 (hsepK 10 12 (by decide)) (partners_cons (hunitK 16) o16v0 (hsepK 10 16 (by decide)) partners_nil))) o10v0 st7
  have o11v1 := stage_sound (hunitK 11) (partners_cons (hunitK 9) o9v1 (hsepK 11 9 (by decide)) (partners_cons (hunitK 13) o13v0 (hsepK 11 13 (by decide)) partners_nil)) o11v0 st8
  have o12v1 := stage_sound (hunitK 12) (partners_cons (hunitK 3) o3v0 (hsepK 12 3 (by decide)) partners_nil) o12v0 st9
  have o13v1 := stage_sound (hunitK 13) (partners_cons (hunitK 15) o15v0 (hsepK 13 15 (by decide)) partners_nil) o13v0 st10
  have o14v1 := stage_sound (hunitK 14) (partners_cons (hunitK 4) o4v1 (hsepK 14 4 (by decide)) (partners_cons (hunitK 7) o7v1 (hsepK 14 7 (by decide)) (partners_cons (hunitK 13) o13v1 (hsepK 14 13 (by decide)) (partners_cons (hunitK 16) o16v0 (hsepK 14 16 (by decide)) partners_nil)))) o14v0 st11
  have o15v1 := stage_sound (hunitK 15) (partners_cons (hunitK 5) o5v1 (hsepK 15 5 (by decide)) (partners_cons (hunitK 8) o8v1 (hsepK 15 8 (by decide)) (partners_cons (hunitK 13) o13v1 (hsepK 15 13 (by decide)) partners_nil))) o15v0 st12
  have o16v1 := stage_sound (hunitK 16) (partners_cons (hunitK 6) o6v1 (hsepK 16 6 (by decide)) (partners_cons (hunitK 10) o10v1 (hsepK 16 10 (by decide)) (partners_cons (hunitK 12) o12v1 (hsepK 16 12 (by decide)) (partners_cons (hunitK 13) o13v1 (hsepK 16 13 (by decide)) (partners_cons (hunitK 14) o14v1 (hsepK 16 14 (by decide)) (partners_cons (hunitK 15) o15v1 (hsepK 16 15 (by decide)) partners_nil)))))) o16v0 st13
  have o5v2 := stage_sound (hunitK 5) (partners_cons (hunitK 2) o2v1 (hsepK 5 2 (by decide)) (partners_cons (hunitK 8) o8v1 (hsepK 5 8 (by decide)) (partners_cons (hunitK 11) o11v1 (hsepK 5 11 (by decide)) (partners_cons (hunitK 15) o15v1 (hsepK 5 15 (by decide)) partners_nil)))) o5v1 st14
  have o6v2 := stage_sound (hunitK 6) (partners_cons (hunitK 10) o10v1 (hsepK 6 10 (by decide)) (partners_cons (hunitK 16) o16v1 (hsepK 6 16 (by decide)) partners_nil)) o6v1 st15
  have o8v2 := stage_sound (hunitK 8) (partners_cons (hunitK 5) o5v2 (hsepK 8 5 (by decide)) partners_nil) o8v1 st16
  have o9v2 := stage_sound (hunitK 9) (partners_cons (hunitK 13) o13v1 (hsepK 9 13 (by decide)) partners_nil) o9v1 st17
  have o10v2 := stage_sound (hunitK 10) (partners_cons (hunitK 6) o6v2 (hsepK 10 6 (by decide)) (partners_cons (hunitK 12) o12v1 (hsepK 10 12 (by decide)) (partners_cons (hunitK 16) o16v1 (hsepK 10 16 (by decide)) partners_nil))) o10v1 st18
  have o11v2 := stage_sound (hunitK 11) (partners_cons (hunitK 5) o5v2 (hsepK 11 5 (by decide)) (partners_cons (hunitK 9) o9v2 (hsepK 11 9 (by decide)) (partners_cons (hunitK 13) o13v1 (hsepK 11 13 (by decide)) partners_nil))) o11v1 st19
  have o12v2 := stage_sound (hunitK 12) (partners_cons (hunitK 15) o15v1 (hsepK 12 15 (by decide)) partners_nil) o12v1 st20
  have o13v2 := stage_sound (hunitK 13) (partners_cons (hunitK 15) o15v1 (hsepK 13 15 (by decide)) partners_nil) o13v1 st21
  have o14v2 := stage_sound (hunitK 14) (partners_cons (hunitK 4) o4v1 (hsepK 14 4 (by decide)) (partners_cons (hunitK 7) o7v1 (hsepK 14 7 (by decide)) (partners_cons (hunitK 13) o13v2 (hsepK 14 13 (by decide)) partners_nil))) o14v1 st22
  have o15v2 := stage_sound (hunitK 15) (partners_cons (hunitK 8) o8v2 (hsepK 15 8 (by decide)) (partners_cons (hunitK 13) o13v2 (hsepK 15 13 (by decide)) partners_nil)) o15v1 st23
  have o16v2 := stage_sound (hunitK 16) (partners_cons (hunitK 10) o10v2 (hsepK 16 10 (by decide)) (partners_cons (hunitK 13) o13v2 (hsepK 16 13 (by decide)) (partners_cons (hunitK 14) o14v2 (hsepK 16 14 (by decide)) (partners_cons (hunitK 15) o15v2 (hsepK 16 15 (by decide)) partners_nil)))) o16v1 st24
  have o2v2 := stage_sound (hunitK 2) (partners_cons (hunitK 11) o11v2 (hsepK 2 11 (by decide)) partners_nil) o2v1 st25
  have o5v3 := stage_sound (hunitK 5) (partners_cons (hunitK 2) o2v2 (hsepK 5 2 (by decide)) (partners_cons (hunitK 11) o11v2 (hsepK 5 11 (by decide)) partners_nil)) o5v2 st26
  have o6v3 := stage_sound (hunitK 6) (partners_cons (hunitK 1) o1v0 (hsepK 6 1 (by decide)) (partners_cons (hunitK 10) o10v2 (hsepK 6 10 (by decide)) (partners_cons (hunitK 14) o14v2 (hsepK 6 14 (by decide)) (partners_cons (hunitK 16) o16v2 (hsepK 6 16 (by decide)) partners_nil)))) o6v2 st27
  have o8v3 := stage_sound (hunitK 8) (partners_cons (hunitK 5) o5v3 (hsepK 8 5 (by decide)) partners_nil) o8v2 st28
  have o10v3 := stage_sound (hunitK 10) (partners_cons (hunitK 6) o6v3 (hsepK 10 6 (by decide)) (partners_cons (hunitK 12) o12v2 (hsepK 10 12 (by decide)) (partners_cons (hunitK 16) o16v2 (hsepK 10 16 (by decide)) partners_nil))) o10v2 st29
  have o13v3 := stage_sound (hunitK 13) (partners_cons (hunitK 15) o15v2 (hsepK 13 15 (by decide)) partners_nil) o13v2 st30
  have o15v3 := stage_sound (hunitK 15) (partners_cons (hunitK 8) o8v3 (hsepK 15 8 (by decide)) partners_nil) o15v2 st31
  have o16v3 := stage_sound (hunitK 16) (partners_cons (hunitK 10) o10v3 (hsepK 16 10 (by decide)) (partners_cons (hunitK 13) o13v3 (hsepK 16 13 (by decide)) (partners_cons (hunitK 15) o15v3 (hsepK 16 15 (by decide)) partners_nil))) o16v2 st32
  have o6v4 := stage_sound (hunitK 6) (partners_cons (hunitK 1) o1v0 (hsepK 6 1 (by decide)) (partners_cons (hunitK 10) o10v3 (hsepK 6 10 (by decide)) (partners_cons (hunitK 16) o16v3 (hsepK 6 16 (by decide)) partners_nil))) o6v3 st33
  have o10v4 := stage_sound (hunitK 10) (partners_cons (hunitK 6) o6v4 (hsepK 10 6 (by decide)) (partners_cons (hunitK 12) o12v2 (hsepK 10 12 (by decide)) partners_nil)) o10v3 st34
  exact rows_nil o10v4

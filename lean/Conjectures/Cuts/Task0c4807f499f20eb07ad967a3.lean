import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661
import Conjectures.Cuts.Cutc15545f4ab45b8be2d5398b1
import Conjectures.Cuts.Task83edce5b6d4667517d9d40c5
import Conjectures.Cuts.Cutd4ce66bcca8c8e2f573569ea
import Conjectures.Cuts.Task506c39f990d3ef8b4c5d7ccb
import Conjectures.Cuts.Task7126c861af9bab35f1523746

/- The lower-left certificate is adapted from the Apache-2.0 contribution by
   hongkangni in commit 8186d8dee5061b1745cc03adf4c8cd1ca0ae4986,
   Conjectures.Cuts.Taskd1d6561200f8b708bc15c8b1. The auxiliary namespaces
   and final declaration are renamed to coexist with the upper-right
   certificate. The geometric hypotheses, numerical tables and proofs are
   retained from that contribution. -/
namespace PackingBranchThree

/- Six square centers suffice. Each cut rules out the opposite half-plane by testing
   all qualifying angles of a separated neighbor. Scaled bounds are inclusive. -/

namespace LowerOctagon

abbrev H := Array Int

def atD (h : H) (d : Nat) : Int := h.getD d 0

def Holds (h : H) (x y : ℝ) : Prop :=
  x ≤ (atD h 0 : ℝ) ∧
  x+y ≤ (atD h 1 : ℝ) ∧
  y ≤ (atD h 2 : ℝ) ∧
  -x+y ≤ (atD h 3 : ℝ) ∧
  -x ≤ (atD h 4 : ℝ) ∧
  -x-y ≤ (atD h 5 : ℝ) ∧
  -y ≤ (atD h 6 : ℝ) ∧
  x-y ≤ (atD h 7 : ℝ)

private def cap (a b c d : Int) : Int := min (min a b) (min c d)

def close2 (h : H) : H :=
  let h0 := atD h 0
  let h1 := atD h 1
  let h2 := atD h 2
  let h3 := atD h 3
  let h4 := atD h 4
  let h5 := atD h 5
  let h6 := atD h 6
  let h7 := atD h 7
  #[cap (2*h0) (2*h2+2*h7) (h1+h7) (2*h1+2*h6),
    cap (2*h1) (4*h2+2*h7) (2*h0+2*h2) (4*h0+2*h3),
    cap (2*h2) (h1+h3) (2*h1+2*h4) (2*h0+2*h3),
    cap (2*h3) (2*h2+2*h4) (4*h2+2*h5) (2*h1+4*h4),
    cap (2*h4) (h3+h5) (2*h3+2*h6) (2*h2+2*h5),
    cap (2*h5) (2*h4+2*h6) (4*h4+2*h7) (2*h3+4*h6),
    cap (2*h6) (h5+h7) (2*h4+2*h7) (2*h0+2*h5),
    cap (2*h7) (2*h1+4*h6) (2*h0+2*h6) (4*h0+2*h5)]

theorem close2_sound {h : H} {x y : ℝ} (hh : Holds h x y) :
    Holds (close2 h) (2*x) (2*y) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hh
  have b0 : (2*x) ≤ ((cap (2*(atD h 0)) (2*(atD h 2)+2*(atD h 7)) ((atD h 1)+(atD h 7)) (2*(atD h 1)+2*(atD h 6))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h0]
    · linarith only [h2,h7]
    · linarith only [h1,h7]
    · linarith only [h1,h6]
  have b1 : (2*x)+(2*y) ≤ ((cap (2*(atD h 1)) (4*(atD h 2)+2*(atD h 7)) (2*(atD h 0)+2*(atD h 2)) (4*(atD h 0)+2*(atD h 3))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h1]
    · linarith only [h2,h7]
    · linarith only [h0,h2]
    · linarith only [h0,h3]
  have b2 : (2*y) ≤ ((cap (2*(atD h 2)) ((atD h 1)+(atD h 3)) (2*(atD h 1)+2*(atD h 4)) (2*(atD h 0)+2*(atD h 3))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h2]
    · linarith only [h1,h3]
    · linarith only [h1,h4]
    · linarith only [h0,h3]
  have b3 : -(2*x)+(2*y) ≤ ((cap (2*(atD h 3)) (2*(atD h 2)+2*(atD h 4)) (4*(atD h 2)+2*(atD h 5)) (2*(atD h 1)+4*(atD h 4))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h3]
    · linarith only [h2,h4]
    · linarith only [h2,h5]
    · linarith only [h1,h4]
  have b4 : -(2*x) ≤ ((cap (2*(atD h 4)) ((atD h 3)+(atD h 5)) (2*(atD h 3)+2*(atD h 6)) (2*(atD h 2)+2*(atD h 5))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h4]
    · linarith only [h3,h5]
    · linarith only [h3,h6]
    · linarith only [h2,h5]
  have b5 : -(2*x)-(2*y) ≤ ((cap (2*(atD h 5)) (2*(atD h 4)+2*(atD h 6)) (4*(atD h 4)+2*(atD h 7)) (2*(atD h 3)+4*(atD h 6))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h5]
    · linarith only [h4,h6]
    · linarith only [h4,h7]
    · linarith only [h3,h6]
  have b6 : -(2*y) ≤ ((cap (2*(atD h 6)) ((atD h 5)+(atD h 7)) (2*(atD h 4)+2*(atD h 7)) (2*(atD h 0)+2*(atD h 5))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h6]
    · linarith only [h5,h7]
    · linarith only [h4,h7]
    · linarith only [h0,h5]
  have b7 : (2*x)-(2*y) ≤ ((cap (2*(atD h 7)) (2*(atD h 1)+4*(atD h 6)) (2*(atD h 0)+2*(atD h 6)) (4*(atD h 0)+2*(atD h 5))) : ℝ) := by
    simp only [cap, Int.cast_min, le_min_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [h7]
    · linarith only [h1,h6]
    · linarith only [h0,h6]
    · linarith only [h0,h5]
  exact ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩


def support (h : H) (u v : Int) : Int :=
  if 0 ≤ u then
    if 0 ≤ v then
      if v ≤ u then (u-v)*atD h 0 + v*atD h 1
      else u*atD h 1 + (v-u)*atD h 2
    else
      if -v ≤ u then (u+v)*atD h 0 + (-v)*atD h 7
      else u*atD h 7 + (-v-u)*atD h 6
  else
    if 0 ≤ v then
      if -u ≤ v then (-u)*atD h 3 + (v+u)*atD h 2
      else v*atD h 3 + (-u-v)*atD h 4
    else
      if -v ≤ -u then (-v)*atD h 5 + (v-u)*atD h 4
      else (-u)*atD h 5 + (u-v)*atD h 6

private theorem combine {u v A B a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : A ≤ a) (hb : B ≤ b) : u*A+v*B ≤ u*a+v*b := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)

theorem support_raw_sound {h : H} {x y : ℝ} (hh : Holds h x y) (u v : Int) :
    (u:ℝ)*x+(v:ℝ)*y ≤ (support h u v : ℝ) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hh
  unfold support
  split <;> split <;> split
  · have ha : 0 ≤ u-v := by omega
    have hb : 0 ≤ v := by omega
    have ha' : 0 ≤ (u:ℝ)-(v:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (v:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h0 h1]
  · have ha : 0 ≤ u := by omega
    have hb : 0 ≤ v-u := by omega
    have ha' : 0 ≤ (u:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h1 h2]
  · have ha : 0 ≤ u+v := by omega
    have hb : 0 ≤ -v := by omega
    have ha' : 0 ≤ (u:ℝ)+(v:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ -(v:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h0 h7]
  · have ha : 0 ≤ u := by omega
    have hb : 0 ≤ -v-u := by omega
    have ha' : 0 ≤ (u:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ -(v:ℝ)-(u:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h7 h6]
  · have ha : 0 ≤ -u := by omega
    have hb : 0 ≤ v+u := by omega
    have ha' : 0 ≤ -(u:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (v:ℝ)+(u:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h3 h2]
  · have ha : 0 ≤ v := by omega
    have hb : 0 ≤ -u-v := by omega
    have ha' : 0 ≤ (v:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ -(u:ℝ)-(v:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h3 h4]
  · have ha : 0 ≤ -v := by omega
    have hb : 0 ≤ v-u := by omega
    have ha' : 0 ≤ -(v:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h5 h4]
  · have ha : 0 ≤ -u := by omega
    have hb : 0 ≤ u-v := by omega
    have ha' : 0 ≤ -(u:ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (u:ℝ)-(v:ℝ) := by exact_mod_cast hb
    push_cast
    linarith only [combine ha' hb' h5 h6]

theorem support_sound {h : H} {x y : ℝ} (hh : Holds h x y) (u v : Int) :
    2*((u:ℝ)*x+(v:ℝ)*y) ≤ (support (close2 h) u v : ℝ) := by
  linarith only [support_raw_sound (close2_sound hh) u v]

def empty (h : H) : Bool :=
  decide (atD h 0 + atD h 4 < 0 ∨ atD h 1 + atD h 5 < 0 ∨
    atD h 2 + atD h 6 < 0 ∨ atD h 3 + atD h 7 < 0)

theorem empty_sound {h : H} {x y : ℝ} (he : empty h = true) (hh : Holds h x y) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hh
  simp only [empty, decide_eq_true_eq] at he
  rcases he with he | he | he | he
  · have he' : (atD h 0 : ℝ)+ (atD h 4 : ℝ) < 0 := by exact_mod_cast he
    linarith only [he',h0,h4]
  · have he' : (atD h 1 : ℝ)+ (atD h 5 : ℝ) < 0 := by exact_mod_cast he
    linarith only [he',h1,h5]
  · have he' : (atD h 2 : ℝ)+ (atD h 6 : ℝ) < 0 := by exact_mod_cast he
    linarith only [he',h2,h6]
  · have he' : (atD h 3 : ℝ)+ (atD h 7 : ℝ) < 0 := by exact_mod_cast he
    linarith only [he',h3,h7]

end LowerOctagon

namespace LowerOctagon

def dir (d : Nat) (x y : ℝ) : ℝ :=
  match d with
  | 0 => x | 1 => x+y | 2 => y | 3 => -x+y
  | 4 => -x | 5 => -x-y | 6 => -y | 7 => x-y | _ => 0

theorem holds_iff {h : H} {x y : ℝ} :
    Holds h x y ↔ ∀ d < 8, dir d x y ≤ (atD h d : ℝ) := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ d hd
    interval_cases d <;> assumption
  · intro hh
    exact ⟨hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),
       hh 4 (by decide),hh 5 (by decide),hh 6 (by decide),hh 7 (by decide)⟩

theorem dir_opp (d : Nat) (hd : d < 8) (x y : ℝ) :
    dir ((d+4)%8) x y = -dir d x y := by
  interval_cases d <;> norm_num [dir] <;> ring

def tighten (h : H) (d : Nat) (cap : Int) : H :=
  h.setIfInBounds d (min (atD h d) cap)

theorem tighten_sound {h : H} {x y : ℝ} {d : Nat} {cap : Int}
    (hh : Holds h x y) (hc : dir d x y ≤ (cap : ℝ)) : Holds (tighten h d cap) x y := by
  apply holds_iff.mpr
  intro j hj
  have hv := holds_iff.mp hh j hj
  by_cases he : d = j
  · subst j
    by_cases hb : d < h.size
    · have hget : atD (tighten h d cap) d = min (atD h d) cap := by
        simp [atD,tighten,Array.getD_eq_getD_getElem?,hb]
      rw [hget,Int.cast_min]
      exact le_min hv hc
    · have hsame : tighten h d cap = h := by simp [tighten,Array.setIfInBounds,hb]
      simpa [hsame] using hv
  · have hget : atD (tighten h d cap) j = atD h j := by
      simp [atD,tighten,Array.getD_eq_getD_getElem?,he]
    simpa [hget] using hv

theorem cut_of_no_reverse {h : H} {x y : ℝ} {d : Nat} (hd : d < 8) {cap : Int}
    (hh : Holds h x y) (he : ¬ Holds (tighten h ((d+4)%8) (-cap)) x y) :
    Holds (tighten h d cap) x y := by
  apply tighten_sound hh
  by_contra! hc
  apply he
  apply tighten_sound hh
  rw [dir_opp d hd,Int.cast_neg]
  exact neg_le_neg hc.le

end LowerOctagon

namespace LowerAngleRanges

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

end LowerAngleRanges

namespace LowerIntervalSeparation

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

def gapNum (a b c d : I) : ℤ :=
  max 2000000 (1000000 + ((a.mul c).add (b.mul d)).minabs + ((a.mul d).sub (b.mul c)).minabs)

private theorem end_upper (i : I) {x : ℝ} (hx : i.Holds x) (w : ℝ) :
    ∃ u ∈ i.ends, x*w ≤ (u:ℝ)*w := by
  by_cases hw : 0 ≤ w
  · exact ⟨i.hi,by simp [I.ends],mul_le_mul_of_nonneg_right hx.2 hw⟩
  · exact ⟨i.lo,by simp [I.ends],mul_le_mul_of_nonpos_right hx.1 (le_of_lt (lt_of_not_ge hw))⟩

private theorem product_ends (i j : I) {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) (w : ℝ) :
    ∃ u ∈ i.ends, ∃ v ∈ j.ends, x*y*w ≤ ((u*v:ℤ):ℝ)*w := by
  obtain ⟨u,hu,h1⟩ := end_upper i hx (y*w)
  obtain ⟨v,hv,h2⟩ := end_upper j hy (u*w)
  exact ⟨u,hu,v,hv,by push_cast; linarith only [h1,h2]⟩

theorem I.mul_holds (i j : I) {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.mul j).Holds (x*y) := by
  have bounds (u v : ℤ) (hu : u ∈ i.ends) (hv : v ∈ j.ends) :
      (i.mul j).lo ≤ u*v ∧ u*v ≤ (i.mul j).hi := by
    simp only [I.ends,List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp only [I.mul] <;> omega
  obtain ⟨u,hu,v,hv,low⟩ := product_ends i j hx hy (-1)
  obtain ⟨U,hU,V,hV,high⟩ := product_ends i j hx hy 1
  have hlo : ((i.mul j).lo : ℝ) ≤ (u*v:ℤ) := by exact_mod_cast (bounds _ _ hu hv).1
  have hhi : ((U*V:ℤ):ℝ) ≤ (i.mul j).hi := by exact_mod_cast (bounds _ _ hU hV).2
  exact ⟨by linarith only [low,hlo],by linarith only [high,hhi]⟩

theorem I.add_holds (i j : I) {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.add j).Holds (x+y) := by
  unfold Holds add; push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem I.sub_holds (i j : I) {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.sub j).Holds (x-y) := by
  unfold Holds sub; push_cast
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem I.minabs_le (i : I) {x : ℝ} (h : i.Holds x) : (i.minabs:ℝ) ≤ |x| := by
  simp only [minabs,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
  exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩

private theorem unit_l1 (a b c d : ℝ) (h : a^2+b^2=1) (k : c^2+d^2=1) :
    1 ≤ |a*c+b*d|+|a*d-b*c| := by
  have eq : (a*c+b*d)^2+(a*d-b*c)^2=1 := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by ring
      _ = 1 := by rw [h,k]; norm_num
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < 1+(|a*c+b*d|+|a*d-b*c|) by positivity)
  nlinarith only [eq,hh,sq_abs (a*c+b*d),sq_abs (a*d-b*c),mul_nonneg (abs_nonneg (a*c+b*d)) (abs_nonneg (a*d-b*c))]

theorem gap_le (A B C D : I) {a b c d : ℝ} (h : a^2+b^2=1) (k : c^2+d^2=1)
    (ha : A.Holds (1000*a)) (hb : B.Holds (1000*b)) (hc : C.Holds (1000*c)) (hd : D.Holds (1000*d)) :
    (gapNum A B C D:ℝ) ≤ 1000000*(1+|a*c+b*d|+|a*d-b*c|) := by
  have hh := ((A.mul C).add (B.mul D)).minabs_le
    (I.add_holds _ _ (I.mul_holds _ _ ha hc) (I.mul_holds _ _ hb hd))
  have kk := ((A.mul D).sub (B.mul C)).minabs_le
    (I.sub_holds _ _ (I.mul_holds _ _ ha hd) (I.mul_holds _ _ hb hc))
  rw [show 1000*a*(1000*c)+1000*b*(1000*d)=1000000*(a*c+b*d) by ring,abs_mul] at hh
  rw [show 1000*a*(1000*d)-1000*b*(1000*c)=1000000*(a*d-b*c) by ring,abs_mul] at kk
  rw [abs_of_pos (by norm_num : (0:ℝ)<1000000)] at hh kk
  unfold gapNum
  push_cast
  apply max_le
  · linarith only [unit_l1 a b c d h k]
  · linarith only [hh,kk]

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

/-- All physical center differences are in world units; certificate center coordinates
are multiplied by 10000. At least one directed corner must reach this threshold. -/
theorem separation_corner (A B C D : I) {a b c d dx dy : ℝ}
    (h : a^2+b^2=1) (k : c^2+d^2=1)
    (ha : A.Holds (1000*a)) (hb : B.Holds (1000*b)) (hc : C.Holds (1000*c)) (hd : D.Holds (1000*d))
    (hsep : let g := (1+|a*c+b*d|+|a*d-b*c|)/2
       g ≤ |a*dx+b*dy| ∨ g ≤ |-b*dx+a*dy| ∨ g ≤ |c*dx+d*dy| ∨ g ≤ |-d*dx+c*dy|) :
    ∃ z ∈ axes A B ++ axes C D, (gapNum A B C D : ℝ)*10000 ≤
      2*1000*((z.1:ℝ)*(10000*dx)+(z.2:ℝ)*(10000*dy)) := by
  have gap := gap_le A B C D h k ha hb hc hd
  let g : ℝ := (1+|a*c+b*d|+|a*d-b*c|)/2
  have finish (z : ℤ × ℤ) (hz : z ∈ axes A B ++ axes C D)
      (bound : 1000*g ≤ (z.1:ℝ)*dx+(z.2:ℝ)*dy) :
      ∃ z ∈ axes A B ++ axes C D, (gapNum A B C D : ℝ)*10000 ≤
        2*1000*((z.1:ℝ)*(10000*dx)+(z.2:ℝ)*(10000*dy)) := by
    refine ⟨z,hz,?_⟩
    dsimp only [g] at bound
    linarith only [bound,gap]
  have scale (w x z : ℝ) (h : g ≤ |w|) (k : |x| ≤ z) (eq : x = 1000*w) : 1000*g ≤ z := by
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000)] at k
    linarith only [h,k]
  obtain ⟨ap,aq⟩ := corner_projection A B ha hb dx dy
  obtain ⟨cp,cq⟩ := corner_projection C D hc hd dx dy
  rcases hsep with h1|h2|h3|h4
  · obtain ⟨z,hz,hw⟩ := ap
    exact finish z (List.mem_append_left _ hz) (scale _ _ _ h1 hw (by ring))
  · obtain ⟨z,hz,hw⟩ := aq
    exact finish z (List.mem_append_left _ hz) (scale _ _ _ h2 hw (by ring))
  · obtain ⟨z,hz,hw⟩ := cp
    exact finish z (List.mem_append_right _ hz) (scale _ _ _ h3 hw (by ring))
  · obtain ⟨z,hz,hw⟩ := cq
    exact finish z (List.mem_append_right _ hz) (scale _ _ _ h4 hw (by ring))

end LowerIntervalSeparation

namespace LowerPairCheck

def gap (A B C D : LowerIntervalSeparation.I) (P R : LowerOctagon.H) : Bool :=
  (LowerIntervalSeparation.axes A B ++ LowerIntervalSeparation.axes C D).all fun z =>
    decide ((LowerOctagon.support R z.1 z.2 + LowerOctagon.support P (-z.1) (-z.2))*1000 <
      LowerIntervalSeparation.gapNum A B C D*10000)

theorem gap_sound (A B C D : LowerIntervalSeparation.I) (P R : LowerOctagon.H) {a b c d xi yi xj yj : ℝ}
    (h : a^2+b^2=1) (k : c^2+d^2=1)
    (ha : A.Holds (1000*a)) (hb : B.Holds (1000*b))
    (hc : C.Holds (1000*c)) (hd : D.Holds (1000*d))
    (hP : LowerOctagon.Holds P (2*(10000*xi)) (2*(10000*yi)))
    (hR : LowerOctagon.Holds R (2*(10000*xj)) (2*(10000*yj)))
    (hsep : let dx := xj-xi; let dy := yj-yi
            let g := (1+|a*c+b*d|+|a*d-b*c|)/2
            g ≤ |a*dx+b*dy| ∨ g ≤ |-b*dx+a*dy| ∨ g ≤ |c*dx+d*dy| ∨ g ≤ |-d*dx+c*dy|)
    (hg : gap A B C D P R = true) : False := by
  obtain ⟨⟨u,v⟩,hm,hmin⟩ := LowerIntervalSeparation.separation_corner A B C D h k ha hb hc hd hsep
  have small : (LowerOctagon.support R u v + LowerOctagon.support P (-u) (-v))*1000 <
      LowerIntervalSeparation.gapNum A B C D*10000 :=
    of_decide_eq_true (List.all_eq_true.mp hg (u,v) hm)
  have smallR : ((LowerOctagon.support R u v : ℝ) + (LowerOctagon.support P (-u) (-v) : ℝ))*1000 <
      (LowerIntervalSeparation.gapNum A B C D : ℝ)*10000 := by exact_mod_cast small
  have hp := LowerOctagon.support_raw_sound hP (-u) (-v)
  have hr := LowerOctagon.support_raw_sound hR u v
  simp only [Int.cast_neg] at hp
  dsimp only at hmin
  linarith only [smallR,hmin,hp,hr]

end LowerPairCheck

namespace LowerPairCheck.Quick
open LowerIntervalSeparation
def bound (p r : LowerOctagon.H) (i j : Nat) : Int := LowerOctagon.atD r i + LowerOctagon.atD p j
def even (p r : LowerOctagon.H) := max (max (bound p r 0 4) (bound p r 2 6)) (max (bound p r 4 0) (bound p r 6 2))
def odd (p r : LowerOctagon.H) := max (max (bound p r 1 5) (bound p r 3 7)) (max (bound p r 5 1) (bound p r 7 3))

set_option maxHeartbeats 2400000 in
private theorem point (p r : LowerOctagon.H) (x y : Int) :
    LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) ≤
      (max |x| |y| - min |x| |y|) * even p r + min |x| |y| * odd p r := by
  have all : (x = 0 ∧ y = 0) ∨
      (0 < x ∧ y = 0) ∨
      (x < 0 ∧ y = 0) ∨
      (x = 0 ∧ 0 < y) ∨
      (x = 0 ∧ y < 0) ∨
      (0 < x ∧ 0 < y ∧ x > y) ∨
      (0 < x ∧ 0 < y ∧ x = y) ∨
      (0 < x ∧ 0 < y ∧ x < y) ∨
      (0 < x ∧ y < 0 ∧ x > -y) ∨
      (0 < x ∧ y < 0 ∧ x = -y) ∨
      (0 < x ∧ y < 0 ∧ x < -y) ∨
      (x < 0 ∧ 0 < y ∧ -x > y) ∨
      (x < 0 ∧ 0 < y ∧ -x = y) ∨
      (x < 0 ∧ 0 < y ∧ -x < y) ∨
      (x < 0 ∧ y < 0 ∧ -x > -y) ∨
      (x < 0 ∧ y < 0 ∧ -x = -y) ∨
      (x < 0 ∧ y < 0 ∧ -x < -y) := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rcases lt_trichotomy y 0 with hy | hy | hy
      · rcases lt_trichotomy (-x) (-y) with hxy | hxy | hxy
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hx,hy,hxy⟩))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩)))))))))))))))
      · exact Or.inr (Or.inr ((Or.inl ⟨hx,hy⟩)))
      · rcases lt_trichotomy (-x) y with hxy | hxy | hxy
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))))))))
    · rcases lt_trichotomy y 0 with hy | hy | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy⟩)))))
      · exact (Or.inl ⟨hx,hy⟩)
      · exact Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy⟩))))
    · rcases lt_trichotomy y 0 with hy | hy | hy
      · rcases lt_trichotomy x (-y) with hxy | hxy | hxy
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩)))))))))
      · exact Or.inr ((Or.inl ⟨hx,hy⟩))
      · rcases lt_trichotomy x y with hxy | hxy | hxy
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨hx,hy,hxy⟩))))))
  rcases all with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨hx,hy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - y) * bound p r 0 4 + y * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show y ≤ x by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show (-y) ≤ (-x) by omega), ite_true]
      simp only [hx, hy]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ x by omega), min_eq_right (show y ≤ x by omega)] using lin
  · obtain ⟨hx,hy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - y) * bound p r 0 4 + y * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show y ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show ¬ x ≤ (-y) by omega), ite_true, ite_false]
      simp only [hy]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ x by omega), min_eq_right (show y ≤ x by omega)] using lin
  · obtain ⟨hx,hy⟩ := h
    have he : bound p r 4 0 ≤ even p r := by unfold even; omega
    have ho : bound p r 3 7 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-x) - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-x) - y) * bound p r 4 0 + y * bound p r 3 7 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show 0 ≤ y by omega), (show ¬ (-x) ≤ y by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show (-y) ≤ (-x) by omega), ite_true, ite_false]
      simp only [hy]; ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ (-x) by omega), min_eq_right (show y ≤ (-x) by omega)] using lin
  · obtain ⟨hx,hy⟩ := h
    have he : bound p r 2 6 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ y - x by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ x by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (y - x) * bound p r 2 6 + x * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show ¬ y ≤ x by omega), (show 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), (show ¬ y ≤ (-x) by omega), ite_true, ite_false]
      simp only [hx]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_right (show x ≤ y by omega), min_eq_left (show x ≤ y by omega)] using lin
  · obtain ⟨hx,hy⟩ := h
    have he : bound p r 6 2 ≤ even p r := by unfold even; omega
    have ho : bound p r 7 3 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-y) - x by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ x by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-y) - x) * bound p r 6 2 + x * bound p r 7 3 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show ¬ (-y) ≤ x by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show ¬ (-y) ≤ (-x) by omega), ite_true, ite_false]
      simp only [hx]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_right (show x ≤ (-y) by omega), min_eq_left (show x ≤ (-y) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - y) * bound p r 0 4 + y * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show y ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ x by omega), min_eq_right (show y ≤ x by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - y) * bound p r 0 4 + y * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show y ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), ite_true, ite_false]
      simp only [hxy]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ x by omega), min_eq_right (show y ≤ x by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 2 6 ≤ even p r := by unfold even; omega
    have ho : bound p r 1 5 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ y - x by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ x by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (y - x) * bound p r 2 6 + x * bound p r 1 5 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show 0 ≤ y by omega), (show ¬ y ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_right (show x ≤ y by omega), min_eq_left (show x ≤ y by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 7 3 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - (-y) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-y) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - (-y)) * bound p r 0 4 + (-y) * bound p r 7 3 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show (-y) ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show ¬ x ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_left (show (-y) ≤ x by omega), min_eq_right (show (-y) ≤ x by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 0 4 ≤ even p r := by unfold even; omega
    have ho : bound p r 7 3 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ x - (-y) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-y) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (x - (-y)) * bound p r 0 4 + (-y) * bound p r 7 3 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show (-y) ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show x ≤ (-y) by omega), ite_true, ite_false]
      simp only [hxy]; ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_left (show (-y) ≤ x by omega), min_eq_right (show (-y) ≤ x by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 6 2 ≤ even p r := by unfold even; omega
    have ho : bound p r 7 3 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-y) - x by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ x by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-y) - x) * bound p r 6 2 + x * bound p r 7 3 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show ¬ (-y) ≤ x by omega), (show ¬ 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), (show x ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_right (show x ≤ (-y) by omega), min_eq_left (show x ≤ (-y) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 4 0 ≤ even p r := by unfold even; omega
    have ho : bound p r 3 7 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-x) - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-x) - y) * bound p r 4 0 + y * bound p r 3 7 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show 0 ≤ y by omega), (show ¬ (-x) ≤ y by omega), (show 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), (show y ≤ (-x) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ (-x) by omega), min_eq_right (show y ≤ (-x) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 4 0 ≤ even p r := by unfold even; omega
    have ho : bound p r 3 7 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-x) - y by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ y by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-x) - y) * bound p r 4 0 + y * bound p r 3 7 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show 0 ≤ y by omega), (show (-x) ≤ y by omega), (show 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), (show y ≤ (-x) by omega), ite_true, ite_false]
      simp only [show x = -y by omega]; ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_left (show y ≤ (-x) by omega), min_eq_right (show y ≤ (-x) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 2 6 ≤ even p r := by unfold even; omega
    have ho : bound p r 3 7 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ y - (-x) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-x) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = (y - (-x)) * bound p r 2 6 + (-x) * bound p r 3 7 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show 0 ≤ y by omega), (show (-x) ≤ y by omega), (show 0 ≤ (-x) by omega), (show ¬ 0 ≤ (-y) by omega), (show ¬ y ≤ (-x) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonneg (show 0 ≤ y by omega), max_eq_right (show (-x) ≤ y by omega), min_eq_left (show (-x) ≤ y by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 4 0 ≤ even p r := by unfold even; omega
    have ho : bound p r 5 1 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-x) - (-y) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-y) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-x) - (-y)) * bound p r 4 0 + (-y) * bound p r 5 1 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show (-y) ≤ (-x) by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_left (show (-y) ≤ (-x) by omega), min_eq_right (show (-y) ≤ (-x) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 4 0 ≤ even p r := by unfold even; omega
    have ho : bound p r 5 1 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-x) - (-y) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-y) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-x) - (-y)) * bound p r 4 0 + (-y) * bound p r 5 1 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show (-y) ≤ (-x) by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), ite_true, ite_false]
      simp only [show x = y by omega]; ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_left (show (-y) ≤ (-x) by omega), min_eq_right (show (-y) ≤ (-x) by omega)] using lin
  · obtain ⟨hx,hy,hxy⟩ := h
    have he : bound p r 6 2 ≤ even p r := by unfold even; omega
    have ho : bound p r 5 1 ≤ odd p r := by unfold odd; omega
    have lin := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (-y) - (-x) by omega)) (mul_le_mul_of_nonneg_left ho (show 0 ≤ (-x) by omega))
    have eq : LowerOctagon.support r x y + LowerOctagon.support p (-x) (-y) = ((-y) - (-x)) * bound p r 6 2 + (-x) * bound p r 5 1 := by
      simp only [LowerOctagon.support, bound, neg_neg, (show ¬ 0 ≤ x by omega), (show ¬ 0 ≤ y by omega), (show ¬ (-y) ≤ (-x) by omega), (show 0 ≤ (-x) by omega), (show 0 ≤ (-y) by omega), ite_true, ite_false]
      ring
    rw [eq]
    simpa only [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonpos (show y ≤ 0 by omega), max_eq_right (show (-x) ≤ (-y) by omega), min_eq_left (show (-x) ≤ (-y) by omega)] using lin
def near (a : I) : Int := min |a.lo| |a.hi|
def far (a : I) : Int := max |a.lo| |a.hi|
def cap (a b : I) (e o : Int) : Int :=
  max (far a) (far b) * max 0 e +
    (if e ≤ o then min (far a) (far b) else min (near a) (near b)) * (o-e)

private theorem ends_bounds {a : I} {x : Int} (hx : x ∈ a.ends) :
    near a ≤ |x| ∧ |x| ≤ far a := by
  simp only [I.ends,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold near far
  rcases hx with rfl | rfl <;> omega

private theorem arithmetic (a b : I) (e o : Int) {x y : Int}
    (hx : x ∈ a.ends) (hy : y ∈ b.ends) :
    (max |x| |y| - min |x| |y|) * e + min |x| |y| * o ≤ cap a b e o := by
  obtain ⟨xlo,xhi⟩ := ends_bounds hx
  obtain ⟨ylo,yhi⟩ := ends_bounds hy
  have hM : max |x| |y| ≤ max (far a) (far b) := max_le_max xhi yhi
  have h₁ : max |x| |y| * e ≤ max (far a) (far b) * max 0 e :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 e) ((abs_nonneg x).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right hM (le_max_left _ _))
  have h₂ : min |x| |y| * (o-e) ≤
      (if e ≤ o then min (far a) (far b) else min (near a) (near b)) * (o-e) := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (min_le_min xhi yhi) (by omega)
    · exact mul_le_mul_of_nonpos_right (min_le_min xlo ylo) (by omega)
  unfold cap
  linarith only [h₁,h₂]

private theorem all_lt {a b : I} {x y g : Int} (p r : LowerOctagon.H)
    (h : cap a b (even p r) (odd p r) < g)
    (hx : x ∈ a.ends) (hy : y ∈ b.ends) (z : Int × Int) (hz : z ∈ dirs x y) :
    LowerOctagon.support r z.1 z.2 + LowerOctagon.support p (-z.1) (-z.2) < g := by
  have lim := (arithmetic a b (even p r) (odd p r) hx hy).trans_lt h
  apply lt_of_le_of_lt (point p r _ _)
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp only [abs_neg, max_comm |y| |x|, min_comm |y| |x|] <;> exact lim

def gap (a b c d : I) (p r : LowerOctagon.H) : Bool :=
  let g := gapNum a b c d * 10
  let e := even p r
  let o := odd p r
  (decide (cap a b e o < g) && decide (cap c d e o < g)) || LowerPairCheck.gap a b c d p r

theorem gap_eq (a b c d : I) (p r : LowerOctagon.H) :
    gap a b c d p r = LowerPairCheck.gap a b c d p r := by
  simp only [gap]
  by_cases h : cap a b (even p r) (odd p r) < gapNum a b c d * 10 ∧
    cap c d (even p r) (odd p r) < gapNum a b c d * 10
  · simp only [h.1,h.2,decide_true,Bool.and_self,Bool.true_or]
    symm
    apply List.all_eq_true.mpr
    intro z hz
    apply decide_eq_true
    obtain hz | hz := List.mem_append.mp hz
    · obtain ⟨x,hx,hl⟩ := List.mem_flatMap.mp hz
      obtain ⟨y,hy,hl⟩ := List.mem_flatMap.mp hl
      have := all_lt p r h.1 hx hy z hl
      omega
    · obtain ⟨x,hx,hl⟩ := List.mem_flatMap.mp hz
      obtain ⟨y,hy,hl⟩ := List.mem_flatMap.mp hl
      have := all_lt p r h.2 hx hy z hl
      omega
  · by_cases hab : cap a b (even p r) (odd p r) < gapNum a b c d * 10
    · have hcd : ¬cap c d (even p r) (odd p r) < gapNum a b c d * 10 := fun hcd => h ⟨hab,hcd⟩
      simp [hab,hcd]
    · simp [hab]

end LowerPairCheck.Quick

namespace LowerCertificateReplay
open LowerAngleRanges

structure Frame where
  band : Band
  h : LowerOctagon.H


def Live (f : Frame) (x y a b : ℝ) : Prop :=
  Fit f.band a b ∧ LowerOctagon.Holds f.h (2*(10000*x)) (2*(10000*y))

def Seen (bank : List Frame) (x y a b : ℝ) : Prop := ∃ f ∈ bank, Live f x y a b

def LA (q : Band) : LowerIntervalSeparation.I := ⟨q.al,q.ah⟩
def LB (q : Band) : LowerIntervalSeparation.I := ⟨q.bl,q.bh⟩

def Sep (a b c d dx dy : ℝ) : Prop :=
  let g := (1+|a*c+b*d|+|a*d-b*c|)/2
  g ≤ |a*dx+b*dy| ∨ g ≤ |-b*dx+a*dy| ∨ g ≤ |c*dx+d*dy| ∨ g ≤ |-d*dx+c*dy|

def excludes (q : Band) (h : LowerOctagon.H) (bank : List Frame) : Bool :=
  let c := LowerOctagon.close2 h
  LowerOctagon.empty c || bank.all (fun f => LowerPairCheck.Quick.gap (LA q) (LB q) (LA f.band) (LB f.band) c f.h)

set_option maxHeartbeats 2000000 in
theorem excludes_sound {q : Band} {h : LowerOctagon.H} {bank : List Frame}
    {xi yi ai bi xj yj aj bj : ℝ}
    (u : ai^2+bi^2=1) (v : aj^2+bj^2=1)
    (fit : Fit q ai bi) (obs : Seen bank xj yj aj bj)
    (sep : Sep ai bi aj bj (xj-xi) (yj-yi))
    (e : excludes q h bank = true) : ¬ LowerOctagon.Holds h (10000*xi) (10000*yi) := by
  intro hh
  have hc := LowerOctagon.close2_sound hh
  rcases Bool.or_eq_true_iff.mp e with he | he
  · exact LowerOctagon.empty_sound he hc
  · obtain ⟨f,hf,ff,fh⟩ := obs
    obtain ⟨al,ah,bl,bh⟩ := fit
    obtain ⟨cl,ch,dl,dh⟩ := ff
    exact LowerPairCheck.gap_sound (LA q) (LB q) (LA f.band) (LB f.band) (LowerOctagon.close2 h) f.h u v ⟨al,ah⟩ ⟨bl,bh⟩ ⟨cl,ch⟩ ⟨dl,dh⟩ hc fh sep
      (by rw [← LowerPairCheck.Quick.gap_eq]; exact List.all_eq_true.mp he f hf)

end LowerCertificateReplay
namespace LowerCertificateReplay

def Frame.join (p q : Frame) : Frame :=
  let cap (i : Nat) := max (LowerOctagon.atD p.h i) (LowerOctagon.atD q.h i)
  ⟨⟨min p.band.al q.band.al, max p.band.ah q.band.ah,
    min p.band.bl q.band.bl, max p.band.bh q.band.bh⟩,
    #[cap 0, cap 1, cap 2, cap 3, cap 4, cap 5, cap 6, cap 7]⟩

private theorem cap_join (p q : Frame) (d : Nat) (hd : d < 8) :
    LowerOctagon.atD (p.join q).h d = max (LowerOctagon.atD p.h d) (LowerOctagon.atD q.h d) := by
  interval_cases d <;> rfl

private theorem fit_join_left (p q : Frame) {a b : ℝ}
    (h : LowerAngleRanges.Fit p.band a b) : LowerAngleRanges.Fit (p.join q).band a b := by
  obtain ⟨ha, hA, hb, hB⟩ := h
  simp only [Frame.join, LowerAngleRanges.Fit, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_left ..).trans ha, hA.trans (le_max_left ..),
    (min_le_left ..).trans hb, hB.trans (le_max_left ..)⟩

private theorem fit_join_right (p q : Frame) {a b : ℝ}
    (h : LowerAngleRanges.Fit q.band a b) : LowerAngleRanges.Fit (p.join q).band a b := by
  obtain ⟨ha, hA, hb, hB⟩ := h
  simp only [Frame.join, LowerAngleRanges.Fit, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_right ..).trans ha, hA.trans (le_max_right ..),
    (min_le_right ..).trans hb, hB.trans (le_max_right ..)⟩

theorem Frame.live_join_left (p q : Frame) {x y a b : ℝ}
    (hp : Live p x y a b) : Live (p.join q) x y a b := by
  refine ⟨fit_join_left p q hp.1, LowerOctagon.holds_iff.mpr fun d hd => ?_⟩
  rw [cap_join p q d hd, Int.cast_max]
  exact (LowerOctagon.holds_iff.mp hp.2 d hd).trans (le_max_left ..)

theorem Frame.live_join_right (p q : Frame) {x y a b : ℝ}
    (hq : Live q x y a b) : Live (p.join q) x y a b := by
  refine ⟨fit_join_right p q hq.1, LowerOctagon.holds_iff.mpr fun d hd => ?_⟩
  rw [cap_join p q d hd, Int.cast_max]
  exact (LowerOctagon.holds_iff.mp hq.2 d hd).trans (le_max_right ..)

end LowerCertificateReplay

namespace LowerCertificateReplay

private def consume : Nat → Frame → List Frame → Option (Frame × List Frame)
  | 0, acc, rest => some (acc, rest)
  | _ + 1, _, [] => none
  | n + 1, acc, f :: rest => consume n (acc.join f) rest

private theorem consume_live {x y a b : ℝ} (n : Nat) (acc : Frame) (rest : List Frame)
    (g : Frame) (tail : List Frame) (ok : consume n acc rest = some (g,tail))
    (seen : Seen (acc :: rest) x y a b) : Live g x y a b ∨ Seen tail x y a b := by
  induction n generalizing acc rest with
  | zero =>
    simp only [consume, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨f,hf,h⟩ := seen
    rcases List.mem_cons.mp hf with rfl|hr
    · exact Or.inl h
    · exact Or.inr ⟨f,hr,h⟩
  | succ n ih =>
    cases rest with
    | nil => contradiction
    | cons f rest =>
      apply ih (acc.join f) rest ok
      obtain ⟨s,hs,h⟩ := seen
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨s.join f,List.mem_cons_self,Frame.live_join_left _ _ h⟩
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨acc.join s,List.mem_cons_self,Frame.live_join_right _ _ h⟩
      · exact ⟨s,List.mem_cons_of_mem _ hs,h⟩

def grouped : List Nat → List Frame → Option (List Frame)
  | [], [] => some []
  | [], _ :: _ => none
  | 0 :: _, _ => none
  | (_ + 1) :: _, [] => none
  | (n + 1) :: lens, f :: rest => do
    let (g,tail) ← consume n f rest
    let gs ← grouped lens tail
    return g :: gs

private theorem grouped_live {x y a b : ℝ} (lens : List Nat) (bank out : List Frame)
    (ok : grouped lens bank = some out) (seen : Seen bank x y a b) : Seen out x y a b := by
  induction lens generalizing bank out with
  | nil =>
    cases bank with
    | nil => simp [Seen] at seen
    | cons => contradiction
  | cons n lens ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases bank with
      | nil => contradiction
      | cons f rest =>
        cases h1 : consume n f rest with
        | none => simp [grouped,h1] at ok
        | some p =>
          rcases p with ⟨g,tail⟩
          cases h2 : grouped lens tail with
          | none => simp [grouped,h1,h2] at ok
          | some gs =>
            have hout : out = g :: gs := by simpa [grouped,h1,h2] using ok.symm
            subst out
            rcases consume_live n f rest g tail h1 seen with live|rem
            · exact ⟨g,List.mem_cons_self,live⟩
            obtain ⟨s,hs,h⟩ := ih tail gs h2 rem
            exact ⟨s,List.mem_cons_of_mem _ hs,h⟩

def excludesGrouped (q : LowerAngleRanges.Band) (h : LowerOctagon.H) (bank : List Frame)
    (lens : List Nat) : Bool :=
  match grouped lens bank with
  | some gs => excludes q h gs
  | none => false

theorem excludesGrouped_sound {q : LowerAngleRanges.Band} {h : LowerOctagon.H} {bank : List Frame} {lens : List Nat}
    {xi yi ai bi xj yj aj bj : ℝ}
    (u : ai^2+bi^2=1) (v : aj^2+bj^2=1)
    (fit : LowerAngleRanges.Fit q ai bi) (obs : Seen bank xj yj aj bj)
    (sep : Sep ai bi aj bj (xj-xi) (yj-yi))
    (e : excludesGrouped q h bank lens = true) : ¬ LowerOctagon.Holds h (10000*xi) (10000*yi) := by
  cases ok : grouped lens bank with
  | none => simp [excludesGrouped,ok] at e
  | some gs =>
    exact excludes_sound u v fit (grouped_live lens bank gs ok obs) sep
      (by simpa [excludesGrouped,ok] using e)

end LowerCertificateReplay

namespace LowerCertificateReplay
open LowerAngleRanges

structure Act where
  bank : Bool
  d : Nat
  cap : Int
  lens : List Nat

def run (test : Bool → List Nat → LowerOctagon.H → Bool) (h : LowerOctagon.H) : List Act → Option LowerOctagon.H
  | [] => some h
  | act :: more =>
    if act.d < 8 then
      let rev := LowerOctagon.tighten h ((act.d+4)%8) (-act.cap)
      let next := if test act.bank act.lens rev then LowerOctagon.tighten h act.d act.cap else h
      run test next more
    else if test act.bank act.lens h then none else run test h more

theorem run_sound {test : Bool → List Nat → LowerOctagon.H → Bool} {x y : ℝ}
    (safe : ∀ s lens h, test s lens h = true → ¬ LowerOctagon.Holds h x y)
    (acts : List Act) (h : LowerOctagon.H) (hh : LowerOctagon.Holds h x y) :
    ∃ final, run test h acts = some final ∧ LowerOctagon.Holds final x y := by
  induction acts generalizing h with
  | nil => exact ⟨h,rfl,hh⟩
  | cons act rest ih =>
    by_cases hd : act.d < 8
    · simp only [run,ite_eq_left hd]
      apply ih
      split
      next hrev => exact LowerOctagon.cut_of_no_reverse hd hh (safe _ _ _ hrev)
      next => exact hh
    · have he : test act.bank act.lens h = false := Bool.eq_false_iff.mpr (fun ht => safe _ _ _ ht hh)
      simpa only [run,ite_eq_right hd,he,Bool.false_eq_true,ite_false] using ih h hh

structure Rec where
  band : Band
  acts : List Act
  final : Option LowerOctagon.H

def out (r : Rec) : Option Frame := r.final.map (fun h => ⟨r.band,LowerOctagon.close2 h⟩)
def bankOf (recs : List Rec) : List Frame := recs.filterMap out

def tests (q : Band) (p r : List Frame) (b : Bool) (lens : List Nat) (h : LowerOctagon.H) : Bool :=
  excludesGrouped q h (if b then r else p) lens

def rowOK (start : Band → LowerOctagon.H) (p r : List Frame) (s : Rec) : Bool :=
  decide (run (tests s.band p r) (start s.band) s.acts = s.final)

def certified (start : Band → LowerOctagon.H) (p r : List Frame) (recs : List Rec) : Bool :=
  recs.all (rowOK start p r)

theorem stage {start : Band → LowerOctagon.H} {p r : List Frame} {recs : List Rec} {a b x y : ℝ}
    (angle : ∃ q ∈ recs.map Rec.band, Fit q a b)
    (seed : ∀ q, Fit q a b → LowerOctagon.Holds (start q) (10000*x) (10000*y))
    (safe : ∀ q, Fit q a b → ∀ s lens h, tests q p r s lens h = true → ¬ LowerOctagon.Holds h (10000*x) (10000*y))
    (ok : certified start p r recs = true) : Seen (bankOf recs) x y a b := by
  obtain ⟨q,hq,hfit⟩ := angle
  obtain ⟨entry,hm,rfl⟩ := List.mem_map.mp hq
  obtain ⟨box,hbox,hxy⟩ := run_sound (safe _ hfit) entry.acts _ (seed _ hfit)
  have ho : run (tests entry.band p r) (start entry.band) entry.acts = entry.final :=
    of_decide_eq_true (List.all_eq_true.mp ok entry hm)
  have hf : entry.final = some box := ho.symm.trans hbox
  refine ⟨⟨entry.band,LowerOctagon.close2 box⟩, List.mem_filterMap.mpr ⟨entry,hm,?_⟩, hfit, LowerOctagon.close2_sound hxy⟩
  simp [out,hf]

end LowerCertificateReplay

-- Distance argument adapted from wakinpang, verified reduction Cutd4ce66bcca8c8e2f573569ea.
private theorem t1528_sep_dist {a b c d dx dy : ℝ}
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (hs : LowerCertificateReplay.Sep a b c d dx dy) :
    1 ≤ dx^2+dy^2 := by
  have hrot : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
      _ = 1 := by rw [ha, hc]; norm_num
  have hl1 : 1 ≤ |a * c + b * d| + |a * d - b * c| := by
    have hp := abs_nonneg (a * c + b * d)
    have hq := abs_nonneg (a * d - b * c)
    have hsq : (|a * c + b * d| + |a * d - b * c|) ^ 2 =
        (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 +
        2 * |a * c + b * d| * |a * d - b * c| := by
      rw [add_sq, sq_abs, sq_abs]
      ring
    nlinarith only [hrot, hsq, hp, hq, mul_nonneg hp hq]
  have hg : (1 : ℝ) ≤ ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ) := by
    linarith only [hl1]
  have hproj (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) (h1 : 1 ≤ |u * dx + v * dy|) :
      1 ≤ dx ^ 2 + dy ^ 2 := by
    have hsq : 1 ≤ (u * dx + v * dy) ^ 2 := by
      have habs := sq_abs (u * dx + v * dy)
      nlinarith only [h1, habs, abs_nonneg (u * dx + v * dy)]
    have hcs : (u * dx + v * dy) ^ 2 ≤
        (u ^ 2 + v ^ 2) * (dx ^ 2 + dy ^ 2) := by
      nlinarith only [sq_nonneg (u * dy - v * dx)]
    rw [huv, one_mul] at hcs
    linarith only [hsq, hcs]
  rcases hs with h0 | h1 | h2 | h3
  · exact hproj (a) (b) ha (hg.trans h0)
  · exact hproj (-b) (a) (by nlinarith only [ha]) (hg.trans h1)
  · exact hproj (c) (d) hc (hg.trans h2)
  · exact hproj (-d) (c) (by nlinarith only [hc]) (hg.trans h3)

private theorem width_one (a b : ℝ) (hn : a^2 + b^2 = 1) (ha : |b| ≤ a) :
    1 ≤ a + |b| := by
  have hb := abs_nonneg b
  have hp := mul_nonneg (hb.trans ha) hb
  nlinarith [sq_abs b]

-- BEGIN initial data
private def t1528_owner : Fin 6 → Fin 17 := ![1,6,9,13,15,16]
private def t1528_box : Fin 6 → ℤ × ℤ × ℤ × ℤ :=
  ![(33785,41610,5000,12825),(32575,41610,12825,19879),(5000,10510,19878,26732),
    (14225,17780,23305,26710),(23150,26710,23305,27800),(23305,32385,19900,26710)]

private structure T1528Initial (k : Fin 6) (X Y A B : ℝ) : Prop where
  xlo : ((t1528_box k).1 : ℝ) ≤ X
  xhi : X ≤ ((t1528_box k).2.1 : ℝ)
  ylo : ((t1528_box k).2.2.1 : ℝ) ≤ Y
  yhi : Y ≤ ((t1528_box k).2.2.2 : ℝ)
  wallXL : 10000*(A+|B|)/2 ≤ X
  wallXH : 10000*(A+|B|)/2 ≤ 46610-X
  wallYL : 10000*(A+|B|)/2 ≤ Y
  wallYH : 10000*(A+|B|)/2 ≤ 46610-Y
  upperLeft : k=4 → X-Y≤0 ∧ 46610≤X+Y
  upperRight : k=5 → Y-X≤0 ∧ 46610≤X+Y
  positive : k=3 ∨ k=4 → 0≤B

private def t1528_initial_data (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ k : Fin 6, T1528Initial k (10000*x (t1528_owner k)) (10000*y (t1528_owner k))
    (a (t1528_owner k)) (b (t1528_owner k))

private theorem t1528_initial_from_frozen : (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ := (13000 : ℕ); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ), (∀ (x10 : Fin (17 : ℕ)), x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x10| ≤ x8 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x6 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x7 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10) ∧ x4 x10 (x6 x10 + (3 / 400 : ℝ)) (x7 x10 + (3 / 400 : ℝ))) → (0 : ℝ) ≤ x9 (13 : Fin (17 : ℕ)) ∧ (4661 / 2000 : ℝ) ≤ x7 (13 : Fin (17 : ℕ)) ∧ x6 (13 : Fin (17 : ℕ)) ≤ (47 / 25 : ℝ) ∧ (0 : ℝ) ≤ x9 (15 : Fin (17 : ℕ)) ∧ x7 (15 : Fin (17 : ℕ)) ≤ (139 / 50 : ℝ) → (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) → t1528_initial_data x6 x7 x8 x9) := by
  dsimp only
  intro x y a b hbox hb hsep
  have gap : (893 / 1000 : ℝ) < x 15 - x 13 ∧ x 13 < 1778 / 1000 ∧ 2315 / 1000 < x 15 := by
    obtain ⟨_, hy13_lo, hx13, _, hy15⟩ := hb
    have h13 := hbox (13 : Fin 17)
    have h15 := hbox (15 : Fin 17)
    have hne : (13 : Fin 17) ≠ (15 : Fin 17) := by decide
    have hsep1315 := hsep (13 : Fin 17) (15 : Fin 17) hne
    have hdist := t1528_sep_dist h13.1 h15.1 hsep1315
    have hc13 := h13.2.2.2.2.2.2
    have hc15 := h15.2.2.2.2.2.2
    norm_num at hc13 hc15
    have hx13_hi : x 13 ≤ (4661 / 2000 : ℝ) := by linarith only [hc13.2.1.1, hc13.2.2.1]
    have hy13_hi : y 13 ≤ (2671 / 1000 : ℝ) := by linarith only [hc13.1, hc13.2.2.2]
    have hx15_lo : (199 / 100 : ℝ) ≤ x 15 := by linarith only [hc15.1, hc15.2.1.2]
    have hx15_hi : x 15 ≤ (2671 / 1000 : ℝ) := by linarith only [hc15.1, hc15.2.2.2]
    have hy15_lo : (4661 / 2000 : ℝ) ≤ y 15 := by linarith only [hc15.2.1.1, hc15.2.2.1]
    have hdy_lo : -(35/100 : ℝ) ≤ y 15 - y 13 := by linarith only [hy15_lo, hy13_hi]
    have hdy_hi : y 15 - y 13 ≤ (899/2000 : ℝ) := by linarith only [hy13_lo, hy15]
    have hdx_nonneg : 0 ≤ x 15 - x 13 := by linarith only [hx13, hx15_lo]
    have hdy2 : (y 15 - y 13)^2 ≤ (899/2000 : ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 899/2000 + (y 15 - y 13) by linarith only [hdy_lo])
        (sub_nonneg.mpr hdy_hi)]
    have hgap : (893 / 1000 : ℝ) < x 15 - x 13 := by
      by_contra! hn
      have hmul := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 893/1000 + (x 15 - x 13) by linarith only [hdx_nonneg])
      nlinarith only [hdist, hdy2, hmul]
    exact ⟨hgap, by linarith only [hgap, hx15_hi], by linarith only [hgap, hc13.1]⟩
  have left : x 9 < (1051/1000 : ℝ) := by
    have h13 := hbox (13 : Fin 17)
    have h9 := hbox (9 : Fin 17)
    have hne : (13 : Fin 17) ≠ (9 : Fin 17) := by decide
    have hsep139 := hsep (13 : Fin 17) (9 : Fin 17) hne
    have hdist := t1528_sep_dist h13.1 h9.1 hsep139
    have c9 := (hbox (9 : Fin 17)).2.2.2.2.2.2
    have c13 := (hbox (13 : Fin 17)).2.2.2.2.2.2
    norm_num at c9 c13
    have ypos : (4661/2000 : ℝ) ≤ y 13 := hb.2.1
    have yhi : y 13 ≤ (2671/1000 : ℝ) := by linarith only [c13.1, c13.2.2.2]
    have dy : |y 9 - y 13| ≤ (684/1000 : ℝ) := abs_le.mpr
      ⟨by linarith only [c9.2.2.1, yhi], by linarith only [c9.2.2.2, ypos]⟩
    have dx : x 9 ≤ x 13 := by linarith only [c9.2.1,c13.1]
    by_contra! hn
    have dx' : |x 9 - x 13| ≤ (727/1000 : ℝ) := abs_le.mpr
      ⟨by linarith only [gap.2.1, hn],by linarith only [dx]⟩
    have ax := mul_self_le_mul_self (abs_nonneg (x 9-x 13)) dx'
    have ay := mul_self_le_mul_self (abs_nonneg (y 9-y 13)) dy
    rw [← sq, sq_abs] at ax ay
    linarith only [hdist,ax,ay]
  intro k
  have h := hbox (t1528_owner k)
  have bounds : ((t1528_box k).1 : ℝ) ≤ 10000*x (t1528_owner k) ∧
      10000*x (t1528_owner k) ≤ ((t1528_box k).2.1 : ℝ) ∧
      ((t1528_box k).2.2.1 : ℝ) ≤ 10000*y (t1528_owner k) ∧
      10000*y (t1528_owner k) ≤ ((t1528_box k).2.2.2 : ℝ) ∧
      (k=4 → 10000*x (t1528_owner k)-10000*y (t1528_owner k)≤0 ∧
        46610≤10000*x (t1528_owner k)+10000*y (t1528_owner k)) ∧
      (k=5 → 10000*y (t1528_owner k)-10000*x (t1528_owner k)≤0 ∧
        46610≤10000*x (t1528_owner k)+10000*y (t1528_owner k)) ∧
      (k=3 ∨ k=4 → 0≤b (t1528_owner k)) := by
    fin_cases k
    · have c := (hbox (1 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (1 : Fin 17)).1 (hbox (1 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,c2,c3,c4⟩
      constructor <;> [skip; constructor <;> [skip; constructor]] <;>
        linarith only [c1,c2,c3,c4,w,(hbox (1 : Fin 17)).2.2.1,(hbox (1 : Fin 17)).2.2.2.1,
          (hbox (1 : Fin 17)).2.2.2.2.1,left]
    · have c := (hbox (6 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (6 : Fin 17)).1 (hbox (6 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,c2,c3,c4⟩
      constructor <;> [skip; constructor <;> [skip; constructor]] <;>
        linarith only [c1,c2,c3,c4,w,(hbox (6 : Fin 17)).2.2.1,(hbox (6 : Fin 17)).2.2.2.1,
          (hbox (6 : Fin 17)).2.2.2.2.1,left]
    · have c := (hbox (9 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (9 : Fin 17)).1 (hbox (9 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,c2,c3,c4⟩
      constructor <;> [skip; constructor <;> [skip; constructor]] <;>
        linarith only [c1,c2,c3,c4,w,(hbox (9 : Fin 17)).2.2.1,(hbox (9 : Fin 17)).2.2.2.1,
          (hbox (9 : Fin 17)).2.2.2.2.1,left]
    · have c := (hbox (13 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (13 : Fin 17)).1 (hbox (13 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,⟨c2,c3⟩,c4,c5⟩
      repeat' apply And.intro
      all_goals linarith only [c1,c2,c3,c4,c5,gap.2.1,gap.2.2,hb.1,hb.2.1,hb.2.2.2.1,hb.2.2.2.2]
    · have c := (hbox (15 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (15 : Fin 17)).1 (hbox (15 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,⟨c2,c3⟩,c4,c5⟩
      repeat' apply And.intro
      all_goals linarith only [c1,c2,c3,c4,c5,gap.2.1,gap.2.2,hb.1,hb.2.1,hb.2.2.2.1,hb.2.2.2.2]
    · have c := (hbox (16 : Fin 17)).2.2.2.2.2.2
      have w := width_one _ _ (hbox (16 : Fin 17)).1 (hbox (16 : Fin 17)).2.1
      norm_num at c
      norm_num [t1528_box,t1528_owner]
      rcases c with ⟨c1,⟨c2,c3⟩,c4,c5⟩
      repeat' apply And.intro
      all_goals linarith only [c1,c2,c3,c4,c5,gap.2.1,gap.2.2,hb.1,hb.2.1,hb.2.2.2.1,hb.2.2.2.2]
  rcases bounds with ⟨lx,hx,ly,hy,ul,ur,hb'⟩
  exact ⟨lx,hx,ly,hy,by linarith only [h.2.2.1],by linarith only [h.2.2.2.1],
    by linarith only [h.2.2.2.2.1],by linarith only [h.2.2.2.2.2.1],ul,ur,hb'⟩
-- END initial data
-- BEGIN start box
namespace LowerGeometry

private def binWall (t : LowerAngleRanges.Band) : Int :=
  max 5000 (5*(t.al + max 0 (max t.bl (-t.bh))))

def startBox (k : Fin 6) (t : LowerAngleRanges.Band) : LowerOctagon.H :=
  let p := t1528_box k
  let w := binWall t
  let xl := max w p.1
  let xh := min (46610-w) p.2.1
  let yl := max w p.2.2.1
  let yh := min (46610-w) p.2.2.2
  #[xh,xh+yh,yh,(if k=5 then min (yh-xl) 0 else yh-xl),-xl,
    (if k=4 ∨ k=5 then min (-xl-yl) (-46610) else -xl-yl),-yl,
    (if k=4 then min (xh-yl) 0 else xh-yl)]

private theorem basicBox : ∀ k : Fin 6,
    5000 ≤ (t1528_box k).1 ∧ (t1528_box k).2.1 ≤ 41610 ∧
    5000 ≤ (t1528_box k).2.2.1 ∧ (t1528_box k).2.2.2 ≤ 41610 := by decide

theorem startBox_sound {k : Fin 6} {t : LowerAngleRanges.Band} {X Y A B : ℝ}
    (h : T1528Initial k X Y A B) (ht : LowerAngleRanges.Fit t A B) :
    LowerOctagon.Holds (startBox k t) X Y := by
  obtain ⟨w₁,w₂,w₃,w₄⟩ := basicBox k
  have lw₁ : (5000:ℝ) ≤ ((t1528_box k).1:ℝ) := by exact_mod_cast w₁
  have lw₂ : ((t1528_box k).2.1:ℝ) ≤ 41610 := by exact_mod_cast w₂
  have lw₃ : (5000:ℝ) ≤ ((t1528_box k).2.2.1:ℝ) := by exact_mod_cast w₃
  have lw₄ : ((t1528_box k).2.2.2:ℝ) ≤ 41610 := by exact_mod_cast w₄
  obtain ⟨ha,_,hb₁,hb₂⟩ := ht
  have absBound : (((max 0 (max t.bl (-t.bh))) : Int) : ℝ) ≤ 1000*|B| := by
    push_cast
    rw [←abs_of_nonneg (show (0:ℝ)≤1000 by norm_num), ←abs_mul] at *
    exact max_le (abs_nonneg _) (max_le (hb₁.trans (le_abs_self _))
      ((neg_le_neg hb₂).trans (neg_le_abs _)))
  have wallBound : (5*(t.al + max 0 (max t.bl (-t.bh))) : Int) ≤
      (10000*(A+|B|)/2 : ℝ) := by
    push_cast at absBound ⊢
    linarith only [ha, absBound]
  have wx : (binWall t : ℝ) ≤ X := by
    simp only [binWall, Int.cast_max, Int.cast_ofNat, max_le_iff]
    exact ⟨lw₁.trans h.xlo,wallBound.trans h.wallXL⟩
  have wx' : (binWall t : ℝ) ≤ 46610-X := by
    simp only [binWall, Int.cast_max, Int.cast_ofNat, max_le_iff]
    exact ⟨by linarith only [lw₂,h.xhi],wallBound.trans h.wallXH⟩
  have wy : (binWall t : ℝ) ≤ Y := by
    simp only [binWall, Int.cast_max, Int.cast_ofNat, max_le_iff]
    exact ⟨lw₃.trans h.ylo,wallBound.trans h.wallYL⟩
  have wy' : (binWall t : ℝ) ≤ 46610-Y := by
    simp only [binWall, Int.cast_max, Int.cast_ofNat, max_le_iff]
    exact ⟨by linarith only [lw₄,h.yhi],wallBound.trans h.wallYH⟩
  let xl := max (binWall t) (t1528_box k).1
  let xh := min (46610-binWall t) (t1528_box k).2.1
  let yl := max (binWall t) (t1528_box k).2.2.1
  let yh := min (46610-binWall t) (t1528_box k).2.2.2
  have x₁ : (xl:ℝ) ≤ X := by simpa only [xl,Int.cast_max,max_le_iff] using And.intro wx h.xlo
  have x₂ : X ≤ (xh:ℝ) := by
    simp only [xh,Int.cast_min,Int.cast_sub,Int.cast_ofNat,le_min_iff]
    exact ⟨by linarith only [wx'],h.xhi⟩
  have y₁ : (yl:ℝ) ≤ Y := by simpa only [yl,Int.cast_max,max_le_iff] using And.intro wy h.ylo
  have y₂ : Y ≤ (yh:ℝ) := by
    simp only [yh,Int.cast_min,Int.cast_sub,Int.cast_ofNat,le_min_iff]
    exact ⟨by linarith only [wy'],h.yhi⟩
  change X ≤ (xh:ℝ) ∧ X+Y ≤ ((xh+yh : Int):ℝ) ∧ Y ≤ (yh:ℝ) ∧
    -X+Y ≤ ((if k=5 then min (yh-xl) 0 else yh-xl : Int):ℝ) ∧
    -X ≤ ((-xl:Int):ℝ) ∧
    -X-Y ≤ ((if k=4 ∨ k=5 then min (-xl-yl) (-46610) else -xl-yl : Int):ℝ) ∧
    -Y ≤ ((-yl:Int):ℝ) ∧
    X-Y ≤ ((if k=4 then min (xh-yl) 0 else xh-yl : Int):ℝ)
  refine ⟨x₂,by push_cast; linarith only [x₂,y₂],y₂,?_,by push_cast; linarith only [x₁],?_,
    by push_cast; linarith only [y₁],?_⟩
  · split_ifs with hk
    · push_cast
      exact le_min (by linarith only [x₁,y₂]) (by linarith only [(h.upperRight hk).1])
    · push_cast; linarith only [x₁,y₂]
  · split_ifs with hk
    · push_cast
      have s : 46610 ≤ X+Y := hk.elim (fun e => (h.upperLeft e).2) (fun e => (h.upperRight e).2)
      exact le_min (by linarith only [x₁,y₁]) (by linarith only [s])
    · push_cast; linarith only [x₁,y₁]
  · split_ifs with hk
    · push_cast
      exact le_min (by linarith only [x₂,y₁]) (h.upperLeft hk).1
    · push_cast; linarith only [x₂,y₁]

end LowerGeometry
-- END start box
-- BEGIN six-stage wrapper
namespace LowerGeometry
open LowerCertificateReplay LowerAngleRanges

def seeds (k : Fin 6) (bs : List Band) : List Frame :=
  bs.map fun t => ⟨t, LowerOctagon.close2 (startBox k t)⟩

private theorem seedStage {k : Fin 6} {bs : List Band} {x y a b : ℝ}
    (ini : T1528Initial k (10000*x) (10000*y) a b) (ang : ∃ q ∈ bs, Fit q a b) :
    Seen (seeds k bs) x y a b := by
  obtain ⟨q,hq,hf⟩ := ang
  refine ⟨⟨q, LowerOctagon.close2 (startBox k q)⟩, List.mem_map.mpr ⟨q,hq,rfl⟩, hf, ?_⟩
  exact LowerOctagon.close2_sound (startBox_sound ini hf)

private theorem stageFromTwo {k : Fin 6} {p r : List Frame} {recs : List Rec}
    {x y a b xp yp ap bp xr yr ar br : ℝ}
    (ini : T1528Initial k (10000*x) (10000*y) a b)
    (ang : ∃ q ∈ recs.map Rec.band, Fit q a b)
    (hp : Seen p xp yp ap bp) (hr : Seen r xr yr ar br)
    (u : a^2+b^2=1) (up : ap^2+bp^2=1) (ur : ar^2+br^2=1)
    (sp : Sep a b ap bp (xp-x) (yp-y)) (sr : Sep a b ar br (xr-x) (yr-y))
    (c : certified (startBox k) p r recs = true) :
    Seen (bankOf recs) x y a b := by
  apply stage ang (fun _ hf => startBox_sound ini hf) _ c
  intro q hf s lens h e
  cases s with
  | false => exact excludesGrouped_sound u up hf hp sp e
  | true => exact excludesGrouped_sound u ur hf hr sr e

private theorem owner_injective : Function.Injective t1528_owner := by decide

theorem six_stage
    (bs ps : List Band) (r1 r3 r4 r5 : List Rec)
    (cb : covered false bs = true) (cp : covered true ps = true)
    (m1 : r1.map Rec.band = bs) (m3 : r3.map Rec.band = ps)
    (m4 : r4.map Rec.band = ps) (m5 : r5.map Rec.band = bs)
    (c1 : certified (startBox 1) (seeds 0 bs) (seeds 0 bs) r1 = true)
    (c3 : certified (startBox 3) (seeds 2 bs) (seeds 2 bs) r3 = true)
    (c4 : certified (startBox 4) (bankOf r3) (bankOf r3) r4 = true)
    (c5 : certified (startBox 5) (bankOf r1) (bankOf r4) r5 = true)
    (cend : bankOf r5 = [])
    (x y a b : Fin 17 → ℝ)
    (hinit : t1528_initial_data x y a b)
    (hunit : ∀ i, (a i)^2+(b i)^2=1)
    (hnorm : ∀ i, |b i| ≤ a i)
    (hsep : ∀ i j, i≠j → Sep (a i) (b i) (a j) (b j) (x j-x i) (y j-y i)) : False := by
  let obs (p : List Frame) (k : Fin 6) := Seen p (x (t1528_owner k)) (y (t1528_owner k))
      (a (t1528_owner k)) (b (t1528_owner k))
  let ang (p : List Band) (k : Fin 6) := ∃ t ∈ p, Fit t (a (t1528_owner k)) (b (t1528_owner k))
  have allAngles (k : Fin 6) : ang bs k := by
    obtain ⟨q,hq,_,hf⟩ := exists_fit false bs cb (hunit (t1528_owner k)) (hnorm (t1528_owner k)) (by simp)
    exact ⟨q,hq,hf⟩
  have posAngles (k : Fin 6) (hk : k=3 ∨ k=4) : ang ps k := by
    obtain ⟨q,hq,_,hf⟩ := exists_fit true ps cp (hunit (t1528_owner k)) (hnorm (t1528_owner k))
      (fun _ => (hinit k).positive hk)
    exact ⟨q,hq,hf⟩
  have separated (k l : Fin 6) (hkl : k≠l) := hsep (t1528_owner k) (t1528_owner l)
    (fun h => hkl (owner_injective h))
  have chain {k p r : Fin 6} {P R : List Frame} {recs : List Rec}
      (ha : ang (recs.map Rec.band) k) (o1 : obs P p) (o2 : obs R r)
      (n1 : k≠p) (n2 : k≠r) (c : certified (startBox k) P R recs = true) :
      obs (bankOf recs) k :=
    stageFromTwo (hinit k) ha o1 o2 (hunit _) (hunit _) (hunit _)
      (separated k p n1) (separated k r n2) c
  have o0 : obs (seeds 0 bs) 0 := seedStage (hinit 0) (allAngles 0)
  have o2 : obs (seeds 2 bs) 2 := seedStage (hinit 2) (allAngles 2)
  have o1 : obs (bankOf r1) 1 :=
    chain (m1 ▸ allAngles 1) o0 o0 (by decide) (by decide) c1
  have o3 : obs (bankOf r3) 3 :=
    chain (m3 ▸ posAngles 3 (Or.inl rfl)) o2 o2 (by decide) (by decide) c3
  have o4 : obs (bankOf r4) 4 :=
    chain (m4 ▸ posAngles 4 (Or.inr rfl)) o3 o3 (by decide) (by decide) c4
  have o5 : obs (bankOf r5) 5 :=
    chain (m5 ▸ allAngles 5) o1 o4 (by decide) (by decide) c5
  obtain ⟨f,hf,_⟩ := o5
  simp only [cend,List.not_mem_nil] at hf

end LowerGeometry
-- END six-stage wrapper

namespace LowerCertificateData

open LowerGeometry LowerCertificateReplay LowerAngleRanges

def b0 : Band := ⟨706,720,-708,-694⟩

def b1 : Band := ⟨719,735,-694,-679⟩

def b2 : Band := ⟨734,748,-679,-664⟩

def b3 : Band := ⟨747,761,-664,-649⟩

def b4 : Band := ⟨760,773,-649,-635⟩

def b5 : Band := ⟨772,785,-635,-620⟩

def b6 : Band := ⟨784,797,-620,-605⟩

def b7 : Band := ⟨796,808,-605,-590⟩

def b8 : Band := ⟨807,818,-590,-576⟩

def b9 : Band := ⟨817,828,-576,-561⟩

def b10 : Band := ⟨827,838,-561,-546⟩

def b11 : Band := ⟨837,848,-546,-531⟩

def b12 : Band := ⟨847,856,-531,-517⟩

def b13 : Band := ⟨855,865,-517,-502⟩

def b14 : Band := ⟨864,874,-502,-487⟩

def b15 : Band := ⟨873,882,-487,-472⟩

def b16 : Band := ⟨881,889,-472,-458⟩

def b17 : Band := ⟨888,897,-458,-443⟩

def b18 : Band := ⟨896,904,-443,-428⟩

def b19 : Band := ⟨903,911,-428,-413⟩

def b20 : Band := ⟨910,917,-413,-399⟩

def b21 : Band := ⟨916,924,-399,-384⟩

def b22 : Band := ⟨923,930,-384,-369⟩

def b23 : Band := ⟨929,936,-369,-354⟩

def b24 : Band := ⟨935,941,-354,-340⟩

def b25 : Band := ⟨940,946,-340,-325⟩

def b26 : Band := ⟨945,951,-325,-310⟩

def b27 : Band := ⟨950,956,-310,-295⟩

def b28 : Band := ⟨955,960,-295,-281⟩

def b29 : Band := ⟨959,964,-281,-266⟩

def b30 : Band := ⟨963,968,-266,-251⟩

def b31 : Band := ⟨967,972,-251,-236⟩

def b32 : Band := ⟨971,976,-236,-222⟩

def b33 : Band := ⟨975,979,-222,-207⟩

def b34 : Band := ⟨978,982,-207,-192⟩

def b35 : Band := ⟨981,985,-192,-177⟩

def b36 : Band := ⟨984,987,-177,-163⟩

def b37 : Band := ⟨986,989,-163,-148⟩

def b38 : Band := ⟨988,992,-148,-133⟩

def b39 : Band := ⟨991,994,-133,-118⟩

def b40 : Band := ⟨993,995,-118,-104⟩

def b41 : Band := ⟨994,997,-104,-89⟩

def b42 : Band := ⟨996,998,-89,-74⟩

def b43 : Band := ⟨997,999,-74,-59⟩

def b44 : Band := ⟨998,999,-59,-45⟩

def b45 : Band := ⟨998,1000,-45,-30⟩

def b46 : Band := ⟨999,1000,-30,-15⟩

def b47 : Band := ⟨999,1001,-15,0⟩

def b48 : Band := ⟨999,1001,0,14⟩

def b49 : Band := ⟨999,1000,14,29⟩

def b50 : Band := ⟨999,1000,29,44⟩

def b51 : Band := ⟨998,1000,44,59⟩

def b52 : Band := ⟨997,999,59,73⟩

def b53 : Band := ⟨996,998,73,88⟩

def b54 : Band := ⟨994,997,88,103⟩

def b55 : Band := ⟨993,995,103,118⟩

def b56 : Band := ⟨991,994,118,132⟩

def b57 : Band := ⟨989,992,132,147⟩

def b58 : Band := ⟨986,990,147,162⟩

def b59 : Band := ⟨984,987,162,177⟩

def b60 : Band := ⟨981,985,177,191⟩

def b61 : Band := ⟨978,982,191,206⟩

def b62 : Band := ⟨975,979,206,221⟩

def b63 : Band := ⟨971,976,221,236⟩

def b64 : Band := ⟨968,972,236,250⟩

def b65 : Band := ⟨964,969,250,265⟩

def b66 : Band := ⟨960,965,265,280⟩

def b67 : Band := ⟨955,961,280,295⟩

def b68 : Band := ⟨951,956,295,309⟩

def b69 : Band := ⟨946,952,309,324⟩

def b70 : Band := ⟨940,947,324,339⟩

def b71 : Band := ⟨935,941,339,354⟩

def b72 : Band := ⟨929,936,354,368⟩

def b73 : Band := ⟨923,930,368,383⟩

def b74 : Band := ⟨917,924,383,398⟩

def b75 : Band := ⟨910,918,398,413⟩

def b76 : Band := ⟨904,911,413,427⟩

def b77 : Band := ⟨897,905,427,442⟩

def b78 : Band := ⟨889,898,442,457⟩

def b79 : Band := ⟨881,890,457,472⟩

def b80 : Band := ⟨873,882,472,486⟩

def b81 : Band := ⟨865,874,486,501⟩

def b82 : Band := ⟨856,866,501,516⟩

def b83 : Band := ⟨847,857,516,531⟩

def b84 : Band := ⟨838,848,531,545⟩

def b85 : Band := ⟨828,839,545,560⟩

def b86 : Band := ⟨818,829,560,575⟩

def b87 : Band := ⟨807,819,575,590⟩

def b88 : Band := ⟨796,808,590,604⟩

def b89 : Band := ⟨785,797,604,619⟩

def b90 : Band := ⟨773,786,619,634⟩

def b91 : Band := ⟨760,774,634,649⟩

def b92 : Band := ⟨748,761,649,663⟩

def b93 : Band := ⟨735,749,663,678⟩

def b94 : Band := ⟨720,736,678,693⟩

def b95 : Band := ⟨706,721,693,708⟩

def bands : List Band := [b0,
 b1,
 b2,
 b3,
 b4,
 b5,
 b6,
 b7,
 b8,
 b9,
 b10,
 b11,
 b12,
 b13,
 b14,
 b15,
 b16,
 b17,
 b18,
 b19,
 b20,
 b21,
 b22,
 b23,
 b24,
 b25,
 b26,
 b27,
 b28,
 b29,
 b30,
 b31,
 b32,
 b33,
 b34,
 b35,
 b36,
 b37,
 b38,
 b39,
 b40,
 b41,
 b42,
 b43,
 b44,
 b45,
 b46,
 b47,
 b48,
 b49,
 b50,
 b51,
 b52,
 b53,
 b54,
 b55,
 b56,
 b57,
 b58,
 b59,
 b60,
 b61,
 b62,
 b63,
 b64,
 b65,
 b66,
 b67,
 b68,
 b69,
 b70,
 b71,
 b72,
 b73,
 b74,
 b75,
 b76,
 b77,
 b78,
 b79,
 b80,
 b81,
 b82,
 b83,
 b84,
 b85,
 b86,
 b87,
 b88,
 b89,
 b90,
 b91,
 b92,
 b93,
 b94,
 b95]

def posBands : List Band := [b48,
 b49,
 b50,
 b51,
 b52,
 b53,
 b54,
 b55,
 b56,
 b57,
 b58,
 b59,
 b60,
 b61,
 b62,
 b63,
 b64,
 b65,
 b66,
 b67,
 b68,
 b69,
 b70,
 b71,
 b72,
 b73,
 b74,
 b75,
 b76,
 b77,
 b78,
 b79,
 b80,
 b81,
 b82,
 b83,
 b84,
 b85,
 b86,
 b87,
 b88,
 b89,
 b90,
 b91,
 b92,
 b93,
 b94,
 b95]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem coverAll : covered false bands = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem coverPos : covered true posBands = true := by decide +kernel

def bank0 : List Frame := [⟨b0,#[79220,104870,25650,-41920,-67570,-81570,-14000,65220]⟩,
 ⟨b1,#[79240,104890,25650,-41920,-67570,-81550,-13980,65260]⟩,
 ⟨b2,#[79240,104890,25650,-41920,-67570,-81550,-13980,65260]⟩,
 ⟨b3,#[79260,104910,25650,-41920,-67570,-81530,-13960,65300]⟩,
 ⟨b4,#[79270,104920,25650,-41920,-67570,-81520,-13950,65320]⟩,
 ⟨b5,#[79300,104950,25650,-41920,-67570,-81490,-13920,65380]⟩,
 ⟨b6,#[79330,104980,25650,-41920,-67570,-81460,-13890,65440]⟩,
 ⟨b7,#[79360,105010,25650,-41920,-67570,-81430,-13860,65500]⟩,
 ⟨b8,#[79390,105040,25650,-41920,-67570,-81400,-13830,65560]⟩,
 ⟨b9,#[79440,105090,25650,-41920,-67570,-81350,-13780,65660]⟩,
 ⟨b10,#[79490,105140,25650,-41920,-67570,-81300,-13730,65760]⟩,
 ⟨b11,#[79540,105190,25650,-41920,-67570,-81250,-13680,65860]⟩,
 ⟨b12,#[79580,105230,25650,-41920,-67570,-81210,-13640,65940]⟩,
 ⟨b13,#[79650,105300,25650,-41920,-67570,-81140,-13570,66080]⟩,
 ⟨b14,#[79710,105360,25650,-41920,-67570,-81080,-13510,66200]⟩,
 ⟨b15,#[79770,105420,25650,-41920,-67570,-81020,-13450,66320]⟩,
 ⟨b16,#[79830,105480,25650,-41920,-67570,-80960,-13390,66440]⟩,
 ⟨b17,#[79910,105560,25650,-41920,-67570,-80880,-13310,66600]⟩,
 ⟨b18,#[79980,105630,25650,-41920,-67570,-80810,-13240,66740]⟩,
 ⟨b19,#[80060,105710,25650,-41920,-67570,-80730,-13160,66900]⟩,
 ⟨b20,#[80130,105780,25650,-41920,-67570,-80660,-13090,67040]⟩,
 ⟨b21,#[80220,105870,25650,-41920,-67570,-80570,-13000,67220]⟩,
 ⟨b22,#[80300,105950,25650,-41920,-67570,-80490,-12920,67380]⟩,
 ⟨b23,#[80390,106040,25650,-41920,-67570,-80400,-12830,67560]⟩,
 ⟨b24,#[80470,106120,25650,-41920,-67570,-80320,-12750,67720]⟩,
 ⟨b25,#[80570,106220,25650,-41920,-67570,-80220,-12650,67920]⟩,
 ⟨b26,#[80670,106320,25650,-41920,-67570,-80120,-12550,68120]⟩,
 ⟨b27,#[80770,106420,25650,-41920,-67570,-80020,-12450,68320]⟩,
 ⟨b28,#[80860,106510,25650,-41920,-67570,-79930,-12360,68500]⟩,
 ⟨b29,#[80970,106620,25650,-41920,-67570,-79820,-12250,68720]⟩,
 ⟨b30,#[81080,106730,25650,-41920,-67570,-79710,-12140,68940]⟩,
 ⟨b31,#[81190,106840,25650,-41920,-67570,-79600,-12030,69160]⟩,
 ⟨b32,#[81290,106940,25650,-41920,-67570,-79500,-11930,69360]⟩,
 ⟨b33,#[81400,107050,25650,-41920,-67570,-79390,-11820,69580]⟩,
 ⟨b34,#[81520,107170,25650,-41920,-67570,-79270,-11700,69820]⟩,
 ⟨b35,#[81640,107290,25650,-41920,-67570,-79150,-11580,70060]⟩,
 ⟨b36,#[81750,107400,25650,-41920,-67570,-79040,-11470,70280]⟩,
 ⟨b37,#[81880,107530,25650,-41920,-67570,-78910,-11340,70540]⟩,
 ⟨b38,#[82010,107660,25650,-41920,-67570,-78780,-11210,70800]⟩,
 ⟨b39,#[82130,107780,25650,-41920,-67570,-78660,-11090,71040]⟩,
 ⟨b40,#[82250,107900,25650,-41920,-67570,-78540,-10970,71280]⟩,
 ⟨b41,#[82390,108040,25650,-41920,-67570,-78400,-10830,71560]⟩,
 ⟨b42,#[82520,108170,25650,-41920,-67570,-78270,-10700,71820]⟩,
 ⟨b43,#[82660,108310,25650,-41920,-67570,-78130,-10560,72100]⟩,
 ⟨b44,#[82790,108440,25650,-41920,-67570,-78000,-10430,72360]⟩,
 ⟨b45,#[82940,108590,25650,-41920,-67570,-77850,-10280,72660]⟩,
 ⟨b46,#[83080,108730,25650,-41920,-67570,-77710,-10140,72940]⟩,
 ⟨b47,#[83220,108870,25650,-41920,-67570,-77570,-10000,73220]⟩,
 ⟨b48,#[83220,108870,25650,-41920,-67570,-77570,-10000,73220]⟩,
 ⟨b49,#[83090,108740,25650,-41920,-67570,-77700,-10130,72960]⟩,
 ⟨b50,#[82940,108590,25650,-41920,-67570,-77850,-10280,72660]⟩,
 ⟨b51,#[82800,108450,25650,-41920,-67570,-77990,-10420,72380]⟩,
 ⟨b52,#[82660,108310,25650,-41920,-67570,-78130,-10560,72100]⟩,
 ⟨b53,#[82530,108180,25650,-41920,-67570,-78260,-10690,71840]⟩,
 ⟨b54,#[82400,108050,25650,-41920,-67570,-78390,-10820,71580]⟩,
 ⟨b55,#[82260,107910,25650,-41920,-67570,-78530,-10960,71300]⟩,
 ⟨b56,#[82130,107780,25650,-41920,-67570,-78660,-11090,71040]⟩,
 ⟨b57,#[82010,107660,25650,-41920,-67570,-78780,-11210,70800]⟩,
 ⟨b58,#[81890,107540,25650,-41920,-67570,-78900,-11330,70560]⟩,
 ⟨b59,#[81760,107410,25650,-41920,-67570,-79030,-11460,70300]⟩,
 ⟨b60,#[81640,107290,25650,-41920,-67570,-79150,-11580,70060]⟩,
 ⟨b61,#[81530,107180,25650,-41920,-67570,-79260,-11690,69840]⟩,
 ⟨b62,#[81410,107060,25650,-41920,-67570,-79380,-11810,69600]⟩,
 ⟨b63,#[81300,106950,25650,-41920,-67570,-79490,-11920,69380]⟩,
 ⟨b64,#[81180,106830,25650,-41920,-67570,-79610,-12040,69140]⟩,
 ⟨b65,#[81080,106730,25650,-41920,-67570,-79710,-12140,68940]⟩,
 ⟨b66,#[80970,106620,25650,-41920,-67570,-79820,-12250,68720]⟩,
 ⟨b67,#[80870,106520,25650,-41920,-67570,-79920,-12350,68520]⟩,
 ⟨b68,#[80760,106410,25650,-41920,-67570,-80030,-12460,68300]⟩,
 ⟨b69,#[80670,106320,25650,-41920,-67570,-80120,-12550,68120]⟩,
 ⟨b70,#[80580,106230,25650,-41920,-67570,-80210,-12640,67940]⟩,
 ⟨b71,#[80480,106130,25650,-41920,-67570,-80310,-12740,67740]⟩,
 ⟨b72,#[80390,106040,25650,-41920,-67570,-80400,-12830,67560]⟩,
 ⟨b73,#[80310,105960,25650,-41920,-67570,-80480,-12910,67400]⟩,
 ⟨b74,#[80220,105870,25650,-41920,-67570,-80570,-13000,67220]⟩,
 ⟨b75,#[80140,105790,25650,-41920,-67570,-80650,-13080,67060]⟩,
 ⟨b76,#[80050,105700,25650,-41920,-67570,-80740,-13170,66880]⟩,
 ⟨b77,#[79980,105630,25650,-41920,-67570,-80810,-13240,66740]⟩,
 ⟨b78,#[79910,105560,25650,-41920,-67570,-80880,-13310,66600]⟩,
 ⟨b79,#[79840,105490,25650,-41920,-67570,-80950,-13380,66460]⟩,
 ⟨b80,#[79770,105420,25650,-41920,-67570,-81020,-13450,66320]⟩,
 ⟨b81,#[79710,105360,25650,-41920,-67570,-81080,-13510,66200]⟩,
 ⟨b82,#[79650,105300,25650,-41920,-67570,-81140,-13570,66080]⟩,
 ⟨b83,#[79590,105240,25650,-41920,-67570,-81200,-13630,65960]⟩,
 ⟨b84,#[79530,105180,25650,-41920,-67570,-81260,-13690,65840]⟩,
 ⟨b85,#[79490,105140,25650,-41920,-67570,-81300,-13730,65760]⟩,
 ⟨b86,#[79440,105090,25650,-41920,-67570,-81350,-13780,65660]⟩,
 ⟨b87,#[79400,105050,25650,-41920,-67570,-81390,-13820,65580]⟩,
 ⟨b88,#[79360,105010,25650,-41920,-67570,-81430,-13860,65500]⟩,
 ⟨b89,#[79330,104980,25650,-41920,-67570,-81460,-13890,65440]⟩,
 ⟨b90,#[79300,104950,25650,-41920,-67570,-81490,-13920,65380]⟩,
 ⟨b91,#[79280,104930,25650,-41920,-67570,-81510,-13940,65340]⟩,
 ⟨b92,#[79250,104900,25650,-41920,-67570,-81540,-13970,65280]⟩,
 ⟨b93,#[79240,104890,25650,-41920,-67570,-81550,-13980,65260]⟩,
 ⟨b94,#[79240,104890,25650,-41920,-67570,-81550,-13980,65260]⟩,
 ⟨b95,#[79230,104880,25650,-41920,-67570,-81560,-13990,65240]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq0 : seeds 0 bands = bank0 := by rfl

def bank1 : List Frame := [⟨b0,#[79220,118978,39758,-25392,-65150,-90800,-25650,49088]⟩,
 ⟨b1,#[79240,118998,39758,-25392,-65150,-90800,-25650,49216]⟩,
 ⟨b2,#[79240,118998,39758,-25392,-65150,-90800,-25650,49216]⟩,
 ⟨b3,#[79260,119018,39758,-25392,-65150,-90800,-25650,49344]⟩,
 ⟨b4,#[79270,119028,39758,-25392,-65150,-90800,-25650,49408]⟩,
 ⟨b5,#[79300,119058,39758,-25392,-65150,-90800,-25650,49472]⟩,
 ⟨b6,#[79330,119088,39758,-25392,-65150,-90800,-25650,49600]⟩,
 ⟨b7,#[79360,119118,39758,-25392,-65150,-90800,-25650,49664]⟩,
 ⟨b8,#[79390,119148,39758,-25392,-65150,-90800,-25650,49792]⟩,
 ⟨b9,#[79440,119198,39758,-25392,-65150,-90800,-25650,49920]⟩,
 ⟨b10,#[79490,119248,39758,-25392,-65150,-90800,-25650,49984]⟩,
 ⟨b11,#[79540,119298,39758,-25392,-65150,-90800,-25650,50112]⟩,
 ⟨b12,#[79580,119338,39758,-25392,-65150,-90800,-25650,50176]⟩,
 ⟨b13,#[79650,119408,39758,-25392,-65150,-90800,-25650,50304]⟩,
 ⟨b14,#[79710,119468,39758,-25392,-65150,-90800,-25650,50432]⟩,
 ⟨b15,#[79770,119528,39758,-25392,-65150,-90800,-25650,50560]⟩,
 ⟨b16,#[79830,119588,39758,-25392,-65150,-90800,-25650,50624]⟩,
 ⟨b17,#[79910,119668,39758,-25392,-65150,-90800,-25650,50752]⟩,
 ⟨b18,#[79980,119738,39758,-25392,-65150,-90800,-25650,50880]⟩,
 ⟨b19,#[80060,119818,39758,-25392,-65150,-90800,-25650,51008]⟩,
 ⟨b20,#[80130,119888,39758,-25392,-65150,-90800,-25650,51072]⟩,
 ⟨b21,#[80220,119978,39758,-25392,-65150,-90800,-25650,51200]⟩,
 ⟨b22,#[80300,120058,39758,-25392,-65150,-90800,-25650,51264]⟩,
 ⟨b23,#[80390,120148,39758,-25392,-65150,-90800,-25650,51456]⟩,
 ⟨b24,#[80470,120228,39758,-25392,-65150,-90800,-25650,51520]⟩,
 ⟨b25,#[80570,120328,39758,-25392,-65150,-90800,-25650,51648]⟩,
 ⟨b26,#[80670,120428,39758,-25392,-65150,-90800,-25650,51712]⟩,
 ⟨b27,#[80770,120528,39758,-25392,-65150,-90800,-25650,51904]⟩,
 ⟨b28,#[80860,120618,39758,-25392,-65150,-90800,-25650,51968]⟩,
 ⟨b29,#[80970,120728,39758,-25392,-65150,-90800,-25650,52096]⟩,
 ⟨b30,#[81080,120838,39758,-25392,-65150,-90800,-25650,52160]⟩,
 ⟨b31,#[81190,120948,39758,-25392,-65150,-90800,-25650,52288]⟩,
 ⟨b32,#[81290,121048,39758,-25392,-65150,-90800,-25650,52352]⟩,
 ⟨b33,#[81400,121158,39758,-25392,-65150,-90800,-25650,52480]⟩,
 ⟨b34,#[81520,121278,39758,-25392,-65150,-90800,-25650,52544]⟩,
 ⟨b35,#[81640,121398,39758,-25392,-65150,-90800,-25650,52672]⟩,
 ⟨b36,#[81750,121508,39758,-25392,-65150,-90800,-25650,52736]⟩,
 ⟨b37,#[81880,121638,39758,-25392,-65150,-90800,-25650,52864]⟩,
 ⟨b38,#[82010,121768,39758,-25392,-65150,-90800,-25650,52992]⟩,
 ⟨b39,#[82130,121888,39758,-25392,-65150,-90800,-25650,53056]⟩,
 ⟨b40,#[82250,122008,39758,-25392,-65150,-90800,-25650,53120]⟩,
 ⟨b41,#[82390,122148,39758,-25392,-65150,-90800,-25650,53248]⟩,
 ⟨b42,#[82520,122278,39758,-25392,-65150,-90800,-25650,53312]⟩,
 ⟨b43,#[82660,122418,39758,-25392,-65150,-90800,-25650,53376]⟩,
 ⟨b44,#[82790,122548,39758,-25392,-65150,-90800,-25650,53440]⟩,
 ⟨b45,#[82940,122698,39758,-25392,-65150,-90800,-25650,53568]⟩,
 ⟨b46,#[83080,122838,39758,-25392,-65150,-90800,-25650,53568]⟩,
 ⟨b47,#[83220,122978,39758,-25392,-65150,-90800,-25650,53568]⟩,
 ⟨b48,#[83220,122978,39758,-25392,-65150,-90800,-25650,53504]⟩,
 ⟨b49,#[83090,122848,39758,-25392,-65150,-90800,-25650,53248]⟩,
 ⟨b50,#[82940,122698,39758,-25392,-65150,-90800,-25650,52928]⟩,
 ⟨b51,#[82800,122558,39758,-25392,-65150,-90800,-25650,52672]⟩,
 ⟨b52,#[82660,122418,39758,-25392,-65150,-90800,-25650,52416]⟩,
 ⟨b53,#[82530,122288,39758,-25392,-65150,-90800,-25650,52160]⟩,
 ⟨b54,#[82400,122158,39758,-25392,-65150,-90800,-25650,51904]⟩,
 ⟨b55,#[82260,122018,39758,-25392,-65150,-90800,-25650,51584]⟩,
 ⟨b56,#[82130,121888,39758,-25392,-65150,-90800,-25650,51328]⟩,
 ⟨b57,#[82010,121768,39758,-25392,-65150,-90800,-25650,51072]⟩,
 ⟨b58,#[81890,121648,39758,-25392,-65150,-90800,-25650,50880]⟩,
 ⟨b59,#[81760,121518,39758,-25392,-65150,-90800,-25650,50624]⟩,
 ⟨b60,#[81640,121398,39758,-25392,-65150,-90800,-25650,50368]⟩,
 ⟨b61,#[81530,121288,39758,-25392,-65150,-90800,-25650,50176]⟩,
 ⟨b62,#[81410,121168,39758,-25392,-65150,-90800,-25650,49920]⟩,
 ⟨b63,#[81300,121058,39758,-25392,-65150,-90800,-25650,49664]⟩,
 ⟨b64,#[81180,120938,39758,-25392,-65150,-92990,-27840,49472]⟩,
 ⟨b65,#[81080,120838,39758,-25392,-65150,-92862,-27712,49280]⟩,
 ⟨b66,#[80970,120728,39758,-25392,-65150,-92798,-27648,49024]⟩,
 ⟨b67,#[80870,120628,39758,-25392,-65150,-92670,-27520,48832]⟩,
 ⟨b68,#[80760,120518,39758,-25392,-65150,-92606,-27456,48640]⟩,
 ⟨b69,#[80670,120428,39758,-25392,-65150,-92478,-27328,48448]⟩,
 ⟨b70,#[80580,120338,39758,-25392,-65150,-92414,-27264,48256]⟩,
 ⟨b71,#[80480,120238,39758,-25392,-65150,-92350,-27200,48064]⟩,
 ⟨b72,#[80390,120148,39758,-25392,-65150,-92222,-27072,47872]⟩,
 ⟨b73,#[80310,120068,39758,-25392,-65150,-92158,-27008,47744]⟩,
 ⟨b74,#[80220,119978,39758,-25392,-65150,-92094,-26944,47552]⟩,
 ⟨b75,#[80140,119898,39758,-25392,-65150,-91966,-26816,47424]⟩,
 ⟨b76,#[80050,119808,39758,-25392,-65150,-91902,-26752,47488]⟩,
 ⟨b77,#[79980,119738,39758,-25392,-65150,-91838,-26688,47616]⟩,
 ⟨b78,#[79910,119668,39758,-25392,-65150,-91710,-26560,47680]⟩,
 ⟨b79,#[79840,119598,39758,-25392,-65150,-91646,-26496,47872]⟩,
 ⟨b80,#[79770,119528,39758,-25392,-65150,-91582,-26432,47936]⟩,
 ⟨b81,#[79710,119468,39758,-25392,-65150,-91518,-26368,48064]⟩,
 ⟨b82,#[79650,119408,39758,-25392,-65150,-91390,-26240,48064]⟩,
 ⟨b83,#[79590,119348,39758,-25392,-65150,-91326,-26176,48192]⟩,
 ⟨b84,#[79530,119288,39758,-25392,-65150,-91262,-26112,48256]⟩,
 ⟨b85,#[79490,119248,39758,-25392,-65150,-91198,-26048,48320]⟩,
 ⟨b86,#[79440,119198,39758,-25392,-65150,-91134,-25984,48384]⟩,
 ⟨b87,#[79400,119158,39758,-25392,-65150,-91006,-25856,48448]⟩,
 ⟨b88,#[79360,119118,39758,-25392,-65150,-91006,-25856,48512]⟩,
 ⟨b89,#[79330,119088,39758,-25392,-65150,-90878,-25728,48640]⟩,
 ⟨b90,#[79300,119058,39758,-25392,-65150,-90800,-25650,48640]⟩,
 ⟨b91,#[79280,119038,39758,-25392,-65150,-90800,-25650,48768]⟩,
 ⟨b92,#[79250,119008,39758,-25392,-65150,-90800,-25650,48832]⟩,
 ⟨b93,#[79240,118998,39758,-25392,-65150,-90800,-25650,48896]⟩,
 ⟨b94,#[79240,118998,39758,-25392,-65150,-90800,-25650,48960]⟩,
 ⟨b95,#[79230,118988,39758,-25392,-65150,-90800,-25650,49088]⟩]

def rows1c0 : List Rec := [⟨b0,[⟨false,7,24544,[1,1,1,1,1,2,3,4,6,8,10,10,10,13,11,7,3,2,1,1]⟩],some #[39610,59489,19879,-12696,-32575,-45400,-12825,24544]⟩,
 ⟨b1,[⟨false,7,24608,[1,1,1,1,1,1,2,3,4,6,8,11,9,10,13,11,7,3,2,1]⟩],some #[39620,59499,19879,-12696,-32575,-45400,-12825,24608]⟩,
 ⟨b2,[⟨false,7,24608,[1,1,1,1,1,1,1,2,3,4,6,8,10,9,9,13,12,7,4,2]⟩],some #[39620,59499,19879,-12696,-32575,-45400,-12825,24608]⟩,
 ⟨b3,[⟨false,7,24672,[2,1,1,1,1,1,2,2,3,5,7,10,9,9,12,13,10,5,2]⟩],some #[39630,59509,19879,-12696,-32575,-45400,-12825,24672]⟩]

def rows1c1 : List Rec := [⟨b4,[⟨false,7,24704,[2,1,1,1,1,1,1,2,3,4,6,8,10,8,9,13,13,8,4]⟩],some #[39635,59514,19879,-12696,-32575,-45400,-12825,24704]⟩,
 ⟨b5,[⟨false,7,24736,[2,1,1,1,1,1,1,1,1,2,3,4,6,9,8,7,9,13,13,8,4]⟩],some #[39650,59529,19879,-12696,-32575,-45400,-12825,24736]⟩,
 ⟨b6,[⟨false,7,24800,[3,1,1,1,1,1,1,1,2,3,4,6,9,8,7,9,13,14,8,3]⟩],some #[39665,59544,19879,-12696,-32575,-45400,-12825,24800]⟩,
 ⟨b7,[⟨false,7,24832,[3,2,1,1,1,1,1,1,2,3,4,6,8,8,6,8,13,14,9,4]⟩],some #[39680,59559,19879,-12696,-32575,-45400,-12825,24832]⟩]

def rows1c2 : List Rec := [⟨b8,[⟨false,7,24896,[3,2,1,1,1,1,1,1,1,2,3,4,6,8,7,6,8,14,15,8,3]⟩],some #[39695,59574,19879,-12696,-32575,-45400,-12825,24896]⟩,
 ⟨b9,[⟨false,7,24960,[4,2,1,1,1,1,1,1,1,2,3,5,7,8,6,7,10,15,13,7]⟩],some #[39720,59599,19879,-12696,-32575,-45400,-12825,24960]⟩,
 ⟨b10,[⟨false,7,24992,[4,2,2,1,1,1,1,1,1,2,3,5,7,7,6,6,9,15,14,7,1]⟩],some #[39745,59624,19879,-12696,-32575,-45400,-12825,24992]⟩,
 ⟨b11,[⟨false,7,25056,[4,3,2,1,1,1,1,1,1,2,3,5,6,7,6,5,8,14,16,8,1]⟩],some #[39770,59649,19879,-12696,-32575,-45400,-12825,25056]⟩]

def rows1c3 : List Rec := [⟨b12,[⟨false,7,25088,[5,3,2,1,1,1,1,1,2,3,5,6,6,6,4,7,13,17,10,2]⟩],some #[39790,59669,19879,-12696,-32575,-45400,-12825,25088]⟩,
 ⟨b13,[⟨false,7,25152,[5,3,2,1,1,1,1,1,1,1,2,3,4,5,6,5,4,5,10,17,12,6]⟩],some #[39825,59704,19879,-12696,-32575,-45400,-12825,25152]⟩,
 ⟨b14,[⟨false,7,25216,[5,4,2,1,1,1,1,1,1,1,2,3,4,5,6,5,4,6,12,18,10,3]⟩],some #[39855,59734,19879,-12696,-32575,-45400,-12825,25216]⟩,
 ⟨b15,[⟨false,7,25280,[6,4,2,1,1,1,1,1,1,1,2,3,4,5,5,5,4,6,13,18,10,2]⟩],some #[39885,59764,19879,-12696,-32575,-45400,-12825,25280]⟩]

def rows1c4 : List Rec := [⟨b16,[⟨false,7,25312,[6,4,2,2,1,1,1,1,1,1,2,3,4,5,5,4,4,6,13,18,10,2]⟩],some #[39915,59794,19879,-12696,-32575,-45400,-12825,25312]⟩,
 ⟨b17,[⟨false,7,25376,[6,4,3,2,1,1,1,1,1,1,2,3,4,4,4,4,4,4,9,17,14,6]⟩],some #[39955,59834,19879,-12696,-32575,-45400,-12825,25376]⟩,
 ⟨b18,[⟨false,7,25440,[6,4,3,2,1,1,1,1,2,1,2,3,4,4,4,4,3,4,9,18,13,6]⟩],some #[39990,59869,19879,-12696,-32575,-45400,-12825,25440]⟩,
 ⟨b19,[⟨false,7,25504,[6,5,3,2,1,1,1,2,1,1,2,3,4,4,4,4,3,5,13,19,11,1]⟩],some #[40030,59909,19879,-12696,-32575,-45400,-12825,25504]⟩]

def rows1c5 : List Rec := [⟨b20,[⟨false,7,25536,[7,5,3,2,1,1,1,1,1,1,1,2,3,3,4,4,4,3,5,13,19,11,1]⟩],some #[40065,59944,19879,-12696,-32575,-45400,-12825,25536]⟩,
 ⟨b21,[⟨false,7,25600,[7,5,3,2,2,1,1,1,1,1,1,2,2,3,3,3,3,3,2,3,7,17,15,8]⟩],some #[40110,59989,19879,-12696,-32575,-45400,-12825,25600]⟩,
 ⟨b22,[⟨false,7,25632,[7,5,4,2,2,1,1,1,1,1,1,1,2,2,3,3,3,3,2,2,4,11,20,12,2]⟩],some #[40150,60029,19879,-12696,-32575,-45400,-12825,25632]⟩,
 ⟨b23,[⟨false,7,25728,[7,6,4,2,2,1,2,2,1,2,2,3,3,3,3,3,3,8,19,14,6]⟩],some #[40195,60074,19879,-12696,-32575,-45400,-12825,25728]⟩]

def rows1c6 : List Rec := [⟨b24,[⟨false,7,25760,[7,6,4,3,2,1,1,2,1,1,2,2,3,3,3,3,2,3,8,19,14,6]⟩],some #[40235,60114,19879,-12696,-32575,-45400,-12825,25760]⟩,
 ⟨b25,[⟨false,7,25824,[7,6,4,3,2,1,1,2,1,1,1,1,2,2,3,3,3,2,2,4,12,19,12,2]⟩],some #[40285,60164,19879,-12696,-32575,-45400,-12825,25824]⟩,
 ⟨b26,[⟨false,7,25856,[7,6,4,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,3,10,20,12,4]⟩],some #[40335,60214,19879,-12696,-32575,-45400,-12825,25856]⟩,
 ⟨b27,[⟨false,7,25952,[8,6,4,3,2,2,1,2,2,1,2,2,2,2,2,2,2,2,4,13,18,12,2]⟩],some #[40385,60264,19879,-12696,-32575,-45400,-12825,25952]⟩]

def rows1c7 : List Rec := [⟨b28,[⟨false,7,25984,[8,6,5,3,2,2,1,2,1,1,1,2,2,2,2,2,2,2,2,5,17,15,10,1]⟩],some #[40430,60309,19879,-12696,-32575,-45400,-12825,25984]⟩,
 ⟨b29,[⟨false,7,26048,[8,6,5,3,3,2,1,2,1,1,1,1,2,2,2,2,2,2,1,4,14,17,11,3]⟩],some #[40485,60364,19879,-12696,-32575,-45400,-12825,26048]⟩,
 ⟨b30,[⟨false,7,26080,[8,6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,2,8,20,13,6]⟩],some #[40540,60419,19879,-12696,-32575,-45400,-12825,26080]⟩,
 ⟨b31,[⟨false,7,26144,[8,6,5,4,3,2,1,1,1,2,1,1,1,1,1,1,2,2,2,1,1,3,12,18,12,4]⟩],some #[40595,60474,19879,-12696,-32575,-45400,-12825,26144]⟩]

def rows1c8 : List Rec := [⟨b32,[⟨false,7,26176,[8,7,5,4,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,19,13,7]⟩],some #[40645,60524,19879,-12696,-32575,-45400,-12825,26176]⟩,
 ⟨b33,[⟨false,7,26240,[8,7,5,4,3,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,3,12,17,12,5]⟩],some #[40700,60579,19879,-12696,-32575,-45400,-12825,26240]⟩,
 ⟨b34,[⟨false,7,26272,[8,7,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,18,14,10,2]⟩],some #[40760,60639,19879,-12696,-32575,-45400,-12825,26272]⟩,
 ⟨b35,[⟨false,7,26336,[8,7,6,4,3,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,9,17,12,9]⟩],some #[40820,60699,19879,-12696,-32575,-45400,-12825,26336]⟩]

def rows1c9 : List Rec := [⟨b36,[⟨false,7,26368,[8,7,6,4,3,3,2,1,1,1,2,1,1,1,1,1,1,1,1,1,2,10,17,12,8]⟩],some #[40875,60754,19879,-12696,-32575,-45400,-12825,26368]⟩,
 ⟨b37,[⟨false,7,26432,[7,7,6,5,4,3,2,1,1,1,2,1,1,1,1,1,1,1,1,2,10,16,11,9,1]⟩],some #[40940,60819,19879,-12696,-32575,-45400,-12825,26432]⟩,
 ⟨b38,[⟨false,7,26496,[7,7,6,5,4,3,2,2,1,1,2,1,1,1,1,1,1,1,3,15,14,10,7]⟩],some #[41005,60884,19879,-12696,-32575,-45400,-12825,26496]⟩,
 ⟨b39,[⟨false,7,26528,[7,7,6,5,4,3,2,2,1,1,1,2,1,1,1,1,1,1,2,11,15,11,8,2]⟩],some #[41065,60944,19879,-12696,-32575,-45400,-12825,26528]⟩]

def rows1c10 : List Rec := [⟨b40,[⟨false,7,26560,[7,7,6,5,4,3,3,2,1,1,1,2,1,1,1,1,1,3,17,12,9,8]⟩],some #[41125,61004,19879,-12696,-32575,-45400,-12825,26560]⟩,
 ⟨b41,[⟨false,7,26624,[7,7,6,5,4,3,3,2,2,1,1,2,1,1,1,1,3,17,12,9,7,1]⟩],some #[41195,61074,19879,-12696,-32575,-45400,-12825,26624]⟩,
 ⟨b42,[⟨false,7,26656,[7,6,6,5,4,4,3,2,2,1,1,1,2,1,1,1,4,16,11,9,7,2]⟩],some #[41260,61139,19879,-12696,-32575,-45400,-12825,26656]⟩,
 ⟨b43,[⟨false,7,26688,[6,6,6,5,5,4,3,2,2,2,1,1,2,1,1,2,14,11,9,7,6]⟩],some #[41330,61209,19879,-12696,-32575,-45400,-12825,26688]⟩]

def rows1c11 : List Rec := [⟨b44,[⟨false,7,26720,[6,6,6,5,5,4,3,3,2,1,1,1,1,2,1,4,15,10,8,7,5]⟩],some #[41395,61274,19879,-12696,-32575,-45400,-12825,26720]⟩,
 ⟨b45,[⟨false,7,26784,[6,6,6,5,5,4,3,3,2,2,1,1,2,1,6,13,9,8,7,6]⟩],some #[41470,61349,19879,-12696,-32575,-45400,-12825,26784]⟩,
 ⟨b46,[⟨false,7,26784,[5,5,5,5,5,4,4,3,2,2,2,1,1,1,1,17,9,7,6,6,5]⟩],some #[41540,61419,19879,-12696,-32575,-45400,-12825,26784]⟩,
 ⟨b47,[⟨false,7,26784,[5,5,5,5,4,4,4,3,3,2,2,1,1,1,1,1,15,9,7,6,5,5,2]⟩],some #[41610,61489,19879,-12696,-32575,-45400,-12825,26784]⟩]

def rows1c12 : List Rec := [⟨b48,[⟨false,7,26752,[5,5,5,5,5,4,4,3,3,2,2,1,1,1,1,15,8,7,6,5,5,3]⟩],some #[41610,61489,19879,-12696,-32575,-45400,-12825,26752]⟩,
 ⟨b49,[⟨false,7,26624,[5,5,5,5,5,4,4,3,3,2,2,1,1,1,1,1,15,8,6,6,5,5,3]⟩],some #[41545,61424,19879,-12696,-32575,-45400,-12825,26624]⟩,
 ⟨b50,[⟨false,7,26464,[4,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,1,1,14,8,6,5,5,5,4]⟩],some #[41470,61349,19879,-12696,-32575,-45400,-12825,26464]⟩,
 ⟨b51,[⟨false,7,26336,[4,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,1,1,1,14,8,6,5,5,5,3]⟩],some #[41400,61279,19879,-12696,-32575,-45400,-12825,26336]⟩]

def rows1c13 : List Rec := [⟨b52,[⟨false,7,26208,[4,5,5,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1,6,10,7,6,5,5,5,2]⟩],some #[41330,61209,19879,-12696,-32575,-45400,-12825,26208]⟩,
 ⟨b53,[⟨false,7,26080,[4,5,5,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1,1,9,8,7,6,5,5,4,1]⟩],some #[41265,61144,19879,-12696,-32575,-45400,-12825,26080]⟩,
 ⟨b54,[⟨false,7,25952,[4,5,5,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1,1,1,13,7,6,5,5,4,4]⟩],some #[41200,61079,19879,-12696,-32575,-45400,-12825,25952]⟩,
 ⟨b55,[⟨false,7,25792,[4,4,5,4,4,4,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,8,8,6,5,5,4,4,3]⟩],some #[41130,61009,19879,-12696,-32575,-45400,-12825,25792]⟩]

def rows1c14 : List Rec := [⟨b56,[⟨false,7,25664,[4,4,5,4,4,4,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,12,6,6,5,4,4,4,1]⟩],some #[41065,60944,19879,-12696,-32575,-45400,-12825,25664]⟩,
 ⟨b57,[⟨false,7,25536,[4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,12,6,5,5,4,4,4,1]⟩],some #[41005,60884,19879,-12696,-32575,-45400,-12825,25536]⟩,
 ⟨b58,[⟨false,7,25440,[4,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,2,2,11,6,5,5,4,4,4,1]⟩],some #[40945,60824,19879,-12696,-32575,-45400,-12825,25440]⟩,
 ⟨b59,[⟨false,7,25312,[4,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,2,2,5,8,5,5,4,4,4,4,1]⟩],some #[40880,60759,19879,-12696,-32575,-45400,-12825,25312]⟩]

def rows1c15 : List Rec := [⟨b60,[⟨false,7,25184,[4,4,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,10,5,5,4,4,4,4,2]⟩],some #[40820,60699,19879,-12696,-32575,-45400,-12825,25184]⟩,
 ⟨b61,[⟨false,7,25088,[4,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,2,2,2,10,5,5,4,4,4,4,2]⟩],some #[40765,60644,19879,-12696,-32575,-45400,-12825,25088]⟩,
 ⟨b62,[⟨false,7,24960,[3,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,9,5,4,4,4,3,3,3,1]⟩],some #[40705,60584,19879,-12696,-32575,-45400,-12825,24960]⟩,
 ⟨b63,[⟨false,7,24832,[3,3,4,4,4,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,9,4,4,4,3,3,3,3,2]⟩],some #[40650,60529,19879,-12696,-32575,-45400,-12825,24832]⟩]

def rows1c16 : List Rec := [⟨b64,[⟨false,6,-13920,[11,12,12,11,2,1,1,1,2,2,3,3,4,3,3,4,6,8,7]⟩,⟨false,7,24736,[3,3,4,4,4,4,4,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,10,4,4,4,3,3,3,3,2]⟩],some #[40590,60469,19879,-12696,-32575,-45400,-13920,24736]⟩,
 ⟨b65,[⟨false,6,-13856,[11,12,12,11,2,1,1,2,2,3,3,3,4,3,4,5,7,9,1]⟩,⟨false,7,24640,[3,3,3,4,4,4,4,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,3,8,4,4,3,3,3,3,3,3]⟩],some #[40540,60419,19879,-12696,-32575,-45400,-13856,24640]⟩,
 ⟨b66,[⟨false,6,-13824,[11,12,12,11,2,1,1,1,2,2,3,3,4,4,3,5,6,8,5]⟩,⟨false,7,24512,[3,3,3,3,3,4,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,9,4,3,3,3,3,3,3,3]⟩],some #[40485,60364,19879,-12696,-32575,-45400,-13824,24512]⟩,
 ⟨b67,[⟨false,6,-13760,[11,12,12,11,2,1,1,2,2,3,4,4,4,4,5,7,8,3]⟩,⟨false,7,24416,[3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,8,3,3,3,3,3,3,2,3,2]⟩],some #[40435,60314,19879,-12696,-32575,-45400,-13760,24416]⟩]

def rows1c17 : List Rec := [⟨b68,[⟨false,6,-13728,[11,12,13,10,2,1,1,2,3,3,4,5,4,4,5,7,9]⟩,⟨false,7,24320,[3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,3,4,6,3,3,3,2,2,2,2,2,2,2,1]⟩],some #[40380,60259,19879,-12696,-32575,-45400,-13728,24320]⟩,
 ⟨b69,[⟨false,6,-13664,[11,12,13,10,2,1,1,2,3,4,4,5,5,4,6,8,5]⟩,⟨false,7,24224,[2,2,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,8,3,3,2,2,2,2,2,2,2,2,2]⟩],some #[40335,60214,19879,-12696,-32575,-45400,-13664,24224]⟩,
 ⟨b70,[⟨false,6,-13632,[11,12,13,10,2,1,1,2,3,4,4,4,5,4,5,7,8]⟩,⟨false,7,24128,[2,2,2,3,3,3,3,3,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3,8,3,2,2,2,2,2,2,2,2,2,2,1]⟩],some #[40290,60169,19879,-12696,-32575,-45400,-13632,24128]⟩,
 ⟨b71,[⟨false,6,-13600,[11,12,13,9,2,1,1,1,2,3,4,5,6,5,5,7,8,1]⟩,⟨false,7,24032,[2,2,2,2,3,3,3,3,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,8,2,2,2,2,2,2,2,2,2,2,2,1]⟩],some #[40240,60119,19879,-12696,-32575,-45400,-13600,24032]⟩]

def rows1c18 : List Rec := [⟨b72,[⟨false,6,-13536,[11,12,13,9,3,1,1,2,3,4,5,6,5,5,6,8,2]⟩,⟨false,7,23936,[2,2,2,2,2,2,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1]⟩],some #[40195,60074,19879,-12696,-32575,-45400,-13536,23936]⟩,
 ⟨b73,[⟨false,6,-13504,[11,12,13,9,2,1,1,1,2,3,4,5,6,6,5,6,8,1]⟩,⟨false,7,23872,[1,2,2,2,2,2,2,2,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[40155,60034,19879,-12696,-32575,-45400,-13504,23872]⟩,
 ⟨b74,[⟨false,6,-13472,[10,12,13,10,2,1,1,1,2,3,4,5,6,6,5,6,8,1]⟩,⟨false,7,23776,[1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[40110,59989,19879,-12696,-32575,-45400,-13472,23776]⟩,
 ⟨b75,[⟨false,6,-13408,[10,12,14,9,2,1,1,1,2,3,5,6,7,6,6,7,4]⟩,⟨false,7,23712,[1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,3,3,4,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[40070,59949,19879,-12696,-32575,-45400,-13408,23712]⟩]

def rows1c19 : List Rec := [⟨b76,[⟨false,6,-13376,[10,12,14,9,2,1,1,2,3,4,6,7,7,6,7,5]⟩,⟨false,7,23744,[1,1,2,2,2,2,2,3,3,3,3,3,3,3,3,3,2,2,2,2,3,3,3,4,5,6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[40025,59904,19879,-12696,-32575,-45400,-13376,23744]⟩,
 ⟨b77,[⟨false,6,-13344,[10,12,14,9,2,1,1,1,2,3,5,6,7,7,6,7,3]⟩,⟨false,7,23808,[2,2,2,2,3,3,3,3,3,4,4,4,3,3,3,3,5,5,6,7,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[39990,59869,19879,-12696,-32575,-45400,-13344,23808]⟩,
 ⟨b78,[⟨false,6,-13280,[10,12,14,9,2,1,1,2,3,5,7,7,7,7,8,1]⟩,⟨false,7,23840,[2,2,2,3,3,3,4,4,4,4,4,4,4,4,6,6,7,7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],some #[39955,59834,19879,-12696,-32575,-45400,-13280,23840]⟩,
 ⟨b79,[⟨false,6,-13248,[10,12,14,9,2,1,1,2,3,5,7,8,7,7,8]⟩,⟨false,7,23936,[2,2,3,3,4,4,4,5,5,5,5,5,7,8,9,6,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2]⟩],some #[39920,59799,19879,-12696,-32575,-45400,-13248,23936]⟩]

def rows1c20 : List Rec := [⟨b80,[⟨false,6,-13216,[10,12,14,9,2,1,1,2,3,5,7,8,8,7,7]⟩,⟨false,7,23968,[2,3,3,4,4,5,5,5,6,6,7,8,10,7,4,2,1,1,1,1,1,1,1,1,1,1,1,2,2]⟩],some #[39885,59764,19879,-12696,-32575,-45400,-13216,23968]⟩,
 ⟨b81,[⟨false,6,-13184,[10,12,14,9,2,1,1,2,3,5,7,8,8,7,7]⟩,⟨false,7,24032,[2,3,3,4,5,5,6,6,6,7,10,11,7,5,2,1,1,1,1,1,1,1,1,1,2,2,1]⟩],some #[39855,59734,19879,-12696,-32575,-45400,-13184,24032]⟩,
 ⟨b82,[⟨false,6,-13120,[10,12,14,9,2,1,1,2,4,6,8,9,8,7,3]⟩,⟨false,7,24032,[2,3,3,4,5,5,6,6,7,7,10,11,7,5,2,1,1,1,1,1,1,1,1,1,2,2]⟩],some #[39825,59704,19879,-12696,-32575,-45400,-13120,24032]⟩,
 ⟨b83,[⟨false,6,-13088,[10,12,14,8,3,1,1,2,4,6,8,9,8,8,2]⟩,⟨false,7,24096,[2,3,4,4,5,6,7,7,8,12,11,7,5,2,2,1,1,1,1,1,1,1,2,2]⟩],some #[39795,59674,19879,-12696,-32575,-45400,-13088,24096]⟩]

def rows1c21 : List Rec := [⟨b84,[⟨false,6,-13056,[9,12,14,9,3,1,1,2,4,7,9,9,9,7]⟩,⟨false,7,24128,[2,3,4,5,6,7,7,8,12,12,9,5,3,2,1,1,1,1,1,1,1,2,2]⟩],some #[39765,59644,19879,-12696,-32575,-45400,-13056,24128]⟩,
 ⟨b85,[⟨false,6,-13024,[9,12,14,9,3,1,1,2,4,7,9,10,9,6]⟩,⟨false,7,24160,[2,3,4,5,6,7,8,9,14,11,8,4,3,2,1,1,1,1,1,1,2,2]⟩],some #[39745,59624,19879,-12696,-32575,-45400,-13024,24160]⟩,
 ⟨b86,[⟨false,6,-12992,[9,12,14,9,3,1,1,2,4,7,10,10,9,5]⟩,⟨false,7,24192,[2,3,4,5,6,7,8,9,14,11,8,5,3,2,1,1,1,1,1,1,1,2]⟩],some #[39720,59599,19879,-12696,-32575,-45400,-12992,24192]⟩,
 ⟨b87,[⟨false,6,-12928,[9,12,14,9,3,1,1,2,4,7,10,10,9,5]⟩,⟨false,7,24224,[2,3,4,5,6,7,8,10,13,11,9,5,3,2,1,1,1,1,1,1,2]⟩],some #[39700,59579,19879,-12696,-32575,-45400,-12928,24224]⟩]

def rows1c22 : List Rec := [⟨b88,[⟨false,6,-12928,[8,11,13,10,4,1,1,1,2,4,7,10,10,9,5]⟩,⟨false,7,24256,[2,3,4,5,6,8,9,10,12,12,8,5,3,2,1,1,1,1,1,1,1]⟩],some #[39680,59559,19879,-12696,-32575,-45400,-12928,24256]⟩,
 ⟨b89,[⟨false,6,-12864,[8,11,13,10,4,1,1,1,2,4,8,11,11,9,2]⟩,⟨false,7,24320,[2,3,4,5,6,8,9,11,12,12,8,5,3,2,1,1,1,1,1,1]⟩],some #[39665,59544,19879,-12696,-32575,-45400,-12864,24320]⟩,
 ⟨b90,[⟨false,7,24320,[2,2,3,4,5,7,8,10,14,12,10,6,4,2,2,1,1,1,1,1]⟩],some #[39650,59529,19879,-12696,-32575,-45400,-12825,24320]⟩,
 ⟨b91,[⟨false,7,24384,[1,2,3,4,5,7,9,10,14,12,11,7,4,2,1,1,1,1,1]⟩],some #[39640,59519,19879,-12696,-32575,-45400,-12825,24384]⟩]

def rows1c23 : List Rec := [⟨b92,[⟨false,7,24416,[1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1,1]⟩],some #[39625,59504,19879,-12696,-32575,-45400,-12825,24416]⟩,
 ⟨b93,[⟨false,7,24448,[1,1,2,2,3,4,6,8,10,12,11,12,10,6,3,2,1,1,1]⟩],some #[39620,59499,19879,-12696,-32575,-45400,-12825,24448]⟩,
 ⟨b94,[⟨false,7,24480,[1,1,1,2,2,3,4,6,8,10,11,10,12,10,7,3,2,1,1,1]⟩],some #[39620,59499,19879,-12696,-32575,-45400,-12825,24480]⟩,
 ⟨b95,[⟨false,7,24544,[1,1,1,1,2,3,4,6,8,10,10,11,12,11,7,4,2,1,1]⟩],some #[39615,59494,19879,-12696,-32575,-45400,-12825,24544]⟩]

def rows1 : List Rec := rows1c0 ++ rows1c1 ++ rows1c2 ++ rows1c3 ++ rows1c4 ++ rows1c5 ++ rows1c6 ++ rows1c7 ++ rows1c8 ++ rows1c9 ++ rows1c10 ++ rows1c11 ++ rows1c12 ++ rows1c13 ++ rows1c14 ++ rows1c15 ++ rows1c16 ++ rows1c17 ++ rows1c18 ++ rows1c19 ++ rows1c20 ++ rows1c21 ++ rows1c22 ++ rows1c23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bandsEq1 : rows1.map Rec.band = bands := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq1 : bankOf rows1 = bank1 := by rfl

def bank2 : List Frame := [⟨b0,#[21020,74484,53464,39464,-14000,-53756,-39756,-18736]⟩,
 ⟨b1,#[21020,74484,53464,39484,-13980,-53736,-39756,-18736]⟩,
 ⟨b2,#[21020,74484,53464,39484,-13980,-53736,-39756,-18736]⟩,
 ⟨b3,#[21020,74484,53464,39504,-13960,-53716,-39756,-18736]⟩,
 ⟨b4,#[21020,74484,53464,39514,-13950,-53706,-39756,-18736]⟩,
 ⟨b5,#[21020,74484,53464,39544,-13920,-53676,-39756,-18736]⟩,
 ⟨b6,#[21020,74484,53464,39574,-13890,-53646,-39756,-18736]⟩,
 ⟨b7,#[21020,74484,53464,39604,-13860,-53616,-39756,-18736]⟩,
 ⟨b8,#[21020,74484,53464,39634,-13830,-53586,-39756,-18736]⟩,
 ⟨b9,#[21020,74484,53464,39684,-13780,-53536,-39756,-18736]⟩,
 ⟨b10,#[21020,74484,53464,39734,-13730,-53486,-39756,-18736]⟩,
 ⟨b11,#[21020,74484,53464,39784,-13680,-53436,-39756,-18736]⟩,
 ⟨b12,#[21020,74484,53464,39824,-13640,-53396,-39756,-18736]⟩,
 ⟨b13,#[21020,74484,53464,39894,-13570,-53326,-39756,-18736]⟩,
 ⟨b14,#[21020,74484,53464,39954,-13510,-53266,-39756,-18736]⟩,
 ⟨b15,#[21020,74484,53464,40014,-13450,-53206,-39756,-18736]⟩,
 ⟨b16,#[21020,74484,53464,40074,-13390,-53146,-39756,-18736]⟩,
 ⟨b17,#[21020,74484,53464,40154,-13310,-53066,-39756,-18736]⟩,
 ⟨b18,#[21020,74484,53464,40224,-13240,-52996,-39756,-18736]⟩,
 ⟨b19,#[21020,74484,53464,40304,-13160,-52916,-39756,-18736]⟩,
 ⟨b20,#[21020,74484,53464,40374,-13090,-52846,-39756,-18736]⟩,
 ⟨b21,#[21020,74484,53464,40464,-13000,-52756,-39756,-18736]⟩,
 ⟨b22,#[21020,74484,53464,40544,-12920,-52676,-39756,-18736]⟩,
 ⟨b23,#[21020,74484,53464,40634,-12830,-52586,-39756,-18736]⟩,
 ⟨b24,#[21020,74484,53464,40714,-12750,-52506,-39756,-18736]⟩,
 ⟨b25,#[21020,74484,53464,40814,-12650,-52406,-39756,-18736]⟩,
 ⟨b26,#[21020,74484,53464,40914,-12550,-52306,-39756,-18736]⟩,
 ⟨b27,#[21020,74484,53464,41014,-12450,-52206,-39756,-18736]⟩,
 ⟨b28,#[21020,74484,53464,41104,-12360,-52116,-39756,-18736]⟩,
 ⟨b29,#[21020,74484,53464,41214,-12250,-52006,-39756,-18736]⟩,
 ⟨b30,#[21020,74484,53464,41324,-12140,-51896,-39756,-18736]⟩,
 ⟨b31,#[21020,74484,53464,41434,-12030,-51786,-39756,-18736]⟩,
 ⟨b32,#[21020,74484,53464,41534,-11930,-51686,-39756,-18736]⟩,
 ⟨b33,#[21020,74484,53464,41644,-11820,-51576,-39756,-18736]⟩,
 ⟨b34,#[21020,74484,53464,41764,-11700,-51456,-39756,-18736]⟩,
 ⟨b35,#[21020,74484,53464,41884,-11580,-51336,-39756,-18736]⟩,
 ⟨b36,#[21020,74484,53464,41994,-11470,-51226,-39756,-18736]⟩,
 ⟨b37,#[21020,74484,53464,42124,-11340,-51096,-39756,-18736]⟩,
 ⟨b38,#[21020,74484,53464,42254,-11210,-50966,-39756,-18736]⟩,
 ⟨b39,#[21020,74484,53464,42374,-11090,-50846,-39756,-18736]⟩,
 ⟨b40,#[21020,74484,53464,42494,-10970,-50726,-39756,-18736]⟩,
 ⟨b41,#[21020,74484,53464,42634,-10830,-50586,-39756,-18736]⟩,
 ⟨b42,#[21020,74484,53464,42764,-10700,-50456,-39756,-18736]⟩,
 ⟨b43,#[21020,74484,53464,42904,-10560,-50316,-39756,-18736]⟩,
 ⟨b44,#[21020,74484,53464,43034,-10430,-50186,-39756,-18736]⟩,
 ⟨b45,#[21020,74484,53464,43184,-10280,-50036,-39756,-18736]⟩,
 ⟨b46,#[21020,74484,53464,43324,-10140,-49896,-39756,-18736]⟩,
 ⟨b47,#[21020,74484,53464,43464,-10000,-49756,-39756,-18736]⟩,
 ⟨b48,#[21020,74484,53464,43464,-10000,-49756,-39756,-18736]⟩,
 ⟨b49,#[21020,74484,53464,43334,-10130,-49886,-39756,-18736]⟩,
 ⟨b50,#[21020,74484,53464,43184,-10280,-50036,-39756,-18736]⟩,
 ⟨b51,#[21020,74484,53464,43044,-10420,-50176,-39756,-18736]⟩,
 ⟨b52,#[21020,74484,53464,42904,-10560,-50316,-39756,-18736]⟩,
 ⟨b53,#[21020,74484,53464,42774,-10690,-50446,-39756,-18736]⟩,
 ⟨b54,#[21020,74484,53464,42644,-10820,-50576,-39756,-18736]⟩,
 ⟨b55,#[21020,74484,53464,42504,-10960,-50716,-39756,-18736]⟩,
 ⟨b56,#[21020,74484,53464,42374,-11090,-50846,-39756,-18736]⟩,
 ⟨b57,#[21020,74484,53464,42254,-11210,-50966,-39756,-18736]⟩,
 ⟨b58,#[21020,74484,53464,42134,-11330,-51086,-39756,-18736]⟩,
 ⟨b59,#[21020,74484,53464,42004,-11460,-51216,-39756,-18736]⟩,
 ⟨b60,#[21020,74484,53464,41884,-11580,-51336,-39756,-18736]⟩,
 ⟨b61,#[21020,74484,53464,41774,-11690,-51446,-39756,-18736]⟩,
 ⟨b62,#[21020,74484,53464,41654,-11810,-51566,-39756,-18736]⟩,
 ⟨b63,#[21020,74484,53464,41544,-11920,-51676,-39756,-18736]⟩,
 ⟨b64,#[21020,74484,53464,41424,-12040,-51796,-39756,-18736]⟩,
 ⟨b65,#[21020,74484,53464,41324,-12140,-51896,-39756,-18736]⟩,
 ⟨b66,#[21020,74484,53464,41214,-12250,-52006,-39756,-18736]⟩,
 ⟨b67,#[21020,74484,53464,41114,-12350,-52106,-39756,-18736]⟩,
 ⟨b68,#[21020,74484,53464,41004,-12460,-52216,-39756,-18736]⟩,
 ⟨b69,#[21020,74484,53464,40914,-12550,-52306,-39756,-18736]⟩,
 ⟨b70,#[21020,74484,53464,40824,-12640,-52396,-39756,-18736]⟩,
 ⟨b71,#[21020,74484,53464,40724,-12740,-52496,-39756,-18736]⟩,
 ⟨b72,#[21020,74484,53464,40634,-12830,-52586,-39756,-18736]⟩,
 ⟨b73,#[21020,74484,53464,40554,-12910,-52666,-39756,-18736]⟩,
 ⟨b74,#[21020,74484,53464,40464,-13000,-52756,-39756,-18736]⟩,
 ⟨b75,#[21020,74484,53464,40384,-13080,-52836,-39756,-18736]⟩,
 ⟨b76,#[21020,74484,53464,40294,-13170,-52926,-39756,-18736]⟩,
 ⟨b77,#[21020,74484,53464,40224,-13240,-52996,-39756,-18736]⟩,
 ⟨b78,#[21020,74484,53464,40154,-13310,-53066,-39756,-18736]⟩,
 ⟨b79,#[21020,74484,53464,40084,-13380,-53136,-39756,-18736]⟩,
 ⟨b80,#[21020,74484,53464,40014,-13450,-53206,-39756,-18736]⟩,
 ⟨b81,#[21020,74484,53464,39954,-13510,-53266,-39756,-18736]⟩,
 ⟨b82,#[21020,74484,53464,39894,-13570,-53326,-39756,-18736]⟩,
 ⟨b83,#[21020,74484,53464,39834,-13630,-53386,-39756,-18736]⟩,
 ⟨b84,#[21020,74484,53464,39774,-13690,-53446,-39756,-18736]⟩,
 ⟨b85,#[21020,74484,53464,39734,-13730,-53486,-39756,-18736]⟩,
 ⟨b86,#[21020,74484,53464,39684,-13780,-53536,-39756,-18736]⟩,
 ⟨b87,#[21020,74484,53464,39644,-13820,-53576,-39756,-18736]⟩,
 ⟨b88,#[21020,74484,53464,39604,-13860,-53616,-39756,-18736]⟩,
 ⟨b89,#[21020,74484,53464,39574,-13890,-53646,-39756,-18736]⟩,
 ⟨b90,#[21020,74484,53464,39544,-13920,-53676,-39756,-18736]⟩,
 ⟨b91,#[21020,74484,53464,39524,-13940,-53696,-39756,-18736]⟩,
 ⟨b92,#[21020,74484,53464,39494,-13970,-53726,-39756,-18736]⟩,
 ⟨b93,#[21020,74484,53464,39484,-13980,-53736,-39756,-18736]⟩,
 ⟨b94,#[21020,74484,53464,39484,-13980,-53736,-39756,-18736]⟩,
 ⟨b95,#[21020,74484,53464,39474,-13990,-53746,-39756,-18736]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq2 : seeds 2 bands = bank2 := by rfl

def bank3 : List Frame := [⟨b48,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b49,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b50,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b51,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b52,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b53,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b54,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b55,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b56,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b57,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b58,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b59,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b60,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b61,#[35560,88980,53420,24970,-28450,-75060,-46610,-11050]⟩,
 ⟨b62,#[35560,88980,53420,24970,-28450,-77120,-46610,-11050]⟩,
 ⟨b63,#[35560,88980,53420,24970,-28450,-77184,-46610,-11050]⟩,
 ⟨b64,#[35560,88980,53420,24970,-28450,-77312,-46610,-11050]⟩,
 ⟨b65,#[35560,88980,53420,24970,-28450,-77312,-46610,-11050]⟩,
 ⟨b66,#[35560,88980,53420,24970,-28450,-77440,-46610,-11050]⟩,
 ⟨b67,#[35560,88980,53420,24970,-28450,-77504,-46610,-11050]⟩,
 ⟨b68,#[35560,88980,53420,24620,-28800,-77632,-46610,-11050]⟩,
 ⟨b69,#[35560,88980,53420,24684,-28736,-77632,-46610,-11050]⟩,
 ⟨b70,#[35560,88980,53420,24684,-28736,-77760,-46610,-11050]⟩,
 ⟨b71,#[35560,88980,53420,24748,-28672,-77888,-46610,-11050]⟩,
 ⟨b72,#[35560,88980,53420,24812,-28608,-77888,-46610,-11050]⟩,
 ⟨b73,#[35560,88980,53420,24812,-28608,-78016,-46610,-11050]⟩,
 ⟨b74,#[35560,88980,53420,24812,-28608,-78144,-46610,-11050]⟩,
 ⟨b75,#[35560,88980,53420,24876,-28544,-78208,-46610,-11050]⟩,
 ⟨b76,#[35560,88980,53420,24876,-28544,-78336,-46610,-11050]⟩,
 ⟨b77,#[35560,88980,53420,24940,-28480,-78400,-46610,-11050]⟩,
 ⟨b78,#[35560,88980,53420,24970,-28450,-78528,-46610,-11050]⟩,
 ⟨b79,#[35560,88980,53420,24970,-28450,-78592,-46610,-11050]⟩,
 ⟨b80,#[35560,88980,53420,24970,-28450,-78656,-46610,-11050]⟩,
 ⟨b81,#[35560,88980,53420,24970,-28450,-78784,-46610,-11050]⟩,
 ⟨b82,#[35560,88980,53420,24970,-28450,-78912,-46610,-11050]⟩,
 ⟨b83,#[35560,88980,53420,24970,-28450,-79040,-46610,-11050]⟩,
 ⟨b84,#[35560,88980,53420,24970,-28450,-79168,-46610,-11050]⟩,
 ⟨b85,#[35560,88980,53420,24970,-28450,-79296,-46610,-11050]⟩,
 ⟨b86,#[35560,88980,53420,24970,-28450,-79424,-46610,-11050]⟩,
 ⟨b87,#[35560,88980,53420,24970,-28450,-79552,-46610,-11050]⟩,
 ⟨b88,#[35560,88980,53420,24970,-28450,-79744,-46610,-11050]⟩,
 ⟨b89,#[35560,88980,53420,24970,-28450,-79872,-46610,-11050]⟩,
 ⟨b90,#[35560,88980,53420,24970,-28450,-80064,-46610,-11050]⟩,
 ⟨b91,#[35560,88980,53420,24970,-28450,-80256,-46610,-11050]⟩,
 ⟨b92,#[35560,88980,53420,24970,-28450,-80320,-46610,-11050]⟩,
 ⟨b93,#[35560,88980,53420,24970,-28450,-80320,-46610,-11050]⟩,
 ⟨b94,#[35560,88980,53420,24970,-28450,-80320,-46610,-11050]⟩,
 ⟨b95,#[35560,88980,53420,24970,-28450,-80320,-46610,-11050]⟩]

def rows3c0 : List Rec := [⟨b48,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b49,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b50,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b51,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩]

def rows3c1 : List Rec := [⟨b52,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b53,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b54,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b55,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩]

def rows3c2 : List Rec := [⟨b56,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b57,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b58,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b59,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩]

def rows3c3 : List Rec := [⟨b60,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b61,[],some #[17780,44490,26710,12485,-14225,-37530,-23305,-5525]⟩,
 ⟨b62,[⟨false,5,-38560,[20,16,10,3,1,1,1,1,1,1,1,1,1,1,1,1,2,3,6,12,12]⟩],some #[17780,44490,26710,12485,-14225,-38560,-23305,-5525]⟩,
 ⟨b63,[⟨false,5,-38592,[20,16,10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,6,12,11]⟩],some #[17780,44490,26710,12485,-14225,-38592,-23305,-5525]⟩]

def rows3c4 : List Rec := [⟨b64,[⟨false,5,-38656,[19,16,10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,7,14,6]⟩],some #[17780,44490,26710,12485,-14225,-38656,-23305,-5525]⟩,
 ⟨b65,[⟨false,5,-38656,[19,16,10,3,1,1,2,2,2,2,2,1,1,1,1,2,3,6,12,9]⟩],some #[17780,44490,26710,12485,-14225,-38656,-23305,-5525]⟩,
 ⟨b66,[⟨false,5,-38720,[19,15,11,3,1,1,1,2,2,2,2,1,1,1,1,1,1,1,2,4,8,15,1]⟩],some #[17780,44490,26710,12485,-14225,-38720,-23305,-5525]⟩,
 ⟨b67,[⟨false,5,-38752,[18,16,11,3,1,1,2,2,2,2,2,2,1,1,1,1,1,2,4,8,15]⟩],some #[17780,44490,26710,12485,-14225,-38752,-23305,-5525]⟩]

def rows3c5 : List Rec := [⟨b68,[⟨false,4,-14400,[9,14,18,6,2,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,3,4,5,7,2]⟩,⟨false,5,-38816,[18,15,11,4,1,1,2,2,2,2,2,2,1,1,1,1,1,1,2,3,7,14,2]⟩],some #[17780,44490,26710,12485,-14400,-38816,-23305,-5525]⟩,
 ⟨b69,[⟨false,4,-14368,[9,14,18,6,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,2,2,3,4,6,7]⟩,⟨false,5,-38816,[18,15,11,4,2,2,2,2,3,2,2,2,1,1,1,2,3,6,12,5]⟩],some #[17780,44490,26710,12485,-14368,-38816,-23305,-5525]⟩,
 ⟨b70,[⟨false,4,-14368,[9,14,18,6,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,3,4,5,6,2]⟩,⟨false,5,-38880,[17,15,11,4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,4,8,12]⟩],some #[17780,44490,26710,12485,-14368,-38880,-23305,-5525]⟩,
 ⟨b71,[⟨false,4,-14336,[9,14,18,6,2,2,2,3,3,3,2,2,1,1,1,1,1,1,1,1,1,2,3,4,5,7]⟩,⟨false,5,-38944,[17,15,11,4,2,2,2,2,3,3,2,2,1,1,1,1,1,1,2,3,7,13]⟩],some #[17780,44490,26710,12485,-14336,-38944,-23305,-5525]⟩]

def rows3c6 : List Rec := [⟨b72,[⟨false,4,-14304,[9,14,17,7,3,3,3,3,3,3,2,2,1,2,1,1,1,2,2,3,4,6,4]⟩,⟨false,5,-38944,[16,15,11,6,2,3,3,3,3,3,2,1,1,1,1,2,3,6,12,2]⟩],some #[17780,44490,26710,12485,-14304,-38944,-23305,-5525]⟩,
 ⟨b73,[⟨false,4,-14304,[9,14,17,7,3,3,3,3,3,3,2,2,1,1,2,1,1,1,2,2,3,4,6,3]⟩,⟨false,5,-39008,[16,14,11,6,3,3,3,3,3,3,2,2,1,1,1,1,2,4,8,9]⟩],some #[17780,44490,26710,12485,-14304,-39008,-23305,-5525]⟩,
 ⟨b74,[⟨false,4,-14304,[9,13,17,7,3,2,3,3,3,3,3,2,2,1,1,1,1,1,1,1,1,2,3,4,5,4]⟩,⟨false,5,-39072,[15,14,11,7,3,3,3,3,3,3,2,2,1,1,1,1,1,2,4,8,8]⟩],some #[17780,44490,26710,12485,-14304,-39072,-23305,-5525]⟩,
 ⟨b75,[⟨false,4,-14272,[8,13,17,8,4,3,4,4,4,3,2,2,1,2,1,1,1,1,2,3,4,5,3]⟩,⟨false,5,-39104,[15,14,11,7,3,3,4,4,3,2,2,2,1,1,1,1,1,2,4,8,7]⟩],some #[17780,44490,26710,12485,-14272,-39104,-23305,-5525]⟩]

def rows3c7 : List Rec := [⟨b76,[⟨false,4,-14272,[8,13,17,8,4,3,4,4,4,3,3,2,1,1,1,1,1,1,1,2,3,4,5,2]⟩,⟨false,5,-39168,[14,14,11,8,3,3,4,4,3,3,2,1,1,1,1,1,1,1,2,4,8,6]⟩],some #[17780,44490,26710,12485,-14272,-39168,-23305,-5525]⟩,
 ⟨b77,[⟨false,4,-14240,[8,13,17,8,4,4,4,4,4,3,3,2,1,2,1,1,1,2,2,3,4,5]⟩,⟨false,5,-39200,[14,13,11,8,4,4,4,4,3,2,2,2,1,1,1,1,1,2,3,6,9]⟩],some #[17780,44490,26710,12485,-14240,-39200,-23305,-5525]⟩,
 ⟨b78,[⟨false,5,-39264,[13,13,11,8,5,4,4,4,3,2,2,2,1,1,1,1,1,1,1,2,4,8,4]⟩],some #[17780,44490,26710,12485,-14225,-39264,-23305,-5525]⟩,
 ⟨b79,[⟨false,5,-39296,[13,13,11,8,5,4,4,4,3,3,2,2,2,1,1,1,1,1,3,6,8]⟩],some #[17780,44490,26710,12485,-14225,-39296,-23305,-5525]⟩]

def rows3c8 : List Rec := [⟨b80,[⟨false,5,-39328,[12,12,11,8,7,5,4,4,3,3,2,2,2,1,1,1,1,2,4,8,3]⟩],some #[17780,44490,26710,12485,-14225,-39328,-23305,-5525]⟩,
 ⟨b81,[⟨false,5,-39392,[12,12,10,8,7,5,4,4,3,3,3,2,2,1,1,1,1,1,2,4,9,1]⟩],some #[17780,44490,26710,12485,-14225,-39392,-23305,-5525]⟩,
 ⟨b82,[⟨false,5,-39456,[11,11,10,9,6,5,4,4,3,3,3,2,2,2,1,1,1,1,1,1,2,4,9]⟩],some #[17780,44490,26710,12485,-14225,-39456,-23305,-5525]⟩,
 ⟨b83,[⟨false,5,-39520,[10,11,10,8,6,6,4,4,4,3,3,2,2,2,2,1,1,1,1,1,2,4,8]⟩],some #[17780,44490,26710,12485,-14225,-39520,-23305,-5525]⟩]

def rows3c9 : List Rec := [⟨b84,[⟨false,5,-39584,[10,10,10,8,6,6,4,4,3,3,3,3,2,2,2,2,1,1,1,1,1,2,4,7]⟩],some #[17780,44490,26710,12485,-14225,-39584,-23305,-5525]⟩,
 ⟨b85,[⟨false,5,-39648,[9,10,9,8,6,5,5,4,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,2,4,6]⟩],some #[17780,44490,26710,12485,-14225,-39648,-23305,-5525]⟩,
 ⟨b86,[⟨false,5,-39712,[8,9,9,8,6,5,5,4,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,2,4,5]⟩],some #[17780,44490,26710,12485,-14225,-39712,-23305,-5525]⟩,
 ⟨b87,[⟨false,5,-39776,[8,8,8,7,6,5,4,5,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,1,1,2,5,3]⟩],some #[17780,44490,26710,12485,-14225,-39776,-23305,-5525]⟩]

def rows3c10 : List Rec := [⟨b88,[⟨false,5,-39872,[7,7,7,7,6,5,4,3,4,3,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,5,2]⟩],some #[17780,44490,26710,12485,-14225,-39872,-23305,-5525]⟩,
 ⟨b89,[⟨false,5,-39936,[6,7,7,6,6,5,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,5,1]⟩],some #[17780,44490,26710,12485,-14225,-39936,-23305,-5525]⟩,
 ⟨b90,[⟨false,5,-40032,[5,6,6,6,5,5,4,4,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,5]⟩],some #[17780,44490,26710,12485,-14225,-40032,-23305,-5525]⟩,
 ⟨b91,[⟨false,5,-40128,[4,5,5,5,5,5,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4]⟩],some #[17780,44490,26710,12485,-14225,-40128,-23305,-5525]⟩]

def rows3c11 : List Rec := [⟨b92,[⟨false,5,-40160,[4,4,5,4,4,4,4,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,3,2]⟩],some #[17780,44490,26710,12485,-14225,-40160,-23305,-5525]⟩,
 ⟨b93,[⟨false,5,-40160,[4,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,3,2]⟩],some #[17780,44490,26710,12485,-14225,-40160,-23305,-5525]⟩,
 ⟨b94,[⟨false,5,-40160,[4,3,3,4,4,4,4,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,2,2,2,2,2,2,2,3,2]⟩],some #[17780,44490,26710,12485,-14225,-40160,-23305,-5525]⟩,
 ⟨b95,[⟨false,5,-40160,[4,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,2,3,2]⟩],some #[17780,44490,26710,12485,-14225,-40160,-23305,-5525]⟩]

def rows3 : List Rec := rows3c0 ++ rows3c1 ++ rows3c2 ++ rows3c3 ++ rows3c4 ++ rows3c5 ++ rows3c6 ++ rows3c7 ++ rows3c8 ++ rows3c9 ++ rows3c10 ++ rows3c11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bandsEq3 : rows3.map Rec.band = posBands := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq3 : bankOf rows3 = bank3 := by rfl

def bank4 : List Frame := [⟨b48,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b49,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b50,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b51,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b52,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b53,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b54,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b55,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b56,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b57,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b58,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b59,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b60,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b61,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b62,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b63,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b64,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b65,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b66,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b67,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b68,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b69,#[53420,109020,55600,9300,-46300,-93220,-46610,0]⟩,
 ⟨b70,#[53420,109020,55600,8192,-46300,-93220,-46610,0]⟩,
 ⟨b71,#[53420,109020,55600,8176,-47424,-94848,-47424,0]⟩,
 ⟨b72,#[53420,109020,55600,8128,-46300,-93220,-46610,0]⟩,
 ⟨b73,#[53420,109020,55600,8112,-47488,-94976,-47488,0]⟩,
 ⟨b74,#[53420,109020,55600,8128,-46300,-93220,-46610,0]⟩,
 ⟨b75,#[53420,109020,55600,8048,-47552,-95104,-47552,0]⟩,
 ⟨b76,#[53420,109020,55600,7984,-47616,-95232,-47616,0]⟩,
 ⟨b77,#[53420,109020,55600,7936,-46300,-93220,-46610,0]⟩,
 ⟨b78,#[53420,109020,55600,7808,-46300,-93220,-46610,0]⟩,
 ⟨b79,#[53420,109020,55600,7792,-47808,-95616,-47808,0]⟩,
 ⟨b80,#[53420,109020,55600,7680,-46300,-93220,-46610,0]⟩,
 ⟨b81,#[53420,109020,55600,7600,-48000,-96000,-48000,0]⟩,
 ⟨b82,#[53420,109020,55600,7472,-48128,-96256,-48128,0]⟩,
 ⟨b83,#[53420,109020,55600,7296,-46300,-93220,-46610,0]⟩,
 ⟨b84,#[53420,109020,55600,7152,-48448,-96896,-48448,0]⟩,
 ⟨b85,#[53420,109020,55600,6960,-48640,-97280,-48640,0]⟩,
 ⟨b86,#[53420,109020,55600,6768,-48832,-97664,-48832,0]⟩,
 ⟨b87,#[53420,109020,55600,6576,-49024,-98048,-49024,0]⟩,
 ⟨b88,#[53420,109020,55600,6384,-49216,-98432,-49216,0]⟩,
 ⟨b89,#[53420,109020,55600,6256,-49344,-98688,-49344,0]⟩,
 ⟨b90,#[53420,109020,55600,6064,-49536,-99072,-49536,0]⟩,
 ⟨b91,#[53420,109020,55600,5872,-49728,-99456,-49728,0]⟩,
 ⟨b92,#[53420,109020,55600,5696,-46300,-93220,-46610,0]⟩,
 ⟨b93,#[53420,109020,55600,5552,-50048,-100096,-50048,0]⟩,
 ⟨b94,#[53420,109020,55600,5424,-50176,-100352,-50176,0]⟩,
 ⟨b95,#[53420,109020,55600,5248,-46300,-93220,-46610,0]⟩]

def rows4c0 : List Rec := [⟨b48,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b49,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b50,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b51,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩]

def rows4c1 : List Rec := [⟨b52,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b53,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b54,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b55,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩]

def rows4c2 : List Rec := [⟨b56,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b57,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b58,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b59,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩]

def rows4c3 : List Rec := [⟨b60,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b61,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b62,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b63,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩]

def rows4c4 : List Rec := [⟨b64,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b65,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b66,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b67,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩]

def rows4c5 : List Rec := [⟨b68,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b69,[],some #[26710,54510,27800,4650,-23150,-46610,-23305,0]⟩,
 ⟨b70,[⟨false,3,4096,[10,3,1,3,2,1,1,1,1,1,1,2,5,11,5]⟩],some #[26710,54510,27800,4096,-23150,-46610,-23305,0]⟩,
 ⟨b71,[⟨false,4,-23712,[11,3,4,2,1,1,1,1,1,2,4,9,8]⟩],some #[26710,54510,27800,4650,-23712,-46610,-23305,0]⟩]

def rows4c6 : List Rec := [⟨b72,[⟨false,3,4064,[11,3,4,2,2,1,1,1,1,2,4,9,7]⟩],some #[26710,54510,27800,4064,-23150,-46610,-23305,0]⟩,
 ⟨b73,[⟨false,4,-23744,[11,3,4,2,2,1,1,1,1,2,3,7,10]⟩],some #[26710,54510,27800,4650,-23744,-46610,-23305,0]⟩,
 ⟨b74,[⟨false,3,4064,[12,3,4,2,2,1,1,1,2,3,7,10]⟩],some #[26710,54510,27800,4064,-23150,-46610,-23305,0]⟩,
 ⟨b75,[⟨false,4,-23776,[11,4,4,3,2,1,1,1,2,3,7,9]⟩],some #[26710,54510,27800,4650,-23776,-46610,-23305,0]⟩]

def rows4c7 : List Rec := [⟨b76,[⟨false,4,-23808,[12,4,4,3,2,1,1,1,2,4,10,4]⟩],some #[26710,54510,27800,4650,-23808,-46610,-23305,0]⟩,
 ⟨b77,[⟨false,3,3968,[12,4,5,3,2,1,1,1,2,5,12]⟩],some #[26710,54510,27800,3968,-23150,-46610,-23305,0]⟩,
 ⟨b78,[⟨false,3,3904,[12,4,5,3,2,1,1,1,1,2,5,11]⟩],some #[26710,54510,27800,3904,-23150,-46610,-23305,0]⟩,
 ⟨b79,[⟨false,4,-23904,[12,5,4,3,2,1,1,1,1,2,4,12]⟩],some #[26710,54510,27800,4650,-23904,-46610,-23305,0]⟩]

def rows4c8 : List Rec := [⟨b80,[⟨false,3,3840,[12,5,4,3,2,2,1,1,1,2,5,10]⟩],some #[26710,54510,27800,3840,-23150,-46610,-23305,0]⟩,
 ⟨b81,[⟨false,4,-24000,[12,5,5,3,2,2,1,1,1,2,6,8]⟩],some #[26710,54510,27800,4650,-24000,-46610,-23305,0]⟩,
 ⟨b82,[⟨false,4,-24064,[12,5,5,3,2,2,1,1,1,1,3,10,2]⟩],some #[26710,54510,27800,4650,-24064,-46610,-23305,0]⟩,
 ⟨b83,[⟨false,3,3648,[12,5,4,3,2,2,1,1,1,1,1,1,3,10,1]⟩],some #[26710,54510,27800,3648,-23150,-46610,-23305,0]⟩]

def rows4c9 : List Rec := [⟨b84,[⟨false,4,-24224,[12,5,4,3,2,2,1,1,1,1,1,1,1,3,10]⟩],some #[26710,54510,27800,4650,-24224,-46610,-23305,0]⟩,
 ⟨b85,[⟨false,4,-24320,[12,5,4,3,2,2,1,1,1,1,1,1,1,1,3,9]⟩],some #[26710,54510,27800,4650,-24320,-46610,-23305,0]⟩,
 ⟨b86,[⟨false,4,-24416,[12,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,4,7]⟩],some #[26710,54510,27800,4650,-24416,-46610,-23305,0]⟩,
 ⟨b87,[⟨false,4,-24512,[11,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,8,1]⟩],some #[26710,54510,27800,4650,-24512,-46610,-23305,0]⟩]

def rows4c10 : List Rec := [⟨b88,[⟨false,4,-24608,[11,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,8]⟩],some #[26710,54510,27800,4650,-24608,-46610,-23305,0]⟩,
 ⟨b89,[⟨false,4,-24672,[11,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,4,5]⟩],some #[26710,54510,27800,4650,-24672,-46610,-23305,0]⟩,
 ⟨b90,[⟨false,4,-24768,[10,4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,7]⟩],some #[26710,54510,27800,4650,-24768,-46610,-23305,0]⟩,
 ⟨b91,[⟨false,4,-24864,[10,4,4,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4]⟩],some #[26710,54510,27800,4650,-24864,-46610,-23305,0]⟩]

def rows4c11 : List Rec := [⟨b92,[⟨false,3,2848,[9,4,2,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6]⟩],some #[26710,54510,27800,2848,-23150,-46610,-23305,0]⟩,
 ⟨b93,[⟨false,4,-25024,[9,4,2,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,3]⟩],some #[26710,54510,27800,4650,-25024,-46610,-23305,0]⟩,
 ⟨b94,[⟨false,4,-25088,[8,4,2,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,5]⟩],some #[26710,54510,27800,4650,-25088,-46610,-23305,0]⟩,
 ⟨b95,[⟨false,3,2624,[8,3,2,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,5,1]⟩],some #[26710,54510,27800,2624,-23150,-46610,-23305,0]⟩]

def rows4 : List Rec := rows4c0 ++ rows4c1 ++ rows4c2 ++ rows4c3 ++ rows4c4 ++ rows4c5 ++ rows4c6 ++ rows4c7 ++ rows4c8 ++ rows4c9 ++ rows4c10 ++ rows4c11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bandsEq4 : rows4.map Rec.band = posBands := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq4 : bankOf rows4 = bank4 := by rfl

def rows5c0 : List Rec := [⟨b0,[⟨false,7,10816,[1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,5,6,7,10,14,12,7,4,2,2,2]⟩,⟨true,8,0,[14,9,8,5,3,3,2,2,2]⟩],none⟩,
 ⟨b1,[⟨false,7,10912,[2,1,1,1,1,1,1,1,1,2,2,2,3,4,4,5,6,8,9,16,12,6,3,3,1]⟩,⟨true,8,0,[13,8,5,7,4,3,3,2,2,1]⟩],none⟩,
 ⟨b2,[⟨false,7,10976,[2,1,1,1,1,1,1,1,1,1,2,2,3,3,4,5,6,8,9,14,14,7,4,3,1]⟩,⟨true,8,0,[12,9,5,7,4,3,3,2,2,1]⟩],none⟩,
 ⟨b3,[⟨false,7,11072,[3,2,1,1,1,1,1,1,2,2,3,3,4,5,7,8,9,15,14,7,4,2]⟩,⟨true,8,0,[11,8,5,7,5,3,3,3,2,1]⟩],none⟩]

def rows5c1 : List Rec := [⟨b4,[⟨false,7,11136,[3,2,1,1,1,1,1,1,2,2,3,3,4,5,7,7,9,15,15,8,4,1]⟩,⟨true,8,0,[10,8,5,7,5,4,3,3,2,1]⟩],none⟩,
 ⟨b5,[⟨false,7,11200,[4,2,1,1,1,1,1,2,2,3,3,4,5,7,7,9,15,15,8,5]⟩,⟨true,8,0,[9,8,5,7,5,4,3,3,3,1]⟩],none⟩,
 ⟨b6,[⟨false,7,11264,[4,2,1,1,1,1,1,1,2,2,3,4,5,7,7,8,12,16,11,6,1]⟩,⟨true,8,0,[8,7,6,4,6,4,4,3,3,2,1]⟩],none⟩,
 ⟨b7,[⟨false,7,11328,[4,3,1,1,1,1,1,1,2,2,3,4,5,7,7,8,13,17,10,5]⟩,⟨true,8,0,[7,7,6,4,7,4,4,3,3,2,1]⟩],none⟩]

def rows5c2 : List Rec := [⟨b8,[⟨false,7,11360,[5,2,2,1,1,1,1,1,2,2,3,4,5,6,6,7,10,18,12,7]⟩,⟨true,8,0,[7,7,6,4,7,5,4,4,3,1]⟩],none⟩,
 ⟨b9,[⟨false,7,11424,[5,3,2,1,1,1,1,1,2,2,3,4,6,6,6,8,15,17,10,2]⟩,⟨true,8,0,[6,6,6,4,7,5,4,4,3,3]⟩],none⟩,
 ⟨b10,[⟨false,7,11456,[5,3,2,1,1,1,1,1,2,2,3,4,5,6,6,7,12,18,12,4]⟩,⟨true,8,0,[5,6,6,5,7,5,4,4,4,2]⟩],none⟩,
 ⟨b11,[⟨false,7,11520,[6,3,2,1,1,1,1,1,2,3,4,5,6,6,6,9,20,14,5]⟩,⟨true,8,0,[5,5,5,5,4,7,5,4,4,3,1]⟩],none⟩]

def rows5c3 : List Rec := [⟨b12,[⟨false,7,11552,[6,3,2,2,1,1,1,1,2,3,4,5,6,6,7,13,19,12,2]⟩,⟨true,8,0,[5,5,6,5,4,7,5,4,4,3]⟩],none⟩,
 ⟨b13,[⟨false,7,11616,[7,3,3,1,1,1,1,2,2,3,4,5,5,6,8,16,19,9]⟩,⟨true,8,0,[3,4,5,5,5,7,6,5,4,4]⟩],none⟩,
 ⟨b14,[⟨false,7,11616,[7,4,2,1,1,1,1,1,1,2,2,3,4,5,5,5,7,15,19,10]⟩,⟨true,8,0,[3,5,5,6,5,7,6,5,4,2]⟩],none⟩,
 ⟨b15,[⟨false,7,11680,[7,4,3,2,1,1,1,2,2,3,4,5,5,5,8,17,19,7]⟩,⟨true,8,0,[3,4,5,6,5,8,6,5,4,2]⟩],none⟩]

def rows5c4 : List Rec := [⟨b16,[⟨false,7,11680,[8,4,2,2,1,1,1,1,2,2,3,4,4,5,5,7,16,20,8]⟩,⟨true,8,0,[3,5,6,6,6,8,5,5,4]⟩],none⟩,
 ⟨b17,[⟨false,7,11744,[8,5,2,2,2,1,1,2,3,3,4,5,5,6,11,21,14,1]⟩,⟨true,8,0,[2,3,5,6,6,8,6,5,4,3]⟩],none⟩,
 ⟨b18,[⟨false,7,11744,[8,5,2,2,2,1,1,1,1,2,2,3,4,4,4,4,8,19,18,5]⟩,⟨true,8,0,[2,4,5,7,7,8,6,5,4]⟩],none⟩,
 ⟨b19,[⟨false,7,11776,[9,5,3,2,2,1,1,2,2,3,4,4,4,4,8,19,18,5]⟩,⟨true,8,0,[2,4,6,7,7,8,5,5,4]⟩],none⟩]

def rows5c5 : List Rec := [⟨b20,[⟨false,7,11776,[9,5,3,2,2,1,1,1,2,2,3,3,4,4,4,7,18,19,6]⟩,⟨true,8,0,[3,5,7,8,9,6,5,5]⟩],none⟩,
 ⟨b21,[⟨false,7,11808,[9,6,3,2,2,1,1,1,2,2,3,3,4,4,4,8,21,17,3]⟩,⟨true,8,0,[2,4,6,8,8,7,5,5,3]⟩],none⟩,
 ⟨b22,[⟨false,7,11808,[10,5,3,2,2,1,1,1,1,1,2,2,3,3,3,4,4,9,22,16,1]⟩,⟨true,8,0,[3,5,8,9,8,6,5,4]⟩],none⟩,
 ⟨b23,[⟨false,7,11840,[10,6,3,2,2,2,1,1,1,2,2,3,3,3,4,5,14,22,10]⟩,⟨true,8,0,[3,5,8,9,8,6,5,4]⟩],none⟩]

def rows5c6 : List Rec := [⟨b24,[⟨false,7,11840,[10,6,4,2,1,2,1,1,1,1,2,2,3,3,3,3,5,14,22,10]⟩,⟨true,8,0,[3,6,9,10,7,6,5,2]⟩],none⟩,
 ⟨b25,[⟨false,7,11872,[11,6,4,2,2,2,1,1,2,2,3,3,3,3,5,14,22,10]⟩,⟨true,8,0,[3,6,10,10,7,6,6]⟩],none⟩,
 ⟨b26,[⟨false,7,11872,[11,7,4,2,2,1,1,1,1,1,2,2,3,3,3,3,7,21,19,2]⟩,⟨true,8,0,[4,8,11,9,6,6,4]⟩],none⟩,
 ⟨b27,[⟨false,7,11904,[11,7,4,3,2,2,1,1,2,2,3,3,3,3,8,23,17,1]⟩,⟨true,8,0,[4,8,12,9,6,6,3]⟩],none⟩]

def rows5c7 : List Rec := [⟨b28,[⟨false,7,11872,[11,7,5,2,2,1,1,1,1,1,1,2,2,2,2,2,3,5,17,22,6]⟩,⟨true,8,0,[6,11,10,8,6,6,1]⟩],none⟩,
 ⟨b29,[⟨false,7,11904,[12,7,5,3,2,2,1,1,2,2,2,2,3,3,7,22,19,1]⟩,⟨true,8,0,[6,11,10,8,6,6,1]⟩],none⟩,
 ⟨b30,[⟨true,8,0,[1,3,7,11,8,5,4,4,4,1]⟩],none⟩,
 ⟨b31,[⟨true,8,0,[2,6,11,8,6,5,4,4,2]⟩],none⟩]

def rows5c8 : List Rec := [⟨b32,[⟨true,8,0,[4,9,11,7,5,4,5,3]⟩],none⟩,
 ⟨b33,[⟨true,8,0,[5,12,9,6,5,4,5,2]⟩],none⟩,
 ⟨b34,[⟨true,8,0,[7,14,7,6,5,5,4]⟩],none⟩,
 ⟨b35,[⟨true,8,0,[8,13,7,6,5,5,4]⟩],none⟩]

def rows5c9 : List Rec := [⟨b36,[⟨true,8,0,[10,12,8,5,5,5,3]⟩],none⟩,
 ⟨b37,[⟨true,8,0,[12,11,7,5,5,5,3]⟩],none⟩,
 ⟨b38,[⟨true,8,0,[13,10,7,5,5,5,3]⟩],none⟩,
 ⟨b39,[⟨true,8,0,[15,9,7,5,5,5,2]⟩],none⟩]

def rows5c10 : List Rec := [⟨b40,[⟨true,8,0,[16,8,7,5,5,5,2]⟩],none⟩,
 ⟨b41,[⟨true,8,0,[16,8,6,5,4,5,4]⟩],none⟩,
 ⟨b42,[⟨true,8,0,[16,8,6,5,4,5,4]⟩],none⟩,
 ⟨b43,[⟨true,8,0,[15,8,6,5,4,5,5]⟩],none⟩]

def rows5c11 : List Rec := [⟨b44,[⟨true,8,0,[15,8,6,5,4,5,5]⟩],none⟩,
 ⟨b45,[⟨true,8,0,[15,8,6,5,4,5,5]⟩],none⟩,
 ⟨b46,[⟨true,8,0,[15,7,6,5,4,4,5,2]⟩],none⟩,
 ⟨b47,[⟨true,8,0,[15,7,6,5,4,4,5,2]⟩],none⟩]

def rows5c12 : List Rec := [⟨b48,[⟨true,8,0,[15,7,6,4,4,4,5,3]⟩],none⟩,
 ⟨b49,[⟨true,8,0,[15,7,5,4,4,4,5,4]⟩],none⟩,
 ⟨b50,[⟨true,8,0,[15,6,4,4,4,4,4,5,2]⟩],none⟩,
 ⟨b51,[⟨true,8,0,[15,6,4,4,4,3,4,5,3]⟩],none⟩]

def rows5c13 : List Rec := [⟨b52,[⟨true,8,0,[15,5,4,4,3,3,3,4,5,2]⟩],none⟩,
 ⟨b53,[⟨true,8,0,[15,5,3,4,3,3,3,3,4,5]⟩],none⟩,
 ⟨b54,[⟨true,8,0,[15,5,3,4,3,3,3,3,4,5]⟩],none⟩,
 ⟨b55,[⟨true,8,0,[15,4,3,3,3,3,2,2,3,3,4,3]⟩],none⟩]

def rows5c14 : List Rec := [⟨b56,[⟨true,8,0,[15,4,3,3,3,2,2,2,2,3,4,5]⟩],none⟩,
 ⟨b57,[⟨true,8,0,[15,3,3,2,3,2,2,2,2,2,3,3,4,2]⟩],none⟩,
 ⟨b58,[⟨true,8,0,[15,3,2,2,2,2,2,2,2,2,2,2,3,4,3]⟩],none⟩,
 ⟨b59,[⟨true,8,0,[15,2,2,1,1,1,2,2,1,1,1,1,1,1,1,1,2,2,3,4,3]⟩],none⟩]

def rows5c15 : List Rec := [⟨b60,[⟨true,8,0,[15,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,2,3,4,2]⟩],none⟩,
 ⟨b61,[⟨false,7,10976,[10,9,8,6,5,3,3,2,1,1,1,1,1,1,2,2,2,7,10,11,10]⟩,⟨true,8,0,[15,5,4,5,5,6,8]⟩],none⟩,
 ⟨b62,[⟨false,7,10944,[10,9,8,6,5,3,3,2,1,1,1,1,2,2,2,2,7,9,10,10,2]⟩,⟨true,8,0,[15,5,3,5,5,6,8,1]⟩],none⟩,
 ⟨b63,[⟨false,7,10880,[10,9,7,6,5,4,3,2,1,1,1,1,2,2,2,2,3,5,9,9,10,2]⟩,⟨true,8,0,[15,5,3,4,5,6,8,2]⟩],none⟩]

def rows5c16 : List Rec := [⟨b64,[⟨false,7,10816,[9,8,7,6,5,4,3,2,2,1,1,1,1,2,2,2,3,3,4,8,9,9,4]⟩,⟨true,8,0,[15,5,3,4,4,5,7,5]⟩],none⟩,
 ⟨b65,[⟨false,7,10784,[9,8,7,6,5,4,3,2,2,1,1,1,2,2,2,3,3,3,8,8,8,8]⟩,⟨true,8,0,[15,5,2,4,4,5,6,7]⟩],none⟩,
 ⟨b66,[⟨false,7,10720,[9,8,7,6,5,4,3,2,2,1,1,1,2,2,2,3,3,2,2,7,7,8,8,1]⟩,⟨true,8,0,[15,5,2,3,4,4,5,8,2]⟩],none⟩,
 ⟨b67,[⟨false,7,10656,[8,8,7,6,5,4,3,2,2,1,1,1,1,1,2,2,2,3,3,2,7,6,6,7,6]⟩,⟨true,8,0,[15,5,2,3,3,4,5,7,4]⟩],none⟩]

def rows5c17 : List Rec := [⟨b68,[⟨false,7,10624,[8,7,7,6,5,4,3,3,2,1,1,1,1,2,2,3,3,3,2,7,5,6,7,7]⟩,⟨true,8,0,[15,5,2,3,3,3,4,6,7]⟩],none⟩,
 ⟨b69,[⟨false,7,10560,[8,7,6,6,5,4,3,3,2,1,1,1,1,1,1,2,2,3,3,2,1,1,7,4,5,5,6,5]⟩,⟨true,8,0,[15,5,2,3,2,3,4,5,8,1]⟩],none⟩,
 ⟨b70,[⟨false,7,10528,[7,7,6,6,5,4,3,3,2,2,1,1,1,1,2,2,3,3,2,1,1,1,6,4,4,4,5,6,3]⟩,⟨true,8,0,[16,5,2,2,2,2,3,4,6,6]⟩],none⟩,
 ⟨b71,[⟨false,7,10464,[7,7,6,5,5,4,3,3,2,2,1,1,1,1,1,1,2,2,3,2,2,1,1,1,6,4,3,3,4,5,6,1]⟩,⟨true,8,0,[16,5,2,3,2,2,3,4,6,5]⟩],none⟩]

def rows5c18 : List Rec := [⟨b72,[⟨false,7,10432,[7,6,6,5,5,4,4,3,2,2,1,1,1,1,1,2,2,3,2,2,2,1,1,5,4,3,3,3,4,5,5]⟩,⟨true,8,0,[16,5,1,3,2,2,2,3,4,7,3]⟩],none⟩,
 ⟨b73,[⟨false,7,10400,[6,6,6,5,4,4,4,3,3,2,2,1,1,1,1,2,2,2,2,2,2,1,1,1,5,3,3,2,2,2,3,4,5,3]⟩,⟨true,8,0,[17,4,1,3,2,1,1,2,3,4,7,3]⟩],none⟩,
 ⟨b74,[⟨false,7,10336,[6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,1,1,2,2,2,2,1,1,1,1,1,5,3,2,2,1,1,1,2,2,3,4,5,1]⟩,⟨true,8,0,[17,5,4,2,1,1,2,3,4,7,2]⟩],none⟩,
 ⟨b75,[⟨false,7,10336,[6,5,5,5,4,4,4,3,3,2,2,2,1,1,1,1,1,1,2,2,2,2,2,1,1,1,5,3,2,2,1,1,1,1,1,2,2,3,4,4]⟩,⟨true,8,0,[17,5,4,2,1,1,1,2,3,5,7]⟩],none⟩]

def rows5c19 : List Rec := [⟨b76,[⟨false,7,10368,[6,5,5,5,5,4,4,3,3,3,2,2,2,2,2,2,3,3,2,2,6,3,2,1,1,1,1,1,1,1,2,3,4,4]⟩,⟨true,8,0,[16,6,4,2,1,1,1,1,2,3,5,6]⟩],none⟩,
 ⟨b77,[⟨false,7,10464,[6,6,5,5,5,5,4,4,4,3,3,3,4,4,4,6,4,3,1,1,1,1,2,2,3,4,3]⟩,⟨true,2,20096,[17,5,4,2,1,1,1,1,1,2,3,5,5]⟩,⟨true,3,-10304,[17,5,4,1,2,1,1,1,1,2,3,5,5]⟩,⟨false,8,0,[5,5,5,4,4,4,4,3,3,3,2,2,2,1,2,3,4,6,7,12,5,5,5]⟩],none⟩,
 ⟨b78,[⟨false,7,10496,[6,5,6,5,5,5,5,4,4,4,3,4,5,4,7,4,2,1,1,1,1,1,2,2,3,4,2]⟩,⟨true,2,20128,[17,5,4,2,1,1,1,1,1,1,1,2,4,7]⟩,⟨true,3,-10272,[17,5,4,2,1,1,1,1,1,1,2,3,6,3]⟩,⟨false,8,0,[5,5,4,4,4,4,4,3,3,3,2,2,2,2,2,3,4,6,7,11,5,4,4,3]⟩],none⟩,
 ⟨b79,[⟨false,7,10560,[6,6,6,5,5,5,5,5,4,4,5,6,5,6,4,2,2,1,1,1,2,3,4,3]⟩,⟨true,2,20288,[17,6,4,2,1,1,1,1,1,1,2,3,5,3]⟩,⟨true,3,-10240,[17,6,4,2,1,1,1,1,1,1,2,4,7]⟩,⟨false,8,0,[4,4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,3,4,6,8,10,4,3,4,4,1]⟩],none⟩]

def rows5c20 : List Rec := [⟨b80,[⟨false,7,10560,[5,5,5,6,5,5,5,5,5,5,5,6,6,6,4,2,1,1,1,1,1,2,2,3,4]⟩,⟨true,2,20320,[17,6,5,2,1,1,1,1,1,1,2,3,6,1]⟩,⟨true,3,-10240,[17,6,5,2,1,1,1,1,1,2,3,6,2]⟩,⟨false,8,0,[4,4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,4,5,7,9,8,3,3,3,4,1]⟩],none⟩,
 ⟨b81,[⟨false,7,10624,[5,5,5,6,6,6,6,6,6,6,7,9,5,2,2,1,1,1,2,2,3,4]⟩,⟨true,2,20512,[17,7,5,2,1,1,1,1,1,1,2,4,5]⟩,⟨true,3,-10176,[17,7,4,2,1,1,1,1,1,2,3,6,2]⟩,⟨false,8,0,[4,4,3,3,3,3,3,3,3,3,3,3,2,2,2,2,1,2,3,5,7,9,8,3,2,2,2,3,3]⟩],none⟩,
 ⟨b82,[⟨false,7,10656,[5,5,5,6,6,6,6,6,6,6,8,9,5,2,2,1,1,1,2,3,4,1]⟩,⟨true,2,20608,[17,7,5,2,1,1,1,1,1,1,2,3,5,1]⟩,⟨true,3,-10176,[17,7,5,2,1,1,1,1,2,2,4,5]⟩,⟨false,8,0,[3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,3,5,7,9,8,3,2,1,1,2,2,3,2]⟩],none⟩,
 ⟨b83,[⟨false,7,10688,[5,5,5,6,6,6,6,6,6,7,8,9,4,3,1,1,1,1,1,2,3,4]⟩,⟨true,2,20736,[17,7,5,2,1,1,1,1,1,1,1,2,3,5]⟩,⟨true,3,-10176,[17,7,5,2,1,1,1,1,2,2,4,5]⟩,⟨false,8,0,[3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,3,5,7,9,8,4,1,1,1,1,1,1,2,2,3]⟩],none⟩]

def rows5c21 : List Rec := [⟨b84,[⟨false,7,10688,[5,5,5,6,6,6,6,6,6,7,9,9,4,2,1,1,1,1,1,1,2,3,3]⟩,⟨true,2,20736,[17,7,6,2,1,1,1,1,1,1,2,3,5]⟩,⟨true,3,-10208,[17,7,5,3,1,1,1,1,2,3,5,2]⟩,⟨false,6,-20704,[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,4,6,9,11,5,2,1,1,1,1,1,1,1,2,2,1]⟩,⟨false,7,10240,[3,4,4,5,5,6,7,8,8,7,10,10,5,2,1,1,1,1,1,1,2,2,2]⟩,⟨true,8,0,[20,7,6,4,4,5,2]⟩],none⟩,
 ⟨b85,[⟨false,7,10720,[5,5,5,6,6,6,6,7,6,8,10,8,4,2,1,1,1,1,1,2,3,2]⟩,⟨true,2,20800,[17,7,6,3,1,1,1,1,1,2,2,4,2]⟩,⟨true,3,-10272,[17,7,6,3,1,1,1,1,2,3,5,1]⟩,⟨false,6,-20640,[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,9,10,8,3,2,1,1,1,1,1,2,2,1]⟩,⟨false,7,10336,[3,4,4,5,5,6,7,8,8,7,10,10,5,2,2,1,1,1,1,1,2,2,1]⟩,⟨true,8,0,[19,7,6,3,3,4,5,1]⟩],none⟩,
 ⟨b86,[⟨false,7,10752,[4,5,5,5,6,6,7,7,7,9,10,8,4,2,1,1,1,1,1,2,3,1]⟩,⟨true,2,20864,[17,7,6,3,1,1,1,1,1,2,2,3,3]⟩,⟨true,3,-10304,[17,7,6,3,2,1,1,1,2,3,5]⟩,⟨false,6,-20608,[3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,7,10,12,5,2,2,1,1,1,1,1,2,2]⟩,⟨false,7,10400,[3,3,4,4,5,6,7,8,8,6,9,11,7,3,2,1,1,1,1,1,2,2,1]⟩,⟨true,8,0,[18,8,6,3,2,3,4,4]⟩],none⟩,
 ⟨b87,[⟨false,7,10784,[4,4,5,5,6,6,7,7,8,9,10,8,4,2,2,1,1,1,1,2,3]⟩,⟨true,2,20896,[16,8,6,3,2,1,1,1,1,2,2,3,2]⟩,⟨true,3,-10400,[16,8,6,3,2,1,1,1,1,2,3,4]⟩,⟨false,6,-20608,[3,3,3,3,3,3,3,4,4,4,4,4,4,6,9,12,9,4,2,1,1,1,1,1,2,2]⟩,⟨false,7,10496,[3,4,4,5,6,7,8,8,7,9,12,8,3,2,1,1,1,1,1,1,2,2]⟩,⟨true,8,0,[17,8,6,3,2,2,2,3,5]⟩],none⟩]

def rows5c22 : List Rec := [⟨b88,[⟨false,7,10752,[4,4,4,5,5,6,6,7,8,7,11,10,5,3,1,1,1,1,1,1,1,2,2]⟩,⟨true,2,20640,[16,7,7,3,2,1,1,1,1,1,2,2,4]⟩,⟨true,3,-10496,[16,7,7,3,2,1,1,1,1,1,2,3,3]⟩,⟨false,8,0,[3,3,3,3,3,4,4,4,4,5,5,5,8,11,13,6,3,2,1,1,1,2,2]⟩],none⟩,
 ⟨b89,[⟨false,7,10784,[3,4,4,4,5,5,6,7,7,8,10,10,8,4,2,1,1,1,1,1,2,2]⟩,⟨true,2,20576,[15,8,7,3,2,1,1,1,1,1,1,2,3,2]⟩,⟨true,3,-10592,[15,8,6,3,2,2,1,1,1,1,1,2,3,2]⟩,⟨false,8,0,[3,3,3,3,3,4,4,4,5,5,6,8,10,14,8,4,2,2,1,1,2,1]⟩],none⟩,
 ⟨b90,[⟨false,7,10784,[3,3,3,4,4,5,5,6,7,8,7,12,11,5,3,2,1,1,1,1,2,2]⟩,⟨true,2,20320,[14,8,7,3,2,2,1,1,1,1,1,1,2,3,1]⟩,⟨true,3,-10656,[15,7,7,4,2,2,1,1,1,1,1,2,4]⟩,⟨false,8,0,[2,3,3,3,3,4,4,5,5,6,6,10,13,13,6,3,2,2,2,1]⟩],none⟩,
 ⟨b91,[⟨false,7,10752,[2,3,3,3,3,4,4,5,6,6,7,7,11,12,7,3,2,1,1,1,1,1,1,1,1]⟩,⟨true,8,0,[14,8,7,4,2,2,1,1,1,1,1,1,2,3]⟩],none⟩]

def rows5c23 : List Rec := [⟨b92,[⟨false,7,10720,[2,2,2,2,3,3,3,4,4,5,6,7,8,10,11,9,4,3,1,1,1,1,1,1,1,1]⟩,⟨true,8,0,[15,8,7,4,2,2,1,1,1,1,1,2,3]⟩],none⟩,
 ⟨b93,[⟨false,7,10752,[1,2,2,2,2,2,3,3,4,4,5,6,7,9,11,11,8,4,3,1,1,1,1,1,1,1]⟩,⟨true,8,0,[14,8,8,4,3,2,2,1,1,2,3]⟩],none⟩,
 ⟨b94,[⟨false,7,10688,[1,1,1,1,1,1,1,2,2,2,2,3,3,4,4,5,6,7,7,13,11,6,4,2,1,1,1,1,1,1]⟩,⟨true,8,0,[15,9,7,4,3,2,2,2,3,1]⟩],none⟩,
 ⟨b95,[⟨false,7,10752,[1,1,1,1,1,1,1,1,1,2,2,2,3,3,4,4,5,6,7,9,14,11,6,3,2,1,1,1,1]⟩,⟨true,8,0,[15,9,8,4,3,2,2,2,3]⟩],none⟩]

def rows5 : List Rec := rows5c0 ++ rows5c1 ++ rows5c2 ++ rows5c3 ++ rows5c4 ++ rows5c5 ++ rows5c6 ++ rows5c7 ++ rows5c8 ++ rows5c9 ++ rows5c10 ++ rows5c11 ++ rows5c12 ++ rows5c13 ++ rows5c14 ++ rows5c15 ++ rows5c16 ++ rows5c17 ++ rows5c18 ++ rows5c19 ++ rows5c20 ++ rows5c21 ++ rows5c22 ++ rows5c23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bandsEq5 : rows5.map Rec.band = bands := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem bankEq5 : bankOf rows5 = [] := by rfl

end LowerCertificateData

namespace LowerCertificateData

open LowerGeometry LowerCertificateReplay LowerAngleRanges

theorem certAppend (s : Band → LowerOctagon.H) (p r : List Frame) (a b : List Rec) : certified s p r (a ++ b) = (certified s p r a && certified s p r b) := List.all_append

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c0 : certified (startBox 1) bank0 bank0 rows1c0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c1 : certified (startBox 1) bank0 bank0 rows1c1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c2 : certified (startBox 1) bank0 bank0 rows1c2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c3 : certified (startBox 1) bank0 bank0 rows1c3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c4 : certified (startBox 1) bank0 bank0 rows1c4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c5 : certified (startBox 1) bank0 bank0 rows1c5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c6 : certified (startBox 1) bank0 bank0 rows1c6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c7 : certified (startBox 1) bank0 bank0 rows1c7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c8 : certified (startBox 1) bank0 bank0 rows1c8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c9 : certified (startBox 1) bank0 bank0 rows1c9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c10 : certified (startBox 1) bank0 bank0 rows1c10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c11 : certified (startBox 1) bank0 bank0 rows1c11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c12 : certified (startBox 1) bank0 bank0 rows1c12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c13 : certified (startBox 1) bank0 bank0 rows1c13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c14 : certified (startBox 1) bank0 bank0 rows1c14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c15 : certified (startBox 1) bank0 bank0 rows1c15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c16 : certified (startBox 1) bank0 bank0 rows1c16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c17 : certified (startBox 1) bank0 bank0 rows1c17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c18 : certified (startBox 1) bank0 bank0 rows1c18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c19 : certified (startBox 1) bank0 bank0 rows1c19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c20 : certified (startBox 1) bank0 bank0 rows1c20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c21 : certified (startBox 1) bank0 bank0 rows1c21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c22 : certified (startBox 1) bank0 bank0 rows1c22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1c23 : certified (startBox 1) bank0 bank0 rows1c23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1 : certified (startBox 1) bank0 bank0 rows1 = true := by simp only [rows1, certAppend, checked1c0, checked1c1, checked1c2, checked1c3, checked1c4, checked1c5, checked1c6, checked1c7, checked1c8, checked1c9, checked1c10, checked1c11, checked1c12, checked1c13, checked1c14, checked1c15, checked1c16, checked1c17, checked1c18, checked1c19, checked1c20, checked1c21, checked1c22, checked1c23, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c0 : certified (startBox 3) bank2 bank2 rows3c0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c1 : certified (startBox 3) bank2 bank2 rows3c1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c2 : certified (startBox 3) bank2 bank2 rows3c2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c3 : certified (startBox 3) bank2 bank2 rows3c3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c4 : certified (startBox 3) bank2 bank2 rows3c4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c5 : certified (startBox 3) bank2 bank2 rows3c5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c6 : certified (startBox 3) bank2 bank2 rows3c6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c7 : certified (startBox 3) bank2 bank2 rows3c7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c8 : certified (startBox 3) bank2 bank2 rows3c8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c9 : certified (startBox 3) bank2 bank2 rows3c9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c10 : certified (startBox 3) bank2 bank2 rows3c10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3c11 : certified (startBox 3) bank2 bank2 rows3c11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3 : certified (startBox 3) bank2 bank2 rows3 = true := by simp only [rows3, certAppend, checked3c0, checked3c1, checked3c2, checked3c3, checked3c4, checked3c5, checked3c6, checked3c7, checked3c8, checked3c9, checked3c10, checked3c11, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c0 : certified (startBox 4) bank3 bank3 rows4c0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c1 : certified (startBox 4) bank3 bank3 rows4c1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c2 : certified (startBox 4) bank3 bank3 rows4c2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c3 : certified (startBox 4) bank3 bank3 rows4c3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c4 : certified (startBox 4) bank3 bank3 rows4c4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c5 : certified (startBox 4) bank3 bank3 rows4c5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c6 : certified (startBox 4) bank3 bank3 rows4c6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c7 : certified (startBox 4) bank3 bank3 rows4c7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c8 : certified (startBox 4) bank3 bank3 rows4c8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c9 : certified (startBox 4) bank3 bank3 rows4c9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c10 : certified (startBox 4) bank3 bank3 rows4c10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4c11 : certified (startBox 4) bank3 bank3 rows4c11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4 : certified (startBox 4) bank3 bank3 rows4 = true := by simp only [rows4, certAppend, checked4c0, checked4c1, checked4c2, checked4c3, checked4c4, checked4c5, checked4c6, checked4c7, checked4c8, checked4c9, checked4c10, checked4c11, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c0 : certified (startBox 5) bank1 bank4 rows5c0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c1 : certified (startBox 5) bank1 bank4 rows5c1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c2 : certified (startBox 5) bank1 bank4 rows5c2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c3 : certified (startBox 5) bank1 bank4 rows5c3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c4 : certified (startBox 5) bank1 bank4 rows5c4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c5 : certified (startBox 5) bank1 bank4 rows5c5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c6 : certified (startBox 5) bank1 bank4 rows5c6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c7 : certified (startBox 5) bank1 bank4 rows5c7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c8 : certified (startBox 5) bank1 bank4 rows5c8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c9 : certified (startBox 5) bank1 bank4 rows5c9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c10 : certified (startBox 5) bank1 bank4 rows5c10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c11 : certified (startBox 5) bank1 bank4 rows5c11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c12 : certified (startBox 5) bank1 bank4 rows5c12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c13 : certified (startBox 5) bank1 bank4 rows5c13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c14 : certified (startBox 5) bank1 bank4 rows5c14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c15 : certified (startBox 5) bank1 bank4 rows5c15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c16 : certified (startBox 5) bank1 bank4 rows5c16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c17 : certified (startBox 5) bank1 bank4 rows5c17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c18 : certified (startBox 5) bank1 bank4 rows5c18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c19 : certified (startBox 5) bank1 bank4 rows5c19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c20 : certified (startBox 5) bank1 bank4 rows5c20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c21 : certified (startBox 5) bank1 bank4 rows5c21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c22 : certified (startBox 5) bank1 bank4 rows5c22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5c23 : certified (startBox 5) bank1 bank4 rows5c23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5 : certified (startBox 5) bank1 bank4 rows5 = true := by simp only [rows5, certAppend, checked5c0, checked5c1, checked5c2, checked5c3, checked5c4, checked5c5, checked5c6, checked5c7, checked5c8, checked5c9, checked5c10, checked5c11, checked5c12, checked5c13, checked5c14, checked5c15, checked5c16, checked5c17, checked5c18, checked5c19, checked5c20, checked5c21, checked5c22, checked5c23, Bool.and_self]

end LowerCertificateData

open LowerCertificateData in
theorem lowerLeftImpossible : have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ := (13000 : ℕ); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ), (∀ (x10 : Fin (17 : ℕ)), x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x10| ≤ x8 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x6 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x7 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10) ∧ x4 x10 (x6 x10 + (3 / 400 : ℝ)) (x7 x10 + (3 / 400 : ℝ))) → (0 : ℝ) ≤ x9 (13 : Fin (17 : ℕ)) ∧ (4661 / 2000 : ℝ) ≤ x7 (13 : Fin (17 : ℕ)) ∧ x6 (13 : Fin (17 : ℕ)) ≤ (47 / 25 : ℝ) ∧ (0 : ℝ) ≤ x9 (15 : Fin (17 : ℕ)) ∧ x7 (15 : Fin (17 : ℕ)) ≤ (139 / 50 : ℝ) → (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) → False := by
  dsimp only
  intro x y a b hbox hb hsep
  apply LowerGeometry.six_stage bands posBands rows1 rows3 rows4 rows5 coverAll coverPos
    bandsEq1 bandsEq3 bandsEq4 bandsEq5 _ _ _ _ bankEq5 x y a b
    (t1528_initial_from_frozen x y a b hbox hb hsep) (fun i => (hbox i).1)
    (fun i => (hbox i).2.1) hsep
  · rw [bankEq0]
    exact checked1
  · rw [bankEq2]
    exact checked3
  · rw [bankEq3]
    exact checked4
  · rw [bankEq1,bankEq4]
    exact checked5

end PackingBranchThree

open Conjectures.Cuts

/-- Excludes T1528 branch 3 by combining the verified separation certificates for both signs of tile 15. -/
theorem Conjectures.Cuts.Task0c4807f499f20eb07ad967a3 : (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ → ℝ → Prop := fun (x6 x7 : ℝ) => x6 ≤ (2 : ℝ) * x7 ∧ x6 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x9 x11 ∧ |x10 x11| ≤ x9 x11 ∧ x6 x12 (x7 x11) ∧ x6 x12 (x8 x11)) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → (∀ (x13 : Fin (17 : ℕ)), x4 x13 (x7 x13 + (3 / 400 : ℝ)) (x8 x13 + (3 / 400 : ℝ)) ∧ ((↑x13 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x13 ∧ (4661 / 2000 : ℝ) ≤ x8 x13)) → False) := by
  exact Cutc15545f4ab45b8be2d5398b1
    Task83edce5b6d4667517d9d40c5
    (Cutd4ce66bcca8c8e2f573569ea
      PackingBranchThree.lowerLeftImpossible
      Task506c39f990d3ef8b4c5d7ccb
      Task7126c861af9bab35f1523746)


import GBLinnikShortQ5PrefixDirect
namespace GBLinnikShortQ5Core
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward

def seedRows (w : List ℕ) : List (List ℕ) := w :: w2 w :: List.replicate 10 (w3 w)
def hotRows (w : List ℕ) (n : ℕ) : List (List ℕ) := List.replicate n (w3 w)
def headRows (w : List ℕ) (L : ℕ) : List (List ℕ) := seedRows w ++ hotRows w (L-14)

theorem len_seed {w : List ℕ} (h : w.length=2048) :
    ∀ v∈seedRows w,v.length=2048 := by
  intro v hv
  simp only [seedRows,List.mem_cons,List.mem_replicate] at hv
  rcases hv with (rfl|rfl|⟨_,rfl⟩) <;> simp [w2,w3,h]

theorem len_hot {w : List ℕ} (n : ℕ) (h : w.length=2048) :
    ∀ v∈hotRows w n,v.length=2048 := by
  intro v hv
  rcases List.mem_replicate.mp hv with ⟨_,rfl⟩
  simp [w3,h]

theorem len_head {w : List ℕ} (L : ℕ) (h : w.length=2048) :
    ∀ v∈headRows w L,v.length=2048 := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · exact len_seed h v hv
  · exact len_hot _ h v hv

theorem ws_head {L0 L : ℕ} (h0 : 14≤L0) (hle : L0≤L) (w : List ℕ) :
    ws L w = headRows w L0 ++ endRows L0 L w := by
  simp only [ws,headRows,seedRows,hotRows,endRows,List.cons_append]
  simp only [←List.append_assoc,←List.replicate_add]
  congr 4
  omega

theorem checkpoint_append {M K s : ℕ} {A Z : List (List ℕ)} {x y q : Fast}
    (hA : ∀ v∈A,v.length=2048) (hZ : ∀ v∈Z,v.length=2048)
    (hx : Fast.shaped 2048 (M-11+1) x) (hy : Fast.shaped 2048 (M-11+1) y)
    (h₁ : (ff M K s A x).dom y)
    (h₂ : (ff M K (s+A.length) Z y).dom q) :
    (ff M K s (A++Z) x).dom q := by
  rw [ff_append]
  exact Fast.dom_trans (ff_mono hZ (ff_shape _ _ hA hx) hy h₁) h₂

theorem extend_hot {M K n m : ℕ} {w : List ℕ} {x y : Fast}
    (hw : w.length=2048) (hx : Fast.shaped 2048 (M-11+1) x)
    (p : (ff M K 1 (seedRows w ++ hotRows w n) (rootMass M)).dom x)
    (q : (ff M K (13+n) (hotRows w m) x).dom y) :
    (ff M K 1 (seedRows w ++ hotRows w (n+m)) (rootMass M)).dom y := by
  have hs : (seedRows w ++ hotRows w n).length=12+n := by
    simp [seedRows,hotRows]
    omega
  have hh : ∀ v∈seedRows w ++ hotRows w n,v.length=2048 := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact len_seed hw v hv
    · exact len_hot _ hw v hv
  have hq : (ff M K (1+(seedRows w ++ hotRows w n).length) (hotRows w m) x).dom y := by
    rw [hs,show 1+(12+n)=13+n by omega]
    exact q
  have hr : Fast.shaped 2048 (M-11+1) (rootMass M) := uniformMass_shape _ _ _
  have h := checkpoint_append hh (len_hot _ hw) hr hx p hq
  simpa only [List.append_assoc,hotRows,←List.replicate_add] using h

theorem checked_direct {M K s : ℕ} {A : List (List ℕ)} {x y : Fast}
    (hA : ∀ v∈A,v.length=2048) (hx : Fast.shaped 2048 (M-11+1) x)
    (h : (ffD M K s A x).checked y=true) : (ff M K s A x).dom y := by
  rw [←ffD_eq hA hx]
  exact Fast.dom_of_check h

theorem fastMoment_le_after_head {L0 L M K : ℕ} {w : List ℕ} {x : Fast}
    (h0 : 14≤L0) (hle : L0≤L) (hw : w.length=2048)
    (hx : Fast.shaped 2048 (M-11+1) x)
    (hhead : (ff M K 1 (headRows w L0) (rootMass M)).dom x) :
    fastMoment L M K w ≤ smallMoment L0 L M K w x := by
  have hs : (headRows w L0).length=L0-2 := by
    simp only [headRows,seedRows,hotRows,List.length_append,List.length_cons,List.length_replicate]
    omega
  change (parentTable 2048 (M-11+1) 1 (term w) (ff M K 1 (ws L w) (rootMass M))).sum ≤ _
  rw [ws_head h0 hle,ff_append,hs,show 1+(L0-2)=L0-1 by omega]
  exact sum_mono (parentTable_mono _ _ _ _
    (ff_mono (len_end hw) (ff_shape _ _ (len_head L0 hw) (uniformMass_shape _ _ _)) hx hhead))

end GBLinnikShortQ5Core


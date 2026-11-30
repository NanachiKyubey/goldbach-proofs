import GBLinnikDir6ShortFast
import GBLinnikGatedForwardDirectEdge

namespace GBLinnikDir6ShortCore
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward

def prefixRows (n : ℕ) (w : List ℕ) : List (List ℕ) :=
  w :: w2 w :: List.replicate n (w3 w)

def moreRows (n : ℕ) (w : List ℕ) : List (List ℕ) := List.replicate n (w3 w)

def endRows (L0 L : ℕ) (w : List ℕ) : List (List ℕ) :=
  List.replicate (L-L0) (w3 w) ++ [w2 w]

def ff (M K s : ℕ) (ws : List (List ℕ)) (u : Fast) : Fast :=
  forwardFast 2048 (M-12+1) scale K s ws u
def ffD (M K s : ℕ) (ws : List (List ℕ)) (u : Fast) : Fast :=
  forwardDirect 2048 (M-12+1) scale K s ws u
def rootMass (M : ℕ) : Fast := uniformMass 4096 (M-12+1) (2^48)

theorem ffD_eq {M K s : ℕ} {ws : List (List ℕ)} {u : Fast}
    (hw : ∀ x∈ws,x.length=4096) (hu : Fast.shaped 4096 (M-12+1) u) :
    ffD M K s ws u=ff M K s ws u := forwardDirect_eq ws u hw hu

theorem len_pref {n : ℕ} {w : List ℕ} (h : w.length=4096) :
    ∀ v∈prefixRows n w,v.length=4096 := by
  intro v hv
  simp only [prefixRows,List.mem_cons,List.mem_replicate] at hv
  rcases hv with (rfl|rfl|⟨_,rfl⟩) <;> simp [w2,w3,h]

theorem len_more {n : ℕ} {w : List ℕ} (h : w.length=4096) :
    ∀ v∈moreRows n w,v.length=4096 := by
  intro v hv
  rcases List.mem_replicate.mp hv with ⟨_,rfl⟩
  simp [w3,h]

theorem len_end {L0 L : ℕ} {w : List ℕ} (h : w.length=4096) :
    ∀ v∈endRows L0 L w,v.length=4096 := by
  intro v hv
  simp only [endRows,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with (⟨_,rfl⟩|rfl) <;> simp [w2,w3,h]

theorem shape_push {M K s : ℕ} {rs : List (List ℕ)} {u : Fast}
    (hRs : ∀ w∈rs,w.length=4096) (hu : Fast.shaped 4096 (M-12+1) u) :
    Fast.shaped 4096 (M-12+1) (ff M K s rs u) :=
  forwardFast_shape rs u hRs hu

theorem ff_app (M K s : ℕ) (rs zs : List (List ℕ)) (u : Fast) :
    ff M K s (rs++zs) u = ff M K (s+rs.length) zs (ff M K s rs u) :=
  forwardFast_append _ _ _ _ _ _ _ _

theorem prefixRows_append (n m : ℕ) (w : List ℕ) :
    prefixRows (n+m) w=prefixRows n w++moreRows m w := by
  simp only [prefixRows,moreRows,List.cons_append,List.replicate_add]

theorem prefixRows_length (n : ℕ) (w : List ℕ) : (prefixRows n w).length=2+n := by
  simp [prefixRows]
  omega

def ps (M K n : ℕ) (w : List ℕ) : Fast := ff M K 1 (prefixRows n w) (rootMass M)

theorem ps_push {M K n m : ℕ} {w : List ℕ} {u v : Fast}
    (hw : w.length=4096) (hu : Fast.shaped 4096 (M-12+1) u)
    (h0 : (ps M K n w).dom u)
    (h1 : (ffD M K (3+n) (moreRows m w) u).checked v = true) :
    (ps M K (n+m) w).dom v := by
  have h : Fast.shaped 4096 (M-12+1) (ps M K n w) :=
    shape_push (len_pref hw) (uniformMass_shape _ _ _)
  have hr : ∀ v∈moreRows m w,v.length=4096 := len_more hw
  have hc := Fast.dom_of_check h1
  rw [ffD_eq hr hu] at hc
  unfold ps
  rw [prefixRows_append,ff_app,prefixRows_length,show 1+(2+n)=3+n by omega]
  exact Fast.dom_trans (forwardFast_mono hr h hu h0) hc

theorem ps_start {M K n : ℕ} {w : List ℕ} {u : Fast}
    (hw : w.length=4096)
    (h : (ffD M K 1 (prefixRows n w) (rootMass M)).checked u=true) :
    (ps M K n w).dom u := by
  have hR : Fast.shaped 4096 (M-12+1) (rootMass M) := uniformMass_shape _ _ _
  have hc := Fast.dom_of_check h
  rw [ffD_eq (len_pref hw) hR] at hc
  exact hc

def smallD (L0 L M K : ℕ) (w : List ℕ) (u : Fast) : ℕ :=
  (directTable 4096 (M-12+1) 1 (term w) (ffD M K (L0-1) (endRows L0 L w) u)).sum

theorem terminal_le {L0 L M K : ℕ} {w : List ℕ} {u : Fast}
    (h4 : 4≤L0) (hL : L0≤L) (hw : w.length=4096)
    (hu : Fast.shaped 4096 (M-12+1) u)
    (hd : (ps M K (L0-4) w).dom u) :
    fastMoment L M K w ≤ smallD L0 L M K w u := by
  have he : ws L w = prefixRows (L0-4) w ++ endRows L0 L w := by
    simp only [ws,prefixRows,endRows,List.cons_append,←List.append_assoc,←List.replicate_add]
    congr 4
    omega
  have he' := len_end (L0:=L0) (L:=L) hw
  have hp : Fast.shaped 4096 (M-12+1) (ps M K (L0-4) w) :=
    shape_push (len_pref hw) (uniformMass_shape _ _ _)
  unfold smallD
  rw [ffD_eq he' hu, directTable_eq _ (shape_push he' hu)]
  change (parentTable 4096 (M-12+1) 1 (term w) (ff M K 1 (ws L w) (rootMass M))).sum ≤ _
  rw [he,ff_app,prefixRows_length,show 1+(2+(L0-4))=L0-1 by omega]
  exact sum_mono (parentTable_mono _ _ _ _ (forwardFast_mono he' hp hu hd))

def unpack (v : List (ℕ×List ℕ)) : List ℕ :=
  v.flatMap (fun (n,m) => m.map (fun x => x<<<n))

end GBLinnikDir6ShortCore
#print axioms GBLinnikDir6ShortCore.terminal_le

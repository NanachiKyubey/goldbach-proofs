import GBLinnikShortQ5Fast
import GBLinnikGatedForwardFastMono
namespace GBLinnikShortQ5Core
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward

def startRows (w : List ℕ) : List (List ℕ) := w :: w2 w :: List.replicate 22 (w3 w)
def midRows (w : List ℕ) : List (List ℕ) := List.replicate 24 (w3 w)
def preRows (L0 : ℕ) (w : List ℕ) : List (List ℕ) := List.replicate (L0-50) (w3 w)
def endRows (L0 L : ℕ) (w : List ℕ) : List (List ℕ) := List.replicate (L-L0) (w3 w) ++ [w2 w]

theorem ws_decomp {L0 L : ℕ} (h0 : 50≤L0) (hle : L0≤L) (w : List ℕ) :
    ws L w = startRows w ++ (midRows w ++ (preRows L0 w ++ endRows L0 L w)) := by
  simp only [ws,startRows,midRows,preRows,endRows,List.cons_append]
  simp only [←List.append_assoc,←List.replicate_add]
  congr 4
  omega

def ff (M K s : ℕ) (ws : List (List ℕ)) (u : Fast) : Fast :=
  forwardFast 1024 (M-11+1) scale K s ws u
def rootMass (M : ℕ) : Fast := uniformMass 2048 (M-11+1) (2^49)
def smallMoment (L0 L M K : ℕ) (w : List ℕ) (u : Fast) : ℕ :=
  (parentTable 2048 (M-11+1) 1 (term w) (ff M K (L0-1) (endRows L0 L w) u)).sum

theorem ff_mono {M K s : ℕ} {ws : List (List ℕ)} {u v : Fast}
    (hw : ∀ x∈ws,x.length=2048) (hu : Fast.shaped 2048 (M-11+1) u)
    (hv : Fast.shaped 2048 (M-11+1) v) (h : u.dom v) :
    (ff M K s ws u).dom (ff M K s ws v) :=
  forwardFast_mono hw hu hv h

theorem ff_shape {M K s : ℕ} (ws : List (List ℕ)) (u : Fast)
    (hw : ∀ x∈ws,x.length=2048) (hu : Fast.shaped 2048 (M-11+1) u) :
    Fast.shaped 2048 (M-11+1) (ff M K s ws u) :=
  forwardFast_shape _ _ hw hu

theorem ff_append (M K s : ℕ) (ws zs : List (List ℕ)) (u : Fast) :
    ff M K s (ws++zs) u = ff M K (s+ws.length) zs (ff M K s ws u) :=
  forwardFast_append _ _ _ _ _ _ _ _

theorem len_start {w : List ℕ} (h : w.length=2048) :
    ∀ v∈startRows w,v.length=2048 := by
  intro v hv
  simp only [startRows,List.mem_cons,List.mem_replicate] at hv
  rcases hv with (rfl|rfl|⟨_,rfl⟩) <;> simp [w2,w3,h]

theorem len_mid {w : List ℕ} (h : w.length=2048) :
    ∀ v∈midRows w,v.length=2048 := by
  intro v hv
  rcases List.mem_replicate.mp hv with ⟨_,rfl⟩
  simp [w3,h]

theorem len_pre {L0 : ℕ} {w : List ℕ} (h : w.length=2048) :
    ∀ v∈preRows L0 w,v.length=2048 := by
  intro v hv
  rcases List.mem_replicate.mp hv with ⟨_,rfl⟩
  simp [w3,h]

theorem len_end {L0 L : ℕ} {w : List ℕ} (h : w.length=2048) :
    ∀ v∈endRows L0 L w,v.length=2048 := by
  intro v hv
  simp only [endRows,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with (⟨_,rfl⟩|rfl) <;> simp [w2,w3,h]

theorem fastMoment_le_small {L0 L M K : ℕ} {w : List ℕ} {x y z : Fast}
    (h0 : 50≤L0) (hle : L0≤L) (hw : w.length=2048)
    (hx : Fast.shaped 2048 (M-11+1) x) (hy : Fast.shaped 2048 (M-11+1) y)
    (hz : Fast.shaped 2048 (M-11+1) z)
    (c1 : (ff M K 1 (startRows w) (rootMass M)).dom x)
    (c2 : (ff M K 25 (midRows w) x).dom y)
    (c3 : (ff M K 49 (preRows L0 w) y).dom z) :
    fastMoment L M K w ≤ smallMoment L0 L M K w z := by
  let X := ff M K 1 (startRows w) (rootMass M)
  let Y := ff M K 25 (midRows w) X
  let Z := ff M K 49 (preRows L0 w) Y
  have hX : Fast.shaped 2048 (M-11+1) X := ff_shape _ _ (len_start hw) (uniformMass_shape _ _ _)
  have hY : Fast.shaped 2048 (M-11+1) Y := ff_shape _ _ (len_mid hw) hX
  have hZ : Fast.shaped 2048 (M-11+1) Z := ff_shape _ _ (len_pre hw) hY
  have d2 : Y.dom y := Fast.dom_trans (ff_mono (K:=K) (s:=25) (len_mid hw) hX hx c1) c2
  have d3 : Z.dom z := Fast.dom_trans (ff_mono (K:=K) (s:=49) (len_pre hw) hY hy d2) c3
  change (parentTable 2048 (M-11+1) 1 (term w) (ff M K 1 (ws L w) (rootMass M))).sum ≤ _
  rw [ws_decomp h0 hle,ff_append,ff_append,ff_append]
  have h1 : (startRows w).length=24 := by simp [startRows]
  have h2 : (midRows w).length=24 := by simp [midRows]
  have h3 : (preRows L0 w).length=L0-50 := by simp [preRows]
  simp only [h1,h2,h3]
  rw [show 1+24+24+(L0-50)=L0-1 by omega]
  exact sum_mono (parentTable_mono _ _ _ _ (ff_mono (len_end hw) hZ hz d3))

def unpack (l : List (ℕ × List ℕ)) : List ℕ :=
  l.flatMap (fun (s,m) => m.map (fun v => v*2^s))

end GBLinnikShortQ5Core



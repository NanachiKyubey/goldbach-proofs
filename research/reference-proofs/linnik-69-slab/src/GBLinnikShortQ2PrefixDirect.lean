import GBLinnikShortQ2Prefix
import GBLinnikGatedForwardDirectEdge
namespace GBLinnikShortQ2Core
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
instance fastShapedDec (N R : ℕ) (u : Fast) : Decidable (Fast.shaped N R u) := by
  unfold Fast.shaped; infer_instance
def ffD (M K s : ℕ) (ws : List (List ℕ)) (u : Fast) : Fast :=
  forwardDirect 512 (M-10+1) scale K s ws u
theorem ffD_eq {M K s : ℕ} {ws : List (List ℕ)} {u : Fast}
    (hw : ∀ x∈ws,x.length=1024) (hu : Fast.shaped 1024 (M-10+1) u) :
    ffD M K s ws u=ff M K s ws u := forwardDirect_eq ws u hw hu

def smallMomentD (L0 L M K : ℕ) (w : List ℕ) (u : Fast) : ℕ :=
  (directTable 1024 (M-10+1) 1 (term w) (ffD M K (L0-1) (endRows L0 L w) u)).sum
theorem smallMomentD_eq {L0 L M K : ℕ} {w : List ℕ} {u : Fast}
    (hw : w.length=1024) (hu : Fast.shaped 1024 (M-10+1) u) :
    smallMomentD L0 L M K w u=smallMoment L0 L M K w u := by
  unfold smallMomentD smallMoment
  have hre : ∀ x∈endRows L0 L w,x.length=1024 := len_end hw
  rw [ffD_eq hre hu,directTable_eq _ (ff_shape _ _ hre hu)]
end GBLinnikShortQ2Core

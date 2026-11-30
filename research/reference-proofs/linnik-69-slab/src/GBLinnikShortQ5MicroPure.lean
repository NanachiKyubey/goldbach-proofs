
import GBLinnikShortQ5Micro
import GBLinnikGuardedKernelLink

namespace GBLinnikShortQ5Core
open GBLinnikGuardedKernel GBLinnikGatedFast GBLinnikGatedForward GBLinnikGateFree

theorem kernel_seed {M K : ℕ} (w : List ℕ) (u : State)
    (h : checked (forward 1024 (M-11+1) (2^60) K 1 (start w 10)
        (init 2048 (M-11+1) (2^49))) u=true) :
    (ffD M K 1 (seedRows w) (rootMass M)).checked (embed u)=true :=
  checked_forward 1024 _ _ K 1 _ _ u h

theorem kernel_hot {M K s n : ℕ} (w : List ℕ) (u v : State)
    (h : checked (forward 1024 (M-11+1) (2^60) K s (mid w n) u) v=true) :
    (ffD M K s (hotRows w n) (embed u)).checked (embed v)=true :=
  checked_forward 1024 _ _ K s _ u v h

theorem kernel_terminal (L0 L M K : ℕ) (w : List ℕ) (u : State) :
    terminal 1024 (M-11+1) K (L0-1) (finish w (L-L0)) w u =
      smallMomentD L0 L M K w (embed u) := by
  rw [terminal_eq]
  rfl

end GBLinnikShortQ5Core


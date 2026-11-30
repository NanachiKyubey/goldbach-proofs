import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabsData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Explicit-numeral, flat-component loop composition: prevents kernel unfolding of `mMomLoop`. -/
theorem mMomLoop_add_eq {si cap sn a b c j j2 x0 x1 x2 x3 y0 y1 y2 y3 : Nat} {m : MMasks}
    {z : Nat × Nat × Nat × Nat}
    (hc : a + b = c) (hj2 : j + a = j2)
    (h1 : mMomLoop si cap sn m a j x0 x1 x2 x3 = some (y0, y1, y2, y3))
    (h2 : mMomLoop si cap sn m b j2 y0 y1 y2 y3 = some z) :
    mMomLoop si cap sn m c j x0 x1 x2 x3 = some z := by
  subst hc; subst hj2
  exact mMomLoop_add si cap sn m a b j x0 x1 x2 x3 (y0, y1, y2, y3) z h1 h2

/-- Iterated `k`-step `mEPosStep` product. -/
def mEPosIter (ePos : SwSci18) : Nat → SwSci18 → SwSci18
  | 0, cur => cur
  | n + 1, cur => mEPosIter ePos n (cur.mul ePos)

/-- Splits `mEvalCheckTree` into two independent slices checked via `decide +kernel`. -/
theorem mEvalCheckTree_split (si : Nat) (ePos : SwSci18) (b0L d0L : List Nat) (pr : List Int)
    (tab : MapTree (SwSci18 × SwSci18)) :
    ∀ a b c k0 k1 cur,
      a + b = c → k0 + a = k1 →
      mEvalCheckTree si ePos b0L d0L pr tab a k0 cur = true →
      mEvalCheckTree si ePos b0L d0L pr tab b k1 (mEPosIter ePos a cur) = true →
      mEvalCheckTree si ePos b0L d0L pr tab c k0 cur = true
  | 0, b, c, k0, k1, cur, hc, hk, _, hb => by
    have : b = c := by lia
    have : k0 = k1 := by lia
    subst_vars; exact hb
  | a + 1, b, c, k0, k1, cur, hc, hk, ha, hb => by
    have hc' : c = (a + b) + 1 := by lia
    rw [hc']
    unfold mEvalCheckTree at ha ⊢
    simp only [Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, mEvalCheckTree_split si ePos b0L d0L pr tab a b (a + b) (k0 + 1) k1 (cur.mul ePos)
      rfl (by lia) ha.2 hb⟩

/-- Explicit-checkpoint variant of `mEvalCheckTree_split` (avoids >512 `mEPosIter` depth). -/
theorem mEvalCheckTree_split_eq (si : Nat) (ePos : SwSci18) (b0L d0L : List Nat) (pr : List Int)
    (tab : MapTree (SwSci18 × SwSci18))
    {a b c k0 k1 : Nat} {cur cur1 : SwSci18}
    (hc : a + b = c) (hk : k0 + a = k1) (hcur : mEPosIter ePos a cur = cur1)
    (ha : mEvalCheckTree si ePos b0L d0L pr tab a k0 cur = true)
    (hb : mEvalCheckTree si ePos b0L d0L pr tab b k1 cur1 = true) :
    mEvalCheckTree si ePos b0L d0L pr tab c k0 cur = true := by
  subst hcur
  exact mEvalCheckTree_split si ePos b0L d0L pr tab a b c k0 k1 cur hc hk ha hb


/-- Flat-component `do`-bind composition for `mInitRows` followed by `mMomLoop`. -/
theorem mInit_bind_mMomLoop {si fp sn cap nBins bj : Nat} {prim : Bool}
    {b0 b1 d0 d1 : Nat} {fin : Nat × Nat × Nat × Nat}
    (h1 : mInitRows si fp prim sn (cap + 1) = some (b0, b1, d0, d1))
    (h2 : mMomLoop si cap sn (mkMMasks (cap + 1)) nBins bj b0 b1 d0 d1 = some fin) :
    (do let (x0, x1, x2, x3) ← mInitRows si fp prim sn (cap + 1)
        mMomLoop si cap sn (mkMMasks (cap + 1)) nBins bj x0 x1 x2 x3) = some fin := by
  simp only [Bind.bind, Option.bind, h1]
  exact h2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

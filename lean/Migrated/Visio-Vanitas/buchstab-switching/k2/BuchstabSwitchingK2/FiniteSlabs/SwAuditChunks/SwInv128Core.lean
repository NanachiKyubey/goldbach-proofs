import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fine `1/128` Exact-Prime Reciprocal Mass Core (`SwAuditChunks/SwInv128Core.lean`)

Zero-Mathlib (`Init`-only) pure-kernel engine computing `SW18` upper bounds on
`∑_{p ∈ swBinPrimes 128 k} (1 / p)` for `k ∈ [513, 2432]` (`[4, 19]`):
- `513 ≤ k ≤ 1536` (`[4, 12]`, `p ≤ 162754`): exact `∑ ceilDiv SW18 p` via `segPrimeMask`
- `1537 ≤ k ≤ 2432` (`(12, 19]`, `p ≤ 178482300`): `ceilDiv (runQuadMassHi28 ...) SCALE`
  reusing `SwQuadSieveCore.evalQuadMassHi28Seg` directly (since `1 / p ≤ 1 / (p - 1)`!).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-- Exact bit-scanner accumulating `ceilDiv SW18 (2 * (L0 + j) + 1)` for every set bit `j`
    in a 64-bit word `w`, skipping zero words/bits fast. -/
def scanExactInv18Word (baseP : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, w, acc =>
    if w == 0 then acc
    else
      let acc' := if (w &&& 1) == 1 then acc + ceilDiv SW18 (baseP : Int) else acc
      scanExactInv18Word (baseP + 2) n (w >>> 1) acc'

/-- Scan `nWords` 64-bit words of `pm` starting at odd integer `baseP = 2 * L0 + 1`. -/
def scanExactInv18Words (baseP : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, pm, acc =>
    if pm == 0 then acc
    else
      let w := pm &&& MASK64
      let acc' := if w == 0 then acc else scanExactInv18Word baseP 64 w acc
      scanExactInv18Words (baseP + 128) n (pm >>> 64) acc'

/-- Exact `SW18` upper bound on `∑_{i ∈ oddPrimesIdx L0 (L0 + W)} 1 / (2 * i + 1)`. -/
def evalExactInv18Seg (L0 W : Nat) : Int :=
  if W == 0 then 0
  else
    let pm := segPrimeMask L0 W
    let nWords := (W + 63) / 64
    scanExactInv18Words (2 * L0 + 1) nWords pm 0

def chInv128ForBin (k : Nat) : Nat :=
  if k ≤ 1920 then 16
  else if k ≤ 2144 then 64
  else if k ≤ 2320 then 256
  else 512

def segWInv128ForCh (ch : Nat) : Nat :=
  if ch == 16 then 131072 else if ch == 64 then 262144 else 524288

/-- Certified `SW18` upper bound for `1/128`-bin `k` given exact endpoints `(L0, L1)`. -/
def certInv128FromL (k L0 L1 : Nat) : Int :=
  if L1 ≤ L0 then 0
  else if k ≤ 1536 then
    evalExactInv18Seg L0 (L1 - L0)
  else
    let ch := chInv128ForBin k
    let sw := segWInv128ForCh ch
    ceilDiv (runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0) SCALE

theorem certInv128FromL_quad_eq {k L0 L1 ch sw fuel : Nat} {m28 res : Int}
    (hk : 1536 < k) (hlt : L0 < L1)
    (hch : chInv128ForBin k = ch) (hsw : segWInv128ForCh ch = sw)
    (hf : (L1 - L0) / sw + 2 = fuel)
    (hrun : runQuadMassHi28 ch sw fuel L0 L1 0 = m28)
    (hres : ceilDiv m28 SCALE = res) :
    certInv128FromL k L0 L1 = res := by
  unfold certInv128FromL
  have h1 : ¬ L1 ≤ L0 := by lia
  have h2 : ¬ k ≤ 1536 := by lia
  simp only [h1, h2, ↓reduceIte, hch, hsw, hf, hrun, hres]

def checkEps128Batch (ks : List (Nat × Nat)) : Bool :=
  ks.all fun (k, e) => expFloorNatLo k 128 == e && expCeilNatHi k 128 == e

theorem checkEps128Batch_sound {ks : List (Nat × Nat)}
    (h : checkEps128Batch ks = true) :
    ∀ p ∈ ks, expFloorNatLo p.1 128 = p.2 ∧ expCeilNatHi p.1 128 = p.2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

def checkInv128SmallBatch (items : List (Nat × Nat × Nat × Int)) : Bool :=
  items.all fun (k, L0, L1, v) => certInv128FromL k L0 L1 == v

theorem checkInv128SmallBatch_sound {items : List (Nat × Nat × Nat × Int)}
    (h : checkInv128SmallBatch items = true) :
    ∀ p ∈ items, certInv128FromL p.1 p.2.1 p.2.2.1 = p.2.2.2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [beq_iff_eq] at h1
  exact h1

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

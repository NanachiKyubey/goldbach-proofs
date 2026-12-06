import GoldbachBridge.Pointwise

namespace GoldbachBridge.RoughReflection

open Finset

/-- Inclusive integer endpoints for a subfamily of a marked row and its
two-prime moduli. Apply ceil to lower real endpoints and floor to upper ones. -/
structure TransferRanges where
  markLo : ℕ
  markHi : ℕ
  nextLo : ℕ
  nextHi : ℕ
  pLo : ℕ
  pHi : ℕ
  qLo : ℕ
  qHi : ℕ

def markedIn (b : TransferRanges) (r : ℕ) : Bool := decide (b.markLo ≤ r ∧ r ≤ b.markHi)

def cofactorIn (b : TransferRanges) (r k : ℕ) : Bool :=
  decide (r ≤ k.minFac ∧ b.nextLo ≤ k.minFac ∧ k.minFac ≤ b.nextHi ∧
    k.minFac.Prime ∧ (k/k.minFac).Prime)

noncomputable def transferDensity (N : ℕ) (b : TransferRanges) (r : ℕ) : ℝ :=
  let row := (central N).filter (r ∣ ·)
  ((row.filter fun n => cofactorIn b r (n/r)).card : ℝ) / row.card

def transferActual (N : ℕ) (b : TransferRanges) (n : ℕ) : ℝ :=
  if markedIn b n.minFac ∧ ¬n.minFac ∣ N ∧ cofactorIn b n.minFac (n/n.minFac) then 1 else 0

noncomputable def transferModel (N W : ℕ) (b : TransferRanges) (n : ℕ) : ℝ :=
  ((W : ℝ)/W.totient) * ∑ r ∈ n.primeFactors, if markedIn b r ∧ ¬r ∣ N ∧
    (n/r).Coprime W then transferDensity N b r else 0

def transferProbe (c : Cuts) (b : TransferRanges) (m : ℕ) : ℤ :=
  if m.Coprime c.W then
    ∑ s ∈ (orderedPairs c.T m).filter (fun s => c.S < s.1*s.2 ∧
      b.pLo ≤ s.1 ∧ s.1 ≤ b.pHi ∧ b.qLo ≤ s.2 ∧ s.2 ≤ b.qHi),
      orderedPairScore c.z c.T s.1 s.2 (m/(s.1*s.2))
  else 0

/-- The exact summand covered in the written transfer from Maynard 5.1. -/
noncomputable def transferred (N : ℕ) (c : Cuts) (b : TransferRanges) : ℝ :=
  reflected N (fun n => transferActual N b n - transferModel N c.W b n) (transferProbe c b)

/-- The analytic assertion for cutoffs and boxes indexed by the target N. -/
def transferSaving (cuts : ℕ → Cuts) (box : ℕ → TransferRanges) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    |transferred N (cuts N) (box N)| ≤ C*(N : ℝ)/(Real.log (N : ℝ))^A

/-- This coefficient is constant on the whole explicit transfer box, including
composite values of the untested cofactor x. -/
theorem orderedPairScore_four {z T p q x : ℕ} (hp : p < z) (hq : z ≤ q)
    (hqx : q < x) (hx : x ≤ T) : orderedPairScore z T p q x = 4 := by
  let D : Finset ℕ := {p,q,x}
  have hpq := hp.trans_le hq
  have hpx := hpq.trans hqx
  have hkeep : D.filter (· ≤ T) = D := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h|h|h <;> subst d <;> omega
  have hlow : D.filter (· < z) = {p} := by
    ext d
    simp only [D, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl,hd⟩
      rcases hl with h|h|h <;> omega
    · rintro rfl
      exact ⟨Or.inl rfl,hp⟩
  change 2 * ((D.filter (· ≤ T)).card : ℤ) - (((D.filter (· ≤ T)).filter (· < z)).card : ℤ) - 1 = 4
  rw [hkeep, hlow]
  simp [D, hpq.ne, hpx.ne, hqx.ne]

/-- Analytic control of one component can be subtracted from the outstanding
finite bound without disturbing either prime witness. -/
theorem goldbach_after_transfer {N : ℕ} (c : Cuts) (b : TransferRanges) {U : ℝ} (hU : 0 < U)
    (hyv : c.y ≤ c.v) (hvw : c.v ≤ c.w) (hwt : c.w ≤ c.terminal) (htz : c.terminal ≤ c.z)
    (hstart : (6059/5000 : ℝ)*U ≤ (excess (central N) N c.z c.y : ℝ))
    (hbase : baseline N c + (discardedLoss N c : ℝ) ≤ (1034/1000 : ℝ)*U)
    (hcell : |transferred N c b| ≤ U/2000)
    (hrest : openLoss N c - transferred N c b ≤ (345/2000 : ℝ)*U) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  apply goldbach_of_long_pairs_and_four_factors c hU hyv hvw hwt htz hstart hbase
  linarith [(abs_le.mp hcell).2]

end GoldbachBridge.RoughReflection

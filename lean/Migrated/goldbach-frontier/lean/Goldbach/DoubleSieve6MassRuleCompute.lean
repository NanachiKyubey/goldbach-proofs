import Goldbach.DoubleSieve6MassCompute

/-! Natural cross-multiplication checks for the cubature moments. -/

namespace Goldbach.DS6.Finite

def powProduct : List ℕ → List ℕ → ℕ
  | a :: as, e :: es => a ^ e * powProduct as es
  | _, _ => 1

/-- All node denominators divide a common denominator for the monomials. -/
def MassRule.denCheck (rule : MassRule) (common : ℕ) : Bool :=
  decide (0 < rule.weightDen ∧ 0 < common) &&
    rule.blocks.all fun block => decide (0 < block.nodeDen ∧ common % block.nodeDen = 0)

def MassBlock.momentNum (b : MassBlock) (common : ℕ) (exponents : List ℕ) : ℕ :=
  (common / b.nodeDen) ^ exponents.sum * (b.nodes.map (powProduct · exponents)).sum

def MassRule.momentLanes (rule : MassRule) (common : ℕ) (exponents : List ℕ) : ℕ × ℕ :=
  let terms := rule.blocks.map fun b =>
    let total := b.momentNum common exponents
    (b.weightPos * total, b.weightNeg * total)
  ((terms.map Prod.fst).sum, (terms.map Prod.snd).sum)

def MassRule.checkMoment (rule : MassRule) (common : ℕ) (exponents : List ℕ) : Bool :=
  let (pos, neg) := rule.momentLanes common exponents
  let n := exponents.length - 1
  let totalFact := (n + exponents.sum).factorial
  let target := rule.weightDen * common ^ exponents.sum * n.factorial * (exponents.map Nat.factorial).prod
  decide (pos * totalFact = neg * totalFact + target)

end Goldbach.DS6.Finite

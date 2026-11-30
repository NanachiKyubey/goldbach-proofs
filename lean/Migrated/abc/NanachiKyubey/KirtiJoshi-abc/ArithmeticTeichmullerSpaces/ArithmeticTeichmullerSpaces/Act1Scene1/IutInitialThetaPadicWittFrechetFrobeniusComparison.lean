import ArithmeticTeichmullerSpaces.Act1Scene1.IutInitialThetaPadicWittAllRadiusFrobeniusComparison
import ArithmeticTeichmullerSpaces.Act1Scene1.FrobeniusCompletionSquare
import ArithmeticTeichmullerSpaces.Act1Scene1.IutInitialThetaPadicWittFrechetComparison
import ArithmeticTeichmullerSpaces.Act1Scene1.IutInitialThetaWittFrechetFrobenius
import ArithmeticTeichmullerSpaces.Act1Scene1.PadicWittFrechetFrobenius

/-!
source-id: JT-SCENE1-INITIAL-THETA-PADIC-WITT-FRECHET-FROBENIUS-COMPARISON
source: Joshi II `se:ff-rings` and `pr:teichmuller-lift-A/B`, Frobenius
on the bounded Witt period subring and its all-radius completion.
fidelity: proves that the existing actual-to-standard comparison commutes
with Frobenius on the original Hausdorff completions and with inverse
Frobenius. A generic function square consumes the proved native all-radius
naturality and separately cached original completion-to-carrier laws.
The original carriers,
ring equivalences, bounded ringFun and Frobenius maps are retained.
Original proofs; no reference implementation copied. Prologue R5 unchanged.
boundary: Scene1/Derived; scalar and Tate-log transport, paper B/general E
identifications, and H1e/BK identities remain separate obligations.
-/

namespace JoshiTeich.Act1Scene1.InitialThetaPadicWittFrechetComparison

open JoshiTeich.Prologue
noncomputable section
universe u
variable {AG : JoshiTeich.ReferenceIut.AnabelianGeometry.{u}}
variable {TG : JoshiTeich.ReferenceIut.TemperedGeometry AG}
variable (D : JoshiTeich.ReferenceIut.InitialThetaData AG TG)
variable (w : (iutInitialThetaTateParameterData D).places)

local instance selectedPrimeFrechetFrobeniusComparison :
    Fact (Arithmetic.residueChar w.1).Prime :=
  ⟨Arithmetic.residueChar_prime w.1⟩

private theorem carrierRingEquivNative (x : ActualCompleted D w) :
    carrierRingEquiv D w x =
      InitialThetaPadicWittAllRadiusComparison.NativeFunction.ringEquivFun D w
        (InitialThetaWittFrechetComparison.ringEquiv D w x) := rfl

private theorem actualFrobeniusNative (x : ActualCompleted D w) :
    InitialThetaWittFrechetComparison.ringEquiv D w
        (InitialThetaWittFrechetFrobenius.frobeniusEquiv D w x) =
      InitialThetaWittAllRadiusFrobenius.NativeFunction.frobeniusFun D w
        (InitialThetaWittFrechetComparison.ringEquiv D w x) :=
  InitialThetaWittFrechetFrobenius.frobeniusEquiv_apply D w x

private theorem standardFrobeniusNative (x : StandardCarrier D w) :
    PadicWittAllRadiusFrobenius.NativeFunction.frobeniusFun (Arithmetic.residueChar w.1) x =
      PadicWittAllRadiusFrobenius.frobeniusEquiv (Arithmetic.residueChar w.1) x := rfl

theorem carrierRingEquiv_frobenius (x : ActualCompleted D w) :
    carrierRingEquiv D w (InitialThetaWittFrechetFrobenius.frobeniusEquiv D w x) =
      PadicWittAllRadiusFrobenius.frobeniusEquiv (Arithmetic.residueChar w.1) (carrierRingEquiv D w x) := by
  rw [carrierRingEquivNative D w (InitialThetaWittFrechetFrobenius.frobeniusEquiv D w x),
    actualFrobeniusNative D w x, ← standardFrobeniusNative D w (carrierRingEquiv D w x),
    carrierRingEquivNative D w x]
  exact InitialThetaPadicWittAllRadiusComparison.ringEquiv_frobenius D w
    (InitialThetaWittFrechetComparison.ringEquiv D w x)

theorem ringEquiv_frobenius (x : ActualCompleted D w) :
    ringEquiv D w (InitialThetaWittFrechetFrobenius.frobeniusEquiv D w x) =
      PadicWittFrechetFrobenius.frobeniusEquiv (Arithmetic.residueChar w.1) (ringEquiv D w x) := by
  let p := Arithmetic.residueChar w.1
  let j := PadicWittFrechetComparison.ringEquiv p
  let F := InitialThetaWittFrechetFrobenius.frobeniusEquiv D w
  let G := PadicWittFrechetFrobenius.frobeniusEquiv p
  let g := PadicWittAllRadiusFrobenius.frobeniusEquiv p
  apply j.injective
  calc
    j (ringEquiv D w (F x)) = carrierRingEquiv D w (F x) := ringEquiv_toCarrier D w _
    _ = g (carrierRingEquiv D w x) := carrierRingEquiv_frobenius D w x
    _ = g (j (ringEquiv D w x)) := congrArg g (ringEquiv_toCarrier D w x).symm
    _ = j (G (ringEquiv D w x)) := (PadicWittFrechetFrobenius.frobeniusEquiv_apply p _).symm

set_option linter.defProp false in
private def actualInverseRight :=
  (InitialThetaWittFrechetFrobenius.frobeniusEquiv D w).apply_symm_apply

set_option linter.defProp false in
private def standardInverseLeft (p : ℕ) [Fact p.Prime] :=
  (PadicWittFrechetFrobenius.frobeniusEquiv p).symm_apply_apply

set_option linter.defProp false in
def ringEquiv_inverseFrobenius :=
  Function.Semiconj.inverses_right (ringEquiv_frobenius D w)
    (actualInverseRight D w)
    (standardInverseLeft (Arithmetic.residueChar w.1))

end
end JoshiTeich.Act1Scene1.InitialThetaPadicWittFrechetComparison

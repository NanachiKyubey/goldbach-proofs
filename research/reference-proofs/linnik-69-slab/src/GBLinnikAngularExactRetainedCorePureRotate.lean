import GBLinnikAngularExactRetainedCorePureSound
import GBLinnikAngularExactRetainedCorePureTables
import GBLinnikAngularExactRetainedRot3
import GBLinnikAngularExactRetainedRot5
import GBLinnikAngularExactRetainedRot7
import GBLinnikAngularExactRetainedRot11
import GBLinnikAngularExactRetainedRot13
import GBLinnikAngularExactRetainedRot15
import GBLinnikAngularExactRetainedRot17
import GBLinnikAngularExactRetainedRot19
import GBLinnikAngularExactRetainedRot21
import GBLinnikAngularExactRetainedRot23
import GBLinnikAngularExactRetainedRot29
import GBLinnikAngularExactRetainedRot31
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pureTab3 : rotationWith 3 root3 = GBLinnikAngularExactRetainedCorePure.tab3 := eqRot3
theorem purePhi3 : Nat.totient 3 = 2 := by decide +kernel

theorem pureTab5 : rotationWith 5 root5 = GBLinnikAngularExactRetainedCorePure.tab5 := eqRot5
theorem purePhi5 : Nat.totient 5 = 4 := by decide +kernel

theorem pureTab7 : rotationWith 7 root7 = GBLinnikAngularExactRetainedCorePure.tab7 := eqRot7
theorem purePhi7 : Nat.totient 7 = 6 := by decide +kernel

theorem pureTab11 : rotationWith 11 root11 = GBLinnikAngularExactRetainedCorePure.tab11 := eqRot11
theorem purePhi11 : Nat.totient 11 = 10 := by decide +kernel

theorem pureTab13 : rotationWith 13 root13 = GBLinnikAngularExactRetainedCorePure.tab13 := eqRot13
theorem purePhi13 : Nat.totient 13 = 12 := by decide +kernel

theorem pureTab15 : rotationWith 15 root15 = GBLinnikAngularExactRetainedCorePure.tab15 := eqRot15
theorem purePhi15 : Nat.totient 15 = 8 := by decide +kernel

theorem pureTab17 : rotationWith 17 root17 = GBLinnikAngularExactRetainedCorePure.tab17 := eqRot17
theorem purePhi17 : Nat.totient 17 = 16 := by decide +kernel

theorem pureTab19 : rotationWith 19 root19 = GBLinnikAngularExactRetainedCorePure.tab19 := eqRot19
theorem purePhi19 : Nat.totient 19 = 18 := by decide +kernel

theorem pureTab21 : rotationWith 21 root21 = GBLinnikAngularExactRetainedCorePure.tab21 := eqRot21
theorem purePhi21 : Nat.totient 21 = 12 := by decide +kernel

theorem pureTab23 : rotationWith 23 root23 = GBLinnikAngularExactRetainedCorePure.tab23 := eqRot23
theorem purePhi23 : Nat.totient 23 = 22 := by decide +kernel

theorem pureTab29 : rotationWith 29 root29 = GBLinnikAngularExactRetainedCorePure.tab29 := eqRot29
theorem purePhi29 : Nat.totient 29 = 28 := by decide +kernel

theorem pureTab31 : rotationWith 31 root31 = GBLinnikAngularExactRetainedCorePure.tab31 := eqRot31
theorem purePhi31 : Nat.totient 31 = 30 := by decide +kernel
end GBLinnikAngularExactRetained

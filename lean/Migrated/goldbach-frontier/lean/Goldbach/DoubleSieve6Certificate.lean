import Goldbach.DoubleSieve6Data225Tables

/-! The propositions discharged by the finite witness checks. -/

namespace Goldbach.DS6

/-- The exact compact225 obligation in the frozen interface. -/
abbrev Compact225Certificate : Prop := Certificate Finite.compact225

/-- The final970 obligation, with the exponent recorded for the supplied witness. -/
abbrev Final970Certificate (w : Witness) : Prop :=
  w.exponent = (9 / 70 : ℚ) ∧ Certificate w

/-- The one179 obligation, with the exponent recorded for the supplied witness. -/
abbrev One179Certificate (w : Witness) : Prop :=
  w.exponent = (23 / 179 : ℚ) ∧ Certificate w

end Goldbach.DS6

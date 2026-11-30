import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

theorem Conjectures.Cuts.Task05ce7b11f1a78ec70d9a130d : (∀ (x1 : Finset ℕ) (x2 : ℕ → Prop) [x3 : DecidablePred x2], (↑x1.card : ℝ) = (↑(Finset.filter x2 x1).card : ℝ) + (↑{x4 ∈ x1 | ¬x2 x4}.card : ℝ)) := by
  intro s p _
  exact_mod_cast (Finset.card_filter_add_card_filter_not p).symm

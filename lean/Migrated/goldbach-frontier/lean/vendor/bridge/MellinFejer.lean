import MellinFejerGram
import MellinSquareBinRow

namespace GoldbachBridge.MellinGrid

open Finset

/-- Every scanned sample is included. On the no-alias band, total multiplicity B
in each integer unit bin gives a weighted mean-square bound with an absolute constant. -/
theorem mellin_grid_fejer_mean_square {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (m : ι → ℕ) (b : ι → ℂ) (N B : ℕ) (hN : 0 < N)
    (hband : ∀ i ∈ S, ∀ k ∈ S, |f i-f k| ≤ N)
    (hbin : ∀ k : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=k), m i ≤ B) :
    ∑ j ∈ range N, ‖gridValue S f (fun i => (m i : ℂ)*b i) N j‖^2 ≤
      32768*(N : ℝ)*B*∑ i ∈ S, (m i : ℝ)*‖b i‖^2 := by
  exact (mellin_grid_fejer_weighted_schur S f m b N (128*B) hN hband
    (fun i _ => mellin_square_bin_row S f m B (f i) hbin)).trans_eq (by ring)

end GoldbachBridge.MellinGrid

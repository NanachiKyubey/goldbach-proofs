import Goldbach.DoubleSieveSignAuxMass

/-!
# Double sieve sign certificate (module S-core): interfaces for the certificate shards

Storage format, evaluator, enumeration: `Goldbach/DoubleSieveSignAuxCompute.lean` (no imports; the
data shards import only that file and the table words). A table is three words `T1 T2 : ℕ`,
`T3 : List ℕ` of 25-bit fields `2^24 + 40000 + τ b`; the table is `dsTableOf T1 T2 T3`.

What the certificate shards prove by `decide +kernel` (in chunks, joined with the lemmas below):

* `dsTabWF T1 T2 T3 = true` (all fields well formed; one cheap check per table);
* `dsChunk0 T1 T2 T3 true 40 300 = true` (majorant) and `dsChunk0 T1 T2 T3 false 40 300 = true`
  (minorant), split with `dsChunk0_join`, `dsChunk0_one`, `dsChunk1_join`, `dsChunk1_one`,
  `dsChunk_join` into chunks `dsChunk0 … lo hi`, `dsChunk1 … c1 lo hi`, `dsChunk … c1 c2 lo hi`;
* `dsRChunk T1 T2 T3 b1 lo hi = N` (overshoot ceilings, scale `10^30`), summed with
  `dsRChunk_join`, `dsRChunk0_one`, `dsRChunk0_join` into `dsRChunk0 T1 T2 T3 40 60 = N`.

Then `dsTableOK_of_storage`, `dsSignPlus_of_chunks`, `dsSignMinus_of_chunks` and
`dsRMass_le_of_chunks` give the frozen statements. The evaluator alone: `dsPolyFast_eq`.
-/

namespace Goldbach.DSSign

open Goldbach

/-- Every stored table satisfies `dsTableOK` (the fields are clamped). -/
theorem dsTableOK_of_storage (T1 T2 : ℕ) (T3 : List ℕ) : dsTableOK (dsTableOf T1 T2 T3) :=
  dsTableOK_dsTableOf T1 T2 T3

/-- Sign certificate of the majorant from the chunk checks. -/
theorem dsSignPlus_of_chunks {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true)
    (h : dsChunk0 T1 T2 T3 true 40 300 = true) : dsSignPlus (dsTableOf T1 T2 T3) := by
  intro v hv
  exact (dsTestN_sound hwf true v hv (dsChunk0_all T1 T2 T3 true h v hv)).1 rfl

/-- Sign certificate of the minorant from the chunk checks. -/
theorem dsSignMinus_of_chunks {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true)
    (h : dsChunk0 T1 T2 T3 false 40 300 = true) : dsSignMinus (dsTableOf T1 T2 T3) := by
  intro v hv hfive
  exact (dsTestN_sound hwf false v hv (dsChunk0_all T1 T2 T3 false h v hv)).2 rfl hfive

/-- Overshoot mass from the chunk sums of the per-list ceilings. -/
theorem dsRMass_le_of_chunks {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true) (N : ℕ)
    (hN : dsRChunk0 T1 T2 T3 40 60 = N) : dsRMass (dsTableOf T1 T2 T3) ≤ (N : ℝ) / 10 ^ 30 := by
  rw [← hN]; exact dsRMass_le hwf

end Goldbach.DSSign

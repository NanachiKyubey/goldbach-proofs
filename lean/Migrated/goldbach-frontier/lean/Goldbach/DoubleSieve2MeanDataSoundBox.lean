import Goldbach.DoubleSieve2MeanDataSoundQ

/-!
# Double sieve 2 mean certificate: Lemmas M1 and M2 of the evaluator (module D2-data)

The exact rationals of the kernel evaluator are the frozen bounds:
`uncut_val` (`uncutQ = ds2Uncut`, cells `≥ 1`), `cut_val` (`cutQ = ds2Cut` on the cut sub-boxes,
`1 ≤ m < k ≤ 4`), `sub_val` (`subQ = ds2Sub` on the sub-boxes of a box with cells `≥ 44`), each through
the values of the named pieces (one per `let` of the frozen definitions).
-/

namespace Goldbach.DS2Mean

open Goldbach Goldbach.DS2Sign

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ## Lemma M1 -/

theorem val_uncFp (G : List (List ℕ)) (i : ℕ) :
    val (uncFp G i) = |ds2Gv (gridF G) (i - 5632) - ds2Gv (gridF G) i| * 43008 / i +
      2 * ds2GridErr * 43008 / i := by
  unfold uncFp
  rw [val_qadd, val_qmul, val_qabs, val_qsub, val_qgv, val_qgv, val_mk, val_mk]
  simp only [Nat.sub_eq, Nat.mul_eq]
  unfold ds2GridErr
  push_cast
  ring

theorem val_uncSx (S : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 1 ≤ m) :
    val (uncSx S ms) = (ms.map ds2LogHi).prod * (ms.map fun m => ds2XHi m / (S * ds2LogHi m)).sum := by
  unfold uncSx
  rw [val_qmul, val_qprodMap, val_qsumMap]
  congr 1
  · congr 1
    exact List.map_congr_left (fun m hm => val_qlogHi (h m hm))
  · congr 1
    apply List.map_congr_left
    intro m hm
    rw [val_qdiv, val_qmul, val_qxHi (h m hm), val_qlogHi (h m hm), val_mk]
    simp

theorem val_uncRem (S : ℕ) (ms : List ℕ) :
    val (uncRem S ms) = ds2SupF2 * (ms.length : ℚ) / (24 * (S : ℚ) ^ 2 * (ms.prod : ℚ)) := by
  unfold uncRem val ds2SupF2
  simp only [Nat.mul_eq]
  rw [ds2LenN_eq, ds2ProdN_eq]
  push_cast
  ring

/-- **Lemma M1 of the evaluator.** -/
theorem uncut_val (G : List (List ℕ)) (S : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 1 ≤ m) :
    val (uncutQ G S ms).1 = (ds2Uncut (gridF G) S ms).1 ∧
      val (uncutQ G S ms).2 = (ds2Uncut (gridF G) S ms).2 := by
  have hlo : (ms.map fun x => val (qlogLo x)) = ms.map ds2LogLo :=
    List.map_congr_left (fun m _ => val_qlogLo m)
  have hhi : (ms.map fun x => val (qlogHi x)) = ms.map ds2LogHi :=
    List.map_congr_left (fun m hm => val_qlogHi (h m hm))
  unfold uncutQ ds2Uncut
  simp only [val_qsub, val_qadd, val_qmul, val_qprodMap, hlo, hhi, val_qgv, val_qerr, val_uncFp,
    val_uncSx S ms h, val_uncRem, nodeN_eq, and_self]

/-! ## Lemma M2 -/

/-- The frozen `ds2Cut` maps over `ms` coerced to `List ℚ` (a `flatMap` of singletons). -/
theorem flatMap_single_eq_map' {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp [*]

theorem val_cutVol (S k m : ℕ) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    val (cutVol S k m) = ds2VolC k m / (S : ℚ) ^ k := by
  unfold cutVol
  rw [val_qmul, (val_volC_momC hk hm hmk).1, val_mk]
  simp only [Nat.pow_eq]
  push_cast
  ring

theorem val_cutMom (S k m : ℕ) (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    val (cutMom S k m) = (ds2MomC k m / k - ds2VolC k m / 2) / (S : ℚ) ^ (k + 1) := by
  unfold cutMom
  rw [val_qmul, val_qsub, val_qmul, val_qmul, (val_volC_momC hk hm hmk).1,
    (val_volC_momC hk hm hmk).2, val_mk, val_mk, val_mk]
  simp only [Nat.pow_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutP (S : ℕ) (ms : List ℕ) :
    val (cutP S ms) = (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod := by
  rw [show (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) = ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a : ℚ) + 1)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutP
  rw [val_qprodMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutSc (S : ℕ) (ms : List ℕ) :
    val (cutSc S ms) = (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum := by
  rw [show (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) = ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a : ℚ) + 1)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSc
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  ring

theorem val_cutFps (G : List (List ℕ)) (i : ℕ) :
    val (cutFps G i) = (ds2Gv (gridF G) (i - 5632) - ds2Gv (gridF G) i) * 43008 / i := by
  unfold cutFps
  rw [val_qmul, val_qsub, val_qgv, val_qgv, val_mk]
  simp only [Nat.sub_eq]
  push_cast
  ring

theorem val_cutEfp (i : ℕ) : val (cutEfp i) = 2 * ds2GridErr * 43008 / i := by
  unfold cutEfp val ds2GridErr
  simp only [Nat.mul_eq]
  push_cast
  ring

theorem val_cutPmax (S : ℕ) (ms : List ℕ) :
    val (cutPmax S ms) = (ms.map fun a => (S : ℚ) / a).prod := by
  rw [show (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a : ℚ)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutPmax
  rw [val_qprodMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp

theorem val_cutSa (S : ℕ) (ms : List ℕ) :
    val (cutSa S ms) = (ms.map fun a => (S : ℚ) / a).sum := by
  rw [show (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a : ℚ)) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSa
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp

theorem val_cutSa2 (S : ℕ) (ms : List ℕ) :
    val (cutSa2 S ms) = (ms.map fun a => ((S : ℚ) / a) ^ 2).sum := by
  rw [show (ms.map fun a => ((S : ℚ) / a) ^ 2) = ms.map (fun a : ℕ => ((S : ℚ) / (a : ℚ)) ^ 2) by
      simp [flatMap_single_eq_map', Function.comp_def]]
  unfold cutSa2
  rw [val_qsumMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [val_mk]
  simp only [Nat.mul_eq]
  push_cast
  ring

/-- **Lemma M2 of the evaluator** (cut sub-boxes, `1 ≤ m < k ≤ 4`). -/
theorem cut_val (G : List (List ℕ)) (S : ℕ) (ms : List ℕ) (m : ℕ) (hk : ms.length ≤ 4) (hm : 1 ≤ m)
    (hmk : m < ms.length) :
    val (cutQ G S ms m).1 = (ds2Cut (gridF G) S ms m).1 ∧
      val (cutQ G S ms m).2 = (ds2Cut (gridF G) S ms m).2 := by
  unfold cutQ cutMain cutErr cutRem ds2Cut
  simp only [val_qsub, val_qadd, val_qmul, val_qabs, val_cutVol S ms.length m hk hm hmk,
    val_cutMom S ms.length m hk hm hmk, val_cutP, val_cutSc, val_cutFps, val_cutEfp, val_cutPmax, val_cutSa,
    val_cutSa2, val_qgv, val_qerr, val_mk, ds2LenN_eq, nodeN_eq, ds2SupF2, ds2SupF1, ds2SupF,
    Nat.mul_eq]
  push_cast
  constructor <;> ring

end Goldbach.DS2Mean

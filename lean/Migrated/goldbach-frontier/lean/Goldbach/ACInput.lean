import Goldbach.Defs4
import Goldbach.ACInputAux1

/-!
# Goldbach.ACInput: the additive-combinatorial input from published theorems

`Goldbach.DenseProgressionFromEnergy` (`Defs2`) is derived here from the Balog–Szemerédi–Gowers
theorem and a quasi-polynomial Bogolyubov–Ruzsa theorem, both stated for finite sets of
integers.  The third ingredient, the Plünnecke–Ruzsa inequality, is taken from Mathlib
(`Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub`).

## Statements

* `BSGEnergy` (the same statement as `BSGStatement` of `Defs4`, see
  `bsgEnergy_iff_bsgStatement`): Balog–Szemerédi–Gowers in energy form.
* `SandersBogolyubovRuzsa`: Sanders's Bogolyubov–Ruzsa theorem
  (T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Analysis & PDE 5 (2012), Theorem 1.1): a proper
  symmetric generalized arithmetic progression of small rank and large cardinality in `2B - 2B`.
* `SandersProperProgression`: the same without symmetry (any base point, any side lengths).
* `LongProgressionStatement` (`Defs4`): a long homogeneous arithmetic progression
  `{j d : |j| ≤ L}` in `2B - 2B`.
* `LongTranslateStatement`: a long arithmetic progression `{a + d j : j < H}` in `2B - 2B`.

## Results

```
SandersBogolyubovRuzsa ──→ LongProgressionStatement ──→ LongTranslateStatement
          │                                                      ↑
          └──────────────→ SandersProperProgression ─────────────┘
```

* `longProgressionStatement_of_sanders`, `longTranslateStatement_of_long`,
  `sandersProperProgression_of`, `longTranslateStatement_of_properProgression`: the arrows
  (longest side of the progression; all with the same constant `C`).
* `denseProgressionFromEnergy_of_translate :
    BSGStatement → LongTranslateStatement → DenseProgressionFromEnergy`: the deduction proper
  (covering argument, Plünnecke–Ruzsa, constants).
* `denseProgressionFromEnergy_of_long :
    BSGStatement → LongProgressionStatement → DenseProgressionFromEnergy`.
* `denseProgressionFromEnergy_of :
    BSGEnergy → SandersBogolyubovRuzsa → DenseProgressionFromEnergy`.
* `denseProgressionFromEnergy_of_properProgression :
    BSGEnergy → SandersProperProgression → DenseProgressionFromEnergy`.

## The deduction

Let `|A|³ ≤ K · E(A)`, `K ≥ 2`.

1. Balog–Szemerédi–Gowers: `B ⊆ A` with `|A| ≤ K^{c₁} |B|` and `|B - B| ≤ D |B|`, `D = K^{c₁}`.
2. Bogolyubov–Ruzsa: a proper progression `P ⊆ 2B - 2B` of rank `r ≤ E` and cardinality
   `≥ |B| e^{-E}`, `E = C (1 + log D)^C`.
3. Longest side: a side `P₀ = {a + d j : j < H}` of `P` with `H` maximal has `H^r ≥ |P|`, hence
   `log |B| ≤ E + r log H ≤ E (1 + log H)`; properness gives `d ≠ 0` when `H ≥ 2`.  (This is
   `LongTranslateStatement`; for a symmetric `P` the side through `0` is homogeneous, which is
   `LongProgressionStatement`.)
4. Covering: `b - p ∈ 3B - 2B` for `b ∈ B`, `p ∈ P₀`, and `|3B - 2B| ≤ D⁵ |B|` by
   Plünnecke–Ruzsa, so by double counting some translate `z + P₀` contains at least `H / D⁵`
   elements of `B ⊆ A`.
5. Constants: `log |A| ≤ c₁ log K + E (1 + log H) ≤ c (1 + log K)^c (1 + log H)` and
   `D⁵ ≤ K^c` for `c = 5 c₁ + C + C c₁^C`.

Steps 4 and 5 are `Goldbach.ACInput.core` in `ACInputAux1`.

## Remarks on the inputs

* `BSGEnergy`.  The published forms are `|B| ≥ |A| / (C₀ K^{C₀})`, `|B - B| ≤ C₀ K^{C₀} |B|` for
  every `K ≥ 1`; for `K ≥ 2` the factor `C₀` is at most `K^{log₂ C₀}`, which gives the form
  here.  For small sets nothing is lost: `B` a single point works whenever `K ≥ |A|`.
* `SandersBogolyubovRuzsa`.  Theorem 1.1 of Sanders's paper is applied with `A = B`, `S = -B`:
  then `A + S = B - B`, `(A - A) + (S - S) = 2B - 2B`, the hypothesis reads `|B - B| ≤ K |B|`,
  and the progression has size at least `e^{-h(K)} |B - B| ≥ e^{-h(K)} |B|`.  A finite subgroup
  of `ℤ` is trivial, so a coset progression in `ℤ` is a generalized arithmetic progression.  The
  hypothesis is monotone in `D`, so the bounds `d(K), h(K) = O(log^{O(1)} 2K)` may be replaced
  by `C (1 + log D)^C` for every `D ≥ 1` (use the theorem with `K = max D 2`).  The statement
  here takes "symmetric" in the centred sense `{∑ ℓ_i v_i : |ℓ_i| ≤ L_i}` (odd side lengths
  `2 L_i + 1`), which is what the geometry-of-numbers construction inside Bohr sets produces.
  If "symmetric" is read only as `P = -P`, a symmetric proper progression can have a side of
  even length (for example `{-1, 1}`) and then contains no centred box; under that reading the
  centred statement is not a formal consequence of the theorem as stated.
* `SandersProperProgression` and `LongTranslateStatement` follow from the published statement
  under either reading, and `LongTranslateStatement` is all that the deduction uses.

Mathlib only (plus `Goldbach.Defs4`, which imports `Goldbach.Defs2`).
-/

namespace Goldbach

open Finset
open scoped Pointwise

/-! ## The statements -/

/-- Balog–Szemerédi–Gowers, energy form, for finite sets of integers: if `E(A) ≥ |A|³ / K`
with `K ≥ 2`, then some nonempty `B ⊆ A` has `|B| ≥ |A| / K^c` and `|B - B| ≤ K^c |B|`.

`Finset.addEnergy A A` is the number of quadruples `(a₁, a₂, b₁, b₂) ∈ A⁴` with
`a₁ + b₁ = a₂ + b₂`.  This is the same statement as `BSGStatement` in `Defs4`. -/
def BSGEnergy : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ B : Finset ℤ, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) ≤ K ^ c * (B.card : ℝ) ∧ (((B - B).card : ℝ)) ≤ K ^ c * (B.card : ℝ)

/-- Sanders's Bogolyubov–Ruzsa theorem for finite sets of integers (Theorem 1.1 of the paper
with `S = -B`, with the bounds `d(K) = O(log⁶ 2K)`, `h(K) = O(log⁶ 2K · log log 2K)` weakened to
`C (1 + log D)^C`): `2B − 2B` contains a proper symmetric generalized arithmetic progression of
rank `r ≤ C (1 + log D)^C` and cardinality at least `|B| · exp(−C (1 + log D)^C)`.

The progression is `{∑ ℓ_i v_i : |ℓ_i| ≤ L_i}`; properness is the injectivity of
`ℓ ↦ ∑ ℓ_i v_i` on the box, so that the cardinality is `∏ (2 L_i + 1)`. -/
def SandersBogolyubovRuzsa : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    (((B - B).card : ℝ)) ≤ D * (B.card : ℝ) →
    ∃ (r : ℕ) (v : Fin r → ℤ) (L : Fin r → ℕ),
      (r : ℝ) ≤ C * (1 + Real.log D) ^ C ∧
      Set.InjOn (fun ℓ : Fin r → ℤ => ∑ i, ℓ i * v i) {ℓ | ∀ i, |ℓ i| ≤ (L i : ℤ)} ∧
      (∀ ℓ : Fin r → ℤ, (∀ i, |ℓ i| ≤ (L i : ℤ)) → (∑ i, ℓ i * v i) ∈ (B + B) - (B + B)) ∧
      (B.card : ℝ) * Real.exp (-(C * (1 + Real.log D) ^ C)) ≤ ∏ i, (((2 * L i + 1 : ℕ)) : ℝ)

/-- A weaker form of `SandersBogolyubovRuzsa`: `2B − 2B` contains a proper generalized
arithmetic progression `{a + ∑ ℓ_i v_i : 0 ≤ ℓ_i < N_i}` (any base point, any side lengths, not
necessarily symmetric) of rank `r ≤ C (1 + log D)^C` and cardinality
`∏ N_i ≥ |B| · exp(−C (1 + log D)^C)`. -/
def SandersProperProgression : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    (((B - B).card : ℝ)) ≤ D * (B.card : ℝ) →
    ∃ (r : ℕ) (a : ℤ) (v : Fin r → ℤ) (N : Fin r → ℕ),
      (r : ℝ) ≤ C * (1 + Real.log D) ^ C ∧
      Set.InjOn (fun ℓ : Fin r → ℕ => a + ∑ i, (ℓ i : ℤ) * v i) {ℓ | ∀ i, ℓ i < N i} ∧
      (∀ ℓ : Fin r → ℕ, (∀ i, ℓ i < N i) →
        (a + ∑ i, (ℓ i : ℤ) * v i) ∈ (B + B) - (B + B)) ∧
      (B.card : ℝ) * Real.exp (-(C * (1 + Real.log D) ^ C)) ≤ ∏ i, ((N i : ℕ) : ℝ)

/-- A weaker form of `LongProgressionStatement` (`Defs4`), and the form that the deduction
uses: if `|B − B| ≤ D |B|` then `2B − 2B` contains an arithmetic progression
`{a + d j : j < H}` of `H ≥ 1` terms and step `d ≠ 0` (any base point) with
`log |B| ≤ C (1 + log D)^C (1 + log H)`. -/
def LongTranslateStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    (((B - B).card : ℝ)) ≤ D * (B.card : ℝ) →
    ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
      (∀ j : ℕ, j < H → a + d * (j : ℤ) ∈ (B + B) - (B + B)) ∧
      Real.log (B.card : ℝ) ≤ C * (1 + Real.log D) ^ C * (1 + Real.log (H : ℝ))

/-- `BSGEnergy` and `BSGStatement` (`Defs4`) are the same statement. -/
theorem bsgEnergy_iff_bsgStatement : BSGEnergy ↔ BSGStatement := Iff.rfl

/-! ## From generalized arithmetic progressions to long arithmetic progressions -/

/-- Sanders's theorem implies `LongProgressionStatement`, with the same constant: take the
longest side `{j v_i : |j| ≤ L_i}` of the proper symmetric progression.  It has
`(2 L_i + 1)^r ≥ ∏ (2 L_i + 1) ≥ |B| e^{-E}` and `r ≤ E`, `E = C (1 + log D)^C`, hence
`log |B| ≤ E (1 + log (2 L_i + 1))`; and `v_i ≠ 0` by properness unless `L_i = 0`. -/
theorem longProgressionStatement_of_sanders (hS : SandersBogolyubovRuzsa) :
    LongProgressionStatement := by
  obtain ⟨C, hC, hS⟩ := hS
  unfold LongProgressionStatement
  refine ⟨C, hC, ?_⟩
  intro B D hB hD hBB
  obtain ⟨r, v, L, hr, hinj, hmem, hsize⟩ := hS B D hB hD hBB
  obtain ⟨d, L₀, hLd, hside, hprod⟩ := ACInput.exists_long_centered_side hinj hmem
  refine ⟨d, L₀, hLd, hside, ?_⟩
  have hprodR : ∏ i, (((2 * L i + 1 : ℕ)) : ℝ) ≤ ((2 * L₀ + 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hprod
  have h1 := ACInput.log_le_of_size (H := 2 * L₀ + 1) hB.card_pos (by omega) hr
    (hsize.trans hprodR)
  have hcast : ((2 * L₀ + 1 : ℕ) : ℝ) = 2 * (L₀ : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1
  exact h1

/-- The symmetric form of Sanders's theorem implies the general form: the symmetric progression
`{∑ ℓ_i v_i : |ℓ_i| ≤ L_i}` is `{a + ∑ ℓ_i v_i : 0 ≤ ℓ_i < 2 L_i + 1}` with
`a = -∑ L_i v_i`. -/
theorem sandersProperProgression_of (hS : SandersBogolyubovRuzsa) :
    SandersProperProgression := by
  obtain ⟨C, hC, hS⟩ := hS
  unfold SandersProperProgression
  refine ⟨C, hC, ?_⟩
  intro B D hB hD hBB
  obtain ⟨r, v, L, hr, hinj, hmem, hsize⟩ := hS B D hB hD hBB
  have key : ∀ ℓ : Fin r → ℕ, (-∑ i, (L i : ℤ) * v i) + ∑ i, (ℓ i : ℤ) * v i =
      ∑ i, ((ℓ i : ℤ) - (L i : ℤ)) * v i := by
    intro ℓ
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hbox : ∀ ℓ : Fin r → ℕ, (∀ i, ℓ i < 2 * L i + 1) →
      ∀ i, |(ℓ i : ℤ) - (L i : ℤ)| ≤ (L i : ℤ) := by
    intro ℓ hℓ i
    have h := hℓ i
    rw [abs_le]
    constructor <;> omega
  refine ⟨r, -∑ i, (L i : ℤ) * v i, v, fun i => 2 * L i + 1, hr, ?_, ?_, hsize⟩
  · intro ℓ hℓ ℓ' hℓ' h
    have h' : (∑ i, ((ℓ i : ℤ) - (L i : ℤ)) * v i) = ∑ i, ((ℓ' i : ℤ) - (L i : ℤ)) * v i := by
      rw [← key ℓ, ← key ℓ']
      exact h
    have h'' := @hinj (fun i => (ℓ i : ℤ) - (L i : ℤ)) (hbox ℓ hℓ)
      (fun i => (ℓ' i : ℤ) - (L i : ℤ)) (hbox ℓ' hℓ') h'
    funext i
    have hi : (ℓ i : ℤ) - (L i : ℤ) = (ℓ' i : ℤ) - (L i : ℤ) := congrFun h'' i
    omega
  · intro ℓ hℓ
    rw [key ℓ]
    exact hmem (fun i => (ℓ i : ℤ) - (L i : ℤ)) (hbox ℓ hℓ)

/-- `LongProgressionStatement` implies `LongTranslateStatement`, with the same constant: the
homogeneous progression `{j d : |j| ≤ L}` is `{-L d + d j : j < 2 L + 1}` (and it is `{0}`
when `d = 0`, in which case `L = 0`). -/
theorem longTranslateStatement_of_long (hLP : LongProgressionStatement) :
    LongTranslateStatement := by
  obtain ⟨C, hC, hLP⟩ := hLP
  unfold LongTranslateStatement
  refine ⟨C, hC, ?_⟩
  intro B D hB hD hBB
  obtain ⟨d, L, hLd, hmem, hlog⟩ := hLP B D hB hD hBB
  obtain ⟨a₀, d', hd', hside⟩ := ACInput.exists_translate_of_homogeneous hLd hmem
  refine ⟨a₀, d', 2 * L + 1, hd', by omega, hside, ?_⟩
  have hcast : ((2 * L + 1 : ℕ) : ℝ) = 2 * (L : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact hlog

/-- The general form of Sanders's theorem implies `LongTranslateStatement`, with the same
constant: take a longest side `{a + d j : j < H}` of the proper progression. -/
theorem longTranslateStatement_of_properProgression (hS : SandersProperProgression) :
    LongTranslateStatement := by
  obtain ⟨C, hC, hS⟩ := hS
  unfold LongTranslateStatement
  refine ⟨C, hC, ?_⟩
  intro B D hB hD hBB
  obtain ⟨r, a, v, N, hr, hinj, hmem, hsize⟩ := hS B D hB hD hBB
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hNpos := ACInput.sides_pos (mul_pos hBpos (Real.exp_pos _)) hsize
  obtain ⟨d, H, hd, hH, hside, hprod⟩ := ACInput.exists_long_side hinj hmem hNpos
  refine ⟨a, d, H, hd, hH, hside, ?_⟩
  have hprodR : ∏ i, ((N i : ℕ) : ℝ) ≤ (H : ℝ) ^ r := by exact_mod_cast hprod
  exact ACInput.log_le_of_size hB.card_pos hH hr (hsize.trans hprodR)

/-! ## The deduction -/

/-- `DenseProgressionFromEnergy` from the Balog–Szemerédi–Gowers theorem and a long arithmetic
progression in `2B − 2B`.  The Plünnecke–Ruzsa inequality is Mathlib's.  If `c₁` and `C` are the
constants of the two hypotheses, the constant obtained is `c = 5 c₁ + C + C c₁^C`. -/
theorem denseProgressionFromEnergy_of_translate (hBSG : BSGStatement)
    (hLT : LongTranslateStatement) : DenseProgressionFromEnergy := by
  obtain ⟨c₁, hc₁, hBSG⟩ := hBSG
  obtain ⟨C, hC, hLT⟩ := hLT
  unfold DenseProgressionFromEnergy
  refine ⟨ACInput.acConst c₁ C, (ACInput.acConst_ge hc₁ hC).1, ?_⟩
  intro A K hA hK hE
  obtain ⟨B, hBA, hBne, hAB, hBB⟩ := hBSG A K hA hK hE
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hD1 : (1 : ℝ) ≤ K ^ c₁ := Real.one_le_rpow hK1 (by linarith)
  obtain ⟨a₀, d, H, hd, hH, hside, hlogB⟩ := hLT B (K ^ c₁) hBne hD1 hBB
  obtain ⟨hlog, z, hdens⟩ :=
    ACInput.core hc₁ hC hK1 hA hBA hBne hAB hBB hH hside hlogB
  refine ⟨z, d, H, hd, hH, hlog, ?_⟩
  convert hdens

/-- `DenseProgressionFromEnergy` from the two statements of `Defs4`: the
Balog–Szemerédi–Gowers theorem and a long homogeneous arithmetic progression in `2B − 2B`. -/
theorem denseProgressionFromEnergy_of_long (hBSG : BSGStatement)
    (hLP : LongProgressionStatement) : DenseProgressionFromEnergy :=
  denseProgressionFromEnergy_of_translate hBSG (longTranslateStatement_of_long hLP)

/-- `DenseProgressionFromEnergy` from the Balog–Szemerédi–Gowers theorem and Sanders's
Bogolyubov–Ruzsa theorem.  The Plünnecke–Ruzsa inequality is Mathlib's. -/
theorem denseProgressionFromEnergy_of (hBSG : BSGEnergy) (hS : SandersBogolyubovRuzsa) :
    DenseProgressionFromEnergy :=
  denseProgressionFromEnergy_of_long (bsgEnergy_iff_bsgStatement.1 hBSG)
    (longProgressionStatement_of_sanders hS)

/-- `DenseProgressionFromEnergy` from the Balog–Szemerédi–Gowers theorem and the existence of a
large proper generalized arithmetic progression of small rank in `2B − 2B`, not necessarily
symmetric (the weak form of Sanders's theorem). -/
theorem denseProgressionFromEnergy_of_properProgression (hBSG : BSGEnergy)
    (hS : SandersProperProgression) : DenseProgressionFromEnergy :=
  denseProgressionFromEnergy_of_translate (bsgEnergy_iff_bsgStatement.1 hBSG)
    (longTranslateStatement_of_properProgression hS)

end Goldbach

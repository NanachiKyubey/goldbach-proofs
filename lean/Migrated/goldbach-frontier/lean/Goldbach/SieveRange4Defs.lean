import Goldbach.SieveRange3Defs

/-!
# Stage 4 of Theorem B: the exceptional exponent 1/7

Frozen statements, the physical weight and the literal integer table for
`θ₄ = 1/7`, `H = 1001`, `L₀ = 143`, `U = 572` (level `h = 4/7 = (1+θ₄)/2`), `Q = 10^4`.
Shared definitions and interface statements for the 1/7 divisor-weight minorant.

What differs from `Goldbach.SieveRange3Defs`:

* **Exact eligibility.** A squarefree divisor `d` of `n` carries its table value iff
  `d ^ 1001 ≤ n ^ 572`, i.e. `d ≤ n^{4/7}` (`sr4Coeff`). The table is indexed by sorted cell
  tuples with `Σ b ≤ 571` (`sr4Eligible`).
* **Three statuses** in the sign certificate (`sr4MarkValue`): sure (value `A`), absent (`0`),
  straddle (`max A 0`), decided from the cells and the multiplicities of the whole label list.
* **Clipped mean.** The limit integrates `sr4Clip = 1_{s ≥ 3/7} · sr4F` (`sr4Limit`). Boxes with
  `Σ(b+1) ≤ 572` and the cubes of the triples with `Σ b = 570` use the stage-3 midpoint rule;
  the 3,623 clipped boxes carry a corner-simplex enclosure (`sr4SimplexTerm`).
* Constants `960 → 1001`, `138 → 143`, `549 → 572`, tile bias `40000 → 80000`, density mesh
  `15360 → 16016`, `2208 → 2288`. At most six prime factors and six Buchstab layers, as before.

Reused verbatim from stage 3: `SR3TileTree`, `sr3Ones`, `sr3Key`, `sr3Sort`, `sr3Sym`, `sr3Root`,
`sr3Omega` and the delay identities `sr3_delay` (they do not involve the exponent).
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/- The tiles are the definition of the stage-4 table (embedded from `Assets/sr4-tiles.hex`,
SHA-256 `9239e634d12d6ca25afcc44592718db41ab543d75f3fa057defe2d770a7e0d47`). -/
elab "sr4TableLiterals%" : term => do
  let src := include_str "Assets/sr4-tiles.hex"
  let mut rows : Array (ℕ × ℕ) := #[]
  for line in src.splitOn "\n" do
    if !line.isEmpty then
      let [a, b] := line.splitOn " " | throwError "invalid tile row"
      let some k := a.toNat? | throwError "invalid tile key"
      let some v := Lean.Syntax.decodeNatLitVal? ("0x" ++ b) | throwError "invalid tile word"
      if let some (prev, _) := rows.back? then
        if k ≤ prev then throwError "tile keys must increase"
      let d := k / 64^3
      if d < 1 || 3 < d then throwError "invalid tile arity"
      if v = 0 || v ≥ 1 <<< (24 * 8^d) then throwError "invalid tile width"
      rows := rows.push (k, v)
  if rows.size ≠ 633 then throwError "incomplete tile table"
  let rec tree (lo hi : ℕ) : ℕ → SR3TileTree
    | 0 => .empty
    | fuel + 1 =>
      if lo ≥ hi then .empty else
      let mid := (lo + hi) / 2
      let (k,v) := rows[mid]!
      .branch (tree lo mid fuel) k v (tree (mid+1) hi fuel)
  return Lean.toExpr (tree 0 rows.size (rows.size + 1))

/-- 633 tiles (54 singles, 342 pairs, 237 triples); 24-bit digits biased by 80000. -/
def sr4Table : SR3TileTree := sr4TableLiterals%

/-- Coarse tile of sorted coarse indices `c = (b - 143)/8`; missing tiles are constant. -/
def sr4Tile (c : List ℕ) : ℕ :=
  let w := if c.all (· ≤ 53) then sr4Table.get (sr3Key c) else 0
  if w = 0 then 80000 * sr3Ones c.length else w

def sr4Lane (b : List ℕ) : ℕ :=
  b.foldr (fun i j => (i - 143) % 8 + 8 * j) 0

/-- Index set of the table: sorted boxes that meet `{Σ u < 4/7}`. -/
def sr4Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 3) && b.all (143 ≤ ·) && b.sum ≤ 571

/-- Numerator over 10000 of a cell list (sorted first). Range `[-75102, 12168]`. -/
def sr4Num (cells : List ℕ) : ℤ :=
  let b := sr3Sort cells
  if sr4Eligible b then
    let tile := sr4Tile (b.map fun i => (i - 143) / 8)
    ((tile >>> (24 * sr4Lane b)) % 2^24 : ℕ) - (80000 : ℤ)
  else 0

/-- The status of a sublist `S` of distinct labels inside the full label list `v`
(entries: cell, multiplicity). With `B_S` the cell sum of `S`, `j = |S|`, `s` the weighted
cell sum and `n_f` the number of prime factors of `v`, one has
`1001 Σ_S u ∈ [max(B_S, 1001-s+B_S-(n_f-j)), min(B_S+j, 1001-s+B_S)]`.
Sure: upper end `≤ 572`. Absent: lower end `≥ 572` (equality is impossible). -/
def sr4MarkValue (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (1001 - s + bs)
  let lo := max bs (1001 - s + bs - (nf - j))
  let a := sr4Num (S.map Prod.fst)
  if hi ≤ 572 then a else if 572 ≤ lo then 0 else max a 0

/-- Sum over sublists of label positions, as in `sr3Polynomial`. -/
def sr4Polynomial (v : List (ℕ × ℕ)) : ℤ := 10000 + (v.sublists.map (sr4MarkValue v)).sum

noncomputable section

def sr4Theta : ℝ := 1 / 7
def sr4Level : ℝ := 572 / 1001

structure SRParams4 where
  a : ℝ
  gap : sr4Theta < a
  a_le_third : a ≤ 1 / 3

/-- Larger roughness cutoff for invoking the proved stage-2 prefix and rectangle
interfaces, with exactly the same stopping scale as the physical parameters. -/
def SRParams4.layoutProxy (p : SRParams4) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - sr4Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - sr4Theta) (1 / 15 : ℝ)]

def SRParams4.primeSide (p : SRParams4) : SRParams := p.layoutProxy.primeSide

abbrev SR4Weight := ℕ → ℕ → ℝ

def sr4Cell (n q : ℕ) : ℕ := ⌊1001 * Real.log q / Real.log n⌋₊

/-- Coefficient of a rough divisor, before multiplying by `log x`. A squarefree divisor
counts iff `d^1001 ≤ n^572` (exact eligibility); the deductions are those of stage 3. -/
def sr4Coeff (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X sr4Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 1001 ≤ n ^ 572 then
          (sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ) / 10000 else 0) -
       (if d.Prime ∧ sr3Root X d then 1024 else 0) -
       (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr4Cell n d.sqrt + 1) ≤ 572 then 1024 else 0)

def sr4W (X n : ℕ) : ℝ :=
  if n ∈ srI X then Real.log (x X) * srPhi (sr2Z X sr4Theta) n *
    ∑ d ∈ n.divisors, sr4Coeff X n d else 0

def sr4WC (W : SR4Weight) (X n : ℕ) : ℂ := W X n
def sr4Mass (W : SR4Weight) (X : ℕ) : ℝ := ∑ n ∈ srI X, W X n
def sr4What (W : SR4Weight) (X : ℕ) : ℝ → ℂ := expSum (sr4WC W X) (Y X)
def sr4Targets (X : ℕ) (p : SRParams4) (A : Finset ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ p.a⌉₊
def sr4Mixed (W : SR4Weight) (X : ℕ) (p : SRParams4) (k : ℕ) : ℝ :=
  ‖srF₀ X p.primeSide (α_k X k)‖ * ‖sr4What W X (α_k X k)‖

/-! ## S · Sign certificate -/

/-- Coefficient bound, neutral padding and symmetry inside a coarse bin. -/
def sr4_table_bounds : Prop :=
  (∀ b : List ℕ, |sr4Num b| ≤ 80000) ∧
  ∀ (c e : List ℕ), c.Pairwise (· ≤ ·) → 1 ≤ c.length → c.length ≤ 3 →
    c.length = e.length → (∀ v ∈ e, v < 8) →
    let b := List.zipWith (fun a v => 143 + 8*a + v) c e
    let lane := e.foldr (fun v j => v + 8*j) 0
    ((((sr4Tile c >>> (24*lane)) % 2^24 : ℕ) : ℤ) - 80000) = sr4Num b

/-- One entry for each distinct prime, carrying its cell and its multiplicity.
Repeated primes have `2(b+1) > 572`, otherwise the square deduction fires. -/
def sr4_sign_certificate : Prop :=
  ∀ v : List (ℕ × ℕ), let b := v.map Prod.fst
    let j := (v.map Prod.snd).sum
    let s := (v.map fun e => e.1 * e.2).sum
    b.Pairwise (· ≤ ·) → 2 ≤ v.length → j ≤ 6 →
    (∀ e ∈ v, 143 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → 572 < 2*(e.1+1))) →
    s < 1001 → 1001 < s + j → sr4Polynomial v ≤ -2

/-! ## R · Physical rough counts at `t = 1/7`

At `t = 1/7` a rough integer can have seven prime factors only if it is at least `x X`;
the counts are therefore stated for `c < 1` (the uses have `c ≤ 1/2`). The density is the
stage-3 six-layer `sr3Omega`; its delay identities are `sr3_delay` (proved in stage 3). -/

def sr4F (s : ℝ) : ℝ := sr3Omega (s / sr4Theta) / sr4Theta

def sr4_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c < 1 → sr4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 6,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X sr4Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/sr4Theta) / sr4Theta| ≤ C / L X

def sr4_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c < 1 → sr4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X sr4Theta y b c / ((c-b)*y) - sr4F s| ≤ C / L X

/-! ## C · Mean certificate -/

/-- Sorted cell tuples of length `k`, entries `≥ lo`, with cell sum `≤ budget`. -/
def sr4Boxes : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [([] : List ℕ)]
  | k+1, lo, budget =>
    (List.range' lo (budget/(k+1) + 1 - lo)).flatMap fun b =>
      (sr4Boxes k b (budget-b)).map (b :: ·)

/-- The 106,569 table boxes (429 singles, 20,592 pairs, 85,548 triples). -/
def sr4MarkBoxes : List (List ℕ) := [1,2,3].flatMap fun k => sr4Boxes k 143 571

def sr4IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/1001..((b:ℝ)+1)/1001, sr4IntBox g bs (s-u) / u

/-- The leaf of the limit: exact eligibility `Σ u ≤ 4/7` is `s = 1 - Σ u ≥ 3/7`. -/
def sr4Clip (s : ℝ) : ℝ := if 3 / 7 ≤ s then sr4F s else 0

def sr4BoxCoeff (b : List ℕ) : ℝ := (sr4Num b : ℝ) / (10000 * (sr3Sym b : ℝ))

def sr4Limit : ℝ := sr4F 1 + (sr4MarkBoxes.map fun b => sr4BoxCoeff b * sr4IntBox sr4Clip b 1).sum

/-- Boxes on which the stage-3 midpoint rule is applied to the whole cube: the full boxes
`Σ(b+1) ≤ 572` (104,674 − 1,728) and the cubes of the 1,728 triples with `Σ b = 570`. -/
def sr4CubeBox (b : List ℕ) : Bool :=
  b.sum + b.length ≤ 572 || (b.length == 3 && b.sum == 570)

/-- Boxes cut by `Σ u = 4/7`: 1,895 low corners (`Σ b = 571`) and 1,728 high corners. -/
def sr4SimplexBox (b : List ℕ) : Bool := 572 < b.sum + b.length

/-- The corner-simplex part of a clipped box: for `Σ b = 571` the clipped integral itself
(low simplex `Σ v ≤ 1`), otherwise the removed high simplex `Σ v > 2` of the cube. -/
def sr4ClipPart (b : List ℕ) : ℝ :=
  if b.sum = 571 then sr4IntBox sr4Clip b 1 else sr4IntBox sr4F b 1 - sr4IntBox sr4Clip b 1

def sr4GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 2288 4576, f i = 10^12) ∧
  ∀ i ∈ Icc 4577 16016, let j := i-2288
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

def sr4MidTerm (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let i := (2002 - 2*b.sum - b.length)*8
  let den := 10000*i*sr3Sym b*(b.map fun v => 2*v+1).prod
  (sr4Num b * (2:ℤ)^b.length * 16016 * (f i : ℤ)) / (den : ℤ)

def sr4ErrorTerm (b : List ℕ) : ℕ :=
  let den := 10000 * sr3Sym b * b.prod
  (10^8 * b.length * (sr4Num b).natAbs + den - 1) / den

/-- `⌊10^12 ×` a lower bound for `sr4BoxCoeff b · (±1) · sr4ClipPart b⌋`, sign `+` for
`Σ b = 571`. On the simplex, `sr4F` lies within `4/10^6 + 9/1001` of the grid value at the
mesh node `ic` (centre of its `s`-range), and the cell product lies in `[plo, phi]`:
low corner `∏ b ≤ ∏(b+v) ≤ ∏ b·(1+1/(k m))^k`, high corner
`∏(b+1)·m/(m+1) ≤ ∏(b+1-w) ≤ ∏(b+1)`, `m = min b`. The simplex volume is `1/k!`. -/
def sr4SimplexTerm (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let k := b.length
  let m := b.foldr min 1001
  let low := b.sum = 571
  let ic := if low then 16 * (1001 - b.sum) - 8 else 16 * (1001 - b.sum - 2) - 8
  let c : ℤ := if low then sr4Num b else -sr4Num b
  let base : ℤ := 16016 * 1001 * (f ic : ℤ)
  let dev : ℤ := 9004004 * 10^6 * (ic : ℤ)
  let pb := b.prod
  let pb1 := (b.map (· + 1)).prod
  -- (numerator of the f-bound, product numerator, product denominator)
  let (nf, pn, pd) : ℤ × ℕ × ℕ :=
    if 0 ≤ c then
      (base - dev, if low then pb * (k*m+1)^k else pb1, if low then (k*m)^k else 1)
    else
      (base + dev, if low then pb else pb1 * m, if low then 1 else m + 1)
  (c * nf * (pd : ℤ)) / ((10000 * sr3Sym b * k.factorial * 1001 * ic * pn : ℕ) : ℤ)

/-- The three certified integers for the stage-4 midpoint certificate. -/
def sr4_midpoint_certificate : Prop :=
  ∃ f : ℕ → ℕ, sr4GridOK f ∧
    -3481486783 ≤ (f 16016 : ℤ) +
      ((sr4MarkBoxes.filter sr4CubeBox).map (sr4MidTerm f)).sum ∧
    ((sr4MarkBoxes.filter sr4CubeBox).map sr4ErrorTerm).sum ≤ 188982155 ∧
    4595016158 ≤ ((sr4MarkBoxes.filter sr4SimplexBox).map (sr4SimplexTerm f)).sum

/-- Grid error of the integer density array on the residual mesh. -/
def sr4_grid_error : Prop :=
  sr3_delay → ∀ f : ℕ → ℕ, sr4GridOK f → ∀ i : ℕ, i ∈ Icc 2288 16016 →
    |sr4F ((i:ℝ)/16016) - 16016 * (f i : ℝ) / (10^12 * (i:ℝ))| ≤ 4/10^6

def sr4BoxRemainder : ℝ := 1100 / (24 * 1001^2)

/-- Stage-3 midpoint inequality on a whole cube (the residual range is `s ≥ 428/1001`). -/
def sr4_cube_quadrature : Prop :=
  sr3_delay → ∀ f : ℕ → ℕ, sr4GridOK f → ∀ b ∈ sr4MarkBoxes, sr4CubeBox b = true →
    (sr4MidTerm f b : ℝ)/10^12 - (sr4BoxRemainder + 4/10^6) * ((sr4ErrorTerm b : ℝ)/10^8) ≤
      sr4BoxCoeff b * sr4IntBox sr4F b 1

/-- The clipped-simplex enclosure (plan §3.3). -/
def sr4_simplex_quadrature : Prop :=
  sr3_delay → ∀ f : ℕ → ℕ, sr4GridOK f → ∀ b ∈ sr4MarkBoxes, sr4SimplexBox b = true →
    (sr4SimplexTerm f b : ℝ)/10^12 ≤
      sr4BoxCoeff b * ((if b.sum = 571 then 1 else -1) * sr4ClipPart b)

/-- On a full box every leaf has `s ≥ 3/7`, so clipping changes nothing. -/
def sr4_clip_full : Prop :=
  ∀ b ∈ sr4MarkBoxes, b.sum + b.length ≤ 572 → sr4IntBox sr4Clip b 1 = sr4IntBox sr4F b 1

def sr4_mean_certificate : Prop := (1:ℝ)/1250 ≤ sr4Limit

/-! ## M · Physical weight and its limit -/

def sr4Signs (W : SR4Weight) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ srI X → W X n = 0) ∧ |W X n| ≤ 14000 * Real.log (x X) ∧
    (n ∈ srI X → n.Prime → W X n = Real.log (x X)) ∧
    (¬ n.Prime → W X n ≤ 0) ∧ (W X n ≠ 0 → srPhi (sr2Z X sr4Theta) n = 1)

def sr4_signs : Prop := sr4Signs sr4W

def sr4PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X sr4Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ sr4Cell X q = b),
      sr4PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

/-- Continuity is required on `[2/5, 1]`, which contains every leaf of every table box
(the clipped boxes reach `s = 427/1001`). -/
def sr4_prime_harmonic : Prop :=
  (∀ b ∈ sr4MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => sr4PrimeBox X g b [] 1) atTop (𝓝 (sr4IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc sr4Theta sr4Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

def sr4_marked_mean : Prop :=
  DirichletLZerosOnLine →
    Tendsto (fun X : ℕ => sr4Mass sr4W X / (x X / 4)) atTop (𝓝 sr4Limit)

def sr4Mean (W : SR4Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → sr2Eventually fun X => c*x X / 8 ≤ sr4Mass W X
def sr4_mean : Prop := sr4Mean sr4W (1/1250)

def sr4Classes (W : SR4Weight) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ d b : ℕ,
    1 ≤ d → d ≤ srR₀ X p.primeSide →
    ‖classSum (sr4WC W X) (X/4) (X/2) d b - (sr4Mass W X : ℂ) * dens d b‖ ≤
      x X ^ (1-sr4Theta/2+srEps p.primeSide)
def sr4_classes : Prop := sr4Classes sr4W

/-! ## E · Prefix, multiplier intervals and separated rectangles -/

def sr4Small (X : ℕ) (p : SRParams4) (e : ℕ) : ℝ :=
  if sr2Smooth X sr4Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def sr4Stop (X : ℕ) (p : SRParams4) (s : ℕ) : Prop :=
  sr2Smooth X sr4Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def sr4Rects (X : ℕ) (p : SRParams4) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, sr4Stop X p s ∧ v*s ∈ srI X

abbrev SR4Type := ℕ → SRParams4 → ℝ → ℂ
abbrev SR4Rectangle := ℕ → SRParams4 → (ℕ × ℕ) → ℝ → ℂ

def sr4TypeICoeff (X : ℕ) (p : SRParams4) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, sr4Coeff X (k*u) d * sr4Small X p (k/d)
def sr4TypeI : SR4Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (X/4/k) (X/2/k),
    (sr4TypeICoeff X p k u : ℂ) * e ((k:ℝ)*u*α)
def sr4Rect : SR4Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if sr4Stop X p s ∧ v*s ∈ srI X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      sr4Coeff X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def sr4_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : SRParams4), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X sr4Theta) n = (∑ e ∈ n.divisors, sr4Small X p e) +
      ∑ s ∈ n.divisors.filter (sr4Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def sr4_rect_sizes : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X =>
    (sr4Rects X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ sr4Rects X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (sr4Theta + srR p.primeSide)

/-- As stage 3, with one more interval endpoint per mark (the eligibility cut). -/
def sr4_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : SRParams4, sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (X/4/k) (X/2/k)
    (∀ u ∈ U, sr4TypeICoeff X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (sr4Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, sr4TypeICoeff X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def sr4Decomp (W : SR4Weight) (T : SR4Type) (R : SR4Rectangle) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ α : ℝ,
    sr4What W X α = T X p α + ∑ b ∈ sr4Rects X p, R X p b α
def sr4_decomposition : Prop := sr4Decomp sr4W sr4TypeI sr4Rect

def sr4Modes (R : SR4Rectangle) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ b ∈ sr4Rects X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def sr4_rect_modes : Prop := sr4Modes sr4Rect

def sr4_typeI_level : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖sr4TypeI X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (sr4Level + srR p.primeSide) + x X / B_k X k)

def sr4TypeMass (T : SR4Type) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (sr4Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def sr4_typeI_mass : Prop := sr4TypeMass sr4TypeI

/-! ## G · Abstract model, gap, norms and usable spectrum -/

def sr4Model (W : SR4Weight) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
    let R := srR₀ X p.primeSide
    |(addCount (sr4WC W X) (model R) (Y X) n).re - sr4Mass W X * singularTrunc R n| ≤
      x X ^ (1-sr4Theta/2+srNu p.primeSide+2*srEps p.primeSide)
def sr4_model_coefficient : Prop := ∀ W, sr4Signs W → sr4Classes W → sr4Model W

def sr4Gap (W : SR4Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ n ∈ sumFailures X,
    (addCount (sr4WC W X) (srf₀ X p.primeSide) (Y X) n).re ≤ -(c*x X/16)
def sr4_failure_gap : Prop :=
  ∀ W c, 0 < c → sr4Signs W → sr4Mean W c → sr4Model W → sr4Gap W c

def sr4Norm (W : SR4Weight) : Prop :=
  sr2Eventually fun X => gridMean (P X) (grid (P X)) (sr4What W X) ≤ 14000^2 * x X * L X ^ 2
def sr4_weight_norm : Prop := ∀ W, sr4Signs W → sr4Norm W

def sr4Test (W : SR4Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ,
    sr4Targets X p A → c*x X*m A/16 ≤
      srAvg X (grid (P X)) (fun k => sr4Mixed W X p k * ‖gridFourier (Aℤ A) (P X) k‖)
def sr4_mixed_test : Prop := ∀ W c, sr4Gap W c → sr4Test W c

def sr4Usable (W : SR4Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ,
    sr4Targets X p A → c*x X/32 ≤ srAvg X (srUsable X p.primeSide A) (sr4Mixed W X p)
def sr4_usable_mass : Prop := ∀ W c, 0 < c → sr4Norm W → sr4Test W c → sr4Usable W c

/-! ## F · Rows, witnesses and target -/

def sr4Bad (R : SR4Rectangle) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, sr4Targets X p A →
    ∀ b ∈ sr4Rects X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
    (∀ k ∈ E, srRow X A b k ≤ srHeight X p.primeSide A b.2) →
    gridMean (P X) E (R X p b) ≤ x X ^ (1+9*srEps p.primeSide) * srV X p.primeSide
def sr4_bad_rectangle : Prop := sr4_rect_sizes → ∀ R, sr4Modes R → sr4Bad R

def sr4GoodMass : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X =>
    ∀ A : Finset ℕ, sr4Targets X p A → ∃ b ∈ sr4Rects X p,
    x X / L X ^ 5 ≤ gridMean (P X) (srGood X p.primeSide A b) (srF₀ X p.primeSide)
def sr4_good_mass : Prop :=
  sr4_rect_sizes → ∀ W T R c, 0 < c → sr4Usable W c → sr4Norm W →
    sr4Decomp W T R → sr4TypeMass T → sr4Bad R → sr4GoodMass

def sr4_fine_rows : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, sr4Targets X p A →
    ∀ b ∈ sr4Rects X p,
    ((tripleSet (Aℤ A) b.2).card : ℝ) ≤ srDiv X p.primeSide * m A^2 ∧
    (∀ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs*b.2 ≤ X) ∧
    ∀ k ∈ srGood X p.primeSide A b, srV X p.primeSide * m A^2/2 ≤
      ((fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p.primeSide b.2)).card : ℝ)

def sr4_witness_mass : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, sr4Targets X p A →
    ∀ b ∈ sr4Rects X p, ∀ G : Finset ℕ, G ⊆ srGood X p.primeSide A b →
    0 < gridMean (P X) G (srF₀ X p.primeSide) →
    ∃ τ ∈ tripleSet (Aℤ A) b.2, let d := (tripleQuot τ).natAbs
      1 ≤ d ∧ d*b.2 ≤ X ∧
      srV X p.primeSide / (2*srDiv X p.primeSide) * gridMean (P X) G (srF₀ X p.primeSide) ≤
        gridMean (P X) (srWitness X G d (srWidth X p.primeSide b.2)) (srF₀ X p.primeSide)

def sr4_no_subset : Prop :=
  sr4_rect_sizes → sr4_witness_mass → ∀ W T R c, 0 < c → sr4Usable W c → sr4Norm W →
    sr4Decomp W T R → sr4Modes R → sr4TypeMass T →
    DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, ¬ sr4Targets X p A

/-- Type reserved for the future theorem `Goldbach.goldbach_exceptional_sieve_weights_seventh`. -/
def sr4_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, sr4Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

end

/-! ## Sanity checks -/

example : sr4Level = (1 + sr4Theta) / 2 := by norm_num [sr4Level, sr4Theta]
example : (143 : ℝ) / 1001 = sr4Theta := by norm_num [sr4Theta]
example : sr4Eligible [143, 143, 285] = true := by decide
example : sr4Eligible [143, 143, 286] = false := by decide
example : sr4Eligible [571] = true ∧ sr4Eligible [572] = false := by decide
example : sr4CubeBox [143, 428] = false ∧ sr4SimplexBox [143, 428] = true := by decide
example : sr4CubeBox [143, 143, 284] = true ∧ sr4SimplexBox [180, 190, 200] = true := by decide
example : sr4CubeBox [143, 427] = true ∧ sr4SimplexBox [143, 427] = false := by decide
/-- `1001 = 7·11·13` and `572 = 4·11·13`: `d^1001 = n^572` forces `7 ∣ 4 v_p(n)` for `p ∣ d`. -/
example : Nat.gcd 1001 572 = 143 ∧ 1001 / 143 = 7 ∧ 572 / 143 = 4 := by decide
/-- Four rough primes are never eligible: `4 · 143 = 572 > 571`. -/
example : 4 * 143 = 572 ∧ 7 * 143 = 1001 := by decide
/-- Lanes: `41 · 75102 < 2^23 - 10003`, digits stay in `(0, 2^24)` after the bias. -/
example : 41 * 75102 < 2^23 - 10003 ∧ 0 < 80000 - 75102 ∧ 80000 + 12168 < 2^24 := by decide
/-- The density mesh: `N = 16 · 1001`, `m₀ = N/7`, and `(N - m₀)/m₀ = 6`. -/
example : 16 * 1001 = 16016 ∧ 16016 = 7 * 2288 ∧ 16016 - 2288 = 6 * 2288 := by decide
/-- Midpoint node of the box `(b)`: `i = 8(2·1001 - 2Σb - k)`; the residual mesh starts at
`428/1001 = 6848/16016` and every used node is `≥ 6848`. -/
example : (2002 - 2*571 - 1) * 8 = 6872 ∧ 16 * 428 = 6848 := by decide
example : (2 : ℝ) / 5 ≤ 427 / 1001 ∧ (427 : ℝ) / 1001 < 3 / 7 := by norm_num
/-- Deductions dominate: `1 + 64·8 < 1024`, and `|W| ≤ (1 + 64·8 + 12·1024) log x ≤ 14000 log x`. -/
example : 1 + 64 * 8 < 1024 ∧ 1 + 64 * 8 + 12 * 1024 ≤ 14000 := by decide
/-- The certified mean: `MID/10^12 - 4/10^6 - (R + 4/10^6)·ERR/10^8 + SIMP/10^12 > 1/1250`. -/
example : (1 : ℝ) / 1250 < -3481486783 / 10^12 - 4 / 10^6 -
    (1100 / (24 * 1001^2) + 4 / 10^6) * (188982155 / 10^8) + 4595016158 / 10^12 := by norm_num
example : sr4_mean = sr4Mean sr4W (1/1250) := rfl

/-- Two table values and the semiprime attaining the composite slack `-2`. -/
example : sr4Num [200, 371] = 12168 ∧ sr4Num [371, 200] = 12168 ∧ sr4Num [143] = -10002 := by
  decide +kernel
example : sr4Polynomial [(143, 1), (857, 1)] = -2 := by decide +kernel
example : sr4Polynomial [(300, 2), (400, 1)] = -10004 := by decide +kernel

end Goldbach

/-!
## Allowed hypotheses and reuse

Only previously proved imports (stage 1–3) and the following stage-4 inputs are allowed.

* S takes no stage-4 inputs. Literal tile bounds/padding → sign_certificate (three statuses).
* R takes no stage-4 inputs: `layer_uniform7` at `1/7 ≤ t`, counts for `c < 1`.
  rough_layers → rough_count. `sr3_delay` (stage 3) is the delay input everywhere.
* C: midpoint_certificate has no incoming edges. sr3_delay → grid_error.
  sr3_delay → cube_quadrature, simplex_quadrature (both use grid_error). clip_full has no inputs.
  midpoint_certificate, grid_error, cube_quadrature, simplex_quadrature, clip_full → mean_certificate.
* M takes S, R and C.mean_certificate. table_bounds, sign_certificate → signs.
  The prime reciprocal window → prime_harmonic. rough_count, sr3_delay, prime_harmonic → marked_mean
  (with the eligibility sandwich of the plan). marked_mean and mean_certificate → mean.
  signs and prime character prefixes → classes.
* E takes no stage-4 inputs. Prefix → decomposition. Coefficient intervals with the eligibility
  endpoint → typeI_coeff → typeI_level → typeI_mass. Physical geometry → rect_sizes.
  Fixed-divisor interval cuts and comparison modes → rect_modes.
* G proves the abstract implications. signs and classes → model. Positive mean, signs and
  model → gap → mixed test. signs → norm. Positive c, norm and test → usable mass.
* F: rect_sizes → fine_rows → witness_mass. Sizes and modes → bad_rectangle. Decomposition,
  usable mass, norm, positive c, Type I mass, sizes and bad_rectangle → good_mass.
  Good mass, witness and sizes → no_subset. The target uses no_subset for `1/7 < θ ≤ 23/160`
  and `Goldbach.goldbach_exceptional_sieve_weights` (stage 3) for `θ > 23/160`.
-/

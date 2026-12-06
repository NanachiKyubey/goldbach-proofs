import Goldbach.SieveRange2

/-!
# Stage 3 of Theorem B

Shared statements, the physical weight, and the literal integer table. The seven
submodules and their allowed inputs are listed at the end of this file.
All grid masses retain the full denominator `P X`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-- Sparse, sorted dictionary of 8-cell tiles. Each base-2^24 digit is biased by 40000. -/
inductive SR3TileTree where
  | empty
  | branch (left : SR3TileTree) (key word : ℕ) (right : SR3TileTree)
  deriving Lean.ToExpr

def SR3TileTree.get (key : ℕ) : SR3TileTree → ℕ
  | .empty => 0
  | .branch l i v r => if key < i then l.get key else if i < key then r.get key else v

/- Elaboration embeds ordinary numeral constructors. The certificate reads the
same closed tree as the physical weight. No external calculation is a proof input. -/
elab "sr3TableLiterals%" : term => do
  let src := include_str "Assets/sr3-tiles.hex"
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
  if rows.size ≠ 562 then throwError "incomplete tile table"
  let rec tree (lo hi : ℕ) : ℕ → SR3TileTree
    | 0 => .empty
    | fuel + 1 =>
      if lo ≥ hi then .empty else
      let mid := (lo + hi) / 2
      let (k,v) := rows[mid]!
      .branch (tree lo mid fuel) k v (tree (mid+1) hi fuel)
  return Lean.toExpr (tree 0 rows.size (rows.size + 1))

def sr3Table : SR3TileTree := sr3TableLiterals%

def sr3Ones (d : ℕ) : ℕ := (2 ^ (24 * 8 ^ d) - 1) / (2 ^ 24 - 1)

def sr3Key (c : List ℕ) : ℕ :=
  c.length * 64^3 + (c.getD 0 0) * 64^2 + (c.getD 1 0) * 64 + (c.getD 2 0)

def sr3Tile (c : List ℕ) : ℕ :=
  let w := if c.all (· ≤ 51) then sr3Table.get (sr3Key c) else 0
  if w = 0 then 40000 * sr3Ones c.length else w

def sr3Lane (b : List ℕ) : ℕ :=
  b.foldr (fun i j => (i - 138) % 8 + 8 * j) 0

def sr3Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 3) && b.all (138 ≤ ·) && b.sum + b.length ≤ 549

/-- Sorting network for the only arities in the table. -/
def sr3Sort : List ℕ → List ℕ
  | [a,b] => [min a b, max a b]
  | [a,b,c] =>
    let lo := min a b
    let hi := max a b
    [min lo c, max lo (min hi c), max hi c]
  | b => b

/-- Numerator over 10000. Sorting counts distinct labels in the same cell separately. -/
def sr3Num (cells : List ℕ) : ℤ :=
  let b := sr3Sort cells
  if sr3Eligible b then
    let tile := sr3Tile (b.map fun i => (i - 138) / 8)
    ((tile >>> (24 * sr3Lane b)) % 2^24 : ℕ) - (40000 : ℤ)
  else 0

def sr3Polynomial (b : List ℕ) : ℤ := 10000 + (b.sublists.map sr3Num).sum

noncomputable section

def sr3Theta : ℝ := 23 / 160
def sr3Level : ℝ := 549 / 960

structure SRParams3 where
  a : ℝ
  gap : sr3Theta < a
  a_le_third : a ≤ 1 / 3

/-- Larger roughness cutoff for invoking the *proved* stage-2 prefix and
rectangle interfaces. Both parameter records use exactly the same stopping scale. -/
def SRParams3.layoutProxy (p : SRParams3) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - sr3Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - sr3Theta) (1 / 15 : ℝ)]

def SRParams3.primeSide (p : SRParams3) : SRParams := p.layoutProxy.primeSide

abbrev SR3Weight := ℕ → ℕ → ℝ

def sr3Cell (n q : ℕ) : ℕ := ⌊960 * Real.log q / Real.log n⌋₊
def sr3Root (X q : ℕ) : Prop := ∃ j ∈ Icc 2 6, q ^ j ∈ srI X

/-- Coefficient of a rough divisor, before multiplying by log x. The root union
deducts once per prime even if more than one exponent fits. -/
def sr3Coeff (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X sr3Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d then
          (sr3Num (d.primeFactorsList.map (sr3Cell n)) : ℝ) / 10000 else 0) -
       (if d.Prime ∧ sr3Root X d then 1024 else 0) -
       (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr3Cell n d.sqrt + 1) ≤ 549 then 1024 else 0)

def sr3W (X n : ℕ) : ℝ :=
  if n ∈ srI X then Real.log (x X) * srPhi (sr2Z X sr3Theta) n *
    ∑ d ∈ n.divisors, sr3Coeff X n d else 0

def sr3WC (W : SR3Weight) (X n : ℕ) : ℂ := W X n
def sr3Mass (W : SR3Weight) (X : ℕ) : ℝ := ∑ n ∈ srI X, W X n
def sr3What (W : SR3Weight) (X : ℕ) : ℝ → ℂ := expSum (sr3WC W X) (Y X)
def sr3Targets (X : ℕ) (p : SRParams3) (A : Finset ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ p.a⌉₊
def sr3Mixed (W : SR3Weight) (X : ℕ) (p : SRParams3) (k : ℕ) : ℝ :=
  ‖srF₀ X p.primeSide (α_k X k)‖ * ‖sr3What W X (α_k X k)‖

/-! ## S · Sign certificate -/

/-- Includes neutral padding and symmetry under reordering cells within a coarse
bin. This is the bridge from the actual fast tile to the guarded scalar weight. -/
def sr3_table_bounds : Prop :=
  (∀ b : List ℕ, |sr3Num b| ≤ 40000) ∧
  ∀ (c e : List ℕ), c.Pairwise (· ≤ ·) → 1 ≤ c.length → c.length ≤ 3 →
    c.length = e.length → (∀ v ∈ e, v < 8) →
    let b := List.zipWith (fun a v => 138 + 8*a + v) c e
    let lane := e.foldr (fun v j => v + 8*j) 0
    ((((sr3Tile c >>> (24*lane)) % 2^24 : ℕ) : ℤ) - 40000) = sr3Num b

/-- One entry for each distinct prime, carrying its cell and its multiplicity. -/
def sr3_sign_certificate : Prop :=
  ∀ v : List (ℕ × ℕ), let b := v.map Prod.fst
    let j := (v.map Prod.snd).sum
    let s := (v.map fun e => e.1 * e.2).sum
    b.Pairwise (· ≤ ·) → 2 ≤ v.length → j ≤ 6 →
    (∀ e ∈ v, 138 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → 549 < 2*(e.1+1))) →
    s < 960 → 960 < s + j → sr3Polynomial b ≤ -2

/-! ## R · Physical rough counts and the six-layer density -/

def sr3Omega (u : ℝ) : ℝ := ∑ j ∈ Icc 1 6, sr2Layer j u
def sr3F (s : ℝ) : ℝ := sr3Omega (s / sr3Theta) / sr3Theta

def sr3_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → sr3Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 6,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X sr3Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/sr3Theta) / sr3Theta| ≤ C / L X

def sr3_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → sr3Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X sr3Theta y b c / ((c-b)*y) - sr3F s| ≤ C / L X

def sr3_delay : Prop :=
  ContinuousOn sr3Omega (Set.Icc 1 7) ∧
  (∀ u ∈ Set.Icc (1 : ℝ) 2, sr3Omega u = 1/u) ∧
  (∀ u ∈ Set.Icc (2 : ℝ) 7, u * sr3Omega u = 1 + ∫ v in (1 : ℝ)..(u-1), sr3Omega v) ∧
  ∀ u ∈ Set.Ioo (2 : ℝ) 7, HasDerivAt (fun v => v * sr3Omega v) (sr3Omega (u-1)) u

/-! ## C · Mean certificate -/

def sr3Boxes : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [([] : List ℕ)]
  | k+1, lo, budget =>
    (List.range' lo (budget/(k+1) - lo)).flatMap fun b =>
      (sr3Boxes k b (budget-(b+1))).map (b :: ·)

def sr3MarkBoxes : List (List ℕ) := [1,2,3].flatMap fun k => sr3Boxes k 138 549

def sr3Sym : List ℕ → ℕ
  | [a,b] => if a=b then 2 else 1
  | [a,b,c] => if a=c then 6 else if a=b ∨ b=c then 2 else 1
  | _ => 1

def sr3IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/960..((b:ℝ)+1)/960, sr3IntBox g bs (s-u) / u

def sr3Limit : ℝ := sr3F 1 + (sr3MarkBoxes.map fun b =>
  (sr3Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr3IntBox sr3F b 1).sum

def sr3GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 2208 4416, f i = 10^12) ∧
  ∀ i ∈ Icc 4417 15360, let j := i-2208
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

def sr3MidTerm (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let i := (1920 - 2*b.sum - b.length)*8
  let den := 10000*i*sr3Sym b*(b.map fun v => 2*v+1).prod
  (sr3Num b * (2:ℤ)^b.length * 15360 * (f i : ℤ)) / (den : ℤ)

def sr3ErrorTerm (b : List ℕ) : ℕ :=
  let den := 10000 * sr3Sym b * b.prod
  (10^8 * b.length * (sr3Num b).natAbs + den - 1) / den

/-- The floor is Euclidean also for negative weights. The second integer is a
sum of ceilings that controls the global midpoint remainder. -/
def sr3_midpoint_certificate : Prop :=
  ∃ f : ℕ → ℕ, sr3GridOK f ∧
    983074972 ≤ (f 15360 : ℤ) + (sr3MarkBoxes.map (sr3MidTerm f)).sum ∧
    (sr3MarkBoxes.map sr3ErrorTerm).sum ≤ 185986027

def sr3_mean_certificate : Prop := (1:ℝ)/1250 ≤ sr3Limit

/-! ## M · Physical weight and its limit -/

def sr3Signs (W : SR3Weight) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ srI X → W X n = 0) ∧ |W X n| ≤ 14000 * Real.log (x X) ∧
    (n ∈ srI X → n.Prime → W X n = Real.log (x X)) ∧
    (¬ n.Prime → W X n ≤ 0) ∧ (W X n ≠ 0 → srPhi (sr2Z X sr3Theta) n = 1)

def sr3_signs : Prop := sr3Signs sr3W

def sr3PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X sr3Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ sr3Cell X q = b),
      sr3PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

def sr3_prime_harmonic : Prop :=
  (∀ b ∈ sr3MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (1-sr3Level) 1) →
    Tendsto (fun X : ℕ => sr3PrimeBox X g b [] 1) atTop (𝓝 (sr3IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc sr3Theta sr3Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

def sr3_marked_mean : Prop :=
  DirichletLZerosOnLine →
    Tendsto (fun X : ℕ => sr3Mass sr3W X / (x X / 4)) atTop (𝓝 sr3Limit)

def sr3Mean (W : SR3Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → sr2Eventually fun X => c*x X / 8 ≤ sr3Mass W X
def sr3_mean : Prop := sr3Mean sr3W (1/1250)

def sr3Classes (W : SR3Weight) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ d b : ℕ,
    1 ≤ d → d ≤ srR₀ X p.primeSide →
    ‖classSum (sr3WC W X) (X/4) (X/2) d b - (sr3Mass W X : ℂ) * dens d b‖ ≤
      x X ^ (1-sr3Theta/2+srEps p.primeSide)
def sr3_classes : Prop := sr3Classes sr3W

/-! ## E · Prefix, multiplier intervals and separated rectangles -/

def sr3Small (X : ℕ) (p : SRParams3) (e : ℕ) : ℝ :=
  if sr2Smooth X sr3Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def sr3Stop (X : ℕ) (p : SRParams3) (s : ℕ) : Prop :=
  sr2Smooth X sr3Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def sr3Rects (X : ℕ) (p : SRParams3) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, sr3Stop X p s ∧ v*s ∈ srI X

abbrev SR3Type := ℕ → SRParams3 → ℝ → ℂ
abbrev SR3Rectangle := ℕ → SRParams3 → (ℕ × ℕ) → ℝ → ℂ

def sr3TypeICoeff (X : ℕ) (p : SRParams3) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, sr3Coeff X (k*u) d * sr3Small X p (k/d)
def sr3TypeI : SR3Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (X/4/k) (X/2/k),
    (sr3TypeICoeff X p k u : ℂ) * e ((k:ℝ)*u*α)
def sr3Rect : SR3Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if sr3Stop X p s ∧ v*s ∈ srI X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      sr3Coeff X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def sr3_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : SRParams3), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X sr3Theta) n = (∑ e ∈ n.divisors, sr3Small X p e) +
      ∑ s ∈ n.divisors.filter (sr3Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def sr3_rect_sizes : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X =>
    (sr3Rects X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ sr3Rects X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (sr3Theta + srR p.primeSide)

/-- A sum of interval coefficients controls partial summation even when the
marked cells vary with the last factor. -/
def sr3_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : SRParams3, sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (X/4/k) (X/2/k)
    (∀ u ∈ U, sr3TypeICoeff X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (sr3Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, sr3TypeICoeff X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def sr3Decomp (W : SR3Weight) (T : SR3Type) (R : SR3Rectangle) : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ α : ℝ,
    sr3What W X α = T X p α + ∑ b ∈ sr3Rects X p, R X p b α
def sr3_decomposition : Prop := sr3Decomp sr3W sr3TypeI sr3Rect

def sr3Modes (R : SR3Rectangle) : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ b ∈ sr3Rects X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def sr3_rect_modes : Prop := sr3Modes sr3Rect

def sr3_typeI_level : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖sr3TypeI X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (sr3Level + srR p.primeSide) + x X / B_k X k)

def sr3TypeMass (T : SR3Type) : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (sr3Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def sr3_typeI_mass : Prop := sr3TypeMass sr3TypeI

/-! ## G · Abstract model, gap, norms and usable spectrum -/

def sr3Model (W : SR3Weight) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
    let R := srR₀ X p.primeSide
    |(addCount (sr3WC W X) (model R) (Y X) n).re - sr3Mass W X * singularTrunc R n| ≤
      x X ^ (1-sr3Theta/2+srNu p.primeSide+2*srEps p.primeSide)
def sr3_model_coefficient : Prop := ∀ W, sr3Signs W → sr3Classes W → sr3Model W

def sr3Gap (W : SR3Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ n ∈ sumFailures X,
    (addCount (sr3WC W X) (srf₀ X p.primeSide) (Y X) n).re ≤ -(c*x X/16)
def sr3_failure_gap : Prop :=
  ∀ W c, 0 < c → sr3Signs W → sr3Mean W c → sr3Model W → sr3Gap W c

def sr3Norm (W : SR3Weight) : Prop :=
  sr2Eventually fun X => gridMean (P X) (grid (P X)) (sr3What W X) ≤ 14000^2 * x X * L X ^ 2
def sr3_weight_norm : Prop := ∀ W, sr3Signs W → sr3Norm W

def sr3Test (W : SR3Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ,
    sr3Targets X p A → c*x X*m A/16 ≤
      srAvg X (grid (P X)) (fun k => sr3Mixed W X p k * ‖gridFourier (Aℤ A) (P X) k‖)
def sr3_mixed_test : Prop := ∀ W c, sr3Gap W c → sr3Test W c

def sr3Usable (W : SR3Weight) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ,
    sr3Targets X p A → c*x X/32 ≤ srAvg X (srUsable X p.primeSide A) (sr3Mixed W X p)
def sr3_usable_mass : Prop := ∀ W c, 0 < c → sr3Norm W → sr3Test W c → sr3Usable W c

/-! ## F · Rows, witnesses and target -/

def sr3Bad (R : SR3Rectangle) : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ, sr3Targets X p A →
    ∀ b ∈ sr3Rects X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
    (∀ k ∈ E, srRow X A b k ≤ srHeight X p.primeSide A b.2) →
    gridMean (P X) E (R X p b) ≤ x X ^ (1+9*srEps p.primeSide) * srV X p.primeSide
def sr3_bad_rectangle : Prop := sr3_rect_sizes → ∀ R, sr3Modes R → sr3Bad R

def sr3GoodMass : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X =>
    ∀ A : Finset ℕ, sr3Targets X p A → ∃ b ∈ sr3Rects X p,
    x X / L X ^ 5 ≤ gridMean (P X) (srGood X p.primeSide A b) (srF₀ X p.primeSide)
def sr3_good_mass : Prop :=
  sr3_rect_sizes → ∀ W T R c, 0 < c → sr3Usable W c → sr3Norm W →
    sr3Decomp W T R → sr3TypeMass T → sr3Bad R → sr3GoodMass

def sr3_fine_rows : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ, sr3Targets X p A →
    ∀ b ∈ sr3Rects X p,
    ((tripleSet (Aℤ A) b.2).card : ℝ) ≤ srDiv X p.primeSide * m A^2 ∧
    (∀ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs*b.2 ≤ X) ∧
    ∀ k ∈ srGood X p.primeSide A b, srV X p.primeSide * m A^2/2 ≤
      ((fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p.primeSide b.2)).card : ℝ)

def sr3_witness_mass : Prop :=
  ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ, sr3Targets X p A →
    ∀ b ∈ sr3Rects X p, ∀ G : Finset ℕ, G ⊆ srGood X p.primeSide A b →
    0 < gridMean (P X) G (srF₀ X p.primeSide) →
    ∃ τ ∈ tripleSet (Aℤ A) b.2, let d := (tripleQuot τ).natAbs
      1 ≤ d ∧ d*b.2 ≤ X ∧
      srV X p.primeSide / (2*srDiv X p.primeSide) * gridMean (P X) G (srF₀ X p.primeSide) ≤
        gridMean (P X) (srWitness X G d (srWidth X p.primeSide b.2)) (srF₀ X p.primeSide)

def sr3_no_subset : Prop :=
  sr3_rect_sizes → sr3_witness_mass → ∀ W T R c, 0 < c → sr3Usable W c → sr3Norm W →
    sr3Decomp W T R → sr3Modes R → sr3TypeMass T →
    DirichletLZerosOnLine → ∀ p : SRParams3, sr2Eventually fun X => ∀ A : Finset ℕ, ¬ sr3Targets X p A

/-- Type reserved for the future theorem `Goldbach.goldbach_exceptional_sieve_weights`. -/
def sr3_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, sr3Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

end
end Goldbach

/-!
## Allowed hypotheses and reuse

Only previously proved imports and the following stage-3 inputs are allowed.
Arrows name proof dependencies. Universally quantified contracts in G and F
can be developed against the displayed hypotheses before the physical modules land.

* S takes no stage-3 inputs. Literal tile bounds/padding → sign_certificate.
* R takes no stage-3 inputs. Extend the imported delay on [1,6] through 7
  using `sr2Layer`. The six-term sum gives rough_layers → rough_count.
* C takes only R.delay. midpoint_certificate has no incoming edges.
  delay and midpoint_certificate → mean_certificate.
* M takes S, R and C.mean_certificate. S → signs. The prime reciprocal window →
  prime_harmonic. rough_count, delay and prime_harmonic → marked_mean.
  marked_mean and mean_certificate → mean. signs and prime character prefixes → classes.
* E takes no stage-3 inputs. Use sr2_prefix_identity_of at layoutProxy on the
  small-prime part of n. Use sr2_rect_sizes_of by inclusion, and sharpen the
  upper short-side bound from the physical stop. Prefix → decomposition. The explicit coefficient
  intervals → typeI_level → typeI_mass. Physical geometry → rect_sizes.
  Fixed-divisor interval cuts, the divisor budget and comparison modes → rect_modes.
* G proves the displayed abstract implications using imported prime-side inputs.
  signs and classes → model. Positive mean, signs and model → gap → mixed test.
  signs → norm. Positive c, norm and test → usable mass.
* F takes E.rect_sizes for fine_rows → witness_mass. Sizes and abstract modes →
  bad_rectangle. Decomposition, usable mass, norm, positive c, Type I mass,
  sizes and bad_rectangle → good_mass. Good mass, witness and sizes → no_subset.
  Apply the abstract chain with M, E and G to obtain the target, using the
  imported `goldbach_exceptional_buchstab` on the open upper branch.

The four unchanged argument shapes are `sr2_prefix_identity`, `sr2_rect_sizes`,
`sr2_fine_rows`, `sr2_witness_mass`. Their four same-suffix interfaces above
reindex physical parameters. Prefix and sizes reuse their proved stage-2
theorems at the legal layoutProxy. The two row arguments reuse the general
finite row/quotient estimates with the new target cardinality. Direct
reuse includes `sr2Eventually`, `sr2Z`, `sr2Smooth`, `sr2Layer`, `sr2Interval`,
`sr2LengthCount`, `sr2RoughCount` and the proved stage-1 grid/prime inputs.
-/

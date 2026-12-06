# Audited Statements and Definitions (Levels 1 and 2)

This document reproduces the exact Lean 4 statements of the level-1 headline theorems listed in [README.md](README.md) from the cleaned `goldbach-frontier` tree (`lean/Goldbach/`), together with every non-Mathlib definition that appears in those statements, each followed by a plain mathematical reading. A number theorist can audit the exact claims here without reading proofs, or audit all 113 level-1 statements directly in [lean/Goldbach/Challenge.lean](lean/Goldbach/Challenge.lean).

All declarations below were checked on the original development tree by the Lean 4 kernel (Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) via the cumulative windowed proof streams with no hypotheses and only the three standard axioms `[propext, Classical.choice, Quot.sound]`; full rebuild, axiom audit, and replay of this cleaned tree (with renamed `Goldbach.*` modules and direct `import Main`) are pending as recorded in [VERIFY.md](VERIFY.md). Where an unconditional declaration under `Goldbach.Unconditional` discharges the Generalized Riemann Hypothesis for Dirichlet $L$-functions (`DirichletLZerosOnLine`) by applying a conditional theorem in `lean/Goldbach/*.lean` to `LFunction_eq_zero_re` (`lean/vendor/grh-compact/src/Main.lean`), both the entry-point module and the underlying conditional source file are recorded.

---

## Differences from Usual Literature Conventions

Before reading individual statements, note the following points where the formal Lean statements compare with or differ from common textbook conventions:

1. **Textbook interval $[4, X]$ vs. dyadic interval $[X, 2X]$.**
   In the literature, the binary Goldbach exceptional set is usually defined as
   $$E(X) = \{n \le X : 2 \mid n,\; n \ge 4,\; n \neq p + q \text{ for all primes } p, q\}.$$
   The headline theorem `Goldbach.Unconditional.goldbach_unconditional_classical_twenty_nine_225ths` uses this exact textbook definition `Goldbach.classicalFailures X` on `Finset.Icc 4 X` for all `X ≥ 1` (obtained from the dyadic bound via the generic geometric-series transfer `Goldbach.classical_bound_of_dyadic_bound`). The dyadic exceptional-set theorems, additive energy theorems, and companion results use `Goldbach.sumFailures X`, the **closed dyadic** set $\{n \in [X, 2X] : 2 \mid n,\; n \neq p + q\}$.
2. **Closed endpoints and lower thresholds (`1 ≤ X` vs. `3 ≤ X`).**
   For `classicalFailures X`, the set is empty for $X \le 5$ (`Finset.Icc 4 X` is empty for $X < 4$, and $4 = 2 + 2$), so the textbook bound holds for all `1 ≤ X`. For `sumFailures X`, `Finset.Icc X (2 * X)` includes both endpoints $X$ and $2X$ (length $X + 1$); for $X \in \{0, 1, 2\}$, `sumFailures X` contains $0$ or $2$. The power-saving dyadic theorems quantify `∀ X : ℕ, 3 ≤ X → ...`, which guarantees $n \ge 4$. Seven square-root-strength statements (`exceptional_half`, `diffAt_exceptional_half`, `signed_exceptional_half`, `sum_exceptional`, `signed_exceptional`, and the two `three_quarters` forms for sums) quantify `2 ≤ X`, where `sumFailures 2 = {2}` and the bound holds through the constant; four `*_of_energy` statements quantify `∃ X₀, ∀ X ≥ X₀`.
3. **Equal primes and the prime $2$.**
   The condition `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n` permits $p = q$ (standard, e.g., $4 = 2 + 2$, $6 = 3 + 3$) and permits $p = 2$ (which for even $n \ge 4$ contributes only to $n = 4 = 2 + 2$).
4. **Ordered prime pairs and von Mangoldt weights.**
   `Goldbach.primePairs n` counts **ordered** pairs $(p, n - p)$ of primes summing to $n$ (using truncated natural-number subtraction `n - p`, which is exact because $p \in [1, n]$ and $(n - p).\mathrm{Prime}$ implies $p < n$); it is therefore twice the unordered count minus $1_{n/2\text{ prime}}$. Likewise, `Goldbach.goldbachR n` and `Goldbach.SingleN.rN N` are ordered von Mangoldt convolutions over `Icc 1 (n - 1)`, which include prime powers $p^k$ ($k \ge 2$).
5. **Strict inequality in the exponent and unspecified constants.**
   The exceptional-set theorems state `∀ θ : ℝ, (29 / 225 : ℝ) < θ → ∃ C : ℝ, 0 < C ∧ ...`, i.e., $O_\theta(X^\theta)$ for every $\theta > 29/225$ (equivalently $X^{29/225 + o(1)}$). No theorem here gives a bound at the exact endpoint $\theta = 29/225$ with a logarithmic factor, and all constants `C`, `c` and thresholds `X₀`, `N₀`, `x₀` are existential: the theorems assert that they exist and track no numerical value.
6. **Bounded prime differences.**
   `Goldbach.diffFailuresAt X` requires the larger prime $q$ in $q - p = n$ to satisfy $q \le 4X$, rather than allowing arbitrarily large primes.
7. **Unnormalized $k$-fold additive energy.**
   `Goldbach.energy k A` counts ordered pairs of ordered $k$-tuples $((a_1,\dots,a_k), (b_1,\dots,b_k)) \in A^k \times A^k$ with $\sum a_i = \sum b_i$, without dividing by $k!$. For $k = 1$, `energy 1 A = A.card`, so the $k = 1$ case of the energy theorem directly implies $\lvert A\rvert \le X^{29/225 + \varepsilon}$ for $X \ge X_0$.
8. **Truncated natural subtraction and base-$g$ digits of $0$.**
   In `Goldbach.SingleN.panMain K N`, `(N - d * (K + 1) : ℕ)` uses Lean's truncated natural subtraction, representing $\max(0, N - d(K + 1))$. In Mathlib, `Nat.digits g 0 = []`, so `b ∉ Nat.digits g 0` holds vacuously for $a = 0$ (which corresponds to $N = p$ itself being prime in `goldbach_unconditional_digit_restricted`).

---

## 1. Non-Mathlib Definitions Used in Level-1 Statements

### 1.1 Generalized Riemann Hypothesis Interface

**File:** `lean/vendor/grh-compact/src/Statements.lean` (byte-identical to upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`)
**Declaration:** `DirichletLZerosOnLine`

```lean
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

**Mathematical reading:** For every modulus $N \ge 1$, every Dirichlet character $\chi \bmod N$ (primitive or imprimitive), and every complex number $s$ in the open critical strip $0 < \operatorname{Re}(s) < 1$, if $L(s, \chi) = 0$ then $\operatorname{Re}(s) = 1/2$.

**File:** `lean/vendor/grh-compact/src/Main.lean` (byte-identical to upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`)
**Declaration:** `LFunction_eq_zero_re`

```lean
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
```

**Mathematical reading:** The theorem in the vendored compact GRH formalization proving `DirichletLZerosOnLine`, which directly discharges the hypothesis `H : DirichletLZerosOnLine` in all level-1 theorems below that rely on GRH.

---

### 1.2 Exceptional Sets

**File:** `lean/Goldbach/ClassicalForm.lean`
**Declarations:** `Goldbach.classicalFailures`, `Goldbach.classical_bound_of_dyadic_bound`

```lean
def classicalFailures (X : ℕ) : Finset ℕ :=
  (Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

theorem classical_bound_of_dyadic_bound (t : ℝ) (ht : 0 ≤ t)
    (hdyadic : ∀ θ : ℝ, t < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    ∀ θ : ℝ, t < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ
```

**Mathematical readings:**
- `classicalFailures X`: the textbook binary Goldbach exceptional set $E(X) = \{n \in \mathbb{N} : 4 \le n \le X,\; 2 \mid n,\; n \neq p + q \text{ for all primes } p, q\}$.
- `classical_bound_of_dyadic_bound`: any power-saving dyadic bound $\lvert E_{\mathrm{dyad}}(X)\rvert \le C_\theta X^\theta$ for all $\theta > t \ge 0$ and $X \ge 3$ transfers (by summing a geometric series over halving intervals) to $\lvert E(X)\rvert \le C'_\theta X^\theta$ for all $X \ge 1$ at the same cutoff $t$.

**File:** `lean/Goldbach/Defs.lean`
**Declaration:** `Goldbach.sumFailures`

```lean
noncomputable def sumFailures (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
```

**Mathematical reading:** The finite set of even natural numbers $n$ with $X \le n \le 2X$ that cannot be written as $p + q$ with $p, q$ prime.

**File:** `lean/Goldbach/Defs2.lean`
**Declaration:** `Goldbach.diffFailuresAt`

```lean
noncomputable def diffFailuresAt (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q)
```

**Mathematical reading:** The finite set of even natural numbers $n \in [X, 2X]$ that cannot be written as a difference $q - p$ of two primes with $q \le 4X$.

---

### 1.3 Hereditary $k$-Fold Additive Energy

**File:** `lean/Goldbach/EnergyKDefs.lean`
**Declaration:** `Goldbach.energy`

```lean
def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card
```

**Mathematical reading:** For a finite set $A \subset \mathbb{N}$ and $k \in \mathbb{N}$,
$$E_k(A) = \#\bigl\{((a_1,\dots,a_k),(b_1,\dots,b_k)) \in A^k \times A^k : a_1 + \cdots + a_k = b_1 + \cdots + b_k\bigr\}.$$

---

### 1.4 Weighted Goldbach Counts, Truncated Singular Series, and Prime-Pair Counts

**File:** `lean/Goldbach/GeneralDefs.lean`
**Declarations:** `Goldbach.goldbachR`, `Goldbach.ramanujanInt`, `Goldbach.singularTrunc`, `Goldbach.primePairs`

```lean
noncomputable def goldbachR (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n - 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)

def ramanujanInt (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

noncomputable def singularTrunc (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (ramanujanInt q n : ℝ) /
      ((Nat.totient q : ℝ)) ^ 2

def primePairs (n : ℕ) : ℕ := ((Icc 1 n).filter fun p => p.Prime ∧ (n - p).Prime).card
```

**Mathematical readings:**
- `goldbachR n`: the von Mangoldt weighted ordered count $R(n) = \sum_{1 \le k \le n - 1} \Lambda(k)\Lambda(n - k)$.
- `ramanujanInt q n`: the Ramanujan sum $c_q(n) = \sum_{d \mid \gcd(q, n)} d\,\mu(q / d) \in \mathbb{Z}$.
- `singularTrunc R n`: the truncated singular series $\mathfrak{S}_R(n) = \sum_{1 \le q \le R} \mu(q)^2 c_q(n) / \varphi(q)^2$.
- `primePairs n`: the number of ordered pairs $(p, q)$ of primes with $p + q = n$.

---

### 1.5 Short-Interval Goldbach Counts

**File:** `lean/Goldbach/WindowDensityDefs.lean`
**Declaration:** `Goldbach.goldbachNumbersIn`

```lean
noncomputable def goldbachNumbersIn (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
```

**Mathematical reading:** The finite set of even integers $n \in (a, b]$ that are sums of two primes.

---

### 1.6 Semiprime Failure Sets

**File:** `lean/Goldbach/SemiprimeDefs.lean`
**Declarations:** `Goldbach.semiprimeZ`, `Goldbach.semiprimeRepresented`, `Goldbach.semiprimeFailures`, `Goldbach.semiprimeSmallFactorFailures`

```lean
def semiprimeZ (γ : ℝ) (X : ℕ) : ℕ := ⌈(X : ℝ) ^ γ⌉₊

def semiprimeRepresented (γ : ℝ) (X n : ℕ) : Prop :=
  ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
    semiprimeZ γ X ≤ q₁ ∧ q₁ < 2 * semiprimeZ γ X

def semiprimeFailures (γ : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun n => Even n ∧ ¬ semiprimeRepresented γ X n

def semiprimeSmallFactorFailures (ε : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun n => Even n ∧
    ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
      (q₁ : ℝ) ≤ (n : ℝ) ^ ε
```

**Mathematical readings:**
- `semiprimeZ γ X`: $z = \lceil X^\gamma \rceil$.
- `semiprimeFailures γ X`: the even integers $n \in [X, 2X]$ not expressible as $p + q_1 q_2$ with primes $p, q_1, q_2$ and $z \le q_1 < 2z$.
- `semiprimeSmallFactorFailures ε X`: the even integers $n \in [X, 2X]$ not expressible as $p + q_1 q_2$ with primes $p, q_1, q_2$ and $q_1 \le n^\varepsilon$.

---

### 1.7 Unit-Group Prime Ratios

**File:** `lean/Goldbach/DualFamily.lean`
**Declarations:** `Goldbach.DualFamily.primeUnits`, `Goldbach.DualFamily.ratioSet`

```lean
def primeUnits (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  Finset.univ.filter (fun x => ((x : ZMod N).val).Prime)

def ratioSet (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  (primeUnits N ×ˢ primeUnits N).image (fun pq => pq.1 * pq.2⁻¹)
```

**Mathematical readings:**
- `primeUnits N`: the set $P \subseteq (\mathbb{Z}/N)^\times$ of unit residue classes whose least nonnegative representative is a prime $p < N$ coprime to $N$.
- `ratioSet N`: the quotient set $P / P = \{p q^{-1} : p, q \in P\} \subseteq (\mathbb{Z}/N)^\times$.

---

### 1.8 Dilution Barrier Definitions

**File:** `lean/Goldbach/Defs.lean`
**Declaration:** `Goldbach.e`

```lean
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)
```

**Mathematical reading:** The additive character $e(x) = e^{2\pi i x}$.

**File:** `lean/Goldbach/BarrierDefs.lean`
**Declarations:** `Goldbach.primeLog`, `Goldbach.IsBarrierWeight`, `Goldbach.barrierDev`, `Goldbach.barrierBound`, `Goldbach.charTest`, `Goldbach.expTest`, `Goldbach.BarrierStatement`

```lean
def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def IsBarrierWeight (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, w n ≠ 0 → n.Prime ∧ n < N) ∧
  (∀ n, 0 ≤ w n ∧ w n ≤ 3 * primeLog n) ∧
  (∀ a b : ℕ, a + b = N → w a * w b = 0)

def barrierDev (w : ℕ → ℝ) (c : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 y, (((w n - primeLog n : ℝ)) : ℂ) * c n

def barrierBound (N y : ℕ) : ℝ := 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N

def charTest (q : ℕ) (χ : DirichletCharacter ℂ q) : ℕ → ℂ := fun n => χ (n : ZMod q)

def expTest (N k : ℕ) : ℕ → ℂ := fun n => e ((n : ℝ) * ((k : ℝ) / (N : ℝ) ^ 3))

def BarrierStatement : Prop :=
  ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ, IsBarrierWeight N w ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev w (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y)
```

**File:** `lean/Goldbach/Barrier2Defs.lean`
**Declarations:** `Goldbach.barrier2LowerPartners`, `Goldbach.barrier2Frozen`, `Goldbach.barrier2Cutoff`, `Goldbach.Barrier2Statement`

```lean
def barrier2LowerPartners (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p < N - p ∧ (N - p).Prime

def barrier2Frozen (N cutoff : ℕ) : Finset ℕ :=
  (barrier2LowerPartners N).filter (· ≤ cutoff)

def barrier2Cutoff (N : ℕ) : ℕ :=
  Nat.findGreatest (fun cutoff => (barrier2Frozen N cutoff).card ≤ 3) ((N - 1) / 2)

def Barrier2Statement : Prop :=
  ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ,
    IsBarrierWeight N w ∧ (∀ n, w n ≤ 2 * primeLog n) ∧
    (∀ y ≤ N, |∑ n ∈ Icc 1 y, (w n - primeLog n)| ≤ 7 * Real.log N) ∧
    (∀ n ≤ barrier2Cutoff N, w n = primeLog n) ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev w (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y) ∧
    (∀ f : ℕ → ℝ, |∑ n ∈ Icc 1 N, (w n - primeLog n) * f n| ≤
      7 * Real.log N * (|f N| + ∑ n ∈ Ico 1 N, |f (n + 1) - f n|)) ∧
    (|∑ n ∈ Icc 1 N, (w n - primeLog n) / (n : ℝ)| ≤
      7 * Real.log N / ((barrier2Cutoff N : ℝ) + 1))
```

**Mathematical readings:**
- `primeLog`: $\Lambda_1(n) = \log n$ if $n$ is prime and $0$ otherwise.
- `IsBarrierWeight N w`: $w$ is supported on primes $p < N$, satisfies $0 \le w(n) \le 3\Lambda_1(n)$, and has no Goldbach pair at $N$ ($w(a)w(b) = 0$ whenever $a + b = N$).
- `barrier2Cutoff N`: the largest integer $P \le \lfloor (N - 1)/2\rfloor$ such that at most three distinct Goldbach pairs $(p, N - p)$ with $p < N - p$ have $p \le P$.
- `Barrier2Statement`: for every $N \ge 17$, there exists a prime-supported weight $0 \le w \le 2\Lambda_1$ with no Goldbach pair at $N$, agreeing identically with $\Lambda_1$ on $[0, P]$, having prefix discrepancy $\le 7\log N$ (hence the stated Abel-summation and Mertens bounds), and matching $\Lambda_1$ within $26\sqrt{y + 1}\log N$ on every character sum ($1 \le q \le N^2$) and every exponential sum on the $1/N^3$-net.

---

### 1.9 Exact 2-Adic Parity-Tower Definitions

**File:** `lean/Goldbach/ParityDefs.lean`
**Declarations:** `Goldbach.Parity.rho`, `Goldbach.Parity.pairCount`, `Goldbach.Parity.W`, `Goldbach.Parity.PrimePowSq`, `Goldbach.Parity.parity_pair_count`, `Goldbach.Parity.parity_tower`

```lean
def rho (n : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter
    (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.2 ^ 2 + 2 * p.1 ^ 2 = n)).card

def pairCount (N : ℕ) : ℕ :=
  ∑ a ∈ (range N).filter (fun a => a % 16 = 3), rho a * rho (N - a)

def W (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3), padicValNat 2 (n.factorization q + 1)

def PrimePowSq (a : ℕ) : Prop :=
  ∃ q k m : ℕ, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2

def parity_pair_count : Prop :=
  ∀ N : ℕ, N % 16 = 14 → 8 * pairCount N = ArithmeticFunction.sigma 1 (N / 2)

def parity_tower : Prop :=
  ∀ N : ℕ, N % 16 = 14 → ∃ a, a < N ∧ a % 16 = 3 ∧ 0 < rho a ∧ 0 < rho (N - a) ∧
    W a + W (N - a) + 1 ≤ padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2))
```

**File:** `lean/Goldbach/ParityTowerExt.lean`
**Declaration:** `Goldbach.Parity.shapePairCount`

```lean
noncomputable def shapePairCount (N : ℕ) : ℕ := by
  classical
  exact (((range N).filter (fun a => a % 16 = 3)).filter
    (fun a => PrimePowSq a ∧ PrimePowSq (N - a))).card
```

**Mathematical readings:**
- `rho n`: the number $\rho(n)$ of pairs $(x, y)$ of odd positive integers with $y^2 + 2x^2 = n$.
- `pairCount N`: $A(N) = \sum_{0 \le a < N,\, a \equiv 3 \pmod{16}} \rho(a)\rho(N - a)$.
- `W n`: $\sum_{q \mid n,\, q \equiv 1,3 \pmod 8} v_2(v_q(n) + 1)$.
- `PrimePowSq a`: $a = q^{4k + 1} m^2$ for some prime $q \equiv 1, 3 \pmod 8$ and integer $m$ coprime to $q$.
- `shapePairCount N`: the unweighted count of $a < N$ with $a \equiv 3 \pmod{16}$ such that both $a$ and $N - a$ have the shape `PrimePowSq`.

---

### 1.10 Single-$N$ Pan Decomposition Definitions

**File:** `lean/Goldbach/SingleNPan.lean`
**Declarations:** `Goldbach.SingleN.rN`, `Goldbach.SingleN.panT`

```lean
noncomputable def rN (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (N - 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)

noncomputable def panT (K N : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 ((N - 1) / k),
    (ArithmeticFunction.moebius j : ℝ) * Real.log j * ArithmeticFunction.vonMangoldt (N - k * j)
```

**File:** `lean/Goldbach/SingleNPanGRH.lean`
**Declarations:** `Goldbach.SingleN.panMain`, `Goldbach.SingleN.panCut`

```lean
noncomputable def panMain (K N : ℕ) : ℝ :=
  -∑ d ∈ Icc 1 (N - 1), if N.Coprime d then
      (ArithmeticFunction.moebius d : ℝ) * Real.log d *
        (((N - d * (K + 1) : ℕ) : ℝ) / d.totient)
    else 0

noncomputable def panCut (δ : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
```

**Mathematical readings:**
- `rN N`: $r(N) = \sum_{1 \le m \le N - 1} \Lambda(m)\Lambda(N - m)$.
- `panT K N`: Pan's short sum $\mathcal{T}_K(N) = \sum_{1 \le k \le K} \sum_{1 \le j \le (N - 1)/k} \mu(j)\log(j)\Lambda(N - kj)$.
- `panMain K N`: $M_K(N) = -\sum_{1 \le d \le N - 1,\,\gcd(d, N) = 1} \mu(d)\log(d)\max(0, N - d(K + 1)) / \varphi(d)$.
- `panCut δ N`: $K = \lfloor N^{1/2 + \delta}\rfloor$.

---

## 2. Verbatim Level-1 Theorem Statements

### 2.1 Textbook-Form Exceptional Set, Dyadic Exceptional Set, and Additive Energy at Exponent $29/225$

Entry-point module: `lean/Goldbach/Unconditional/DoubleSieve.lean` (namespace `Goldbach.Unconditional`, direct `import Main`). Underlying conditional sources: `lean/Goldbach/ClassicalForm225.lean` (`Goldbach.goldbach_exceptional_classical_29_225`) and `lean/Goldbach/DoubleSieve6Compact225.lean` (`Goldbach.goldbach_exceptional_double_sieve6`, `Goldbach.goldbach_energy_twenty_nine_225ths`, `Goldbach.goldbach_energy_two_twenty_nine_225ths`, `Goldbach.goldbach_small_energy_twenty_nine_225ths`).

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_classical_twenty_nine_225ths`

```lean
theorem goldbach_unconditional_classical_twenty_nine_225ths :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_classical_29_225 LFunction_eq_zero_re
```

*(Underlying conditional theorem in `lean/Goldbach/ClassicalForm225.lean`:)*

```lean
theorem goldbach_exceptional_classical_29_225 (H : DirichletLZerosOnLine) :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  classical_bound_of_dyadic_bound (29 / 225) (by norm_num) (goldbach_exceptional_double_sieve6 H)
```

**Mathematical reading:** For every real $\theta > 29/225 = 0.12\overline{8}$, there exists a constant $C > 0$ (depending on $\theta$, not computed) such that for every integer $X \ge 1$, the textbook binary Goldbach exceptional set satisfies
$$\#\{n \in \mathbb{N} : 4 \le n \le X,\; 2 \mid n,\; n \neq p + q \text{ for all primes } p, q\} \le C X^\theta.$$

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_twenty_nine_225ths`

```lean
theorem goldbach_unconditional_twenty_nine_225ths :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve6 LFunction_eq_zero_re
```

**Mathematical reading:** For every real $\theta > 29/225 = 0.12\overline{8}$, there exists a constant $C > 0$ such that for every integer $X \ge 3$, at most $C X^\theta$ even integers in $[X, 2X]$ fail to be a sum of two primes.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_energy_twenty_nine_225ths`

```lean
theorem goldbach_unconditional_energy_twenty_nine_225ths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_twenty_nine_225ths LFunction_eq_zero_re k hk ε hε
```

**Mathematical reading:** For every integer $k \ge 1$ and every real $\varepsilon > 0$, there exists $X_0$ such that for every $X \ge X_0$ and every subset $A$ of even Goldbach failures in $[X, 2X]$, the $k$-fold additive energy satisfies $E_k(A) \ge \lvert A\rvert^{2k} X^{-(29/225 + \varepsilon)}$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_energy_two_twenty_nine_225ths`

```lean
theorem goldbach_unconditional_energy_two_twenty_nine_225ths (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_twenty_nine_225ths LFunction_eq_zero_re ε hε
```

**Mathematical reading:** The $k = 2$ specialization: for every $\varepsilon > 0$ and all sufficiently large $X$, every subset $A$ of Goldbach failures in $[X, 2X]$ has at least $\lvert A\rvert^4 X^{-(29/225 + \varepsilon)}$ additive quadruples $(a_1, a_2, b_1, b_2) \in A^4$ with $a_1 + a_2 = b_1 + b_2$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_small_energy_twenty_nine_225ths`

```lean
theorem goldbach_unconditional_small_energy_twenty_nine_225ths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε) :=
  Goldbach.goldbach_small_energy_twenty_nine_225ths LFunction_eq_zero_re k hk ε hε
```

**Mathematical reading:** For every $k \ge 1$ and $\varepsilon > 0$, for all large $X$, any subset $A$ of Goldbach failures in $[X, 2X]$ with small $k$-fold energy $E_k(A) \le \kappa \lvert A\rvert^k$ ($\kappa \ge 0$, for example a $B_k$ set with $\kappa = k!$) satisfies $\lvert A\rvert \le \kappa^{1/k} X^{(29/225 + \varepsilon)/k}$.

---

### 2.2 Many Representations and Asymptotic Formula

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_few_pairs_eighty_three_641sts` (`lean/Goldbach/Unconditional/DoubleSieve.lean`; underlying source: `lean/Goldbach/FewPairsDS4.lean`)

```lean
theorem goldbach_unconditional_few_pairs_eighty_three_641sts :
    ∀ θ : ℝ, (83 / 641 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          Even n ∧ (primePairs n : ℝ) < (1 / 768000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
          ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_few_pairs_eighty_three_641sts LFunction_eq_zero_re
```

**Mathematical reading:** For every $\theta > 83/641 \approx 0.12949$, there exists $C > 0$ such that for all $X \ge 3$, at most $C X^\theta$ even integers $n \in [X, 2X]$ have fewer than $n / (768000 \log^2 n)$ ordered representations as a sum of two primes.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_asymptotic_third` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/GeneralAsymptotic.lean`)

```lean
theorem goldbach_unconditional_asymptotic_third :
    ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        (X : ℝ) ^ (1 - δ) <
          |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|).card : ℝ)
        ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_asymptotic_third LFunction_eq_zero_re
```

**Mathematical reading:** For every $\theta > 1/3$, there exist $\delta > 0$ and $C > 0$ such that for all $X \ge 3$, at most $C X^\theta$ integers $n \in [X, 2X]$ (even or odd) violate the two-sided power-saving asymptotic $\lvert R(n) - n\,\mathfrak{S}_{\lfloor X^{1/3}\rfloor}(n)\rvert \le X^{1 - \delta}$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_many_representations_third` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/GeneralCounts.lean`)

```lean
theorem goldbach_unconditional_many_representations_third :
    ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ (primePairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)).card : ℝ)
        ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_many_representations_third LFunction_eq_zero_re
```

**Mathematical reading:** For every $\theta > 1/3$, there exists $C > 0$ such that for all $X \ge 3$, at most $C X^\theta$ even integers $n \in [X, 2X]$ have fewer than $n / (4 \log^2 n)$ ordered prime-pair representations.

---

### 2.3 Linnik Representations with Powers of Two

**Declaration:** `Goldbach.Unconditional.linnik_four_powers_grh_unconditional` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Linnik4.lean`)

```lean
theorem linnik_four_powers_grh_unconditional :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N :=
  Goldbach.linnik_four_powers_grh LFunction_eq_zero_re
```

**Mathematical reading:** Every sufficiently large even natural number $N$ is a sum of two primes and four positive powers of two ($2^{\nu_i}$ with $\nu_i \ge 1$). No external prime-pair sieve hypothesis is assumed.

**Declaration:** `Goldbach.Unconditional.linnik_five_powers_unconditional` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/Linnik5.lean`)

```lean
theorem linnik_five_powers_unconditional :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧
          1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
          p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ + 2 ^ ν₅ = N :=
  Goldbach.linnik_five_powers LFunction_eq_zero_re
```

**Mathematical reading:** Every sufficiently large even natural number $N$ is a sum of two primes and five positive powers of two.

---

### 2.4 Sparse Third Summands, $k$-th Powers, and Three/Four Primes

**Declaration:** `Goldbach.Unconditional.two_primes_and_kth_power_unconditional` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/ThirdSummand.lean`)

```lean
theorem two_primes_and_kth_power_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N :=
  Goldbach.two_primes_and_kth_power LFunction_eq_zero_re
```

**Mathematical reading:** There exists a common threshold $N_0$ such that every integer $N \ge N_0$ (even or odd) can be written as $p + q + m^k$ with primes $p, q$ and integer $m \ge 1$, for every integer $k \in \{1, 2, 3, 4, 5, 6, 7\}$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_third_summand` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/ThirdSummand.lean`)

```lean
theorem goldbach_unconditional_third_summand :
    ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ),
        (∀ b ∈ B, 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b) → C * (N : ℝ) ^ θ < (B.card : ℝ) →
          ∃ b ∈ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q + b = N :=
  Goldbach.goldbach_third_summand LFunction_eq_zero_re
```

**Mathematical reading:** For every $\theta > 11/84$, there exists $C > 0$ such that for every $N$ and every finite set $B \subset \mathbb{N}$ of size $> C N^\theta$ whose elements satisfy $2b \le N$, $2 \mid (N - b)$, and $N - b \ge 6$, some $b \in B$ satisfies $N = p + q + b$ for primes $p, q$.

**Declaration:** `Goldbach.Unconditional.three_primes_unconditional` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/ThirdSummand.lean`; independent proof in `lean/Goldbach/Main.lean` as `Goldbach.goldbach_three_primes`)

```lean
theorem three_primes_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N :=
  Goldbach.three_primes_of_large_odd LFunction_eq_zero_re
```

**Mathematical reading:** Every sufficiently large odd integer is a sum of three primes.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_four_primes` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main.lean`)

```lean
theorem goldbach_unconditional_four_primes :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n :=
  Goldbach.goldbach_four_primes LFunction_eq_zero_re
```

**Mathematical reading:** Every sufficiently large even integer is a sum of four primes.

---

### 2.5 Short Intervals, Semiprimes, and Digit Restrictions

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_window_density` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/WindowDensityStmt.lean`)

```lean
theorem goldbach_unconditional_window_density :
    ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
      c * Real.log x ^ 2 ≤ ((goldbachNumbersIn ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).card : ℝ) :=
  Goldbach.goldbach_window_density LFunction_eq_zero_re
```

**Mathematical reading:** There exist $C, c > 0$ and $x_0 \in \mathbb{N}$ such that for every real $x \ge x_0$, the interval $(\lfloor x\rfloor, \lfloor x + C\log^2 x\rfloor]$ contains at least $c \log^2 x$ even sums of two primes.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_short_interval_log_square` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/ShortIntervals.lean`)

```lean
theorem goldbach_unconditional_short_interval_log_square :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + C * Real.log x ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n :=
  Goldbach.goldbach_short_interval_log_square LFunction_eq_zero_re
```

**Mathematical reading:** There exist $C > 0$ and $x_0$ such that for every integer $x \ge x_0$, the interval $(x, x + C \log^2 x]$ contains at least one even sum of two primes.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_semiprime_exceptional` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/Semiprime.lean`)

```lean
theorem goldbach_unconditional_semiprime_exceptional :
    ∀ γ : ℝ, 0 < γ → γ < (1 / 2 : ℝ) → ∀ θ : ℝ, γ < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((semiprimeFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_semiprime_exceptional LFunction_eq_zero_re
```

**Mathematical reading:** For every $0 < \gamma < 1/2$ and every $\theta > \gamma$, there exists $C > 0$ such that for all $X \ge 3$, at most $C X^\theta$ even integers $n \in [X, 2X]$ fail to be $p + q_1 q_2$ with primes $p, q_1, q_2$ and $\lceil X^\gamma\rceil \le q_1 < 2\lceil X^\gamma\rceil$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_semiprime_small_factor` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/Semiprime.lean`)

```lean
theorem goldbach_unconditional_semiprime_small_factor :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((semiprimeSmallFactorFailures ε X).card : ℝ) ≤ C * (X : ℝ) ^ ε :=
  Goldbach.goldbach_semiprime_small_factor LFunction_eq_zero_re
```

**Mathematical reading:** For every $\varepsilon > 0$, there exists $C > 0$ such that for all $X \ge 3$, at most $C X^\varepsilon$ even integers $n \in [X, 2X]$ fail to be $p + q_1 q_2$ with primes $p, q_1, q_2$ and $q_1 \le n^\varepsilon$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_digit_restricted` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Digits.lean`)

```lean
theorem goldbach_unconditional_digit_restricted :
    ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N :=
  Goldbach.goldbach_digit_restricted LFunction_eq_zero_re
```

**Mathematical reading:** For every base $g \ge 10^5$ and every digit $0 \le b < g$, every sufficiently large natural number $N$ can be written as $p + a$ with $p$ prime and $b$ not occurring in the base-$g$ expansion of $a$.

---

### 2.6 Prime Differences, Arithmetic Progressions, and Pointwise Shifts

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_subroot_diff_quarter` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main7.lean`)

```lean
theorem goldbach_unconditional_subroot_diff_quarter :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  Goldbach.goldbach_subroot_diff_quarter LFunction_eq_zero_re
```

**Mathematical reading:** There exist $c, C > 0$ such that for all $X \ge 3$, at most $C \sqrt{X}\exp(-c(\log X)^{1/4})$ even integers $n \in [X, 2X]$ fail to be a difference $q - p$ of two primes with $q \le 4X$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_subroot_both_quarter` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main7.lean`)

```lean
theorem goldbach_unconditional_subroot_both_quarter :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  Goldbach.goldbach_subroot_both_quarter LFunction_eq_zero_re
```

**Mathematical reading:** There exist $c, C > 0$ such that for all $X \ge 3$, at most $C \sqrt{X}\exp(-c(\log X)^{1/4})$ even integers $n \in [X, 2X]$ fail to have *both* a prime-sum representation $p + q = n$ and a prime-difference representation $q - p = n$ with $q \le 4X$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_progression_sum_sqrt` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main8.lean`)

```lean
theorem goldbach_unconditional_progression_sum_sqrt :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
        C * Real.sqrt H * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_progression_sum_sqrt LFunction_eq_zero_re
```

**Mathematical reading:** There exist $C > 0$ and $B \in \mathbb{N}$ such that for all $X \ge 3$, every step $d \ge 1$, every start $n_0$, and every length $H$, at most $C \sqrt{H}(\log 2X)^B$ indices $0 \le j < H$ have $n_0 + d j \in \mathrm{sumFailures}(X)$ (uniformly in $d$).

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_nearby_both` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main2Pointwise.lean`)

```lean
theorem goldbach_unconditional_nearby_both :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n d J : ℕ), Even n → 0 < d →
      C * (Real.log (2 * n)) ^ B < (J : ℝ) → 4 * d * J ≤ n →
      ∃ j, 1 ≤ j ∧ j ≤ J ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * d * j) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * d * j) = q) :=
  Goldbach.goldbach_nearby_both LFunction_eq_zero_re
```

**Mathematical reading:** There exist $C > 0$ and $B \in \mathbb{N}$ such that for **every** even integer $n$, every step $d \ge 1$, and every $J > C(\log 2n)^B$ satisfying $4 d J \le n$, there is some $1 \le j \le J$ for which $n + 2 d j$ is both a sum of two primes and a difference $q - p$ of two primes with $q \le 4n$.

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_plus_two_squares_both` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/Main9.lean`)

```lean
theorem goldbach_unconditional_plus_two_squares_both :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q) :=
  Goldbach.goldbach_plus_two_squares_both LFunction_eq_zero_re
```

**Mathematical reading:** There exist $C > 0$ and $B \in \mathbb{N}$ such that for **every** even integer $n \ge 3$ and every $S > C(\log 2n)^B$ with $2 S^2 \le n$, some $1 \le s \le S$ makes $n + 2 s^2$ both a sum of two primes and a difference $q - p$ of two primes with $q \le 4n$.

---

### 2.7 Dual Unit-Group Formulation, Barriers, Parity Tower, and Pan Decomposition

**Declaration:** `Goldbach.Unconditional.goldbach_unconditional_iff_neg_one_mem_or_double` (`lean/Goldbach/Unconditional/Companions.lean`; underlying source: `lean/Goldbach/DualFamily.lean`; no GRH used)

```lean
theorem goldbach_unconditional_iff_neg_one_mem_or_double (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
      ((-1 : (ZMod N)ˣ) ∈ ratioSet N ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p) :=
  Goldbach.DualFamily.goldbach_iff_neg_one_mem_or_double N hN
```

**Mathematical reading:** For every integer $N \ge 3$, $N$ is a sum of two primes if and only if either $-1 \in P / P$ in $(\mathbb{Z}/N)^\times$ (where $P$ consists of the classes of primes $p < N$ coprime to $N$) or $N = 2p$ for a prime $p$.

**Declaration:** `Goldbach.Unconditional.dual_family_exceptional_unconditional` (`lean/Goldbach/Unconditional/Companions.lean`; underlying sources: `lean/Goldbach/DualFamily.lean`, `lean/Goldbach/DualFamilyComplement.lean`)

```lean
-- in Goldbach/Challenge.lean
abbrev dual_family_exceptional_unconditional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
        (((Finset.univ : Finset (ZMod N)ˣ) \ ratioSet N).card : ℝ) ≤ C * Real.log N ^ 5

-- in Goldbach/Unconditional/Companions.lean
theorem dual_family_exceptional_unconditional :
    Goldbach.Challenge.dual_family_exceptional_unconditional_stmt :=
  Goldbach.DualFamily.dual_family_exceptional_sdiff LFunction_eq_zero_re
```

The theorem is stated by the name of its statement in `Goldbach.Challenge` because the file that proves it imports the GRH proof, whose library declares a classical decidability instance globally; written out there, `Finset.univ : Finset (ZMod N)ˣ` would carry a different `Fintype` instance.

**Mathematical reading:** There exists $C > 0$ such that for every integer $N \ge 3$, at most $C (\log N)^5$ units in $(\mathbb{Z}/N)^\times$ lie outside $P / P$.

**Declaration:** `Goldbach.Unconditional.dilution_barrier_exact` (`lean/Goldbach/Unconditional/ParityAndBarrier.lean`; underlying source: `lean/Goldbach/Barrier2.lean`; no GRH used)

```lean
theorem dilution_barrier_exact : Goldbach.Barrier2Statement :=
  Goldbach.dilution_barrier_exact
```

*(Companions in `lean/Goldbach/Unconditional/ParityAndBarrier.lean`: `dilution_barrier : Goldbach.BarrierStatement` and `dilution_barrier_grh : Goldbach.BarrierGRHStatement`, no GRH used.)*

**Mathematical reading:** For every $N \ge 17$, there exists a prime-supported weight $0 \le w \le 2\Lambda_1$ satisfying `Barrier2Statement` (Section 1.8 above): no Goldbach pair at $N$, exact agreement with $\Lambda_1$ up to the adaptive cutoff, prefix error $\le 7 \log N$, and square-root character and exponential-sum discrepancy. Consequently, no argument using only those statistics and properties inherited by weights bounded by $2\Lambda_1$ can establish binary Goldbach at a single $N$.

**Declarations:** `Goldbach.Unconditional.parity_pair_count_of`, `Goldbach.Unconditional.parity_tower_of` (`lean/Goldbach/Unconditional/ParityAndBarrier.lean`; underlying source: `lean/Goldbach/Parity.lean`; no GRH used)

```lean
theorem parity_pair_count_of : Goldbach.Parity.parity_pair_count :=
  Goldbach.Parity.parity_pair_count_of

theorem parity_tower_of : Goldbach.Parity.parity_tower :=
  Goldbach.Parity.parity_tower_of
```

*(Companions in `lean/Goldbach/Unconditional/ParityAndBarrier.lean`, from `lean/Goldbach/ParityTowerExt.lean`: `parity_pair_count_valuation`, stating $v_2(A(2M)) + 3 = v_2(\sigma(M))$ for $M \equiv 7 \pmod 8$, and `parity_shape_pair_count_mod_two`, stating $\mathrm{shapePairCount}(N) \equiv \sigma(N/2)/8 \pmod 2$ for $N \equiv 14 \pmod{16}$.)*

**Mathematical reading:** For every $N \equiv 14 \pmod{16}$, $8 A(N) = \sigma(N / 2)$ identically, and there exists $a < N$ with $a \equiv 3 \pmod{16}$, $\rho(a) > 0$, $\rho(N - a) > 0$, and $W(a) + W(N - a) + 1 \le v_2(\sigma(N / 2))$.

**Declaration:** `Goldbach.Unconditional.propA_decomposition_unconditional` (`lean/Goldbach/Unconditional/Core.lean`; underlying source: `lean/Goldbach/SingleNPanGRH.lean`)

```lean
theorem propA_decomposition_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
      |Goldbach.SingleN.rN N -
        (Goldbach.SingleN.panMain (Goldbach.SingleN.panCut δ N) N -
          Goldbach.SingleN.panT (Goldbach.SingleN.panCut δ N) N)| ≤
        C * (N : ℝ) ^ (1 - δ) * Real.log (N : ℝ) ^ 3 :=
  Goldbach.SingleN.propA_decomposition LFunction_eq_zero_re
```

**Mathematical reading:** There exists $C > 0$ such that for every real $\delta$ and every integer $N \ge 2$, with cutoff $K = \lfloor N^{1/2 + \delta}\rfloor$, the weighted binary Goldbach count satisfies $\lvert r(N) - (M_K(N) - \mathcal{T}_K(N))\rvert \le C N^{1 - \delta} \log^3 N$.

---

## 3. The Level-2 Theorem (`19/150`) and Its Hypothesis

Level 2 means: checked by the Lean kernel from one explicitly stated hypothesis, a bound for sums of Kloosterman sums in the form of a published theorem; how the hypothesis relates to the published statement is explained at the end of this section. The hypothesis is `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`; Dirichlet GRH is not a hypothesis here, because `Goldbach.Published.Spectral150` imports the vendored GRH proof (`Main`) directly. Two kernel checks are recorded so far for this theorem, both on the original development tree: the fresh replay of the form with both hypotheses explicit, `Goldbach.goldbach_exceptional_double_sieve7_19_150` (157,570 declarations, axioms `[propext, Classical.choice, Quot.sound]`), and stage 11 of the compact-GRH proof stream for the two single-hypothesis forms below; see [VERIFY.md](VERIFY.md) for details and for the status of this cleaned tree.

**Declarations:** `Goldbach.Published.goldbach_classical_nineteen_150ths_of_published_bound` and `Goldbach.Published.goldbach_nineteen_150ths_of_published_bound` (`lean/Goldbach/Published/Spectral150.lean`; underlying source: `lean/Goldbach/DoubleSieve7Data150Endpoint.lean`)

```lean
theorem goldbach_classical_nineteen_150ths_of_published_bound
    (hP : Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.classical_bound_of_dyadic_bound (19 / 150) (by norm_num)
    (goldbach_nineteen_150ths_of_published_bound hP)

theorem goldbach_nineteen_150ths_of_published_bound
    (hP : Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  fun θ hθ => Goldbach.goldbach_exceptional_double_sieve7_19_150 hP LFunction_eq_zero_re θ hθ
```

**Mathematical reading:** Assume the published bound below. Then for every $\theta > 19/150$ there is $C > 0$ such that, for all $X \ge 1$, at most $C X^\theta$ even integers $4 \le n \le X$ are not a sum of two primes; the second statement is the same bound for the even integers in $[X, 2X]$, for $X \ge 3$.

**The hypothesis** (`lean/Goldbach/DoubleSieve7PublishedBound.lean`, namespace `Goldbach.DS7`; `Goldbach.Kloosterman.sum` from `lean/Goldbach/Kloosterman.lean`):

```lean
/-- The complete sum `S(a,b;q)` over the unit group of `ZMod q`. -/
noncomputable def sum (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

def determinantDyad (J : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊J⌋₊ ⌊2 * J⌋₊

def modulusPhase (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- The summation index `i` enumerates the positive classical moduli `i + 1`. -/
def classicalModulusAverage (R m : ℕ) (H J : ℝ) (s : ℤ) (γ : ℕ → ℂ)
    (ω : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∑ j ∈ determinantDyad J, γ j *
    ∑ i ∈ Finset.range ⌈(5 / 2 : ℝ) * H⌉₊,
      if (i + 1).Coprime R then
        let u := ((i + 1 : ℕ) : ℝ) / H
        ω u * modulusPhase (τ * u) *
          Goldbach.Kloosterman.sum (m : ZMod (i + 1))
            ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) * (R : ZMod (i + 1))⁻¹)
      else 0

/-- The `Γ₀(R)` instance of Pascadi Corollary 5.5 at the cusps `∞, 1`,
with `Z = Y_J = 1`, arbitrary `γ`, and exceptional exponent `α`.
`τ` allows the modulus weight to vary with the Fourier mode at the indicated cost. -/
def PublishedKloostermanBoundWith (α : ℝ) : Prop :=
  ∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω →
    Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
        0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) →
        let C : ℝ := H * Real.sqrt R
        let g : ℝ := Nat.gcd R m
        let d : ℝ := g * m
        let M : ℝ := (m : ℝ) * J
        let T : ℝ := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) *
          Real.sqrt (max J (R : ℝ)))
        let A : ℝ := Real.sqrt (∑ j ∈ determinantDyad J, ‖γ j‖ ^ 2)
        ‖classicalModulusAverage R m H J s γ ω τ‖ ≤
          K * (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε *
            (1 + T) ^ α * (C ^ 2 * A / (C + Real.sqrt M)) *
            Real.sqrt (1 + M / C ^ 2 + Real.sqrt d / (R : ℝ)) *
            Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))
```

**Mathematical reading of the hypothesis:** For every smooth $\omega$ supported in $[1/2, 5/2]$ and every $\varepsilon > 0$ there is $K > 0$ such that for all integers $R, m \ge 1$, reals $H \ge 1$, $J \ge 1/2$, $\tau$, signs $s = \pm 1$ and complex $\gamma_j$,
$$\Bigl|\sum_{J < j \le 2J} \gamma_j \sum_{h \ge 1,\ (h, R) = 1} \omega(h/H)\, e(\tau h/H)\, S(m, s j \overline{R}; h)\Bigr| \le K (1 + |\tau|)^7 (R m J C)^\varepsilon (1 + T)^{1/2}\, \frac{C^2 A}{C + \sqrt{mJ}} \sqrt{1 + \frac{mJ}{C^2} + \frac{\sqrt{g m}}{R}}\, \sqrt{1 + \frac{mJ}{C^2} + \frac{J}{R}},$$
where $S(u, v; h)$ is the Kloosterman sum, $g = (R, m)$, $C = H\sqrt{R}$, $A = (\sum_{J < j \le 2J} |\gamma_j|^2)^{1/2}$ and $T = C / (\sqrt{\max(m, R^2/g)}\,\sqrt{\max(J, R)})$. This is the level-$R$ instance, at the cusps $\infty$ and $1$, of Corollary 5.5, display (5.20), of A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of $n^2+1$*, Forum Math. Pi 14 (2026), e8 (the numbering of the arXiv versions differs). There the exponent on $1 + T$ is $2\theta$, where $\lambda_1 \ge 1/4 - \theta^2$ bounds the exceptional eigenvalues: the Kim–Sarnak bound $\theta \le 7/64$ gives the exponent $7/32$, and Selberg's bound $\theta \le 1/4$ gives $1/2$. The theorem needs only the weaker exponent $1/2$ (`Goldbach.DS7.publishedKloostermanBound_sevenOver32_to_half` proves that the bound with $7/32$ implies the bound with $1/2$). The exponent on $(1 + |\tau|)$ and the choice of cusps belong to the derivation discussed next.

**Relation to the published statement.** The derivation of this instance from the published corollary is a paper argument, not a formal one, and it has been read by two referees. Its status is as follows.

- *Structural factors: compared with the published proof.* Taking level $R$, the cusps $\infty$ and $1$ and $Z = Y_J = 1$ in Pascadi's Corollary 5.5 gives the moduli $h\sqrt{R}$ with $(h, R) = 1$, the sum $S(m, sj\overline{R}; h)$, and the factors $C$, $T$, $A$ and the two square roots above. The fixed-index term of the hypothesis is $\sqrt{gm}/R$, which is what the proof of the corollary gives (its displays (5.23) and (5.27)). The journal's display (5.20) prints $\sqrt{g}/R$; that would be a stronger statement, and it is not used here.
- *Uniformity in $\tau$: a sketch.* The corollary is stated for a fixed smooth weight, with an implied constant that depends on finitely many of its derivatives. The hypothesis asks for the modulated weights $\omega(u)e(\tau u)$ with one constant $K(\omega, \varepsilon)$ and the factor $(1 + |\tau|)^7$. Counting the derivatives used in the published proof (four in one variable for Fourier inversion, two in the Bessel-transform estimates, for both signs) gives a loss of at most $(1 + |\tau|)^6$, which is why the exponent $7$ was chosen. This count has not been written out in full, with explicit finite-order estimates for each part of the spectrum.

Until the second point is written out, the accurate description of the level-2 theorem is: the exponent $19/150$ follows, with a Lean proof, from the displayed bound for sums of Kloosterman sums, and that bound is expected to follow from the published corollary by the argument just described.

## 4. The Key Results in Mathlib's Vocabulary

The statements above use a few project definitions (`sumFailures`, `classicalFailures`, `energy`, and others). For a reader who wants to check what a theorem says without trusting any definition of this repository, the key results are also stated with every project definition expanded, so that only Mathlib's notions appear.

- `lean/Goldbach/CanonicalStatements.lean` to `CanonicalStatements7.lean` (namespace `Goldbach.Canonical`): 62 restatements, each proved from the corresponding theorem of this repository by unfolding definitions. They do not import the proof of the Riemann hypothesis for Dirichlet $L$-functions; those that use it take it as an explicit argument `H : DirichletLZerosOnLine`.
- `lean/Goldbach/Unconditional/Canonical.lean` (namespace `Goldbach.Unconditional.Canonical`): the 58 of them that use it, with the argument discharged by the theorem `LFunction_eq_zero_re`. The four others (the unit-group criterion, the two parity statements and the dilution barrier) do not use it.
- `lean/Goldbach/CanonicalSanity.lean`: small checks that the expanded definitions mean what they should on concrete instances (for example, the exceptional set up to 100 is empty, and the energy of a two-point set).

For example, the main theorem reads, with no project definition:

```lean
theorem Goldbach.Unconditional.Canonical.goldbach_exceptional_classical_29_225 :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 4 X).filter (fun n =>
          Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ
```

and the theorem on powers of two:

```lean
theorem Goldbach.Unconditional.Canonical.linnik_four_powers_grh :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N
```

In the source of `Goldbach/Unconditional/Canonical.lean` each statement is written `type_of% (…)`, which makes it, by construction, the statement of the theorem of `Goldbach.Canonical` with the argument `H` removed; the displays above are what Lean reports for them. `scripts/axioms_canonical.lean` prints their axioms: the three standard ones for all 58.

The restatement of the level-2 theorem (`goldbach_exceptional_classical_19_150` and its dyadic form) has the bound for sums of Kloosterman sums written out as a premise, with the Kloosterman sum itself expanded.

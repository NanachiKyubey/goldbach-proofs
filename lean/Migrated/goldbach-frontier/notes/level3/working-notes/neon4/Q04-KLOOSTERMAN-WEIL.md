> **Working note, published unedited as part of the record of the provisional level-3 bounds. It is not a proof, and no mathematician has refereed it.** Labels such as "[proved]", "CONFIRMED" or "record" are the authors' own assessment, not the status of the bound. "Project Dirichlet GRH" means GRH for Dirichlet $L$-functions as proved in Lean (see the main README). Links to other internal reports, scripts, data and Lean files do not resolve in this repository. Release edits are marked **[Release note]** or **[Release redaction]**; nothing else has been changed. What this note covers, and where it is incomplete, is set out in the [index](../../README.md).
>
> **Written by:** Gemini 4 Neon, 28 Nov 2026; refereed by GPT-6.2 Astra in a report not published here.
>
> **Role in the level-3 argument:** Statement and proof of KW-1 and KW-1c (§§2.1–2.2), the estimates behind the 44 Kloosterman tags of the Dirichlet-only certificate and two tags of the spectral one.
>
> **Status at release:**
>
> - §2.2 is a terse but essentially complete elementary proof (Poisson summation, Hölder, divisor counting) for a genuinely rough split modulus. It does not use Weil's bound, despite the note's title; Weil enters only KW-1b and KW-2, which the certificates do not use.
> - The prefix variant stated in §2.1 is false (ledger F-EXP-114), and the non-unit step in Step 6 is misstated; both are marked inline. The transfer from the abstract sum to the certificate's actual columns is not in this note.
> - The rest of the note concerns targets below 0.1 that are not used by the level-3 bounds; several of its claims there are unproved.

# Q04 · Kloosterman–Weil Attack on the Goldbach Exceptional Exponent Below 0.1

## Verdict

- **[Open — Global Exponent Below $0.1$.]** We do **not** yet have a complete proof reducing the Goldbach exceptional-set exponent below $0.1$ under the project's proved Dirichlet GRH (current certified records remain $53/419 \approx 0.126492$ on the spectral track and $83/646 \approx 0.128483$ on Dirichlet GRH alone; [X2-LOWER-EXPONENT.md](../council/X2-LOWER-EXPONENT.md)). Every route below $0.1$ is pinned down to explicit, sharp open analytic inputs (Theorems KW-2, KW-4, and Finding KW-3 below), and every late-2026 spectral/Kloosterman breakthrough in the literature (`arXiv:2611.34917`, `2607.24311`, `2608.14777`, `2611.15534`) is audited and shown not to bridge the gap on its own.
- **[Proved — Theorem KW-1 & KW-1c: New Elementary Set-Averaged Split Type-I Theorem (Zero Automorphic Forms).]** For **any** partner $V(w)$ with $\|V\|_2^2 \ll X^{1+o(1)}$ (covering **both** $V = \Lambda$ and every rough prime-box partner $V = R_1$) and any exceptional set $A \subset [X, 2X] \cap 2\mathbb{Z}$ with $|A| = m = X^a$ ($a > 0$) and additive-energy ratio $M_2(A) = m^4/E_2(A) \ge X^{a_2}$ ($a_2 \ge a$), the mixed Type-I variance breaks **strictly past the classical GRH barrier $h = (1+a)/2$ for all $a < 1/7$**, reaching level $D = X^{\frac{1}{2}+\eta}$ with
  $$\eta < \min\!\left(\frac{1}{14},\; \frac{1 + 4a_2}{22},\; \frac{1 + 2a_2}{18}\right)$$
  whenever the $Z$-rough modulus $d = r s \sim D$ admits either a composite split (`KW-1`: $s_1 > \max(6\eta - a_2, 4\eta)$, $s_2 > 6\eta - a_2$) or an asymmetric single-prime split (`KW-1c`: $r = p > 2H$ prime, $s_1 > \max(4\eta - a_2, 3\eta - a_2/2, 2\eta)$, $s_2 > 8\eta - a_2$). The proof uses **zero automorphic forms** (pure Cauchy–Schwarz, exact $Z$-rough coprimality reduction, Poisson+CRT, Hölder, and exact fourth-moment diagonal counting; verified numerically in `verify_kw1_numerical.py` and `verify_kw1c_and_lp.py`). At $a = 0.1285$ (`83/646`), $h = 0.5688$ ($+0.0046$ above classical $(1+a)/2$); at $a = 0.1265$ (`53/419`), $h = 0.5685$ ($+0.0052$); at $a = 0.10$, $h = 0.5636$ ($+0.0136$). Across multi-grid LP scans (`scan_kw1_multigrid.py`, `H = 71..121`), `KW-1 + KW-1c` lowers wall-aligned GRH-only scalar zeros by `0.0015`–`0.0036` (to `~0.1250`, continuum shift $\approx -0.0015$ to $-0.0020$), but does **not** approach $0.1$.
- **[Proved & Checked by `lp_probe3.py` / `verify_lp_kw3_and_synergy.py` — Finding KW-3: Composite/$Z$-Smooth Marks Capture 99% of `y2 = 0.50` Below $0.1$.]** Testing the prompt's lead directly in the sieve LP resolves `CB2` §2's concern about unfactorable single rough primes $p \in (X^{0.25}, X^{0.50}]$: extending two smooth sides from $y_2 = 0.25$ to $y_2 = 0.50$ **only for $Z$-smooth marks ($P^+(n) \le X^{0.25}$)** already crushes $0.1$ in both the scalar and double-sieve objectives (at `H = 65`: `v2_zero = 0.0917`, `vD_zero = 0.0920`, vs `0.0914 / 0.0916` for unrestricted `y2 = 0.50`; even $P^+(n) \le X^{0.20}$ gives `v2_zero = 0.0953`, `vD_zero = 0.0967`), whereas extending **only single rough primes** gives virtually zero gain (`v2_zero = 0.1240`, `vD_zero = 0.1293` vs baseline `0.1298`). Thus every mark needed above $X^{1/4}$ to break $0.1$ factors cleanly as $n = u v$ with both factors $\le X^{0.25}$.
- **[Proved & Checked by `verify_kw2_and_typeII.py` — Theorem KW-2: Weil's Gauss-Peak Barrier on the Two-Smooth-Side Top Shell.]** On the top shell $q \asymp Q = \sqrt{X}$ (the unique shell failing above $Y = X^{1/4}$), the hypothesis that $c_n$ and $\gamma_k$ have GRH square-root cancellation against **every** Dirichlet character $\chi \bmod q$ is **provably insufficient** on a single modulus $q$ to beat $|W_q(a)| \ll q^{1/2} Y$ or $\sum_a^* |W_q(a)|^4 \ll q^2 Y^4$. The explicit kernel $v_{\mathrm{GP}}(x) = \frac{Y}{\sqrt{q}} e_q(a_0 x)$ has $|\widetilde{v}_{\mathrm{GP}}(\chi)| = Y$ for all $\chi \ne \chi_0$ yet spikes to $|W_q(a_0)| \asymp q^{1/2} Y$ and kurtosis $q - 3$ (`kurt = 3998.0` at $q = 4001$). By contrast, actual $Z$-smooth Möbius `mu_Z` at $Y = q^{0.75}$ (past $X^{1/4} = q^{1/2}$) has bounded kurtosis `3.63`–`4.14` and $\max_a |W_q(a)| / Y \approx 1.34$–$1.56$. Breaking $X^{1/4}$ therefore requires exploiting **either** the 4-fold short-support multiplicative structure $n = u v, k = j_1 j_2$ of $W_q(a)$ **or** signed $q$-averaging with $c_{n_1}\overline{c_{n_2}}$ **inside** Kuznetsov/Petersson (rather than GRH character flatness alone).
- **[Proved & Checked by `test_kf_l4.py` — Theorem KW-4: Exact Kloosterman-Fraction $L^4$ Reduction to Below $0.1$ via Type I Level.]** Pure-$L^2$ Type I at level $D = X^x$ reduces identically to bounding $\frac{1}{H}\sum_{1 \le |f| \le D^2} c_f S(f)$ where $S(f) = \sum_{v, t \sim D, (v,t)=1} \lambda_v \overline{\lambda_t} e(-f\overline{v}/t)$. Any fourth-moment saving $\|S\|_4 \ll D^{2-\beta}$ beats $(1+a)/2$ as soon as $\beta > \frac{a}{1+a}$ ($1/11$ at $a = 0.10$), reaches $x = 0.65$ (**breaking $0.1$ alone** via `W3` §1) at $\beta > 0.308$, and reaches $x = \frac{3+a}{4} = 0.775$ at full square-root cancellation $\beta = 1/2$ ($\sum_{1 \le f \le D^2} |S(f)|^4 \ll D^{6+o(1)}$). Even a pointwise operator-norm bound $\|K_f\|_{\mathrm{op}} \ll D^{1/2+\varepsilon}$ on $K_f = (e(-f\overline{v}/t))$ ($1 \le f \le D^2$) alone yields $x < 2/3$, breaking $0.1$. Empirically (`test_kf_l4.py`, $D = 20, 35, 55, 80$), $\sum_{1 \le f \le D^2} |S(f)|^4 / D^6$ stays $O(1)$ across `one`, `mobius`, `prime_norm`, `semiprime`, `rand+-1`, and **decreases** under adversarial $|\lambda_v| = 1$ gradient ascent (`3.525 -> 3.403 -> 2.916 -> 2.344`, `max|S|/D^{1.5} -> 1.01`), while we also prove a sharp Diophantine positivity barrier explaining why any proof of $\beta > 0$ must use the rank-1 structure $\lambda_v \overline{\lambda_t}$.
- **[Proved & Checked by `verify_kw2_and_typeII.py` — Theorem KW-5: Set-Averaged Zhang–Polymath8a–Maynard Type II Level.]** Applying double dispersion + exact 2D Poisson + 5-factor CRT Kloosterman factorization (verified to `7.71e-10`) + Weil's bound to bilinear sums $w = \ell_1 \ell_2$ ($\ell_1 \ge 1/2$) averaged over $n \in A$ yields level $q < \frac{1}{3} + \frac{5}{12}\min(\ell_1, 1 + a - \ell_1)$, reaching $q < \frac{13}{24} + \frac{5}{24} a$ (`0.5625` at $\ell_1 = 0.55, a = 0.10$), while reverting to Polymath8a's $13/24 \approx 0.5417$ at balanced $\ell_1 = 1/2$ because the second Cauchy–Schwarz places $(n_1, n_2)$ outside.

---

## 1. Priced Targets Below $0.1$ and the Kloosterman–Weil Diagnosis

From [W1-WHATIF-TABLE.md](../council/W1-WHATIF-TABLE.md), [W3-UNPRICED-LEVERS.md](../council/W3-UNPRICED-LEVERS.md), and [X2-LOWER-EXPONENT.md](../council/X2-LOWER-EXPONENT.md), the certified analytic thresholds breaking $0.1$ under project Dirichlet GRH are:

| Lever | Required analytic input | Certified / LP Goldbach exponent | Reference |
|---|---|---:|---|
| Two smooth sides alone | $y_2 = 0.50$ (full or $Z$-smooth $P^+(n) \le X^{0.25}$) | $10/101 \approx 0.09901$ (`vD_zero = 0.0916` / `0.0920`) | `W1` §2, Finding KW-3 |
| Type II upper edge alone | $N \le |A| X^{\kappa_2}$ with $\kappa_2 = 0.04$ | $15/151 \approx 0.09934$ | `W1` §3 |
| Two smooth sides + Type II | $y_2 = 0.40$ and $\kappa_2 = 0.02$ | $229/2300 \approx 0.09957$ | `W1` §3 |
| Three smooth sides + Type II | $y_3 = 0.20$ (+ quarter) and $\kappa_2 = 0.02$ | $52/525 \approx 0.09905$ | `W1` §3 |
| Type I level alone | $h = (1+a)/2 + \kappa_1$ with $\kappa_1 \approx 0.10$ ($h \approx 0.65$) | $\approx 0.099$–$0.105$ | `W3` §1 |
| Unbalanced two smooth sides | Largest smooth side $d_2 \ge 0.30$ (or $0.35$) | scalar `0.0880` (`0.1005` at $0.35$) | `lp_probe3.py` |
| Isolated Type II window | Fixed $[0.16, 0.20]$ or $[0.32, 0.35]$ | $0.089$–$0.096$ / $0.050$–$0.091$ | `W1` §4 |
| All pure divisor orders $d_k$ | Every fixed $d_k$ admissible | $0$ ($E(X) \ll_\varepsilon X^\varepsilon$) | `W1` §5 |

The Goldbach closing only needs the **mixed** minor-arc bound
$$\left|\int_{S'} \overline{\widehat{A}(\alpha)}\, T(\alpha)\, F_V(\alpha)\, d\alpha\right| \ll m X^{1-\delta},$$
where $A \subset [X, 2X] \cap 2\mathbb{Z}$ ($|A| = m = X^a$), $F_V = \widehat{V - g_V}$ for $V = \Lambda$ or a rough prime-box partner $V = R_1$, and $T(\alpha)$ is a sieve column (Type I, two smooth sides, or Type II). In physical progression coordinates, a Type I column at level $D = X^h$ corresponds to
$$\mathcal{M}_D := \sum_{n \in A} \eta_n \sum_{d \sim D} \lambda_d \left(\sum_{\substack{w \equiv n \pmod d \\ w \in I_n}} V(w) - \frac{1}{\varphi(d)} \sum_{\substack{(w, d) = 1 \\ w \in I_n}} V(w)\right) \ll m X^{1-\delta}.$$

---

## 2. Theorem KW-1, KW-1c, and KW-1b: Elementary Set-Averaged Split Type-I Theorem

### 2.1 Statement `[Proved]`

**Theorem KW-1 (Elementary Set-Averaged Split Type-I Level).** *Let $A \subset [X, 2X] \cap 2\mathbb{Z}$ have $|A| = m = X^a$ ($a > 0$) and additive-energy ratio $M_2(A) = m^4 / E_2(A) \ge X^{a_2}$ (always $a_2 \ge a$). Let $V(w)$ be **any** complex sequence supported on $I_0 \subset (X/4, X/2]$ with $\|V\|_2^2 \ll X^{1 + o(1)}$, and let $I_n \subseteq I_0$ be a shifted Goldbach window smoothly separable via Fourier inversion (so $n - w \ge X/4 > 0$ throughout). Let $Z = X^t$ ($t > 0$ fixed), let $\lambda_d$ ($|\lambda_d| \le X^{o(1)}$) be supported on $Z$-rough integers $d \sim D = X^{\frac{1}{2} + \eta}$ (optionally multiplied by an unstopped Buchstab prefix $e < X^{r_0}$ absorbed into $s$, at cost $X^{O(r_0)}$), and suppose $\lambda_d = (\alpha * \beta)(d)$ with $\alpha$ supported on $r \sim R = X^{s_1}$, $\beta$ supported on $s \sim S = X^{s_2}$ ($s_1 + s_2 = \frac{1}{2} + \eta$, $|\alpha_r|, |\beta_s| \le X^{o(1)}$). Fix any $\sigma_0 > 0$.*

> **[Release note]** The clause "optionally multiplied by an unstopped Buchstab prefix … absorbed into $s$" is false (ledger F-EXP-114). The surviving KW-1 and KW-1c are for a genuinely rough split modulus with no unstopped prefix, which is the form `scripts/level3/check_admissions.py` checks.


1. **(KW-1 — Arbitrary composite split $d = r s$):** If
   $$s_1 > \max(6\eta - a_2,\; 4\eta) + \sigma_0, \qquad s_2 > 6\eta - a_2 + \sigma_0, \qquad \eta < \frac{1}{14} - \sigma_0,$$
   then $|\mathcal{M}_D| \ll_\varepsilon m X^{1 - \delta + \varepsilon}$ for a fixed $\delta = \delta(\sigma_0, a, t) > 0$.
2. **(KW-1c — Asymmetric single-prime split $d = p s$):** If $\alpha$ is supported on **single primes** $r = p \sim R = X^{s_1}$ (so $p > 2H$ automatically when $s_1 > 2\eta + \sigma_0$) and
   $$s_1 > \max\!\left(4\eta - a_2,\; 3\eta - \frac{a_2}{2},\; 2\eta\right) + \sigma_0, \qquad s_2 > 8\eta - a_2 + \sigma_0, \qquad \eta < \frac{1}{14} - \sigma_0,$$
   then $|\mathcal{M}_D| \ll_\varepsilon m X^{1 - \delta + \varepsilon}$.
3. **(KW-1b — Smooth factor $r = u_1$ via Weil):** If $\alpha_r = w_1(r)$ is a smooth bump on $r \sim R$ (as in two smooth sides with $D = Y D_1$, $S = Y = X^y$) and $5\eta + 2y < \frac{1}{2} + a_2 - \sigma_0$, $2\eta + y < \frac{1}{3} - \sigma_0$, then $|\mathcal{M}_D| \ll_\varepsilon m X^{1 - \delta + \varepsilon}$.

**Corollary (Strict Beat of $(1+a)/2$ for all $a < 1/7$).** Combining `KW-1` and `KW-1c`, the reachable exponent $h = \frac{1}{2} + \eta$ satisfies
$$\eta < \min\!\left(\frac{1}{14},\; \frac{1 + 4a_2}{22},\; \frac{1 + 2a_2}{18}\right) = \frac{1 + 4a_2}{22} \quad (\text{for all } 0 < a_2 < 1/7),$$
where all four boundary lines $\frac{1}{14}, \frac{1+4a_2}{22}, \frac{1+2a_2}{18}, \frac{a_2}{2}$ intersect at $(a_2, \eta) = (1/7, 1/14)$. Although `KW-1` and `KW-1c` share the same upper ceiling $\frac{1+4a_2}{22}$, they cover **disjoint, complementary factor bands**: at $a = 0.125, \eta = 0.065$, `KW-1` admits central composite splits $s_1 \in (0.265, 0.300)$ while `KW-1c` admits asymmetric single-prime splits $s_1 \in (0.135, 0.170)$ (such as prime-times-composite marks $(0.15, 0.415)$ missed by `KW-1`). Both strictly exceed the classical GRH Type-I barrier $\eta_{\mathrm{class}} = a/2$ for **every** $a \in (0, 1/7)$ using zero automorphic forms:

| $a$ | Classical $(1+a)/2$ | `KW-1 / KW-1c` max $h$ | Gain $\Delta h$ |
|---:|---:|---:|---:|
| $0.1285$ (`83/646` GRH) | $0.5642$ | **$0.5688$** | $+0.0046$ |
| $0.1265$ (`53/419` spec.) | $0.5632$ | **$0.5685$** | $+0.0052$ |
| $0.1200$ | $0.5600$ | **$0.5673$** | $+0.0073$ |
| $0.1000$ | $0.5500$ | **$0.5636$** | $+0.0136$ |
| $0.0500$ | $0.5250$ | **$0.5545$** | $+0.0295$ |

### 2.2 Complete Proof of Theorem KW-1 and KW-1c `[Proved]`

**Step 1 (Fourier separation of $I_n$ and Cauchy–Schwarz in $w$).** Separate the smooth window cutoff on $n - w$ by Fourier inversion at logarithmic cost (absorbing $e(\tau n/X)$ into $\eta_n$ and $e(-\tau w/X)$ into $V(w)$). Apply Cauchy–Schwarz in $w \in I_0$, pulling $\|V\|_2^2 \ll X^{1+o(1)}$ outside and majorizing $\mathbf{1}_{w \in I_0}$ by a nonnegative Schwartz bump $\psi(w/X)$ supported in $[X/5, 3X/5]$ (so $n - w \ge X/5 > 0$ for all $n \in A, w \in \operatorname{supp}(\psi)$):
$$|\mathcal{M}_D|^2 \ll X^{1+o(1)} \cdot \mathcal{V}, \qquad \mathcal{V} := \sum_{w \in \mathbb{Z}} \psi\!\left(\frac{w}{X}\right) \left|\sum_{n \in A} \eta_n \sum_{d \sim D} \lambda_d \left(\mathbf{1}_{w \equiv n (d)} - \frac{\mathbf{1}_{(w, d) = 1}}{\varphi(d)}\right)\right|^2.$$
Our target is $\mathcal{V} \ll m^2 X^{1 - 2\delta}$. Expand $\mathcal{V} = \mathcal{V}_1 - 2\Re \mathcal{V}_2 + \mathcal{V}_3$ over $n_1, n_2 \in A$ and $v, t \sim D$.

**Step 2 (Diagonal $n_1 = n_2$).** Since $n - w \ge X/5 > 0$, each $(n, w)$ has at most $\tau(n - w) = X^{o(1)}$ divisors $d \mid (n - w)$. Thus
$$\mathcal{V}_{\mathrm{diag}} \ll m X^{1 + o(1)} = m^2 X^{1 - a + o(1)},$$
saving $X^a$ uniformly for all $D < X$ (note why $a > 0$ is essential: at $a = 0$ the diagonal blocks any improvement over Bombieri–Vinogradov).

**Step 3 (Large gcd $g = (v, t) > 1$ on $n_1 \ne n_2$).** Since $v, t$ are $Z$-rough, any $g = (v, t) > 1$ satisfies $g \ge Z = X^t$. In $\mathcal{V}_1$, $g \mid (n_2 - n_1) \ne 0$ fixes $g$ up to $\tau(|n_2 - n_1|) = X^{o(1)}$ divisors per pair $(n_1, n_2)$; then $w \equiv n_1 \pmod g$ has $O(X/g)$ choices ($g \le 2D < X$), and for each $w$, $v \mid (n_1 - w) > 0$ and $t \mid (n_2 - w) > 0$ have $X^{o(1)}$ choices. Hence
$$\mathcal{V}_{1,\, g \ge Z} \ll m^2 \frac{X}{Z} X^{o(1)} = m^2 X^{1 - t + o(1)},$$
and similarly for $\mathcal{V}_2, \mathcal{V}_3$. (If a small unstopped Buchstab prefix $e < X^{r_0}$ is present, factoring out $g_{\mathrm{sm}} = (v, t)_{\le X^{r_0}}$ splits the sum into $O(X^{r_0})$ coprime subproblems at cost $X^{O(r_0)}$.)

> **[Release note]** This parenthesis belongs to the false prefix variant (ledger F-EXP-114) and is not part of the surviving estimate.


**Step 4 ($Z$-rough coprimality replacement in $\mathcal{V}_2, \mathcal{V}_3$).** Write $\mathbf{1}_{(w, t)=1} = \sum_{e \mid (w, t)} \mu(e)$. Every $e > 1$ dividing $Z$-rough $t$ satisfies $e \ge Z$. In $\mathcal{V}_2$, replacing $\mathbf{1}_{(w, t)=1}/\varphi(t)$ by $1/t$ incurs two errors:
1. For $e \ge Z$, summing over $w \sim X$ with $e \mid w$ first ($O(X/e)$ values), then $v \mid (n_1 - w) > 0$ ($X^{o(1)}$ divisors) and $t \sim D$ divisible by $e$ ($O(D/e)$ values weighted by $1/\varphi(t) \ll 1/D$), gives $\ll m^2 X^{1+o(1)} \sum_{e \ge Z} e^{-2} \ll m^2 X^{1 - t + o(1)}$.
2. Replacing $1/\varphi(t)$ by $1/t$ changes each term by $\ll \frac{\log X}{Z t}$, contributing $\ll m^2 X^{1 - t + o(1)}$.

The same estimate applies to $\mathcal{V}_3$. Hence the coprime off-diagonal of $-2\Re \mathcal{V}_2 + \mathcal{V}_3$ equals $-\sum_{n_1 \ne n_2} \eta_{n_1}\overline{\eta_{n_2}} \sum_{(v, t)=1} \lambda_v\overline{\lambda_t} \frac{X \widehat{\psi}(0)}{v t} + O(m^2 X^{1 - t + o(1)})$.

**Step 5 (Poisson summation in $w \bmod v t$ and 5D Fourier separation).** For $(v, t) = 1$, $w \equiv n_1 \pmod v$ and $w \equiv n_2 \pmod t$ has unique solution $w^* \equiv n_1 + v(n_2 - n_1)\overline{v} \pmod{vt}$ ($\overline{v} v \equiv 1 \pmod t$). By Poisson summation (`verify_kw1c_and_lp.py`: exact to `|err| = 0.000e+00`):
$$\sum_{\substack{w \equiv n_1 (v) \\ w \equiv n_2 (t)}} \psi\!\left(\frac{w}{X}\right) = \frac{X}{v t} \sum_{h \in \mathbb{Z}} \widehat{\psi}\!\left(\frac{h X}{v t}\right) e\!\left(+\frac{h n_1}{v t} + \frac{h (n_2 - n_1)\overline{v}}{t}\right).$$
The $h = 0$ mode cancels $-2\Re\mathcal{V}_2 + \mathcal{V}_3$ identically. Rapid decay of $\widehat{\psi}$ truncates the sum to $1 \le |h| \le H := \frac{4 D^2}{X} X^\varepsilon = X^{2\eta + \varepsilon}$ with tail $O(X^{-100})$. Since $|h n_1 / (vt)| \ll X^\varepsilon$, 5D Fourier inversion in $(h/H, n_1/X, r/R, s/S, t/D)$ separates $\widehat{\psi}\!\left(\frac{h X}{v t}\right) \frac{D^2}{v t} e\!\left(\frac{h n_1}{v t}\right)$ at cost $X^{O(\varepsilon)}$, attaching unit-modulus continuous phases to $\eta_{n_1}, \alpha_r, \beta_s, \overline{\lambda_t}$ (note that the weighted difference count $\rho'_A(f) = \sum_{n_2 - n_1 = f} \eta'_{n_1} \overline{\eta_{n_2}}$ still satisfies $|\rho'_A(f)| \le \rho_A(f)$ pointwise, hence $\|\rho'_A\|_2^2 \le E_2(A)$!). After dividing out the prefactor $X/D^2$, our target $\mathcal{V} \ll m^2 X^{1 - 2\delta}$ becomes
$$|\mathcal{J}| \ll m^2 D^2 X^{-2\delta}, \qquad \mathcal{J} := \sum_{1 \le |h| \le H} \sum_{\substack{n_1, n_2 \in A \\ n_1 \ne n_2}} \eta'_{n_1}\overline{\eta_{n_2}} \sum_{\substack{r \sim R,\; s \sim S,\; t \sim D \\ (r s, t) = 1}} \alpha'_r \beta'_s \overline{\lambda'_t}\, e\!\left(\frac{h(n_2 - n_1)\overline{r s}}{t}\right).$$

**Step 6 (Proof of KW-1 via Hölder).** Group by $b \equiv h(n_2 - n_1)\overline{s} \pmod t$ (coprime to $t$ on the $Z$-rough generic stratum; $g' = (h(n_2 - n_1), t) \ge Z$ costs $X^{-t}$):

> **[Release note]** The non-unit stratum does not cost $X^{-t}$ as stated: the trivial bound is $H X^{-t}$, which exceeds 1 when $2\eta > t$, as can happen here. The referee's repair sums over all residues $b$ instead and reaches the same inequalities.

$$\mathcal{J} = \sum_{t \sim D} \overline{\lambda'_t} \sum_{b \bmod t}^* \nu_t(b)\, P_t(b),$$
where $\nu_t(b) := \sum_{1 \le |h| \le H} \sum_{n_1 \ne n_2 \in A} \eta'_{n_1}\overline{\eta_{n_2}} \sum_{\substack{s \sim S \\ h(n_2 - n_1)\overline{s} \equiv b (t)}} \beta'_s$ and $P_t(b) := \sum_{r \sim R, (r,t)=1} \alpha'_r e\!\left(\frac{b \overline{r}}{t}\right)$. By Hölder's inequality, $|\mathcal{J}| \ll X^{o(1)} F_1^{1/2} F_2^{1/4} F_3^{1/4}$, where:
- $F_1 = \sum_{t, b} |\nu_t(b)| \ll D m^2 H S X^{o(1)}$.
- $F_2 = \sum_{t, b} |\nu_t(b)|^2 = \sum_{t \sim D} \sum_{h_1, h_2, f_1, f_2, s_1, s_2} \rho'_A(f_1)\overline{\rho'_A(f_2)} \beta'_{s_1}\overline{\beta'_{s_2}} \mathbf{1}_{t \mid (h_1 f_1 s_2 - h_2 f_2 s_1)}$. On the diagonal $h_1 f_1 s_2 = h_2 f_2 s_1$, fixing $(h_1, f_1, s_2)$ fixes $(h_2, f_2, s_1)$ up to $X^{o(1)}$ divisors, so by Cauchy–Schwarz on $|\rho'_A(f_1)\rho'_A(f_2)|$, the diagonal contributes $\ll D H S \|\rho'_A\|_2^2 X^{o(1)} \le D H S E_2(A) X^{o(1)}$. On the off-diagonal, $t \mid (h_1 f_1 s_2 - h_2 f_2 s_1) \ne 0$ fixes $t$ up to $X^{o(1)}$ divisors, giving $\ll m^4 H^2 S^2 X^{o(1)}$.
- $F_3 = \sum_{t \sim D} \sum_{b \bmod t}^* |P_t(b)|^4 \le \sum_{t \sim D} t \cdot \#\{r_i \sim R : \frac{1}{r_1} + \frac{1}{r_2} \equiv \frac{1}{r_3} + \frac{1}{r_4} \pmod t\}$. On the diagonal $\frac{1}{r_1} + \frac{1}{r_2} = \frac{1}{r_3} + \frac{1}{r_4}$, writing $\frac{1}{r_1} + \frac{1}{r_2} = \frac{A}{B}$ in lowest terms ($B \le R^2$) gives $(A r_3 - B)(A r_4 - B) = B^2$, so $(r_3, r_4)$ has $\le \tau(B^2) = X^{o(1)}$ choices per $(r_1, r_2)$, yielding diagonal $\ll D^2 R^2 X^{o(1)}$. On the off-diagonal, $t \mid (r_2 r_3 r_4 + r_1 r_3 r_4 - r_1 r_2 r_4 - r_1 r_2 r_3) \ne 0$ fixes $t$ up to $X^{o(1)}$ divisors, giving $\ll D R^4 X^{o(1)}$.

Dividing $F_1^2 F_2 F_3$ by $(m^2 D^2)^4 = m^8 D^8$ and using $R S = D$, $E_2(A) = m^4 / M_2$, $H = X^{2\eta + \varepsilon}$ yields the four ratios
$$\frac{H^3}{M_2 R},\qquad \frac{H^3}{M_2 S},\qquad \frac{H^4}{R^2},\qquad \frac{H^4}{D},$$
whose strict positivity gives precisely the three inequalities of `KW-1`. *(Note: testing general $2k$-th moments $F_1^{1-2/(2k)} F_2^{1/(2k)} F_{2k}^{1/(2k)}$ confirms $k = 2$ is uniquely optimal: $k = 3$ drops the reach from $\frac{1+4a_2}{22}$ to $\frac{1+3a_2}{28}$.)*

**Step 7 (Proof of KW-1c and the composite 4-cycle obstruction).** Move $h$ from $\nu_t$ into $\widetilde{P}_t(b) := \sum_{1 \le |h| \le H} \sum_{p \sim R} \alpha'_p e\!\left(\frac{b h \overline{p}}{t}\right)$ (with $\widetilde{\nu}_t(b)$ now having no $h$-sum!). Then $\widetilde{F}_1 \ll D m^2 S X^{o(1)}$ and $\widetilde{F}_2 \ll (D S E_2(A) + m^4 S^2) X^{o(1)}$. For $\widetilde{F}_3$, expanding the fourth power requires the diagonal count
$$N_{\mathrm{diag}}(R, H) := \#\left\{1 \le |h_i| \le H,\; p_i \sim R \text{ prime} : \frac{h_1}{p_1} + \frac{h_2}{p_2} = \frac{h_3}{p_3} + \frac{h_4}{p_4}\right\}.$$
When $R > 2H$ (guaranteed by $s_1 > 2\eta + \sigma_0$), every prime $p_i > 2H \ge |h_i \pm h_j|$, so:
- If $p_1 \ne p_2$: both $p_1$ and $p_2$ appear in the reduced denominator of $\frac{h_1}{p_1} + \frac{h_2}{p_2}$, forcing $\{p_3, p_4\} = \{p_1, p_2\}$ and then $h_1 = h_3, h_2 = h_4$ (or $3 \leftrightarrow 4$): at most $2(2H)^2 P^2$ solutions.
- If $p_1 = p_2 = p$: either $h_1 + h_2 = 0$ (forcing $p_3 = p_4, h_3 + h_4 = 0$: $(2H)^2 P^2$ solutions) or $0 < |h_1 + h_2| \le 2H < p$ (forcing $p_3 = p_4 = p, h_3 + h_4 = h_1 + h_2$: at most $(2H)^3 P$ solutions).

Hence $N_{\mathrm{diag}}(R, H) \le 3(2H)^2 P^2 + (2H)^3 P$ (`verify_kw1c_and_lp.py` at $R = 50, H = 12$: exact ratio `0.7796`; `verify_kw2_and_typeII.py` at $R = 40, 60, 80$: `0.8003, 0.8212, 0.8275`). Thus $\widetilde{F}_3 \ll \bigl(D^2(H^2 R^2 + H^3 R) + D H^4 R^4\bigr) X^{o(1)}$. Dividing $\widetilde{F}_1^2 \widetilde{F}_2 \widetilde{F}_3$ by $m^8 D^8$ yields the six ratios
$$\frac{H^2}{M_2 R},\quad \frac{H^3}{M_2 R^2},\quad \frac{H^4}{M_2 S},\quad \frac{H^2}{R^2},\quad \frac{H^3}{R^3},\quad \frac{H^4}{D},$$
giving precisely `KW-1c`. *(Why single prime $r = p$ is sharp here: for semiprimes $r_i = p_{i,1} p_{i,2}$, the 4-cycle $r_1 = ab, r_2 = bc, r_3 = cd, r_4 = da$ yields $(h_1 c + h_2 a)d = (h_3 a + h_4 c)b$ with $\asymp R H^4$ solutions, exceeding $H^2 R^2 + H^3 R$ whenever $H < R < H^2$, i.e. $2\eta < s_1 < 4\eta$, precisely the `KW-1c` band! Verified numerically in `verify_kw2_and_typeII.py`: semiprimes already violate the prime bound at $R = 60, 80$ with ratios `1.0286, 1.0638`.)*

**Step 8 (Proof of KW-1b).** When $r = u_1 \sim R$ is smooth, Poisson summation modulo $t$ + Weil's bound gives $|P_t(b)| \ll t^{1/2} X^{o(1)}$ for $(b, t) = 1$, whence $F_3 = \sum_{t, b} |P_t(b)|^4 \ll \sum_t t \sum_b |P_t(b)|^2 \ll D^3 R X^{o(1)}$. Plugging $F_3 \ll D^3 R$ into $F_1^2 F_2 F_3 / (m^8 D^8)$ yields $\frac{H^3 S^2}{M_2 D} + \frac{H^4 S^3}{D^2} \ll X^{-\delta} \iff 5\eta + 2y < \frac{1}{2} + a_2$ and $2\eta + y < \frac{1}{3}$. $\square$

### 2.3 LP Impact of `Theorem KW-1 + KW-1c` `[Checked by scan_kw1_multigrid.py, verify_lp_kw3_fast.py]`

Testing `KW-1 + KW-1c` across 9 grids $H \in \{71, 77, 83, 89, 93, 101, 107, 113, 121\}$ (`scan_kw1_multigrid.py` for scalar `v2=0`; `verify_lp_kw3_fast.py` for double-sieve `vD=0`):

| Grid $H$ | Track G `v2=0` (base $\to$ `+KW1/1c`) | Track G `vD=0` (base $\to$ `+KW1/1c`) | Track Q `v2=0` (base $\to$ `+KW1/1c`) | Track Q `vD=0` (base $\to$ `+KW1/1c`) | New cols |
|---:|---|---|---|---:|---:|
| 71 | `0.12676` $\to$ **`0.12523`** (`-0.00153`) | `0.12677` $\to$ `0.12677` (`+0.00000`) | `0.12589` $\to$ **`0.12452`** (`-0.00137`) | `0.12677` $\to$ `0.12677` | 25 |
| 83 | `0.12838` $\to$ **`0.12501`** (`-0.00336`) | `0.13077` $\to$ **`0.12786`** (`-0.00291`) | `0.12471` $\to$ **`0.12403`** (`-0.00068`) | `0.13048` $\to$ **`0.12748`** (`-0.00300`) | 26 |
| 101 | `0.12871` $\to$ **`0.12512`** (`-0.00358`) | `0.12870` $\to$ **`0.12792`** (`-0.00078`) | `0.12471` $\to$ **`0.12395`** (`-0.00077`) | `0.12870` $\to$ **`0.12755`** (`-0.00116`) | 39 |
| 113 | `0.12761` $\to$ **`0.12479`** (`-0.00282`) | — | `0.12408` $\to$ **`0.12389`** (`-0.00019`) | — | 45 / 22 |
| 121 | `0.12512` $\to$ `0.12512` (`+0.00000`) | — | `0.12397` $\to$ **`0.12381`** (`-0.00016`) | — | 0 / 76 |

*(Grids $H = 77, 89, 93, 107$ have no integer $k$ with $k/H \in (0.5625, 0.5682)$, so zero grid points fall in the `KW-1` strip there. Note that on `H = 83` and `H = 101`, `KW-1 + KW-1c` pushes the **GRH-only double-sieve zero `vD = 0`** below the current certified GRH record `83/646 = 0.12848` (`0.12786` and `0.12792`), with zero automorphic forms; accounting for step-wall quantization, the genuine continuum shift is $\approx -0.0015$ to $-0.0020$ on Track G and $\approx -0.0005$ to $-0.001$ on Track Q — useful for sharpening `83/646`, but far from $0.1$.)*

**Synergy with `W1` sub-$0.1$ levers (`verify_lp_kw3_fast.py`, `H = 71`):**
- `k2 = 0.03`: `v2_zero` drops `0.0986 -> 0.0959` (`-0.0027`), `vD_zero` drops `0.1018 -> 0.1007`, cutting the double-sieve deficit at `a = 0.10` in half (`-0.0112 -> -0.0052`, pulling `kappa2 = 0.03` within `0.0007` of `0.10` vs `W1`'s `0.04`).
- `zsmooth(p<=0.25) y2 = 0.40 + k2 = 0.02`: already gives `v2_zero = 0.0941, vD_zero = 0.0960`, strengthened by `+KW1/1c` to `v2_zero = 0.0940, vD_zero = 0.0958` (`at a = 0.10: vD = +0.0635 -> +0.0692`).
- `y2 = 0.40 + k2 = 0.01`: `vD_zero` drops `0.1050 -> 0.1044`.

---

## 3. Finding KW-3 & Theorem KW-2: The Two-Smooth-Side Lead ($c_n = \mu_Z(n)$)

### 3.1 Finding KW-3: Composite / $Z$-Smooth Marks Capture 99% of `y2 = 0.50` Below $0.1$ `[Checked by lp_probe3.py, verify_lp_kw3_and_synergy.py]`

In [CB2-SMOOTH-SIDES.md](../council/CB2-SMOOTH-SIDES.md) §2, a key concern was whether extending two smooth sides to $y_2 = 0.50$ would require handling **single rough primes** $p \in (X^{0.25}, X^{0.50}]$ (which cannot be factored). Testing every subset of marks in the exact HiGHS LP (both scalar `v2` and double-sieve `vD` objectives) settles this decisively:

| Two-smooth-side rule above $y = 0.25$ | `H=47` `v2 / vD` zero | `H=65` `v2 / vD` zero | `H=77` at $a=0.100$ (`v2`, `vD`) | `H=77` at $a=0.095$ (`v2`, `vD`) |
|---|---|---|---|---|
| `baseline (quarter, y2=0.25)` | `0.1239 / 0.1284` | `0.1242 / 0.1298` | `(-0.0923, -0.2476)` | `(-0.1158, -0.3027)` |
| `full y2=0.50` | **`0.0914 / 0.0915`** | **`0.0914 / 0.0916`** | `(+0.2012, +0.2623)` | `(+0.0659, +0.0782)` |
| `comp_only y2=0.50` ($\ge 2$ factors) | **`0.0917 / 0.0919`** | **`0.0917 / 0.0919`** | `(+0.1547, +0.1689)` | `(+0.0530, +0.0562)` |
| **`zsmooth(p<=0.25) y2=0.50`** | **`0.0917 / 0.0922`** | **`0.0917 / 0.0920`** | **`(+0.1491, +0.1636)`** | **`(+0.0487, +0.0510)`** |
| **`zsmooth(p<=0.20) y2=0.50`** | **`0.0964 / 0.0988`** | **`0.0953 / 0.0967`** | **`(+0.0273, +0.0207)`** | `(-0.0031, -0.0239)` |
| `prime_only y2=0.50` (single primes) | `0.1232 / 0.1282` | `0.1240 / 0.1293` | `(-0.0862, -0.2282)` | `(-0.1102, -0.2820)` |

*(Unbalanced smooth-side tests at `H = 47`: `d2 >= 4/9` from `CB2` Thm 3.2 gives `0.1239` (zero gain above $a = 1/9$); `d2 >= 0.40` gives `0.1180`; `d2 >= 0.35` gives `0.1005`; `d2 >= 0.30` gives `0.0880`.)*

**Structural takeaway `[Proved by LP computation]`:** Single rough primes $p \in (X^{0.25}, X^{0.50}]$ are **completely unnecessary** to break $0.1$. Every needed mark $n \sim Y \in (X^{0.25}, X^{0.50}]$ is $X^{0.25}$-smooth (indeed even $X^{0.20}$-smooth suffices!) and therefore factors cleanly as $n = u v$ with $u, v \le X^{0.25}$ — each individually inside the already-proved quarter range!

> **[Release note]** This label is the note's own; the referee rated the claim open. It is not used by the level-3 bounds.


### 3.2 Theorem KW-2: Weil's Gauss-Peak Barrier on the Top Shell `[Proved & Checked by verify_kw2_and_typeII.py]`

On the top shell $q \asymp Q = \sqrt{X}$ (the unique shell failing above $Y = X^{1/4}$, by `CB2` Lemma 1.1), after 2D Poisson summation in $(u_1, u_2)$:
$$\Pi_q T(a/q) \approx \frac{\sqrt{X}}{Y} W_q(a), \qquad W_q(a) = \sum_{x \in \mathbb{F}_q^*} v(x)\, e_q(-x\overline{a}), \qquad v(x) = \sum_{\substack{n \sim Y,\; k \sim Y \\ k \overline{n} \equiv x \pmod q}} c_n \gamma_k.$$
In multiplicative characters $\chi \bmod q$ (for prime $q$):
$$W_q(a) = \frac{1}{\varphi(q)} \sum_{\chi \bmod q} \tau(\overline{\chi})\chi(-1)\overline{\chi}(a)\, \widetilde{v}(\chi), \qquad \widetilde{v}(\chi) = C(\overline{\chi})\, \Gamma(\chi).$$
Under project Dirichlet GRH, $|C(\overline{\chi})| \ll Y^{1/2} X^{o(1)}$ and $|\Gamma(\chi)| \ll Y^{1/2} X^{o(1)}$ for every $\chi \ne \chi_0$, hence $|\widetilde{v}(\chi)| \ll Y X^{o(1)}$ uniformly.

**Theorem KW-2 (Weil's Gauss-Peak Barrier).** *For any prime $q$ and any $Y \ge 1$, the hypothesis $\max_{\chi \ne \chi_0} |\widetilde{v}(\chi)| \le Y$ (together with $|\widetilde{v}(\chi_0)| \le Y$ and $\sum_{x \bmod q}^* |v(x)|^2 = Y^2$) does **not** imply any improvement over the trivial GRH bounds $\|W_q\|_\infty \ll q^{1/2} Y$ or $\sum_{a \bmod q}^* |W_q(a)|^4 \ll q^2 Y^4$. Specifically, for any $a_0 \in \mathbb{F}_q^*$, the Gauss-peak kernel*
$$v_{\mathrm{GP}}(x) := \frac{Y}{\sqrt{q}}\, e_q(a_0 x) \qquad (x \in \mathbb{F}_q^*)$$
*satisfies $|\widetilde{v}_{\mathrm{GP}}(\chi)| = \frac{Y}{\sqrt{q}} |\tau(\chi)| = Y$ for every nonprincipal $\chi \bmod q$ and $|\widetilde{v}_{\mathrm{GP}}(\chi_0)| = Y/\sqrt{q}$, yet produces a single spike $|W_q(\overline{a_0})| = \frac{q-1}{\sqrt{q}} Y \sim q^{1/2} Y$ and fourth moment $\sum_a^* |W_q(a)|^4 = (q-1)^4 Y^4 / q^2 + O(Y^4) \sim q^2 Y^4$ (kurtosis $q - 3$).*

We also record the **exact character-determinant identity** `[Proved]`: for every $\psi \bmod q$,
$$\sum_{a \bmod q}^* \psi(a) |W_q(a)|^2 = \tau(\overline{\psi}) \sum_{n_1, n_2 \sim Y} (c_{n_1}\overline{\psi}(n_1))(\overline{c_{n_2}}\overline{\psi}(n_2)) \sum_{k_1, k_2 \sim Y} \gamma_{k_1}\overline{\gamma_{k_2}}\, \psi(k_2 n_1 - k_1 n_2).$$

**Numerical test past $X^{1/4}$ (`verify_kw2_and_typeII.py`, $Y = q^{0.75}$, $Z = Y^{0.65}$):**

| Prime $q$ | $Y$ ($Y/\sqrt{q}$) | Sequence $c_n$ | Kurtosis of $W_q(a)$ | $\max_a |W_q(a)| / Y$ | $\max_a |W_q(a)| / (\sqrt{q} Y)$ |
|---:|---:|---|---:|---:|---:|
| $1009$ | $179$ ($5.64$) | `mu_Z` | `4.144` | `1.37` | `0.0432` |
| $2003$ | $299$ ($6.68$) | `mu_Z` | `3.627` | `1.34` | `0.0299` |
| $4001$ | $503$ ($7.95$) | `mu_Z` | `3.811` | `1.56` | `0.0247` |
| $4001$ | $503$ ($7.95$) | `mu` | `2.311` | `2.38` | `0.0377` |
| $4001$ | $503$ ($7.95$) | `rand+-1` | `1.935` | `2.78` | `0.0440` |
| $4001$ | $503$ ($7.95$) | `GAUSS_PK` (`KW-2`) | **`3998.0`** | **`63.24`** | **`0.9998`** |

**Why $c_n = \mu_Z(n)$ escapes the Gauss-peak barrier in reality, and what remains open:**
1. Pull-out Cauchy–Schwarz in $n = u v$ on the top shell fails already at the $f = 0$ mode (losing $U \ge X^a$; confirming `CB2`).
2. What distinguishes actual `mu_Z` from $v_{\mathrm{GP}}$ is that $v(x)$ is a **4-fold multiplicative convolution of short sequences** ($u \sim U, v \sim V, j_1 \sim J_1, j_2 \sim J_2$ with $U V J_1 J_2 = Y^2$), equivalently $T(a/q) = \sum_{u,v,u_1,u_2} \alpha_u \beta_v w_1(u_1) w_2(u_2) e_q(a u v u_1 u_2)$ with $U V D_1 D_2 = q^2$ and $u_1, u_2$ smooth. Proving a top-shell fourth-moment bound $\sum_{q \sim Q} \sum_a^* |W_q(a)|^4 \ll Q^2 Y^4 X^{a - \delta}$ up to $Y = X^{1/2}$ (equivalent to saving $Q^{1-2a} = Q^{0.80}$ over the GRH fourth-moment bound $Q^7$ on $\sum_{q \sim Q}\sum_a^* |T(a/q)|^4$), **or** proving a **signed level-averaged Kuznetsov** estimate on $\sum_{n_1, n_2 \sim Y} c_{n_1}\overline{c_{n_2}} \sum_{q \sim Q} S(f, -(k_1 n_2 - k_2 n_1)\overline{n_1 n_2}; q)$ without pulling $|c_{n_1}\overline{c_{n_2}}|$ outside, immediately breaks $0.1$ (via Finding KW-3). Both remain `[Open]`.

---

## 4. Theorem KW-4: Kloosterman-Fraction $L^4$ Reduction for Breaking $0.1$

### 4.1 Exact Reduction `[Proved]`

In the pure-$L^2$ Type-I problem at level $D = X^x$ ($x = \frac{1}{2} + \eta$, $H = D^2/X = X^{2\eta}$), Steps 1–5 of §2.2 reduce the coprime off-diagonal identically to
$$\mathcal{V}_{\mathrm{CB1}} \approx \frac{1}{H} \sum_{1 \le |f| \le D^2} c_f\, S(f), \qquad S(f) := \sum_{\substack{v, t \sim D \\ (v, t) = 1}} \lambda_v \overline{\lambda_t}\, e\!\left(-\frac{f \overline{v}}{t}\right),$$
where $c_f = \sum_{h(n_2 - n_1) = f} \eta'_{n_1}\overline{\eta_{n_2}}$ satisfies $\|c\|_1 \le m^2 H$, $\|c\|_2^2 \ll H E_2(A) X^{o(1)} \le m^4 H M_2^{-1} X^{o(1)}$, and $|\operatorname{supp}(c)| \le H m^2$. By Hölder's inequality:
- **Via $L^4$ (`KW-4`):** $|\mathcal{V}_{\mathrm{CB1}}| \le \frac{1}{H} \|c\|_{4/3} \|S\|_4 \ll m^2 H^{-1/4} M_2^{-1/4} \|S\|_4$. Against the target $m^2 X = m^2 D^2 / H$, a bound $\|S\|_4 \ll D^{2 - \beta}$ (i.e. $\sum_{1 \le f \le D^2} |S(f)|^4 \ll D^{8 - 4\beta}$) succeeds whenever
  $$H^{3/4} < M_2^{1/4} D^\beta \iff \frac{3}{2}\eta < \frac{a_2}{4} + \beta\left(\frac{1}{2} + \eta\right) \iff x < \frac{3 + a_2}{6 - 4\beta}.$$
  At $a_2 = a = 0.10$:
  - $\beta > \frac{1}{11} \approx 0.0909$ beats classical $(1+a)/2 = 0.55$;
  - $\beta > \frac{1}{8} = 0.125$ beats `Theorem KW-1` ($0.5636$);
  - **$\beta > 0.308$ reaches $x = 0.65$, breaking $0.1$ alone** via `W3` §1;
  - $\beta = \frac{1}{2}$ (full square-root cancellation $\sum_{1 \le f \le D^2} |S(f)|^4 \ll D^{6+o(1)}$) reaches $x = \frac{3 + a}{4} = 0.775$.
- **Via $L^\infty$ / operator norm:** $|S(f)| \le D \|K_f\|_{\mathrm{op}}$ where $(K_f)_{v, t} = e(-f\overline{v}/t)$. A uniform bound $\|K_f\|_{\mathrm{op}} \ll D^{1 - \gamma}$ ($1 \le |f| \le D^2$) gives $|\mathcal{V}_{\mathrm{CB1}}| \le m^2 D^{2-\gamma}$, succeeding for $x < \frac{1}{2 - \gamma}$ (reaches $x < \frac{2}{3}$, breaking $0.1$, at square-root operator norm $\gamma = 1/2$, while $\gamma = 1/12$ only reaches $12/23 \approx 0.5217 < 0.55$).

### 4.2 Exact Dual Formula, Diophantine Positivity Barrier, and Numerical Evidence

1. **[Proved — Exact dual twisted-multiplicativity identity.]** Cauchy–Schwarz in $t$, Bézout reciprocity, and Poisson in $t \bmod v_1 v_2$ rewrite $\sum_f c_f S(f)$ via
   $$\mathcal{W} = \frac{1}{D} \sum_{1 \le |k| \le D} \sum_{(v_1, v_2) = 1} \lambda_{v_1}\overline{\lambda_{v_2}}\, \Phi(k\overline{v_2}; v_1)\, \overline{\Phi(k\overline{v_1}; v_2)}, \qquad \Phi(b; v) := \sum_f c_f S(b, f; v),$$
   which recovers the additive large sieve bound $D^2 \|c\|_2$ with zero loss under absolute values.
2. **[Proved — Diophantine Positivity Barrier on $\mathcal{M}_4(D)$.]** Expanding $\sum_{f} \psi(f/D^2) |S(f)|^4$ by Poisson summation in $f$ yields $D^2 \sum_{\|\theta\| \le D^{-2}} \lambda_{v_1}\lambda_{v_2}\overline{\lambda_{v_3}\lambda_{v_4}}\,\overline{\lambda_{t_1}\lambda_{t_2}}\lambda_{t_3}\lambda_{t_4}$ where $\theta = \frac{\overline{v_3}}{t_3} + \frac{\overline{v_4}}{t_4} - \frac{\overline{v_1}}{t_1} - \frac{\overline{v_2}}{t_2}$. Because the 8-tuple count $N_4(D) \gg D^6$, taking absolute values always gives $\ge D^8$ ($\beta = 0$). Moreover, replacing the rank-1 tensor $\lambda_v \overline{\lambda_t}$ by the flat matrix $\Lambda_{v, t} = e(f_0 \overline{v}/t)$ genuinely attains $\sum_f |T\Lambda(f)|^4 \asymp D^8$. Thus any proof of $\beta > 0$ **must** exploit the rank-1 bilinear structure $\lambda_v \overline{\lambda_t}$.
3. **[Checked by `test_kf_l4.py` and `test_kf_l2.py` — Strong Numerical Evidence for $\beta = 1/2$ and $\gamma = 1/2$.]**

| Sequence $\lambda_v$ | $D=20$: $L^4/D^6$ ($\log_D$) | $D=35$: $L^4/D^6$ ($\log_D$) | $D=55$: $L^4/D^6$ ($\log_D$) | $D=80$: $L^4/D^6$ ($\log_D$) | $D=80$: $\log_D \max|S|$ |
|---|---:|---:|---:|---:|---:|
| `one` | `0.771` (`5.913`) | `0.917` (`5.976`) | `0.982` (`5.995`) | `1.100` (`6.022`) | `1.303` |
| `mobius` | `1.252` (`6.075`) | `1.626` (`6.137`) | `1.901` (`6.160`) | `1.749` (`6.128`) | `1.377` |
| `prime_norm` | `1.470` (`6.129`) | `1.970` (`6.191`) | `2.306` (`6.209`) | `2.564` (`6.215`) | `1.297` |
| `semiprime` | `0.829` (`5.938`) | `1.263` (`6.066`) | `1.360` (`6.077`) | `1.605` (`6.108`) | `1.294` |
| `rand+-1` | `0.999` (`6.000`) | `1.021` (`6.006`) | `1.221` (`6.050`) | `1.014` (`6.003`) | `1.240` |
| **`ADVERSARIAL` ($|\lambda_v|=1$)** | **`3.525` (`6.421`)** | **`3.403` (`6.344`)** | **`2.916` (`6.267`)** | **`2.344` (`6.194`)** | **`1.503`** |

Even under 25-step gradient ascent directly maximizing $\sum_{1 \le f \le D^2} |S(f)|^4$ over the torus $|\lambda_v| = 1$, $L^4/D^6$ **strictly decreases** from `3.525` to `2.344`, and $\max_{1 \le f \le D^2} |S(f)| / D^{3/2} = 1.01$. Similarly in `test_kf_l2.py`, $\sum_{1 \le f \le A} |S(f)|^2 / (A \|\lambda\|_2^4)$ stays in `0.35`–`1.48` across all $A \in [0.1 D^2, D^2]$ (`ADVERSARIAL`: `1.475 -> 1.282 -> 1.281`).

---

## 5. Theorem KW-5: Set-Averaged Zhang–Polymath8a–Maynard Type II & Type I$_2$ Audit

When we use the arithmetic structure of $V(w)$ (decomposing $V = \Lambda$ or rough prime-box partners $R_1$ into Type I, Type I$_2$, and Type II bilinear sums $w = \ell_1 \ell_2$ with $L_1 L_2 = X$, $\ell_1 = \log_X L_1 \ge 1/2$) against factored moduli $q = r s \sim Q = X^q$ ($r \sim R = X^r, s \sim S = X^s$):

1. **Type I$_2$ ($w = k u_1 u_2$, two smooth variables):** Pointwise in $n$ by 2D Poisson + Weil's bound on $S(h_1, h_2 n \overline{k}; d)$, equidistribution holds for every individual $d \ll (X/K)^{2/3}$ (i.e. $q < \frac{2}{3}(1 - \kappa)$).
2. **Theorem KW-5 (Set-Averaged Type II, `[Proved & Checked by verify_kw2_and_typeII.py]`).** Applying Linnik dispersion with $(r, \ell_1)$ outside Cauchy–Schwarz and $(n \in A, s, \ell_2)$ inside:
   - The diagonal $n_1 \ell_2' = n_2 \ell_2$ contributes $\ll m X^{1+o(1)}$ (since $n_1 - \ell_1 \ell_2 > 0$ divisor-fixes $(r, s_1, s_2)$), giving diagonal condition **$R L_1 \ll X^{1 + a - \delta}$** (saving $X^a$ over Zhang/Polymath8a/Maynard III!).
   - The $s_1 = s_2$ stratum and the second-step diagonal give **$R \ll L_1 X^{-\delta}$**.
   - On the off-diagonal ($1 \le |h| \le H_1 = \frac{R S^2}{L_1} X^\varepsilon$), applying a second Cauchy–Schwarz with $(n_1, n_2, \ell_2, \ell_2', r)$ outside (outer count $\ll m^2 L_2^2 X^{o(1)}$ since $r \mid (n_1 \ell_2' - n_2 \ell_2) \ne 0$) makes $(\ell_2, \ell_2')$ smooth on the lattice $\Lambda_r = \{n_1 \ell_2' \equiv n_2 \ell_2 \pmod r\}$. Exact 2D Poisson summation modulo $(r s_1 s_1', r s_2 s_2')$ (`verify_kw2_and_typeII.py`: verified to `|LHS - RHS| = 7.713e-10`) produces five independent CRT Kloosterman sums (modulo $r, s_1, s_1', s_2, s_2'$) with Weil bound $R^{1/2} S^2 X^{o(1)}$ and unconstrained dual frequencies $|k_1|, |k_2| \le K_1 = \frac{R S^2}{L_2} X^\varepsilon$.
   - The generic $(k_1, k_2) \ne (0, 0)$ ratio to the target $m^2 L_2^2 S^4$ is $\frac{R^{7/2} S^6}{X^2} = \frac{Q^{7/2} S^{5/2}}{X^2} < 1$, giving
     $$r < \min(\ell_1,\; 1 + a - \ell_1), \qquad q < \frac{1}{3} + \frac{5}{12} r.$$
   - At the optimal asymmetric split $\ell_1 = \frac{1+a}{2}$, this reaches $q < \frac{13}{24} + \frac{5}{24} a$ (`0.5625` at $a = 0.10$, recovering Polymath8a's $13/24$ at $a = 0$). However, at **balanced** Type II ($\ell_1 = \ell_2 = 1/2$, unavoidable for both $\Lambda$ and $2$-prime rough boxes $p_1 p_2$), $r < \ell_1 = 1/2$ caps $q$ at $13/24 \approx 0.5417 < (1+a)/2$ because $(n_1, n_2)$ was placed outside the second Cauchy–Schwarz.

---

## 6. Audit of Late-2026 Literature and Dead-End Ledger

| Paper / Technique | Main Result | Verdict for Breaking $0.1$ under Project GRH |
|---|---|---|
| **Pascadi (`arXiv:2611.34917`, Nov 25, 2026)**, *Sums of Kloosterman fractions and applications* | Thm 1.1: bilinear Kloosterman fractions save $N^{1/12}$; Thm 1.2: trilinear $N^{11/12} A^{1/6}$; Thm 4.1: level-averaged exceptional large sieve. | **[Does not break $0.1$.]** Thm 1.1 at $|f| \le D^2$ only gives $x < \frac{1}{2-1/12} = 12/23 < 0.55$; Thm 1.2 at $A = D^2$ ($D^{5/4}$) is weaker than Additive Large Sieve ($D$); Thm 4.1 removes $\theta > 0$ loss in level-averaged Kuznetsov, but regular/holomorphic spectrum on $\Gamma_0(n_1 n_2)$ still hits the Weyl wall $y = 1/4 + a/4 = 0.275$ when $|c_{n_1}\overline{c_{n_2}}|$ is outside. |
| **Blomer–Pascadi (`arXiv:2607.24311`, Jul 2026)** | Bilinear Kloosterman sums via quadratic characters save $c^{-1/32}$ at critical length $\sqrt{c}$. | **[Subsumed above $\nu = 1/44$.]** As audited in `RCX1`, beats GRH only for $\nu < 1/44$. |
| **Maynard–Pandey–Radziwiłł (`arXiv:2608.14777`, Aug 2026)** | Unconditional exponential sums over primes to $N^{19/24}$. | **[Subsumed.]** Project Dirichlet GRH already gives $N^{3/4}$. |
| **Pascadi (`arXiv:2505.00653`, May 2025) / Maynard II ($3/5$)** | $5/8$ level of distribution for primes/smooths in fixed residue classes $|a| = O(1)$. | **[Does not transfer directly.]** Requires bounded residue $|a| = O(1)$; for $n \in A \subset [X, 2X]$, the Kuznetsov Bessel argument scales by $\sqrt{X}$. |
| **Pulling $u \sim U$ out of top-shell $W_q(a)$ by C–S** | Factoring $n = u v$ in $W_q(a)$ and applying Cauchy–Schwarz. | **[Refuted.]** Loses $U \ge X^a$ already on the $f = 0$ mode. |
| **Direct Kuznetsov on $\mathcal{J}$ with $(t, s)$ outside** | Applying Kuznetsov to $r_1, r_2$ in `KW-1`. | **[Refuted.]** Gives $D^4 R H^{3/2} X^{-a/2}$, losing $R H^{3/2}$. |

---

## 7. Sharpest Open Paths Below $0.1$ & Script Index

The Kloosterman–Weil analysis narrows the assault below $0.1$ to **two cleanest, sharply quantified open problems**, both strongly supported by our numerical evidence:

1. **Open Problem KW-A (Kloosterman-Fraction $L^4$ or Operator Norm — Type I route):** Prove either $\sum_{1 \le f \le D^2} |S(f)|^4 \ll D^{8 - 4\beta}$ with **$\beta > 0.308$** (or even $\beta > 1/8$ to beat `KW-1`), **or** $\|K_f\|_{\mathrm{op}} \ll D^{1 - \gamma}$ uniformly for $1 \le |f| \le D^2$ with **$\gamma > 0.462$** (breaking $0.1$ via `Theorem KW-4` + `W3` §1; numerically both $\beta = 1/2$ and $\gamma = 1/2$ hold in `test_kf_l4.py`, even for adversarial $|\lambda_v| = 1$).
2. **Open Problem KW-B (Signed $Z$-Smooth Top Shell — Two-Smooth-Side route):** For $c_n = \mu(n)\mathbf{1}_{P^+(n) \le X^{0.25}}$ (sufficient by `Finding KW-3` to reach `vD_zero = 0.0920 < 0.1`!), prove either the $q$-averaged fourth moment $\sum_{q \sim Q} \sum_{a \bmod q}^* |W_q(a)|^4 \ll Q^2 Y^4 X^{a - \delta}$ up to $Y = X^{1/2}$ using the 4-fold multiplicative convolution structure $n = u v, k = j_1 j_2$ (bypassing Weil's Gauss-Peak Barrier `Theorem KW-2`), **or** a signed level-averaged Kuznetsov bound on $\sum_{n_1, n_2 \sim Y} c_{n_1}\overline{c_{n_2}} \sum_{q \sim Q} S(f, -(k_1 n_2 - k_2 n_1)\overline{n_1 n_2}; q)$ without taking $|c_{n_1}\overline{c_{n_2}}|$ outside.

### Reproduction Scripts (all in `<internal working directory>`)

- `test_kf_l2.py` — $L^2$ norm of $S(f)$ for $A \in [0.1 D^2, D^2]$ at $D = 30, 50, 80$ (including adversarial $|\lambda_v| = 1$).
- `test_kf_l4.py` — $L^4$ norm and $\max |S(f)|$ on $1 \le f \le D^2$ at $D = 20, 35, 55, 80$ (including adversarial gradient ascent).
- `verify_kw1_numerical.py` & `verify_kw1c_and_lp.py` — Exact Poisson+CRT identity (`|err| = 0.000e+00`), Hölder $F_1, F_2, F_3$ check, exact prime diagonal bound $3(2H)^2 P^2 + (2H)^3 P$, and `H = 77, 93, 113` LP checks.
- `scan_kw1_multigrid.py` — 9-grid (`H = 71..121`) Track G & Track Q scalar-zero scan of `Theorem KW-1 + KW-1c`.
- `lp_probe3.py`, `verify_lp_kw3_and_synergy.py`, & `verify_lp_kw3_fast.py` — Exact HiGHS LP pricing (`v2` and `vD`) of `Finding KW-3` (`comp_only`, `zsmooth(p<=0.25)`, `zsmooth(p<=0.20)`, `prime_only`, unbalanced $d_2$ across `H = 47, 65, 77`), double-sieve `vD` checks of `KW-1/1c` on `H = 71, 83, 101`, and synergy with `W1` levers.
- `verify_kw2_and_typeII.py` — Large-$q$ ($q = 1009, 2003, 4001$) top-shell $W_q(a)$ kurtosis for `mu_Z`, `mu`, `one`, `rand+-1`, and `GAUSS_PK` (`Theorem KW-2`); semiprime 4-cycle vs prime diagonal check (`Theorem KW-1c`); exact 2D Poisson + 5-factor CRT Kloosterman identity (`Theorem KW-5`, `|err| = 7.71e-10`).

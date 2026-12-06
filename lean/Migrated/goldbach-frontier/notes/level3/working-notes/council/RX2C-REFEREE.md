> **Working note, published unedited as part of the record of the provisional level-3 bounds. It is not a proof, and no mathematician has refereed it.** Labels such as "[proved]", "CONFIRMED" or "record" are the authors' own assessment, not the status of the bound. "Project Dirichlet GRH" means GRH for Dirichlet $L$-functions as proved in Lean (see the main README). Links to other internal reports, scripts, data and Lean files do not resolve in this repository. Release edits are marked **[Release note]** or **[Release redaction]**; nothing else has been changed. What this note covers, and where it is incomplete, is set out in the [index](../../README.md).
>
> **Written by:** Claude Opus, 28 Nov 2026.
>
> **Role in the level-3 argument:** Referee of X2's comparison argument at 29/225 and 83/646.
>
> **Status at release:**
>
> - It found no failure. One step is marked sketched as standard, and the 9/70 tensor was not reviewed.
> - It does not cover caps, factored columns or degree 8. Its scripts are not in this repository.

# RX2C · Referee report on X2: the finite symmetric / alternating comparison

Status: **final version, 08:30 (2026-11-28).** All runs are finished.

## Verdict

1. **Item 1 (pointwise sign): no failure found. [proved]** The alternating comparison of line 57, with the
   terminal correction of lines 101–108 and the boundary-box guard of line 53, is \(\le0\) on every
   non-prime pair. It is an induction on four inequalities; see below. The prime pair is excluded because the
   target is exceptional. There is no proper-prime-power error at all. One wording slip: line 53 says "twice
   the maximum score", but the constant must dominate \(|E|\), as line 99 says. No number changes.
2. **Item 2 (costs): everything introduced is paid, and every rounding goes in the safe direction.
   [proved; matches the code line by line]**
   * Each summand's main term is (mean of the left factor) × (mean of the right factor) × the same positive
     overlap × the same singular series.
   * Signed means are enclosed by four endpoint products. Residuals are positive parts taken pointwise per
     chamber signature, prime atom included.
   * The terminal charge uses the exact chamber maximum, the upper residual mean and the upper total mass
     \(\mu\mathbf 1\), prime included.
   * The boundary guard (both orders), the repeated-prime deletion and the frozen relative walls are the X1
     items. They are paid inside the \(10^{-12}\) allowance by choosing \(J\) large after the tables are fixed.
     That is legitimate, because the bound is \(O(1/J)\) with a constant fixed by the frozen tables.
   * Because the cutoffs are common to all summands, the asymmetric ramp price \(\gamma\) of X1 disappears.
3. **Item 3 (compact 29/225): the replay prints what the text says, and nothing in the verifier assumes what
   it is meant to check.** **[checked by audit.py, rx2c_checks.py]**
   * Net \(=1.15975\cdot10^{-5}\), against \(1/87000=1.14943\cdot10^{-5}\).
   * The two places where the verifier could assume its conclusion both check out independently. First,
     evaluating each chamber at its barycenter presupposes that no wall is missing. Second, the mass
     enclosures are produced by the author's own cubature.
   * 96 lists and 115 entries confirmed.
4. **Item 4 (83/646): the replay passes and prints net \(=3.35651\cdot10^{-7}>1/3000000=3.33333\cdot10^{-7}\).
   [checked by audit.py]**
   * That figure uses the correlated bilinear enclosure. The plain endpoint enclosure alone gives
     \(3.3437\cdot10^{-7}\), which also passes.
   * Chamber check: all 54,678 random interior points on the two meshes agree with the verifier.
   * Float masses: all 707,971 independent float masses lie inside the enclosures, and the totals match
     Buchstab to 10 digits. My float net is \(3.52\cdot10^{-7}\).
5. **Bottom line.** Given X1 §§A–B:
   * **29/225 via the compact witness is proved on paper to the same standard as before.** That means a
     complete paper argument for the closing, plus an exact rational verifier I replayed, cross-checked
     independently. The witness is small enough to port.
   * **83/646 is proved to the same standard, but its margin is tiny.** The net is \(3.4\cdot10^{-7}\), and the
     stated bound \(1/3000000\) is cleared by only \(2.3\cdot10^{-9}\), or by \(1.0\cdot10^{-9}\) with the plain
     enclosure. Positivity is what the proof needs, and it is certified in exact arithmetic. A Lean port must
     reproduce the masses to about \(10^{-9}\) relative, or use a fuller-margin witness instead: 23/179 (net
     \(>1/14000\)) on the same list counts, per the text.

---

Scope: X2-LOWER-EXPONENT.md, sections "Finite symmetric comparison" (lines 43–60), "The columns and the
arithmetic error budget" (lines 86–108) and "Independent exact replay" (lines 110–126), with the estimates of
X1 §§A–B taken as given. Snapshot of the reviewed files: `<internal working directory>`
(hashes in `x2-snap-hashes.txt`). Labels: **[proved]** = I checked the argument on paper; **[checked by X]** = a named
script that I ran; **[sketched]**; **[open]**.

The compact 29/225 witness and the 83/646 record both use the **alternating compensation** of line 57. Its
terminal correction is the one in lines 101–108. Both replays go through `replay.integrate`, and 83/646 also
through `mixed_replay.verify`. The general finite signed-sum guard of line 59 is used only by the 9/70 tensor
witness. I check it below for completeness.

## Item 1 — pointwise sign

**No failure found. [proved]** On every pair other than the prime pair, the alternating comparison
\[
 E(x,y)=D_1(x)P_0(y)-\sum_{j\ \rm even}R_{j-1}(x)D_j(y)-\sum_{j>1\ \rm odd}D_j(x)R_{j-1}(y)
        -\|R_{n-1}\|_\infty\,\mathbf 1(\cdot)R_n(\cdot)
\]
is \(\le0\). The last term is the terminal correction, placed in the slots of \(R_{n-1}\) and \(R_n\), or the
transposed choice. For an exceptional target the prime pair never occurs. No proper-prime-power error arises:
\(P_0\) is the prime one-box, not \(\Lambda\). The common nonnegative cutoffs \(w_L(x)w_R(y)\) multiply every
summand, so they preserve the sign. With the boundary-box guard of line 53, the type-level inequality transfers
to the arithmetic one.

Proof, checked step by step:

* **Base step.** Put \(R_0=P_0\) and \(R_1=(D_1-P_0)_+\), and use \(D_1(p)=1\).
  * \(x\) composite, \(y\) prime: \(D_1(x)\le(D_1(x))_+=R_1(x)=R_1(x)R_0(y)\).
  * \(x\) prime, \(y\) composite: \(0=R_1(p)R_0(y)\).
  * Both composite: \(0\le0\).
  * Hence \(D_1(x)P_0(y)\le R_1(x)R_0(y)\) off the prime pair. At the prime pair the bound is false
    (\(1>0\)), and that is exactly why the pair has to be excluded.
* **Even step.** \(R_1(x)R_{0}(y)-R_1(x)D_2(y)=R_1(x)(R_0-D_2)(y)\le R_1(x)R_2(y)\), because \(R_1\ge0\). In
  general \(R_{j-1}(x)[R_{j-2}(y)-D_j(y)]\le R_{j-1}(x)R_j(y)\) with \(R_j=(R_{j-2}-D_j)_+\).
* **Odd step.** Symmetric: \([R_{j-2}(x)-D_j(x)]R_{j-1}(y)\le R_j(x)R_{j-1}(y)\), because \(R_{j-1}\ge0\).
* **Terminal step.** \(R_{n-1}(x)R_n(y)\le\|R_{n-1}\|_\infty\mathbf 1(x)R_n(y)\). Here \(R_{n-1}\) vanishes off
  the rough squarefree support, and there \(\mathbf 1=1\). Prime values are included in the supremum. The
  transposed choice is identical.
* **Slots.** Each subtracted summand has exactly one decomposed factor (\(D_j\) or the constant \(\mathbf 1\)) and
  one whole factor (\(P_0\) or \(R_j\)). The induction always compares \(D_j\) with \(R_{j-2}\) in the **same**
  slot, so two meshes need no cross-mesh identification. **[proved]**
* **Arithmetic transfer** (line 53). The whole factors \(R_j,P_0\) use prime boxes relative to \(X\); the
  decomposed \(D_j,\mathbf 1\) use exponents relative to \(n\). Outside boundary boxes the label is constant on the
  \(2/J\)-enlarged box, so both sides see the type-level labels and the induction applies. If \(x\) or \(y\) is
  in a boundary box, \(|E|\le C\), a constant fixed by the frozen tables. The guard
  \(-C[\beta(x)\mathbf 1(y)+\mathbf 1(x)\beta(y)]\) covers this because \(\mathbf 1=1\) on every rough squarefree
  point and every prime, and every summand vanishes when one entry is non-rough. Non-squarefree entries: the
  decomposed weights vanish there by definition, and the whole factors are deleted there, with the deletion
  paid globally by Cauchy, as in X1. **[proved]**
  * Line 53 says the constant is "larger than twice the maximum score". That is not the right quantity: \(C\)
    must dominate \(|E|\), a sum of products of scores. Line 99 states it correctly ("as well as their products
    in the tensor"). Treat line 99 as the definition; this is a wording slip with no effect on any number,
    since \(C\) only multiplies an \(O(1/J)\) mass.

I tried to break each case: prime/composite in each slot, shoulders of the cutoffs (common to all summands,
so harmless), signed \(D_j\) at the prime, and an \(R_j\) nonzero at the prime (e.g. \(R_2(p)=(1-D_2(p))_+\)). Every
case falls under the induction above. A counterexample would need either a pair where some factor uses a label
different from its partner's (excluded by the boundary guard) or the prime pair (excluded by exceptionality).

## Item 3 — compact 29/225: independent checks

* **[checked by rx2c_checks.py chambers]** My scorer, written from the key table at lines 90–95 and not from
  `replay.symbols`, was evaluated at 6 random exact rational interior points in every one of the 1,153
  regions of the verifier's partition: 6,918 points. At all of them it gives exactly the row that
  `symbols` assigns at the region barycenter. This checks two things at once: the regions really are chambers
  (no wall is missing from the cut list), and the barycenter evaluation implements the text.
* **[checked by rx2c_checks.py masses]** I integrated \(\prod x_i^{-1}\) over each of the 9,996 simplices
  independently in floating point (Duffy map plus tensor Gauss–Legendre at orders 5 and 7, relative
  agreement \(1.1\cdot10^{-8}\)).
  * Every float mass lies inside the verifier's rational enclosure from `mass.bounds`; there were 0
    exceptions.
  * The total mass is \(\mu\mathbf 1=4.3561512\). Buchstab gives \(\omega(1/t)/t=4.3561512\). The verifier's
    upper bound is 4.3561565.
  * I recomputed the alternating net in floats from the formula in the text (lines 57 and 101–108), using
    these masses. Result: unguarded \(3.7923\cdot10^{-5}\), terminal \(2.5410\cdot10^{-5}\), net
    \(1.2513\cdot10^{-5}\). The certified lower bound \(1.1598\cdot10^{-5}\) sits just below this, as it should
    (the gap is the endpoint-product slack).

## Item 2 — cost side **[proved]**

For an exceptional target \(n\), every summand of the arithmetic comparison has the form
\(\sum_m w_L(m)w_R(n-m)A(m)B(n-m)\), with one decomposed and one whole factor. By X1 B–C and DS Lemmas K and G
(subinterval means, unit classes, Abel summation against the whole factor's profile), its model is
\[
\mathfrak S_{R_0}(n)\,\mu A\,\mu B\,O(n)+o(X),\qquad O(n)=\sum_m w_L(m)w_R(n-m)\ \ge\ X/4-4X/1000 .
\]
\(O(n)\) is common to all summands. So the gap is \(\mathfrak S\,O(n)\,[\mu D_1-\sum_j\mu R_{j-1}\mu D_j-\text{terminal}
-\text{guard}]-o(X)\), with \(\mu P_0=1\). Checking each item against the code:

* `replay.integrate` implements exactly this.
  * `R[0]=(D_1-P_0)_+`, `R[1]=(P_0-D_2)_+`, `R[i]=(R[i-2]-D_{i+1})_+`, evaluated per signature row and
    including the prime row (mass exactly \(Q\)).
  * The net is \(\underline{\mu D_1}-\sum_j\max\) over endpoint products of \(\mu R_j\cdot\mu D_{j+1}\).
  * The terminal charge is \((1+\sum b/Q)\cdot\min(\|R_{n-1}\|\overline{\mu R_n},\|R_n\|\overline{\mu R_{n-1}})\),
    then minus \(10^{-12}\).
  * The rounding directions are right: lower and upper masses with \(\min(az,bz)\) and \(\max(az,bz)\) for
    signed scores, upper masses for residuals in the terminal term, and the exact peaks.
* `mixed_replay.verify` takes each mean and residual from its own mesh (`rec[i%2]`). Its guard uses the total
  mass of the mesh carrying \(R_{n-1}\) (resp. \(R_n\)), as line 101 requires. The inactive-parity tables are
  asserted empty, except the right file's placeholder \(D_1=\mathbf 1\), which affects nothing on the right.
* `mixed_mean.lower` is a valid bilinear enclosure. Write \(2m_i=c_i+\epsilon_i\) with \(|\epsilon_i|\le e_i\),
  independently on each mesh. The cross term is bounded by \(\sum_i e_i|a_i\cdot W|+\sum_j f_j|A\cdot w_j|\) and
  the quadratic term by \(\sum_\ell(\sum e|a_{i\ell}|)(\sum f|w_{j\ell}|)\). The left vector
  \((D_1,-R_1,-D_3,-R_3,\dots)\) and the right vector \((P_0,D_2,R_2,D_4,\dots)\) dot to the unguarded net.
  Taking the larger of the two lower bounds is legitimate.
* The terminal charge is the right one. The final excess is \(R_{n-1}\otimes R_n\) in their slots, and the
  constant majorant \(\|R_{n-1}\|_\infty\mathbf 1\) is a decomposed rough weight whose mean includes the prime.
  The note at line 108, that an earlier pruning calculation "missed the total mass of the constant", is
  consistent with the code as frozen.
* The boundary guard and label approximation (line 53, line 99) cost \(2C\,\mu\beta\,\mu\mathbf 1=O(1/J)\). So do
  the edge sliver for spectral tables, which is not used here, the repeated-prime deletion
  (\(X^{1-t+o(1)}\)) and the frozen relative walls (X1 C). All fit in the \(10^{-12}\) allowance by the stated
  order of limits.
* There are no ramp prices: the trapezoids are common, so the asymmetric \(\gamma\) of X1 is gone. The
  decomposed factors carry a trapezoid instead of a sharp cutoff. That is handled as an integral over heights
  of sharp intervals (line 55). **[sketched in the text; standard]**
* Admissibility (GRH-only). The F and J columns fire only at \(x_p<y\), and the verifier asserts
  \(y\le1/8+t/4\). The compact grid has \(y=566/3600=1/8+t/4\) exactly; 83/646 has \(2436/15504=203/1292\)
  exactly. Equality is fine because the closing uses \(a>t\), which gives slack \((a-t)/4\) for Theorem 1B, as
  in X1 C line 194. The level \(h=(1+t)/2\) (2032/3600, 8748/15504) has the same slack. `--grh-only` is
  implied: the audit asserts track `g` on both meshes. **[proved; checked by audit.py asserts]**

## Item 4 — 83/646 GRH-only **[checked by audit.py]**

`./limited.sh audit.py G646precise --fresh`: PASS. Wall clock 3 min 20 s, 114 MB.
* Left mesh: 3,528 lists, 18,063 regions, 594,219 simplices. Right mesh: 1,502 lists, 6,184 regions, 113,752
  simplices. Every per-degree exact volume check passed.
* Hashes and the net are identical to `final646-result.json`.

| quantity | value |
|---|---|
| correlated mean lower bound | \(3.61539\cdot10^{-7}\) |
| bilinear error | \(1.666\cdot10^{-8}\) |
| terminal | \(2.589\cdot10^{-8}\) |
| net | \(3.35651\cdot10^{-7}>1/3000000\) |
| plain endpoint net (my computation from the recorded means) | \(3.3437\cdot10^{-7}\), also \(>1/3000000\) |

**[checked by rx2c_checks.py chambers]** On both meshes my scorer agrees with `symbols` at every sampled point:
36,126 random interior points (left) and 18,552 (right).

**[checked by rx2c_checks.py masses]** Both meshes, cubature orders 3 and 4 (the simplices are tiny). All
594,219 left and 113,752 right float masses lie inside the rational enclosures; there were 0 exceptions.
* Totals: \(\mu\mathbf 1=4.3699135722\) on each mesh. Buchstab gives \(\omega(1/t)/t=4.3699135722\) at
  \(t=83/646\).
* Float recomputation of the six-term alternating net from the text, each factor on its own mesh: unguarded
  \(3.7820\cdot10^{-7}\), terminal \(2.589\cdot10^{-8}\), net \(3.523\cdot10^{-7}\).
* The certified lower bound \(3.3565\cdot10^{-7}\) is below this estimate, consistent with it, and above
  \(1/3000000\).

## Compact 29/225 replay **[checked by audit.py]**

`./limited.sh audit.py G225 --fresh` on my snapshot: PASS in 5 s.

| | |
|---|---|
| net | \(23195005217329561118692999615427532526220862146050379/(2\cdot10^{57})=1.15975\cdot10^{-5}\) |
| 1/87000 | \(1.14943\cdot10^{-5}\) |
| margin | \(1.0\cdot10^{-7}\) (thin, but positive) |
| sizes | lists 96, entries 115; geometry 7+31+93+236+495+291 regions, 9,996 simplices |

The net decomposes as \(\underline{\mu D_1}=0.306785\), minus 0.273715, 0.027493 and 0.005540 for the three
compensations, minus terminal \(2.541\cdot10^{-5}\), minus \(10^{-12}\). The terminal charge is \(\mu\mathbf 1\cdot\|R_3\|_\infty\mu R_4\),
with \(\|R_3\|_\infty=6\) and \(\mu R_4=9.72\cdot10^{-7}\). It exceeds the final net, so the fourth table is essential.

## Line 59 (general signed sums, used only by the 9/70 tensor) **[proved]**

* Pointwise: \((K(x,y)+K(y,x))/2\le\min(b(x),b(y))\le(b(x)+b(y))/2\) off the prime pair. Here \(b\) is a whole
  score and \(\mathbf 1\) is decomposed, so each guard summand has the required one-decomposed-factor form.
  The gap bound follows.
* I did not replay `G70tensor`, which is not needed for either exponent asked about. **[open, not
  reviewed]**

## Scripts and logs (in `<internal working directory>`)
* `rx2c_checks.py`, with modes `chambers` and `masses`.
* Logs: `x2-G225.log`, `x2-G646.log`, `rx2c-chambers-*.log`, `rx2c-masses-*.log`.
* Per-mesh float means: `rx2c-masses-*.json`.

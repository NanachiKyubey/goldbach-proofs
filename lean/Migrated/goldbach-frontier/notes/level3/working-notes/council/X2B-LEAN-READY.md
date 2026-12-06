> **Working note, published unedited as part of the record of the provisional level-3 bounds. It is not a proof, and no mathematician has refereed it.** Labels such as "[proved]", "CONFIRMED" or "record" are the authors' own assessment, not the status of the bound. "Project Dirichlet GRH" means GRH for Dirichlet $L$-functions as proved in Lean (see the main README). Links to other internal reports, scripts, data and Lean files do not resolve in this repository. Release edits are marked **[Release note]** or **[Release redaction]**; nothing else has been changed. What this note covers, and where it is incomplete, is set out in the [index](../../README.md).
>
> **Written by:** GPT-6.2 Astra, 28 Nov 2026; refereed in RX2C and in a Carbon report not published here.
>
> **Role in the level-3 argument:** The most complete written proof of the comparison step, for 1/8 < t < 1/7, GRH-only columns and degree at most 7. It is the paper counterpart of the Lean-checked level-1 bound 29/225.
>
> **Status at release:**
>
> - It covers the range of the Dirichlet-only bound 64209/500000 but not its factored columns or caps, which RP2C extends.
> - It does not cover the spectral bound 6183/50000, which lies below 1/8 and uses degree 8.

# X2B · The GRH-only symmetric closing for DS6

**Verdict [proved on paper].** The alternating comparison gives \(E(X)\ll_\varepsilon X^{t+\varepsilon}\) at \(t=29/225,\ 9/70,\ 23/179\). The three requested certificates have dimensionless lower margins \(>1/87000,\ >1/220000,\ >1/38000\), respectively. The boundary constant must dominate the entire evaluated tensor. The existing DS5 admissibility proposition needs a target parameter and a larger family of columns and interval restrictions. The analytic estimate used for a marked prime is X1 Theorem 1B with the project's Dirichlet GRH. [X2](X2-LOWER-EXPONENT.md) · [X1B](X1B-LEAN-READY.md) · [Opus referee, pointwise comparison](RX2C-REFEREE.md) · [Carbon referee, column audit](RX2A-REFEREE.md)

**Lean witness [exactly replayed].** At \(23/179\), the new **closed179** has margin \(>1/13600\), 3,571 prime-cell lists and 1,257 entries. Its terminal residual is identically zero. The single-mesh **one179** has margin \(>1/70000\) on 2,020 lists. Section 5 gives their exact rational margins and replays.

## 1. The symmetric comparison theorem

**Statement [proved].** Fix a rational \(1/8<t<1/7\). Let \(\mathcal T_t\) be the disjoint union of a prime symbol \(\pi\) of mass one and the ordered open slices
\[
 t<x_1<\cdots<x_k,\qquad \sum x_i=1,\qquad
 d\mu=\frac{dx_1\cdots dx_{k-1}}{x_1\cdots x_k},\quad 2\le k\le K=\lfloor1/t\rfloor .
\]
Put \(P=1_{\{\pi\}}\), \(U=1_{\mathcal T_t}\). Allow a separate finite rational mesh in each slot \(s=L,R\). Take **any** integer \(n\ge2\) and \(n\) finite signed rational tables \(D_j\), odd \(j\) in \(L\), even \(j\) in \(R\). Each is a linear combination of \(U\) and the following counts on squarefree types, with fixed half-open bins and all tests made on actual sums of coordinates. An \(I\) column marks a nonempty proper set of factors, prescribes their individual bins, tests their sum \(<h\le(1+t)/2\), and may prescribe a bin of the sum. An \(F\) or \(J\) column marks a **single** prime in a prescribed bin with its exponent \(<y\le1/8+t/4\). \(F\) counts ordered nonempty two-part splits of the remaining factors, \(J\) counts unordered such splits with the smaller part's sum in a prescribed bin. The bins partition the allowed ranges and can be different in the two slots. The counts at \(\pi\) are zero. Assume \(D_1(\pi)=1\). Give walls their arithmetic half-open conventions. Null walls do not enter the integrals. Write \(\mu_s f=\int f\,d\mu\) using the score for slot \(s\).

Let \(s(0)=R\), \(s(j)=L\) for odd \(j\), \(R\) for even \(j\). Define on their own slots
\[
 R_0=P,\qquad R_1=(D_1-P)_+,\qquad R_j=(R_{j-2}-D_j)_+\quad(2\le j\le n).
\]
Take positive parts at \(\pi\) as well. For one function from each slot, write \([f,g]\) for their product evaluated in slot order, regardless of which is written first. Let \(M_j\) bound \(R_j\) on every open chamber of its slot and at \(\pi\). Given \(i\in\{n-1,n\}\), put \(h_i=2n-1-i\). The unboxed, terminal-corrected physical kernel on types is
\[
 E_i=[D_1,P]-\sum_{j=2}^n[D_j,R_{j-1}]
           -M_i[U_{s(i)},R_{h_i}].                                      \tag{1}
\]
Here and below \(U_s\) is the constant rough score, of mean \(\mu_s U\). Fix \(i\) **once for the entire comparison**. Either index is valid. With exact or outward bounds on the two costs, one may use the index with smaller upper cost, breaking ties by smaller index. Fix \(\eta_0>0\). The sufficient hypothesis is
\[
 \mu_L D_1-\sum_{j=2}^n(\mu_{s(j)}D_j)(\mu_{s(j-1)}R_{j-1})
 -M_i(\mu_{s(i)}U)(\mu_{s(h_i)}R_{h_i})-\eta_0\ \ge b>0 .              \tag{2}
\]
All these quantities precede the choice of \(X\). In §3, \(\eta_0=10^{-12}\) and \(b\) is rational.

The same statement admits the following finite-sum formulation. For every finite index set \(I\), rationals \(\alpha_e\), choice of decomposed slot for each \(e\), decomposed table \(A_e\) as above and bounded rational whole score \(V_e\) constant on the open chambers of the opposite slot with a specified prime value, put \(G=\sum_{e\in I}\alpha_e[A_e,V_e]\). Assume \(G(x,y)\le0\) for every \(x,y\) in the respective open chambers or isolated prime with \((x,y)\ne(\pi,\pi)\), and \(\sum_e\alpha_e(\mu A_e)(\mu V_e)-\eta_0\ge b>0\). The conclusion below holds with \(B_G=\sum_e|\alpha_e|\sup|A_e|\sup|V_e|\), \(C_G=1+B_G\) and pointwise upper bound \(\max(0,G(\pi,\pi))P_LP_R\). A finite label may be any union of chambers cut out by finitely many rational proper walls, with the prime separate. Include those walls in the boundary rule. In particular, for any common finite labelling \(c\) and one table \(D_j\) for each label, the half-sum \(G=(D_{c(y)}(x)+D_{c(x)}(y))/2\) is the sum of the two indicator expansions over \(j\). Its off-prime hypothesis is \(D_j(x)+D_i(y)\le0\) for \(c(x)=i,\ c(y)=j\), and its model coefficient is \(\sum_j\mu(c=j)\,\mu D_j\). For (1), step 1 below proves the pointwise hypothesis with prime-pair upper bound one, and (2) is its model hypothesis. In the finite-sum version that sign is given. Steps 2–5 use only the triangle bound \(B_G\) and the finite sum, so prove the same conclusion.

Under the project's Dirichlet GRH, for **every** \(t<a<1/6\), for all sufficiently large integers \(X\), there exists no \(A\subseteq\{X<N\le X+\lfloor X/4\rfloor:\ N\text{ is an even Goldbach failure}\}\) of size \(m=\lceil X^a\rceil\). Consequently the project exceptional-set bound holds for every exponent \(t+\varepsilon,\ \varepsilon>0\). The quantifier on \(X\) may depend on the tables, \(a,\eta_0,b\).

Here is the arithmetic kernel included in the statement. Write \(\ell=\log X,\ Z=\lceil(2X)^t\rceil\). In either slot every arithmetic score vanishes unless \(u>1\) is squarefree and \(P^-(u)\ge Z\). Use the sorted \(\log p/\log u\) to evaluate the **decomposed** score. Realize the **whole** score by the fixed fine boxes specified below. Multiply every factor, including \(U,P,\beta\), by \(\ell w_s(u)\) in its slot. For \((l_L,u_L)=(X/4,X/2)\), \((l_R,u_R)=(X/2,X)\), \(\Delta=X/1000\), set
\[
 w_s(v)=\max(0,\min(1,(v-l_s)/\Delta,(u_s-v)/\Delta)).
\]
Thus every product has precisely the same multiplier. Write \(\widetilde E_i\) for (1) after boxing its whole factors and before inserting this multiplier. Include the two extra summands
\[
  -C[\beta_L,U_R]-C[U_L,\beta_R].                                      \tag{3}
\]
The indicator \(\beta_s\) is a **whole** score and its partner \(U\) is decomposed. To fix a sufficient rational \(C\), take \(d_j\ge\sup|D_j|\) on all arithmetically attainable types, \(M_0=1\), and use
\[
 B=d_1+\sum_{j=2}^n d_j M_{j-1}+M_{n-1}M_n,\qquad C=1+B.              \tag{4}
\]
Fresh labels in whole slots must be from the same degree with their values bounded by these maxima. Arithmetic types on a wall, if present in an alternative realization, can instead be covered by the elementary bound from the sum of absolute coefficients times the maximal combinatorial counts in \(d_j\). Formula (4) bounds the *sum of products* even with independently assigned whole labels. For all sufficiently large \(X\), the guarded kernel times \(\ell^2 w_L(v)w_R(z)\) is at most \(\ell^2 w_L(v)w_R(z)P(v)P(z)\) for every integer pair on the supports, and its model on every target is at least \(bX/8\) eventually. The fixed fine mesh in this assertion may depend on the tables and \(\eta_0\). If a symmetric convolution kernel is desired, take the half-sum of this ordered arithmetic kernel and its transpose, transporting the cutoffs and tables together. Their convolutions at each \(N\) are identical by \(v\leftrightarrow N-v\). One ordered chain suffices for all three files.

**Proof [proved].**

1. In the first term the excess over \(P_LP_R\) is \((D_1-P_L)P_R\le R_1R_0\). After the first \(j-1\) terms let the excess be at most \(R_{j-1}R_{j-2}\). Subtracting \(D_jR_{j-1}\) leaves an excess at most \(R_{j-1}(R_{j-2}-D_j)\le R_{j-1}R_j\). The latter uses exactly \(R_{j-1}\ge0\). The two functions in the difference live on the same mesh. At the end \(R_i\le M_iU_{s(i)}\), so (1) is at most \(P_LP_R\). This also proves the result when either of the last residuals vanishes or when a later prime score is negative. On these supports \(Z^k\le u\le X\) bounds the degree by \(K\). At squarefree composite integers equality in a proper rational wall \(\log_u d=b'/H\), \(0<b'<H,\ 1<d<u\), would imply \(d^H=u^{b'}\). A prime of \(u/d\) gives incompatible valuations. Distinct primes give strictly ordered exponents. The rough lower endpoint \(t\) is strictly exceeded for \(u\le X\). Thus all physical composite types on these supports belong to the open chambers.

2. Fix an integer \(J\). On degree \(k\ge2\) bin each \(\log p/\log X\) into half-open intervals of length \(1/J\) and sort. For each product box expand its closure by \(2/J\) in each coordinate and intersect with the **closed sorted slice** \(x_1\ge t,\ \sum x_i=1\). Discard an empty intersection. Mark a box if the intersection touches a defining proper-subset wall, including the singleton bin edges and the rough lower endpoint. Marking extra proper walls in §3 is harmless. Assign the unique chamber score in every unmarked nonempty box, or any agreeing score on its intersection if only a sorting tie occurs. In a marked box use any one open-chamber score of the same degree. The prime has its own one-prime box, with exact score and \(\beta(\pi)=0\). For fixed \(J\), \(|\log p/\log X-\log p/\log u|=O(1/\log X)<1/J\) uniformly on both supports. Hence discarded boxes contain no contributing tuple eventually and every unmarked tuple has the correct scores. On a marked pair \(|\widetilde E_i|\le B\) by (4), and at least one of the two indicators in (3) is one on the rough supports. Both guards have the subtractive sign. Off the squarefree rough supports every term is zero. This proves the pointwise claim, including pairs where both inputs are marked. At a failure the prime-pair upper bound is zero.

3. Each marked box on the model slice lies in a strip about some proper wall of half-width \(8K/J\) (a coordinate moves at most \(5/J\) across the enlarged box). Eliminate a coordinate outside the proper subset, integrate first in one inside it, and use \(x_i\ge t\). The other free coordinates have range in \([0,1]\), and changing the eliminated coordinate has absolute Jacobian one. One wall contributes at most \(2(8K/J)t^{-K}\). Count the labelled walls separately in each degree, including all singleton tests. Thus \(\mu_s\beta_s=O_{\rm tables}(1/J)\). The prime atom contributes zero. A product with a whole score of bound \(M\) times a decomposed score of bound \(d\) changes its product of means by at most \(2Md\,(\mu_{\rm whole}\beta)(\mu_{\rm dec}U)\). This applies also to the terminal term. Set
   \[
     H_J=(\mu_L\beta_L)(\mu_R U)+(\mu_L U)(\mu_R\beta_R).
   \]
   The sum of the changes in (1) and the two charges (3) is at most \((2B+C)H_J\). Choose \(J\) with that bound \(<\eta_0\). This fixes both guards and all whole factors before \(X\) is taken large. In an ordered box product with \(m_b\) primes in each equal fine bin \(b\), use coefficient \(1/\prod_b m_b!\) when summing over labelled prime slots in bin order, so a squarefree input has weight one. Removing repeated primes from the independent box sums costs \(O(X^{1-t+o(1)})\) in global squared norm, since their support has size at most \(2X\sum_{j\ge Z}j^{-2}\). Cauchy with a factor of norm \(X^{1/2+o(1)}\) costs \(o(X)\) per target. The squarefree physical comparison itself is exact.

4. Write \(H_X(N)=\sum_{v+z=N}w_L(v)w_R(z)\). The sharp overlap contains \((X/4,X/2]\) up to endpoint rounding for each target in the statement. Removing both shoulders on both intervals costs at most \(4\Delta+O(1)\), so \(H_X(N)>X/5\) eventually. For each decomposed/whole product, replace the whole factor by its profile times the DS divisor model. The signed subinterval and residue-class estimates, followed by Abel summation, give its model as the two means times \(H_X(N)\mathfrak S_{R_0}(N)\), with error \(\mathfrak S_{R_0}(N)o(X)+o(X)\) uniformly in the quarter interval. Section 2 identifies the estimates, normalizations and error bounds. Add the finitely many terms with their signs. Steps 2–3 and (2) give coefficient at least \(b\). \(\mathfrak S_{R_0}(N)\ge1\) on even targets. The asserted \(bX/8\) follows for large \(X\). Thus on failures the physical minus model convolution is \(\le-bX/8\).

5. Sum over \(A\), use DS grid Fourier inversion on \(P_X=16X^2+1\), then the triangle inequality. A fixed one of the finitely many centered whole/decomposed products has absolute mixed test \(\gg_{b,\rm tables}Xm\). For a decomposed trapezoid integrate its superlevel sharp-subinterval weights over heights in \([0,1]\). The triangle inequality and averaging select a single sharp subinterval with the same lower bound up to a fixed factor. The centered whole factor and its profile remain fixed in this selection. For every such subinterval the common-parameter decomposition of §4 has the saved upper-spectrum terms and the DS rectangle bounds. The centered whole prime boxes satisfy both DS step windows (§2). Hence the branch contradiction of DS §2.7, equivalently X1B §8, makes this test smaller than any fixed positive multiple of \(Xm\) eventually. All bounds are uniform in the two selected endpoints and in \(A\). This excludes \(A\) as stated. For any \(\varepsilon>0\) choose \(t<a<\min(t+\varepsilon,1/6)\). Apply the DS quarter cover to the failures in \([X,2X]\) and enlarge the constant on the finite initial range. Summing the dyadic bound also gives the cumulative estimate since \(a>0\). [DS, Lemmas K, G, G′ and Theorems V, C](../DOUBLE-SIEVE-PLAN.md) · [X1B §§6–8](X1B-LEAN-READY.md)

## 2. The model, prices and parameter choices

**[Proved] One product.** Let \(W\) be \(\ell\) times a decomposed score on its squarefree rough support with its ramp, \(V\) be a boxed whole arithmetic weight with the opposite ramp, and \(\rho_V\) its continuous profile. Write \(m_D=\mu D,\ v=\mu\widetilde V\), where \(\widetilde V\) is the dimensionless box assignment including its prime value. The model for \(W*V\) replaces **only** \(V\) by \(\rho_V g\). Here \(R_0^{\rm mod}=\lfloor X^{1/30}\rfloor\) (distinct from the prime residual \(R_0\)), \(g(z)=\sum_{e\le R_0^{\rm mod},\,e\mid z}w_e\) on the support, \(d_e(N)=1_{(N,e)=1}/\varphi(e)\), and
\[
 \sum |w_e|\ll X^{1/30}L^2,\qquad
 \sum w_e d_e(N)=\mathfrak S_{R_0^{\rm mod}}(N)\ge1\quad(N>0\ {\rm even},\ R_0^{\rm mod}\ge2),\quad L=1+\log(2X).
\]
Use the exact continuous prime measures \(du/\log u\) clipped at \(Z\) and the original fine intervals. Multiply their product-count increments on \((z-1,z]\) by \(\ell w_s(z)\) and the same box coefficients as the whole weight. This defines \(\rho_V\). At degree one use the single box \([Z,2X]\) with the prime score, so its density on the support is the unit-interval average of \(\ell/\log u\). In degree \(k\ge2\), with \(u_i=X^{x_i}\), (6.2) of X1B gives the density as the convolution of the \(1_{B_i}(x)/x\) at \(\log z/\ell\). One bounded factor and translation in \(L^1\) of another bounded-variation factor give the uniform Lipschitz bound there. Clipping at \(\log Z/\ell=t+O(1/\ell)\) changes it by \(O(1/\ell)\). On each full ramp
\[
 \rho_V(z)=v w_s(z)+O_{\rm fixed}(1/\ell),\qquad
 \|\rho_V\|_\infty+\mathrm{Var}_{\mathbb Z}\rho_V=O_{\rm fixed}(1).
\]
The prime unit average has the same estimates directly on these supports. These statements include both endpoints and boxes of limiting mass zero. Squarefree deletion uses this same profile. [X1B §6, (6.2), and §7](X1B-LEAN-READY.md) · [DS, Lemmas M2 and G](../DOUBLE-SIEVE-PLAN.md)

For a sharp subinterval \(I\) of either support the untrapezoided weight \(W^\sharp\) satisfies
\[
 \sum_I W^\sharp=m_D\#I+o(X),\qquad
 \left|\sum_I W^\sharp(1_{u\equiv b\bmod e}-d_e(b))\right|
 \ll_\nu X^{1-t/2+\nu}\quad(1\le e\le R_0^{\rm mod}).
\]
Both are uniform in endpoints. In X1B §6's one-free-prime proof each of our finite tests, with other primes fixed, cuts the free prime into intervals. For \(J\) use the finite union of rectangular bins of §4. In the mean replace prime measures one at a time, at total cost \(O(X^{1-t/2}L^{O(1)})\). The moving rough cutoff on the normalized slice costs \(O(X/\ell)\). In a unit residue the nonprincipal character estimates after fixing the complementary product \(v'\) cost \(\ll \sqrt{X/v'}L^{O(1)}\) per interval. Summing to \(v'\le2X/Z\) gives the stated class bound. In nonunit classes the discrepancy is zero because \(e<Z\). These arguments also apply to \(U\). Apply the prefix form of Abel summation twice with test \(w_{\rm dec}(u)\rho_V(N-u)\), of bounded variation uniformly in \(N\). First remove each residue restriction, summing its error against \(|w_e|\). Next replace \(W^\sharp\) by its mean in the single remaining common sum. Finally use the uniform profile approximation. This gives, with the slots in either order,
\[
 (W*(\rho_Vg))(N)
 =\mathfrak S_{R_0^{\rm mod}}(N)\{m_D v\, H_X(N)+o(X)\}
   +O_\nu(X^{1-t/2+1/30+2\nu}).                                      \tag{5}
\]
Take \(2\nu<t/2-1/30\). In particular the common \(o(X)\) is multiplied by the singular series. The residue errors have already been summed absolutely. No sign restriction on \(m_D\) was used. With exact profile and squarefree whole convention, repeated primes cost zero in (5). [X1B (7.1)–(7.2)](X1B-LEAN-READY.md) · [DS, Lemmas K, G(a),(b),(d)](../DOUBLE-SIEVE-PLAN.md)

**[Proved] Price ledger.** In the table, the coefficient multiplies the common \(H_X(N)\mathfrak S_{R_0^{\rm mod}}(N)\). Write \(\overline u,\underline u\) for upper and lower certified endpoints of the appropriate mean. Tildes denote the boxed whole score. Entries before the last line can use unboxed \(\mu R_j\) and the price on the last line once.

| Arithmetic term | Model coefficient or safe charge | Justification |
|---|---|---|
| \(+[D_1,P]\) | Credit \(\underline{\mu_LD_1}\cdot1\). | The one-prime whole box has limiting mass exactly one. |
| \(-[D_j,R_{j-1}],\ 2\le j\le n\) | Subtract the maximum of the four endpoint products for \(\mu D_j,\mu R_{j-1}\). | Equation (5), with the positive part already taken at each type, including the prime. |
| \(-M_i[U_{s(i)},R_{h_i}]\) | Subtract \(T_i=M_i\overline{\mu_{s(i)} U}\,\overline{\mu_{s(h_i)}R_{h_i}}\). Use \(\min(T_{n-1},T_n)\). | The protected residual is pointwise bounded by the constant on its own slot. This cost uses the total rough mass, prime included. Choosing an orientation commutes with taking an upper bound in this specified sense. |
| \(-C[\beta_L,U_R]-C[U_L,\beta_R]\) and the whole-label changes in the preceding rows | Subtract \(\eta_0=10^{-12}\) once. The two guard charges alone are \(CH_J\). The label changes cost at most \(2BH_J\). | Section 1, steps 2–3. All terms carry the same ramps, including the guards. |

In ordinary left-to-right multiplication the shared first four terms are
\[
 D_1^L P^R-R_1^L D_2^R-D_3^L R_2^R-R_3^L D_4^R .
\]
For compact225 follow these by \(-M_3 U_L R_4^R\). For final970 and cm179 follow them by \(-D_5^L R_4^R-R_5^L D_6^R-M_5 U_L R_6^R\). In both cases finish with \(-C\beta_L U_R-C U_L\beta_R\), using the boxed version of every whole score. This specifies the arithmetic orientation of every price in the three ledgers.

Thus for the three frozen chains the number of ordered products is \(n+3\) including the terminal and both guards. Coefficients \(M_i,C\) may be kept outside the mixed tests. The pigeonhole constant then uses the **sum of absolute multipliers**. For instance if the unscaled tests are all \(<bXm/(16(1+n+M_i+2C))\), their weighted sum is \(<bXm/8\). The common inward ramps appear exactly once per slot per term, giving a single overlap and no ratio of ramp lengths. Profile convergence, the class power saving and the analytic deletion errors tend to zero with \(X\) for the already fixed data. Their absorption uses the difference between \(bX/5\) and \(bX/8\). [X1B §§7–8](X1B-LEAN-READY.md) · [X2 terminal costs](X2-LOWER-EXPONENT.md)

**[Proved] Common choice order.**

1. Freeze \(t\), both layouts, coefficients, scales, chamber mass bounds, both maxima used at the last step, orientation \(i\) and the positive lower bound \(b\). Compute (4), including the chosen terminal, in dimensionless units. Fix an integer \(J\) making \((2B+C)H_J<10^{-12}\). A constructive test is to replace each \(\mu_s\beta_s\) by \(16K N_s t^{-K}/J\), where \(N_s\) counts defining proper walls with labelled subsets, summed over degrees. Use the certified upper bounds for \(\mu_s U\). This also permits an entirely rational choice of \(J\). It is an analytic fine-box choice. The numerical mass tables in §3 use the original chambers.
2. Given an output exponent \(\theta'>t\) choose \(t<a<\min(\theta',1/6)\). Use \(R=X^\rho,\ \rho=1/60\), the ordinary level \(h\le(1+t)/2\), and the grid short-side slack \(\sigma=(a-t)/8\). In all four layouts \(y=1/8+t/4\) in exponent units. The undilated gap from \(1/8+a/4\) is \((a-t)/4=2\sigma\). Use X1B §3 at these fixed parameters (including its circle-to-grid change) for **all** interval-clipped prime dilations with the fixed coefficient bound and box comparability from §4. Obtain a uniform square saving \(\delta_A>0\) for the grid family, before choosing a prefix. The cutoff slack here depends on \(a-t\). X1B §4's fixed old-layout value \(1/1200\) cannot be used for all \(a\downarrow t\).
3. A sufficient strict choice is
   \[
   0<r<\min\{\sigma/4,(a-t)/16,\delta_A/32,\rho/8,10^{-4}\},\quad
   D_0=X^r,\quad\lambda=r/10,\quad e_c=r/1000 .
   \]
   The prime-side proxy \(t_0=4/15,\ a_0=4/15+4r\) gives precisely \(R_0^{\rm mod}, R,\lambda,e_c\) above. Then \(h+r<(1+a)/2-r\), \(t+r+\lambda<a\), \(2r<\sigma\). Hence \(O(X^{y+2r})<X^{1/8+a/4-\sigma}\) eventually, including fixed dyadic constants. The stopped short dyad satisfies \(X^r/2<N\le X^{a-\lambda}/4\) eventually. Here \(r>4\lambda,\ 11e_c<\lambda,\ 2\lambda<\min(1/8,\rho)\). For upper-spectrum envelope deletion choose its free power loss \(\delta'>0\) with \(4e_c+\delta'<\min(\rho,a)\).
4. For the output subdivision choose \(0<\xi<\min(e_c/10,\delta_A/32,(1-\gamma_{\max})/8)\), where \(\gamma_{\max}<1\) is the largest **active moving** wall exponent in a frozen two-side term (omit the last restriction if there are none). Take subsequent divisor losses sufficiently small relative to these positive margins and to \(t/2-1/30\). The one global freezing error has squared norm \(O((X^{1-\xi}+X^{\gamma_{\max}})X^{o(1)})\). The sum of the other, bare two-smooth errors has restricted square \(O(X^{1-\delta_A+4r+2\xi+o(1)})\) by the triangle inequality on norms over \(O(X^{2r+\xi}L^{O(1)})\) prefix pairs and output pieces. The stopped terms keep their true moving endpoints, with their integer mode tests. The separate global rough-squareful deletion has squared norm \(O(X^{1-t+o(1)})\). These savings are additive. Now take \(X\) large uniformly in all actual subintervals and targets. [X1 §B](X1-TYPEI2-EXPONENT.md) · [X1B §§3–4, 7–8](X1B-LEAN-READY.md)

**[Proved] Whole-factor inputs to the branch.** Put \(F=\widehat{V-\rho_V g}\), \(F_d=\widehat{V-\rho_V\,d1_{(\cdot,d)=1}/\varphi(d)}\), extending by zero outside the physical support. For every \(1\le d\le X,\ H'\ge1,\ dH'\le X\), X1B (8.1) bounds the sum of squares of the \(H'\)-term progression sums of the step-centered sequence by \(CL^{K'}(XH'+X(H')^2/X^t)\). This applies to each residual and each boundary indicator by finite prime-box summation. For the one-prime layer in \(P\) **or in a residual**, repeat the proof of (8.3) with one dyadic prime interval. After subtracting the principal \(du/\log u\) integral the Mellin transform is the single error \(O(\sqrt{P_1}L^{O(1)})\) of DS Lemma T and Abel. There are no mixed main/error terms. The log-window Plancherel and additive-window steps (8.4), the clipping, ramp Abel estimate and character orthogonality in §8 apply literally. The continuous density is \(1/\log u\) on the interval. On nonunit classes the same \(p\mid d,\ p\ge Z\) bound applies. This proves (8.1) for degree one as well. The comb estimate (8.2) then bounds the normalized step-window energy by \(CXL^{K'}(\max(w,d/X)+X^{-1/8})\) on \(\|d\alpha\|\le w\). Its application allows tests of modulus at most \(2|F_d|\) there. Norm \(O(XL^2)\), low rich mass \(\le X^{1-1/200}\) and the simultaneous high envelope \(|F-F_d|\le X^{2e_c}X/B_{\rm arc}\) follow as in X1B §8, using the bounded variation above. The squarefree deletion cancels in this envelope and is charged in the step variance after summing residue classes. [X1B (8.1)–(8.4)](X1B-LEAN-READY.md) · [DS, Lemmas W1–W4, T and Theorem V](../DOUBLE-SIEVE-PLAN.md)

The numerical Theorem C in the original DS plan has \(a>2/15\). Its branch argument applies with the generalized rectangle and whole-factor inputs just verified and \(1/8<a\), followed by the same combinatorial quarter cover.

Off the rich grid \(|\widehat A|<m/L^5\) the global norms cost \(o(Xm)\). On the low rich grid use the low whole mass and Cauchy. On the high rich grid delete the saved squares using \(m\|F\|_2\|T\|_{2,\mathrm{high}}\). The good-row argument would give a step \(d\le X/N\) and mass at least \(X^{1-2\lambda}/(2L^5)\) at \(\|d\alpha\|\le2X^{2\lambda}/N\). The step window and \(2\lambda<1/8\) imply \(N\ll L^{K'+5}X^{4\lambda}\), contradicting \(N>X^r/2\). For a decomposed ramp its layer-cake formula is exact at integer inputs up to a null set of heights. For \(0<u<1\) its superlevel interval has endpoints \(l_s+u\Delta,\ u_s-u\Delta\). Choosing this height is after the full mixed test over \(A\). The whole factor, \(r\), the saving constants and the validity threshold in \(X\) are uniform. [X1B §8, closing](X1B-LEAN-READY.md) · [DS §2.7, branch argument](../DOUBLE-SIEVE-PLAN.md)

## 3. Exact certificate for a kernel

**[Checked by audit.py with fresh masses and by x2b_chambers.py]** The frozen integer tables are the inputs. The chamber exports below contain one record for every open chamber, including its integer score vector and both mass numerators. A checker may regenerate them in degree order, or verify the records against this specification. Mesh indices start at zero. Mathematical branch numbers start at one. Unspecified coefficients are zero. [Original integer replayer](../scratch-x2/replay.py) · [Two-slot replayer](../scratch-x2/mixed_replay.py) · [Chamber exporter and independent score/price reducer](../scratch-x2/x2b_chambers.py)

### 3.1 Integer inputs and feature counts

**[Checked by x2b_chambers.py, with mesh values from frozen files].** Use \(S=10^7\) for the score denominator and \(Q=10^{22}\) for the mass unit. In this section \(L_g,h_g,y_g\) are integers with denominator \(H\). Write \(K_p\) for the ascending list of prime-bin lower edges, \(O\) for the side edges and \(A_g\) for the aggregate edges. For every listed mesh \(A_g\) consists of the first three entries of \(O\). \(L_g/H=t,\ h_g/H=(1+t)/2,\ y_g/H=1/8+t/4\). All files have one marked prime per \(F,J\), smaller-side-only \(J\), and constant coefficients on each bin.

| Mesh | \((H,L_g,h_g,y_g)\) | \(K_p\) | \(O\) |
|---|---|---|---|
| compact225, both slots | (3600,464,2032,566) | 464,566,928,1104,1466,1800,1916 | 1104,1568,1800,2032 |
| final970, both slots | (1680,216,948,264) | 216,264,300,316,366,432,468,474,516,560,648,684,708,732,894 | 516,732,840,948 |
| cm179, left | (17184,2208,9696,2700) | 2208,2331,2454,2577,2700,3072,3232,3744,4416,4788,4848,5280,5728,6624,6996,7242,7488,7764,8040,8316,8352,8592,8832,8868,9144,9420,9696 | 5280,7488,8592,9696 |
| cm179, right | (8592,1104,4848,1350) | 1104,1227,1350,1536,1616,1872,2208,2394,2424,2640,2864,3312,3498,3621,3744,3882,4020,4158,4176,4296,4416,4434,4572,4710,4848 | 2640,3744,4296,4848 |

For an interior point put \(z_i=Hx_i\), \(z_T=\sum_{i\in T}z_i\), \(b_i=\#\{v\in K_p:v\le z_i\}-1\). For any list \(G\) define \(B_G(z)=\#\{v\in G:v\le z\}\). Implement these tests by integer cross multiplication. Form a multiset of keys as follows.

1. Emit the key \(\mathtt{1}\) once. For each nonempty proper subset \(T\) with \(z_T<h_g\), append its nondecreasing prime-bin indices as period-separated decimal integers. The prefix is \(\mathtt{I}\) for a singleton, and \(\mathtt{I}B_{A_g}(z_T)\) for \(|T|\ge2\), where the bin number immediately follows the letter. For example \(\mathtt{I.5}\) and \(\mathtt{I0.0.0}\) are distinct keys. Count choices of **indices**, including multiplicity when several primes fall in the same bin.
2. For each \(i\) with \(z_i<y_g\) set \(V=[k]\setminus\{i\}\). Emit \(\mathtt{F.}b_i\) once for every \(\varnothing\ne T\subsetneq V\), namely \(2^{k-1}-2\) times. For each unordered pair \(\{T,V\setminus T\}\) of this kind emit \(\mathtt{J}B_O(\min(z_T,z_{V\setminus T}))\mathtt{.}b_i\) once. One can require that \(T\) contain the least index of \(V\), or use the smaller of the two complementary bit masks. Both enumerate each split once, including splits whose sums have equal bin labels. At \(k=2\) both counts are zero.
3. For each active branch \(j\) sum the integer coefficient of each emitted key with multiplicity, giving \(d_j\). The score is \(d_j/S\). The prime atom emits only \(\mathtt{1}\). Require \(S>0,\ D_1(\pi)=1\), finitely many integer entries of the stated kinds, sorted distinct bin edges, the admission inequalities above, and the specified prime/side/aggregate cuts. In a two-half manifest use only odd branches on the first mesh and even branches on the second. Its empty opposite-parity rows and the right-hand dummy first row \(\{\mathtt{1}:S\}\) are serialization padding. The fields *tail*, *level* and *extra* in these four inputs do not change a chamber. Perform the full cuts at all six composite degrees. [compact225 coefficients](../scratch-x2/records/compact225.json) · [final970 coefficients](../scratch-x2/records/final970.json) · [cm179 left coefficients](../scratch-x2/records/cm179-left.json) · [cm179 right coefficients](../scratch-x2/records/cm179-right.json)

### 3.2 Enumerating the chambers and triangulating them

**[Proved]** Work in \(z\)-coordinates on the closed polytope \(L_g\le z_0\le\cdots\le z_{k-1}\), \(\sum z_i=H\). Use full relative-dimensional open pieces. The prime atom is outside this enumeration. The ordered cut list defines the bit positions in the exported chamber IDs.

* For \(i=0,\ldots,k-1\), then \(b\) increasing in \(K_p\cup O\cup\{H-z:z\in O\}\), include \((\{i\},b)\) if \(L_g<b<H-(k-1)L_g\).
* For \(j=2,\ldots,k-2\), each size-\(j\) subset \(T\) in lexicographic order, then each \(b\in O\) in increasing order, keep \(jL_g<b<H-(k-j)L_g\). Use \((T,b)\) if \((|T|,T)<(|T^c|,T^c)\) lexicographically, otherwise \((T^c,H-b)\). Remove duplicate pairs keeping the first occurrence, across the entire list. Each pair tests \(z_T=b\). The singleton stage already handles size \(k-1\) by complementation.
* At a cut intersect each current polytope with the two closed halfspaces. Split only when the vertex evaluations have both strict signs. Retain every full-dimensional piece. The zero faces have measure zero. Visit the negative child, then the positive child. In the chamber ID, bit \(j\) is one exactly when \(\sum_{i\in T_j}z_i>b_j\) at an interior point. The mesh, degree and bit vector specify one convex chamber uniquely.

All changes of an \(I\) coefficient occur at singleton, aggregate or level walls. Both sums in a \(J\) test are proper subset sums. The bin of the minimum is determined by their two bins, so changing their order within a bin changes no score. \(F\) only needs the marked-prime test. Sorting and roughness are faces of the initial simplex. Thus the key multiset is constant on each emitted chamber. The cut recursion proves coverage because the children tile the root with disjoint interiors.

To reproduce the cubature bounds, represent \(z\) by \((v_0,\ldots,v_{k-1},d)\), \(d>0,\ z_i=v_i/d\), reduced by the common gcd. Order the root vertices by \(i=0,\ldots,k-1\). Vertex \(i\) has its first \(i\) coordinates \(L_g\), and all other coordinates \((H-i L_g)/(k-i)\). Start with one facet opposite each root vertex. When clipping, preserve original vertex order on each strict side. Append the old zero vertices in old order, followed by the new edge intersections, looping first through positive vertices and within each through negative vertices in order. If endpoint integer wall evaluations are \(a>0,\ c<0\), the new homogeneous vector is \((-c)v_++a v_-\), **including** its denominator coordinate, reduced after addition. An edge is characterized by the common incident face having exactly its two endpoint vertices. Equivalently keep pairs with at least \(k-2\) common active hyperplanes and no third vertex incident on all of them. The new vertex carries the common active planes and the cut plane. An old zero vertex gains the cut plane. Unsplit supporting cuts need no new labels. The coordinatewise **sum** of the homogeneous vertex vectors is a relative interior point because all denominators are positive. Any strictly positive barycentric combination suffices for scoring.

Use a pulling triangulation with the first vertex of each current face as apex, in the order inherited from the full chamber. For a simplex face return its ordered vertices. Otherwise cone the apex to the triangulations of all facets of this face that miss the apex. Such facets are the inclusion-maximal intersections of the face with full-polytope facets missing the apex, of the requisite face dimension. The cones tile a convex polytope up to boundary overlaps by extending each ray from the apex to its last point on the boundary. For each resulting \(k\)-vertex simplex \(T\), the volume in the unit \(x_0,\ldots,x_{k-2}\) chart is
\[
 V(T)=\frac{|\det(v_{a,0},\ldots,v_{a,k-2},d_a)_{a=1}^{k}|}
 {H^{k-1}(k-1)!\prod_a d_a}.
\]
Check positivity and, separately in each degree, \(\sum_T V(T)=(1-kt)^{k-1}/(k!(k-1)!)\). Translate by \(t\), scale the residual simplex and take one of the \(k!\) equal permutation regions to obtain the right member. All integrals here use the sorted chart. Its density already accounts for permutation symmetry. [Rational clipping and triangulation](../scratch-x2/poly.py)

### 3.3 Directed enclosure of a simplex mass

**[Proved]** The mass of \(T\) is the integral of \(f(x)=\prod_i x_i^{-1}\) in the coordinate volume above. All operations are rational. For each coordinate find its least and greatest vertex values \(l_i,u_i\) in unit \(x\)-coordinates. Put \(c_i=(l_i+u_i)/2\), \(q_i=\lceil1024(u_i-l_i)/(u_i+l_i)\rceil/1024\). Use orders \(s=1,2,3,4,5\). At order \(s\), for \(j=0,\ldots,s\) and each weak composition \(\alpha_1+\cdots+\alpha_k=s-j\), use the barycentric node \(\lambda_i=(1+2\alpha_i)/d,\ d=k+2(s-j)\), with weight **per node**
\[
 \omega=(-1)^j\frac{(k-1)!\,d^{2s+1}}{4^s j!(k+2s-j)!}.
\]
Check \(\sum\omega\lambda^e=(k-1)!\prod e_i!/(k-1+\sum e_i)!\) for every \(\sum e_i\le2s+1\). Permutation invariance permits one nonincreasing exponent vector per orbit. The right member is the normalized integral on a simplex, by successive beta integrals. This proves polynomial exactness after an affine map to \(T\). Put \(W=\sum|\omega|\).

Let \(h_m(q)\) be the coefficient of \(u^m\) in \(\prod_i(1-q_i u)^{-1}\). Compute through \(m=12\) by multiplying truncated series, starting with \(h_0=1\). At \(r=2s+2\) set \(\lambda_*=(r+k)\max_i q_i/(r+1)\). Skip the order if \(\lambda_*\ge1\). Otherwise set \(E_s=(1+W)h_r(q)/(1-\lambda_*)\). Use the first such order with \(E_s\,\mathrm{tol}<1\), or use order five when \(\lambda_*<1\) there. Fail if no order qualifies. The identity
\[
 (m+1)h_{m+1}=\sum_{|\alpha|=m}q^\alpha\sum_i(\alpha_i+1)q_i
 \le(m+k)\max_i q_i\,h_m
\]
bounds the tail of the product of the reciprocal Taylor series about \(c_i\). The polynomial through degree \(2s+1\) integrates exactly, and the expectation and signed quadrature have norms \(1,W\). Hence the expectation error for \(f\) is at most \(E_s/\prod_i c_i\). The tolerance selects the order. Every retained remainder enters the price.

At a node let \(x(\lambda)\) be the affine combination of the simplex vertices after scaling by \(1/H\). Compute
\[
 U_T=\sum_{\rm nodes}\omega\,\lfloor Q f(x(\lambda))\rfloor,\quad
 e_T=Q E_s/\prod_i c_i+W,\quad
 a_T=\max(0,\lfloor V(T)(U_T-e_T)\rfloor),\quad
 b_T=\lceil V(T)(U_T+e_T)\rceil .
\]
The \(W\) covers downward rounding at nodes of either sign. Add the integer endpoints across simplices in one chamber to obtain \([a,b]/Q\). Grouping chambers with identical feature vectors after this operation leaves the reducer unchanged. Use \([Q,Q]/Q\) for the separately tagged prime. [Exact moment and mass implementation](../scratch-x2/mass.py)

### 3.4 The final rational comparison

**[Proved]** At a chamber or the prime let \(p=S\) for the prime and \(p=0\) otherwise. Given the integer scores \(d_j\), set \(r_1=\max(0,d_1-p),\ r_2=\max(0,p-d_2),\ r_j=\max(0,r_{j-2}-d_j)\) thereafter. Each recursion runs entirely in one mesh. For a mixed certificate compute only the active parity using its own prime value and scale. Write \([a_c,b_c]\) for the integer mass enclosure, including the prime. On each branch compute
\[
 D_j^-=\frac{\sum_c\min(a_cd_j(c),b_cd_j(c))}{SQ},\quad
 D_j^+=\frac{\sum_c\max(a_cd_j(c),b_cd_j(c))}{SQ},\quad
 R_j^-=\frac{\sum_c a_c r_j(c)}{SQ},\quad R_j^+=\frac{\sum_c b_c r_j(c)}{SQ}.
\]
Also compute \(M_j=\max_c r_j(c)/S,\ U_s^+=\sum_c b_c/Q\). In these three files the prime scores are \(1,1,0,\ldots,0\) and all \(R_j(\pi)\) for \(j\ge1\) vanish. The prime still enters every constant mean. Put
\[
 P_j^+=\max\{uv:u\in\{R_{j-1}^-,R_{j-1}^+\},\
                         v\in\{D_j^-,D_j^+\}\},\qquad
 T_i=M_iU_{s(i)}^+R_{2n-1-i}^+ .
\]
The single strict inequality needed after those definitions is
\[
 \boxed{\quad b_{\rm cert}=D_1^--\sum_{j=2}^n P_j^+
                  -\min(T_{n-1},T_n)-10^{-12}>0.\quad}                 \tag{6}
\]
The rectangle of endpoint possibilities contains each actual pair of means even when both slots draw on the same chamber masses. All three use this endpoint formula. The index chosen for the constant is \(3,5,5\), respectively. The \(9/70\) object here is the six-branch alternating chain. The ten-rule X2 tensor at that exponent has a separate file and margin.

**[Checked by audit.py and x2b_chambers.py]** These are the exact values of (6), after the terminal cost and allowance, per unit common overlap.

| Witness and exponent | Exact \(b_{\rm cert}\) | Simpler lower bound | Prime-cell lists and active nonzero entries in branch order |
|---|---|---:|---|
| compact225, \(29/225\) | \(23195005217329561118692999615427532526220862146050379/2000000000000000000000000000000000000000000000000000000000\) | \(1/87000\) | 96 lists. 34, 38, 13, 30 entries (115). |
| final970, \(9/70\) | \(11843188127597220308773886756181934963571012437119189/2500000000000000000000000000000000000000000000000000000000\) | \(1/220000\) | 766 lists. 103, 124, 87, 92, 59, 87 entries (552). |
| cm179, \(23/179\) | \(134663449645391577723679050515178558481886497779948659/5000000000000000000000000000000000000000000000000000000000\) | \(1/38000\) | 3,528 + 1,502 lists. 346, 191, 256, 175, 254, 171 entries (1,393). |

The exact term-by-term prices, including both terminal candidates, score peaks, signed and residual means and input digests, are supplied for each witness. The \(>1/14000\) in the referee's recommendation belongs to the separately frozen *gain179* at the same exponent. [compact225 ledger](../scratch-x2/records/x2b-compact225-ledger.json) · [final970 ledger](../scratch-x2/records/x2b-final970-ledger.json) · [cm179 ledger](../scratch-x2/records/x2b-cm179-ledger.json) · [gain179 record](../scratch-x2/records/gain179-result.json)

| Mesh | Chambers in degrees \(2,3,4,5,6,7\) | Simplices in those degrees | Composite feature vectors | tol |
|---|---|---|---:|---:|
| compact225 | 7, 31, 93, 236, 495, 291 | 7, 51, 292, 1469, 4888, 3289 | 810 | \(10^6\) |
| final970 | 15, 123, 459, 890, 1210, 293 | 15, 214, 1718, 7809, 22453, 2406 | 2578 | \(10^6\) |
| cm179 left | 21, 274, 1273, 3589, 8408, 4498 | 21, 507, 5733, 44855, 314563, 228540 | 16504 | \(10^5\) |
| cm179 right | 19, 219, 752, 1555, 2701, 938 | 19, 399, 3106, 16053, 70678, 23497 | 5455 | \(10^5\) |

The largest single-chamber width \(b_c-a_c\) and the sum of all chamber widths, respectively, are the following integer numerators over \(Q\). These show the actual integration precision after charging the Taylor remainder as well as integer rounding.

| Mesh | Largest width numerator | Total width numerator |
|---|---:|---:|
| compact225 | 27912993968170157 | 106235798264630232 |
| final970 | 1245695567866760 | 11191176834580102 |
| cm179 left | 9453879998686369 | 107315758539901259 |
| cm179 right | 9453879998686369 | 98186964196250666 |

Each compressed JSON-lines export starts with its layout, branch indices, input hash, \(S,Q,\mathrm{tol}\), tagged prime and data schema. Each following row gives the degree, positive cut mask in hexadecimal (bit zero is the first cut), homogeneous interior point in \(z\)-coordinates, simplex count, integer lower and upper mass, and active integer scores. The ledger includes the SHA-256 of that export. Kernel validation uses the signed reducer, polynomial moments, triangulation and outward remainder. A digest identifies the version. [compact225 chambers](../scratch-x2/records/x2b-compact225-chambers.jsonl.gz) · [final970 chambers](../scratch-x2/records/x2b-final970-chambers.jsonl.gz) · [cm179 left chambers](../scratch-x2/records/x2b-cm179-left-chambers.jsonl.gz) · [cm179 right chambers](../scratch-x2/records/x2b-cm179-right-chambers.jsonl.gz)

**[Proved and checked by x2b_chambers.py] A numeric boundary guard.** Every \(\max|D_j|\) and \(M_j\) for these files is \(\le400\), and every upper total mass is \(<5\). Hence \(B\le400+6\cdot400^2=960400\) in (4). One may take \(C=10^6,\ J=10^{36}\) for all three. Counting even every possible integer proper-sum threshold between zero and \(H\) gives \(N_s<2^8(17184+1)<5\cdot10^6\). Since \(K=7,\ t^{-K}<8^7\), the combined cost of both guards and all changed means is at most
\[
 (2\cdot960400+10^6)\,10\,\frac{16\cdot7\cdot(5\cdot10^6)\cdot8^7}{10^{36}}
 <4\cdot10^{-14}<10^{-12}.
\]
The fine \(J\)-partition occurs in the existence proof. Computing the finite witnesses uses the four chamber lists above.

To reproduce from the scratch directory, run

    ./limited.sh audit.py G225 G70 G179 --fresh
    ./limited.sh x2b_chambers.py compact225
    ./limited.sh x2b_chambers.py final970
    ./limited.sh x2b_chambers.py cm179
    ./limited.sh x2b_check_export.py compact225 final970 cm179

The read-only archive checker also compares every exported integer score to the separate subset evaluator and re-adds every price from the packed masses. [Archive checker](../scratch-x2/x2b_check_export.py) · [Verified read-back of all five witnesses](../scratch-x2/work/x2b-exports.log)

The exporter rebuilds the geometry, uses complement bit masks for unordered splits, explicitly tags the prime, and compares its independently accumulated mean intervals, terminal price and net to the frozen results. [Fresh compact225 audit](../scratch-x2/work/x2b-G225.log) · [Fresh final970 audit](../scratch-x2/work/x2b-G70.log) · [Fresh cm179 audit](../scratch-x2/work/x2b-G179.log)

## 4. Column admissibility and the DS5 interface

**[Proved] Exact scope of Theorem 1B.** Its conclusion is a power saving for the squared norm of a **bare two-smooth box** on the assigned high rich grid, uniformly for \(A\subset[X,2X]\), \(|A|\ge X^a\). Use \(Y,D_1',D_2'\ge1\), \(K_0^{-1}X\le YD_1'D_2'\le K_0X\), \(Y\le X^{1/8+a/4-\sigma}\), individual dyads intersected with intervals, and one joint product interval in \([X/8,2X]\). The two long coefficients here are both \(1\). The short sequence must be divisor bounded and satisfy the **divided** nonprincipal, divisor- and unit-masked twist bound on every subinterval, at \(|\tau|\le X^4\). The case needed is a prime restricted to an interval and then dilated. The theorem's hypotheses and the assignments in these witnesses are as follows. [X1 Theorem 1B and §B](X1-TYPEI2-EXPONENT.md) · [X1B §§1–4](X1B-LEAN-READY.md)

| Score | Physical integer sum on squarefree rough \(n\) | Analytic inputs |
|---|---|---|
| Constant \(U\), including in both guards and the terminal majorant | One rough cofactor, marked divisor \(d=1\). | Single-cofactor prefix and ordinary Type I estimate of PAPER Lemmas 7.2 and 5.3, with stopped row modes. No two-smooth estimate is needed. |
| \(I\), singleton or tuple, with the optional aggregate bin | For each \(1<d<n\) whose distinct prime factors have the required sorted bins relative to \(n\), require \(d<n^h\) and, when present, \(n^\alpha\le d<n^\beta\). Count the rough cofactor \(n/d\). | Same single-cofactor argument. For fixed \(d\) and bin assignment, a condition \(n^\alpha\le p<n^\beta\) on \(p\mid d\) is \(p^{1/\beta}<n\le p^{1/\alpha}\). The aggregate condition is the same test for \(d\). The level is \(\ll X^h\). One prefix costs \(X^r\). No twist assumption on an arbitrary divisor sequence is needed. |
| \(F\), one short prime | Sum over \(n=p u v,\ p\ge Z,\ \log_n p\) in the specified short bin, with \(u,v>1,\ \Phi_Z(u)\Phi_Z(v)\). Use ordered \(u,v\). | X1B §4's two independent prefixes. Stopped terms are DS rectangles. The unstopped term is a box of Theorem 1B with short coefficient supported on one dilated prime, two smooth unit weights and a joint product cutoff. |
| \(J\), one short prime and a bin for the smaller split | Same ordered expansion, with one half times a finite sum of two-sided rectangular bin indicators as below. | The same stopped rectangles and the same bare-box hypotheses, with two extra long-side intervals. Bounds in X1B §§1–3 are uniform in these intervals. |
| \(P\), boxed \(R_j\) and \(\beta_s\) when whole | A fixed finite combination of prime products with the appropriate ramp, squarefree restriction and continuous profile. | X1B §§6, 8 and DS Theorem V as detailed in §2 above. The nonlinear positive part is taken on the type before boxing. A positive part of a Fourier polynomial is never passed to Theorem 1B. |

**[Proved] Verification for \(F,J\).** Before expansion impose \(u,v\ge Z\). On rough integers this is equivalent to \(u,v>1\). Keep these actual size restrictions in each expanded term. For a \(J\) bin \(b\), partition both sides into all exponent bins determined by \(O\), clipped to the physical range. For each \(c>b\) take one half of the ordered sum with indicators \(1_b(u)1_c(v)+1_c(u)1_b(v)\). For \(c=b\) take one half of the ordered sum with \(1_b(u)1_b(v)\). At fixed squarefree \(n\), the two orientations are distinct because \(u=v>1\) would force a square. Summing over \(c\ge b\) gives exactly the required smaller-bin count. Powers with endpoint 0 or 1 that are automatic on this range can be omitted. An interval of marked prime exponents crossing the cap is first intersected with \([t,y)\).

Write \(\Phi_Z=U_0+V_0\) using the stopped Möbius prefix of X1B §4, where \(U_0\) has divisors \(e<D_0\) of the product of primes \(<Z\), and \(V_0\) has first-crossing divisors \(D_0\le s,\ s/P^-(s)<D_0\) with suffix test \(\Phi_{P^-(s)}\). The exact split is
\[
 \Phi_Z(u)\Phi_Z(v)=U_0(u)U_0(v)+V_0(u)\Phi_Z(v)+U_0(u)V_0(v).
\]
For \(V_0(u)\Phi_Z(v)\), write \(u=s u_0,\ k'=p u_0 v\). The condition on the stopped prime is \(P^-(s)\le P^-(u_0)\), with a sentinel \(>2X\) for 1. For each fixed \((p,u_0,v)\) intersect the short dyad with the tests in \(s\). For an output interval \((C,E]\), prime band \([\alpha,\beta)\), moving group \(u\) in band \([g,h')\), fixed group \(v\) in band \([i,j')\), these four intervals are
\[
 C/k'<s\le E/k',\quad p^{1/\beta}/k'<s\le p^{1/\alpha}/k',\quad
 ((k')^g/u_0)^{1/(1-g)}\le s<((k')^{h'}/u_0)^{1/(1-h')},\quad
 v^{1/j'}/k'<s\le v^{1/i}/k'.
\]
Omit absent tests, add the dyad for \(su_0\) and its lower bound \(Z\). In \(U_0(u)V_0(v)\) put \(v=s v_0\), interchange the moving/fixed group and keep **all** of \(U_0(u)\) on the long side. Convert lower weak/strict endpoints \(z\) to \(\lceil z\rceil,\lfloor z\rfloor+1\), respectively. Upper weak/strict endpoints give \(\lfloor z\rfloor,\lceil z\rceil-1\). Empty intersections contribute zero. The interval in \(s\) and the comparison of least prime factors have separate exact Fourier expansions with logarithmic sums of coefficient bounds, as in X1B (4.2). All long-side tuples of the same product share the frequency indices. Divisor-bounded multiplicities and the finite tables fit the \(X^{e_c}\) bounds by taking the constituent losses smaller first. Combining identical size pairs leaves at most the square of the number of dyadic levels. These arguments apply uniformly after either superlevel-interval restriction. [X1B §4, stopped intervals and modes](X1B-LEAN-READY.md) · [PAPER Lemma 7.2](../PAPER-EXCEPTIONAL-23-160.md)

In \(U_0(u)U_0(v)\), freeze the remaining relative endpoints at the left ends of disjoint output intervals of ratio \(\le1+X^{-\xi}\). If a decision about \(d\mid n\) changes at exponent \(0<g<1\), \(d\asymp X^g\) and \(|n-d^{1/g}|\ll X^{1-\xi}\). Summing \(1+O(X^{1-\xi}/d)\) over all such \(d\) gives \(O(X^g+X^{1-\xi})\) on the entire support. The coefficient across all prefix choices is divisor bounded per output. This is the single global error in §2. Put \(u=e_1 u',\ v=e_2 v'\) and \(d_0=e_1e_2<X^{2r}\). The short atom is \(d_0p\). Dyadize positive integers from 1 and clip individual and product intervals. A nonempty box has three-scale product comparable to \(X\) with an absolute constant (one may use \(K_0\ge64\) for the sizes). The signs \(\mu(e_1)\mu(e_2)\), factor \(\ell\), fixed rational coefficients and the one-half in \(J\) are bounded external factors or part of the fixed allowed short amplitude \(O_{\rm tables}(L)\). All extend from rough squarefree sums by deleting their original rough squareful discrepancy in global squared norm before splitting the rough indicators.

For clarity, X1B §1 applied after dilation says that for any \(j\mid d_0p,\ 1\le v'\le2X\), nonprincipal \(\chi\bmod q,\ q\le\sqrt X\), any subinterval of the short dyad, and \(|\tau|\le X^4\), the sum with factors \(\chi(d_0p/j)1_{(d_0p/j,v')=1}(d_0p/Y)^{i\tau}\) is \(\ll_\nu \sqrt{Y/j}X^\nu\), including the fixed amplitude. Indeed \(j/(j,d_0)\mid p\). If this quotient exceeds one, at most one prime is possible. Otherwise the dilation factors out and the imprimitive masked prime estimate of §1 applies. The long coordinates use (1.1) with weight \(1\) and their own gcd masks. Section 2 of X1B partitions into exact gcd strata, projects the unit means, and uses the **same** joint output cutoff in all principal products. A half-open or closed integer interval can be encoded as \((l,h]\) by the endpoint rules above. Interpolate the two integer tests before the principal expansion as in X1B (2.1). Section 3 then gives the assigned **grid** square saving at our \(Y\), by the long-side reduction or its GRH-only retained fourth moment. Section 4 and the order in §2 above absorb the prefix-pair and freezing counts. Thus 1B is used precisely for the \(U_0U_0\) pieces of \(F,J\). [X1B (1.1), (2.1)–(2.3), §§3–4](X1B-LEAN-READY.md) · [Carbon audit of these column decompositions](RX2A-REFEREE.md)

### 4.1 What DS5 actually exports and what DS6 needs

**[Checked from DoubleSieve5Defs.lean, interface gap].** In namespace *Chief2.DS5Plan*, *admissibleWeights* is the proposition that under *DirichletLZerosOnLine*, for any three *TableOK* tables \(M,W,Q\) and \(29/225<a<1/6\), there is **one** \(p:\mathrm{Params}\), \(p.a=a\), that supplies admissibility for the three displayed weights
\[
 \mathrm{weight}(\mathrm{leftLayout},M,\mathrm{dsIv\ false}),\quad
 \mathrm{weight}(\mathrm{rightLayout},W,\mathrm{rightExtended}),\quad
 \mathrm{augmented}(Q).
\]
The last includes the fixed old left proper-divisor cover. *Admissible* itself asks for *dsNorm*, and an exact *Decomp* into two *Thin* pieces and rectangles satisfying *BoxDim* and *Modes*. The existential choice of \(p\) is already in the current source. The consumer *ds5_target_of_certificate_of* takes the admissibility, prime-whole and model-gap propositions as inputs. [DS5 definitions, Params and admissibility](../../Chief2/DoubleSieve5Defs.lean) · [DS5 closing](../../Chief2/DoubleSieve5Closing.lean)

There are three independent reasons this specific proposition does not instantiate the requested weights.

* Its *theta* is \(29/225\) in *target*, *Params.gap* and *Params.stop_slack*. For either smaller exponent there are required choices of \(a\le29/225\) for which such a parameter record cannot exist.
* The two fixed layouts have \((H,L_0)=(225,29),(156,20)\) and different rough cutoffs. DS5's score uses denominator \(10^8\), its old Type I grouping and cell steps, strict \(8(b+1)<H+2L_0\) for the marked prime, \(D\) including unit splits, and \(J\) testing two group buckets with lower and upper band restrictions. The X2 \(I\) aggregate index and general prime knots are part of the physical function. The \(F\) conversion on a common admitted mark would be \(D-2I_{\rm singleton}\), but the old admission and bins differ. For example compact225 admits an \(F\) mark throughout \([35/225,566/3600)\). The DS5 left cell \(b=35\) fails its admission test. Scaling coefficient integers alone cannot supply these weights.
* DS5 supplies three prescribed supports. Step 5 of §1 needs clipped subintervals on **both** inward ramps, for every branch and the constant rough weight. The two X2 boundary guards have whole indicators against \(U\). The old *augmented* weight, *PointwiseInputs*, *Certificate*, *centeredGap* and *modelGapOfCertificate* implement the earlier asymmetric comparison. [DS5 layouts, score, supports and gap](../../Chief2/DoubleSieve5Defs.lean)

**[Proved on paper, interface to implement in Lean].** The following replacement is sufficient. Index *Params* by the certificate's \(t\), replacing its fields by \(t<a<1/6,\ 0<r\le1/60,\ 4r\le a-t\). Alternatively a core branch record may carry \(1/8<a<1/6\) and \(r\) with the branch bounds, with \(t<a\) supplied by the table theorem. Keep the existential producer's stronger post-saving choice of \(r\) from §2. The prime-side proxy and the formulas for targets, the grid spectra, norm, rectangle dimensions and mode envelope are the same after changing the parameter type. In *DoubleSieve5ClosingAuxRows.a_gt_eighth*, use \(1/8<t<a\) in the indexed version. The general target and quarter cover use this \(t\). Quantification over every \(r\) allowed by the coarse record would be stronger than the proof. [DS5 row lower bound](../../Chief2/DoubleSieve5ClosingAuxRows.lean) · [DS5 bare-box and masked-twist signatures](../../Chief2/DoubleSieve5Defs.lean)

Precisely, given Dirichlet GRH, any \(t\), two layouts and a finite table family of §1, include \(U\) on each slot. For every \(a\in(t,1/6)\) choose **one** \(p_t\) with \(p_t.a=a\) such that the following holds for all these decomposed rows on their own slots. There exist positive common constants \(C_*,\delta_*\) and a common threshold \(X_*\) and indexed decomposition data such that for every \(X\ge X_*\), row, and integer subinterval \(I\subseteq I_s(X)\), the sharp weight \(\ell\,1_I1_{\rm squarefree,\ rough}D\) has the norm bound, pointwise Fourier identity, both restricted squared-norm bounds \(\le C_*X^{1-\delta_*}\) for all *Targets*, and rectangle sizes and modes of *Admissible* at this same \(p_t\). The data \(T,E,R,\mathrm{boxes}\) may depend on the row, \(X,I\). All saving constants and eventual thresholds precede the interval and target choices. Norm here includes the DS bound \(C_*XL^2\). The proof is the four rows of the column table above, using bounds uniform over subintervals and finite maxima/minima across row constants and savings. This formulation avoids exchanging a chosen height with an interval-dependent eventual threshold. A representation can store an integer scale, the lists \(K_p,O,A_g\), the two cutoffs, and keys consisting of the constant, a list with optional aggregate index, a marked-prime bin, or a marked-prime bin with a smaller-side bin. One checks the score by §3.1. The three compulsory witnesses even satisfy \(|\mathrm{coefficient}|\le8S\). Any fixed finite bound works with constants depending on it.

On the whole side supply the fixed boxed prime, residual and boundary profiles of §§1–2, a centered *WholeOK* for each, and the finite signed sum (1), (3). The existing *primeBoxWindow* signature has \(2\le\mathrm{length}\le7\). The one-prime additive window is the degree-one specialization proved in §2. A separate length-one lemma or the lower bound \(1\le\mathrm{length}\) suffices. DS5's separate *primeWhole* uses its stage-one von Mangoldt factor, whereas this construction uses \(\ell w_s1_{\rm prime}\) and its box profile. Internally *typeI2Grid*, *FixedBox*, and *HasMaskedTwists* already allow the new dyads, dilated prime and numerical \(a,\sigma,\rho\). The finite-family assembly and the signed comparison are the new interfaces. [DS5 definitions and whole window](../../Chief2/DoubleSieve5Defs.lean) · [X1B degree-window argument](X1B-LEAN-READY.md)

## 5. Two smaller \(23/179\) witnesses with zero terminal residual

**[Checked by mixed_replay.py and replay.py, with fresh cubature]** Both new six-branch witnesses satisfy the stronger integer test \(d_6(c)\ge r_4(c)\) in every right chamber **and at the prime**. Thus \(R_6\equiv0\), and the terminal product can be omitted altogether. The two boundary guards and their \(10^{-12}\) allowance are included in both margins. A DS6 port that implements two layouts can use **closed179** for the wider gap. A port that implements one layout can use **one179**, which also requires fewer simplex integrations.

| Witness | Prime-cell lists | Nonzero entries in branch order | Simplices | Exact guarded lower margin |
|---|---:|---|---:|---|
| closed179, two meshes | \(2288+1283=3571\) | 295, 184, 211, 168, 234, 165 (1,257) | \(570088+112845=682933\) | \(735854154582564607429678667401175685989966639327912099/10000000000000000000000000000000000000000000000000000000000>1/13600\) |
| one179, one mesh | 2,020 | 244, 251, 192, 234, 216, 233 (1,370) | 293,810 | \(28604237024179273608794011122586173449940711193932489/2000000000000000000000000000000000000000000000000000000000>1/70000\) |

All coefficients use \(S=10^7\), and both replays use \(Q=10^{22}\) and \(\mathrm{tol}=10^6\). The largest coefficient magnitude is \(8S\) for closed179 and \(12S\) for one179. Thus an implementation specializing the finite table coefficient cap to eight should use closed179 or raise that cap to twelve for one179. The constant in branch six is 27 in integer units in both files. The fifth residual generally remains nonzero. [closed179 left table](../scratch-x2/records/closed179-left.json) · [closed179 right table](../scratch-x2/records/closed179-right.json) · [closed179 fresh replay](../scratch-x2/records/closed179-result.json) · [one179 table](../scratch-x2/records/one179.json) · [one179 fresh replay](../scratch-x2/records/one179-result.json)

**[Proved] Reductions used in the search.** For a given marked bin \(i\), \(F_i=2\sum_bJ_{b,i}\) because the two orientations of every nonempty split give the same smaller-side bin. Changing the \(F_i\) coefficient by \(\Delta\) and every reachable \(J_{b,i}\) coefficient by \(-2\Delta\) therefore preserves the score. To merge adjacent prime bins, project the old key's prime indices to the trial mesh, leaving the prefix and aggregate/side band unchanged. A sufficient exact test is that for each projected key all physically occurring preimage keys have the same vector of active coefficients, counting an absent coefficient as zero. Multiplicities of keys add under projection, so the resulting score agrees on every open type. Replaying the coarsened chambers accounts for the change in cubature intervals.

For closed179 the starting scores came from gain179. For one179 the search removed the left short-prime edge \(2331/17184\), used a common mesh and refit the odd scores. After exact bin reduction each starting right table missed the pointwise sixth-branch majorization by at most \(27/S\). Adding \(27\) to its constant numerator makes the final residual zero. Subsequent coefficient deletions checked the exact signed interval price and preserved \(r_6(c)=0\) pointwise. The final certificates use the resulting integer weights alone. [Prime-bin and divisor-count reduction](../scratch-x2/x2b_merge.py) · [Common-mesh search](../scratch-x2/x2b_one_mesh.py) · [Terminal correction](../scratch-x2/x2b_round.py) · [Exact support reduction](../scratch-x2/x2b_prune_closed.py)

**[Checked by x2b_chambers.py]** The named exports use the same schema and mass proof as §3. To replay the new tables directly, use

    ./limited.sh mixed_replay.py records/closed179.json --record work/closed179-check.json --tol 1000000 --fresh
    ./limited.sh replay.py records/one179.json --record work/one179-check.json --tol 1000000 --fresh --require 1/70000
    ./limited.sh x2b_chambers.py closed179
    ./limited.sh x2b_chambers.py one179
    ./limited.sh x2b_check_export.py closed179 one179

Each independent ledger checks the terminal **supremum** is zero. It also checks all signed and residual mean enclosures, both terminal prices, the exact net and the source hashes. [closed179 ledger](../scratch-x2/records/x2b-closed179-ledger.json) · [closed179 left chambers](../scratch-x2/records/x2b-closed179-left-chambers.jsonl.gz) · [closed179 right chambers](../scratch-x2/records/x2b-closed179-right-chambers.jsonl.gz) · [one179 ledger](../scratch-x2/records/x2b-one179-ledger.json) · [one179 chambers](../scratch-x2/records/x2b-one179-chambers.jsonl.gz)

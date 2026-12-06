# Working notes behind the provisional level-3 bounds

**These notes do not prove the level-3 bounds.** They are the working record behind two claimed exponents for the binary Goldbach exceptional set:

- $E(X) \ll_\varepsilon X^{6183/50000+\varepsilon}$ (spectral track, certificate [`last66c.json`](../../certificates/last66c.json));
- $E(X) \ll_\varepsilon X^{64209/500000+\varepsilon}$ (Dirichlet-only track, certificate [`d128418win.json`](../../certificates/d128418win.json)).

Both bounds are **provisional: claimed, not proved** (status level 3 in the [README](../../README.md#status-levels)). The best proved exponents are $29/225$ with no hypothesis and $19/150$ from one stated hypothesis, both checked by the Lean kernel.

The notes were written by AI systems on 28 and 29 November 2026 and are published as they stood. Where a note calls something "proved", "confirmed" or a "record", that is its authors' own assessment. Some notes were checked by a system from a different model family, as recorded below. **No mathematician has refereed any of them, and none of this analytic part is formalized in Lean.** This index was compiled at release by Claude (Opus 5.5) from full read-throughs of the eight notes. It is a map of what the notes contain, not a referee report.

## What a proof needs, and where it stands

A certificate is the finite part of the argument. [`scripts/level3/`](../../scripts/README.md) checks it completely; both certificates pass every check, including a from-scratch recomputation. The analytic part must show four further things:

| Component | What it must show | Where in these notes | State at release |
|---|---|---|---|
| (i) The tagged estimates | Each estimate behind a tag gives a power saving on every region where the certificate uses it. | KW-1, KW-1c: [Q04](working-notes/neon4/Q04-KLOOSTERMAN-WEIL.md) §2. LM-3: [RLM](working-notes/council/RLM-REFEREE.md) §1. FM-1: [RFM](working-notes/council/RFM-REFEREE-AND-PRICE.md) §1. Repairs: [RP2](working-notes/council/RP2-PRICE-ALL.md) §1. | **KW-1, KW-1c:** written out, tersely, as an elementary argument; refereed by a second model family, with two corrections (marked inline). **LM-3:** a referee-level argument from Lichtman's Theorem 1.8. It was first drafted by Gemini 4 Neon and repaired by GPT-6.2 Astra, and the repair was re-checked only by Astra's model family. **FM-1:** drafted by Gemini 4 Neon and refereed and partly re-proved by GPT-6.2 Astra. The eighth moment is argued, but the step producing its four conditions is a compressed sketch, and a planned further referee did not run. |
| (ii) Transfer to the certificate's columns | The estimates still hold for the columns the certificate actually uses, with caps, unsieved (Buchstab) prefixes, rescaling and mixed partners. | One-sentence sketches in [RP2](working-notes/council/RP2-PRICE-ALL.md) §1; one paragraph each in [RP2C](working-notes/council/RP2C-CONFIRM.md) (KW tags) and [RLM](working-notes/council/RLM-REFEREE.md) (LM-3 tags). Both rely on reports not published here. | **Sketched only. This is the weakest step.** It covers all 511 spectral and all 44 Dirichlet-only tags. |
| (iii) Degree-8 extensions (spectral only) | Whole-box and guard estimates for the 3 chambers and 15 simplices of degree 8. | [RP2](working-notes/council/RP2-PRICE-ALL.md) ("check simplex volumes in every degree"); [RP2C](working-notes/council/RP2C-CONFIRM.md) (a halo bound and numerical geometry). | **Not argued.** Only numerical checks exist. |
| (iv) Certificate implies exponent | A positive net in the certificate forces $\lvert B\rvert \le X^{t+\varepsilon}$ for every set $B$ of exceptions. | [X2B](working-notes/council/X2B-LEAN-READY.md) and [X2](working-notes/council/X2-LOWER-EXPONENT.md), refereed in [RX2C](working-notes/council/RX2C-REFEREE.md); cap walls and the terminal charge in [RP2C](working-notes/council/RP2C-CONFIRM.md). | **Written and refereed** for the earlier certificates ($1/8 < t < 1/7$, GRH-only columns, degree at most 7). This covers the range of the Dirichlet-only bound, with the extensions in RP2C. **Not written** for the spectral bound, which lies below $1/8$ and uses degree 8. The branch argument in X2B needs $t > 1/8$, and the notes defer the case below $1/8$ to reports not published here. |

The spectral bound also assumes the level-2 hypothesis: Pascadi's Corollary 5.5 made uniform in a modulation parameter. Its relation to the published corollary is described in [STATEMENTS.md](../../STATEMENTS.md), section 3, where the uniformity is only sketched. None of these notes addresses it.

**In short:**

- **Dirichlet-only bound ($64209/500000$).** This is the closer of the two to a proof. Its estimates are written out and were refereed by a second model family. The transfer to the certificate's columns, step (ii), is only sketched.
- **Spectral bound ($6183/50000$).** This is further from a proof. Step (ii) is sketched for 504 LM-3 tags. Step (iii) is missing and step (iv) is not written below $1/8$. The LM-3 repair and Astra's FM-1 argument have each been checked by one model family only, and the bound depends on the level-2 hypothesis.

## The notes

| Note | Written by | What it is |
|---|---|---|
| [council/RP2-PRICE-ALL.md](working-notes/council/RP2-PRICE-ALL.md) | GPT-6.2 Astra | Source of both certificates (§2) and of repairs to the tagged estimates (§1). |
| [council/RP2C-CONFIRM.md](working-notes/council/RP2C-CONFIRM.md) | Gemini 4 Carbon | Second-family re-check of RP2, mostly numerical. |
| [neon4/Q04-KLOOSTERMAN-WEIL.md](working-notes/neon4/Q04-KLOOSTERMAN-WEIL.md) | Gemini 4 Neon | KW-1 and KW-1c, with proof. Refereed by GPT-6.2 Astra in a report not published here. |
| [council/RLM-REFEREE.md](working-notes/council/RLM-REFEREE.md) | GPT-6.2 Astra | Referee and repair of LM-3. |
| [council/RFM-REFEREE-AND-PRICE.md](working-notes/council/RFM-REFEREE-AND-PRICE.md) | GPT-6.2 Astra | FM-1. |
| [council/X2-LOWER-EXPONENT.md](working-notes/council/X2-LOWER-EXPONENT.md) | GPT-6.2 Astra | Comparison step for earlier certificates; the spectral strip. |
| [council/X2B-LEAN-READY.md](working-notes/council/X2B-LEAN-READY.md) | GPT-6.2 Astra | Most complete written comparison step, for $1/8 < t < 1/7$. |
| [council/RX2C-REFEREE.md](working-notes/council/RX2C-REFEREE.md) | Claude Opus | Referee of X2. |

Each note opens with a short header giving its role, its status and the problems known at release. The paths `council/…` and `neon4/…` are the names that the [ledger](../../ledger/README.md) uses for these reports.

## Where these notes differ from the papers

The papers in [papers/](../../papers/README.md) describe the analytic inputs of the level-3 bounds differently from these notes. The papers have not been changed in this release.

- **Lichtman.** The papers say the spectral route "would require an adaptation of" Lichtman's Proposition 5.2. In these notes LM-3 is derived from Lichtman's Theorem 1.8 (arXiv:2309.08522), and Proposition 5.2 enters only an estimate (FM-2) that neither certificate uses.
- **Weil.** The papers credit the Dirichlet-only track's Kloosterman input to composite-modulus Weil bounds. In these notes KW-1 and KW-1c are proved by Poisson summation, Hölder's inequality and divisor counting, without Weil's bound.

## What is not included

- **The first drafts of LM-3, FM-1 and related estimates** (internal names S01, S02, S03) are not published. They are written in the voice of named, living mathematicians, and they contain errors that RLM and RFM later repair. RLM and RFM restate what the certificates use.
- **An unrefereed survey of the Kloosterman tags** (W3-T4) is not published.
- **Reports these notes cite.** These are not published, and links to them in the notes do not resolve:
  - P3C-COMPOSITE-MARKS-CARBON (prefix transfer, §2.3);
  - CB1-TYPEI-LEVEL;
  - X1-TYPEI2-EXPONENT and X1B-LEAN-READY;
  - Q03-SELBERG-BARBAN (the spectral summation behind FM-1);
  - M01 and M02;
  - WAVE-TRIAGE (including the referee of Q04) and WAVE2-TRIAGE;
  - DOUBLE-SIEVE-PLAN, PAPER-EXCEPTIONAL-23-160, RX2A, TENSOR-LP, RCB3, RNB, Y9-KELLEY-MEKA, P3 and P3B;
  - the internal scripts and data the notes run.

  A reader who wants to complete step (ii) will need P3C §2.3 and CB1 in particular.
- **Release edits.** Five local file paths were replaced by `<internal working directory>`. Two links were removed: one to a local image of a page of Lichtman's paper, and one to a third-party copy of Kim's paper. Four inline release notes were added to Q04. Every edit is marked in the text, and nothing else was changed.

## What would turn these bounds into theorems

1. Write out step (ii) for every tag type, including the prefix handling now cited from P3C §2.3 and CB1.
2. For the spectral bound, prove the comparison step below $1/8$ and the degree-8 whole-box and guard estimates, and settle the uniformity of the level-2 hypothesis.
3. Have the LM-3 repair and Astra's FM-1 argument refereed by another model family, and all of it refereed by a mathematician.
4. Optionally, formalize the result in Lean as for levels 1 and 2. The certificate format already has a Lean counterpart for the earlier certificates.

Until then, cite these exponents, if at all, as provisional claims.

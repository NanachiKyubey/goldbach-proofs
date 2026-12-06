# Exact Rational Certificates

This directory holds the machine-readable exact rational certificates for the two **provisional** level-3 bounds (status level 3: claimed, not proved; see the [README](../README.md#status-levels)). A certificate is the finite part of an argument. The scripts in [../scripts/level3/](../scripts/README.md) check it completely, but they cannot show that the analytic estimates it relies on hold. That analytic part is in the unrefereed working notes in [../notes/level3/](../notes/level3/README.md). A certificate that passes every check therefore does not prove its bound. All certificate encodings use exact integer or rational (`fractions.Fraction`) arithmetic; floating-point solver outputs are never trusted as proof steps.

The Lean-replayed finite certificates for the level-1 `29/225` bound (DS6: 96 prime-cell lists, 1,153 chambers, 9,996 simplices, margin `> 1/87000`), earlier level-1 milestones, and the level-2 `19/150` bound (DS7: 954 lists, 2,361 chambers, 19,128 simplices, margin `> 1/34000`) live directly as Lean 4 source shards under [../lean/Goldbach/](../lean/README.md) and are checked inside the Lean kernel via `decide +kernel`.

## Archived Level-3 Certificates (Provisional Bounds)

| Track and Exponent $t$ | Score & Audit Files | Stages (Nonzero Integer Entries) | Base Chambers / Simplices | Clipped Subchambers / Fine Signatures | Active Factored Tags & Least Raw Slack | Correlated Lower Net ($Q = 10^{22}$ archive / $Q = 10^{26}$ independent) |
|---|---|---|---:|---:|---|---|
| Spectral, $6183/50000 = 0.12366$ | `last66c.json`, `last66c-audit.json`, `last66c-marks.json`, `last66c-price.json`, `last66c-rows.gz` | 7 (`1677, 1678, 1683, 1678, 1683, 1573, 1671`) | `45,307` / `2,030,921` | `25,770` / `68,929` | 504 LM-3, 5 FM-1, 2 KW-1; least slack `1/100000` | `> 66/10^6` (`6.6515e-5` / `6.6972e-5`) |
| Dirichlet-only, $64209/500000 = 0.128418$ | `d128418win.json`, `d128418win-audit.json`, `d128418c-marks.json`, `d128418win-price.json`, `d128418c-rows.gz` | 6 (`371, 406, 308, 389, 324, 345`) | `28,529` / `1,735,672` | `13,347` / `38,079` | 12 KW-1, 32 KW-1c (zero spectral inputs); least slack `61993/161500000` | `> 2/10^6` (`2.2781e-6` / `2.9978e-6`) |

These supersede the earlier provisional rational records at $12429/100000 = 0.12429$ (spectral) and $128481/1000000 = 0.128481$ (Dirichlet-only), as well as the earlier `21/166` (DS7 spectral) and `23/179`, `9/70` (DS6 Dirichlet-only) rational certificates.

### Exact Rational Correlated Nets and Score Digests

- **Spectral (`last66c.json`, SHA-256 `0c5722fda261f0c66eb0fc56428ef0e60292750db490bc7fbdeb48d26c90b7a8`)**:
  - Archived $Q = 10^{22}$ correlated net: `665151284063762437044797319085014099420542221389093783 / 10000000000000000000000000000000000000000000000000000000000`
  - Independent $Q = 10^{26}$ correlated net: `133944879578745780306829715025330486087693710527602064667835613 / 2000000000000000000000000000000000000000000000000000000000000000000`
- **Dirichlet-only (`d128418win.json`, SHA-256 `c92c3487d6d3ba8b27b2ecf95567a8913dc5f316560a5164e3428cf11674b2e0`)**:
  - Archived $Q = 10^{22}$ correlated net: `11390358470699491535834663403249718487544252115872551 / 5000000000000000000000000000000000000000000000000000000000`
  - Independent $Q = 10^{26}$ correlated net: `59956536789702124714502344676688313235122799210797812209797 / 2000000000000000000000000000000000000000000000000000000000000000`

Both certificates also yield strictly positive separately outward-rounded nets after subtracting the exact comonotone terminal guard and the $10^{-12}$ boundary-halo allowance.

## File Roles

- `*-rows.gz` — archived fine signature mass enclosures `[l, u]` in integer units of $Q = 10^{22}$, cross-checked 100% against the from-scratch $Q = 10^{26}$ recomputation.
- `*-marks.json` — cap-clipped factored-tag metadata (`cap`, `method`, `indices`).
- `*.json` — integer grid specification and multi-stage integer score weights.
- `*-price.json` — archived outward and correlated rational nets, terminal guard, and $10^{-12}$ halo allowance.
- `*-audit.json` — explicit per-tag subset allocations, rational margins, exact rational mean/terminal/net, and `score_sha256`.

## Independent Verification

Run the pure-stdlib exact rational verification suite from the repository root (without `-O`, so assertions remain active). It checks the finite certificates only, not the analytic estimates behind the tags:

```bash
python3 -B scripts/level3/cert_audit.py last66c last66c --verify
python3 -B scripts/level3/cert_audit.py d128418c d128418win --verify
python3 -B scripts/level3/check_admissions.py
python3 -B scripts/level3/check_comparison.py
python3 -B scripts/level3/check_accounting.py
python3 -B scripts/level3/recompute_nets.py --jobs 4
```

See [../scripts/README.md](../scripts/README.md) for descriptions and runtimes of each script.

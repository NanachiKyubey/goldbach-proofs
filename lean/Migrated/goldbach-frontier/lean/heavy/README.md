# Earlier milestones kept as source (`lean/heavy`)

This directory holds the Lean sources of two intermediate results of the project, with their certificates:

| Statement | Lean declaration (`Goldbach.Unconditional`, file `Goldbach/Unconditional/Milestones.lean`) |
|---|---|
| $\lvert E_{\mathrm{dyad}}(X)\rvert \le C X^\theta$ for every $\theta > 23/160$ | `goldbach_unconditional_sieve_weights_23_160` |
| the same for every $\theta > 1/7$ | `goldbach_unconditional_seventh` |
| hereditary $k$-fold energy inequality at exponent $1/7$, and three consequences | `goldbach_unconditional_energy_seventh`, `…_energy_two_seventh`, `…_exceptional_seventh_of_energy`, `…_small_energy_seventh` |

**Status.** All six were checked by the Lean kernel in the development tree (they are among the statements passed
by the cumulative proof streams described in [../../VERIFY.md](../../VERIFY.md)). They have **not** been rebuilt in
this repository, and the default build does not include them: several of the certificate modules here need between
15 and 29 GB of memory each (the largest recorded peak is 28.6 GiB, for `Goldbach.SieveRange3SignAuxBlocks5At1056`).
The theorem at exponent $29/225$ in `Goldbach.Unconditional` is stronger than all of them.

**Building them.** On a machine with at least 40 GB of free memory, after the main tree is built:

```bash
scripts/build.sh -j 1 --out "$OUT_DIR" Goldbach.Unconditional.Milestones
```

The directory contains 178 modules that only these statements need, plus the entry module.

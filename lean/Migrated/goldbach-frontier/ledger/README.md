# Ledger of failed, blocked and unproved routes

[LEDGER-FAILED-ROUTES.md](LEDGER-FAILED-ROUTES.md) is the project's working record of what did not work: estimates that
turned out false, methods with a proved limitation, steps that remain unproved, and claims that were replaced. It was
kept during the work so that no route would be tried twice by mistake, and it is published as it stood at the time of
the release.

- **Tracks.** `exponent` (the exceptional-set exponent), `single-n` (Goldbach at one prescribed even number), `k3`
  (two primes and three powers of two), `lean` (formalization routes).
- **Status of an entry.** `FALSE`: there is a counterexample. `BARRIER`: a limitation of the stated method is proved.
  `UNPROVED`: an estimate is missing or a search found no witness. `SUPERSEDED`: replaced by a later claim. `LOSS`: the
  method works but loses the saving it was meant to give. The
  evidence label in each entry (proved, checked by a named script, read at source, sketched, open) says how far the
  entry itself was checked. Most entries have not been refereed to the standard of the papers.
- **Tags in the entries** such as `council/RP2-PRICE-ALL.md` name working reports of the project. The eight reports
  behind the provisional level-3 bounds are published unedited in [../notes/level3/](../notes/level3/README.md); the
  other reports are not part of this release. Names in brackets such as `[GPT, RP2]` say which system produced the argument.
- **Citing.** Refer to an entry by its identifier (for example F-EXP-185) and to this file at a tagged release of the
  repository. The file will be extended in place: identifiers are stable and are never reused.

A fuller version, retracing every route that was tried, is planned.

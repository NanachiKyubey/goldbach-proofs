import Goldbach.DoubleSieve2WholePrime
import Goldbach.DoubleSieve2WholeNorm
import Goldbach.DoubleSieve2WholeWindow
import Goldbach.DoubleSieve2ProfileEnv
import Goldbach.DoubleSieve2WholeLow

/-! # Double sieve 2 · module A2w (aggregator): the overshoot weight as a whole factor

Against the frozen interfaces of `Goldbach/DoubleSieve2Defs.lean`:

* `Goldbach.ds2_prime_whole_of : ds2_prime_whole`                      (`DoubleSieve2WholePrime`)
* `Goldbach.ds2_R_norm_of (hBasic : ds2_R_basic) (hReg : ds2_rho_regular) : ds2_R_norm`
                                                                      (`DoubleSieve2WholeNorm`, Lemma W1)
* `Goldbach.ds2_R_envelope_of (hReg : ds2_rho_regular) : ds2_R_envelope`
                                                                      (`DoubleSieve2ProfileEnv`, Lemma W2)
* `Goldbach.ds2_R_window_of (hV : ds2_step_window) : ds2_R_window`     (`DoubleSieve2WholeWindow`, Lemma W3)
* `Goldbach.ds2_R_low_of (hV : ds2_step_window) (hReg : ds2_rho_regular) : ds2_R_low`
                                                                      (`DoubleSieve2WholeLow`, Lemma W4)

Also `ds2_R_low_of_window (hW : ds2_R_window) (hReg)`, and the robust form `ds2_R_low_of_eventual`
(hypothesis `ds2StepWindowLow`, derived from `ds2_step_window` by `ds2StepWindowLow_of`).
Proves `ds2_whole_variance` from the module interfaces. -/

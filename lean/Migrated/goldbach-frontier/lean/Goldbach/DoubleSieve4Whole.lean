import Goldbach.DoubleSieve4WholePrime
import Goldbach.DoubleSieve4WholeNorm
import Goldbach.DoubleSieve4WholeWindow
import Goldbach.DoubleSieve4ProfileEnv
import Goldbach.DoubleSieve4WholeLow

/-! # Double sieve 4 · module A2w (aggregator): the overshoot weight as a whole factor

Against the frozen interfaces of `Goldbach/DoubleSieve4Defs.lean`:

* `Goldbach.ds4_prime_whole_of : ds4_prime_whole`                      (`DoubleSieve4WholePrime`)
* `Goldbach.ds4_R_norm_of (hBasic : ds4_R_basic) (hReg : ds4_rho_regular) : ds4_R_norm`
                                                                      (`DoubleSieve4WholeNorm`, Lemma W1)
* `Goldbach.ds4_R_envelope_of (hReg : ds4_rho_regular) : ds4_R_envelope`
                                                                      (`DoubleSieve4ProfileEnv`, Lemma W2)
* `Goldbach.ds4_R_window_of (hV : ds4_step_window) : ds4_R_window`     (`DoubleSieve4WholeWindow`, Lemma W3)
* `Goldbach.ds4_R_low_of (hV : ds4_step_window) (hReg : ds4_rho_regular) : ds4_R_low`
                                                                      (`DoubleSieve4WholeLow`, Lemma W4)

Also `ds4_R_low_of_window (hW : ds4_R_window) (hReg)`, and the robust form `ds4_R_low_of_eventual`
(hypothesis `ds4StepWindowLow`, derived from `ds4_step_window` by `ds4StepWindowLow_of`).
Proves `ds4_whole_variance` from the module interfaces. -/

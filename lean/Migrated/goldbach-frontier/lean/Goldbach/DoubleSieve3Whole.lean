import Goldbach.DoubleSieve3WholePrime
import Goldbach.DoubleSieve3WholeNorm
import Goldbach.DoubleSieve3WholeWindow
import Goldbach.DoubleSieve3ProfileEnv
import Goldbach.DoubleSieve3WholeLow

/-! # Double sieve 3 · module A2w (aggregator): the overshoot weight as a whole factor

Against the frozen interfaces of `Goldbach/DoubleSieve3Defs.lean`:

* `Goldbach.ds3_prime_whole_of : ds3_prime_whole`                      (`DoubleSieve3WholePrime`)
* `Goldbach.ds3_R_norm_of (hBasic : ds3_R_basic) (hReg : ds3_rho_regular) : ds3_R_norm`
                                                                      (`DoubleSieve3WholeNorm`, Lemma W1)
* `Goldbach.ds3_R_envelope_of (hReg : ds3_rho_regular) : ds3_R_envelope`
                                                                      (`DoubleSieve3ProfileEnv`, Lemma W2)
* `Goldbach.ds3_R_window_of (hV : ds3_step_window) : ds3_R_window`     (`DoubleSieve3WholeWindow`, Lemma W3)
* `Goldbach.ds3_R_low_of (hV : ds3_step_window) (hReg : ds3_rho_regular) : ds3_R_low`
                                                                      (`DoubleSieve3WholeLow`, Lemma W4)

Also `ds3_R_low_of_window (hW : ds3_R_window) (hReg)`, and the robust form `ds3_R_low_of_eventual`
(hypothesis `ds3StepWindowLow`, derived from `ds3_step_window` by `ds3StepWindowLow_of`).
Proves `ds3_whole_variance` from the module interfaces. -/

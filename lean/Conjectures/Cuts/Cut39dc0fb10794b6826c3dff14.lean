import Mathlib

-- child 1 zh: 对每个 N，按补数的最小素因子 q 唯一分组。原符号和等于大 q 有序半素数数目，减素数补数数目，再减小 q 余因子的 Liouville 和。
-- child 1 en: For every N, expand the signed sum by the least prime factor of the complement. Large factors give ordered semiprimes; small factors carry the negative of the cofactor sign.
-- child 2 zh: 对充分大偶数 N，最小素因子 q 满足 q³>N 的有序半素数补数数目至多为中央五次根粗筛候选数的五分之二，每个半素数只计一次。
-- child 2 en: For all sufficiently large even N, bound balanced semiprime complements with least prime factor above the cube root by two fifths of the central sifted count, counting each once.
-- child 3 zh: 对充分大偶数 N，素数补数数目加上 N<q⁵ 且 q³≤N 的最小素因子分组中的余因子符号和，至少占总候选数的一个固定正比例。
-- child 3 en: Obtain a fixed positive proportion from the prime complements plus the signed cofactor sum in the least-prime range above the fifth root and at most the cube root.

theorem Conjectures.Cuts.Cut39dc0fb10794b6826c3dff14
    (decompose :
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let F := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ N < t.1^5 ∧ t.1^3 ≤ N ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    ∀ N : ℕ, (C N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) =
      ((H N).card : ℝ) - (((C N).filter (fun p => (N-p).Prime)).card : ℝ) -
        (F N).sum (fun t => (ArithmeticFunction.liouville t.2 : ℝ)))
    (balanced :
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      5*((H N).card : ℝ) ≤ 2*((C N).card : ℝ))
    (smallFactors :
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let F := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ N < t.1^5 ∧ t.1^3 ≤ N ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    ∃ η : ℝ, 0 < η ∧ η < 2/5 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      η*((C N).card : ℝ) ≤ (((C N).filter (fun p => (N-p).Prime)).card : ℝ) +
        (F N).sum (fun t => (ArithmeticFunction.liouville t.2 : ℝ))) :
    (let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
     ∃ η : ℝ, 0 < η ∧ η < 2/5 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
       (C N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) ≤
         (2/5-η)*((C N).card : ℝ)) := by
  intro C
  let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
  let F := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ N < t.1^5 ∧ t.1^3 ≤ N ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
  obtain ⟨Nh,hbalanced⟩ := balanced
  obtain ⟨η,hη,hηmax,Nf,hsmall⟩ := smallFactors
  refine ⟨η,hη,hηmax,max Nh Nf,?_⟩
  intro N hN he
  have hcap : 5*((H N).card : ℝ) ≤ 2*((C N).card : ℝ) :=
    hbalanced N ((le_max_left _ _).trans hN) he
  have hsave : η*((C N).card : ℝ) ≤ (((C N).filter (fun p => (N-p).Prime)).card : ℝ) +
      (F N).sum (fun t => (ArithmeticFunction.liouville t.2 : ℝ)) :=
    hsmall N ((le_max_right _ _).trans hN) he
  have hid : (C N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) =
      ((H N).card : ℝ) - (((C N).filter (fun p => (N-p).Prime)).card : ℝ) -
        (F N).sum (fun t => (ArithmeticFunction.liouville t.2 : ℝ)) := decompose N
  rw [hid]
  nlinarith only [hcap,hsave]

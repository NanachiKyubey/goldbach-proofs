import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2413_0 : evalQuadMassHi28Seg 512 76332001 524288 = 3632798240819043170016269 := by decide +kernel
private theorem seg_2413_1 : evalQuadMassHi28Seg 512 76856289 74391 = 516949147268009615077225 := by decide +kernel
private theorem bin_2413_ok : certInv128FromL 2413 ((eps128Val (2413 - 1) + 1) / 2) ((eps128Val 2413 + 1) / 2) = 414974738808706 := by
  have hL0 : (eps128Val (2413 - 1) + 1) / 2 = 76332001 := by decide +kernel
  have hL1 : (eps128Val 2413 + 1) / 2 = 76930680 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4149747388087052785093494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2413_0 ?_
  refine runQuadMassHi28_step (W := 74391) (by decide +kernel) (by decide +kernel) seg_2413_1 ?_
  change runQuadMassHi28 512 524288 1 76930680 76930680 4149747388087052785093494 = 4149747388087052785093494
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2414_0 : evalQuadMassHi28Seg 512 76930680 524288 = 3600211952150543864883344 := by decide +kernel
private theorem seg_2414_1 : evalQuadMassHi28Seg 512 77454968 79087 = 540037696637184020018085 := by decide +kernel
private theorem bin_2414_ok : certInv128FromL 2414 ((eps128Val (2414 - 1) + 1) / 2) ((eps128Val 2414 + 1) / 2) = 414024964878773 := by
  have hL0 : (eps128Val (2414 - 1) + 1) / 2 = 76930680 := by decide +kernel
  have hL1 : (eps128Val 2414 + 1) / 2 = 77534055 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4140249648787727884901429) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2414_0 ?_
  refine runQuadMassHi28_step (W := 79087) (by decide +kernel) (by decide +kernel) seg_2414_1 ?_
  change runQuadMassHi28 512 524288 1 77534055 77534055 4140249648787727884901429 = 4140249648787727884901429
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2415_0 : evalQuadMassHi28Seg 512 77534055 524288 = 3580055715374835446431858 := by decide +kernel
private theorem seg_2415_1 : evalQuadMassHi28Seg 512 78058343 83819 = 565938614097297556998543 := by decide +kernel
private theorem bin_2415_ok : certInv128FromL 2415 ((eps128Val (2415 - 1) + 1) / 2) ((eps128Val 2415 + 1) / 2) = 414599432947214 := by
  have hL0 : (eps128Val (2415 - 1) + 1) / 2 = 77534055 := by decide +kernel
  have hL1 : (eps128Val 2415 + 1) / 2 = 78142162 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4145994329472133003430401) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2415_0 ?_
  refine runQuadMassHi28_step (W := 83819) (by decide +kernel) (by decide +kernel) seg_2415_1 ?_
  change runQuadMassHi28 512 524288 1 78142162 78142162 4145994329472133003430401 = 4145994329472133003430401
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2416_0 : evalQuadMassHi28Seg 512 78142162 524288 = 3544659328187997010063344 := by decide +kernel
private theorem seg_2416_1 : evalQuadMassHi28Seg 512 78666450 88589 = 597184833921198814184707 := by decide +kernel
private theorem bin_2416_ok : certInv128FromL 2416 ((eps128Val (2416 - 1) + 1) / 2) ((eps128Val 2416 + 1) / 2) = 414184416210920 := by
  have hL0 : (eps128Val (2416 - 1) + 1) / 2 = 78142162 := by decide +kernel
  have hL1 : (eps128Val 2416 + 1) / 2 = 78755039 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4141844162109195824248051) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2416_0 ?_
  refine runQuadMassHi28_step (W := 88589) (by decide +kernel) (by decide +kernel) seg_2416_1 ?_
  change runQuadMassHi28 512 524288 1 78755039 78755039 4141844162109195824248051 = 4141844162109195824248051
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2417_0 : evalQuadMassHi28Seg 512 78755039 524288 = 3509884588984400419190318 := by decide +kernel
private theorem seg_2417_1 : evalQuadMassHi28Seg 512 79279327 93395 = 613921606249211309139464 := by decide +kernel
private theorem bin_2417_ok : certInv128FromL 2417 ((eps128Val (2417 - 1) + 1) / 2) ((eps128Val 2417 + 1) / 2) = 412380619523362 := by
  have hL0 : (eps128Val (2417 - 1) + 1) / 2 = 78755039 := by decide +kernel
  have hL1 : (eps128Val 2417 + 1) / 2 = 79372722 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4123806195233611728329782) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2417_0 ?_
  refine runQuadMassHi28_step (W := 93395) (by decide +kernel) (by decide +kernel) seg_2417_1 ?_
  change runQuadMassHi28 512 524288 1 79372722 79372722 4123806195233611728329782 = 4123806195233611728329782
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2418_0 : evalQuadMassHi28Seg 512 79372722 524288 = 3490079934681648113601058 := by decide +kernel
private theorem seg_2418_1 : evalQuadMassHi28Seg 512 79897010 98240 = 655067616987300400806197 := by decide +kernel
private theorem bin_2418_ok : certInv128FromL 2418 ((eps128Val (2418 - 1) + 1) / 2) ((eps128Val 2418 + 1) / 2) = 414514755166895 := by
  have hL0 : (eps128Val (2418 - 1) + 1) / 2 = 79372722 := by decide +kernel
  have hL1 : (eps128Val 2418 + 1) / 2 = 79995250 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4145147551668948514407255) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2418_0 ?_
  refine runQuadMassHi28_step (W := 98240) (by decide +kernel) (by decide +kernel) seg_2418_1 ?_
  change runQuadMassHi28 512 524288 1 79995250 79995250 4145147551668948514407255 = 4145147551668948514407255
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2419_0 : evalQuadMassHi28Seg 512 79995250 524288 = 3464856797234787201179707 := by decide +kernel
private theorem seg_2419_1 : evalQuadMassHi28Seg 512 80519538 103123 = 676794489838667032759840 := by decide +kernel
private theorem bin_2419_ok : certInv128FromL 2419 ((eps128Val (2419 - 1) + 1) / 2) ((eps128Val 2419 + 1) / 2) = 414165128707346 := by
  have hL0 : (eps128Val (2419 - 1) + 1) / 2 = 79995250 := by decide +kernel
  have hL1 : (eps128Val 2419 + 1) / 2 = 80622661 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4141651287073454233939547) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2419_0 ?_
  refine runQuadMassHi28_step (W := 103123) (by decide +kernel) (by decide +kernel) seg_2419_1 ?_
  change runQuadMassHi28 512 524288 1 80622661 80622661 4141651287073454233939547 = 4141651287073454233939547
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2420_0 : evalQuadMassHi28Seg 512 80622661 524288 = 3413873140292042767198171 := by decide +kernel
private theorem seg_2420_1 : evalQuadMassHi28Seg 512 81146949 108043 = 708738661024869854890263 := by decide +kernel
private theorem bin_2420_ok : certInv128FromL 2420 ((eps128Val (2420 - 1) + 1) / 2) ((eps128Val 2420 + 1) / 2) = 412261180131692 := by
  have hL0 : (eps128Val (2420 - 1) + 1) / 2 = 80622661 := by decide +kernel
  have hL1 : (eps128Val 2420 + 1) / 2 = 81254992 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4122611801316912622088434) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2420_0 ?_
  refine runQuadMassHi28_step (W := 108043) (by decide +kernel) (by decide +kernel) seg_2420_1 ?_
  change runQuadMassHi28 512 524288 1 81254992 81254992 4122611801316912622088434 = 4122611801316912622088434
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2421_0 : evalQuadMassHi28Seg 512 81254992 524288 = 3407009368174179881871179 := by decide +kernel
private theorem seg_2421_1 : evalQuadMassHi28Seg 512 81779280 113003 = 731954685049867253522207 := by decide +kernel
private theorem bin_2421_ok : certInv128FromL 2421 ((eps128Val (2421 - 1) + 1) / 2) ((eps128Val 2421 + 1) / 2) = 413896405322405 := by
  have hL0 : (eps128Val (2421 - 1) + 1) / 2 = 81254992 := by decide +kernel
  have hL1 : (eps128Val 2421 + 1) / 2 = 81892283 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4138964053224047135393386) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2421_0 ?_
  refine runQuadMassHi28_step (W := 113003) (by decide +kernel) (by decide +kernel) seg_2421_1 ?_
  change runQuadMassHi28 512 524288 1 81892283 81892283 4138964053224047135393386 = 4138964053224047135393386
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_15 : SwNatBst Int := (NI 2417 412380619523362 (NI 2415 414599432947214 (NI 2414 414024964878773 (NI 2413 414974738808706 EI EI) EI) (NI 2416 414184416210920 EI EI)) (NI 2420 412261180131692 (NI 2419 414165128707346 (NI 2418 414514755166895 EI EI) EI) (NI 2421 413896405322405 EI EI)))
theorem inv128Tree_15_range : inv128Tree_15.checkRange 2413 9 = true := by decide +kernel

private theorem node_ok {k : Nat} {v : Int} {l r : SwNatBst Int}
    (hk : certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v)
    (hl : ∀ x y, l.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y)
    (hr : ∀ x y, r.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y) :
    ∀ x y, (SwNatBst.node k v l r).get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro x y h; simp only [SwNatBst.get] at h
  by_cases h1 : (x == k) = true
  · simp only [h1] at h; simp only [beq_iff_eq] at h1; subst h1; injection h with hy; subst hy; exact hk
  · simp only [h1] at h
    by_cases h2 : x < k
    · simp only [h2, ↓reduceIte] at h; exact hl x y h
    · simp only [h2, ↓reduceIte] at h; exact hr x y h

private theorem empty_ok : ∀ x y, (@SwNatBst.empty Int).get x = some y →
    certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro _ _ h; simp [SwNatBst.get] at h

theorem inv128Tree_15_ok {k : Nat} {v : Int} (h : inv128Tree_15.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2417_ok (node_ok bin_2415_ok (node_ok bin_2414_ok (node_ok bin_2413_ok empty_ok empty_ok) empty_ok) (node_ok bin_2416_ok empty_ok empty_ok)) (node_ok bin_2420_ok (node_ok bin_2419_ok (node_ok bin_2418_ok empty_ok empty_ok) empty_ok) (node_ok bin_2421_ok empty_ok empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

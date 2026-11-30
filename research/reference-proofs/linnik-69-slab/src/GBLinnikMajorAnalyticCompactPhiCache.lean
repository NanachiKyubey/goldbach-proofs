import GBLinnikMajorAnalyticCompactMersenneRat

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhiCumulative

def phiRows : List (ℕ × ℕ) := [
(1,1), (3,2), (5,4), (7,6), (11,10), (13,12), (15,8), (17,16), (19,18), (21,12), (23,22), (29,28), (31,30), (33,20), (35,24), (37,36), (39,24), (41,40), (43,42), (47,46), (51,32), (53,52), (55,40), (57,36), (59,58), (61,60), (65,48), (67,66), (69,44), (71,70), (73,72), (77,60), (79,78), (83,82), (85,64), (87,56), (89,88), (91,72), (93,60), (95,72), (97,96), (101,100), (103,102), (105,48), (107,106), (109,108), (111,72), (113,112), (115,88), (119,96), (123,80), (127,126), (129,84), (131,130), (133,108), (137,136), (139,138), (141,92), (143,120), (145,112), (149,148), (151,150), (155,120), (157,156), (159,104), (161,132), (163,162), (165,80), (167,166), (173,172), (177,116), (179,178), (181,180), (183,120), (185,144), (187,160), (191,190), (193,192), (195,96), (197,196), (199,198), (201,132), (203,168), (205,160), (209,180), (211,210), (213,140), (215,168), (217,180), (219,144), (221,192), (223,222), (227,226), (229,228), (231,120), (233,232), (235,184), (237,156), (239,238), (241,240), (247,216), (249,164), (251,250), (253,220), (255,128), (257,256), (259,216), (263,262), (265,208), (267,176), (269,268), (271,270), (273,144), (277,276), (281,280), (283,282), (285,144), (287,240), (291,192), (293,292), (295,232), (299,264), (301,252), (303,200), (305,240), (307,306), (309,204), (311,310), (313,312), (317,316), (319,280), (321,212), (323,288), (327,216), (329,276), (331,330), (335,264), (337,336), (339,224), (341,300), (345,176), (347,346), (349,348), (353,352), (355,280), (357,192), (359,358), (365,288), (367,366), (371,312), (373,372), (377,336), (379,378), (381,252), (383,382), (385,240), (389,388), (391,352), (393,260), (395,312), (397,396), (399,216), (401,400), (403,360), (407,360), (409,408), (411,272), (413,348), (415,328), (417,276), (419,418), (421,420), (427,360), (429,240), (431,430), (433,432), (435,224), (437,396), (439,438), (443,442), (445,352), (447,296), (449,448), (451,400), (453,300), (455,288), (457,456), (461,460), (463,462), (465,240), (467,466), (469,396), (471,312), (473,420), (479,478), (481,432), (483,264), (485,384), (487,486), (489,324), (491,490), (493,448), (497,420), (499,498)
]

def phiCache (q : ℕ) : ℕ := ((phiRows.find? (fun p => p.1=q)).map Prod.snd).getD 0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem phiKeys : (phiRows.map Prod.fst).toFinset=sqOdds 500 := by decide +kernel

theorem phiCorrect : phiRows.all (fun p => decide (p.1.totient=p.2))=true := by decide +kernel

theorem phiCache_eq {q : ℕ} (hq : q∈sqOdds 500) : phiCache q=q.totient := by
  unfold phiCache
  cases he : phiRows.find? (fun p => p.1=q) with
  | none =>
    have hm : q∈phiRows.map Prod.fst := by rw [←phiKeys] at hq; simpa using hq
    obtain ⟨p,hp,hq⟩ := List.mem_map.mp hm
    have he' := List.find?_eq_none.mp he p hp
    simpa [hq] using he'
  | some p =>
    have hm := List.mem_of_find?_eq_some he
    have hq : p.1=q := of_decide_eq_true (List.find?_some (p:=fun p : ℕ×ℕ => decide (p.1=q)) he)
    have hr := of_decide_eq_true (List.all_eq_true.mp phiCorrect p hm)
    simp only [Option.map_some,Option.getD_some]
    simpa [hq] using hr.symm

def sqOddsFast (B : ℕ) : Finset ℕ := ((phiRows.map Prod.fst).toFinset).filter (fun q => q≤B)

theorem sqOddsFast_eq {B : ℕ} (hB : B≤500) : sqOddsFast B=sqOdds B := by
  unfold sqOddsFast
  rw [phiKeys]
  ext q
  simp only [mem_filter,sqOdds_mem]
  grind

def fastPrefix2 (B : ℕ) : ℚ :=
  (∑ p∈sqOddsFast B, (rsPrec/(phiCache p)^2 : ℕ))/(rsPrec:ℚ)

theorem fastPrefix2_eq {B : ℕ} (hB : B≤500) : fastPrefix2 B=rsPrefix2 B := by
  unfold fastPrefix2 rsPrefix2
  rw [sqOddsFast_eq hB]
  have hp (p : ℕ) (hp : p∈sqOdds B) : phiCache p=p.totient := by
    obtain ⟨h1,h2,h3,h4⟩ := sqOdds_mem.mp hp
    exact phiCache_eq (sqOdds_mem.mpr ⟨h1,h2.trans hB,h3,h4⟩)
  have hh : (∑ p∈sqOdds B,(rsPrec/(phiCache p)^2:ℕ)) =
      ∑ p∈sqOdds B,(rsPrec/p.totient^2:ℕ) := by
    apply sum_congr rfl
    intro p hp'
    rw [hp p hp']
  exact congrArg (fun n : ℕ => (n:ℚ)/(rsPrec:ℚ)) hh

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.fastPrefix2_eq

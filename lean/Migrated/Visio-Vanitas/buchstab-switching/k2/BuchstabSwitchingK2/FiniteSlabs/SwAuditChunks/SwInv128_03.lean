import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2168_0 : evalQuadMassHi28Seg 256 11257446 88293 = 4637036177695746899001919 := by decide +kernel
private theorem bin_2168_ok : certInv128FromL 2168 ((eps128Val (2168 - 1) + 1) / 2) ((eps128Val 2168 + 1) / 2) = 463703617769575 := by
  have hL0 : (eps128Val (2168 - 1) + 1) / 2 = 11257446 := by decide +kernel
  have hL1 : (eps128Val 2168 + 1) / 2 = 11345739 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4637036177695746899001919) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 88293) (by decide +kernel) (by decide +kernel) seg_2168_0 ?_
  change runQuadMassHi28 256 524288 1 11345739 11345739 4637036177695746899001919 = 4637036177695746899001919
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2169_0 : evalQuadMassHi28Seg 256 11345739 88986 = 4616714726452033177999658 := by decide +kernel
private theorem bin_2169_ok : certInv128FromL 2169 ((eps128Val (2169 - 1) + 1) / 2) ((eps128Val 2169 + 1) / 2) = 461671472645204 := by
  have hL0 : (eps128Val (2169 - 1) + 1) / 2 = 11345739 := by decide +kernel
  have hL1 : (eps128Val 2169 + 1) / 2 = 11434725 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4616714726452033177999658) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 88986) (by decide +kernel) (by decide +kernel) seg_2169_0 ?_
  change runQuadMassHi28 256 524288 1 11434725 11434725 4616714726452033177999658 = 4616714726452033177999658
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2170_0 : evalQuadMassHi28Seg 256 11434725 89683 = 4627362271932442165428560 := by decide +kernel
private theorem bin_2170_ok : certInv128FromL 2170 ((eps128Val (2170 - 1) + 1) / 2) ((eps128Val 2170 + 1) / 2) = 462736227193245 := by
  have hL0 : (eps128Val (2170 - 1) + 1) / 2 = 11434725 := by decide +kernel
  have hL1 : (eps128Val 2170 + 1) / 2 = 11524408 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4627362271932442165428560) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 89683) (by decide +kernel) (by decide +kernel) seg_2170_0 ?_
  change runQuadMassHi28 256 524288 1 11524408 11524408 4627362271932442165428560 = 4627362271932442165428560
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2171_0 : evalQuadMassHi28Seg 256 11524408 90388 = 4584045782334001165903367 := by decide +kernel
private theorem bin_2171_ok : certInv128FromL 2171 ((eps128Val (2171 - 1) + 1) / 2) ((eps128Val 2171 + 1) / 2) = 458404578233401 := by
  have hL0 : (eps128Val (2171 - 1) + 1) / 2 = 11524408 := by decide +kernel
  have hL1 : (eps128Val 2171 + 1) / 2 = 11614796 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4584045782334001165903367) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 90388) (by decide +kernel) (by decide +kernel) seg_2171_0 ?_
  change runQuadMassHi28 256 524288 1 11614796 11614796 4584045782334001165903367 = 4584045782334001165903367
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2172_0 : evalQuadMassHi28Seg 256 11614796 91095 = 4616184233644701895421798 := by decide +kernel
private theorem bin_2172_ok : certInv128FromL 2172 ((eps128Val (2172 - 1) + 1) / 2) ((eps128Val 2172 + 1) / 2) = 461618423364471 := by
  have hL0 : (eps128Val (2172 - 1) + 1) / 2 = 11614796 := by decide +kernel
  have hL1 : (eps128Val 2172 + 1) / 2 = 11705891 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4616184233644701895421798) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 91095) (by decide +kernel) (by decide +kernel) seg_2172_0 ?_
  change runQuadMassHi28 256 524288 1 11705891 11705891 4616184233644701895421798 = 4616184233644701895421798
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2173_0 : evalQuadMassHi28Seg 256 11705891 91811 = 4601464151014598115572363 := by decide +kernel
private theorem bin_2173_ok : certInv128FromL 2173 ((eps128Val (2173 - 1) + 1) / 2) ((eps128Val 2173 + 1) / 2) = 460146415101460 := by
  have hL0 : (eps128Val (2173 - 1) + 1) / 2 = 11705891 := by decide +kernel
  have hL1 : (eps128Val 2173 + 1) / 2 = 11797702 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4601464151014598115572363) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 91811) (by decide +kernel) (by decide +kernel) seg_2173_0 ?_
  change runQuadMassHi28 256 524288 1 11797702 11797702 4601464151014598115572363 = 4601464151014598115572363
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2174_0 : evalQuadMassHi28Seg 256 11797702 92530 = 4595204654867039277498067 := by decide +kernel
private theorem bin_2174_ok : certInv128FromL 2174 ((eps128Val (2174 - 1) + 1) / 2) ((eps128Val 2174 + 1) / 2) = 459520465486704 := by
  have hL0 : (eps128Val (2174 - 1) + 1) / 2 = 11797702 := by decide +kernel
  have hL1 : (eps128Val 2174 + 1) / 2 = 11890232 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4595204654867039277498067) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 92530) (by decide +kernel) (by decide +kernel) seg_2174_0 ?_
  change runQuadMassHi28 256 524288 1 11890232 11890232 4595204654867039277498067 = 4595204654867039277498067
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2175_0 : evalQuadMassHi28Seg 256 11890232 93257 = 4585381365421083853036125 := by decide +kernel
private theorem bin_2175_ok : certInv128FromL 2175 ((eps128Val (2175 - 1) + 1) / 2) ((eps128Val 2175 + 1) / 2) = 458538136542109 := by
  have hL0 : (eps128Val (2175 - 1) + 1) / 2 = 11890232 := by decide +kernel
  have hL1 : (eps128Val 2175 + 1) / 2 = 11983489 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4585381365421083853036125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 93257) (by decide +kernel) (by decide +kernel) seg_2175_0 ?_
  change runQuadMassHi28 256 524288 1 11983489 11983489 4585381365421083853036125 = 4585381365421083853036125
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2176_0 : evalQuadMassHi28Seg 256 11983489 93987 = 4601700192239292592039452 := by decide +kernel
private theorem bin_2176_ok : certInv128FromL 2176 ((eps128Val (2176 - 1) + 1) / 2) ((eps128Val 2176 + 1) / 2) = 460170019223930 := by
  have hL0 : (eps128Val (2176 - 1) + 1) / 2 = 11983489 := by decide +kernel
  have hL1 : (eps128Val 2176 + 1) / 2 = 12077476 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4601700192239292592039452) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 93987) (by decide +kernel) (by decide +kernel) seg_2176_0 ?_
  change runQuadMassHi28 256 524288 1 12077476 12077476 4601700192239292592039452 = 4601700192239292592039452
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2177_0 : evalQuadMassHi28Seg 256 12077476 94725 = 4620734293048744460676511 := by decide +kernel
private theorem bin_2177_ok : certInv128FromL 2177 ((eps128Val (2177 - 1) + 1) / 2) ((eps128Val 2177 + 1) / 2) = 462073429304875 := by
  have hL0 : (eps128Val (2177 - 1) + 1) / 2 = 12077476 := by decide +kernel
  have hL1 : (eps128Val 2177 + 1) / 2 = 12172201 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4620734293048744460676511) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 94725) (by decide +kernel) (by decide +kernel) seg_2177_0 ?_
  change runQuadMassHi28 256 524288 1 12172201 12172201 4620734293048744460676511 = 4620734293048744460676511
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2178_0 : evalQuadMassHi28Seg 256 12172201 95468 = 4592942921561961326957591 := by decide +kernel
private theorem bin_2178_ok : certInv128FromL 2178 ((eps128Val (2178 - 1) + 1) / 2) ((eps128Val 2178 + 1) / 2) = 459294292156197 := by
  have hL0 : (eps128Val (2178 - 1) + 1) / 2 = 12172201 := by decide +kernel
  have hL1 : (eps128Val 2178 + 1) / 2 = 12267669 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4592942921561961326957591) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 95468) (by decide +kernel) (by decide +kernel) seg_2178_0 ?_
  change runQuadMassHi28 256 524288 1 12267669 12267669 4592942921561961326957591 = 4592942921561961326957591
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2179_0 : evalQuadMassHi28Seg 256 12267669 96216 = 4613533090147743124617678 := by decide +kernel
private theorem bin_2179_ok : certInv128FromL 2179 ((eps128Val (2179 - 1) + 1) / 2) ((eps128Val 2179 + 1) / 2) = 461353309014775 := by
  have hL0 : (eps128Val (2179 - 1) + 1) / 2 = 12267669 := by decide +kernel
  have hL1 : (eps128Val 2179 + 1) / 2 = 12363885 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4613533090147743124617678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 96216) (by decide +kernel) (by decide +kernel) seg_2179_0 ?_
  change runQuadMassHi28 256 524288 1 12363885 12363885 4613533090147743124617678 = 4613533090147743124617678
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2180_0 : evalQuadMassHi28Seg 256 12363885 96972 = 4557978901903492926092954 := by decide +kernel
private theorem bin_2180_ok : certInv128FromL 2180 ((eps128Val (2180 - 1) + 1) / 2) ((eps128Val 2180 + 1) / 2) = 455797890190350 := by
  have hL0 : (eps128Val (2180 - 1) + 1) / 2 = 12363885 := by decide +kernel
  have hL1 : (eps128Val 2180 + 1) / 2 = 12460857 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4557978901903492926092954) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 96972) (by decide +kernel) (by decide +kernel) seg_2180_0 ?_
  change runQuadMassHi28 256 524288 1 12460857 12460857 4557978901903492926092954 = 4557978901903492926092954
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2181_0 : evalQuadMassHi28Seg 256 12460857 97731 = 4603581511344932037381632 := by decide +kernel
private theorem bin_2181_ok : certInv128FromL 2181 ((eps128Val (2181 - 1) + 1) / 2) ((eps128Val 2181 + 1) / 2) = 460358151134494 := by
  have hL0 : (eps128Val (2181 - 1) + 1) / 2 = 12460857 := by decide +kernel
  have hL1 : (eps128Val 2181 + 1) / 2 = 12558588 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4603581511344932037381632) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 97731) (by decide +kernel) (by decide +kernel) seg_2181_0 ?_
  change runQuadMassHi28 256 524288 1 12558588 12558588 4603581511344932037381632 = 4603581511344932037381632
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2182_0 : evalQuadMassHi28Seg 256 12558588 98499 = 4529286546489242119869972 := by decide +kernel
private theorem bin_2182_ok : certInv128FromL 2182 ((eps128Val (2182 - 1) + 1) / 2) ((eps128Val 2182 + 1) / 2) = 452928654648925 := by
  have hL0 : (eps128Val (2182 - 1) + 1) / 2 = 12558588 := by decide +kernel
  have hL1 : (eps128Val 2182 + 1) / 2 = 12657087 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4529286546489242119869972) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 98499) (by decide +kernel) (by decide +kernel) seg_2182_0 ?_
  change runQuadMassHi28 256 524288 1 12657087 12657087 4529286546489242119869972 = 4529286546489242119869972
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2183_0 : evalQuadMassHi28Seg 256 12657087 99270 = 4571644478415314957551208 := by decide +kernel
private theorem bin_2183_ok : certInv128FromL 2183 ((eps128Val (2183 - 1) + 1) / 2) ((eps128Val 2183 + 1) / 2) = 457164447841532 := by
  have hL0 : (eps128Val (2183 - 1) + 1) / 2 = 12657087 := by decide +kernel
  have hL1 : (eps128Val 2183 + 1) / 2 = 12756357 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4571644478415314957551208) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 99270) (by decide +kernel) (by decide +kernel) seg_2183_0 ?_
  change runQuadMassHi28 256 524288 1 12756357 12756357 4571644478415314957551208 = 4571644478415314957551208
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2184_0 : evalQuadMassHi28Seg 256 12756357 100050 = 4586436793948087400838156 := by decide +kernel
private theorem bin_2184_ok : certInv128FromL 2184 ((eps128Val (2184 - 1) + 1) / 2) ((eps128Val 2184 + 1) / 2) = 458643679394809 := by
  have hL0 : (eps128Val (2184 - 1) + 1) / 2 = 12756357 := by decide +kernel
  have hL1 : (eps128Val 2184 + 1) / 2 = 12856407 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4586436793948087400838156) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 100050) (by decide +kernel) (by decide +kernel) seg_2184_0 ?_
  change runQuadMassHi28 256 524288 1 12856407 12856407 4586436793948087400838156 = 4586436793948087400838156
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2185_0 : evalQuadMassHi28Seg 256 12856407 100834 = 4592973335766179164933365 := by decide +kernel
private theorem bin_2185_ok : certInv128FromL 2185 ((eps128Val (2185 - 1) + 1) / 2) ((eps128Val 2185 + 1) / 2) = 459297333576618 := by
  have hL0 : (eps128Val (2185 - 1) + 1) / 2 = 12856407 := by decide +kernel
  have hL1 : (eps128Val 2185 + 1) / 2 = 12957241 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4592973335766179164933365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 100834) (by decide +kernel) (by decide +kernel) seg_2185_0 ?_
  change runQuadMassHi28 256 524288 1 12957241 12957241 4592973335766179164933365 = 4592973335766179164933365
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2186_0 : evalQuadMassHi28Seg 256 12957241 101625 = 4574910993552973101387511 := by decide +kernel
private theorem bin_2186_ok : certInv128FromL 2186 ((eps128Val (2186 - 1) + 1) / 2) ((eps128Val 2186 + 1) / 2) = 457491099355298 := by
  have hL0 : (eps128Val (2186 - 1) + 1) / 2 = 12957241 := by decide +kernel
  have hL1 : (eps128Val 2186 + 1) / 2 = 13058866 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4574910993552973101387511) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 101625) (by decide +kernel) (by decide +kernel) seg_2186_0 ?_
  change runQuadMassHi28 256 524288 1 13058866 13058866 4574910993552973101387511 = 4574910993552973101387511
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2187_0 : evalQuadMassHi28Seg 256 13058866 102422 = 4556099078513106966997878 := by decide +kernel
private theorem bin_2187_ok : certInv128FromL 2187 ((eps128Val (2187 - 1) + 1) / 2) ((eps128Val 2187 + 1) / 2) = 455609907851311 := by
  have hL0 : (eps128Val (2187 - 1) + 1) / 2 = 13058866 := by decide +kernel
  have hL1 : (eps128Val 2187 + 1) / 2 = 13161288 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4556099078513106966997878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 102422) (by decide +kernel) (by decide +kernel) seg_2187_0 ?_
  change runQuadMassHi28 256 524288 1 13161288 13161288 4556099078513106966997878 = 4556099078513106966997878
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2188_0 : evalQuadMassHi28Seg 256 13161288 103225 = 4598962624693453503845401 := by decide +kernel
private theorem bin_2188_ok : certInv128FromL 2188 ((eps128Val (2188 - 1) + 1) / 2) ((eps128Val 2188 + 1) / 2) = 459896262469346 := by
  have hL0 : (eps128Val (2188 - 1) + 1) / 2 = 13161288 := by decide +kernel
  have hL1 : (eps128Val 2188 + 1) / 2 = 13264513 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4598962624693453503845401) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 103225) (by decide +kernel) (by decide +kernel) seg_2188_0 ?_
  change runQuadMassHi28 256 524288 1 13264513 13264513 4598962624693453503845401 = 4598962624693453503845401
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2189_0 : evalQuadMassHi28Seg 256 13264513 104035 = 4571098235842757071459813 := by decide +kernel
private theorem bin_2189_ok : certInv128FromL 2189 ((eps128Val (2189 - 1) + 1) / 2) ((eps128Val 2189 + 1) / 2) = 457109823584276 := by
  have hL0 : (eps128Val (2189 - 1) + 1) / 2 = 13264513 := by decide +kernel
  have hL1 : (eps128Val 2189 + 1) / 2 = 13368548 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4571098235842757071459813) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 104035) (by decide +kernel) (by decide +kernel) seg_2189_0 ?_
  change runQuadMassHi28 256 524288 1 13368548 13368548 4571098235842757071459813 = 4571098235842757071459813
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2190_0 : evalQuadMassHi28Seg 256 13368548 104851 = 4561875410647148924040068 := by decide +kernel
private theorem bin_2190_ok : certInv128FromL 2190 ((eps128Val (2190 - 1) + 1) / 2) ((eps128Val 2190 + 1) / 2) = 456187541064715 := by
  have hL0 : (eps128Val (2190 - 1) + 1) / 2 = 13368548 := by decide +kernel
  have hL1 : (eps128Val 2190 + 1) / 2 = 13473399 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4561875410647148924040068) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 104851) (by decide +kernel) (by decide +kernel) seg_2190_0 ?_
  change runQuadMassHi28 256 524288 1 13473399 13473399 4561875410647148924040068 = 4561875410647148924040068
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2191_0 : evalQuadMassHi28Seg 256 13473399 105673 = 4597000367419720342023310 := by decide +kernel
private theorem bin_2191_ok : certInv128FromL 2191 ((eps128Val (2191 - 1) + 1) / 2) ((eps128Val 2191 + 1) / 2) = 459700036741973 := by
  have hL0 : (eps128Val (2191 - 1) + 1) / 2 = 13473399 := by decide +kernel
  have hL1 : (eps128Val 2191 + 1) / 2 = 13579072 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4597000367419720342023310) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 105673) (by decide +kernel) (by decide +kernel) seg_2191_0 ?_
  change runQuadMassHi28 256 524288 1 13579072 13579072 4597000367419720342023310 = 4597000367419720342023310
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2192_0 : evalQuadMassHi28Seg 256 13579072 106502 = 4524177533280055330447566 := by decide +kernel
private theorem bin_2192_ok : certInv128FromL 2192 ((eps128Val (2192 - 1) + 1) / 2) ((eps128Val 2192 + 1) / 2) = 452417753328006 := by
  have hL0 : (eps128Val (2192 - 1) + 1) / 2 = 13579072 := by decide +kernel
  have hL1 : (eps128Val 2192 + 1) / 2 = 13685574 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4524177533280055330447566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 106502) (by decide +kernel) (by decide +kernel) seg_2192_0 ?_
  change runQuadMassHi28 256 524288 1 13685574 13685574 4524177533280055330447566 = 4524177533280055330447566
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2193_0 : evalQuadMassHi28Seg 256 13685574 107337 = 4579222398401847994033601 := by decide +kernel
private theorem bin_2193_ok : certInv128FromL 2193 ((eps128Val (2193 - 1) + 1) / 2) ((eps128Val 2193 + 1) / 2) = 457922239840185 := by
  have hL0 : (eps128Val (2193 - 1) + 1) / 2 = 13685574 := by decide +kernel
  have hL1 : (eps128Val 2193 + 1) / 2 = 13792911 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4579222398401847994033601) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 107337) (by decide +kernel) (by decide +kernel) seg_2193_0 ?_
  change runQuadMassHi28 256 524288 1 13792911 13792911 4579222398401847994033601 = 4579222398401847994033601
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2194_0 : evalQuadMassHi28Seg 256 13792911 108179 = 4559157323968300833221309 := by decide +kernel
private theorem bin_2194_ok : certInv128FromL 2194 ((eps128Val (2194 - 1) + 1) / 2) ((eps128Val 2194 + 1) / 2) = 455915732396831 := by
  have hL0 : (eps128Val (2194 - 1) + 1) / 2 = 13792911 := by decide +kernel
  have hL1 : (eps128Val 2194 + 1) / 2 = 13901090 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4559157323968300833221309) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 108179) (by decide +kernel) (by decide +kernel) seg_2194_0 ?_
  change runQuadMassHi28 256 524288 1 13901090 13901090 4559157323968300833221309 = 4559157323968300833221309
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2195_0 : evalQuadMassHi28Seg 256 13901090 109028 = 4557652926201984600164324 := by decide +kernel
private theorem bin_2195_ok : certInv128FromL 2195 ((eps128Val (2195 - 1) + 1) / 2) ((eps128Val 2195 + 1) / 2) = 455765292620199 := by
  have hL0 : (eps128Val (2195 - 1) + 1) / 2 = 13901090 := by decide +kernel
  have hL1 : (eps128Val 2195 + 1) / 2 = 14010118 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4557652926201984600164324) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 109028) (by decide +kernel) (by decide +kernel) seg_2195_0 ?_
  change runQuadMassHi28 256 524288 1 14010118 14010118 4557652926201984600164324 = 4557652926201984600164324
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2196_0 : evalQuadMassHi28Seg 256 14010118 109882 = 4552439546957636324281528 := by decide +kernel
private theorem bin_2196_ok : certInv128FromL 2196 ((eps128Val (2196 - 1) + 1) / 2) ((eps128Val 2196 + 1) / 2) = 455243954695764 := by
  have hL0 : (eps128Val (2196 - 1) + 1) / 2 = 14010118 := by decide +kernel
  have hL1 : (eps128Val 2196 + 1) / 2 = 14120000 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4552439546957636324281528) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 109882) (by decide +kernel) (by decide +kernel) seg_2196_0 ?_
  change runQuadMassHi28 256 524288 1 14120000 14120000 4552439546957636324281528 = 4552439546957636324281528
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2197_0 : evalQuadMassHi28Seg 256 14120000 110745 = 4556918433402971877565425 := by decide +kernel
private theorem bin_2197_ok : certInv128FromL 2197 ((eps128Val (2197 - 1) + 1) / 2) ((eps128Val 2197 + 1) / 2) = 455691843340298 := by
  have hL0 : (eps128Val (2197 - 1) + 1) / 2 = 14120000 := by decide +kernel
  have hL1 : (eps128Val 2197 + 1) / 2 = 14230745 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4556918433402971877565425) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 110745) (by decide +kernel) (by decide +kernel) seg_2197_0 ?_
  change runQuadMassHi28 256 524288 1 14230745 14230745 4556918433402971877565425 = 4556918433402971877565425
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2198_0 : evalQuadMassHi28Seg 256 14230745 111613 = 4562363246689722071646222 := by decide +kernel
private theorem bin_2198_ok : certInv128FromL 2198 ((eps128Val (2198 - 1) + 1) / 2) ((eps128Val 2198 + 1) / 2) = 456236324668973 := by
  have hL0 : (eps128Val (2198 - 1) + 1) / 2 = 14230745 := by decide +kernel
  have hL1 : (eps128Val 2198 + 1) / 2 = 14342358 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4562363246689722071646222) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 111613) (by decide +kernel) (by decide +kernel) seg_2198_0 ?_
  change runQuadMassHi28 256 524288 1 14342358 14342358 4562363246689722071646222 = 4562363246689722071646222
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2199_0 : evalQuadMassHi28Seg 256 14342358 112489 = 4526816663381288549156074 := by decide +kernel
private theorem bin_2199_ok : certInv128FromL 2199 ((eps128Val (2199 - 1) + 1) / 2) ((eps128Val 2199 + 1) / 2) = 452681666338129 := by
  have hL0 : (eps128Val (2199 - 1) + 1) / 2 = 14342358 := by decide +kernel
  have hL1 : (eps128Val 2199 + 1) / 2 = 14454847 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4526816663381288549156074) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 112489) (by decide +kernel) (by decide +kernel) seg_2199_0 ?_
  change runQuadMassHi28 256 524288 1 14454847 14454847 4526816663381288549156074 = 4526816663381288549156074
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2200_0 : evalQuadMassHi28Seg 256 14454847 113370 = 4537463177838994799401933 := by decide +kernel
private theorem bin_2200_ok : certInv128FromL 2200 ((eps128Val (2200 - 1) + 1) / 2) ((eps128Val 2200 + 1) / 2) = 453746317783900 := by
  have hL0 : (eps128Val (2200 - 1) + 1) / 2 = 14454847 := by decide +kernel
  have hL1 : (eps128Val 2200 + 1) / 2 = 14568217 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4537463177838994799401933) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 113370) (by decide +kernel) (by decide +kernel) seg_2200_0 ?_
  change runQuadMassHi28 256 524288 1 14568217 14568217 4537463177838994799401933 = 4537463177838994799401933
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2201_0 : evalQuadMassHi28Seg 256 14568217 114260 = 4559455676138270290820361 := by decide +kernel
private theorem bin_2201_ok : certInv128FromL 2201 ((eps128Val (2201 - 1) + 1) / 2) ((eps128Val 2201 + 1) / 2) = 455945567613828 := by
  have hL0 : (eps128Val (2201 - 1) + 1) / 2 = 14568217 := by decide +kernel
  have hL1 : (eps128Val 2201 + 1) / 2 = 14682477 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4559455676138270290820361) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 114260) (by decide +kernel) (by decide +kernel) seg_2201_0 ?_
  change runQuadMassHi28 256 524288 1 14682477 14682477 4559455676138270290820361 = 4559455676138270290820361
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2202_0 : evalQuadMassHi28Seg 256 14682477 115156 = 4517238305261353886810626 := by decide +kernel
private theorem bin_2202_ok : certInv128FromL 2202 ((eps128Val (2202 - 1) + 1) / 2) ((eps128Val 2202 + 1) / 2) = 451723830526136 := by
  have hL0 : (eps128Val (2202 - 1) + 1) / 2 = 14682477 := by decide +kernel
  have hL1 : (eps128Val 2202 + 1) / 2 = 14797633 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4517238305261353886810626) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 115156) (by decide +kernel) (by decide +kernel) seg_2202_0 ?_
  change runQuadMassHi28 256 524288 1 14797633 14797633 4517238305261353886810626 = 4517238305261353886810626
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2203_0 : evalQuadMassHi28Seg 256 14797633 116060 = 4530011249629339027630618 := by decide +kernel
private theorem bin_2203_ok : certInv128FromL 2203 ((eps128Val (2203 - 1) + 1) / 2) ((eps128Val 2203 + 1) / 2) = 453001124962934 := by
  have hL0 : (eps128Val (2203 - 1) + 1) / 2 = 14797633 := by decide +kernel
  have hL1 : (eps128Val 2203 + 1) / 2 = 14913693 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4530011249629339027630618) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 116060) (by decide +kernel) (by decide +kernel) seg_2203_0 ?_
  change runQuadMassHi28 256 524288 1 14913693 14913693 4530011249629339027630618 = 4530011249629339027630618
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2204_0 : evalQuadMassHi28Seg 256 14913693 116969 = 4591243359965735231519494 := by decide +kernel
private theorem bin_2204_ok : certInv128FromL 2204 ((eps128Val (2204 - 1) + 1) / 2) ((eps128Val 2204 + 1) / 2) = 459124335996574 := by
  have hL0 : (eps128Val (2204 - 1) + 1) / 2 = 14913693 := by decide +kernel
  have hL1 : (eps128Val 2204 + 1) / 2 = 15030662 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4591243359965735231519494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 116969) (by decide +kernel) (by decide +kernel) seg_2204_0 ?_
  change runQuadMassHi28 256 524288 1 15030662 15030662 4591243359965735231519494 = 4591243359965735231519494
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2205_0 : evalQuadMassHi28Seg 256 15030662 117887 = 4552832689443247502144915 := by decide +kernel
private theorem bin_2205_ok : certInv128FromL 2205 ((eps128Val (2205 - 1) + 1) / 2) ((eps128Val 2205 + 1) / 2) = 455283268944325 := by
  have hL0 : (eps128Val (2205 - 1) + 1) / 2 = 15030662 := by decide +kernel
  have hL1 : (eps128Val 2205 + 1) / 2 = 15148549 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4552832689443247502144915) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 117887) (by decide +kernel) (by decide +kernel) seg_2205_0 ?_
  change runQuadMassHi28 256 524288 1 15148549 15148549 4552832689443247502144915 = 4552832689443247502144915
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2206_0 : evalQuadMassHi28Seg 256 15148549 118812 = 4522366726222142228386911 := by decide +kernel
private theorem bin_2206_ok : certInv128FromL 2206 ((eps128Val (2206 - 1) + 1) / 2) ((eps128Val 2206 + 1) / 2) = 452236672622215 := by
  have hL0 : (eps128Val (2206 - 1) + 1) / 2 = 15148549 := by decide +kernel
  have hL1 : (eps128Val 2206 + 1) / 2 = 15267361 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4522366726222142228386911) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 118812) (by decide +kernel) (by decide +kernel) seg_2206_0 ?_
  change runQuadMassHi28 256 524288 1 15267361 15267361 4522366726222142228386911 = 4522366726222142228386911
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2207_0 : evalQuadMassHi28Seg 256 15267361 119743 = 4556366617627202273204409 := by decide +kernel
private theorem bin_2207_ok : certInv128FromL 2207 ((eps128Val (2207 - 1) + 1) / 2) ((eps128Val 2207 + 1) / 2) = 455636661762721 := by
  have hL0 : (eps128Val (2207 - 1) + 1) / 2 = 15267361 := by decide +kernel
  have hL1 : (eps128Val 2207 + 1) / 2 = 15387104 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4556366617627202273204409) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 119743) (by decide +kernel) (by decide +kernel) seg_2207_0 ?_
  change runQuadMassHi28 256 524288 1 15387104 15387104 4556366617627202273204409 = 4556366617627202273204409
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2208_0 : evalQuadMassHi28Seg 256 15387104 120683 = 4526063322908853030692905 := by decide +kernel
private theorem bin_2208_ok : certInv128FromL 2208 ((eps128Val (2208 - 1) + 1) / 2) ((eps128Val 2208 + 1) / 2) = 452606332290886 := by
  have hL0 : (eps128Val (2208 - 1) + 1) / 2 = 15387104 := by decide +kernel
  have hL1 : (eps128Val 2208 + 1) / 2 = 15507787 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4526063322908853030692905) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 120683) (by decide +kernel) (by decide +kernel) seg_2208_0 ?_
  change runQuadMassHi28 256 524288 1 15507787 15507787 4526063322908853030692905 = 4526063322908853030692905
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2209_0 : evalQuadMassHi28Seg 256 15507787 121629 = 4496216556798206445863662 := by decide +kernel
private theorem bin_2209_ok : certInv128FromL 2209 ((eps128Val (2209 - 1) + 1) / 2) ((eps128Val 2209 + 1) / 2) = 449621655679821 := by
  have hL0 : (eps128Val (2209 - 1) + 1) / 2 = 15507787 := by decide +kernel
  have hL1 : (eps128Val 2209 + 1) / 2 = 15629416 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4496216556798206445863662) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 121629) (by decide +kernel) (by decide +kernel) seg_2209_0 ?_
  change runQuadMassHi28 256 524288 1 15629416 15629416 4496216556798206445863662 = 4496216556798206445863662
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2210_0 : evalQuadMassHi28Seg 256 15629416 122583 = 4511066861203441011559946 := by decide +kernel
private theorem bin_2210_ok : certInv128FromL 2210 ((eps128Val (2210 - 1) + 1) / 2) ((eps128Val 2210 + 1) / 2) = 451106686120345 := by
  have hL0 : (eps128Val (2210 - 1) + 1) / 2 = 15629416 := by decide +kernel
  have hL1 : (eps128Val 2210 + 1) / 2 = 15751999 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4511066861203441011559946) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 122583) (by decide +kernel) (by decide +kernel) seg_2210_0 ?_
  change runQuadMassHi28 256 524288 1 15751999 15751999 4511066861203441011559946 = 4511066861203441011559946
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2211_0 : evalQuadMassHi28Seg 256 15751999 123544 = 4525850625095185547238795 := by decide +kernel
private theorem bin_2211_ok : certInv128FromL 2211 ((eps128Val (2211 - 1) + 1) / 2) ((eps128Val 2211 + 1) / 2) = 452585062509519 := by
  have hL0 : (eps128Val (2211 - 1) + 1) / 2 = 15751999 := by decide +kernel
  have hL1 : (eps128Val 2211 + 1) / 2 = 15875543 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4525850625095185547238795) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 123544) (by decide +kernel) (by decide +kernel) seg_2211_0 ?_
  change runQuadMassHi28 256 524288 1 15875543 15875543 4525850625095185547238795 = 4525850625095185547238795
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2212_0 : evalQuadMassHi28Seg 256 15875543 124514 = 4535155676421701517121210 := by decide +kernel
private theorem bin_2212_ok : certInv128FromL 2212 ((eps128Val (2212 - 1) + 1) / 2) ((eps128Val 2212 + 1) / 2) = 453515567642171 := by
  have hL0 : (eps128Val (2212 - 1) + 1) / 2 = 15875543 := by decide +kernel
  have hL1 : (eps128Val 2212 + 1) / 2 = 16000057 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4535155676421701517121210) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 124514) (by decide +kernel) (by decide +kernel) seg_2212_0 ?_
  change runQuadMassHi28 256 524288 1 16000057 16000057 4535155676421701517121210 = 4535155676421701517121210
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2213_0 : evalQuadMassHi28Seg 256 16000057 125490 = 4510433797381876459185607 := by decide +kernel
private theorem bin_2213_ok : certInv128FromL 2213 ((eps128Val (2213 - 1) + 1) / 2) ((eps128Val 2213 + 1) / 2) = 451043379738188 := by
  have hL0 : (eps128Val (2213 - 1) + 1) / 2 = 16000057 := by decide +kernel
  have hL1 : (eps128Val 2213 + 1) / 2 = 16125547 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4510433797381876459185607) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 125490) (by decide +kernel) (by decide +kernel) seg_2213_0 ?_
  change runQuadMassHi28 256 524288 1 16125547 16125547 4510433797381876459185607 = 4510433797381876459185607
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2214_0 : evalQuadMassHi28Seg 256 16125547 126474 = 4530011593041124889683263 := by decide +kernel
private theorem bin_2214_ok : certInv128FromL 2214 ((eps128Val (2214 - 1) + 1) / 2) ((eps128Val 2214 + 1) / 2) = 453001159304113 := by
  have hL0 : (eps128Val (2214 - 1) + 1) / 2 = 16125547 := by decide +kernel
  have hL1 : (eps128Val 2214 + 1) / 2 = 16252021 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4530011593041124889683263) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 126474) (by decide +kernel) (by decide +kernel) seg_2214_0 ?_
  change runQuadMassHi28 256 524288 1 16252021 16252021 4530011593041124889683263 = 4530011593041124889683263
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2215_0 : evalQuadMassHi28Seg 256 16252021 127466 = 4519919751159677925726737 := by decide +kernel
private theorem bin_2215_ok : certInv128FromL 2215 ((eps128Val (2215 - 1) + 1) / 2) ((eps128Val 2215 + 1) / 2) = 451991975115968 := by
  have hL0 : (eps128Val (2215 - 1) + 1) / 2 = 16252021 := by decide +kernel
  have hL1 : (eps128Val 2215 + 1) / 2 = 16379487 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4519919751159677925726737) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 127466) (by decide +kernel) (by decide +kernel) seg_2215_0 ?_
  change runQuadMassHi28 256 524288 1 16379487 16379487 4519919751159677925726737 = 4519919751159677925726737
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2216_0 : evalQuadMassHi28Seg 256 16379487 128466 = 4515396308265190106789892 := by decide +kernel
private theorem bin_2216_ok : certInv128FromL 2216 ((eps128Val (2216 - 1) + 1) / 2) ((eps128Val 2216 + 1) / 2) = 451539630826520 := by
  have hL0 : (eps128Val (2216 - 1) + 1) / 2 = 16379487 := by decide +kernel
  have hL1 : (eps128Val 2216 + 1) / 2 = 16507953 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4515396308265190106789892) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 128466) (by decide +kernel) (by decide +kernel) seg_2216_0 ?_
  change runQuadMassHi28 256 524288 1 16507953 16507953 4515396308265190106789892 = 4515396308265190106789892
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2217_0 : evalQuadMassHi28Seg 256 16507953 129473 = 4509207118591894266299212 := by decide +kernel
private theorem bin_2217_ok : certInv128FromL 2217 ((eps128Val (2217 - 1) + 1) / 2) ((eps128Val 2217 + 1) / 2) = 450920711859190 := by
  have hL0 : (eps128Val (2217 - 1) + 1) / 2 = 16507953 := by decide +kernel
  have hL1 : (eps128Val 2217 + 1) / 2 = 16637426 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4509207118591894266299212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 129473) (by decide +kernel) (by decide +kernel) seg_2217_0 ?_
  change runQuadMassHi28 256 524288 1 16637426 16637426 4509207118591894266299212 = 4509207118591894266299212
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2218_0 : evalQuadMassHi28Seg 256 16637426 130489 = 4513765644443593903291536 := by decide +kernel
private theorem bin_2218_ok : certInv128FromL 2218 ((eps128Val (2218 - 1) + 1) / 2) ((eps128Val 2218 + 1) / 2) = 451376564444360 := by
  have hL0 : (eps128Val (2218 - 1) + 1) / 2 = 16637426 := by decide +kernel
  have hL1 : (eps128Val 2218 + 1) / 2 = 16767915 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4513765644443593903291536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 130489) (by decide +kernel) (by decide +kernel) seg_2218_0 ?_
  change runQuadMassHi28 256 524288 1 16767915 16767915 4513765644443593903291536 = 4513765644443593903291536
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_03 : SwNatBst Int := (NI 2193 457922239840185 (NI 2180 455797890190350 (NI 2174 459520465486704 (NI 2171 458404578233401 (NI 2169 461671472645204 (NI 2168 463703617769575 EI EI) (NI 2170 462736227193245 EI EI)) (NI 2173 460146415101460 (NI 2172 461618423364471 EI EI) EI)) (NI 2177 462073429304875 (NI 2176 460170019223930 (NI 2175 458538136542109 EI EI) EI) (NI 2179 461353309014775 (NI 2178 459294292156197 EI EI) EI))) (NI 2187 455609907851311 (NI 2184 458643679394809 (NI 2182 452928654648925 (NI 2181 460358151134494 EI EI) (NI 2183 457164447841532 EI EI)) (NI 2186 457491099355298 (NI 2185 459297333576618 EI EI) EI)) (NI 2190 456187541064715 (NI 2189 457109823584276 (NI 2188 459896262469346 EI EI) EI) (NI 2192 452417753328006 (NI 2191 459700036741973 EI EI) EI)))) (NI 2206 452236672622215 (NI 2200 453746317783900 (NI 2197 455691843340298 (NI 2195 455765292620199 (NI 2194 455915732396831 EI EI) (NI 2196 455243954695764 EI EI)) (NI 2199 452681666338129 (NI 2198 456236324668973 EI EI) EI)) (NI 2203 453001124962934 (NI 2202 451723830526136 (NI 2201 455945567613828 EI EI) EI) (NI 2205 455283268944325 (NI 2204 459124335996574 EI EI) EI))) (NI 2213 451043379738188 (NI 2210 451106686120345 (NI 2208 452606332290886 (NI 2207 455636661762721 EI EI) (NI 2209 449621655679821 EI EI)) (NI 2212 453515567642171 (NI 2211 452585062509519 EI EI) EI)) (NI 2216 451539630826520 (NI 2215 451991975115968 (NI 2214 453001159304113 EI EI) EI) (NI 2218 451376564444360 (NI 2217 450920711859190 EI EI) EI)))))
theorem inv128Tree_03_range : inv128Tree_03.checkRange 2168 51 = true := by decide +kernel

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

theorem inv128Tree_03_ok {k : Nat} {v : Int} (h : inv128Tree_03.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2193_ok (node_ok bin_2180_ok (node_ok bin_2174_ok (node_ok bin_2171_ok (node_ok bin_2169_ok (node_ok bin_2168_ok empty_ok empty_ok) (node_ok bin_2170_ok empty_ok empty_ok)) (node_ok bin_2173_ok (node_ok bin_2172_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2177_ok (node_ok bin_2176_ok (node_ok bin_2175_ok empty_ok empty_ok) empty_ok) (node_ok bin_2179_ok (node_ok bin_2178_ok empty_ok empty_ok) empty_ok))) (node_ok bin_2187_ok (node_ok bin_2184_ok (node_ok bin_2182_ok (node_ok bin_2181_ok empty_ok empty_ok) (node_ok bin_2183_ok empty_ok empty_ok)) (node_ok bin_2186_ok (node_ok bin_2185_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2190_ok (node_ok bin_2189_ok (node_ok bin_2188_ok empty_ok empty_ok) empty_ok) (node_ok bin_2192_ok (node_ok bin_2191_ok empty_ok empty_ok) empty_ok)))) (node_ok bin_2206_ok (node_ok bin_2200_ok (node_ok bin_2197_ok (node_ok bin_2195_ok (node_ok bin_2194_ok empty_ok empty_ok) (node_ok bin_2196_ok empty_ok empty_ok)) (node_ok bin_2199_ok (node_ok bin_2198_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2203_ok (node_ok bin_2202_ok (node_ok bin_2201_ok empty_ok empty_ok) empty_ok) (node_ok bin_2205_ok (node_ok bin_2204_ok empty_ok empty_ok) empty_ok))) (node_ok bin_2213_ok (node_ok bin_2210_ok (node_ok bin_2208_ok (node_ok bin_2207_ok empty_ok empty_ok) (node_ok bin_2209_ok empty_ok empty_ok)) (node_ok bin_2212_ok (node_ok bin_2211_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2216_ok (node_ok bin_2215_ok (node_ok bin_2214_ok empty_ok empty_ok) empty_ok) (node_ok bin_2218_ok (node_ok bin_2217_ok empty_ok empty_ok) empty_ok))))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

import Goldbach.LinnikConstantsAuxOrderMomentData

namespace Goldbach.Linnik

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem tile48 : (orderTile checkedOrderBlocks 48).moments 12289 = (495810099445, 6156455421568560) := by
  decide +kernel

private theorem tile49 : (orderTile checkedOrderBlocks 49).moments 12545 = (495660895852, 6281473991975979) := by
  decide +kernel

private theorem tile50 : (orderTile checkedOrderBlocks 50).moments 12801 = (495913289866, 6411636299077073) := by
  decide +kernel

private theorem tile51 : (orderTile checkedOrderBlocks 51).moments 13057 = (495330949206, 6530875549050960) := by
  decide +kernel

private theorem tile52 : (orderTile checkedOrderBlocks 52).moments 13313 = (495466736625, 6659404624923019) := by
  decide +kernel

private theorem tile53 : (orderTile checkedOrderBlocks 53).moments 13569 = (496730725243, 6803645269975470) := by
  decide +kernel

private theorem tile54 : (orderTile checkedOrderBlocks 54).moments 13825 = (495748487406, 6917215849675102) := by
  decide +kernel

private theorem tile55 : (orderTile checkedOrderBlocks 55).moments 14081 = (495082118369, 7034558270870618) := by
  decide +kernel

private theorem tile56 : (orderTile checkedOrderBlocks 56).moments 14337 = (496494502836, 7181743078803479) := by
  decide +kernel

private theorem tile57 : (orderTile checkedOrderBlocks 57).moments 14593 = (495041999297, 7287456733911505) := by
  decide +kernel

private theorem tile58 : (orderTile checkedOrderBlocks 58).moments 14849 = (495738892723, 7424532584112576) := by
  decide +kernel

private theorem tile59 : (orderTile checkedOrderBlocks 59).moments 15105 = (496767698398, 7567222324832806) := by
  decide +kernel

private theorem tile60 : (orderTile checkedOrderBlocks 60).moments 15361 = (494844412946, 7664624584874819) := by
  decide +kernel

private theorem tile61 : (orderTile checkedOrderBlocks 61).moments 15617 = (495664532568, 7804076892620608) := by
  decide +kernel

private theorem tile62 : (orderTile checkedOrderBlocks 62).moments 15873 = (496958784326, 7951808148002428) := by
  decide +kernel

private theorem tile63 : (orderTile checkedOrderBlocks 63).moments 16129 = (495611161250, 8057265846086954) := by
  decide +kernel

theorem orderMoments3 (i : ℕ) (hlo : 48 ≤ i) (hhi : i < 64) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) = checkedOrderMoments[i]?.getD (0, 0) := by
  interval_cases i
  · exact tile48
  · exact tile49
  · exact tile50
  · exact tile51
  · exact tile52
  · exact tile53
  · exact tile54
  · exact tile55
  · exact tile56
  · exact tile57
  · exact tile58
  · exact tile59
  · exact tile60
  · exact tile61
  · exact tile62
  · exact tile63

end Goldbach.Linnik

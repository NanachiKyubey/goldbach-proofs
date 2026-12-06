import Goldbach.DoubleSieve6Data225GeometryD7Part16DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part16DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk079 : List (ChamberPacket 6) := [geometryD7Chunk079Packet]

theorem geometryD7Chunk079_checked : geometryD7Chunk079.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk079_misc
    geometryD7Chunk079_vertices_all geometryD7Chunk079_planes_all geometryD7Chunk079_pairs_all geometryD7Chunk079_rows_all, rfl⟩

end Goldbach.DS6.Finite

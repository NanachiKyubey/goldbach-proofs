import Goldbach.DoubleSieve6Data225GeometryD7Part06ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part06EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk030 : List (ChamberPacket 6) := [geometryD7Chunk030Packet]

theorem geometryD7Chunk030_checked : geometryD7Chunk030.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk030_misc
    geometryD7Chunk030_vertices_all geometryD7Chunk030_planes_all geometryD7Chunk030_pairs_all geometryD7Chunk030_rows_all, rfl⟩

end Goldbach.DS6.Finite

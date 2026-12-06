import Goldbach.DoubleSieve6Data225GeometryD7Part14DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part14DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk070 : List (ChamberPacket 6) := [geometryD7Chunk070Packet]

theorem geometryD7Chunk070_checked : geometryD7Chunk070.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk070_misc
    geometryD7Chunk070_vertices_all geometryD7Chunk070_planes_all geometryD7Chunk070_pairs_all geometryD7Chunk070_rows_all, rfl⟩

end Goldbach.DS6.Finite

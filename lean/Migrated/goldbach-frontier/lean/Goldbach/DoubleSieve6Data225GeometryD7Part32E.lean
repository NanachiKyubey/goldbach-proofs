import Goldbach.DoubleSieve6Data225GeometryD7Part32ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part32EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk160 : List (ChamberPacket 6) := [geometryD7Chunk160Packet]

theorem geometryD7Chunk160_checked : geometryD7Chunk160.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk160_misc
    geometryD7Chunk160_vertices_all geometryD7Chunk160_planes_all geometryD7Chunk160_pairs_all geometryD7Chunk160_rows_all, rfl⟩

end Goldbach.DS6.Finite

import Goldbach.DoubleSieve6Data225GeometryD7Part14CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part14CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk069 : List (ChamberPacket 6) := [geometryD7Chunk069Packet]

theorem geometryD7Chunk069_checked : geometryD7Chunk069.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk069_misc
    geometryD7Chunk069_vertices_all geometryD7Chunk069_planes_all geometryD7Chunk069_pairs_all geometryD7Chunk069_rows_all, rfl⟩

end Goldbach.DS6.Finite

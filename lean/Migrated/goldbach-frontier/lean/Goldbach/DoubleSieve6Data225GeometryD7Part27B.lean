import Goldbach.DoubleSieve6Data225GeometryD7Part27BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part27BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk132 : List (ChamberPacket 6) := [geometryD7Chunk132Packet]

theorem geometryD7Chunk132_checked : geometryD7Chunk132.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk132_misc
    geometryD7Chunk132_vertices_all geometryD7Chunk132_planes_all geometryD7Chunk132_pairs_all geometryD7Chunk132_rows_all, rfl⟩

end Goldbach.DS6.Finite

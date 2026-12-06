import Goldbach.DoubleSieve6Data225GeometryD6Part47BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part47BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk234 : List (ChamberPacket 5) := [geometryD6Chunk234Packet]

theorem geometryD6Chunk234_checked : geometryD6Chunk234.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk234_misc
    geometryD6Chunk234_vertices_all geometryD6Chunk234_planes_all geometryD6Chunk234_pairs_all geometryD6Chunk234_rows_all, rfl⟩

end Goldbach.DS6.Finite

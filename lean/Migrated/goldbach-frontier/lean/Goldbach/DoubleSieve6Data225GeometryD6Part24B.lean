import Goldbach.DoubleSieve6Data225GeometryD6Part24BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part24BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk117 : List (ChamberPacket 5) := [geometryD6Chunk117Packet]

theorem geometryD6Chunk117_checked : geometryD6Chunk117.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk117_misc
    geometryD6Chunk117_vertices_all geometryD6Chunk117_planes_all geometryD6Chunk117_pairs_all geometryD6Chunk117_rows_all, rfl⟩

end Goldbach.DS6.Finite

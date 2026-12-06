import Goldbach.DoubleSieve6Data225GeometryD6Part35DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part35DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk174 : List (ChamberPacket 5) := [geometryD6Chunk174Packet]

theorem geometryD6Chunk174_checked : geometryD6Chunk174.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk174_misc
    geometryD6Chunk174_vertices_all geometryD6Chunk174_planes_all geometryD6Chunk174_pairs_all geometryD6Chunk174_rows_all, rfl⟩

end Goldbach.DS6.Finite

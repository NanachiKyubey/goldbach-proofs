import Goldbach.DoubleSieve6Data225GeometryD6Part57BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part57BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk283 : List (ChamberPacket 5) := [geometryD6Chunk283Packet]

theorem geometryD6Chunk283_checked : geometryD6Chunk283.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk283_misc
    geometryD6Chunk283_vertices_all geometryD6Chunk283_planes_all geometryD6Chunk283_pairs_all geometryD6Chunk283_rows_all, rfl⟩

end Goldbach.DS6.Finite

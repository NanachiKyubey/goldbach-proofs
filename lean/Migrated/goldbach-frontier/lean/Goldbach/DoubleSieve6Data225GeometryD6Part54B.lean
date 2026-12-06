import Goldbach.DoubleSieve6Data225GeometryD6Part54BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part54BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk267 : List (ChamberPacket 5) := [geometryD6Chunk267Packet]

theorem geometryD6Chunk267_checked : geometryD6Chunk267.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk267_misc
    geometryD6Chunk267_vertices_all geometryD6Chunk267_planes_all geometryD6Chunk267_pairs_all geometryD6Chunk267_rows_all, rfl⟩

end Goldbach.DS6.Finite

import Goldbach.DoubleSieve6Data225GeometryD6Part39DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part39DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk194 : List (ChamberPacket 5) := [geometryD6Chunk194Packet]

theorem geometryD6Chunk194_checked : geometryD6Chunk194.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk194_misc
    geometryD6Chunk194_vertices_all geometryD6Chunk194_planes_all geometryD6Chunk194_pairs_all geometryD6Chunk194_rows_all, rfl⟩

end Goldbach.DS6.Finite

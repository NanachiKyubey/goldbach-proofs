import Goldbach.DoubleSieve6Data225GeometryD7Part39DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part39DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk194 : List (ChamberPacket 6) := [geometryD7Chunk194Packet]

theorem geometryD7Chunk194_checked : geometryD7Chunk194.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk194_misc
    geometryD7Chunk194_vertices_all geometryD7Chunk194_planes_all geometryD7Chunk194_pairs_all geometryD7Chunk194_rows_all, rfl⟩

end Goldbach.DS6.Finite

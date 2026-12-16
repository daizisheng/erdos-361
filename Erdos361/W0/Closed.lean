import Erdos361.W0.SmallRange
import Erdos361.W0.CertifiedCorners.C00
import Erdos361.W0.CertifiedCorners.C01
import Erdos361.W0.CertifiedCorners.C02
import Erdos361.W0.CertifiedCorners.C03
import Erdos361.W0.CertifiedCorners.C04
import Erdos361.W0.CertifiedCorners.C05
import Erdos361.W0.CertifiedCorners.C06
import Erdos361.W0.CertifiedCorners.C07
import Erdos361.W0.CertifiedCorners.C08
import Erdos361.W0.CertifiedCorners.C09
import Erdos361.W0.CertifiedCorners.C10
import Erdos361.W0.CertifiedCorners.C11
import Erdos361.W0.CertifiedCorners.C12
import Erdos361.W0.CertifiedCorners.C13
import Erdos361.W0.CertifiedCorners.C14
import Erdos361.W0.CertifiedCorners.C15
import Erdos361.W0.CertifiedCorners.C16
import Erdos361.W0.CertifiedCorners.C17
import Erdos361.W0.CertifiedCorners.C18
import Erdos361.W0.CertifiedCorners.C19
import Erdos361.W0.CertifiedCorners.C20
import Erdos361.W0.CertifiedCorners.C21

noncomputable section
open Set
namespace Erdos361.W0Closed
open Erdos361.W0Contract Erdos361.W0SmallRange Erdos361.W0CertifiedCorners
theorem w0 {Q : Type*} [Fintype Q] [AddCommGroup Q] : W0 Q := by
  apply w0_iff_corners.mpr
  intro Ω hΩ
  exact ⟨corner_11_210 hΩ,
    corner_21_380 hΩ,
    corner_10_171 hΩ,
    corner_19_306 hΩ,
    corner_9_136 hΩ,
    corner_17_240 hΩ,
    corner_8_105 hΩ,
    corner_15_182 hΩ,
    corner_7_78 hΩ,
    corner_13_132 hΩ,
    corner_6_55 hΩ,
    corner_11_90 hΩ,
    corner_5_36 hΩ,
    corner_9_56 hΩ,
    corner_4_21 hΩ,
    corner_7_30 hΩ,
    corner_79_280 hΩ,
    corner_921_3080 hΩ,
    corner_67_220 hΩ,
    corner_23_60 hΩ,
    corner_59_140 hΩ,
    corner_37_84 hΩ⟩
#print axioms w0
end Erdos361.W0Closed

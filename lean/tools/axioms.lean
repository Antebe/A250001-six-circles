import CircleCount.Main
import CircleCount.AngleCert.All
import CircleCount.AngleCert.Test
import CircleCount.AngleCert.TestCrossing
open CircleCount CircleCount.AngleCert

/-! `#print axioms` for the main theorems.
Run in the folder lean/ after `lake build CircleCount CircleCount.AngleCert.All`:  `lake env lean tools/axioms.lean` -/

#print axioms CircleCount.a6_value
#print axioms CircleCount.pseudo_counts
#print axioms CircleCount.circle_counts_le5
#print axioms CircleCount.AngleCert.not_drawable_entries
#print axioms CircleCount.AngleCert.not_drawable_1079
#print axioms CircleCount.AngleCert.entries_ok
#print axioms CircleCount.AngleCert.entries_length
#print axioms CircleCount.AngleCert.entries_increasing
#print axioms CircleCount.AngleCert.entries_without_K
#print axioms CircleCount.AngleCert.entries_with_K
#print axioms CircleCount.AngleCert.Data.p00_ok
#print axioms CircleCount.AngleCert.Data.p01_ok
#print axioms CircleCount.AngleCert.Data.p02_ok
#print axioms CircleCount.AngleCert.Data.p03_ok
#print axioms CircleCount.AngleCert.Data.p04_ok
#print axioms CircleCount.AngleCert.Data.p05_ok
#print axioms CircleCount.AngleCert.Data.p06_ok
#print axioms CircleCount.AngleCert.Data.p07_ok
#print axioms CircleCount.AngleCert.Data.p08_ok
#print axioms CircleCount.AngleCert.Data.p09_ok
#print axioms CircleCount.AngleCert.Data.p10_ok
#print axioms CircleCount.AngleCert.Data.p11_ok
#print axioms CircleCount.AngleCert.Data.p12_ok
#print axioms CircleCount.AngleCert.Data.p13_ok
#print axioms CircleCount.AngleCert.Data.p14_ok
#print axioms CircleCount.AngleCert.Data.p15_ok
#print axioms CircleCount.AngleCert.checkAngle_sound
#print axioms CircleCount.AngleCert.checkAngle_sound6
#print axioms CircleCount.AngleCert.checkTable_sound
#print axioms CircleCount.AngleCert.not_drawable_of_all
#print axioms CircleCount.anglesN
#print axioms CircleCount.Circle.angle_sum_gt
#print axioms CircleCount.Circle.det_pos_of_regions
#print axioms CircleCount.Circle.missing_of_det_neg
#print axioms CircleCount.Circle.polar_pos
#print axioms CircleCount.Circle.krupp_sum
#print axioms CircleCount.sum_gt_pi
#print axioms CircleCount.polar_real
#print axioms CircleCount.AngleCert.Test.not_drawable_331
#print axioms CircleCount.AngleCert.Test.not_drawable_356
#print axioms CircleCount.AngleCert.Test.not_drawable_487
#print axioms CircleCount.AngleCert.Test.not_drawable_648
#print axioms CircleCount.AngleCert.Test.table331_eq
#print axioms CircleCount.AngleCert.Test.drawable6_concentric
#print axioms CircleCount.AngleCert.Test.no_certificate_concentric
#print axioms CircleCount.AngleCert.TestCrossing.drawable_six
#print axioms CircleCount.AngleCert.TestCrossing.drawable_six_flipped
#print axioms CircleCount.AngleCert.TestCrossing.no_certificate_six

#check @CircleCount.AngleCert.not_drawable_entries
#check @CircleCount.AngleCert.checkAngle_sound
#check @CircleCount.AngleCert.checkAngle_sound6
#check @CircleCount.AngleCert.checkTable_sound
#print CircleCount.Drawable6
#eval CircleCount.AngleCert.entries.length

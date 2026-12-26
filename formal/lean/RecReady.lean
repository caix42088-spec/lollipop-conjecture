import RecValid
import RecRow2
import RecRow3
import RecRow4
import RecRow5
import RecRow6
import RecRow7
import RecRow8
import RecRow9
import RecRow10
import RecRow11
import RecRow12
import RecRow13
import RecRow14
import RecRow15
import RecRow16
import RecRow17
import RecRow18
import RecRow19
import RecRow20

namespace Lollipop.RecSpec
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

theorem valid_numbers : Valid numbers.table := by
  apply verified
  · unfold Covers; decide +kernel
  intro h lo hi
  have c : h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20

#print axioms valid_numbers
end Lollipop.RecSpec
import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check7 : ok numbers 7 = true := by decide +kernel
#print axioms check7
end Lollipop.RecSpec

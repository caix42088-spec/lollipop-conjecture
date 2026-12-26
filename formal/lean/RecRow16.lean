import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check16 : ok numbers 16 = true := by decide +kernel
#print axioms check16
end Lollipop.RecSpec

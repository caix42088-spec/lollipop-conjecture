import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check17 : ok numbers 17 = true := by decide +kernel
#print axioms check17
end Lollipop.RecSpec

import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check13 : ok numbers 13 = true := by decide +kernel
#print axioms check13
end Lollipop.RecSpec

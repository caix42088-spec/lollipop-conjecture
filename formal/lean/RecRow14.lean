import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check14 : ok numbers 14 = true := by decide +kernel
#print axioms check14
end Lollipop.RecSpec

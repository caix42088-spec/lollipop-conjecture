import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check11 : ok numbers 11 = true := by decide +kernel
#print axioms check11
end Lollipop.RecSpec

import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check10 : ok numbers 10 = true := by decide +kernel
#print axioms check10
end Lollipop.RecSpec

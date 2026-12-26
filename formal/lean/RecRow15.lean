import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check15 : ok numbers 15 = true := by decide +kernel
#print axioms check15
end Lollipop.RecSpec

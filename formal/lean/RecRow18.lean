import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check18 : ok numbers 18 = true := by decide +kernel
#print axioms check18
end Lollipop.RecSpec

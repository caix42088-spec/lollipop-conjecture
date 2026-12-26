import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check19 : ok numbers 19 = true := by decide +kernel
#print axioms check19
end Lollipop.RecSpec

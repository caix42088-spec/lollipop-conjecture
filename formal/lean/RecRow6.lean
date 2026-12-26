import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check6 : ok numbers 6 = true := by decide +kernel
#print axioms check6
end Lollipop.RecSpec

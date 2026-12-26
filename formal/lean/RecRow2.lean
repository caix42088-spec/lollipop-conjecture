import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check2 : ok numbers 2 = true := by decide +kernel
#print axioms check2
end Lollipop.RecSpec

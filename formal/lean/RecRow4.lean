import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check4 : ok numbers 4 = true := by decide +kernel
#print axioms check4
end Lollipop.RecSpec

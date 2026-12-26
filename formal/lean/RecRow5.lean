import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check5 : ok numbers 5 = true := by decide +kernel
#print axioms check5
end Lollipop.RecSpec

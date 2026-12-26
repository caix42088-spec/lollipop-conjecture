import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check9 : ok numbers 9 = true := by decide +kernel
#print axioms check9
end Lollipop.RecSpec

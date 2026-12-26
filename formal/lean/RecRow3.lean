import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check3 : ok numbers 3 = true := by decide +kernel
#print axioms check3
end Lollipop.RecSpec

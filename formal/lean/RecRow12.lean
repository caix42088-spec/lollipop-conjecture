import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check12 : ok numbers 12 = true := by decide +kernel
#print axioms check12
end Lollipop.RecSpec

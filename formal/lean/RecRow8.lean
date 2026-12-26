import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check8 : ok numbers 8 = true := by decide +kernel
#print axioms check8
end Lollipop.RecSpec

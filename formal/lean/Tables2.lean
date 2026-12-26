import Tables1
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def G2_0 : Adj := [[false,false],[false,false]]
def G2_1 : Adj := [[false,true],[true,false]]
def pool2 : List Adj := [G2_0,G2_1]
theorem link2_0 : Links 1 pool2 G1_0 := by
  refine ⟨[(0, [0, 1]), (1, [0, 1])], ?_⟩
  decide +kernel
theorem cover2 : Covers 2 pool2 := by
  apply advance cover1
  exact first (link2_0) (finish)
#print axioms cover2
end Lollipop.Census

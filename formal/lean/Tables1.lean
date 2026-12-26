import Census
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def G0_0 : Adj := []
def pool0 : List Adj := [G0_0]
theorem cover0 : Covers 0 pool0 := start
def G1_0 : Adj := [[false]]
def pool1 : List Adj := [G1_0]
theorem link1_0 : Links 0 pool1 G0_0 := by
  refine ⟨[(0, [0])], ?_⟩
  decide +kernel
theorem cover1 : Covers 1 pool1 := by
  apply advance cover0
  exact first (link1_0) (finish)
#print axioms cover1
end Lollipop.Census

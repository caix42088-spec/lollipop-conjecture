import Tables2
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def G3_0 : Adj := [[false,false,false],[false,false,false],[false,false,false]]
def G3_1 : Adj := [[false,false,false],[false,false,true],[false,true,false]]
def G3_2 : Adj := [[false,false,true],[false,false,true],[true,true,false]]
def G3_3 : Adj := [[false,true,true],[true,false,true],[true,true,false]]
def pool3 : List Adj := [G3_0,G3_1,G3_2,G3_3]
theorem link3_0 : Links 2 pool3 G2_0 := by
  refine ⟨[(0, [0, 1, 2]), (1, [1, 0, 2]), (1, [2, 0, 1]), (2, [1, 2, 0])], ?_⟩
  decide +kernel
theorem link3_1 : Links 2 pool3 G2_1 := by
  refine ⟨[(1, [0, 1, 2]), (2, [0, 1, 2]), (2, [0, 2, 1]), (3, [0, 1, 2])], ?_⟩
  decide +kernel
theorem cover3 : Covers 3 pool3 := by
  apply advance cover2
  exact first (link3_0) (first (link3_1) (finish))
#print axioms cover3
end Lollipop.Census

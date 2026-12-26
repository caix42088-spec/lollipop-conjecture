import Tables3
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def G4_0 : Adj := [[false,false,false,false],[false,false,false,false],[false,false,false,false],[false,false,false,false]]
def G4_1 : Adj := [[false,false,false,false],[false,false,false,false],[false,false,false,true],[false,false,true,false]]
def G4_2 : Adj := [[false,false,false,false],[false,false,false,true],[false,false,false,true],[false,true,true,false]]
def G4_3 : Adj := [[false,false,false,true],[false,false,false,true],[false,false,false,true],[true,true,true,false]]
def G4_4 : Adj := [[false,false,false,false],[false,false,true,true],[false,true,false,true],[false,true,true,false]]
def G4_5 : Adj := [[false,false,false,true],[false,false,true,false],[false,true,false,false],[true,false,false,false]]
def G4_6 : Adj := [[false,false,false,true],[false,false,true,false],[false,true,false,true],[true,false,true,false]]
def G4_7 : Adj := [[false,false,false,true],[false,false,true,true],[false,true,false,true],[true,true,true,false]]
def G4_8 : Adj := [[false,false,true,true],[false,false,true,true],[true,true,false,false],[true,true,false,false]]
def G4_9 : Adj := [[false,false,true,true],[false,false,true,true],[true,true,false,true],[true,true,true,false]]
def G4_10 : Adj := [[false,true,true,true],[true,false,true,true],[true,true,false,true],[true,true,true,false]]
def pool4 : List Adj := [G4_0,G4_1,G4_2,G4_3,G4_4,G4_5,G4_6,G4_7,G4_8,G4_9,G4_10]
theorem link4_0 : Links 3 pool4 G3_0 := by
  refine ⟨[(0, [0, 1, 2, 3]), (1, [1, 2, 0, 3]), (1, [1, 3, 0, 2]), (2, [1, 2, 3, 0]), (1, [2, 3, 0, 1]), (2, [2, 1, 3, 0]), (2, [3, 1, 2, 0]), (3, [1, 2, 3, 0])], ?_⟩
  decide +kernel
theorem link4_1 : Links 3 pool4 G3_1 := by
  refine ⟨[(1, [0, 1, 2, 3]), (2, [1, 0, 2, 3]), (2, [1, 0, 3, 2]), (4, [1, 0, 2, 3]), (5, [0, 2, 3, 1]), (6, [1, 2, 3, 0]), (6, [1, 3, 2, 0]), (7, [1, 2, 3, 0])], ?_⟩
  decide +kernel
theorem link4_2 : Links 3 pool4 G3_2 := by
  refine ⟨[(2, [0, 1, 2, 3]), (3, [0, 1, 2, 3]), (6, [0, 1, 3, 2]), (7, [1, 0, 2, 3]), (6, [0, 2, 3, 1]), (7, [2, 0, 1, 3]), (8, [0, 3, 1, 2]), (9, [1, 2, 0, 3])], ?_⟩
  decide +kernel
theorem link4_3 : Links 3 pool4 G3_3 := by
  refine ⟨[(4, [0, 1, 2, 3]), (7, [0, 1, 2, 3]), (7, [0, 1, 3, 2]), (9, [0, 1, 2, 3]), (7, [0, 2, 3, 1]), (9, [0, 2, 1, 3]), (9, [0, 3, 1, 2]), (10, [0, 1, 2, 3])], ?_⟩
  decide +kernel
theorem cover4 : Covers 4 pool4 := by
  apply advance cover3
  exact first (link4_0) (first (link4_1) (first (link4_2) (first (link4_3) (finish))))
#print axioms cover4
end Lollipop.Census

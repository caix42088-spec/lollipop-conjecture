import Tables4
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def G5_0 : Adj := [[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,false]]
def G5_1 : Adj := [[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,true],[false,false,false,true,false]]
def G5_2 : Adj := [[false,false,false,false,false],[false,false,false,false,false],[false,false,false,false,true],[false,false,false,false,true],[false,false,true,true,false]]
def G5_3 : Adj := [[false,false,false,false,false],[false,false,false,false,true],[false,false,false,false,true],[false,false,false,false,true],[false,true,true,true,false]]
def G5_4 : Adj := [[false,false,false,false,true],[false,false,false,false,true],[false,false,false,false,true],[false,false,false,false,true],[true,true,true,true,false]]
def G5_5 : Adj := [[false,false,false,false,false],[false,false,false,false,false],[false,false,false,true,true],[false,false,true,false,true],[false,false,true,true,false]]
def G5_6 : Adj := [[false,false,false,false,false],[false,false,false,false,true],[false,false,false,true,false],[false,false,true,false,false],[false,true,false,false,false]]
def G5_7 : Adj := [[false,false,false,false,false],[false,false,false,false,true],[false,false,false,true,false],[false,false,true,false,true],[false,true,false,true,false]]
def G5_8 : Adj := [[false,false,false,false,false],[false,false,false,false,true],[false,false,false,true,true],[false,false,true,false,true],[false,true,true,true,false]]
def G5_9 : Adj := [[false,true,false,false,false],[true,false,false,false,false],[false,false,false,false,true],[false,false,false,false,true],[false,false,true,true,false]]
def G5_10 : Adj := [[false,false,false,true,false],[false,false,false,false,true],[false,false,false,false,true],[true,false,false,false,true],[false,true,true,true,false]]
def G5_11 : Adj := [[false,false,false,false,true],[false,false,false,false,true],[false,false,false,true,true],[false,false,true,false,true],[true,true,true,true,false]]
def G5_12 : Adj := [[false,false,false,false,false],[false,false,false,true,true],[false,false,false,true,true],[false,true,true,false,false],[false,true,true,false,false]]
def G5_13 : Adj := [[false,false,false,false,false],[false,false,false,true,true],[false,false,false,true,true],[false,true,true,false,true],[false,true,true,true,false]]
def G5_14 : Adj := [[false,false,false,true,false],[false,false,true,false,false],[false,true,false,false,true],[true,false,false,false,true],[false,false,true,true,false]]
def G5_15 : Adj := [[false,false,false,false,true],[false,false,false,true,false],[false,false,false,true,true],[false,true,true,false,true],[true,false,true,true,false]]
def G5_16 : Adj := [[false,false,false,false,true],[false,false,true,true,false],[false,true,false,false,true],[false,true,false,false,true],[true,false,true,true,false]]
def G5_17 : Adj := [[false,false,false,false,true],[false,false,false,true,true],[false,false,false,true,true],[false,true,true,false,true],[true,true,true,true,false]]
def G5_18 : Adj := [[false,false,false,true,true],[false,false,false,true,true],[false,false,false,true,true],[true,true,true,false,false],[true,true,true,false,false]]
def G5_19 : Adj := [[false,false,false,true,true],[false,false,false,true,true],[false,false,false,true,true],[true,true,true,false,true],[true,true,true,true,false]]
def G5_20 : Adj := [[false,false,false,false,false],[false,false,true,true,true],[false,true,false,true,true],[false,true,true,false,true],[false,true,true,true,false]]
def G5_21 : Adj := [[false,true,false,false,false],[true,false,false,false,false],[false,false,false,true,true],[false,false,true,false,true],[false,false,true,true,false]]
def G5_22 : Adj := [[false,true,false,false,false],[true,false,false,false,true],[false,false,false,true,true],[false,false,true,false,true],[false,true,true,true,false]]
def G5_23 : Adj := [[false,false,true,false,false],[false,false,false,true,true],[true,false,false,true,true],[false,true,true,false,true],[false,true,true,true,false]]
def G5_24 : Adj := [[false,false,false,false,true],[false,false,true,true,true],[false,true,false,true,true],[false,true,true,false,true],[true,true,true,true,false]]
def G5_25 : Adj := [[false,false,false,true,true],[false,false,true,false,true],[false,true,false,false,true],[true,false,false,false,true],[true,true,true,true,false]]
def G5_26 : Adj := [[false,false,false,true,true],[false,false,true,false,true],[false,true,false,true,false],[true,false,true,false,false],[true,true,false,false,false]]
def G5_27 : Adj := [[false,true,false,false,true],[true,false,false,true,false],[false,false,false,true,true],[false,true,true,false,true],[true,false,true,true,false]]
def G5_28 : Adj := [[false,false,false,true,true],[false,false,true,false,true],[false,true,false,true,true],[true,false,true,false,true],[true,true,true,true,false]]
def G5_29 : Adj := [[false,true,true,false,false],[true,false,false,true,true],[true,false,false,true,true],[false,true,true,false,true],[false,true,true,true,false]]
def G5_30 : Adj := [[false,false,false,true,true],[false,false,true,true,true],[false,true,false,true,true],[true,true,true,false,true],[true,true,true,true,false]]
def G5_31 : Adj := [[false,false,true,true,true],[false,false,true,true,true],[true,true,false,false,true],[true,true,false,false,true],[true,true,true,true,false]]
def G5_32 : Adj := [[false,false,true,true,true],[false,false,true,true,true],[true,true,false,true,true],[true,true,true,false,true],[true,true,true,true,false]]
def G5_33 : Adj := [[false,true,true,true,true],[true,false,true,true,true],[true,true,false,true,true],[true,true,true,false,true],[true,true,true,true,false]]
def pool5 : List Adj := [G5_0,G5_1,G5_2,G5_3,G5_4,G5_5,G5_6,G5_7,G5_8,G5_9,G5_10,G5_11,G5_12,G5_13,G5_14,G5_15,G5_16,G5_17,G5_18,G5_19,G5_20,G5_21,G5_22,G5_23,G5_24,G5_25,G5_26,G5_27,G5_28,G5_29,G5_30,G5_31,G5_32,G5_33]
theorem link5_0 : Links 4 pool5 G4_0 := by
  refine ⟨[(0, [0, 1, 2, 3, 4]), (1, [1, 2, 3, 0, 4]), (1, [1, 2, 4, 0, 3]), (2, [1, 2, 3, 4, 0]), (1, [1, 3, 4, 0, 2]), (2, [1, 3, 2, 4, 0]), (2, [1, 4, 2, 3, 0]), (3, [1, 2, 3, 4, 0]), (1, [2, 3, 4, 0, 1]), (2, [2, 3, 1, 4, 0]), (2, [2, 4, 1, 3, 0]), (3, [2, 1, 3, 4, 0]), (2, [3, 4, 1, 2, 0]), (3, [3, 1, 2, 4, 0]), (3, [4, 1, 2, 3, 0]), (4, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_1 : Links 4 pool5 G4_1 := by
  refine ⟨[(1, [0, 1, 2, 3, 4]), (2, [1, 2, 0, 3, 4]), (2, [1, 2, 0, 4, 3]), (5, [1, 2, 0, 3, 4]), (6, [1, 0, 3, 4, 2]), (7, [1, 2, 3, 4, 0]), (7, [1, 2, 4, 3, 0]), (8, [1, 2, 3, 4, 0]), (6, [2, 0, 3, 4, 1]), (7, [2, 1, 3, 4, 0]), (7, [2, 1, 4, 3, 0]), (8, [2, 1, 3, 4, 0]), (9, [3, 4, 1, 2, 0]), (10, [3, 1, 2, 4, 0]), (10, [4, 1, 2, 3, 0]), (11, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_2 : Links 4 pool5 G4_2 := by
  refine ⟨[(2, [0, 1, 2, 3, 4]), (3, [1, 0, 2, 3, 4]), (7, [1, 0, 2, 4, 3]), (8, [1, 2, 0, 3, 4]), (7, [1, 0, 3, 4, 2]), (8, [1, 3, 0, 2, 4]), (12, [1, 0, 4, 2, 3]), (13, [1, 2, 3, 0, 4]), (9, [0, 1, 2, 3, 4]), (10, [1, 2, 3, 0, 4]), (14, [1, 2, 4, 0, 3]), (15, [1, 2, 3, 4, 0]), (14, [1, 3, 4, 0, 2]), (15, [1, 3, 2, 4, 0]), (16, [1, 4, 2, 3, 0]), (17, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_3 : Links 4 pool5 G4_3 := by
  refine ⟨[(3, [0, 1, 2, 3, 4]), (4, [0, 1, 2, 3, 4]), (10, [0, 1, 2, 3, 4]), (11, [1, 2, 0, 3, 4]), (10, [0, 1, 3, 2, 4]), (11, [1, 3, 0, 2, 4]), (16, [1, 0, 2, 3, 4]), (17, [1, 2, 3, 0, 4]), (10, [0, 2, 3, 1, 4]), (11, [2, 3, 0, 1, 4]), (16, [2, 0, 1, 3, 4]), (17, [2, 1, 3, 0, 4]), (16, [3, 0, 1, 2, 4]), (17, [3, 1, 2, 0, 4]), (18, [1, 2, 3, 0, 4]), (19, [1, 2, 3, 0, 4])], ?_⟩
  decide +kernel
theorem link5_4 : Links 4 pool5 G4_4 := by
  refine ⟨[(5, [0, 1, 2, 3, 4]), (8, [1, 0, 2, 3, 4]), (8, [1, 0, 2, 4, 3]), (13, [1, 0, 2, 3, 4]), (8, [1, 0, 3, 4, 2]), (13, [1, 0, 3, 2, 4]), (13, [1, 0, 4, 2, 3]), (20, [1, 0, 2, 3, 4]), (21, [0, 1, 2, 3, 4]), (22, [1, 0, 2, 3, 4]), (22, [1, 0, 2, 4, 3]), (23, [1, 2, 0, 3, 4]), (22, [1, 0, 3, 4, 2]), (23, [1, 3, 0, 2, 4]), (23, [1, 4, 0, 2, 3]), (24, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_5 : Links 4 pool5 G4_5 := by
  refine ⟨[(6, [0, 1, 2, 3, 4]), (9, [2, 3, 0, 1, 4]), (9, [1, 4, 0, 2, 3]), (14, [1, 2, 3, 4, 0]), (9, [1, 4, 0, 3, 2]), (14, [1, 3, 2, 4, 0]), (21, [1, 4, 0, 2, 3]), (22, [1, 4, 2, 3, 0]), (9, [2, 3, 0, 4, 1]), (21, [2, 3, 0, 1, 4]), (14, [2, 4, 1, 3, 0]), (22, [2, 3, 1, 4, 0]), (14, [3, 4, 1, 2, 0]), (22, [3, 2, 1, 4, 0]), (22, [4, 1, 2, 3, 0]), (25, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_6 : Links 4 pool5 G4_6 := by
  refine ⟨[(7, [0, 1, 2, 3, 4]), (10, [2, 0, 1, 3, 4]), (10, [1, 0, 2, 4, 3]), (15, [1, 2, 0, 3, 4]), (14, [0, 1, 4, 2, 3]), (16, [1, 2, 0, 3, 4]), (22, [1, 4, 0, 2, 3]), (23, [1, 2, 4, 0, 3]), (14, [0, 2, 3, 1, 4]), (22, [2, 3, 0, 1, 4]), (16, [2, 1, 0, 4, 3]), (23, [2, 1, 3, 0, 4]), (26, [0, 3, 4, 1, 2]), (27, [2, 3, 1, 4, 0]), (27, [1, 4, 2, 3, 0]), (28, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_7 : Links 4 pool5 G4_7 := by
  refine ⟨[(8, [0, 1, 2, 3, 4]), (11, [0, 1, 2, 3, 4]), (15, [0, 1, 2, 4, 3]), (17, [1, 0, 2, 3, 4]), (15, [0, 1, 3, 4, 2]), (17, [1, 0, 3, 2, 4]), (23, [1, 0, 4, 2, 3]), (24, [1, 0, 2, 3, 4]), (22, [0, 1, 2, 3, 4]), (25, [0, 2, 3, 1, 4]), (27, [0, 1, 2, 4, 3]), (28, [1, 2, 3, 0, 4]), (27, [0, 1, 3, 4, 2]), (28, [1, 3, 2, 0, 4]), (29, [1, 0, 4, 2, 3]), (30, [1, 2, 3, 0, 4])], ?_⟩
  decide +kernel
theorem link5_8 : Links 4 pool5 G4_8 := by
  refine ⟨[(12, [0, 1, 2, 3, 4]), (16, [0, 3, 1, 2, 4]), (16, [0, 4, 1, 2, 3]), (18, [0, 1, 2, 3, 4]), (16, [0, 1, 3, 4, 2]), (27, [1, 3, 0, 2, 4]), (27, [1, 4, 0, 2, 3]), (29, [1, 3, 4, 0, 2]), (16, [0, 2, 3, 4, 1]), (27, [2, 3, 0, 1, 4]), (27, [2, 4, 0, 1, 3]), (29, [2, 3, 4, 0, 1]), (18, [0, 3, 4, 1, 2]), (29, [3, 1, 2, 0, 4]), (29, [4, 1, 2, 0, 3]), (31, [1, 2, 3, 4, 0])], ?_⟩
  decide +kernel
theorem link5_9 : Links 4 pool5 G4_9 := by
  refine ⟨[(13, [0, 1, 2, 3, 4]), (17, [0, 1, 2, 3, 4]), (17, [0, 1, 2, 4, 3]), (19, [0, 1, 2, 3, 4]), (23, [0, 1, 2, 3, 4]), (28, [0, 1, 3, 2, 4]), (28, [0, 1, 4, 2, 3]), (30, [1, 0, 2, 3, 4]), (23, [0, 2, 1, 3, 4]), (28, [0, 2, 3, 1, 4]), (28, [0, 2, 4, 1, 3]), (30, [2, 0, 1, 3, 4]), (29, [0, 1, 2, 3, 4]), (31, [0, 3, 1, 2, 4]), (31, [0, 4, 1, 2, 3]), (32, [1, 2, 0, 3, 4])], ?_⟩
  decide +kernel
theorem link5_10 : Links 4 pool5 G4_10 := by
  refine ⟨[(20, [0, 1, 2, 3, 4]), (24, [0, 1, 2, 3, 4]), (24, [0, 1, 2, 4, 3]), (30, [0, 1, 2, 3, 4]), (24, [0, 1, 3, 4, 2]), (30, [0, 1, 3, 2, 4]), (30, [0, 1, 4, 2, 3]), (32, [0, 1, 2, 3, 4]), (24, [0, 2, 3, 4, 1]), (30, [0, 2, 3, 1, 4]), (30, [0, 2, 4, 1, 3]), (32, [0, 2, 1, 3, 4]), (30, [0, 3, 4, 1, 2]), (32, [0, 3, 1, 2, 4]), (32, [0, 4, 1, 2, 3]), (33, [0, 1, 2, 3, 4])], ?_⟩
  decide +kernel
theorem cover5 : Covers 5 pool5 := by
  apply advance cover4
  exact first (link5_0) (first (link5_1) (first (link5_2) (first (link5_3) (first (link5_4) (first (link5_5) (first (link5_6) (first (link5_7) (first (link5_8) (first (link5_9) (first (link5_10) (finish)))))))))))
#print axioms cover5
end Lollipop.Census

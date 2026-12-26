import Tables7
import Classify
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def targets7 : List Label := [(4,false,933),(4,true,864)]
theorem example7_933 : 2*HT (modelGraph 7 4 false (by decide)) = (933:Rat) := by
  exact achieves _ 2 933 [[0,9,9,12,22,28,30],[9,0,9,12,22,28,30],[9,9,0,12,22,28,30],[6,6,6,0,10,16,18],[32,32,32,26,0,6,8],[62,62,62,56,30,0,2],[96,96,96,90,64,34,0]] (by decide +kernel)
theorem example7_864 : 2*HT (modelGraph 7 4 true (by decide)) = (864:Rat) := by
  exact achieves _ 1 864 [[0,7,7,11,16,19,20],[3,0,4,6,11,14,15],[3,4,0,6,11,14,15],[5,4,4,0,5,8,9],[16,15,15,11,0,3,4],[29,28,28,24,13,0,1],[44,43,43,39,28,15,0]] (by decide +kernel)
theorem cert7_0 : Certified 7 864 targets7 G7_0 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_1 : Certified 7 864 targets7 G7_1 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_2 : Certified 7 864 targets7 G7_2 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_3 : Certified 7 864 targets7 G7_3 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_4 : Certified 7 864 targets7 G7_4 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_5 : Certified 7 864 targets7 G7_5 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_6 : Certified 7 864 targets7 G7_6 := by
  apply below 1 [[0,12,12,12,12,12,11],[12,0,12,12,12,12,11],[12,12,0,12,12,12,11],[12,12,12,0,12,12,11],[12,12,12,12,0,12,11],[12,12,12,12,12,0,11],[1,1,1,1,1,1,0]]
  decide +kernel
theorem cert7_7 : Certified 7 864 targets7 G7_7 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_8 : Certified 7 864 targets7 G7_8 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_9 : Certified 7 864 targets7 G7_9 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_10 : Certified 7 864 targets7 G7_10 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_11 : Certified 7 864 targets7 G7_11 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_12 : Certified 7 864 targets7 G7_12 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_13 : Certified 7 864 targets7 G7_13 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_14 : Certified 7 864 targets7 G7_14 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_15 : Certified 7 864 targets7 G7_15 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_16 : Certified 7 864 targets7 G7_16 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_17 : Certified 7 864 targets7 G7_17 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_18 : Certified 7 864 targets7 G7_18 := by
  apply below 1 [[0,21,21,21,21,11,20],[15,0,12,12,12,14,11],[15,12,0,12,12,14,11],[15,12,12,0,12,14,11],[15,12,12,12,0,14,11],[1,10,10,10,10,0,9],[4,1,1,1,1,3,0]]
  decide +kernel
theorem cert7_19 : Certified 7 864 targets7 G7_19 := by
  apply below 3 [[0,42,42,42,45,45,39],[42,0,42,42,45,45,39],[42,42,0,42,45,45,39],[42,42,42,0,45,45,39],[25,25,25,25,0,14,22],[25,25,25,25,14,0,22],[3,3,3,3,6,6,0]]
  decide +kernel
theorem cert7_20 : Certified 7 864 targets7 G7_20 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_21 : Certified 7 864 targets7 G7_21 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_22 : Certified 7 864 targets7 G7_22 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_23 : Certified 7 864 targets7 G7_23 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_24 : Certified 7 864 targets7 G7_24 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_25 : Certified 7 864 targets7 G7_25 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_26 : Certified 7 864 targets7 G7_26 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_27 : Certified 7 864 targets7 G7_27 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_28 : Certified 7 864 targets7 G7_28 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_29 : Certified 7 864 targets7 G7_29 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_30 : Certified 7 864 targets7 G7_30 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_31 : Certified 7 864 targets7 G7_31 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_32 : Certified 7 864 targets7 G7_32 := by
  apply discard [true,true,false,false,false,true,false]
  decide +kernel
theorem cert7_33 : Certified 7 864 targets7 G7_33 := by
  apply below 1 [[0,12,19,19,19,11,18],[12,0,19,19,19,11,18],[17,17,0,12,12,16,11],[17,17,12,0,12,16,11],[17,17,12,12,0,16,11],[1,1,8,8,8,0,7],[6,6,1,1,1,5,0]]
  decide +kernel
theorem cert7_34 : Certified 7 864 targets7 G7_34 := by
  apply below 1 [[0,28,28,28,11,20,27],[20,0,12,12,19,16,11],[20,12,0,12,19,16,11],[20,12,12,0,19,16,11],[1,17,17,17,0,9,16],[4,8,8,8,3,0,7],[9,1,1,1,8,5,0]]
  decide +kernel
theorem cert7_35 : Certified 7 864 targets7 G7_35 := by
  apply below 3 [[0,60,60,60,51,39,57],[52,0,42,42,47,49,39],[52,42,0,42,47,49,39],[52,42,42,0,47,49,39],[19,23,23,23,0,16,20],[3,21,21,21,12,0,18],[13,3,3,3,8,10,0]]
  decide +kernel
theorem cert7_36 : Certified 7 864 targets7 G7_36 := by
  apply below 2 [[0,28,28,34,32,32,26],[28,0,28,34,32,32,26],[28,28,0,34,32,32,26],[22,22,22,0,12,12,20],[17,17,17,9,0,14,15],[17,17,17,9,14,0,15],[2,2,2,8,6,6,0]]
  decide +kernel
theorem cert7_37 : Certified 7 864 targets7 G7_37 := by
  apply below 4 [[0,64,64,69,69,70,60],[64,0,64,69,69,70,60],[64,64,0,69,69,70,60],[35,35,35,0,32,25,31],[35,35,35,32,0,25,31],[26,26,26,15,15,0,22],[4,4,4,9,9,10,0]]
  decide +kernel
theorem cert7_38 : Certified 7 864 targets7 G7_38 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_39 : Certified 7 864 targets7 G7_39 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_40 : Certified 7 864 targets7 G7_40 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_41 : Certified 7 864 targets7 G7_41 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_42 : Certified 7 864 targets7 G7_42 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_43 : Certified 7 864 targets7 G7_43 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_44 : Certified 7 864 targets7 G7_44 := by
  apply below 1 [[0,12,24,24,18,23,11],[12,0,24,24,18,23,11],[24,24,0,12,18,11,23],[24,24,12,0,18,11,23],[6,6,6,6,0,5,5],[13,13,1,1,7,0,12],[1,1,13,13,7,12,0]]
  decide +kernel
theorem cert7_45 : Certified 7 864 targets7 G7_45 := by
  apply below 3 [[0,42,56,56,49,53,39],[42,0,56,56,49,53,39],[56,56,0,42,49,39,53],[56,56,42,0,49,39,53],[21,21,21,21,0,18,18],[17,17,3,3,10,0,14],[3,3,17,17,10,14,0]]
  decide +kernel
theorem cert7_46 : Certified 7 864 targets7 G7_46 := by
  apply below 2 [[0,44,44,36,36,26,42],[40,0,28,34,34,38,26],[40,28,0,34,34,38,26],[13,15,15,0,14,11,13],[13,15,15,14,0,11,13],[2,18,18,10,10,0,16],[14,2,2,8,8,12,0]]
  decide +kernel
theorem cert7_47 : Certified 7 864 targets7 G7_47 := by
  apply below 4 [[0,82,82,73,73,60,78],[78,0,64,71,71,74,60],[78,64,0,71,71,74,60],[31,33,33,0,32,27,29],[31,33,33,32,0,27,29],[4,22,22,13,13,0,18],[18,4,4,11,11,14,0]]
  decide +kernel
theorem cert7_48 : Certified 7 864 targets7 G7_48 := by
  apply below 3 [[0,48,54,54,54,57,45],[48,0,54,54,54,57,45],[26,26,0,24,24,19,23],[26,26,24,0,24,19,23],[26,26,24,24,0,19,23],[23,23,13,13,13,0,20],[3,3,9,9,9,12,0]]
  decide +kernel
theorem cert7_49 : Certified 7 864 targets7 G7_49 := by
  apply below 5 [[0,90,97,97,97,99,85],[90,0,97,97,97,99,85],[47,47,0,45,45,38,42],[47,47,45,0,45,38,42],[47,47,45,45,0,38,42],[27,27,16,16,16,0,22],[5,5,12,12,12,14,0]]
  decide +kernel
theorem cert7_50 : Certified 7 864 targets7 G7_50 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_51 : Certified 7 864 targets7 G7_51 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_52 : Certified 7 864 targets7 G7_52 := by
  apply below 3 [[0,64,56,56,56,61,45],[64,0,56,56,56,45,61],[24,24,0,24,24,21,21],[24,24,24,0,24,21,21],[24,24,24,24,0,21,21],[19,3,11,11,11,0,16],[3,19,11,11,11,16,0]]
  decide +kernel
theorem cert7_53 : Certified 7 864 targets7 G7_53 := by
  apply below 5 [[0,108,99,99,99,103,85],[108,0,99,99,99,85,103],[45,45,0,45,45,40,40],[45,45,45,0,45,40,40],[45,45,45,45,0,40,40],[23,5,14,14,14,0,18],[5,23,14,14,14,18,0]]
  decide +kernel
theorem cert7_54 : Certified 7 864 targets7 G7_54 := by
  apply below 4 [[0,80,80,80,80,84,68],[37,0,36,36,36,31,33],[37,36,0,36,36,31,33],[37,36,36,0,36,31,33],[37,36,36,36,0,31,33],[24,14,14,14,14,0,20],[4,12,12,12,12,16,0]]
  decide +kernel
theorem cert7_55 : Certified 7 864 targets7 G7_55 := by
  apply below 6 [[0,129,129,129,129,132,114],[61,0,60,60,60,53,55],[61,60,0,60,60,53,55],[61,60,60,0,60,53,55],[61,60,60,60,0,53,55],[28,17,17,17,17,0,22],[6,15,15,15,15,18,0]]
  decide +kernel
theorem cert7_56 : Certified 7 864 targets7 G7_56 := by
  apply below 1 [[0,10,10,10,10,9,9],[10,0,10,10,10,9,9],[10,10,0,10,10,9,9],[10,10,10,0,10,9,9],[10,10,10,10,0,9,9],[3,3,3,3,3,0,4],[3,3,3,3,3,4,0]]
  decide +kernel
theorem cert7_57 : Certified 7 864 targets7 G7_57 := by
  apply below 7 [[0,77,77,77,77,70,70],[77,0,77,77,77,70,70],[77,77,0,77,77,70,70],[77,77,77,0,77,70,70],[77,77,77,77,0,70,70],[18,18,18,18,18,0,22],[18,18,18,18,18,22,0]]
  decide +kernel
theorem cert7_58 : Certified 7 864 targets7 G7_58 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_59 : Certified 7 864 targets7 G7_59 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_60 : Certified 7 864 targets7 G7_60 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_61 : Certified 7 864 targets7 G7_61 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_62 : Certified 7 864 targets7 G7_62 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_63 : Certified 7 864 targets7 G7_63 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_64 : Certified 7 864 targets7 G7_64 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_65 : Certified 7 864 targets7 G7_65 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_66 : Certified 7 864 targets7 G7_66 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_67 : Certified 7 864 targets7 G7_67 := by
  apply discard [true,true,true,false,false,false,true]
  decide +kernel
theorem cert7_68 : Certified 7 864 targets7 G7_68 := by
  apply below 3 [[0,42,42,66,66,60,39],[42,0,42,66,66,60,39],[42,42,0,66,66,60,39],[46,46,46,0,14,22,43],[46,46,46,14,0,22,43],[24,24,24,6,6,0,21],[3,3,3,27,27,21,0]]
  decide +kernel
theorem cert7_69 : Certified 7 864 targets7 G7_69 := by
  apply below 1 [[0,16,16,20,19,19,15],[16,0,16,20,19,19,15],[16,16,0,20,19,19,15],[12,12,12,0,7,7,11],[7,7,7,3,0,4,6],[7,7,7,3,4,0,6],[1,1,1,5,4,4,0]]
  decide +kernel
theorem cert7_70 : Certified 7 864 targets7 G7_70 := by
  apply below 2 [[0,36,36,40,40,40,34],[36,0,36,40,40,40,34],[36,36,0,40,40,40,34],[14,14,14,0,9,9,12],[14,14,14,9,0,9,12],[14,14,14,9,9,0,12],[2,2,2,6,6,6,0]]
  decide +kernel
theorem cert7_71 : Certified 7 864 targets7 G7_71 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_72 : Certified 7 864 targets7 G7_72 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_73 : Certified 7 864 targets7 G7_73 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_74 : Certified 7 864 targets7 G7_74 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_75 : Certified 7 864 targets7 G7_75 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_76 : Certified 7 864 targets7 G7_76 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_77 : Certified 7 864 targets7 G7_77 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_78 : Certified 7 864 targets7 G7_78 := by
  apply discard [true,false,false,true,false,false,false]
  decide +kernel
theorem cert7_79 : Certified 7 864 targets7 G7_79 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_80 : Certified 7 864 targets7 G7_80 := by
  apply below 1 [[0,24,21,21,23,11,20],[24,0,21,21,11,23,20],[15,15,0,12,14,14,11],[15,15,12,0,14,14,11],[13,1,10,10,0,12,9],[1,13,10,10,12,0,9],[4,4,1,1,3,3,0]]
  decide +kernel
theorem cert7_81 : Certified 7 864 targets7 G7_81 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_82 : Certified 7 864 targets7 G7_82 := by
  apply below 3 [[0,75,75,39,78,78,72],[51,0,42,48,45,45,39],[51,42,0,48,45,45,39],[3,36,36,0,39,39,33],[34,25,25,31,0,14,22],[34,25,25,31,14,0,22],[12,3,3,9,6,6,0]]
  decide +kernel
theorem cert7_83 : Certified 7 864 targets7 G7_83 := by
  apply below 3 [[0,48,51,51,51,51,45],[48,0,51,51,51,51,45],[29,29,0,32,32,16,26],[29,29,32,0,16,32,26],[29,29,32,16,0,32,26],[29,29,16,32,32,0,26],[3,3,6,6,6,6,0]]
  decide +kernel
theorem cert7_84 : Certified 7 864 targets7 G7_84 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_85 : Certified 7 864 targets7 G7_85 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_86 : Certified 7 864 targets7 G7_86 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_87 : Certified 7 864 targets7 G7_87 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_88 : Certified 7 864 targets7 G7_88 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_89 : Certified 7 864 targets7 G7_89 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_90 : Certified 7 864 targets7 G7_90 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_91 : Certified 7 864 targets7 G7_91 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_92 : Certified 7 864 targets7 G7_92 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_93 : Certified 7 864 targets7 G7_93 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_94 : Certified 7 864 targets7 G7_94 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_95 : Certified 7 864 targets7 G7_95 := by
  apply discard [true,true,false,false,true,false,false]
  decide +kernel
theorem cert7_96 : Certified 7 864 targets7 G7_96 := by
  apply below 1 [[0,26,26,21,11,25,20],[22,0,12,19,21,11,18],[22,12,0,19,21,11,18],[15,17,17,0,14,16,11],[1,15,15,10,0,14,9],[11,1,1,8,10,0,7],[4,6,6,1,3,5,0]]
  decide +kernel
theorem cert7_97 : Certified 7 864 targets7 G7_97 := by
  apply below 3 [[0,56,58,58,53,39,55],[56,0,58,58,39,53,55],[54,54,0,42,51,51,39],[54,54,42,0,51,51,39],[17,3,19,19,0,14,16],[3,17,19,19,14,0,16],[15,15,3,3,12,12,0]]
  decide +kernel
theorem cert7_98 : Certified 7 864 targets7 G7_98 := by
  apply below 1 [[0,33,33,11,20,27,32],[27,0,12,26,23,18,11],[27,12,0,26,23,18,11],[1,22,22,0,9,16,21],[4,13,13,3,0,7,12],[9,6,6,8,5,0,5],[16,1,1,15,12,7,0]]
  decide +kernel
theorem cert7_99 : Certified 7 864 targets7 G7_99 := by
  apply below 2 [[0,40,40,34,38,26,38],[37,0,28,36,33,35,26],[37,28,0,36,33,35,26],[15,20,20,0,11,13,18],[18,16,16,10,0,16,14],[2,14,14,8,12,0,12],[11,2,2,10,7,9,0]]
  decide +kernel
theorem cert7_100 : Certified 7 864 targets7 G7_100 := by
  apply below 3 [[0,89,89,39,82,72,86],[65,0,42,62,49,53,39],[65,42,0,62,49,53,39],[3,50,50,0,43,33,47],[30,21,21,27,0,18,18],[12,17,17,9,10,0,14],[26,3,3,23,10,14,0]]
  decide +kernel
theorem cert7_101 : Certified 7 864 targets7 G7_101 := by
  apply below 2 [[0,45,45,44,30,41,43],[39,0,32,35,37,36,30],[39,32,0,35,37,36,30],[20,17,17,0,18,13,15],[2,15,15,14,0,11,13],[11,12,12,7,9,0,10],[9,2,2,5,7,6,0]]
  decide +kernel
theorem cert7_102 : Certified 7 864 targets7 G7_102 := by
  apply below 5 [[0,70,95,95,85,85,65],[70,0,95,95,85,85,65],[59,59,0,28,46,32,54],[59,59,28,0,32,46,54],[41,41,38,24,0,42,36],[41,41,24,38,42,0,36],[5,5,30,30,20,20,0]]
  decide +kernel
theorem cert7_103 : Certified 7 864 targets7 G7_103 := by
  apply below 11 [[0,176,211,199,194,201,165],[176,0,211,199,194,201,165],[125,125,0,68,111,86,114],[105,105,60,0,107,98,94],[94,94,97,101,0,71,83],[71,71,42,62,41,0,60],[11,11,46,34,29,36,0]]
  decide +kernel
theorem cert7_104 : Certified 7 864 targets7 G7_104 := by
  apply below 21 [[0,378,406,406,413,413,357],[378,0,406,406,413,413,357],[206,206,0,216,205,151,185],[206,206,216,0,151,205,185],[145,145,137,83,0,108,124],[145,145,83,137,108,0,124],[21,21,49,49,56,56,0]]
  decide +kernel
theorem cert7_105 : Certified 7 864 targets7 G7_105 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_106 : Certified 7 864 targets7 G7_106 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_107 : Certified 7 864 targets7 G7_107 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_108 : Certified 7 864 targets7 G7_108 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_109 : Certified 7 864 targets7 G7_109 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_110 : Certified 7 864 targets7 G7_110 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_111 : Certified 7 864 targets7 G7_111 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_112 : Certified 7 864 targets7 G7_112 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_113 : Certified 7 864 targets7 G7_113 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_114 : Certified 7 864 targets7 G7_114 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_115 : Certified 7 864 targets7 G7_115 := by
  apply discard [true,true,false,true,false,false,false]
  decide +kernel
theorem cert7_116 : Certified 7 864 targets7 G7_116 := by
  apply below 3 [[0,42,69,72,72,39,66],[42,0,69,72,72,39,66],[57,57,0,45,45,54,39],[40,40,25,0,14,37,22],[40,40,25,14,0,37,22],[3,3,30,33,33,0,27],[18,18,3,6,6,15,0]]
  decide +kernel
theorem cert7_117 : Certified 7 864 targets7 G7_117 := by
  apply below 3 [[0,42,79,74,39,76,66],[42,0,79,74,39,76,66],[75,75,0,51,72,39,57],[38,38,19,0,35,16,20],[3,3,40,35,0,37,27],[36,36,3,12,33,0,18],[18,18,13,8,15,10,0]]
  decide +kernel
theorem cert7_118 : Certified 7 864 targets7 G7_118 := by
  apply below 4 [[0,64,85,84,79,60,81],[64,0,85,84,79,60,81],[83,83,0,71,74,79,60],[44,44,33,0,27,40,29],[25,25,22,13,0,21,18],[4,4,25,24,19,0,21],[23,23,4,11,14,19,0]]
  decide +kernel
theorem cert7_119 : Certified 7 864 targets7 G7_119 := by
  apply below 1 [[0,25,25,15,21,21,24],[23,0,16,22,20,20,15],[23,16,0,22,20,20,15],[1,10,10,0,6,6,9],[5,6,6,4,0,4,5],[5,6,6,4,4,0,5],[8,1,1,7,5,5,0]]
  decide +kernel
theorem cert7_120 : Certified 7 864 targets7 G7_120 := by
  apply below 2 [[0,46,46,42,42,34,44],[44,0,36,41,41,42,34],[44,36,0,41,41,42,34],[12,13,13,0,9,10,11],[12,13,13,9,0,10,11],[2,12,12,8,8,0,10],[10,2,2,7,7,8,0]]
  decide +kernel
theorem cert7_121 : Certified 7 864 targets7 G7_121 := by
  apply below 3 [[0,42,93,93,66,39,87],[42,0,93,93,66,39,87],[61,61,0,14,43,58,22],[61,61,14,0,43,58,22],[18,18,27,27,0,15,21],[3,3,54,54,27,0,48],[39,39,6,6,21,36,0]]
  decide +kernel
theorem cert7_122 : Certified 7 864 targets7 G7_122 := by
  apply below 3 [[0,48,69,69,57,45,63],[48,0,69,69,57,45,63],[43,43,0,16,36,40,26],[43,43,16,0,36,40,26],[23,23,28,28,0,20,22],[3,3,24,24,12,0,18],[17,17,6,6,10,14,0]]
  decide +kernel
theorem cert7_123 : Certified 7 864 targets7 G7_123 := by
  apply below 11 [[0,176,244,213,239,227,165],[176,0,244,213,239,227,165],[140,140,0,113,75,79,129],[91,91,95,0,74,94,80],[97,97,37,54,0,52,86],[77,77,33,66,44,0,66],[11,11,79,48,74,62,0]]
  decide +kernel
theorem cert7_124 : Certified 7 864 targets7 G7_124 := by
  apply below 7 [[0,126,154,140,147,147,119],[126,0,154,140,147,147,119],[86,86,0,76,53,59,79],[64,64,68,0,67,55,57],[51,51,25,47,0,36,44],[39,39,19,23,24,0,32],[7,7,35,21,28,28,0]]
  decide +kernel
theorem cert7_125 : Certified 7 864 targets7 G7_125 := by
  apply below 12 [[0,216,244,260,250,250,204],[216,0,244,260,250,250,204],[116,116,0,88,114,114,104],[100,100,56,0,62,62,88],[83,83,75,55,0,54,71],[83,83,75,55,54,0,71],[12,12,40,56,46,46,0]]
  decide +kernel
theorem cert7_126 : Certified 7 864 targets7 G7_126 := by
  apply below 10 [[0,200,216,221,221,222,190],[200,0,216,221,221,222,190],[104,104,0,105,105,86,94],[74,74,70,0,50,56,64],[74,74,70,50,0,56,64],[58,58,34,39,39,0,48],[10,10,26,31,31,32,0]]
  decide +kernel
theorem cert7_127 : Certified 7 864 targets7 G7_127 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_128 : Certified 7 864 targets7 G7_128 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_129 : Certified 7 864 targets7 G7_129 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_130 : Certified 7 864 targets7 G7_130 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_131 : Certified 7 864 targets7 G7_131 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_132 : Certified 7 864 targets7 G7_132 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_133 : Certified 7 864 targets7 G7_133 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_134 : Certified 7 864 targets7 G7_134 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_135 : Certified 7 864 targets7 G7_135 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_136 : Certified 7 864 targets7 G7_136 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_137 : Certified 7 864 targets7 G7_137 := by
  apply below 1 [[0,31,28,11,30,20,27],[29,0,21,28,11,25,20],[20,15,0,19,14,16,11],[1,20,17,0,19,9,16],[18,1,10,17,0,14,9],[4,11,8,3,10,0,7],[9,4,1,8,3,5,0]]
  decide +kernel
theorem cert7_138 : Certified 7 864 targets7 G7_138 := by
  apply below 3 [[0,85,75,39,80,82,72],[69,0,60,66,51,39,57],[51,52,0,48,47,49,39],[3,46,36,0,41,43,33],[32,19,23,29,0,16,20],[30,3,21,27,12,0,18],[12,13,3,9,8,10,0]]
  decide +kernel
theorem cert7_139 : Certified 7 864 targets7 G7_139 := by
  apply below 2 [[0,50,26,56,54,54,48],[34,0,32,34,32,32,26],[2,24,0,30,28,28,22],[28,22,26,0,12,12,20],[23,17,21,9,0,14,15],[23,17,21,9,14,0,15],[8,2,6,8,6,6,0]]
  decide +kernel
theorem cert7_140 : Certified 7 864 targets7 G7_140 := by
  apply below 4 [[0,116,60,121,121,122,112],[76,0,72,69,69,70,60],[4,56,0,61,61,62,52],[47,35,43,0,32,25,31],[47,35,43,32,0,25,31],[38,26,34,15,15,0,22],[16,4,12,9,9,10,0]]
  decide +kernel
theorem cert7_141 : Certified 7 864 targets7 G7_141 := by
  apply below 3 [[0,102,39,72,105,105,99],[66,0,63,54,45,45,39],[3,63,0,33,66,66,60],[12,30,9,0,33,33,27],[49,25,46,37,0,14,22],[49,25,46,37,14,0,22],[27,3,24,15,6,6,0]]
  decide +kernel
theorem cert7_142 : Certified 7 864 targets7 G7_142 := by
  apply below 3 [[0,70,73,73,59,45,67],[58,0,51,51,53,55,45],[39,29,0,16,34,36,26],[39,29,16,0,34,36,26],[21,27,30,30,0,18,24],[3,25,28,28,14,0,22],[13,3,6,6,8,10,0]]
  decide +kernel
theorem cert7_143 : Certified 7 864 targets7 G7_143 := by
  apply below 3 [[0,57,54,54,51,51,45],[39,0,21,21,42,42,36],[30,15,0,24,33,33,27],[30,15,24,0,33,33,27],[29,38,35,35,0,16,26],[29,38,35,35,16,0,26],[3,12,9,9,6,6,0]]
  decide +kernel
theorem cert7_144 : Certified 7 864 targets7 G7_144 := by
  apply below 4 [[0,76,76,77,77,78,68],[44,0,24,49,49,50,40],[44,24,0,49,49,50,40],[40,44,44,0,36,28,36],[40,44,44,36,0,28,36],[30,34,34,17,17,0,26],[4,8,8,9,9,10,0]]
  decide +kernel
theorem cert7_145 : Certified 7 864 targets7 G7_145 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_146 : Certified 7 864 targets7 G7_146 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_147 : Certified 7 864 targets7 G7_147 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_148 : Certified 7 864 targets7 G7_148 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_149 : Certified 7 864 targets7 G7_149 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_150 : Certified 7 864 targets7 G7_150 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_151 : Certified 7 864 targets7 G7_151 := by
  apply below 2 [[0,42,39,35,40,26,37],[42,0,39,35,26,40,37],[38,38,0,38,36,36,26],[14,14,18,0,12,12,16],[16,2,13,9,0,14,11],[2,16,13,9,14,0,11],[12,12,2,12,10,10,0]]
  decide +kernel
theorem cert7_152 : Certified 7 864 targets7 G7_152 := by
  apply below 1 [[0,22,22,22,15,21,21],[20,0,20,18,19,19,15],[20,20,0,18,19,15,19],[10,8,8,0,9,7,7],[1,7,7,7,0,6,6],[5,5,1,3,4,0,4],[5,1,5,3,4,4,0]]
  decide +kernel
theorem cert7_153 : Certified 7 864 targets7 G7_153 := by
  apply below 2 [[0,62,26,56,56,60,48],[50,0,48,36,36,26,42],[2,36,0,30,30,34,22],[21,13,19,0,14,11,13],[21,13,19,14,0,11,13],[24,2,22,10,10,0,16],[8,14,6,8,8,12,0]]
  decide +kernel
theorem cert7_154 : Certified 7 864 targets7 G7_154 := by
  apply below 4 [[0,130,60,123,123,126,112],[94,0,90,73,73,60,78],[4,70,0,63,63,66,52],[45,31,41,0,32,27,29],[45,31,41,32,0,27,29],[34,4,30,13,13,0,18],[16,18,12,11,11,14,0]]
  decide +kernel
theorem cert7_155 : Certified 7 864 targets7 G7_155 := by
  apply below 3 [[0,67,66,66,45,62,64],[61,0,55,55,58,59,45],[30,25,0,24,27,20,22],[30,25,24,0,27,20,22],[3,22,21,21,0,17,19],[18,21,12,12,15,0,18],[16,3,10,10,13,14,0]]
  decide +kernel
theorem cert7_156 : Certified 7 864 targets7 G7_156 := by
  apply below 5 [[0,126,125,125,85,119,121],[108,0,98,98,103,101,85],[55,46,0,45,50,39,41],[55,46,45,0,50,39,41],[5,41,40,40,0,34,36],[25,25,15,15,20,0,20],[23,5,13,13,18,16,0]]
  decide +kernel
theorem cert7_157 : Certified 7 864 targets7 G7_157 := by
  apply below 5 [[0,112,89,103,91,107,65],[112,0,103,89,91,65,107],[37,51,0,28,44,46,32],[51,37,28,0,44,32,46],[35,35,40,40,0,30,30],[47,5,38,24,26,0,42],[5,47,24,38,26,42,0]]
  decide +kernel
theorem cert7_158 : Certified 7 864 targets7 G7_158 := by
  apply below 11 [[0,224,203,219,200,213,165],[224,0,219,203,200,165,213],[101,117,0,64,109,106,90],[117,101,64,0,109,90,106],[88,88,99,99,0,77,77],[59,11,54,38,35,0,48],[11,59,38,54,35,48,0]]
  decide +kernel
theorem cert7_159 : Certified 7 864 targets7 G7_159 := by
  apply below 11 [[0,270,223,260,165,239,259],[242,0,209,198,231,209,165],[81,95,0,101,70,96,84],[124,90,107,0,113,75,79],[11,105,58,95,0,74,94],[65,63,64,37,54,0,52],[77,11,44,33,66,44,0]]
  decide +kernel
theorem cert7_160 : Certified 7 864 targets7 G7_160 := by
  apply below 21 [[0,482,478,430,453,357,461],[454,0,410,416,421,433,357],[242,202,0,222,155,221,181],[182,196,210,0,203,161,175],[141,137,79,139,0,120,116],[21,125,121,73,96,0,104],[97,21,53,59,64,76,0]]
  decide +kernel
theorem cert7_161 : Certified 7 864 targets7 G7_161 := by
  apply below 8 [[0,164,150,149,149,162,120],[92,0,50,81,81,62,84],[74,46,0,79,79,76,66],[67,71,73,0,64,53,59],[67,71,73,64,0,53,59],[62,34,52,35,35,0,54],[8,44,30,29,29,42,0]]
  decide +kernel
theorem cert7_162 : Certified 7 864 targets7 G7_162 := by
  apply below 14 [[0,298,282,276,276,286,238],[170,0,92,158,158,132,156],[150,88,0,156,156,148,136],[129,139,141,0,126,109,115],[129,139,141,126,0,109,115],[74,48,68,44,44,0,60],[14,60,44,38,38,48,0]]
  decide +kernel
theorem cert7_163 : Certified 7 864 targets7 G7_163 := by
  apply below 16 [[0,321,321,314,338,324,272],[156,0,144,164,116,156,140],[156,144,0,164,116,156,140],[154,169,169,0,168,118,138],[130,73,73,120,0,94,114],[108,105,105,62,86,0,92],[16,49,49,42,66,52,0]]
  decide +kernel
theorem cert7_164 : Certified 7 864 targets7 G7_164 := by
  apply below 13 [[0,278,279,279,283,285,247],[142,0,151,151,105,147,129],[136,144,0,130,139,111,123],[136,144,130,0,139,111,123],[97,55,96,96,0,82,84],[75,73,44,44,58,0,62],[13,31,32,32,36,38,0]]
  decide +kernel
theorem cert7_165 : Certified 7 864 targets7 G7_165 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_166 : Certified 7 864 targets7 G7_166 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_167 : Certified 7 864 targets7 G7_167 := by
  apply below 4 [[0,96,84,86,86,92,68],[96,0,84,86,86,68,92],[36,36,0,38,38,32,32],[25,25,25,0,18,21,21],[25,25,25,18,0,21,21],[28,4,16,18,18,0,24],[4,28,16,18,18,24,0]]
  decide +kernel
theorem cert7_168 : Certified 7 864 targets7 G7_168 := by
  apply below 2 [[0,48,44,45,45,46,38],[48,0,44,45,45,38,46],[20,20,0,21,21,18,18],[14,14,14,0,10,12,12],[14,14,14,10,0,12,12],[10,2,6,7,7,0,8],[2,10,6,7,7,8,0]]
  decide +kernel
theorem cert7_169 : Certified 7 864 targets7 G7_169 := by
  apply below 3 [[0,81,81,63,63,45,75],[47,0,16,38,38,44,26],[47,16,0,38,38,44,26],[21,30,30,0,24,18,24],[21,30,30,24,0,18,24],[3,36,36,18,18,0,30],[21,6,6,12,12,18,0]]
  decide +kernel
theorem cert7_170 : Certified 7 864 targets7 G7_170 := by
  apply below 4 [[0,98,98,83,83,68,90],[58,0,24,51,51,54,40],[58,24,0,51,51,54,40],[34,42,42,0,36,30,34],[34,42,42,36,0,30,34],[4,30,30,15,15,0,22],[18,8,8,11,11,14,0]]
  decide +kernel
theorem cert7_171 : Certified 7 864 targets7 G7_171 := by
  apply below 16 [[0,376,335,335,354,272,366],[200,0,175,175,122,184,134],[142,158,0,144,154,126,130],[142,158,144,0,154,126,130],[114,58,107,107,0,98,84],[16,104,63,63,82,0,94],[102,46,59,59,60,86,0]]
  decide +kernel
theorem cert7_172 : Certified 7 864 targets7 G7_172 := by
  apply below 13 [[0,312,286,286,299,247,299],[168,0,154,154,107,155,127],[129,141,0,130,138,116,118],[129,141,130,0,138,116,118],[101,53,97,97,0,88,80],[13,65,39,39,52,0,52],[61,33,37,37,40,48,0]]
  decide +kernel
theorem cert7_173 : Certified 7 864 targets7 G7_173 := by
  apply below 4 [[0,89,89,91,91,94,76],[41,0,40,42,42,35,37],[41,40,0,42,42,35,37],[29,28,28,0,20,23,25],[29,28,28,20,0,23,25],[26,15,15,17,17,0,22],[4,13,13,15,15,18,0]]
  decide +kernel
theorem cert7_174 : Certified 7 864 targets7 G7_174 := by
  apply below 12 [[0,284,284,290,290,292,252],[134,0,132,138,138,118,122],[134,132,0,138,138,118,122],[95,93,93,0,66,79,83],[95,93,93,66,0,79,83],[60,36,36,42,42,0,48],[12,32,32,38,38,40,0]]
  decide +kernel
theorem cert7_175 : Certified 7 864 targets7 G7_175 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_176 : Certified 7 864 targets7 G7_176 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_177 : Certified 7 864 targets7 G7_177 := by
  apply below 3 [[0,45,93,93,93,96,84],[3,0,48,48,48,51,39],[35,32,0,24,24,19,23],[35,32,24,0,24,19,23],[35,32,24,24,0,19,23],[32,29,13,13,13,0,20],[12,9,9,9,9,12,0]]
  decide +kernel
theorem cert7_178 : Certified 7 864 targets7 G7_178 := by
  apply below 5 [[0,85,172,172,172,174,160],[5,0,87,87,87,89,75],[62,57,0,45,45,38,42],[62,57,45,0,45,38,42],[62,57,45,45,0,38,42],[42,37,16,16,16,0,22],[20,15,12,12,12,14,0]]
  decide +kernel
theorem cert7_179 : Certified 7 864 targets7 G7_179 := by
  apply below 1 [[0,6,13,13,13,14,10],[6,0,13,13,13,14,10],[11,11,0,9,9,7,9],[11,11,9,0,9,7,9],[11,11,9,9,0,7,9],[10,10,5,5,5,0,8],[2,2,3,3,3,4,0]]
  decide +kernel
theorem cert7_180 : Certified 7 864 targets7 G7_180 := by
  apply below 15 [[0,100,206,206,206,212,170],[100,0,206,206,206,212,170],[174,174,0,150,150,126,144],[174,174,150,0,150,126,144],[174,174,150,150,0,126,144],[108,108,54,54,54,0,78],[30,30,36,36,36,42,0]]
  decide +kernel
theorem cert7_181 : Certified 7 864 targets7 G7_181 := by
  apply below 4 [[0,100,100,100,68,96,96],[44,0,36,36,40,32,32],[44,36,0,36,40,32,32],[44,36,36,0,40,32,32],[4,32,32,32,0,28,28],[21,13,13,13,17,0,18],[21,13,13,13,17,18,0]]
  decide +kernel
theorem cert7_182 : Certified 7 864 targets7 G7_182 := by
  apply below 3 [[0,84,84,84,57,81,81],[36,0,30,30,33,27,27],[36,30,0,30,33,27,27],[36,30,30,0,33,27,27],[3,27,27,27,0,24,24],[14,8,8,8,11,0,10],[14,8,8,8,11,10,0]]
  decide +kernel
theorem cert7_183 : Certified 7 864 targets7 G7_183 := by
  apply below 11 [[0,72,124,124,124,122,104],[72,0,124,124,124,104,122],[110,110,0,99,99,88,88],[110,110,99,0,99,88,88],[110,110,99,99,0,88,88],[58,40,38,38,38,0,54],[40,58,38,38,38,54,0]]
  decide +kernel
theorem cert7_184 : Certified 7 864 targets7 G7_184 := by
  apply below 17 [[0,120,213,213,213,206,186],[120,0,213,213,213,186,206],[187,187,0,170,170,153,153],[187,187,170,0,170,153,153],[187,187,170,170,0,153,153],[74,54,47,47,47,0,60],[54,74,47,47,47,60,0]]
  decide +kernel
theorem cert7_185 : Certified 7 864 targets7 G7_185 := by
  apply below 21 [[0,249,249,249,173,251,205],[231,0,210,210,224,182,196],[231,210,0,210,224,182,196],[231,210,210,0,224,182,196],[87,156,156,156,0,138,132],[129,78,78,78,102,0,114],[55,64,64,64,68,86,0]]
  decide +kernel
theorem cert7_186 : Certified 7 864 targets7 G7_186 := by
  apply below 31 [[0,400,400,400,277,395,343],[370,0,341,341,361,303,317],[370,341,0,341,361,303,317],[370,341,341,0,361,303,317],[141,255,255,255,0,228,220],[155,93,93,93,124,0,124],[75,79,79,79,88,96,0]]
  decide +kernel
theorem cert7_187 : Certified 7 864 targets7 G7_187 := by
  apply below 20 [[0,220,220,230,230,200,200],[220,0,220,230,230,200,200],[220,220,0,230,230,200,200],[155,155,155,0,110,135,135],[155,155,155,110,0,135,135],[64,64,64,74,74,0,88],[64,64,64,74,74,88,0]]
  decide +kernel
theorem cert7_188 : Certified 7 864 targets7 G7_188 := by
  apply below 14 [[0,168,168,175,175,154,154],[168,0,168,175,175,154,154],[168,168,0,175,175,154,154],[119,119,119,0,84,105,105],[119,119,119,84,0,105,105],[38,38,38,45,45,0,48],[38,38,38,45,45,48,0]]
  decide +kernel
theorem cert7_189 : Certified 7 864 targets7 G7_189 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_190 : Certified 7 864 targets7 G7_190 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_191 : Certified 7 864 targets7 G7_191 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_192 : Certified 7 864 targets7 G7_192 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_193 : Certified 7 864 targets7 G7_193 := by
  apply discard [true,true,true,false,false,false,false]
  decide +kernel
theorem cert7_194 : Certified 7 864 targets7 G7_194 := by
  apply below 2 [[0,28,52,50,50,26,44],[28,0,52,50,50,26,44],[32,32,0,12,12,30,20],[27,27,9,0,14,25,15],[27,27,9,14,0,25,15],[2,2,26,24,24,0,18],[12,12,8,6,6,10,0]]
  decide +kernel
theorem cert7_195 : Certified 7 864 targets7 G7_195 := by
  apply below 3 [[0,48,63,63,60,60,45],[48,0,63,63,60,60,45],[33,33,0,24,21,21,30],[33,33,24,0,21,21,30],[20,20,11,11,0,16,17],[20,20,11,11,16,0,17],[3,3,18,18,15,15,0]]
  decide +kernel
theorem cert7_196 : Certified 7 864 targets7 G7_196 := by
  apply below 11 [[0,176,242,242,220,220,165],[176,0,242,242,220,220,165],[142,142,0,64,106,90,131],[142,142,64,0,90,106,131],[68,68,54,38,0,48,57],[68,68,38,54,48,0,57],[11,11,77,77,55,55,0]]
  decide +kernel
theorem cert7_197 : Certified 7 864 targets7 G7_197 := by
  apply below 4 [[0,72,87,83,83,82,68],[72,0,87,83,83,82,68],[48,48,0,32,32,40,44],[28,28,16,0,24,20,24],[28,28,16,24,0,20,24],[26,26,23,19,19,0,22],[4,4,19,15,15,14,0]]
  decide +kernel
theorem cert7_198 : Certified 7 864 targets7 G7_198 := by
  apply below 3 [[0,60,66,66,66,66,57],[60,0,66,66,66,66,57],[22,22,0,20,16,16,19],[22,22,20,0,16,16,19],[22,22,16,16,0,20,19],[22,22,16,16,20,0,19],[3,3,9,9,9,9,0]]
  decide +kernel
theorem cert7_199 : Certified 7 864 targets7 G7_199 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_200 : Certified 7 864 targets7 G7_200 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_201 : Certified 7 864 targets7 G7_201 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_202 : Certified 7 864 targets7 G7_202 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_203 : Certified 7 864 targets7 G7_203 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_204 : Certified 7 864 targets7 G7_204 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_205 : Certified 7 864 targets7 G7_205 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_206 : Certified 7 864 targets7 G7_206 := by
  apply discard [true,true,true,false,false,false,false]
  decide +kernel
theorem cert7_207 : Certified 7 864 targets7 G7_207 := by
  apply below 4 [[0,64,113,113,60,114,104],[64,0,113,113,60,114,104],[55,55,0,32,51,25,31],[55,55,32,0,51,25,31],[4,4,53,53,0,54,44],[46,46,15,15,42,0,22],[24,24,9,9,20,10,0]]
  decide +kernel
theorem cert7_208 : Certified 7 864 targets7 G7_208 := by
  apply below 5 [[0,90,120,120,85,115,115],[90,0,120,120,85,115,115],[60,60,0,45,55,40,40],[60,60,45,0,55,40,40],[5,5,35,35,0,30,30],[29,29,14,14,24,0,18],[29,29,14,14,24,18,0]]
  decide +kernel
theorem cert7_209 : Certified 7 864 targets7 G7_209 := by
  apply below 1 [[0,16,31,15,30,30,26],[16,0,31,15,30,30,26],[17,17,0,16,7,7,11],[1,1,16,0,15,15,11],[12,12,3,11,0,4,6],[12,12,3,11,4,0,6],[6,6,5,5,4,4,0]]
  decide +kernel
theorem cert7_210 : Certified 7 864 targets7 G7_210 := by
  apply below 21 [[0,378,525,518,476,357,490],[378,0,525,518,476,357,490],[285,285,0,155,221,264,181],[202,202,79,0,120,181,116],[136,136,121,96,0,115,104],[21,21,168,161,119,0,133],[122,122,53,64,76,101,0]]
  decide +kernel
theorem cert7_211 : Certified 7 864 targets7 G7_211 := by
  apply below 2 [[0,40,49,46,47,47,38],[40,0,49,46,47,47,38],[26,26,0,22,18,18,24],[14,14,13,0,11,11,12],[12,12,6,8,0,8,10],[12,12,6,8,8,0,10],[2,2,11,8,9,9,0]]
  decide +kernel
theorem cert7_212 : Certified 7 864 targets7 G7_212 := by
  apply below 4 [[0,72,98,98,92,92,68],[72,0,98,98,92,92,68],[37,37,0,18,21,21,33],[37,37,18,0,21,21,33],[28,28,18,18,0,24,24],[28,28,18,18,24,0,24],[4,4,30,30,24,24,0]]
  decide +kernel
theorem cert7_213 : Certified 7 864 targets7 G7_213 := by
  apply below 15 [[0,300,365,349,349,352,285],[300,0,365,349,349,352,285],[135,135,0,84,84,87,120],[111,111,76,0,100,83,96],[111,111,76,100,0,83,96],[88,88,53,57,57,0,73],[15,15,80,64,64,67,0]]
  decide +kernel
theorem cert7_214 : Certified 7 864 targets7 G7_214 := by
  apply below 15 [[0,330,366,366,369,369,315],[330,0,366,366,369,369,315],[118,118,0,110,91,91,103],[118,118,110,0,91,91,103],[93,93,63,63,0,66,78],[93,93,63,63,66,0,78],[15,15,51,51,54,54,0]]
  decide +kernel
theorem cert7_215 : Certified 7 864 targets7 G7_215 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_216 : Certified 7 864 targets7 G7_216 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_217 : Certified 7 864 targets7 G7_217 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_218 : Certified 7 864 targets7 G7_218 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_219 : Certified 7 864 targets7 G7_219 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_220 : Certified 7 864 targets7 G7_220 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_221 : Certified 7 864 targets7 G7_221 := by
  apply below 1 [[0,24,24,23,23,11,20],[24,0,24,23,11,23,20],[24,24,0,11,23,23,20],[13,13,1,0,12,12,9],[13,1,13,12,0,12,9],[1,13,13,12,12,0,9],[4,4,4,3,3,3,0]]
  decide +kernel
theorem cert7_222 : Certified 7 864 targets7 G7_222 := by
  apply below 3 [[0,87,87,39,84,84,72],[67,0,56,64,53,39,55],[67,56,0,64,39,53,55],[3,48,48,0,45,45,33],[28,17,3,25,0,14,16],[28,3,17,25,14,0,16],[12,15,15,9,12,12,0]]
  decide +kernel
theorem cert7_223 : Certified 7 864 targets7 G7_223 := by
  apply below 4 [[0,96,89,92,60,83,85],[96,0,89,60,92,83,85],[79,79,0,75,75,74,60],[36,4,29,0,32,23,25],[4,36,29,32,0,23,25],[21,21,22,17,17,0,18],[19,19,4,15,15,14,0]]
  decide +kernel
theorem cert7_224 : Certified 7 864 targets7 G7_224 := by
  apply below 1 [[0,36,35,11,20,32,27],[36,0,11,35,32,20,27],[25,1,0,24,21,9,16],[1,25,24,0,9,21,16],[4,16,15,3,0,12,7],[16,4,3,15,12,0,7],[9,9,8,8,5,5,0]]
  decide +kernel
theorem cert7_225 : Certified 7 864 targets7 G7_225 := by
  apply below 2 [[0,59,26,58,55,57,48],[46,0,44,34,38,26,38],[2,33,0,32,29,31,22],[26,15,24,0,11,13,18],[22,18,20,10,0,16,14],[20,2,18,8,12,0,12],[8,11,6,10,7,9,0]]
  decide +kernel
theorem cert7_226 : Certified 7 864 targets7 G7_226 := by
  apply below 5 [[0,98,99,87,101,93,65],[98,0,99,101,87,65,93],[55,55,0,30,30,50,50],[39,53,26,0,42,48,34],[53,39,26,42,0,34,48],[33,5,34,36,22,0,28],[5,33,34,22,36,28,0]]
  decide +kernel
theorem cert7_227 : Certified 7 864 targets7 G7_227 := by
  apply below 11 [[0,245,252,254,165,228,234],[219,0,215,201,208,207,165],[132,121,0,66,121,88,110],[130,103,62,0,119,102,92],[11,80,87,89,0,63,69],[60,65,40,58,49,0,54],[54,11,50,36,43,42,0]]
  decide +kernel
theorem cert7_228 : Certified 7 864 targets7 G7_228 := by
  apply below 3 [[0,112,39,72,107,109,99],[84,0,81,72,51,39,57],[3,73,0,33,68,70,60],[12,40,9,0,35,37,27],[47,19,44,35,0,16,20],[45,3,42,33,12,0,18],[27,13,24,15,8,10,0]]
  decide +kernel
theorem cert7_229 : Certified 7 864 targets7 G7_229 := by
  apply below 4 [[0,137,60,136,112,131,133],[95,0,91,71,79,74,60],[4,77,0,76,52,71,73],[56,33,52,0,40,27,29],[16,25,12,24,0,19,21],[37,22,33,13,21,0,18],[35,4,31,11,19,14,0]]
  decide +kernel
theorem cert7_230 : Certified 7 864 targets7 G7_230 := by
  apply below 11 [[0,254,219,258,165,251,243],[226,0,221,196,215,205,165],[85,115,0,103,74,80,104],[126,92,105,0,115,73,81],[11,89,54,93,0,86,78],[85,67,48,39,74,0,56],[61,11,56,31,50,40,0]]
  decide +kernel
theorem cert7_231 : Certified 7 864 targets7 G7_231 := by
  apply below 7 [[0,179,183,119,180,164,172],[151,0,136,144,139,141,119],[87,68,0,80,51,71,61],[7,60,64,0,61,45,53],[60,47,27,53,0,38,40],[40,45,43,33,34,0,38],[32,7,17,25,20,22,0]]
  decide +kernel
theorem cert7_232 : Certified 7 864 targets7 G7_232 := by
  apply below 3 [[0,66,63,63,54,54,39],[39,0,18,18,30,30,36],[35,17,0,28,33,19,32],[35,17,28,0,19,33,32],[23,26,30,16,0,28,20],[23,26,16,30,28,0,20],[3,27,24,24,15,15,0]]
  decide +kernel
theorem cert7_233 : Certified 7 864 targets7 G7_233 := by
  apply below 15 [[0,297,297,276,276,288,225],[167,0,160,171,91,119,152],[167,160,0,91,171,119,152],[140,165,85,0,160,140,125],[140,85,165,160,0,140,125],[96,57,57,84,84,0,81],[15,72,72,51,51,63,0]]
  decide +kernel
theorem cert7_234 : Certified 7 864 targets7 G7_234 := by
  apply below 7 [[0,147,147,133,126,133,105],[93,0,48,50,91,82,86],[85,40,0,66,75,58,78],[67,38,62,0,73,72,60],[58,77,69,71,0,47,51],[43,46,30,48,25,0,36],[7,42,42,28,21,28,0]]
  decide +kernel
theorem cert7_235 : Certified 7 864 targets7 G7_235 := by
  apply below 29 [[0,617,584,565,592,579,493],[373,0,201,380,263,358,344],[316,177,0,341,296,337,287],[281,340,325,0,297,212,252],[200,115,172,189,0,149,171],[195,218,221,112,157,0,166],[29,124,91,72,99,86,0]]
  decide +kernel
theorem cert7_236 : Certified 7 864 targets7 G7_236 := by
  apply below 15 [[0,320,295,295,305,305,255],[175,0,155,155,120,120,160],[146,151,0,162,163,109,131],[146,151,162,0,109,163,131],[109,69,116,62,0,108,94],[109,69,62,116,108,0,94],[15,65,40,40,50,50,0]]
  decide +kernel
theorem cert7_237 : Certified 7 864 targets7 G7_237 := by
  apply below 11 [[0,235,235,239,239,240,209],[121,0,132,132,88,121,110],[121,132,0,88,132,121,110],[85,92,48,0,88,65,74],[85,48,92,88,0,65,74],[80,75,75,59,59,0,69],[11,26,26,30,30,31,0]]
  decide +kernel
theorem cert7_238 : Certified 7 864 targets7 G7_238 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_239 : Certified 7 864 targets7 G7_239 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_240 : Certified 7 864 targets7 G7_240 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_241 : Certified 7 864 targets7 G7_241 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_242 : Certified 7 864 targets7 G7_242 := by
  apply below 2 [[0,45,45,42,43,43,34],[45,0,45,42,43,34,43],[45,45,0,42,34,43,43],[12,12,12,0,10,10,10],[11,11,2,8,0,9,9],[11,2,11,8,9,0,9],[2,11,11,8,9,9,0]]
  decide +kernel
theorem cert7_243 : Certified 7 864 targets7 G7_243 := by
  apply below 3 [[0,80,59,75,77,45,67],[80,0,75,59,45,77,67],[21,37,0,32,34,18,24],[37,21,32,0,18,34,24],[35,3,30,14,0,32,22],[3,35,14,30,32,0,22],[13,13,8,8,10,10,0]]
  decide +kernel
theorem cert7_244 : Certified 7 864 targets7 G7_244 := by
  apply below 7 [[0,162,142,160,155,119,151],[162,0,160,142,119,155,151],[62,80,0,72,73,55,57],[80,62,72,0,55,73,57],[43,7,41,23,0,36,32],[7,43,23,41,36,0,32],[35,35,21,21,28,28,0]]
  decide +kernel
theorem cert7_245 : Certified 7 864 targets7 G7_245 := by
  apply below 11 [[0,281,221,165,270,255,241],[279,0,260,268,165,230,232],[83,124,0,72,113,82,100],[11,116,56,0,105,90,76],[114,11,95,103,0,65,67],[81,58,46,70,47,0,50],[63,56,60,52,45,46,0]]
  decide +kernel
theorem cert7_246 : Certified 7 864 targets7 G7_246 := by
  apply below 12 [[0,275,248,268,257,204,263],[274,0,270,254,252,262,204],[112,135,0,92,117,100,123],[92,79,52,0,61,80,67],[76,72,72,56,0,64,60],[12,71,44,64,53,0,59],[70,12,66,50,48,58,0]]
  decide +kernel
theorem cert7_247 : Certified 7 864 targets7 G7_247 := by
  apply below 21 [[0,577,555,357,496,556,512],[521,0,428,500,459,357,457],[255,184,0,234,211,163,173],[21,220,198,0,139,199,155],[116,135,131,95,0,114,106],[164,21,71,143,102,0,100],[100,101,61,79,74,80,0]]
  decide +kernel
theorem cert7_248 : Certified 7 864 targets7 G7_248 := by
  apply below 20 [[0,509,505,470,380,481,489],[481,0,436,451,461,452,380],[245,204,0,215,225,176,184],[130,139,135,0,110,111,119],[20,129,125,90,0,101,109],[109,108,64,79,89,0,88],[101,20,56,71,81,72,0]]
  decide +kernel
theorem cert7_249 : Certified 7 864 targets7 G7_249 := by
  apply below 7 [[0,147,147,182,105,175,175],[53,0,64,67,46,68,52],[53,64,0,67,46,52,68],[98,77,77,0,91,49,49],[7,42,42,77,0,70,70],[65,52,36,23,58,0,32],[65,36,52,23,58,32,0]]
  decide +kernel
theorem cert7_250 : Certified 7 864 targets7 G7_250 := by
  apply below 5 [[0,106,119,103,117,85,111],[47,0,49,51,38,42,50],[64,53,0,56,37,59,43],[44,51,52,0,53,39,41],[45,25,20,40,0,40,30],[5,21,34,18,32,0,26],[27,25,14,16,18,22,0]]
  decide +kernel
theorem cert7_251 : Certified 7 864 targets7 G7_251 := by
  apply below 9 [[0,216,198,198,207,207,171],[114,0,102,102,81,81,105],[92,98,0,100,99,79,83],[92,98,100,0,79,99,83],[53,29,51,31,0,40,44],[53,29,31,51,40,0,44],[9,45,27,27,36,36,0]]
  decide +kernel
theorem cert7_252 : Certified 7 864 targets7 G7_252 := by
  apply below 35 [[0,735,735,805,805,770,595],[327,0,360,358,268,341,292],[327,360,0,268,358,341,292],[293,254,164,0,180,181,258],[293,164,254,180,0,181,258],[238,217,217,161,161,0,203],[35,140,140,210,210,175,0]]
  decide +kernel
theorem cert7_253 : Certified 7 864 targets7 G7_253 := by
  apply below 61 [[0,1363,1338,1445,1394,1395,1159],[657,0,695,502,651,672,596],[622,685,0,687,656,537,561],[535,298,493,0,349,390,474],[446,409,424,311,0,341,385],[345,328,203,250,239,0,284],[61,204,179,286,235,236,0]]
  decide +kernel
theorem cert7_254 : Certified 7 864 targets7 G7_254 := by
  apply below 99 [[0,2340,2340,2394,2403,2403,2079],[1136,0,1210,1154,1185,943,1037],[1136,1210,0,1154,943,1185,1037],[774,738,738,0,603,603,675],[611,597,355,431,0,484,512],[611,355,597,431,484,0,512],[99,261,261,315,324,324,0]]
  decide +kernel
theorem cert7_255 : Certified 7 864 targets7 G7_255 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_256 : Certified 7 864 targets7 G7_256 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_257 : Certified 7 864 targets7 G7_257 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_258 : Certified 7 864 targets7 G7_258 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_259 : Certified 7 864 targets7 G7_259 := by
  apply below 3 [[0,72,66,69,45,63,63],[72,0,66,45,69,63,63],[30,30,0,27,27,21,21],[27,3,21,0,24,18,18],[3,27,21,24,0,18,18],[17,17,11,14,14,0,16],[17,17,11,14,14,16,0]]
  decide +kernel
theorem cert7_260 : Certified 7 864 targets7 G7_260 := by
  apply below 4 [[0,90,89,85,85,86,68],[90,0,89,85,85,68,86],[46,46,0,32,32,42,42],[26,26,16,0,24,22,22],[26,26,16,24,0,22,22],[22,4,21,17,17,0,18],[4,22,21,17,17,18,0]]
  decide +kernel
theorem cert7_261 : Certified 7 864 targets7 G7_261 := by
  apply below 4 [[0,109,68,96,96,103,105],[98,0,94,86,86,84,68],[4,41,0,28,28,35,37],[24,25,20,0,24,19,21],[24,25,20,24,0,19,21],[32,24,28,20,20,0,20],[30,4,26,18,18,16,0]]
  decide +kernel
theorem cert7_262 : Certified 7 864 targets7 G7_262 := by
  apply below 15 [[0,381,375,357,357,285,366],[359,0,334,336,336,344,285],[125,106,0,82,82,110,91],[103,104,78,0,100,88,89],[103,104,78,100,0,88,89],[15,96,90,72,72,0,81],[74,15,49,51,51,59,0]]
  decide +kernel
theorem cert7_263 : Certified 7 864 targets7 G7_263 := by
  apply below 2 [[0,26,74,48,72,72,66],[2,0,48,22,46,46,40],[38,36,0,30,12,12,20],[8,6,26,0,24,24,18],[33,31,9,25,0,14,15],[33,31,9,25,14,0,15],[18,16,8,10,6,6,0]]
  decide +kernel
theorem cert7_264 : Certified 7 864 targets7 G7_264 := by
  apply below 3 [[0,79,76,76,59,45,67],[49,0,21,21,44,46,36],[40,15,0,24,35,37,27],[40,15,24,0,35,37,27],[21,36,33,33,0,18,24],[3,34,31,31,14,0,22],[13,12,9,9,8,10,0]]
  decide +kernel
theorem cert7_265 : Certified 7 864 targets7 G7_265 := by
  apply below 15 [[0,372,365,302,225,349,328],[204,0,89,170,189,121,148],[195,87,0,177,180,144,123],[114,150,159,0,99,111,138],[15,147,140,77,0,124,103],[115,55,80,65,100,0,75],[88,76,53,86,73,69,0]]
  decide +kernel
theorem cert7_266 : Certified 7 864 targets7 G7_266 := by
  apply below 29 [[0,691,690,591,634,493,631],[407,0,197,386,267,378,336],[390,181,0,351,304,361,283],[255,334,315,0,295,226,238],[194,111,164,191,0,165,159],[29,198,197,98,141,0,138],[143,132,95,86,111,114,0]]
  decide +kernel
theorem cert7_267 : Certified 7 864 targets7 G7_267 := by
  apply below 6 [[0,136,124,134,130,130,102],[71,0,69,61,48,48,65],[56,66,0,46,60,60,50],[46,38,26,0,32,32,40],[41,24,39,31,0,36,35],[41,24,39,31,36,0,35],[6,34,22,32,28,28,0]]
  decide +kernel
theorem cert7_268 : Certified 7 864 targets7 G7_268 := by
  apply below 15 [[0,357,327,342,342,339,285],[198,0,195,135,135,177,183],[153,180,0,165,165,132,138],[113,65,110,0,100,92,98],[113,65,110,100,0,92,98],[81,78,48,63,63,0,66],[15,72,42,57,57,54,0]]
  decide +kernel
theorem cert7_269 : Certified 7 864 targets7 G7_269 := by
  apply below 8 [[0,162,189,189,120,188,174],[62,0,75,75,54,58,76],[91,77,0,64,83,55,57],[91,77,64,0,83,55,57],[8,42,69,69,0,68,54],[68,38,33,33,60,0,50],[50,52,31,31,42,46,0]]
  decide +kernel
theorem cert7_270 : Certified 7 864 targets7 G7_270 := by
  apply below 16 [[0,365,365,326,350,272,348],[184,0,144,168,120,168,136],[184,144,0,168,120,168,136],[142,165,165,0,168,126,130],[118,69,69,120,0,102,106],[16,93,93,54,78,0,76],[84,53,53,50,74,68,0]]
  decide +kernel
theorem cert7_271 : Certified 7 864 targets7 G7_271 := by
  apply below 35 [[0,813,733,801,755,752,595],[429,0,370,276,284,353,394],[329,350,0,266,364,343,294],[297,156,166,0,242,203,262],[235,148,248,226,0,177,200],[220,205,215,175,165,0,185],[35,218,138,206,160,157,0]]
  decide +kernel
theorem cert7_272 : Certified 7 864 targets7 G7_272 := by
  apply below 61 [[0,1451,1336,1389,1374,1391,1159],[769,0,705,518,663,580,708],[624,675,0,693,658,535,563],[471,282,487,0,345,442,410],[426,397,422,315,0,357,365],[349,220,205,318,263,0,288],[61,292,177,230,215,232,0]]
  decide +kernel
theorem cert7_273 : Certified 7 864 targets7 G7_273 := by
  apply below 69 [[0,1536,1623,1563,1563,1548,1311],[744,0,567,747,747,792,675],[597,333,0,420,420,525,528],[497,473,380,0,460,365,428],[497,473,380,460,0,365,428],[492,528,495,375,375,0,423],[69,225,312,252,252,237,0]]
  decide +kernel
theorem cert7_274 : Certified 7 864 targets7 G7_274 := by
  apply below 111 [[0,2619,2670,2673,2673,2685,2331],[1275,0,1371,1308,1308,1056,1164],[894,939,0,663,663,873,783],[869,848,635,0,814,716,758],[869,848,635,814,0,716,758],[681,396,645,516,516,0,570],[111,288,339,342,342,354,0]]
  decide +kernel
theorem cert7_275 : Certified 7 864 targets7 G7_275 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_276 : Certified 7 864 targets7 G7_276 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_277 : Certified 7 864 targets7 G7_277 := by
  apply below 15 [[0,400,359,359,385,285,362],[400,0,359,359,285,385,362],[101,101,0,100,86,86,83],[101,101,100,0,86,86,83],[115,15,74,74,0,100,77],[15,115,74,74,100,0,77],[78,78,57,57,63,63,0]]
  decide +kernel
theorem cert7_278 : Certified 7 864 targets7 G7_278 := by
  apply below 15 [[0,396,372,372,375,381,315],[396,0,372,372,375,315,381],[112,112,0,110,91,97,97],[112,112,110,0,91,97,97],[87,87,63,63,0,72,72],[81,15,57,57,60,0,66],[15,81,57,57,60,66,0]]
  decide +kernel
theorem cert7_279 : Certified 7 864 targets7 G7_279 := by
  apply below 4 [[0,60,112,165,165,166,156],[4,0,52,105,105,106,96],[16,12,0,53,53,54,44],[67,63,51,0,32,25,31],[67,63,51,32,0,25,31],[58,54,42,15,15,0,22],[36,32,20,9,9,10,0]]
  decide +kernel
theorem cert7_280 : Certified 7 864 targets7 G7_280 := by
  apply below 12 [[0,268,335,335,204,338,308],[92,0,139,139,80,142,112],[160,140,0,108,148,84,108],[160,140,108,0,148,84,108],[12,64,131,131,0,134,104],[130,110,51,51,118,0,78],[52,32,27,27,40,30,0]]
  decide +kernel
theorem cert7_281 : Certified 7 864 targets7 G7_281 := by
  apply below 14 [[0,318,376,376,238,370,354],[114,0,148,148,100,124,144],[173,149,0,126,159,111,113],[173,149,126,0,159,111,113],[14,80,138,138,0,132,116],[98,56,42,42,84,0,56],[78,72,40,40,64,52,0]]
  decide +kernel
theorem cert7_282 : Certified 7 864 targets7 G7_282 := by
  apply below 13 [[0,296,333,333,247,321,319],[124,0,147,147,111,145,123],[162,148,0,130,149,113,121],[162,148,130,0,149,113,121],[13,49,86,86,0,74,72],[79,75,42,42,66,0,58],[61,37,34,34,48,42,0]]
  decide +kernel
theorem cert7_283 : Certified 7 864 targets7 G7_283 := by
  apply below 29 [[0,668,825,493,807,724,785],[232,0,319,203,319,290,261],[417,347,0,388,216,313,248],[29,175,332,0,314,231,292],[291,239,108,262,0,169,158],[176,178,173,147,137,0,151],[205,117,76,176,94,119,0]]
  decide +kernel
theorem cert7_284 : Certified 7 864 targets7 G7_284 := by
  apply below 55 [[0,1457,1259,1441,1338,1045,1363],[763,0,682,444,621,708,546],[521,638,0,642,599,466,524],[539,236,478,0,337,484,362],[382,359,381,283,0,327,325],[55,412,214,396,293,0,318],[257,134,156,158,175,202,0]]
  decide +kernel
theorem cert7_285 : Certified 7 864 targets7 G7_285 := by
  apply below 61 [[0,1419,1592,1468,1159,1557,1505],[601,0,673,649,540,558,666],[808,707,0,676,747,545,553],[412,411,404,0,351,349,337],[61,260,433,309,0,398,346],[423,242,195,271,362,0,268],[355,334,187,243,294,252,0]]
  decide +kernel
theorem cert7_286 : Certified 7 864 targets7 G7_286 := by
  apply below 99 [[0,2616,2396,2470,2519,2079,2515],[1344,0,1232,1174,959,1245,1021],[1080,1188,0,1152,1179,981,999],[742,718,740,0,599,643,639],[627,339,603,435,0,528,480],[99,537,317,391,440,0,436],[499,277,299,351,356,400,0]]
  decide +kernel
theorem cert7_287 : Certified 7 864 targets7 G7_287 := by
  apply below 69 [[0,1602,1776,1683,1683,1311,1755],[678,0,774,741,741,609,633],[624,546,0,387,387,555,399],[497,479,353,0,460,428,392],[497,479,353,460,0,428,392],[69,291,465,372,372,0,444],[465,267,261,288,288,396,0]]
  decide +kernel
theorem cert7_288 : Certified 7 864 targets7 G7_288 := by
  apply below 111 [[0,2685,2916,2799,2799,2331,2817],[1209,0,1353,1302,1302,1098,1122],[1044,957,0,675,675,933,759],[875,854,623,0,814,764,722],[875,854,623,814,0,764,722],[111,354,585,468,468,0,486],[549,330,363,378,378,438,0]]
  decide +kernel
theorem cert7_289 : Certified 7 864 targets7 G7_289 := by
  apply below 60 [[0,1470,1506,1506,1560,1518,1260],[675,0,696,696,585,708,615],[463,448,0,440,373,364,403],[463,448,440,0,373,364,403],[420,240,276,276,0,288,360],[363,348,252,252,273,0,303],[60,210,246,246,300,258,0]]
  decide +kernel
theorem cert7_290 : Certified 7 864 targets7 G7_290 := by
  apply below 30 [[0,775,793,793,799,800,690],[365,0,378,378,384,325,335],[251,246,0,240,198,211,221],[251,246,240,0,198,211,221],[197,192,138,138,0,157,167],[160,95,113,113,119,0,130],[30,85,103,103,109,110,0]]
  decide +kernel
theorem cert7_291 : Certified 7 864 targets7 G7_291 := by
  apply below 1 [[0,16,15,15,7,7,12],[16,0,7,7,15,15,12],[13,5,0,8,12,12,9],[13,5,8,0,12,12,9],[5,13,12,12,0,8,9],[5,13,12,12,8,0,9],[4,4,3,3,3,3,0]]
  decide +kernel
theorem cert7_292 : Certified 7 864 targets7 G7_292 := by
  apply below 4 [[0,32,32,65,65,66,56],[22,0,36,51,51,52,42],[22,36,0,51,51,52,42],[52,48,48,0,36,28,36],[52,48,48,36,0,28,36],[42,38,38,17,17,0,26],[16,12,12,9,9,10,0]]
  decide +kernel
theorem cert7_293 : Certified 7 864 targets7 G7_293 := by
  apply below 4 [[0,40,50,50,51,31,41],[40,0,50,50,51,31,41],[50,50,0,40,31,51,41],[50,50,40,0,31,51,41],[39,39,19,19,0,40,30],[19,19,39,39,40,0,30],[9,9,9,9,10,10,0]]
  decide +kernel
theorem cert7_294 : Certified 7 864 targets7 G7_294 := by
  apply below 2 [[0,18,21,21,21,15,17],[18,0,21,21,21,15,17],[21,21,0,18,15,21,17],[21,21,18,0,15,21,17],[15,15,9,9,0,12,14],[9,9,15,15,12,0,14],[7,7,7,7,10,10,0]]
  decide +kernel
theorem cert7_295 : Certified 7 864 targets7 G7_295 := by
  apply below 10 [[0,100,116,116,81,113,99],[100,0,116,116,81,113,99],[114,114,0,100,115,87,93],[114,114,100,0,115,87,93],[49,49,85,85,0,72,78],[57,57,33,33,48,0,46],[31,31,27,27,42,34,0]]
  decide +kernel
theorem cert7_296 : Certified 7 864 targets7 G7_296 := by
  apply below 16 [[0,176,198,198,195,151,169],[176,0,198,198,195,151,169],[198,198,0,176,151,195,169],[198,198,176,0,151,195,169],[102,102,58,58,0,88,84],[58,58,102,102,88,0,84],[40,40,40,40,48,48,0]]
  decide +kernel
theorem cert7_297 : Certified 7 864 targets7 G7_297 := by
  apply below 3 [[0,45,102,102,99,99,84],[3,0,57,57,54,54,39],[42,39,0,24,21,21,30],[42,39,24,0,21,21,30],[29,26,11,11,0,16,17],[29,26,11,11,16,0,17],[12,9,18,18,15,15,0]]
  decide +kernel
theorem cert7_298 : Certified 7 864 targets7 G7_298 := by
  apply below 5 [[0,85,195,195,160,190,190],[5,0,110,110,75,105,105],[75,70,0,45,55,40,40],[75,70,45,0,55,40,40],[20,15,35,35,0,30,30],[44,39,14,14,24,0,18],[44,39,14,14,24,18,0]]
  decide +kernel
theorem cert7_299 : Certified 7 864 targets7 G7_299 := by
  apply below 16 [[0,423,423,272,424,378,390],[198,0,144,182,118,162,138],[198,144,0,182,118,162,138],[16,151,151,0,152,106,118],[152,71,71,136,0,98,110],[90,99,99,74,82,0,84],[78,51,51,62,70,60,0]]
  decide +kernel
theorem cert7_300 : Certified 7 864 targets7 G7_300 := by
  apply below 13 [[0,383,383,247,342,380,360],[172,0,130,159,144,112,122],[172,130,0,159,144,112,122],[13,136,136,0,95,133,113],[78,91,91,65,0,78,78],[100,43,43,87,62,0,60],[60,33,33,47,42,40,0]]
  decide +kernel
theorem cert7_301 : Certified 7 864 targets7 G7_301 := by
  apply below 5 [[0,35,35,65,65,60,60],[29,0,48,54,54,57,41],[29,48,0,54,54,41,57],[55,50,50,0,40,35,35],[55,50,50,40,0,35,35],[36,39,23,21,21,0,32],[36,23,39,21,21,32,0]]
  decide +kernel
theorem cert7_302 : Certified 7 864 targets7 G7_302 := by
  apply below 1 [[0,8,8,15,15,14,14],[6,0,10,12,12,12,10],[6,10,0,12,12,10,12],[12,11,11,0,9,8,8],[12,11,11,9,0,8,8],[6,6,4,3,3,0,4],[6,4,6,3,3,4,0]]
  decide +kernel
theorem cert7_303 : Certified 7 864 targets7 G7_303 := by
  apply below 22 [[0,150,292,292,284,202,256],[138,0,268,268,278,232,214],[257,245,0,198,163,225,189],[257,245,198,0,163,225,189],[184,190,98,98,0,134,152],[86,128,144,144,118,0,126],[104,74,72,72,100,90,0]]
  decide +kernel
theorem cert7_304 : Certified 7 864 targets7 G7_304 := by
  apply below 36 [[0,278,537,537,370,518,484],[242,0,479,479,412,480,406],[453,431,0,360,403,311,337],[453,431,360,0,403,311,337],[150,228,267,267,0,228,234],[242,240,119,119,172,0,166],[156,114,93,93,126,114,0]]
  decide +kernel
theorem cert7_305 : Certified 7 864 targets7 G7_305 := by
  apply below 11 [[0,114,114,115,87,89,119],[111,0,99,118,81,119,95],[111,99,0,118,81,119,95],[119,125,125,0,134,82,94],[57,54,54,100,0,92,86],[55,88,88,44,88,0,66],[61,40,40,32,58,42,0]]
  decide +kernel
theorem cert7_306 : Certified 7 864 targets7 G7_306 := by
  apply below 19 [[0,207,218,218,160,182,216],[213,0,231,231,153,235,189],[212,219,0,190,222,164,178],[212,219,190,0,222,164,178],[100,87,168,168,0,162,136],[78,125,66,66,118,0,94],[84,51,52,52,64,66,0]]
  decide +kernel
theorem cert7_307 : Certified 7 864 targets7 G7_307 := by
  apply below 21 [[0,210,252,168,252,231,210],[210,0,252,168,252,231,210],[263,263,0,276,170,239,208],[107,107,204,0,194,143,172],[183,183,90,186,0,129,138],[144,144,141,117,111,0,129],[65,65,52,88,62,71,0]]
  decide +kernel
theorem cert7_308 : Certified 7 864 targets7 G7_308 := by
  apply below 68 [[0,909,909,598,828,920,762],[862,0,748,866,810,638,722],[862,748,0,866,810,638,722],[326,641,641,0,450,630,516],[492,521,521,386,0,444,462],[488,253,253,470,348,0,370],[162,169,169,188,198,202,0]]
  decide +kernel
theorem cert7_309 : Certified 7 864 targets7 G7_309 := by
  apply below 4 [[0,101,101,94,76,97,97],[49,0,40,43,45,36,36],[49,40,0,43,45,36,36],[26,27,27,0,22,23,23],[4,25,25,18,0,21,21],[23,14,14,17,19,0,20],[23,14,14,17,19,20,0]]
  decide +kernel
theorem cert7_310 : Certified 7 864 targets7 G7_310 := by
  apply below 12 [[0,336,336,312,252,324,324],[159,0,132,141,147,120,120],[159,132,0,141,147,120,120],[84,90,90,0,72,78,78],[12,84,84,60,0,72,72],[61,34,34,43,49,0,44],[61,34,34,43,49,44,0]]
  decide +kernel
theorem cert7_311 : Certified 7 864 targets7 G7_311 := by
  apply below 21 [[0,210,231,231,189,189,231],[210,0,231,231,189,189,231],[239,239,0,240,248,188,190],[239,239,240,0,188,248,190],[81,81,132,72,0,120,102],[81,81,72,132,120,0,102],[119,119,70,70,98,98,0]]
  decide +kernel
theorem cert7_312 : Certified 7 864 targets7 G7_312 := by
  apply below 3 [[0,36,37,37,29,37,31],[36,0,37,37,29,31,37],[36,36,0,33,36,30,30],[36,36,33,0,36,30,30],[11,11,19,19,0,16,16],[15,9,9,9,12,0,12],[9,15,9,9,12,12,0]]
  decide +kernel
theorem cert7_313 : Certified 7 864 targets7 G7_313 := by
  apply below 48 [[0,555,555,408,522,456,558],[535,0,480,543,517,431,433],[535,480,0,543,517,431,433],[232,387,387,0,274,368,310],[318,333,333,246,0,294,276],[184,179,179,272,226,0,262],[282,177,177,210,204,258,0]]
  decide +kernel
theorem cert7_314 : Certified 7 864 targets7 G7_314 := by
  apply below 74 [[0,938,938,672,874,808,920],[899,0,814,911,871,739,741],[899,814,0,911,871,739,741],[384,662,662,0,466,620,556],[534,570,570,414,0,506,486],[248,218,218,348,286,0,288],[356,216,216,280,262,284,0]]
  decide +kernel
theorem cert7_315 : Certified 7 864 targets7 G7_315 := by
  apply below 80 [[0,880,972,932,772,956,828],[880,0,972,932,772,956,828],[997,997,0,950,1010,776,824],[597,597,590,0,500,486,534],[317,317,530,380,0,426,474],[485,485,280,350,410,0,400],[261,261,232,302,362,304,0]]
  decide +kernel
theorem cert7_316 : Certified 7 864 targets7 G7_316 := by
  apply below 59 [[0,794,794,754,615,787,683],[772,0,708,746,763,635,663],[772,708,0,746,763,635,663],[470,484,484,0,389,417,433],[225,395,395,283,0,340,332],[317,187,187,231,260,0,256],[157,159,159,191,196,200,0]]
  decide +kernel
theorem cert7_317 : Certified 7 864 targets7 G7_317 := by
  apply below 6 [[0,78,78,54,54,72,72],[72,0,60,66,66,54,54],[72,60,0,66,66,54,54],[26,44,44,0,40,38,38],[26,44,44,40,0,38,38],[33,21,21,27,27,0,30],[33,21,21,27,27,30,0]]
  decide +kernel
theorem cert7_318 : Certified 7 864 targets7 G7_318 := by
  apply below 6 [[0,87,87,60,60,81,81],[78,0,66,72,72,60,60],[78,66,0,72,72,60,60],[28,49,49,0,44,43,43],[28,49,49,44,0,43,43],[29,17,17,23,23,0,22],[29,17,17,23,23,22,0]]
  decide +kernel
theorem cert7_319 : Certified 7 864 targets7 G7_319 := by
  apply below 30 [[0,330,369,353,353,289,311],[330,0,369,353,353,289,311],[258,258,0,182,182,250,206],[230,230,170,0,220,200,200],[230,230,170,220,0,200,200],[118,118,190,152,152,0,176],[96,96,102,108,108,132,0]]
  decide +kernel
theorem cert7_320 : Certified 7 864 targets7 G7_320 := by
  apply below 44 [[0,528,583,561,561,473,495],[528,0,583,561,561,473,495],[413,413,0,290,290,394,344],[371,371,270,0,352,328,326],[371,371,270,352,0,328,326],[139,139,230,184,184,0,190],[117,117,136,138,138,146,0]]
  decide +kernel
theorem cert7_321 : Certified 7 864 targets7 G7_321 := by
  apply below 5 [[0,60,63,63,64,55,55],[60,0,63,63,64,55,55],[41,41,0,40,33,36,36],[41,41,40,0,33,36,36],[32,32,23,23,0,27,27],[17,17,20,20,21,0,24],[17,17,20,20,21,24,0]]
  decide +kernel
theorem cert7_322 : Certified 7 864 targets7 G7_322 := by
  apply below 105 [[0,1365,1428,1428,1449,1260,1260],[1365,0,1428,1428,1449,1260,1260],[938,938,0,910,749,833,833],[938,938,910,0,749,833,833],[735,735,525,525,0,630,630],[300,300,363,363,384,0,390],[300,300,363,363,384,390,0]]
  decide +kernel
theorem cert7_323 : Certified 7 864 targets7 G7_323 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_324 : Certified 7 864 targets7 G7_324 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_325 : Certified 7 864 targets7 G7_325 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_326 : Certified 7 864 targets7 G7_326 := by
  apply below 2 [[0,54,34,52,52,48,48],[27,0,25,16,16,21,21],[2,20,0,18,18,14,14],[17,8,15,0,12,11,11],[17,8,15,12,0,11,11],[12,12,10,10,10,0,12],[12,12,10,10,10,12,0]]
  decide +kernel
theorem cert7_327 : Certified 7 864 targets7 G7_327 := by
  apply below 69 [[0,1785,1764,1650,1650,1311,1668],[915,0,579,765,765,846,663],[636,321,0,426,426,567,504],[470,455,374,0,460,401,398],[470,455,374,460,0,401,398],[69,474,453,339,339,0,357],[372,237,336,282,282,303,0]]
  decide +kernel
theorem cert7_328 : Certified 7 864 targets7 G7_328 := by
  apply below 60 [[0,1572,1488,1488,1512,1512,1260],[804,0,708,708,600,600,744],[448,436,0,440,376,376,388],[448,436,440,0,376,376,388],[369,225,273,273,0,330,309],[369,225,273,273,330,0,309],[60,312,228,228,252,252,0]]
  decide +kernel
theorem cert7_329 : Certified 7 864 targets7 G7_329 := by
  apply below 9 [[0,225,225,216,216,216,171],[75,0,60,51,51,51,66],[75,60,0,51,51,51,66],[64,49,49,0,60,60,55],[64,49,49,60,0,60,55],[64,49,49,60,60,0,55],[9,54,54,45,45,45,0]]
  decide +kernel
theorem cert7_330 : Certified 7 864 targets7 G7_330 := by
  apply below 45 [[0,1170,1125,1125,1125,1125,945],[414,0,285,285,285,351,369],[349,265,0,330,330,286,304],[349,265,330,0,330,286,304],[349,265,330,330,0,286,304],[261,243,198,198,198,0,216],[45,225,180,180,180,180,0]]
  decide +kernel
theorem cert7_331 : Certified 7 864 targets7 G7_331 := by
  apply below 6 [[0,158,158,158,159,159,138],[50,0,48,48,41,41,44],[50,48,0,48,41,41,44],[50,48,48,0,41,41,44],[39,29,29,29,0,36,33],[39,29,29,29,36,0,33],[6,20,20,20,21,21,0]]
  decide +kernel
theorem cert7_332 : Certified 7 864 targets7 G7_332 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_333 : Certified 7 864 targets7 G7_333 := by
  apply below 6 [[0,183,114,162,162,177,177],[87,0,81,69,69,54,54],[6,69,0,48,48,63,63],[38,41,32,0,40,35,35],[38,41,32,40,0,35,35],[45,18,39,27,27,0,24],[45,18,39,27,27,24,0]]
  decide +kernel
theorem cert7_334 : Certified 7 864 targets7 G7_334 := by
  apply below 111 [[0,3180,2934,2934,2331,3126,3012],[1572,0,1338,1338,1461,1068,1152],[806,818,0,814,695,698,716],[806,818,814,0,695,698,716],[111,849,603,603,0,795,681],[834,384,534,534,723,0,546],[552,300,384,384,441,378,0]]
  decide +kernel
theorem cert7_335 : Certified 7 864 targets7 G7_335 := by
  apply below 5 [[0,144,136,136,115,139,139],[72,0,64,64,67,55,55],[40,40,0,40,35,35,35],[40,40,40,0,35,35,35],[5,29,21,21,0,24,24],[27,15,19,19,22,0,20],[27,15,19,19,22,20,0]]
  decide +kernel
theorem cert7_336 : Certified 7 864 targets7 G7_336 := by
  apply below 45 [[0,1200,1200,1200,945,1260,1260],[340,0,330,330,295,280,280],[340,330,0,330,295,280,280],[340,330,330,0,295,280,280],[45,255,255,255,0,315,315],[324,204,204,204,279,0,198],[324,204,204,204,279,198,0]]
  decide +kernel
theorem cert7_337 : Certified 7 864 targets7 G7_337 := by
  apply below 12 [[0,329,329,329,342,276,333],[99,0,96,96,81,87,84],[99,96,0,96,81,87,84],[99,96,96,0,81,87,84],[90,59,59,59,0,78,63],[12,53,53,53,66,0,57],[63,44,44,44,45,51,0]]
  decide +kernel
theorem cert7_338 : Certified 7 864 targets7 G7_338 := by
  apply below 9 [[0,258,258,258,261,261,225],[80,0,78,78,68,68,71],[80,78,0,78,68,68,71],[80,78,78,0,68,68,71],[51,36,36,36,0,39,42],[51,36,36,36,39,0,42],[9,33,33,33,36,36,0]]
  decide +kernel
theorem cert7_339 : Certified 7 864 targets7 G7_339 := by
  apply below 5 [[0,54,54,58,40,40,51],[54,0,54,40,58,40,51],[54,54,0,40,40,58,51],[41,23,23,0,36,36,29],[23,41,23,36,0,36,29],[23,23,41,36,36,0,29],[30,30,30,25,25,25,0]]
  decide +kernel
theorem cert7_340 : Certified 7 864 targets7 G7_340 := by
  apply below 45 [[0,500,529,376,493,534,434],[500,0,529,376,493,434,534],[531,531,0,567,504,405,405],[234,234,423,0,297,378,378],[297,297,306,243,0,261,261],[276,176,145,262,199,0,200],[176,276,145,262,199,200,0]]
  decide +kernel
theorem cert7_341 : Certified 7 864 targets7 G7_341 := by
  apply below 77 [[0,931,931,903,770,770,938],[939,0,968,918,983,741,799],[939,968,0,918,741,983,799],[560,567,567,0,483,483,497],[319,524,282,375,0,484,410],[319,282,524,375,484,0,410],[371,224,224,273,294,294,0]]
  decide +kernel
theorem cert7_342 : Certified 7 864 targets7 G7_342 := by
  apply below 21 [[0,252,261,177,234,234,201],[252,0,177,261,234,234,201],[183,99,0,168,129,129,156],[99,183,168,0,129,129,156],[142,142,115,115,0,140,127],[142,142,115,115,140,0,127],[75,75,108,108,93,93,0]]
  decide +kernel
theorem cert7_343 : Certified 7 864 targets7 G7_343 := by
  apply below 57 [[0,741,513,684,684,741,627],[733,0,762,691,691,550,590],[301,558,0,391,391,514,488],[416,431,335,0,418,365,383],[416,431,335,418,0,365,383],[381,198,366,273,273,0,282],[187,158,260,211,211,202,0]]
  decide +kernel
theorem cert7_344 : Certified 7 864 targets7 G7_344 := by
  apply below 91 [[0,1248,1177,1177,1256,944,1058],[1248,0,1177,1177,944,1256,1058],[735,735,0,728,623,623,665],[735,735,728,0,623,623,665],[664,352,473,473,0,624,522],[352,664,473,473,624,0,522],[238,238,287,287,294,294,0]]
  decide +kernel
theorem cert7_345 : Certified 7 864 targets7 G7_345 := by
  apply below 11 [[0,144,144,140,145,121,121],[144,0,144,140,121,145,121],[144,144,0,140,121,121,145],[88,88,88,0,77,77,77],[59,35,35,43,0,48,48],[35,59,35,43,48,0,48],[35,35,59,43,48,48,0]]
  decide +kernel
theorem cert7_346 : Certified 7 864 targets7 G7_346 := by
  apply below 63 [[0,770,745,745,628,786,632],[770,0,745,745,628,632,786],[465,465,0,462,411,393,393],[465,465,462,0,411,393,393],[252,252,315,315,0,378,378],[402,248,289,289,370,0,308],[248,402,289,289,370,308,0]]
  decide +kernel
theorem cert7_347 : Certified 7 864 targets7 G7_347 := by
  apply below 97 [[0,1285,1233,1233,1032,1102,1274],[1283,0,1244,1244,1307,1065,1069],[775,788,0,776,655,701,681],[775,788,776,0,655,701,681],[408,685,489,489,0,622,554],[338,303,395,395,482,0,412],[502,299,367,367,406,404,0]]
  decide +kernel
theorem cert7_348 : Certified 7 864 targets7 G7_348 := by
  apply below 429 [[0,6084,5880,5880,6057,5043,5253],[6084,0,5880,5880,5043,6057,5253],[3740,3740,0,3718,3245,3245,3377],[3740,3740,3718,0,3245,3245,3377],[2445,1431,1773,1773,0,2028,2004],[1431,2445,1773,1773,2028,0,2004],[1221,1221,1485,1485,1584,1584,0]]
  decide +kernel
theorem cert7_349 : Certified 7 864 targets7 G7_349 := by
  apply below 36 [[0,468,432,432,432,360,360],[324,0,228,228,228,288,288],[272,212,0,264,264,236,236],[272,212,264,0,264,236,236],[272,212,264,264,0,236,236],[135,207,171,171,171,0,198],[135,207,171,171,171,198,0]]
  decide +kernel
theorem cert7_350 : Certified 7 864 targets7 G7_350 := by
  apply below 3 [[0,42,39,39,39,33,33],[30,0,21,21,21,27,27],[25,19,0,24,24,22,22],[25,19,24,0,24,22,22],[25,19,24,24,0,22,22],[9,15,12,12,12,0,12],[9,15,12,12,12,12,0]]
  decide +kernel
theorem cert7_351 : Certified 7 864 targets7 G7_351 := by
  apply below 39 [[0,500,500,500,414,525,444],[316,0,312,312,274,265,280],[316,312,0,312,274,265,280],[316,312,312,0,274,265,280],[162,206,206,206,0,255,246],[267,191,191,191,249,0,207],[132,152,152,152,186,153,0]]
  decide +kernel
theorem cert7_352 : Certified 7 864 targets7 G7_352 := by
  apply below 171 [[0,2361,2361,2361,2466,2007,2097],[1513,0,1482,1482,1249,1336,1348],[1513,1482,0,1482,1249,1336,1348],[1513,1482,1482,0,1249,1336,1348],[1278,909,909,909,0,1179,1035],[567,744,744,744,927,0,792],[477,576,576,576,603,612,0]]
  decide +kernel
theorem cert7_353 : Certified 7 864 targets7 G7_353 := by
  apply below 90 [[0,1230,1230,1230,1080,1080,1260],[785,0,780,780,695,695,680],[785,780,0,780,695,695,680],[785,780,780,0,695,695,680],[324,384,384,384,0,468,414],[324,384,384,384,468,0,414],[495,360,360,360,405,405,0]]
  decide +kernel
theorem cert7_354 : Certified 7 864 targets7 G7_354 := by
  apply below 9 [[0,132,132,132,135,117,117],[85,0,84,84,73,76,76],[85,84,0,84,73,76,76],[85,84,84,0,73,76,76],[54,39,39,39,0,45,45],[27,33,33,33,36,0,36],[27,33,33,33,36,36,0]]
  decide +kernel
theorem cert7_355 : Certified 7 864 targets7 G7_355 := by
  apply below 1 [[0,8,8,8,7,7,7],[8,0,8,8,7,7,7],[8,8,0,8,7,7,7],[8,8,8,0,7,7,7],[5,5,5,5,0,6,6],[5,5,5,5,6,0,6],[5,5,5,5,6,6,0]]
  decide +kernel
theorem cert7_356 : Certified 7 864 targets7 G7_356 := by
  apply below 12 [[0,104,104,104,90,93,93],[104,0,104,104,90,93,93],[104,104,0,104,90,93,93],[104,104,104,0,90,93,93],[66,66,66,66,0,81,81],[50,50,50,50,62,0,52],[50,50,50,50,62,52,0]]
  decide +kernel
theorem cert7_357 : Certified 7 864 targets7 G7_357 := by
  apply below 105 [[0,980,980,980,870,870,885],[980,0,980,980,870,870,885],[980,980,0,980,870,870,885],[980,980,980,0,870,870,885],[474,474,474,474,0,588,519],[474,474,474,474,588,0,519],[375,375,375,375,405,405,0]]
  decide +kernel
theorem cert7_358 : Certified 7 864 targets7 G7_358 := by
  apply below 7 [[0,70,70,70,63,63,63],[70,0,70,70,63,63,63],[70,70,0,70,63,63,63],[70,70,70,0,63,63,63],[27,27,27,27,0,30,30],[27,27,27,27,30,0,30],[27,27,27,27,30,30,0]]
  decide +kernel
theorem cert7_359 : Certified 7 864 targets7 G7_359 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_360 : Certified 7 864 targets7 G7_360 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_361 : Certified 7 864 targets7 G7_361 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_362 : Certified 7 864 targets7 G7_362 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_363 : Certified 7 864 targets7 G7_363 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_364 : Certified 7 864 targets7 G7_364 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_365 : Certified 7 864 targets7 G7_365 := by
  apply discard [true,true,true,false,false,false,false]
  decide +kernel
theorem cert7_366 : Certified 7 864 targets7 G7_366 := by
  apply below 2 [[0,36,34,66,66,66,60],[36,0,34,66,66,66,60],[2,2,0,32,32,32,26],[24,24,22,0,9,9,12],[24,24,22,9,0,9,12],[24,24,22,9,9,0,12],[12,12,10,6,6,6,0]]
  decide +kernel
theorem cert7_367 : Certified 7 864 targets7 G7_367 := by
  apply below 2 [[0,40,55,55,38,52,52],[40,0,55,55,38,52,52],[20,20,0,10,18,12,12],[20,20,10,0,18,12,12],[2,2,17,17,0,14,14],[12,12,7,7,10,0,8],[12,12,7,7,10,8,0]]
  decide +kernel
theorem cert7_368 : Certified 7 864 targets7 G7_368 := by
  apply below 15 [[0,330,405,390,390,390,315],[330,0,405,390,390,390,315],[145,145,0,95,95,95,130],[94,94,59,0,66,66,79],[94,94,59,66,0,66,79],[94,94,59,66,66,0,79],[15,15,90,75,75,75,0]]
  decide +kernel
theorem cert7_369 : Certified 7 864 targets7 G7_369 := by
  apply below 5 [[0,120,135,135,135,135,115],[120,0,135,135,135,135,115],[33,33,0,24,24,24,28],[33,33,24,0,24,24,28],[33,33,24,24,0,24,28],[33,33,24,24,24,0,28],[5,5,20,20,20,20,0]]
  decide +kernel
theorem cert7_370 : Certified 7 864 targets7 G7_370 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_371 : Certified 7 864 targets7 G7_371 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_372 : Certified 7 864 targets7 G7_372 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_373 : Certified 7 864 targets7 G7_373 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_374 : Certified 7 864 targets7 G7_374 := by
  apply discard [true,false,false,true,false,false,false]
  decide +kernel
theorem cert7_375 : Certified 7 864 targets7 G7_375 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_376 : Certified 7 864 targets7 G7_376 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_377 : Certified 7 864 targets7 G7_377 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_378 : Certified 7 864 targets7 G7_378 := by
  apply discard [true,true,true,true,false,false,false]
  decide +kernel
theorem cert7_379 : Certified 7 864 targets7 G7_379 := by
  apply below 3 [[0,75,39,99,99,72,93],[51,0,48,66,66,39,60],[3,36,0,60,60,33,54],[55,46,52,0,14,43,22],[55,46,52,14,0,43,22],[12,3,9,27,27,0,21],[33,24,30,6,6,21,0]]
  decide +kernel
theorem cert7_380 : Certified 7 864 targets7 G7_380 := by
  apply below 1 [[0,29,15,33,32,32,28],[19,0,18,20,19,19,15],[1,14,0,18,17,17,13],[15,12,14,0,7,7,11],[10,7,9,3,0,4,6],[10,7,9,3,4,0,6],[4,1,3,5,4,4,0]]
  decide +kernel
theorem cert7_381 : Certified 7 864 targets7 G7_381 := by
  apply below 2 [[0,66,34,70,70,70,64],[42,0,40,40,40,40,34],[2,32,0,36,36,36,30],[20,14,18,0,9,9,12],[20,14,18,9,0,9,12],[20,14,18,9,9,0,12],[8,2,6,6,6,6,0]]
  decide +kernel
theorem cert7_382 : Certified 7 864 targets7 G7_382 := by
  apply discard [true,false,false,false,true,true,true]
  decide +kernel
theorem cert7_383 : Certified 7 864 targets7 G7_383 := by
  apply below 3 [[0,72,72,51,51,66,45],[56,0,16,59,59,26,53],[56,16,0,59,59,26,53],[29,53,53,0,16,47,26],[29,53,53,16,0,47,26],[30,6,6,33,33,0,27],[3,27,27,6,6,21,0]]
  decide +kernel
theorem cert7_384 : Certified 7 864 targets7 G7_384 := by
  apply below 4 [[0,76,76,88,84,84,68],[44,0,24,60,56,56,40],[44,24,0,60,56,56,40],[56,60,60,0,32,32,52],[33,37,37,13,0,18,29],[33,37,37,13,18,0,29],[4,8,8,20,16,16,0]]
  decide +kernel
theorem cert7_385 : Certified 7 864 targets7 G7_385 := by
  apply below 3 [[0,63,63,66,66,66,57],[37,0,20,43,43,43,34],[37,20,0,43,43,43,34],[24,27,27,0,15,15,21],[24,27,27,15,0,15,21],[24,27,27,15,15,0,21],[3,6,6,9,9,9,0]]
  decide +kernel
theorem cert7_386 : Certified 7 864 targets7 G7_386 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_387 : Certified 7 864 targets7 G7_387 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_388 : Certified 7 864 targets7 G7_388 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_389 : Certified 7 864 targets7 G7_389 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_390 : Certified 7 864 targets7 G7_390 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_391 : Certified 7 864 targets7 G7_391 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_392 : Certified 7 864 targets7 G7_392 := by
  apply below 3 [[0,84,81,39,78,78,72],[84,0,39,81,78,78,72],[45,3,0,42,39,39,33],[3,45,42,0,39,39,33],[34,34,31,31,0,14,22],[34,34,31,31,14,0,22],[12,12,9,9,6,6,0]]
  decide +kernel
theorem cert7_393 : Certified 7 864 targets7 G7_393 := by
  apply below 3 [[0,98,95,39,82,72,86],[98,0,39,95,82,86,72],[59,3,0,56,43,47,33],[3,59,56,0,43,33,47],[30,30,27,27,0,18,18],[12,26,23,9,10,0,14],[26,12,9,23,10,14,0]]
  decide +kernel
theorem cert7_394 : Certified 7 864 targets7 G7_394 := by
  apply below 2 [[0,65,30,61,63,62,56],[51,0,49,44,30,41,43],[2,35,0,31,33,32,26],[23,20,21,0,18,13,15],[21,2,19,14,0,11,13],[18,11,16,7,9,0,10],[8,9,6,5,7,6,0]]
  decide +kernel
theorem cert7_395 : Certified 7 864 targets7 G7_395 := by
  apply below 1 [[0,36,15,35,28,33,33],[28,0,27,15,24,21,21],[1,21,0,20,13,18,18],[13,1,12,0,9,6,6],[4,8,3,7,0,5,5],[9,5,8,4,5,0,4],[9,5,8,4,5,4,0]]
  decide +kernel
theorem cert7_396 : Certified 7 864 targets7 G7_396 := by
  apply below 2 [[0,74,34,71,71,72,64],[52,0,50,42,42,34,44],[2,40,0,37,37,38,30],[19,12,17,0,9,10,11],[19,12,17,9,0,10,11],[18,2,16,8,8,0,10],[8,10,6,7,7,8,0]]
  decide +kernel
theorem cert7_397 : Certified 7 864 targets7 G7_397 := by
  apply below 3 [[0,64,71,71,61,45,65],[64,0,71,71,45,61,65],[41,41,0,16,38,38,26],[41,41,16,0,38,38,26],[19,3,26,26,0,16,20],[3,19,26,26,16,0,20],[15,15,6,6,12,12,0]]
  decide +kernel
theorem cert7_398 : Certified 7 864 targets7 G7_398 := by
  apply below 11 [[0,240,252,229,165,233,249],[240,0,252,165,229,249,233],[132,132,0,121,121,77,77],[75,11,87,0,64,84,68],[11,75,87,64,0,68,84],[71,87,35,76,60,0,48],[87,71,35,60,76,48,0]]
  decide +kernel
theorem cert7_399 : Certified 7 864 targets7 G7_399 := by
  apply below 21 [[0,523,543,357,538,502,506],[467,0,470,446,447,357,451],[267,250,0,246,157,229,179],[21,166,186,0,181,145,149],[182,147,77,161,0,126,112],[110,21,113,89,90,0,94],[106,107,55,85,68,86,0]]
  decide +kernel
theorem cert7_400 : Certified 7 864 targets7 G7_400 := by
  apply below 12 [[0,304,204,284,306,306,292],[272,0,260,268,254,254,204],[12,100,0,80,102,102,88],[76,92,64,0,58,58,80],[99,79,87,59,0,54,67],[99,79,87,59,54,0,67],[68,12,56,64,50,50,0]]
  decide +kernel
theorem cert7_401 : Certified 7 864 targets7 G7_401 := by
  apply below 10 [[0,282,190,285,285,268,272],[238,0,228,223,223,226,190],[10,92,0,95,95,78,82],[90,72,80,0,50,58,62],[90,72,80,50,0,58,62],[52,54,42,37,37,0,44],[48,10,38,33,33,36,0]]
  decide +kernel
theorem cert7_402 : Certified 7 864 targets7 G7_402 := by
  apply below 3 [[0,39,72,99,126,126,120],[3,0,33,60,87,87,81],[12,9,0,27,54,54,48],[27,24,15,0,27,27,21],[70,67,58,43,0,14,22],[70,67,58,43,14,0,22],[48,45,36,21,6,6,0]]
  decide +kernel
theorem cert7_403 : Certified 7 864 targets7 G7_403 := by
  apply below 6 [[0,117,132,147,147,90,135],[51,0,39,78,78,45,66],[60,33,0,63,63,54,51],[85,82,73,0,32,79,52],[85,82,73,32,0,79,52],[6,27,42,57,57,0,45],[33,30,21,12,12,27,0]]
  decide +kernel
theorem cert7_404 : Certified 7 864 targets7 G7_404 := by
  apply below 7 [[0,140,161,168,105,168,154],[60,0,45,84,53,76,78],[79,43,0,71,72,55,73],[88,84,73,0,81,48,50],[7,35,56,63,0,63,49],[64,52,33,24,57,0,34],[46,50,47,22,39,30,0]]
  decide +kernel
theorem cert7_405 : Certified 7 864 targets7 G7_405 := by
  apply below 29 [[0,598,645,658,624,493,634],[302,0,191,366,350,273,324],[345,187,0,337,339,316,277],[350,354,329,0,218,321,246],[204,226,219,106,0,175,154],[29,105,152,165,131,0,141],[158,144,101,78,98,129,0]]
  decide +kernel
theorem cert7_406 : Certified 7 864 targets7 G7_406 := by
  apply below 8 [[0,184,168,184,172,172,136],[104,0,56,72,96,96,96],[84,52,0,88,94,94,76],[68,36,56,0,42,42,60],[53,57,59,39,0,36,45],[53,57,59,39,36,0,45],[8,48,32,48,36,36,0]]
  decide +kernel
theorem cert7_407 : Certified 7 864 targets7 G7_407 := by
  apply below 14 [[0,330,312,314,314,320,266],[190,0,102,184,184,150,176],[168,98,0,182,182,168,154],[101,111,113,0,70,81,87],[101,111,113,70,0,81,87],[80,50,72,54,54,0,66],[14,64,46,48,48,54,0]]
  decide +kernel
theorem cert7_408 : Certified 7 864 targets7 G7_408 := by
  apply below 3 [[0,94,94,59,45,88,67],[66,0,16,61,63,26,53],[66,16,0,61,63,26,53],[21,51,51,0,18,45,24],[3,49,49,14,0,43,22],[40,6,6,35,37,0,27],[13,27,27,8,10,21,0]]
  decide +kernel
theorem cert7_409 : Certified 7 864 targets7 G7_409 := by
  apply below 4 [[0,100,100,80,84,68,92],[65,0,24,64,59,61,40],[65,24,0,64,59,61,40],[37,56,56,0,31,33,48],[24,34,34,14,0,20,26],[4,32,32,12,16,0,24],[25,8,8,24,19,21,0]]
  decide +kernel
theorem cert7_410 : Certified 7 864 targets7 G7_410 := by
  apply below 15 [[0,362,302,355,339,319,255],[214,0,210,119,121,191,199],[139,195,0,179,181,116,124],[140,52,127,0,74,99,125],[120,50,125,70,0,115,105],[95,115,55,90,110,0,80],[15,107,47,100,84,64,0]]
  decide +kernel
theorem cert7_411 : Certified 7 864 targets7 G7_411 := by
  apply below 55 [[0,1324,1189,1268,1223,1270,1045],[756,0,765,464,719,526,701],[591,735,0,699,454,661,536],[452,216,481,0,455,322,397],[397,461,226,445,0,367,342],[330,154,319,198,253,0,275],[55,279,144,223,178,225,0]]
  decide +kernel
theorem cert7_412 : Certified 7 864 targets7 G7_412 := by
  apply below 8 [[0,174,180,190,183,183,152],[86,0,66,96,99,99,78],[60,34,0,50,63,63,52],[70,64,50,0,43,43,62],[62,66,62,42,0,40,54],[62,66,62,42,40,0,54],[8,22,28,38,31,31,0]]
  decide +kernel
theorem cert7_413 : Certified 7 864 targets7 G7_413 := by
  apply below 52 [[0,1220,1244,1256,1256,1264,1092],[628,0,464,696,696,660,576],[428,240,0,452,452,372,376],[427,459,439,0,286,327,375],[427,459,439,286,0,327,375],[320,308,244,212,212,0,268],[52,128,152,164,164,172,0]]
  decide +kernel
theorem cert7_414 : Certified 7 864 targets7 G7_414 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_415 : Certified 7 864 targets7 G7_415 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_416 : Certified 7 864 targets7 G7_416 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_417 : Certified 7 864 targets7 G7_417 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_418 : Certified 7 864 targets7 G7_418 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_419 : Certified 7 864 targets7 G7_419 := by
  apply below 5 [[0,135,125,130,85,120,120],[135,0,125,85,130,120,120],[55,55,0,50,50,40,40],[50,5,40,0,45,35,35],[5,50,40,45,0,35,35],[24,24,14,19,19,0,18],[24,24,14,19,19,18,0]]
  decide +kernel
theorem cert7_420 : Certified 7 864 targets7 G7_420 := by
  apply below 2 [[0,50,50,48,38,48,48],[50,0,50,38,48,48,48],[25,25,0,23,23,18,18],[12,2,12,0,10,10,10],[2,12,12,10,0,10,10],[11,11,6,9,9,0,8],[11,11,6,9,9,8,0]]
  decide +kernel
theorem cert7_421 : Certified 7 864 targets7 G7_421 := by
  apply below 21 [[0,594,573,357,494,548,514],[594,0,357,573,548,494,514],[237,21,0,216,191,137,157],[21,237,216,0,137,191,157],[118,172,151,97,0,108,110],[172,118,97,151,108,0,110],[98,98,77,77,70,70,0]]
  decide +kernel
theorem cert7_422 : Certified 7 864 targets7 G7_422 := by
  apply below 4 [[0,121,76,115,117,108,108],[109,0,105,94,76,97,97],[4,45,0,39,41,32,32],[35,26,31,0,22,23,23],[33,4,29,18,0,21,21],[20,21,16,15,17,0,16],[20,21,16,15,17,16,0]]
  decide +kernel
theorem cert7_423 : Certified 7 864 targets7 G7_423 := by
  apply below 3 [[0,76,71,75,73,57,72],[76,0,75,71,57,73,72],[21,25,0,16,22,18,17],[25,21,16,0,18,22,17],[19,3,18,14,0,16,15],[3,19,14,18,16,0,15],[16,16,11,11,13,13,0]]
  decide +kernel
theorem cert7_424 : Certified 7 864 targets7 G7_424 := by
  apply below 15 [[0,419,415,315,398,398,404],[395,0,370,380,375,375,315],[135,114,0,120,93,93,99],[15,104,100,0,83,83,89],[86,87,61,71,0,66,72],[86,87,61,71,66,0,72],[80,15,55,65,60,60,0]]
  decide +kernel
theorem cert7_425 : Certified 7 864 targets7 G7_425 := by
  apply tagged 1 [[0,15,28,44,39,43,43],[1,0,13,29,24,28,28],[4,3,0,16,11,15,15],[20,19,16,0,11,7,7],[9,8,5,5,0,4,4],[15,14,11,3,6,0,4],[15,14,11,3,6,4,0]] [3, 5, 6, 4, 2, 1, 0] (4,true,864)
  decide +kernel
theorem cert7_426 : Certified 7 864 targets7 G7_426 := by
  apply below 29 [[0,654,794,493,757,792,738],[246,0,356,217,247,336,318],[394,364,0,365,305,214,250],[29,161,301,0,264,299,245],[233,131,181,204,0,143,161],[288,240,110,259,163,0,162],[162,150,74,133,109,90,0]]
  decide +kernel
theorem cert7_427 : Certified 7 864 targets7 G7_427 := by
  apply below 6 [[0,138,153,150,114,147,147],[62,0,75,52,56,69,69],[77,75,0,67,71,54,54],[50,28,43,0,44,37,37],[6,24,39,36,0,33,33],[35,33,18,25,29,0,24],[35,33,18,25,29,24,0]]
  decide +kernel
theorem cert7_428 : Certified 7 864 targets7 G7_428 := by
  apply below 12 [[0,368,268,204,356,356,308],[208,0,188,196,96,96,156],[92,172,0,80,160,160,112],[12,164,64,0,152,152,104],[139,39,119,127,0,54,87],[139,39,119,127,54,0,87],[52,60,32,40,48,48,0]]
  decide +kernel
theorem cert7_429 : Certified 7 864 targets7 G7_429 := by
  apply below 11 [[0,294,249,290,209,276,267],[162,0,155,92,151,106,137],[107,145,0,137,96,131,102],[110,44,99,0,99,66,77],[11,85,40,81,0,67,58],[68,30,65,38,57,0,51],[57,59,34,47,46,49,0]]
  decide +kernel
theorem cert7_430 : Certified 7 864 targets7 G7_430 := by
  apply below 10 [[0,265,240,255,255,250,210],[142,0,140,100,100,128,132],[112,135,0,125,125,98,102],[64,32,62,0,44,50,54],[64,32,62,44,0,50,54],[58,59,34,49,49,0,48],[10,55,30,45,45,40,0]]
  decide +kernel
theorem cert7_431 : Certified 7 864 targets7 G7_431 := by
  apply below 8 [[0,184,136,216,200,220,220],[68,0,60,68,88,90,90],[8,48,0,80,64,84,84],[72,40,64,0,56,40,40],[52,56,44,52,0,38,38],[77,63,69,41,43,0,36],[77,63,69,41,43,36,0]]
  decide +kernel
theorem cert7_432 : Certified 7 864 targets7 G7_432 := by
  apply below 33 [[0,768,843,850,796,627,812],[342,0,285,382,388,309,374],[297,165,0,187,253,264,209],[300,258,183,0,186,267,192],[234,252,237,174,0,201,186],[33,141,216,223,169,0,185],[188,176,131,118,124,155,0]]
  decide +kernel
theorem cert7_433 : Certified 7 864 targets7 G7_433 := by
  apply below 115 [[0,2820,2995,2860,2910,2910,2415],[1360,0,1055,1470,1410,1410,1245],[1075,595,0,965,795,795,960],[880,950,905,0,710,710,765],[698,658,503,478,0,506,583],[698,658,503,478,506,0,583],[115,405,580,445,495,495,0]]
  decide +kernel
theorem cert7_434 : Certified 7 864 targets7 G7_434 := by
  apply below 8 [[0,182,198,209,209,152,196],[78,0,96,97,97,70,74],[62,64,0,41,41,54,58],[76,68,44,0,40,68,52],[76,68,44,40,0,68,52],[8,30,46,57,57,0,44],[44,26,42,33,33,36,0]]
  decide +kernel
theorem cert7_435 : Certified 7 864 targets7 G7_435 := by
  apply below 57 [[0,1374,1499,1439,1437,1450,1197],[639,0,719,725,558,703,582],[536,491,0,336,389,358,479],[464,485,324,0,449,352,407],[345,201,260,332,0,277,288],[354,342,225,231,273,0,297],[57,177,302,242,240,253,0]]
  decide +kernel
theorem cert7_436 : Certified 7 864 targets7 G7_436 := by
  apply below 185 [[0,4765,4890,4905,4930,4930,4255],[2315,0,2525,1940,2445,2445,2130],[1590,1675,0,1575,1240,1240,1405],[1215,700,1185,0,985,985,1030],[1214,1179,824,959,0,888,1029],[1214,1179,824,959,888,0,1029],[185,510,635,650,675,675,0]]
  decide +kernel
theorem cert7_437 : Certified 7 864 targets7 G7_437 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_438 : Certified 7 864 targets7 G7_438 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_439 : Certified 7 864 targets7 G7_439 := by
  apply below 15 [[0,440,425,315,400,400,400],[440,0,315,425,400,400,400],[125,15,0,110,85,85,85],[15,125,110,0,85,85,85],[84,84,69,69,0,66,66],[84,84,69,69,66,0,66],[84,84,69,69,66,66,0]]
  decide +kernel
theorem cert7_440 : Certified 7 864 targets7 G7_440 := by
  apply below 5 [[0,144,137,137,137,139,115],[144,0,137,137,137,115,139],[31,31,0,24,24,26,26],[31,31,24,0,24,26,26],[31,31,24,24,0,26,26],[29,5,22,22,22,0,24],[5,29,22,22,22,24,0]]
  decide +kernel
theorem cert7_441 : Certified 7 864 targets7 G7_441 := by
  apply tagged 2 [[0,34,64,96,96,96,90],[2,0,30,62,62,62,56],[8,6,0,32,32,32,26],[30,28,22,0,9,9,12],[30,28,22,9,0,9,12],[30,28,22,9,9,0,12],[18,16,10,6,6,6,0]] [3, 4, 5, 6, 2, 1, 0] (4,false,933)
  decide +kernel
theorem cert7_442 : Certified 7 864 targets7 G7_442 := by
  apply below 3 [[0,75,57,96,96,96,87],[25,0,22,41,41,41,32],[3,18,0,39,39,39,30],[34,29,31,0,15,15,21],[34,29,31,15,0,15,21],[34,29,31,15,15,0,21],[13,8,10,9,9,9,0]]
  decide +kernel
theorem cert7_443 : Certified 7 864 targets7 G7_443 := by
  apply below 14 [[0,356,266,430,430,418,400],[124,0,110,174,174,142,164],[14,90,0,164,164,152,134],[145,121,131,0,70,83,85],[145,121,131,70,0,83,85],[102,58,88,52,52,0,62],[80,76,66,50,50,58,0]]
  decide +kernel
theorem cert7_444 : Certified 7 864 targets7 G7_444 := by
  apply below 52 [[0,1308,1504,1504,1092,1432,1420],[540,0,680,680,488,652,552],[531,475,0,286,479,335,367],[531,475,286,0,479,335,367],[52,216,412,412,0,340,328],[328,316,204,204,276,0,252],[252,152,172,172,200,188,0]]
  decide +kernel
theorem cert7_445 : Certified 7 864 targets7 G7_445 := by
  apply below 115 [[0,2940,3280,2415,3235,3130,3130],[1240,0,1440,1125,1175,1400,1400],[1120,980,0,1005,725,730,730],[115,525,865,0,820,715,715],[835,475,485,720,0,555,555],[698,668,458,583,523,0,506],[698,668,458,583,523,506,0]]
  decide +kernel
theorem cert7_446 : Certified 7 864 targets7 G7_446 := by
  apply below 185 [[0,4885,5340,5160,5160,4255,5145],[2195,0,2495,2435,2435,2010,2060],[1860,1705,0,1260,1260,1675,1365],[1224,1189,804,0,888,1039,969],[1224,1189,804,888,0,1039,969],[185,630,1085,905,905,0,890],[975,580,675,735,735,790,0]]
  decide +kernel
theorem cert7_447 : Certified 7 864 targets7 G7_447 := by
  apply below 20 [[0,535,570,555,555,555,460],[245,0,215,260,260,260,225],[150,85,0,105,105,105,130],[129,124,99,0,96,96,109],[129,124,99,96,0,96,109],[129,124,99,96,96,0,109],[20,75,110,95,95,95,0]]
  decide +kernel
theorem cert7_448 : Certified 7 864 targets7 G7_448 := by
  apply below 30 [[0,840,870,870,870,870,750],[395,0,420,420,420,355,365],[209,204,0,156,156,169,179],[209,204,156,0,156,169,179],[209,204,156,156,0,169,179],[170,100,130,130,130,0,140],[30,90,120,120,120,120,0]]
  decide +kernel
theorem cert7_449 : Certified 7 864 targets7 G7_449 := by
  apply discard [true,true,false,false,false,true,true]
  decide +kernel
theorem cert7_450 : Certified 7 864 targets7 G7_450 := by
  apply below 3 [[0,21,21,63,63,36,57],[15,0,24,54,54,27,48],[15,24,0,54,54,27,48],[65,62,62,0,16,53,26],[65,62,62,16,0,53,26],[12,9,9,27,27,0,21],[39,36,36,6,6,27,0]]
  decide +kernel
theorem cert7_451 : Certified 7 864 targets7 G7_451 := by
  apply below 4 [[0,32,32,76,72,72,56],[22,0,36,62,58,58,42],[22,36,0,62,58,58,42],[68,64,64,0,32,32,52],[45,41,41,13,0,18,29],[45,41,41,13,18,0,29],[16,12,12,20,16,16,0]]
  decide +kernel
theorem cert7_452 : Certified 7 864 targets7 G7_452 := by
  apply below 1 [[0,9,9,19,19,19,16],[6,0,10,15,15,15,12],[6,10,0,15,15,15,12],[11,10,10,0,5,5,7],[11,10,10,5,0,5,7],[11,10,10,5,5,0,7],[4,3,3,3,3,3,0]]
  decide +kernel
theorem cert7_453 : Certified 7 864 targets7 G7_453 := by
  apply discard [true,true,true,false,false,false,false]
  decide +kernel
theorem cert7_454 : Certified 7 864 targets7 G7_454 := by
  apply below 4 [[0,24,93,93,40,94,84],[24,0,93,93,40,94,84],[72,72,0,36,64,28,36],[72,72,36,0,64,28,36],[8,8,53,53,0,54,44],[62,62,17,17,54,0,26],[36,36,9,9,28,10,0]]
  decide +kernel
theorem cert7_455 : Certified 7 864 targets7 G7_455 := by
  apply below 4 [[0,69,69,70,36,36,60],[61,0,40,31,57,57,41],[61,40,0,31,57,57,41],[50,19,19,0,46,46,30],[14,43,43,44,0,20,34],[14,43,43,44,20,0,34],[20,9,9,10,16,16,0]]
  decide +kernel
theorem cert7_456 : Certified 7 864 targets7 G7_456 := by
  apply below 4 [[0,44,34,58,58,58,46],[44,0,34,58,58,58,46],[21,21,0,46,46,46,34],[41,41,42,0,22,22,32],[41,41,42,22,0,22,32],[41,41,42,22,22,0,32],[9,9,10,12,12,12,0]]
  decide +kernel
theorem cert7_457 : Certified 7 864 targets7 G7_457 := by
  apply below 1 [[0,6,16,16,15,15,10],[6,0,16,16,15,15,10],[14,14,0,9,8,8,12],[14,14,9,0,8,8,12],[9,9,4,4,0,6,7],[9,9,4,4,6,0,7],[2,2,6,6,5,5,0]]
  decide +kernel
theorem cert7_458 : Certified 7 864 targets7 G7_458 := by
  apply below 3 [[0,20,55,55,34,52,52],[20,0,55,55,34,52,52],[45,45,0,30,39,27,27],[45,45,30,0,39,27,27],[6,6,21,21,0,18,18],[24,24,9,9,18,0,12],[24,24,9,9,18,12,0]]
  decide +kernel
theorem cert7_459 : Certified 7 864 targets7 G7_459 := by
  apply below 11 [[0,99,143,88,88,132,132],[99,0,143,88,88,132,132],[154,154,0,143,143,88,88],[47,47,91,0,72,89,71],[47,47,91,72,0,71,89],[93,93,38,91,73,0,54],[93,93,38,73,91,54,0]]
  decide +kernel
theorem cert7_460 : Certified 7 864 targets7 G7_460 := by
  apply below 21 [[0,210,280,175,266,203,252],[210,0,280,175,266,203,252],[295,295,0,285,176,263,202],[100,100,195,0,191,158,157],[189,189,84,189,0,147,126],[72,72,117,102,93,0,99],[123,123,58,103,74,101,0]]
  decide +kernel
theorem cert7_461 : Certified 7 864 targets7 G7_461 := by
  apply below 19 [[0,304,304,171,171,285,285],[266,0,190,247,247,171,171],[266,190,0,247,247,171,171],[69,183,183,0,100,174,154],[69,183,183,100,0,154,174],[135,59,59,126,106,0,80],[135,59,59,106,126,80,0]]
  decide +kernel
theorem cert7_462 : Certified 7 864 targets7 G7_462 := by
  apply below 68 [[0,1067,1067,634,1026,726,972],[968,0,748,920,652,880,708],[968,748,0,920,652,880,708],[290,675,675,0,656,444,558],[514,239,239,488,0,404,342],[198,451,451,260,388,0,378],[348,183,183,278,230,282,0]]
  decide +kernel
theorem cert7_463 : Certified 7 864 targets7 G7_463 := by
  apply below 6 [[0,60,50,72,74,74,58],[60,0,50,72,74,74,58],[30,30,0,42,54,54,48],[48,48,38,0,32,32,46],[51,51,51,33,0,30,39],[51,51,51,33,30,0,39],[22,22,32,34,26,26,0]]
  decide +kernel
theorem cert7_464 : Certified 7 864 targets7 G7_464 := by
  apply below 20 [[0,220,178,268,268,254,222],[220,0,178,268,268,254,222],[108,108,0,200,200,164,176],[183,183,185,0,110,129,141],[183,183,185,110,0,129,141],[120,120,100,80,80,0,100],[64,64,88,68,68,76,0]]
  decide +kernel
theorem cert7_465 : Certified 7 864 targets7 G7_465 := by
  apply below 20 [[0,220,260,264,264,192,208],[220,0,260,264,264,192,208],[180,180,0,114,114,152,168],[187,187,117,0,110,181,153],[187,187,117,110,0,181,153],[72,72,112,138,138,0,104],[56,56,96,78,78,72,0]]
  decide +kernel
theorem cert7_466 : Certified 7 864 targets7 G7_466 := by
  apply below 16 [[0,192,226,226,165,217,187],[192,0,226,226,165,217,187],[158,158,0,96,155,111,129],[158,158,96,0,155,111,129],[63,63,121,121,0,100,94],[107,107,69,69,92,0,90],[41,41,51,51,50,54,0]]
  decide +kernel
theorem cert7_467 : Certified 7 864 targets7 G7_467 := by
  apply below 20 [[0,220,270,200,200,250,250],[220,0,270,200,200,250,250],[280,280,0,260,260,200,200],[75,75,125,0,110,105,105],[75,75,125,110,0,105,105],[124,124,64,104,104,0,88],[124,124,64,104,104,88,0]]
  decide +kernel
theorem cert7_468 : Certified 7 864 targets7 G7_468 := by
  apply below 10 [[0,155,155,110,110,145,145],[145,0,120,135,135,110,110],[145,120,0,135,135,110,110],[34,69,69,0,48,59,59],[34,69,69,48,0,59,59],[55,30,30,45,45,0,40],[55,30,30,45,45,40,0]]
  decide +kernel
theorem cert7_469 : Certified 7 864 targets7 G7_469 := by
  apply below 15 [[0,165,190,190,150,150,185],[165,0,190,190,150,150,185],[129,129,0,88,125,103,94],[129,129,88,0,103,125,94],[59,59,95,73,0,88,79],[59,59,73,95,88,0,79],[90,90,60,60,75,75,0]]
  decide +kernel
theorem cert7_470 : Certified 7 864 targets7 G7_470 := by
  apply below 69 [[0,828,943,943,920,759,759],[828,0,943,943,920,759,759],[653,653,0,432,469,620,548],[653,653,432,0,469,548,620],[460,460,299,299,0,391,391],[213,213,364,292,305,0,288],[213,213,292,364,305,288,0]]
  decide +kernel
theorem cert7_471 : Certified 7 864 targets7 G7_471 := by
  apply below 5 [[0,60,68,53,66,66,57],[60,0,68,53,66,66,57],[46,46,0,45,34,34,37],[21,21,35,0,29,29,32],[32,32,22,27,0,24,27],[32,32,22,27,24,0,27],[17,17,19,24,21,21,0]]
  decide +kernel
theorem cert7_472 : Certified 7 864 targets7 G7_472 := by
  apply below 220 [[0,2860,3200,3120,3120,2580,2700],[2860,0,3200,3120,3120,2580,2700],[2195,2195,0,1610,1610,2110,1840],[1547,1547,1042,0,1144,1332,1322],[1547,1547,1042,1144,0,1332,1322],[735,735,1270,1060,1060,0,1030],[615,615,760,810,810,790,0]]
  decide +kernel
theorem cert7_473 : Certified 7 864 targets7 G7_473 := by
  apply below 5 [[0,65,70,70,70,60,60],[65,0,70,70,70,60,60],[34,34,0,26,26,29,29],[34,34,26,0,26,29,29],[34,34,26,26,0,29,29],[18,18,23,23,23,0,26],[18,18,23,23,23,26,0]]
  decide +kernel
theorem cert7_474 : Certified 7 864 targets7 G7_474 := by
  apply below 5 [[0,70,75,75,75,65,65],[70,0,75,75,75,65,65],[37,37,0,28,28,32,32],[37,37,28,0,28,32,32],[37,37,28,28,0,32,32],[15,15,20,20,20,0,20],[15,15,20,20,20,20,0]]
  decide +kernel
theorem cert7_475 : Certified 7 864 targets7 G7_475 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_476 : Certified 7 864 targets7 G7_476 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_477 : Certified 7 864 targets7 G7_477 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_478 : Certified 7 864 targets7 G7_478 := by
  apply below 3 [[0,45,90,90,90,90,84],[3,0,45,45,45,45,39],[38,35,0,32,32,16,26],[38,35,32,0,16,32,26],[38,35,32,16,0,32,26],[38,35,16,32,32,0,26],[12,9,6,6,6,6,0]]
  decide +kernel
theorem cert7_479 : Certified 7 864 targets7 G7_479 := by
  apply below 3 [[0,45,108,108,96,84,102],[3,0,63,63,51,39,57],[52,49,0,16,36,40,26],[52,49,16,0,36,40,26],[32,29,28,28,0,20,22],[12,9,24,24,12,0,18],[26,23,6,6,10,14,0]]
  decide +kernel
theorem cert7_480 : Certified 7 864 targets7 G7_480 := by
  apply below 4 [[0,107,107,100,68,93,99],[58,0,24,50,54,52,40],[58,24,0,50,54,52,40],[44,43,43,0,40,29,35],[4,39,39,32,0,25,31],[24,32,32,16,20,0,24],[18,8,8,10,14,12,0]]
  decide +kernel
theorem cert7_481 : Certified 7 864 targets7 G7_481 := by
  apply below 5 [[0,130,130,85,120,120,130],[62,0,54,57,56,38,42],[62,54,0,57,38,56,42],[5,45,45,0,35,35,45],[33,37,19,28,0,36,28],[33,19,37,28,36,0,28],[35,15,15,30,20,20,0]]
  decide +kernel
theorem cert7_482 : Certified 7 864 targets7 G7_482 := by
  apply below 11 [[0,276,276,262,262,209,268],[140,0,132,134,90,129,108],[140,132,0,90,134,129,108],[82,90,46,0,88,71,70],[82,46,90,88,0,71,70],[11,67,67,53,53,0,59],[52,28,28,34,34,41,0]]
  decide +kernel
theorem cert7_483 : Certified 7 864 targets7 G7_483 := by
  apply below 4 [[0,120,120,68,96,96,112],[72,0,24,68,60,60,40],[72,24,0,68,60,60,40],[4,52,52,0,28,28,44],[21,33,33,17,0,18,25],[21,33,33,17,18,0,25],[32,8,8,28,20,20,0]]
  decide +kernel
theorem cert7_484 : Certified 7 864 targets7 G7_484 := by
  apply below 6 [[0,162,162,141,141,114,150],[98,0,40,89,89,92,68],[98,40,0,89,89,92,68],[39,51,51,0,30,33,39],[39,51,51,30,0,33,39],[6,48,48,27,27,0,36],[30,12,12,21,21,24,0]]
  decide +kernel
theorem cert7_485 : Certified 7 864 targets7 G7_485 := by
  apply below 8 [[0,208,196,190,190,152,204],[112,0,68,102,102,104,76],[64,32,0,64,64,56,48],[55,63,61,0,40,47,49],[55,63,61,40,0,47,49],[8,56,44,38,38,0,52],[56,24,32,36,36,48,0]]
  decide +kernel
theorem cert7_486 : Certified 7 864 targets7 G7_486 := by
  apply below 52 [[0,1368,1312,1284,1284,1092,1320],[744,0,472,708,708,692,568],[448,232,0,456,456,396,360],[399,447,435,0,286,347,355],[399,447,435,286,0,347,355],[52,276,220,192,192,0,228],[264,136,168,184,184,212,0]]
  decide +kernel
theorem cert7_487 : Certified 7 864 targets7 G7_487 := by
  apply below 4 [[0,100,100,100,100,104,84],[32,0,33,33,22,26,28],[32,33,0,22,33,26,28],[32,33,22,0,33,26,28],[32,22,33,33,0,26,28],[28,18,18,18,18,0,24],[4,16,16,16,16,20,0]]
  decide +kernel
theorem cert7_488 : Certified 7 864 targets7 G7_488 := by
  apply below 3 [[0,79,79,79,79,80,69],[26,0,27,27,18,22,23],[26,27,0,18,27,22,23],[26,27,18,0,27,22,23],[26,18,27,27,0,22,23],[16,11,11,11,11,0,13],[3,10,10,10,10,11,0]]
  decide +kernel
theorem cert7_489 : Certified 7 864 targets7 G7_489 := by
  apply below 1 [[0,12,12,12,12,6,10],[12,0,12,12,6,12,10],[12,12,0,6,12,12,10],[12,12,6,0,12,12,10],[12,6,12,12,0,12,10],[6,12,12,12,12,0,10],[2,2,2,2,2,2,0]]
  decide +kernel
theorem cert7_490 : Certified 7 864 targets7 G7_490 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_491 : Certified 7 864 targets7 G7_491 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_492 : Certified 7 864 targets7 G7_492 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_493 : Certified 7 864 targets7 G7_493 := by
  apply below 5 [[0,65,150,150,140,140,120],[5,0,85,85,75,75,55],[74,69,0,28,46,32,54],[74,69,28,0,32,46,54],[56,51,38,24,0,42,36],[56,51,24,38,42,0,36],[20,15,30,30,20,20,0]]
  decide +kernel
theorem cert7_494 : Certified 7 864 targets7 G7_494 := by
  apply below 11 [[0,165,354,342,337,344,308],[11,0,189,177,172,179,143],[158,147,0,68,111,86,114],[138,127,60,0,107,98,94],[127,116,97,101,0,71,83],[104,93,42,62,41,0,60],[44,33,46,34,29,36,0]]
  decide +kernel
theorem cert7_495 : Certified 7 864 targets7 G7_495 := by
  apply below 21 [[0,357,721,721,728,728,672],[21,0,364,364,371,371,315],[269,248,0,216,205,151,185],[269,248,216,0,151,205,185],[208,187,137,83,0,108,124],[208,187,83,137,108,0,124],[84,63,49,49,56,56,0]]
  decide +kernel
theorem cert7_496 : Certified 7 864 targets7 G7_496 := by
  apply below 15 [[0,96,162,114,228,228,198],[96,0,114,162,228,228,198],[126,78,0,144,162,162,132],[78,126,144,0,162,162,132],[220,220,190,190,0,80,130],[220,220,190,190,80,0,130],[90,90,60,60,30,30,0]]
  decide +kernel
theorem cert7_497 : Certified 7 864 targets7 G7_497 := by
  apply below 11 [[0,78,156,156,127,98,134],[66,0,132,132,121,110,110],[156,144,0,66,139,146,110],[156,144,66,0,139,146,110],[107,113,119,119,0,79,97],[46,70,94,94,47,0,72],[46,34,22,22,29,36,0]]
  decide +kernel
theorem cert7_498 : Certified 7 864 targets7 G7_498 := by
  apply below 21 [[0,140,287,287,294,294,238],[140,0,287,287,294,294,238],[253,253,0,240,227,167,211],[253,253,240,0,167,227,211],[186,186,153,93,0,120,144],[186,186,93,153,120,0,144],[42,42,49,49,56,56,0]]
  decide +kernel
theorem cert7_499 : Certified 7 864 targets7 G7_499 := by
  apply below 1 [[0,23,23,22,15,21,21],[12,0,6,10,11,10,8],[12,6,0,10,11,8,10],[10,9,9,0,9,7,7],[1,8,8,7,0,6,6],[6,6,4,4,5,0,6],[6,4,6,4,5,6,0]]
  decide +kernel
theorem cert7_500 : Certified 7 864 targets7 G7_500 := by
  apply below 14 [[0,364,364,350,238,336,336],[185,0,90,157,171,152,134],[185,90,0,157,171,134,152],[154,140,140,0,140,112,112],[14,126,126,112,0,98,98],[69,64,46,41,55,0,54],[69,46,64,41,55,54,0]]
  decide +kernel
theorem cert7_501 : Certified 7 864 targets7 G7_501 := by
  apply below 11 [[0,165,356,387,308,382,370],[11,0,191,222,143,217,205],[124,113,0,95,80,74,94],[173,162,113,0,129,75,79],[44,33,48,79,0,74,62],[130,119,54,37,86,0,52],[110,99,66,33,66,44,0]]
  decide +kernel
theorem cert7_502 : Certified 7 864 targets7 G7_502 := by
  apply below 7 [[0,119,259,245,252,224,252],[7,0,140,126,133,105,133],[107,100,0,76,53,79,59],[85,78,68,0,67,57,55],[72,65,25,47,0,44,36],[28,21,35,21,28,0,28],[60,53,19,23,24,32,0]]
  decide +kernel
theorem cert7_503 : Certified 7 864 targets7 G7_503 := by
  apply below 16 [[0,400,417,272,377,411,391],[176,0,161,160,121,155,135],[204,172,0,188,176,120,136],[16,128,145,0,105,139,119],[100,68,112,84,0,88,104],[138,106,60,122,92,0,88],[86,54,44,70,76,56,0]]
  decide +kernel
theorem cert7_504 : Certified 7 864 targets7 G7_504 := by
  apply below 26 [[0,753,728,494,745,695,709],[357,0,305,331,212,302,256],[312,285,0,286,277,227,241],[26,259,234,0,251,201,215],[245,108,193,219,0,170,164],[135,138,83,109,110,0,114],[121,64,69,95,76,86,0]]
  decide +kernel
theorem cert7_505 : Certified 7 864 targets7 G7_505 := by
  apply below 21 [[0,224,240,128,211,214,166],[224,0,128,240,211,214,166],[240,128,0,224,211,166,214],[128,240,224,0,211,166,214],[189,189,189,189,0,147,147],[138,138,90,90,93,0,144],[90,90,138,138,93,144,0]]
  decide +kernel
theorem cert7_506 : Certified 7 864 targets7 G7_506 := by
  apply below 13 [[0,156,162,84,146,142,124],[156,0,84,162,146,142,124],[162,84,0,156,146,124,142],[84,162,156,0,146,124,142],[130,130,130,130,0,104,104],[62,62,44,44,40,0,54],[44,44,62,62,40,54,0]]
  decide +kernel
theorem cert7_507 : Certified 7 864 targets7 G7_507 := by
  apply below 43 [[0,302,495,569,386,534,518],[274,0,481,501,462,502,414],[423,437,0,434,323,417,365],[529,489,466,0,483,325,363],[190,294,199,327,0,256,312],[330,326,285,161,248,0,236],[238,162,157,123,228,160,0]]
  decide +kernel
theorem cert7_508 : Certified 7 864 targets7 G7_508 := by
  apply below 73 [[0,534,1025,924,982,780,922],[506,0,951,910,948,866,808],[955,909,0,859,597,855,717],[796,810,801,0,778,636,678],[618,612,303,542,0,478,460],[260,374,405,244,322,0,342],[318,232,183,202,220,258,0]]
  decide +kernel
theorem cert7_509 : Certified 7 864 targets7 G7_509 := by
  apply below 17 [[0,192,192,139,183,183,167],[200,0,204,199,207,139,167],[200,204,0,199,139,207,167],[81,133,133,0,104,104,128],[125,141,73,104,0,136,112],[125,73,141,104,136,0,112],[53,45,45,72,56,56,0]]
  decide +kernel
theorem cert7_510 : Certified 7 864 targets7 G7_510 := by
  apply below 135 [[0,1782,1731,1793,1199,1691,1501],[1782,0,1731,1199,1793,1691,1501],[1635,1635,0,1580,1580,1280,1420],[1221,627,1104,0,1188,954,984],[627,1221,1104,1188,0,954,984],[795,795,480,630,630,0,690],[325,325,340,380,380,410,0]]
  decide +kernel
theorem cert7_511 : Certified 7 864 targets7 G7_511 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_512 : Certified 7 864 targets7 G7_512 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_513 : Certified 7 864 targets7 G7_513 := by
  apply below 12 [[0,204,424,440,430,430,384],[12,0,220,236,226,226,180],[152,140,0,88,114,114,104],[136,124,56,0,62,62,88],[119,107,75,55,0,54,71],[119,107,75,55,54,0,71],[48,36,40,56,46,46,0]]
  decide +kernel
theorem cert7_514 : Certified 7 864 targets7 G7_514 := by
  apply below 10 [[0,190,386,391,391,392,360],[10,0,196,201,201,202,170],[134,124,0,105,105,86,94],[104,94,70,0,50,56,64],[104,94,70,50,0,56,64],[88,78,34,39,39,0,48],[40,30,26,31,31,32,0]]
  decide +kernel
theorem cert7_515 : Certified 7 864 targets7 G7_515 := by
  apply below 3 [[0,80,80,16,53,74,26],[80,0,16,80,53,26,74],[80,16,0,80,53,26,74],[16,80,80,0,53,74,26],[27,27,27,27,0,21,21],[54,6,6,54,27,0,48],[6,54,54,6,27,48,0]]
  decide +kernel
theorem cert7_516 : Certified 7 864 targets7 G7_516 := by
  apply below 1 [[0,18,18,6,14,16,10],[18,0,6,18,14,10,16],[18,6,0,18,14,10,16],[6,18,18,0,14,16,10],[10,10,10,10,0,8,8],[8,2,2,8,4,0,6],[2,8,8,2,4,6,0]]
  decide +kernel
theorem cert7_517 : Certified 7 864 targets7 G7_517 := by
  apply below 11 [[0,66,189,158,184,172,110],[66,0,189,158,184,172,110],[177,177,0,131,85,91,155],[118,118,103,0,80,104,96],[128,128,41,64,0,60,106],[104,104,35,76,48,0,82],[22,22,79,48,74,62,0]]
  decide +kernel
theorem cert7_518 : Certified 7 864 targets7 G7_518 := by
  apply below 21 [[0,140,343,301,322,322,238],[140,0,343,301,322,322,238],[317,317,0,258,179,199,275],[239,239,222,0,221,181,197],[198,198,81,159,0,120,156],[158,158,61,79,80,0,116],[42,42,105,63,84,84,0]]
  decide +kernel
theorem cert7_519 : Certified 7 864 targets7 G7_519 := by
  apply below 6 [[0,40,88,96,91,91,68],[40,0,88,96,91,91,68],[72,72,0,48,63,63,60],[64,64,32,0,35,35,52],[54,54,42,30,0,30,42],[54,54,42,30,30,0,42],[12,12,20,28,23,23,0]]
  decide +kernel
theorem cert7_520 : Certified 7 864 targets7 G7_520 := by
  apply below 60 [[0,440,916,946,946,952,760],[440,0,916,946,946,952,760],[756,756,0,690,690,564,636],[561,561,465,0,330,369,441],[561,561,465,330,0,369,441],[456,456,228,258,258,0,336],[120,120,156,186,186,192,0]]
  decide +kernel
theorem cert7_521 : Certified 7 864 targets7 G7_521 := by
  apply below 2 [[0,56,38,57,57,54,54],[24,0,22,21,21,18,18],[2,18,0,19,19,16,16],[18,14,16,0,10,12,12],[18,14,16,10,0,12,12],[11,7,9,8,8,0,10],[11,7,9,8,8,10,0]]
  decide +kernel
theorem cert7_522 : Certified 7 864 targets7 G7_522 := by
  apply below 12 [[0,372,252,378,378,360,360],[156,0,144,138,138,120,120],[12,120,0,126,126,108,108],[117,93,105,0,66,81,81],[117,93,105,66,0,81,81],[58,34,46,40,40,0,44],[58,34,46,40,40,44,0]]
  decide +kernel
theorem cert7_523 : Certified 7 864 targets7 G7_523 := by
  apply below 22 [[0,160,278,289,289,276,236],[160,0,278,289,289,236,276],[242,242,0,231,231,198,198],[176,176,154,0,110,132,132],[176,176,154,110,0,132,132],[124,84,82,93,93,0,120],[84,124,82,93,93,120,0]]
  decide +kernel
theorem cert7_524 : Certified 7 864 targets7 G7_524 := by
  apply below 68 [[0,528,944,978,978,920,832],[528,0,944,978,978,832,920],[816,816,0,782,782,680,680],[595,595,527,0,374,459,459],[595,595,527,374,0,459,459],[312,224,200,234,234,0,264],[224,312,200,234,234,264,0]]
  decide +kernel
theorem cert7_525 : Certified 7 864 targets7 G7_525 := by
  apply below 85 [[0,1200,1042,1123,723,1107,807],[1200,0,1042,723,1123,807,1107],[918,918,0,901,901,765,765],[737,337,639,0,700,504,604],[337,737,639,700,0,604,504],[553,253,335,336,436,0,500],[253,553,335,436,336,500,0]]
  decide +kernel
theorem cert7_526 : Certified 7 864 targets7 G7_526 := by
  apply below 135 [[0,1980,1773,1887,1227,1803,1473],[1980,0,1773,1227,1887,1473,1803],[1593,1593,0,1566,1566,1350,1350],[1259,599,1118,0,1210,928,1038],[599,1259,1118,1210,0,1038,928],[683,353,410,436,546,0,550],[353,683,410,546,436,550,0]]
  decide +kernel
theorem cert7_527 : Certified 7 864 targets7 G7_527 := by
  apply below 84 [[0,1104,764,1146,1146,1124,916],[1008,0,980,966,966,812,868],[380,692,0,734,734,624,592],[735,651,707,0,462,539,595],[735,651,707,462,0,539,595],[548,332,432,374,374,0,496],[228,276,288,318,318,384,0]]
  decide +kernel
theorem cert7_528 : Certified 7 864 targets7 G7_528 := by
  apply below 62 [[0,878,606,909,909,874,758],[802,0,784,775,775,668,696],[306,560,0,591,591,508,488],[585,527,567,0,372,451,479],[585,527,567,372,0,451,479],[326,196,260,227,227,0,268],[154,168,184,199,199,212,0]]
  decide +kernel
theorem cert7_529 : Certified 7 864 targets7 G7_529 := by
  apply below 10 [[0,125,125,125,125,110,110],[85,0,90,90,60,75,75],[85,90,0,60,90,75,75],[85,90,60,0,90,75,75],[85,60,90,90,0,75,75],[34,39,39,39,39,0,48],[34,39,39,39,39,48,0]]
  decide +kernel
theorem cert7_530 : Certified 7 864 targets7 G7_530 := by
  apply below 28 [[0,378,378,378,378,336,336],[259,0,273,273,182,231,231],[259,273,0,182,273,231,231],[259,273,182,0,273,231,231],[259,182,273,273,0,231,231],[80,94,94,94,94,0,104],[80,94,94,94,94,104,0]]
  decide +kernel
theorem cert7_531 : Certified 7 864 targets7 G7_531 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_532 : Certified 7 864 targets7 G7_532 := by
  apply below 7 [[0,175,168,168,105,147,147],[105,0,49,49,98,84,84],[88,39,0,64,81,75,59],[88,39,64,0,81,59,75],[7,70,63,63,0,42,42],[37,44,45,29,30,0,32],[37,44,29,45,30,32,0]]
  decide +kernel
theorem cert7_533 : Certified 7 864 targets7 G7_533 := by
  apply below 35 [[0,784,784,756,742,742,595],[404,0,360,278,372,282,369],[404,360,0,278,282,372,369],[252,154,154,0,238,238,217],[230,240,150,230,0,180,195],[230,150,240,230,180,0,195],[35,189,189,161,147,147,0]]
  decide +kernel
theorem cert7_534 : Certified 7 864 targets7 G7_534 := by
  apply below 8 [[0,188,188,172,172,168,136],[109,0,54,92,74,97,101],[109,54,0,74,92,97,101],[53,52,34,0,54,41,45],[53,34,52,54,0,41,45],[48,56,56,40,40,0,40],[8,52,52,36,36,32,0]]
  decide +kernel
theorem cert7_535 : Certified 7 864 targets7 G7_535 := by
  apply below 33 [[0,781,748,748,737,737,627],[429,0,297,297,396,396,396],[252,153,0,240,249,189,219],[252,153,240,0,189,249,219],[233,244,241,181,0,180,200],[233,244,181,241,180,0,200],[33,154,121,121,110,110,0]]
  decide +kernel
theorem cert7_536 : Certified 7 864 targets7 G7_536 := by
  apply below 1 [[0,24,24,24,24,24,21],[8,0,8,8,6,6,7],[8,8,0,6,8,6,7],[8,8,6,0,6,8,7],[8,6,8,6,0,8,7],[8,6,6,8,8,0,7],[1,3,3,3,3,3,0]]
  decide +kernel
theorem cert7_537 : Certified 7 864 targets7 G7_537 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_538 : Certified 7 864 targets7 G7_538 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_539 : Certified 7 864 targets7 G7_539 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_540 : Certified 7 864 targets7 G7_540 := by
  apply below 11 [[0,165,385,385,308,363,363],[11,0,220,220,143,198,198],[175,164,0,64,131,106,90],[175,164,64,0,131,90,106],[44,33,77,77,0,55,55],[101,90,54,38,57,0,48],[101,90,38,54,57,48,0]]
  decide +kernel
theorem cert7_541 : Certified 7 864 targets7 G7_541 := by
  apply below 29 [[0,801,784,493,760,683,709],[441,0,199,412,265,368,340],[404,179,0,375,300,349,285],[29,308,291,0,267,190,216],[248,113,168,219,0,157,165],[163,208,209,134,149,0,152],[137,128,93,108,105,100,0]]
  decide +kernel
theorem cert7_542 : Certified 7 864 targets7 G7_542 := by
  apply below 28 [[0,735,735,658,532,679,679],[415,0,200,373,387,344,304],[415,200,0,373,387,304,344],[182,217,217,0,154,161,161],[28,203,203,126,0,147,147],[151,136,96,109,123,0,120],[151,96,136,109,123,120,0]]
  decide +kernel
theorem cert7_543 : Certified 7 864 targets7 G7_543 := by
  apply below 15 [[0,392,399,255,401,353,367],[184,0,151,169,117,123,155],[195,155,0,180,110,170,130],[15,137,144,0,146,98,112],[148,72,61,133,0,114,92],[88,66,109,73,102,0,86],[74,70,41,59,52,58,0]]
  decide +kernel
theorem cert7_544 : Certified 7 864 targets7 G7_544 := by
  apply below 61 [[0,1524,1535,1444,1159,1482,1466],[756,0,691,520,695,578,682],[765,689,0,709,704,547,551],[436,280,471,0,375,438,382],[61,365,376,285,0,323,307],[358,222,193,322,297,0,264],[334,318,189,258,273,256,0]]
  decide +kernel
theorem cert7_545 : Certified 7 864 targets7 G7_545 := by
  apply below 35 [[0,915,595,839,921,841,902],[435,0,400,284,276,376,347],[35,320,0,244,326,246,307],[223,148,188,0,226,236,189],[321,156,286,242,0,190,179],[221,236,186,232,170,0,169],[286,211,251,189,163,173,0]]
  decide +kernel
theorem cert7_546 : Certified 7 864 targets7 G7_546 := by
  apply below 69 [[0,1734,1659,1725,1638,1311,1671],[866,0,585,751,804,797,657],[521,315,0,406,519,452,492],[575,469,394,0,373,506,406],[482,516,501,367,0,413,393],[69,423,348,414,327,0,360],[389,243,348,274,267,320,0]]
  decide +kernel
theorem cert7_547 : Certified 7 864 targets7 G7_547 := by
  apply below 33 [[0,851,845,791,789,627,796],[449,0,294,300,398,416,385],[305,156,0,246,194,272,211],[239,150,234,0,248,206,205],[231,242,176,242,0,198,187],[33,224,218,164,162,0,169],[174,165,129,135,123,141,0]]
  decide +kernel
theorem cert7_548 : Certified 7 864 targets7 G7_548 := by
  apply below 115 [[0,3005,2880,2845,2900,2875,2415],[1593,0,1085,1490,1215,1432,1478],[948,565,0,955,900,787,833],[873,930,915,0,715,712,758],[708,435,640,495,0,547,593],[667,636,511,476,531,0,552],[115,590,465,430,485,460,0]]
  decide +kernel
theorem cert7_549 : Certified 7 864 targets7 G7_549 := by
  apply below 5 [[0,145,85,140,140,120,120],[80,0,75,40,40,65,65],[5,60,0,55,55,35,35],[52,17,47,0,24,40,34],[52,17,47,24,0,34,40],[27,37,22,35,29,0,24],[27,37,22,29,35,24,0]]
  decide +kernel
theorem cert7_550 : Certified 7 864 targets7 G7_550 := by
  apply below 16 [[0,421,415,381,376,304,395],[229,0,134,200,205,213,154],[155,66,0,106,131,139,100],[109,120,94,0,85,93,114],[104,125,119,85,0,88,99],[16,117,111,77,72,0,91],[95,46,60,86,71,79,0]]
  decide +kernel
theorem cert7_551 : Certified 7 864 targets7 G7_551 := by
  apply below 57 [[0,1501,1406,1406,1444,1444,1197],[798,0,741,741,570,570,741],[431,469,0,330,445,379,374],[431,469,330,0,379,445,374],[360,189,336,270,0,264,303],[360,189,270,336,264,0,303],[57,304,209,209,247,247,0]]
  decide +kernel
theorem cert7_552 : Certified 7 864 targets7 G7_552 := by
  apply below 15 [[0,384,384,366,357,357,285],[136,0,80,82,113,93,121],[136,80,0,82,93,113,121],[114,78,78,0,111,111,99],[103,107,87,109,0,80,88],[103,87,107,109,80,0,88],[15,99,99,81,72,72,0]]
  decide +kernel
theorem cert7_553 : Certified 7 864 targets7 G7_553 := by
  apply below 65 [[0,1696,1621,1632,1607,1640,1365],[603,0,420,387,527,428,538],[513,405,0,517,382,503,448],[524,372,517,0,525,404,459],[494,507,377,520,0,429,429],[395,276,366,267,297,0,330],[65,331,256,267,242,275,0]]
  decide +kernel
theorem cert7_554 : Certified 7 864 targets7 G7_554 := by
  apply below 209 [[0,5491,5491,5510,5548,5548,4807],[1781,0,1320,1819,1761,1497,1572],[1781,1320,0,1819,1497,1761,1572],[1786,1805,1805,0,1406,1406,1577],[1364,1287,1023,946,0,1056,1155],[1364,1023,1287,946,1056,0,1155],[209,684,684,703,741,741,0]]
  decide +kernel
theorem cert7_555 : Certified 7 864 targets7 G7_555 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_556 : Certified 7 864 targets7 G7_556 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_557 : Certified 7 864 targets7 G7_557 := by
  apply below 9 [[0,261,261,171,261,243,243],[119,0,100,110,80,102,82],[119,100,0,110,80,82,102],[9,90,90,0,90,72,72],[69,30,30,60,0,42,42],[47,48,28,38,38,0,40],[47,28,48,38,38,40,0]]
  decide +kernel
theorem cert7_558 : Certified 7 864 targets7 G7_558 := by
  apply below 99 [[0,2745,2745,2079,2628,2628,2664],[1325,0,1210,1226,1203,961,1019],[1325,1210,0,1226,961,1203,1019],[99,666,666,0,549,549,585],[584,579,337,485,0,484,476],[584,337,579,485,484,0,476],[504,279,279,405,360,360,0]]
  decide +kernel
theorem cert7_559 : Certified 7 864 targets7 G7_559 := by
  apply below 21 [[0,357,840,672,833,791,805],[21,0,483,315,476,434,448],[348,327,0,264,155,221,181],[84,63,168,0,161,119,133],[265,244,79,181,0,120,116],[199,178,121,115,96,0,104],[185,164,53,101,64,76,0]]
  decide +kernel
theorem cert7_560 : Certified 7 864 targets7 G7_560 := by
  apply below 55 [[0,1639,1045,1641,1443,1592,1527],[781,0,726,442,684,613,548],[55,594,0,596,398,547,482],[579,238,524,0,462,331,366],[337,436,282,418,0,309,344],[488,367,433,289,311,0,335],[253,132,198,154,176,165,0]]
  decide +kernel
theorem cert7_561 : Certified 7 864 targets7 G7_561 := by
  apply below 61 [[0,1782,1159,1619,1748,1675,1767],[818,0,757,717,666,553,545],[61,623,0,460,589,516,608],[401,463,340,0,329,436,368],[532,414,471,331,0,367,339],[345,187,284,324,253,0,252],[453,195,392,272,241,268,0]]
  decide +kernel
theorem cert7_562 : Certified 7 864 targets7 G7_562 := by
  apply below 111 [[0,3097,2908,3071,2331,2983,2989],[1501,0,1395,1316,1390,1074,1146],[832,915,0,647,721,867,741],[999,840,651,0,888,726,732],[111,766,577,740,0,652,658],[691,378,651,506,580,0,534],[553,306,381,368,442,390,0]]
  decide +kernel
theorem cert7_563 : Certified 7 864 targets7 G7_563 := by
  apply below 55 [[0,1720,1045,1682,1457,1648,1513],[880,0,825,462,737,528,693],[55,675,0,637,412,603,468],[598,218,543,0,475,326,391],[323,443,268,425,0,351,316],[432,152,377,194,269,0,265],[267,287,212,229,204,235,0]]
  decide +kernel
theorem cert7_564 : Certified 7 864 targets7 G7_564 := by
  apply below 52 [[0,1506,1490,1352,1092,1390,1418],[793,0,468,715,741,676,572],[545,236,0,467,493,384,368],[364,440,424,0,312,324,352],[52,414,398,260,0,298,326],[293,292,232,215,241,0,248],[265,132,160,187,213,192,0]]
  decide +kernel
theorem cert7_565 : Certified 7 864 targets7 G7_565 := by
  apply below 57 [[0,1632,1497,1197,1605,1545,1518],[832,0,745,775,567,573,722],[417,465,0,360,372,444,351],[57,435,300,0,408,348,321],[430,192,277,373,0,270,287],[358,186,337,301,258,0,281],[319,323,232,262,263,269,0]]
  decide +kernel
theorem cert7_566 : Certified 7 864 targets7 G7_566 := by
  apply below 185 [[0,5322,5007,5132,5069,4255,5142],[2742,0,2565,1970,2483,2557,2100],[1497,1635,0,1565,1238,1312,1335],[1252,670,1195,0,993,1067,970],[1147,1141,826,951,0,962,961],[185,1067,752,877,814,0,887],[1002,540,705,710,743,817,0]]
  decide +kernel
theorem cert7_567 : Certified 7 864 targets7 G7_567 := by
  apply below 33 [[0,627,891,891,979,979,968],[33,0,264,264,352,352,341],[219,186,0,240,238,178,197],[219,186,240,0,178,238,197],[321,288,252,192,0,180,189],[321,288,192,252,180,0,189],[242,209,143,143,121,121,0]]
  decide +kernel
theorem cert7_568 : Certified 7 864 targets7 G7_568 := by
  apply below 11 [[0,311,311,291,291,231,298],[107,0,66,90,68,96,75],[107,66,0,68,90,96,75],[83,86,64,0,88,72,73],[83,64,86,88,0,72,73],[11,80,80,60,60,0,67],[54,35,35,37,37,43,0]]
  decide +kernel
theorem cert7_569 : Certified 7 864 targets7 G7_569 := by
  apply below 65 [[0,1740,1836,1711,1365,1824,1749],[515,0,371,521,450,414,504],[628,388,0,535,563,406,441],[478,513,510,0,413,421,401],[65,375,471,346,0,459,384],[475,290,265,305,410,0,310],[385,365,285,270,320,295,0]]
  decide +kernel
theorem cert7_570 : Certified 7 864 targets7 G7_570 := by
  apply below 209 [[0,5982,5740,5671,5775,4807,5804],[2082,0,1342,1849,1521,1873,1526],[1796,1298,0,1827,1763,1587,1504],[1697,1775,1797,0,1400,1488,1501],[1353,999,1285,952,0,1144,1085],[209,1175,933,864,968,0,997],[1108,730,752,779,811,899,0]]
  decide +kernel
theorem cert7_571 : Certified 7 864 targets7 G7_571 := by
  apply below 56 [[0,1533,1533,1596,1547,1547,1288],[471,0,480,387,470,374,415],[471,480,0,387,374,470,415],[420,273,273,0,287,287,364],[361,346,250,277,0,288,305],[361,250,346,277,288,0,305],[56,245,245,308,259,259,0]]
  decide +kernel
theorem cert7_572 : Certified 7 864 targets7 G7_572 := by
  apply below 168 [[0,4809,4809,4851,4851,4872,4200],[1522,0,1560,1524,1212,1298,1354],[1522,1560,0,1212,1524,1298,1354],[1168,1128,816,0,936,944,1000],[1168,816,1128,936,0,944,1000],[952,665,665,707,707,0,784],[168,609,609,651,651,672,0]]
  decide +kernel
theorem cert7_573 : Certified 7 864 targets7 G7_573 := by
  apply below 7 [[0,72,72,55,75,75,57],[72,0,72,55,75,57,75],[72,72,0,55,57,75,75],[35,35,35,0,56,56,56],[51,51,33,52,0,36,36],[51,33,51,52,36,0,36],[33,51,51,52,36,36,0]]
  decide +kernel
theorem cert7_574 : Certified 7 864 targets7 G7_574 := by
  apply below 91 [[0,1040,1031,1035,775,863,1017],[1040,0,1031,775,1035,863,1017],[1029,1029,0,1064,1064,812,826],[705,445,736,0,520,708,582],[445,705,736,520,0,708,582],[357,357,308,532,532,0,434],[483,483,294,378,378,406,0]]
  decide +kernel
theorem cert7_575 : Certified 7 864 targets7 G7_575 := by
  apply below 153 [[0,1917,1917,1395,1863,1863,1665],[1889,0,1870,1898,1860,1486,1574],[1889,1870,0,1898,1486,1860,1574],[783,1314,1314,0,1062,1062,1260],[887,912,538,698,0,748,770],[887,538,912,698,748,0,770],[513,450,450,720,594,594,0]]
  decide +kernel
theorem cert7_576 : Certified 7 864 targets7 G7_576 := by
  apply below 9 [[0,120,120,118,118,94,104],[120,0,120,118,94,118,104],[120,120,0,94,118,118,104],[58,58,34,0,48,48,50],[58,34,58,48,0,48,50],[34,58,58,48,48,0,50],[24,24,24,30,30,30,0]]
  decide +kernel
theorem cert7_577 : Certified 7 864 targets7 G7_577 := by
  apply below 1 [[0,10,10,12,12,6,6],[10,0,12,10,6,12,6],[10,12,0,6,10,6,12],[12,10,6,0,6,10,12],[12,6,10,6,0,12,10],[6,12,6,10,12,0,10],[6,6,12,12,10,10,0]]
  decide +kernel
theorem cert7_578 : Certified 7 864 targets7 G7_578 := by
  apply below 19 [[0,133,133,266,266,228,228],[107,0,176,213,229,207,159],[107,176,0,229,213,159,207],[246,219,235,0,112,186,154],[246,235,219,112,0,154,186],[124,129,81,102,70,0,96],[124,81,129,70,102,96,0]]
  decide +kernel
theorem cert7_579 : Certified 7 864 targets7 G7_579 := by
  apply below 20 [[0,288,281,137,255,183,234],[288,0,137,281,183,255,234],[268,124,0,252,208,244,196],[124,268,252,0,244,208,196],[150,78,116,152,0,108,114],[78,150,152,116,108,0,114],[90,90,65,65,75,75,0]]
  decide +kernel
theorem cert7_580 : Certified 7 864 targets7 G7_580 := by
  apply below 17 [[0,112,190,126,243,218,234],[112,0,126,190,243,234,218],[162,98,0,192,181,188,140],[98,162,192,0,181,140,188],[221,221,187,187,0,119,119],[134,150,132,84,57,0,80],[150,134,84,132,57,80,0]]
  decide +kernel
theorem cert7_581 : Certified 7 864 targets7 G7_581 := by
  apply below 41 [[0,284,507,564,372,560,486],[256,0,511,496,430,510,400],[447,479,0,417,333,323,429],[516,476,429,0,474,302,354],[168,254,189,318,0,296,258],[376,354,199,166,316,0,250],[198,140,201,114,174,146,0]]
  decide +kernel
theorem cert7_582 : Certified 7 864 targets7 G7_582 := by
  apply below 37 [[0,289,303,593,504,580,532],[233,0,392,520,359,489,477],[219,364,0,452,435,457,373],[505,488,448,0,397,275,317],[252,163,267,233,0,184,208],[356,321,317,139,212,0,204],[224,225,149,97,152,120,0]]
  decide +kernel
theorem cert7_583 : Certified 7 864 targets7 G7_583 := by
  apply below 19 [[0,148,294,194,292,267,258],[127,0,256,216,259,249,215],[261,244,0,240,153,213,189],[81,124,160,0,153,113,129],[188,176,82,162,0,115,126],[148,151,127,107,100,0,116],[82,60,46,66,54,59,0]]
  decide +kernel
theorem cert7_584 : Certified 7 864 targets7 G7_584 := by
  apply below 13 [[0,90,153,171,154,118,162],[90,0,171,153,118,154,162],[141,159,0,144,151,97,111],[159,141,144,0,97,151,111],[98,62,107,53,0,108,80],[62,98,53,107,108,0,80],[78,78,39,39,52,52,0]]
  decide +kernel
theorem cert7_585 : Certified 7 864 targets7 G7_585 := by
  apply below 79 [[0,903,1048,697,725,987,951],[877,0,965,634,962,984,788],[1032,975,0,1009,897,639,783],[403,366,731,0,648,730,574],[375,638,563,592,0,442,526],[673,696,341,710,478,0,524],[349,212,197,266,274,236,0]]
  decide +kernel
theorem cert7_586 : Certified 7 864 targets7 G7_586 := by
  apply below 72 [[0,968,984,632,872,960,808],[968,0,632,984,960,872,808],[699,347,0,704,647,471,550],[347,699,704,0,471,647,550],[536,624,596,420,0,440,508],[624,536,420,596,440,0,508],[171,171,198,198,207,207,0]]
  decide +kernel
theorem cert7_587 : Certified 7 864 targets7 G7_587 := by
  apply below 15 [[0,108,198,210,186,162,204],[108,0,210,198,162,186,204],[178,190,0,168,172,136,134],[190,178,168,0,136,172,134],[78,54,84,48,0,72,66],[54,78,48,84,72,0,66],[100,100,50,50,70,70,0]]
  decide +kernel
theorem cert7_588 : Certified 7 864 targets7 G7_588 := by
  apply below 51 [[0,527,527,408,408,544,544],[535,0,594,565,403,521,413],[535,594,0,403,565,413,521],[240,389,227,0,378,352,298],[240,227,389,378,0,298,352],[356,325,217,332,278,0,270],[356,217,325,278,332,270,0]]
  decide +kernel
theorem cert7_589 : Certified 7 864 targets7 G7_589 := by
  apply below 93 [[0,1140,1066,1031,791,1063,883],[1140,0,1066,791,1031,883,1063],[1054,1054,0,1085,1085,837,837],[669,429,735,0,540,672,612],[429,669,735,540,0,612,672],[517,337,303,488,428,0,420],[337,517,303,428,488,420,0]]
  decide +kernel
theorem cert7_590 : Certified 7 864 targets7 G7_590 := by
  apply below 89 [[0,1039,1175,789,813,1111,1061],[981,0,1016,750,1034,852,1002],[1125,1024,0,1074,998,796,806],[431,450,766,0,684,722,632],[407,686,642,636,0,558,548],[549,348,284,518,402,0,390],[479,478,274,408,372,370,0]]
  decide +kernel
theorem cert7_591 : Certified 7 864 targets7 G7_591 := by
  apply below 151 [[0,1912,2071,1431,1589,1907,1933],[1828,0,1853,1895,1459,1843,1561],[1999,1865,0,1824,1872,1464,1556],[747,1295,1212,0,1192,1026,1096],[589,543,944,876,0,802,784],[887,907,516,690,782,0,730],[729,441,424,576,580,546,0]]
  decide +kernel
theorem cert7_592 : Certified 7 864 targets7 G7_592 := by
  apply below 52 [[0,600,601,441,566,606,495],[600,0,441,601,606,566,495],[409,249,0,320,395,315,394],[249,409,320,0,315,395,394],[354,394,375,295,0,280,309],[394,354,295,375,280,0,309],[195,195,286,286,221,221,0]]
  decide +kernel
theorem cert7_593 : Certified 7 864 targets7 G7_593 := by
  apply below 86 [[0,1086,781,1024,1094,1061,939],[1070,0,1081,1082,1020,833,887],[440,756,0,562,720,632,708],[648,722,527,0,510,675,597],[710,652,677,502,0,561,571],[512,300,424,502,396,0,428],[282,246,392,316,298,320,0]]
  decide +kernel
theorem cert7_594 : Certified 7 864 targets7 G7_594 := by
  apply below 136 [[0,1824,1748,1844,1801,1417,1575],[1824,0,1844,1748,1417,1801,1575],[1132,1228,0,864,1157,965,1027],[1228,1132,864,0,965,1157,1027],[899,515,871,679,0,768,758],[515,899,679,871,768,0,758],[357,357,425,425,442,442,0]]
  decide +kernel
theorem cert7_595 : Certified 7 864 targets7 G7_595 := by
  apply below 4 [[0,68,147,143,143,142,128],[4,0,79,75,75,74,60],[60,56,0,32,32,40,44],[40,36,16,0,24,20,24],[40,36,16,24,0,20,24],[38,34,23,19,19,0,22],[16,12,19,15,15,14,0]]
  decide +kernel
theorem cert7_596 : Certified 7 864 targets7 G7_596 := by
  apply below 2 [[0,38,83,80,72,81,81],[2,0,45,42,34,43,43],[32,30,0,22,24,18,18],[20,18,13,0,12,11,11],[8,6,11,8,0,9,9],[18,16,6,8,10,0,8],[18,16,6,8,10,8,0]]
  decide +kernel
theorem cert7_597 : Certified 7 864 targets7 G7_597 := by
  apply below 61 [[0,1778,1159,1788,1755,1646,1648],[822,0,761,510,657,588,690],[61,619,0,629,596,487,489],[612,290,551,0,347,458,400],[545,403,484,313,0,371,353],[314,212,253,302,249,0,262],[312,310,251,240,227,258,0]]
  decide +kernel
theorem cert7_598 : Certified 7 864 targets7 G7_598 := by
  apply below 99 [[0,3179,2079,3133,3162,2942,2998],[1419,0,1320,1164,951,1215,1029],[99,1100,0,1054,1083,863,919],[937,728,838,0,601,623,657],[798,347,699,433,0,506,496],[534,567,435,411,462,0,474],[478,269,379,333,340,362,0]]
  decide +kernel
theorem cert7_599 : Certified 7 864 targets7 G7_599 := by
  apply below 23 [[0,158,278,210,270,300,283],[157,0,300,268,211,286,278],[253,276,0,184,253,184,230],[105,164,104,0,177,162,136],[162,104,170,174,0,120,121],[195,182,104,162,123,0,118],[167,163,139,125,113,107,0]]
  decide +kernel
theorem cert7_600 : Certified 7 864 targets7 G7_600 := by
  apply below 85 [[0,611,1143,1197,1141,919,1052],[609,0,1192,1166,1130,1048,921],[1037,1088,0,714,918,816,969],[783,754,406,0,484,642,555],[679,670,562,436,0,518,491],[301,432,304,438,362,0,393],[428,299,451,345,329,387,0]]
  decide +kernel
theorem cert7_601 : Certified 7 864 targets7 G7_601 := by
  apply below 41 [[0,319,607,419,558,556,576],[291,0,538,500,539,447,547],[533,492,0,492,451,369,369],[191,300,338,0,239,327,267],[312,321,279,221,0,248,228],[244,163,131,243,182,0,180],[264,263,131,183,162,180,0]]
  decide +kernel
theorem cert7_602 : Certified 7 864 targets7 G7_602 := by
  apply below 139 [[0,1117,2165,2044,1663,2096,1956],[1061,0,2016,2005,1844,2035,1719],[1905,1812,0,1639,1720,1339,1441],[1168,1185,1023,0,873,844,924],[515,752,832,601,0,675,711],[984,979,487,608,711,0,696],[640,459,385,484,543,492,0]]
  decide +kernel
theorem cert7_603 : Certified 7 864 targets7 G7_603 := by
  apply below 39 [[0,403,403,312,312,416,416],[479,0,594,575,305,535,319],[479,594,0,305,575,319,535],[228,415,145,0,378,212,374],[228,145,415,378,0,374,212],[304,347,131,184,346,0,270],[304,131,347,346,184,270,0]]
  decide +kernel
theorem cert7_604 : Certified 7 864 targets7 G7_604 := by
  apply below 79 [[0,847,932,655,939,767,881],[933,0,1145,648,1072,1060,774],[1028,1155,0,1143,667,755,1009],[445,352,837,0,784,732,546],[681,728,313,736,0,468,562],[333,540,225,508,292,0,414],[419,226,451,294,358,386,0]]
  decide +kernel
theorem cert7_605 : Certified 7 864 targets7 G7_605 := by
  apply below 27 [[0,380,334,349,229,357,257],[380,0,334,229,349,257,357],[306,306,0,315,315,243,243],[231,111,225,0,180,168,228],[111,231,225,180,0,228,168],[183,83,97,112,172,0,140],[83,183,97,172,112,140,0]]
  decide +kernel
theorem cert7_606 : Certified 7 864 targets7 G7_606 := by
  apply below 141 [[0,2061,1905,1275,1983,1857,1545],[2009,0,1758,1898,1396,1424,1838],[1769,1674,0,1790,1354,1712,1466],[639,1314,1290,0,1302,1044,996],[1031,496,538,986,0,710,794],[849,468,840,672,654,0,744],[369,714,426,456,570,576,0]]
  decide +kernel
theorem cert7_607 : Certified 7 864 targets7 G7_607 := by
  apply below 47 [[0,553,394,560,534,507,452],[597,0,651,397,601,614,449],[246,459,0,426,280,273,398],[400,193,414,0,314,387,292],[356,379,250,296,0,253,368],[323,386,237,363,247,0,315],[188,141,282,188,282,235,0]]
  decide +kernel
theorem cert7_608 : Certified 7 864 targets7 G7_608 := by
  apply below 159 [[0,2076,1428,2082,1866,1941,1752],[2192,0,2322,1436,2210,2087,1744],[860,1638,0,1556,1010,1151,1402],[1482,720,1524,0,1434,1179,1122],[1170,1398,882,1338,0,999,1140],[897,927,675,735,651,0,801],[536,412,754,506,620,629,0]]
  decide +kernel
theorem cert7_609 : Certified 7 864 targets7 G7_609 := by
  apply below 81 [[0,1083,732,1065,1104,1116,888],[1018,0,1035,1005,956,781,839],[379,747,0,564,713,736,596],[673,678,525,0,479,535,659],[700,617,662,467,0,496,576],[567,297,540,378,351,0,432],[223,239,284,386,315,316,0]]
  decide +kernel
theorem cert7_610 : Certified 7 864 targets7 G7_610 := by
  apply below 257 [[0,3743,2498,3770,3816,3567,3156],[3529,0,3555,3267,2665,3376,2989],[1294,2565,0,2472,2542,2029,2074],[2374,2085,2280,0,1702,1741,1954],[1944,1007,1874,1226,0,1407,1500],[1593,1616,1259,1163,1305,0,1413],[636,683,758,830,852,867,0]]
  decide +kernel
theorem cert7_611 : Certified 7 864 targets7 G7_611 := by
  apply below 60 [[0,1664,1660,1260,1604,1604,1592],[800,0,700,740,600,600,720],[540,444,0,480,384,384,372],[60,404,400,0,344,344,332],[365,225,265,305,0,330,285],[365,225,265,305,330,0,285],[344,336,244,284,276,276,0]]
  decide +kernel
theorem cert7_612 : Certified 7 864 targets7 G7_612 := by
  apply below 15 [[0,457,455,345,436,442,442],[215,0,190,200,195,165,165],[145,122,0,130,101,107,107],[15,112,110,0,91,97,97],[92,93,67,77,0,78,78],[80,45,55,65,60,0,60],[80,45,55,65,60,60,0]]
  decide +kernel
theorem cert7_613 : Certified 7 864 targets7 G7_613 := by
  apply below 155 [[0,1860,1860,1550,1550,1860,1860],[1968,0,2200,2088,1538,2002,1562],[1968,2200,0,1538,2088,1562,2002],[650,1080,530,0,990,750,860],[650,530,1080,990,0,860,750],[912,946,506,702,812,0,770],[912,506,946,812,702,770,0]]
  decide +kernel
theorem cert7_614 : Certified 7 864 targets7 G7_614 := by
  apply below 245 [[0,3600,3319,3336,2616,3374,2774],[3600,0,3319,2616,3336,2774,3374],[3185,3185,0,3185,3185,2695,2695],[1608,888,1591,0,1320,1286,1406],[888,1608,1591,1320,0,1406,1286],[1330,730,785,970,1090,0,1080],[730,1330,785,1090,970,1080,0]]
  decide +kernel
theorem cert7_615 : Certified 7 864 targets7 G7_615 := by
  apply below 49 [[0,566,435,447,592,595,599],[544,0,409,581,536,579,473],[255,251,0,412,327,430,404],[243,399,388,0,375,278,312],[368,334,283,355,0,263,287],[385,391,400,272,277,0,284],[291,187,276,208,203,186,0]]
  decide +kernel
theorem cert7_616 : Certified 7 864 targets7 G7_616 := by
  apply below 83 [[0,1046,784,1053,1076,876,1050],[1011,0,1058,1052,987,798,862],[437,746,0,522,699,708,618],[685,719,501,0,507,703,569],[684,630,654,483,0,548,546],[345,302,524,540,409,0,438],[391,238,306,278,279,310,0]]
  decide +kernel
theorem cert7_617 : Certified 7 864 targets7 G7_617 := by
  apply below 181 [[0,2303,1712,2348,1908,2336,2257],[2207,0,2247,2113,1805,1815,2176],[928,1559,0,1516,1494,1262,1249],[1480,1341,1432,0,1166,1154,1119],[732,725,1102,858,0,1088,943],[1140,715,850,826,1068,0,867],[1021,1036,797,751,883,827,0]]
  decide +kernel
theorem cert7_618 : Certified 7 864 targets7 G7_618 := by
  apply below 279 [[0,3854,2796,3910,3743,3342,3808],[3682,0,3742,3536,3633,3064,3074],[1524,2642,0,2554,2099,2490,2236],[2474,2272,2390,0,1873,2000,1986],[1705,1767,1333,1271,0,1519,1457],[978,872,1398,1072,1193,0,1186],[1424,862,1124,1038,1111,1166,0]]
  decide +kernel
theorem cert7_619 : Certified 7 864 targets7 G7_619 := by
  apply below 89 [[0,1070,1047,1094,887,893,1075],[1119,0,1165,1168,884,1176,896],[680,749,0,509,621,561,699],[743,768,525,0,750,558,608],[367,315,468,581,0,556,452],[361,595,396,377,544,0,468],[531,303,522,415,428,456,0]]
  decide +kernel
theorem cert7_620 : Certified 7 864 targets7 G7_620 := by
  apply below 139 [[0,1873,1908,1931,1483,1575,1893],[1811,0,1847,1774,1818,1526,1532],[1260,1261,0,887,1015,1227,1017],[1261,1166,865,0,1184,1060,994],[521,918,701,892,0,764,794],[429,442,729,584,580,0,606],[735,436,507,506,598,594,0]]
  decide +kernel
theorem cert7_621 : Certified 7 864 targets7 G7_621 := by
  apply below 299 [[0,3944,3779,3183,3895,3862,3395],[4072,0,4155,4159,3191,4022,3387],[2437,2685,0,2044,2540,2003,2232],[1257,2105,1460,0,1696,1567,1916],[1937,1105,1924,1664,0,1599,1612],[1850,1882,1333,1481,1545,0,1621],[1045,909,1224,1492,1220,1283,0]]
  decide +kernel
theorem cert7_622 : Certified 7 864 targets7 G7_622 := by
  apply below 441 [[0,6433,6545,5019,6328,6419,5565],[6229,0,6014,6178,6135,5186,5398],[4245,3918,0,4038,3189,3384,3570],[1767,3130,3086,0,2557,2726,2652],[2980,2991,2141,2461,0,2483,2617],[2499,1470,1764,2058,1911,0,2058],[1221,1258,1526,1560,1621,1634,0]]
  decide +kernel
theorem cert7_623 : Certified 7 864 targets7 G7_623 := by
  apply below 8 [[0,54,107,92,74,99,99],[54,0,107,74,92,99,99],[100,100,0,84,84,64,64],[52,34,51,0,54,43,43],[34,52,51,54,0,43,43],[60,60,32,44,44,0,48],[60,60,32,44,44,48,0]]
  decide +kernel
theorem cert7_624 : Certified 7 864 targets7 G7_624 := by
  apply below 4 [[0,30,61,52,42,57,57],[30,0,61,42,52,57,57],[54,54,0,46,46,36,36],[28,18,29,0,30,25,25],[18,28,29,30,0,25,25],[26,26,12,18,18,0,16],[26,26,12,18,18,16,0]]
  decide +kernel
theorem cert7_625 : Certified 7 864 targets7 G7_625 := by
  apply below 101 [[0,1322,1252,915,903,1216,1190],[1278,0,850,1133,1221,1114,968],[828,470,0,623,831,624,738],[465,727,597,0,728,761,655],[477,839,829,752,0,593,647],[744,686,576,739,547,0,594],[530,352,502,445,413,406,0]]
  decide +kernel
theorem cert7_626 : Certified 7 864 targets7 G7_626 := by
  apply below 163 [[0,2383,1617,1643,2182,2260,2180],[2215,0,2116,1988,1955,1571,1689],[825,1492,0,1324,1049,1435,1223],[799,1312,1272,0,1353,1123,1175],[1294,1235,953,1309,0,1068,1076],[1084,563,1051,791,780,0,800],[768,445,603,607,552,564,0]]
  decide +kernel
theorem cert7_627 : Certified 7 864 targets7 G7_627 := by
  apply below 17 [[0,153,204,204,221,221,187],[89,0,117,117,156,156,144],[128,105,0,136,135,101,117],[128,105,136,0,101,135,117],[149,148,139,105,0,102,116],[149,148,105,139,102,0,116],[55,76,61,61,56,56,0]]
  decide +kernel
theorem cert7_628 : Certified 7 864 targets7 G7_628 := by
  apply below 297 [[0,4092,4092,3839,3839,3080,3454],[2820,0,1944,2627,1979,2732,2314],[2820,1944,0,1979,2627,2732,2314],[2473,2533,1885,0,2592,2121,2231],[2473,1885,2533,2592,0,2121,2231],[1144,2068,2068,1551,1551,0,1694],[770,902,902,913,913,946,0]]
  decide +kernel
theorem cert7_629 : Certified 7 864 targets7 G7_629 := by
  apply below 92 [[0,1256,868,1192,1164,1164,972],[1208,0,1108,1080,920,920,1124],[452,740,0,764,648,648,720],[744,680,732,0,588,588,572],[541,345,441,413,0,506,457],[541,345,441,413,506,0,457],[348,548,512,396,456,456,0]]
  decide +kernel
theorem cert7_630 : Certified 7 864 targets7 G7_630 := by
  apply below 23 [[0,347,239,328,267,324,324],[325,0,300,293,304,253,253],[121,204,0,209,196,181,181],[200,187,199,0,155,164,164],[93,152,140,109,0,129,129],[118,69,93,86,97,0,92],[118,69,93,86,97,92,0]]
  decide +kernel
theorem cert7_631 : Certified 7 864 targets7 G7_631 := by
  apply below 205 [[0,2542,2542,2419,2419,2050,2050],[1726,0,1320,1659,1219,1686,1356],[1726,1320,0,1219,1659,1356,1686],[1563,1619,1179,0,1650,1303,1413],[1563,1179,1619,1650,0,1413,1303],[810,1262,932,919,1029,0,1210],[810,932,1262,1029,919,1210,0]]
  decide +kernel
theorem cert7_632 : Certified 7 864 targets7 G7_632 := by
  apply below 105 [[0,1407,1407,1344,1344,1155,1155],[969,0,720,921,681,924,804],[969,720,0,681,921,804,924],[880,895,655,0,920,755,795],[880,655,895,920,0,795,755],[325,532,412,389,429,0,440],[325,412,532,429,389,440,0]]
  decide +kernel
theorem cert7_633 : Certified 7 864 targets7 G7_633 := by
  apply below 339 [[0,4339,4542,4296,3601,4413,3857],[2837,0,2123,2957,2502,2858,2494],[3090,2173,0,2994,3019,2463,2483],[2760,2923,2910,0,2329,2277,2513],[1415,1818,2285,1679,0,1868,2152],[2139,2086,1641,1539,1780,0,1820],[1159,1298,1237,1351,1640,1396,0]]
  decide +kernel
theorem cert7_634 : Certified 7 864 targets7 G7_634 := by
  apply below 497 [[0,7131,6850,6793,6960,5836,6092],[4907,0,3437,4732,3885,4711,4109],[4538,3349,0,4701,4530,4056,4026],[4413,4576,4633,0,3599,3827,4005],[3440,2589,3322,2459,0,2932,2954],[1652,2751,2184,2023,2268,0,2310],[1396,1637,1642,1689,1778,1798,0]]
  decide +kernel
theorem cert7_635 : Certified 7 864 targets7 G7_635 := by
  apply below 280 [[0,3815,3815,3885,3885,3360,3360],[2490,0,2600,2540,2020,2210,2210],[2490,2600,0,2020,2540,2210,2210],[1900,1880,1360,0,1560,1620,1620],[1900,1360,1880,1560,0,1620,1620],[1008,1183,1183,1253,1253,0,1456],[1008,1183,1183,1253,1253,1456,0]]
  decide +kernel
theorem cert7_636 : Certified 7 864 targets7 G7_636 := by
  apply below 8 [[0,117,117,119,119,104,104],[77,0,80,78,62,69,69],[77,80,0,62,78,69,69],[59,58,42,0,48,51,51],[59,42,58,48,0,51,51],[24,29,29,31,31,0,32],[24,29,29,31,31,32,0]]
  decide +kernel
theorem cert7_637 : Certified 7 864 targets7 G7_637 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_638 : Certified 7 864 targets7 G7_638 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_639 : Certified 7 864 targets7 G7_639 := by
  apply below 3 [[0,90,57,87,87,81,81],[45,0,42,27,27,36,36],[3,33,0,30,30,24,24],[28,13,25,0,20,19,19],[28,13,25,20,0,19,19],[15,15,12,12,12,0,12],[15,15,12,12,12,12,0]]
  decide +kernel
theorem cert7_640 : Certified 7 864 targets7 G7_640 := by
  apply below 115 [[0,3275,3250,2415,3070,3065,3065],[1675,0,1075,1560,1225,1440,1440],[1150,575,0,1035,920,805,805],[115,860,835,0,655,650,650],[670,425,620,555,0,545,545],[653,628,493,538,533,0,506],[653,628,493,538,533,506,0]]
  decide +kernel
theorem cert7_641 : Certified 7 864 targets7 G7_641 := by
  apply below 5 [[0,143,138,138,137,137,115],[73,0,55,55,66,66,68],[33,20,0,30,26,26,28],[33,20,30,0,26,26,28],[31,30,25,25,0,24,26],[31,30,25,25,24,0,26],[5,28,23,23,22,22,0]]
  decide +kernel
theorem cert7_642 : Certified 7 864 targets7 G7_642 := by
  apply below 4 [[0,68,128,152,152,158,158],[4,0,60,84,84,90,90],[16,12,0,24,24,30,30],[40,36,24,0,24,18,18],[40,36,24,24,0,18,18],[49,45,33,21,21,0,18],[49,45,33,21,21,18,0]]
  decide +kernel
theorem cert7_643 : Certified 7 864 targets7 G7_643 := by
  apply below 69 [[0,1311,1830,1986,1986,2025,1896],[69,0,519,675,675,714,585],[450,381,0,396,396,495,486],[614,545,404,0,460,359,410],[614,545,404,460,0,359,410],[675,606,525,381,381,0,411],[384,315,354,270,270,249,0]]
  decide +kernel
theorem cert7_644 : Certified 7 864 targets7 G7_644 := by
  apply below 45 [[0,1190,1245,1245,945,1205,1205],[350,0,275,275,305,345,345],[405,275,0,330,360,290,290],[405,275,330,0,360,290,290],[45,245,300,300,0,260,260],[269,249,194,194,224,0,198],[269,249,194,194,224,198,0]]
  decide +kernel
theorem cert7_645 : Certified 7 864 targets7 G7_645 := by
  apply below 8 [[0,152,240,212,242,242,220],[8,0,88,60,90,90,68],[80,72,0,52,42,42,60],[48,40,48,0,60,60,48],[83,75,43,65,0,40,53],[83,75,43,65,40,0,53],[40,32,40,32,32,32,0]]
  decide +kernel
theorem cert7_646 : Certified 7 864 targets7 G7_646 := by
  apply below 65 [[0,1834,1709,1840,1365,1758,1733],[630,0,425,380,565,430,515],[480,400,0,505,415,500,420],[635,379,529,0,570,413,443],[65,469,344,475,0,393,368],[398,274,369,258,333,0,305],[368,354,284,283,303,300,0]]
  decide +kernel
theorem cert7_647 : Certified 7 864 targets7 G7_647 := by
  apply below 45 [[0,1284,1229,1244,1244,1233,1035],[444,0,305,320,320,381,399],[379,295,0,375,375,316,334],[292,208,273,0,216,229,247],[292,208,273,216,0,229,247],[279,267,212,227,227,0,234],[45,249,194,209,209,198,0]]
  decide +kernel
theorem cert7_648 : Certified 7 864 targets7 G7_648 := by
  apply below 4 [[0,114,114,104,84,108,108],[40,0,22,34,36,27,27],[40,22,0,34,36,27,27],[28,32,32,0,24,26,26],[4,30,30,20,0,24,24],[24,17,17,18,20,0,22],[24,17,17,18,20,22,0]]
  decide +kernel
theorem cert7_649 : Certified 7 864 targets7 G7_649 := by
  apply below 28 [[0,802,758,773,773,776,644],[278,0,244,199,199,190,250],[226,236,0,195,195,234,198],[181,131,135,0,168,141,153],[181,131,135,168,0,141,153],[184,122,174,141,141,0,156],[28,158,114,129,129,132,0]]
  decide +kernel
theorem cert7_650 : Certified 7 864 targets7 G7_650 := by
  apply below 180 [[0,5140,5190,5190,5200,5200,4500],[1620,0,1350,1350,1620,1620,1440],[1245,925,0,1170,985,985,1065],[1245,925,1170,0,985,985,1065],[1248,1188,978,978,0,936,1068],[1248,1188,978,978,936,0,1068],[180,640,690,690,700,700,0]]
  decide +kernel
theorem cert7_651 : Certified 7 864 targets7 G7_651 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_652 : Certified 7 864 targets7 G7_652 := by
  apply below 10 [[0,335,210,325,325,300,300],[160,0,150,100,100,130,130],[10,125,0,115,115,90,90],[82,32,72,0,44,52,52],[82,32,72,44,0,52,52],[52,57,42,47,47,0,44],[52,57,42,47,47,44,0]]
  decide +kernel
theorem cert7_653 : Certified 7 864 targets7 G7_653 := by
  apply below 185 [[0,5780,4255,5700,5395,5395,5490],[2860,0,2675,1960,2495,2495,2110],[185,1525,0,1445,1140,1140,1235],[1500,680,1315,0,1015,1015,990],[1109,1129,924,929,0,888,959],[1109,1129,924,929,888,0,959],[990,530,805,690,745,745,0]]
  decide +kernel
theorem cert7_654 : Certified 7 864 targets7 G7_654 := by
  apply below 30 [[0,936,894,894,750,906,906],[468,0,426,426,438,360,360],[198,198,0,156,168,168,168],[198,198,156,0,168,168,168],[30,186,144,144,0,156,156],[173,95,131,131,143,0,130],[173,95,131,131,143,130,0]]
  decide +kernel
theorem cert7_655 : Certified 7 864 targets7 G7_655 := by
  apply below 2 [[0,38,72,89,89,86,86],[2,0,34,51,51,48,48],[8,6,0,17,17,14,14],[26,24,18,0,10,12,12],[26,24,18,10,0,12,12],[18,16,10,7,7,0,8],[18,16,10,7,7,8,0]]
  decide +kernel
theorem cert7_656 : Certified 7 864 targets7 G7_656 := by
  apply below 52 [[0,1092,1516,1728,1728,1696,1604],[52,0,424,636,636,604,512],[332,280,0,432,432,356,352],[571,519,459,0,286,331,371],[571,519,459,286,0,331,371],[416,364,260,208,208,0,260],[244,192,176,168,168,180,0]]
  decide +kernel
theorem cert7_657 : Certified 7 864 targets7 G7_657 := by
  apply below 4 [[0,125,125,114,92,119,119],[43,0,24,37,39,30,30],[43,24,0,37,39,30,30],[30,35,35,0,26,29,29],[4,33,33,22,0,27,27],[21,14,14,15,17,0,16],[21,14,14,15,17,16,0]]
  decide +kernel
theorem cert7_658 : Certified 7 864 targets7 G7_658 := by
  apply below 115 [[0,2415,3390,3755,3510,3705,3705],[115,0,975,1340,1095,1290,1290],[790,675,0,915,890,755,755],[1195,1080,955,0,745,720,720],[670,555,650,465,0,525,525],[893,778,543,468,553,0,506],[893,778,543,468,553,506,0]]
  decide +kernel
theorem cert7_659 : Certified 7 864 targets7 G7_659 := by
  apply below 209 [[0,6017,6476,4807,6426,6184,6191],[1639,0,1779,1430,1465,1751,1494],[2164,1845,0,1955,1414,1436,1539],[209,1210,1669,0,1619,1377,1384],[1638,1055,938,1429,0,1078,1109],[1352,1297,916,1143,1034,0,1087],[1081,762,741,872,787,809,0]]
  decide +kernel
theorem cert7_660 : Certified 7 864 targets7 G7_660 := by
  apply below 168 [[0,5238,4950,5064,4200,5073,5073],[1782,0,1584,1230,1614,1317,1317],[1446,1536,0,1518,1278,1293,1293],[1176,798,1134,0,1008,945,945],[168,1038,750,864,0,873,873],[946,646,670,706,778,0,728],[946,646,670,706,778,728,0]]
  decide +kernel
theorem cert7_661 : Certified 7 864 targets7 G7_661 := by
  apply below 45 [[0,1310,1035,1380,1380,1325,1325],[370,0,325,310,310,375,375],[45,275,0,345,345,290,290],[348,218,303,0,216,233,233],[348,218,303,216,0,233,233],[283,273,238,223,223,0,216],[283,273,238,223,223,216,0]]
  decide +kernel
theorem cert7_662 : Certified 7 864 targets7 G7_662 := by
  apply below 180 [[0,5350,5580,5410,5410,4500,5430],[1605,0,1335,1620,1620,1425,1380],[1440,940,0,1000,1000,1260,1020],[1233,1188,963,0,936,1053,1008],[1233,1188,963,936,0,1053,1008],[180,850,1080,910,910,0,930],[1005,700,735,760,760,825,0]]
  decide +kernel
theorem cert7_663 : Certified 7 864 targets7 G7_663 := by
  apply below 45 [[0,1390,1405,1405,1410,1410,1215],[430,0,435,435,370,370,385],[331,321,0,252,271,271,286],[331,321,252,0,271,271,286],[270,190,205,205,0,210,225],[270,190,205,205,210,0,225],[45,175,190,190,195,195,0]]
  decide +kernel
theorem cert7_664 : Certified 7 864 targets7 G7_664 := by
  apply below 20 [[0,160,160,280,280,310,310],[128,0,216,264,192,258,258],[128,216,0,192,264,258,258],[152,168,96,0,144,102,102],[152,96,168,144,0,102,102],[185,165,165,105,105,0,90],[185,165,165,105,105,90,0]]
  decide +kernel
theorem cert7_665 : Certified 7 864 targets7 G7_665 := by
  apply below 19 [[0,228,170,248,172,234,225],[228,0,170,172,248,234,225],[94,94,0,150,150,164,135],[168,92,146,0,152,110,121],[92,168,146,152,0,110,121],[150,150,156,106,106,0,111],[99,99,85,75,75,69,0]]
  decide +kernel
theorem cert7_666 : Certified 7 864 targets7 G7_666 := by
  apply below 35 [[0,462,483,329,371,441,441],[462,0,329,483,371,441,441],[331,177,0,308,284,244,244],[177,331,308,0,284,244,244],[135,135,200,200,0,180,180],[197,197,152,152,172,0,154],[197,197,152,152,172,154,0]]
  decide +kernel
theorem cert7_667 : Certified 7 864 targets7 G7_667 := by
  apply below 22 [[0,254,196,200,267,267,268],[266,0,182,306,293,293,214],[124,98,0,204,211,211,152],[120,214,196,0,127,127,188],[178,192,194,118,0,110,146],[178,192,194,118,110,0,146],[132,66,88,132,99,99,0]]
  decide +kernel
theorem cert7_668 : Certified 7 864 targets7 G7_668 := by
  apply below 169 [[0,2179,1584,2140,1796,2224,2105],[2199,0,2375,2249,1685,1695,2170],[924,1695,0,1084,1510,1542,1203],[1380,1469,984,0,1438,1162,1065],[712,581,1086,1114,0,824,925],[1120,571,1098,818,804,0,849],[953,998,711,673,857,801,0]]
  decide +kernel
theorem cert7_669 : Certified 7 864 targets7 G7_669 := by
  apply below 95 [[0,1345,945,1355,1275,1275,1145],[1335,0,1400,1010,1290,1290,1080],[535,1000,0,930,730,730,880],[685,350,670,0,520,520,510],[573,598,438,488,0,456,518],[573,598,438,488,456,0,518],[335,280,480,370,410,410,0]]
  decide +kernel
theorem cert7_670 : Certified 7 864 targets7 G7_670 := by
  apply below 84 [[0,1056,1102,1102,836,1108,844],[1056,0,1102,1102,836,844,1108],[735,735,0,462,735,567,567],[735,735,462,0,735,567,567],[308,308,574,574,0,448,448],[564,300,390,390,432,0,528],[300,564,390,390,432,528,0]]
  decide +kernel
theorem cert7_671 : Certified 7 864 targets7 G7_671 := by
  apply below 287 [[0,3936,3935,4035,3051,3858,3263],[3936,0,3935,3051,4035,3858,3263],[2569,2569,0,2044,2044,1939,2520],[2085,1101,1460,0,1968,1551,1628],[1101,2085,1460,1968,0,1551,1628],[1806,1806,1253,1449,1449,0,1589],[889,889,1512,1204,1204,1267,0]]
  decide +kernel
theorem cert7_672 : Certified 7 864 targets7 G7_672 := by
  apply below 455 [[0,6760,6850,5160,6530,6530,5760],[6760,0,5160,6850,6530,6530,5760],[3550,1860,0,3380,2670,2670,2810],[1860,3550,3380,0,2670,2670,2810],[3038,3038,2478,2478,0,2366,2688],[3038,3038,2478,2478,2366,0,2688],[1260,1260,1610,1610,1680,1680,0]]
  decide +kernel
theorem cert7_673 : Certified 7 864 targets7 G7_673 := by
  apply below 18 [[0,162,162,315,315,288,288],[118,0,200,253,253,246,206],[118,200,0,253,253,206,246],[180,162,162,0,90,108,108],[180,162,162,90,0,108,108],[112,114,74,67,67,0,80],[112,74,114,67,67,80,0]]
  decide +kernel
theorem cert7_674 : Certified 7 864 targets7 G7_674 := by
  apply below 76 [[0,908,700,1006,1006,820,964],[940,0,672,1066,1066,1056,848],[444,384,0,790,790,736,616],[677,705,717,0,418,485,541],[677,705,717,418,0,485,541],[324,528,496,318,318,0,408],[356,208,264,262,262,296,0]]
  decide +kernel
theorem cert7_675 : Certified 7 864 targets7 G7_675 := by
  apply below 22 [[0,288,309,309,232,300,252],[288,0,309,309,232,252,300],[209,209,0,132,209,165,165],[209,209,132,0,209,165,165],[88,88,165,165,0,132,132],[116,68,81,81,92,0,96],[68,116,81,81,92,96,0]]
  decide +kernel
theorem cert7_676 : Certified 7 864 targets7 G7_676 := by
  apply below 171 [[0,2090,1585,2251,2253,1835,2152],[2090,0,1585,2251,1835,2253,2152],[945,945,0,1656,1548,1548,1359],[1467,1467,1512,0,1080,1080,1089],[1113,695,1048,724,0,836,823],[695,1113,1048,724,836,0,823],[972,972,819,693,783,783,0]]
  decide +kernel
theorem cert7_677 : Certified 7 864 targets7 G7_677 := by
  apply below 289 [[0,3807,3919,3165,3193,3826,3871],[3849,0,4048,3054,4066,3907,3304],[2585,2672,0,2630,1962,1971,2136],[1275,1122,2074,0,1972,1717,1666],[1247,2078,1350,1916,0,1521,1662],[1790,1829,1269,1571,1431,0,1509],[1481,872,1080,1166,1218,1155,0]]
  decide +kernel
theorem cert7_678 : Certified 7 864 targets7 G7_678 := by
  apply below 451 [[0,6396,6564,6421,5398,6492,5426],[6396,0,6564,6421,5398,5426,6492],[4356,4356,0,3289,4268,3542,3542],[3069,3069,2145,0,2695,2541,2541],[1518,1518,2596,2167,0,2134,2134],[2556,1490,1814,1957,2078,0,2132],[1490,2556,1814,1957,2078,2132,0]]
  decide +kernel
theorem cert7_679 : Certified 7 864 targets7 G7_679 := by
  apply below 105 [[0,1400,1150,1440,1160,1390,1390],[1400,0,1150,1160,1440,1390,1390],[450,450,0,690,690,600,600],[720,440,670,0,560,550,550],[440,720,670,560,0,550,550],[642,642,552,522,522,0,504],[642,642,552,522,522,504,0]]
  decide +kernel
theorem cert7_680 : Certified 7 864 targets7 G7_680 := by
  apply below 485 [[0,6955,5640,6840,6840,6000,6940],[6955,0,7135,6905,6905,5805,5835],[2160,3655,0,2760,2760,3350,2990],[3196,3261,2596,0,2522,2826,2726],[3196,3261,2596,2522,0,2826,2726],[1800,1605,2630,2270,2270,0,2240],[2680,1575,2210,2110,2110,2180,0]]
  decide +kernel
theorem cert7_681 : Certified 7 864 targets7 G7_681 := by
  apply below 715 [[0,10920,10795,10795,10935,9115,9475],[10920,0,10795,10795,9115,10935,9475],[5137,5137,0,4004,4312,4312,4532],[5137,5137,4004,0,4312,4312,4532],[4325,2505,3360,3360,0,3640,3580],[2505,4325,3360,3360,3640,0,3580],[2145,2145,2860,2860,2860,2860,0]]
  decide +kernel
theorem cert7_682 : Certified 7 864 targets7 G7_682 := by
  apply below 11 [[0,72,179,179,122,104,157],[72,0,179,179,104,122,157],[187,187,0,66,165,165,110],[187,187,66,0,165,165,110],[58,40,93,93,0,54,71],[40,58,93,93,54,0,71],[77,77,22,22,55,55,0]]
  decide +kernel
theorem cert7_683 : Certified 7 864 targets7 G7_683 := by
  apply below 41 [[0,270,627,458,386,577,595],[270,0,627,386,458,595,577],[615,615,0,533,533,328,328],[226,154,313,0,216,299,245],[154,226,313,216,0,245,299],[377,395,140,331,277,0,198],[395,377,140,277,331,198,0]]
  decide +kernel
theorem cert7_684 : Certified 7 864 targets7 G7_684 := by
  apply below 38 [[0,289,624,395,603,502,569],[261,0,585,446,554,423,540],[576,565,0,511,319,478,365],[155,234,319,0,308,237,254],[387,366,151,332,0,269,226],[178,127,202,153,161,0,167],[261,260,105,186,134,183,0]]
  decide +kernel
theorem cert7_685 : Certified 7 864 targets7 G7_685 := by
  apply below 22 [[0,168,228,326,342,342,292],[152,0,260,318,314,314,244],[92,140,0,138,174,174,144],[194,202,142,0,116,116,166],[213,201,181,119,0,110,145],[213,201,181,119,110,0,145],[108,76,96,114,90,90,0]]
  decide +kernel
theorem cert7_686 : Certified 7 864 targets7 G7_686 := by
  apply below 18 [[0,154,206,309,309,292,272],[132,0,228,276,276,270,228],[80,124,0,158,158,130,132],[186,175,161,0,99,115,128],[186,175,161,99,0,115,128],[126,126,90,72,72,0,90],[80,58,66,59,59,64,0]]
  decide +kernel
theorem cert7_687 : Certified 7 864 targets7 G7_687 := by
  apply below 4 [[0,24,104,40,100,100,84],[24,0,104,40,100,100,84],[88,88,0,80,32,32,52],[8,8,64,0,60,60,44],[65,65,13,57,0,18,29],[65,65,13,57,18,0,29],[36,36,20,28,16,16,0]]
  decide +kernel
theorem cert7_688 : Certified 7 864 targets7 G7_688 := by
  apply below 21 [[0,140,406,399,357,238,371],[140,0,406,399,357,238,371],[354,354,0,173,251,312,205],[261,261,87,0,138,219,132],[183,183,129,102,0,141,114],[42,42,168,161,119,0,133],[169,169,55,68,86,127,0]]
  decide +kernel
theorem cert7_689 : Certified 7 864 targets7 G7_689 := by
  apply below 79 [[0,1344,704,718,1317,1157,1213],[1256,0,1200,1154,653,953,769],[296,880,0,434,833,613,769],[282,806,406,0,799,699,655],[903,327,827,821,0,520,496],[623,507,487,601,400,0,456],[567,211,531,445,264,344,0]]
  decide +kernel
theorem cert7_690 : Certified 7 864 targets7 G7_690 := by
  apply below 72 [[0,1174,1164,674,1062,766,1040],[1125,0,639,1062,900,1044,801],[816,340,0,764,492,724,536],[305,742,743,0,674,466,597],[621,508,399,602,0,496,473],[213,540,519,282,384,0,417],[368,178,212,294,242,298,0]]
  decide +kernel
theorem cert7_691 : Certified 7 864 targets7 G7_691 := by
  apply below 84 [[0,748,1248,1060,1216,1216,932],[396,0,852,576,864,864,624],[864,820,0,604,496,496,740],[612,480,540,0,684,684,576],[819,819,483,735,0,462,651],[819,819,483,735,462,0,651],[212,256,404,304,328,328,0]]
  decide +kernel
theorem cert7_692 : Certified 7 864 targets7 G7_692 := by
  apply below 17 [[0,163,227,259,259,256,211],[89,0,124,186,186,177,144],[133,104,0,152,152,125,128],[173,174,160,0,102,117,138],[173,174,160,102,0,117,138],[128,123,91,75,75,0,99],[41,48,52,54,54,57,0]]
  decide +kernel
theorem cert7_693 : Certified 7 864 targets7 G7_693 := by
  apply below 12 [[0,80,193,181,181,178,136],[80,0,193,181,181,178,136],[177,177,0,108,108,135,153],[109,109,52,0,80,67,85],[109,109,52,80,0,67,85],[102,102,75,63,63,0,78],[24,24,57,45,45,42,0]]
  decide +kernel
theorem cert7_694 : Certified 7 864 targets7 G7_694 := by
  apply below 60 [[0,440,1090,1000,1030,1030,760],[440,0,1090,1000,1030,1030,760],[945,945,0,735,600,600,825],[540,540,420,0,360,360,420],[477,477,192,267,0,264,357],[477,477,192,267,264,0,357],[120,120,330,240,270,270,0]]
  decide +kernel
theorem cert7_695 : Certified 7 864 targets7 G7_695 := by
  apply below 47 [[0,647,424,422,603,528,597],[653,0,597,615,396,601,450],[216,383,0,338,299,284,373],[218,405,342,0,401,266,315],[407,194,311,409,0,385,294],[302,369,266,244,355,0,289],[293,140,277,215,186,211,0]]
  decide +kernel
theorem cert7_696 : Certified 7 864 targets7 G7_696 := by
  apply below 159 [[0,2279,1484,2173,1908,1696,2067],[2319,0,2241,1434,2181,2079,1746],[804,1521,0,1503,996,1290,1221],[1501,722,1511,0,1429,1173,1126],[1128,1361,896,1321,0,1042,1083],[592,935,866,741,718,0,811],[771,410,605,502,567,619,0]]
  decide +kernel
theorem cert7_697 : Certified 7 864 targets7 G7_697 := by
  apply below 81 [[0,1268,760,1159,860,1177,1197],[1196,0,1120,991,1110,811,809],[351,783,0,729,540,648,756],[678,582,657,0,537,513,489],[251,573,340,409,0,526,458],[561,267,441,378,519,0,372],[585,269,553,358,455,376,0]]
  decide +kernel
theorem cert7_698 : Certified 7 864 targets7 G7_698 := by
  apply below 257 [[0,4146,2554,3883,3987,3100,3791],[3918,0,3736,3337,2721,3586,2933],[1238,2648,0,2505,2585,1962,2197],[2333,2015,2271,0,1688,1881,1828],[1989,951,1903,1240,0,1561,1388],[692,1406,870,1023,1151,0,1147],[1369,739,1091,956,964,1133,0]]
  decide +kernel
theorem cert7_699 : Certified 7 864 targets7 G7_699 := by
  apply below 48 [[0,448,576,640,640,512,624],[256,0,304,456,456,416,352],[348,268,0,394,394,332,312],[427,435,409,0,264,323,325],[427,435,409,264,0,323,325],[192,288,240,216,216,0,288],[300,220,216,214,214,284,0]]
  decide +kernel
theorem cert7_700 : Certified 7 864 targets7 G7_700 := by
  apply below 37 [[0,366,478,534,534,448,509],[210,0,256,384,384,346,311],[290,224,0,332,332,282,271],[357,363,343,0,222,277,278],[357,363,343,222,0,277,278],[128,182,150,134,134,0,157],[187,145,137,133,133,155,0]]
  decide +kernel
theorem cert7_701 : Certified 7 864 targets7 G7_701 := by
  apply below 20 [[0,284,284,260,212,280,228],[193,0,120,183,189,143,157],[193,120,0,183,189,143,157],[160,174,174,0,132,140,148],[76,144,144,96,0,116,112],[140,94,94,100,112,0,128],[60,80,80,80,80,100,0]]
  decide +kernel
theorem cert7_702 : Certified 7 864 targets7 G7_702 := by
  apply below 236 [[0,3580,3580,3276,2668,3456,2996],[2439,0,1534,2335,2403,1891,2003],[2439,1534,0,2335,2403,1891,2003],[2028,2228,2228,0,1680,1844,1904],[972,1848,1848,1232,0,1516,1472],[1328,904,904,964,1084,0,1100],[644,792,792,800,816,876,0]]
  decide +kernel
theorem cert7_703 : Certified 7 864 targets7 G7_703 := by
  apply below 48 [[0,675,432,432,657,555,597],[675,0,627,627,402,600,462],[208,403,0,320,385,283,325],[208,403,320,0,385,283,325],[453,198,405,405,0,318,300],[315,360,267,267,282,0,342],[273,138,225,225,180,258,0]]
  decide +kernel
theorem cert7_704 : Certified 7 864 targets7 G7_704 := by
  apply below 175 [[0,2485,1638,2128,1862,2261,2359],[2465,0,2343,2283,2237,1756,1744],[870,1595,0,1150,1390,1305,1535],[1260,1435,1050,0,1120,1365,1155],[646,1041,942,772,0,883,849],[1061,576,873,1033,899,0,802],[1183,588,1127,847,889,826,0]]
  decide +kernel
theorem cert7_705 : Certified 7 864 targets7 G7_705 := by
  apply below 80 [[0,1270,740,1120,860,1190,1190],[1205,0,1175,1005,1075,800,800],[360,860,0,600,560,780,780],[640,590,500,0,620,510,510],[240,520,320,480,0,440,440],[581,256,551,381,451,0,352],[581,256,551,381,451,352,0]]
  decide +kernel
theorem cert7_706 : Certified 7 864 targets7 G7_706 := by
  apply below 281 [[0,4388,4045,3078,4175,3104,4039],[4252,0,3689,4042,2979,3900,3203],[2459,2239,0,1985,1930,2371,1986],[1002,2102,1495,0,1961,1442,1681],[2089,1029,1430,1951,0,1665,1496],[976,1908,1829,1390,1623,0,1631],[1505,805,1038,1223,1048,1225,0]]
  decide +kernel
theorem cert7_707 : Certified 7 864 targets7 G7_707 := by
  apply below 55 [[0,495,495,627,693,693,726],[255,0,400,332,448,348,431],[255,400,0,332,348,448,431],[363,308,308,0,396,396,319],[447,442,342,414,0,300,293],[447,342,442,414,300,0,293],[484,429,429,341,297,297,0]]
  decide +kernel
theorem cert7_708 : Certified 7 864 targets7 G7_708 := by
  apply below 199 [[0,1864,2444,2755,2673,2116,2551],[996,0,1306,1727,1799,1594,1479],[1472,1202,0,1235,1571,1344,1537],[1843,1683,1295,0,1172,1605,1314],[1749,1743,1619,1160,0,1357,1264],[744,1090,944,1145,909,0,985],[1167,963,1125,842,804,973,0]]
  decide +kernel
theorem cert7_709 : Certified 7 864 targets7 G7_709 := by
  apply below 49 [[0,458,635,592,651,522,649],[257,0,342,332,446,416,433],[410,318,0,397,291,404,322],[354,295,384,0,389,315,321],[427,423,292,403,0,333,306],[193,288,300,224,228,0,237],[319,304,217,229,200,236,0]]
  decide +kernel
theorem cert7_710 : Certified 7 864 targets7 G7_710 := by
  apply below 162 [[0,1607,2122,2324,2213,2316,1957],[901,0,1175,1617,1326,1561,1478],[1286,1045,0,1402,1363,1154,1203],[1516,1515,1430,0,1113,1096,1193],[1015,834,1001,723,0,811,872],[1140,1091,814,728,833,0,865],[551,778,633,595,664,635,0]]
  decide +kernel
theorem cert7_711 : Certified 7 864 targets7 G7_711 := by
  apply below 95 [[0,1349,1292,1292,1178,950,950],[950,0,570,570,665,855,855],[864,541,0,550,788,824,714],[864,541,550,0,788,714,824],[703,589,741,741,0,608,608],[315,619,617,507,448,0,440],[315,619,507,617,448,440,0]]
  decide +kernel
theorem cert7_712 : Certified 7 864 targets7 G7_712 := by
  apply below 107 [[0,1582,1419,1532,1135,1474,1219],[1106,0,773,694,1017,780,981],[877,707,0,905,748,895,792],[1028,666,943,0,995,734,847],[393,751,548,757,0,627,572],[702,484,665,466,597,0,593],[309,547,424,441,404,455,0]]
  decide +kernel
theorem cert7_713 : Certified 7 864 targets7 G7_713 := by
  apply below 81 [[0,1132,1148,1057,859,1146,923],[752,0,508,717,627,566,715],[772,512,0,725,743,550,639],[647,687,691,0,558,569,574],[305,453,565,414,0,551,448],[582,382,362,415,541,0,461],[241,413,333,302,320,343,0]]
  decide +kernel
theorem cert7_714 : Certified 7 864 targets7 G7_714 := by
  apply below 256 [[0,3592,3868,2897,3864,3725,3247],[2232,0,2356,1905,1936,2317,2047],[2580,2428,0,2513,1868,1885,2135],[1042,1410,1946,0,1890,1608,1572],[1960,1392,1252,1841,0,1421,1567],[1774,1726,1222,1512,1374,0,1524],[692,852,868,872,916,920,0]]
  decide +kernel
theorem cert7_715 : Certified 7 864 targets7 G7_715 := by
  apply below 37 [[0,539,476,407,407,501,503],[541,0,513,504,504,394,420],[292,327,0,255,255,313,267],[148,243,180,0,222,205,207],[148,243,180,222,0,205,207],[243,134,239,206,206,0,194],[193,108,141,156,156,142,0]]
  decide +kernel
theorem cert7_716 : Certified 7 864 targets7 G7_716 := by
  apply below 222 [[0,3564,3366,2580,2748,3342,3342],[3456,0,3078,3228,3240,2664,2664],[2094,1914,0,2022,1722,1692,1692],[852,1608,1566,0,1260,1386,1386],[684,1284,930,924,0,1062,1062],[1273,703,895,1045,1057,0,962],[1273,703,895,1045,1057,962,0]]
  decide +kernel
theorem cert7_717 : Certified 7 864 targets7 G7_717 := by
  apply below 55 [[0,755,755,705,605,605,740],[501,0,352,486,490,402,401],[501,352,0,486,402,490,401],[435,470,470,0,380,380,395],[231,370,282,276,0,352,311],[231,282,370,276,352,0,311],[280,195,195,205,225,225,0]]
  decide +kernel
theorem cert7_718 : Certified 7 864 targets7 G7_718 := by
  apply below 253 [[0,3726,3726,3496,3036,3036,3657],[2514,0,1716,2422,2404,2118,1985],[2514,1716,0,2422,2118,2404,1985],[2185,2323,2323,0,1932,1932,1955],[825,1405,1119,1032,0,1144,1193],[825,1119,1405,1032,1144,0,1193],[1426,966,966,1035,1173,1173,0]]
  decide +kernel
theorem cert7_719 : Certified 7 864 targets7 G7_719 := by
  apply below 177 [[0,2286,2425,1946,1948,2433,2365],[1422,0,1507,1280,1210,1227,1483],[1595,1541,0,1261,1575,1256,1200],[742,940,887,0,1130,1159,971],[740,866,1197,1126,0,941,993],[1203,861,856,1133,919,0,904],[1115,1097,780,925,951,884,0]]
  decide +kernel
theorem cert7_720 : Certified 7 864 targets7 G7_720 := by
  apply below 545 [[0,7510,7993,6318,7767,6762,7815],[4710,0,5033,4008,4937,4322,4205],[5293,5133,0,5215,3986,4281,4268],[2418,2908,4015,0,3321,3746,3343],[3699,3669,2618,3153,0,3155,3064],[1974,2334,2193,2858,2435,0,2509],[2975,2165,2128,2403,2292,2457,0]]
  decide +kernel
theorem cert7_721 : Certified 7 864 targets7 G7_721 := by
  apply below 271 [[0,3984,3771,3996,3892,3251,3253],[2659,0,2543,2040,1975,2218,2558],[2378,2475,0,2019,2448,2145,2069],[2023,1392,1439,0,1495,1868,1636],[1880,1288,1829,1456,0,1595,1623],[883,1175,1170,1473,1239,0,1224],[881,1511,1090,1237,1263,1220,0]]
  decide +kernel
theorem cert7_722 : Certified 7 864 targets7 G7_722 := by
  apply below 799 [[0,12474,11805,12172,10165,12244,10609],[8358,0,8067,6250,8079,6686,7039],[7487,7865,0,7759,6536,6599,6840],[5916,4110,5821,0,5133,4832,5101],[2799,4829,3488,4023,0,4067,4000],[4780,3338,3453,3624,3969,0,3993],[2355,2901,2904,3103,3112,3203,0]]
  decide +kernel
theorem cert7_723 : Certified 7 864 targets7 G7_723 := by
  apply below 45 [[0,590,645,495,495,605,605],[370,0,295,325,325,375,375],[435,305,0,390,390,320,320],[180,230,285,0,270,245,245],[180,230,285,270,0,245,245],[283,273,208,238,238,0,216],[283,273,208,238,238,216,0]]
  decide +kernel
theorem cert7_724 : Certified 7 864 targets7 G7_724 := by
  apply below 90 [[0,1380,1270,1300,1300,1080,1080],[960,0,670,700,700,870,870],[810,630,0,810,810,720,720],[624,444,594,0,468,534,534],[624,444,594,468,0,534,534],[285,495,385,415,415,0,390],[285,495,385,415,415,390,0]]
  decide +kernel
theorem cert7_725 : Certified 7 864 targets7 G7_725 := by
  apply below 195 [[0,2710,2260,2865,2775,2775,2420],[1710,0,1500,1455,1755,1755,1530],[860,1100,0,1385,1165,1165,1330],[1425,1015,1345,0,1080,1080,1115],[1307,1287,1097,1052,0,1014,1127],[1307,1287,1097,1052,1014,0,1127],[700,810,1010,835,875,875,0]]
  decide +kernel
theorem cert7_726 : Certified 7 864 targets7 G7_726 := by
  apply below 855 [[0,12725,13380,13010,13010,10875,11355],[8135,0,6815,8265,8265,7250,7310],[6780,4805,0,5090,5090,6315,5535],[6254,6099,4934,0,4788,5369,5429],[6254,6099,4934,4788,0,5369,5429],[2985,3950,5025,4235,4235,0,4260],[2505,3050,3285,3335,3335,3300,0]]
  decide +kernel
theorem cert7_727 : Certified 7 864 targets7 G7_727 := by
  apply below 90 [[0,1325,1355,1355,1170,1170,1365],[845,0,870,870,755,755,740],[647,642,0,504,557,557,542],[647,642,504,0,557,557,542],[342,407,437,437,0,504,447],[342,407,437,437,504,0,447],[525,380,410,410,435,435,0]]
  decide +kernel
theorem cert7_728 : Certified 7 864 targets7 G7_728 := by
  apply below 126 [[0,1981,2023,2023,2037,1764,1764],[1274,0,1302,1302,1106,1148,1148],[980,966,0,756,812,854,854],[980,966,756,0,812,854,854],[798,574,616,616,0,672,672],[396,487,529,529,543,0,540],[396,487,529,529,543,540,0]]
  decide +kernel
theorem cert7_729 : Certified 7 864 targets7 G7_729 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_730 : Certified 7 864 targets7 G7_730 := by
  apply below 3 [[0,57,117,117,117,117,108],[3,0,60,60,60,60,51],[31,28,0,20,16,16,19],[31,28,20,0,16,16,19],[31,28,16,16,0,20,19],[31,28,16,16,20,0,19],[12,9,9,9,9,9,0]]
  decide +kernel
theorem cert7_731 : Certified 7 864 targets7 G7_731 := by
  apply below 15 [[0,110,235,235,235,235,190],[110,0,235,235,235,235,190],[139,139,0,110,88,88,109],[139,139,110,0,88,88,109],[139,139,88,88,0,110,109],[139,139,88,88,110,0,109],[30,30,45,45,45,45,0]]
  decide +kernel
theorem cert7_732 : Certified 7 864 targets7 G7_732 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_733 : Certified 7 864 targets7 G7_733 := by
  apply below 15 [[0,285,620,604,604,540,607],[15,0,335,319,319,255,322],[180,165,0,84,84,120,87],[156,141,76,0,100,96,83],[156,141,76,100,0,96,83],[60,45,80,64,64,0,67],[133,118,53,57,57,73,0]]
  decide +kernel
theorem cert7_734 : Certified 7 864 targets7 G7_734 := by
  apply below 15 [[0,315,651,651,654,654,600],[15,0,336,336,339,339,285],[163,148,0,110,91,91,103],[163,148,110,0,91,91,103],[138,123,63,63,0,66,78],[138,123,63,63,66,0,78],[60,45,51,51,54,54,0]]
  decide +kernel
theorem cert7_735 : Certified 7 864 targets7 G7_735 := by
  apply below 6 [[0,40,113,113,104,104,68],[40,0,113,113,104,104,68],[72,72,0,30,36,36,60],[72,72,30,0,36,36,60],[56,56,29,29,0,40,44],[56,56,29,29,40,0,44],[12,12,45,45,36,36,0]]
  decide +kernel
theorem cert7_736 : Certified 7 864 targets7 G7_736 := by
  apply below 15 [[0,110,270,254,254,257,190],[110,0,270,254,254,257,190],[170,170,0,94,94,97,140],[142,142,82,0,110,91,112],[142,142,82,110,0,91,112],[117,117,57,63,63,0,87],[30,30,80,64,64,67,0]]
  decide +kernel
theorem cert7_737 : Certified 7 864 targets7 G7_737 := by
  apply below 5 [[0,40,87,87,88,88,70],[40,0,87,87,88,88,70],[49,49,0,40,33,33,39],[49,49,40,0,33,33,39],[40,40,23,23,0,24,30],[40,40,23,23,24,0,30],[10,10,17,17,18,18,0]]
  decide +kernel
theorem cert7_738 : Certified 7 864 targets7 G7_738 := by
  apply below 111 [[0,2331,3582,3525,3525,3297,3363],[111,0,1251,1194,1194,966,1032],[1170,1059,0,669,669,903,771],[1073,962,629,0,814,740,740],[1073,962,629,814,0,740,740],[597,486,615,492,492,0,528],[531,420,351,360,360,396,0]]
  decide +kernel
theorem cert7_739 : Certified 7 864 targets7 G7_739 := by
  apply below 21 [[0,150,306,285,285,258,228],[150,0,306,285,285,228,258],[294,294,0,189,189,252,252],[175,175,91,0,140,133,133],[175,175,91,140,0,133,133],[102,72,108,87,87,0,90],[72,102,108,87,87,90,0]]
  decide +kernel
theorem cert7_740 : Certified 7 864 targets7 G7_740 := by
  apply below 93 [[0,723,951,1287,1287,1371,1260],[657,0,1128,1224,1224,1248,1017],[429,672,0,576,576,720,729],[733,736,544,0,620,484,553],[733,736,544,620,0,484,553],[849,792,720,516,516,0,549],[540,363,531,387,387,351,0]]
  decide +kernel
theorem cert7_741 : Certified 7 864 targets7 G7_741 := by
  apply below 78 [[0,627,1218,1161,1161,933,1098],[594,0,1152,1128,1128,1032,966],[762,729,0,471,471,639,540],[676,676,442,0,572,520,520],[676,676,442,572,0,520,520],[288,420,450,360,360,0,396],[354,255,252,261,261,297,0]]
  decide +kernel
theorem cert7_742 : Certified 7 864 targets7 G7_742 := by
  apply below 39 [[0,603,390,390,591,516,537],[585,0,546,546,351,507,429],[182,356,0,286,344,269,290],[182,356,286,0,344,269,290],[399,177,360,360,0,288,276],[210,219,171,171,174,0,186],[189,99,150,150,120,144,0]]
  decide +kernel
theorem cert7_743 : Certified 7 864 targets7 G7_743 := by
  apply below 183 [[0,1650,2391,2487,2487,2511,2010],[858,0,1269,1629,1629,1719,1350],[1503,1173,0,1152,1152,1440,1467],[1583,1517,1136,0,1342,1058,1283],[1583,1517,1136,1342,0,1058,1283],[1647,1647,1464,1098,1098,0,1281],[498,630,843,675,675,633,0]]
  decide +kernel
theorem cert7_744 : Certified 7 864 targets7 G7_744 := by
  apply below 24 [[0,233,357,352,352,332,295],[121,0,244,233,233,189,194],[237,236,0,157,157,209,190],[224,217,149,0,192,172,183],[224,217,149,192,0,172,183],[148,117,145,116,116,0,131],[59,70,74,75,75,79,0]]
  decide +kernel
theorem cert7_745 : Certified 7 864 targets7 G7_745 := by
  apply below 60 [[0,1260,1896,1896,1800,1800,1908],[60,0,636,636,540,540,648],[568,508,0,440,388,388,364],[568,508,440,0,388,388,364],[345,285,261,261,0,330,273],[345,285,261,261,330,0,273],[468,408,252,252,288,288,0]]
  decide +kernel
theorem cert7_746 : Certified 7 864 targets7 G7_746 := by
  apply below 5 [[0,115,173,173,174,165,165],[5,0,58,58,59,50,50],[51,46,0,40,33,36,36],[51,46,40,0,33,36,36],[42,37,23,23,0,27,27],[25,20,18,18,19,0,20],[25,20,18,18,19,20,0]]
  decide +kernel
theorem cert7_747 : Certified 7 864 targets7 G7_747 := by
  apply below 15 [[0,120,219,219,210,180,222],[120,0,219,219,180,210,222],[127,127,0,110,97,97,91],[127,127,110,0,97,97,91],[90,60,69,69,0,90,72],[60,90,69,69,90,0,72],[102,102,63,63,72,72,0]]
  decide +kernel
theorem cert7_748 : Certified 7 864 targets7 G7_748 := by
  apply below 85 [[0,720,1346,1346,1363,1270,1150],[720,0,1346,1346,1363,1150,1270],[782,782,0,680,561,612,612],[782,782,680,0,561,612,612],[629,629,391,391,0,459,459],[410,290,316,316,333,0,360],[290,410,316,316,333,360,0]]
  decide +kernel
theorem cert7_749 : Certified 7 864 targets7 G7_749 := by
  apply below 183 [[0,1716,2844,2664,2664,1944,2655],[792,0,1788,1674,1674,1218,1467],[1908,1776,0,1140,1140,1674,1197],[1604,1538,1016,0,1342,1304,1157],[1604,1538,1016,1342,0,1304,1157],[564,762,1230,984,984,0,1173],[1239,975,717,801,801,1137,0]]
  decide +kernel
theorem cert7_750 : Certified 7 864 targets7 G7_750 := by
  apply below 16 [[0,159,258,245,245,193,236],[77,0,167,158,158,122,137],[174,165,0,107,107,151,122],[151,146,97,0,128,124,115],[151,146,97,128,0,124,115],[43,54,85,68,68,0,71],[84,67,54,57,57,69,0]]
  decide +kernel
theorem cert7_751 : Certified 7 864 targets7 G7_751 := by
  apply below 105 [[0,1045,1578,1578,1555,1599,1265],[515,0,1013,1013,870,1034,820],[966,931,0,840,721,693,791],[966,931,840,0,721,693,791],[725,570,503,503,0,524,670],[777,742,483,483,532,0,602],[295,380,433,433,530,454,0]]
  decide +kernel
theorem cert7_752 : Certified 7 864 targets7 G7_752 := by
  apply below 465 [[0,4935,7449,7449,7542,7185,6225],[2475,0,4854,4854,4947,4200,4020],[4589,4454,0,4030,3317,3584,3794],[4589,4454,4030,0,3317,3584,3794],[3690,3555,2325,2325,0,2685,2895],[2565,2040,1824,1824,1917,0,2160],[1185,1440,1614,1614,1707,1740,0]]
  decide +kernel
theorem cert7_753 : Certified 7 864 targets7 G7_753 := by
  apply below 12 [[0,120,120,180,180,162,162],[56,0,88,104,104,86,86],[56,88,0,104,104,86,86],[117,105,105,0,66,81,81],[117,105,105,66,0,81,81],[69,57,57,51,51,0,66],[69,57,57,51,51,66,0]]
  decide +kernel
theorem cert7_754 : Certified 7 864 targets7 G7_754 := by
  apply below 2 [[0,22,22,33,33,30,30],[10,0,16,19,19,16,16],[10,16,0,19,19,16,16],[21,19,19,0,12,15,15],[21,19,19,12,0,15,15],[10,8,8,7,7,0,8],[10,8,8,7,7,8,0]]
  decide +kernel
theorem cert7_755 : Certified 7 864 targets7 G7_755 := by
  apply below 15 [[0,100,100,150,150,140,115],[92,0,120,134,134,112,111],[92,120,0,134,134,112,111],[147,139,139,0,90,107,118],[147,139,139,90,0,107,118],[100,80,80,70,70,0,95],[53,57,57,59,59,73,0]]
  decide +kernel
theorem cert7_756 : Certified 7 864 targets7 G7_756 := by
  apply below 66 [[0,474,474,711,711,654,570],[436,0,572,640,640,544,538],[436,572,0,640,640,544,538],[693,660,660,0,429,528,561],[693,660,660,429,0,528,561],[360,288,288,252,252,0,306],[210,216,216,219,219,240,0]]
  decide +kernel
theorem cert7_757 : Certified 7 864 targets7 G7_757 := by
  apply below 60 [[0,390,591,591,603,495,495],[390,0,591,591,603,495,495],[566,566,0,520,428,476,476],[566,566,520,0,428,476,476],[450,450,300,300,0,360,360],[246,246,252,252,264,0,312],[246,246,252,252,264,312,0]]
  decide +kernel
theorem cert7_758 : Certified 7 864 targets7 G7_758 := by
  apply below 30 [[0,210,318,318,324,270,270],[210,0,318,318,324,270,270],[305,305,0,280,230,260,260],[305,305,280,0,230,260,260],[243,243,162,162,0,198,198],[105,105,108,108,114,0,120],[105,105,108,108,114,120,0]]
  decide +kernel
theorem cert7_759 : Certified 7 864 targets7 G7_759 := by
  apply below 18 [[0,546,546,414,527,527,530],[174,0,144,156,125,125,128],[174,144,0,156,125,125,128],[18,132,132,0,113,113,116],[115,85,85,97,0,108,93],[115,85,85,97,108,0,93],[94,64,64,76,69,69,0]]
  decide +kernel
theorem cert7_760 : Certified 7 864 targets7 G7_760 := by
  apply below 39 [[0,351,351,468,468,468,468],[189,0,300,297,297,237,237],[189,300,0,237,237,297,297],[292,283,223,0,260,220,220],[292,283,223,260,0,220,220],[292,223,283,220,220,0,260],[292,223,283,220,220,260,0]]
  decide +kernel
theorem cert7_761 : Certified 7 864 targets7 G7_761 := by
  apply below 102 [[0,960,1302,1320,1320,1080,1272],[525,0,672,855,855,846,741],[843,648,0,645,645,834,795],[836,806,620,0,748,662,656],[836,806,620,748,0,662,656],[405,606,618,471,471,0,489],[576,480,558,444,444,468,0]]
  decide +kernel
theorem cert7_762 : Certified 7 864 targets7 G7_762 := by
  apply below 14 [[0,140,196,196,189,189,168],[76,0,128,128,109,109,124],[124,120,0,112,97,97,100],[124,120,112,0,97,97,100],[87,71,67,67,0,84,75],[87,71,67,67,84,0,75],[48,68,52,52,57,57,0]]
  decide +kernel
theorem cert7_763 : Certified 7 864 targets7 G7_763 := by
  apply below 69 [[0,897,897,897,897,690,690],[577,0,506,418,418,541,475],[577,506,0,418,418,541,475],[577,418,418,0,506,475,541],[577,418,418,506,0,475,541],[234,405,405,339,339,0,330],[234,339,339,405,405,330,0]]
  decide +kernel
theorem cert7_764 : Certified 7 864 targets7 G7_764 := by
  apply below 14 [[0,193,194,194,149,188,159],[128,0,94,94,106,118,122],[126,91,0,112,119,98,105],[126,91,112,0,119,98,105],[52,74,90,90,0,78,76],[88,83,66,66,75,0,73],[42,70,56,56,56,56,0]]
  decide +kernel
theorem cert7_765 : Certified 7 864 targets7 G7_765 := by
  apply below 66 [[0,978,978,750,951,951,834],[634,0,572,604,493,493,532],[634,572,0,604,493,493,532],[264,462,462,0,396,396,396],[453,339,339,384,0,429,390],[453,339,339,384,429,0,390],[180,222,222,228,234,234,0]]
  decide +kernel
theorem cert7_766 : Certified 7 864 targets7 G7_766 := by
  apply below 9 [[0,297,297,225,288,288,288],[93,0,78,84,69,69,69],[93,78,0,84,69,69,69],[9,72,72,0,63,63,63],[50,35,35,41,0,39,39],[50,35,35,41,39,0,39],[50,35,35,41,39,39,0]]
  decide +kernel
theorem cert7_767 : Certified 7 864 targets7 G7_767 := by
  apply below 195 [[0,1935,1965,2610,2610,2655,2655],[1035,0,1680,1335,1335,1710,1710],[1005,1620,0,1635,1635,1350,1350],[1570,1195,1555,0,1430,1255,1255],[1570,1195,1555,1430,0,1255,1255],[1239,1194,894,879,879,0,858],[1239,1194,894,879,879,858,0]]
  decide +kernel
theorem cert7_768 : Certified 7 864 targets7 G7_768 := by
  apply below 109 [[0,1132,1554,1554,1266,1549,1520],[596,0,998,998,974,825,868],[958,938,0,872,760,755,774],[958,938,872,0,760,755,774],[462,706,552,552,0,715,614],[731,543,533,533,701,0,571],[544,428,394,394,442,413,0]]
  decide +kernel
theorem cert7_769 : Certified 7 864 targets7 G7_769 := by
  apply below 84 [[0,918,1284,1284,1098,1251,1251],[486,0,834,834,804,723,723],[796,778,0,728,646,643,643],[796,778,728,0,646,643,643],[306,444,342,342,0,387,387],[452,356,332,332,380,0,364],[452,356,332,332,380,364,0]]
  decide +kernel
theorem cert7_770 : Certified 7 864 targets7 G7_770 := by
  apply below 115 [[0,1655,1655,1260,1270,1680,1680],[1025,0,920,845,975,785,785],[1025,920,0,845,975,785,785],[420,635,635,0,610,780,780],[410,745,745,590,0,650,650],[816,551,551,756,646,0,552],[816,551,551,756,646,552,0]]
  decide +kernel
theorem cert7_771 : Certified 7 864 targets7 G7_771 := by
  apply below 537 [[0,8145,8145,6243,8172,6645,8007],[5141,0,4654,4910,3953,4298,4100],[5141,4654,0,4910,3953,4298,4100],[2103,3774,3774,0,3255,3132,3324],[3996,2781,2781,3219,0,3699,3033],[1701,2358,2358,2328,2931,0,2532],[2991,2088,2088,2448,2193,2460,0]]
  decide +kernel
theorem cert7_772 : Certified 7 864 targets7 G7_772 := by
  apply below 132 [[0,2124,2124,1626,2085,2085,1806],[1348,0,1232,1294,1081,1081,1138],[1348,1232,0,1294,1081,1081,1138],[558,1002,1002,0,879,879,852],[785,557,557,647,0,616,659],[785,557,557,647,616,0,659],[378,486,486,492,531,531,0]]
  decide +kernel
theorem cert7_773 : Certified 7 864 targets7 G7_773 := by
  apply below 21 [[0,168,132,132,177,135,165],[168,0,132,132,135,177,165],[128,128,0,154,167,167,143],[128,128,154,0,167,167,143],[177,135,171,171,0,126,138],[135,177,171,171,126,0,138],[117,117,99,99,90,90,0]]
  decide +kernel
theorem cert7_774 : Certified 7 864 targets7 G7_774 := by
  apply below 31 [[0,219,216,216,289,280,275],[213,0,273,273,202,277,236],[202,265,0,248,269,218,231],[202,265,248,0,269,218,231],[281,200,275,275,0,225,226],[200,203,152,152,153,0,163],[151,118,121,121,110,119,0]]
  decide +kernel
theorem cert7_775 : Certified 7 864 targets7 G7_775 := by
  apply below 195 [[0,1352,1861,1861,1865,1527,1606],[1352,0,1861,1861,1527,1865,1606],[1805,1805,0,1690,1460,1460,1565],[1805,1805,1690,0,1460,1460,1565],[1385,1047,1036,1036,0,1352,1171],[1047,1385,1036,1036,1352,0,1171],[630,630,645,645,675,675,0]]
  decide +kernel
theorem cert7_776 : Certified 7 864 targets7 G7_776 := by
  apply below 133 [[0,840,1180,1180,933,1188,1020],[840,0,1180,1180,933,1020,1188],[1140,1140,0,1064,969,912,912],[1140,1140,1064,0,969,912,912],[627,627,703,703,0,855,855],[876,708,640,640,849,0,672],[708,876,640,640,849,672,0]]
  decide +kernel
theorem cert7_777 : Certified 7 864 targets7 G7_777 := by
  apply below 102 [[0,696,972,972,828,822,960],[695,0,978,978,977,802,849],[939,946,0,884,753,812,781],[939,946,884,0,753,812,781],[576,726,534,534,0,696,600],[413,394,436,436,539,0,463],[548,438,402,402,440,460,0]]
  decide +kernel
theorem cert7_778 : Certified 7 864 targets7 G7_778 := by
  apply below 897 [[0,6552,9210,9210,9066,7974,7899],[6552,0,9210,9210,7974,9066,7899],[8878,8878,0,8372,7360,7360,7705],[8878,8878,8372,0,7360,7360,7705],[5214,4122,3840,3840,0,4368,4461],[4122,5214,3840,3840,4368,0,4461],[3105,3105,3243,3243,3519,3519,0]]
  decide +kernel
theorem cert7_779 : Certified 7 864 targets7 G7_779 := by
  apply below 34 [[0,228,228,314,291,291,258],[220,0,272,294,247,247,286],[220,272,0,294,247,247,286],[310,298,298,0,241,241,232],[207,171,171,161,0,204,177],[207,171,171,161,204,0,177],[174,210,210,152,177,177,0]]
  decide +kernel
theorem cert7_780 : Certified 7 864 targets7 G7_780 := by
  apply below 51 [[0,375,375,516,423,486,486],[353,0,442,479,464,410,410],[353,442,0,479,464,410,410],[498,483,483,0,375,399,399],[279,342,342,249,0,297,297],[268,214,214,199,223,0,221],[268,214,214,199,223,221,0]]
  decide +kernel
theorem cert7_781 : Certified 7 864 targets7 G7_781 := by
  apply below 219 [[0,1898,2019,1694,1620,1983,1723],[1898,0,2019,1694,1620,1983,1723],[2063,2063,0,1651,2097,1602,1784],[1218,1218,1131,0,1512,1251,1485],[1136,1136,1569,1504,0,1299,1247],[1475,1475,1050,1219,1275,0,1274],[903,903,920,1141,911,962,0]]
  decide +kernel
theorem cert7_782 : Certified 7 864 targets7 G7_782 := by
  apply below 480 [[0,4480,4772,3797,4673,4088,4115],[4480,0,4772,3797,4673,4088,4115],[4860,4860,0,4905,3765,4020,4215],[2685,2685,3705,0,3060,3525,3090],[3489,3489,2493,2988,0,2985,3054],[2184,2184,2028,2733,2265,0,2379],[1695,1695,1707,1782,1818,1863,0]]
  decide +kernel
theorem cert7_783 : Certified 7 864 targets7 G7_783 := by
  apply below 1005 [[0,10125,10125,7845,8640,8640,10080],[9895,0,9380,9760,8455,8455,8215],[9895,9380,0,9760,8455,8455,8215],[5175,7320,7320,0,6255,6255,6435],[4464,4509,4509,4749,0,5628,4884],[4464,4509,4509,4749,5628,0,4884],[5880,4245,4245,4905,4860,4860,0]]
  decide +kernel
theorem cert7_784 : Certified 7 864 targets7 G7_784 := by
  apply below 469 [[0,5061,5061,3913,5026,4375,4375],[4949,0,4690,4872,4095,4284,4284],[4949,4690,0,4872,4095,4284,4284],[2597,3668,3668,0,3213,3192,3192],[2954,2135,2135,2457,0,2499,2499],[1775,1796,1796,1908,1971,0,2010],[1775,1796,1796,1908,1971,2010,0]]
  decide +kernel
theorem cert7_785 : Certified 7 864 targets7 G7_785 := by
  apply below 30 [[0,260,230,230,230,270,270],[260,0,230,230,230,270,270],[160,160,0,195,195,170,170],[160,160,195,0,195,170,170],[160,160,195,195,0,170,170],[198,198,168,168,168,0,156],[198,198,168,168,168,156,0]]
  decide +kernel
theorem cert7_786 : Certified 7 864 targets7 G7_786 := by
  apply below 60 [[0,560,490,580,580,505,505],[560,0,490,580,580,505,505],[350,350,0,370,370,435,435],[428,428,358,0,336,373,373],[428,428,358,336,0,373,373],[265,265,335,285,285,0,280],[265,265,335,285,285,280,0]]
  decide +kernel
theorem cert7_787 : Certified 7 864 targets7 G7_787 := by
  apply below 21 [[0,210,217,217,188,188,191],[210,0,217,217,188,188,191],[161,161,0,126,139,139,142],[161,161,126,0,139,139,142],[100,100,107,107,0,126,111],[100,100,107,107,126,0,111],[79,79,86,86,87,87,0]]
  decide +kernel
theorem cert7_788 : Certified 7 864 targets7 G7_788 := by
  apply below 105 [[0,1120,1155,1155,1015,1015,1015],[1120,0,1155,1155,1015,1015,1015],[861,861,0,672,756,756,756],[861,861,672,0,756,756,756],[425,425,460,460,0,480,480],[425,425,460,460,480,0,480],[425,425,460,460,480,480,0]]
  decide +kernel
theorem cert7_789 : Certified 7 864 targets7 G7_789 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_790 : Certified 7 864 targets7 G7_790 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_791 : Certified 7 864 targets7 G7_791 := by
  apply below 57 [[0,1197,1862,1862,1710,1710,1843],[57,0,665,665,513,513,646],[602,545,0,330,464,398,355],[602,545,330,0,398,464,355],[303,246,317,251,0,264,265],[303,246,251,317,264,0,265],[456,399,228,228,285,285,0]]
  decide +kernel
theorem cert7_792 : Certified 7 864 targets7 G7_792 := by
  apply below 209 [[0,6460,6460,4807,6099,6099,6194],[2180,0,1320,1971,1799,1535,1534],[2180,1320,0,1971,1535,1799,1534],[209,1653,1653,0,1292,1292,1387],[1269,1249,985,1060,0,1056,1079],[1269,985,1249,1060,1056,0,1079],[1102,722,722,893,817,817,0]]
  decide +kernel
theorem cert7_793 : Certified 7 864 targets7 G7_793 := by
  apply below 14 [[0,432,322,412,412,430,408],[144,0,130,100,100,94,120],[14,110,0,90,90,108,86],[89,65,75,0,84,69,71],[89,65,75,84,0,69,71],[110,62,96,72,72,0,74],[84,84,70,70,70,70,0]]
  decide +kernel
theorem cert7_794 : Certified 7 864 targets7 G7_794 := by
  apply below 180 [[0,5592,5402,5402,5364,4500,5432],[1896,0,1370,1370,1644,1716,1400],[1241,905,0,1170,989,1061,1005],[1241,905,1170,0,989,1061,1005],[1188,1164,974,974,0,1008,1004],[180,1092,902,902,864,0,932],[1016,680,750,750,764,836,0]]
  decide +kernel
theorem cert7_795 : Certified 7 864 targets7 G7_795 := by
  apply below 12 [[0,372,360,360,360,360,300],[96,0,66,66,66,66,84],[82,64,0,78,65,65,70],[82,64,78,0,65,65,70],[82,64,65,65,0,78,70],[82,64,65,65,78,0,70],[12,72,60,60,60,60,0]]
  decide +kernel
theorem cert7_796 : Certified 7 864 targets7 G7_796 := by
  apply below 6 [[0,187,187,187,187,188,162],[44,0,42,35,35,36,38],[44,42,0,35,35,36,38],[44,35,35,0,42,36,38],[44,35,35,42,0,36,38],[36,27,27,27,27,0,30],[6,25,25,25,25,26,0]]
  decide +kernel
theorem cert7_797 : Certified 7 864 targets7 G7_797 := by
  apply below 35 [[0,275,575,480,425,540,540],[275,0,575,425,480,540,540],[525,525,0,455,455,350,350],[180,125,205,0,165,170,170],[125,180,205,165,0,170,170],[252,252,112,182,182,0,154],[252,252,112,182,182,154,0]]
  decide +kernel
theorem cert7_798 : Certified 7 864 targets7 G7_798 := by
  apply below 12 [[0,160,148,148,108,108,140],[160,0,108,108,148,148,140],[97,57,0,90,100,70,77],[97,57,90,0,70,100,77],[57,97,100,70,0,90,77],[57,97,70,100,90,0,77],[60,60,48,48,48,48,0]]
  decide +kernel
theorem cert7_799 : Certified 7 864 targets7 G7_799 := by
  apply below 8 [[0,112,107,75,101,85,100],[112,0,75,107,85,101,100],[72,40,0,72,64,56,56],[40,72,72,0,56,64,56],[46,30,44,36,0,40,38],[30,46,36,44,40,0,38],[44,44,35,35,37,37,0]]
  decide +kernel
theorem cert7_800 : Certified 7 864 targets7 G7_800 := by
  apply below 42 [[0,630,420,420,588,588,546],[602,0,560,560,420,420,532],[207,375,0,330,366,300,291],[207,375,330,0,300,366,291],[281,141,272,206,0,198,211],[281,141,206,272,198,0,211],[224,238,182,182,196,196,0]]
  decide +kernel
theorem cert7_801 : Certified 7 864 targets7 G7_801 := by
  apply below 142 [[0,2200,1465,1659,2099,1952,2017],[2120,0,2025,1931,1507,1912,1617],[755,1395,0,1226,1354,1075,1152],[561,913,838,0,752,737,790],[1033,521,998,784,0,777,758],[832,872,665,715,723,0,737],[731,411,576,602,538,571,0]]
  decide +kernel
theorem cert7_802 : Certified 7 864 targets7 G7_802 := by
  apply below 21 [[0,189,189,252,252,252,252],[111,0,180,183,183,123,123],[111,180,0,123,123,183,183],[164,173,113,0,112,160,132],[164,173,113,112,0,132,160],[164,113,173,160,132,0,112],[164,113,173,132,160,112,0]]
  decide +kernel
theorem cert7_803 : Certified 7 864 targets7 G7_803 := by
  apply below 97 [[0,907,1225,1272,1267,1033,1205],[523,0,626,893,910,852,694],[788,573,0,630,790,809,640],[840,845,635,0,567,641,769],[834,861,794,566,0,613,664],[397,600,610,437,410,0,502],[544,417,416,540,436,477,0]]
  decide +kernel
theorem cert7_804 : Certified 7 864 targets7 G7_804 := by
  apply below 323 [[0,3211,4598,4598,4332,4332,3895],[1805,0,3211,3211,2489,2489,2964],[3034,3053,0,2040,2782,2374,2369],[3034,3053,2040,0,2374,2782,2369],[1956,1519,1970,1562,0,1632,1747],[1956,1519,1562,1970,1632,0,1747],[1121,1596,1159,1159,1349,1349,0]]
  decide +kernel
theorem cert7_805 : Certified 7 864 targets7 G7_805 := by
  apply below 195 [[0,2535,2535,2535,2535,1950,1950],[1667,0,1540,1144,1254,1637,1307],[1667,1540,0,1254,1144,1307,1637],[1667,1144,1254,0,1540,1637,1307],[1667,1254,1144,1540,0,1307,1637],[690,1245,915,1245,915,0,990],[690,915,1245,915,1245,990,0]]
  decide +kernel
theorem cert7_806 : Certified 7 864 targets7 G7_806 := by
  apply below 163 [[0,2281,2228,2270,1730,2184,1856],[1535,0,1123,1045,1489,1391,1255],[1456,1097,0,1386,1170,1156,1416],[1510,1031,1398,0,1488,1186,1206],[622,1127,834,1140,0,886,918],[1020,973,764,782,830,0,884],[496,641,828,606,666,688,0]]
  decide +kernel
theorem cert7_807 : Certified 7 864 targets7 G7_807 := by
  apply below 513 [[0,7695,7695,5814,7353,7353,6498],[5175,0,3510,5061,4728,4026,4263],[5175,3510,0,5061,4026,4728,4263],[2090,3857,3857,0,3021,3021,3154],[3437,3332,2630,2829,0,2808,3019],[3437,2630,3332,2829,2808,0,3019],[1406,1691,1691,1786,1843,1843,0]]
  decide +kernel
theorem cert7_808 : Certified 7 864 targets7 G7_808 := by
  apply below 5 [[0,72,67,67,55,55,66],[72,0,55,55,67,67,66],[32,20,0,30,27,27,26],[32,20,30,0,27,27,26],[20,32,27,27,0,30,26],[20,32,27,27,30,0,26],[30,30,25,25,25,25,0]]
  decide +kernel
theorem cert7_809 : Certified 7 864 targets7 G7_809 := by
  apply below 60 [[0,948,720,720,864,888,888],[924,0,864,864,852,720,720],[255,423,0,390,339,363,363],[255,423,390,0,339,363,363],[384,396,324,324,0,336,336],[334,190,274,274,262,0,260],[334,190,274,274,262,260,0]]
  decide +kernel
theorem cert7_810 : Certified 7 864 targets7 G7_810 := by
  apply below 355 [[0,4828,4828,3905,3905,4686,4686],[3188,0,2400,3133,2533,3002,2522],[3188,2400,0,2533,3133,2522,3002],[1495,2363,1763,0,2280,1861,1981],[1495,1763,2363,2280,0,1981,1861],[2178,2134,1654,1763,1883,0,1800],[2178,1654,2134,1883,1763,1800,0]]
  decide +kernel
theorem cert7_811 : Certified 7 864 targets7 G7_811 := by
  apply below 545 [[0,7957,7957,7739,7739,6540,6540],[5329,0,3900,4956,4176,5109,4459],[5329,3900,0,4176,4956,4459,5109],[3675,3520,2740,0,2990,3065,3195],[3675,2740,3520,2990,0,3195,3065],[1780,2977,2327,2369,2499,0,2470],[1780,2327,2977,2499,2369,2470,0]]
  decide +kernel
theorem cert7_812 : Certified 7 864 targets7 G7_812 := by
  apply below 44 [[0,594,594,484,484,583,583],[390,0,384,394,298,313,313],[390,384,0,298,394,313,313],[188,302,206,0,288,243,243],[188,206,302,288,0,243,243],[275,209,209,231,231,0,264],[275,209,209,231,231,264,0]]
  decide +kernel
theorem cert7_813 : Certified 7 864 targets7 G7_813 := by
  apply below 136 [[0,1972,1972,1938,1938,1632,1632],[1304,0,1248,1032,1032,1272,1064],[1304,1248,0,1032,1032,1064,1272],[935,697,697,0,884,799,799],[935,697,697,884,0,799,799],[448,756,548,618,618,0,624],[448,548,756,618,618,624,0]]
  decide +kernel
theorem cert7_814 : Certified 7 864 targets7 G7_814 := by
  apply below 292 [[0,4256,3388,4136,4136,4112,3620],[2816,0,2772,2220,2220,2664,2276],[1292,2116,0,1736,1736,1660,2000],[1961,1485,1657,0,1898,1601,1681],[1961,1485,1657,1898,0,1601,1681],[1920,1912,1564,1584,1584,0,1692],[1060,1156,1536,1296,1296,1324,0]]
  decide +kernel
theorem cert7_815 : Certified 7 864 targets7 G7_815 := by
  apply below 214 [[0,3322,3242,3242,3226,2724,2840],[2222,0,1740,1740,2088,2146,1870],[1567,1165,0,1498,1265,1351,1355],[1567,1165,1498,0,1265,1351,1355],[1534,1496,1248,1248,0,1290,1350],[748,1270,1050,1050,1006,0,1068],[632,762,822,822,834,836,0]]
  decide +kernel
theorem cert7_816 : Certified 7 864 targets7 G7_816 := by
  apply below 30 [[0,450,450,450,450,390,390],[215,0,210,175,175,185,185],[215,210,0,175,175,185,185],[215,175,175,0,210,185,185],[215,175,175,210,0,185,185],[114,144,144,144,144,0,168],[114,144,144,144,144,168,0]]
  decide +kernel
theorem cert7_817 : Certified 7 864 targets7 G7_817 := by
  apply below 28 [[0,448,448,448,448,392,392],[217,0,210,175,175,189,189],[217,210,0,175,175,189,189],[217,175,175,0,210,189,189],[217,175,175,210,0,189,189],[88,116,116,116,116,0,120],[88,116,116,116,116,120,0]]
  decide +kernel
theorem cert7_818 : Certified 7 864 targets7 G7_818 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_819 : Certified 7 864 targets7 G7_819 := by
  apply below 15 [[0,315,690,600,675,675,675],[15,0,375,285,360,360,360],[190,175,0,130,95,95,95],[60,45,90,0,75,75,75],[139,124,59,79,0,66,66],[139,124,59,79,66,0,66],[139,124,59,79,66,66,0]]
  decide +kernel
theorem cert7_820 : Certified 7 864 targets7 G7_820 := by
  apply below 185 [[0,4255,6580,6045,6510,6510,6165],[185,0,2325,1790,2255,2255,1910],[2060,1875,0,1625,1250,1250,1385],[1035,850,1135,0,945,945,960],[1554,1369,814,999,0,888,999],[1554,1369,814,999,888,0,999],[915,730,655,720,705,705,0]]
  decide +kernel
theorem cert7_821 : Certified 7 864 targets7 G7_821 := by
  apply below 168 [[0,5640,4200,5610,5322,5403,5403],[1848,0,1680,1218,1554,1323,1323],[168,1440,0,1410,1122,1203,1203],[1410,810,1242,0,960,963,963],[1074,1098,906,912,0,939,939],[928,640,760,688,712,0,728],[928,640,760,688,712,728,0]]
  decide +kernel
theorem cert7_822 : Certified 7 864 targets7 G7_822 := by
  apply below 45 [[0,1512,1449,1215,1467,1467,1467],[504,0,441,459,375,375,375],[315,315,0,270,270,270,270],[45,297,234,0,252,252,252],[269,185,206,224,0,210,210],[269,185,206,224,210,0,210],[269,185,206,224,210,210,0]]
  decide +kernel
theorem cert7_823 : Certified 7 864 targets7 G7_823 := by
  apply below 5 [[0,115,165,165,175,175,175],[5,0,50,50,60,60,60],[30,25,0,30,25,25,25],[30,25,30,0,25,25,25],[41,36,26,26,0,24,24],[41,36,26,26,24,0,24],[41,36,26,26,24,24,0]]
  decide +kernel
theorem cert7_824 : Certified 7 864 targets7 G7_824 := by
  apply below 180 [[0,4500,5750,5750,6000,6000,5780],[180,0,1250,1250,1500,1500,1280],[1205,1025,0,1170,965,965,1005],[1205,1025,1170,0,965,965,1005],[1488,1308,998,998,0,936,1028],[1488,1308,998,998,936,0,1028],[980,800,750,750,740,740,0]]
  decide +kernel
theorem cert7_825 : Certified 7 864 targets7 G7_825 := by
  apply below 12 [[0,402,389,389,324,391,391],[102,0,71,71,90,73,73],[87,69,0,84,75,72,72],[87,69,84,0,75,72,72],[12,78,65,65,0,67,67],[71,53,54,54,59,0,56],[71,53,54,54,59,56,0]]
  decide +kernel
theorem cert7_826 : Certified 7 864 targets7 G7_826 := by
  apply below 12 [[0,402,402,404,404,404,348],[93,0,90,77,77,77,81],[93,90,0,77,77,77,81],[76,58,58,0,60,60,64],[76,58,58,60,0,60,64],[76,58,58,60,60,0,64],[12,54,54,56,56,56,0]]
  decide +kernel
theorem cert7_827 : Certified 7 864 targets7 G7_827 := by
  apply below 87 [[0,660,1146,906,1228,1288,1229],[660,0,906,1146,1288,1228,1229],[654,414,0,720,682,502,563],[414,654,720,0,502,682,563],[732,792,678,498,0,480,501],[792,732,498,678,480,0,501],[551,551,377,377,319,319,0]]
  decide +kernel
theorem cert7_828 : Certified 7 864 targets7 G7_828 := by
  apply below 155 [[0,1325,1775,2555,2340,2430,2430],[1205,0,2100,2330,1895,2315,2315],[755,1200,0,1330,1335,1095,1095],[1515,1410,1310,0,995,975,975],[960,635,975,655,0,750,750],[1046,1051,731,631,746,0,682],[1046,1051,731,631,746,682,0]]
  decide +kernel
theorem cert7_829 : Certified 7 864 targets7 G7_829 := by
  apply below 159 [[0,1254,2449,2515,2190,1926,2429],[1254,0,2515,2449,1926,2190,2429],[1489,1555,0,924,1303,1105,992],[1555,1489,924,0,1105,1303,992],[846,582,919,721,0,792,767],[582,846,721,919,792,0,767],[1113,1113,636,636,795,795,0]]
  decide +kernel
theorem cert7_830 : Certified 7 864 targets7 G7_830 := by
  apply below 65 [[0,570,1125,860,1085,1085,1010],[540,0,1065,950,1055,1055,890],[675,645,0,575,440,440,485],[250,370,415,0,345,345,360],[481,481,286,351,0,312,351],[481,481,286,351,312,0,351],[310,220,235,270,255,255,0]]
  decide +kernel
theorem cert7_831 : Certified 7 864 targets7 G7_831 := by
  apply below 2 [[0,40,38,38,18,18,30],[40,0,18,18,38,38,30],[27,7,0,10,25,25,17],[27,7,10,0,25,25,17],[7,27,25,25,0,10,17],[7,27,25,25,10,0,17],[10,10,8,8,8,8,0]]
  decide +kernel
theorem cert7_832 : Certified 7 864 targets7 G7_832 := by
  apply below 72 [[0,1232,1195,667,1125,773,1012],[1232,0,667,1195,773,1125,1012],[840,312,0,792,480,744,576],[312,840,792,0,744,480,576],[558,206,268,532,0,440,382],[206,558,532,268,440,0,382],[396,396,315,315,333,333,0]]
  decide +kernel
theorem cert7_833 : Certified 7 864 targets7 G7_833 := by
  apply below 65 [[0,1090,640,1025,1025,935,790],[1070,0,1050,715,715,925,960],[320,750,0,685,685,535,510],[511,221,491,0,312,366,401],[511,221,491,312,0,366,401],[385,395,305,330,330,0,335],[170,360,210,295,295,265,0]]
  decide +kernel
theorem cert7_834 : Certified 7 864 targets7 G7_834 := by
  apply below 22 [[0,198,198,330,330,363,363],[82,0,120,212,172,225,225],[82,120,0,172,212,225,225],[190,188,148,0,160,113,113],[190,148,188,160,0,113,113],[242,220,220,132,132,0,110],[242,220,220,132,132,110,0]]
  decide +kernel
theorem cert7_835 : Certified 7 864 targets7 G7_835 := by
  apply below 177 [[0,1647,2517,2755,2599,1893,2618],[795,0,1332,1768,1744,1236,1697],[1509,1176,0,1030,1402,1488,1157],[1843,1708,1126,0,1098,1624,1139],[1603,1600,1414,1014,0,1252,1097],[549,744,1152,1192,904,0,989],[1254,1185,801,687,729,969,0]]
  decide +kernel
theorem cert7_836 : Certified 7 864 targets7 G7_836 := by
  apply below 305 [[0,3010,4415,4645,4660,4660,3700],[1550,0,2365,3195,3090,3090,2490],[2665,2075,0,2630,2165,2165,2645],[2915,2925,2650,0,2055,2055,2295],[2252,2142,1507,1377,0,1464,1752],[2252,2142,1507,1377,1464,0,1752],[860,1110,1555,1185,1320,1320,0]]
  decide +kernel
theorem cert7_837 : Certified 7 864 targets7 G7_837 := by
  apply below 84 [[0,780,1296,1368,1368,900,1188],[364,0,868,896,896,560,672],[816,804,0,468,468,660,684],[931,875,511,0,462,819,623],[931,875,511,462,0,819,623],[244,320,484,600,600,0,464],[484,384,460,356,356,416,0]]
  decide +kernel
theorem cert7_838 : Certified 7 864 targets7 G7_838 := by
  apply below 99 [[0,977,1610,1552,1433,1548,1201],[487,0,1065,1055,816,1027,776],[1078,1023,0,638,759,682,935],[992,985,610,0,865,668,801],[607,480,465,599,0,499,536],[756,725,422,436,533,0,589],[263,328,529,423,424,443,0]]
  decide +kernel
theorem cert7_839 : Certified 7 864 targets7 G7_839 := by
  apply below 240 [[0,2530,3930,3640,3920,3920,3230],[1305,0,2700,2085,2625,2625,2130],[2505,2500,0,2245,1745,1745,2030],[1560,1230,1590,0,1320,1320,1410],[1904,1834,1154,1384,0,1248,1494],[1904,1834,1154,1384,1248,0,1494],[605,730,830,865,885,885,0]]
  decide +kernel
theorem cert7_840 : Certified 7 864 targets7 G7_840 := by
  apply below 2 [[0,32,30,30,22,22,28],[32,0,22,22,30,30,28],[15,7,0,10,14,12,11],[15,7,10,0,12,14,11],[7,15,14,12,0,10,11],[7,15,12,14,10,0,11],[12,12,10,10,10,10,0]]
  decide +kernel
theorem cert7_841 : Certified 7 864 targets7 G7_841 := by
  apply below 228 [[0,3744,3575,2639,3354,3457,2833],[3744,0,2639,3575,3354,2833,3457],[1820,884,0,1716,1352,1312,1468],[884,1820,1716,0,1352,1468,1312],[1482,1482,1235,1235,0,1273,1273],[1314,690,924,1080,1002,0,1092],[690,1314,1080,924,1002,1092,0]]
  decide +kernel
theorem cert7_842 : Certified 7 864 targets7 G7_842 := by
  apply below 88 [[0,880,880,1200,1200,1280,1176],[451,0,726,804,562,763,659],[451,726,0,562,804,763,659],[747,780,538,0,726,531,603],[747,538,780,726,0,531,603],[832,744,744,536,536,0,600],[408,320,320,288,288,280,0]]
  decide +kernel
theorem cert7_843 : Certified 7 864 targets7 G7_843 := by
  apply below 191 [[0,1908,1912,2643,2793,2508,2655],[952,0,1522,1285,1633,1392,1649],[948,1514,0,1699,1651,1322,1359],[1647,1245,1667,0,1118,1515,1266],[1805,1601,1627,1126,0,1299,1204],[1056,896,834,1059,835,0,873],[1239,1189,907,846,776,909,0]]
  decide +kernel
theorem cert7_844 : Certified 7 864 targets7 G7_844 := by
  apply below 160 [[0,1653,2349,2436,1867,2215,2264],[855,0,1560,1515,1390,1210,1295],[1503,1512,0,1011,1174,1378,1175],[1596,1473,1017,0,1399,1171,1172],[641,962,794,1013,0,876,889],[965,758,974,761,852,0,829],[808,637,565,556,659,623,0]]
  decide +kernel
theorem cert7_845 : Certified 7 864 targets7 G7_845 := by
  apply below 185 [[0,1850,1850,2479,2479,2516,2516],[1010,0,1650,1729,1179,1656,1326],[1010,1650,0,1179,1729,1326,1656],[1547,1637,1087,0,1540,1159,1269],[1547,1087,1637,1540,0,1269,1159],[1180,1160,830,755,865,0,880],[1180,830,1160,865,755,880,0]]
  decide +kernel
theorem cert7_846 : Certified 7 864 targets7 G7_846 := by
  apply below 313 [[0,3221,4355,4503,3665,4536,4369],[1795,0,2190,3178,2964,3043,2588],[2725,1986,0,2788,2838,2293,2294],[2865,2966,2780,0,2138,2121,2314],[1351,2076,2154,1462,0,1663,1784],[2184,2117,1571,1407,1625,0,1657],[1559,1204,1114,1142,1288,1199,0]]
  decide +kernel
theorem cert7_847 : Certified 7 864 targets7 G7_847 := by
  apply below 169 [[0,1744,2449,1974,2410,2315,2456],[944,0,1665,1550,1314,1291,1624],[1559,1575,0,1205,1209,1450,1135],[714,1090,835,0,1108,941,890],[1130,834,819,1088,0,865,862],[1009,785,1034,895,839,0,861],[1180,1148,749,874,866,891,0]]
  decide +kernel
theorem cert7_848 : Certified 7 864 targets7 G7_848 := by
  apply below 521 [[0,5658,8103,7622,8111,6846,7789],[3078,0,5565,4304,5417,5114,4601],[5183,5225,0,4823,3778,4099,4106],[3350,2612,3471,0,2881,3046,2923],[3927,3813,2514,2969,0,2999,2980],[1890,2738,2063,2362,2227,0,2399],[2793,2185,2030,2199,2168,2359,0]]
  decide +kernel
theorem cert7_849 : Certified 7 864 targets7 G7_849 := by
  apply below 77 [[0,1197,1127,1127,847,847,1106],[819,0,518,518,742,742,581],[715,484,0,660,704,572,561],[715,484,660,0,572,704,561],[275,548,544,412,0,396,457],[275,548,412,544,396,0,457],[406,259,273,273,329,329,0]]
  decide +kernel
theorem cert7_850 : Certified 7 864 targets7 G7_850 := by
  apply below 329 [[0,4882,5140,3617,3621,4902,4649],[3134,0,2034,2575,3035,2300,2815],[3500,2142,0,3157,3185,2282,2485],[1159,1865,2339,0,1660,2269,1896],[1155,2317,2359,1652,0,1953,1820],[2394,1540,1414,2219,1911,0,1715],[2047,1961,1523,1752,1684,1621,0]]
  decide +kernel
theorem cert7_851 : Certified 7 864 targets7 G7_851 := by
  apply below 258 [[0,4170,4015,2989,3823,3203,3898],[2850,0,1795,2641,2071,2543,2068],[2628,1728,0,2562,2382,2178,2028],[1002,1974,1962,0,1536,1488,1650],[1728,1296,1674,1428,0,1512,1440],[788,1448,1150,1060,1192,0,1228],[1458,948,975,1197,1095,1203,0]]
  decide +kernel
theorem cert7_852 : Certified 7 864 targets7 G7_852 := by
  apply below 335 [[0,4824,4824,3685,3685,4891,4891],[3048,0,2880,3013,2413,2251,2371],[3048,2880,0,2413,3013,2371,2251],[1235,2339,1739,0,1800,2286,1926],[1235,1739,2339,1800,0,1926,2286],[2381,1517,1637,2226,1866,0,1680],[2381,1637,1517,1866,2226,1680,0]]
  decide +kernel
theorem cert7_853 : Certified 7 864 targets7 G7_853 := by
  apply below 523 [[0,7824,7972,6054,8047,6498,7802],[4968,0,4828,4002,3967,4888,4060],[5132,4844,0,5076,3793,4142,4094],[2110,2914,3972,0,3865,3174,3308],[3991,2767,2577,3753,0,3183,2979],[1666,2912,2150,2286,2407,0,2474],[2910,2024,2042,2360,2143,2414,0]]
  decide +kernel
theorem cert7_854 : Certified 7 864 targets7 G7_854 := by
  apply below 279 [[0,4288,3233,4259,4305,4094,3463],[2784,0,2715,2103,2019,2562,2295],[1109,2095,0,1728,2060,1641,1660],[2072,1420,1665,0,1502,1551,1921],[2130,1348,2009,1514,0,1583,1693],[1847,1819,1518,1491,1511,0,1618],[879,1215,1200,1524,1284,1281,0]]
  decide +kernel
theorem cert7_855 : Certified 7 864 targets7 G7_855 := by
  apply below 823 [[0,13420,10105,13460,12797,13038,11293],[8756,0,8585,6396,8113,6898,7281],[3531,6675,0,6547,5212,5593,5416],[6700,4300,6361,0,5021,5038,5393],[5823,5803,4812,4807,0,4945,5188],[4882,3406,4011,3642,3763,0,4107],[2343,2995,3040,3203,3212,3313,0]]
  decide +kernel
theorem cert7_856 : Certified 7 864 targets7 G7_856 := by
  apply below 15 [[0,252,231,237,237,195,195],[252,0,231,195,195,237,237],[105,105,0,90,90,90,90],[92,50,71,0,70,77,77],[92,50,71,70,0,77,77],[50,92,71,77,77,0,70],[50,92,71,77,77,70,0]]
  decide +kernel
theorem cert7_857 : Certified 7 864 targets7 G7_857 := by
  apply below 264 [[0,3894,3894,3168,3168,3861,3861],[2502,0,2496,2550,1926,2073,2073],[2502,2496,0,1926,2550,2073,2073],[1200,1974,1350,0,1872,1629,1629],[1200,1350,1974,1872,0,1629,1629],[1430,1034,1034,1166,1166,0,1144],[1430,1034,1034,1166,1166,1144,0]]
  decide +kernel
theorem cert7_858 : Certified 7 864 targets7 G7_858 := by
  apply below 408 [[0,6426,6426,5304,5304,6375,6375],[4158,0,4032,4086,3414,3393,3393],[4158,4032,0,3414,4086,3393,3393],[1416,2466,1794,0,2016,2079,2079],[1416,1794,2466,2016,0,2079,2079],[2431,1717,1717,2023,2023,0,1904],[2431,1717,1717,2023,2023,1904,0]]
  decide +kernel
theorem cert7_859 : Certified 7 864 targets7 G7_859 := by
  apply below 85 [[0,875,1200,995,1170,1235,1235],[475,0,625,780,685,810,810],[750,575,0,755,720,605,605],[355,540,565,0,445,450,450],[510,425,510,425,0,425,425],[589,564,409,444,439,0,408],[589,564,409,444,439,408,0]]
  decide +kernel
theorem cert7_860 : Certified 7 864 targets7 G7_860 := by
  apply below 569 [[0,8465,6820,6836,8529,8200,8339],[5445,0,4335,5417,4328,5195,4424],[2540,3075,0,3942,4049,3434,3469],[2524,4125,3910,0,3279,3236,3479],[4133,2952,3933,3195,0,3155,3216],[3708,3723,3222,3056,3059,0,3181],[3075,2180,2485,2527,2348,2409,0]]
  decide +kernel
theorem cert7_861 : Certified 7 864 targets7 G7_861 := by
  apply below 219 [[0,3465,2754,3342,2940,3399,3399],[2247,0,2229,2145,1827,1824,1824],[1026,1719,0,1344,1614,1443,1443],[1530,1551,1260,0,1362,1317,1317],[840,945,1242,1074,0,1089,1089],[1270,913,1042,1000,1060,0,1022],[1270,913,1042,1000,1060,1022,0]]
  decide +kernel
theorem cert7_862 : Certified 7 864 targets7 G7_862 := by
  apply below 280 [[0,4240,3240,4320,4320,4120,3480],[2715,0,2250,2095,2095,2545,2620],[1115,1650,0,2055,2055,1725,1670],[2128,1428,1988,0,1456,1568,1708],[2128,1428,1988,1456,0,1568,1708],[1860,1810,1590,1500,1500,0,1570],[875,1540,1190,1295,1295,1225,0]]
  decide +kernel
theorem cert7_863 : Certified 7 864 targets7 G7_863 := by
  apply below 871 [[0,13830,13926,13423,11315,11331,13636],[9018,0,6984,8497,7565,8729,7226],[6906,4776,0,5209,6433,5637,5282],[6205,6091,5011,0,5424,5244,5225],[2993,4055,5131,4320,0,4244,4421],[2977,5187,4303,4108,4212,0,4433],[5180,3582,3846,3987,4287,4331,0]]
  decide +kernel
theorem cert7_864 : Certified 7 864 targets7 G7_864 := by
  apply below 214 [[0,3588,3478,2934,3532,3532,3058],[2352,0,2230,2286,1894,1894,1990],[1622,1610,0,1376,1374,1374,1440],[786,1374,1084,0,1168,1168,1144],[1353,951,1051,1137,0,1070,1141],[1353,951,1051,1137,1070,0,1141],[662,830,900,896,924,924,0]]
  decide +kernel
theorem cert7_865 : Certified 7 864 targets7 G7_865 := by
  apply below 86 [[0,888,1310,1004,1203,1203,1266],[456,0,806,740,675,675,810],[850,778,0,750,613,613,580],[340,508,546,0,463,463,454],[531,435,401,455,0,516,429],[531,435,401,455,516,0,429],[606,582,380,458,441,441,0]]
  decide +kernel
theorem cert7_866 : Certified 7 864 targets7 G7_866 := by
  apply below 70 [[0,760,1035,1035,1090,1090,920],[410,0,600,600,720,720,680],[460,375,0,455,380,380,405],[460,375,455,0,380,380,405],[522,502,387,387,0,364,402],[522,502,387,387,364,0,402],[250,360,310,310,300,300,0]]
  decide +kernel
theorem cert7_867 : Certified 7 864 targets7 G7_867 := by
  apply below 10 [[0,160,160,110,110,145,145],[110,0,60,100,100,75,75],[110,60,0,100,100,75,75],[34,74,74,0,48,59,59],[34,74,74,48,0,59,59],[65,45,45,55,55,0,60],[65,45,45,55,55,60,0]]
  decide +kernel
theorem cert7_868 : Certified 7 864 targets7 G7_868 := by
  apply below 276 [[0,4464,3196,4126,4126,4312,3428],[3024,0,2788,2158,2158,2032,2708],[1068,2100,0,1710,1710,2052,1584],[1893,1365,1605,0,1794,1473,1629],[1893,1365,1605,1794,0,1473,1629],[2136,1296,2004,1530,1530,0,1716],[836,1556,1120,1270,1270,1300,0]]
  decide +kernel
theorem cert7_869 : Certified 7 864 targets7 G7_869 := by
  apply below 110 [[0,1350,1725,1725,1800,1800,1510],[470,0,725,725,870,870,720],[795,675,0,770,635,635,695],[795,675,770,0,635,635,695],[888,838,653,653,0,616,718],[888,838,653,653,616,0,718],[310,400,425,425,430,430,0]]
  decide +kernel
theorem cert7_870 : Certified 7 864 targets7 G7_870 := by
  apply below 36 [[0,564,432,432,526,526,532],[372,0,336,336,274,274,280],[153,249,0,234,211,211,217],[153,249,234,0,211,211,217],[241,181,205,205,0,234,201],[241,181,205,205,234,0,201],[196,136,160,160,150,150,0]]
  decide +kernel
theorem cert7_871 : Certified 7 864 targets7 G7_871 := by
  apply below 18 [[0,300,281,281,234,234,284],[204,0,149,149,186,186,152],[132,96,0,126,114,114,108],[132,96,126,0,114,114,108],[60,108,89,89,0,84,92],[60,108,89,89,84,0,92],[108,72,81,81,90,90,0]]
  decide +kernel
theorem cert7_872 : Certified 7 864 targets7 G7_872 := by
  apply below 152 [[0,1824,1824,2204,2204,2280,2280],[672,0,1040,900,900,1080,872],[672,1040,0,900,900,872,1080],[1007,855,855,0,988,817,817],[1007,855,855,988,0,817,817],[1100,1052,844,834,834,0,832],[1100,844,1052,834,834,832,0]]
  decide +kernel
theorem cert7_873 : Certified 7 864 targets7 G7_873 := by
  apply below 234 [[0,2940,3595,3595,3726,3144,3634],[1092,0,1495,1495,1794,1716,1534],[1662,1410,0,1638,1356,1446,1404],[1662,1410,1638,0,1356,1446,1404],[1818,1734,1381,1381,0,1434,1420],[888,1308,1123,1123,1086,0,1162],[1350,1098,1053,1053,1044,1134,0]]
  decide +kernel
theorem cert7_874 : Certified 7 864 targets7 G7_874 := by
  apply below 116 [[0,1856,1856,1798,1798,1508,1508],[916,0,672,684,684,856,744],[916,672,0,684,684,744,856],[841,667,667,0,812,725,725],[841,667,667,812,0,725,725],[396,684,572,570,570,0,560],[396,572,684,570,570,560,0]]
  decide +kernel
theorem cert7_875 : Certified 7 864 targets7 G7_875 := by
  apply below 684 [[0,11544,11182,11182,9372,11296,9780],[5736,0,4318,4318,5388,4432,4716],[5273,4217,0,5130,4565,4389,4613],[5273,4217,5130,0,4565,4389,4613],[2508,4332,3610,3610,0,3724,3648],[4304,3248,3306,3306,3596,0,3644],[2100,2844,2842,2842,2832,2956,0]]
  decide +kernel
theorem cert7_876 : Certified 7 864 targets7 G7_876 := by
  apply below 12 [[0,194,194,168,168,196,196],[91,0,90,79,79,77,77],[91,90,0,79,79,77,77],[48,62,62,0,72,64,64],[48,62,62,72,0,64,64],[74,58,58,62,62,0,60],[74,58,58,62,62,60,0]]
  decide +kernel
theorem cert7_877 : Certified 7 864 targets7 G7_877 := by
  apply below 42 [[0,721,721,728,728,630,630],[343,0,336,287,287,301,301],[343,336,0,287,287,301,301],[280,217,217,0,224,238,238],[280,217,217,224,0,238,238],[138,187,187,194,194,0,192],[138,187,187,194,194,192,0]]
  decide +kernel
theorem cert7_878 : Certified 7 864 targets7 G7_878 := by
  apply below 5 [[0,45,45,48,33,33,39],[45,0,45,33,48,33,39],[45,45,0,33,33,48,39],[48,33,33,0,45,45,39],[33,48,33,45,0,45,39],[33,33,48,45,45,0,39],[15,15,15,15,15,15,0]]
  decide +kernel
theorem cert7_879 : Certified 7 864 targets7 G7_879 := by
  apply below 56 [[0,352,444,444,356,356,456],[352,0,356,356,444,444,456],[447,359,0,462,484,330,375],[447,359,462,0,330,484,375],[359,447,484,330,0,462,375],[359,447,330,484,462,0,375],[336,336,252,252,252,252,0]]
  decide +kernel
theorem cert7_880 : Certified 7 864 targets7 G7_880 := by
  apply below 46 [[0,311,311,397,397,344,398],[316,0,414,434,296,396,354],[316,414,0,296,434,396,354],[398,430,292,0,414,334,340],[398,292,430,414,0,334,340],[232,279,279,221,221,0,246],[226,177,177,167,167,186,0]]
  decide +kernel
theorem cert7_881 : Certified 7 864 targets7 G7_881 := by
  apply below 36 [[0,351,364,247,334,282,299],[351,0,247,364,334,282,299],[364,247,0,351,282,334,299],[247,364,351,0,282,334,299],[238,238,186,186,0,208,212],[186,186,238,238,208,0,212],[117,117,117,117,126,126,0]]
  decide +kernel
theorem cert7_882 : Certified 7 864 targets7 G7_882 := by
  apply below 77 [[0,847,847,1239,1176,1176,1134],[407,0,660,722,725,593,617],[407,660,0,722,593,725,617],[777,700,700,0,525,525,567],[534,523,391,345,0,396,408],[534,391,523,345,396,0,408],[378,301,301,273,294,294,0]]
  decide +kernel
theorem cert7_883 : Certified 7 864 targets7 G7_883 := by
  apply below 19 [[0,114,113,172,134,177,168],[114,0,113,134,172,177,168],[109,109,0,161,161,174,143],[164,126,157,0,152,111,124],[126,164,157,152,0,111,124],[177,177,178,119,119,0,123],[120,120,99,84,84,75,0]]
  decide +kernel
theorem cert7_884 : Certified 7 864 targets7 G7_884 := by
  apply below 353 [[0,2557,3411,2279,3416,2577,3201],[2459,0,2270,3130,3067,3188,2684],[3429,2386,0,3500,2357,3342,2670],[2209,3158,3412,0,3225,2410,2794],[3304,3053,2227,3183,0,2617,2569],[1671,2380,2418,1574,1823,0,1992],[1767,1348,1218,1430,1247,1464,0]]
  decide +kernel
theorem cert7_885 : Certified 7 864 targets7 G7_885 := by
  apply below 280 [[0,2023,2023,2968,2835,2835,2394],[1916,0,2600,2700,2736,2216,2308],[1916,2600,0,2700,2216,2736,2308],[2856,2695,2695,0,2051,2051,2338],[2040,2048,1528,1368,0,1560,1704],[2040,1528,2048,1368,1560,0,1704],[882,903,903,938,987,987,0]]
  decide +kernel
theorem cert7_886 : Certified 7 864 targets7 G7_886 := by
  apply below 129 [[0,1455,2145,1641,2070,1989,1989],[729,0,1314,1200,1317,1119,1119],[1365,1260,0,1212,939,1014,1014],[543,828,894,0,741,777,777],[972,945,621,741,0,738,738],[689,545,494,575,536,0,559],[689,545,494,575,536,559,0]]
  decide +kernel
theorem cert7_887 : Certified 7 864 targets7 G7_887 := by
  apply below 193 [[0,1254,1380,1853,1419,1764,1797],[1206,0,1674,1727,1365,1482,1755],[1308,1650,0,1673,1695,1368,1377],[1783,1705,1675,0,1390,1363,1300],[921,915,1269,962,0,1245,1062],[1260,1026,936,929,1239,0,969],[1299,1305,951,872,1062,975,0]]
  decide +kernel
theorem cert7_888 : Certified 7 864 targets7 G7_888 := by
  apply below 593 [[0,4482,4168,6145,5931,4989,5736],[4254,0,5458,5563,4569,5525,4816],[3996,5514,0,5747,5819,4695,4948],[5893,5539,5667,0,4310,4694,4635],[4287,3153,4347,2918,0,3582,3393],[2421,3185,2299,2378,2658,0,2697],[3156,2464,2540,2307,2457,2685,0]]
  decide +kernel
theorem cert7_889 : Certified 7 864 targets7 G7_889 := by
  apply below 377 [[0,3432,3587,2339,2633,2945,3253],[3432,0,2339,3587,2945,2633,3253],[3685,2437,0,3744,3558,2622,2858],[2437,3685,3744,0,2622,3558,2858],[1759,2071,2586,1650,0,2496,2060],[2071,1759,1650,2586,2496,0,2060],[2291,2291,1798,1798,1972,1972,0]]
  decide +kernel
theorem cert7_890 : Certified 7 864 targets7 G7_890 := by
  apply below 585 [[0,6084,6081,4053,4707,5709,4695],[6084,0,4053,6081,4707,4695,5709],[5957,3929,0,5746,5438,4594,4932],[3929,5957,5746,0,5438,4932,4594],[3015,3015,3870,3870,0,3420,3420],[3209,2195,2218,2556,2612,0,2704],[2195,3209,2556,2218,2612,2704,0]]
  decide +kernel
theorem cert7_891 : Certified 7 864 targets7 G7_891 := by
  apply below 633 [[0,4278,6123,5166,5820,6189,5115],[4406,0,6525,6218,5052,6357,5101],[6071,6345,0,4763,5859,4590,5206],[3570,4494,3219,0,3696,3441,4317],[4112,3216,4203,3584,0,3489,3637],[4601,4641,3054,3449,3609,0,3814],[2555,2413,2698,3353,2785,2842,0]]
  decide +kernel
theorem cert7_892 : Certified 7 864 targets7 G7_892 := by
  apply below 232 [[0,1730,2560,1978,2490,2402,2092],[1679,0,2419,2292,2440,2072,2049],[2480,2390,0,2302,1806,1942,2052],[1263,1628,1667,0,1380,1460,1465],[1815,1816,1211,1420,0,1424,1513],[1343,1064,963,1116,1040,0,1153],[792,800,832,880,888,912,0]]
  decide +kernel
theorem cert7_893 : Certified 7 864 targets7 G7_893 := by
  apply below 319 [[0,3016,2982,2421,3073,2319,2597],[3016,0,2982,2421,2319,3073,2597],[2959,2959,0,3014,2431,2431,2475],[1661,1661,2277,0,1848,1848,2178],[2322,1568,1703,1857,0,2262,1890],[1568,2322,1703,1857,2262,0,1890],[1342,1342,1243,1683,1386,1386,0]]
  decide +kernel
theorem cert7_894 : Certified 7 864 targets7 G7_894 := by
  apply below 935 [[0,9295,9295,7623,7623,9328,8129],[9325,0,9520,9668,7288,7873,8214],[9325,9520,0,7288,9668,7873,8214],[5341,7356,4976,0,7140,6045,6078],[5341,4976,7356,7140,0,6045,6078],[5456,3971,3971,4455,4455,0,4653],[3267,3322,3322,3498,3498,3663,0]]
  decide +kernel
theorem cert7_895 : Certified 7 864 targets7 G7_895 := by
  apply below 1045 [[0,10640,10775,8115,10270,9005,9005],[10640,0,8115,10775,10270,9005,9005],[8125,5465,0,7980,6355,6630,6630],[5465,8125,7980,0,6355,6630,6630],[7370,7370,6105,6105,0,6435,6435],[4631,4631,4906,4906,4961,0,5852],[4631,4631,4906,4906,4961,5852,0]]
  decide +kernel
theorem cert7_896 : Certified 7 864 targets7 G7_896 := by
  apply below 1463 [[0,15960,16135,12145,15372,13678,13678],[15960,0,12145,16135,15372,13678,13678],[12215,8225,0,11970,9527,10143,10143],[8225,12215,11970,0,9527,10143,10143],[11088,11088,9163,9163,0,9856,9856],[5522,5522,5907,5907,5984,0,6270],[5522,5522,5907,5907,5984,6270,0]]
  decide +kernel
theorem cert7_897 : Certified 7 864 targets7 G7_897 := by
  apply below 7 [[0,49,49,49,63,63,63],[47,0,60,60,62,50,50],[47,60,0,60,50,62,50],[47,60,60,0,50,50,62],[45,46,34,34,0,36,36],[45,34,46,34,36,0,36],[45,34,34,46,36,36,0]]
  decide +kernel
theorem cert7_898 : Certified 7 864 targets7 G7_898 := by
  apply below 161 [[0,1491,1491,1281,1211,1211,1498],[1486,0,1495,1220,1527,1228,1255],[1486,1495,0,1220,1228,1527,1255],[903,847,847,0,1113,1113,945],[830,1151,852,1110,0,897,963],[830,852,1151,1110,897,0,963],[868,630,630,693,714,714,0]]
  decide +kernel
theorem cert7_899 : Certified 7 864 targets7 G7_899 := by
  apply below 493 [[0,4872,4918,3966,4255,4916,4104],[4872,0,4918,3966,4255,4104,4916],[4896,4896,0,4998,4097,4114,4114],[2754,2754,3808,0,3621,3162,3162],[2227,2227,2091,2805,0,2397,2397],[2882,2070,2102,2340,2391,0,2436],[2070,2882,2102,2340,2391,2436,0]]
  decide +kernel
theorem cert7_900 : Certified 7 864 targets7 G7_900 := by
  apply below 85 [[0,900,900,904,754,754,787],[900,0,900,754,904,754,787],[900,900,0,754,754,904,787],[536,386,386,0,450,450,453],[386,536,386,450,0,450,453],[386,386,536,450,450,0,453],[323,323,323,357,357,357,0]]
  decide +kernel
theorem cert7_901 : Certified 7 864 targets7 G7_901 := by
  apply below 200 [[0,1344,1739,1355,1693,1501,1772],[1344,0,1355,1739,1501,1693,1772],[1729,1345,0,1824,1706,1418,1437],[1345,1729,1824,0,1418,1706,1437],[1199,1007,1222,934,0,1056,1003],[1007,1199,934,1222,1056,0,1003],[1300,1300,975,975,1025,1025,0]]
  decide +kernel
theorem cert7_902 : Certified 7 864 targets7 G7_902 := by
  apply below 161 [[0,1190,1190,1323,1561,1561,1526],[1150,0,1495,1472,1541,1242,1311],[1150,1495,0,1472,1242,1541,1311],[861,1050,1050,0,875,875,931],[1117,1137,838,893,0,897,914],[1117,838,1137,893,897,0,914],[840,665,665,707,672,672,0]]
  decide +kernel
theorem cert7_903 : Certified 7 864 targets7 G7_903 := by
  apply below 385 [[0,2520,3605,2765,2800,3570,3570],[2520,0,2765,3605,2800,3570,3570],[3475,2635,0,3360,3275,2725,2725],[2635,3475,3360,0,3275,2725,2725],[1760,1760,2365,2365,0,2090,2090],[2574,2574,1859,1859,2134,0,1848],[2574,2574,1859,1859,2134,1848,0]]
  decide +kernel
theorem cert7_904 : Certified 7 864 targets7 G7_904 := by
  apply below 641 [[0,4748,6421,5019,6206,4976,6115],[4612,0,6041,6069,4916,5844,5215],[6241,5997,0,4916,4855,5887,4972],[3327,4513,3404,0,4463,3545,3826],[4506,3352,3335,4455,0,3788,3627],[3188,4192,4279,3449,3700,0,3765],[3427,2663,2464,2830,2639,2865,0]]
  decide +kernel
theorem cert7_905 : Certified 7 864 targets7 G7_905 := by
  apply below 72 [[0,720,585,732,588,705,627],[720,0,585,588,732,705,627],[405,405,0,537,537,456,462],[548,404,533,0,432,429,463],[404,548,533,432,0,429,463],[509,509,440,417,417,0,454],[251,251,266,271,271,274,0]]
  decide +kernel
theorem cert7_906 : Certified 7 864 targets7 G7_906 := by
  apply below 82 [[0,584,770,651,651,744,762],[586,0,810,756,756,628,672],[764,802,0,622,622,754,642],[441,544,418,0,533,470,475],[441,544,418,533,0,470,475],[530,412,546,466,466,0,460],[434,342,320,357,357,346,0]]
  decide +kernel
theorem cert7_907 : Certified 7 864 targets7 G7_907 := by
  apply below 492 [[0,3834,5292,4092,4374,5013,5013],[3726,0,4986,4794,4908,4287,4287],[5124,4926,0,4848,4122,4089,4089],[2628,3438,3552,0,2970,3105,3105],[2178,2820,2094,2238,0,2403,2403],[2813,2195,2057,2369,2399,0,2296],[2813,2195,2057,2369,2399,2296,0]]
  decide +kernel
theorem cert7_908 : Certified 7 864 targets7 G7_908 := by
  apply below 689 [[0,6422,5162,5500,6537,5185,6285],[6422,0,5500,5162,5185,6537,6285],[3522,3860,0,4732,4781,3767,4009],[3860,3522,4732,0,3767,4781,4009],[4877,3525,4761,3747,0,4056,3830],[3525,4877,3747,4761,4056,0,3830],[4505,4505,3869,3869,3710,3710,0]]
  decide +kernel
theorem cert7_909 : Certified 7 864 targets7 G7_909 := by
  apply below 264 [[0,2630,2220,2126,2570,2254,2624],[2627,0,2117,2688,2586,2284,2199],[1560,1460,0,1964,1652,1924,1664],[1451,2016,1949,0,1578,1612,1695],[1847,1866,1589,1530,0,1630,1587],[1155,1188,1485,1188,1254,0,1287],[1520,1098,1220,1266,1206,1282,0]]
  decide +kernel
theorem cert7_910 : Certified 7 864 targets7 G7_910 := by
  apply below 1053 [[0,10556,10663,8479,10300,8741,9105],[10556,0,8479,10663,10300,9105,8741],[8013,5829,0,6552,6273,7710,6618],[5829,8013,6552,0,6273,6618,7710],[7452,7452,6075,6075,0,6561,6561],[4391,4755,6010,4918,5059,0,5096],[4755,4391,4918,6010,5059,5096,0]]
  decide +kernel
theorem cert7_911 : Certified 7 864 targets7 G7_911 := by
  apply below 1543 [[0,16485,13218,16054,14180,16383,14263],[16425,0,16683,16129,13655,13698,14308],[9102,12627,0,9856,12092,10575,10585],[11606,11741,9524,0,10276,9929,10389],[7420,6955,9448,7964,0,8053,8183],[9567,6942,7875,7561,7997,0,8200],[5747,5852,6185,6321,6427,6500,0]]
  decide +kernel
theorem cert7_912 : Certified 7 864 targets7 G7_912 := by
  apply below 323 [[0,3420,3359,2934,2934,3423,2853],[3420,0,3359,2934,2934,2853,3423],[2431,2431,0,2125,2125,2074,2074],[1530,1530,1649,0,1938,1683,1683],[1530,1530,1649,1938,0,1683,1683],[2007,1437,1586,1671,1671,0,1710],[1437,2007,1586,1671,1671,1710,0]]
  decide +kernel
theorem cert7_913 : Certified 7 864 targets7 G7_913 := by
  apply below 2261 [[0,25536,25025,25487,21231,22169,22169],[25536,0,25025,21231,25487,22169,22169],[18207,18207,0,15470,15470,16184,16184],[15057,10801,11858,0,12768,12810,12810],[10801,15057,11858,12768,0,12810,12810],[9095,9095,9928,10166,10166,0,10336],[9095,9095,9928,10166,10166,10336,0]]
  decide +kernel
theorem cert7_914 : Certified 7 864 targets7 G7_914 := by
  apply below 16 [[0,168,158,158,130,130,140],[168,0,130,130,158,158,140],[115,87,0,112,98,98,101],[115,87,112,0,98,98,101],[87,115,98,98,0,112,101],[87,115,98,98,112,0,101],[56,56,60,60,60,60,0]]
  decide +kernel
theorem cert7_915 : Certified 7 864 targets7 G7_915 := by
  apply below 18 [[0,306,234,234,288,288,288],[198,0,180,180,150,150,150],[81,135,0,126,117,117,117],[81,135,126,0,117,117,117],[104,74,86,86,0,84,84],[104,74,86,86,84,0,84],[104,74,86,86,84,84,0]]
  decide +kernel
theorem cert7_916 : Certified 7 864 targets7 G7_916 := by
  apply below 340 [[0,3420,2520,2650,2650,3360,3360],[3340,0,2740,3130,3130,2540,2540],[1640,1940,0,1950,1950,2400,2400],[1705,2265,1885,0,2210,1945,1945],[1705,2265,1885,2210,0,1945,1945],[2464,1724,2384,1994,1994,0,1768],[2464,1724,2384,1994,1994,1768,0]]
  decide +kernel
theorem cert7_917 : Certified 7 864 targets7 G7_917 := by
  apply below 262 [[0,2798,2712,2164,2164,2222,2674],[2746,0,2098,2586,2586,2280,2172],[1992,1430,0,1636,1636,1918,1586],[1413,1887,1605,0,1834,1619,1651],[1413,1887,1605,1834,0,1619,1651],[1082,1192,1498,1230,1230,0,1292],[1526,1076,1158,1254,1254,1284,0]]
  decide +kernel
theorem cert7_918 : Certified 7 864 targets7 G7_918 := by
  apply below 32 [[0,364,281,281,347,347,302],[356,0,337,337,283,283,298],[184,248,0,240,216,216,216],[184,248,240,0,216,216,216],[198,142,164,164,0,160,170],[198,142,164,164,160,0,170],[118,122,129,129,135,135,0]]
  decide +kernel
theorem cert7_919 : Certified 7 864 targets7 G7_919 := by
  apply below 44 [[0,312,402,402,350,350,420],[312,0,350,350,402,402,420],[287,235,0,286,247,247,239],[287,235,286,0,247,247,239],[235,287,247,247,0,286,239],[235,287,247,247,286,0,239],[308,308,242,242,242,242,0]]
  decide +kernel
theorem cert7_920 : Certified 7 864 targets7 G7_920 := by
  apply below 66 [[0,510,570,570,684,666,666],[498,0,648,648,678,576,576],[375,465,0,462,387,411,411],[375,465,462,0,387,411,411],[492,498,390,390,0,402,402],[370,292,310,310,298,0,308],[370,292,310,310,298,308,0]]
  decide +kernel
theorem cert7_921 : Certified 7 864 targets7 G7_921 := by
  apply below 282 [[0,2376,2264,2759,2759,2858,2410],[1656,0,2072,1727,1727,1658,2050],[1544,2072,0,1755,1755,2106,1714],[1994,1682,1710,0,1974,1632,1744],[1994,1682,1710,1974,0,1632,1744],[2126,1646,2094,1665,1665,0,1792],[1230,1590,1254,1329,1329,1344,0]]
  decide +kernel
theorem cert7_922 : Certified 7 864 targets7 G7_922 := by
  apply below 206 [[0,1760,2155,2155,2234,1896,1906],[1210,0,1370,1370,1644,1606,1406],[1565,1330,0,1545,1279,1361,1386],[1565,1330,1545,0,1279,1361,1386],[1666,1626,1301,1301,0,1342,1412],[984,1244,1039,1039,998,0,1090],[764,814,834,834,838,860,0]]
  decide +kernel
theorem cert7_923 : Certified 7 864 targets7 G7_923 := by
  apply below 172 [[0,1852,1796,1796,1564,1564,1516],[1388,0,1084,1084,1152,1152,1344],[1309,1061,0,1290,1133,1133,1145],[1309,1061,1290,0,1133,1133,1145],[812,864,868,868,0,1032,888],[812,864,868,868,1032,0,888],[764,1056,880,880,888,888,0]]
  decide +kernel
theorem cert7_924 : Certified 7 864 targets7 G7_924 := by
  apply below 301 [[0,3451,3346,3346,2821,2954,2954],[2597,0,2023,2023,2506,2191,2191],[2450,1981,0,2408,2135,2156,2156],[2450,1981,2408,0,2135,2156,2156],[1435,1974,1645,1645,0,1701,1701],[1206,1297,1304,1304,1339,0,1376],[1206,1297,1304,1304,1339,1376,0]]
  decide +kernel
theorem cert7_925 : Certified 7 864 targets7 G7_925 := by
  apply below 18 [[0,150,150,150,175,175,178],[102,0,126,126,109,109,112],[102,126,0,126,109,109,112],[102,126,126,0,109,109,112],[126,108,108,108,0,126,108],[126,108,108,108,126,0,108],[102,84,84,84,81,81,0]]
  decide +kernel
theorem cert7_926 : Certified 7 864 targets7 G7_926 := by
  apply below 36 [[0,318,374,374,327,327,380],[222,0,236,236,279,279,242],[271,229,0,270,238,238,231],[271,229,270,0,238,238,231],[168,216,182,182,0,180,188],[168,216,182,182,180,0,188],[220,178,174,174,187,187,0]]
  decide +kernel
theorem cert7_927 : Certified 7 864 targets7 G7_927 := by
  apply below 630 [[0,6965,6965,6060,6060,7070,6150],[5075,0,5040,4415,4415,4305,4505],[5075,5040,0,4415,4415,4305,4505],[3156,3401,3401,0,4032,3506,3546],[3156,3401,3401,4032,0,3506,3546],[4130,3255,3255,3470,3470,0,3560],[2490,2735,2735,2790,2790,2840,0]]
  decide +kernel
theorem cert7_928 : Certified 7 864 targets7 G7_928 := by
  apply below 252 [[0,2954,2954,2996,2604,2604,2604],[2163,0,2142,1827,1911,1911,1911],[2163,2142,0,1827,1911,1911,1911],[1764,1386,1386,0,1512,1512,1512],[1068,1166,1166,1208,0,1224,1224],[1068,1166,1166,1208,1224,0,1224],[1068,1166,1166,1208,1224,1224,0]]
  decide +kernel
theorem cert7_929 : Certified 7 864 targets7 G7_929 := by
  apply below 14 [[0,105,105,90,90,90,94],[105,0,105,90,90,90,94],[105,105,0,90,90,90,94],[90,90,90,0,105,105,94],[90,90,90,105,0,105,94],[90,90,90,105,105,0,94],[56,56,56,56,56,56,0]]
  decide +kernel
theorem cert7_930 : Certified 7 864 targets7 G7_930 := by
  apply below 6 [[0,54,54,54,64,64,64],[36,0,45,45,40,40,40],[36,45,0,45,40,40,40],[36,45,45,0,40,40,40],[36,30,30,30,0,30,30],[36,30,30,30,30,0,30],[36,30,30,30,30,30,0]]
  decide +kernel
theorem cert7_931 : Certified 7 864 targets7 G7_931 := by
  apply below 15 [[0,105,105,90,90,90,90],[105,0,105,90,90,90,90],[105,105,0,90,90,90,90],[92,92,92,0,112,112,84],[92,92,92,112,0,84,112],[92,92,92,112,84,0,112],[92,92,92,84,112,112,0]]
  decide +kernel
theorem cert7_932 : Certified 7 864 targets7 G7_932 := by
  apply below 230 [[0,1800,1498,1498,1498,1786,1486],[1800,0,1498,1498,1498,1486,1786],[1472,1472,0,1725,1725,1518,1518],[1472,1472,1725,0,1725,1518,1518],[1472,1472,1725,1725,0,1518,1518],[1394,1094,1152,1152,1152,0,1200],[1094,1394,1152,1152,1152,1200,0]]
  decide +kernel
theorem cert7_933 : Certified 7 864 targets7 G7_933 := by
  apply below 84 [[0,582,582,582,693,693,606],[570,0,672,672,591,591,600],[570,672,0,672,591,591,600],[570,672,672,0,591,591,600],[539,449,449,449,0,448,473],[539,449,449,449,448,0,473],[354,360,360,360,375,375,0]]
  decide +kernel
theorem cert7_934 : Certified 7 864 targets7 G7_934 := by
  apply below 35 [[0,280,280,245,245,245,245],[280,0,280,245,245,245,245],[280,280,0,245,245,245,245],[187,187,187,0,224,192,192],[187,187,187,224,0,192,192],[187,187,187,192,192,0,224],[187,187,187,192,192,224,0]]
  decide +kernel
theorem cert7_935 : Certified 7 864 targets7 G7_935 := by
  apply below 70 [[0,595,595,520,520,530,530],[595,0,595,520,520,530,530],[595,595,0,520,520,530,530],[398,398,398,0,476,418,418],[398,398,398,476,0,418,418],[320,320,320,330,330,0,340],[320,320,320,330,330,340,0]]
  decide +kernel
theorem cert7_936 : Certified 7 864 targets7 G7_936 := by
  apply below 7 [[0,63,63,56,56,56,56],[63,0,63,56,56,56,56],[63,63,0,56,56,56,56],[34,34,34,0,36,36,36],[34,34,34,36,0,36,36],[34,34,34,36,36,0,36],[34,34,34,36,36,36,0]]
  decide +kernel
theorem cert7_937 : Certified 7 864 targets7 G7_937 := by
  apply discard [true,false,false,false,false,false,false]
  decide +kernel
theorem cert7_938 : Certified 7 864 targets7 G7_938 := by
  apply discard [true,true,false,false,false,false,false]
  decide +kernel
theorem cert7_939 : Certified 7 864 targets7 G7_939 := by
  apply below 5 [[0,115,240,240,240,240,220],[5,0,125,125,125,125,105],[48,43,0,24,24,24,28],[48,43,24,0,24,24,28],[48,43,24,24,0,24,28],[48,43,24,24,24,0,28],[20,15,20,20,20,20,0]]
  decide +kernel
theorem cert7_940 : Certified 7 864 targets7 G7_940 := by
  apply below 30 [[0,750,1140,1140,1140,1080,1080],[30,0,390,390,390,330,330],[264,234,0,156,156,174,174],[264,234,156,0,156,174,174],[264,234,156,156,0,174,174],[155,125,125,125,125,0,130],[155,125,125,125,125,130,0]]
  decide +kernel
theorem cert7_941 : Certified 7 864 targets7 G7_941 := by
  apply below 45 [[0,1215,1620,1620,1560,1560,1560],[45,0,405,405,345,345,345],[396,351,0,252,276,276,276],[396,351,252,0,276,276,276],[260,215,200,200,0,210,210],[260,215,200,200,210,0,210],[260,215,200,200,210,210,0]]
  decide +kernel
theorem cert7_942 : Certified 7 864 targets7 G7_942 := by
  apply below 4 [[0,144,116,140,140,140,140],[36,0,32,26,26,26,26],[4,28,0,24,24,24,24],[25,19,21,0,20,20,20],[25,19,21,20,0,20,20],[25,19,21,20,20,0,20],[25,19,21,20,20,20,0]]
  decide +kernel
theorem cert7_943 : Certified 7 864 targets7 G7_943 := by
  apply below 3 [[0,108,108,108,108,108,93],[20,0,16,16,16,16,17],[20,16,0,16,16,16,17],[20,16,16,0,16,16,17],[20,16,16,16,0,16,17],[20,16,16,16,16,0,17],[3,15,15,15,15,15,0]]
  decide +kernel
theorem cert7_944 : Certified 7 864 targets7 G7_944 := by
  apply discard [true,true,true,false,false,false,false]
  decide +kernel
theorem cert7_945 : Certified 7 864 targets7 G7_945 := by
  apply below 3 [[0,20,34,82,82,82,73],[20,0,34,82,82,82,73],[6,6,0,48,48,48,39],[48,48,42,0,15,15,21],[48,48,42,15,0,15,21],[48,48,42,15,15,0,21],[27,27,21,9,9,9,0]]
  decide +kernel
theorem cert7_946 : Certified 7 864 targets7 G7_946 := by
  apply below 60 [[0,440,1270,1270,760,1180,1180],[440,0,1270,1270,760,1180,1180],[765,765,0,330,645,405,405],[765,765,330,0,645,405,405],[120,120,510,510,0,420,420],[492,492,222,222,372,0,264],[492,492,222,222,372,264,0]]
  decide +kernel
theorem cert7_947 : Certified 7 864 targets7 G7_947 := by
  apply below 5 [[0,40,100,95,95,95,70],[40,0,100,95,95,95,70],[60,60,0,35,35,35,50],[41,41,21,0,24,24,31],[41,41,21,24,0,24,31],[41,41,21,24,24,0,31],[10,10,30,25,25,25,0]]
  decide +kernel
theorem cert7_948 : Certified 7 864 targets7 G7_948 := by
  apply below 15 [[0,130,290,290,290,290,230],[130,0,290,290,290,290,230],[126,126,0,78,78,78,96],[126,126,78,0,78,78,96],[126,126,78,78,0,78,96],[126,126,78,78,78,0,96],[30,30,60,60,60,60,0]]
  decide +kernel
theorem cert7_949 : Certified 7 864 targets7 G7_949 := by
  apply below 55 [[0,480,850,730,900,900,900],[480,0,730,850,900,900,900],[350,230,0,360,290,290,290],[230,350,360,0,290,290,290],[396,396,286,286,0,264,264],[396,396,286,286,264,0,264],[396,396,286,286,264,264,0]]
  decide +kernel
theorem cert7_950 : Certified 7 864 targets7 G7_950 := by
  apply below 85 [[0,780,1495,1495,1495,1390,1260],[780,0,1495,1495,1495,1260,1390],[663,663,0,442,442,493,493],[663,663,442,0,442,493,493],[663,663,442,442,0,493,493],[430,300,365,365,365,0,390],[300,430,365,365,365,390,0]]
  decide +kernel
theorem cert7_951 : Certified 7 864 targets7 G7_951 := by
  apply below 4 [[0,40,40,80,80,80,68],[15,0,22,51,51,51,39],[15,22,0,51,51,51,39],[52,48,48,0,22,22,32],[52,48,48,22,0,22,32],[52,48,48,22,22,0,32],[20,16,16,12,12,12,0]]
  decide +kernel
theorem cert7_952 : Certified 7 864 targets7 G7_952 := by
  apply below 76 [[0,760,760,1406,1406,1292,1292],[296,0,440,866,866,796,708],[296,440,0,866,866,708,796],[893,817,817,0,418,513,513],[893,817,817,418,0,513,513],[556,524,436,290,290,0,352],[556,436,524,290,290,352,0]]
  decide +kernel
theorem cert7_953 : Certified 7 864 targets7 G7_953 := by
  apply below 34 [[0,348,609,609,400,574,542],[156,0,393,393,244,370,314],[399,375,0,204,355,241,269],[399,375,204,0,355,241,269],[104,140,269,269,0,222,214],[266,254,143,143,210,0,184],[178,142,115,115,146,128,0]]
  decide +kernel
theorem cert7_954 : Certified 7 864 targets7 G7_954 := by
  apply below 305 [[0,3130,5260,3580,4895,4985,4985],[1430,0,3330,2250,2725,3175,3175],[3380,3150,0,3000,2155,2125,2125],[980,1350,2280,0,2155,1885,1885],[2185,1715,1325,2045,0,1530,1530],[2287,2177,1307,1787,1542,0,1464],[2287,2177,1307,1787,1542,1464,0]]
  decide +kernel
theorem cert7_955 : Certified 7 864 targets7 G7_955 := by
  apply below 240 [[0,2590,4260,4090,4090,3170,3880],[1245,0,2775,2670,2670,2010,2265],[2760,2620,0,1780,1780,2420,1960],[1929,1854,1119,0,1248,1524,1389],[1929,1854,1119,1248,0,1524,1389],[665,850,1415,1180,1180,0,1165],[1320,1050,900,990,990,1110,0]]
  decide +kernel
theorem cert7_956 : Certified 7 864 targets7 G7_956 := by
  apply below 105 [[0,1135,1705,1755,1755,1755,1385],[555,0,960,1140,1140,1140,900],[765,600,0,570,570,570,720],[819,784,574,0,546,546,644],[819,784,574,546,0,546,644],[819,784,574,546,546,0,644],[305,400,580,500,500,500,0]]
  decide +kernel
theorem cert7_957 : Certified 7 864 targets7 G7_957 := by
  apply below 155 [[0,1775,2740,2740,2740,2605,2255],[885,0,1805,1805,1805,1530,1460],[1292,1247,0,868,868,957,1027],[1292,1247,868,0,868,957,1027],[1292,1247,868,868,0,957,1027],[895,710,695,695,695,0,770],[405,500,625,625,625,630,0]]
  decide +kernel
theorem cert7_958 : Certified 7 864 targets7 G7_958 := by
  apply below 65 [[0,715,715,975,975,975,975],[365,0,600,620,620,500,500],[365,600,0,500,500,620,620],[441,436,316,0,312,336,336],[441,436,316,312,0,336,336],[441,316,436,336,336,0,312],[441,316,436,336,336,312,0]]
  decide +kernel
theorem cert7_959 : Certified 7 864 targets7 G7_959 := by
  apply below 545 [[0,6140,6940,8475,8635,8635,8310],[3220,0,5350,4545,5615,5615,4770],[2420,3750,0,3875,3125,3125,3320],[3875,2865,3795,0,3020,3020,3085],[4027,3927,3037,3012,0,2834,3107],[4027,3927,3037,3012,2834,0,3107],[2870,2250,2400,2245,2275,2275,0]]
  decide +kernel
theorem cert7_960 : Certified 7 864 targets7 G7_960 := by
  apply below 420 [[0,4950,7080,7080,5970,6795,6795],[2610,0,4650,4650,4380,3945,3945],[3336,3246,0,2352,2586,2571,2571],[3336,3246,2352,0,2586,2571,2571],[1590,2340,1950,1950,0,2085,2085],[2375,1865,1895,1895,2045,0,1960],[2375,1865,1895,1895,2045,1960,0]]
  decide +kernel
theorem cert7_961 : Certified 7 864 targets7 G7_961 := by
  apply below 60 [[0,1050,1050,720,720,960,960],[705,0,390,645,645,495,495],[705,390,0,645,645,495,495],[216,486,486,0,312,396,396],[216,486,486,312,0,396,396],[340,220,220,280,280,0,260],[340,220,220,280,280,260,0]]
  decide +kernel
theorem cert7_962 : Certified 7 864 targets7 G7_962 := by
  apply below 264 [[0,4512,3168,3168,4296,4296,4152],[2976,0,2712,2712,1968,1968,2136],[979,2059,0,1430,1986,1700,1699],[979,2059,1430,0,1700,1986,1699],[2035,1243,1914,1628,0,1430,1507],[2035,1243,1628,1914,1430,0,1507],[1464,984,1200,1200,1080,1080,0]]
  decide +kernel
theorem cert7_963 : Certified 7 864 targets7 G7_963 := by
  apply below 69 [[0,1212,866,1169,928,1130,1130],[804,0,746,545,724,590,590],[282,570,0,555,426,474,474],[567,351,537,0,459,423,423],[220,424,302,353,0,356,356],[410,278,338,305,344,0,322],[410,278,338,305,344,322,0]]
  decide +kernel
theorem cert7_964 : Certified 7 864 targets7 G7_964 := by
  apply below 115 [[0,1380,1380,1840,1840,1840,1840],[440,0,650,850,850,720,720],[440,650,0,720,720,850,850],[864,814,684,0,598,624,624],[864,814,684,598,0,624,624],[864,684,814,624,624,0,598],[864,684,814,624,624,598,0]]
  decide +kernel
theorem cert7_965 : Certified 7 864 targets7 G7_965 := by
  apply below 895 [[0,11235,14820,14980,14980,12035,14505],[3745,0,5965,7105,7105,5700,6070],[7020,5655,0,5200,5200,6595,5425],[7196,6811,5216,0,5012,5791,5461],[7196,6811,5216,5012,0,5791,5461],[2945,4100,5305,4485,4485,0,4570],[5235,4290,3955,3975,3975,4390,0]]
  decide +kernel
theorem cert7_966 : Certified 7 864 targets7 G7_966 := by
  apply below 44 [[0,582,776,776,751,751,650],[198,0,374,374,319,319,308],[376,358,0,264,287,287,306],[376,358,264,0,287,287,306],[274,226,210,210,0,220,234],[274,226,210,210,220,0,234],[130,172,186,186,191,191,0]]
  decide +kernel
theorem cert7_967 : Certified 7 864 targets7 G7_967 := by
  apply below 6 [[0,108,84,84,102,102,102],[72,0,66,66,54,54,54],[21,39,0,30,33,33,33],[21,39,30,0,33,33,33],[38,26,32,32,0,30,30],[38,26,32,32,30,0,30],[38,26,32,32,30,30,0]]
  decide +kernel
theorem cert7_968 : Certified 7 864 targets7 G7_968 := by
  apply below 456 [[0,5928,5928,7410,7410,7239,7239],[2136,0,3360,3498,2826,2991,2991],[2136,3360,0,2826,3498,2991,2991],[3510,3390,2718,0,2688,2769,2769],[3510,2718,3390,2688,0,2769,2769],[2603,2147,2147,2033,2033,0,2128],[2603,2147,2147,2033,2033,2128,0]]
  decide +kernel
theorem cert7_969 : Certified 7 864 targets7 G7_969 := by
  apply below 39 [[0,528,669,564,652,652,652],[192,0,321,306,274,274,274],[321,309,0,255,253,253,253],[156,234,195,0,208,208,208],[238,196,187,202,0,195,195],[238,196,187,202,195,0,195],[238,196,187,202,195,195,0]]
  decide +kernel
theorem cert7_970 : Certified 7 864 targets7 G7_970 := by
  apply below 232 [[0,4002,4002,3248,3248,3915,3915],[1938,0,1440,1826,1586,1503,1503],[1938,1440,0,1586,1826,1503,1503],[832,1474,1234,0,1200,1267,1267],[832,1234,1474,1200,0,1267,1267],[1450,1102,1102,1218,1218,0,1160],[1450,1102,1102,1218,1218,1160,0]]
  decide +kernel
theorem cert7_971 : Certified 7 864 targets7 G7_971 := by
  apply below 171 [[0,3096,2511,3027,3027,3027,2619],[1512,0,1431,1179,1179,1179,1251],[657,1161,0,996,996,996,972],[1133,869,956,0,912,912,968],[1133,869,956,912,0,912,968],[1133,869,956,912,912,0,968],[549,765,756,792,792,792,0]]
  decide +kernel
theorem cert7_972 : Certified 7 864 targets7 G7_972 := by
  apply below 30 [[0,450,450,525,525,525,525],[126,0,192,171,171,171,171],[126,192,0,171,171,171,171],[195,165,165,0,160,160,160],[195,165,165,160,0,160,160],[195,165,165,160,160,0,160],[195,165,165,160,160,160,0]]
  decide +kernel
theorem cert7_973 : Certified 7 864 targets7 G7_973 := by
  apply below 42 [[0,777,777,777,777,672,672],[294,0,238,238,238,252,252],[294,238,0,238,238,252,252],[294,238,238,0,238,252,252],[294,238,238,238,0,252,252],[144,207,207,207,207,0,204],[144,207,207,207,207,204,0]]
  decide +kernel
theorem cert7_974 : Certified 7 864 targets7 G7_974 := by
  apply below 1 [[0,12,12,12,6,6,9],[12,0,6,6,12,12,9],[12,6,0,6,12,12,9],[12,6,6,0,12,12,9],[6,12,12,12,0,6,9],[6,12,12,12,6,0,9],[3,3,3,3,3,3,0]]
  decide +kernel
theorem cert7_975 : Certified 7 864 targets7 G7_975 := by
  apply below 12 [[0,88,114,114,70,70,104],[88,0,70,70,114,114,104],[117,73,0,66,121,121,89],[117,73,66,0,121,121,89],[73,117,121,121,0,66,89],[73,117,121,121,66,0,89],[72,72,54,54,54,54,0]]
  decide +kernel
theorem cert7_976 : Certified 7 864 targets7 G7_976 := by
  apply below 10 [[0,62,62,105,105,86,94],[64,0,60,109,109,102,86],[64,60,0,109,109,102,86],[105,107,107,0,60,71,79],[105,107,107,60,0,71,79],[58,72,72,43,43,0,56],[50,40,40,35,35,40,0]]
  decide +kernel
theorem cert7_977 : Certified 7 864 targets7 G7_977 := by
  apply below 16 [[0,182,182,104,173,121,143],[182,0,104,182,121,173,143],[182,104,0,182,121,173,143],[104,182,182,0,173,121,143],[126,74,74,126,0,104,100],[74,126,126,74,104,0,100],[52,52,52,52,56,56,0]]
  decide +kernel
theorem cert7_978 : Certified 7 864 targets7 G7_978 := by
  apply below 30 [[0,180,305,305,225,225,295],[180,0,305,305,225,225,295],[301,301,0,192,280,232,206],[301,301,192,0,232,280,206],[141,141,200,152,0,192,166],[141,141,152,200,192,0,166],[215,215,130,130,170,170,0]]
  decide +kernel
theorem cert7_979 : Certified 7 864 targets7 G7_979 := by
  apply below 276 [[0,1872,3006,3006,2040,2748,2436],[1872,0,3006,3006,2040,2436,2748],[3013,3013,0,1794,2921,2277,2277],[3013,3013,1794,0,2921,2277,2277],[1288,1288,2162,2162,0,1748,1748],[1516,1204,1038,1038,1268,0,1248],[1204,1516,1038,1038,1268,1248,0]]
  decide +kernel
theorem cert7_980 : Certified 7 864 targets7 G7_980 := by
  apply below 60 [[0,390,651,471,627,627,519],[390,0,651,471,627,627,519],[636,636,0,600,444,444,492],[296,296,440,0,364,364,412],[452,452,284,364,0,312,360],[452,452,284,364,312,0,360],[248,248,236,316,264,264,0]]
  decide +kernel
theorem cert7_981 : Certified 7 864 targets7 G7_981 := by
  apply below 55 [[0,385,635,615,615,480,510],[385,0,635,615,615,480,510],[625,625,0,435,435,580,505],[449,449,279,0,308,369,364],[449,449,279,308,0,369,364],[220,220,330,275,275,0,275],[190,190,195,210,210,215,0]]
  decide +kernel
theorem cert7_982 : Certified 7 864 targets7 G7_982 := by
  apply below 10 [[0,70,110,110,110,90,90],[70,0,110,110,110,90,90],[79,79,0,56,56,64,64],[79,79,56,0,56,64,64],[79,79,56,56,0,64,64],[43,43,48,48,48,0,56],[43,43,48,48,48,56,0]]
  decide +kernel
theorem cert7_983 : Certified 7 864 targets7 G7_983 := by
  apply below 28 [[0,210,329,329,329,273,273],[210,0,329,329,329,273,273],[238,238,0,168,168,196,196],[238,238,168,0,168,196,196],[238,238,168,168,0,196,196],[102,102,116,116,116,0,120],[102,102,116,116,116,120,0]]
  decide +kernel
theorem cert7_984 : Certified 7 864 targets7 G7_984 := by
  apply below 184 [[0,1344,1765,1189,1715,1331,1684],[1344,0,1189,1765,1331,1715,1684],[1775,1199,0,1824,1270,1750,1395],[1199,1775,1824,0,1750,1270,1395],[1249,865,794,1274,0,1056,965],[865,1249,1274,794,1056,0,965],[1196,1196,897,897,943,943,0]]
  decide +kernel
theorem cert7_985 : Certified 7 864 targets7 G7_985 := by
  apply below 310 [[0,2360,2185,3075,3075,3040,2585],[2320,0,3075,2405,2405,3020,2955],[2170,3100,0,3100,3100,2480,2480],[2216,1586,2256,0,1612,1746,1876],[2216,1586,2256,1612,0,1746,1876],[2160,2180,1615,1725,1725,0,1755],[1250,1660,1160,1400,1400,1300,0]]
  decide +kernel
theorem cert7_986 : Certified 7 864 targets7 G7_986 := by
  apply below 615 [[0,4264,6347,6040,4974,6182,4907],[4264,0,6347,4974,6040,6182,4907],[6315,6315,0,4815,4815,4515,5970],[4360,3294,3167,0,4264,3392,3677],[3294,4360,3167,4264,0,3392,3677],[4530,4530,2895,3420,3420,0,3795],[2295,2295,3390,2745,2745,2835,0]]
  decide +kernel
theorem cert7_987 : Certified 7 864 targets7 G7_987 := by
  apply below 195 [[0,1456,2035,1671,2078,2078,1748],[1456,0,1671,2035,2078,2078,1748],[1465,1101,0,1456,1163,1163,1253],[1101,1465,1456,0,1163,1163,1253],[1506,1506,1161,1161,0,1092,1266],[1506,1506,1161,1161,1092,0,1266],[660,660,735,735,750,750,0]]
  decide +kernel
theorem cert7_988 : Certified 7 864 targets7 G7_988 := by
  apply below 19 [[0,120,120,194,183,183,159],[120,0,120,194,183,159,183],[120,120,0,194,159,183,183],[190,190,190,0,133,133,133],[129,129,105,83,0,96,96],[129,105,129,83,96,0,96],[105,129,129,83,96,96,0]]
  decide +kernel
theorem cert7_989 : Certified 7 864 targets7 G7_989 := by
  apply below 304 [[0,2063,3179,2325,2604,3069,2952],[2084,0,3248,2264,3076,3112,2644],[3152,3200,0,3072,2272,2256,2464],[1510,1428,2284,0,2190,1888,1862],[1764,2215,1459,2165,0,1661,1804],[2222,2244,1436,1856,1654,0,1742],[1624,1295,1163,1349,1316,1261,0]]
  decide +kernel
theorem cert7_990 : Certified 7 864 targets7 G7_990 := by
  apply below 943 [[0,6888,10482,10183,8044,9791,8643],[6888,0,10482,10183,8044,8643,9791],[10350,10350,0,7429,9798,8073,8073],[7429,7429,4807,0,6233,5796,5796],[3772,3772,5658,4715,0,4715,4715],[5469,4321,3883,4228,4665,0,4592],[4321,5469,3883,4228,4665,4592,0]]
  decide +kernel
theorem cert7_991 : Certified 7 864 targets7 G7_991 := by
  apply below 665 [[0,4550,5125,6530,5620,6645,6645],[4550,0,5125,5620,6530,6645,6645],[3325,3325,0,4655,4655,3990,3990],[4650,3740,4575,0,3640,3625,3625],[3740,4650,4575,3640,0,3625,3625],[4769,4769,3914,3629,3629,0,3458],[4769,4769,3914,3629,3629,3458,0]]
  decide +kernel
theorem cert7_992 : Certified 7 864 targets7 G7_992 := by
  apply below 510 [[0,3745,4530,5425,5425,4475,5230],[3745,0,5335,5460,5460,4370,4635],[3030,3835,0,2995,2995,3725,3220],[3913,3948,2983,0,2856,3278,3123],[3913,3948,2983,2856,0,3278,3123],[2175,2070,2925,2490,2490,0,2505],[2890,2295,2380,2295,2295,2465,0]]
  decide +kernel
theorem cert7_993 : Certified 7 864 targets7 G7_993 := by
  apply below 299 [[0,2340,3401,3401,3274,2884,2849],[2340,0,3401,3401,2884,3274,2849],[2461,2461,0,1794,1955,1955,2070],[2461,2461,1794,0,1955,1955,2070],[1826,1436,1447,1447,0,1560,1585],[1436,1826,1447,1447,1560,0,1585],[1081,1081,1242,1242,1265,1265,0]]
  decide +kernel
theorem cert7_994 : Certified 7 864 targets7 G7_994 := by
  apply below 60 [[0,672,645,645,477,477,546],[672,0,477,477,645,645,546],[475,307,0,350,462,392,391],[475,307,350,0,392,462,391],[307,475,462,392,0,350,391],[307,475,392,462,350,0,391],[210,210,225,225,225,225,0]]
  decide +kernel
theorem cert7_995 : Certified 7 864 targets7 G7_995 := by
  apply below 663 [[0,6760,5216,6571,4881,6504,5152],[6760,0,5216,4881,6571,5152,6504],[3468,3468,0,3825,3825,4590,4590],[4843,3153,3845,0,4732,3625,3963],[3153,4843,3845,4732,0,3963,3625],[4728,3376,4562,3577,3915,0,3718],[3376,4728,4562,3915,3577,3718,0]]
  decide +kernel
theorem cert7_996 : Certified 7 864 targets7 G7_996 := by
  apply below 145 [[0,1588,1188,1140,1537,1297,1495],[1580,0,1520,1540,1145,1245,1235],[780,1120,0,840,925,1065,935],[740,1148,848,0,1117,937,955],[1131,747,927,1111,0,920,886],[651,607,827,691,680,0,706],[845,593,693,705,642,702,0]]
  decide +kernel
theorem cert7_997 : Certified 7 864 targets7 G7_997 := by
  apply below 744 [[0,8640,8407,6247,8171,6731,7110],[8640,0,6247,8407,6731,8171,7110],[6248,4088,0,6120,4864,5224,5168],[4088,6248,6120,0,5224,4864,5168],[4684,3244,3536,3896,0,3960,3964],[3244,4684,3896,3536,3960,0,3964],[2790,2790,3007,3007,3131,3131,0]]
  decide +kernel
theorem cert7_998 : Certified 7 864 targets7 G7_998 := by
  apply below 255 [[0,2730,2235,2070,2070,2595,2595],[2730,0,2025,2700,2700,2175,2175],[1545,1335,0,1935,1935,1620,1620],[1374,2004,1929,0,1428,1659,1659],[1374,2004,1929,1428,0,1659,1659],[1465,1045,1180,1225,1225,0,1190],[1465,1045,1180,1225,1225,1190,0]]
  decide +kernel
theorem cert7_999 : Certified 7 864 targets7 G7_999 := by
  apply below 1095 [[0,9015,8640,11520,11520,11445,9720],[5965,0,6625,6845,6845,8170,7985],[5640,6675,0,8340,8340,7005,6960],[8416,6791,8236,0,6132,6421,6936],[8416,6791,8236,6132,0,6421,6936],[8295,8070,6855,6375,6375,0,6675],[4840,6155,5080,5160,5160,4945,0]]
  decide +kernel
theorem cert7_1000 : Certified 7 864 targets7 G7_1000 := by
  apply below 160 [[0,1347,1775,1796,1796,1452,1521],[888,0,1088,1304,1304,1080,1104],[1300,1072,0,996,996,1252,1096],[1324,1291,999,0,960,1096,1105],[1324,1291,999,960,0,1096,1105],[708,795,983,824,824,0,849],[594,636,644,650,650,666,0]]
  decide +kernel
theorem cert7_1001 : Certified 7 864 targets7 G7_1001 := by
  apply below 67 [[0,561,748,748,624,624,728],[369,0,547,547,453,453,467],[548,539,0,402,452,452,436],[548,539,402,0,452,452,436],[312,333,340,340,0,402,350],[312,333,340,340,402,0,350],[412,343,320,320,346,346,0]]
  decide +kernel
theorem cert7_1002 : Certified 7 864 targets7 G7_1002 := by
  apply below 2345 [[0,20895,27860,27860,27090,23555,23555],[13825,0,20405,20405,17395,17220,17220],[20524,20139,0,15008,16254,17199,17199],[20524,20139,15008,0,16254,17199,17199],[15470,12845,11970,11970,0,13265,13265],[9245,9980,10225,10225,10575,0,10720],[9245,9980,10225,10225,10575,10720,0]]
  decide +kernel
theorem cert7_1003 : Certified 7 864 targets7 G7_1003 := by
  apply below 1027 [[0,10920,8541,10660,8476,10478,8658],[10920,0,8541,8476,10660,8658,10478],[5767,5767,0,7663,7663,6557,6557],[7820,5636,7597,0,6188,6230,6594],[5636,7820,7597,6188,0,6594,6230],[5986,4166,4839,4578,4942,0,5096],[4166,5986,4839,4942,4578,5096,0]]
  decide +kernel
theorem cert7_1004 : Certified 7 864 targets7 G7_1004 := by
  apply below 262 [[0,2976,2268,2462,2344,2840,2840],[2964,0,2892,2366,2848,2354,2354],[1512,2148,0,2054,1696,1802,1802],[1258,1174,1606,0,1382,1368,1368],[1136,1652,1244,1378,0,1396,1396],[1625,1151,1343,1357,1389,0,1310],[1625,1151,1343,1357,1389,1310,0]]
  decide +kernel
theorem cert7_1005 : Certified 7 864 targets7 G7_1005 := by
  apply below 6 [[0,72,69,69,57,57,60],[72,0,57,57,69,69,60],[40,28,0,32,34,34,34],[40,28,32,0,34,34,34],[28,40,34,34,0,32,34],[28,40,34,34,32,0,34],[24,24,27,27,27,27,0]]
  decide +kernel
theorem cert7_1006 : Certified 7 864 targets7 G7_1006 := by
  apply below 168 [[0,1248,1620,1620,1308,1308,1632],[1248,0,1308,1308,1620,1620,1632],[1175,863,0,910,1170,988,935],[1175,863,910,0,988,1170,935],[863,1175,1170,988,0,910,935],[863,1175,988,1170,910,0,935],[1176,1176,924,924,924,924,0]]
  decide +kernel
theorem cert7_1007 : Certified 7 864 targets7 G7_1007 := by
  apply below 516 [[0,4032,5315,4307,5370,5233,4561],[4032,0,4307,5315,5370,4561,5233],[3855,2847,0,3864,3093,3138,3306],[2847,3855,3864,0,3093,3306,3138],[3870,3870,3053,3053,0,3139,3139],[2929,2257,2294,2462,2335,0,2520],[2257,2929,2462,2294,2335,2520,0]]
  decide +kernel
theorem cert7_1008 : Certified 7 864 targets7 G7_1008 := by
  apply below 551 [[0,4560,4560,5681,5700,5700,4655],[3056,0,4060,3417,4108,3296,3455],[3056,4060,0,3417,3296,4108,3455],[4161,3401,3401,0,3211,3211,4028],[4170,4082,3270,3201,0,3248,3505],[4170,3270,4082,3201,3248,0,3505],[2261,2565,2565,3154,2641,2641,0]]
  decide +kernel
theorem cert7_1009 : Certified 7 864 targets7 G7_1009 := by
  apply below 1615 [[0,14212,14212,17765,17765,17442,15181],[9548,0,12750,12913,10363,11030,11049],[9548,12750,0,10363,12913,11030,11049],[12985,12797,10247,0,10200,10477,11066],[12985,10247,12797,10200,0,10477,11066],[9918,8170,8170,7733,7733,0,8569],[5909,6441,6441,6574,6574,6821,0]]
  decide +kernel
theorem cert7_1010 : Certified 7 864 targets7 G7_1010 := by
  apply below 22 [[0,180,244,237,237,207,207],[180,0,244,207,207,237,237],[176,176,0,143,143,143,143],[133,103,107,0,110,115,115],[133,103,107,110,0,115,115],[103,133,107,115,115,0,110],[103,133,107,115,115,110,0]]
  decide +kernel
theorem cert7_1011 : Certified 7 864 targets7 G7_1011 := by
  apply below 276 [[0,2250,2250,2400,2850,2850,2796],[1495,0,1610,2047,2070,1748,1771],[1495,1610,0,2047,1748,2070,1771],[1632,2034,2034,0,1626,1626,1740],[2071,2046,1724,1615,0,1610,1675],[2071,1724,2046,1615,1610,0,1675],[1572,1302,1302,1284,1230,1230,0]]
  decide +kernel
theorem cert7_1012 : Certified 7 864 targets7 G7_1012 := by
  apply below 141 [[0,1284,1223,1544,1300,1514,1514],[876,0,1109,890,1096,950,950],[817,1111,0,1131,917,966,966],[1126,880,1119,0,956,915,915],[650,854,673,724,0,739,739],[856,700,714,675,731,0,705],[856,700,714,675,731,705,0]]
  decide +kernel
theorem cert7_1013 : Certified 7 864 targets7 G7_1013 := by
  apply below 1687 [[0,14646,18492,18589,15131,15772,18213],[9834,0,11226,13483,11285,13156,11517],[13548,11094,0,10537,13169,11320,10911],[13601,13307,10493,0,11452,10983,10934],[7399,8365,10381,8708,0,8771,8932],[7988,10184,8480,8187,8719,0,8801],[10377,8493,8019,8086,8828,8749,0]]
  decide +kernel
theorem cert7_1014 : Certified 7 864 targets7 G7_1014 := by
  apply below 1236 [[0,11358,14412,12216,14109,14109,12270],[7650,0,10542,10266,8991,8991,8976],[10548,10386,0,8556,8529,8529,8994],[6216,7974,6420,0,6885,6885,6966],[8051,6641,6335,6827,0,6592,6977],[8051,6641,6335,6827,6592,0,6977],[4818,5232,5406,5514,5583,5583,0]]
  decide +kernel
theorem cert7_1015 : Certified 7 864 targets7 G7_1015 := by
  apply below 29 [[0,319,319,319,261,261,261],[236,0,180,180,227,197,197],[236,180,0,180,197,227,197],[236,180,180,0,197,197,227],[129,178,148,148,0,150,150],[129,148,178,148,150,0,150],[129,148,148,178,150,150,0]]
  decide +kernel
theorem cert7_1016 : Certified 7 864 targets7 G7_1016 := by
  apply below 2465 [[0,28710,28710,23461,23461,28246,24563],[21210,0,16320,20511,17791,16976,17933],[21210,16320,0,17791,20511,16976,17933],[11643,16193,13473,0,13600,13905,13934],[11643,13473,16193,13600,0,13905,13934],[16298,12528,12528,13775,13775,0,13949],[9773,10643,10643,10962,10962,11107,0]]
  decide +kernel
theorem cert7_1017 : Certified 7 864 targets7 G7_1017 := by
  apply below 645 [[0,7470,6300,6300,6105,7350,7350],[5490,0,4590,4590,5355,4440,4440],[3204,3474,0,4128,3549,3594,3594],[3204,3474,4128,0,3549,3594,3594],[3015,4245,3555,3555,0,3645,3645],[4210,3280,3550,3550,3595,0,3440],[4210,3280,3550,3550,3595,3440,0]]
  decide +kernel
theorem cert7_1018 : Certified 7 864 targets7 G7_1018 := by
  apply below 1806 [[0,22176,18102,21798,21798,18942,18942],[16380,0,15918,13188,13188,13902,13902],[9030,12642,0,10836,10836,10836,10836],[12593,9779,10703,0,10234,10829,10829],[12593,9779,10703,10234,0,10829,10829],[7578,8334,8544,8670,8670,0,8772],[7578,8334,8544,8670,8670,8772,0]]
  decide +kernel
theorem cert7_1019 : Certified 7 864 targets7 G7_1019 := by
  apply below 36 [[0,342,351,351,408,408,408],[234,0,297,297,258,258,258],[177,231,0,192,201,201,201],[177,231,192,0,201,201,201],[232,190,199,199,0,192,192],[232,190,199,199,192,0,192],[232,190,199,199,192,192,0]]
  decide +kernel
theorem cert7_1020 : Certified 7 864 targets7 G7_1020 := by
  apply below 315 [[0,3240,3240,3780,3780,3780,3285],[1656,0,2142,1866,1866,1866,1881],[1656,2142,0,1866,1866,1866,1881],[2170,1840,1840,0,1785,1785,1885],[2170,1840,1840,1785,0,1785,1885],[2170,1840,1840,1785,1785,0,1885],[1305,1485,1485,1515,1515,1515,0]]
  decide +kernel
theorem cert7_1021 : Certified 7 864 targets7 G7_1021 := by
  apply below 21 [[0,266,266,266,231,231,231],[154,0,126,126,133,133,133],[154,126,0,126,133,133,133],[154,126,126,0,133,133,133],[93,107,107,107,0,108,108],[93,107,107,107,108,0,108],[93,107,107,107,108,108,0]]
  decide +kernel
theorem cert7_1022 : Certified 7 864 targets7 G7_1022 := by
  apply below 4 [[0,26,26,26,26,31,31],[26,0,32,32,24,27,27],[26,32,0,24,32,27,27],[26,32,24,0,32,27,27],[26,24,32,32,0,27,27],[24,20,20,20,20,0,20],[24,20,20,20,20,20,0]]
  decide +kernel
theorem cert7_1023 : Certified 7 864 targets7 G7_1023 := by
  apply below 105 [[0,896,896,672,751,751,766],[896,0,672,896,751,751,766],[896,672,0,896,751,751,766],[672,896,896,0,751,751,766],[561,561,561,561,0,672,591],[561,561,561,561,672,0,591],[450,450,450,450,465,465,0]]
  decide +kernel
theorem cert7_1024 : Certified 7 864 targets7 G7_1024 := by
  apply below 105 [[0,952,952,714,812,812,812],[952,0,714,952,812,812,812],[952,714,0,952,812,812,812],[714,952,952,0,812,812,812],[480,480,480,480,0,510,510],[480,480,480,480,510,0,510],[480,480,480,480,510,510,0]]
  decide +kernel
theorem cert7_1025 : Certified 7 864 targets7 G7_1025 := by
  apply below 19 [[0,150,150,120,120,127,127],[150,0,120,150,120,127,127],[150,120,0,120,150,127,127],[120,150,120,0,150,127,127],[120,120,150,150,0,127,127],[95,95,95,95,95,0,114],[95,95,95,95,95,114,0]]
  decide +kernel
theorem cert7_1026 : Certified 7 864 targets7 G7_1026 := by
  apply below 133 [[0,1120,1120,896,896,966,966],[1120,0,896,1120,896,966,966],[1120,896,0,896,1120,966,966],[896,1120,896,0,1120,966,966],[896,896,1120,1120,0,966,966],[570,570,570,570,570,0,608],[570,570,570,570,570,608,0]]
  decide +kernel
theorem cert7_1027 : Certified 7 864 targets7 G7_1027 := by
  apply below 12 [[0,95,95,75,75,80,82],[95,0,75,95,80,75,82],[95,75,0,80,95,75,82],[75,95,80,0,75,95,82],[75,80,95,75,0,95,82],[80,75,75,95,95,0,82],[48,48,48,48,48,48,0]]
  decide +kernel
theorem cert7_1028 : Certified 7 864 targets7 G7_1028 := by
  apply below 13 [[0,96,96,76,76,80,80],[96,0,76,96,80,76,80],[96,76,0,80,96,80,76],[76,96,80,0,80,96,76],[76,80,96,80,0,76,96],[80,76,80,96,76,0,96],[80,80,76,76,96,96,0]]
  decide +kernel
theorem cert7_1029 : Certified 7 864 targets7 G7_1029 := by
  apply below 1807 [[0,11700,11271,14248,11908,14053,12103],[11700,0,11271,11908,14248,12103,14053],[11259,11259,0,14317,14317,12232,12232],[14192,11852,14273,0,11310,11715,12105],[11852,14192,14273,11310,0,12105,11715],[10937,8987,9128,8655,9045,0,9360],[8987,10937,9128,9045,8655,9360,0]]
  decide +kernel
theorem cert7_1030 : Certified 7 864 targets7 G7_1030 := by
  apply below 1320 [[0,9216,11095,8791,10931,9395,9558],[9216,0,8791,11095,9395,10931,9558],[11065,8761,0,11136,9116,9500,9583],[8761,11065,11136,0,9500,9116,9583],[8541,7005,6756,7140,0,7296,7443],[7005,8541,7140,6756,7296,0,7443],[5610,5610,5665,5665,5885,5885,0]]
  decide +kernel
theorem cert7_1031 : Certified 7 864 targets7 G7_1031 := by
  apply below 2755 [[0,18240,23185,19560,19560,22820,19780],[18240,0,23185,19560,19560,19780,22820],[23055,23055,0,19575,19575,18995,18995],[14616,14616,14761,0,17632,15196,15196],[14616,14616,14761,17632,0,15196,15196],[17820,14780,14125,15140,15140,0,15200],[14780,17820,14125,15140,15140,15200,0]]
  decide +kernel
theorem cert7_1032 : Certified 7 864 targets7 G7_1032 := by
  apply below 3857 [[0,27132,34475,33894,29372,29603,29603],[27132,0,34475,29372,33894,29603,29603],[34307,34307,0,28217,28217,29638,29638],[26558,22036,21049,0,22610,23079,23079],[22036,26558,21049,22610,0,23079,23079],[17487,17487,17690,18299,18299,0,18734],[17487,17487,17690,18299,18299,18734,0]]
  decide +kernel
theorem cert7_1033 : Certified 7 864 targets7 G7_1033 := by
  apply below 1380 [[0,9522,9522,9798,9798,11385,11385],[9486,0,11520,11412,9492,9831,9831],[9486,11520,0,9492,11412,9831,9831],[7290,8940,7020,0,7680,7635,7635],[7290,7020,8940,7680,0,7635,7635],[8855,7337,7337,7613,7613,0,7360],[8855,7337,7337,7613,7613,7360,0]]
  decide +kernel
theorem cert7_1034 : Certified 7 864 targets7 G7_1034 := by
  apply below 805 [[0,7140,6054,6054,7063,5873,6169],[7140,0,6054,6054,5873,7063,6169],[4554,4554,0,5474,4715,4715,4807],[4554,4554,5474,0,4715,4715,4807],[5551,4361,4703,4703,0,4760,4818],[4361,5551,4703,4703,4760,0,4818],[3657,3657,3795,3795,3818,3818,0]]
  decide +kernel
theorem cert7_1035 : Certified 7 864 targets7 G7_1035 := by
  apply below 805 [[0,7560,7469,6209,6517,6517,6517],[7560,0,6209,7469,6517,6517,6517],[5887,4627,0,5040,5096,5096,5096],[4627,5887,5040,0,5096,5096,5096],[3887,3887,4048,4048,0,4140,4140],[3887,3887,4048,4048,4140,0,4140],[3887,3887,4048,4048,4140,4140,0]]
  decide +kernel
theorem cert7_1036 : Certified 7 864 targets7 G7_1036 := by
  apply below 84 [[0,612,735,735,633,633,642],[612,0,633,633,735,735,642],[574,472,0,476,493,493,502],[574,472,476,0,493,493,502],[472,574,493,493,0,476,502],[472,574,493,493,476,0,502],[378,378,399,399,399,399,0]]
  decide +kernel
theorem cert7_1037 : Certified 7 864 targets7 G7_1037 := by
  apply below 420 [[0,3150,3150,3150,3150,3675,3675],[2358,0,2856,2448,2448,2463,2463],[2358,2856,0,2448,2448,2463,2463],[2358,2448,2448,0,2856,2463,2463],[2358,2448,2448,2856,0,2463,2463],[2870,2450,2450,2450,2450,0,2380],[2870,2450,2450,2450,2450,2380,0]]
  decide +kernel
theorem cert7_1038 : Certified 7 864 targets7 G7_1038 := by
  apply below 140 [[0,1110,1110,1295,1295,1130,1130],[834,0,1008,869,869,884,884],[834,1008,0,869,869,884,884],[1015,865,865,0,840,885,885],[1015,865,865,840,0,885,885],[670,700,700,705,705,0,720],[670,700,700,705,705,720,0]]
  decide +kernel
theorem cert7_1039 : Certified 7 864 targets7 G7_1039 := by
  apply below 84 [[0,819,819,714,714,714,714],[644,0,532,560,560,560,560],[644,532,0,560,560,560,560],[426,447,447,0,456,456,456],[426,447,447,456,0,456,456],[426,447,447,456,456,0,456],[426,447,447,456,456,456,0]]
  decide +kernel
theorem cert7_1040 : Certified 7 864 targets7 G7_1040 := by
  apply below 35 [[0,252,216,216,216,216,221],[252,0,216,216,216,216,221],[216,216,0,252,216,216,221],[216,216,252,0,216,216,221],[216,216,216,216,0,252,221],[216,216,216,216,252,0,221],[175,175,175,175,175,175,0]]
  decide +kernel
theorem cert7_1041 : Certified 7 864 targets7 G7_1041 := by
  apply below 35 [[0,266,228,228,233,233,233],[266,0,228,228,233,233,233],[228,228,0,266,233,233,233],[228,228,266,0,233,233,233],[185,185,185,185,0,190,190],[185,185,185,185,190,0,190],[185,185,185,185,190,190,0]]
  decide +kernel
theorem cert7_1042 : Certified 7 864 targets7 G7_1042 := by
  apply below 7 [[0,56,49,49,49,49,49],[56,0,49,49,49,49,49],[39,39,0,40,40,40,40],[39,39,40,0,40,40,40],[39,39,40,40,0,40,40],[39,39,40,40,40,0,40],[39,39,40,40,40,40,0]]
  decide +kernel
theorem cert7_1043 : Certified 7 864 targets7 G7_1043 := by
  apply below 1 [[0,6,6,6,6,6,6],[6,0,6,6,6,6,6],[6,6,0,6,6,6,6],[6,6,6,0,6,6,6],[6,6,6,6,0,6,6],[6,6,6,6,6,0,6],[6,6,6,6,6,6,0]]
  decide +kernel
theorem classification7 {V : Type} {A : V → V → Bool} {xs : List V}
    (g : Valid A xs) (h : xs.length = 7) : Ranked 7 864 targets7 g := by
  refine lifted cover7 ?_ g h
  exact first (cert7_0) (first (cert7_1) (first (cert7_2) (first (cert7_3) (first (cert7_4) (first (cert7_5) (first (cert7_6) (first (cert7_7) (first (cert7_8) (first (cert7_9) (first (cert7_10) (first (cert7_11) (first (cert7_12) (first (cert7_13) (first (cert7_14) (first (cert7_15) (first (cert7_16) (first (cert7_17) (first (cert7_18) (first (cert7_19) (first (cert7_20) (first (cert7_21) (first (cert7_22) (first (cert7_23) (first (cert7_24) (first (cert7_25) (first (cert7_26) (first (cert7_27) (first (cert7_28) (first (cert7_29) (first (cert7_30) (first (cert7_31) (first (cert7_32) (first (cert7_33) (first (cert7_34) (first (cert7_35) (first (cert7_36) (first (cert7_37) (first (cert7_38) (first (cert7_39) (first (cert7_40) (first (cert7_41) (first (cert7_42) (first (cert7_43) (first (cert7_44) (first (cert7_45) (first (cert7_46) (first (cert7_47) (first (cert7_48) (first (cert7_49) (first (cert7_50) (first (cert7_51) (first (cert7_52) (first (cert7_53) (first (cert7_54) (first (cert7_55) (first (cert7_56) (first (cert7_57) (first (cert7_58) (first (cert7_59) (first (cert7_60) (first (cert7_61) (first (cert7_62) (first (cert7_63) (first (cert7_64) (first (cert7_65) (first (cert7_66) (first (cert7_67) (first (cert7_68) (first (cert7_69) (first (cert7_70) (first (cert7_71) (first (cert7_72) (first (cert7_73) (first (cert7_74) (first (cert7_75) (first (cert7_76) (first (cert7_77) (first (cert7_78) (first (cert7_79) (first (cert7_80) (first (cert7_81) (first (cert7_82) (first (cert7_83) (first (cert7_84) (first (cert7_85) (first (cert7_86) (first (cert7_87) (first (cert7_88) (first (cert7_89) (first (cert7_90) (first (cert7_91) (first (cert7_92) (first (cert7_93) (first (cert7_94) (first (cert7_95) (first (cert7_96) (first (cert7_97) (first (cert7_98) (first (cert7_99) (first (cert7_100) (first (cert7_101) (first (cert7_102) (first (cert7_103) (first (cert7_104) (first (cert7_105) (first (cert7_106) (first (cert7_107) (first (cert7_108) (first (cert7_109) (first (cert7_110) (first (cert7_111) (first (cert7_112) (first (cert7_113) (first (cert7_114) (first (cert7_115) (first (cert7_116) (first (cert7_117) (first (cert7_118) (first (cert7_119) (first (cert7_120) (first (cert7_121) (first (cert7_122) (first (cert7_123) (first (cert7_124) (first (cert7_125) (first (cert7_126) (first (cert7_127) (first (cert7_128) (first (cert7_129) (first (cert7_130) (first (cert7_131) (first (cert7_132) (first (cert7_133) (first (cert7_134) (first (cert7_135) (first (cert7_136) (first (cert7_137) (first (cert7_138) (first (cert7_139) (first (cert7_140) (first (cert7_141) (first (cert7_142) (first (cert7_143) (first (cert7_144) (first (cert7_145) (first (cert7_146) (first (cert7_147) (first (cert7_148) (first (cert7_149) (first (cert7_150) (first (cert7_151) (first (cert7_152) (first (cert7_153) (first (cert7_154) (first (cert7_155) (first (cert7_156) (first (cert7_157) (first (cert7_158) (first (cert7_159) (first (cert7_160) (first (cert7_161) (first (cert7_162) (first (cert7_163) (first (cert7_164) (first (cert7_165) (first (cert7_166) (first (cert7_167) (first (cert7_168) (first (cert7_169) (first (cert7_170) (first (cert7_171) (first (cert7_172) (first (cert7_173) (first (cert7_174) (first (cert7_175) (first (cert7_176) (first (cert7_177) (first (cert7_178) (first (cert7_179) (first (cert7_180) (first (cert7_181) (first (cert7_182) (first (cert7_183) (first (cert7_184) (first (cert7_185) (first (cert7_186) (first (cert7_187) (first (cert7_188) (first (cert7_189) (first (cert7_190) (first (cert7_191) (first (cert7_192) (first (cert7_193) (first (cert7_194) (first (cert7_195) (first (cert7_196) (first (cert7_197) (first (cert7_198) (first (cert7_199) (first (cert7_200) (first (cert7_201) (first (cert7_202) (first (cert7_203) (first (cert7_204) (first (cert7_205) (first (cert7_206) (first (cert7_207) (first (cert7_208) (first (cert7_209) (first (cert7_210) (first (cert7_211) (first (cert7_212) (first (cert7_213) (first (cert7_214) (first (cert7_215) (first (cert7_216) (first (cert7_217) (first (cert7_218) (first (cert7_219) (first (cert7_220) (first (cert7_221) (first (cert7_222) (first (cert7_223) (first (cert7_224) (first (cert7_225) (first (cert7_226) (first (cert7_227) (first (cert7_228) (first (cert7_229) (first (cert7_230) (first (cert7_231) (first (cert7_232) (first (cert7_233) (first (cert7_234) (first (cert7_235) (first (cert7_236) (first (cert7_237) (first (cert7_238) (first (cert7_239) (first (cert7_240) (first (cert7_241) (first (cert7_242) (first (cert7_243) (first (cert7_244) (first (cert7_245) (first (cert7_246) (first (cert7_247) (first (cert7_248) (first (cert7_249) (first (cert7_250) (first (cert7_251) (first (cert7_252) (first (cert7_253) (first (cert7_254) (first (cert7_255) (first (cert7_256) (first (cert7_257) (first (cert7_258) (first (cert7_259) (first (cert7_260) (first (cert7_261) (first (cert7_262) (first (cert7_263) (first (cert7_264) (first (cert7_265) (first (cert7_266) (first (cert7_267) (first (cert7_268) (first (cert7_269) (first (cert7_270) (first (cert7_271) (first (cert7_272) (first (cert7_273) (first (cert7_274) (first (cert7_275) (first (cert7_276) (first (cert7_277) (first (cert7_278) (first (cert7_279) (first (cert7_280) (first (cert7_281) (first (cert7_282) (first (cert7_283) (first (cert7_284) (first (cert7_285) (first (cert7_286) (first (cert7_287) (first (cert7_288) (first (cert7_289) (first (cert7_290) (first (cert7_291) (first (cert7_292) (first (cert7_293) (first (cert7_294) (first (cert7_295) (first (cert7_296) (first (cert7_297) (first (cert7_298) (first (cert7_299) (first (cert7_300) (first (cert7_301) (first (cert7_302) (first (cert7_303) (first (cert7_304) (first (cert7_305) (first (cert7_306) (first (cert7_307) (first (cert7_308) (first (cert7_309) (first (cert7_310) (first (cert7_311) (first (cert7_312) (first (cert7_313) (first (cert7_314) (first (cert7_315) (first (cert7_316) (first (cert7_317) (first (cert7_318) (first (cert7_319) (first (cert7_320) (first (cert7_321) (first (cert7_322) (first (cert7_323) (first (cert7_324) (first (cert7_325) (first (cert7_326) (first (cert7_327) (first (cert7_328) (first (cert7_329) (first (cert7_330) (first (cert7_331) (first (cert7_332) (first (cert7_333) (first (cert7_334) (first (cert7_335) (first (cert7_336) (first (cert7_337) (first (cert7_338) (first (cert7_339) (first (cert7_340) (first (cert7_341) (first (cert7_342) (first (cert7_343) (first (cert7_344) (first (cert7_345) (first (cert7_346) (first (cert7_347) (first (cert7_348) (first (cert7_349) (first (cert7_350) (first (cert7_351) (first (cert7_352) (first (cert7_353) (first (cert7_354) (first (cert7_355) (first (cert7_356) (first (cert7_357) (first (cert7_358) (first (cert7_359) (first (cert7_360) (first (cert7_361) (first (cert7_362) (first (cert7_363) (first (cert7_364) (first (cert7_365) (first (cert7_366) (first (cert7_367) (first (cert7_368) (first (cert7_369) (first (cert7_370) (first (cert7_371) (first (cert7_372) (first (cert7_373) (first (cert7_374) (first (cert7_375) (first (cert7_376) (first (cert7_377) (first (cert7_378) (first (cert7_379) (first (cert7_380) (first (cert7_381) (first (cert7_382) (first (cert7_383) (first (cert7_384) (first (cert7_385) (first (cert7_386) (first (cert7_387) (first (cert7_388) (first (cert7_389) (first (cert7_390) (first (cert7_391) (first (cert7_392) (first (cert7_393) (first (cert7_394) (first (cert7_395) (first (cert7_396) (first (cert7_397) (first (cert7_398) (first (cert7_399) (first (cert7_400) (first (cert7_401) (first (cert7_402) (first (cert7_403) (first (cert7_404) (first (cert7_405) (first (cert7_406) (first (cert7_407) (first (cert7_408) (first (cert7_409) (first (cert7_410) (first (cert7_411) (first (cert7_412) (first (cert7_413) (first (cert7_414) (first (cert7_415) (first (cert7_416) (first (cert7_417) (first (cert7_418) (first (cert7_419) (first (cert7_420) (first (cert7_421) (first (cert7_422) (first (cert7_423) (first (cert7_424) (first (cert7_425) (first (cert7_426) (first (cert7_427) (first (cert7_428) (first (cert7_429) (first (cert7_430) (first (cert7_431) (first (cert7_432) (first (cert7_433) (first (cert7_434) (first (cert7_435) (first (cert7_436) (first (cert7_437) (first (cert7_438) (first (cert7_439) (first (cert7_440) (first (cert7_441) (first (cert7_442) (first (cert7_443) (first (cert7_444) (first (cert7_445) (first (cert7_446) (first (cert7_447) (first (cert7_448) (first (cert7_449) (first (cert7_450) (first (cert7_451) (first (cert7_452) (first (cert7_453) (first (cert7_454) (first (cert7_455) (first (cert7_456) (first (cert7_457) (first (cert7_458) (first (cert7_459) (first (cert7_460) (first (cert7_461) (first (cert7_462) (first (cert7_463) (first (cert7_464) (first (cert7_465) (first (cert7_466) (first (cert7_467) (first (cert7_468) (first (cert7_469) (first (cert7_470) (first (cert7_471) (first (cert7_472) (first (cert7_473) (first (cert7_474) (first (cert7_475) (first (cert7_476) (first (cert7_477) (first (cert7_478) (first (cert7_479) (first (cert7_480) (first (cert7_481) (first (cert7_482) (first (cert7_483) (first (cert7_484) (first (cert7_485) (first (cert7_486) (first (cert7_487) (first (cert7_488) (first (cert7_489) (first (cert7_490) (first (cert7_491) (first (cert7_492) (first (cert7_493) (first (cert7_494) (first (cert7_495) (first (cert7_496) (first (cert7_497) (first (cert7_498) (first (cert7_499) (first (cert7_500) (first (cert7_501) (first (cert7_502) (first (cert7_503) (first (cert7_504) (first (cert7_505) (first (cert7_506) (first (cert7_507) (first (cert7_508) (first (cert7_509) (first (cert7_510) (first (cert7_511) (first (cert7_512) (first (cert7_513) (first (cert7_514) (first (cert7_515) (first (cert7_516) (first (cert7_517) (first (cert7_518) (first (cert7_519) (first (cert7_520) (first (cert7_521) (first (cert7_522) (first (cert7_523) (first (cert7_524) (first (cert7_525) (first (cert7_526) (first (cert7_527) (first (cert7_528) (first (cert7_529) (first (cert7_530) (first (cert7_531) (first (cert7_532) (first (cert7_533) (first (cert7_534) (first (cert7_535) (first (cert7_536) (first (cert7_537) (first (cert7_538) (first (cert7_539) (first (cert7_540) (first (cert7_541) (first (cert7_542) (first (cert7_543) (first (cert7_544) (first (cert7_545) (first (cert7_546) (first (cert7_547) (first (cert7_548) (first (cert7_549) (first (cert7_550) (first (cert7_551) (first (cert7_552) (first (cert7_553) (first (cert7_554) (first (cert7_555) (first (cert7_556) (first (cert7_557) (first (cert7_558) (first (cert7_559) (first (cert7_560) (first (cert7_561) (first (cert7_562) (first (cert7_563) (first (cert7_564) (first (cert7_565) (first (cert7_566) (first (cert7_567) (first (cert7_568) (first (cert7_569) (first (cert7_570) (first (cert7_571) (first (cert7_572) (first (cert7_573) (first (cert7_574) (first (cert7_575) (first (cert7_576) (first (cert7_577) (first (cert7_578) (first (cert7_579) (first (cert7_580) (first (cert7_581) (first (cert7_582) (first (cert7_583) (first (cert7_584) (first (cert7_585) (first (cert7_586) (first (cert7_587) (first (cert7_588) (first (cert7_589) (first (cert7_590) (first (cert7_591) (first (cert7_592) (first (cert7_593) (first (cert7_594) (first (cert7_595) (first (cert7_596) (first (cert7_597) (first (cert7_598) (first (cert7_599) (first (cert7_600) (first (cert7_601) (first (cert7_602) (first (cert7_603) (first (cert7_604) (first (cert7_605) (first (cert7_606) (first (cert7_607) (first (cert7_608) (first (cert7_609) (first (cert7_610) (first (cert7_611) (first (cert7_612) (first (cert7_613) (first (cert7_614) (first (cert7_615) (first (cert7_616) (first (cert7_617) (first (cert7_618) (first (cert7_619) (first (cert7_620) (first (cert7_621) (first (cert7_622) (first (cert7_623) (first (cert7_624) (first (cert7_625) (first (cert7_626) (first (cert7_627) (first (cert7_628) (first (cert7_629) (first (cert7_630) (first (cert7_631) (first (cert7_632) (first (cert7_633) (first (cert7_634) (first (cert7_635) (first (cert7_636) (first (cert7_637) (first (cert7_638) (first (cert7_639) (first (cert7_640) (first (cert7_641) (first (cert7_642) (first (cert7_643) (first (cert7_644) (first (cert7_645) (first (cert7_646) (first (cert7_647) (first (cert7_648) (first (cert7_649) (first (cert7_650) (first (cert7_651) (first (cert7_652) (first (cert7_653) (first (cert7_654) (first (cert7_655) (first (cert7_656) (first (cert7_657) (first (cert7_658) (first (cert7_659) (first (cert7_660) (first (cert7_661) (first (cert7_662) (first (cert7_663) (first (cert7_664) (first (cert7_665) (first (cert7_666) (first (cert7_667) (first (cert7_668) (first (cert7_669) (first (cert7_670) (first (cert7_671) (first (cert7_672) (first (cert7_673) (first (cert7_674) (first (cert7_675) (first (cert7_676) (first (cert7_677) (first (cert7_678) (first (cert7_679) (first (cert7_680) (first (cert7_681) (first (cert7_682) (first (cert7_683) (first (cert7_684) (first (cert7_685) (first (cert7_686) (first (cert7_687) (first (cert7_688) (first (cert7_689) (first (cert7_690) (first (cert7_691) (first (cert7_692) (first (cert7_693) (first (cert7_694) (first (cert7_695) (first (cert7_696) (first (cert7_697) (first (cert7_698) (first (cert7_699) (first (cert7_700) (first (cert7_701) (first (cert7_702) (first (cert7_703) (first (cert7_704) (first (cert7_705) (first (cert7_706) (first (cert7_707) (first (cert7_708) (first (cert7_709) (first (cert7_710) (first (cert7_711) (first (cert7_712) (first (cert7_713) (first (cert7_714) (first (cert7_715) (first (cert7_716) (first (cert7_717) (first (cert7_718) (first (cert7_719) (first (cert7_720) (first (cert7_721) (first (cert7_722) (first (cert7_723) (first (cert7_724) (first (cert7_725) (first (cert7_726) (first (cert7_727) (first (cert7_728) (first (cert7_729) (first (cert7_730) (first (cert7_731) (first (cert7_732) (first (cert7_733) (first (cert7_734) (first (cert7_735) (first (cert7_736) (first (cert7_737) (first (cert7_738) (first (cert7_739) (first (cert7_740) (first (cert7_741) (first (cert7_742) (first (cert7_743) (first (cert7_744) (first (cert7_745) (first (cert7_746) (first (cert7_747) (first (cert7_748) (first (cert7_749) (first (cert7_750) (first (cert7_751) (first (cert7_752) (first (cert7_753) (first (cert7_754) (first (cert7_755) (first (cert7_756) (first (cert7_757) (first (cert7_758) (first (cert7_759) (first (cert7_760) (first (cert7_761) (first (cert7_762) (first (cert7_763) (first (cert7_764) (first (cert7_765) (first (cert7_766) (first (cert7_767) (first (cert7_768) (first (cert7_769) (first (cert7_770) (first (cert7_771) (first (cert7_772) (first (cert7_773) (first (cert7_774) (first (cert7_775) (first (cert7_776) (first (cert7_777) (first (cert7_778) (first (cert7_779) (first (cert7_780) (first (cert7_781) (first (cert7_782) (first (cert7_783) (first (cert7_784) (first (cert7_785) (first (cert7_786) (first (cert7_787) (first (cert7_788) (first (cert7_789) (first (cert7_790) (first (cert7_791) (first (cert7_792) (first (cert7_793) (first (cert7_794) (first (cert7_795) (first (cert7_796) (first (cert7_797) (first (cert7_798) (first (cert7_799) (first (cert7_800) (first (cert7_801) (first (cert7_802) (first (cert7_803) (first (cert7_804) (first (cert7_805) (first (cert7_806) (first (cert7_807) (first (cert7_808) (first (cert7_809) (first (cert7_810) (first (cert7_811) (first (cert7_812) (first (cert7_813) (first (cert7_814) (first (cert7_815) (first (cert7_816) (first (cert7_817) (first (cert7_818) (first (cert7_819) (first (cert7_820) (first (cert7_821) (first (cert7_822) (first (cert7_823) (first (cert7_824) (first (cert7_825) (first (cert7_826) (first (cert7_827) (first (cert7_828) (first (cert7_829) (first (cert7_830) (first (cert7_831) (first (cert7_832) (first (cert7_833) (first (cert7_834) (first (cert7_835) (first (cert7_836) (first (cert7_837) (first (cert7_838) (first (cert7_839) (first (cert7_840) (first (cert7_841) (first (cert7_842) (first (cert7_843) (first (cert7_844) (first (cert7_845) (first (cert7_846) (first (cert7_847) (first (cert7_848) (first (cert7_849) (first (cert7_850) (first (cert7_851) (first (cert7_852) (first (cert7_853) (first (cert7_854) (first (cert7_855) (first (cert7_856) (first (cert7_857) (first (cert7_858) (first (cert7_859) (first (cert7_860) (first (cert7_861) (first (cert7_862) (first (cert7_863) (first (cert7_864) (first (cert7_865) (first (cert7_866) (first (cert7_867) (first (cert7_868) (first (cert7_869) (first (cert7_870) (first (cert7_871) (first (cert7_872) (first (cert7_873) (first (cert7_874) (first (cert7_875) (first (cert7_876) (first (cert7_877) (first (cert7_878) (first (cert7_879) (first (cert7_880) (first (cert7_881) (first (cert7_882) (first (cert7_883) (first (cert7_884) (first (cert7_885) (first (cert7_886) (first (cert7_887) (first (cert7_888) (first (cert7_889) (first (cert7_890) (first (cert7_891) (first (cert7_892) (first (cert7_893) (first (cert7_894) (first (cert7_895) (first (cert7_896) (first (cert7_897) (first (cert7_898) (first (cert7_899) (first (cert7_900) (first (cert7_901) (first (cert7_902) (first (cert7_903) (first (cert7_904) (first (cert7_905) (first (cert7_906) (first (cert7_907) (first (cert7_908) (first (cert7_909) (first (cert7_910) (first (cert7_911) (first (cert7_912) (first (cert7_913) (first (cert7_914) (first (cert7_915) (first (cert7_916) (first (cert7_917) (first (cert7_918) (first (cert7_919) (first (cert7_920) (first (cert7_921) (first (cert7_922) (first (cert7_923) (first (cert7_924) (first (cert7_925) (first (cert7_926) (first (cert7_927) (first (cert7_928) (first (cert7_929) (first (cert7_930) (first (cert7_931) (first (cert7_932) (first (cert7_933) (first (cert7_934) (first (cert7_935) (first (cert7_936) (first (cert7_937) (first (cert7_938) (first (cert7_939) (first (cert7_940) (first (cert7_941) (first (cert7_942) (first (cert7_943) (first (cert7_944) (first (cert7_945) (first (cert7_946) (first (cert7_947) (first (cert7_948) (first (cert7_949) (first (cert7_950) (first (cert7_951) (first (cert7_952) (first (cert7_953) (first (cert7_954) (first (cert7_955) (first (cert7_956) (first (cert7_957) (first (cert7_958) (first (cert7_959) (first (cert7_960) (first (cert7_961) (first (cert7_962) (first (cert7_963) (first (cert7_964) (first (cert7_965) (first (cert7_966) (first (cert7_967) (first (cert7_968) (first (cert7_969) (first (cert7_970) (first (cert7_971) (first (cert7_972) (first (cert7_973) (first (cert7_974) (first (cert7_975) (first (cert7_976) (first (cert7_977) (first (cert7_978) (first (cert7_979) (first (cert7_980) (first (cert7_981) (first (cert7_982) (first (cert7_983) (first (cert7_984) (first (cert7_985) (first (cert7_986) (first (cert7_987) (first (cert7_988) (first (cert7_989) (first (cert7_990) (first (cert7_991) (first (cert7_992) (first (cert7_993) (first (cert7_994) (first (cert7_995) (first (cert7_996) (first (cert7_997) (first (cert7_998) (first (cert7_999) (first (cert7_1000) (first (cert7_1001) (first (cert7_1002) (first (cert7_1003) (first (cert7_1004) (first (cert7_1005) (first (cert7_1006) (first (cert7_1007) (first (cert7_1008) (first (cert7_1009) (first (cert7_1010) (first (cert7_1011) (first (cert7_1012) (first (cert7_1013) (first (cert7_1014) (first (cert7_1015) (first (cert7_1016) (first (cert7_1017) (first (cert7_1018) (first (cert7_1019) (first (cert7_1020) (first (cert7_1021) (first (cert7_1022) (first (cert7_1023) (first (cert7_1024) (first (cert7_1025) (first (cert7_1026) (first (cert7_1027) (first (cert7_1028) (first (cert7_1029) (first (cert7_1030) (first (cert7_1031) (first (cert7_1032) (first (cert7_1033) (first (cert7_1034) (first (cert7_1035) (first (cert7_1036) (first (cert7_1037) (first (cert7_1038) (first (cert7_1039) (first (cert7_1040) (first (cert7_1041) (first (cert7_1042) (first (cert7_1043) (finish))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms classification7
end Lollipop.Census

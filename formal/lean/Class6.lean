import Tables6
import Classify
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def targets6 : List Label := [(4,false,448),(2,false,446),(3,false,444),(4,true,426)]
theorem example6_448 : 2*HT (modelGraph 6 4 false (by decide)) = (448:Rat) := by
  exact achieves _ 1 448 [[0,4,4,5,8,9],[4,0,4,5,8,9],[4,4,0,5,8,9],[3,3,3,0,3,4],[16,16,16,13,0,1],[31,31,31,28,15,0]] (by decide +kernel)
theorem example6_446 : 2*HT (modelGraph 6 2 false (by decide)) = (446:Rat) := by
  exact achieves _ 1 446 [[0,9,16,21,24,25],[1,0,7,12,15,16],[4,3,0,5,8,9],[9,8,5,0,3,4],[16,15,12,7,0,1],[25,24,21,16,9,0]] (by decide +kernel)
theorem example6_444 : 2*HT (modelGraph 6 3 false (by decide)) = (444:Rat) := by
  exact achieves _ 1 444 [[0,4,6,11,14,15],[4,0,6,11,14,15],[2,2,0,5,8,9],[9,9,7,0,3,4],[18,18,16,9,0,1],[29,29,27,20,11,0]] (by decide +kernel)
theorem example6_426 : 2*HT (modelGraph 6 4 true (by decide)) = (426:Rat) := by
  exact achieves _ 4 426 [[0,24,24,36,48,52],[11,0,14,19,31,35],[11,14,0,19,31,35],[20,16,16,0,12,16],[64,60,60,44,0,4],[116,112,112,96,52,0]] (by decide +kernel)
theorem cert6_0 : Certified 6 426 targets6 G6_0 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_1 : Certified 6 426 targets6 G6_1 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_2 : Certified 6 426 targets6 G6_2 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_3 : Certified 6 426 targets6 G6_3 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_4 : Certified 6 426 targets6 G6_4 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_5 : Certified 6 426 targets6 G6_5 := by
  apply below 1 [[0,10,10,10,10,9],[10,0,10,10,10,9],[10,10,0,10,10,9],[10,10,10,0,10,9],[10,10,10,10,0,9],[1,1,1,1,1,0]]
  decide +kernel
theorem cert6_6 : Certified 6 426 targets6 G6_6 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_7 : Certified 6 426 targets6 G6_7 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_8 : Certified 6 426 targets6 G6_8 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_9 : Certified 6 426 targets6 G6_9 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_10 : Certified 6 426 targets6 G6_10 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_11 : Certified 6 426 targets6 G6_11 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_12 : Certified 6 426 targets6 G6_12 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_13 : Certified 6 426 targets6 G6_13 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_14 : Certified 6 426 targets6 G6_14 := by
  apply below 1 [[0,17,17,17,9,16],[13,0,10,10,12,9],[13,10,0,10,12,9],[13,10,10,0,12,9],[1,8,8,8,0,7],[4,1,1,1,3,0]]
  decide +kernel
theorem cert6_15 : Certified 6 426 targets6 G6_15 := by
  apply below 1 [[0,12,12,13,13,11],[12,0,12,13,13,11],[12,12,0,13,13,11],[7,7,7,0,4,6],[7,7,7,4,0,6],[1,1,1,2,2,0]]
  decide +kernel
theorem cert6_16 : Certified 6 426 targets6 G6_16 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_17 : Certified 6 426 targets6 G6_17 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_18 : Certified 6 426 targets6 G6_18 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_19 : Certified 6 426 targets6 G6_19 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_20 : Certified 6 426 targets6 G6_20 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_21 : Certified 6 426 targets6 G6_21 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_22 : Certified 6 426 targets6 G6_22 := by
  apply discard [true,true,false,false,false,true]
  decide +kernel
theorem cert6_23 : Certified 6 426 targets6 G6_23 := by
  apply below 1 [[0,10,15,15,14,9],[10,0,15,15,14,9],[15,15,0,10,9,14],[15,15,10,0,9,14],[6,6,1,1,0,5],[1,1,6,6,5,0]]
  decide +kernel
theorem cert6_24 : Certified 6 426 targets6 G6_24 := by
  apply below 1 [[0,22,22,9,16,21],[18,0,10,17,14,9],[18,10,0,17,14,9],[1,13,13,0,7,12],[4,6,6,3,0,5],[9,1,1,8,5,0]]
  decide +kernel
theorem cert6_25 : Certified 6 426 targets6 G6_25 := by
  apply below 3 [[0,50,50,43,33,47],[46,0,36,41,43,33],[46,36,0,41,43,33],[17,19,19,0,14,16],[3,17,17,10,0,14],[13,3,3,8,10,0]]
  decide +kernel
theorem cert6_26 : Certified 6 426 targets6 G6_26 := by
  apply below 1 [[0,12,15,14,14,11],[12,0,15,14,14,11],[9,9,0,5,5,8],[7,7,4,0,6,6],[7,7,4,6,0,6],[1,1,4,3,3,0]]
  decide +kernel
theorem cert6_27 : Certified 6 426 targets6 G6_27 := by
  apply below 4 [[0,56,61,61,62,52],[56,0,61,61,62,52],[30,30,0,28,22,26],[30,30,28,0,22,26],[22,22,13,13,0,18],[4,4,9,9,10,0]]
  decide +kernel
theorem cert6_28 : Certified 6 426 targets6 G6_28 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_29 : Certified 6 426 targets6 G6_29 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_30 : Certified 6 426 targets6 G6_30 := by
  apply below 1 [[0,18,15,15,17,11],[18,0,15,15,11,17],[6,6,0,6,5,5],[6,6,6,0,5,5],[7,1,4,4,0,6],[1,7,4,4,6,0]]
  decide +kernel
theorem cert6_31 : Certified 6 426 targets6 G6_31 := by
  apply below 4 [[0,70,63,63,66,52],[70,0,63,63,52,66],[28,28,0,28,24,24],[28,28,28,0,24,24],[18,4,11,11,0,14],[4,18,11,11,14,0]]
  decide +kernel
theorem cert6_32 : Certified 6 426 targets6 G6_32 := by
  apply below 3 [[0,48,48,48,51,39],[22,0,21,21,17,19],[22,21,0,21,17,19],[22,21,21,0,17,19],[19,11,11,11,0,16],[3,9,9,9,12,0]]
  decide +kernel
theorem cert6_33 : Certified 6 426 targets6 G6_33 := by
  apply below 5 [[0,87,87,87,89,75],[41,0,40,40,34,36],[41,40,0,40,34,36],[41,40,40,0,34,36],[23,14,14,14,0,18],[5,12,12,12,14,0]]
  decide +kernel
theorem cert6_34 : Certified 6 426 targets6 G6_34 := by
  apply below 1 [[0,8,8,8,7,7],[8,0,8,8,7,7],[8,8,0,8,7,7],[8,8,8,0,7,7],[3,3,3,3,0,4],[3,3,3,3,4,0]]
  decide +kernel
theorem cert6_35 : Certified 6 426 targets6 G6_35 := by
  apply below 2 [[0,18,18,18,16,16],[18,0,18,18,16,16],[18,18,0,18,16,16],[18,18,18,0,16,16],[5,5,5,5,0,6],[5,5,5,5,6,0]]
  decide +kernel
theorem cert6_36 : Certified 6 426 targets6 G6_36 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_37 : Certified 6 426 targets6 G6_37 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_38 : Certified 6 426 targets6 G6_38 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_39 : Certified 6 426 targets6 G6_39 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_40 : Certified 6 426 targets6 G6_40 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_41 : Certified 6 426 targets6 G6_41 := by
  apply discard [true,true,true,false,false,false]
  decide +kernel
theorem cert6_42 : Certified 6 426 targets6 G6_42 := by
  apply below 1 [[0,12,20,20,11,18],[12,0,20,20,11,18],[12,12,0,4,11,6],[12,12,4,0,11,6],[1,1,9,9,0,7],[6,6,2,2,5,0]]
  decide +kernel
theorem cert6_43 : Certified 6 426 targets6 G6_43 := by
  apply below 4 [[0,56,72,68,68,52],[56,0,72,68,68,52],[40,40,0,24,24,36],[23,23,11,0,14,19],[23,23,11,14,0,19],[4,4,20,16,16,0]]
  decide +kernel
theorem cert6_44 : Certified 6 426 targets6 G6_44 := by
  apply below 1 [[0,16,18,18,18,15],[16,0,18,18,18,15],[6,6,0,4,4,5],[6,6,4,0,4,5],[6,6,4,4,0,5],[1,1,3,3,3,0]]
  decide +kernel
theorem cert6_45 : Certified 6 426 targets6 G6_45 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_46 : Certified 6 426 targets6 G6_46 := by
  apply discard [true,false,false,false,false,true]
  decide +kernel
theorem cert6_47 : Certified 6 426 targets6 G6_47 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_48 : Certified 6 426 targets6 G6_48 := by
  apply below 1 [[0,20,17,19,9,16],[20,0,17,9,19,16],[13,13,0,12,12,9],[11,1,8,0,10,7],[1,11,8,10,0,7],[4,4,1,3,3,0]]
  decide +kernel
theorem cert6_49 : Certified 6 426 targets6 G6_49 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_50 : Certified 6 426 targets6 G6_50 := by
  apply below 1 [[0,21,11,22,22,20],[15,0,14,13,13,11],[1,10,0,11,11,9],[10,7,9,0,4,6],[10,7,9,4,0,6],[4,1,3,2,2,0]]
  decide +kernel
theorem cert6_51 : Certified 6 426 targets6 G6_51 := by
  apply below 3 [[0,45,45,45,45,39],[25,0,28,28,14,22],[25,28,0,14,28,22],[25,28,14,0,28,22],[25,14,28,28,0,22],[3,6,6,6,6,0]]
  decide +kernel
theorem cert6_52 : Certified 6 426 targets6 G6_52 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_53 : Certified 6 426 targets6 G6_53 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_54 : Certified 6 426 targets6 G6_54 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_55 : Certified 6 426 targets6 G6_55 := by
  apply below 1 [[0,16,16,15,15,11],[16,0,16,15,11,15],[16,16,0,11,15,15],[5,5,1,0,4,4],[5,1,5,4,0,4],[1,5,5,4,4,0]]
  decide +kernel
theorem cert6_56 : Certified 6 426 targets6 G6_56 := by
  apply tagged 1 [[0,25,24,9,16,21],[25,0,9,24,21,16],[16,1,0,15,12,7],[1,16,15,0,7,12],[4,9,8,3,0,5],[9,4,3,8,5,0]] [0, 3, 4, 5, 2, 1] (2,false,446)
  decide +kernel
theorem cert6_57 : Certified 6 426 targets6 G6_57 := by
  apply below 2 [[0,33,29,32,31,22],[33,0,32,29,22,31],[13,16,0,9,14,11],[16,13,9,0,11,14],[11,2,10,7,0,9],[2,11,7,10,9,0]]
  decide +kernel
theorem cert6_58 : Certified 6 426 targets6 G6_58 := by
  apply below 3 [[0,73,33,68,70,60],[59,0,56,43,33,47],[3,40,0,35,37,27],[28,17,25,0,14,16],[26,3,23,10,0,14],[12,13,9,8,10,0]]
  decide +kernel
theorem cert6_59 : Certified 6 426 targets6 G6_59 := by
  apply below 4 [[0,77,76,52,71,73],[70,0,62,66,64,52],[36,29,0,32,23,25],[4,25,24,0,19,21],[20,20,12,16,0,16],[18,4,10,14,12,0]]
  decide +kernel
theorem cert6_60 : Certified 6 426 targets6 G6_60 := by
  apply below 5 [[0,85,85,75,75,55],[47,0,24,38,26,42],[47,24,0,26,38,42],[33,34,22,0,36,28],[33,22,34,36,0,28],[5,30,30,20,20,0]]
  decide +kernel
theorem cert6_61 : Certified 6 426 targets6 G6_61 := by
  apply below 11 [[0,189,177,172,179,143],[105,0,58,95,74,94],[89,54,0,93,86,78],[80,87,89,0,63,69],[59,38,54,35,0,48],[11,46,34,29,36,0]]
  decide +kernel
theorem cert6_62 : Certified 6 426 targets6 G6_62 := by
  apply below 21 [[0,364,364,371,371,315],[180,0,192,183,135,159],[180,192,0,135,183,159],[125,121,73,0,96,104],[125,73,121,96,0,104],[21,49,49,56,56,0]]
  decide +kernel
theorem cert6_63 : Certified 6 426 targets6 G6_63 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_64 : Certified 6 426 targets6 G6_64 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_65 : Certified 6 426 targets6 G6_65 := by
  apply below 4 [[0,84,80,52,72,72],[84,0,52,80,72,72],[32,4,0,28,20,20],[4,32,28,0,20,20],[19,19,15,15,0,14],[19,19,15,15,14,0]]
  decide +kernel
theorem cert6_66 : Certified 6 426 targets6 G6_66 := by
  apply below 2 [[0,40,37,37,38,30],[40,0,37,37,30,38],[11,11,0,8,9,9],[11,11,8,0,9,9],[10,2,7,7,0,8],[2,10,7,7,8,0]]
  decide +kernel
theorem cert6_67 : Certified 6 426 targets6 G6_67 := by
  apply tagged 1 [[0,11,20,29,29,27],[1,0,9,18,18,16],[4,3,0,9,9,7],[15,14,11,0,4,6],[15,14,11,4,0,6],[9,8,5,2,2,0]] [3, 4, 5, 2, 1, 0] (3,false,444)
  decide +kernel
theorem cert6_68 : Certified 6 426 targets6 G6_68 := by
  apply below 3 [[0,63,63,51,39,57],[35,0,14,30,32,22],[35,14,0,30,32,22],[19,26,26,0,16,20],[3,24,24,12,0,18],[13,6,6,8,10,0]]
  decide +kernel
theorem cert6_69 : Certified 6 426 targets6 G6_69 := by
  apply below 11 [[0,191,222,143,217,205],[75,0,87,64,68,84],[114,95,0,103,65,67],[11,48,79,0,74,62],[77,44,33,66,0,44],[61,56,31,50,40,0]]
  decide +kernel
theorem cert6_70 : Certified 6 426 targets6 G6_70 := by
  apply below 21 [[0,420,378,399,315,399],[220,0,198,139,199,155],[166,186,0,181,145,149],[129,69,123,0,108,96],[21,105,63,84,0,84],[97,53,59,64,76,0]]
  decide +kernel
theorem cert6_71 : Certified 6 426 targets6 G6_71 := by
  apply below 6 [[0,110,118,113,113,90],[50,0,40,51,51,44],[42,24,0,27,27,36],[35,33,25,0,24,29],[35,33,25,24,0,29],[6,20,28,23,23,0]]
  decide +kernel
theorem cert6_72 : Certified 6 426 targets6 G6_72 := by
  apply below 20 [[0,392,402,402,404,340],[184,0,190,190,156,164],[129,125,0,90,101,109],[129,125,90,0,101,109],[100,60,70,70,0,80],[20,52,62,62,64,0]]
  decide +kernel
theorem cert6_73 : Certified 6 426 targets6 G6_73 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_74 : Certified 6 426 targets6 G6_74 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_75 : Certified 6 426 targets6 G6_75 := by
  apply below 1 [[0,11,24,23,23,20],[1,0,13,12,12,9],[12,11,0,5,5,8],[10,9,4,0,6,6],[10,9,4,6,0,6],[4,3,4,3,3,0]]
  decide +kernel
theorem cert6_76 : Certified 6 426 targets6 G6_76 := by
  apply below 4 [[0,52,105,105,106,96],[4,0,53,53,54,44],[42,38,0,28,22,26],[42,38,28,0,22,26],[34,30,13,13,0,18],[16,12,9,9,10,0]]
  decide +kernel
theorem cert6_77 : Certified 6 426 targets6 G6_77 := by
  apply below 6 [[0,36,36,72,72,60],[27,0,42,57,57,45],[27,42,0,57,57,45],[68,62,62,0,28,44],[68,62,62,28,0,44],[24,18,18,12,12,0]]
  decide +kernel
theorem cert6_78 : Certified 6 426 targets6 G6_78 := by
  apply below 12 [[0,64,131,131,134,104],[64,0,131,131,134,104],[117,117,0,96,75,93],[117,117,96,0,75,93],[90,90,45,45,0,66],[24,24,27,27,30,0]]
  decide +kernel
theorem cert6_79 : Certified 6 426 targets6 G6_79 := by
  apply below 3 [[0,57,57,39,54,54],[27,0,21,24,18,18],[27,21,0,24,18,18],[3,18,18,0,15,15],[16,10,10,13,0,14],[16,10,10,13,14,0]]
  decide +kernel
theorem cert6_80 : Certified 6 426 targets6 G6_80 := by
  apply below 5 [[0,110,110,75,105,105],[50,0,40,45,35,35],[50,40,0,45,35,35],[5,35,35,0,30,30],[23,13,13,18,0,16],[23,13,13,18,16,0]]
  decide +kernel
theorem cert6_81 : Certified 6 426 targets6 G6_81 := by
  apply below 8 [[0,42,69,69,68,54],[42,0,69,69,54,68],[64,64,0,56,48,48],[64,64,56,0,48,48],[44,30,29,29,0,42],[30,44,29,29,42,0]]
  decide +kernel
theorem cert6_82 : Certified 6 426 targets6 G6_82 := by
  apply below 7 [[0,40,69,69,66,58],[40,0,69,69,58,66],[63,63,0,56,49,49],[63,63,56,0,49,49],[30,22,19,19,0,24],[22,30,19,19,24,0]]
  decide +kernel
theorem cert6_83 : Certified 6 426 targets6 G6_83 := by
  apply below 16 [[0,128,145,105,139,119],[128,0,145,105,139,119],[151,151,0,152,106,118],[63,63,104,0,82,94],[93,93,54,78,0,76],[49,49,42,66,52,0]]
  decide +kernel
theorem cert6_84 : Certified 6 426 targets6 G6_84 := by
  apply below 26 [[0,272,272,190,266,226],[259,0,234,251,201,215],[259,234,0,251,201,215],[98,172,172,0,148,144],[130,78,78,104,0,104],[62,64,64,72,76,0]]
  decide +kernel
theorem cert6_85 : Certified 6 426 targets6 G6_85 := by
  apply below 4 [[0,36,38,38,32,32],[36,0,38,38,32,32],[25,25,0,18,21,21],[25,25,18,0,21,21],[13,13,15,15,0,18],[13,13,15,15,18,0]]
  decide +kernel
theorem cert6_86 : Certified 6 426 targets6 G6_86 := by
  apply below 6 [[0,60,63,63,54,54],[60,0,63,63,54,54],[42,42,0,30,36,36],[42,42,30,0,36,36],[16,16,19,19,0,20],[16,16,19,19,20,0]]
  decide +kernel
theorem cert6_87 : Certified 6 426 targets6 G6_87 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_88 : Certified 6 426 targets6 G6_88 := by
  apply below 11 [[0,220,220,143,198,198],[116,0,56,105,90,76],[116,56,0,105,76,90],[11,77,77,0,55,55],[54,50,36,43,0,42],[54,36,50,43,42,0]]
  decide +kernel
theorem cert6_89 : Certified 6 426 targets6 G6_89 := by
  apply below 12 [[0,237,225,225,222,180],[123,0,84,84,105,111],[71,44,0,64,53,59],[71,44,64,0,53,59],[66,63,51,51,0,54],[12,57,45,45,42,0]]
  decide +kernel
theorem cert6_90 : Certified 6 426 targets6 G6_90 := by
  apply below 5 [[0,100,100,100,100,85],[32,0,30,24,24,27],[32,30,0,24,24,27],[32,24,24,0,30,27],[32,24,24,30,0,27],[5,15,15,15,15,0]]
  decide +kernel
theorem cert6_91 : Certified 6 426 targets6 G6_91 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_92 : Certified 6 426 targets6 G6_92 := by
  apply tagged 4 [[0,52,116,96,112,112],[4,0,64,44,60,60],[52,48,0,36,24,24],[16,12,20,0,16,16],[35,31,11,19,0,14],[35,31,11,19,14,0]] [2, 4, 5, 3, 1, 0] (4,true,426)
  decide +kernel
theorem cert6_93 : Certified 6 426 targets6 G6_93 := by
  apply below 21 [[0,483,315,476,434,448],[237,0,216,137,191,157],[21,168,0,161,119,133],[164,71,143,0,102,100],[110,113,89,90,0,94],[96,51,75,60,66,0]]
  decide +kernel
theorem cert6_94 : Certified 6 426 targets6 G6_94 := by
  apply below 20 [[0,450,420,340,430,430],[225,0,195,205,160,160],[120,120,0,100,100,100],[20,110,80,0,90,90],[101,56,71,81,0,72],[101,56,71,81,72,0]]
  decide +kernel
theorem cert6_95 : Certified 6 426 targets6 G6_95 := by
  apply below 6 [[0,90,126,126,135,135],[6,0,36,36,45,45],[34,28,0,32,25,25],[34,28,32,0,25,25],[45,39,27,27,0,24],[45,39,27,27,24,0]]
  decide +kernel
theorem cert6_96 : Certified 6 426 targets6 G6_96 := by
  apply below 15 [[0,335,319,319,255,322],[115,0,74,74,100,77],[95,70,0,90,80,75],[95,70,90,0,80,75],[15,80,64,64,0,67],[74,49,51,51,59,0]]
  decide +kernel
theorem cert6_97 : Certified 6 426 targets6 G6_97 := by
  apply below 15 [[0,336,336,339,339,285],[104,0,100,83,83,89],[104,100,0,83,83,89],[81,57,57,0,60,66],[81,57,57,60,0,66],[15,51,51,54,54,0]]
  decide +kernel
theorem cert6_98 : Certified 6 426 targets6 G6_98 := by
  apply below 1 [[0,8,8,9,5,5],[8,0,8,5,9,5],[8,8,0,5,5,9],[9,5,5,0,8,8],[5,9,5,8,0,8],[5,5,9,8,8,0]]
  decide +kernel
theorem cert6_99 : Certified 6 426 targets6 G6_99 := by
  apply below 15 [[0,140,147,77,124,103],[140,0,77,147,124,103],[147,77,0,140,103,124],[77,147,140,0,103,124],[72,72,51,51,0,63],[51,51,72,72,63,0]]
  decide +kernel
theorem cert6_100 : Certified 6 426 targets6 G6_100 := by
  apply below 1 [[0,6,6,11,10,10],[5,0,8,9,9,7],[5,8,0,9,7,9],[10,9,9,0,6,6],[6,6,4,3,0,4],[6,4,6,3,4,0]]
  decide +kernel
theorem cert6_101 : Certified 6 426 targets6 G6_101 := by
  apply below 29 [[0,175,332,231,314,292],[161,0,301,264,299,245],[308,291,0,267,190,216],[105,152,165,0,131,141],[198,197,98,141,0,138],[124,91,72,99,86,0]]
  decide +kernel
theorem cert6_102 : Certified 6 426 targets6 G6_102 := by
  apply below 15 [[0,135,135,105,105,135],[137,0,144,146,98,112],[137,144,0,98,146,112],[63,102,54,0,96,78],[63,54,102,96,0,78],[65,40,40,50,50,0]]
  decide +kernel
theorem cert6_103 : Certified 6 426 targets6 G6_103 := by
  apply below 55 [[0,594,596,398,547,482],[594,0,398,596,547,482],[412,214,0,396,293,318],[214,412,396,0,293,318],[335,335,265,265,0,295],[130,130,150,150,155,0]]
  decide +kernel
theorem cert6_104 : Certified 6 426 targets6 G6_104 := by
  apply below 1 [[0,10,10,10,8,8],[10,0,10,8,10,8],[10,10,0,8,8,10],[5,3,3,0,4,4],[3,5,3,4,0,4],[3,3,5,4,4,0]]
  decide +kernel
theorem cert6_105 : Certified 6 426 targets6 G6_105 := by
  apply below 35 [[0,320,244,326,246,307],[320,0,244,246,326,307],[140,140,0,210,210,175],[218,138,206,0,160,157],[138,218,206,160,0,157],[189,189,161,147,147,0]]
  decide +kernel
theorem cert6_106 : Certified 6 426 targets6 G6_106 := by
  apply below 61 [[0,623,460,589,516,608],[619,0,629,596,487,489],[260,433,0,309,398,346],[365,376,285,0,323,307],[204,179,286,235,0,236],[292,177,230,215,232,0]]
  decide +kernel
theorem cert6_107 : Certified 6 426 targets6 G6_107 := by
  apply below 99 [[0,1100,1054,1083,863,919],[1100,0,1054,863,1083,919],[666,666,0,549,549,585],[537,317,391,0,440,436],[317,537,391,440,0,436],[261,261,315,324,324,0]]
  decide +kernel
theorem cert6_108 : Certified 6 426 targets6 G6_108 := by
  apply below 3 [[0,30,27,27,21,21],[30,0,21,21,27,27],[17,11,0,16,14,14],[17,11,16,0,14,14],[11,17,14,14,0,16],[11,17,14,14,16,0]]
  decide +kernel
theorem cert6_109 : Certified 6 426 targets6 G6_109 := by
  apply below 10 [[0,115,80,80,105,105],[110,0,100,100,80,80],[40,65,0,60,55,55],[40,65,60,0,55,55],[48,28,38,38,0,36],[48,28,38,38,36,0]]
  decide +kernel
theorem cert6_110 : Certified 6 426 targets6 G6_110 := by
  apply below 23 [[0,173,225,225,238,195],[97,0,124,124,155,148],[141,116,0,138,109,120],[141,116,138,0,109,120],[158,151,113,113,0,119],[75,104,84,84,79,0]]
  decide +kernel
theorem cert6_111 : Certified 6 426 targets6 G6_111 := by
  apply below 111 [[0,1251,1194,1194,966,1032],[849,0,603,603,795,681],[766,577,0,740,652,658],[766,577,740,0,652,658],[354,585,468,468,0,486],[288,339,342,342,354,0]]
  decide +kernel
theorem cert6_112 : Certified 6 426 targets6 G6_112 := by
  apply below 30 [[0,318,318,270,270,324],[202,0,200,172,172,166],[202,200,0,172,172,166],[105,123,123,0,150,129],[105,123,123,150,0,129],[156,114,114,126,126,0]]
  decide +kernel
theorem cert6_113 : Certified 6 426 targets6 G6_113 := by
  apply below 30 [[0,348,348,354,300,300],[224,0,220,182,194,194],[224,220,0,182,194,194],[174,126,126,0,144,144],[85,103,103,109,0,110],[85,103,103,109,110,0]]
  decide +kernel
theorem cert6_114 : Certified 6 426 targets6 G6_114 := by
  apply below 1 [[0,6,6,5,5,5],[6,0,6,5,5,5],[6,6,0,5,5,5],[5,5,5,0,6,6],[5,5,5,6,0,6],[5,5,5,6,6,0]]
  decide +kernel
theorem cert6_115 : Certified 6 426 targets6 G6_115 := by
  apply below 9 [[0,51,51,51,63,63],[49,0,60,60,52,52],[49,60,0,60,52,52],[49,60,60,0,52,52],[45,36,36,36,0,36],[45,36,36,36,36,0]]
  decide +kernel
theorem cert6_116 : Certified 6 426 targets6 G6_116 := by
  apply below 36 [[0,264,264,226,226,232],[264,0,264,226,226,232],[264,264,0,226,226,232],[159,159,159,0,198,171],[159,159,159,198,0,171],[120,120,120,126,126,0]]
  decide +kernel
theorem cert6_117 : Certified 6 426 targets6 G6_117 := by
  apply below 3 [[0,24,24,21,21,21],[24,0,24,21,21,21],[24,24,0,21,21,21],[11,11,11,0,12,12],[11,11,11,12,0,12],[11,11,11,12,12,0]]
  decide +kernel
theorem cert6_118 : Certified 6 426 targets6 G6_118 := by
  apply discard [true,false,false,false,false,false]
  decide +kernel
theorem cert6_119 : Certified 6 426 targets6 G6_119 := by
  apply discard [true,true,false,false,false,false]
  decide +kernel
theorem cert6_120 : Certified 6 426 targets6 G6_120 := by
  apply tagged 1 [[0,15,31,31,31,28],[1,0,16,16,16,13],[9,8,0,4,4,5],[9,8,4,0,4,5],[9,8,4,4,0,5],[4,3,3,3,3,0]] [2, 3, 4, 5, 1, 0] (4,false,448)
  decide +kernel
theorem cert6_121 : Certified 6 426 targets6 G6_121 := by
  apply below 20 [[0,340,510,510,480,480],[20,0,170,170,140,140],[165,145,0,90,105,105],[165,145,90,0,105,105],[96,76,66,66,0,72],[96,76,66,66,72,0]]
  decide +kernel
theorem cert6_122 : Certified 6 426 targets6 G6_122 := by
  apply below 3 [[0,75,57,72,72,72],[25,0,22,17,17,17],[3,18,0,15,15,15],[16,11,13,0,12,12],[16,11,13,12,0,12],[16,11,13,12,12,0]]
  decide +kernel
theorem cert6_123 : Certified 6 426 targets6 G6_123 := by
  apply below 5 [[0,125,125,125,125,105],[29,0,22,22,22,24],[29,22,0,22,22,24],[29,22,22,0,22,24],[29,22,22,22,0,24],[5,20,20,20,20,0]]
  decide +kernel
theorem cert6_124 : Certified 6 426 targets6 G6_124 := by
  apply discard [true,false,false,false,true,true]
  decide +kernel
theorem cert6_125 : Certified 6 426 targets6 G6_125 := by
  apply below 3 [[0,49,49,14,43,22],[49,0,14,49,22,43],[49,14,0,49,22,43],[14,49,49,0,43,22],[27,6,6,27,0,21],[6,27,27,6,21,0]]
  decide +kernel
theorem cert6_126 : Certified 6 426 targets6 G6_126 := by
  apply below 3 [[0,16,41,38,38,26],[16,0,41,38,38,26],[39,39,0,21,21,33],[24,24,9,0,12,18],[24,24,9,12,0,18],[6,6,15,12,12,0]]
  decide +kernel
theorem cert6_127 : Certified 6 426 targets6 G6_127 := by
  apply below 2 [[0,12,26,26,26,20],[12,0,26,26,26,20],[16,16,0,9,9,12],[16,16,9,0,9,12],[16,16,9,9,0,12],[4,4,6,6,6,0]]
  decide +kernel
theorem cert6_128 : Certified 6 426 targets6 G6_128 := by
  apply below 2 [[0,12,20,16,21,21],[12,0,16,20,21,21],[12,8,0,12,9,9],[8,12,12,0,9,9],[13,13,9,9,0,8],[13,13,9,9,8,0]]
  decide +kernel
theorem cert6_129 : Certified 6 426 targets6 G6_129 := by
  apply below 28 [[0,180,328,328,304,268],[180,0,328,328,268,304],[203,203,0,126,147,147],[203,203,126,0,147,147],[128,92,96,96,0,108],[92,128,96,96,108,0]]
  decide +kernel
theorem cert6_130 : Certified 6 426 targets6 G6_130 := by
  apply below 15 [[0,180,165,165,105,105],[180,0,105,105,165,165],[107,47,0,64,100,84],[107,47,64,0,84,100],[47,107,100,84,0,64],[47,107,84,100,64,0]]
  decide +kernel
theorem cert6_131 : Certified 6 426 targets6 G6_131 := by
  apply below 55 [[0,675,637,412,603,468],[675,0,412,637,468,603],[425,200,0,405,290,335],[200,425,405,0,335,290],[279,144,178,223,0,225],[144,279,223,178,225,0]]
  decide +kernel
theorem cert6_132 : Certified 6 426 targets6 G6_132 := by
  apply below 16 [[0,120,176,180,180,136],[60,0,92,114,114,88],[112,88,0,76,76,104],[117,111,77,0,72,91],[117,111,77,72,0,91],[44,56,76,62,62,0]]
  decide +kernel
theorem cert6_133 : Certified 6 426 targets6 G6_133 := by
  apply below 26 [[0,212,318,318,302,256],[108,0,206,206,170,164],[207,199,0,130,149,163],[207,199,130,0,149,163],[138,110,96,96,0,114],[64,76,82,82,86,0]]
  decide +kernel
theorem cert6_134 : Certified 6 426 targets6 G6_134 := by
  apply below 2 [[0,25,23,23,18,18],[25,0,18,18,23,23],[11,6,0,8,9,9],[11,6,8,0,9,9],[6,11,9,9,0,8],[6,11,9,9,8,0]]
  decide +kernel
theorem cert6_135 : Certified 6 426 targets6 G6_135 := by
  apply below 33 [[0,264,264,352,352,341],[141,0,216,223,169,185],[141,216,0,169,223,185],[224,218,164,0,162,169],[224,164,218,162,0,169],[154,121,121,110,110,0]]
  decide +kernel
theorem cert6_136 : Certified 6 426 targets6 G6_136 := by
  apply below 23 [[0,195,268,219,258,258],[105,0,173,164,143,143],[172,167,0,131,130,130],[81,116,89,0,99,99],[118,93,86,97,0,92],[118,93,86,97,92,0]]
  decide +kernel
theorem cert6_137 : Certified 6 426 targets6 G6_137 := by
  apply below 57 [[0,665,665,513,513,646],[435,0,300,408,348,321],[435,300,0,348,408,321],[177,302,242,0,240,253],[177,242,302,240,0,253],[304,209,209,247,247,0]]
  decide +kernel
theorem cert6_138 : Certified 6 426 targets6 G6_138 := by
  apply below 185 [[0,2325,1790,2255,2255,1910],[1525,0,1445,1140,1140,1235],[630,1085,0,905,905,890],[1067,752,877,0,814,887],[1067,752,877,814,0,887],[510,635,650,675,675,0]]
  decide +kernel
theorem cert6_139 : Certified 6 426 targets6 G6_139 := by
  apply below 20 [[0,200,200,240,240,240],[75,0,110,95,95,95],[75,110,0,95,95,95],[112,92,92,0,88,88],[112,92,92,88,0,88],[112,92,92,88,88,0]]
  decide +kernel
theorem cert6_140 : Certified 6 426 targets6 G6_140 := by
  apply below 5 [[0,65,65,65,55,55],[31,0,24,24,26,26],[31,24,0,24,26,26],[31,24,24,0,26,26],[15,20,20,20,0,20],[15,20,20,20,20,0]]
  decide +kernel
theorem cert6_141 : Certified 6 426 targets6 G6_141 := by
  apply below 2 [[0,15,15,10,12,12],[15,0,10,15,12,12],[15,10,0,15,12,12],[10,15,15,0,12,12],[8,8,8,8,0,10],[8,8,8,8,10,0]]
  decide +kernel
theorem cert6_142 : Certified 6 426 targets6 G6_142 := by
  apply below 12 [[0,99,99,66,81,81],[99,0,66,99,81,81],[99,66,0,99,81,81],[66,99,99,0,81,81],[40,40,40,40,0,44],[40,40,40,40,44,0]]
  decide +kernel
theorem cert6_143 : Certified 6 426 targets6 G6_143 := by
  apply below 11 [[0,80,80,60,60,67],[80,0,60,80,60,67],[80,60,0,60,80,67],[60,80,60,0,80,67],[60,60,80,80,0,67],[33,33,33,33,33,0]]
  decide +kernel
theorem cert6_144 : Certified 6 426 targets6 G6_144 := by
  apply below 5 [[0,33,33,24,24,27],[33,0,24,33,27,24],[33,24,0,27,33,24],[24,33,27,0,24,33],[24,27,33,24,0,33],[27,24,24,33,33,0]]
  decide +kernel
theorem cert6_145 : Certified 6 426 targets6 G6_145 := by
  apply below 65 [[0,375,471,346,459,384],[375,0,346,471,384,459],[469,344,0,475,368,393],[344,469,475,0,393,368],[331,256,242,267,0,275],[256,331,267,242,275,0]]
  decide +kernel
theorem cert6_146 : Certified 6 426 targets6 G6_146 := by
  apply below 209 [[0,1210,1669,1619,1377,1384],[1210,0,1669,1377,1619,1384],[1653,1653,0,1292,1292,1387],[1175,933,864,0,968,997],[933,1175,864,968,0,997],[684,684,703,741,741,0]]
  decide +kernel
theorem cert6_147 : Certified 6 426 targets6 G6_147 := by
  apply below 56 [[0,440,360,360,432,344],[440,0,360,360,344,432],[245,245,0,308,259,259],[245,245,308,0,259,259],[316,228,258,258,0,264],[228,316,258,258,264,0]]
  decide +kernel
theorem cert6_148 : Certified 6 426 targets6 G6_148 := by
  apply below 56 [[0,480,470,374,401,401],[480,0,374,470,401,401],[346,250,0,288,291,291],[250,346,288,0,291,291],[203,203,217,217,0,224],[203,203,217,217,224,0]]
  decide +kernel
theorem cert6_149 : Certified 6 426 targets6 G6_149 := by
  apply below 45 [[0,275,345,345,290,290],[275,0,290,290,345,345],[249,194,0,198,209,209],[249,194,198,0,209,209],[194,249,209,209,0,198],[194,249,209,209,198,0]]
  decide +kernel
theorem cert6_150 : Certified 6 426 targets6 G6_150 := by
  apply below 90 [[0,625,625,750,750,640],[425,0,540,455,455,465],[425,540,0,455,455,465],[546,451,451,0,432,466],[546,451,451,432,0,466],[320,345,345,350,350,0]]
  decide +kernel
theorem cert6_151 : Certified 6 426 targets6 G6_151 := by
  apply below 45 [[0,405,405,345,345,345],[297,0,234,252,252,252],[297,234,0,252,252,252],[175,190,190,0,195,195],[175,190,190,195,0,195],[175,190,190,195,195,0]]
  decide +kernel
theorem cert6_152 : Certified 6 426 targets6 G6_152 := by
  apply below 1 [[0,6,5,5,5,5],[6,0,5,5,5,5],[5,5,0,6,5,5],[5,5,6,0,5,5],[5,5,5,5,0,6],[5,5,5,5,6,0]]
  decide +kernel
theorem cert6_153 : Certified 6 426 targets6 G6_153 := by
  apply below 12 [[0,78,65,65,67,67],[78,0,65,65,67,67],[65,65,0,78,67,67],[65,65,78,0,67,67],[50,50,50,50,0,52],[50,50,50,50,52,0]]
  decide +kernel
theorem cert6_154 : Certified 6 426 targets6 G6_154 := by
  apply below 6 [[0,42,36,36,36,36],[42,0,36,36,36,36],[27,27,0,28,28,28],[27,27,28,0,28,28],[27,27,28,28,0,28],[27,27,28,28,28,0]]
  decide +kernel
theorem cert6_155 : Certified 6 426 targets6 G6_155 := by
  apply below 1 [[0,5,5,5,5,5],[5,0,5,5,5,5],[5,5,0,5,5,5],[5,5,5,0,5,5],[5,5,5,5,0,5],[5,5,5,5,5,0]]
  decide +kernel
theorem classification6 {V : Type} {A : V → V → Bool} {xs : List V}
    (g : Valid A xs) (h : xs.length = 6) : Ranked 6 426 targets6 g := by
  refine lifted cover6 ?_ g h
  exact first (cert6_0) (first (cert6_1) (first (cert6_2) (first (cert6_3) (first (cert6_4) (first (cert6_5) (first (cert6_6) (first (cert6_7) (first (cert6_8) (first (cert6_9) (first (cert6_10) (first (cert6_11) (first (cert6_12) (first (cert6_13) (first (cert6_14) (first (cert6_15) (first (cert6_16) (first (cert6_17) (first (cert6_18) (first (cert6_19) (first (cert6_20) (first (cert6_21) (first (cert6_22) (first (cert6_23) (first (cert6_24) (first (cert6_25) (first (cert6_26) (first (cert6_27) (first (cert6_28) (first (cert6_29) (first (cert6_30) (first (cert6_31) (first (cert6_32) (first (cert6_33) (first (cert6_34) (first (cert6_35) (first (cert6_36) (first (cert6_37) (first (cert6_38) (first (cert6_39) (first (cert6_40) (first (cert6_41) (first (cert6_42) (first (cert6_43) (first (cert6_44) (first (cert6_45) (first (cert6_46) (first (cert6_47) (first (cert6_48) (first (cert6_49) (first (cert6_50) (first (cert6_51) (first (cert6_52) (first (cert6_53) (first (cert6_54) (first (cert6_55) (first (cert6_56) (first (cert6_57) (first (cert6_58) (first (cert6_59) (first (cert6_60) (first (cert6_61) (first (cert6_62) (first (cert6_63) (first (cert6_64) (first (cert6_65) (first (cert6_66) (first (cert6_67) (first (cert6_68) (first (cert6_69) (first (cert6_70) (first (cert6_71) (first (cert6_72) (first (cert6_73) (first (cert6_74) (first (cert6_75) (first (cert6_76) (first (cert6_77) (first (cert6_78) (first (cert6_79) (first (cert6_80) (first (cert6_81) (first (cert6_82) (first (cert6_83) (first (cert6_84) (first (cert6_85) (first (cert6_86) (first (cert6_87) (first (cert6_88) (first (cert6_89) (first (cert6_90) (first (cert6_91) (first (cert6_92) (first (cert6_93) (first (cert6_94) (first (cert6_95) (first (cert6_96) (first (cert6_97) (first (cert6_98) (first (cert6_99) (first (cert6_100) (first (cert6_101) (first (cert6_102) (first (cert6_103) (first (cert6_104) (first (cert6_105) (first (cert6_106) (first (cert6_107) (first (cert6_108) (first (cert6_109) (first (cert6_110) (first (cert6_111) (first (cert6_112) (first (cert6_113) (first (cert6_114) (first (cert6_115) (first (cert6_116) (first (cert6_117) (first (cert6_118) (first (cert6_119) (first (cert6_120) (first (cert6_121) (first (cert6_122) (first (cert6_123) (first (cert6_124) (first (cert6_125) (first (cert6_126) (first (cert6_127) (first (cert6_128) (first (cert6_129) (first (cert6_130) (first (cert6_131) (first (cert6_132) (first (cert6_133) (first (cert6_134) (first (cert6_135) (first (cert6_136) (first (cert6_137) (first (cert6_138) (first (cert6_139) (first (cert6_140) (first (cert6_141) (first (cert6_142) (first (cert6_143) (first (cert6_144) (first (cert6_145) (first (cert6_146) (first (cert6_147) (first (cert6_148) (first (cert6_149) (first (cert6_150) (first (cert6_151) (first (cert6_152) (first (cert6_153) (first (cert6_154) (first (cert6_155) (finish))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms classification6
end Lollipop.Census

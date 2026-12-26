import RankSmall
namespace Lollipop.Rank.SmallOrder
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
theorem check_6 : checked 6 5 = true := by decide +kernel
theorem check_11 : checked 11 5 = true := by decide +kernel
theorem check_16 : checked 16 5 = true := by decide +kernel
theorem check_21 : checked 21 5 = true := by decide +kernel
theorem check_26 : checked 26 5 = true := by decide +kernel
theorem check_31 : checked 31 5 = true := by decide +kernel
theorem check_36 : checked 36 5 = true := by decide +kernel
theorem check_41 : checked 41 5 = true := by decide +kernel
theorem check_46 : checked 46 5 = true := by decide +kernel
theorem check_51 : checked 51 5 = true := by decide +kernel
theorem check_56 : checked 56 5 = true := by decide +kernel
theorem check_61 : checked 61 5 = true := by decide +kernel
theorem check_66 : checked 66 5 = true := by decide +kernel
theorem check_71 : checked 71 5 = true := by decide +kernel
theorem check_76 : checked 76 5 = true := by decide +kernel
theorem check_81 : checked 81 5 = true := by decide +kernel
theorem check_86 : checked 86 5 = true := by decide +kernel
theorem check_91 : checked 91 5 = true := by decide +kernel
theorem check_96 : checked 96 5 = true := by decide +kernel
theorem check_101 : checked 101 5 = true := by decide +kernel
theorem check_106 : checked 106 5 = true := by decide +kernel
theorem check_111 : checked 111 5 = true := by decide +kernel
theorem check_116 : checked 116 5 = true := by decide +kernel
theorem check_121 : checked 121 5 = true := by decide +kernel
theorem check_126 : checked 126 5 = true := by decide +kernel
theorem check_131 : checked 131 5 = true := by decide +kernel
theorem check_136 : checked 136 5 = true := by decide +kernel
theorem check_141 : checked 141 4 = true := by decide +kernel
theorem all_checked {n : Nat} (lo : 6 ≤ n) (hi : n ≤ 144) : checkN n = true := by
  have sel {a b : Nat} (e : checked a b = true) (l : a ≤ n) (h : n < a+b) :
      checkN n = true := by
    have k := List.all_eq_true.mp e (n-a) (List.mem_range.mpr (by omega))
    simpa only [show a+(n-a)=n by omega] using k
  by_cases h6 : n < 11
  · exact sel check_6 (by omega) h6
  by_cases h11 : n < 16
  · exact sel check_11 (by omega) h11
  by_cases h16 : n < 21
  · exact sel check_16 (by omega) h16
  by_cases h21 : n < 26
  · exact sel check_21 (by omega) h21
  by_cases h26 : n < 31
  · exact sel check_26 (by omega) h26
  by_cases h31 : n < 36
  · exact sel check_31 (by omega) h31
  by_cases h36 : n < 41
  · exact sel check_36 (by omega) h36
  by_cases h41 : n < 46
  · exact sel check_41 (by omega) h41
  by_cases h46 : n < 51
  · exact sel check_46 (by omega) h46
  by_cases h51 : n < 56
  · exact sel check_51 (by omega) h51
  by_cases h56 : n < 61
  · exact sel check_56 (by omega) h56
  by_cases h61 : n < 66
  · exact sel check_61 (by omega) h61
  by_cases h66 : n < 71
  · exact sel check_66 (by omega) h66
  by_cases h71 : n < 76
  · exact sel check_71 (by omega) h71
  by_cases h76 : n < 81
  · exact sel check_76 (by omega) h76
  by_cases h81 : n < 86
  · exact sel check_81 (by omega) h81
  by_cases h86 : n < 91
  · exact sel check_86 (by omega) h86
  by_cases h91 : n < 96
  · exact sel check_91 (by omega) h91
  by_cases h96 : n < 101
  · exact sel check_96 (by omega) h96
  by_cases h101 : n < 106
  · exact sel check_101 (by omega) h101
  by_cases h106 : n < 111
  · exact sel check_106 (by omega) h106
  by_cases h111 : n < 116
  · exact sel check_111 (by omega) h111
  by_cases h116 : n < 121
  · exact sel check_116 (by omega) h116
  by_cases h121 : n < 126
  · exact sel check_121 (by omega) h121
  by_cases h126 : n < 131
  · exact sel check_126 (by omega) h126
  by_cases h131 : n < 136
  · exact sel check_131 (by omega) h131
  by_cases h136 : n < 141
  · exact sel check_136 (by omega) h136
  exact sel check_141 (by omega) (by omega)
#print axioms all_checked
end Lollipop.Rank.SmallOrder

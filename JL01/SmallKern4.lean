import JL01.SmallTab

/-! Kernel evaluation of the finite check for 4 teams. -/

namespace JL01

set_option maxRecDepth 100000 in
theorem small4_0_0 : checkLi (testS 4 6 tab4) 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_0_1 : checkLi (testS 4 6 tab4) 0 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_0_2 : checkLi (testS 4 6 tab4) 0 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_0_3 : checkLi (testS 4 6 tab4) 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_1_0 : checkLi (testS 4 6 tab4) 1 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_1_1 : checkLi (testS 4 6 tab4) 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_1_2 : checkLi (testS 4 6 tab4) 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_1_3 : checkLi (testS 4 6 tab4) 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_2_0 : checkLi (testS 4 6 tab4) 2 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_2_1 : checkLi (testS 4 6 tab4) 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_2_2 : checkLi (testS 4 6 tab4) 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_2_3 : checkLi (testS 4 6 tab4) 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_3_0 : checkLi (testS 4 6 tab4) 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_3_1 : checkLi (testS 4 6 tab4) 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_3_2 : checkLi (testS 4 6 tab4) 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_3_3 : checkLi (testS 4 6 tab4) 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_4_0 : checkLi (testS 4 6 tab4) 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_4_1 : checkLi (testS 4 6 tab4) 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_4_2 : checkLi (testS 4 6 tab4) 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_4_3 : checkLi (testS 4 6 tab4) 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_5_0 : checkLi (testS 4 6 tab4) 5 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_5_1 : checkLi (testS 4 6 tab4) 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_5_2 : checkLi (testS 4 6 tab4) 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small4_5_3 : checkLi (testS 4 6 tab4) 5 3 = true := by decide +kernel

end JL01

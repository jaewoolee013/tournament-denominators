import JL01.SmallTab

/-! Kernel evaluation of the finite check for 6 teams. -/

namespace JL01

set_option maxRecDepth 100000 in
theorem small6_0_0 : checkLi (testS 6 12 tab6) 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_0_1 : checkLi (testS 6 12 tab6) 0 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_0_2 : checkLi (testS 6 12 tab6) 0 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_0_3 : checkLi (testS 6 12 tab6) 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_1_0 : checkLi (testS 6 12 tab6) 1 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_1_1 : checkLi (testS 6 12 tab6) 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_1_2 : checkLi (testS 6 12 tab6) 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_1_3 : checkLi (testS 6 12 tab6) 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_5_0 : checkLi (testS 6 12 tab6) 5 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_5_1 : checkLi (testS 6 12 tab6) 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_5_2 : checkLi (testS 6 12 tab6) 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_5_3 : checkLi (testS 6 12 tab6) 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_2_0 : checkLi (testS 6 12 tab6) 2 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_2_1 : checkLi (testS 6 12 tab6) 2 1 = true := by decide +kernel

end JL01

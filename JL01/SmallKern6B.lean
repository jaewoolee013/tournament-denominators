import JL01.SmallTab

/-! Kernel evaluation of the finite check for 6 teams. -/

namespace JL01

set_option maxRecDepth 100000 in
theorem small6_2_2 : checkLi (testS 6 12 tab6) 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_2_3 : checkLi (testS 6 12 tab6) 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_3_0 : checkLi (testS 6 12 tab6) 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_3_1 : checkLi (testS 6 12 tab6) 3 1 = true := by decide +kernel

end JL01

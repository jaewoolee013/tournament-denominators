import JL01.SmallTab

/-! Kernel evaluation of the finite check for 6 teams. -/

namespace JL01

set_option maxRecDepth 100000 in
theorem small6_3_2 : checkLi (testS 6 12 tab6) 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_4_0 : checkLi (testS 6 12 tab6) 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_4_1 : checkLi (testS 6 12 tab6) 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_4_2 : checkLi (testS 6 12 tab6) 4 2 = true := by decide +kernel

end JL01

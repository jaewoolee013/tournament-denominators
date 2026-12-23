import JL01.SmallTab

/-! Kernel evaluation of the finite check for 6 teams. -/

namespace JL01

set_option maxRecDepth 100000 in
theorem small6_3_3 : checkLi (testS 6 12 tab6) 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem small6_4_3 : checkLi (testS 6 12 tab6) 4 3 = true := by decide +kernel

end JL01

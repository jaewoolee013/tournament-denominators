import JL01.Check

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JL01

set_option maxRecDepth 100000 in
theorem kern0_0 : checkLi testA 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern0_1 : checkLi testA 0 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern0_2 : checkLi testA 0 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern0_3 : checkLi testA 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern1_0 : checkLi testA 1 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern1_1 : checkLi testA 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern1_2 : checkLi testA 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern1_3 : checkLi testA 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern5_0 : checkLi testA 5 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern5_1 : checkLi testA 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern5_2 : checkLi testA 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern5_3 : checkLi testA 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern2_0 : checkLi testA 2 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern2_1 : checkLi testA 2 1 = true := by decide +kernel

end JL01

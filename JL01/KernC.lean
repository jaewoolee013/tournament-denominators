import JL01.Check

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JL01

set_option maxRecDepth 100000 in
theorem kern3_2 : checkLi testA 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern4_0 : checkLi testA 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern4_1 : checkLi testA 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern4_2 : checkLi testA 4 2 = true := by decide +kernel

end JL01

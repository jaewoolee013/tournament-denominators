import JL01.Check

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JL01

set_option maxRecDepth 100000 in
theorem kern2_2 : checkLi testA 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern2_3 : checkLi testA 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern3_0 : checkLi testA 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern3_1 : checkLi testA 3 1 = true := by decide +kernel

end JL01

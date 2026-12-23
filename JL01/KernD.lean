import JL01.Check

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JL01

set_option maxRecDepth 100000 in
theorem kern3_3 : checkLi testA 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kern4_3 : checkLi testA 4 3 = true := by decide +kernel

end JL01

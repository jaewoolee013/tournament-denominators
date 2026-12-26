import JR05.TabB

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JR05

open JL01

set_option maxRecDepth 100000 in
theorem kernB2_2 : checkLi testB 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB2_3 : checkLi testB 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB3_0 : checkLi testB 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB3_1 : checkLi testB 3 1 = true := by decide +kernel

end JR05

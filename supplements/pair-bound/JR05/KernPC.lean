import JR05.TabB

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JR05

open JL01

set_option maxRecDepth 100000 in
theorem kernB3_2 : checkLi testB 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB4_0 : checkLi testB 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB4_1 : checkLi testB 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB4_2 : checkLi testB 4 2 = true := by decide +kernel

end JR05

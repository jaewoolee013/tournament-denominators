import JR05.TabB

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JR05

open JL01

set_option maxRecDepth 100000 in
theorem kernB3_3 : checkLi testB 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB4_3 : checkLi testB 4 3 = true := by decide +kernel

end JR05

import JR05.TabB

/-! Kernel evaluation of the finite check (no compiled code, no `native_decide`). -/

namespace JR05

open JL01

set_option maxRecDepth 100000 in
theorem kernB0_0 : checkLi testB 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB0_1 : checkLi testB 0 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB0_2 : checkLi testB 0 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB0_3 : checkLi testB 0 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB1_0 : checkLi testB 1 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB1_1 : checkLi testB 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB1_2 : checkLi testB 1 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB1_3 : checkLi testB 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB5_0 : checkLi testB 5 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB5_1 : checkLi testB 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB5_2 : checkLi testB 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB5_3 : checkLi testB 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB2_0 : checkLi testB 2 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kernB2_1 : checkLi testB 2 1 = true := by decide +kernel

end JR05

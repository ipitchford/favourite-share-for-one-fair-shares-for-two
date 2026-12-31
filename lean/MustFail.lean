import Boundary
open EFXBoundary
/-! Control: each `decide` below must be REJECTED (the claims are false). -/
-- six goods with the additive agent `a6` as chooser: a division exists, so the check must fail
example : allDiv 6 (goodsB 6 ta6 ta6 tb6) 0 0 0 = true := by decide +kernel
-- eight chores without the envy-free demand
example : allDiv 8 (fun x y z => !(choreB ta8 8 x y && choreB ta8 8 x z && choreB tb8 8 y x &&
    choreB tb8 8 y z && choreB tu8 8 z x && choreB tu8 8 z y)) 0 0 0 = true := by decide +kernel

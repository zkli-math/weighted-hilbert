import Init

/-!
# Isolating parameter cells in Appendix A

Each integer s denotes the open interval with endpoints s/1000 and
(s+1)/1000. The two lists share exactly one cell.
-/
namespace WeightedHilbert.Algebraic

def cells (n : Nat) : List Nat :=
  if n = 42 then
    [962, 964, 1575, 2208, 2837, 3518, 4235, 4987, 5774, 6594,
     7446, 8331, 9248, 10196, 11177, 12191, 13237, 14318, 15432, 16582,
     17768, 18991, 20253, 21556, 22901, 24291, 25727, 27214, 28753, 30350,
     32008, 33733, 35531, 37411, 39382, 41457, 43653, 45991, 48504, 51240,
     54276, 57767, 62108]
  else if n = 43 then
    [964, 967, 1573, 2204, 2829, 3506, 4218, 4965, 5745, 6559,
     7404, 8281, 9189, 10129, 11100, 12103, 13137, 14205, 15305, 16440,
     17609, 18815, 20058, 21339, 22662, 24026, 25435, 26891, 28396, 29955,
     31571, 33249, 34993, 36812, 38712, 40704, 42800, 45018, 47379, 49915,
     52675, 55739, 59260, 63636]
  else []

variable {n s : Nat}

theorem cells_length (hn : n = 42 ∨ n = 43) : (cells n).length = n+1 := by
  rcases hn with rfl | rfl <;> rfl

theorem cells_nodup (hn : n = 42 ∨ n = 43) : (cells n).Nodup := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem cells_pos (hn : n = 42 ∨ n = 43) (hs : s ∈ cells n) : 0 < s := by
  have h : ∀ j ∈ cells n, 0 < j := by rcases hn with rfl | rfl <;> decide +kernel
  exact h s hs

theorem cells_common (h42 : s ∈ cells 42) (h43 : s ∈ cells 43) : s = 964 := by
  have h : ∀ j ∈ cells 42, j ∈ cells 43 → j = 964 := by decide +kernel
  exact h s h42 h43

theorem cells_anchor (hn : n = 42 ∨ n = 43) : 964 ∈ cells n := by
  rcases hn with rfl | rfl <;> decide +kernel

end WeightedHilbert.Algebraic

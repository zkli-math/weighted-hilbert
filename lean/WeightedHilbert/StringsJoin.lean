import WeightedHilbert.StringsLocal

/-!
# Cutting at a short ratio and joining the assignments

A block can be split at any qualifying gap. Each subproblem retains its
actual external ratios. At the join, the two entry tests give the missing
comparisons in the two directions. Induction on length then handles all
cuts without requiring a distinguished ordering among them.
-/
noncomputable section
namespace WeightedHilbert.Strings
open Stopping

variable {E : Ends} {c : ℝ} {n k m : ℕ} {a b d e : Label}

/-- The cut separates the first `k` sites and the last `m` sites.
Its left label is `d` and its right label is `e`. -/
def JoinAt (k : ℕ) {n : ℕ} (d e : Label) (p q : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = k → j.val = k → Across d e (p i) (q j)

theorem Linked.append (hk : 0 < k) (hm : 0 < m) {p q : Fin (k+m) → ℝ}
    {r₁ l₁ : Fin k → Ray} {r₂ l₂ : Fin m → Ray}
    (h₁ : Linked E c a d (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) r₁ l₁)
    (h₂ : Linked E c e b (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) r₂ l₂)
    (cut : JoinAt k d e p q) :
    Linked E c a b p q (Fin.append r₁ r₂) (Fin.append l₁ l₂) := by
  constructor
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₁.goodR i
    | right i => rw [Fin.append_right]; exact h₂.goodR i
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₁.goodL i
    | right i => rw [Fin.append_right]; exact h₂.goodL i
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₁.slopeR i
    | right i => rw [Fin.append_right]; exact h₂.slopeR i
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₁.slopeL i
    | right i => rw [Fin.append_right]; exact h₂.slopeL i
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]; exact h₁.budget i
    | right i => rw [Fin.append_right,Fin.append_right]; exact h₂.budget i
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]; exact h₁.left i
    | right i => rw [Fin.coe_natAdd]; intro hi; omega
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.coe_castAdd]; intro hi; omega
    | right i =>
      rw [Fin.coe_natAdd,Fin.append_right,Fin.append_right]
      intro hi
      exact h₂.right i (by omega)
  intro i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact h₁.next i j
    | right j =>
      intro hij
      rw [Fin.coe_castAdd,Fin.coe_natAdd] at hij
      have hi : i.val + 1 = k := by omega
      have hj : j.val = 0 := by omega
      have hc := cut (Fin.castAdd m i) (Fin.natAdd k j) hi (by rw [Fin.coe_natAdd,hj,add_zero])
      obtain ⟨out₁,in₁⟩ := h₁.right i hi
      obtain ⟨out₂,in₂⟩ := h₂.left j hj
      have fr := cross_tests hc (h₁.goodR i) (h₁.slopeR i) out₁ in₂
      have fl := cross_tests hc.symm (h₂.goodL j) (h₂.slopeL j) out₂ in₁
      simp only [Fin.append_left,Fin.append_right]
      exact ⟨fr.1,fr.2,fl⟩
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.coe_natAdd,Fin.coe_castAdd]
      intro hij
      omega
    | right j =>
      simp only [Fin.coe_natAdd,Fin.append_right]
      intro hij
      exact h₂.next i j (by omega)

/-- Solvability for a block with arbitrary exterior labels consistent
with its actual endpoint ratios. -/
def Solvable (E : Ends) (c : ℝ) (n : ℕ) : Prop :=
  ∀ a b (p q : Fin n → ℝ), Ratios a b p q → ∃ r l, Linked E c a b p q r l

private theorem solve_cut {n k m : ℕ} (hlen : k+m = n)
    (hk : 0 < k) (hm : 0 < m) (hs₁ : Solvable E c k) (hs₂ : Solvable E c m)
    {p q : Fin n → ℝ} (hr : Ratios a b p q) (cut : JoinAt k d e p q) :
    ∃ r l, Linked E c a b p q r l := by
  subst n
  let i : Fin (k+m) := ⟨k-1,by omega⟩
  let j : Fin (k+m) := ⟨k,by omega⟩
  have hi : i.val+1 = k := by dsimp [i]; omega
  have hj : j.val = k := rfl
  have hr₁ : Ratios a d (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) := by
    refine ⟨fun x => hr.right _,fun x => hr.left _,fun x => hr.site _,
      fun x y hxy => hr.edge _ _ hxy,fun x hx => hr.first _ hx,?_⟩
    intro x hx
    exact (cut (Fin.castAdd m x) j hx hj).small_ne
  have hr₂ : Ratios e b (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) := by
    refine ⟨fun x => hr.right _,fun x => hr.left _,fun x => hr.site _,?_,?_,?_⟩
    · intro x y hxy
      exact hr.edge (Fin.natAdd k x) (Fin.natAdd k y) (by
        rw [Fin.coe_natAdd,Fin.coe_natAdd]; omega)
    · intro x hx
      exact (cut i (Fin.natAdd k x) hi (by rw [Fin.coe_natAdd,hx,add_zero])).symm.small_ne
    · intro x hx
      exact hr.last (Fin.natAdd k x) (by rw [Fin.coe_natAdd]; omega)
  obtain ⟨r₁,l₁,h₁⟩ := hs₁ _ _ _ _ hr₁
  obtain ⟨r₂,l₂,h₂⟩ := hs₂ _ _ _ _ hr₂
  exact ⟨_,_,h₁.append hk hm h₂ cut⟩

/-- The two local certificates solve every finite nonempty block. -/
theorem solvable (reg : RegularCertificate E c) (tab : TableCertificate E c)
    (n : ℕ) (hn : 1 ≤ n) : Solvable E c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p q hr
    by_cases h : ∃ i j : Fin n, i.val + 1 = j.val ∧ min (p i) (q j) < ρ
    · obtain ⟨i,j,hij,hcut⟩ := h
      obtain ⟨d,e,hde⟩ := label_cut (hr.right i) (hr.left j) (hr.edge i j hij) hcut
      have cut : JoinAt j.val d e p q := by
        intro x y hx hy
        have ex : x = i := Fin.ext (by omega)
        have ey : y = j := Fin.ext hy
        rwa [ex,ey]
      exact solve_cut (k := j.val) (m := n-j.val) (by omega) (by omega) (by omega)
        (ih _ j.isLt (by omega)) (ih _ (by omega) (by omega)) hr cut
    · exact solve_string reg tab hn hr
        (fun i j hij => le_of_not_gt (fun hcut => h ⟨i,j,hij,hcut⟩))

end WeightedHilbert.Strings

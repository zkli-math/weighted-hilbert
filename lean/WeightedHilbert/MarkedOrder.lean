import WeightedHilbert.MarkedPieces

/-!
# Reading the labels after arranging all points in increasing order

An exact step out of a point is a nearest distance. It cannot
contain a site from any other copy. This gives consecutiveness even
in the final configuration containing every generation.
-/
noncomputable section
open Set
namespace WeightedHilbert.Insertion
open Strings

variable {I : Type} {n m : ℕ} {x b : Fin m → ℝ} {d : ℝ}

private theorem consecutive (hx : StrictMono x) (hb : Admissible x b)
    {i j : Fin m} (hd : 0 < d) (he : x j - x i = d) (ha : b i = d ∨ b j = d) :
    i.val+1 = j.val := by
  have hij : i < j := hx.lt_iff_lt.mp (by linarith)
  by_contra hn
  let k : Fin m := ⟨i.val+1,by omega⟩
  have hik : i < k := by change i.val < i.val+1; omega
  have hkj : k < j := by change i.val+1 < j.val; omega
  rcases ha with hi|hj
  · have h := hb.sep i k hik.ne
    rw [abs_of_neg (sub_neg.mpr (hx hik)),hi] at h
    linarith only [h,he,hx hkj]
  · have h := hb.sep j k hkj.ne'
    rw [abs_of_pos (sub_pos.mpr (hx hkj)),hj] at h
    linarith only [h,he,hx hik]

theorem WithinBlock.interior (hx : StrictMono x) (hb : Admissible x b)
    {i : Fin m} (hk : n = 42 ∨ n = 43) (h : WithinBlock x b i n) :
    InteriorLength b i n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨d,z,l,r,e,hd,hl,hl',hr,hr',hh,t,he⟩ := h
    have ho (j : Fin (n+1)) : (e j).val = (e 0).val + j.val := by
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        have hs : x (e j.succ) - x (e j.castSucc) = d := by
          rw [(hh _).1,(hh _).1]
          simp only [grid,Fin.val_succ,show j.castSucc.val = j.val from rfl,Nat.cast_add,Nat.cast_one]
          ring
        rw [← consecutive hx hb hd hs (Or.inl (hh _).2),ih]
        rfl
    have hlast := ho (Fin.last n)
    have hi := ho t
    rw [he] at hi
    simp only [Fin.val_last] at hlast
    refine ⟨e 0,e (Fin.last n),by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · have hstep : x (e 0) - x l = d := by rw [(hh _).1,hl]; simp [grid]
      exact ⟨l,consecutive hx hb hd hstep (Or.inr (hh _).2),by rw [(hh _).2]; exact hl'⟩
    · have hstep : x r - x (e (Fin.last n)) = d := by
        rw [hr,(hh _).1]
        simp only [grid,Fin.val_last,Nat.cast_add,Nat.cast_one]
        ring
      exact ⟨r,consecutive hx hb hd hstep (Or.inl (hh _).2),by rw [(hh _).2]; exact hr'⟩
    · have hbd : ∀ j : Fin m, e 0 ≤ j → j ≤ e (Fin.last n) → b j = d := by
        intro j h₁ h₂
        let k : Fin (n+1) := ⟨j.val-(e 0).val,by omega⟩
        have he' : e k = j := Fin.ext (by rw [ho]; dsimp [k]; omega)
        rw [← he']
        exact (hh _).2
      intro j k hj hjk hk'
      rw [hbd j hj (by omega),hbd k (by omega) hk',max_self,min_self]
      exact mul_lt_of_lt_one_left hd eta_lt_one

variable [Fintype I] {X : Family I} {u v : ℝ}

theorem Pieces.read (h : Pieces X u v) {w : I → ℂ} (hw : mass w = X.m)
    (e : Fin m ≃ I) (he : StrictMono (X.x ∘ e)) (hn : 2 ≤ m) :
    full hn (X.x ∘ e) (w ∘ e) = u+v ∧
    part 42 hn (X.x ∘ e) (w ∘ e) = u ∧ part 43 hn (X.x ∘ e) (w ∘ e) = v := by
  classical
  obtain ⟨hN,ht,k,hk,h₁,h₂⟩ := h
  have hb := Compression.nearest_comp e hN
  rw [full_eq,part_eq,part_eq,hb.spacing_eq hn]
  have hp (q : ℕ) : blockWeight q (X.b ∘ e) (w ∘ e) = labeledWeight X k q := by
    unfold blockWeight labeledWeight
    rw [← e.sum_comp (fun i => if k i = q then X.m i / X.b i else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show mass (w ∘ e) i = X.m (e i) from congrFun hw (e i),Function.comp_apply]
    by_cases hi : X.m (e i) = 0
    · simp [hi]
    obtain ⟨ha,hs⟩ := hk (e i) hi
    have hw' : WithinBlock (X.x ∘ e) (X.b ∘ e) i (k (e i)) := by
      simpa only [Equiv.symm_apply_apply] using
        hs.map e.symm (y := X.x ∘ e) (c := X.b ∘ e) (by simp) (by simp)
    have hu := hw'.interior he hb.toAdmissible ha
    have iff' : InteriorLength (X.b ∘ e) i q ↔ k (e i) = q :=
      ⟨fun h => hu.unique hb.pos h,fun h => h ▸ hu⟩
    simp only [iff']
  rw [hp,hp,h₁,h₂,W,show mass (w ∘ e) = mass w ∘ e from rfl,
    Compression.weight_comp,hw,ht]
  exact ⟨rfl,rfl,rfl⟩

end WeightedHilbert.Insertion

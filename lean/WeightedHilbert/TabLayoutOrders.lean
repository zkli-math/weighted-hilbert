import WeightedHilbert.TabLayoutBase

/-!
# Coverage of the finite list enumeration

The ordering is used only to retrieve a witness. The verification
applies to the retrieved list at its proved length and labels.
-/
namespace WeightedHilbert.Tab.Layout
open Strings

variable {n g : ℕ} {a b : Label}

theorem oddEnd_iff (a : Label) : oddEnd a.val = true ↔ Small a := by
  simp only [oddEnd,Strings.Small,decide_eq_true_eq,Fin.ext_iff]
  rfl

private theorem mark_mem (hm : ValidMark n a b g) : g ∈ marks n a.val b.val := by
  have hc : Candidate n a b ↔ a.val = 0 ∧ b.val = 0 ∧ 33 ≤ n ∧ n ≤ 55 := by
    simp only [Candidate,Fin.val_eq_zero_iff]
  unfold marks
  rcases hm with ⟨h,hl,hu⟩|⟨h,rfl⟩
  · rw [if_pos (hc.mp h),List.mem_range']
    exact ⟨g-1,by omega,by omega⟩
  · rw [if_neg (mt hc.mpr h)]
    simp

theorem order_mem (hn : 1 ≤ n) (hn' : n ≤ 62) (he : n = 1 → ¬(Small a ∧ Small b))
    (hm : ValidMark n a b g) : (⟨n,a.val,b.val,g⟩ : Key) ∈ orders := by
  have h : ¬(n = 1 ∧ oddEnd a.val = true ∧ oddEnd b.val = true) :=
    fun e => he e.1 ⟨(oddEnd_iff a).mp e.2.1,(oddEnd_iff b).mp e.2.2⟩
  unfold orders
  refine List.mem_flatMap.mpr ⟨n,List.mem_range'.mpr ⟨n-1,by omega,by omega⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr b.isLt,?_⟩
  rw [if_neg h]
  exact List.mem_map.mpr ⟨g,mark_mem hm,rfl⟩

theorem checked_list {d : Layout} {J : D4Values} (h : d.listsCheck J = true)
    (hn : 1 ≤ n) (hn' : n ≤ 62) (he : n = 1 → ¬(Small a ∧ Small b))
    (hm : ValidMark n a b g) :
    ∃ xs, d.listCheck J d.search ⟨n,a.val,b.val,g⟩ xs = true := by
  obtain ⟨i,hi,hkey⟩ := List.mem_iff_getElem.mp (order_mem hn hn' he hm)
  have hw : ((⟨n,a.val,b.val,g⟩ : Key),i) ∈ orders.zipIdx := by
    refine List.mem_iff_getElem.mpr ⟨i,by simpa only [List.length_zipIdx] using hi,?_⟩
    rw [List.getElem_zipIdx,hkey,zero_add]
  simp only [listsCheck,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨d.lists[i]!,h.2 _ hw⟩

end WeightedHilbert.Tab.Layout

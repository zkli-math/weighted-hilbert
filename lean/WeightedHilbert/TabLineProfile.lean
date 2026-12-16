import WeightedHilbert.TabLine

/-!
# Verification of an unmodified table profile

The finite slope comparison is the derivative inequality at the left
endpoint. In particular a rising line has decreasing derivative after
multiplication by the factor `1-z`. The proof below uses only differences.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab

private theorem chord_left {a b : ℝ} (hab : a < b) (u v : ℝ) : chord a b u v a = u := by
  rw [chord,sub_self,zero_mul,add_zero,div_eq_iff (sub_pos.mpr hab).ne',mul_comm]

private theorem chord_right {a b : ℝ} (hab : a < b) (u v : ℝ) : chord a b u v b = v := by
  rw [chord,sub_self,zero_mul,zero_add,div_eq_iff (sub_pos.mpr hab).ne',mul_comm]

private theorem chord_formula (a b u v z : ℝ) :
    chord a b u v z = (b*u-a*v)/(b-a) + ((v-u)/(b-a))*z := by
  unfold chord
  ring

private theorem chord_pos {a b u v z : ℝ} (hab : a < b) (hu : 0 < u) (hv : 0 < v)
    (hz : z ∈ Icc a b) : 0 < chord a b u v z := by
  rcases hz.1.eq_or_lt with rfl|hlt
  · rwa [chord_left hab]
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz.2) hu.le)
    (mul_pos (sub_pos.mpr hlt) hv)) (sub_pos.mpr hab)

private theorem chord_slope {a b u v x y : ℝ} (hab : a < b) (hb : b ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hs : (1-a)*(v-u) ≤ (b-a)*u)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (1-y)*chord a b u v y ≤ (1-x)*chord a b u v x := by
  let d := (v-u)/(b-a)
  have form (z : ℝ) : chord a b u v z = u+d*(z-a) := by
    unfold chord d
    have ht := sub_pos.mpr hab
    field_simp
    ring
  rcases le_total d 0 with hd|hd
  · have hm : chord a b u v y ≤ chord a b u v x := by
      rw [form,form]
      exact add_le_add_left (mul_le_mul_of_nonpos_left (sub_le_sub_right hxy a) hd) _
    exact mul_le_mul (sub_le_sub_left hxy 1) hm (chord_pos hab hu hv ⟨hx.trans hxy,hy⟩).le
      (sub_nonneg.mpr (hxy.trans (hy.trans hb)))
  · have h₁ : (1-a)*d ≤ u := by
      rw [show d = (v-u)/(b-a) from rfl,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hab)]
      rwa [mul_comm u]
    have h₂ : 0 ≤ (y-x)*(u-(1-a)*d+(x+y-2*a)*d) :=
      mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (sub_nonneg.mpr h₁)
        (mul_nonneg (by linarith only [hx,hxy]) hd))
    rw [form,form]
    linarith only [h₂]

private structure From (a : ℝ) (u : ℤ) (X : List ℚ) (V : List ℤ) : Prop where
  end_le : a ≤ 1/2
  length : X.length = V.length
  start : line X V a = (u:ℝ)/10^13
  pos : ∀ z, a ≤ z → 0 < line X V z
  flat : ∀ z, 1/2 ≤ z → line X V z = line X V (1/2)
  mono : ∀ x y, a ≤ x → x ≤ y → y ≤ 1 → (1-y)*line X V y ≤ (1-x)*line X V x
  segment : ∀ z ∈ Icc a (1/2), ∃ l ∈ knots X, ∃ r ∈ knots X,
    l ∈ Icc (0 : ℝ) z ∧ r ∈ Icc z (1/2) ∧
    ∃ c d : ℝ, ∀ w ∈ Icc l r, line X V w = c+d*w
  node : ∀ i : ℕ, i < X.length →
    a ≤ (X[i]! : ℝ) ∧ line X V X[i]! = (V[i]! : ℝ)/10^13
  pair : ∀ i : ℕ, i+1 < X.length →
    ∀ z ∈ Icc (X[i]! : ℝ) X[i+1]!,
    line X V z = chord X[i]! X[i+1]! ((V[i]! : ℝ)/10^13) ((V[i+1]! : ℝ)/10^13) z

private theorem from_single (a : ℚ) (u : ℤ) (h : lineSteps [a] [u] = true) :
    From a u [a] [u] := by
  simp only [lineSteps,decide_eq_true_eq] at h
  have he : (a:ℝ) = 1/2 := by rw [h.1];norm_num
  have hpos : 0 < (u:ℝ)/10^13 := by exact div_pos (by exact_mod_cast h.2) (by norm_num)
  have hc (z) : line [a] [u] z = (u:ℝ)/10^13 := by simp [line]
  refine ⟨he.le,rfl,hc _,fun z _ => (hc z).symm ▸ hpos,fun z _ => (hc z).trans (hc _).symm,?_,?_,?_,?_⟩
  · intro x y _ hxy _
    rw [hc,hc]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hxy 1) hpos.le
  · intro z hz
    have hz' : z = a := le_antisymm (hz.2.trans_eq he.symm) hz.1
    subst z
    have ha : (a:ℝ) ∈ knots [a] := ⟨a,by simp,rfl⟩
    refine ⟨_,ha,_,ha,⟨by linarith only [he],le_rfl⟩,⟨le_rfl,he.le⟩,(u:ℝ)/10^13,0,?_⟩
    intro w _
    rw [hc,zero_mul,add_zero]
  · intro i hi
    simp only [List.length_singleton] at hi
    have ei : i = 0 := by omega
    rw [ei,List.getElem!_cons_zero,List.getElem!_cons_zero]
    exact ⟨le_rfl,hc _⟩
  · intro i hi
    simp at hi

private theorem from_cons {a b : ℚ} {u v : ℤ} {xs : List ℚ} {vs : List ℤ}
    (ha : 0 ≤ (a:ℝ)) (hab : (a:ℝ) < b) (hu : 0 < (u:ℝ)/10^13)
    (hs : (1-(a:ℝ))*((v:ℝ)/10^13-u/10^13) ≤ ((b:ℝ)-a)*(u/10^13))
    (t : From b v (b::xs) (v::vs)) :
    From a u (a::b::xs) (u::v::vs) := by
  have hv := t.pos b le_rfl
  rw [t.start] at hv
  have seg (z : ℝ) (hz : z ≤ b) : line (a::b::xs) (u::v::vs) z =
      chord a b ((u:ℝ)/10^13) ((v:ℝ)/10^13) z := by rw [line,if_pos hz]
  have tail (z : ℝ) (hz : (b:ℝ) ≤ z) : line (a::b::xs) (u::v::vs) z =
      line (b::xs) (v::vs) z := by
    rcases hz.eq_or_lt with rfl|hlt
    · rw [seg _ le_rfl,chord_right hab,t.start]
    · rw [line,if_neg hlt.not_ge]
  have hb := t.end_le
  have hb' : (b:ℝ) ≤ 1 := by linarith only [hb]
  refine ⟨hab.le.trans hb,congrArg Nat.succ t.length,(seg _ hab.le).trans (chord_left hab _ _),
    ?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rcases le_total z (b:ℝ) with h|h
    · rw [seg _ h]
      exact chord_pos hab hu hv ⟨hz,h⟩
    · rw [tail _ h]
      exact t.pos _ h
  · intro z hz
    rw [tail _ (hb.trans hz),tail _ hb,t.flat z hz]
  · intro x y hx hxy hy
    rcases le_total y (b:ℝ) with he|he
    · rw [seg _ he,seg _ (hxy.trans he)]
      exact chord_slope hab hb' hu hv hs hx hxy he
    rw [tail _ he]
    rcases le_total (b:ℝ) x with hf|hf
    · rw [tail _ hf]
      exact t.mono x y hf hxy hy
    refine (t.mono b y le_rfl he hy).trans ?_
    have step := chord_slope hab hb' hu hv hs hx hf le_rfl
    rw [chord_right hab] at step
    rw [seg _ hf,t.start]
    exact step
  · intro z hz
    rcases le_total z (b:ℝ) with he|he
    · refine ⟨a,⟨a,by simp,rfl⟩,b,⟨b,by simp,rfl⟩,⟨ha,hz.1⟩,⟨he,hb⟩,
        (b*((u:ℝ)/10^13)-a*((v:ℝ)/10^13))/(b-a),((v:ℝ)/10^13-u/10^13)/(b-a),?_⟩
      intro z hz
      exact (seg z hz.2).trans (chord_formula _ _ _ _ z)
    obtain ⟨l,hl,r,hr,hl',hr',c,d,f⟩ := t.segment z ⟨he,hz.2⟩
    have sub : knots (b::xs) ⊆ knots (a::b::xs) := by
      rintro _ ⟨q,hq,rfl⟩
      exact ⟨q,List.mem_cons_of_mem a hq,rfl⟩
    have lower : (b:ℝ) ≤ l := by
      obtain ⟨q,hq,eq⟩ := hl
      obtain ⟨i,hi,hq'⟩ := List.mem_iff_getElem.mp hq
      rw [eq,← hq',← getElem!_pos _ i hi]
      exact (t.node i hi).1
    refine ⟨l,sub hl,r,sub hr,hl',hr',c,d,?_⟩
    intro w hw
    exact (tail w (lower.trans hw.1)).trans (f w hw)
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem!_cons_zero]
      exact ⟨le_rfl,(seg _ hab.le).trans (chord_left hab _ _)⟩
    | succ i =>
      have ht := t.node i (Nat.lt_of_succ_lt_succ hi)
      simp only [List.getElem!_cons_succ]
      exact ⟨hab.le.trans ht.1,(tail _ ht.1).trans ht.2⟩
  · intro i hi
    cases i with
    | zero =>
      intro z hz
      simp only [List.getElem!_cons_zero,List.getElem!_cons_succ] at hz ⊢
      exact seg z hz.2
    | succ i =>
      have hi' := Nat.lt_of_succ_lt_succ hi
      have ht := t.node i (Nat.lt_trans (Nat.lt_succ_self _) hi')
      intro z hz
      simp only [List.getElem!_cons_succ] at hz ⊢
      exact (tail z (ht.1.trans hz.1)).trans (t.pair i hi' z hz)

private theorem from_steps {a : ℚ} {u : ℤ} {xs : List ℚ} {vs : List ℤ}
    (ha : 0 ≤ (a:ℝ)) (h : lineSteps (a::xs) (u::vs) = true) :
    From a u (a::xs) (u::vs) := by
  induction xs generalizing a u vs with
  | nil =>
    cases vs with
    | nil => exact from_single _ _ h
    | cons => simp [lineSteps] at h
  | cons b xs ih =>
    cases vs with
    | nil => simp [lineSteps] at h
    | cons v vs =>
      simp only [lineSteps,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hab,hu,hs⟩,ht⟩ := h
      have hab' : (a:ℝ) < b := by exact_mod_cast hab
      have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
      have hs' : (1-(a:ℝ))*((v:ℝ)-u) ≤ ((b:ℝ)-a)*u := by exact_mod_cast hs
      apply from_cons ha hab' (by positivity) _ (ih (ha.trans hab'.le) ht)
      rw [← sub_div,← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right hs' (by positivity)

variable {X : List ℚ} {V : List ℤ}

private theorem from_check (h : lineCheck X V = true) : From 0 60600957202895 X V := by
  simp only [lineCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hv⟩,hs⟩ := h
  cases X with
  | nil => simp at hx
  | cons a xs =>
    cases V with
    | nil => simp at hv
    | cons u vs =>
      simp only [List.head?_cons,Option.some.injEq] at hx hv
      subst a u
      simpa only [Rat.cast_zero] using from_steps (by simp) hs

theorem profile_of_lineCheck (h : lineCheck X V = true) : Profile (knots X) (line X V) := by
  have t := from_check h
  exact ⟨by simpa [D₀] using t.start,fun z hz => t.pos z hz.1,t.mono,t.segment⟩

theorem line_length (h : lineCheck X V = true) : X.length = V.length := (from_check h).length

theorem line_node (h : lineCheck X V = true) {i : ℕ} (hi : i < X.length) :
    line X V X[i]! = (V[i]! : ℝ)/10^13 := ((from_check h).node i hi).2

theorem line_pair (h : lineCheck X V = true) {i : ℕ} (hi : i+1 < X.length)
    {z : ℝ} (hz : z ∈ Icc (X[i]! : ℝ) X[i+1]!) :
    line X V z = chord X[i]! X[i+1]! ((V[i]! : ℝ)/10^13) ((V[i+1]! : ℝ)/10^13) z :=
  (from_check h).pair i hi z hz

theorem line_flat (h : lineCheck X V = true) {z : ℝ} (hz : 1/2 ≤ z) :
    line X V z = line X V (1/2) := (from_check h).flat _ hz

end WeightedHilbert.Tab

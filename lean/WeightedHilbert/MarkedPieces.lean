import WeightedHilbert.FixedAverage
import WeightedHilbert.Rounds

/-!
# Keeping the prescribed share under insertion

We put a short pair of zero coefficients on each side of our test
progression. A point of positive mass then has a local witness to
the length of its own block. Such a witness survives inserting other
patterns in the exterior, and also survives relabelling.
-/
noncomputable section
open Set
namespace WeightedHilbert.Insertion
open Strings

variable {I J T : Type} {n : ℕ} {x b : I → ℝ}

/-- A complete progression including the two neighboring points of smaller spacing. -/
def WithinBlock (x b : I → ℝ) (i : I) (n : ℕ) : Prop :=
  ∃ (d z : ℝ) (l r : I) (e : Fin n → I), 0 < d ∧
    x l = z ∧ b l < σ * d ∧ x r = z + d * ((n:ℝ)+1) ∧ b r < σ * d ∧
    (∀ j, x (e j) = z + d * grid n j ∧ b (e j) = d) ∧ ∃ j, e j = i

theorem WithinBlock.map {i : I} (h : WithinBlock x b i n) (f : I → J)
    {y c : J → ℝ} (hx : ∀ k, y (f k) = x k) (hb : ∀ k, c (f k) = b k) :
    WithinBlock y c (f i) n := by
  obtain ⟨d,z,l,r,e,hd,hl,hl',hr,hr',hh,j,hj⟩ := h
  refine ⟨d,z,f l,f r,f ∘ e,hd,(hx _).trans hl,by rw [hb]; exact hl',
    (hx _).trans hr,by rw [hb]; exact hr',fun k => ?_,j,congrArg f hj⟩
  simp only [Function.comp_apply,hx,hb]
  exact hh k

variable {X : Family I}

theorem WithinBlock.relocate {i : I} (h : WithinBlock X.x X.b i n) (p : Cell) :
    WithinBlock (p.relocate X).x (p.relocate X).b i n := by
  obtain ⟨d,z,l,r,e,hd,hl,hl',hr,hr',hh,hi⟩ := h
  refine ⟨p.scale*d,p.push z,l,r,e,mul_pos p.scale_pos hd,?_,?_,?_,?_,?_,hi⟩
  · exact congrArg p.push hl
  · change p.scale*X.b l < _
    linarith only [mul_lt_mul_of_pos_left hl' p.scale_pos]
  · change p.push (X.x r) = _
    rw [hr]
    unfold Cell.push
    ring
  · change p.scale*X.b r < _
    linarith only [mul_lt_mul_of_pos_left hr' p.scale_pos]
  · intro j
    change p.push (X.x (e j)) = _ ∧ p.scale * X.b (e j) = _
    rw [(hh j).1,(hh j).2]
    unfold Cell.push
    exact ⟨by ring,rfl⟩

variable [Fintype I] [Fintype J] [Fintype T] {u v : ℝ}

/-- Weight on the indicated kind of progression. -/
def labeledWeight (X : Family I) (k : I → ℕ) (n : ℕ) : ℝ :=
  ∑ i, if k i = n then X.m i / X.b i else 0

def Pieces (X : Family I) (u v : ℝ) : Prop :=
  Nearest X.x X.b ∧ weight X.b X.m = u+v ∧
    ∃ k : I → ℕ, (∀ i, X.m i ≠ 0 → (k i = 42 ∨ k i = 43) ∧ WithinBlock X.x X.b i (k i)) ∧
        labeledWeight X k 42 = u ∧ labeledWeight X k 43 = v

lemma labeled_relocate (p : Cell) (k : I → ℕ) (n : ℕ) :
    labeledWeight (p.relocate X) k n = p.scale*p.level*labeledWeight X k n := by
  unfold labeledWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : k i = n
  · simp only [if_pos hi]
    change p.scale^2*p.level*X.m i/(p.scale*X.b i) = _
    have hp := p.scale_pos.ne'
    have hb := (X.adm.pos i).ne'
    field_simp
  · simp only [if_neg hi,mul_zero]

theorem Pieces.relocate (h : Pieces X u v) (p : Cell) :
    Pieces (p.relocate X) (p.scale*p.level*u) (p.scale*p.level*v) := by
  obtain ⟨hn,hw,k,hk,h₁,h₂⟩ := h
  refine ⟨⟨(p.relocate X).adm,?_⟩,by rw [Cell.weight_relocated,hw,mul_add],
    k,?_,by rw [labeled_relocate,h₁],by rw [labeled_relocate,h₂]⟩
  · intro i
    obtain ⟨j,hij,he⟩ := hn.attains i
    refine ⟨j,hij,?_⟩
    change |p.push (X.x i) - p.push (X.x j)| = p.scale * X.b i
    rw [show p.push (X.x i) - p.push (X.x j) = p.scale*(X.x i-X.x j)
      by unfold Cell.push; ring,abs_mul,abs_of_pos p.scale_pos,he]
  · intro i hi
    have hi' : X.m i ≠ 0 := by
      intro hz
      apply hi
      change p.scale^2*p.level*X.m i = 0
      rw [hz,mul_zero]
    exact ⟨(hk i hi').1,(hk i hi').2.relocate p⟩

theorem Pieces.join (h : Pieces X u v) {B : T → Family J} {r s : T → ℝ}
    (hB : ∀ i, Pieces (B i) (r i) (s i))
    (ho : ∀ i, Disjoint (occupied X.x X.b) (occupied (B i).x (B i).b))
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (occupied (B i).x (B i).b)
      (occupied (B j).x (B j).b)) :
    Pieces (X.join B ho hd) (u + ∑ i, r i) (v + ∑ i, s i) := by
  obtain ⟨hn,hw,k,hk,h₁,h₂⟩ := h
  choose g hg hg₁ hg₂ using fun i => (hB i).2.2
  let K : I ⊕ (T × J) → ℕ := Sum.elim k (fun z => g z.1 z.2)
  have hk' (n : ℕ) : labeledWeight (X.join B ho hd) K n =
      labeledWeight X k n + ∑ i, labeledWeight (B i) (g i) n := by
    unfold labeledWeight
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    rfl
  refine ⟨⟨(X.join B ho hd).adm,?_⟩,?_,K,?_,?_,?_⟩
  · rintro (i|⟨i,j⟩)
    · obtain ⟨a,ha,he⟩ := hn.attains i
      exact ⟨Sum.inl a,fun e => ha (Sum.inl.inj e),he⟩
    · obtain ⟨a,ha,he⟩ := (hB i).1.attains j
      exact ⟨Sum.inr (i,a),fun e => ha (congrArg Prod.snd (Sum.inr.inj e)),he⟩
  · rw [Family.weight_join,hw]
    simp_rw [fun i => (hB i).2.1,Finset.sum_add_distrib]
    ring
  · rintro (i|⟨i,j⟩) hi
    · exact ⟨(hk i hi).1,(hk i hi).2.map Sum.inl (fun _ => rfl) (fun _ => rfl)⟩
    · exact ⟨(hg i j hi).1,(hg i j hi).2.map (fun a => Sum.inr (i,a))
        (fun _ => rfl) (fun _ => rfl)⟩
  · simp only [hk',h₁,hg₁]
  · simp only [hk',h₂,hg₂]

end WeightedHilbert.Insertion

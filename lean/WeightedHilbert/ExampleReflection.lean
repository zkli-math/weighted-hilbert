import WeightedHilbert.ExampleCharges

/-!
# Reflection of the finite example

Reflect the points about d/2 and conjugate the coefficients. The two
points in a pair exchange places. Their contribution, including the
rounding, is unchanged. This saves almost half the reductions.
-/
noncomputable section
namespace WeightedHilbert.Example

def facing (d : Nat) (p q : Site) : Bool :=
  decide (p.x + q.x = d ∧ p.a = q.a ∧ p.b + q.b = 2*shift)

def matchSites (d : Nat) : List Site → List Site → Bool
  | [], [] => true
  | p::P, q::Q => facing d p q && matchSites d P Q
  | _, _ => false

def mirrors (d : Nat) (L R : List Site) : Bool :=
  matchSites d L R.reverse

variable {d : Nat} {p p' q q' : Site} {L R A B : List Site}

private theorem reflected (hp : facing d p p' = true) (hq : facing d q q' = true) :
    entry p q = entry q' p' := by
  simp only [facing,decide_eq_true_eq] at hp hq
  obtain ⟨x,e,b⟩ := hp
  obtain ⟨y,f,c⟩ := hq
  have h : q.x - p.x = p'.x - q'.x := by omega
  have expand (j u v : Nat) (hb : u+v = 2*shift) :
      j*u+j*v = j*shift+j*shift := by
    rw [← Nat.mul_add, hb, Nat.two_mul, Nat.mul_add]
  have t := expand p.a q.b q'.b c
  have u := expand q.a p.b p'.b b
  have r := expand shift q.b q'.b c
  have s := expand shift p.b p'.b b
  change (((q.x-p.x) * offset + (p.a*q.b + (p.b+q.a)*shift) -
       (p.b*q.a+(p.a+q.b)*shift))*2)/(q.x-p.x) =
    (( (p'.x-q'.x) * offset + (q'.a*p'.b+(q'.b+p'.a)*shift) -
       (q'.b*p'.a+(q'.a+p'.b)*shift))*2)/(p'.x-q'.x)
  rw [h,← e,← f,Nat.mul_comm q'.b p.a,Nat.mul_comm p.b q.a,
    Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_comm shift q.b, Nat.mul_comm shift q'.b] at r
  rw [Nat.mul_comm shift p.b, Nat.mul_comm shift p'.b] at s
  congr 2
  omega

private theorem cross_left (P Q R : List Site) :
    cross (P ++ Q) R = cross P R + cross Q R := by
  induction P with
  | nil => exact (Nat.zero_add _).symm
  | cons h t ih => rw [List.cons_append, cross_cons, ih, cross_cons, Nat.add_assoc]

private theorem row_reflect (hp : facing d p p' = true) (h : matchSites d L R = true) :
    row p L = cross R.reverse [p'] := by
  induction L generalizing R with
  | nil => cases R <;> simp_all [matchSites, row, cross]
  | cons q L ih =>
    cases R with
    | nil => contradiction
    | cons q' R =>
      rw [matchSites,Bool.and_eq_true] at h
      rw [List.reverse_cons, cross_left, row_cons, reflected hp h.1, ih h.2, Nat.add_comm]
      rfl

theorem cross_reflect (hl : mirrors d L A = true) (hr : mirrors d R B = true) :
    cross L R = cross B A := by
  unfold mirrors at *
  suffices ∀ P : List Site, matchSites d L P = true → cross L R = cross B P.reverse by
    simpa only [List.reverse_reverse] using this A.reverse hl
  clear hl
  induction L with
  | nil =>
    intro P h
    cases P with
    | nil =>
      change 0 = cross B []
      have e := cross_append B [] []
      rw [List.nil_append] at e
      omega
    | cons => contradiction
  | cons p L ih =>
    intro P h
    cases P with
    | nil => contradiction
    | cons p' P =>
      rw [matchSites,Bool.and_eq_true] at h
      rw [List.reverse_cons, cross_append, cross_cons, ih P h.2,
        row_reflect h.1 hr, List.reverse_reverse, Nat.add_comm]

theorem score_reflect (hl : mirrors d L A = true) : score L = score A := by
  suffices ∀ P : List Site, matchSites d L P = true → score L = score P.reverse by
    simpa only [List.reverse_reverse] using this A.reverse hl
  clear hl
  induction L with
  | nil =>
    intro P h
    cases P with
    | nil => rfl
    | cons => contradiction
  | cons p L ih =>
    intro P h
    cases P with
    | nil => contradiction
    | cons p' P =>
      rw [matchSites,Bool.and_eq_true] at h
      rw [List.reverse_cons, score_append, score_cons, ih P h.2, row_reflect h.1 h.2,
        Nat.add_comm]
      have e : score [p'] = 0 := rfl
      rw [e,Nat.add_zero]

end WeightedHilbert.Example

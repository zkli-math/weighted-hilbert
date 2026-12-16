import WeightedHilbert.ProfileScalar

/-!
# Comparing weights on the two neighboring sites

The argument is homogeneous in the actual weights. The ideal masses M
are fixed and strictly positive. No division by the observed weights is
needed.
-/
noncomputable section
open Real
namespace WeightedHilbert.Profile
open Stopping Regular

variable {n : ℕ} {m : Fin n → ℝ} {i j : Fin n}
    {p q t δ U V g a b d e J : ℝ}

private lemma product_eq {M p t u d a g : ℝ} (hM : 0 < M) (hp : 0 < p) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hg : 0 < g) (he : g*d = p*a/t^2) :
    √(M*p/t^2*u) * √(a/M) = √g * (√d * √u) := by
  have hl : 0 ≤ M*p/t^2*u := by positivity
  have hj : 0 ≤ a/M := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (√g),mul_pow (√d),sq_sqrt hl,sq_sqrt hj,sq_sqrt hg.le,
    sq_sqrt hd,sq_sqrt hu,← mul_assoc g,he]
  calc
    _ = M/M * (p*a/t^2*u) := by ring
    _ = _ := by rw [div_self hM.ne',one_mul]

lemma prob_products (hm : MassRange m) (hr : ∀ i, m i.rev = m i) (hij : i.val+1 = j.val)
    (h : Tilt p q t δ) (hU : U = exp (-F (K m i (t/p))))
    (hV : V = exp (-(F (K m j.rev ((1-t)/q))+K m i (t/p)))) :
    let A := rest m i (t/p)
    let B := rest m i (1-(1-t)/q)
    let d₀ := m i/(t/p)^2
    let e₀ := m j/((1-t)/q)^2
    (m j*q/(1-t)^2*U) * (A+d₀) * q = d₀ * e₀ ∧
    (m i*p/t^2*V) * (p*B) = (m j*q/(1-t)^2*U) * (q*A) := by
  have hu := probabilities hm hr hij h
  dsimp only at hu ⊢
  rw [hU,hV,hu.1,hu.2]
  have hA := lt_of_lt_of_le zero_lt_one (rest_low hm i (t/p))
  have hB := lt_of_lt_of_le zero_lt_one (rest_low hm i (1-(1-t)/q))
  have hp := h.pp
  have hq := h.pq
  have ht := h.pt
  have hc := h.pc
  have hi := hm.pos i
  have hj := hm.pos j
  constructor
  · field_simp
  · field_simp
    exact div_self (lt_of_lt_of_le zero_lt_one (rest_low hm _ _)).ne'

theorem compare (hn : n ≤ 55) (hm : MassRange m) (hr : ∀ i, m i.rev = m i)
    (hij : i.val+1 = j.val) (h : Tilt p q t δ)
    (hU : U = exp (-F (K m i (t/p))))
    (hV : V = exp (-(F (K m j.rev ((1-t)/q))+K m i (t/p))))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 < g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hd' : g*d = p*a/t^2) (he' : g*e = q*b/(1-t)^2)
    (hc : (√d * √V - √e * √U)^2 ≤ 2*J) :
    (√(a/m i)-√(b/m j))^2 ≤ 800*(g*J)+60000*δ*a := by
  let P := √(m i*p/t^2*V)
  let Q := √(m j*q/(1-t)^2*U)
  have hu : 0 ≤ U := hU.symm ▸ (exp_pos _).le
  have hv : 0 ≤ V := hV.symm ▸ (exp_pos _).le
  have hi := hm.pos i
  have hj := hm.pos j
  have hp := h.pp
  have hq := h.pq
  have hP : P^2 = m i*p/t^2*V := sq_sqrt (by positivity)
  have hQ : Q^2 = m j*q/(1-t)^2*U := sq_sqrt (by positivity)
  have hs := size_bound hn hm i j h
  obtain ⟨hh,h₁⟩ := prob_products hm hr hij h hU hV
  rw [← hQ] at hh
  rw [← hQ,← hP] at h₁
  refine scalar_bound (factor_lower h hs hh)
    (factor_close h hs (sqrt_nonneg _) (sqrt_nonneg _) h₁) ?_ h.nonneg ?_
  · rw [sq_sqrt (div_nonneg ha hi.le)]
    exact div_le_self ha (by linarith only [(hm i).1])
  · dsimp only [P,Q]
    rw [product_eq hi hp hv ha hd hg hd',product_eq hj hq hu hb he hg he',
      ← mul_sub,mul_pow,sq_sqrt hg.le]
    linarith only [mul_le_mul_of_nonneg_left hc hg.le]

end WeightedHilbert.Profile

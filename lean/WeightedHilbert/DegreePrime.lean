import WeightedHilbert.DegreeSeed
import WeightedHilbert.DegreeOrbit
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic

/-!
# A prime admitting a binomial basis for the degree calculation

We work over the field of order p. Its multiplicative group contains
a primitive 1890th root of unity ω. Every root y of Y^1890 - c then
satisfies y^p = ωy.
-/
namespace WeightedHilbert.Degree.Seed

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem prime : Nat.Prime p := by
  unfold p
  norm_num

instance : Fact (Nat.Prime p) := ⟨prime⟩

theorem imaginary_sq : (imaginary:ZMod p)^2 = -1 := by decide +kernel

theorem c_ne_zero : (c : ZMod p) ≠ 0 := by decide +kernel

private theorem omega_ne_zero : (omega : ZMod p) ≠ 0 := by decide +kernel

private theorem not_one (i : ℕ) (hi : 0 < i) (hi' : i < 1890) :
    (omega : ZMod p)^i ≠ 1 := by
  have h : ∀ j : Fin 1890, 0 < j.val → omega^j.val%p ≠ 1 := by decide +kernel
  intro he
  have he' := congrArg ZMod.val he
  rw [← Nat.cast_pow,ZMod.val_natCast] at he'
  exact h ⟨i,hi'⟩ hi he'

theorem distinct : Function.Injective fun i : Fin 1890 => (omega : ZMod p)^i.val := by
  have h (a b : Fin 1890) (hab : a < b) : (omega:ZMod p)^a.val ≠ (omega:ZMod p)^b.val := by
    intro he
    apply not_one (b.val-a.val) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero a.val omega_ne_zero)
    rw [← pow_add,Nat.add_sub_of_le hab.le, mul_one,he]
  intro a b he
  rcases lt_trichotomy a b with hlt|heq|hgt
  · exact (h a b hlt he).elim
  · exact heq
  · exact (h b a hgt he.symm).elim

theorem power : (c:ZMod p)^103874 = omega := by
  have h : c^103874%p = omega := by decide +kernel
  rw [← Nat.cast_pow, CharP.cast_eq_mod (ZMod p) p,h]

theorem action {F : Type} [Field F] [Algebra (ZMod p) F] {y : F} (hy : y^1890 = (c:F)) :
    FiniteField.frobeniusAlgHom (ZMod p) F y = algebraMap (ZMod p) F omega * y := by
  rw [FiniteField.coe_frobeniusAlgHom, ZMod.card,← power,map_pow,map_natCast,← hy,← pow_mul,
    ← pow_succ,show 1890*103874+1=p from rfl]

end WeightedHilbert.Degree.Seed

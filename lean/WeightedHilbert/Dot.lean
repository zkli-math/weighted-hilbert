import Arithmetic.DotData
import WeightedHilbert.Basic

/-!
# Exactness of the scalar product

No global bound on the arrays is assumed. Whenever the faster branch is
taken, its three accumulators stay below 2⁶⁴.
-/

namespace WeightedHilbert.Tab
namespace Dot

private theorem split_at {x : ℕ} (hx : x < 4503599627370496) :
    (low x).toNat + 67108864 * (high x).toNat = x ∧
    (low x).toNat < 67108864 ∧ (high x).toNat < 67108864 := by
  have h₀ : x < 2^64 := by omega
  have h₁ : (low x).toNat = x % 67108864 := by
    rw [low, UInt64.toNat_and,Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h₀]
    exact Nat.and_two_pow_sub_one_eq_mod x 26
  have h₂ : (high x).toNat = x / 67108864 := by
    rw [high, UInt64.toNat_shiftRight,Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h₀]
    exact Nat.shiftRight_eq_div_pow x 26
  rw [h₁,h₂]
  exact ⟨Nat.mod_add_div _ _, Nat.mod_lt _ (by decide), (Nat.div_lt_iff_lt_mul (by decide)).mpr hx⟩

private def Safe (k : ℕ) (a : UInt64) : Prop :=
  a.toNat ≤ (2048-k)*9007199254740992

private theorem Safe.pred {k : ℕ} {a : UInt64} (ha : Safe (k+1) a) : Safe k a := by
  unfold Safe at *
  omega

private theorem accum {k : ℕ} {a b : UInt64} (ha : Safe (k+1) a) (hk : k < 2048)
    (hb : b.toNat < 9007199254740992) :
    Safe k (a+b) ∧ (a+b).toNat = a.toNat+b.toNat := by
  unfold Safe at *
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,rfl⟩

private theorem product {a b : UInt64} (ha : a.toNat < 67108864)
    (hb : b.toNat < 67108864) :
    (a*b).toNat < 4503599627370496 ∧ (a*b).toNat = a.toNat*b.toNat := by
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h, rfl⟩

private theorem advance {k r s : ℕ} {a b c : UInt64}
    (ha : Safe (k+1) a) (hb : Safe (k+1) b) (hc : Safe (k+1) c)
    (hk : k < 2048) (hr : r < 4503599627370496) (hs : s < 4503599627370496) :
    let a' := a + low r * low s
    let b' := b + (low r * high s + high r * low s)
    let c' := c + high r * high s
    Safe k a' ∧ Safe k b' ∧ Safe k c' ∧ unpack a' b' c' = unpack a b c + r*s := by
  dsimp only
  obtain ⟨er,hr₁,hr₂⟩ := split_at hr
  obtain ⟨es,hs₁,hs₂⟩ := split_at hs
  obtain ⟨lp,leq⟩ := product hr₁ hs₁
  obtain ⟨hp,heq⟩ := product hr₂ hs₂
  obtain ⟨mp,meq⟩ := product hr₁ hs₂
  obtain ⟨np,neq⟩ := product hr₂ hs₁
  have hm : (low r * high s + high r * low s).toNat =
      (low r * high s).toNat + (high r * low s).toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h₁,e₁⟩ := accum ha hk (show (low r * low s).toNat < 9007199254740992 by omega)
  obtain ⟨h₂,e₂⟩ := accum hb hk (show (low r * high s + high r * low s).toNat <
    9007199254740992 by omega)
  obtain ⟨h₃,e₃⟩ := accum hc hk (show (high r * high s).toNat < 9007199254740992 by omega)
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [unpack,unpack,e₁,e₂,e₃,hm,leq,heq,meq,neq]
  conv_rhs =>
    rhs
    rw [← er, ← es]
  ring

private theorem loop_spec (x y : Array ℕ) (k n : ℕ) (a b c : UInt64)
    (hk : k ≤ min x.size y.size)
    (ha : Safe k a) (hb : Safe k b) (hc : Safe k c) :
    loop x y k n a b c =
      n + unpack a b c + ((x.toList.zipWith (· * ·) y.toList).take k).sum := by
  induction k generalizing n a b c with
  | zero => simp [loop]
  | succ k ih =>
    have hx : k < x.size := by omega
    have hy : k < y.size := by omega
    have hl : k < (x.toList.zipWith (· * ·) y.toList).length := by simpa using hk
    rw [loop,List.sum_take_succ _ _ hl,List.getElem_zipWith,
      Array.getElem_toList, Array.getElem_toList]
    dsimp only
    rw [getElem!_pos x k hx,getElem!_pos y k hy]
    split
    next h =>
      obtain ⟨h₁,h₂,h₃,he⟩ := advance ha hb hc h.1 h.2.1 h.2.2
      rw [ih _ _ _ _ (by omega) h₁ h₂ h₃, he]
      omega
    next =>
      rw [ih _ _ _ _ (by omega) ha.pred hb.pred hc.pred]
      omega

theorem spec (x y : Array ℕ) :
    dot x y = (x.toList.zipWith (· * ·) y.toList).sum := by
  have hs : Safe (min x.size y.size) 0 := by simp [Safe]
  rw [dot, loop_spec _ _ _ _ _ _ _ le_rfl hs hs hs]
  have h : min x.size y.size = (x.toList.zipWith (· * ·) y.toList).length := by simp
  rw [h,List.take_length]
  simp [unpack]

end Dot

theorem dot_eq (x y : Array ℕ) (_hlen : x.size = y.size) :
    dot x y = (x.toList.zipWith (· * ·) y.toList).sum := Dot.spec _ _

end WeightedHilbert.Tab

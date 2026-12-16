import ModularBoxes.Definitions
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

open scoped ComplexConjugate

theorem char_conj {p : ℕ} [NeZero p] (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj, Circle.coe_inv]

theorem char_inner {p : ℕ} [NeZero p] (c d : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (j*c) * conj (ZMod.stdAddChar (j*d)) =
      if c = d then (p : ℂ) else 0 := by
  simp only [char_conj, ← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  rw [AddChar.sum_mulShift (c-d) (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card,sub_eq_zero]

theorem complex_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.sq_norm,Complex.mul_conj]

theorem parseval {p : ℕ} [NeZero p] (a : ZMod p → ℂ) :
    ∑ j : ZMod p, ‖∑ c : ZMod p, a c * ZMod.stdAddChar (j*c)‖ ^ 2 =
      (p : ℝ) * ∑ c, ‖a c‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [complex_sq,map_sum,map_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  calc
    _ = ∑ d, (a d * conj (a c)) *
        ∑ j, ZMod.stdAddChar (j*d) * conj (ZMod.stdAddChar (j*c)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [char_inner]
      simp [mul_ite]
      ring

def invSum (p : ℕ) (z : Point) : ZMod p :=
  (z.1 : ZMod p)⁻¹ + (z.2 : ZMod p)⁻¹

def fibre {p : ℕ} (S : Finset ℤ) (c : ZMod p) : Points :=
  (S ×ˢ S).filter (fun z => invSum p z = c)

def weight (w : ℤ → ℂ) (z : Point) : ℂ := w z.1 * w z.2

def convolution {p : ℕ} (S : Finset ℤ) (w : ℤ → ℂ) (c : ZMod p) : ℂ :=
  ∑ z ∈ fibre S c, weight w z

def reciprocalSum {p : ℕ} [NeZero p] (S : Finset ℤ) (w : ℤ → ℂ) (j : ZMod p) : ℂ :=
  ∑ x ∈ S, w x * ZMod.stdAddChar (j * (x : ZMod p)⁻¹)

theorem reciprocal_square {p : ℕ} [NeZero p] (S : Finset ℤ) (w : ℤ → ℂ) (j : ZMod p) :
    reciprocalSum S w j ^ 2 =
    ∑ c : ZMod p, convolution S w c * ZMod.stdAddChar (j*c) := by
  calc
    _ = ∑ z ∈ S ×ˢ S, weight w z * ZMod.stdAddChar (j * invSum p z) := by
      rw [Finset.sum_product,reciprocalSum,sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [weight,invSum,mul_add,AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise (S ×ˢ S) (invSum p)
        (fun z => weight w z * ZMod.stdAddChar (j * invSum p z))]
      apply Finset.sum_congr rfl
      intro c _
      rw [convolution,fibre,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]

theorem fourth_identity {p : ℕ} [NeZero p] (S : Finset ℤ) (w : ℤ → ℂ) :
    (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum S w j‖^4) =
      ∑ c : ZMod p, ‖convolution S w c‖ ^ 2 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he (j : ZMod p) : ‖reciprocalSum S w j‖^4 =
      ‖∑ c : ZMod p, convolution S w c * ZMod.stdAddChar (j*c)‖ ^ 2 := by
    rw [← reciprocal_square,norm_pow,← pow_mul]
  simp_rw [he]
  rw [parseval, ← mul_assoc,one_div,inv_mul_cancel₀ hp,one_mul]

end ModularBoxes

import ModularBoxes.GraphLift
import ModularBoxes.CurveLift

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- A convenient way to insert T explicit solutions parametrised by 1,...,T. -/
theorem count_explicit {H T : ℕ} {A B : ℤ} {R : Point → Prop}
    (u : ℕ → Point) (hi : Function.Injective u)
    (h : ∀ t, 1 ≤ t → t ≤ T → InBox A B H (u t) ∧ R (u t)) :
    T ≤ count A B H R := by
  let s := Finset.Ioc 0 T
  have hc : (s.image u).card = T := by rw [Finset.card_image_of_injective _ hi,Nat.card_Ioc]; omega
  rw [← hc]
  apply count_subset
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  exact h _ (Finset.mem_Ioc.mp ht).1 (Finset.mem_Ioc.mp ht).2

variable {m r H d T : ℕ}

theorem monomial_data (hm : 2 ≤ m) (d : ℕ) :
    (X^d : (ZMod m)[X]).natDegree = d ∧ IsUnit (X^d : (ZMod m)[X]).leadingCoeff := by
  letI : Fact (1 < m) := ⟨hm⟩
  simp

theorem power_composite (hr : 2 ≤ r) (hd : 2 ≤ d) :
    2 ≤ r^d ∧ ¬ (r^d).Prime := by
  have ht : r < r^d := by
    simpa using Nat.pow_lt_pow_right hr (show 1 < d from hd)
  refine ⟨by omega,?_⟩
  intro hp
  exact (Nat.prime_def_lt'.mp hp).2 r hr ht (dvd_pow (dvd_refl r) (by omega))

/-- The unconditional multiple-of-r obstruction, with 0 in the y interval. -/
theorem monomial_lower (d : ℕ) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    H / r ≤ count 0 (-1) H (polyGraph (X^d : (ZMod (r^d))[X])) := by
  apply count_explicit (fun t => (((r*t : ℕ) : ℤ),0))
  · intro x y he
    have ht : r*x = r*y := Int.ofNat_injective (congrArg Prod.fst he)
    exact Nat.eq_of_mul_eq_mul_left (by omega) ht
  intro t h ht
  have h₁ : r*t ≤ H := (Nat.mul_le_mul_left r ht).trans (Nat.mul_div_le H r)
  have h₂ : 0 < r*t := by positivity
  constructor
  · simp only [InBox]
    omega
  · simp only [polyGraph,Int.cast_zero,Int.cast_natCast,eval_pow,eval_X]
    apply Eq.symm
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,mul_pow]
    exact dvd_mul_right _ _

/-- Exact integer graph points give the other obstruction, for any modulus. -/
theorem integral_lower (m : ℕ) (hd : 1 ≤ d) (h : T^d ≤ H) :
    T ≤ count 0 0 H (polyGraph (X^d : (ZMod m)[X])) := by
  apply count_explicit (fun t => ((t : ℤ),((t^d : ℕ) : ℤ)))
  · intro x y he
    exact Int.ofNat_injective (congrArg Prod.fst he)
  intro t ht ht'
  have h₁ := (Nat.pow_le_pow_left ht' d).trans h
  have h₂ := Nat.le_self_pow (by omega : d ≠ 0) t
  constructor
  · simp only [InBox]
    omega
  · simp [polyGraph]

/-- The restriction deg f ≥ 2 in Theorem 4 cannot be omitted. -/
theorem linear_curve_lower (p : ℕ) {k : ℕ} (hk : 1 ≤ k) (h : T^k ≤ H) :
    T ≤ count 0 0 H (superelliptic k (X : (ZMod p)[X])) := by
  apply count_explicit (fun t => (((t^k : ℕ) : ℤ),(t : ℤ)))
  · intro x y he
    exact Int.ofNat_injective (congrArg Prod.snd he)
  intro t ht ht'
  have h₁ := (Nat.pow_le_pow_left ht' k).trans h
  have h₂ := Nat.le_self_pow (by omega : k ≠ 0) t
  constructor
  · simp only [InBox]
    omega
  · simp [superelliptic]

end ModularBoxes

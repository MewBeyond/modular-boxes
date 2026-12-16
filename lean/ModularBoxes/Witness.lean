import ModularBoxes.Definitions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- With P=2, B=3, ξ=1 and the singleton prime set {2}, the point
(0,1) has F=8, second partial 1 and outside radical 1. -/
theorem reduction_witness :
    ∃ F : Bi ℤ, F ≠ 0 ∧ DegreeLE F 1 ∧ HeightLE F (2 ^ (3 : ℝ)) ∧
    PrimeBudget {2} (2 ^ (3 : ℝ)) ∧ LargeDen F {2} 2 1 1 1 (0,1) := by
  let F : Bi ℤ := Y + C (C 7)
  have hv : value F (0,1) = 8 := by norm_num [F,value,evalEval]
  have hd : dv F (0,1) = 1 := by simp [F,dv,evalEval]
  have hrad : outsideRad {2} 8 = 1 := by
    have h8 : (8 : ℤ).natAbs = 2 ^ 3 := by decide
    unfold outsideRad
    rw [h8, Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) Nat.prime_two]
    simp
  have hr : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro he
    simp [he, value, evalEval] at hv
  · intro i j hij
    simp only [F,bcoeff,coeff_add,coeff_X,coeff_C]
    split_ifs <;> simp only [add_zero, zero_add, coeff_one, coeff_zero, coeff_C] <;> omega
  · intro i j
    rw [hr]
    simp only [F,bcoeff,coeff_add,coeff_X,coeff_C]
    split_ifs <;> simp only [add_zero, zero_add, coeff_one, coeff_zero, coeff_C] <;> (try split_ifs) <;> norm_num
  · norm_num [PrimeBudget,hr,Nat.prime_two]
  · have hg : commonFactor F (0,1) = 1 := by simp [commonFactor, hd]
    norm_num [LargeDen, InRange, denominator, hv, hg, hrad]

/-- A genuine two-point piece on the line x=0, with inverse coordinate y. -/
theorem curve_witness :
    ∃ (Q : Bi ℂ) (s : Points), Q ≠ 0 ∧ DegreeLE Q 1 ∧
    s.card = 2 ∧ (∀ z ∈ s, InRange 2 2 z ∧ Incident Q z ∧ InBox (-1) 0 2 z) ∧
    CurvePiece Q 1 2 s := by
  refine ⟨C X, {(0,1),(0,2)}, C_ne_zero.mpr X_ne_zero, ?_, ?_, ?_, Or.inr ?_⟩
  · intro i j hij
    simp only [bcoeff,coeff_C]
    split_ifs <;> simp [coeff_X]
    omega
  · decide
  · simp [InRange,Incident,evalEval,InBox]
  · refine ⟨0,X,{1,2},by simp,by simp,?_,?_,?_,?_,?_⟩
    · intro i
      norm_num
    · intro i
      simp only [coeff_X]
      split <;> norm_num
    · norm_num
    · refine ⟨?_, C X + Y, 1, ?_, ?_⟩ <;> simp [substitute,aevalAeval]
    · simp [param]

end ModularBoxes

import ModularBoxes.Residues
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {m : ℕ}

/-- Coefficientwise least nonnegative representatives. -/
def repPoly (f : (ZMod m)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree+1), monomial i ((f.coeff i).val : ℤ)

theorem rep_coeff [NeZero m] (f : (ZMod m)[X]) (i : ℕ) :
    (repPoly f).coeff i = ((f.coeff i).val : ℤ) := by
  unfold repPoly
  rw [finset_sum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_monomial,hji]
  · intro h
    have hi : f.natDegree < i := by rw [Finset.mem_range] at h; omega
    simp [coeff_eq_zero_of_natDegree_lt hi]

@[simp] theorem red_rep [NeZero m] (f : (ZMod m)[X]) : red m (repPoly f) = f := by
  ext i
  simp [red,coeff_map,rep_coeff]

@[simp] theorem degree_rep [NeZero m] (f : (ZMod m)[X]) : (repPoly f).natDegree = f.natDegree := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [rep_coeff,coeff_eq_zero_of_natDegree_lt hi]
  · simpa only [red_rep] using red_degree m (repPoly f)

theorem lc_rep [NeZero m] (f : (ZMod m)[X]) :
    (repPoly f).leadingCoeff = (f.leadingCoeff.val : ℤ) := by
  rw [leadingCoeff,degree_rep,rep_coeff]
  rfl

theorem rep_bound [NeZero m] (f : (ZMod m)[X]) (i : ℕ) : ((repPoly f).coeff i).natAbs ≤ m := by
  rw [rep_coeff,Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem rep_nonneg (f : (ZMod m)[X]) {x : ℤ} (hx : 0 ≤ x) : 0 ≤ (repPoly f).eval x := by
  rw [repPoly,eval_finset_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [eval_monomial]
  positivity

@[simp] theorem eval_rep [NeZero m] (f : (ZMod m)[X]) (x : ℤ) :
    (↑((repPoly f).eval x) : ZMod m) = f.eval (x : ZMod m) := by
  rw [← red_eval,red_rep]

/-- Translate over the residue ring first. This preserves degree even
when the modulus has repeated prime divisors. -/
def translate (f : (ZMod m)[X]) (A : ℤ) := taylor (A : ZMod m) f

@[simp] theorem translate_eval (f : (ZMod m)[X]) (A : ℤ) (x : ZMod m) :
    (translate f A).eval x = f.eval (x + A) := by
  simp [translate,taylor_apply,eval_comp]

@[simp] theorem translate_degree (f : (ZMod m)[X]) (A : ℤ) :
    (translate f A).natDegree = f.natDegree := natDegree_taylor _ _

@[simp] theorem translate_lead (f : (ZMod m)[X]) (A : ℤ) :
    (translate f A).leadingCoeff = f.leadingCoeff := leadingCoeff_taylor _ _

end ModularBoxes

import ModularBoxes.Residues
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Field.Basic

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {K : Type} [NormedField K] [CharZero K]

def overField (K : Type) [NormedField K] (g : ℤ[X]) : K[X] :=
  g.map (Int.castRingHom K)

@[simp] theorem degree_over (g : ℤ[X]) :
    (overField K g).natDegree = g.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := K)) _

@[simp] theorem lead_over (g : ℤ[X]) :
    (overField K g).leadingCoeff = (g.leadingCoeff : K) := by
  rw [leadingCoeff,degree_over,overField,coeff_map]
  rfl

omit [CharZero K] in
@[simp] theorem eval_over (g : ℤ[X]) (x : ℤ) :
    (overField K g).eval (x : K) = (↑(g.eval x) : K) := by
  rw [overField,eval_map]
  exact eval₂_at_apply (Int.castRingHom K) _

omit [CharZero K] in
theorem distance_product (x : K) (s : Multiset K) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ z ∈ s, R ≤ ‖x-z‖) : R^s.card ≤ ‖(s.map (fun z => x-z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (h z (Multiset.mem_cons_self _ _))
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)) (by positivity) (by positivity)

/-- This strict form works with an open ultrametric ball. At the infinite
    place one may enlarge the radius by a constant. Multiplicities count. -/
theorem near_root (g : ℤ[X]) (hs : Splits (RingHom.id K) (overField K g))
    (x : ℤ) {R : ℝ} (hr : 0 ≤ R)
    (h : ‖(↑(g.eval x) : K)‖ < ‖(g.leadingCoeff : K)‖ * R^g.natDegree) :
    ∃ z ∈ (overField K g).roots, ‖(x : K)-z‖ < R := by
  by_contra! hn
  have ht := distance_product (x : K) _ hr hn
  have he := eval_eq_prod_roots_sub_of_splits_id hs (x : K)
  have hm := natDegree_eq_card_roots hs
  rw [map_id,degree_over] at hm
  rw [eval_over,lead_over] at he
  rw [he,norm_mul,hm] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left ht (by positivity))

theorem roots_over_le (K : Type) [NormedField K] [CharZero K] (g : ℤ[X]) :
    (overField K g).roots.card ≤ g.natDegree :=
  (card_roots' _).trans (degree_over g).le

end ModularBoxes

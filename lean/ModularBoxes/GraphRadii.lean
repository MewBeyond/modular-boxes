import ModularBoxes.ArchBounds
import ModularBoxes.ClusterCRT

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- The two terms in the graph estimate. -/
def graphScale (d m H : ℕ) : ℝ :=
  (H : ℝ)^(1 / (d : ℝ)) + (H : ℝ)/(m : ℝ)^(1 / (d : ℝ))

variable {d m H n r : ℕ}

theorem scale_ge_one (d m : ℕ) (hH : 1 ≤ H) : 1 ≤ graphScale d m H :=
  (Real.one_le_rpow (by exact_mod_cast hH) (by positivity : 0 ≤ 1/(d : ℝ))).trans
    (le_add_of_nonneg_right (by positivity))

theorem large_degree_room {a b : ℕ} (hm : 0 < m) (hd : 0 < d) (hH : 1 ≤ H)
    (ha : d ≤ a) (hb : 0 < b) :
    (H : ℝ) ≤ b * graphScale d m H ^ a := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (1 : ℝ) ≤ (H : ℝ)^(1 / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hH) (by positivity)
  calc
    _ = ((H : ℝ)^(1/(d : ℝ)))^d := by rw [one_div,Real.rpow_inv_natCast_pow
        (by positivity) hd.ne']
    _ ≤ ((H : ℝ)^(1/(d : ℝ)))^a := pow_le_pow_right₀ h2 ha
    _ ≤ graphScale d m H ^ a :=
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (scale_ge_one d m hH)) _) h1

theorem small_degree_room {a b : ℕ} (hm : 0 < m) (hd : 0 < d) (hH : 1 ≤ H)
    (ha : 0 < a) (ht : n = m ∨ H^d < n) (hb : n ≤ b^d) :
    (H : ℝ) ≤ b * graphScale d m H ^ a := by
  have h1 := scale_ge_one d m hH
  have h2 : graphScale d m H ≤ graphScale d m H ^ a := le_self_pow₀ h1 ha.ne'
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg b))
  rcases ht with rfl|ht
  · have hbr : (n : ℝ) ≤ (b : ℝ)^d := by exact_mod_cast hb
    have hc := Real.rpow_le_rpow (by positivity) hbr (by positivity : 0 ≤ (d : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at hc
    have hn : 0 < (n : ℝ)^(1 / (d : ℝ)) := by positivity
    calc
      _ = (n : ℝ)^(1/(d : ℝ)) * ((H : ℝ)/(n : ℝ)^(1/(d : ℝ))) :=
        (mul_div_cancel₀ _ hn.ne').symm
      _ ≤ _ := mul_le_mul (by simpa only [one_div] using hc)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  · have hc : H ≤ b := by
      by_contra! h
      exact ht.not_ge (hb.trans (Nat.pow_le_pow_left h.le _))
    exact (Nat.cast_le.mpr hc).trans (le_mul_of_one_le_right (by positivity) h1)

def graphCost (d m H r n : ℕ) : ℝ :=
  ((d*d : ℕ) : ℝ)^n.primeFactors.card * ((r : ℝ)*(5*graphScale d m H))

theorem scale_nonneg (d m H : ℕ) : 0 ≤ graphScale d m H := by unfold graphScale; positivity

theorem graphCost_base (hd : 0 < d) (m H r n : ℕ) :
    (r : ℝ)*(5*graphScale d m H) ≤ graphCost d m H r n := by
  have h := scale_nonneg d m H
  exact le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast show 1 ≤ d*d from Nat.mul_pos hd hd))

theorem graphCost_ge_one (hd : 0 < d) (hH : 1 ≤ H) (hr : 1 ≤ r) (m n : ℕ) :
    1 ≤ graphCost d m H r n :=
  (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (scale_ge_one d m hH))).trans
      (graphCost_base hd m H r n)

theorem high_params (hm : 0 < m) (hd : 0 < d) (hH : 1 ≤ H)
    (V : ℤ[X]) (hv : d ≤ V.natDegree) (hr : V.natDegree ≤ r)
    (s : Finset ℤ) (h : ∀ x ∈ s, (V.eval x).natAbs ≤ H) :
    (s.card : ℝ) ≤ graphCost d m H r n := by
  have hne : V ≠ 0 := by intro he; rw [he,natDegree_zero] at hv; omega
  have hc := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hne)
  have ht := scale_nonneg d m H
  refine (arch_bound V (by omega) s (scale_ge_one d m hH) ?_).trans
    (le_trans ?_ (graphCost_base hd m H r n))
  · intro x hx
    exact (Nat.cast_le.mpr (h x hx)).trans (large_degree_room hm hd hH hv hc)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)

end ModularBoxes

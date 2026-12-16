import ModularBoxes.GraphPieces
import ModularBoxes.Divisors

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- Theorem 5. A unit leading coefficient over the residue ring suffices. -/
theorem kerr_mohammadi (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m H : ℕ), 2 ≤ m → 1 ≤ H → H^2 ≤ m →
      ∀ f : (ZMod m)[X], f.natDegree = d → IsUnit f.leadingCoeff → ∀ A B : ℤ,
        (count A B H (polyGraph f) : ℝ) ≤ K * (H : ℝ)^ε *
          ((H : ℝ)^(1/(d : ℝ)) + (H : ℝ)/(m : ℝ)^(1/(d : ℝ))) := by
  have hd' : 0 < d := by omega
  obtain ⟨r,K,hr,hK,h⟩ := box_reduction V D (1+d) 3 (by omega) (by decide)
    (ε/2) (by positivity)
  obtain ⟨T,hT,ht⟩ := divisor_cost (d*d) d (Nat.mul_pos hd' hd') hd'
    (ε/2) (by positivity)
  refine ⟨K*T*r*5,by positivity,?_⟩
  intro m H hm hH hs f hf hc A B
  obtain ⟨n,hn,hnm,hne,hcost⟩ := ht m H (by omega) hH
  have hHm := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hs
  have hscale := scale_nonneg d m H
  calc
    _ ≤ _ := h m H hm hH hs _ _ (graphCost_ge_one hd' hH hr m n)
      (graph_lifts hm hf) (graph_piece hm hd hH hHm hr hn hnm hne hf hc) A B
    _ ≤ K * (H : ℝ)^(ε/2) *
        (T * (H : ℝ)^(ε/2) * (r * (5*graphScale d m H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (by positivity))
        (by positivity)
    _ = _ := by
      have he : (H : ℝ)^(ε/2) * (H : ℝ)^(ε/2) = (H : ℝ)^ε := by
        rw [← Real.rpow_add (by positivity),add_halves]
      rw [← he,graphScale]
      ring

theorem scale_at_threshold {d H m : ℕ} (hd : 3 ≤ d) (hH : 1 ≤ H) (hm : 2 ≤ m)
    (ht : (H : ℝ) ≤ (m : ℝ)^(1/((d : ℝ)-1))) :
    H^2 ≤ m ∧ (H : ℝ)/(m : ℝ)^(1/(d : ℝ)) ≤ (H : ℝ)^(1/(d : ℝ)) := by
  have hd' : 0 < d-1 := by omega
  have hR : ((d-1 : ℕ) : ℝ) = (d : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← hR,one_div] at ht
  have h := pow_le_pow_left₀ (by positivity) ht (d-1)
  rw [Real.rpow_inv_natCast_pow (by positivity) hd'.ne'] at h
  have hh : H^(d-1) ≤ m := by exact_mod_cast h
  refine ⟨(Nat.pow_le_pow_right hH (by omega : 2 ≤ d-1)).trans hh,?_⟩
  have hdm : (H : ℝ)^d ≤ (H : ℝ)*m := by
    calc
      _ = (H : ℝ)*(H : ℝ)^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hr := Real.rpow_le_rpow (by positivity) hdm (by positivity : 0 ≤ (d : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
    Real.mul_rpow (by positivity) (by positivity)] at hr
  rw [one_div,div_le_iff₀ (by positivity)]
  exact hr

/-- The precise uniform range in the question of Kerr and Mohammadi. -/
theorem kerr_mohammadi_threshold
    (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d : ℕ) (hd : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m H : ℕ), 2 ≤ m → 1 ≤ H →
      (H : ℝ) ≤ (m : ℝ)^(1/((d : ℝ)-1)) →
      ∀ f : (ZMod m)[X], f.natDegree = d → IsUnit f.leadingCoeff → ∀ A B : ℤ,
        (count A B H (polyGraph f) : ℝ) ≤ K * (H : ℝ)^(1/(d : ℝ)+ε) := by
  obtain ⟨K,hK,h⟩ := kerr_mohammadi V D d (by omega) ε hε
  refine ⟨2*K,by positivity,?_⟩
  intro m H hm hH ht f hf hc A B
  obtain ⟨hs,hb⟩ := scale_at_threshold hd hH hm ht
  refine (h m H hm hH hs f hf hc A B).trans ?_
  rw [Real.rpow_add (by positivity)]
  calc
    _ ≤ K * (H : ℝ)^ε * ((H : ℝ)^(1/(d : ℝ)) + (H : ℝ)^(1/(d : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity)
    _ = _ := by ring

end ModularBoxes

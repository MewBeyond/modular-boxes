import ModularBoxes.MomentBounds
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem inv_pair {K : Type} [Field K] {x y c : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : c ≠ 0) (he : x⁻¹ + y⁻¹ = c) :
    (x - c⁻¹) * (y - c⁻¹) = (c⁻¹)^2 := by
  rw [inv_add_inv hx hy,div_eq_iff (mul_ne_zero hx hy)] at he
  have ht : (x+y) * c⁻¹ = x*y := by
    rw [he,mul_comm c,mul_assoc,mul_inv_cancel₀ hc,mul_one]
  linear_combination -ht

theorem fibre_hyperbola {S : Finset ℤ} {A : ℤ} {p H : ℕ} [Fact p.Prime]
    (hs : S ⊆ interval A H) (hu : ∀ x ∈ S, (x : ZMod p) ≠ 0)
    {c : ZMod p} (hc : c ≠ 0) :
    (fibre S c).card ≤ count (A-(c⁻¹).val) (A-(c⁻¹).val) H (hyperbola ((c⁻¹)^2)) := by
  let j : ℤ := (c⁻¹).val
  have he : (j : ZMod p) = c⁻¹ := by simp [j]
  let f (z : Point) : Point := (z.1-j,z.2-j)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simpa [f] using h
  rw [← Finset.card_image_of_injective (fibre S c) hi]
  apply count_subset
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨hx,hy⟩,h⟩ := mem_fibre.mp hz
  refine ⟨?_,?_⟩
  · obtain ⟨hx₁,hx₂⟩ := Finset.mem_Ioc.mp (hs hx)
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_Ioc.mp (hs hy)
    change InBox (A-j) (A-j) H (f z)
    simp only [InBox,f]
    omega
  · simp only [hyperbola,f,Int.cast_sub,he]
    exact inv_pair (hu _ hx) (hu _ hy) hc h

/-- The standard additive character is the positive exponential in the paper. -/
theorem character_normalisation (p : ℕ) [NeZero p] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * j / p) :=
  ZMod.stdAddChar_coe j

/-- Corollary 3, with arbitrary complex weights on any subset of the interval. -/
theorem weighted_reciprocal_fourth (V : TwoDimVojtaReduction)
    (D : CurveIntegralParametrisation) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (H : ℕ), 1 ≤ H → H ≤ p →
      ∀ (A : ℤ) (S : Finset ℤ), S ⊆ interval A H → (∀ x ∈ S, (x : ZMod p) ≠ 0) →
      ∀ w : ℤ → ℂ, (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum S w j‖^4) ≤
        C * (H : ℝ)^ε * (1 + (H : ℝ)^2/p) * (∑ x ∈ S, ‖w x‖^2)^2 := by
  obtain ⟨K,hK,h⟩ := prime_boxes V D ε hε
  refine ⟨1+K,by positivity,?_⟩
  intro p hp H hH hHp A S hs hu w
  let L := K * (H : ℝ)^ε * (1 + (H : ℝ)^2/p)
  have hc (c : ZMod p) (hc : c ≠ 0) : ((fibre S c).card : ℝ) ≤ L :=
    (Nat.cast_le.mpr (fibre_hyperbola hs hu hc)).trans
      (h p H hp.out hH hHp _ (pow_ne_zero 2 (inv_ne_zero hc)) _ _)
  refine (reciprocal_estimate hs hHp w (by unfold L; positivity) hc).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h1 : (1 : ℝ) ≤ (H : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hH) hε.le
  have h2 : (1 : ℝ) ≤ 1 + (H : ℝ)^2/p := le_add_of_nonneg_right (by positivity)
  unfold L
  rw [add_mul 1 K,add_mul,one_mul]
  exact add_le_add_right (one_le_mul_of_one_le_of_one_le h1 h2) _

end ModularBoxes

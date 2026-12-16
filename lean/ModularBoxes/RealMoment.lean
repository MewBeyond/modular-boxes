import ModularBoxes.RealIntervals
import ModularBoxes.Moment

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem fourth_add (z w : ℂ) : ‖z+w‖^4 ≤ 8*(‖z‖^4 + ‖w‖^4) := by
  have h : ‖z+w‖^2 ≤ 2*(‖z‖^2 + ‖w‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans
      (by nlinarith [sq_nonneg (‖z‖ - ‖w‖)])
  calc
    _ = (‖z+w‖^2)^2 := by ring
    _ ≤ (2*(‖z‖^2 + ‖w‖^2))^2 := pow_le_pow_left₀ (by positivity) h 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖z‖^2 - ‖w‖^2)]

theorem moment_split {S T : Finset ℤ} (hs : T ⊆ S)
    (p : ℕ) [NeZero p] (w : ℤ → ℂ) :
    (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum S w j‖^4) ≤
      8 * ((1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum (S \ T) w j‖^4) +
           (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum T w j‖^4)) := by
  rw [← mul_add,mul_left_comm,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : reciprocalSum S w j =
      reciprocalSum (S \ T) w j + reciprocalSum T w j := (Finset.sum_sdiff hs).symm
  rw [he]
  exact fourth_add _ _

theorem weighted_fourth_real (V : TwoDimVojtaReduction)
    (D : CurveIntegralParametrisation) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (H : ℝ), 1 ≤ H → H ≤ p →
      ∀ (A : ℝ) (S : Finset ℤ), S ⊆ realInterval A H → (∀ x ∈ S, (x : ZMod p) ≠ 0) →
      ∀ w : ℤ → ℂ, (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum S w j‖^4) ≤
        C * H^ε * (1 + H^2/p) * (∑ x ∈ S, ‖w x‖^2)^2 := by
  obtain ⟨C,hC,h⟩ := weighted_reciprocal_fourth V D ε hε
  refine ⟨8*C,by positivity,?_⟩
  intro p hp H hh hH A S hs hu w
  let T := S ∩ interval ⌊A⌋ ⌊H⌋₊
  have ht : T ⊆ S := Finset.inter_subset_left
  have hw : S \ T ⊆ interval (⌊A⌋ + ⌊H⌋₊) ⌊H⌋₊ := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_sdiff.mp hx
    have h₁ := Finset.mem_Ioc.mp (realInterval_cover A hh (hs hx₁))
    have h₂ : x ∉ interval ⌊A⌋ ⌊H⌋₊ :=
      fun h => hx₂ (Finset.mem_inter.mpr ⟨hx₁,h⟩)
    rw [interval,Finset.mem_Ioc] at h₂ ⊢
    omega
  let B := C * H^ε * (1 + H^2/p)
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have haux (U : Finset ℤ) (A' : ℤ) (h₁ : U ⊆ S) (h₂ : U ⊆ interval A' ⌊H⌋₊) :
      (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum U w j‖^4) ≤
        B * (∑ x ∈ U, ‖w x‖^2)^2 := by
    refine (h p ⌊H⌋₊ (Nat.floor_pos.mpr hh) (Nat.cast_le.mp (hl.trans hH))
      A' U h₂ (fun _ hx => hu _ (h₁ hx)) w).trans ?_
    unfold B
    gcongr
  have hB : 0 ≤ B := by unfold B; positivity
  refine (moment_split ht p w).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (haux _ _ Finset.sdiff_subset hw)
      (haux T ⌊A⌋ ht Finset.inter_subset_right)) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_)
  have hsq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ (a+b)^2 := by
    nlinarith [mul_nonneg ha hb]
  rw [← mul_add,← mul_assoc,show 8*C*H^ε*(1+H^2/p) = 8*B by unfold B; ring,
    ← Finset.sum_sdiff ht]
  exact mul_le_mul_of_nonneg_left (hsq _ _ (by positivity) (by positivity)) (by positivity)

end ModularBoxes

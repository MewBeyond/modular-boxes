import ModularBoxes.Hyperbola
import ModularBoxes.Fourier

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

@[simp] theorem mem_fibre {p : ℕ} {S : Finset ℤ} {c : ZMod p} {z : Point} :
    z ∈ fibre S c ↔ (z.1 ∈ S ∧ z.2 ∈ S) ∧ invSum p z = c := by
  simp [fibre]

theorem interval_inj {S : Finset ℤ} {A : ℤ} {p H : ℕ}
    (hs : S ⊆ interval A H) (hh : H ≤ p) (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S)
    (he : (x : ZMod p) = y) : x = y := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp (hs hx)
  obtain ⟨h₃,h₄⟩ := Finset.mem_Ioc.mp (hs hy)
  exact close_eq h₁ h₂ h₃ h₄ hh he

theorem proj_sum_le (s : Points) (S : Finset ℤ) (w : ℤ → ℂ) (g : Point → ℤ)
    (hin : ∀ z ∈ s, g z ∈ S) (hi : Set.InjOn g ↑s) :
    ∑ z ∈ s, ‖w (g z)‖^2 ≤ ∑ x ∈ S, ‖w x‖^2 := by
  rw [← Finset.sum_image (f := fun x => ‖w x‖^2) hi]
  have hsub : s.image g ⊆ S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact hin _ hz
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem fibre_energy {S : Finset ℤ} {A : ℤ} {p H : ℕ} [Fact p.Prime]
    (hs : S ⊆ interval A H) (hh : H ≤ p) (w : ℤ → ℂ) (c : ZMod p) :
    ‖convolution S w c‖ ^ 2 ≤ (∑ x ∈ S, ‖w x‖ ^ 2)^2 := by
  have hi : Set.InjOn Prod.fst (↑(fibre S c) : Set Point) := by
    intro x hx y hy he
    obtain ⟨⟨_,h₂⟩,hx'⟩ := mem_fibre.mp hx
    obtain ⟨⟨_,h₄⟩,hy'⟩ := mem_fibre.mp hy
    refine Prod.ext he (interval_inj hs hh _ _ h₂ h₄ (inv_injective ?_))
    unfold invSum at hx' hy'
    rw [he] at hx'
    exact add_left_cancel (hx'.trans hy'.symm)
  have hj : Set.InjOn Prod.snd (↑(fibre S c) : Set Point) := by
    intro x hx y hy he
    obtain ⟨⟨h₁,_⟩,hx'⟩ := mem_fibre.mp hx
    obtain ⟨⟨h₃,_⟩,hy'⟩ := mem_fibre.mp hy
    refine Prod.ext (interval_inj hs hh _ _ h₁ h₃ (inv_injective ?_)) he
    unfold invSum at hx' hy'
    rw [he] at hx'
    exact add_right_cancel (hx'.trans hy'.symm)
  have ht := norm_sum_le (fibre S c) (weight w)
  simp only [weight,norm_mul] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun z : Point => ‖w z.1‖)
    (fun z => ‖w z.2‖)).trans ?_
  rw [sq (∑ x ∈ S, ‖w x‖ ^ 2)]
  exact mul_le_mul (proj_sum_le _ _ w Prod.fst (fun _ h => (mem_fibre.mp h).1.1) hi)
    (proj_sum_le _ _ w Prod.snd (fun _ h => (mem_fibre.mp h).1.2) hj)
    (by positivity) (by positivity)

theorem cauchy_card (s : Points) (w : Point → ℂ) :
    ‖∑ z ∈ s, w z‖ ^ 2 ≤ (s.card : ℝ) * ∑ z ∈ s, ‖w z‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s w) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun z => ‖w z‖)

theorem fibre_norm_sum (p : ℕ) [NeZero p] (S : Finset ℤ) (w : ℤ → ℂ) :
    ∑ c : ZMod p, ∑ z ∈ fibre S c, ‖weight w z‖ ^ 2 =
      (∑ x ∈ S, ‖w x‖ ^ 2)^2 := by
  unfold fibre
  rw [Finset.sum_fiberwise _ (invSum p) (fun z => ‖weight w z‖^2),Finset.sum_product,sq]
  simp only [weight,norm_mul,mul_pow,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem reciprocal_estimate {S : Finset ℤ} {A : ℤ} {p H : ℕ} [Fact p.Prime]
    (hs : S ⊆ interval A H) (hh : H ≤ p) (w : ℤ → ℂ)
    {L : ℝ} (hl : 0 ≤ L) (hn : ∀ c : ZMod p, c ≠ 0 → ((fibre S c).card : ℝ) ≤ L) :
    (1 / (p : ℝ)) * (∑ j : ZMod p, ‖reciprocalSum S w j‖^4) ≤
      (1+L) * (∑ x ∈ S, ‖w x‖^2)^2 := by
  rw [fourth_identity, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
    add_mul, one_mul, add_comm ((∑ x ∈ S, ‖w x‖^2)^2)]
  refine add_le_add ?_ (fibre_energy hs hh w 0)
  let P (c : ZMod p) := ∑ z ∈ fibre S c, ‖weight w z‖^2
  have hP (c : ZMod p) : 0 ≤ P c := by unfold P; positivity
  calc
    _ ≤ ∑ c ∈ Finset.univ.erase (0 : ZMod p), L * P c := by
      apply Finset.sum_le_sum
      intro c hc
      exact (cauchy_card _ _).trans
        (mul_le_mul_of_nonneg_right (hn c (Finset.mem_erase.mp hc).1) (hP c))
    _ ≤ ∑ c : ZMod p, L * P c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun c _ _ => mul_nonneg hl (hP c)
    _ = _ := by rw [← Finset.mul_sum]; exact congrArg (L * ·) (fibre_norm_sum p S w)

end ModularBoxes

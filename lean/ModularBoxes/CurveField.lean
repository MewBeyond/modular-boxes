import ModularBoxes.CurveLift
import ModularBoxes.Hyperbola

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {p k d r : ℕ} [Fact p.Prime]

theorem small_derivative {U : (ZMod p)[X]} (hu : U.natDegree ≠ 0)
    (hup : U.natDegree < p) : derivative U ≠ 0 := by
  have hn : U ≠ 0 := fun e => hu (by simp [e])
  have hl : U.coeff U.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hk : (U.natDegree : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hup)
      (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  intro he
  have ha := coeff_derivative U (U.natDegree-1)
  rw [he,coeff_zero,← Nat.cast_add_one,Nat.sub_add_cancel (by omega)] at ha
  exact (mul_ne_zero hl hk) ha.symm

/-- In characteristic larger than the parameter degree, differentiate the
    identity and use separability to cancel the composed derivative. -/
theorem curve_constant (hk : 2 ≤ k) (hd : 2 ≤ d) {f U W : (ZMod p)[X]}
    (hf : f.natDegree = d) (hs : f.Separable) (hu : U.natDegree < p)
    (he : W ^ k = f.comp U) : U.natDegree = 0 ∧ W.natDegree = 0 := by
  have hdeg := congrArg natDegree he
  rw [natDegree_pow,natDegree_comp,hf] at hdeg
  by_cases hu0 : U.natDegree = 0
  · rw [hu0,mul_zero] at hdeg
    exact ⟨hu0,(Nat.mul_eq_zero.mp hdeg).resolve_left (by omega)⟩
  exfalso
  have hc : IsCoprime f (derivative f) := hs
  have hc' : IsCoprime (W ^ k) ((derivative f).comp U) := by
    rw [he]
    exact hc.map (compRingHom U)
  have hh := hc'.of_isCoprime_of_dvd_left (pow_dvd_pow W (Nat.sub_le k 1))
  have hdv : W^(k-1) ∣ derivative U := by
    apply hh.dvd_of_dvd_mul_right
    rw [← derivative_comp,← he,derivative_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hbad := (natDegree_le_of_dvd hdv (small_derivative hu0 hu)).trans_lt
    (natDegree_derivative_lt hu0)
  rw [natDegree_pow] at hbad
  have hk' : k ≤ (k-1)*d := by
    have := Nat.mul_le_mul_left (k-1) hd
    omega
  apply hbad.not_ge
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  rw [mul_left_comm k (k-1),hdeg,← mul_assoc]
  exact Nat.mul_le_mul_right _ hk'

def curveMax (r k d : ℕ) := r*r + (k+d)*r + 1

theorem curve_field (hk : 2 ≤ k) (hd : 2 ≤ d)
    {f : (ZMod p)[X]} (hf : f.natDegree = d) (hs : f.Separable)
    (A B : ZMod p) (U W : (ZMod p)[X])
    (hU : U.natDegree ≤ r) (hW : W.natDegree ≤ r) (s : Finset (ZMod p × ZMod p))
    (h : ∀ z ∈ s, ∃ t, (U.eval t,W.eval t) = z)
    (he : ∀ z ∈ s, (z.2+B)^k = f.eval (z.1+A)) : s.card ≤ curveMax r k d := by
  unfold curveMax
  by_cases hp : p ≤ r
  · have hb := Finset.card_le_univ s
    rw [Fintype.card_prod,ZMod.card] at hb
    exact (hb.trans (Nat.mul_le_mul hp hp)).trans (by omega)
  let G := (W+C B)^k - f.comp (U+C A)
  by_cases hz : G = 0
  · obtain ⟨hu,hw⟩ := curve_constant hk hd hf hs
      (U := U+C A) (W := W+C B) (by rw [natDegree_add_C]; omega) (sub_eq_zero.mp hz)
    rw [natDegree_add_C] at hu hw
    exact (constant_image hu hw h).trans (by omega)
  refine (root_image G hz (fun t => (U.eval t,W.eval t)) s ?_).trans ?_
  · intro z hz'
    obtain ⟨t,rfl⟩ := h z hz'
    exact ⟨t,by simpa [G,eval_comp,sub_eq_zero] using he _ hz',rfl⟩
  · refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_pow,natDegree_comp,natDegree_add_C,natDegree_add_C,hf,add_mul]
    have := Nat.mul_le_mul_left k hW
    have := Nat.mul_le_mul_left d hU
    omega

theorem curve_piece {H : ℕ} (hH : H ≤ p) (hk : 2 ≤ k) (hd : 2 ≤ d)
    {f : (ZMod p)[X]} (hf : f.natDegree = d) (hs : f.Separable) :
    PieceBound r H (superelliptic k f) (curveMax r k d) := by
  intro A B L _ hl s hh ht
  obtain ⟨V,N,hV,hN,h⟩ := ht
  have he : (s.image (residues p)).card = s.card :=
    prime_count (hl.trans hH) (fun z hz => (hh z hz).1)
  rw [← he]
  apply Nat.cast_le.mpr
  refine curve_field hk hd hf hs (A : ZMod p) (B : ZMod p)
    (red p V) (red p N) ((red_degree _ _).trans hV)
    ((red_degree _ _).trans hN) _ (parameter_residue h) ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  simpa only [superelliptic,residues,Int.cast_add] using (hh w hw).2

/-- Theorem 4 in the square-root range. -/
theorem superelliptic_small (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p H : ℕ), p.Prime → ¬ p ∣ k → 1 ≤ H → H^2 ≤ p →
      ∀ f : (ZMod p)[X], f.natDegree = d → f.Separable → ∀ A B : ℤ,
        (count A B H (superelliptic k f) : ℝ) ≤ K * (H : ℝ)^ε := by
  obtain ⟨r,K,_,hK,h⟩ := box_reduction V D (k+d) (k+k+1+detExp d) (by omega)
    (by omega) ε hε
  have h1 : 1 ≤ curveMax r k d := Nat.succ_pos _
  have h2 : 1 ≤ (curveMax r k d : ℝ) := by exact_mod_cast h1
  refine ⟨K*curveMax r k d,by positivity,?_⟩
  intro p H hp hpk hH hh f hf hs A B
  letI : Fact p.Prime := ⟨hp⟩
  have hh' := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hh
  rw [mul_right_comm]
  exact h p H hp.two_le hH hh _ _ h2 (curve_lifts hk hd hpk hf hs)
    (curve_piece hh' hk hd hf hs) A B

/-- Theorem 4 for arbitrary lengths up to the prime. -/
theorem superelliptic_boxes (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p H : ℕ), p.Prime → ¬ p ∣ k → 1 ≤ H → H ≤ p →
      ∀ f : (ZMod p)[X], f.natDegree = d → f.Separable → ∀ A B : ℤ,
        (count A B H (superelliptic k f) : ℝ) ≤ K * (H : ℝ)^ε *
          (1 + (H : ℝ)^2/p) := by
  obtain ⟨K,hK,h⟩ := superelliptic_small V D k d hk hd ε hε
  refine ⟨9*K,by positivity,?_⟩
  intro p H hp hpk hH _ f hf hs
  exact all_lengths hp.two_le hH hK.le hε.le (fun L hl hb => h p L hp hpk hl hb f hf hs)

end ModularBoxes

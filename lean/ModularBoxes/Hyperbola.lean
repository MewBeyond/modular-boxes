import ModularBoxes.HyperbolaLift
import ModularBoxes.Residues
import ModularBoxes.Divisors

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem constant_image {K : Type} [Field K] {U W : K[X]}
    (hU : U.natDegree = 0) (hW : W.natDegree = 0)
    {s : Finset (K × K)} (h : ∀ z ∈ s, ∃ t, (U.eval t,W.eval t) = z) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨t,rfl⟩ := h x hx
  obtain ⟨u,rfl⟩ := h y hy
  rw [eq_C_of_natDegree_eq_zero hU, eq_C_of_natDegree_eq_zero hW]
  simp

theorem hyperbola_field {K : Type} [Field K] [DecidableEq K] {r : ℕ}
    (A B c : K) (hc : c ≠ 0) (U W : K[X]) (hr : 1 ≤ r)
    (hU : U.natDegree ≤ r) (hW : W.natDegree ≤ r) (s : Finset (K × K))
    (h : ∀ z ∈ s, ∃ t, (U.eval t,W.eval t) = z)
    (hf : ∀ z ∈ s, (z.1+A)*(z.2+B) = c) : s.card ≤ 2*r := by
  let G := (U + C A) * (W + C B) - C c
  by_cases hzero : G = 0
  · have he := sub_eq_zero.mp hzero
    have hn : (U+C A) * (W+C B) ≠ 0 := he.symm ▸ C_ne_zero.mpr hc
    have hd := natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    rw [he,natDegree_C,natDegree_add_C,natDegree_add_C] at hd
    exact (constant_image (by omega : U.natDegree = 0)
      (by omega : W.natDegree = 0) h).trans (by omega)
  · refine (root_image G hzero (fun t => (U.eval t,W.eval t)) s ?_).trans ?_
    · intro z hz
      obtain ⟨t,rfl⟩ := h z hz
      exact ⟨t,by simpa [G,sub_eq_zero] using hf _ hz,rfl⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_add_C,natDegree_add_C]
        omega
      · rw [natDegree_C]
        omega

theorem hyperbola_classes {m p H r : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    {a : ZMod m} (ha : IsUnit a) (hr : 1 ≤ r)
    {A B : ℤ} {s : Points} (hh : LocalHits (hyperbola a) A B H s)
    (ht : Parametric r s) : (s.image (residues p)).card ≤ 2*r := by
  haveI : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpm (ZMod p)
  obtain ⟨V,N,hv,hn,h⟩ := ht
  apply hyperbola_field (A : ZMod p) (B : ZMod p) (f a) (ha.map f).ne_zero (red p V) (red p N)
    hr ((red_degree _ _).trans hv) ((red_degree _ _).trans hn) _ (parameter_residue h)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have h' := (hh w hw).2
  unfold hyperbola at h'
  have hn' := congrArg f h'
  simpa only [residues,map_mul, map_add, map_intCast, Int.cast_add] using hn'

theorem hyperbola_piece {m H n r : ℕ} (hm : Squarefree m)
    (hn : n ∣ m) (hH : H ≤ n) (hr : 1 ≤ r) {a : ZMod m} (ha : IsUnit a) :
    PieceBound r H (hyperbola a) (((2*r : ℕ) : ℝ) ^ n.primeFactors.card) := by
  intro A B L _ hl s hs ht
  have hv := squarefree_count (C := 2*r) (hm.squarefree_of_dvd hn)
    (hl.trans hH) (fun z hz => (hs z hz).1)
    (fun p hp => hyperbola_classes (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hn) ha hr hs ht)
  exact_mod_cast hv

/-- The rectangle refinement following the proof of Theorem 2. -/
theorem squarefree_rectangles (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m H₁ H₂ : ℕ), 2 ≤ m → Squarefree m → 1 ≤ H₁ → 1 ≤ H₂ →
      H₁ * H₂ ≤ m →
      ∀ (a : ZMod m), IsUnit a → ∀ A B : ℤ,
        (rectCount A B H₁ H₂ (hyperbola a) : ℝ) ≤ K * (↑(max H₁ H₂) : ℝ)^ε := by
  obtain ⟨r,K,hr,hK,h⟩ := rect_reduction V D 2 3 (by decide) (by decide) (ε/2) (by positivity)
  obtain ⟨T,hT,ht⟩ := divisor_cost (2*r) 2 (by omega) (by decide) (ε/2) (by positivity)
  refine ⟨K*T,by positivity,?_⟩
  intro m H₁ H₂ hm hsq hx hy hs a ha A B
  let H := max H₁ H₂
  have hH : 1 ≤ H := hx.trans (le_max_left ..)
  have hHm : H ≤ m := max_le ((Nat.le_mul_of_pos_right H₁ hy).trans hs)
    ((Nat.le_mul_of_pos_left H₂ hx).trans hs)
  obtain ⟨n,_,hn,hn',hc⟩ := ht m H (by omega) hH
  have hHn : H ≤ n := by
    rcases hn' with rfl|ht
    · exact hHm
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans ht.le
  have h1 : (1 : ℝ) ≤ ((2*r : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ 2*r by omega
  calc
    _ ≤ _ := h m H₁ H₂ hm hx hy hs _ _ (one_le_pow₀ h1)
      (hyperbola_lifts hm ha) (hyperbola_piece hsq hn hHn hr ha) A B
    _ ≤ K * (H : ℝ)^(ε/2) * (T * (H : ℝ)^(ε/2)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      have he : (H : ℝ)^(ε/2) * (H : ℝ)^(ε/2) = (H : ℝ)^ε := by
        rw [← Real.rpow_add (by positivity),add_halves]
      rw [← he]
      ring

theorem squarefree_small (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m H : ℕ), 2 ≤ m → Squarefree m → 1 ≤ H → H ^ 2 ≤ m →
      ∀ (a : ZMod m), IsUnit a → ∀ A B : ℤ,
        (count A B H (hyperbola a) : ℝ) ≤ K * (H : ℝ)^ε := by
  obtain ⟨K,hK,h⟩ := squarefree_rectangles V D ε hε
  refine ⟨K,hK,?_⟩
  intro m H hm hsq hH hs a ha A B
  have ht := h m H H hm hsq hH hH (by rwa [← sq]) a ha A B
  rw [max_self] at ht
  exact ht

/-- Theorem 2 for all squarefree moduli, throughout the full length range. -/
theorem squarefree_boxes (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m H : ℕ), 2 ≤ m → Squarefree m → 1 ≤ H → H ≤ m →
      ∀ (a : ZMod m), IsUnit a → ∀ A B : ℤ,
        (count A B H (hyperbola a) : ℝ) ≤ K * (H : ℝ)^ε * (1 + (H : ℝ)^2/m) := by
  obtain ⟨K,hK,h⟩ := squarefree_small V D ε hε
  refine ⟨9*K,by positivity,?_⟩
  intro m H hm hsq hH _ a ha A B
  exact all_lengths hm hH hK.le hε.le (fun L hl hb => h m L hm hsq hl hb a ha) A B

/-- Cilleruelo–Garaev Conjecture 1, in the original strict range. -/
theorem cilleruelo_garaev (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p H : ℕ), p.Prime → 1 ≤ H → (H : ℝ) < Real.sqrt p →
      ∀ (a : ZMod p), a ≠ 0 → ∀ A B : ℤ,
        (count A B H (hyperbola a) : ℝ) ≤ K * (H : ℝ)^ε := by
  obtain ⟨K,hK,h⟩ := squarefree_small V D ε hε
  refine ⟨K,hK,?_⟩
  intro p H hp hH hs a ha
  haveI : Fact p.Prime := ⟨hp⟩
  have ht : (H : ℝ)^2 < p := (Real.lt_sqrt (by positivity)).mp hs
  exact h p H hp.two_le hp.squarefree hH (by exact_mod_cast ht.le) a (isUnit_iff_ne_zero.mpr ha)

/-- The prime-modulus full range of Theorem 2. -/
theorem prime_boxes (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p H : ℕ), p.Prime → 1 ≤ H → H ≤ p →
      ∀ (a : ZMod p), a ≠ 0 → ∀ A B : ℤ,
        (count A B H (hyperbola a) : ℝ) ≤ K * (H : ℝ)^ε * (1 + (H : ℝ)^2/p) := by
  obtain ⟨K,hK,h⟩ := squarefree_boxes V D ε hε
  refine ⟨K,hK,?_⟩
  intro p H hp hH hs a ha
  haveI : Fact p.Prime := ⟨hp⟩
  exact h p H hp.two_le hp.squarefree hH hs a (isUnit_iff_ne_zero.mpr ha)

end ModularBoxes

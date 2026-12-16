import ModularBoxes.Scales
import ModularBoxes.Divisibility

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- The consequences of the full partition available to the arithmetic argument. -/
def Parametric (r : ℕ) (s : Points) : Prop :=
  ∃ V N : ℤ[X], V.natDegree ≤ r ∧ N.natDegree ≤ r ∧
    ∀ z ∈ s, ∃ t : ℤ, param V N t = z

theorem CurvePiece.parametric {Q : Bi ℂ} {r : ℕ} {M : ℝ} {s : Points}
    (h : CurvePiece Q r M s) : Parametric r s := by
  rcases h with h | ⟨V,N,T,hv,hn,_,_,_,_,ht⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨C x.1,C x.2, by simp, by simp, ?_⟩
    intro z hz
    have := Finset.mem_singleton.mp hz
    subst z
    exact ⟨0, by simp [param]⟩
  · refine ⟨V,N,hv,hn,?_⟩
    intro z hz
    rw [ht] at hz
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp hz
    exact ⟨t,he⟩

def HasLifts (m d c H : ℕ) (R : Point → Prop) : Prop :=
  ∀ (A B : ℤ) (L : ℕ), 1 ≤ L → L ≤ H →
    ∀ s : Points, LocalHits R A B L s → Lifted m d c s

def PieceBound (r H : ℕ) (R : Point → Prop) (Z : ℝ) : Prop :=
  ∀ (A B : ℤ) (L : ℕ), 1 ≤ L → L ≤ H →
    ∀ s : Points, LocalHits R A B L s → Parametric r s → (s.card : ℝ) ≤ Z

theorem InRange.mono {U W U' W' : ℝ} {z : Point}
    (h : InRange U W z) (h₁ : U ≤ U') (h₂ : W ≤ W') : InRange U' W' z :=
  ⟨h.1.trans h₁,h.2.trans h₂⟩

theorem partition_count {H r : ℕ} {η K M Z : ℝ} {s : Points}
    {Q : Bi ℂ} {parts : Finset Points}
    (hpartition : IsPartition s parts) (hparts : (parts.card : ℝ) ≤ K * (H : ℝ) ^ η)
    (hp : ∀ u ∈ parts, CurvePiece Q r M u) (hZ : 0 ≤ Z)
    (hb : ∀ u ⊆ s, Parametric r u → (u.card : ℝ) ≤ Z) :
    (s.card : ℝ) ≤ K * (H : ℝ) ^ η * Z := by
  refine le_trans (cover_cost parts id s Z ?_ ?_) (mul_le_mul_of_nonneg_right hparts hZ)
  · intro z hz
    rw [← hpartition.2.2] at hz
    exact Finset.mem_biUnion.mp hz
  · intro u hu
    refine hb u ?_ (hp u hu).parametric
    intro z hz
    rw [← hpartition.2.2]
    exact Finset.mem_biUnion.mpr ⟨u,hu,hz⟩

/-- Only the area is restricted. The arithmetic tests may use the
    enclosing square, while the denominator retains both side lengths. -/
theorem rect_reduction (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (K : ℝ), 1 ≤ r ∧ 0 < K ∧
    ∀ (m H₁ H₂ : ℕ), 2 ≤ m → 1 ≤ H₁ → 1 ≤ H₂ → H₁ * H₂ ≤ m →
      ∀ (R : Point → Prop) (Z : ℝ), 1 ≤ Z →
      HasLifts m d c (max H₁ H₂) R → PieceBound r (max H₁ H₂) R Z →
      ∀ A B, (rectCount A B H₁ H₂ R : ℝ) ≤ K * (↑(max H₁ H₂) : ℝ) ^ ε * Z := by
  let τ := min (ε / 4) (1 / 2)
  have ht : 0 < τ := lt_min (by linarith) (by norm_num)
  have htl : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hte : 0 < ε - 2 * τ := by have : τ ≤ ε / 4 := min_le_left _ _; linarith
  obtain ⟨r,hr,heq⟩ := Lifted.rect_equation V d c hd hc (τ / 2) (by positivity)
  obtain ⟨b,hb⟩ := D r hr 1 one_pos
  obtain ⟨K,hK,hp⟩ := hb (ε - 2 * τ) hte
  refine ⟨r,9*K+1,hr,by positivity,?_⟩
  intro m H₁ H₂ hm hx hy hs R Z hZ hF hpieces A B
  let H := max H₁ H₂
  have hH : 1 ≤ H := hx.trans (le_max_left ..)
  have hHm : H ≤ m := max_le ((Nat.le_mul_of_pos_right H₁ hy).trans hs)
    ((Nat.le_mul_of_pos_left H₂ hx).trans hs)
  have hz : 0 < Z := by linarith
  by_cases h1 : H = 1
  · have hx1 : H₁ = 1 := by unfold H at h1; omega
    have hy1 : H₂ = 1 := by unfold H at h1; omega
    subst H₁ H₂
    have hu : (count A B 1 R : ℝ) ≤ 1 := by exact_mod_cast count_unit A B R
    rw [max_self,Nat.cast_one,Real.one_rpow,mul_one]
    exact hu.trans (one_le_mul_of_one_le_of_one_le (by linarith) hZ)
  have h2 : (2 : ℝ) ≤ H := by exact_mod_cast show 2 ≤ H by omega
  obtain ⟨L₁,N₁,hl₁,hl₁',hn₁,hw₁,hN₁⟩ := side_scale hx ht htl
  obtain ⟨L₂,N₂,hl₂,hl₂',hn₂,hw₂,hN₂⟩ := side_scale hy ht htl
  have hdn := area_scale hm hs ht htl hw₁ hw₂
  have hlx := hl₁'.trans (show H₁ ≤ H from le_max_left ..)
  have hly := hl₂'.trans (show H₂ ≤ H from le_max_right ..)
  have hsub (a b' : ℤ) :
      (rectCount a b' L₁ L₂ R : ℝ) ≤ K * (H : ℝ)^(ε-2*τ) * Z := by
    apply local_rect hlx hly
    intro s hlocal ht'
    obtain ⟨Q,hQ,hdeg,hq⟩ := heq m L₁ L₂ s hm (by exact_mod_cast hl₁) (by exact_mod_cast hl₂)
      (by exact_mod_cast hlx.trans hHm) (by exact_mod_cast hly.trans hHm) hdn ht'
      (hF a b' H hH le_rfl s hlocal)
    obtain ⟨parts,hpa,hpc,hu⟩ := hp H h2 Q hQ hdeg s (fun z h => by
      rw [Real.rpow_one]
      exact ⟨(ht' z h).mono (Nat.cast_le.mpr hlx) (Nat.cast_le.mpr hly),hq z h⟩)
    exact partition_count hpa hpc hu hz.le
      fun u hus => hpieces a b' H hH le_rfl u (hlocal.subset hus)
  have hN₁' : (N₁ : ℝ) ≤ 3 * (H : ℝ)^τ := hN₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (le_max_left ..)) ht.le) (by norm_num))
  have hN₂' : (N₂ : ℝ) ≤ 3 * (H : ℝ)^τ := hN₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (le_max_right ..)) ht.le) (by norm_num))
  have hH0 : 0 < (H : ℝ) := by positivity
  calc
    _ ≤ _ := tile_rect (A := A) (B := B) hl₁ hl₂ hn₁ hn₂ hsub
    _ ≤ (3 * (H : ℝ)^τ)^2 * (K * (H : ℝ)^(ε-2*τ) * Z) := by rw [sq]; gcongr
    _ = 9*K * (H : ℝ) ^ ε * Z := by
      have he : (H : ℝ) ^ τ * (H : ℝ) ^ τ * (H : ℝ) ^ (ε - 2 * τ) = (H : ℝ) ^ ε := by
        rw [← Real.rpow_add hH0,← Real.rpow_add hH0,show τ+τ+(ε-2*τ) = ε by ring]
      rw [← he]
      ring
    _ ≤ _ := by gcongr; linarith

/-- Square specialisation of the area estimate. -/
theorem box_reduction (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (K : ℝ), 1 ≤ r ∧ 0 < K ∧
    ∀ (m H : ℕ), 2 ≤ m → 1 ≤ H → H ^ 2 ≤ m → ∀ (R : Point → Prop) (Z : ℝ), 1 ≤ Z →
      HasLifts m d c H R → PieceBound r H R Z →
      ∀ A B, (count A B H R : ℝ) ≤ K * (H : ℝ) ^ ε * Z := by
  obtain ⟨r,K,hr,hK,h⟩ := rect_reduction V D d c hd hc ε hε
  refine ⟨r,K,hr,hK,?_⟩
  intro m H hm hH hs R Z hZ
  have hh := h m H H hm hH hH (by rwa [← sq]) R Z hZ
  rw [max_self] at hh
  exact hh

end ModularBoxes

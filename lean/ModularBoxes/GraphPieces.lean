import ModularBoxes.GraphLift
import ModularBoxes.GraphClusters

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {m H L d n r : ℕ}

theorem finite_params {V N : ℤ[X]} {s : Points}
    (h : ∀ z ∈ s, ∃ t, param V N t = z) :
    ∃ T : Finset ℤ, s = T.image (param V N) := by
  classical
  choose f hf using fun z : s => h z z.property
  refine ⟨Finset.univ.image f,?_⟩
  ext z
  constructor
  · intro hz
    exact Finset.mem_image.mpr ⟨f ⟨z,hz⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf _⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hf]
    exact z.property

theorem graph_vertical {A B : ℤ} {f : (ZMod m)[X]} {s : Points} {V N : ℤ[X]}
    (hL : L ≤ m) (hv : V.natDegree = 0) (hs : LocalHits (polyGraph f) A B L s)
    (h : ∀ z ∈ s, ∃ t, param V N t = z) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxy : x.1 = y.1 := by
    obtain ⟨t,rfl⟩ := h x hx
    obtain ⟨t',rfl⟩ := h y hy
    rw [eq_C_of_natDegree_eq_zero hv]
    simp [param]
  apply Prod.ext hxy
  obtain ⟨⟨_,_,h₁,h₂⟩,h₃⟩ := hs x hx
  obtain ⟨⟨_,_,h₄,h₅⟩,h₆⟩ := hs y hy
  apply close_eq h₁ h₂ h₄ h₅ hL
  simp only [polyGraph,Int.cast_add,hxy] at h₃ h₆
  exact add_right_cancel (h₃.trans h₆.symm)

theorem graph_piece (hm : 2 ≤ m) (hd : 2 ≤ d) (hH : 1 ≤ H) (hHm : H ≤ m)
    (hr : 1 ≤ r) (hn : 0 < n) (hnm : n ∣ m) (ht : n = m ∨ H^d < n)
    {f : (ZMod m)[X]} (hf : f.natDegree = d) (hc : IsUnit f.leadingCoeff) :
    PieceBound r H (polyGraph f) (graphCost d m H r n) := by
  haveI : NeZero m := ⟨by omega⟩
  intro A B L _ hl s hs hp
  obtain ⟨V,N,hv,hw,h⟩ := hp
  by_cases hv₀ : V.natDegree = 0
  · apply le_trans _ (graphCost_ge_one (by omega) hH hr m n)
    exact_mod_cast graph_vertical (hl.trans hHm) hv₀ hs h
  obtain ⟨T,rfl⟩ := finite_params h
  have hT (t) (ht : t ∈ T) := hs (param V N t) (Finset.mem_image_of_mem _ ht)
  have hx : ∀ t ∈ T, (V.eval t).natAbs ≤ H := by
    intro t ht
    have h := (hT t ht).1
    simp only [InBox,param] at h
    omega
  have hy : ∀ t ∈ T, (N.eval t).natAbs ≤ H := by
    intro t ht
    have h := (hT t ht).1
    simp only [InBox,param] at h
    omega
  refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
  by_cases h₁ : d ≤ V.natDegree
  · exact high_params (by omega) (by omega) hH V h₁ hv T hx
  by_cases h₂ : d ≤ N.natDegree
  · exact high_params (by omega) (by omega) hH N h₂ hw T hy
  let g := graphPoly f A B
  have hg : g.natDegree = d := by rw [show g = graphPoly f A B from rfl,degree_graphPoly,hf]
  have hu : n.Coprime g.leadingCoeff.natAbs :=
    Nat.Coprime.of_dvd_left hnm (unit_graphPoly (by omega) hc A B)
  refine low_params (by omega) (by omega) hH hn ht (V := V) (N := N)
    (by omega) (by omega) hv (by omega) hg hu T ?_ hx
  intro t ht
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hnm)
    (graph_divides (z := param V N t) (hT t ht).2)

end ModularBoxes

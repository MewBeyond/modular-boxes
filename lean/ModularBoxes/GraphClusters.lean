import ModularBoxes.GraphRadii

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {d m n H r : ℕ}

/-- Cancellation is legitimate because the leading coefficient of the
    input graph is a unit modulo the original modulus. -/
theorem rescaled_size (hn : 0 < n) (hd : 0 < d)
    {V G : ℤ[X]} (hv : 0 < V.natDegree)
    (hg : G.natDegree = d * V.natDegree)
    {c : ℤ} (hc : n.Coprime c.natAbs) (hl : G.leadingCoeff = c*V.leadingCoeff^d) :
    n ≤ (V.leadingCoeff.natAbs * clusterMod n G ^ V.natDegree)^d := by
  have h₁ := cluster_dvd hn G (hg.symm ▸ Nat.mul_pos hd hv)
  rw [hl,hg,Int.natAbs_mul,Int.natAbs_pow,mul_assoc,
    mul_comm d V.natDegree,pow_mul,← mul_pow] at h₁
  have hV : V ≠ 0 := by intro he; simp [he] at hv
  have h₂ := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hV)
  have h₃ := clusterMod_pos n G
  exact Nat.le_of_dvd (by positivity) (hc.dvd_of_dvd_mul_left h₁)

theorem small_params (hm : 0 < m) (hd : 0 < d) (hH : 1 ≤ H)
    (hn : 0 < n) (ht : n = m ∨ H ^ d < n)
    {V G : ℤ[X]} (hv : 0 < V.natDegree) (hu : V.natDegree < d) (hr : V.natDegree ≤ r)
    (hg : G.natDegree = d * V.natDegree)
    {c : ℤ} (hc : n.Coprime c.natAbs) (hl : G.leadingCoeff = c*V.leadingCoeff^d)
    (s : Finset ℤ) (h : ∀ x ∈ s, (n : ℤ) ∣ G.eval x)
    (h' : ∀ x ∈ s, (V.eval x).natAbs ≤ H) :
    (s.card : ℝ) ≤ graphCost d m H r n := by
  let M := clusterMod n G
  let f := fun x : ℤ => (x : ZMod M)
  have ht' : 0 < G.natDegree := hg.symm ▸ Nat.mul_pos hd hv
  have hb := rescaled_size hn hd hv hg hc hl
  have hR := scale_nonneg d m H
  have hclasses : (s.image f).card ≤ (d*d)^n.primeFactors.card :=
    (cluster_classes n G ht' s h).trans
      (Nat.pow_le_pow_left (hg.le.trans (Nat.mul_le_mul_left d hu.le)) _)
  unfold graphCost
  refine (real_cover s (s.image f) (fun x a => f x = a)
    ((r : ℝ)*(5*graphScale d m H)) ?_ ?_).trans ?_
  · intro x hx
    exact ⟨f x,Finset.mem_image_of_mem _ hx,rfl⟩
  · intro a _
    refine (arch_class V hv _ (clusterMod_pos n G) a
      (fun _ hx => (Finset.mem_filter.mp hx).2) (scale_ge_one d m hH) ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
    intro x hx
    exact (Nat.cast_le.mpr (h' x (Finset.mem_filter.mp hx).1)).trans
      (small_degree_room hm hd hH hv ht hb)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hclasses

theorem low_params (hm : 0 < m) (hd : 0 < d) (hH : 1 ≤ H)
    (hn : 0 < n) (ht : n = m ∨ H ^ d < n)
    {V N g : ℤ[X]} (hv : 0 < V.natDegree) (hu : V.natDegree < d) (hr : V.natDegree ≤ r)
    (hw : N.natDegree < d) (hg : g.natDegree = d)
    (hc : n.Coprime g.leadingCoeff.natAbs)
    (s : Finset ℤ) (h : ∀ x ∈ s, (n : ℤ) ∣ N.eval x + g.eval (V.eval x))
    (h' : ∀ x ∈ s, (V.eval x).natAbs ≤ H) :
    (s.card : ℝ) ≤ graphCost d m H r n := by
  have hdeg : N.natDegree < (g.comp V).natDegree := by
    rw [natDegree_comp,hg]
    exact hw.trans_le (Nat.le_mul_of_pos_right d hv)
  apply small_params hm hd hH hn ht hv hu hr (G := g.comp V + N) _ hc _ s _ h'
  · rw [natDegree_add_eq_left_of_natDegree_lt hdeg,natDegree_comp,hg]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hdeg),
      leadingCoeff_comp hv.ne',hg]
  · intro x hx
    rw [eval_add,eval_comp,add_comm]
    exact h x hx

end ModularBoxes

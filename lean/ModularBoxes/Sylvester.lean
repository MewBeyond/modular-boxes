import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
open Polynomial
open scoped BigOperators

namespace ModularBoxes

/- The two blocks have the same width. Padding the second polynomial
   allows its degree to drop on reduction, including in small characteristic. -/
abbrev Idx (d : ℕ) := Fin d ⊕ Fin d

variable {K L : Type} [CommRing K] [CommRing L] {d : ℕ}

def linPoly (x : Fin d → K) : K[X] := ∑ i, C (x i) * X ^ i.val

theorem linPoly_coeff (x : Fin d → K) (i : Fin d) :
    (linPoly x).coeff i.val = x i := by
  simp [linPoly,finset_sum_coeff,Fin.val_inj]

theorem linPoly_lt [Nontrivial K] (hd : 0 < d) (x : Fin d → K) : (linPoly x).natDegree < d := by
  refine lt_of_le_of_lt (b := d-1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

def syl (d : ℕ) (f g : K[X]) : Matrix (Idx d) (Idx d) K :=
  Matrix.of fun i j => (Sum.elim (fun t : Fin d => X ^ t.val * f)
    (fun t : Fin d => X ^ t.val * g) j).coeff (finSumFinEquiv i).val

theorem map_syl (φ : K →+* L) (f g : K[X]) :
    φ ((syl d f g).det) = (syl d (f.map φ) (g.map φ)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases j <;> simp [syl,coeff_X_pow_mul',coeff_map] <;> split <;> simp

theorem syl_lin (x : Idx d → K) (f g : K[X]) (i : Idx d) :
    (syl d f g).mulVec x i =
      (linPoly (x ∘ Sum.inl) * f + linPoly (x ∘ Sum.inr) * g).coeff (finSumFinEquiv i).val := by
  simp only [syl,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,linPoly,Finset.sum_mul,coeff_add,finset_sum_coeff,
    mul_assoc,coeff_C_mul,Function.comp_apply]
  simp [mul_comm]

theorem syl_identity [Nontrivial K] (hd : 0 < d) {f g w : K[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hw : w.natDegree < d+d)
    {x : Idx d → K} (hx : (syl d f g).mulVec x =
      fun i => w.coeff (finSumFinEquiv i).val) :
    linPoly (x ∘ Sum.inl) * f + linPoly (x ∘ Sum.inr) * g = w := by
  ext n
  by_cases hn : n < d+d
  · let j : Fin (d+d) := ⟨n,hn⟩
    have h := congrFun hx (finSumFinEquiv.symm j)
    rw [syl_lin] at h
    simpa only [Equiv.apply_symm_apply,j] using h
  · rw [coeff_eq_zero_of_natDegree_lt _,coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hw
      (le_of_not_gt hn))]
    refine lt_of_lt_of_le ((natDegree_add_le ..).trans_lt (max_lt ?_ ?_)) (le_of_not_gt hn)
    · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (linPoly_lt hd _) hf)
    · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (linPoly_lt hd _) hg)

variable {F : Type} [Field F]

theorem syl_nonzero (hd : 0 < d) {f g : F[X]} (hf : f.natDegree = d)
    (hg : g.natDegree ≤ d) (hc : IsCoprime f g) : (syl d f g).det ≠ 0 := by
  intro h
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht := syl_identity hd hf.le hg (w := 0) (by simp; omega) (x := x)
    (by rw [h0]; ext; simp)
  have hb : linPoly (x ∘ Sum.inr) = 0 := by
    by_contra hne
    have hdiv : f ∣ linPoly (x ∘ Sum.inr) := by
      apply hc.dvd_of_dvd_mul_right
      rw [eq_neg_of_add_eq_zero_right ht]
      exact dvd_neg.mpr (dvd_mul_left ..)
    exact (linPoly_lt hd _).not_ge (hf ▸ natDegree_le_of_dvd hdiv hne)
  rw [hb,zero_mul,add_zero] at ht
  have hn : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hf; omega
  have ha := (mul_eq_zero.mp ht).resolve_right hn
  apply hx
  funext i
  cases i with
  | inl j => simpa only [ha,coeff_zero,Function.comp_apply,Pi.zero_apply]
      using (linPoly_coeff (x ∘ Sum.inl) j).symm
  | inr j => simpa only [hb,coeff_zero,Function.comp_apply,Pi.zero_apply]
      using (linPoly_coeff (x ∘ Sum.inr) j).symm

theorem syl_zero (hd : 0 < d) {f g : F[X]} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (a : F) (ha : f.eval a = 0) (hb : g.eval a = 0) :
    (syl d f g).det = 0 := by
  by_contra hn
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    (fun i => (1 : F[X]).coeff (finSumFinEquiv i).val)
  have he := syl_identity hd hf hg (w := 1) (by simp; omega) hx
  have ht := congrArg (eval a) he
  simp [ha,hb] at ht

end ModularBoxes

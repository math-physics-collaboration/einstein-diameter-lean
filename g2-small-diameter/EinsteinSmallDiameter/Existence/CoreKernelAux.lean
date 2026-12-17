import EinsteinSmallDiameter.Existence.CoreProduct
import EinsteinSmallDiameter.Existence.CoreSteps

/-!
# Helpers for the pointwise lemmas of `CoreKernel.lean`

`frame_phiN` (the adapted frame of `φ_N` pulls `φ_N` back to `φ₀`), the `Alt 3` lemma
`eq_zero_of_basis_components` (a 3-form on `ℝ⁷` vanishing on all triples of the basis
`Xᵢ`, `ι e_j` is zero) and the evaluation formulas of the slices.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreKernelAux
open Construction CoreProduct

variable (Y : CoreY)

theorem frame_phiN (p : E3 × Y.ah.Y) :
    pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (phiN Y p) = G2.phi0 := by
  have h := frame_spec (phiN_positive Y p)
  set F := frame (phiN Y p)
  have : pullAlt ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (phiN Y p) =
      pullAlt ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (pullAlt (F : E7 →L[ℝ] E7) stdPhi) := by
    exact congrArg _ h
  rw [this, ← pullAlt_comp]
  have : ((F : E7 →L[ℝ] E7)).comp ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
    ext v; simp
  rw [this, stdPhi_eq_phi0]; rfl

theorem swap12_kernelAux (w : Alt 3) (x y z : E7) : w ![x, y, z] = - w ![x, z, y] := by
  have := w.toAlternatingMap.map_swap (v := ![x, y, z]) (i := 1) (j := 2) (by decide)
  have e : (![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2) = ![x, z, y] := by
    funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [e] at this
  exact (neg_eq_iff_eq_neg.mp this.symm) ▸ rfl

theorem swap01_kernelAux (w : Alt 3) (x y z : E7) : w ![x, y, z] = - w ![y, x, z] := by
  have := w.toAlternatingMap.map_swap (v := ![x, y, z]) (i := 0) (j := 1) (by decide)
  have e : (![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1) = ![y, x, z] := by
    funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [e] at this
  exact (neg_eq_iff_eq_neg.mp this.symm) ▸ rfl

theorem comp3_apply (w : Alt 3) (u v z : E4) :
    w.compContinuousLinearMap incYL ![u, v, z] = w ![incYL u, incYL v, incYL z] := by
  show w (fun i => incYL (![u, v, z] i)) = _
  congr 1; funext k; fin_cases k <;> rfl

theorem cur2_apply (w : Alt 3) (a : E7) (u v : E4) :
    (w.curryLeft a : Alt 2).compContinuousLinearMap incYL ![u, v] = w ![a, incYL u, incYL v] := by
  show (w.curryLeft a) (fun i => incYL (![u, v] i)) = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1; funext k; fin_cases k <;> rfl

theorem cur1_apply (w : Alt 3) (a b : E7) (u : E4) :
    ((w.curryLeft a : Alt 2).curryLeft b : Alt 1).compContinuousLinearMap incYL ![u] =
      w ![a, b, incYL u] := by
  show ((w.curryLeft a).curryLeft b) (fun i => incYL (![u] i)) = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1; funext k; fin_cases k <;> rfl

theorem eq_zero_of_basis_components (w : Alt 3) (hA : w ![Xv 0, Xv 1, Xv 2] = 0)
    (hB' : ∀ i j (v : E4), w ![Xv i, Xv j, incYL v] = 0)
    (hN' : ∀ i (v z : E4), w ![Xv i, incYL v, incYL z] = 0)
    (hC' : ∀ (u v z : E4), w ![incYL u, incYL v, incYL z] = 0) : w = 0 := by
  let B4 : Module.Basis (Module.Free.ChooseBasisIndex ℝ E4) ℝ E4 := Module.Free.chooseBasis ℝ E4
  let b : Module.Basis (Fin 3 ⊕ Module.Free.ChooseBasisIndex ℝ E4) ℝ E7 :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod B4).map
      (e37 : (E3 × E4) ≃L[ℝ] E7).toLinearEquiv
  have bl : ∀ i, b (Sum.inl i) = Xv i := by
    intro i
    have h : (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod B4) (Sum.inl i)) =
        (EuclideanSpace.single i 1, 0) := by
      refine Prod.ext ?_ ?_
      · rw [Module.Basis.prod_apply_inl_fst]; simp
      · rw [Module.Basis.prod_apply_inl_snd]
    rw [show b (Sum.inl i) = _ from Module.Basis.map_apply _ _ _, h]; rfl
  have br : ∀ j, b (Sum.inr j) = incYL (B4 j) := by
    intro j
    have h : (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod B4) (Sum.inr j)) =
        (0, B4 j) := by
      refine Prod.ext ?_ ?_
      · rw [Module.Basis.prod_apply_inr_fst]
      · rw [Module.Basis.prod_apply_inr_snd]
    rw [show b (Sum.inr j) = _ from Module.Basis.map_apply _ _ _, h]; rfl
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating b ?_
  intro v hv
  have hf : (fun i => b (v i)) = ![b (v 0), b (v 1), b (v 2)] := by
    funext k; fin_cases k <;> rfl
  show w (fun i => b (v i)) = 0
  rw [hf]
  rcases h0 : v 0 with i | a <;> rcases h1 : v 1 with j | c <;> rcases h2 : v 2 with k | d
  · -- case: all three indices in the first summand
    have key : ∀ m, v m = Sum.inl (![i, j, k] m) := by
      intro m; fin_cases m <;> simp [h0, h1, h2]
    have hinj : Function.Injective ![i, j, k] := by
      intro m n hmn
      apply hv
      rw [key, key, hmn]
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    have hp := w.toAlternatingMap.map_perm (fun m => Xv m) σ
    have e1 : (fun m => Xv m) = ![Xv 0, Xv 1, Xv 2] := by
      funext m; fin_cases m <;> rfl
    have e2 : (fun m => Xv m) ∘ σ = ![Xv i, Xv j, Xv k] := by
      funext m; fin_cases m <;> rfl
    rw [e2, e1] at hp
    simp only [bl, br]
    have hA' : w.toAlternatingMap ![Xv 0, Xv 1, Xv 2] = 0 := hA
    rw [hA'] at hp
    simpa using hp
  · simp only [bl, br]; exact hB' _ _ _
  · simp only [bl, br]
    linarith [swap12_kernelAux w (Xv i) (incYL (B4 c)) (Xv k), hB' i k (B4 c)]
  · simp only [bl, br]; exact hN' _ _ _
  · simp only [bl, br]
    linarith [swap01_kernelAux w (incYL (B4 a)) (Xv j) (Xv k), swap12_kernelAux w (Xv j) (incYL (B4 a)) (Xv k),
      hB' j k (B4 a)]
  · simp only [bl, br]
    linarith [swap01_kernelAux w (incYL (B4 a)) (Xv j) (incYL (B4 d)), hN' j (B4 a) (B4 d)]
  · simp only [br, bl]
    linarith [swap12_kernelAux w (incYL (B4 a)) (incYL (B4 c)) (Xv k), swap01_kernelAux w (incYL (B4 a)) (Xv k) (incYL (B4 c)),
      hN' k (B4 a) (B4 c)]
  · simp only [bl, br]; exact hC' _ _ _


end CoreKernelAux
end Existence
end EinsteinSmallDiameter

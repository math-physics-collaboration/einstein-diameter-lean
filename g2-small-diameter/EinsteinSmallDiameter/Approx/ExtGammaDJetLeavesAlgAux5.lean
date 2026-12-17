import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux3
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux4

/-!
# DJ-4 helpers, part 5: assembly of `mainD_eq_mainR`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AlgAux5

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux AlgAux1 AlgAux2 AlgAux3 AlgAux4

theorem wedge_sum_left {k l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (NX [⋀^Fin k]→L[ℝ] ℝ))
    (B : NX [⋀^Fin l]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.wedge (∑ i ∈ s, f i) B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ) =
      ∑ i ∈ s, (ContinuousAlternatingMap.wedge (f i) B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ) :=
  map_sum (AddMonoidHom.mk' (fun x : NX [⋀^Fin k]→L[ℝ] ℝ =>
    (ContinuousAlternatingMap.wedge x B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ))
    (fun x y => ContinuousAlternatingMap.wedge_add_left _ _ _)) f s

theorem wedge_neg_left' {k l : ℕ} (x : NX [⋀^Fin k]→L[ℝ] ℝ) (B : NX [⋀^Fin l]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.wedge (-x) B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ) =
      -(ContinuousAlternatingMap.wedge x B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ) := by
  have h : -x = (-1 : ℝ) • x := by ext v; simp
  have h2 : (-(ContinuousAlternatingMap.wedge x B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ)) =
      (-1 : ℝ) • (ContinuousAlternatingMap.wedge x B : NX [⋀^Fin (k + l)]→L[ℝ] ℝ) := by
    ext v; simp
  rw [h, h2]
  exact ContinuousAlternatingMap.wedge_smul_left (-1 : ℝ) x B

theorem form2_add (P : Params) (Fm : Fam) (n₀ : E3) (c c' : Fin 6 → Fin 6 → NX → ℝ) (ξ : NX) :
    form2 P Fm n₀ (fun i j η => c i j η + c' i j η) ξ = form2 P Fm n₀ c ξ + form2 P Fm n₀ c' ξ := by
  unfold form2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_add, add_smul]

theorem form2_zero (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    form2 P Fm n₀ (fun _ _ _ => 0) ξ = 0 := by
  simp [form2]

theorem form2_sum (P : Params) (Fm : Fam) (n₀ : E3) (s : Finset Fam) (c : Fam → Fin 6 → Fin 6 → NX → ℝ)
    (ξ : NX) :
    form2 P Fm n₀ (fun i j η => ∑ F ∈ s, c F i j η) ξ = ∑ F ∈ s, form2 P Fm n₀ (c F) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using form2_zero P Fm n₀ ξ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [form2_add, ih]

theorem dict_cov' (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (F : Fam) :
    stdPull P Fm n₀ (BulkTorsion.dhS (uF P Fm n₀ F ξ)) ξ = ExtJet.ofS (fderiv ℝ (hRegChart P Fm F n₀) ξ) :=
  dict_cov P Fm n₀ ξ _

theorem part2 (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 1) (l := 3)
      (∑ F' ∈ Curv.CM.S4.erase F, ExtJet.ofS (fderiv ℝ (hRegChart P Fm F' n₀) ξ)) (Vp P Fm n₀ F ξ) :
        NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) =
      ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (Pa P Fm n₀ F ξ) (chiP P Fm n₀ F ξ) :
        NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) +
      ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (stdPull P Fm n₀ (BulkTorsion.starS (fidx F) (uF P Fm n₀ F ξ)) ξ) (Jp P Fm n₀ ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) := by
  have h := congrArg (fun S => stdPull P Fm n₀ S ξ) (std_core (fun F => uF P Fm n₀ F ξ))
  simp only [stdPull_sum, stdPull_add] at h
  have hw13 : ∀ (x : Existence.Alt 1) (y : Existence.Alt 3),
      stdPull P Fm n₀ (BulkTorsion.w13 x y) ξ = ContinuousAlternatingMap.wedge (stdPull P Fm n₀ x ξ) (stdPull P Fm n₀ y ξ) :=
    fun x y => stdPull_wedge P Fm n₀ ξ x y
  have hw22 : ∀ (x y : Existence.Alt 2),
      stdPull P Fm n₀ (BulkTorsion.w22 x y) ξ = ContinuousAlternatingMap.wedge (stdPull P Fm n₀ x ξ) (stdPull P Fm n₀ y ξ) :=
    fun x y => stdPull_wedge P Fm n₀ ξ x y
  simp only [hw13, hw22, stdPull_sum, dict_cov', dict_V, dict_J0] at h
  exact h

theorem mainD_eq_mainR' (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) :
    mainD P Fm a b n₀ ξ = mainR P Fm a b n₀ ξ := by
  have hdec : ∀ i j : Fin 6, ∀ η : NX, frameCoef P Fm a b i j (psiHat P Fm n₀ η) =
      baseCoef P a b i j (psiHat P Fm n₀ η) + ownCoef P Fm i j (psiHat P Fm n₀ η) +
        ∑ F ∈ Curv.CM.S4.erase Fm, otherCoef P F i j (psiHat P Fm n₀ η) :=
    fun i j η => CoefAux1f.frameCoef_decomp P Fm a b i j _
  have hf : form2 P Fm n₀ (fun i j η => frameCoef P Fm a b i j (psiHat P Fm n₀ η)) ξ =
      form2 P Fm n₀ (fun i j η => baseCoef P a b i j (psiHat P Fm n₀ η)) ξ +
        form2 P Fm n₀ (fun i j η => ownCoef P Fm i j (psiHat P Fm n₀ η)) ξ +
        ∑ F ∈ Curv.CM.S4.erase Fm,
          form2 P Fm n₀ (fun i j η => otherCoef P F i j (psiHat P Fm n₀ η)) ξ := by
    rw [← form2_sum, ← form2_add, ← form2_add]
    simp only [hdec]
  have hS : ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (stdPull P Fm n₀ (BulkTorsion.starS (fidx F) (uF P Fm n₀ F ξ)) ξ) (Jp P Fm n₀ ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (stdPull P Fm n₀ (BulkTorsion.starS (fidx Fm) (uF P Fm n₀ Fm ξ)) ξ) (Jp P Fm n₀ ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) +
      ∑ F ∈ Curv.CM.S4.erase Fm, (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (stdPull P Fm n₀ (BulkTorsion.starS (fidx F) (uF P Fm n₀ F ξ)) ξ) (Jp P Fm n₀ ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) :=
    (Finset.add_sum_erase _ _ (mem_S4 Fm)).symm
  unfold mainD mainR
  rw [part2 P Fm n₀ ξ, hS]
  unfold Rb Ro Rf
  rw [hf]
  simp only [Finset.sum_add_distrib, ContinuousAlternatingMap.wedge_add_left, wedge_sum_left,
    sub_eq_add_neg, wedge_neg_left', ContinuousAlternatingMap.wedge_add_left]
  abel

end AlgAux5
end DJet
end Approx
end EinsteinSmallDiameter

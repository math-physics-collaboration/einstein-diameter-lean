import EinsteinSmallDiameter.Approx.ReducedFarAlg

/-!
# Standard-frame algebra for `red_far`, part 2: `𝖲 k_a`
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion G2

/-- Matrix of `𝖲 = −1 + (7/3)π₁ + 2π₇` on the seven forms: `𝖲 k_a = Σ_b S_ab k_b`. -/
noncomputable def s8cS : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-2/3, 1/3, -1/3, -1/3, -1/3, -1/3, -1/3;
     1/3, -2/3, -1/3, -1/3, -1/3, -1/3, -1/3;
     -1/3, -1/3, -2/3, 1/3, 1/3, 1/3, 1/3;
     -1/3, -1/3, 1/3, -2/3, 1/3, 1/3, 1/3;
     -1/3, -1/3, 1/3, 1/3, -2/3, 1/3, 1/3;
     -1/3, -1/3, 1/3, 1/3, 1/3, -2/3, 1/3;
     -1/3, -1/3, 1/3, 1/3, 1/3, 1/3, -2/3]

theorem s8c_hphi : phi0 = -e3s 0 1 6 - e3s 0 2 4 + e3s 0 3 5 + e3s 1 2 3 + e3s 1 4 5 + e3s 3 4 6 + e3s 2 5 6 := by
  rw [← stdPhi_eq_phi0]; exact stdPhi_eq_e3s

theorem s8c_opS_0 : opS (s8cK 0) = ∑ b, s8cS 0 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_1 : opS (s8cK 1) = ∑ b, s8cS 1 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_2 : opS (s8cK 2) = ∑ b, s8cS 2 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_3 : opS (s8cK 3) = ∑ b, s8cS 3 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_4 : opS (s8cK 4) = ∑ b, s8cS 4 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_5 : opS (s8cK 5) = ∑ b, s8cS 5 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS_6 : opS (s8cK 6) = ∑ b, s8cS 6 b • s8cK b := by
  unfold opS pi1 pi7
  simp only [Fin.sum_univ_seven, CoreStep3Aux.inner_phi0_expand, CoreStep3Aux.inner_iota0_expand,
    CoreStep3Aux.inner_iota1_expand, CoreStep3Aux.inner_iota2_expand, CoreStep3Aux.inner_iota3_expand,
    CoreStep3Aux.inner_iota4_expand, CoreStep3Aux.inner_iota5_expand, CoreStep3Aux.inner_iota6_expand]
  simp only [s8cK, s8cS]
  norm_num [bt_e3s_ev, E7.coord_e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [s8c_hphi]
  push_cast
  module

theorem s8c_opS (a : Fin 7) : opS (s8cK a) = ∑ b, s8cS a b • s8cK b := by
  fin_cases a
  · exact s8c_opS_0
  · exact s8c_opS_1
  · exact s8c_opS_2
  · exact s8c_opS_3
  · exact s8c_opS_4
  · exact s8c_opS_5
  · exact s8c_opS_6

end Approx
end EinsteinSmallDiameter

module

public import SemialgMoments.K.Special
public import SemialgMoments.New.MassExtraMain
public import SemialgMoments.New.MassDisc
public import SemialgMoments.New.VolTameMain
public import SemialgMoments.New.WeightsMain

/-!
# Index of the results of the paper, with its numbering

Every name `SemialgMoments.Paper.x_i_j` is the result `i.j` of the paper in `paper/`. The statements
and their documentation are at the original declarations.

Conditional: `thm_7_2_remark_e` has the prime number theorem as a hypothesis (it is a remark in the
paper). Everything else is unconditional. Not formalised: Remark 9.6.
-/

@[expose] public section

namespace SemialgMoments.Paper


/-! ## Semialgebraic pairs over a real closed field `k ⊆ ℝ` -/

alias thm_1_2 := SemialgMoments.K.thm_1_2
alias cor_1_3 := SemialgMoments.Main.cor_1_3
alias cor_1_3_set := SemialgMoments.Main.cor_1_3'
alias cor_1_3_field := SemialgMoments.K.cor_1_3
alias thm_1_4 := SemialgMoments.K.thm_1_4
alias prop_1_5_i := SemialgMoments.K.prop_1_5
alias prop_1_5_ii := SemialgMoments.K.prop_1_5'
alias thm_1_6 := SemialgMoments.K.thm_1_6
alias thm_1_6_realAlg := SemialgMoments.K.thm_1_6_realAlg
alias cor_1_7_i := SemialgMoments.MassExtra.cor_1_7_i
alias cor_1_7_i_catalan := SemialgMoments.MassExtra.cor_1_7_i_catalan
alias cor_1_7_i_centralBinom := SemialgMoments.MassExtra.cor_1_7_i_centralBinom
alias cor_1_7_ii := SemialgMoments.MassExtra.cor_1_7_ii
alias cor_1_7_semicircle := SemialgMoments.MassExtra.not_semicircle_affine
alias cor_1_7_arcsine := SemialgMoments.MassExtra.not_arcsine_affine
alias cor_1_7_marchenkoPastur := SemialgMoments.MassExtra.not_marchenkoPastur
alias thm_1_8_i := SemialgMoments.K.thm_1_8
alias thm_1_8_ii := SemialgMoments.K.thm_1_8'

/-! ## Polynomials, matrices, factorial moments -/

alias thm_1_9_i := SemialgMoments.Main.thm_1_9_i
alias thm_1_9_ii := SemialgMoments.Main.thm_1_9_ii
alias thm_1_9_iii := SemialgMoments.MassExtra.thm_1_9_iii
alias cor_1_10 := SemialgMoments.MassExtra.cor_1_10
alias thm_1_11_i := SemialgMoments.Main.thm_1_11_i
alias thm_1_11_ii_const := SemialgMoments.Main.thm_1_11_ii
alias thm_1_11_ii := SemialgMoments.Main.thm_1_11_ii'
alias thm_1_12 := SemialgMoments.Main.thm_1_12
alias thm_1_12_blocks := SemialgMoments.Main.thm_1_12_blocks
alias thm_1_13 := SemialgMoments.MassExtra.thm_1_13
alias cor_1_14 := SemialgMoments.Main.cor_1_14

/-! ## Section 7 -/

alias thm_7_2 := SemialgMoments.MassExtra.thm_7_2
alias thm_7_2_limsup := SemialgMoments.MassExtra.thm_7_2_limsup_four
alias thm_7_2_remark_e := SemialgMoments.MassExtra.thm_7_2_limsup_exp
alias prop_7_3 := SemialgMoments.Main.prop_7_3
alias thm_7_4 := SemialgMoments.MassExtra.thm_7_4
alias thm_7_4_remark := SemialgMoments.MassExtra.remark_7_4
alias thm_7_5 := SemialgMoments.Main.thm_7_5

/-! ## Section 9: weights -/

alias thm_9_1 := SemialgMoments.WeightsMain.thm_9_1
alias cor_9_2 := SemialgMoments.WeightsMain.cor_9_2
alias cor_9_3 := SemialgMoments.WeightsMain.cor_9_3
alias thm_9_4_i := SemialgMoments.WeightsMain.thm_9_4_i
alias thm_9_4_i_ae := SemialgMoments.WeightsMain.thm_9_4_i_ae
alias thm_9_4_i_algInd := SemialgMoments.WeightsMain.thm_9_4_i_algInd
alias thm_9_4_ii := SemialgMoments.WeightsMain.thm_9_4_ii
alias lem_9_5 := SemialgMoments.WeightsMain.lem_9_5
alias lem_9_5_last := SemialgMoments.WeightsMain.lem_9_5'
alias thm_9_7_i := SemialgMoments.WeightsMain.thm_9_7
alias thm_9_7_ii := SemialgMoments.WeightsMain.thm_9_7'
alias thm_9_7_const := SemialgMoments.WeightsMain.thm_9_7_const
alias ex_9_8 := SemialgMoments.WeightsMain.ex_9_8

/-! ## Section 10: limits of the method -/

alias prop_10_1 := SemialgMoments.Main.prop_10_1
alias prop_10_2_weak := SemialgMoments.family_interior
alias prop_10_2_algebraic := SemialgMoments.family_algebraic
alias prop_10_2 := SemialgMoments.family_ae'
alias lem_10_3 := SemialgMoments.lemma_10_1'
alias thm_10_4 := SemialgMoments.theorem_disc_general

end SemialgMoments.Paper

end

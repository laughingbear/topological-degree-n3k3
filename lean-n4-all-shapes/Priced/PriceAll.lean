import Priced.Pr0
import Priced.Pr1
import Priced.Pr2
import Priced.Pr3
import Priced.Pr4
import Priced.Pr5
import Priced.Pr6
import Priced.Pr7
import Priced.Pr8
import Priced.Pr9
import Priced.Pr10
import Priced.Pr11
import Priced.Pr12
import Priced.Pr13
import Priced.Pr14
import Priced.Pr15
import Priced.Pr16
import Priced.Pr17
import Priced.Pr18
import Priced.Pr19
import Priced.Pr20
import Priced.Pr21
import Priced.Pr22
import Priced.Pr23
import Priced.Pr24
import Priced.Pr25
import Priced.Pr26
import Priced.Pr27
import Priced.Pr28
import Priced.Pr29
import Priced.Pr30
import Priced.Pr31
import Priced.Pr32
import Priced.Pr33
import Priced.Pr34
import Priced.Pr35
import Priced.Pr36
import Priced.Pr37
import Priced.Pr38
import Priced.Pr39
import Priced.Pr40
import Priced.Pr41
import Priced.Pr42
import Priced.Pr43
import Priced.Pr44
import Priced.Pr45
import Priced.Pr46
import Priced.Pr47
import Priced.Pr48
import Priced.Pr49
import Priced.Pr50
import Priced.Pr51
import Priced.Pr52
import Priced.Pr53
import Priced.Pr54
import Priced.Pr55
import Priced.Pr56
import Priced.Pr57
import Priced.Pr58
import Priced.Pr59
import Priced.Pr60
import Priced.Pr61
import Priced.Pr62
import Priced.Pr63
import Priced.Pr64
import Priced.Pr65
import Priced.Pr66
import Priced.Pr67
import Priced.Pr68
import Priced.Pr69
import Priced.Pr70
import Priced.Pr71
import Priced.Pr72
import Priced.Pr73
import Priced.Pr74
import Priced.Pr75
import Priced.Pr76
import Priced.Pr77
import Priced.Pr78
import Priced.Pr79
import Priced.Pr80
import Priced.Pr81
import Priced.Pr82
import Priced.Pr83
import Priced.Pr84
import Priced.Pr85
import Priced.Pr86
import Priced.Pr87
import Priced.Pr88
import Priced.Pr89
import Priced.Pr90
import Priced.Pr91
import Priced.Pr92
import Priced.Pr93
import Priced.Pr94
import Priced.Pr95
import Priced.Pr96
import Priced.Pr97
import Priced.Pr98
import Priced.Pr99
import Priced.Pr100
import Priced.Pr101
import Priced.Pr102
import Priced.Pr103
import Priced.Pr104
import Priced.Pr105
import Priced.Pr106
import Priced.Pr107
import Priced.Pr108
import Priced.Pr109
import Priced.Pr110
import Priced.Pr111
import Priced.Pr112
import Priced.Pr113
import Priced.Pr114
import Priced.Pr115
import Priced.Pr116
import Priced.Pr117
import Priced.Pr118
import Priced.Pr119
import Priced.Pr120
import Priced.Pr121
import Priced.Pr122
import Priced.Pr123
import Priced.Pr124
import Priced.Pr125
import Priced.Pr126
import Priced.Pr127
import Priced.Pr128
import Priced.Pr129
import Priced.Pr130
import Priced.Pr131
import Priced.Pr132
import Priced.Pr133
import Priced.Pr134
import Priced.Pr135
import Priced.Pr136
import Priced.Pr137
import Priced.Pr138
import Priced.Pr139
import Priced.Pr140
import Priced.Pr141
import Priced.Pr142
import Priced.Pr143
import Priced.Pr144
import Priced.Pr145
import Priced.Pr146
import Priced.Pr147
import Priced.Pr148
/-!
# P881, (P-price) for the 149 patterns of CERT1 (generated list, hand-written end)
`pats149`: the patterns with their prices, in the order of the file F1.pat.
`price149`: wherever one of them occurs in a real star (either way round, either end first) on a connected part with clean
border triangles only, the damage on this part is at least its price.
The excluded labels of a single tetrahedron (type table, price 3) are NOT in this list.
-/
open Finset TwoPolygons
set_option maxRecDepth 1000000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

/-- the pattern has a certificate that passes the check -/
def Cert1 (e : Obj × ℕ) : Prop := okObj e.1 = true ∧ e.2 ≤ 3 ∧ ∃ k, certP (mkCtx e.1) e.2 k [] [] = true

/-- the patterns, each with its price -/
def pats149 : List (Obj × ℕ) := [
  (Q0_o, 1),
  (Q1_o, 1),
  (Q2_o, 3),
  (Q3_o, 1),
  (Q4_o, 1),
  (Q5_o, 1),
  (Q6_o, 3),
  (Q7_o, 3),
  (Q8_o, 2),
  (Q9_o, 2),
  (Q10_o, 1),
  (Q11_o, 1),
  (Q12_o, 1),
  (Q13_o, 1),
  (Q14_o, 1),
  (Q15_o, 1),
  (Q16_o, 1),
  (Q17_o, 1),
  (Q18_o, 1),
  (Q19_o, 1),
  (Q20_o, 1),
  (Q21_o, 1),
  (Q22_o, 1),
  (Q23_o, 1),
  (Q24_o, 1),
  (Q25_o, 1),
  (Q26_o, 1),
  (Q27_o, 1),
  (Q28_o, 1),
  (Q29_o, 1),
  (Q30_o, 1),
  (Q31_o, 1),
  (Q32_o, 3),
  (Q33_o, 1),
  (Q34_o, 1),
  (Q35_o, 1),
  (Q36_o, 1),
  (Q37_o, 1),
  (Q38_o, 1),
  (Q39_o, 1),
  (Q40_o, 1),
  (Q41_o, 2),
  (Q42_o, 1),
  (Q43_o, 1),
  (Q44_o, 2),
  (Q45_o, 1),
  (Q46_o, 1),
  (Q47_o, 1),
  (Q48_o, 1),
  (Q49_o, 1),
  (Q50_o, 1),
  (Q51_o, 1),
  (Q52_o, 1),
  (Q53_o, 1),
  (Q54_o, 1),
  (Q55_o, 1),
  (Q56_o, 1),
  (Q57_o, 1),
  (Q58_o, 1),
  (Q59_o, 1),
  (Q60_o, 1),
  (Q61_o, 1),
  (Q62_o, 1),
  (Q63_o, 1),
  (Q64_o, 1),
  (Q65_o, 3),
  (Q66_o, 1),
  (Q67_o, 1),
  (Q68_o, 1),
  (Q69_o, 3),
  (Q70_o, 3),
  (Q71_o, 1),
  (Q72_o, 1),
  (Q73_o, 1),
  (Q74_o, 1),
  (Q75_o, 1),
  (Q76_o, 1),
  (Q77_o, 1),
  (Q78_o, 1),
  (Q79_o, 1),
  (Q80_o, 1),
  (Q81_o, 1),
  (Q82_o, 1),
  (Q83_o, 1),
  (Q84_o, 1),
  (Q85_o, 1),
  (Q86_o, 1),
  (Q87_o, 1),
  (Q88_o, 1),
  (Q89_o, 1),
  (Q90_o, 1),
  (Q91_o, 1),
  (Q92_o, 1),
  (Q93_o, 1),
  (Q94_o, 1),
  (Q95_o, 1),
  (Q96_o, 1),
  (Q97_o, 1),
  (Q98_o, 1),
  (Q99_o, 1),
  (Q100_o, 3),
  (Q101_o, 1),
  (Q102_o, 1),
  (Q103_o, 3),
  (Q104_o, 1),
  (Q105_o, 1),
  (Q106_o, 1),
  (Q107_o, 1),
  (Q108_o, 1),
  (Q109_o, 1),
  (Q110_o, 1),
  (Q111_o, 1),
  (Q112_o, 1),
  (Q113_o, 3),
  (Q114_o, 1),
  (Q115_o, 1),
  (Q116_o, 1),
  (Q117_o, 1),
  (Q118_o, 2),
  (Q119_o, 2),
  (Q120_o, 1),
  (Q121_o, 1),
  (Q122_o, 2),
  (Q123_o, 2),
  (Q124_o, 1),
  (Q125_o, 1),
  (Q126_o, 1),
  (Q127_o, 1),
  (Q128_o, 3),
  (Q129_o, 1),
  (Q130_o, 1),
  (Q131_o, 1),
  (Q132_o, 1),
  (Q133_o, 1),
  (Q134_o, 1),
  (Q135_o, 1),
  (Q136_o, 1),
  (Q137_o, 1),
  (Q138_o, 1),
  (Q139_o, 1),
  (Q140_o, 1),
  (Q141_o, 1),
  (Q142_o, 1),
  (Q143_o, 1),
  (Q144_o, 1),
  (Q145_o, 1),
  (Q146_o, 1),
  (Q147_o, 1),
  (Q148_o, 1)]

theorem pats149_len : pats149.length = 149 := by decide

theorem c1_0 : Cert1 (Q0_o, 1) := ⟨Q0_obj, by norm_num, Q0_k, Q0_ok⟩
theorem c1_1 : Cert1 (Q1_o, 1) := ⟨Q1_obj, by norm_num, Q1_k, Q1_ok⟩
theorem c1_2 : Cert1 (Q2_o, 3) := ⟨Q2_obj, by norm_num, Q2_k, Q2_ok⟩
theorem c1_3 : Cert1 (Q3_o, 1) := ⟨Q3_obj, by norm_num, Q3_k, Q3_ok⟩
theorem c1_4 : Cert1 (Q4_o, 1) := ⟨Q4_obj, by norm_num, Q4_k, Q4_ok⟩
theorem c1_5 : Cert1 (Q5_o, 1) := ⟨Q5_obj, by norm_num, Q5_k, Q5_ok⟩
theorem c1_6 : Cert1 (Q6_o, 3) := ⟨Q6_obj, by norm_num, Q6_k, Q6_ok⟩
theorem c1_7 : Cert1 (Q7_o, 3) := ⟨Q7_obj, by norm_num, Q7_k, Q7_ok⟩
theorem c1_8 : Cert1 (Q8_o, 2) := ⟨Q8_obj, by norm_num, Q8_k, Q8_ok⟩
theorem c1_9 : Cert1 (Q9_o, 2) := ⟨Q9_obj, by norm_num, Q9_k, Q9_ok⟩
theorem c1_10 : Cert1 (Q10_o, 1) := ⟨Q10_obj, by norm_num, Q10_k, Q10_ok⟩
theorem c1_11 : Cert1 (Q11_o, 1) := ⟨Q11_obj, by norm_num, Q11_k, Q11_ok⟩
theorem c1_12 : Cert1 (Q12_o, 1) := ⟨Q12_obj, by norm_num, Q12_k, Q12_ok⟩
theorem c1_13 : Cert1 (Q13_o, 1) := ⟨Q13_obj, by norm_num, Q13_k, Q13_ok⟩
theorem c1_14 : Cert1 (Q14_o, 1) := ⟨Q14_obj, by norm_num, Q14_k, Q14_ok⟩
theorem c1_15 : Cert1 (Q15_o, 1) := ⟨Q15_obj, by norm_num, Q15_k, Q15_ok⟩
theorem c1_16 : Cert1 (Q16_o, 1) := ⟨Q16_obj, by norm_num, Q16_k, Q16_ok⟩
theorem c1_17 : Cert1 (Q17_o, 1) := ⟨Q17_obj, by norm_num, Q17_k, Q17_ok⟩
theorem c1_18 : Cert1 (Q18_o, 1) := ⟨Q18_obj, by norm_num, Q18_k, Q18_ok⟩
theorem c1_19 : Cert1 (Q19_o, 1) := ⟨Q19_obj, by norm_num, Q19_k, Q19_ok⟩
theorem c1_20 : Cert1 (Q20_o, 1) := ⟨Q20_obj, by norm_num, Q20_k, Q20_ok⟩
theorem c1_21 : Cert1 (Q21_o, 1) := ⟨Q21_obj, by norm_num, Q21_k, Q21_ok⟩
theorem c1_22 : Cert1 (Q22_o, 1) := ⟨Q22_obj, by norm_num, Q22_k, Q22_ok⟩
theorem c1_23 : Cert1 (Q23_o, 1) := ⟨Q23_obj, by norm_num, Q23_k, Q23_ok⟩
theorem c1_24 : Cert1 (Q24_o, 1) := ⟨Q24_obj, by norm_num, Q24_k, Q24_ok⟩
theorem c1_25 : Cert1 (Q25_o, 1) := ⟨Q25_obj, by norm_num, Q25_k, Q25_ok⟩
theorem c1_26 : Cert1 (Q26_o, 1) := ⟨Q26_obj, by norm_num, Q26_k, Q26_ok⟩
theorem c1_27 : Cert1 (Q27_o, 1) := ⟨Q27_obj, by norm_num, Q27_k, Q27_ok⟩
theorem c1_28 : Cert1 (Q28_o, 1) := ⟨Q28_obj, by norm_num, Q28_k, Q28_ok⟩
theorem c1_29 : Cert1 (Q29_o, 1) := ⟨Q29_obj, by norm_num, Q29_k, Q29_ok⟩
theorem c1_30 : Cert1 (Q30_o, 1) := ⟨Q30_obj, by norm_num, Q30_k, Q30_ok⟩
theorem c1_31 : Cert1 (Q31_o, 1) := ⟨Q31_obj, by norm_num, Q31_k, Q31_ok⟩
theorem c1_32 : Cert1 (Q32_o, 3) := ⟨Q32_obj, by norm_num, Q32_k, Q32_ok⟩
theorem c1_33 : Cert1 (Q33_o, 1) := ⟨Q33_obj, by norm_num, Q33_k, Q33_ok⟩
theorem c1_34 : Cert1 (Q34_o, 1) := ⟨Q34_obj, by norm_num, Q34_k, Q34_ok⟩
theorem c1_35 : Cert1 (Q35_o, 1) := ⟨Q35_obj, by norm_num, Q35_k, Q35_ok⟩
theorem c1_36 : Cert1 (Q36_o, 1) := ⟨Q36_obj, by norm_num, Q36_k, Q36_ok⟩
theorem c1_37 : Cert1 (Q37_o, 1) := ⟨Q37_obj, by norm_num, Q37_k, Q37_ok⟩
theorem c1_38 : Cert1 (Q38_o, 1) := ⟨Q38_obj, by norm_num, Q38_k, Q38_ok⟩
theorem c1_39 : Cert1 (Q39_o, 1) := ⟨Q39_obj, by norm_num, Q39_k, Q39_ok⟩
theorem c1_40 : Cert1 (Q40_o, 1) := ⟨Q40_obj, by norm_num, Q40_k, Q40_ok⟩
theorem c1_41 : Cert1 (Q41_o, 2) := ⟨Q41_obj, by norm_num, Q41_k, Q41_ok⟩
theorem c1_42 : Cert1 (Q42_o, 1) := ⟨Q42_obj, by norm_num, Q42_k, Q42_ok⟩
theorem c1_43 : Cert1 (Q43_o, 1) := ⟨Q43_obj, by norm_num, Q43_k, Q43_ok⟩
theorem c1_44 : Cert1 (Q44_o, 2) := ⟨Q44_obj, by norm_num, Q44_k, Q44_ok⟩
theorem c1_45 : Cert1 (Q45_o, 1) := ⟨Q45_obj, by norm_num, Q45_k, Q45_ok⟩
theorem c1_46 : Cert1 (Q46_o, 1) := ⟨Q46_obj, by norm_num, Q46_k, Q46_ok⟩
theorem c1_47 : Cert1 (Q47_o, 1) := ⟨Q47_obj, by norm_num, Q47_k, Q47_ok⟩
theorem c1_48 : Cert1 (Q48_o, 1) := ⟨Q48_obj, by norm_num, Q48_k, Q48_ok⟩
theorem c1_49 : Cert1 (Q49_o, 1) := ⟨Q49_obj, by norm_num, Q49_k, Q49_ok⟩
theorem c1_50 : Cert1 (Q50_o, 1) := ⟨Q50_obj, by norm_num, Q50_k, Q50_ok⟩
theorem c1_51 : Cert1 (Q51_o, 1) := ⟨Q51_obj, by norm_num, Q51_k, Q51_ok⟩
theorem c1_52 : Cert1 (Q52_o, 1) := ⟨Q52_obj, by norm_num, Q52_k, Q52_ok⟩
theorem c1_53 : Cert1 (Q53_o, 1) := ⟨Q53_obj, by norm_num, Q53_k, Q53_ok⟩
theorem c1_54 : Cert1 (Q54_o, 1) := ⟨Q54_obj, by norm_num, Q54_k, Q54_ok⟩
theorem c1_55 : Cert1 (Q55_o, 1) := ⟨Q55_obj, by norm_num, Q55_k, Q55_ok⟩
theorem c1_56 : Cert1 (Q56_o, 1) := ⟨Q56_obj, by norm_num, Q56_k, Q56_ok⟩
theorem c1_57 : Cert1 (Q57_o, 1) := ⟨Q57_obj, by norm_num, Q57_k, Q57_ok⟩
theorem c1_58 : Cert1 (Q58_o, 1) := ⟨Q58_obj, by norm_num, Q58_k, Q58_ok⟩
theorem c1_59 : Cert1 (Q59_o, 1) := ⟨Q59_obj, by norm_num, Q59_k, Q59_ok⟩
theorem c1_60 : Cert1 (Q60_o, 1) := ⟨Q60_obj, by norm_num, Q60_k, Q60_ok⟩
theorem c1_61 : Cert1 (Q61_o, 1) := ⟨Q61_obj, by norm_num, Q61_k, Q61_ok⟩
theorem c1_62 : Cert1 (Q62_o, 1) := ⟨Q62_obj, by norm_num, Q62_k, Q62_ok⟩
theorem c1_63 : Cert1 (Q63_o, 1) := ⟨Q63_obj, by norm_num, Q63_k, Q63_ok⟩
theorem c1_64 : Cert1 (Q64_o, 1) := ⟨Q64_obj, by norm_num, Q64_k, Q64_ok⟩
theorem c1_65 : Cert1 (Q65_o, 3) := ⟨Q65_obj, by norm_num, Q65_k, Q65_ok⟩
theorem c1_66 : Cert1 (Q66_o, 1) := ⟨Q66_obj, by norm_num, Q66_k, Q66_ok⟩
theorem c1_67 : Cert1 (Q67_o, 1) := ⟨Q67_obj, by norm_num, Q67_k, Q67_ok⟩
theorem c1_68 : Cert1 (Q68_o, 1) := ⟨Q68_obj, by norm_num, Q68_k, Q68_ok⟩
theorem c1_69 : Cert1 (Q69_o, 3) := ⟨Q69_obj, by norm_num, Q69_k, Q69_ok⟩
theorem c1_70 : Cert1 (Q70_o, 3) := ⟨Q70_obj, by norm_num, Q70_k, Q70_ok⟩
theorem c1_71 : Cert1 (Q71_o, 1) := ⟨Q71_obj, by norm_num, Q71_k, Q71_ok⟩
theorem c1_72 : Cert1 (Q72_o, 1) := ⟨Q72_obj, by norm_num, Q72_k, Q72_ok⟩
theorem c1_73 : Cert1 (Q73_o, 1) := ⟨Q73_obj, by norm_num, Q73_k, Q73_ok⟩
theorem c1_74 : Cert1 (Q74_o, 1) := ⟨Q74_obj, by norm_num, Q74_k, Q74_ok⟩
theorem c1_75 : Cert1 (Q75_o, 1) := ⟨Q75_obj, by norm_num, Q75_k, Q75_ok⟩
theorem c1_76 : Cert1 (Q76_o, 1) := ⟨Q76_obj, by norm_num, Q76_k, Q76_ok⟩
theorem c1_77 : Cert1 (Q77_o, 1) := ⟨Q77_obj, by norm_num, Q77_k, Q77_ok⟩
theorem c1_78 : Cert1 (Q78_o, 1) := ⟨Q78_obj, by norm_num, Q78_k, Q78_ok⟩
theorem c1_79 : Cert1 (Q79_o, 1) := ⟨Q79_obj, by norm_num, Q79_k, Q79_ok⟩
theorem c1_80 : Cert1 (Q80_o, 1) := ⟨Q80_obj, by norm_num, Q80_k, Q80_ok⟩
theorem c1_81 : Cert1 (Q81_o, 1) := ⟨Q81_obj, by norm_num, Q81_k, Q81_ok⟩
theorem c1_82 : Cert1 (Q82_o, 1) := ⟨Q82_obj, by norm_num, Q82_k, Q82_ok⟩
theorem c1_83 : Cert1 (Q83_o, 1) := ⟨Q83_obj, by norm_num, Q83_k, Q83_ok⟩
theorem c1_84 : Cert1 (Q84_o, 1) := ⟨Q84_obj, by norm_num, Q84_k, Q84_ok⟩
theorem c1_85 : Cert1 (Q85_o, 1) := ⟨Q85_obj, by norm_num, Q85_k, Q85_ok⟩
theorem c1_86 : Cert1 (Q86_o, 1) := ⟨Q86_obj, by norm_num, Q86_k, Q86_ok⟩
theorem c1_87 : Cert1 (Q87_o, 1) := ⟨Q87_obj, by norm_num, Q87_k, Q87_ok⟩
theorem c1_88 : Cert1 (Q88_o, 1) := ⟨Q88_obj, by norm_num, Q88_k, Q88_ok⟩
theorem c1_89 : Cert1 (Q89_o, 1) := ⟨Q89_obj, by norm_num, Q89_k, Q89_ok⟩
theorem c1_90 : Cert1 (Q90_o, 1) := ⟨Q90_obj, by norm_num, Q90_k, Q90_ok⟩
theorem c1_91 : Cert1 (Q91_o, 1) := ⟨Q91_obj, by norm_num, Q91_k, Q91_ok⟩
theorem c1_92 : Cert1 (Q92_o, 1) := ⟨Q92_obj, by norm_num, Q92_k, Q92_ok⟩
theorem c1_93 : Cert1 (Q93_o, 1) := ⟨Q93_obj, by norm_num, Q93_k, Q93_ok⟩
theorem c1_94 : Cert1 (Q94_o, 1) := ⟨Q94_obj, by norm_num, Q94_k, Q94_ok⟩
theorem c1_95 : Cert1 (Q95_o, 1) := ⟨Q95_obj, by norm_num, Q95_k, Q95_ok⟩
theorem c1_96 : Cert1 (Q96_o, 1) := ⟨Q96_obj, by norm_num, Q96_k, Q96_ok⟩
theorem c1_97 : Cert1 (Q97_o, 1) := ⟨Q97_obj, by norm_num, Q97_k, Q97_ok⟩
theorem c1_98 : Cert1 (Q98_o, 1) := ⟨Q98_obj, by norm_num, Q98_k, Q98_ok⟩
theorem c1_99 : Cert1 (Q99_o, 1) := ⟨Q99_obj, by norm_num, Q99_k, Q99_ok⟩
theorem c1_100 : Cert1 (Q100_o, 3) := ⟨Q100_obj, by norm_num, Q100_k, Q100_ok⟩
theorem c1_101 : Cert1 (Q101_o, 1) := ⟨Q101_obj, by norm_num, Q101_k, Q101_ok⟩
theorem c1_102 : Cert1 (Q102_o, 1) := ⟨Q102_obj, by norm_num, Q102_k, Q102_ok⟩
theorem c1_103 : Cert1 (Q103_o, 3) := ⟨Q103_obj, by norm_num, Q103_k, Q103_ok⟩
theorem c1_104 : Cert1 (Q104_o, 1) := ⟨Q104_obj, by norm_num, Q104_k, Q104_ok⟩
theorem c1_105 : Cert1 (Q105_o, 1) := ⟨Q105_obj, by norm_num, Q105_k, Q105_ok⟩
theorem c1_106 : Cert1 (Q106_o, 1) := ⟨Q106_obj, by norm_num, Q106_k, Q106_ok⟩
theorem c1_107 : Cert1 (Q107_o, 1) := ⟨Q107_obj, by norm_num, Q107_k, Q107_ok⟩
theorem c1_108 : Cert1 (Q108_o, 1) := ⟨Q108_obj, by norm_num, Q108_k, Q108_ok⟩
theorem c1_109 : Cert1 (Q109_o, 1) := ⟨Q109_obj, by norm_num, Q109_k, Q109_ok⟩
theorem c1_110 : Cert1 (Q110_o, 1) := ⟨Q110_obj, by norm_num, Q110_k, Q110_ok⟩
theorem c1_111 : Cert1 (Q111_o, 1) := ⟨Q111_obj, by norm_num, Q111_k, Q111_ok⟩
theorem c1_112 : Cert1 (Q112_o, 1) := ⟨Q112_obj, by norm_num, Q112_k, Q112_ok⟩
theorem c1_113 : Cert1 (Q113_o, 3) := ⟨Q113_obj, by norm_num, Q113_k, Q113_ok⟩
theorem c1_114 : Cert1 (Q114_o, 1) := ⟨Q114_obj, by norm_num, Q114_k, Q114_ok⟩
theorem c1_115 : Cert1 (Q115_o, 1) := ⟨Q115_obj, by norm_num, Q115_k, Q115_ok⟩
theorem c1_116 : Cert1 (Q116_o, 1) := ⟨Q116_obj, by norm_num, Q116_k, Q116_ok⟩
theorem c1_117 : Cert1 (Q117_o, 1) := ⟨Q117_obj, by norm_num, Q117_k, Q117_ok⟩
theorem c1_118 : Cert1 (Q118_o, 2) := ⟨Q118_obj, by norm_num, Q118_k, Q118_ok⟩
theorem c1_119 : Cert1 (Q119_o, 2) := ⟨Q119_obj, by norm_num, Q119_k, Q119_ok⟩
theorem c1_120 : Cert1 (Q120_o, 1) := ⟨Q120_obj, by norm_num, Q120_k, Q120_ok⟩
theorem c1_121 : Cert1 (Q121_o, 1) := ⟨Q121_obj, by norm_num, Q121_k, Q121_ok⟩
theorem c1_122 : Cert1 (Q122_o, 2) := ⟨Q122_obj, by norm_num, Q122_k, Q122_ok⟩
theorem c1_123 : Cert1 (Q123_o, 2) := ⟨Q123_obj, by norm_num, Q123_k, Q123_ok⟩
theorem c1_124 : Cert1 (Q124_o, 1) := ⟨Q124_obj, by norm_num, Q124_k, Q124_ok⟩
theorem c1_125 : Cert1 (Q125_o, 1) := ⟨Q125_obj, by norm_num, Q125_k, Q125_ok⟩
theorem c1_126 : Cert1 (Q126_o, 1) := ⟨Q126_obj, by norm_num, Q126_k, Q126_ok⟩
theorem c1_127 : Cert1 (Q127_o, 1) := ⟨Q127_obj, by norm_num, Q127_k, Q127_ok⟩
theorem c1_128 : Cert1 (Q128_o, 3) := ⟨Q128_obj, by norm_num, Q128_k, Q128_ok⟩
theorem c1_129 : Cert1 (Q129_o, 1) := ⟨Q129_obj, by norm_num, Q129_k, Q129_ok⟩
theorem c1_130 : Cert1 (Q130_o, 1) := ⟨Q130_obj, by norm_num, Q130_k, Q130_ok⟩
theorem c1_131 : Cert1 (Q131_o, 1) := ⟨Q131_obj, by norm_num, Q131_k, Q131_ok⟩
theorem c1_132 : Cert1 (Q132_o, 1) := ⟨Q132_obj, by norm_num, Q132_k, Q132_ok⟩
theorem c1_133 : Cert1 (Q133_o, 1) := ⟨Q133_obj, by norm_num, Q133_k, Q133_ok⟩
theorem c1_134 : Cert1 (Q134_o, 1) := ⟨Q134_obj, by norm_num, Q134_k, Q134_ok⟩
theorem c1_135 : Cert1 (Q135_o, 1) := ⟨Q135_obj, by norm_num, Q135_k, Q135_ok⟩
theorem c1_136 : Cert1 (Q136_o, 1) := ⟨Q136_obj, by norm_num, Q136_k, Q136_ok⟩
theorem c1_137 : Cert1 (Q137_o, 1) := ⟨Q137_obj, by norm_num, Q137_k, Q137_ok⟩
theorem c1_138 : Cert1 (Q138_o, 1) := ⟨Q138_obj, by norm_num, Q138_k, Q138_ok⟩
theorem c1_139 : Cert1 (Q139_o, 1) := ⟨Q139_obj, by norm_num, Q139_k, Q139_ok⟩
theorem c1_140 : Cert1 (Q140_o, 1) := ⟨Q140_obj, by norm_num, Q140_k, Q140_ok⟩
theorem c1_141 : Cert1 (Q141_o, 1) := ⟨Q141_obj, by norm_num, Q141_k, Q141_ok⟩
theorem c1_142 : Cert1 (Q142_o, 1) := ⟨Q142_obj, by norm_num, Q142_k, Q142_ok⟩
theorem c1_143 : Cert1 (Q143_o, 1) := ⟨Q143_obj, by norm_num, Q143_k, Q143_ok⟩
theorem c1_144 : Cert1 (Q144_o, 1) := ⟨Q144_obj, by norm_num, Q144_k, Q144_ok⟩
theorem c1_145 : Cert1 (Q145_o, 1) := ⟨Q145_obj, by norm_num, Q145_k, Q145_ok⟩
theorem c1_146 : Cert1 (Q146_o, 1) := ⟨Q146_obj, by norm_num, Q146_k, Q146_ok⟩
theorem c1_147 : Cert1 (Q147_o, 1) := ⟨Q147_obj, by norm_num, Q147_k, Q147_ok⟩
theorem c1_148 : Cert1 (Q148_o, 1) := ⟨Q148_obj, by norm_num, Q148_k, Q148_ok⟩

theorem pats149_ok : ∀ e ∈ pats149, Cert1 e := by
  unfold pats149; simp only [List.forall_mem_cons]
  exact ⟨c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8, c1_9, c1_10, c1_11, c1_12, c1_13, c1_14, c1_15, c1_16, c1_17, c1_18, c1_19, c1_20, c1_21, c1_22, c1_23, c1_24, c1_25, c1_26, c1_27, c1_28, c1_29, c1_30, c1_31, c1_32, c1_33, c1_34, c1_35, c1_36, c1_37, c1_38, c1_39, c1_40, c1_41, c1_42, c1_43, c1_44, c1_45, c1_46, c1_47, c1_48, c1_49, c1_50, c1_51, c1_52, c1_53, c1_54, c1_55, c1_56, c1_57, c1_58, c1_59, c1_60, c1_61, c1_62, c1_63, c1_64, c1_65, c1_66, c1_67, c1_68, c1_69, c1_70, c1_71, c1_72, c1_73, c1_74, c1_75, c1_76, c1_77, c1_78, c1_79, c1_80, c1_81, c1_82, c1_83, c1_84, c1_85, c1_86, c1_87, c1_88, c1_89, c1_90, c1_91, c1_92, c1_93, c1_94, c1_95, c1_96, c1_97, c1_98, c1_99, c1_100, c1_101, c1_102, c1_103, c1_104, c1_105, c1_106, c1_107, c1_108, c1_109, c1_110, c1_111, c1_112, c1_113, c1_114, c1_115, c1_116, c1_117, c1_118, c1_119, c1_120, c1_121, c1_122, c1_123, c1_124, c1_125, c1_126, c1_127, c1_128, c1_129, c1_130, c1_131, c1_132, c1_133, c1_134, c1_135, c1_136, c1_137, c1_138, c1_139, c1_140, c1_141, c1_142, c1_143, c1_144, c1_145, c1_146, c1_147, c1_148, by simp⟩

/-- **"A pattern of the list with price `r` occurs in the star `pq` as the part `O`"**: `φ` gives the corners, `ω = ± 1` the sense
of the circular order; the pattern may also stand with its two ends exchanged. -/
def occ149 (X : Finset V5) (C : V5 → V4) (p q : V5) (O : Finset (Finset V5)) (r : ℕ) : Prop :=
  ∃ e ∈ pats149, e.2 = r ∧ ∃ (ω : ℝ) (φ : ℕ → V5), ω * ω = 1 ∧ (Occ ω X C p q φ e.1 ∨ Occ ω X C q p φ e.1) ∧ O = part φ e.1

def L149 : PatList := ⟨occ149, fun _ _ _ _ _ _ ⟨e, he, h, _⟩ => h ▸ (pats149_ok e he).2.1⟩

/-- **(P-price) for the 149 patterns.** -/
theorem price149 : PPrice L149 := by
  rintro X C p q s O r ⟨_, _, cO, hC, e, he, rfl, ω, φ, hw, h, rfl⟩
  obtain ⟨h1, h2, k, hk⟩ := pats149_ok e he
  rcases h with h | h
  · exact price_of s h1 h hw cO hC h2 hk (by simp)
  · refine (price_of s.symm h1 h hw cO hC.symm h2 hk (by simp)).trans (le_of_eq ?_)
    exact sum_congr rfl fun S _ => dmg_comm s.hX S

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.price149

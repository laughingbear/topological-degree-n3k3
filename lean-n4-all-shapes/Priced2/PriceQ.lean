import Priced.PPriceAll
import Priced2.HandQ
import Priced2.PQ64
import Priced2.PQ65
import Priced2.PQ66
import Priced2.PQ67
import Priced2.PQ68
import Priced2.PQ69
import Priced2.PQ70
import Priced2.PQ71
import Priced2.PQ72
import Priced2.PQ73
import Priced2.PQ74
import Priced2.PQ75
import Priced2.PQ76
import Priced2.PQ77
import Priced2.PQ78
import Priced2.PQ79
import Priced2.PQ80
import Priced2.PQ81
import Priced2.PQ82
import Priced2.PQ83
import Priced2.PQ84
import Priced2.PQ85
import Priced2.PQ86
import Priced2.PQ87
import Priced2.PQ88
import Priced2.PQ89
import Priced2.PQ90
import Priced2.PQ91
import Priced2.PQ92
import Priced2.PQ93
import Priced2.PQ94
import Priced2.PQ95
import Priced2.PQ96
import Priced2.PQ97
import Priced2.PQ98
import Priced2.PQ99
import Priced2.PQ100
import Priced2.PQ101
import Priced2.PQ102
import Priced2.PQ103
import Priced2.PQ104
import Priced2.PQ105
import Priced2.PQ106
import Priced2.PQ107
import Priced2.PQ108
import Priced2.PQ109
import Priced2.PQ110
import Priced2.PQ111
import Priced2.PQ112
import Priced2.PQ113
/-!
# P882, (P-price) for the 114 patterns of CERT2 (generated list, hand-written end)
`pats114`: the patterns with their prices, in the order of the file F2.pat.  64 of them have their certificate already in the files of CERT1.
`LCert2`: the whole list, with the excluded labels of one tetrahedron (type table, price 3).
-/
open Finset TwoPolygons
set_option maxRecDepth 1000000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

/-- the patterns, each with its price -/
def pats114 : List (Obj × ℕ) := [
  (Q1_o, 1),
  (Q3_o, 1),
  (Q5_o, 1),
  (Q12_o, 1),
  (Q14_o, 1),
  (Q18_o, 1),
  (Q20_o, 1),
  (Q21_o, 1),
  (Q22_o, 1),
  (Q24_o, 1),
  (Q26_o, 1),
  (Q27_o, 1),
  (Q28_o, 1),
  (Q30_o, 1),
  (Q31_o, 1),
  (Q32_o, 3),
  (Q33_o, 1),
  (Q34_o, 1),
  (Q35_o, 1),
  (Q36_o, 1),
  (Q37_o, 1),
  (Q42_o, 1),
  (Q48_o, 1),
  (Q49_o, 1),
  (Q50_o, 1),
  (Q53_o, 1),
  (Q56_o, 1),
  (Q66_o, 1),
  (Q71_o, 1),
  (Q81_o, 1),
  (Q83_o, 1),
  (Q91_o, 1),
  (Q92_o, 1),
  (Q95_o, 1),
  (Q96_o, 1),
  (Q98_o, 1),
  (Q99_o, 1),
  (Q100_o, 3),
  (Q107_o, 1),
  (Q111_o, 1),
  (Q112_o, 1),
  (Q113_o, 3),
  (Q114_o, 1),
  (Q115_o, 1),
  (Q116_o, 1),
  (Q118_o, 2),
  (Q119_o, 2),
  (Q120_o, 1),
  (Q122_o, 2),
  (Q124_o, 1),
  (Q128_o, 3),
  (Q130_o, 1),
  (Q131_o, 1),
  (Q133_o, 1),
  (Q136_o, 1),
  (Q137_o, 1),
  (Q138_o, 1),
  (Q140_o, 1),
  (Q141_o, 1),
  (Q142_o, 1),
  (Q143_o, 1),
  (Q144_o, 1),
  (Q145_o, 1),
  (Q146_o, 1),
  (PQ64_o, 1),
  (PQ65_o, 2),
  (PQ66_o, 1),
  (PQ67_o, 2),
  (PQ68_o, 2),
  (PQ69_o, 1),
  (PQ70_o, 1),
  (PQ71_o, 1),
  (PQ72_o, 1),
  (PQ73_o, 1),
  (PQ74_o, 1),
  (PQ75_o, 1),
  (PQ76_o, 1),
  (PQ77_o, 1),
  (PQ78_o, 1),
  (PQ79_o, 1),
  (PQ80_o, 1),
  (PQ81_o, 1),
  (PQ82_o, 1),
  (PQ83_o, 1),
  (PQ84_o, 1),
  (PQ85_o, 1),
  (PQ86_o, 1),
  (PQ87_o, 1),
  (PQ88_o, 1),
  (PQ89_o, 1),
  (PQ90_o, 1),
  (PQ91_o, 1),
  (PQ92_o, 1),
  (PQ93_o, 1),
  (PQ94_o, 1),
  (PQ95_o, 1),
  (PQ96_o, 1),
  (PQ97_o, 1),
  (PQ98_o, 1),
  (PQ99_o, 1),
  (PQ100_o, 1),
  (PQ101_o, 1),
  (PQ102_o, 1),
  (PQ103_o, 1),
  (PQ104_o, 1),
  (PQ105_o, 1),
  (PQ106_o, 1),
  (PQ107_o, 1),
  (PQ108_o, 1),
  (PQ109_o, 1),
  (PQ110_o, 1),
  (PQ111_o, 1),
  (PQ112_o, 1),
  (PQ113_o, 1)]

theorem c2_0 : Cert1 (Q1_o, 1) := ⟨Q1_obj, by decide, _, Q1_ok⟩
theorem c2_1 : Cert1 (Q3_o, 1) := ⟨Q3_obj, by decide, _, Q3_ok⟩
theorem c2_2 : Cert1 (Q5_o, 1) := ⟨Q5_obj, by decide, _, Q5_ok⟩
theorem c2_3 : Cert1 (Q12_o, 1) := ⟨Q12_obj, by decide, _, Q12_ok⟩
theorem c2_4 : Cert1 (Q14_o, 1) := ⟨Q14_obj, by decide, _, Q14_ok⟩
theorem c2_5 : Cert1 (Q18_o, 1) := ⟨Q18_obj, by decide, _, Q18_ok⟩
theorem c2_6 : Cert1 (Q20_o, 1) := ⟨Q20_obj, by decide, _, Q20_ok⟩
theorem c2_7 : Cert1 (Q21_o, 1) := ⟨Q21_obj, by decide, _, Q21_ok⟩
theorem c2_8 : Cert1 (Q22_o, 1) := ⟨Q22_obj, by decide, _, Q22_ok⟩
theorem c2_9 : Cert1 (Q24_o, 1) := ⟨Q24_obj, by decide, _, Q24_ok⟩
theorem c2_10 : Cert1 (Q26_o, 1) := ⟨Q26_obj, by decide, _, Q26_ok⟩
theorem c2_11 : Cert1 (Q27_o, 1) := ⟨Q27_obj, by decide, _, Q27_ok⟩
theorem c2_12 : Cert1 (Q28_o, 1) := ⟨Q28_obj, by decide, _, Q28_ok⟩
theorem c2_13 : Cert1 (Q30_o, 1) := ⟨Q30_obj, by decide, _, Q30_ok⟩
theorem c2_14 : Cert1 (Q31_o, 1) := ⟨Q31_obj, by decide, _, Q31_ok⟩
theorem c2_15 : Cert1 (Q32_o, 3) := ⟨Q32_obj, by decide, _, Q32_ok⟩
theorem c2_16 : Cert1 (Q33_o, 1) := ⟨Q33_obj, by decide, _, Q33_ok⟩
theorem c2_17 : Cert1 (Q34_o, 1) := ⟨Q34_obj, by decide, _, Q34_ok⟩
theorem c2_18 : Cert1 (Q35_o, 1) := ⟨Q35_obj, by decide, _, Q35_ok⟩
theorem c2_19 : Cert1 (Q36_o, 1) := ⟨Q36_obj, by decide, _, Q36_ok⟩
theorem c2_20 : Cert1 (Q37_o, 1) := ⟨Q37_obj, by decide, _, Q37_ok⟩
theorem c2_21 : Cert1 (Q42_o, 1) := ⟨Q42_obj, by decide, _, Q42_ok⟩
theorem c2_22 : Cert1 (Q48_o, 1) := ⟨Q48_obj, by decide, _, Q48_ok⟩
theorem c2_23 : Cert1 (Q49_o, 1) := ⟨Q49_obj, by decide, _, Q49_ok⟩
theorem c2_24 : Cert1 (Q50_o, 1) := ⟨Q50_obj, by decide, _, Q50_ok⟩
theorem c2_25 : Cert1 (Q53_o, 1) := ⟨Q53_obj, by decide, _, Q53_ok⟩
theorem c2_26 : Cert1 (Q56_o, 1) := ⟨Q56_obj, by decide, _, Q56_ok⟩
theorem c2_27 : Cert1 (Q66_o, 1) := ⟨Q66_obj, by decide, _, Q66_ok⟩
theorem c2_28 : Cert1 (Q71_o, 1) := ⟨Q71_obj, by decide, _, Q71_ok⟩
theorem c2_29 : Cert1 (Q81_o, 1) := ⟨Q81_obj, by decide, _, Q81_ok⟩
theorem c2_30 : Cert1 (Q83_o, 1) := ⟨Q83_obj, by decide, _, Q83_ok⟩
theorem c2_31 : Cert1 (Q91_o, 1) := ⟨Q91_obj, by decide, _, Q91_ok⟩
theorem c2_32 : Cert1 (Q92_o, 1) := ⟨Q92_obj, by decide, _, Q92_ok⟩
theorem c2_33 : Cert1 (Q95_o, 1) := ⟨Q95_obj, by decide, _, Q95_ok⟩
theorem c2_34 : Cert1 (Q96_o, 1) := ⟨Q96_obj, by decide, _, Q96_ok⟩
theorem c2_35 : Cert1 (Q98_o, 1) := ⟨Q98_obj, by decide, _, Q98_ok⟩
theorem c2_36 : Cert1 (Q99_o, 1) := ⟨Q99_obj, by decide, _, Q99_ok⟩
theorem c2_37 : Cert1 (Q100_o, 3) := ⟨Q100_obj, by decide, _, Q100_ok⟩
theorem c2_38 : Cert1 (Q107_o, 1) := ⟨Q107_obj, by decide, _, Q107_ok⟩
theorem c2_39 : Cert1 (Q111_o, 1) := ⟨Q111_obj, by decide, _, Q111_ok⟩
theorem c2_40 : Cert1 (Q112_o, 1) := ⟨Q112_obj, by decide, _, Q112_ok⟩
theorem c2_41 : Cert1 (Q113_o, 3) := ⟨Q113_obj, by decide, _, Q113_ok⟩
theorem c2_42 : Cert1 (Q114_o, 1) := ⟨Q114_obj, by decide, _, Q114_ok⟩
theorem c2_43 : Cert1 (Q115_o, 1) := ⟨Q115_obj, by decide, _, Q115_ok⟩
theorem c2_44 : Cert1 (Q116_o, 1) := ⟨Q116_obj, by decide, _, Q116_ok⟩
theorem c2_45 : Cert1 (Q118_o, 2) := ⟨Q118_obj, by decide, _, Q118_ok⟩
theorem c2_46 : Cert1 (Q119_o, 2) := ⟨Q119_obj, by decide, _, Q119_ok⟩
theorem c2_47 : Cert1 (Q120_o, 1) := ⟨Q120_obj, by decide, _, Q120_ok⟩
theorem c2_48 : Cert1 (Q122_o, 2) := ⟨Q122_obj, by decide, _, Q122_ok⟩
theorem c2_49 : Cert1 (Q124_o, 1) := ⟨Q124_obj, by decide, _, Q124_ok⟩
theorem c2_50 : Cert1 (Q128_o, 3) := ⟨Q128_obj, by decide, _, Q128_ok⟩
theorem c2_51 : Cert1 (Q130_o, 1) := ⟨Q130_obj, by decide, _, Q130_ok⟩
theorem c2_52 : Cert1 (Q131_o, 1) := ⟨Q131_obj, by decide, _, Q131_ok⟩
theorem c2_53 : Cert1 (Q133_o, 1) := ⟨Q133_obj, by decide, _, Q133_ok⟩
theorem c2_54 : Cert1 (Q136_o, 1) := ⟨Q136_obj, by decide, _, Q136_ok⟩
theorem c2_55 : Cert1 (Q137_o, 1) := ⟨Q137_obj, by decide, _, Q137_ok⟩
theorem c2_56 : Cert1 (Q138_o, 1) := ⟨Q138_obj, by decide, _, Q138_ok⟩
theorem c2_57 : Cert1 (Q140_o, 1) := ⟨Q140_obj, by decide, _, Q140_ok⟩
theorem c2_58 : Cert1 (Q141_o, 1) := ⟨Q141_obj, by decide, _, Q141_ok⟩
theorem c2_59 : Cert1 (Q142_o, 1) := ⟨Q142_obj, by decide, _, Q142_ok⟩
theorem c2_60 : Cert1 (Q143_o, 1) := ⟨Q143_obj, by decide, _, Q143_ok⟩
theorem c2_61 : Cert1 (Q144_o, 1) := ⟨Q144_obj, by decide, _, Q144_ok⟩
theorem c2_62 : Cert1 (Q145_o, 1) := ⟨Q145_obj, by decide, _, Q145_ok⟩
theorem c2_63 : Cert1 (Q146_o, 1) := ⟨Q146_obj, by decide, _, Q146_ok⟩
theorem c2_64 : Cert1 (PQ64_o, 1) := ⟨PQ64_obj, by decide, _, PQ64_ok⟩
theorem c2_65 : Cert1 (PQ65_o, 2) := ⟨PQ65_obj, by decide, _, PQ65_ok⟩
theorem c2_66 : Cert1 (PQ66_o, 1) := ⟨PQ66_obj, by decide, _, PQ66_ok⟩
theorem c2_67 : Cert1 (PQ67_o, 2) := ⟨PQ67_obj, by decide, _, PQ67_ok⟩
theorem c2_68 : Cert1 (PQ68_o, 2) := ⟨PQ68_obj, by decide, _, PQ68_ok⟩
theorem c2_69 : Cert1 (PQ69_o, 1) := ⟨PQ69_obj, by decide, _, PQ69_ok⟩
theorem c2_70 : Cert1 (PQ70_o, 1) := ⟨PQ70_obj, by decide, _, PQ70_ok⟩
theorem c2_71 : Cert1 (PQ71_o, 1) := ⟨PQ71_obj, by decide, _, PQ71_ok⟩
theorem c2_72 : Cert1 (PQ72_o, 1) := ⟨PQ72_obj, by decide, _, PQ72_ok⟩
theorem c2_73 : Cert1 (PQ73_o, 1) := ⟨PQ73_obj, by decide, _, PQ73_ok⟩
theorem c2_74 : Cert1 (PQ74_o, 1) := ⟨PQ74_obj, by decide, _, PQ74_ok⟩
theorem c2_75 : Cert1 (PQ75_o, 1) := ⟨PQ75_obj, by decide, _, PQ75_ok⟩
theorem c2_76 : Cert1 (PQ76_o, 1) := ⟨PQ76_obj, by decide, _, PQ76_ok⟩
theorem c2_77 : Cert1 (PQ77_o, 1) := ⟨PQ77_obj, by decide, _, PQ77_ok⟩
theorem c2_78 : Cert1 (PQ78_o, 1) := ⟨PQ78_obj, by decide, _, PQ78_ok⟩
theorem c2_79 : Cert1 (PQ79_o, 1) := ⟨PQ79_obj, by decide, _, PQ79_ok⟩
theorem c2_80 : Cert1 (PQ80_o, 1) := ⟨PQ80_obj, by decide, _, PQ80_ok⟩
theorem c2_81 : Cert1 (PQ81_o, 1) := ⟨PQ81_obj, by decide, _, PQ81_ok⟩
theorem c2_82 : Cert1 (PQ82_o, 1) := ⟨PQ82_obj, by decide, _, PQ82_ok⟩
theorem c2_83 : Cert1 (PQ83_o, 1) := ⟨PQ83_obj, by decide, _, PQ83_ok⟩
theorem c2_84 : Cert1 (PQ84_o, 1) := ⟨PQ84_obj, by decide, _, PQ84_ok⟩
theorem c2_85 : Cert1 (PQ85_o, 1) := ⟨PQ85_obj, by decide, _, PQ85_ok⟩
theorem c2_86 : Cert1 (PQ86_o, 1) := ⟨PQ86_obj, by decide, _, PQ86_ok⟩
theorem c2_87 : Cert1 (PQ87_o, 1) := ⟨PQ87_obj, by decide, _, PQ87_ok⟩
theorem c2_88 : Cert1 (PQ88_o, 1) := ⟨PQ88_obj, by decide, _, PQ88_ok⟩
theorem c2_89 : Cert1 (PQ89_o, 1) := ⟨PQ89_obj, by decide, _, PQ89_ok⟩
theorem c2_90 : Cert1 (PQ90_o, 1) := ⟨PQ90_obj, by decide, _, PQ90_ok⟩
theorem c2_91 : Cert1 (PQ91_o, 1) := ⟨PQ91_obj, by decide, _, PQ91_ok⟩
theorem c2_92 : Cert1 (PQ92_o, 1) := ⟨PQ92_obj, by decide, _, PQ92_ok⟩
theorem c2_93 : Cert1 (PQ93_o, 1) := ⟨PQ93_obj, by decide, _, PQ93_ok⟩
theorem c2_94 : Cert1 (PQ94_o, 1) := ⟨PQ94_obj, by decide, _, PQ94_ok⟩
theorem c2_95 : Cert1 (PQ95_o, 1) := ⟨PQ95_obj, by decide, _, PQ95_ok⟩
theorem c2_96 : Cert1 (PQ96_o, 1) := ⟨PQ96_obj, by decide, _, PQ96_ok⟩
theorem c2_97 : Cert1 (PQ97_o, 1) := ⟨PQ97_obj, by decide, _, PQ97_ok⟩
theorem c2_98 : Cert1 (PQ98_o, 1) := ⟨PQ98_obj, by decide, _, PQ98_ok⟩
theorem c2_99 : Cert1 (PQ99_o, 1) := ⟨PQ99_obj, by decide, _, PQ99_ok⟩
theorem c2_100 : Cert1 (PQ100_o, 1) := ⟨PQ100_obj, by decide, _, PQ100_ok⟩
theorem c2_101 : Cert1 (PQ101_o, 1) := ⟨PQ101_obj, by decide, _, PQ101_ok⟩
theorem c2_102 : Cert1 (PQ102_o, 1) := ⟨PQ102_obj, by decide, _, PQ102_ok⟩
theorem c2_103 : Cert1 (PQ103_o, 1) := ⟨PQ103_obj, by decide, _, PQ103_ok⟩
theorem c2_104 : Cert1 (PQ104_o, 1) := ⟨PQ104_obj, by decide, _, PQ104_ok⟩
theorem c2_105 : Cert1 (PQ105_o, 1) := ⟨PQ105_obj, by decide, _, PQ105_ok⟩
theorem c2_106 : Cert1 (PQ106_o, 1) := ⟨PQ106_obj, by decide, _, PQ106_ok⟩
theorem c2_107 : Cert1 (PQ107_o, 1) := ⟨PQ107_obj, by decide, _, PQ107_ok⟩
theorem c2_108 : Cert1 (PQ108_o, 1) := ⟨PQ108_obj, by decide, _, PQ108_ok⟩
theorem c2_109 : Cert1 (PQ109_o, 1) := ⟨PQ109_obj, by decide, _, PQ109_ok⟩
theorem c2_110 : Cert1 (PQ110_o, 1) := ⟨PQ110_obj, by decide, _, PQ110_ok⟩
theorem c2_111 : Cert1 (PQ111_o, 1) := ⟨PQ111_obj, by decide, _, PQ111_ok⟩
theorem c2_112 : Cert1 (PQ112_o, 1) := ⟨PQ112_obj, by decide, _, PQ112_ok⟩
theorem c2_113 : Cert1 (PQ113_o, 1) := ⟨PQ113_obj, by decide, _, PQ113_ok⟩

theorem pats114_ok : ∀ e ∈ pats114, Cert1 e := by
  unfold pats114; simp only [List.forall_mem_cons]
  exact ⟨c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10, c2_11, c2_12, c2_13, c2_14, c2_15, c2_16, c2_17, c2_18, c2_19, c2_20, c2_21, c2_22, c2_23, c2_24, c2_25, c2_26, c2_27, c2_28, c2_29, c2_30, c2_31, c2_32, c2_33, c2_34, c2_35, c2_36, c2_37, c2_38, c2_39, c2_40, c2_41, c2_42, c2_43, c2_44, c2_45, c2_46, c2_47, c2_48, c2_49, c2_50, c2_51, c2_52, c2_53, c2_54, c2_55, c2_56, c2_57, c2_58, c2_59, c2_60, c2_61, c2_62, c2_63, c2_64, c2_65, c2_66, c2_67, c2_68, c2_69, c2_70, c2_71, c2_72, c2_73, c2_74, c2_75, c2_76, c2_77, c2_78, c2_79, c2_80, c2_81, c2_82, c2_83, c2_84, c2_85, c2_86, c2_87, c2_88, c2_89, c2_90, c2_91, c2_92, c2_93, c2_94, c2_95, c2_96, c2_97, c2_98, c2_99, c2_100, c2_101, c2_102, c2_103, c2_104, c2_105, c2_106, c2_107, c2_108, c2_109, c2_110, c2_111, c2_112, c2_113, by simp⟩

/-- **"A pattern of the list with price `r` occurs in the star `pq` as the part `O`"** (as `occ149`) -/
def occ114 (X : Finset V5) (C : V5 → V4) (p q : V5) (O : Finset (Finset V5)) (r : ℕ) : Prop :=
  ∃ e ∈ pats114, e.2 = r ∧ ∃ (ω : ℝ) (φ : ℕ → V5), ω * ω = 1 ∧ (Occ ω X C p q φ e.1 ∨ Occ ω X C q p φ e.1) ∧ O = part φ e.1

def L114 : PatList := ⟨occ114, fun _ _ _ _ _ _ ⟨e, he, h, _⟩ => h ▸ (pats114_ok e he).2.1⟩

/-- **(P-price) for the 114 patterns.** -/
theorem price114 : PPrice L114 := by
  rintro X C p q s O r ⟨_, _, cO, hC, e, he, rfl, ω, φ, hw, h, rfl⟩
  obtain ⟨h1, h2, k, hk⟩ := pats114_ok e he
  rcases h with h | h
  · exact price_of s h1 h hw cO hC h2 hk (by simp)
  · refine (price_of s.symm h1 h hw cO hC.symm h2 hk (by simp)).trans (le_of_eq ?_)
    exact sum_congr rfl fun S _ => dmg_comm s.hX S

/-- the whole list: 114 patterns with their prices; excluded labels of one tetrahedron with price 3 (ends in either order) -/
def LCert2 : PatList := ⟨fun X C p q O r => occ114 X C p q O r ∨ (r = 3 ∧ (badTy X C p q O ∨ badTy X C q p O)), by
  rintro X C p q O r (h | ⟨rfl, _⟩)
  · exact L114.le3 X C p q O r h
  · exact le_rfl⟩

/-- **(P-price) holds for the whole list of CERT2.** -/
theorem pprice_cert2 : PPrice LCert2 := by
  rintro X C p q s O r ⟨h1, h2, h3, hC, h | ⟨rfl, h | h⟩⟩
  · exact price114 X C p q s O r ⟨h1, h2, h3, hC, h⟩
  · exact badTy_price s hC h
  · exact (badTy_price s.symm hC.symm h).trans (le_of_eq (sum_congr rfl fun S _ => dmg_comm s.hX S))

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.pprice_cert2

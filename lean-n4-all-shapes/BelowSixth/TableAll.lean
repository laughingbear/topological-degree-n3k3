import BelowSixth.TableP0
import BelowSixth.TableP1
import BelowSixth.TableP2
import BelowSixth.TableP3
import BelowSixth.TableP4
import BelowSixth.TableP5
import BelowSixth.TableR0
import BelowSixth.TableR1
import BelowSixth.TableR2
import BelowSixth.TableR3
import BelowSixth.TableR4
import BelowSixth.TableR5
import BelowSixth.TableR6
import BelowSixth.TableR7

/-!
# P707, step 3: the bound for all trees, of every size
`GP`: 5,158 forms with an entry; `GR`: 13,284 different forms without (13,696 lines of the list) (both as written out by the program star.cpp from the 134
patterns and the table of one tetrahedron; that these lists are the right ones is NOT proved here).
-/
namespace Auto
def GP : List Group := GP0 ++ GP1 ++ GP2 ++ GP3 ++ GP4 ++ GP5
def GR : List Group := GR0 ++ GR1 ++ GR2 ++ GR3 ++ GR4 ++ GR5 ++ GR6 ++ GR7

/-- **Finite part of (H1), (H2').**  Every tree built from the listed forms in which no listed combination occurs has
weight at least 10.1, an open end counted as 20 (all numbers times ten). -/
theorem trees_bound {t : ℤ} (h : Star (FormsOf GP) (FormsOf GR) t) : 101 ≤ t := by
  refine table_sound (target := 101) T0_len V0_ok (GP := GP) (GR := GR) ?_ ?_ h
  · intro g hg
    simp only [GP, List.mem_append] at hg
    rcases hg with ((((h | h) | h) | h) | h) | h
    exacts [GP0_ok g h, GP1_ok g h, GP2_ok g h, GP3_ok g h, GP4_ok g h, GP5_ok g h]
  · intro g hg
    simp only [GR, List.mem_append] at hg
    rcases hg with ((((((h | h) | h) | h) | h) | h) | h) | h
    exacts [GR0_ok g h, GR1_ok g h, GR2_ok g h, GR3_ok g h, GR4_ok g h, GR5_ok g h, GR6_ok g h, GR7_ok g h]
end Auto
#print axioms Auto.trees_bound

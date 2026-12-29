import Tuttminx.Bound
import Tuttminx.Data
import Tuttminx.Runs.R00
import Tuttminx.Runs.R01
import Tuttminx.Runs.R02
import Tuttminx.Runs.R03
import Tuttminx.Runs.R04
import Tuttminx.Runs.R05
import Tuttminx.Runs.R06
import Tuttminx.Runs.R07
import Tuttminx.Runs.R08
import Tuttminx.Runs.R09
import Tuttminx.Runs.R10
import Tuttminx.Runs.R11
import Tuttminx.Runs.R12
import Tuttminx.Runs.R13
import Tuttminx.Runs.R14
import Tuttminx.Runs.R15
import Tuttminx.Runs.R16
import Tuttminx.Runs.R17
import Tuttminx.Runs.R18
import Tuttminx.Runs.R19
import Tuttminx.Runs.R20
import Tuttminx.Runs.R21
import Tuttminx.Runs.R22
import Tuttminx.Runs.R23
import Tuttminx.Runs.R24
import Tuttminx.Runs.R25
import Tuttminx.Runs.R26
/-! # The Tuttminx can be solved in at most 465 turns

`State good F u g`: after the turns `g`, the points `F` are home. `Cap good F u n`: every such position can be solved in
at most `n` turns. Stage `i` starts with the points `s_i.F` home. Its cap follows from the caps of the two stages after it and run `i`. -/
namespace Tuttminx
/-- All points but two corners, two edges of the first kind and two of the second. -/
def last : List Nat := (List.range 180).filter fun q => s26.F.contains q || s26.pts.contains q || s26.pts.contains (rd MT q)
theorem end_ok : endOK good (s26.edges good) (indexOf (s26.edges good) true) last 11 10 10 9 2 1 = true := by native_decide
theorem capEnd : Cap good last true 0 := end_cap end_ok
theorem ok0 : specOK good s0 = true := by native_decide
theorem ok1 : specOK good s1 = true := by native_decide
theorem ok2 : specOK good s2 = true := by native_decide
theorem ok3 : specOK good s3 = true := by native_decide
theorem ok4 : specOK good s4 = true := by native_decide
theorem ok5 : specOK good s5 = true := by native_decide
theorem ok6 : specOK good s6 = true := by native_decide
theorem ok7 : specOK good s7 = true := by native_decide
theorem ok8 : specOK good s8 = true := by native_decide
theorem ok9 : specOK good s9 = true := by native_decide
theorem ok10 : specOK good s10 = true := by native_decide
theorem ok11 : specOK good s11 = true := by native_decide
theorem ok12 : specOK good s12 = true := by native_decide
theorem ok13 : specOK good s13 = true := by native_decide
theorem ok14 : specOK good s14 = true := by native_decide
theorem ok15 : specOK good s15 = true := by native_decide
theorem ok16 : specOK good s16 = true := by native_decide
theorem ok17 : specOK good s17 = true := by native_decide
theorem ok18 : specOK good s18 = true := by native_decide
theorem ok19 : specOK good s19 = true := by native_decide
theorem ok20 : specOK good s20 = true := by native_decide
theorem ok21 : specOK good s21 = true := by native_decide
theorem ok22 : specOK good s22 = true := by native_decide
theorem ok23 : specOK good s23 = true := by native_decide
theorem ok24 : specOK good s24 = true := by native_decide
theorem ok25 : specOK good s25 = true := by native_decide
theorem ok26 : specOK good s26 = true := by native_decide
theorem next0 : nextOK s0 s1.F s1.u = true := by native_decide
theorem next1 : nextOK s1 s2.F s2.u = true := by native_decide
theorem next2 : nextOK s2 s3.F s3.u = true := by native_decide
theorem next3 : nextOK s3 s4.F s4.u = true := by native_decide
theorem next4 : nextOK s4 s5.F s5.u = true := by native_decide
theorem next5 : nextOK s5 s6.F s6.u = true := by native_decide
theorem next6 : nextOK s6 s7.F s7.u = true := by native_decide
theorem next7 : nextOK s7 s8.F s8.u = true := by native_decide
theorem next8 : nextOK s8 s9.F s9.u = true := by native_decide
theorem next9 : nextOK s9 s10.F s10.u = true := by native_decide
theorem next10 : nextOK s10 s11.F s11.u = true := by native_decide
theorem next11 : nextOK s11 s12.F s12.u = true := by native_decide
theorem next12 : nextOK s12 s13.F s13.u = true := by native_decide
theorem next13 : nextOK s13 s14.F s14.u = true := by native_decide
theorem next14 : nextOK s14 s15.F s15.u = true := by native_decide
theorem next15 : nextOK s15 s16.F s16.u = true := by native_decide
theorem next16 : nextOK s16 s17.F s17.u = true := by native_decide
theorem next17 : nextOK s17 s18.F s18.u = true := by native_decide
theorem next18 : nextOK s18 s19.F s19.u = true := by native_decide
theorem next19 : nextOK s19 s20.F s20.u = true := by native_decide
theorem next20 : nextOK s20 s21.F s21.u = true := by native_decide
theorem next21 : nextOK s21 s22.F s22.u = true := by native_decide
theorem next22 : nextOK s22 s23.F s23.u = true := by native_decide
theorem next23 : nextOK s23 s24.F s24.u = true := by native_decide
theorem next24 : nextOK s24 s25.F s25.u = true := by native_decide
theorem next25 : nextOK s25 s26.F s26.u = true := by native_decide
theorem next26 : nextOK s26 last true = true := by native_decide
theorem cap26 : Cap good s26.F s26.u 32 := full_ok ok26 next26 capEnd run26
theorem cap25 : Cap good s25.F s25.u 41 := link_ok ok25 ok26 next25 next26 cap26 capEnd (by decide) run25
theorem cap24 : Cap good s24.F s24.u 57 := link_ok ok24 ok25 next24 next25 cap25 cap26 (by decide) run24
theorem cap23 : Cap good s23.F s23.u 70 := link_ok ok23 ok24 next23 next24 cap24 cap25 (by decide) run23
theorem cap22 : Cap good s22.F s22.u 78 := link_ok ok22 ok23 next22 next23 cap23 cap24 (by decide) run22
theorem cap21 : Cap good s21.F s21.u 93 := link_ok ok21 ok22 next21 next22 cap22 cap23 (by decide) run21
theorem cap20 : Cap good s20.F s20.u 106 := link_ok ok20 ok21 next20 next21 cap21 cap22 (by decide) run20
theorem cap19 : Cap good s19.F s19.u 128 := link_ok ok19 ok20 next19 next20 cap20 cap21 (by decide) run19
theorem cap18 : Cap good s18.F s18.u 142 := link_ok ok18 ok19 next18 next19 cap19 cap20 (by decide) run18
theorem cap17 : Cap good s17.F s17.u 157 := link_ok ok17 ok18 next17 next18 cap18 cap19 (by decide) run17
theorem cap16 : Cap good s16.F s16.u 177 := link_ok ok16 ok17 next16 next17 cap17 cap18 (by decide) run16
theorem cap15 : Cap good s15.F s15.u 193 := link_ok ok15 ok16 next15 next16 cap16 cap17 (by decide) run15
theorem cap14 : Cap good s14.F s14.u 211 := link_ok ok14 ok15 next14 next15 cap15 cap16 (by decide) run14
theorem cap13 : Cap good s13.F s13.u 228 := link_ok ok13 ok14 next13 next14 cap14 cap15 (by decide) run13
theorem cap12 : Cap good s12.F s12.u 247 := link_ok ok12 ok13 next12 next13 cap13 cap14 (by decide) run12
theorem cap11 : Cap good s11.F s11.u 264 := link_ok ok11 ok12 next11 next12 cap12 cap13 (by decide) run11
theorem cap10 : Cap good s10.F s10.u 284 := link_ok ok10 ok11 next10 next11 cap11 cap12 (by decide) run10
theorem cap9 : Cap good s9.F s9.u 302 := link_ok ok9 ok10 next9 next10 cap10 cap11 (by decide) run9
theorem cap8 : Cap good s8.F s8.u 322 := link_ok ok8 ok9 next8 next9 cap9 cap10 (by decide) run8
theorem cap7 : Cap good s7.F s7.u 341 := link_ok ok7 ok8 next7 next8 cap8 cap9 (by decide) run7
theorem cap6 : Cap good s6.F s6.u 363 := link_ok ok6 ok7 next6 next7 cap7 cap8 (by decide) run6
theorem cap5 : Cap good s5.F s5.u 379 := link_ok ok5 ok6 next5 next6 cap6 cap7 (by decide) run5
theorem cap4 : Cap good s4.F s4.u 400 := link_ok ok4 ok5 next4 next5 cap5 cap6 (by decide) run4
theorem cap3 : Cap good s3.F s3.u 419 := link_ok ok3 ok4 next3 next4 cap4 cap5 (by decide) run3
theorem cap2 : Cap good s2.F s2.u 436 := link_ok ok2 ok3 next2 next3 cap3 cap4 (by decide) run2
theorem cap1 : Cap good s1.F s1.u 455 := link_ok ok1 ok2 next1 next2 cap2 cap3 (by decide) run1
theorem cap0 : Cap good s0.F s0.u 465 := link_ok ok0 ok1 next0 next1 cap1 cap2 (by decide) run0

/-- Every position that turns can reach can be solved in at most 465 turns. -/
theorem tuttminx_upper_bound : SolvableWithin all all 465 := solvable (show Cap good [] false 465 from cap0)
end Tuttminx
#print axioms Tuttminx.tuttminx_upper_bound

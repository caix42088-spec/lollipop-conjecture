import RootTest
import TinyForest
namespace Lollipop.SparseCore
open Assembly Assembly.Forest
abbrev facts (N h a z : Nat) : Prop :=
  let m := (N:Rat)+Assembly.choose h-a
  let t := ((N-h:Nat):Rat)
  4 ≤ h ∧ h ≤ 7 ∧ h ≤ N ∧ 0 ≤ reserve m t ∧
  (z:Rat) ≤ 6*((Short.target N).value-outwardP N m t)

def Verified (N h a : Nat) : Prop :=
  ∃ z, facts N h a z ∧ ∃ codes, testFamily N h a z codes = true
end Lollipop.SparseCore

-- SPDX-License-Identifier: MIT
-- Deliberately corrupted records are rejected by the same kernel checkers.
import exactPositive
import exactProducts

namespace Audit.ExactRejectTest
namespace Signs
open Audit.Positive

def wrongConstant : Entry :=
  let r := entries[3]
  (r.1,(1,.num 1)::r.2)
def wrongTarget : Entry :=
  let r := entries[1]
  ((r.1.1,r.1.2.1,0x600208b8,r.1.2.2.2.1,r.1.2.2.2.2),r.2)
def wrongKey : Entry :=
  let r := entries[5]
  ((entries[0].1.1,r.1.2),r.2)
theorem rejects : check wrongConstant = false ∧ check wrongTarget = false ∧
    check wrongKey = false := by decide +kernel
#print axioms rejects
end Signs

namespace Multiple
open Audit.Products
def incomplete (n : Nat) (r : Entry) := check n (r.1,r.2.drop 1)
theorem rejects : entries18.any (incomplete 18) = false ∧
    entries19.any (incomplete 19) = false := by decide +kernel
#print axioms rejects
end Multiple

theorem disjoint : (Audit.Products.keys18 ++ Audit.Positive.keys).Nodup := by
  decide +kernel
#print axioms disjoint
end Audit.ExactRejectTest

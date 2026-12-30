-- SPDX-License-Identifier: MIT
-- Shared encoding with the orientation certificates in auditSigns.
import orchard_verify

namespace Classify.Keys
open Orchard

def digit (x : Nat) : V := Fin.ofNat 12 (x % 16)
def triple (x : Nat) : Triple :=
  (digit (x >>> 8), digit (x >>> 4), digit x)

def unpack {α : Type} (f : Nat → α) (bits : Nat) : Nat → Nat → List α
  | 0, _ => []
  | k+1, x => f x :: unpack f bits k (x >>> bits)

def row (n key : Nat) := unpack triple 12 n key

end Classify.Keys

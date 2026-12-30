/- SPDX-License-Identifier: MIT
   The finite replay is a Lean program. Its mathematical checker is
   Circles.GlobalPack.check, with soundness proved in globalPack.lean. -/
import globalPack

open Circles.GlobalPack

def classes : Nat → List Nat → Option (List Family × List Nat)
  | 0, xs => some ([],xs)
  | _+1, [] => none
  | n+1, k::xs => do
    let c := xs.take k
    guard (c.length == k)
    let (cs,ys) ← classes n (xs.drop k)
    return (c::cs,ys)

partial def parseCert : List Nat → Option (Cert × List Nat)
  | [] | [0] => none
  | 0::k::xs => do
    let (cs,ys) ← classes k xs
    return (.cover cs,ys)
  | x::xs => do
    let (l,ys) ← parseCert xs
    let (r,zs) ← parseCert ys
    return (.branch x l r,zs)

def parse (row code : String) : Option (Family × Nat × Cert) := do
  let k::c ← (row.splitOn " ").mapM String.toNat? | none
  let (z,[]) ← parseCert (← (code.splitOn " ").mapM String.toNat?) | none
  return (c,k,z)

def inputs (path : String) : IO (Std.HashSet String) := do
  let h ← IO.FS.Handle.mk path .read
  let mut seen : Std.HashSet String := {}
  let mut n := 0
  repeat
    let x ← h.getLine
    if x.isEmpty then break
    n := n+1
    seen := seen.insert x.trimAscii.toString
  IO.println s!"Raw rows {n}, distinct rows {seen.size}"
  unless n==51664 && seen.size==12763 do throw <| IO.userError "Unexpected input census"
  return seen

def main (args : List String) : IO Unit := do
  let [raw,certs] := args | throw <| IO.userError "Need a raw and a certificate path"
  let mut seen ← inputs raw
  let h ← IO.FS.Handle.mk certs .read
  let mut n := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    n := n+1
    let [row,code] := line.trimAscii.toString.splitOn "|" |
      throw <| IO.userError s!"Malformed line {n}"
    unless seen.contains row do throw <| IO.userError s!"Unknown or repeated row {n}"
    seen := seen.erase row
    let some (c,k,z) := parse row code | throw <| IO.userError s!"Malformed certificate {n}"
    unless check z c k do throw <| IO.userError s!"Failed certificate {n}"
    if n%2000==0 then IO.println s!"Checked {n}"
  unless seen.isEmpty do throw <| IO.userError s!"Missing {seen.size} rows"
  IO.println s!"Checked every distinct row ({n})"


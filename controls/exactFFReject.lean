/- SPDX-License-Identifier: MIT
  Guard against accidentally accepting an incorrect rational recovery,
  a failed residual identity, or an omitted direction test. -/
import exactFFPart0

namespace Circles.FreeFree
namespace Negative

def wrongRecovery : Cert := {pair00_0[0].2 with U := [1]}
def wrongScalar : Cert := {pair00_0[1].2 with scalar := 0}
def missing : Cert := {pair00_0[1].2 with terms := []}

theorem rejected :
    wrongRecovery.ok m0 m0 pair00_0[0].1 = false ∧
    wrongScalar.ok m0 m0 pair00_0[1].1 = false ∧
    missing.ok m0 m0 pair00_0[1].1 = false := by
  decide +kernel

#print axioms rejected
end Negative
end Circles.FreeFree

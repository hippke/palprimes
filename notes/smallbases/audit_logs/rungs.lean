import B3High.Cert
#eval ((B3High.certs.map fun C => (C.rungs.map fun r => r.fns.length).sum).sum, B3High.certs.length, B3High.levels.length)
#eval (B3High.certs.map fun C => (C.rungs.map fun r => r.fns.countP fun f => f.s != 0).sum).sum
open B3High in
#eval (certs.map fun C => (C.rungs.map fun r => (List.range 14).countP fun i => !vacOK C.z (r.fns.getD i ⟨0, []⟩) (i+1) (tauN r.lev (i+1))).sum).sum

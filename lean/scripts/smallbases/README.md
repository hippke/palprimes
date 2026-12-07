# Scripts for the bases 2, 3 and 4, and for KappaP

`check.sh` builds the libraries `B3Block`, `B3High`, `B3Level`, `B4Block`, `B4Level`, `B2Level`, `B2Cons`, `KappaP`, `SmallBases`, prints the axioms of the
public theorems (`scripts/axioms.lean`) and scans the sources for forbidden constructs. Run it from anywhere.

The other files generate certificate items. The proof does not depend on them: the Lean files hold all the data, and Lean
checks every inequality. Run in `lean/`; plain `python3`, no packages. All outputs are identical byte for byte.

| command | reproduces |
|---|---|
| `python3 scripts/smallbases/B3Block/gen_A.py AW2` (to `AW5`) `> B3Block/Items/AW2.lean` | Bernstein certificates of the polynomials of degree 8 |
| `scripts/smallbases/B3Block/gen_B.sh BW1` (to `BW5`) `> B3Block/Items/BW1.lean` | norm conditions (uses `gen_norm.py`, `norm_header.lean`) |
| `python3 scripts/smallbases/B3High/gen_A.py AP1` (to `AP7`) `> B3High/Items/AP1.lean` | Bernstein certificates of the polynomials of degree 14 |
| `python3 scripts/smallbases/B3High/gen_A.py data` | the polynomials `QP1` to `QP7` in `B3High/Data.lean` (pasted) |
| `python3 scripts/smallbases/B3High/gen_cert.py` | writes `B3High/Cert.lean` (uses `auto14.py`) |
| `python3 scripts/smallbases/B4Block/gen.py A2` (`A3`, `B1`, `B2`, `B3`, `F04`) `> B4Block/Items/A2.lean` | base-4 certificates |
| `python3 scripts/smallbases/B4Block/gen_data.py` | the polynomials `z1` to `z3`, `Q1` to `Q3` in `B4Block/Defs.lean` (pasted) |
| `python3 scripts/smallbases/B2Level/gen_cert.py write` | writes `B2Level/Cert.lean` and `B2Level/Cert/P1.lean` to `P8.lean`; without `write` it only reports the margins |
| `python3 scripts/smallbases/B2Level/gen_A.py AP1` (to `AP8`) `> B2Level/Items/AP1.lean` | Bernstein certificates of the base-2 polynomials of degree 10 |
| `python3 scripts/smallbases/B2Level/gen_A.py data > B2Level/Data.lean` | the polynomials `QP1` to `QP8` |

`B2Cons` and `KappaP` have no generated certificates. (`B2Cons/Shape.lean` was derived once from files of `Omega3` and `B3Level` by a script that
is not kept; it is an ordinary proof file.)

Inputs: `B2Level/cert_H10.json`, `B3High/cert_H14.json` and `B4Block/instances.json`, found by numerical optimisation (not included: it only produced
candidates). Comments in the generated Lean files name the scripts by their old paths (`scripts/gen_cert.py`, ...).

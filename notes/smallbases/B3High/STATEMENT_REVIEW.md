# Review of the main statement

`MainTheorem` (Statements.lean):
∀ K, 400 ∣ K → 10^556 ≤ K → ∃ μ, IsBlock digitF 14 K μ ∧ ∀ N M, M·K ≤ N → carryNu 14 K μ N M ≤ 3^(-(6801/10000)·(K·M)).

- **Same shape as `B3Block.MainTheorem1`**, with 8 → 14, 6739 → 6801, 200 → 400, 10^294 → 10^556. `IsBlock`, `digitF`, `carryNu` are the definitions of `B3Block`, unchanged. `../main/STATEMENT_REVIEW.md` reviews them.
- **What the level package consumes:** some K ≥ 1, a block and a rate strictly above 17/25. `consumer` in `TestStatements.lean` derives exactly that (K = 400·10^556, ρ = 6801/10000). Its block has degree 14, so the level package must allow H = 14 or general H.
- **Not vacuous:** the hypotheses on K are satisfiable (used in `consumer`). The bound on ν is the content (the point mass is a block with ν = 1).
- **Not obviously false:** ψ ≤ 0.6822 at H = 14 is R's numerical value of the linear programme; 0.6801 lies below it. R 4.4 proves that such a block must use the digits ±10 and ±7 or ±14, so carries cannot be avoided; the degree-14 laws here may use them all.
- **Real power:** `(3:ℝ)^(x:ℝ)` is `Real.rpow`. At M = 0 both sides are 1.

Names: `B3High.main : B3High.MainTheorem` (in `Final.lean`) and `B3Block.main` live in different namespaces; both packages can be imported together.

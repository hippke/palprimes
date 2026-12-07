import Mathlib
/-! Evaluation of the definitions on small cases, Mathlib only. -/
def isK (b n : ℕ) : Bool := decide (∀ i < 37 * (Nat.digits b n).length / 100,
    (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0)
def isP (b m : ℕ) : Bool := (Nat.digits b m).reverse == Nat.digits b m
def Om (n : ℕ) : ℕ := n.primeFactorsList.length
example (n : ℕ) : Om n = ArithmeticFunction.cardFactors n := rfl
-- |n - m| < n^(13/100), in integers
def near (b n : ℕ) : Bool := (List.range (2 * n + 3)).any fun m => isP b m && ((n - m) + (m - n)) ^ 100 < n ^ 13
def palEx (b f n : ℕ) : Bool := (List.range b.succ).length != 0 &&
  ((List.range (b ^ f)).any fun r => isP b (n / b ^ f * b ^ f + r))
def cnt (p : ℕ → Bool) (l u : ℕ) := ((List.range u).filter fun n => l ≤ n && p n).length
def lst (p : ℕ → Bool) (l u : ℕ) := (List.range u).filter fun n => l ≤ n && p n
#eval ("κ-pal counts base 3, L = 1..9", (List.range 9).map fun k => (k + 1, cnt (isK 3) (3 ^ k) (3 ^ (k + 1))))
#eval ("κ-pal counts base 10, L = 1..5", (List.range 5).map fun k => (k + 1, cnt (isK 10) (10 ^ k) (10 ^ (k + 1))))
#eval ("κ-pal base 3, L = 3, as digits low first", (lst (isK 3) 9 27).map (Nat.digits 3))
#eval ("κ-pal base 10, L = 3, Ω ≤ 2", lst (fun n => isK 10 n && Om n ≤ 2) 100 1000)
#eval ("Ω ≤ 2 κ-pal counts base 3", (List.range 9).map fun k => (k + 1, cnt (fun n => isK 3 n && Om n ≤ 2) (3 ^ k) (3 ^ (k + 1))))
#eval ("near base 10, up to 320", lst (near 10) 0 320)
#eval ("near base 3, up to 100", lst (near 3) 0 100)
#eval ("near, Ω ≤ 2, base 3 and 10 up to 320", lst (fun n => near 3 n && Om n ≤ 2 && n ≠ 0) 0 320, lst (fun n => near 10 n && Om n ≤ 2 && n ≠ 0) 0 320)
#eval ("not near, base 10", lst (fun n => !near 10 n) 0 130)
#eval ("PalExcept 3, f = 1, 5 digits", lst (palEx 3 1) 81 243)
#guard !isK 10 100 && isK 10 101 && isK 10 1231 && !isK 10 123452 && isK 10 123921 && !isK 10 123931
#guard Om 8 = 3 && Om 1 = 0

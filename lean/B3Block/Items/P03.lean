import B3Block.Statements

namespace B3Block.P03
open B3Block Finset
end B3Block.P03

theorem B3Block.itemP03 : B3Block.ItemP03 := by
  intro H n ι s w μ T hw hsum hP
  refine
    { nonneg := fun v => Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ((hP i hi).nonneg v)
      supp := fun v hv => Finset.sum_eq_zero fun i hi => by rw [(hP i hi).supp v hv, mul_zero]
      symm := fun v => Finset.sum_congr rfl fun i hi => by rw [(hP i hi).symm v]
      one := by
        calc
          ∑ i ∈ s, w i * T i 0 = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i hi => by rw [(hP i hi).one]
          _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i _ => mul_one (w i)
          _ = 1 := hsum
      char := fun x => ?_ }
  push_cast
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, (hP i hi).char x]

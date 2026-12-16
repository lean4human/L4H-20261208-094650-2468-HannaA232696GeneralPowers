import Target
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open PowerSeries
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/- Paul D. Hanna's congruence in the example of OEIS A232696.
   The proof lifts the bound one power of two at a time using parity
   of multinomial coefficients and a linearized recurrence. -/

noncomputable def facCoeff (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n A

def IntegralAt (A : PowerSeries ℚ) (n : ℕ) : Prop :=
  ∃ z : ℤ, facCoeff A n = (z : ℚ)

theorem facCoeff_derivative (A : PowerSeries ℚ) (n : ℕ) :
    facCoeff (derivative A) n = facCoeff A (n+1) := by
  unfold facCoeff
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

theorem facCoeff_term (n i j : ℕ) (h : i + j = n) (x y : ℚ) :
    (n.factorial : ℚ) * (x * y) =
      (n.choose i : ℚ) * ((i.factorial : ℚ) * x) * ((j.factorial : ℚ) * y) := by
  have e := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [show n - i = j by omega] at e
  rw [← e]
  push_cast
  ring

theorem facCoeff_mul (A B : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A * B) n = ∑ ij ∈ Finset.antidiagonal n,
      (n.choose ij.1 : ℚ) * facCoeff A ij.1 * facCoeff B ij.2 := by
  unfold facCoeff
  rw [coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij h => facCoeff_term n ij.1 ij.2
    (Finset.mem_antidiagonal.mp h) _ _

theorem facCoeff_subst_X_mul (A B : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A.subst (X * B)) n = ∑ j ∈ Finset.range (n+1),
      (n.choose j : ℚ) * facCoeff A j * facCoeff (B^j) (n-j) := by
  have hs : HasSubst (X * B) := HasSubst.of_constantCoeff_zero' (by simp)
  unfold facCoeff
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_pow, coeff_X_pow_mul', ite_eq_left h, smul_eq_mul]
    exact facCoeff_term n j (n-j) (by omega) _ _
  · intro j hj
    by_contra h
    have hjn : ¬ j ≤ n := by simpa using h
    apply hj
    change coeff j A • coeff n ((X * B) ^ j) = 0
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right hjn, smul_zero]

noncomputable def bellQ (H : PowerSeries ℚ) (n m : ℕ) : ℚ :=
  facCoeff (H ^ m) n / (m.factorial : ℚ)


theorem bellQ_X_mul (F : PowerSeries ℚ) (n m : ℕ) (h : m ≤ n) :
    bellQ (X * F) n m = (n.choose m : ℚ) * facCoeff (F ^ m) (n-m) := by
  unfold bellQ facCoeff
  rw [mul_pow, coeff_X_pow_mul', ite_eq_left h,
    ← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply (div_eq_iff hm).2
  ring

theorem facCoeff_subst_bell (A F : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A.subst (X * F)) n = ∑ j ∈ Finset.range (n+1),
       facCoeff A j * bellQ (X * F) n j := by
  rw [facCoeff_subst_X_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bellQ_X_mul F n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

theorem Integral.sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ⟨x+y, by rw [Finset.sum_insert hi, hx, hy, Int.cast_add]⟩

theorem Integral.product {A B : PowerSeries ℚ} {n : ℕ}
    (hA : ∀ i ≤ n, IntegralAt A i) (hB : ∀ i ≤ n, IntegralAt B i) :
    IntegralAt (A * B) n := by
  unfold IntegralAt
  rw [facCoeff_mul]
  apply Integral.sum
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  obtain ⟨x, hx⟩ := hA ij.1 (by omega)
  obtain ⟨y, hy⟩ := hB ij.2 (by omega)
  exact ⟨(n.choose ij.1 : ℤ) * x * y, by rw [hx, hy]; push_cast; rfl⟩

theorem Integral.one (n : ℕ) : IntegralAt 1 n := by
  by_cases h : n = 0
  · exact ⟨1, by simp [facCoeff, h]⟩
  · exact ⟨0, by simp [facCoeff, coeff_one, h]⟩

theorem Integral.pow {A : PowerSeries ℚ} {n : ℕ} (r : ℕ)
    (hA : ∀ i ≤ n, IntegralAt A i) : IntegralAt (A^r) n := by
  induction r generalizing n with
  | zero => rw [pow_zero]; exact Integral.one n
  | succ r ih =>
    rw [pow_succ]
    exact Integral.product (fun _ hi => ih fun j hj => hA j (hj.trans hi)) hA


theorem Integral.zero {A : PowerSeries ℚ} (hc : constantCoeff A = 1) :
    IntegralAt A 0 :=
  ⟨1, by simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]⟩

theorem Integral.deriv {A : PowerSeries ℚ} {n : ℕ} (ha : IntegralAt A (n+1)) :
    IntegralAt (derivative A) n := by
  unfold IntegralAt
  rw [facCoeff_derivative]
  exact ha

theorem Hanna04.reverse (A : PowerSeries ℚ) (hc : constantCoeff A = 1)
    (he : derivative A = A.subst (X * (derivative A)⁻¹)) :
    (derivative A).subst (X * A) = A := by
  have hs : HasSubst (X * (derivative A)⁻¹) := HasSubst.of_constantCoeff_zero' (by simp)
  have ht : HasSubst (X * A) := HasSubst.of_constantCoeff_zero' (by simp)
  have h0 : constantCoeff (derivative A) = 1 := by
    rw [he, ← coeff_zero_eq_constantCoeff_apply]
    have e := facCoeff_subst_X_mul A (derivative A)⁻¹ 0
    simpa [facCoeff, coeff_zero_eq_constantCoeff_apply, hc] using e
  have u : IsUnit (coeff 1 (X * A)) := by
    rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul', ite_eq_left le_rfl]
    simp [coeff_zero_eq_constantCoeff_apply, hc]
  have back : (X * A).subst (X * (derivative A)⁻¹) = X := by
    rw [subst_mul hs, subst_X hs, ← he, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [h0]), mul_one]
  have fwd := subst_eq_X_of_subst_eq_X (X*A) (by simp) u hs back
  rw [he, subst_comp_subst_apply hs ht, fwd, X_subst]

theorem Integral.hanna04 (A : PowerSeries ℚ) (hc : constantCoeff A = 1)
    (he : (derivative A).subst (X * A) = A) : ∀ n, IntegralAt A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Integral.zero hc
    | succ n =>
      have eq := facCoeff_subst_X_mul (derivative A) A n
      rw [he, Finset.sum_range_succ, facCoeff_derivative, Nat.sub_self,
        Nat.choose_self, Nat.cast_one, one_mul] at eq
      have last : facCoeff (A ^ n) 0 = 1 := by
        simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]
      rw [last, mul_one] at eq
      have hsum : ∃ z : ℤ, ∑ j ∈ Finset.range n,
          (n.choose j : ℚ) * facCoeff (derivative A) j * facCoeff (A ^ j) (n-j) = (z : ℚ) := by
        apply Integral.sum
        intro j hj
        have hjn := Finset.mem_range.mp hj
        obtain ⟨x,hx⟩ := Integral.deriv (ih (j+1) (by omega))
        obtain ⟨y,hy⟩ := Integral.pow (A := A) (n := n-j) j (fun i hi => ih i (by omega))
        exact ⟨(n.choose j : ℤ)*x*y, by rw [hx,hy]; push_cast; rfl⟩
      obtain ⟨x,hx⟩ := ih n (by omega)
      obtain ⟨y,hy⟩ := hsum
      rw [hx,hy] at eq
      exact ⟨x-y, by rw [Int.cast_sub, eq, add_sub_cancel_left]⟩

theorem Hanna04.even_power (A : PowerSeries ℚ) (ha : ∀ n, IntegralAt A n)
    (j d : ℕ) (hj : j % 2 = 0) (hd : d ≠ 0) :
    ∃ z : ℤ, facCoeff (A ^ j) d = 2 * (z : ℚ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hp : IntegralAt (A^(j-1) * derivative A) t :=
    Integral.product (fun _ _ => Integral.pow _ (fun _ _ => ha _))
      (fun _ _ => Integral.deriv (ha _))
  obtain ⟨z,hz⟩ := hp
  refine ⟨(↑(j/2) : ℤ) * z, ?_⟩
  rw [← facCoeff_derivative, derivative_pow, mul_assoc, Int.cast_mul, ← hz, Int.cast_natCast]
  unfold facCoeff
  rw [coeff_natCast_mul]
  have e : (j : ℚ) = 2 * ((j/2 : ℕ) : ℚ) := by
    exact_mod_cast (show j = 2 * (j / 2) by omega)
  rw [e]
  ring

theorem Hanna04.pow_parity (A : PowerSeries ℚ) (ha : ∀ n, IntegralAt A n)
    (hc : constantCoeff A = 1) (j d : ℕ) :
    ∃ z : ℤ, facCoeff (A ^ j) d =
      (if d = 0 then 1 else if j % 2 = 1 then facCoeff A d else 0) + 2 * (z : ℚ) := by
  by_cases hd : d = 0
  · exact ⟨0, by simp [hd, facCoeff, coeff_zero_eq_constantCoeff_apply, hc]⟩
  by_cases hj : j % 2 = 1
  · rw [ite_eq_right hd, ite_eq_left hj]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [pow_succ, facCoeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => (d.choose i : ℚ) * facCoeff (A^m) i * facCoeff A k),
      Finset.sum_range_succ']
    have hi : ∃ z : ℤ, ∑ i ∈ Finset.range d,
        (d.choose (i+1) : ℚ) * facCoeff (A^m) (i+1) * facCoeff A (d-(i+1)) / 2 = (z : ℚ) := by
      apply Integral.sum
      intro i _
      obtain ⟨x,hx⟩ := Hanna04.even_power A ha m (i+1) (by omega) (by omega)
      obtain ⟨y,hy⟩ := ha (d-(i+1))
      refine ⟨(d.choose (i+1) : ℤ) * x * y, ?_⟩
      rw [hx,hy]
      push_cast
      ring
    obtain ⟨z,hz⟩ := hi
    have h0 : facCoeff (A^m) 0 = 1 := by
      simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]
    refine ⟨z, ?_⟩
    simp only [h0, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_comm, ← hz, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  · simp only [ite_eq_right hd, ite_eq_right hj, zero_add]
    exact Hanna04.even_power A ha j d (by omega) hd

theorem Hanna04.sum_int_mul {ι : Type} (s : Finset ι) (f : ι → ℚ) (q : ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = q * z) : ∃ z : ℤ, ∑ i ∈ s, f i = q * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ⟨x+y, by rw [Finset.sum_insert hi, hx, hy, Int.cast_add, mul_add]⟩

theorem Hanna04.pow_diff (A B : PowerSeries ℚ) (ha : ∀ i, IntegralAt A i)
    (hb : ∀ i, IntegralAt B i) (q : ℚ)
    (hd : ∀ i, ∃ z : ℤ, facCoeff A i - facCoeff B i = q * z) (j d : ℕ) :
    ∃ z : ℤ, facCoeff (A^j) d - facCoeff (B^j) d = q * z := by
  induction j generalizing d with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    rw [pow_succ, pow_succ, facCoeff_mul, facCoeff_mul, ← Finset.sum_sub_distrib]
    apply Hanna04.sum_int_mul
    intro p _
    obtain ⟨x,hx⟩ := ih p.1
    obtain ⟨y,hy⟩ := hd p.2
    obtain ⟨u,hu⟩ := ha p.2
    obtain ⟨v,hv⟩ := Integral.pow (A := B) (n := p.1) j (fun i _ => hb i)
    refine ⟨(d.choose p.1 : ℤ) * (x*u+v*y), ?_⟩
    rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy, hv]
    rw [sub_eq_iff_eq_add.mp hy] at hu
    rw [show facCoeff B p.2 = (u : ℚ) - q * y from by rw [← hu]; ring]
    push_cast
    ring

theorem Hanna04.sq_diff (A B : PowerSeries ℚ) (hb : ∀ i, IntegralAt B i)
    (q : ℚ) (he : ∃ t : ℤ, q = 2 * t)
    (hd : ∀ i, ∃ z : ℤ, facCoeff A i - facCoeff B i = q * z) (d : ℕ) :
    ∃ z : ℤ, facCoeff (A^2) d - facCoeff (B^2) d = q * (2 * z) := by
  obtain ⟨t,ht⟩ := he
  have e : A^2 - B^2 = (A-B)*(A+B) := by ring
  rw [show facCoeff (A^2) d - facCoeff (B^2) d = facCoeff (A^2 - B^2) d by
    simp [facCoeff, mul_sub], e, facCoeff_mul]
  simp_rw [← mul_assoc q (2:ℚ)]
  apply Hanna04.sum_int_mul
  intro p _
  obtain ⟨x,hx⟩ := hd p.1
  obtain ⟨y,hy⟩ := hd p.2
  obtain ⟨v,hv⟩ := hb p.2
  refine ⟨(d.choose p.1 : ℤ) * x * (t*y+v), ?_⟩
  rw [show facCoeff (A-B) p.1 = q * x from by simpa [facCoeff, mul_sub] using hx,
      show facCoeff (A+B) p.2 = facCoeff A p.2 + facCoeff B p.2 from by simp [facCoeff, mul_add],
      sub_eq_iff_eq_add.mp hy, hv, ht]
  push_cast
  ring

def Hanna04.outerParity (j d : ℕ) : ℤ :=
  if d = 0 then 1 else if j % 2 = 1 then (if d ≤ 3 then 1 else 0) else 0

def Hanna04.linearTerm (h : ℕ → ℤ) (n j : ℕ) : ℤ :=
  (n.choose j : ℤ) * (h (j+1) * Hanna04.outerParity j (n-j) +
    (if j = 1 then h (n-j) else 0))

theorem Hanna04.linear (A B : PowerSeries ℚ) (a b h : ℕ → ℤ)
    (q : ℤ) (hq : 2 ∣ q)
    (ha : ∀ i, facCoeff A i = (a i : ℚ)) (hb : ∀ i, facCoeff B i = (b i : ℚ))
    (hs : ∀ i, a i = b i + q * h i) (ha0 : a 0 = 1)
    (hp : ∀ i, b i % 2 = if i ≤ 3 then 1 else 0) (n j : ℕ) :
    ∃ z : ℤ, (n.choose j : ℚ) * a (j+1) * facCoeff (A^j) (n-j) -
      (n.choose j : ℚ) * b (j+1) * facCoeff (B^j) (n-j) =
      (q : ℚ) * ((linearTerm h n j : ℚ) + 2 * z) := by
  let d := n-j
  have haI : ∀ i, IntegralAt A i := fun i => ⟨a i, ha i⟩
  have hbI : ∀ i, IntegralAt B i := fun i => ⟨b i, hb i⟩
  have hd (i : ℕ) : facCoeff A i - facCoeff B i = (q : ℚ) * h i := by
    rw [ha,hb,hs]; push_cast; ring
  have hqc : ∃ t : ℤ, (q : ℚ) = 2 * t := by
    obtain ⟨t,ht⟩ := hq
    exact ⟨t, by exact_mod_cast ht⟩
  have dif (i : ℕ) : ∃ z : ℤ, facCoeff A i - facCoeff B i = (q : ℚ) * z :=
    ⟨h i, hd i⟩
  have hc : constantCoeff A = 1 := by
    simpa [facCoeff, coeff_zero_eq_constantCoeff_apply, ha0] using ha 0
  have outer : ∃ z : ℤ, facCoeff (A^j) d = (outerParity j d : ℚ) + 2 * z := by
    obtain ⟨z,hz⟩ := Hanna04.pow_parity A haI hc j d
    by_cases hd0 : d = 0
    · exact ⟨z, by simpa [outerParity, hd0] using hz⟩
    by_cases hj : j % 2 = 1
    · simp only [ite_eq_right hd0, ite_eq_left hj] at hz
      have e : a d = outerParity j d + 2 * (a d / 2) := by
        simp only [outerParity, ite_eq_right hd0, ite_eq_left hj]
        have ee := hs d
        have ep := hp d
        have ev : 2 ∣ q * h d := dvd_mul_of_dvd_left hq _
        omega
      refine ⟨a d / 2 + z, ?_⟩
      rw [hz,ha]
      conv_lhs => rw [e]
      push_cast
      ring
    · exact ⟨z, by simpa [outerParity, hd0, hj] using hz⟩
  have inner : ∃ z : ℤ, (b (j+1) : ℚ) * (facCoeff (A^j) d - facCoeff (B^j) d) =
      (q : ℚ) * (((if j = 1 then h d else 0 : ℤ) : ℚ) + 2 * z) := by
    by_cases hj : j = 1
    · subst j
      have hb2 : b 2 = 1 + 2 * (b 2 / 2) := by
        have H := hp 2
        omega
      refine ⟨(b 2 / 2) * h d, ?_⟩
      simp only [pow_one, hd, ite_true, Nat.reduceAdd]
      conv_lhs => rw [hb2]
      push_cast
      ring
    simp only [ite_eq_right hj, Int.cast_zero, zero_add]
    by_cases hj0 : j = 0
    · exact ⟨0, by simp [hj0]⟩
    by_cases hj2 : j = 2
    · subst j
      obtain ⟨z,hz⟩ := Hanna04.sq_diff A B hbI q hqc dif d
      exact ⟨b 3 * z, by rw [hz, Int.cast_mul]; ring⟩
    obtain ⟨z,hz⟩ := Hanna04.pow_diff A B haI hbI q dif j d
    have hbe : b (j+1) = 2 * (b (j+1) / 2) := by
      have H := hp (j+1)
      omega
    refine ⟨(b (j+1) / 2) * z, ?_⟩
    rw [hz]
    conv_lhs => rw [hbe]
    push_cast
    ring
  obtain ⟨x,hx⟩ := outer
  obtain ⟨y,hy⟩ := inner
  refine ⟨(n.choose j : ℤ) * (h (j+1) * x + y), ?_⟩
  unfold linearTerm
  rw [hs,Int.cast_add,Int.cast_mul]
  dsimp [d] at hx hy
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_mul,
    Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_mul]
  linear_combination (n.choose j : ℚ) * hy + (n.choose j : ℚ) * q * h (j+1) * hx

theorem Hanna04.lift_aux (A B : PowerSeries ℚ) (a b h : ℕ → ℤ) {k : ℕ}
    (hk : 0 < k) (he : (derivative A).subst (X*A) = A)
    (ha : ∀ j, facCoeff A j = (a j : ℚ)) (hb : ∀ j, facCoeff B j = (b j : ℚ))
    (hsplit : ∀ j, a j = b j + (2 : ℤ)^k * h j)
    (ha0 : a 0 = 1)
    (hbParity : ∀ j, b j % 2 = if j ≤ 3 then 1 else 0)
    (hbTail : ∀ j, 8*k ≤ j → b j = 0)
    (herr : ∀ n, 8*k ≤ n → ∃ z : ℤ, facCoeff ((derivative B).subst (X*B)) n =
      (z : ℚ) ∧ (2 : ℤ)^(k+1) ∣ z) :
    ∀ n, 8*k ≤ n → (2 : ℤ) ∣ h n - ∑ j ∈ Finset.range (n+1), linearTerm h n j := by
  intro n hn
  let q := (2 : ℤ)^k
  have hq : 2 ∣ q := dvd_pow_self 2 (by omega)
  let T (C : PowerSeries ℚ) (j : ℕ) := (n.choose j : ℚ) *
      facCoeff (derivative C) j * facCoeff (C^j) (n-j)
  have aux (j : ℕ) : ∃ z : ℤ, T A j - T B j - (q:ℚ) * (linearTerm h n j : ℚ) =
      ((q:ℚ)*2) * z := by
    obtain ⟨z,hz⟩ := Hanna04.linear A B a b h q hq ha hb hsplit ha0 hbParity n j
    refine ⟨z, ?_⟩
    unfold T
    rw [facCoeff_derivative, facCoeff_derivative, ha, hb, hz]
    ring
  obtain ⟨z,hz⟩ := Hanna04.sum_int_mul (Finset.range (n+1))
    (fun j => T A j - T B j - (q:ℚ) * (linearTerm h n j : ℚ)) ((q:ℚ)*2) (fun j _ => aux j)
  have total (C : PowerSeries ℚ) : ∑ j ∈ Finset.range (n+1), T C j =
      facCoeff ((derivative C).subst (X*C)) n := (facCoeff_subst_X_mul _ _ _).symm
  obtain ⟨x,hx,y,hy⟩ := herr n hn
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, total, total, he, ha, hx,
    ← Finset.mul_sum, ← Int.cast_sum] at hz
  have hi : a n - x - q * (∑ j ∈ Finset.range (n+1), linearTerm h n j) = q*2*z := by
    exact_mod_cast hz
  rw [hsplit, hbTail n hn, zero_add, hy, pow_succ] at hi
  refine ⟨y+z, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))
  unfold q at hi
  linear_combination hi

/-- The number of partitions into equally sized blocks, by the block of the first element. -/
def Hanna04.blockWays (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => ((r + 1) * l - 1).choose (l - 1) * Hanna04.blockWays l r

theorem Hanna04.blockWays_spec {l : ℕ} (hl : 0 < l) (r : ℕ) :
    r.factorial * l.factorial ^ r * Hanna04.blockWays l r = (r * l).factorial := by
  induction r with
  | zero => simp [Hanna04.blockWays]
  | succ r ih =>
    have hrl : 0 < (r + 1) * l := Nat.mul_pos (by omega) hl
    have hsub : ((r + 1) * l - 1) - (l - 1) = r * l := by
      rw [Nat.add_mul, one_mul]
      omega
    have hchoose := Nat.choose_mul_factorial_mul_factorial
      (n := (r + 1) * l - 1) (k := l - 1) (by rw [Nat.add_mul, one_mul]; omega)
    rw [hsub] at hchoose
    have hlFac : l.factorial = l * (l - 1).factorial := by
      conv_lhs => rw [show l = l - 1 + 1 by omega, Nat.factorial_succ]
      rw [show l - 1 + 1 = l by omega]
    have hrlFac : ((r + 1) * l).factorial =
        ((r + 1) * l) * (((r + 1) * l - 1).factorial) := by
      conv_lhs => rw [show (r + 1) * l = ((r + 1) * l - 1) + 1 by omega, Nat.factorial_succ]
      rw [show ((r + 1) * l - 1) + 1 = (r + 1) * l by omega]
    rw [Nat.factorial_succ, pow_succ, Hanna04.blockWays, hrlFac, ← hchoose]
    calc
      _ = (r + 1) * l.factorial * ((r + 1) * l - 1).choose (l - 1)
          * (r.factorial * l.factorial ^ r * Hanna04.blockWays l r) := by ring
      _ = _ := by rw [ih, hlFac]; ring

theorem Hanna04.blockWays_pos {l : ℕ} (hl : 0 < l) (r : ℕ) :
    0 < Hanna04.blockWays l r := by
  have h := Hanna04.blockWays_spec hl r
  by_contra! hz
  rw [show Hanna04.blockWays l r = 0 by omega, mul_zero] at h
  exact (Nat.factorial_ne_zero _ h.symm).elim

theorem Hanna04.blockWays_one (l : ℕ) : Hanna04.blockWays l 1 = 1 := by
  simp [Hanna04.blockWays]

private theorem Hanna04.blockWays_val_spec {l : ℕ} (hl : 0 < l) (r : ℕ) :
    padicValNat 2 ((r * l).factorial) =
      padicValNat 2 r.factorial + r * padicValNat 2 l.factorial +
        padicValNat 2 (Hanna04.blockWays l r) := by
  rw [← Hanna04.blockWays_spec hl r,
    padicValNat.mul (by positivity) (Hanna04.blockWays_pos hl r).ne',
    padicValNat.mul (Nat.factorial_ne_zero _) (by positivity), padicValNat.pow]

private theorem Hanna04.factorial_val_odd {l : ℕ} (hl : 3 ≤ l) (hodd : l % 2 = 1) :
    padicValNat 2 l.factorial + 2 ≤ l := by
  have hq : l / 2 ≠ 0 := by omega
  have h := padicValNat_factorial_lt_of_ne_zero 2 hq
  have he : padicValNat 2 l.factorial = padicValNat 2 (l / 2).factorial + l / 2 := by
    rw [← padicValNat_mul_div_factorial l, padicValNat_factorial_mul]
  omega

private theorem Hanna04.blockWays_val_even {l : ℕ} (hl : 3 ≤ l) (hodd : l % 2 = 1)
    (q : ℕ) : q ≤ padicValNat 2 (Hanna04.blockWays l (2 * q)) := by
  have h := Hanna04.blockWays_val_spec (by omega : 0 < l) q
  have hh := Hanna04.blockWays_val_spec (by omega : 0 < l) (2 * q)
  rw [mul_assoc, padicValNat_factorial_mul, padicValNat_factorial_mul, h] at hh
  have he := Hanna04.factorial_val_odd hl hodd
  have he' := Nat.mul_le_mul_left q he
  rw [Nat.mul_add] at he'
  rw [mul_assoc 2 q] at hh
  omega

theorem Hanna04.blockWays_val {l : ℕ} (hl : 3 ≤ l) (hodd : l % 2 = 1)
    (r : ℕ) : r / 2 ≤ padicValNat 2 (Hanna04.blockWays l r) := by
  have h := Hanna04.blockWays_val_even hl hodd (r / 2)
  rcases (show r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 by omega) with he | he
  · conv_rhs => rw [he]
    exact h
  · conv_rhs => rw [he]
    simp only [Hanna04.blockWays]
    rw [padicValNat.mul _ (Hanna04.blockWays_pos (by omega) _).ne']
    · omega
    · apply Nat.choose_ne_zero
      have := Nat.mul_le_mul_right l (show 1 ≤ 2 * (r / 2) + 1 by omega)
      omega

theorem Hanna04.blockWays_three_bound {r : ℕ} (hr : 2 ≤ r) :
    2 * r + 3 ≤ 8 * padicValNat 2 (Hanna04.blockWays 3 r) := by
  have h := Hanna04.blockWays_val (l := 3) (by decide) (by decide) r
  by_cases h3 : r = 3
  · subst r
    have hh := (padicValNat_dvd_iff_le (Hanna04.blockWays_pos (l := 3) (by decide) 3).ne').mp
      (show 2 ^ 2 ∣ Hanna04.blockWays 3 3 by decide)
    omega
  · omega

theorem Hanna04.choose_even_of_two_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    2 ∣ (a + b).choose a := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := a + b) (k := a)
  rw [show (a + b) % 2 = 0 by omega, ha] at h
  simpa [Nat.modEq_zero_iff_dvd] using h

theorem Hanna04.choose_three_mod_two (n : ℕ) :
    n.choose 3 % 2 = if n % 4 = 3 then 1 else 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 3)
  have h' := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n / 2) (k := 1)
  simp only [Nat.ModEq, show 3 % 2 = 1 by decide, show 3 / 2 = 1 by decide,
    show 1 / 2 = 0 by decide, Nat.choose_zero_right,
    Nat.choose_one_right, mul_one] at h h'
  rw [Nat.mul_mod, Nat.mod_mod, h'] at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hn | hn
  · rw [hn, zero_mul, Nat.zero_mod, ite_eq_right (by omega)]
  · rw [hn, one_mul, Nat.mod_mod, Nat.mod_mod]
    split <;> omega

theorem Hanna04.multinomial_low_bit {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ¬2 ∣ Nat.multinomial s f) :
    (∑ x ∈ s, f x) % 2 = ∑ x ∈ s, f x % 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Nat.multinomial_insert hx] at h
    have hs : ¬2 ∣ Nat.multinomial s f := fun hd => h (hd.mul_left _)
    have hchoose : ¬2 ∣ (f x + ∑ j ∈ s, f j).choose (f x) :=
      fun hd => h (hd.mul_right _)
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih hs]
    by_contra! he
    exact hchoose (Hanna04.choose_even_of_two_odd (by omega) (by omega))

def Hanna04.innerVal (j r v : ℕ) : ℕ :=
  r * (v + padicValNat 2 (j + 1)) + padicValNat 2 (Hanna04.blockWays (j + 1) r)

private def Hanna04.innerSurplus (j r v : ℕ) : ℤ :=
  (r * j : ℕ) - 8 * (Hanna04.innerVal j r v : ℤ)

private theorem Hanna04.innerVal_singleton {j : ℕ} (hj : j % 2 = 0) (v : ℕ) :
    Hanna04.innerVal j 1 v = v := by
  have h : padicValNat 2 (j + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [Hanna04.innerVal, Hanna04.blockWays_one, h]

private theorem Hanna04.innerSurplus_bounds {j r v : ℕ} (hj : 0 < j) (hr : 0 < r)
    (hb : j ≤ if v = 0 then 3 else 8 * v + 1) :
    (Hanna04.innerSurplus j r v ≤ if j = 2 then 2 else 0) ∧
      ((r = 1 ∧ j % 2 = 0) ∨ Hanna04.innerSurplus j r v ≤ -5 ∨
        (j = 2 ∧ Hanna04.innerSurplus j r v ≤ -3)) := by
  have hbase : j ≤ 8 * v + 3 := by split at hb <;> omega
  by_cases hodd : j % 2 = 1
  · have hw : 1 ≤ padicValNat 2 (j + 1) :=
      one_le_padicValNat_of_dvd (by omega) (by omega)
    have h : j + 5 ≤ 8 * (v + padicValNat 2 (j + 1)) := by omega
    have hm := Nat.mul_le_mul_left r h
    rw [Nat.mul_add, ← mul_assoc, mul_comm r 8, mul_assoc] at hm
    have hneg : Hanna04.innerSurplus j r v ≤ -5 := by
      unfold Hanna04.innerSurplus Hanna04.innerVal
      omega
    exact ⟨by split <;> omega, Or.inr (Or.inl hneg)⟩
  · have he : j % 2 = 0 := by omega
    by_cases hv : v = 0
    · have hj2 : j = 2 := by rw [ite_eq_left hv] at hb; omega
      subst j
      subst v
      by_cases hr1 : r = 1
      · subst r
        rw [show Hanna04.innerSurplus 2 1 0 = 2 by
          simp [Hanna04.innerSurplus, Hanna04.innerVal_singleton (by decide : 2 % 2 = 0)]]
        exact ⟨by simp, Or.inl ⟨rfl, by decide⟩⟩
      · have h := Hanna04.blockWays_three_bound (by omega : 2 ≤ r)
        have hneg : Hanna04.innerSurplus 2 r 0 ≤ -3 := by
          unfold Hanna04.innerSurplus Hanna04.innerVal
          simp only [show (2 : ℕ) + 1 = 3 by decide]
          omega
        exact ⟨by omega, Or.inr (Or.inr ⟨rfl, hneg⟩)⟩
    · have h : j ≤ 8 * v := by rw [ite_eq_right hv] at hb; omega
      have hm := Nat.mul_le_mul_left r h
      rw [← mul_assoc, mul_comm r 8, mul_assoc] at hm
      have hnonpos : Hanna04.innerSurplus j r v ≤ 0 := by
        unfold Hanna04.innerSurplus Hanna04.innerVal
        have hstep := Nat.mul_le_mul_left r (Nat.le_add_right v (padicValNat 2 (j + 1)))
        omega
      refine ⟨by split <;> omega, ?_⟩
      by_cases hr1 : r = 1
      · exact Or.inl ⟨hr1, he⟩
      · have hrep := Hanna04.blockWays_val (l := j + 1) (by omega) (by omega) r
        have hneg : Hanna04.innerSurplus j r v ≤ -5 := by
          unfold Hanna04.innerSurplus Hanna04.innerVal
          have hstep := Nat.mul_le_mul_left r (Nat.le_add_right v (padicValNat 2 (j + 1)))
          omega
        exact Or.inr (Or.inl hneg)

private theorem Hanna04.lift_term_val {k n i q : ℕ} (s : Finset ℕ) (r v : ℕ → ℕ)
    (hkn : 8 * k ≤ n) (hi : 1 ≤ i) (hvi : v i < k)
    (hbi : i ≤ if v i = 0 then 3 else 8 * v i + 1)
    (hs : ∀ j ∈ s, 0 < j ∧ 0 < r j ∧ v j < k ∧
      j ≤ if v j = 0 then 3 else 8 * v j + 1)
    (hq : q + ∑ j ∈ s, r j = i - 1)
    (hn : n = q + ∑ j ∈ s, r j * (j + 1)) :
    k ≤ v i + (∑ j ∈ s, Hanna04.innerVal j (r j) (v j)) ∧
      (n % 2 = q % 2 + (∑ j ∈ s, (r j * (j + 1)) % 2) →
        k < v i + (∑ j ∈ s, Hanna04.innerVal j (r j) (v j))) := by
  let V := v i + ∑ j ∈ s, Hanna04.innerVal j (r j) (v j)
  let D := fun j => Hanna04.innerSurplus j (r j) (v j)
  have hb (j : ℕ) (hj : j ∈ s) := Hanna04.innerSurplus_bounds
    (hs j hj).1 (hs j hj).2.1 (hs j hj).2.2.2
  have hsum (t : Finset ℕ) (ht : t ⊆ s) :
      ∑ j ∈ t, D j ≤ if 2 ∈ t then 2 else 0 := by
    calc
      _ ≤ ∑ j ∈ t, (if j = 2 then (2 : ℤ) else 0) :=
        Finset.sum_le_sum fun j hj => (hb j (ht hj)).1
      _ = _ := by simp
  have hOuter : (i : ℤ) - 1 - 8 * (v i : ℤ) ≤ 2 := by split at hbi <;> omega
  have hBalance : (n : ℤ) - 8 * (V : ℤ) =
      (i : ℤ) - 1 - 8 * (v i : ℤ) + ∑ j ∈ s, D j := by
    have hAdd : n = i - 1 + ∑ j ∈ s, r j * j := by
      simp only [Nat.mul_add, mul_one, Finset.sum_add_distrib] at hn
      omega
    simp only [V, D, Hanna04.innerSurplus, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, Nat.cast_add]
    omega
  have hInner : ∑ j ∈ s, D j ≤ 2 := by
    have h := hsum s (fun _ hx => hx)
    split at h <;> omega
  have hLower : k ≤ V := by omega
  refine ⟨hLower, ?_⟩
  intro hParity
  by_contra! hv
  change V ≤ k at hv
  have hVk : V = k := by omega
  have hGood (j : ℕ) (hj : j ∈ s) : r j = 1 ∧ j % 2 = 0 := by
    rcases (hb j hj).2 with hg | hneg | ⟨h2, hneg⟩
    · exact hg
    · have h := hsum (s.erase j) (Finset.erase_subset _ _)
      have he := Finset.sum_erase_add s D hj
      have hle : ∑ x ∈ s.erase j, D x ≤ 2 := by split at h <;> omega
      change D j ≤ -5 at hneg
      omega
    · subst j
      have h := hsum (s.erase 2) (Finset.erase_subset _ _)
      simp only [Finset.notMem_erase, ite_false] at h
      have he := Finset.sum_erase_add s D hj
      change D 2 ≤ -3 at hneg
      omega
  have hCard : (∑ j ∈ s, (r j * (j + 1)) % 2) = s.card := by
    calc
      _ = ∑ j ∈ s, (1 : ℕ) := Finset.sum_congr rfl fun j hj => by
        rw [(hGood j hj).1, one_mul]
        have := (hGood j hj).2
        omega
      _ = _ := by simp
  rw [hCard] at hParity
  have hNonempty : s.Nonempty := by
    by_contra! h
    simp [V, h] at hVk
    omega
  have hOne : s.card = 1 := by
    have := Finset.card_pos.mpr hNonempty
    omega
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hOne
  have hj : j ∈ ({j} : Finset ℕ) := Finset.mem_singleton_self j
  obtain ⟨hr, he⟩ := hGood j hj
  have hvj := (hs j hj).2.2.1
  have hbj := (hs j hj).2.2.2
  simp [V, hr, Hanna04.innerVal_singleton he] at hVk
  have hvi' : v i ≠ 0 := by omega
  have hvj' : v j ≠ 0 := by omega
  rw [ite_eq_right hvi'] at hbi
  rw [ite_eq_right hvj'] at hbj
  simp [hr] at hq hn
  simp only [Finset.card_singleton] at hParity
  omega

theorem Hanna04.lift_term_dvd {k n i q : ℕ} (s : Finset ℕ) (r : ℕ → ℕ) (b : ℕ → ℤ)
    (hkn : 8 * k ≤ n) (hi : 1 ≤ i)
    (hvi : padicValInt 2 (b i) < k)
    (hbi : i ≤ if padicValInt 2 (b i) = 0 then 3 else 8 * padicValInt 2 (b i) + 1)
    (hs : ∀ j ∈ s, 0 < j ∧ 0 < r j ∧ padicValInt 2 (b j) < k ∧
      j ≤ if padicValInt 2 (b j) = 0 then 3 else 8 * padicValInt 2 (b j) + 1)
    (hq : q + ∑ j ∈ s, r j = i - 1)
    (hn : n = q + ∑ j ∈ s, r j * (j + 1)) :
    (2 : ℤ) ^ (k + 1) ∣
      b i * (Nat.multinomial (insert 0 s) (fun j => if j = 0 then q else r j * (j + 1)) : ℤ) *
        ∏ j ∈ s, (((j : ℤ) + 1) * b j) ^ r j * (Hanna04.blockWays (j + 1) (r j) : ℤ) := by
  let v := fun j => padicValInt 2 (b j)
  let V := v i + ∑ j ∈ s, Hanna04.innerVal j (r j) (v j)
  let f := fun j => if j = 0 then q else r j * (j + 1)
  let M := Nat.multinomial (insert 0 s) f
  let c := fun (j : ℕ) => (((j : ℤ) + 1) * b j) ^ r j * (Hanna04.blockWays (j + 1) (r j) : ℤ)
  change (2 : ℤ) ^ (k + 1) ∣ b i * (M : ℤ) * ∏ j ∈ s, c j
  obtain ⟨hLe, hLt⟩ := Hanna04.lift_term_val s r v hkn hi hvi hbi hs hq hn
  have hDvd (j : ℕ) : (2 : ℤ) ^ Hanna04.innerVal j (r j) (v j) ∣ c j := by
    have hj : (2 : ℤ) ^ padicValNat 2 (j + 1) ∣ (j : ℤ) + 1 := by
      simpa only [← Nat.cast_add_one, padicValInt.of_nat, Nat.cast_ofNat] using
        (padicValInt_dvd (p := 2) ((j + 1 : ℕ) : ℤ))
    have hb : (2 : ℤ) ^ v j ∣ b j := padicValInt_dvd _
    have hc : (2 : ℤ) ^ padicValNat 2 (Hanna04.blockWays (j + 1) (r j)) ∣
        (Hanna04.blockWays (j + 1) (r j) : ℤ) := by
      simpa only [padicValInt.of_nat, Nat.cast_ofNat] using
        (padicValInt_dvd (p := 2) (Hanna04.blockWays (j + 1) (r j) : ℤ))
    unfold Hanna04.innerVal
    rw [pow_add, mul_comm (r j), pow_mul, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by
      simpa only [mul_comm (2 ^ v j : ℤ)] using (mul_dvd_mul hj hb)) _) hc
  have hProd : (2 : ℤ) ^ V ∣ b i * ∏ j ∈ s, c j := by
    dsimp only [V]
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
    exact mul_dvd_mul (padicValInt_dvd _) (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => hDvd j)
  rw [mul_right_comm (b i)]
  by_cases h : 2 ∣ M
  · have h' : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h
    rw [pow_succ]
    exact mul_dvd_mul ((pow_dvd_pow _ hLe).trans hProd) h'
  · have hpar := Hanna04.multinomial_low_bit (insert 0 s) f h
    have hzero : 0 ∉ s := fun hz => (Nat.lt_irrefl 0) (hs 0 hz).1
    rw [Finset.sum_insert hzero, Finset.sum_insert hzero] at hpar
    simp only [f, ite_true] at hpar
    have hfix (j : ℕ) (hj : j ∈ s) : j ≠ 0 := (hs j hj).1.ne'
    have hsum : ∑ j ∈ s, (if j = 0 then q else r j * (j + 1)) =
        ∑ j ∈ s, r j * (j + 1) := Finset.sum_congr rfl fun j hj => ite_eq_right (hfix j hj)
    have hsum' : ∑ j ∈ s, (if j = 0 then q else r j * (j + 1)) % 2 =
        ∑ j ∈ s, (r j * (j + 1)) % 2 := Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_right (hfix j hj)]
    rw [hsum, hsum', ← hn] at hpar
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (hLt hpar)).trans hProd) _

private theorem Hanna04.coeff_pow_congr {A B : PowerSeries ℚ} {n : ℕ}
    (h : ∀ t ≤ n, coeff t A = coeff t B) (m : ℕ) : ∀ t ≤ n, coeff t (A ^ m) = coeff t (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro t ht
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rw [ih _ (by omega), h _ (by omega)]

private theorem Hanna04.coeff_div_factorial {B : PowerSeries ℚ} {b : ℕ → ℤ}
    (hb : ∀ j, facCoeff B j = (b j : ℚ)) (j : ℕ) :
    coeff j B = (b j : ℚ) / (j.factorial : ℚ) := by
  apply (eq_div_iff (by positivity)).2
  simpa [facCoeff, mul_comm] using hb j

private theorem Hanna04.coeff_X_mul_trunc {B : PowerSeries ℚ} {b : ℕ → ℤ}
    (hb : ∀ j, facCoeff B j = (b j : ℚ)) {n t : ℕ} (ht : t ≤ n) :
    coeff t (X * B) = coeff t
      (∑ j ∈ Finset.range n, monomial (j + 1) ((b j : ℚ) / (j.factorial : ℚ))) := by
  rw [map_sum]
  cases t with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, coeff_monomial]
  | succ t =>
    rw [coeff_succ_X_mul, Hanna04.coeff_div_factorial hb, Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      exact (coeff_monomial _ _ _).trans (ite_eq_right (by omega))
    · intro hj
      exact (hj (Finset.mem_range.mpr (by omega))).elim

private theorem Hanna04.group_factor_identity (s : Finset ℕ) (r : ℕ → ℕ)
    (b : ℕ → ℤ) {m n : ℕ} (hm : ∑ j ∈ s, r j = m)
    (hn : ∑ j ∈ s, r j * (j + 1) = n) :
    (n.factorial : ℚ) * ((Nat.multinomial s r : ℚ) *
      ∏ j ∈ s, ((b j : ℚ) / (j.factorial : ℚ)) ^ r j) / (m.factorial : ℚ) =
    (Nat.multinomial s (fun j => r j * (j + 1)) : ℚ) *
      ∏ j ∈ s, ((((j + 1 : ℕ) : ℚ) * (b j : ℚ)) ^ r j *
        (Hanna04.blockWays (j + 1) (r j) : ℚ)) := by
  have hmNat := Nat.multinomial_spec s r
  rw [hm] at hmNat
  have hnNat := Nat.multinomial_spec s (fun j => r j * (j + 1))
  rw [hn] at hnNat
  have hmQ : (∏ j ∈ s, ((r j).factorial : ℚ)) * (Nat.multinomial s r : ℚ) =
      (m.factorial : ℚ) := by exact_mod_cast hmNat
  have hnQ : (∏ j ∈ s, ((r j * (j + 1)).factorial : ℚ)) *
      (Nat.multinomial s (fun j => r j * (j + 1)) : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hnNat
  have hBlock (j : ℕ) : ((r j * (j + 1)).factorial : ℚ) =
      ((r j).factorial : ℚ) * ((j+1).factorial : ℚ) ^ r j *
        (Hanna04.blockWays (j + 1) (r j) : ℚ) := by
    exact_mod_cast (Hanna04.blockWays_spec (Nat.succ_pos j) (r j)).symm
  have hWeight (j : ℕ) : ((b j : ℚ) / (j.factorial : ℚ)) ^ r j =
      ((((j + 1 : ℕ) : ℚ) * (b j : ℚ)) ^ r j) / (((j+1).factorial : ℚ) ^ r j) := by
    rw [← div_pow]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  simp_rw [hBlock, hWeight, Finset.prod_mul_distrib, Finset.prod_div_distrib] at hnQ ⊢
  have hp : (∏ j ∈ s, ((r j).factorial : ℚ)) ≠ 0 := by positivity
  have hd : (∏ j ∈ s, ((j + 1).factorial : ℚ) ^ r j) ≠ 0 := by positivity
  have hm0 : (Nat.multinomial s r : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos s r).ne'
  rw [← hnQ, ← hmQ]
  field_simp

theorem Hanna04.bell_grouped {B : PowerSeries ℚ} {b : ℕ → ℤ}
    (hb : ∀ j, facCoeff B j = (b j : ℚ)) (n m : ℕ) :
    bellQ (X * B) n m = ∑ r ∈ (Finset.range n).piAntidiag m,
      if (∑ j ∈ Finset.range n, r j * (j + 1)) = n then
        ((Nat.multinomial (Finset.range n) (fun j => r j * (j + 1)) *
          ∏ j ∈ Finset.range n, (((j : ℤ) + 1) * b j) ^ r j *
            (Hanna04.blockWays (j + 1) (r j) : ℤ) : ℤ) : ℚ)
      else 0 := by
  classical
  unfold bellQ facCoeff
  rw [Hanna04.coeff_pow_congr (fun _ ht => Hanna04.coeff_X_mul_trunc hb ht) m n le_rfl,
    Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [coeff_natCast_mul]
  simp_rw [monomial_pow]
  rw [prod_monomial, coeff_monomial]
  by_cases he : (∑ j ∈ Finset.range n, r j * (j + 1)) = n
  · rw [ite_eq_left he, ite_eq_left he.symm]
    have hh := Hanna04.group_factor_identity (Finset.range n) r b
      (Finset.mem_piAntidiag.mp hr).1 he
    push_cast
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hh
  · simp [he, Ne.symm he]

private theorem Hanna04.blockWays_width_one (r : ℕ) : Hanna04.blockWays 1 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Hanna04.blockWays, ih]

private theorem Hanna04.lift_grouped_dvd {k n m : ℕ} (b : ℕ → ℤ)
    (hkn : 8 * k ≤ n) (hn0 : 0 < n) (hb0 : b 0 = 1)
    (hv : ∀ j, b j ≠ 0 → padicValInt 2 (b j) < k ∧
      j ≤ if padicValInt 2 (b j) = 0 then 3 else 8 * padicValInt 2 (b j) + 1)
    (r : ℕ → ℕ) (hm : ∑ j ∈ Finset.range n, r j = m)
    (hn : ∑ j ∈ Finset.range n, r j * (j + 1) = n) :
    (2 : ℤ) ^ (k + 1) ∣ b (m + 1) *
      ((Nat.multinomial (Finset.range n) (fun j => r j * (j + 1)) : ℤ) *
        ∏ j ∈ Finset.range n, (((j : ℤ) + 1) * b j) ^ r j *
          (Hanna04.blockWays (j + 1) (r j) : ℤ)) := by
  let U := Finset.range n
  let s := U.filter fun j => j ≠ 0 ∧ r j ≠ 0
  let q := r 0
  let d := fun j => r j * (j + 1)
  let c := fun (j : ℕ) => (((j : ℤ) + 1) * b j) ^ r j * (Hanna04.blockWays (j + 1) (r j) : ℤ)
  change (2 : ℤ) ^ (k + 1) ∣ b (m + 1) * ((Nat.multinomial U d : ℤ) * ∏ j ∈ U, c j)
  have hU0 : 0 ∈ U := Finset.mem_range.mpr hn0
  have hs0 : 0 ∉ s := by simp [s]
  have hsubset : insert 0 s ⊆ U := Finset.insert_subset hU0 (Finset.filter_subset _ _)
  have htrim (j : ℕ) (hj : j ∈ U) (hj' : j ∉ insert 0 s) : r j = 0 := by
    by_contra! h
    by_cases hj0 : j = 0
    · exact hj' (by simp [hj0])
    · exact hj' (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hj0, h⟩))
  have hd0 : d 0 = q := by simp [d, q]
  have hc0 : c 0 = 1 := by simp [c, hb0, Hanna04.blockWays_width_one]
  have hP : ∏ j ∈ U, c j = ∏ j ∈ s, c j := by
    rw [← Finset.prod_subset hsubset (fun j hj hj' => by
      simp [c, htrim j hj hj', Hanna04.blockWays]), Finset.prod_insert hs0, hc0, one_mul]
  have hM : Nat.multinomial U d =
      Nat.multinomial (insert 0 s) (fun j => if j = 0 then q else d j) := by
    symm
    apply Nat.multinomial_congr_of_sdiff hsubset
    · intro j hj
      simp [d, htrim j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2]
    · intro j _
      by_cases hj0 : j = 0 <;> simp [hj0, hd0]
  have hq : q + ∑ j ∈ s, r j = m := by
    rw [← Finset.sum_insert hs0, Finset.sum_subset hsubset htrim]
    exact hm
  have hn' : n = q + ∑ j ∈ s, r j * (j + 1) := by
    change n = q + ∑ j ∈ s, d j
    rw [← hd0, ← Finset.sum_insert hs0,
      Finset.sum_subset hsubset (fun j hj hj' => by simp [d, htrim j hj hj'])]
    exact hn.symm
  rw [hM, hP, ← mul_assoc]
  by_cases hi : b (m + 1) = 0
  · simp [hi]
  by_cases hzero : ∃ j ∈ s, b j = 0
  · obtain ⟨j, hj, hj0⟩ := hzero
    have hr : r j ≠ 0 := ((Finset.mem_filter.mp hj).2).2
    rw [Finset.prod_eq_zero hj (by simp [c, hj0, zero_pow hr]), mul_zero]
    exact dvd_zero _
  · push Not at hzero
    apply Hanna04.lift_term_dvd s r b hkn (by omega) (hv _ hi).1 (hv _ hi).2 _ _ hn'
    · intro j hj
      obtain ⟨_, hj0, hr0⟩ := Finset.mem_filter.mp hj
      exact ⟨Nat.pos_of_ne_zero hj0, Nat.pos_of_ne_zero hr0, hv _ (hzero j hj)⟩
    · simpa using hq

theorem Hanna04.lift_error_subst {B : PowerSeries ℚ} {b : ℕ → ℤ} {k n : ℕ}
    (hk : 0 < k) (hkn : 8 * k ≤ n) (hb0 : b 0 = 1)
    (hb : ∀ j, facCoeff B j = (b j : ℚ))
    (hv : ∀ j, b j ≠ 0 → padicValInt 2 (b j) < k ∧
      j ≤ if padicValInt 2 (b j) = 0 then 3 else 8 * padicValInt 2 (b j) + 1) :
    ∃ z : ℤ, facCoeff ((derivative B).subst (X * B)) n = (z : ℚ) ∧
      (2 : ℤ) ^ (k + 1) ∣ z := by
  classical
  let S := Finset.range n
  let d := fun (r : ℕ → ℕ) (j : ℕ) => r j * (j + 1)
  let c := fun (r : ℕ → ℕ) (j : ℕ) =>
    (((j : ℤ) + 1) * b j) ^ r j * (Hanna04.blockWays (j + 1) (r j) : ℤ)
  let term := fun m r => if (∑ j ∈ S, d r j) = n then
    b (m + 1) * ((Nat.multinomial S (d r) : ℤ) * ∏ j ∈ S, c r j)
    else 0
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ r ∈ S.piAntidiag m, term m r, ?_, ?_⟩
  · rw [facCoeff_subst_bell]
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    rw [facCoeff_derivative, hb, Hanna04.bell_grouped hb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases he : (∑ j ∈ S, d r j) = n <;> simp [term, d, c, S] at he ⊢
  · apply Finset.dvd_sum
    intro m _
    apply Finset.dvd_sum
    intro r hr
    by_cases he : (∑ j ∈ S, d r j) = n
    · simpa only [term, ite_eq_left he] using Hanna04.lift_grouped_dvd b hkn (by omega) hb0 hv r
        (Finset.mem_piAntidiag.mp hr).1 he
    · simp [term, he]

theorem Hanna04.base_parity (A : PowerSeries ℚ) (a : ℕ → ℤ)
    (hc : constantCoeff A = 1) (he : (derivative A).subst (X * A) = A)
    (ha : ∀ j, facCoeff A j = (a j : ℚ)) :
    ∀ j, a j % 2 = if j ≤ 3 then 1 else 0 := by
  classical
  have hi (j : ℕ) : IntegralAt A j := ⟨a j, ha j⟩
  have hpAll (j d : ℕ) : IntegralAt (A ^ j) d :=
    Integral.pow j fun t _ => hi t
  choose p hp using hpAll
  have hEq (n : ℕ) : a n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℤ) * a (j + 1) * p j (n - j) := by
    have h := facCoeff_subst_X_mul (derivative A) A n
    rw [he] at h
    simp only [facCoeff_derivative, ha, hp] at h
    exact_mod_cast h
  have ha0 : a 0 = 1 := by
    have h : facCoeff A 0 = 1 := by simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]
    rw [ha] at h
    exact_mod_cast h
  have hp0 (j : ℕ) : p j 0 = 1 := by
    have h : facCoeff (A ^ j) 0 = 1 := by simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]
    rw [hp] at h
    exact_mod_cast h
  have hpOne (d : ℕ) : p 1 d = a d := by
    have h := hp 1 d
    rw [pow_one, ha] at h
    exact_mod_cast h.symm
  have hpZero {d : ℕ} (hd : d ≠ 0) : p 0 d = 0 := by
    have h := hp 0 d
    rw [pow_zero] at h
    simp [facCoeff, coeff_one, hd] at h
    exact_mod_cast h.symm
  have hNext (n : ℕ) : a n = a (n + 1) + ∑ j ∈ Finset.range n,
      (n.choose j : ℤ) * a (j + 1) * p j (n - j) := by
    simpa [Finset.sum_range_succ, hp0, add_comm] using hEq n
  have ha1 : a 1 = 1 := by
    simpa [ha0] using (hNext 0).symm
  have ha2 : a 2 = 1 := by
    have h := hNext 1
    norm_num [Finset.sum_range_succ, hpZero (by decide : (1 : ℕ) ≠ 0), ha1] at h
    omega
  have ha3 : a 3 = -1 := by
    have h := hNext 2
    norm_num [Finset.sum_range_succ, hpZero (by decide : (2 : ℕ) ≠ 0), hpOne, ha1, ha2] at h
    omega
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t ≤ 3
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
        norm_num [ha0, ha1, ha2, ha3]
    have htn : t ≠ 0 := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero htn
    have hn : 3 ≤ n := by omega
    let f := fun j => (n.choose j : ℤ) * a (j + 1) * p j (n - j)
    have hTail : (2 : ℤ) ∣ ∑ j ∈ (Finset.range n).erase 1, f j := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_erase.mp hj
      have hjlt := Finset.mem_range.mp hjn
      by_cases hj0 : j = 0
      · subst j
        simp [f, hpZero (by omega : n ≠ 0)]
      by_cases hj2 : j = 2
      · subst j
        obtain ⟨z, hz⟩ := Hanna04.even_power A hi 2 (n - 2) (by decide) (by omega)
        rw [hp] at hz
        have hd : (2 : ℤ) ∣ p 2 (n - 2) := ⟨z, by exact_mod_cast hz⟩
        exact hd.mul_left _
      · have hj4 : ¬j + 1 ≤ 3 := by omega
        have he := ih (j + 1) (by omega)
        rw [ite_eq_right hj4] at he
        have hd : (2 : ℤ) ∣ a (j + 1) := Int.dvd_iff_emod_eq_zero.mpr he
        exact (hd.mul_left _).mul_right _
    have hDecomp := Finset.sum_erase_add (Finset.range n) f
      (Finset.mem_range.mpr (show 1 < n by omega))
    have h1 : f 1 = (n : ℤ) * a (n - 1) := by
      simp [f, ha2, hpOne]
    have h := hNext n
    change a n = a (n + 1) + ∑ j ∈ Finset.range n, f j at h
    rw [← hDecomp, h1] at h
    rw [ite_eq_right ht]
    change a (n + 1) % 2 = 0
    rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h3 | h4 | h5
    · subst n
      change a 3 = a 4 + (_ + (3 : ℤ) * a 2) at h
      rw [ha2, ha3, mul_one] at h
      obtain ⟨s, hs⟩ := hTail
      rw [hs] at h
      apply Int.emod_eq_zero_of_dvd
      refine ⟨-s - 2, ?_⟩
      change a 4 = _
      omega
    · subst n
      have ha4 := ih 4 (by decide)
      change a 4 % 2 = 0 at ha4
      change a 4 = a 5 + (_ + (4 : ℤ) * a 3) at h
      rw [ha3, mul_neg_one] at h
      obtain ⟨s, hs⟩ := hTail
      rw [hs] at h
      obtain ⟨x, hx⟩ := Int.dvd_iff_emod_eq_zero.mpr ha4
      rw [hx] at h
      apply Int.emod_eq_zero_of_dvd
      refine ⟨x - s + 2, ?_⟩
      change a 5 = _
      omega
    · have hPrev := ih (n - 1) (by omega)
      have hCurr := ih n (by omega)
      rw [ite_eq_right (by omega)] at hPrev hCurr
      have hd := (Int.dvd_iff_emod_eq_zero.mpr hPrev).mul_left (n : ℤ)
      have hh := dvd_sub (Int.dvd_iff_emod_eq_zero.mpr hCurr) (dvd_add hTail hd)
      rw [h, add_sub_cancel_right] at hh
      exact Int.emod_eq_zero_of_dvd hh

private theorem Hanna04.tail_of_lift {k : ℕ} (h : ℕ → ℤ)
    (hrec : ∀ n, 8 * k ≤ n → (2 : ℤ) ∣ h (n + 1) + h n +
      (if n % 4 = 1 then h (n - 1) else 0)) :
    ∀ j, 8 * k + 2 ≤ j → (2 : ℤ) ∣ h j := by
  have hFirst := hrec (8 * k) le_rfl
  have hSecond := hrec (8 * k + 1) (by omega)
  rw [ite_eq_right (by omega : ¬ (8 * k) % 4 = 1), add_zero] at hFirst
  rw [ite_eq_left (by omega : (8 * k + 1) % 4 = 1), Nat.add_sub_cancel] at hSecond
  have hStart : (2 : ℤ) ∣ h (8 * k + 2) := by
    simpa only [add_assoc, add_sub_cancel_right, show 8 * k + 1 + 1 = 8 * k + 2 by omega]
      using dvd_sub hSecond hFirst
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases he : j = 8 * k + 2
    · simpa [he] using hStart
    have hn : j - 1 + 1 = j := by omega
    have hstep := hrec (j - 1) (by omega)
    have hprev := ih (j - 1) (by omega) (by omega)
    rw [hn] at hstep
    split at hstep
    · rename_i hm
      have hprev' := ih (j - 1 - 1) (by omega) (by omega)
      omega
    · omega

private noncomputable def Hanna04.ofScaled (b : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => (b j : ℚ) / (j.factorial : ℚ)

private theorem Hanna04.facCoeff_ofScaled (b : ℕ → ℤ) (j : ℕ) :
    facCoeff (Hanna04.ofScaled b) j = (b j : ℚ) := by
  unfold facCoeff Hanna04.ofScaled
  rw [coeff_mk, mul_comm, div_mul_cancel₀ _ (by positivity)]

private theorem Hanna04.dvd_remainder {x : ℤ} {l k : ℕ} (hl : l ≤ k)
    (hd : (2 : ℤ) ^ l ∣ x) : (2 : ℤ) ^ l ∣ x % (2 : ℤ) ^ k := by
  have he := Int.emod_add_mul_ediv x ((2 : ℤ) ^ k)
  have hm := (pow_dvd_pow (2 : ℤ) hl).mul_right (x / (2 : ℤ) ^ k)
  rw [← he] at hd
  simpa only [add_sub_cancel_right] using dvd_sub hd hm

private theorem Hanna04.remainder_valuation {x : ℤ} {k : ℕ}
    (hn : x % (2 : ℤ) ^ k ≠ 0) : padicValInt 2 (x % (2 : ℤ) ^ k) < k := by
  by_contra! h
  have hd : (2 : ℤ) ^ k ∣ x % (2 : ℤ) ^ k := by
    simpa only [Nat.cast_ofNat] using
      (padicValInt_dvd_iff (p := 2) k (x % (2 : ℤ) ^ k)).mpr (Or.inr h)
  have hpos : 0 < (2 : ℤ) ^ k := by positivity
  have he := Int.emod_eq_of_lt (Int.emod_nonneg x hpos.ne') (Int.emod_lt_of_pos x hpos)
  exact hn (he.symm.trans (Int.emod_eq_zero_of_dvd hd))

theorem Hanna04.bounds_from_lift (a : ℕ → ℤ) (ha0 : a 0 = 1)
    (hBase : ∀ j, a j % 2 = if j ≤ 3 then 1 else 0)
    (hLift : ∀ (B : PowerSeries ℚ) (b h : ℕ → ℤ) (k : ℕ), 0 < k →
      (∀ j, facCoeff B j = (b j : ℚ)) →
      (∀ j, a j = b j + (2 : ℤ) ^ k * h j) →
      b 0 = 1 →
      (∀ j, b j % 2 = if j ≤ 3 then 1 else 0) →
      (∀ j, 8 * k ≤ j → b j = 0) →
      (∀ n, 8 * k ≤ n → ∃ z : ℤ, facCoeff ((derivative B).subst (X * B)) n = (z : ℚ) ∧
        (2 : ℤ) ^ (k + 1) ∣ z) →
      ∀ n, 8 * k ≤ n → (2 : ℤ) ∣ h (n + 1) + h n +
        (if n % 4 = 1 then h (n - 1) else 0)) :
    ∀ k n : ℕ, 1 < k → 8 * k - 6 ≤ n → (2 : ℤ) ^ k ∣ a n := by
  have main (m : ℕ) : 0 < m → ∀ n, (if m = 1 then 4 else 8 * m - 6) ≤ n →
      (2 : ℤ) ^ m ∣ a n := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm n hn
      by_cases hm1 : m = 1
      · subst m
        rw [pow_one]
        have h := hBase n
        simp at hn
        omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hk : 0 < k := by omega
      let b := fun j => a j % (2 : ℤ) ^ k
      let h := fun j => a j / (2 : ℤ) ^ k
      let B := Hanna04.ofScaled b
      have hb := Hanna04.facCoeff_ofScaled b
      have hsplit (j : ℕ) : a j = b j + (2 : ℤ) ^ k * h j :=
        (Int.emod_add_mul_ediv _ _).symm
      have hb0 : b 0 = 1 := by
        dsimp [b]
        rw [ha0, Int.emod_eq_of_lt (by decide) (one_lt_pow₀ (by decide) hk.ne')]
      have hbParity (j : ℕ) : b j % 2 = if j ≤ 3 then 1 else 0 := by
        have hd : (2 : ℤ) ∣ (2 : ℤ) ^ k := by
          simpa only [pow_one] using pow_dvd_pow (2 : ℤ) (show 1 ≤ k by omega)
        exact (Int.emod_emod_of_dvd _ hd).trans (hBase j)
      have hv (j : ℕ) (hj : b j ≠ 0) : padicValInt 2 (b j) < k ∧
          j ≤ if padicValInt 2 (b j) = 0 then 3 else 8 * padicValInt 2 (b j) + 1 := by
        have hlt := Hanna04.remainder_valuation hj
        let v := padicValInt 2 (b j)
        change v < k at hlt
        refine ⟨hlt, ?_⟩
        change j ≤ if v = 0 then 3 else 8 * v + 1
        by_contra! hlarge
        have hcut : (if v + 1 = 1 then 4 else 8 * (v + 1) - 6) ≤ j := by
          by_cases hv0 : v = 0
          · simp [hv0] at hlarge ⊢
            omega
          · rw [ite_eq_right (by omega)]
            rw [ite_eq_right hv0] at hlarge
            omega
        have haDvd : (2 : ℤ) ^ (v + 1) ∣ a j :=
          ih _ (by omega) (by omega) j hcut
        have hbDvd : (2 : ℤ) ^ (v + 1) ∣ b j :=
          Hanna04.dvd_remainder (by omega) haDvd
        have hbad := (padicValInt_dvd_iff (p := 2) (v + 1) (b j)).mp (by
          simpa only [Nat.cast_ofNat] using hbDvd)
        exact (not_lt_of_ge (hbad.resolve_left hj)) (Nat.lt_succ_self v)
      have hbTail (j : ℕ) (hj : 8 * k ≤ j) : b j = 0 := by
        by_contra! hnz
        have hbnd := hv j hnz
        split at hbnd <;> omega
      have herr (j : ℕ) (hj : 8 * k ≤ j) :=
        Hanna04.lift_error_subst hk hj hb0 hb hv
      have hrec := hLift B b h k hk hb hsplit hb0 hbParity hbTail herr
      have hn' : 8 * k + 2 ≤ n := by
        rw [ite_eq_right hm1] at hn
        omega
      have hd := Hanna04.tail_of_lift h hrec n hn'
      rw [hsplit, hbTail n (by omega), zero_add, pow_succ]
      exact mul_dvd_mul (dvd_refl _) hd
  intro k n hk hn
  exact main k (by omega) n (by simpa [show k ≠ 1 by omega] using hn)

private theorem Hanna04.choose_two_mod_two (n : ℕ) :
    n.choose 2 % 2 = n / 2 % 2 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2)
  simpa [Nat.ModEq] using h

theorem Hanna04.linear_sum (h : ℕ → ℤ) (n : ℕ) (hn : 8 ≤ n) :
    (2 : ℤ) ∣ (∑ j ∈ Finset.range (n + 1), Hanna04.linearTerm h n j) -
      (h (n + 1) + (if n % 4 = 1 then h (n - 1) else 0)) := by
  let f := fun j => (n.choose j : ℤ) * (h (j + 1) * Hanna04.outerParity j (n - j))
  let K := if (n - 2) % 2 = 1 then (n.choose 2 : ℤ) else 0
  let I := if n % 4 = 1 then (1 : ℤ) else 0
  have hsep : (∑ j ∈ Finset.range (n + 1), Hanna04.linearTerm h n j) =
      (∑ j ∈ Finset.range (n + 1), f j) + (n : ℤ) * h (n - 1) := by
    simp only [Hanna04.linearTerm, mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      _ = ∑ j ∈ Finset.range (n + 1), (if j = 1 then (n : ℤ) * h (n - 1) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = 1 <;> simp [he]
      _ = _ := by simp [Finset.mem_range, show 0 < n by omega]
  have hzero : ∑ j ∈ Finset.range (n - 3), f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    simp only [f, Hanna04.outerParity, ite_eq_right (show n - j ≠ 0 by omega),
      ite_eq_right (show ¬ n - j ≤ 3 by omega), ite_self, mul_zero]
  have hsplit : (∑ j ∈ Finset.range (n + 1), f j) =
      f (n - 3) + f (n - 2) + f (n - 1) + f n := by
    conv_lhs => rw [show n + 1 = (n - 3) + 1 + 1 + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hzero, zero_add, show n - 3 + 1 = n - 2 by omega,
      show n - 3 + 2 = n - 1 by omega, show n - 3 + 3 = n by omega]
  have hf0 : f n = h (n + 1) := by simp [f, Hanna04.outerParity]
  have hp (j d : ℕ) (hd0 : d ≠ 0) (hd3 : d ≤ 3) :
      Hanna04.outerParity j d = if j % 2 = 1 then 1 else 0 := by
    rw [Hanna04.outerParity, ite_eq_right hd0, ite_eq_left hd3]
  have hf1 : (2 : ℤ) ∣ f (n - 1) := by
    by_cases ho : (n - 1) % 2 = 1
    · have hd : (2 : ℤ) ∣ (n : ℤ) := by omega
      rw [show f (n - 1) = (n : ℤ) * h n by
        simp [f, show n - (n - 1) = 1 by omega, hp _ 1 (by decide) (by decide), ho,
          Nat.choose_symm (show 1 ≤ n by omega), show n - 1 + 1 = n by omega]]
      exact hd.mul_right _
    · simp [f, show n - (n - 1) = 1 by omega, hp _ 1 (by decide) (by decide), ho]
  have hf2 : f (n - 2) = K * h (n - 1) := by
    by_cases ho : (n - 2) % 2 = 1 <;>
      simp [f, K, show n - (n - 2) = 2 by omega, hp _ 2 (by decide) (by decide), ho,
        Nat.choose_symm (show 2 ≤ n by omega), show n - 2 + 1 = n - 1 by omega]
  have hf3 : (2 : ℤ) ∣ f (n - 3) := by
    by_cases ho : (n - 3) % 2 = 1
    · have he : n.choose 3 % 2 = 0 := by
        rw [Hanna04.choose_three_mod_two, ite_eq_right (by omega)]
      have hd : (2 : ℤ) ∣ (n.choose 3 : ℤ) := by omega
      rw [show f (n - 3) = (n.choose 3 : ℤ) * h (n - 2) by
        simp [f, show n - (n - 3) = 3 by omega, hp _ 3 (by decide) (by decide), ho,
          Nat.choose_symm (show 3 ≤ n by omega), show n - 3 + 1 = n - 2 by omega]]
      exact hd.mul_right _
    · simp [f, show n - (n - 3) = 3 by omega, hp _ 3 (by decide) (by decide), ho]
  have hcoef : (2 : ℤ) ∣ K + (n : ℤ) - I := by
    have hchoose := Hanna04.choose_two_mod_two n
    dsimp only [K, I]
    split <;> split <;> omega
  have hi : (if n % 4 = 1 then h (n - 1) else 0) = I * h (n - 1) := by
    by_cases he : n % 4 = 1 <;> simp [I, he]
  rw [hsep, hsplit, hf2, hf0, hi]
  convert dvd_add (dvd_add hf3 hf1) (hcoef.mul_right (h (n - 1))) using 1
  ring

theorem Hanna04.lift_recurrence (A B : PowerSeries ℚ) (a b h : ℕ → ℤ) {k : ℕ}
    (hk : 0 < k) (he : (derivative A).subst (X*A) = A)
    (ha : ∀ j, facCoeff A j = (a j : ℚ)) (hb : ∀ j, facCoeff B j = (b j : ℚ))
    (hsplit : ∀ j, a j = b j + (2 : ℤ)^k * h j)
    (_hb0 : b 0 = 1) (ha0 : a 0 = 1)
    (hbParity : ∀ j, b j % 2 = if j ≤ 3 then 1 else 0)
    (hbTail : ∀ j, 8*k ≤ j → b j = 0)
    (herr : ∀ n, 8*k ≤ n → ∃ z : ℤ, facCoeff ((derivative B).subst (X*B)) n =
      (z : ℚ) ∧ (2 : ℤ)^(k+1) ∣ z) :
    ∀ n, 8*k ≤ n → (2 : ℤ) ∣ h (n+1) + h n + (if n%4=1 then h (n-1) else 0) := by
  intro n hn
  have h1 := Hanna04.lift_aux A B a b h hk he ha hb hsplit ha0 hbParity hbTail herr n hn
  have h2 := Hanna04.linear_sum h n (by omega)
  omega

/-- Paul D. Hanna's congruence for OEIS A232696, by induction on the modulus. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro A hA
  obtain ⟨hc, hDerivative⟩ := hA
  have he := Hanna04.reverse A hc hDerivative
  choose a ha using Integral.hanna04 A hc he
  have ha0 : a 0 = 1 := by
    have h : facCoeff A 0 = 1 := by simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]
    rw [ha] at h
    exact_mod_cast h
  refine ⟨a, ha, ?_⟩
  apply Hanna04.bounds_from_lift a ha0 (Hanna04.base_parity A a hc he ha)
  intro B b h k hk hb hsplit hb0 hbParity hbTail herr
  exact Hanna04.lift_recurrence A B a b h hk he ha hb hsplit hb0 ha0 hbParity hbTail herr

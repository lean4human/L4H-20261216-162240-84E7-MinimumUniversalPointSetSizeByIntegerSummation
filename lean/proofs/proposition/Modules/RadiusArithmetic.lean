import SquareSystem
import Mathlib.Data.Nat.Factorial.Basic

namespace IntegerDrawing

theorem coefficient_budget {L m : ℕ} (hm : m ≤ L) :
    400 * (m*m + m*m*m) ≤ 2^((L+10)^3) := by
  let H := L+10
  have hH : 10 ≤ H := by omega
  have hmH : m ≤ H := by omega
  have h2 : m*m ≤ H^2 := by simpa only [pow_two] using Nat.mul_le_mul hmH hmH
  have h3 : m*m*m ≤ H^3 := by simpa only [pow_succ] using Nat.mul_le_mul h2 hmH
  have h23 : H^2 ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h400 : 800 ≤ H^3 := by
    have h := Nat.pow_le_pow_left hH 3
    omega
  have h6 : 6*H ≤ H^3 := by
    have h : 6 ≤ H^2 := (by decide : 6 ≤ 10^2).trans (Nat.pow_le_pow_left hH 2)
    simpa only [pow_succ] using Nat.mul_le_mul_right H h
  calc
    _ ≤ 800 * H^3 := by omega
    _ ≤ H^3 * H^3 := Nat.mul_le_mul_right _ h400
    _ = H^6 := by rw [← pow_add]
    _ ≤ (2^H)^6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2^(6*H) := by rw [← pow_mul, Nat.mul_comm H 6]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h6

theorem variable_budget {L m k : ℕ} (hm : m ≤ L) (hk : k ≤ 2*m + m*m + m*m*m) :
    k ≤ (L+10)^3 := by
  let H := L+10
  have h₁ : 2*m + m*m + m*m*m ≤ 2*L+L*L+L*L*L :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul hm hm))
      (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm)
  exact hk.trans (h₁.trans (by nlinarith))

theorem predetermined_radius (L k : ℕ) (hk : k ≤ (L+10)^3) :
    (5^k).factorial * (1 + (2^((L+10)^3))^(4*k+1))^(5^k) + 1 ≤ 2^(2^((L+10)^8)) := by
  let H := L+10
  let A := H^3
  change k ≤ A at hk
  let N := 5^k
  let D := 4*k+1
  let J := 3*k+1+A*D
  have hA : 7 ≤ A := (by decide : 7 ≤ 10^3).trans (Nat.pow_le_pow_left (by omega : 10 ≤ H) _)
  have hN : N ≤ 2^(3*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) _
  have hfac : N.factorial ≤ (2^(3*k))^N := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)
  have hpow : 1+(2^A)^D ≤ 2^(1+A*D) := by
    rw [← pow_mul, pow_add, pow_one]
    have h : 1 ≤ 2^(A*D) := Nat.one_le_two_pow
    omega
  have hbd : N.factorial*(1+(2^A)^D)^N ≤ 2^(J*N) := by
    calc
      _ ≤ (2^(3*k))^N * (2^(1+A*D))^N :=
        Nat.mul_le_mul hfac (Nat.pow_le_pow_left hpow _)
      _ = _ := by simp only [← pow_add, J, Nat.add_assoc, ← pow_mul, Nat.add_mul]
  have hJ₀ : J ≤ 9*(A+1)^2 := by
    have h : A*D ≤ A*(4*A+1) := Nat.mul_le_mul_left A (by dsimp [D]; omega)
    dsimp [J]
    nlinarith only [h, hk, sq_nonneg (A : ℤ)]
  have hJ : J ≤ 2^(4+2*(A+1)) := by
    calc
      _ ≤ 9*(A+1)^2 := hJ₀
      _ ≤ 2^4*(2^(A+1))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, Nat.mul_comm (A+1), ← pow_add]
  have hJN : J*N ≤ 2^(4+2*(A+1)+3*k) := by
    exact (Nat.mul_le_mul hJ hN).trans_eq (pow_add _ _ _).symm
  have hH5 : 6 ≤ H^5 := (by decide : 6 ≤ 10^5).trans (Nat.pow_le_pow_left (by omega : 10 ≤ H) _)
  have hsmall : 4+2*(A+1)+3*k+1 ≤ H^8 := by
    calc
      _ ≤ 6*A := by omega
      _ ≤ H^5 * A := Nat.mul_le_mul_right _ hH5
      _ = _ := by rw [show A = H^3 from rfl, ← pow_add]
  have hstep : J*N+1 ≤ 2^(H^8) := by
    calc
      _ ≤ 2^(4+2*(A+1)+3*k)+1 := by omega
      _ ≤ 2^(4+2*(A+1)+3*k+1) := by
        rw [pow_succ]
        have hh : 1 ≤ 2^(4+2*(A+1)+3*k) := Nat.one_le_two_pow
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hsmall
  change N.factorial*(1+(2^A)^D)^N + 1 ≤ 2^(2^(H^8))
  calc
    _ ≤ 2^(J*N)+1 := by omega
    _ ≤ 2^(J*N+1) := by
      rw [pow_succ]
      have hh : 1 ≤ 2^(J*N) := Nat.one_le_two_pow
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hstep

end IntegerDrawing

import Laguerre.Hermite
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Identifying the probabilists' Hermite normalization

The Hermite polynomials used in the Laguerre scaling have the plus-sign
generating series `exp(T*u+u²/2)`. Mathlib's `Polynomial.hermite` is the
probabilists' family, with the minus sign. Their evaluations are related
by rotation through `i`. In particular, the absolute imaginary part of
every root of the scaling polynomial is a real root of the actual
probabilists' Hermite polynomial.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex

/-- The lowering identity for Mathlib's probabilists' Hermite family. -/
theorem probabilists_hermite_derivative_succ (n : ℕ) :
    derivative (Polynomial.hermite (n+1))=(n+1 : ℕ)*Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n+1),Polynomial.derivative_sub,
      Polynomial.derivative_mul,ih,Polynomial.derivative_natCast_mul,
      Polynomial.derivative_X,one_mul]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

/-- The evaluated second-order recurrence with its negative sign. -/
theorem probabilists_hermite_aeval_add_two (z : ℂ) (n : ℕ) :
    aeval z (Polynomial.hermite (n+2))=
      z*aeval z (Polynomial.hermite (n+1))-(n+1)*aeval z (Polynomial.hermite n) := by
  change aeval z (Polynomial.hermite ((n+1)+1))=_
  rw [Polynomial.hermite_succ,probabilists_hermite_derivative_succ]
  simp

/-- Exact rotation between the plus-sign scaling family and Mathlib's
probabilists' Hermite polynomials. -/
theorem hermite_rotation_identity (n : ℕ) (z : ℂ) :
    aeval (I*z) (Hermite.hermite n)=I^n*aeval z (Polynomial.hermite n) := by
  change Hermite.hermiteValue (I*z) n=I^n*aeval z (Polynomial.hermite n)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk₁ =>
    have hpow : I^(k+2)=-(I^k) := by rw [pow_add]; simp
    rw [Hermite.hermiteValue_add_two,probabilists_hermite_aeval_add_two,hk,hk₁,hpow,pow_succ]
    ring_nf
    simp only [I_sq]
    ring

/-- The imaginary coordinate of an actual scaling Hermite root is a
real zero of the probabilists' polynomial. -/
theorem probabilists_hermite_im_root {n : ℕ} {w : ℂ}
    (hw : aeval w (Hermite.hermite n)=0) :
    aeval w.im (Polynomial.hermite n)=0 := by
  have hwre := Hermite.re_eq_zero_of_hermite_root hw
  have hwrot : I*(w.im : ℂ)=w := by
    apply Complex.ext <;> simp [hwre]
  have hrot := hermite_rotation_identity n (w.im : ℂ)
  rw [hwrot,hw] at hrot
  have hz : aeval (w.im : ℂ) (Polynomial.hermite n)=0 :=
    (mul_eq_zero.mp hrot.symm).resolve_left (pow_ne_zero _ I_ne_zero)
  have hcast := aeval_algHom_apply Complex.ofRealHom.toIntAlgHom w.im (Polynomial.hermite n)
  change aeval (w.im : ℂ) (Polynomial.hermite n)=
    ((aeval w.im (Polynomial.hermite n) : ℝ) : ℂ) at hcast
  have hh : ((aeval w.im (Polynomial.hermite n) : ℝ) : ℂ)=0 := hcast.symm.trans hz
  exact_mod_cast hh

/-- The nonnegative absolute Hermite zero in the paper is a root of
Mathlib's actual probabilists' Hermite polynomial over `ℝ`. -/
theorem probabilists_hermite_abs_im_root {n : ℕ} {w : ℂ}
    (hw : aeval w (Hermite.hermite n)=0) :
    aeval |w.im| (Polynomial.hermite n)=0 := by
  rcases le_total 0 w.im with hpos | hneg
  · simpa only [abs_of_nonneg hpos] using probabilists_hermite_im_root hw
  · have hnegroot : aeval (-w) (Hermite.hermite n)=0 := by
      change Hermite.hermiteValue (-w) n=0
      rw [Hermite.hermiteValue_neg]
      change (-1 : ℂ)^n*aeval w (Hermite.hermite n)=0
      rw [hw,mul_zero]
    simpa only [neg_im,abs_of_nonpos hneg] using probabilists_hermite_im_root hnegroot

end Laguerre

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Ring

/-! # Lemas de derivada parcial

Derivada parcial de `u(x, t)` em `t` é `deriv (fun t => u x t) t`, e em `x` é
`deriv (fun x => u x t) x`. Os lemas abaixo são as regras da cadeia que as
soluções por características usam.
-/

public section

namespace EDP

/-- `∂/∂t f (x - c t) = -c f'(x - c t)`. -/
theorem hasDerivAt_comp_sub_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x c t : ℝ) :
    HasDerivAt (fun t => f (x - c * t)) (deriv f (x - c * t) * -c) t := by
  have h : HasDerivAt (fun t => x - c * t) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
  exact (hf (x - c * t)).hasDerivAt.comp t h

/-- `∂/∂x f (x - a) = f'(x - a)`. -/
theorem hasDerivAt_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a x : ℝ) :
    HasDerivAt (fun x => f (x - a)) (deriv f (x - a)) x := by
  have h : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id' x).sub_const a
  have := (hf (x - a)).hasDerivAt.comp x h
  rwa [mul_one] at this

/-- `∂/∂t f (x + c t) = c f'(x + c t)`. -/
theorem hasDerivAt_comp_add_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x c t : ℝ) :
    HasDerivAt (fun t => f (x + c * t)) (deriv f (x + c * t) * c) t := by
  have h : HasDerivAt (fun t => x + c * t) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add x
  exact (hf (x + c * t)).hasDerivAt.comp t h

/-- `∂/∂x f (x + a) = f'(x + a)`. -/
theorem hasDerivAt_comp_add_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a x : ℝ) :
    HasDerivAt (fun x => f (x + a)) (deriv f (x + a)) x := by
  have h : HasDerivAt (fun x => x + a) 1 x := (hasDerivAt_id' x).add_const a
  have := (hf (x + a)).hasDerivAt.comp x h
  rwa [mul_one] at this

section Trig

open Real

/-- `∂/∂x (a x) = a`. -/
theorem linear (a x : ℝ) : HasDerivAt (fun x => a * x) a x := by
  have := (hasDerivAt_id' x).const_mul a
  rwa [mul_one] at this

/-- `∂/∂x (c sin(a x)) = a c cos(a x)`. -/
theorem seno_x (a c x : ℝ) : HasDerivAt (fun x => c * sin (a * x)) (a * c * cos (a * x)) x := by
  convert (linear a x).sin.const_mul c using 1
  ring

/-- `∂/∂x (c cos(a x)) = -a c sin(a x)`. -/
theorem cosseno_x (a c x : ℝ) : HasDerivAt (fun x => c * cos (a * x)) (-a * c * sin (a * x)) x := by
  convert (linear a x).cos.const_mul c using 1
  ring

/-- `∂/∂y (c sinh(a y)) = a c cosh(a y)`. -/
theorem senoh_y (a c y : ℝ) : HasDerivAt (fun y => c * sinh (a * y)) (a * c * cosh (a * y)) y := by
  convert (linear a y).sinh.const_mul c using 1
  ring

/-- `∂/∂y (c cosh(a y)) = a c sinh(a y)`. -/
theorem cossenoh_y (a c y : ℝ) : HasDerivAt (fun y => c * cosh (a * y)) (a * c * sinh (a * y)) y := by
  convert (linear a y).cosh.const_mul c using 1
  ring

/-- `∂/∂x H(a x + c) = a H'(a x + c)`. -/
theorem hasDerivAt_comp_mul_add {H : ℝ → ℝ} (hH : Differentiable ℝ H) (a c x : ℝ) :
    HasDerivAt (fun x => H (a * x + c)) (deriv H (a * x + c) * a) x :=
  (hH (a * x + c)).hasDerivAt.comp x ((linear a x).add_const c)

/-- `∂/∂y H(c + y) = H'(c + y)`. -/
theorem hasDerivAt_comp_const_add {H : ℝ → ℝ} (hH : Differentiable ℝ H) (c y : ℝ) :
    HasDerivAt (fun y => H (c + y)) (deriv H (c + y)) y := by
  have := (hH (c + y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_add c)
  rwa [mul_one] at this

end Trig

end EDP

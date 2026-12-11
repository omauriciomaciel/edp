module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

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

end EDP

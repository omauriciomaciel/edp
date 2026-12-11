module

public import EDP.Basico
public import Mathlib.Tactic.Ring

/-! # Ex01 - Equação do transporte

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex01.

O notebook acha `u(x, t) = f(x - c t)` para `u_t + c u_x = 0` com `u(x, 0) = f(x)`
(lá `y` faz o papel de `t`). Aqui se prova que essa `u` satisfaz a EDP.
-/

public section

namespace EDP.PrimeiraOrdem

theorem transporte (f : ℝ → ℝ) (hf : Differentiable ℝ f) (c x t : ℝ) :
    deriv (fun t => f (x - c * t)) t
      + c * deriv (fun x => f (x - c * t)) x = 0 := by
  rw [(hasDerivAt_comp_sub_mul hf x c t).deriv, (hasDerivAt_comp_sub_const hf (c * t) x).deriv]
  ring

/-- A condição inicial: em `t = 0`, `u = f`. -/
theorem transporte_inicial (f : ℝ → ℝ) (c x : ℝ) : f (x - c * 0) = f x := by
  simp

end EDP.PrimeiraOrdem

module

public import EDP.Basico
public import Mathlib.Tactic.Ring

/-! # Ex06 - Lado direito trigonométrico

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex06.

O notebook acha `u(x, y) = F(3x + y) - sin(y)/3 + sin(3x + y)/3 - cos(x) + 1` para
`u_x - 3u_y = sin x + cos y`, com `F` arbitrária (o valor de `u` na reta `x = 0`).
Aqui se prova que essa `u` satisfaz a EDP para qualquer `F` derivável e que
`u(0, s) = F(s)`.
-/

open Real

public section

namespace EDP.PrimeiraOrdem

theorem ex06 (F : ℝ → ℝ) (hF : Differentiable ℝ F) (x y : ℝ) :
    deriv (fun x => F (3 * x + y) - sin y / 3 + sin (3 * x + y) / 3 - cos x + 1) x
      - 3 * deriv (fun y => F (3 * x + y) - sin y / 3 + sin (3 * x + y) / 3 - cos x + 1) y
      = sin x + cos y := by
  have hx : HasDerivAt (fun x => F (3 * x + y) - sin y / 3 + sin (3 * x + y) / 3 - cos x + 1)
      (deriv F (3 * x + y) * 3 + cos (3 * x + y) * 3 / 3 - -sin x) x :=
    ((((hasDerivAt_comp_mul_add hF 3 y x).sub_const (sin y / 3)).add
      (((linear 3 x).add_const y).sin.div_const 3)).sub (Real.hasDerivAt_cos x)).add_const 1
  have hy : HasDerivAt (fun y => F (3 * x + y) - sin y / 3 + sin (3 * x + y) / 3 - cos x + 1)
      (deriv F (3 * x + y) - cos y / 3 + cos (3 * x + y) * 1 / 3) y :=
    ((((hasDerivAt_comp_const_add hF (3 * x) y).sub ((Real.hasDerivAt_sin y).div_const 3)).add
      (((hasDerivAt_id' y).const_add (3 * x)).sin.div_const 3)).sub_const (cos x)).add_const 1
  rw [hx.deriv, hy.deriv]
  ring

theorem ex06_inicial (F : ℝ → ℝ) (s : ℝ) :
    (fun x y => F (3 * x + y) - sin y / 3 + sin (3 * x + y) / 3 - cos x + 1) 0 s = F s := by
  show F (3 * 0 + s) - sin s / 3 + sin (3 * 0 + s) / 3 - cos 0 + 1 = F s
  simp only [mul_zero, zero_add, Real.cos_zero]
  ring

end EDP.PrimeiraOrdem

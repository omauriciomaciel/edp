module

public import EDP.Basico
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex07 - Parâmetros simbólicos

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex07.

`u_x - a u_y = e^{mx} cos(by)`, sem condição inicial. Com `D = a²b² + m²`, o
notebook acha (e confere que é igual a esta forma)

  u = H(ax + y) + e^{mx}(m cos(by) - ab sin(by))/D,
  H(ξ) = F(ξ) + (ab sin(bξ) - m cos(bξ))/D,

com `F` arbitrária. `H(ax + y)` é constante nas características e o outro termo é
uma solução particular. Aqui se prova que essa `u` satisfaz a EDP para qualquer `F`
derivável (com `D ≠ 0`, o que vale sempre que `m ≠ 0`) e que `u(0, s) = F(s)`.
-/

open Real

public section

namespace EDP.PrimeiraOrdem

/-- A parte de `u` que só depende de `ax + y`. -/
noncomputable def ex07H (F : ℝ → ℝ) (a b m ξ : ℝ) : ℝ :=
  F ξ + (a * b * sin (b * ξ) - m * cos (b * ξ)) / (a ^ 2 * b ^ 2 + m ^ 2)

theorem ex07H_derivavel {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a b m : ℝ) :
    Differentiable ℝ (ex07H F a b m) := by
  unfold ex07H
  fun_prop

theorem ex07 (F : ℝ → ℝ) (hF : Differentiable ℝ F) {a b m : ℝ} (hD : a ^ 2 * b ^ 2 + m ^ 2 ≠ 0)
    (x y : ℝ) :
    deriv (fun x => ex07H F a b m (a * x + y)
        + exp (m * x) * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2)) x
      - a * deriv (fun y => ex07H F a b m (a * x + y)
        + exp (m * x) * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2)) y
      = exp (m * x) * cos (b * y) := by
  have hH := ex07H_derivavel hF a b m
  have hx : HasDerivAt (fun x => ex07H F a b m (a * x + y)
        + exp (m * x) * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2))
      (deriv (ex07H F a b m) (a * x + y) * a
        + exp (m * x) * m * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2)) x :=
    (hasDerivAt_comp_mul_add hH a y x).add
      ((((linear m x).exp).mul_const (m * cos (b * y) - a * b * sin (b * y))).div_const
        (a ^ 2 * b ^ 2 + m ^ 2))
  have hy : HasDerivAt (fun y => ex07H F a b m (a * x + y)
        + exp (m * x) * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2))
      (deriv (ex07H F a b m) (a * x + y)
        + exp (m * x) * (-b * m * sin (b * y) - b * (a * b) * cos (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2)) y :=
    (hasDerivAt_comp_const_add hH (a * x) y).add
      ((((cosseno_x b m y).sub (seno_x b (a * b) y)).const_mul (exp (m * x))).div_const
        (a ^ 2 * b ^ 2 + m ^ 2))
  rw [hx.deriv, hy.deriv]
  field_simp
  ring

theorem ex07_inicial (F : ℝ → ℝ) (a b m s : ℝ) :
    (fun x y => ex07H F a b m (a * x + y)
      + exp (m * x) * (m * cos (b * y) - a * b * sin (b * y)) / (a ^ 2 * b ^ 2 + m ^ 2)) 0 s = F s := by
  show ex07H F a b m (a * 0 + s)
    + exp (m * 0) * (m * cos (b * s) - a * b * sin (b * s)) / (a ^ 2 * b ^ 2 + m ^ 2) = F s
  rw [ex07H]
  simp only [mul_zero, zero_add, Real.exp_zero, one_mul]
  ring

end EDP.PrimeiraOrdem

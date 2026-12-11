module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Ex09 - Termo não linear do lado direito

Resolução: `notebooks/01_primeira_ordem/02_quasilineares.ipynb`, Ex09.

O notebook acha `u(x, y) = (x - y)/(1 - (x - y)y)` para `u_x + u_y = u²` com
`u(s, 0) = s`. Aqui se prova que essa `u` satisfaz a EDP onde está definida (o
denominador não se anula; ali a solução explode) e a condição inicial.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex09 (x y : ℝ) (h : 1 - (x - y) * y ≠ 0) :
    deriv (fun x => (x - y) / (1 - (x - y) * y)) x + deriv (fun y => (x - y) / (1 - (x - y) * y)) y
      = ((x - y) / (1 - (x - y) * y)) ^ 2 := by
  have hx : HasDerivAt (fun x => (x - y) / (1 - (x - y) * y))
      ((1 * (1 - (x - y) * y) - (x - y) * -(1 * y)) / (1 - (x - y) * y) ^ 2) x :=
    ((hasDerivAt_id' x).sub_const y).div ((((hasDerivAt_id' x).sub_const y).mul_const y).const_sub 1) h
  have hy : HasDerivAt (fun y => (x - y) / (1 - (x - y) * y))
      ((-1 * (1 - (x - y) * y) - (x - y) * -(-1 * y + (x - y) * 1)) / (1 - (x - y) * y) ^ 2) y :=
    ((hasDerivAt_id' y).const_sub x).div
      ((((hasDerivAt_id' y).const_sub x).mul (hasDerivAt_id' y)).const_sub 1) h
  rw [hx.deriv, hy.deriv]
  field_simp
  ring

theorem ex09_inicial (s : ℝ) : (fun x y : ℝ => (x - y) / (1 - (x - y) * y)) s 0 = s := by
  simp

end EDP.PrimeiraOrdem

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Ex08 - Burgers sem viscosidade

Resolução: `notebooks/01_primeira_ordem/02_quasilineares.ipynb`, Ex08.

O notebook acha `u(x, y) = x/(1 + y)` para `u u_x + u_y = 0` com `u(s, 0) = s`.
Aqui se prova que essa `u` satisfaz a EDP onde está definida (`y ≠ -1`, onde as
características se cruzam) e a condição inicial.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex08 (x y : ℝ) (h : 1 + y ≠ 0) :
    x / (1 + y) * deriv (fun x => x / (1 + y)) x + deriv (fun y => x / (1 + y)) y = 0 := by
  have hx : HasDerivAt (fun x => x / (1 + y)) (1 / (1 + y)) x := (hasDerivAt_id' x).div_const (1 + y)
  have hy : HasDerivAt (fun y => x / (1 + y)) ((0 * (1 + y) - x * 1) / (1 + y) ^ 2) y :=
    (hasDerivAt_const y x).div ((hasDerivAt_id' y).const_add 1) h
  rw [hx.deriv, hy.deriv]
  field_simp
  ring

theorem ex08_inicial (s : ℝ) : (fun x y : ℝ => x / (1 + y)) s 0 = s := by
  simp

end EDP.PrimeiraOrdem

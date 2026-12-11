module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Ex11 - Sistema acoplado

Resolução: `notebooks/01_primeira_ordem/02_quasilineares.ipynb`, Ex11.

O notebook acha `u(x, y) = (x + y + y²/2)/(1 + y)` para `u u_x + u_y = 1` com
`u(s, 0) = s`. Aqui se prova que essa `u` satisfaz a EDP onde está definida
(`y ≠ -1`) e a condição inicial.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex11 (x y : ℝ) (h : 1 + y ≠ 0) :
    (x + y + y ^ 2 / 2) / (1 + y) * deriv (fun x => (x + y + y ^ 2 / 2) / (1 + y)) x
      + deriv (fun y => (x + y + y ^ 2 / 2) / (1 + y)) y = 1 := by
  have hx : HasDerivAt (fun x => (x + y + y ^ 2 / 2) / (1 + y)) (1 / (1 + y)) x :=
    (((hasDerivAt_id' x).add_const y).add_const (y ^ 2 / 2)).div_const (1 + y)
  have p : HasDerivAt (fun y : ℝ => y ^ 2) (((2 : ℕ) : ℝ) * y ^ 1) y := hasDerivAt_pow 2 y
  have hy : HasDerivAt (fun y => (x + y + y ^ 2 / 2) / (1 + y))
      (((1 + ((2 : ℕ) : ℝ) * y ^ 1 / 2) * (1 + y) - (x + y + y ^ 2 / 2) * 1) / (1 + y) ^ 2) y :=
    (((hasDerivAt_id' y).const_add x).add (p.div_const 2)).div ((hasDerivAt_id' y).const_add 1) h
  rw [hx.deriv, hy.deriv]
  field_simp
  ring

theorem ex11_inicial (s : ℝ) : (fun x y : ℝ => (x + y + y ^ 2 / 2) / (1 + y)) s 0 = s := by
  simp

end EDP.PrimeiraOrdem

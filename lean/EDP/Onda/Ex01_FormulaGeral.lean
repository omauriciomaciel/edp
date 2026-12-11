module

public import EDP.Onda.DAlembert
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex01 - Fórmula geral

Resolução: `notebooks/02_onda/01_dalembert.ipynb`, Ex01.

O Ex01 é a própria fórmula de d'Alembert com `f` e `g` quaisquer, provada em
`DAlembert.lean`. Aqui ela recebe os nomes do exemplo.
-/

public section

namespace EDP.Onda

alias ex01_onda := dalembert_onda
alias ex01_inicial := dalembert_inicial
alias ex01_velocidade := dalembert_velocidade

end EDP.Onda

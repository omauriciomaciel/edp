# EDP

Resoluções de Equações Diferenciais Parciais passo a passo. Os notebooks resolvem
com SymPy e as provas em Lean 4 + Mathlib confirmam que cada solução satisfaz a EDP.

- `src/edp/`: código Python que os notebooks importam (`parsing`, `caracteristicas`,
  `verificacao`, `graficos`). Corrigir um bug aqui corrige todos os notebooks.
- `notebooks/`: um notebook por método. Cada exemplo segue o roteiro enunciado →
  método → resolução → verificação por substituição → gráfico → prova em Lean.
- `lean/`: as provas. O Lean não procura a solução, só prova que ela funciona.

Cada exemplo tem o mesmo nome (`Ex01`, `Ex02`...) no notebook e no arquivo Lean.

## Índice

| Exemplo | EDP | Notebook | Prova |
|---|---|---|---|
| Ex01 | Transporte $u_t + c u_x = 0$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex01_Transporte](lean/EDP/PrimeiraOrdem/Ex01_Transporte.lean) |
| Ex02 | $3u_x - 4u_y = x^2$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex02_CoeficientesConstantes](lean/EDP/PrimeiraOrdem/Ex02_CoeficientesConstantes.lean) |
| Ex03 | $-y u_x + x u_y = 4xy$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | pendente |
| Ex04 | $5u_x - 4u_y = x^3 + 1 + 2e^{3y}$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | pendente |
| Ex05 | $u_y = x^2 + y^2$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | pendente |
| Ex06 | $u_x - 3u_y = \sin x + \cos y$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | pendente |
| Ex07 | $u_x - a u_y = e^{mx}\cos(by)$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | pendente |
| Ex08 | Burgers $u u_x + u_y = 0$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | pendente |
| Ex09 | $u_x + u_y = u^2$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | pendente |
| Ex10 | $x u_x + y u_y = u$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | [Ex10_LinearComTermoU](lean/EDP/PrimeiraOrdem/Ex10_LinearComTermoU.lean) |
| Ex11 | $u u_x + u_y = 1$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | pendente |

[00_introducao_sympy](notebooks/00_introducao_sympy.ipynb) apresenta `parse_latex`,
`dsolve` e sistemas de EDOs.

## Como rodar

```sh
python -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt   # instala também o pacote edp (-e .)
jupyter lab notebooks/
```

Provas (precisa do [elan](https://github.com/leanprover/elan) e de ~7 GB para o cache do Mathlib):

```sh
cd lean
lake exe cache get
lake build
```

A CI (`.github/workflows/ci.yml`) executa todos os notebooks e roda `lake build --wfail`
a cada push, então um `sorry` esquecido falha o build.

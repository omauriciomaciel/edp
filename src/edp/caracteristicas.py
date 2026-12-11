"""Método das características para a u_x + b u_y = c (lineares e quasilineares)."""
from sympy import (Dummy, Eq, Function, PolynomialError, Pow, S, dsolve, integrate,
                   radsimp, ratsimpmodprime, simplify, solve)
from sympy.core.function import AppliedUndef
from sympy.solvers.ode.systems import dsolve_system

from .parsing import U, coeficientes, curva_inicial, s, t, x, y
from .verificacao import e_zero, verifica

X, Y, Z = Function('x')(t), Function('y')(t), Function('u')(t)


def _simplifica_raizes(e):
    """Simplifica usando sqrt(p)**2 = p, que simplify() não enxerga
    (ex.: inverter x = s cos t, y = s sin t deixa frações com sqrt(x**2 + y**2))."""
    raizes = [r for r in e.atoms(Pow) if r.exp == S.Half and r.base.is_polynomial(x, y)]
    if not raizes:
        return e
    R = [Dummy() for _ in raizes]
    try:
        e = ratsimpmodprime(e.subs(dict(zip(raizes, R))), [r**2 - q.base for r, q in zip(R, raizes)], x, y, *R)
    except PolynomialError:  # e não é racional em x, y, R (ex.: tem exp ou F)
        return e
    return e.subs(dict(zip(R, raizes)))


def caracteristicas(eqs, ini):
    """Resolve G'(t) = eqs[G], G(0) = ini[G], para G em x(t), y(t), u(t).

    Em ordem: primeiro as equações que só dependem de si mesmas (ou das já
    resolvidas); se sobrar um bloco acoplado (ex.: rotação x' = -y, y' = x),
    ele vai junto para dsolve_system.
    """
    sol, pend = {}, dict(eqs)
    while pend:
        pend = {G: r.subs(sol) for G, r in pend.items()}
        prontas = [G for G, r in pend.items() if {g for g in r.atoms(AppliedUndef) if g.has(t)} <= {G}]
        if not prontas:
            grupo = {G: r for G, r in pend.items() if not r.has(Z)} or pend
            # ponytail: ics aplicadas à mão; dsolve_system(ics=...) quebra quando um coeficiente é 0
            gerais = {e.lhs: e.rhs.doit() for e in dsolve_system(
                [Eq(G.diff(t), r) for G, r in grupo.items()], funcs=list(grupo), t=t, doit=True)[0]}
            consts = set().union(*(v.free_symbols for v in gerais.values())) \
                - set().union(*(r.free_symbols for r in grupo.values())) - {t}
            c = solve([v.subs(t, 0) - ini[G] for G, v in gerais.items()], list(consts), dict=True)[0]
            sol.update({G: v.subs(c) for G, v in gerais.items()})
            pend = {G: r for G, r in pend.items() if G not in grupo}
            continue
        G = prontas[0]
        r = pend.pop(G)
        if not r.has(G):  # G' = r(t): integra direto
            tau = Dummy('tau')
            sol[G] = ini[G] + integrate(r.subs(t, tau), (tau, 0, t), conds='none')
        else:
            e = dsolve(Eq(G.diff(t), r), G, ics={G.subs(t, 0): ini[G]})
            # ponytail: com várias soluções (ex.: raízes) fica a primeira; a checagem final acusa se errar
            sol[G] = (e[0] if isinstance(e, list) else e).rhs
    return sol


def resolve(latex_eq, ics=None):
    """Resolve a u_x + b u_y = c pelo método das características, com a, b, c
    funções de (x, y, u): cobre as lineares e as quasilineares.

    ics: curva inicial em LaTeX, ex. r'u(s,0)=2s'. Sem ics, usa u = F(s) na curva
    x=0 (ou y=0 se a=0), com F arbitrária.
    """
    a, b, c = coeficientes(latex_eq)
    (x0, y0), h = curva_inicial(ics, a)

    # curvas características: x' = a, y' = b, u' = c, partindo da curva inicial em t=0
    curva = {x: X, y: Y, U: Z}
    sol = caracteristicas({X: a.subs(curva), Y: b.subs(curva), Z: c.subs(curva)}, {X: x0, Y: y0, Z: h})
    xs, ys, u_st = sol[X], sol[Y], sol[Z]

    # volta para (x, y): inverte x = x(s,t), y = y(s,t)
    erro = NotImplementedError(f'sem forma explícita; paramétrica: x={xs}, y={ys}, u={u_st}')
    try:
        inversas = solve([Eq(x, xs), Eq(y, ys)], [s, t], dict=True)
    except NotImplementedError:
        raise erro from None
    for inv in inversas:
        u = _simplifica_raizes(simplify(u_st.subs({k: simplify(radsimp(v)) for k, v in inv.items()})))
        if verifica(latex_eq, u) and e_zero(u.subs({x: x0, y: y0}, simultaneous=True) - h):
            return u
    raise erro

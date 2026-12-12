# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Upper Equality in the Quaternionic Deutsch Entropic Uncertainty Principle

## Original statement

    Classify every state in the common entropy domain that attains the upper bound in Krishna’s quaternionic Deutsch inequality.
    \[
    S_\tau(x)+S_\omega(x)=\log\!\bigl(\mu(\Omega)\nu(\Delta)\bigr).
    \]
    Determine which frame pairs admit at least one such state.
    
    The coefficient criteria to verify are as follows. Write $M=\mu(\Omega)$ and $N=\nu(\Delta)$. For an admissible state, let $p$ and $q$ be its two normalized squared coefficient functions as defined below. For any such density $r$ on a measure space $(X,\lambda)$, define
    \[
    T_\lambda(r)=\sum_{n=1}^{\infty}\int_{\{t\in X:\,r(t)\le 2^{-n}\}}r(t)\,\mathrm{d}\lambda(t).
    \]
    
    - With both masses finite, upper equality holds exactly when $p=1/M$ $\mu$-almost everywhere and $q=1/N$ $\nu$-almost everywhere.
    - With at least one mass infinite, upper equality holds exactly when $T_\mu(p)=+\infty$ or $T_\nu(q)=+\infty$.
    
    For the frame-pair classification, write $\mathcal R$ for the range of the joint coefficient map on $Q$ shown below.
    \[
    x\longmapsto\bigl((\langle\tau_\alpha,x\rangle)_{\alpha\in\Omega},(\langle\omega_\beta,x\rangle)_{\beta\in\Delta}\bigr).
    \]
    An upper-equality state exists exactly when $\mathcal R$ contains a pair $(a,b)$ with every entry nonzero, $\int_\Omega |a_\alpha|^2\,\mathrm{d}\mu(\alpha)=1$, and the applicable coefficient criterion above for $p=|a|^2$ and $q=|b|^2$.

## Source or original work

    K. Mahesh Krishna, Quaternionic Buzano-Dragomir Inequality and Deutsch Entropic Uncertainty Principle, arXiv version one, 2026. Section Two, Question Two dot Twelve on page twelve, upper bound in Equation Eleven on page eleven.

## Definitions and assumptions

    Let $Q$ be a complete right quaternionic Hilbert space with inner product right-linear in the second argument. Let $(\Omega,\mu)$ and $(\Delta,\nu)$ be arbitrary measure spaces. For every $y\in Q$, require $\alpha\mapsto\langle\tau_\alpha,y\rangle$ and $\beta\mapsto\langle\omega_\beta,y\rangle$ to be measurable and require
    \[
    \int_\Omega |\langle\tau_\alpha,y\rangle|^2\,\mathrm{d}\mu(\alpha)
    =\|y\|^2=
    \int_\Delta |\langle\omega_\beta,y\rangle|^2\,\mathrm{d}\nu(\beta).
    \]
    Assume $\|\tau_\alpha\|\le 1$ for every $\alpha\in\Omega$ and $\|\omega_\beta\|\le 1$ for every $\beta\in\Delta$.
    
    A state is admissible if $x\ne 0$, $\langle\tau_\alpha,x\rangle\ne 0$ for every $\alpha\in\Omega$, and $\langle\omega_\beta,x\rangle\ne 0$ for every $\beta\in\Delta$. These pointwise conditions include indices in null sets. Put $u=x/\|x\|$ using right multiplication by the inverse real norm, $p(\alpha)=|\langle\tau_\alpha,u\rangle|^2$, and $q(\beta)=|\langle\omega_\beta,u\rangle|^2$. The entropies use natural logarithms:
    \[
    S_\tau(x)=\int_\Omega -p(\alpha)\log p(\alpha)\,\mathrm{d}\mu(\alpha),
    \qquad
    S_\omega(x)=\int_\Delta -q(\beta)\log q(\beta)\,\mathrm{d}\nu(\beta).
    \]
    Use extended nonnegative integral values and $\log(+\infty)=+\infty$ for the upper bound. Parseval and the pointwise norm bounds imply $M,N\ge 1$ whenever an admissible state exists.

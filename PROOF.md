# Free Groups Are Subgroup Rigid over Every Field

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/jaikinzapirain-2403-09515-c0a1f2beb>
- **Source problem:** arXiv:2403.09515
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25033778>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Jaikin-Zapirain proved that a free group $F$ is $\D_{\mathbb F_2[F]}$-subgroup
rigid and $L^2$-subgroup rigid, and conjectured that it is
$\D_{\mathbb F_p[F]}$-subgroup rigid for every odd prime $p$. We prove
this for every field $K$ and every subgroup $H\le F$: the
$\D_{K[F]}$-torsion of $I_{K[F]}/{}^FI_{K[H]}$ is
${}^FI_{K[\widetilde H]}/{}^FI_{K[H]}$ for a unique subgroup
$\widetilde H\ge H$. For finitely generated $H$, the subgroup
$\widetilde H$ is the largest subgroup containing $H$ of minimal rank;
in particular it does not depend on $K$, which settles both parts of
Jaikin-Zapirain's companion conjecture on mod-$p$ $L^2$-Betti numbers.
The key new step recognizes subgroup ideals as left ideals that are also
coideals, using coefficient slices in a Malcev--Neumann series ring.

## Introduction

For a group $G$, a field $K$ and a subgroup $U\le G$, write
$I_{K[G]}$ for the augmentation ideal and
$\aug{G}{U}=K[G]I_{K[U]}=\sum_{u\in U}K[G](u-1)$ for the left ideal it
generates. Following Jaikin-Zapirain~\cite{JZ}, a free group $F$ is
*$\D_{K[F]*$-subgroup rigid} if for every finitely generated
$H\le F$ there is a subgroup $\widetilde H\ge H$ with
\[
  \tor_{K[F]}\bigl(I_{K[F]}/\aug FH\bigr)=\aug F{\widetilde H}/\aug FH,
\]
where $\D_{K[F]}$ is the universal division ring of fractions of $K[F]$
and $\tor_{K[F]}(N)$ is the kernel of $N\to\D_{K[F]}\otimes_{K[F]}N$,
$x\mapsto1\otimes x$. A priori the torsion is just a submodule of
$I_{K[F]}/\aug FH$; rigidity says it is cut out by a subgroup.
Jaikin-Zapirain proved $\D_{\mathbb F_2[F]}$-subgroup rigidity
\cite[Theorem~3.5]{JZ}, deduced $L^2$-subgroup rigidity
(the case $K=\mathbb Q$) \cite[Theorem~1.1]{JZ}, and used it to show that
compressed and inert subgroups coincide, answering a question of Dicks
and Ventura \cite[Corollary~1.2]{JZ}. The
characteristic-two argument rests on \cite[Lemma~3.6]{JZ}: a codimension-one
submodule of $I_{\mathbb F_2[F]}$ with trivial quotient is
${}^F I_{\mathbb F_2[U]}$ for an index-two subgroup $U$, by counting both sides. For odd
$p$ the count breaks, and the paper leaves the odd primes open as
\cite[Section~4, Conjecture~1]{JZ}, split further into
\cite[Section~4, Conjecture~2]{JZ}. We settle both, for every field.

**Theorem.** 
Let $F$ be a free group of arbitrary rank, $K$ a field, and
$\varphi\colon K[F]\to\D$ a division $K[F]$-ring with Property~(P1)
of \cite[Section~2.5]{JZ} (for instance $\D=\D_{K[F]}$). For every
subgroup $H\le F$ there is a unique subgroup $\widetilde H_K\le F$
containing $H$ such that
\[
  \tor_{\D}\bigl(I_{K[F]}/\aug FH\bigr)=\aug F{\widetilde H_K}/\aug FH .
\]
In particular $F$ is $\D_{\mathbb F_p[F]}$-subgroup rigid for every
odd prime $p$, proving \cite[Section~4, Conjecture~1]{JZ}.

For finitely generated $H\le F$ put, as in \cite[Corollary~1.5]{JZ},
\[
  \bpi(H\le F)=\min\{\rk W: H\le W\le F\},\qquad
  \Crit(H\le F)=\{W: H\le W\le F,\ \rk W=\bpi(H\le F)\}.
\]

**Corollary.** 
Let $F$ be a free group, $K$ a field, $H\le F$ finitely generated, and
$\widetilde H_K$ as in Theorem~(thm:main) for $\D=\D_{K[F]}$.

- $\widetilde H_K$ is the largest element of $\Crit(H\le F)$. Hence
  $\widetilde H_K$ does not depend on $K$ and equals the $L^2$-closure
  $\widetilde H$ of $H$, and $I_{K[F]}/\aug F{\widetilde H}$ is
  $\D_{K[F]}$-torsion-free.

- $\beta_1^{K[F]}(I_{K[F]}/\aug FH)=\rk H-\bpi(H\le F)$, and
  $\beta_0^{K[F]}(I_{K[F]}/\aug FH)=\beta_0^{\mathbb Q[F]}(I_{\mathbb Q[F]}/{}^FI_{\mathbb Q[H]})$,
  both being $\rk F-\bpi(H\le F)$ when $\rk F<\infty$ and $\rk F$
  otherwise.

With $K=\mathbb F_p$, part~(1) gives
\cite[Section~4, Conjecture~2(2)]{JZ} and part~(2) gives
\cite[Section~4, Conjecture~2(1)]{JZ}. Part~(2) also extends
\cite[Theorem~3.12]{JZ}, proved there in characteristics $0$ and~$2$, to
every characteristic.

\smallskip\noindent*Conventions.*
We follow \cite[Sections~2.1--2.5]{JZ}: modules and actions are on the
left, $R=K[F]$, $\varepsilon\colon R\to K$ is the augmentation, and for a
division $R$-ring $\E$ we write $\tor_\E(N)=\ker(N\to\E\otimes_RN)$ and
$\beta_i^{\E}(N)=\dim_\E\Tor_i^R(\E,N)$, abbreviated $\beta_i^{K[F]}$ when
$\E=\D_{K[F]}$. Property~(P1) says
$\dim_\D(\D\otimes_RN)\le\dim_\E(\E\otimes_RN)$ for every division
$R$-ring $\E$ and every finitely presented $N$; for free $F$ the
universal $\D_{K[F]}$ exists because $K[F]$ is a Sylvester domain
\cite{DS78}, and it is unique up to isomorphism \cite{Ma80}. Two facts
from \cite{JZ} are used throughout: $\aug GU\le\aug GV$ forces $U\le V$,
since $U$ is the stabilizer of the class of $1$ in $K[G]/\aug GU$
\cite[Lemma~2.1]{JZ}; and $\aug GU\cong K[G]\otimes_{K[U]}I_{K[U]}$
\cite[Lemma~2.2]{JZ}, so by Nielsen--Schreier $\aug FU$ is free of rank
$\rk U$. In particular the subgroup in Theorem~(thm:main) is unique
once it exists.

\smallskip\noindent*Strategy.*
Instead of $\D_{K[F]}$ we first work in the Malcev--Neumann division ring
$\M=K((F,\prec))$, whose elements have honest coefficients indexed by
$F$. Section~(sec:criterion) shows that subgroup rigidity follows from
the vanishing of one $\Tor_1$, by proving that the torsion preimage is a
coideal; Section~(sec:tor) proves that vanishing over $\M$;
Section~(sec:proofs) transfers the answer from $\M$ to any division
ring with~(P1) and derives Corollary~(cor:crit).

## A coalgebra criterion for subgroup ideals

Let $(G,\prec)$ be a bi-ordered group, that is, $\prec$ is a total order
with $a\prec b\Rightarrow xay\prec xby$. By the theorem of
Malcev~\cite{Mal48} and Neumann~\cite[Theorem~5.7]{Neu49a}, the formal
series $a=\sum_g a_gg$ ($a_g\in K$) with $\prec$-well-ordered support
$\supp a$ form a division ring $\M=K((G,\prec))$ containing $R=K[G]$.
Free groups of any rank are bi-orderable
\cite{Shi47,Vin49}.

The idea of the criterion is the following. A left ideal $T\le R$ with
$T\subseteq I_{K[G]}$ is of the form $\aug GU$ exactly when the coproduct
$g\mapsto g\otimes g$ descends to $R/T$: then the images of group
elements are group-like, hence linearly independent, and $R/T$ is a
permutation module $K[G/U]$. So we must show that the coproduct kills
the torsion preimage. The coproduct is invisible to $\D$-tensoring, but
in $\M$ one can read off coefficients, and a twisted coefficient pairing
(an analogue of Fell's absorption principle~\cite{Fel62}) detects every
element of $M\otimes_KV$ through $\M$-valued $R$-linear maps.

**Proposition.** 
Let $(G,\prec)$ be a bi-ordered group, $R=K[G]$, $\M=K((G,\prec))$, and
let $\E\subseteq\M$ be a division subring containing $R$. Let $H\le G$,
$I=I_{K[G]}$, $L=\aug GH$, let $T\le I$ be the preimage of
$\tor_\E(I/L)$, and $M=I/T$. If $\Tor_1^R(\E,M)=0$, then
$\E\otimes_R(T/L)=0$ and $T=\aug GU$ for the subgroup
$U=\{g\in G:g-1\in T\}$, which contains $H$.

**Proof.** 
Tensoring $0\to T/L\xrightarrow{j}I/L\to M\to0$ with $\E$ shows that
$\E\otimes j$ is injective. It is also zero, because
$(\E\otimes j)(1\otimes y)=1\otimes j(y)=0$ for $y\in T/L$ by definition
of $T$. Hence $\E\otimes_R(T/L)=0$. By construction
$M$ embeds $R$-linearly in the $\E$-vector space $\E\otimes_R(I/L)$.

Put $V=R/T$, with projection $r\mapsto\bar r$; the augmentation descends
to $\bar\varepsilon\colon V\to K$ with kernel $M$. Give tensor products
over $K$ the diagonal action $x(u\otimes v)=xu\otimes xv$ and let
\[
  f\colon R\to V\otimes_KV,\qquad g\mapsto\bar g\otimes\bar g ,
\]
which is left $R$-linear. For $h\in H$ we have $\bar h=\bar1$, so
$f(a(h-1))=0$ and $f(L)=0$. The counit identity
$(\bar\varepsilon\otimes\mathrm{id})f(g)=\bar g$ shows
$(\bar\varepsilon\otimes\mathrm{id})\circ f=r\mapsto\bar r$, so
$f(T)\subseteq\ker(\bar\varepsilon\otimes\mathrm{id})=M\otimes_KV$. Thus
$f$ induces an $R$-linear map $\bar f\colon T/L\to M\otimes_KV$.

We claim $\bar f=0$. For $\alpha\in\operatorname{Hom}_R(M,\M)$ and
$\lambda\in\operatorname{Hom}_K(V,K)$ define
\[
  \Psi_{\alpha,\lambda}\colon M\otimes_KV\to\M,\qquad
  m\otimes v\mapsto\sum_{g\in G}\alpha(m)_g\,\lambda(g^{-1}v)\,g .
\]
The support of the right side lies in $\supp\alpha(m)$, so this is a
well-defined $K$-linear map, and the substitution $u=x^{-1}g$ together
with $\alpha(xm)_g=\alpha(m)_{x^{-1}g}$ gives
$\Psi_{\alpha,\lambda}(xm\otimes xv)=x\Psi_{\alpha,\lambda}(m\otimes v)$,
so $\Psi_{\alpha,\lambda}$ is $R$-linear. Since $\M$ is a left
$\E$-module, the $R$-linear map
$\Psi_{\alpha,\lambda}\circ\bar f\colon T/L\to\M$ factors through
$\E\otimes_R(T/L)=0$, so it vanishes. On the other hand these maps
separate the points of $M\otimes_KV$: write $z=\sum_im_i\otimes e_i$ with
$e_1,\dots,e_k\in V$ linearly independent and suppose $m_j\ne0$. As $M$
sits inside an $\E$-vector space and $\E\subseteq\M$, some $\E$-linear
coordinate functional restricts to $\alpha$ with $\alpha(m_j)_g\ne0$
for some $g$; the vectors $g^{-1}e_i$ are still independent, so we may
pick $\lambda$ with $\lambda(g^{-1}e_i)=\delta_{ij}$, and then
$\Psi_{\alpha,\lambda}(z)$ has $g$-coefficient $\alpha(m_j)_g\ne0$.
Therefore $\bar f=0$, that is, $f(T)=0$.

Consequently the coproduct descends to $\Delta_V\colon V\to V\otimes_KV$,
$\bar g\mapsto\bar g\otimes\bar g$, making $V$ a coalgebra with counit
$\bar\varepsilon$ (in Hopf-algebra language, $T$ is a left ideal and a
coideal of $K[G]$, the side of Takeuchi's correspondence~\cite{Tak79}
attached to subgroups). Distinct group-like elements of a coalgebra are
linearly independent \cite[Proposition~3.2.1(b)]{Swe69}. Since $T$ is a
left ideal, $\bar g_1=\bar g_2$ if and only if $g_1^{-1}g_2-1\in T$, that
is, $g_1U=g_2U$, where $U$ is the stabilizer of $\bar1$, a subgroup
containing $H$ because $L\subseteq T$. Hence the surjection
$K[G/U]\cong R/\aug GU\to R/T$, $gU\mapsto\bar g$, sends a basis to
linearly independent vectors, so it is an isomorphism and
$T=\aug GU$.

## Vanishing of \texorpdfstring{$\Tor_1$
{Tor\_1} over the Malcev--Neumann ring}

For $\D_{K[F]}$ the analogous statement is Property~(P3) of
\cite[Section~2.5]{JZ}. For the larger ring $\M$ no such property is
available off the shelf, and we prove it directly. The only input is
that well-ordered supports turn the anti-diagonal sums that appear into
finite sums.

**Lemma.** 
Let $F$ be a free group with basis $X$, $\prec$ a bi-order on $F$,
$R=K[F]$ and $\M=K((F,\prec))$. If a left $R$-module $M$ embeds
$R$-linearly in a left $\M$-vector space $W$, then $\Tor_1^R(\M,M)=0$.

**Proof.** 
Since $I_{K[F]}$ is free on $\{x-1:x\in X\}$ \cite[Example~I.4.3]{Bro82},
tensoring $0\to\bigoplus_XR\to R\xrightarrow{\varepsilon}K\to0$ over $K$
with $M$ (diagonal action) and untwisting by $g\otimes m\mapsto g\otimes gm$
\cite[Corollary~III.5.7]{Bro82} gives a free resolution
\[
  0\to\bigoplus_{x\in X}R\otimes_KM\xrightarrow{\ \delta\ }R\otimes_KM
  \xrightarrow{\ \mu\ }M\to0,\qquad
  \delta\bigl((r\otimes m)_x\bigr)=rx\otimes m-r\otimes xm,\quad
  \mu(r\otimes m)=rm,
\]
where $R$ acts on the left factor only (we have also precomposed the
$x$-summand with $m\mapsto xm$). So $\Tor_1^R(\M,M)$ is the kernel of
\[
  \bigoplus_{x\in X}\M\otimes_KM\to\M\otimes_KM,\qquad
  (a\otimes m)_x\mapsto ax\otimes m-a\otimes xm .
\]
Let $u=(u_x)$ be in this kernel, supported on a finite $X_0\subseteq X$,
and write $u_x=\sum_ia_{x,i}\otimes e_{x,i}$ with the $e_{x,i}\in M$
linearly independent over $K$ for each fixed~$x$. Fix an $\M$-linear
functional $\omega\colon W\to\M$; since $\omega(xm)=x\,\omega(m)$, applying
$\mathrm{id}\otimes\omega$ gives
$\sum_{x,i}\bigl(a_{x,i}x\otimes\omega(e_{x,i})-a_{x,i}\otimes x\,\omega(e_{x,i})\bigr)=0$
in $\M\otimes_K\M$, and so its coefficient function on $F\times F$
vanishes. For $h\in F$ and $x\in X_0$ set
\[
  f^{(h)}_x(g)=\sum_ia_{x,i,g}\;\omega(e_{x,i})_{x^{-1}g^{-1}h}\qquad(g\in F),
\]
where $a_{x,i,g}$ is the $g$-coefficient of $a_{x,i}$. If
$f^{(h)}_x(g)\ne0$ then $g$ lies in the well-ordered set
$A_x=\bigcup_i\supp a_{x,i}$ and $x^{-1}g^{-1}h$ lies in the
well-ordered set $B_x=\bigcup_i\supp\omega(e_{x,i})$. The map
$g\mapsto x^{-1}g^{-1}h$ reverses $\prec$, and an infinite subset of $A_x$
contains a strictly increasing sequence, whose image would be a strictly
decreasing sequence in $B_x$. Hence $f^{(h)}_x$ has finite support and
defines an element of $R$. Reading the coefficient at $(g,g^{-1}h)$ of the
vanishing tensor gives
$\sum_{x\in X_0}\bigl(f^{(h)}_x(gx^{-1})-f^{(h)}_x(g)\bigr)=0$ for all
$g$, which says $\sum_xf^{(h)}_x(x-1)=0$ in $R$. Since the $x-1$ form a
basis of $I_{K[F]}$, every $f^{(h)}_x=0$. Taking $h=gxz$ yields
$\omega\bigl(\sum_ia_{x,i,g}e_{x,i}\bigr)_z=0$ for all $z\in F$ and all
$\omega$; coordinate functionals separate the points of $W$, so
$\sum_ia_{x,i,g}e_{x,i}=0$, and independence of the $e_{x,i}$ gives
$a_{x,i,g}=0$ for all $i,g$. Thus $u=0$.

## Proofs of Theorem~(thm:main
 and Corollary~\ref{cor:crit)}

Fix a basis $X$ of $F$, a bi-order $\prec$, $\M=K((F,\prec))$, a subgroup
$H\le F$, $I=I_{K[F]}$ and $L=\aug FH$.

*Rigidity over $\M$.* Let $T$ be the preimage of $\tor_\M(I/L)$
and $M=I/T$. Then $M$ embeds in $\M\otimes_R(I/L)$, so
$\Tor_1^R(\M,M)=0$ by Lemma~(lem:tor), and
Proposition~(prop:criterion) with $\E=\M$ gives a subgroup
$U\ge H$ with
\begin{equation}
  \tor_\M(I/L)=\aug FU/L,\qquad \M\otimes_R(\aug FU/L)=0 .
\end{equation}

*Transfer to $\D$ for finitely generated $H$.* The ring $\M$ is far
from universal, so we compare dimensions over $\D$ and $\M$ through
(P1) on three finitely presented modules. Choose a finite
$X_0\subseteq X$, $n=|X_0|$, with $H\le F_0=\langle X_0\rangle$, and put
$F_1=\langle X\setminus X_0\rangle$. Then
$I=\aug F{F_0}\oplus\aug F{F_1}$ with $\aug F{F_0}\cong R^n$ and
$\aug F{F_1}$ free, and $L\subseteq\aug F{F_0}$. Note first that $\varphi$
is injective: for $0\ne r\in R$, the finitely presented module $R/Rr$
satisfies $\M\otimes_R(R/Rr)\cong\M/\M r=0$, so (P1) forces
$\D/\D\varphi(r)\cong\D\otimes_R(R/Rr)=0$ and hence $\varphi(r)\ne0$.
Free $R$-modules are torsion-free over injective division $R$-rings, in
particular over $\M$ and $\D$, so both $\tor_\M(I/L)$ and $\tor_\D(I/L)$
lie in $\aug F{F_0}/L$. By~(eq:Mrigid) and \cite[Lemma~2.1]{JZ}, $U\le F_0$,
and $M=M_0\oplus\aug F{F_1}$ with $M_0=\aug F{F_0}/\aug FU$
$\M$-torsion-free and $\Tor_1^R(\M,M_0)=0$. Let $r=\rk U$, so that
$\aug FU\cong R^{(r)}$. Tensoring $0\to\aug FU\to R^n\to M_0\to0$ with
$\M$ gives an injection $\M^{(r)}\hookrightarrow\M^n$, so $r\le n$ and
$\dim_\M(\M\otimes_RM_0)=n-r$. Now:

- $N=\aug FU/L$ is finitely presented, as $\aug FU\cong R^r$ and $H$
  is finitely generated; (P1) and~(eq:Mrigid) give
  $\dim_\D(\D\otimes_RN)\le0$, so $N\subseteq\tor_\D(I/L)$.

- $M_0$ has the presentation $0\to R^r\to R^n\to M_0\to0$, so
  $\dim_\D(\D\otimes_RM_0)\ge n-r$, and (P1) gives equality.

- For $0\ne m\in M_0$, the module $M_0/Rm$ is finitely presented and
  $1\otimes m\ne0$ in $\M\otimes_RM_0$, so (P1) gives
  $\dim_\D(\D\otimes_RM_0/Rm)\le n-r-1$. As this is
  $\dim_\D(\D\otimes_RM_0)-1$ when $1\otimes m\ne0$ in $\D\otimes_RM_0$
  and $n-r$ otherwise, $M_0$ is $\D$-torsion-free.

Hence $(I/L)/N\cong M_0\oplus\aug F{F_1}$ is $\D$-torsion-free, and with
(1) this gives $\tor_\D(I/L)=\aug FU/L=\tor_\M(I/L)$.

*Arbitrary $H$.* Write $H$ as the directed union of its finitely
generated subgroups $H_\alpha$, so $I/L=\varinjlim I/\aug F{H_\alpha}$.
Tensor products commute with filtered colimits, and filtered colimits of
modules are exact, so $\tor_\D$ and $\tor_\M$ commute with this colimit.
The finitely generated case gives
$\tor_\D(I/\aug F{H_\alpha})=\tor_\M(I/\aug F{H_\alpha})$ for each
$\alpha$, hence $\tor_\D(I/L)=\tor_\M(I/L)=\aug FU/L$
by~(eq:Mrigid). Uniqueness was noted in the introduction; this
proves Theorem~(thm:main) with $\widetilde H_K=U$.
\qed

**Proof (Proof of Corollary~(cor:crit)).** 
Keep $H$ finitely generated, $F_0$, $n$, $U=\widetilde H_K\le F_0$ and
$r=\rk U$ as above.

First, $\bpi(H\le F)$ is computed inside $F_0$. If $W\ge H$ has finite
rank and $W\not\le F_0$, Kurosh's subgroup theorem~\cite{Kur34} for
$F=F_0*F_1$ makes $W\cap F_0$ a proper free factor of $W$ containing
$H$, so $\rk(W\cap F_0)<\rk W$. Thus every element of $\Crit(H\le F)$
lies in $F_0$.

Next let $H\le W\le F_0$ with $s=\rk W<\infty$ and
$M_W=\aug F{F_0}/\aug FW$. Tensoring
$0\to R^s\to R^n\to M_W\to0$ with $\M$ and using the surjection
$\aug F{F_0}/L\to M_W$, together with
$\M\otimes_R(\aug F{F_0}/L)\cong\M\otimes_RM_0$ from~(eq:Mrigid),
gives
\[
  n-s\;\le\;n-s+\dim_\M\Tor_1^R(\M,M_W)=\dim_\M(\M\otimes_RM_W)
  \;\le\;\dim_\M\bigl(\M\otimes_R\aug F{F_0}/L\bigr)=n-r .
\]
So $r\le s$; as $U$ itself is such a $W$, we get $r=\bpi(H\le F)$ and
$U\in\Crit(H\le F)$. If $W\in\Crit(H\le F)$, then $s=r$ and both
inequalities are equalities, so $\Tor_1^R(\M,M_W)=0$ and the surjection
$\M\otimes_R(\aug F{F_0}/L)\to\M\otimes_RM_W$ between spaces of equal
finite dimension is an isomorphism. Tensoring
$0\to\aug FW/L\to\aug F{F_0}/L\to M_W\to0$ with $\M$ then shows
$\M\otimes_R(\aug FW/L)=0$, so $\aug FW/L\subseteq\tor_\M(I/L)=\aug FU/L$
and $W\le U$ by \cite[Lemma~2.1]{JZ}. Hence $U$ is the largest element of
$\Crit(H\le F)$, a description free of $K$. For $K=\mathbb Q$ the ring
$\D_{\mathbb Q[F]}$ is the division ring $\D(F)$ used to define the
$L^2$-closure (by Hughes' uniqueness theorem~\cite{Hu70}, see
\cite[Section~2.5]{JZ}), so $U=\widetilde H$. Torsion-freeness of
$I/\aug F{\widetilde H}=(I/L)/N$ was shown in the transfer step.

For part~(2), $L\cong R^{\rk H}$ by \cite[Lemma~2.2]{JZ}, and
$\dim_\D\bigl(\D\otimes_R\aug F{F_0}/L\bigr)=\dim_\D(\D\otimes_RM_0)=n-\bpi(H\le F)$
by items~(1) and~(2) of the transfer step. The exact sequence
\[
  0\to\Tor_1^R\bigl(\D,\aug F{F_0}/L\bigr)\to\D^{\rk H}\to\D^n\to
  \D\otimes_R\bigl(\aug F{F_0}/L\bigr)\to0
\]
and $I/L=(\aug F{F_0}/L)\oplus\aug F{F_1}$ with the second summand free
give $\beta_1^{K[F]}(I/L)=\rk H-\bpi(H\le F)$ and
$\beta_0^{K[F]}(I/L)=n-\bpi(H\le F)+\rk F_1$. Taking $F_0=F$ when
$\rk F<\infty$ gives $\rk F-\bpi(H\le F)$; otherwise the value is
$\rk F$. Neither depends on $K$, so the case $K=\mathbb Q$ gives the
equality of $\beta_0$'s.

\smallskip\noindent*Scope of the computer-checked proof.*
The archived Lean development checks Theorem~(thm:main) for every
field $K$, every free group of arbitrary rank, every finitely generated
$H$, and every universal division $K[F]$-ring of fractions (an injective
$\varphi$ whose image generates $\D$ and which satisfies (P1)), together
with its specialization to $\mathbb F_p$ with $p$ odd, using only the
standard axioms. The formal proof embeds $\D$ into $\M$ as the division
closure of $K[F]$ and applies Proposition~(prop:criterion) with
$\E=\D$, instead of the (P1) transfer above. The extension to arbitrary
$H$, the weakening of the hypothesis on $\D$ to (P1) alone, and
Corollary~(cor:crit) are proved here on paper only.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Claude Opus 5.5, and GPT-6 Luna did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25042515>.

## References

- **[Bro82]** K.~S. Brown,
*Cohomology of Groups*,
Graduate Texts in Mathematics~87, Springer, 1982.

- **[DS78]** W.~Dicks and E.~D. Sontag,
Sylvester domains,
*J. Pure Appl. Algebra* **13** (1978), no.~3, 243--275.

- **[Fel62]** J.~M.~G. Fell,
Weak containment and induced representations of groups,
*Canad. J. Math.* **14** (1962), 237--268.

- **[Hu70]** I.~Hughes,
Division rings of fractions for group rings,
*Comm. Pure Appl. Math.* **23** (1970), 181--188.

- **[JZ]** A.~Jaikin-Zapirain,
Free groups are $L^2$-subgroup rigid,
*J. Eur. Math. Soc.*, to appear; arXiv:2403.09515.

- **[Kur34]** A.~G. Kurosch,
Die Untergruppen der freien Produkte von beliebigen Gruppen,
*Math. Ann.* **109** (1934), 647--660.

- **[Mal48]** A.~I. Mal'cev,
On the embedding of group algebras in division algebras,
*Dokl. Akad. Nauk SSSR (N.S.)* **60** (1948), 1499--1501.

- **[Ma80]** P.~Malcolmson,
Determining homomorphisms to skew fields,
*J. Algebra* **64** (1980), no.~2, 399--413.

- **[Neu49a]** B.~H. Neumann,
On ordered division rings,
*Trans. Amer. Math. Soc.* **66** (1949), 202--252.

- **[Shi47]** H.~Shimbireva,
On the theory of partially ordered groups,
*Mat. Sb. (N.S.)* **20(62)** (1947), 145--178.

- **[Swe69]** M.~E. Sweedler,
*Hopf Algebras*,
W.~A. Benjamin, New York, 1969.

- **[Tak79]** M.~Takeuchi,
Relative Hopf modules---equivalences and freeness criteria,
*J. Algebra* **60** (1979), no.~2, 452--471.

- **[Vin49]** A.~A. Vinogradov,
On the free product of ordered groups,
*Mat. Sb. (N.S.)* **25(67)** (1949), 163--168.

# No very large grid of triangles is free of crossings, shared edges and circles, and what grids can still do (Addendum 53)

> **Since 2026-12-27:** the statement called open below is proved for all families of faces of convex shapes, not only grids, and with it the constant 1/8: [../n4-one-eighth/](../n4-one-eighth/README.md) (checked in Lean; no human has checked it). For families that are only free of crossings, shared edges and circles it stays open.

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 18).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Checked in Lean, with no assumption left: Theorem 2 ("for some M no complete M × M grid is circle-free"). Not checked in Lean: everything else here, in particular the consequence o(m²) (Corollary 3), every statement about convex shapes, group tables (Theorem 10), and Sections 8 to 12.

Fifty-third addendum. It concerns one statement on which the constant 1/8 in Bihan's question for n = 4 is known to depend: that a convex 4-dimensional shape with n corners has only o(n²) triangular faces of which no two share an edge. This addendum proves it for one family of triangle patterns, the grids, and for the multiplication tables of finite groups. **The statement for all families stays open, and nothing here proves 1/8.**

## Plain-language summary

**The question.** Take n points and draw triangles on them so that no two triangles share an edge. There can be about n²/6 of them. How many of these triangles can be faces of one convex shape in 4-dimensional space? The best known examples have order n^(3/2). If the true number is always below every fixed share of n², then the constant in Bihan's question is 1/8.

**The pattern.** Pak found a simple pattern with order n² triangles, the *grid*: points a_i, b_j, c_k, and for every row j and column k the triangle a_(j−k) b_j c_k. He placed the points in ordinary space so that no two triangles cross. So "no crossing" alone does not keep the number small.

**What was shown.**
1. **In a very large grid two triangles always cross or share an edge, or three overlap in a circle,** as in the game rock, paper, scissors: from some viewpoint the first lies in front of the second, the second in front of the third, and the third in front of the first. Faces of one convex shape never do this (Edelsbrunner 1990). The proof uses a theorem on patterns that no large system can avoid (Hales and Jewett 1963) and a finite check by computer. The theorem itself is also checked in Lean.
2. **So grids cannot give order n² faces.** Of the m² triangles of an m × m grid only a vanishing share can be faces of one convex shape. The same holds for the multiplication table of every finite group.
3. **For grids it is all or nothing:** for each property of this kind, either complete grids of every size have it, or only a vanishing share of a large grid can have it.
4. **Small patterns that every dense family must contain do not help:** the ones treated here all sit in convex shapes, also in many copies.
5. **What grids can do:** 3 × m and 4 × m grids are faces of convex shapes for every m, and so are a 6 × 6 and a 6 × 7 grid. A complete 6 × 8 and a complete 5 × 9 grid without a circle of three exist too, made of vectors in 4-space (cones), not of points in ordinary space. If all members are to be faces of one convex shape, repeating one fixed linear map gives at most four rows (for strips that are infinite in both directions), and no placing of the infinite grid is symmetric under two shifts that act linearly.

**What it does not say.** The size at which grids become impossible is not computed. It is far too large to write down; nothing follows for a 7 × 7 grid. Families of triangles that are not grids and do not come from a group are not covered. No rate is proved.

## 1. Setting and statement

We work with vectors of $\mathbb R^4$; a point $x\in\mathbb R^3$ is represented by $(x,1)$. A *triangle* is a set $T$ of three linearly independent vectors, its corners; $C_T$ is the closed convex cone they span. Corners matter only up to positive factors: two corners on one ray count as the same corner, and one vector is chosen on each ray. Families are indexed; two members with the same corners share an edge.

**Definition 1**. Two triangles *share an edge* if they have two common corners. They *cross* if $C_T\cap C_U$ contains a vector outside the cone over the common corners. Three triangles $T_1,T_2,T_3$ *overlap in a circle* if there are $x_i,z_i\in C_{T_i}$ with $$x_1-z_2=x_2-z_3=x_3-z_1 ,$$ where at least one of these differences $x_i-z_j$ uses, with positive weight, a corner that $T_i$ and $T_j$ do not share. A family of triangles is *circle-free* if no two share an edge, no two cross and no three overlap in a circle.

Let $v$ be the common value of the differences. If no two of the triangles cross, then $v\ne0$. If $v$ is a positive multiple of some $(x,1)$, then seen from the point $x$ there is a line meeting $T_1$ before $T_2$, one meeting $T_2$ before $T_3$, and one meeting $T_3$ before $T_1$. If $v$ is a negative multiple, the same holds with the opposite cyclic order; if the last coordinate of $v$ is $0$, the viewpoint is a direction.

**Theorem 2 (grid theorem)** [LEAN, no assumption left; THREE READERS, two of them for the whole chain; computer-assisted: Lemmas 8 and 9]. *There is an $M$ such that for all vectors $a_i$ $(|i|<M)$, $b_j$, $c_k$ $(1\le j,k\le M)$ in $\mathbb R^4$ the $M^2$ sets $\{a_{j-k},b_j,c_k\}$ are not a circle-free family of triangles.*

**Corollary 3** [on paper only; THREE READERS; computer-assisted through Theorem 2; it is a case of the zero-one law of Section 8]. *Let $g(m)$ be the largest number of triangles $a_{j-k}b_jc_k$, $1\le j,k\le m$, that can form a circle-free family. Then $g(m)=o(m^2)$. In particular, if some of these triangles are $2$-faces of one convex $4$-polytope and no two of them share an edge, their number is $o(m^2)$.*

The proof gives no useful $M$ and no rate. It says nothing about small sizes: complete circle-free grids of size $6\times8$ and $5\times 9$ exist (whole-number coordinates for vectors in $\mathbb R^4$, Section 11.3); for $7\times7$ we know neither an example nor a proof that there is none. Beyond grids we can treat multiplication tables of finite groups (Theorem 10); about other families of triangles nothing is said. Section 16 compares all this with published work.

(A point set in 3-space is the case in which all vectors have last coordinate 1. For a convex shape in R⁴ one looks from an inner point; every corner then gives a direction, that is, a ray. We use $a_i$, $b_j$, $c_k$ throughout; $j$ is called the row and $k$ the column of the triangle $a_{j-k}b_jc_k$. We write $g(m)=o(m^2)$ if $g(m)/m^2$ tends to $0$.)

## 2. Common heights

A family has *common heights* if there are numbers $h_p$ for its corners and linear functions $y_T$ on $\mathbb R^4$ with $y_T(p)=h_p$ for $p\in T$ and $y_T(p)<h_p$ for all other corners $p$ of the family.

**Lemma 4**. *Let $T_1,T_2,T_3$ be three triangles of a circle-free family. Then they have common heights.*

*Proof.* It is enough to find linear $y_1,y_2,y_3$ such that for $i\ne j$ and $p\in T_i$: $(y_i-y_j)(p)=0$ if $p\in T_j$, and $>0$ otherwise; then $h_p:=y_i(p)$ for $p\in T_i$ is well defined. If there are none, Motzkin’s transposition theorem gives weights $\ge0$ for the strict conditions, not all $0$, and real weights for the equations, with vanishing total. A shared corner of $T_i,T_j$ occurs in the equations $(i,j)$ and $(j,i)$; by moving its total weight to one of them we may take all weights $\ge0$. Collecting terms we get $u_{ij}\in C_{T_i}$ with $\sum_{j\neq i}(u_{ij}-u_{ji})=0$ for each $i$. Put $w_{ij}=u_{ij}-u_{ji}=-w_{ji}$. The three equations say $w_{12}=w_{31}$ and $w_{23}=w_{12}$, so $u_{12}-u_{21}=u_{23}-u_{32}=u_{31}-u_{13}$, and some corner that is not shared has positive weight in one of them. This is a circle. ◻

**Lemma 5**. *Triangular faces of one convex $4$-polytope, no two with a common edge, form a circle-free family (as cones in a suitable $\mathbb R^4$).*

*Proof.* Let $o$ be an inner point. Represent $x\in\mathbb R^4$ by $\hat x=(x,1)\in\mathbb R^5$ and let $e=(o,1)$. Choose a hyperplane $\mathbb R^4\subset\mathbb R^5$ through $0$ not containing $e$ and write $\hat x=\bar x+h_x e$. A face $T$ has a linear $F_T$ that vanishes on $T$ and is positive at all other vertices and at $e$; scaled to $F_T(e)=1$ it is $h-y_T$ with $y_T$ linear on $\mathbb R^4$. So the faces have common heights $h_x$. The $\bar x$, $x\in T$, are independent since $F_T(e)\ne0$. Different vertices $x\in T$, $x'\in U$ give different rays: let $\bar x'=\lambda\bar x$ with $\lambda>0$. Two corners of one face are independent, so $x'\notin T$ and $x\notin U$, and $\lambda h_x=y_T(\bar x')<h_{x'}=y_U(\lambda\bar x)<\lambda h_x$, a contradiction. So no two of the cones share an edge. If $v\in C_T\cap C_U$ lies outside the cone over the common corners, then writing $v$ in the corners of $T$ gives $y_T(v)>y_U(v)$, and writing it in the corners of $U$ gives $y_U(v)>y_T(v)$, a contradiction. In a circle with common value $v$ we would get $y_1(v)\ge y_2(v)\ge y_3(v)\ge y_1(v)$ with one strict sign. ◻

## 3. The Ramsey step

Let $S=\{0,1\}^2$. A *$k$-parameter word* of length $N$ is a word of length $N$ in the letters of $S$ and symbols $L_1,\dots,L_k$, each of which occurs. If $W$ has two parameters and $t_1,t_2\in S\cup\{L\}$, then $W(t_1,t_2)$ arises by substituting $t_i$ for $L_i$.

**Lemma 6**. *For every $r$ there is an $N$ such that for every colouring of the $1$-parameter words of length $N$ over $S$ with $r$ colours there is a $2$-parameter word $W$ for which the eight words $W(L,s)$, $W(s,L)$, $s\in S$, have the same colour.*

*Proof.* Take $R=r+1$ blocks of lengths $N_1,\dots,N_R$. We choose $1$-parameter words $w_i$ of length $N_i$ in the order $i=R,\dots,1$. Given $w_{i+1},\dots,w_R$, colour $u\in S^{N_i}$ by the function $$(p,t_{i+1},\dots,t_R)\longmapsto \text{colour of } p\,u\,w_{i+1}(t_{i+1})\cdots w_R(t_R),$$ where $p$ runs over the words of length $N_1+\dots+N_{i-1}$ over $S\cup\{L\}$, $t_l\in S\cup\{L\}$, and $L$ occurs in $p$ or among the $t_l$. The number of these functions depends on $r$ and $N_1,\dots,N_{i-1}$ only, so $N_i$ can be fixed beforehand (in the order $1,\dots,R$) so large that the Hales–Jewett theorem [HJ] gives $w_i$ with the same function for the four words $w_i(s)$. In the end the colour of $w_1(s_1)\cdots w_i(L)\cdots w_R(s_R)$ does not depend on the $s_l$. Call it $\gamma_i$. Two of $\gamma_1,\dots,\gamma_R$ agree, say $\gamma_i=\gamma_{i'}$ with $i<i'$. Put $L_1$ into block $i$, $L_2$ into block $i'$ and $(0,0)$ into the others. ◻

#### From words to grids.

Let $D_q=3^{q-1}$, $m=1+D_1+\dots+D_N=(3^N+1)/2$ and $M=2m-1=3^N$. A word $w$ with letters $(x_q,y_q)$ stands for row $j=1+\sum x_qD_q$ and column $k=1+\sum y_qD_q$, both in $\{1,\dots,m\}$. A $1$-parameter word with $L$ on the set $Q$ of places gives a *window* with step $d=\sum_{q\in Q}D_q>0$: rows $j,j+d$, columns $k,k+d$ (put $(0,0)$ for $L$ to get $j,k$) and the seven points, in this order, $$\tag{1} a_{i-d},\ a_i,\ a_{i+d},\ b_j,\ b_{j+d},\ c_k,\ c_{k+d},\qquad i=j-k.$$ A $2$-parameter word gives two steps $d_1,d_2$, four rows $j+x_1d_1+x_2d_2$, four columns $k+y_1d_1+y_2d_2$ $(x_l,y_l\in\{0,1\})$ and the indices $j-k+e_1d_1+e_2d_2$, $e_l\in\{-1,0,1\}$. These are $4$, $4$ and $9$ different numbers, because a whole number has at most one representation $\sum e_q3^{q-1}$ with $e_q\in\{-1,0,1\}$. So we obtain $17$ points $b_x$, $c_y$ $(x,y\in\{0,1\}^2)$, $a_e$ $(e\in\{-1,0,1\}^2)$ and the $16$ triangles $a_{x-y}b_xc_y$. The words $W(L,s)$, $W(s,L)$ with $s=(x,y)$ and $z=x-y$ give the eight windows $$\begin{aligned}
 a_{(-1,z)},a_{(0,z)},a_{(1,z)},b_{(0,x)},b_{(1,x)},c_{(0,y)},c_{(1,y)}\quad\text{and}\quad
 a_{(z,-1)},a_{(z,0)},a_{(z,1)},b_{(x,0)},b_{(x,1)},c_{(y,0)},c_{(y,1)} .
\end{aligned}\tag{2}$$

## 4. General position

Suppose that Theorem 2 fails for $M=3^N$, with $N$ from Lemma 6 for $r=2^{35}$. Fix a circle-free complete $M\times M$ grid and use only its rows and columns $1,\dots,m$.

**Lemma 7**. *The $4m-1$ points used span different rays, and after a small movement any four of them are independent while every three triangles still have common heights and no two cross.*

*Proof.* If $a_i$ and $a_{i'}$ span the same ray, $i<i'$, then $i'-i\le M-1$ and there is a $j$ with $j,\,j-i,\,j-i'\in\{1,\dots,M\}$ (take $j=\max(i'+1,1)$); the triangles in row $j$ with indices $i$ and $i'$ share $b_j$ and this ray, a common edge. If $b_j,b_{j'}$ span the same ray, take $k,k'$ with $k'-k=j'-j$: the triangles $(j,k),(j',k')$ share it and $a_{j-k}$. The same for $c$. If $a_i$ and $b_{j'}$ do, take $k$ with $i+k\in\{1,\dots,M\}$ and $i+k\neq j'$ if possible: the triangles $(i+k,k)$ and $(j',k)$ share it and $c_k$; if only $i+k=j'$ is possible, then $a_i,b_{j'}$ are corners of one triangle. The same for $a$ and $c$; $b_j$ and $c_k$ are corners of one triangle.

By Lemma 4 every three triangles have common heights. Keep the numbers $h_p$, and for each triangle $T$ of the three a vector $z_T$ outside the span of $T$; after a small movement let $y_T$ be the linear function with $y_T(p)=h_p$, $p\in T$, and the old value at $z_T$. The finitely many strict inequalities survive. Common heights exclude crossings. ◻

From now on $[p\,q\,r\,s]\in\{+,-\}$ denotes the sign of $\det(p,q,r,s)$, never $0$. Colour each window by its $\binom74=35$ signs, points in the order (1). By Lemma 6 we get $17$ points as above for which *the eight windows (2) have the same $35$ signs*.

## 5. Sign conditions

The $\binom{17}4=2380$ signs satisfy the following.

1.  **(E)** *Equal windows.* The eight windows (2) have equal signs at equal places. This leaves $2135$ classes of signs, one unknown for each; no sign is identified with its own negative.

2.  **(G)** *Three-term relations.* $\det(pqrs)\det(pqtu)-\det(pqrt)\det(pqsu)+\det(pqru)\det(pqst)=0$: the three signed products do not all have the same sign.

3.  **(F)** *No crossing.* Five vectors $v_1,\dots,v_5$ of $\mathbb R^4$ satisfy $\sum(-1)^i\det(v_1,\dots,\widehat{v_i},\dots,v_5)\,v_i=0$. For two triangles with one common corner $a$, apply this to all five corners: the coefficients at the two other corners of $T$ do not both have one sign while those at the two other corners of $U$ have the opposite sign. For two disjoint triangles, apply it to each five of the six corners in the same way.

4.  **(C)** *Circle rules.* Table 1 concerns three triangles, with corners named by digits, of one of the shapes $$\text{P: } 123,\ 145,\ 267\ \text{(seven corners)},\qquad \text{Q: } 123,\ 145,\ 678\ \text{(eight corners)}.$$ For three triangles with common heights and any four corners independent, neither all the signs in a row of the table hold, nor all of them reversed. This applies to all triples of these shapes among the $16$ triangles, with all namings of the corners.

| rule | signs $+$                                  | signs $-$                                        |
|:-----|:-------------------------------------------|:-------------------------------------------------|
| P1   | $1235\ 1245\ 2457\ 2567$                   | $1234\ 1257\ 1457\ 2357\ 2367\ 2467$             |
| P2   | $1237\ 1267\ 1345\ 1346\ 2467$             | $1234\ 1236\ 1245\ 1456$                         |
| P3   | $1237\ 1345\ 1347\ 2567$                   | $1234\ 1236\ 1357\ 1457\ 2357\ 2367$             |
| P4   | $1234\ 1245\ 1246\ 2456\ 2567$             | $1236\ 1237\ 1247\ 1456\ 2467$                   |
| P5   | $1236\ 1245\ 1246$                         | $1234\ 1256\ 1456\ 2356$                         |
| P6   | $1236\ 1246\ 1345\ 1457\ 1467$             | $1234\ 1267\ 1346\ 1456\ 2467$                   |
| P7   | $1247\ 1256\ 1456$                         | $1245\ 1257\ 1267\ 2567$                         |
| Q1   | $1237\ 1456\ 1568\ 2678\ 5678$             | $1234\ 1238\ 1247\ 1278\ 1458\ 1468\ 1478\ 1678$ |
| Q2   | $1234\ 1235\ 1246\ 1458\ 2456\ 2568\ 2678$ | $1236\ 1256\ 1456\ 2468\ 4678\ 5678$             |
| Q3   | $1234\ 1238\ 1246\ 1258\ 1356\ 1458\ 2568$ | $1236\ 1256\ 1368\ 2368\ 3568$                   |
| Q4   | $1238\ 1358\ 1458\ 1478$                   | $1235\ 1237\ 1378\ 1457\ 1578\ 3478$             |

**Table 1.** The circle rules used. $1235$ stands for the sign of the corners $1,2,3,5$ in this order.

**Lemma 8**. *The circle rules (C) hold.*

*Proof (with a small computation).* Let three triangles have common heights. Lift a corner $p$ to $\hat p=(p,h_p)\in\mathbb R^5$ and let $e=(0,0,0,0,1)$. After a small movement of the $h_p$ all these vectors are in general position. The function $F_T(v,s)=s-y_T(v)$ vanishes at the lifted corners of $T$ and is positive at all other lifted corners and at $e$. Hence (i) $\operatorname{sgn}\det(\hat p,\hat q,\hat r,\hat s,e)=[p\,q\,r\,s]$; (ii) the signs of the $5\times5$ determinants satisfy the three-term relations; (iii) for each of the three triangles $T$ and any three $P,Q,R$ of the remaining vectors, the signs of $\det(T,P,Q)$, $\det(T,Q,R)$, $\det(T,R,P)$ are not all equal, since modulo the span of $T$, a plane remains, in which all other vectors lie in one open half-plane. For each row of the table, (i)–(iii) together with the signs of the row have no solution. This is a problem with $\binom85=56$ (shape P) or $\binom95=126$ (shape Q) unknown signs, decided by computer. Reversing all signs corresponds to a mirror image. ◻

## 6. The finite statement and the end of the proof

**Lemma 9** (computer). *No choice of the signs satisfies (E), (G), (F) and (C).*

With one true/false unknown for each of the $2135$ classes these conditions are $3\,044\,482$ clauses. The solvers CaDiCaL and Glucose both report that they cannot be satisfied; Glucose’s proof ($3\,601$ lines) was accepted by a separate proof checker. This contradicts the choice of the $17$ points and proves Theorem 2. ◻

*Proof of Corollary 3.* Suppose $g(m)\ge\delta m^2$ for infinitely many $m$, and let $M$ be as in Theorem 2. By the theorem of Furstenberg and Katznelson [FK], for large $m$ every set of $\delta m^2$ pairs $(j,k)\in\{1,\dots,m\}^2$ contains all pairs $(j_0+dj,k_0+dk)$, $1\le j,k\le M$, for some $j_0,k_0$ and $d\ge1$. Their triangles are $a_{j_0-k_0+d(j-k)}\,b_{j_0+dj}\,c_{k_0+dk}$: after renaming, a complete $M\times M$ grid, which would be circle-free. The second statement follows from Lemma 5. ◻

## 7. Multiplication tables of finite groups

**Theorem 10 (group tables)** [TWO READERS; computer-assisted: Theorem 2 and Lemma 11; not in Lean]. *For every $\varepsilon>0$ there is an $n_0$ such that for every finite group $G$ of order at least $n_0$ and all vectors $a_g,b_g,c_g$ $(g\in G)$ in $\mathbb R^4$, no set of at least $\varepsilon|G|^2$ of the sets $\{a_{xy},b_x,c_y\}$, $x,y\in G$, is a circle-free family of triangles.*

*Proof.* A theorem of Long [Long, Theorem 2.5] says: given $k,m,\varepsilon$, if $|G|$ is large, then every set of $\varepsilon|G|^2$ entries of the multiplication table of $G$ contains, after one-to-one renaming of rows, columns and labels, either the addition table of $\{0,\dots,k-1\}$ in $\mathbb Z_K$ for some $K\ge k$, or the whole addition table of $\mathbb Z_p^m$ for some prime $p<k$. Take $k=2M+2$ with $M$ from Theorem 2, and $m=N$ from Lemma 6 for $r=2^{35}$; this $N$ does not depend on $p$ and serves for $r=2^{15}$ as well.

*First case.* In the rows and columns $0,\dots,M-1$ the sums are at most $2M-2<K$ and do not wrap. With $j=x+1$, $l=M-y$ and the label $s$ written as $a_{s-M+1}$ this is a complete $M\times M$ grid, against Theorem 2.

In the second case the table of $\mathbb Z_p^m$ is complete, and all its rays are different: if two labels, two rows or two columns gave the same ray, two triangles in a common row, respectively with a common label, would share an edge; if $a_s$ and $b_{x'}$ did, then the triangle with label $s$ in a column $y$ with $s-y\ne x'$ and the triangle $(x',y)$ would share this ray and $c_y$; the same with $a_s$, $c_{y'}$; and $b_x$, $c_y$ are corners of one triangle. Hence, as in the second half of the proof of Lemma 7, after a small movement any four of the $3p^m$ vectors are independent, every three triangles still have common heights and no two cross.

*Second case, $p$ odd.* Rename the column $y$ as $-y$, so that the labels are differences. A word of length $m$ with letters $(x_q,y_q)\in S$ gives the row $(x_q)$ and the column $(y_q)$ in $\{0,1\}^m\subset\mathbb Z_p^m$. As $-1,0,1$ are different modulo $p$, a $2$-parameter word gives $17$ points and $16$ triangles exactly as in Section 3, and the proof ends in the same way with Lemma 9.

*Second case, $p=2$.* Now a window is *folded*: rows $x,x+d$, columns $y,y+d$ and only two labels $x+y$, $x+y+d$, so six points with $15$ signs, and four triangles. Lemma 6 gives a $4\times4$ table of $\mathbb Z_2^2$, that is $12$ points $a_w,b_u,c_v$ and the $16$ triangles $a_{u+v}b_uc_v$ $(u,v,w\in\mathbb Z_2^2)$, in which the eight folded windows (points in this order) $$a_{(0,z)},a_{(1,z)},b_{(0,x)},b_{(1,x)},c_{(0,y)},c_{(1,y)}\quad\text{and}\quad a_{(z,0)},a_{(z,1)},b_{(x,0)},b_{(x,1)},c_{(y,0)},c_{(y,1)}$$ with $x,y\in\{0,1\}$, $z=x+y$ mod $2$, have the same signs. This contradicts the next lemma. ◻

**Lemma 11** (computer). *No choice of the $\binom{12}4=495$ signs of these $12$ points satisfies (G), (F) for the $16$ triangles, and the equality of the signs of the eight folded windows.*

The circle rules are not used here. Two triangles that neither cross nor share an edge have common heights (modulo a common corner their cones are pointed and meet only in $0$, so a linear function separates them), and this suffices for the movement. The table of $\mathbb Z_2^n$ contains neither the table of $\{0,1,2\}$ in $\mathbb Z_K$, $K\ge3$, nor that of $\mathbb Z_p^m$ with $p$ odd. So for large $n$ every dense set of triangles of the table of $\mathbb Z_2^n$ contains two that cross or share an edge.

## 8. A zero-one law for grids

A *grid* of size p × m has the points a_i (1 − m ≤ i ≤ p − 1), b_j (1 ≤ j ≤ p), c_k (1 ≤ k ≤ m) and the triangles, called *members*, a_(j−k) b_j c_k. *Complete* means that all pm members are there. We write (j, k) for the member in row j and column k; j − k is the index of its a-point.

Let X be a property of families of different triangles such that (i) a family with X keeps X when members or points are deleted, (ii) X does not depend on the names of the points, and (iii) unused points are allowed. Examples: "no two members share an edge or cross"; "circle-free"; "no two members share an edge, and the family has common heights". Let g_X(m) be the largest number of the m² members of an m × m grid, on any points, that can have X.

**Theorem 12 (zero-one law)** [TWO READERS; given the theorem of Furstenberg and Katznelson; not in Lean]. *Either g_X(m) = m² for all m, or g_X(m) = o(m²). Moreover g_X(m) ≤ ⌈m/M⌉² · g_X(M) for all m and M.*

*Proof.* Suppose g_X(m) ≥ δm² for some δ > 0 and infinitely many m. Let M be given. By the theorem of Furstenberg and Katznelson [FK], for m large every set of δm² pairs (j, k) in {1, …, m}² contains all pairs (j₀ + dj, k₀ + dk), 1 ≤ j, k ≤ M, for some whole numbers j₀, k₀ and d ≥ 1. Take such an m with g_X(m) ≥ δm² and apply this to the index set of a largest family with X. The members found are

a_(j₀ − k₀ + d(j − k)) b_(j₀ + dj) c_(k₀ + dk), 1 ≤ j, k ≤ M.

After renaming the points this is a complete M × M grid, and by (i) to (iii) it has X. So g_X(M) = M². As M was arbitrary, this holds for all M. For the second statement cut {1, …, m}² into ⌈m/M⌉² squares of side at most M. The members in one square form a part of an M × M grid. ∎

**Meaning.** For X = "circle-free" the first case is excluded by Theorem 2, which gives Corollary 3 again. For X = "no two members share an edge or cross" the first case holds, by Pak's construction. A grid with, say, 47 of 49 members proves nothing in either direction: only complete grids count. One impossible size M alone, without the quoted theorem, gives by the second statement that the share g_X(m)/m² has an upper limit of at most 1 − 1/M². **Where this stops:** a dense family need not contain any 3 × 3 grid (Theorem 13 below: a 3 × 3 grid has 9 members on 11 points).

## 9. What every dense family must contain, and why it is not enough

**Words.** A *linear family* on n points is a set of triples (members), no two with two common points. It is *dense* if it has at least εn² members, ε > 0 fixed. A *pattern* is a fixed finite linear family. A family *contains* the pattern P if some one-to-one map of the points of P sends members to members. A *part* of P is a non-empty subset of its members, with their points. P is *forced* if for every ε > 0 every linear family on n points with at least εn² members contains P once n is large. P has *common heights for some choice of its points* if its points can be placed in R⁴ (as rays) so that all its members have common heights in the sense of Section 2; if the rays lie in one open half-space, the members are then faces of one convex 4-dimensional shape.

Known examples of forced patterns: three triangles of which every two share a corner (Ruzsa and Szemerédi 1978), and all patterns with three colours in which every member has a private point (see below).

**Theorem 13 (what a forced pattern must look like)** [ONE READER; given the theorem of Kwan, Sah, Sawhney and Simkin].  
(i) If P is forced, then P is 3-colourable (points in 3 colours, every member has all three), and every part with e >= 2 members has at least e+3 points. (ii) If L is a finite list of patterns and every dense family (n large) contains one of them, then some P in L has both properties.  
*Proof.* Let g be larger than the number of members of every pattern in L. By Kwan, Sah, Sawhney, Simkin (Ann. of Math. 200 (2024)) there are Steiner triple systems on n points for all large n = 1, 3 mod 6 in which any e triples, 2 <= e <= g, have at least e+3 points. Colour the n points at random with 3 colours; for some colouring at least 2/9 of the n(n-1)/6 triples have all three colours. Keep these: a dense family. Every pattern of at most g members in it has both properties. ∎

**Lemma 14 (private corners)** [ONE READER].  
Let P be a pattern in which every member has a point that lies in no other member ("graph-like"). Then P has common heights for some choice of its points, whatever its size.  
*Proof.* Choose for each member one private point z; the other points are the *core*; the pairs {x,y} of core points belonging to members are different. Put the core points on the curve (s,s^2,s^3) at different s, heights s^4. For two core points with parameters u and t, the function s^4 - (s-u)^2(s-t)^2 is a cubic polynomial in s, so an affine function of the point of the curve; it equals the height at the two points and is smaller at all others. Put z very near the midpoint of the two core points, off their line, with height = value of that affine function. It is then a common support for the member; other members' functions are, at z, strictly below: at the midpoint they are below the mean of the two heights, since such a function is <= the height at both ends and not equal at both. ∎  
**Known:** 3-colourable graph-like patterns are forced; for every t the pattern K(t,t,t) with a private corner for every edge is. *Reason:* the shadow graph of a dense 3-coloured family has eps' n^2 edge-disjoint triangles; triangle removal gives >= delta n^3 triangles in it, so >= delta' n^(3t) copies of K(t,t,t); in all but O(n^(3t-1)) of them the 3t^2 third corners are different from each other and from the core (each coincidence determines one core point from the others). By Ramsey's theorem the signs of all four-point subsets may even be taken to depend only on the types and the order of the indices. By Lemma 14 (with t replaced by a larger number, and Ramsey again) such look-alike copies exist with common heights. **So no argument that uses only the presence of these patterns, or look-alike copies that lie together in one larger pattern of the same kind, gives a contradiction.** Copies glued at private corners are not covered here; see Lemma 15.

**Lemma 15 (gluing many look-alike copies)** [ONE READER].  
Let Q be a pattern with common heights and R a set of its points ("roots"), such that every point outside R lies in at most two members. For t >= 1 let Q(R,t) be t copies of Q that share exactly the points of R (no member lies inside R, no two members share two points in the union). Then Q(R,t) has common heights for some choice of points, for every t.  
*Proof.* Common heights are an open condition, so move the points and heights of Q to general position (below). For a member T let n_T be a non-zero linear function on R^4 that vanishes on T.  
*Directions.* For each u outside R choose v_u in R^4 with (1) y_T(v_u) is the same number for all members T that contain u, (2) n_T(v_u) is the same number, and > 0, for all these T. One member: clear. Two members T, T': the vectors v with (y_T-y_T')(v) = 0 = (n_T-n_T')(v) form a space of dimension >= 2 that contains u. If n_T(v) != 0 for one of them we are done, up to v -> -v. Otherwise n_T is a combination of y_T - y_T' and n_T - n_T'; as n_T, n_T' are independent, y_T - y_T' is then a combination of n_T and n_T', so it vanishes on the intersection of their kernels. In general position this is false: take z in the plane spanned by T and that spanned by T' (two 3-dimensional subspaces of R^4 meet in dimension 2), z not a multiple of u; z = alpha u + beta w + gamma q in the corners u, w, q of T with, say, beta != 0; a small change of the height h_w changes y_T(z) but not y_T'(z), as w is not in T'. Only finitely many such conditions have to be met.  
*Points.* Copy i = 0..t-1: u_i = u + eps i v_u, height h(u_i) = h_u + eps i y_T(v_u) + eps^2 i^2 n_T(v_u) (well defined by (1), (2)); roots stay. For each T fix z_T with n_T(z_T) = 1 and let y_(T,i) be the linear function that has the right values at the three corners of copy i of T and y_(T,i)(z_T) = y_T(z_T) + 2 eps i.  
*Check.* Put theta = y_(T,i) - y_T - 2 eps i n_T. At a corner u outside R: theta(u_i) = -eps^2 i^2 n_T(v_u); at a root corner theta = 0; theta(z_T) = 0. These four vectors stay near a basis, so theta = O(eps^2) as a linear function. For j != i and a corner u of T outside R: y_(T,i)(u_j) - h(u_j) = [h_u + eps j y_T(v_u) + 2 eps^2 i j n_T(v_u) + theta(u_i) + eps (j-i) theta(v_u)] - h(u_j) = -eps^2 (i-j)^2 n_T(v_u) + O(eps^3) < 0. At all other points y_T was strictly smaller than the height, and this survives for small eps. ∎

**Use.** Solymosi and Solymosi (J. Combin. Theory B 122 (2017) 897-910) prove that every dense family has a *core* (every point in at least two members) on at most 15 points, by gluing two copies of a half H: members (p1,p2,x), (p2,p3,y), (p1,p3,z), (s,q,x), (q,r,y), glued along z, s, r. All points of H except the roots lie in exactly two members. H has common heights: put p1 < x < p2 < y < p3 < q on the curve (s,s^2,s^3) with heights s^4; for (p1,p2,x) subtract (s-p1)(s-x)(s-p2)^2, for (p2,p3,y) subtract (s-y)(s-p3)(s-p2)^2 (both >= 0 at the six points, 0 only at the three corners); add z, s, r as private corners of the pairs p1p3, xq, qy as in Lemma 14. So by Lemma 15 this core, and the union of any number of copies, has common heights (when no accidental coincidences occur). (H is our reading of the text of that paper; its picture was not seen.)

The grid theorem escapes this because its 4 × 4 pattern has 16 members on 17 points, only one point more than members, so by Theorem 13 it is not forced in general. It is forced inside grids and groups.

## 10. Special positions

Theorem 2 covers all positions, for one huge M. If two of the groups lie in one plane, small sizes are enough (Proposition 16); for one group on a few lines there is a separate proof (Section 10.1).

**Proposition 16 (two groups in one plane)** [ONE READER]. *Take a complete p × m grid of independent triples in which no two members share an edge or cross. ("Plane" means a plane of 3-space, or a 3-dimensional subspace of R⁴.)*
- *(i) No plane contains three of the b-points and three of the c-points. In particular, if all b- and c-points lie in one plane, then p ≤ 2 or m ≤ 2.*
- *(ii) If all a- and b-points lie in one plane, then p ≤ 2 or m ≤ 4.*
- *(iii) If all a- and c-points lie in one plane, then p ≤ 4 or m ≤ 2.*

*Proof.* (i) The nine segments b_j c_k are edges of nine different members. They lie in one plane (for rays: they are arcs on one 2-dimensional sphere). Two of them have no common point except a common end: a common point lies in both triangles, so, as they neither cross nor share an edge, it is their one common corner; this is not the a-corner, since the three corners of a member are independent, so its a-corner is not on the line through b_j and c_k (for rays: not in the 2-dimensional subspace they span). So it is a common end. In the same way no two of the six points coincide: b_j = b_j′ would give the members (j, k), (j′, k) the common edge b_j c_k, the same holds for c, and b_j, c_k are corners of one member. So the complete bipartite graph K₃,₃ is drawn in the plane or on the sphere without crossings, which is impossible. (ii) Let p ≥ 3 and m ≥ 5. The rows 1, 2, 3 have the a-points a_i with 3 − m ≤ i ≤ 0 in common: row j contains a_i when 1 ≤ j − i ≤ m. These are m − 2 ≥ 3 points, and every segment a_i b_j between them and b₁, b₂, b₃ is an edge of a member of its own. No two of these points coincide: a_i = a_i′ would give the members of row 1 with these two points a common edge, b_j = b_j′ the two members with a common a_i, and a_i, b_j are corners of one member. So the same argument (now with the c-corner in the place of the a-corner) gives a K₃,₃ without crossings. (iii) Exchange rows and columns (a_i ↔ a_(−i), b ↔ c). ∎

Circles are not needed here. A complete 4 × 4 grid without crossings or shared edges and with all a and b in one plane exists (EXACT; circles were not tested), so (ii) cannot be sharpened to m ≤ 3.

### 10.1 One group on a line, or on boundedly many lines

This part gives a second and separate proof of Theorem 2 for these positions. Its M is again a Hales-Jewett number and far too large to use; it was not compared with the M of Theorem 2. **All three theorems: ONE READER, computer-assisted (the finite lemma was decided by three separately written programs; no proof file was made).**

Points are rays in R^4. "Line" = 2-dimensional subspace. A complete p x m grid has points a_i, b_j, c_k and all members (j,k) := a_(j-k) b_j c_k.

**Theorem L1.** There is an M1 (M1 = 5·HJ(25,19) is enough, HJ = Hales-Jewett number for words over 25 letters and 19 colours) such that no complete M1 x M1 grid with all a_i on one line is circle-free.  
**Theorem L2.** The same with b or c on one line: M = 2·M1 - 1 is enough.  
**Theorem L3.** For every r there is M(r) such that no complete M(r) x M(r) grid with one of its groups on at most r lines is circle-free. (M = 2·M' - 1, M' = 5·HJ(25, 19r).)

The circle is needed: Pak's free grids have A on one line for every M. It is used only in Lemmas J and K.

#### Step 1. Standard position
Let A lie in the 2-dimensional subspace V. Bars = classes in the plane R^4/V.  
**Standard position:** linear coordinates (X0,X1,x,w) with V = {x = w = 0}, every a_i a positive multiple of (1,t_i,0,0), w > 0 on all b and c, x < 0 on all b, x > 0 on all c.  
**Lemma L4.** A complete free M1 x M1 grid with A on a line contains a homothetic 5 x 5 grid, cells (j0+dr, k0+ds), 1 <= r,s <= 5, which is in standard position (after x -> -x if necessary).  
*Proof.* Such cells carry the members a_(j0-k0+d(r-s)) b_(j0+dr) c_(k0+ds): a complete 5 x 5 grid after renaming. Cut V minus 0 into 3 half-open sectors of 120 degrees, and R^4/V minus 0 as well. Colour the cell (j,k) with 0 if det(b_j bar, c_k bar) = 0; else with (sign of the determinant, sector of a_(j-k), sector of b_j bar): 19 colours. Gallai's theorem gives a homothetic 5 x 5 set of cells of one colour. (From Hales-Jewett: words over the alphabet [5]^2 of length n = HJ(25,19); word -> sum of its letters, in [n,5n]^2. A one-coloured combinatorial line goes to the 25 points u + d v, v in [5]^2, d >= 1 the number of moving places.)  
*Colour 0 is impossible, already for 3 x 3.* (i) If some b_j bar and some c_k bar are not 0, all c bars are multiples of b_j bar, then all b bars are multiples of c_k bar. So all b, c lie in one 3-dimensional subspace; the nine sectors b_j c_k have pairwise only corners in common, a drawing of K_(3,3) on a sphere without crossings: impossible. (ii) Otherwise all b (or all c) lie in V. Then the 9 different pairs a_(r-s) b_r (or a_(r-s) c_s) give 9 arcs on the circle of directions of V, each shorter than half the circle. Two of them have no inner point in common and no corner lies inside one of them, since the members are free (every corner lies in a member). So there are at most as many arcs as corners, 3 + 5 = 8. Contradiction.  
*Another colour.* All a_i lie in one sector of 120 degrees, so X0 > 0 on them for suitable coordinates; t_i = X1/X0, different for different rays. Let the sign be + (else reflect). The b_j bar have angles th_j in an interval shorter than 2pi/3. Write the angle of c_k bar as g_k in (th_1, th_1+pi). For each j, g_k - th_j is in (0,pi) + 2pi Z and in (-2pi/3, 5pi/3), so it is in (0,pi). Hence max th < min g and max g < min th + pi. So some direction s lies strictly between all th and all g, and some linear w is > 0 on all bars; take x = 0 on s, x < 0 on the b side, x > 0 on the c side. ∎

**Lemma L5.** No complete 4 x 5 grid in standard position is circle-free. (Proof below, steps 2 to 4.)  
Theorem L1 follows from Lemmas L4 and L5.  
*Proof of Theorem L2.* The members a_i b_(i+k) c_k, 0 <= i <= M'-1, 1 <= k <= M', belong to the M x M grid if M >= 2M'-1 (row i+k <= 2M'-1). Put j' = i+1, k' = M'+1-k: the member has first corner a_(j'-1), second c_(M'+1-k'), and third b_(j'-k'+M'). So it is a complete M' x M' grid with difference group B. For C use the members a_(-i) b_j c_(j+i), 0 <= i <= M'-1, 1 <= j <= M'. Put j' = i+1, k' = M'+1-j: the first corner is a_(1-j'), the second b_(M'+1-k'), the third c_(j'-k'+M').  
*Proof of Theorem L3.* Let the group be A (else change the roles as in Theorem L2, at the price 2M'-1). Choose for each a_i one of the r lines that contains it. The colour of the cell (j,k) is now: the number of the line V of a_(j-k), together with one of the 19 colours above taken with respect to this V: 19r colours. In a one-coloured homothetic 5 x 5 grid all a's lie on one line V, and Lemmas L4 and L5 go on as before. ∎

#### Step 2. The picture in standard position
For a number tau and a point v with w(v) > 0 put height v(tau) = (X1(v) - tau X0(v))/w(v), place x(v)/w(v). So at every *time* tau we have a plane with the b_j on the left and the c_k on the right of the centre line x = 0; places are fixed, heights are affine in tau. (It is the view along the direction (1,tau) of V.) t_i is the *time of the hub* i. Hub of the member T = (j,k): i = j-k. T has the segment b_j c_k at each time.  
**Generic.** We may move the b_j and c_k a little, so little that every three members keep common heights: three members have common heights iff they are free and form no circle; the rays of a member are independent, so its y can follow the moved corners with the same values h, and all other conditions are strict. So we may assume: places all different, no three of the b, c points on a line at a hub time.  
**Differences.** Let T, T' be two members of a circle-free family, y, y' functions of common heights (for two, or for three members), d = y' - y: d < 0 at the corners of T, > 0 at the corners of T', = 0 at a common corner.  
*d is not 0 on V.* Otherwise d lives on R^4/V. The direction s (x = 0, w > 0) is a positive combination of the bars of b_j, c_k and of those of b_j', c_k'. So d(s) <= 0 <= d(s), hence d = 0 at all these corners, so all are shared, T = T'.  
On V: d(1,s) is affine in s, <= 0 at t = time of T, >= 0 at t' = time of T', with < and > if t != t'. If t < t': d(1,s) = kappa (s - tau) with kappa > 0, t < tau < t'. If t = t': d(1,s) = kappa (s - t), kappa != 0; name the two so that kappa > 0. Write T < T'. Then  
d(X0,X1,x,w) = kappa (X1 - tau X0 - mu w - zeta x), that is d(v) = -kappa w(v) g_v(D), **D = (tau, L)**, L = the line with height mu at the centre and slope zeta, **g_v(D) = height of L over v at time tau**.  
So: *T < T' have a D with tau in [t,t'], at time tau L passes above or through the corners b, c of T and below or through those of T'; it passes through a corner exactly if this corner is shared.* In particular for t = t' T lies below T' at time t, so < is a fixed total order (first by time of the hub, then by height at the centre).  
g_v is affine in D = (tau, mu, zeta). If y1, y2, y3 belong to T1 < T2 < T3, then d13 = d12 + d23, all three kappa > 0, so **D13 = (1-l) D12 + l D23 with 0 < l < 1.**

#### Step 3. Two circle lemmas (three members)
T1 = (j,k), T2 = (j2,k2) different members of one hub, time t. "Inner" = nearer to the centre line. All members come from a circle-free family; we show that the listed situation cannot occur.  
**Lemma K.** T2 below T1 at time t; T3 = (j3,k), any j3, with time t3 < t; c_k inner to c_k2; at time t b_j lies on or below the line b_j2 c_k; at the times t3 and t c_k2 lies on or below the line b_j c_k. Impossible.  
**Lemma J.** T2 below T1 at time t; T3 = (j,k3), k3 != k2, time t3 < t; b_j inner to b_j2; at time t b_j lies on or below the line b_j2 c_k3; at the times t3 and t c_k2 lies on or below the line b_j c_k3. Impossible.  
*Common start.* T3 < T2 < T1. Let Q = D21 := D of (T2,T1), at time t; P = D of (T3,T2), at a time in [t3,t]; R = D of (T3,T1) = (1-l)P + lQ, 0 < l < 1. A statement "v on or below the line uu'" at t3 and t holds at all times between (fixed places, heights affine).  
*Proof of K.* c_k is a corner of T1 and T3, not of T2. V := -g_(c_k)(Q) > 0, g_(c_k)(R) = 0, so V' := g_(c_k)(P) = lV/(1-l) > 0.  
At P: the place of c_k is (1-u) place(b_j) + u place(c_k2), 0 < u < 1, and c_k2 is on or below the line b_j c_k, so c_k is on or above the segment b_j c_k2: V' = g_(c_k)(P) <= (1-u) g_(b_j)(P) + u g_(c_k2)(P) <= (1-u) g_(b_j)(P), as T2 is above L. So g_(b_j)(P) >= V'/(1-u) > V'.  
At Q: place(b_j) = (1-e) place(c_k) + e place(b_j2), e > 0, and b_j is on or below that line: g_(b_j)(Q) >= (1-e) g_(c_k)(Q) + e g_(b_j2)(Q) >= -(1-e)V > -V, as T2 is below L.  
So g_(b_j)(R) > (1-l)V' - lV = 0. But T1 is above the line of R: g_(b_j)(R) <= 0. Contradiction. ∎  
*Proof of J.* b_j is a corner of T1 and T3, not of T2. U := -g_(b_j)(Q) > 0, g_(b_j)(R) = 0, U' := g_(b_j)(P) = lU/(1-l) > 0.  
At Q: place(b_j) = e place(b_j2) + (1-e) place(c_k3), 0 < e < 1: -U = g_(b_j)(Q) >= e g_(b_j2)(Q) + (1-e) g_(c_k3)(Q) >= (1-e) g_(c_k3)(Q). So g_(c_k3)(Q) <= -U/(1-e) < -U.  
At P: place(c_k2) = (1-u) place(b_j) + u place(c_k3), u > 0: 0 >= g_(c_k2)(P) >= (1-u)U' + u g_(c_k3)(P). So g_(c_k3)(P) <= U' - U'/u < U'.  
So g_(c_k3)(R) < (1-l)U' - lU = 0. But T3 is below the line of R. Contradiction. ∎  
**Mirror and flip.** x -> -x exchanges the roles of b and c (and keeps times and heights). X1 -> -X1 changes all heights and all times into their negatives: "below" and "above" change places and so do t3 < t and t3 > t. So each lemma has four forms.

#### Step 4. The finite statement
Points: 4 b's, 5 c's, 8 hub times t_i (i = j-k). **Signs:** for every hub i and every three of the 9 points: is the middle one (by place) below the segment of the two outer ones at time t_i? Together with the order of the places of the b's, of the c's, and the order of the times. They satisfy:

- (S1) for four points with places p1 < p2 < p3 < p4 the signs of 123, 124, 134, 234 change at most once. *Proof:* the sign is that of the second divided difference f[..]; f[124] = f[123] + (p4-p3)F, f[134] = f[123] + (p4-p2)F, f[234] = f[123] + (p4-p1)F with F = f[1234]: the four numbers are monotone.
- (S2) for three hubs with t < t' < t'' the sign of one triple is not +,-,+ or -,+,-: it is the sign of an affine function of tau.
- (S3) *same hub:* T, T' without common corner do not cross at time t: with left(T,T') = "if b_j' is the inner one of b_j, b_j', then b_j' lies above the line b_j c_k; if b_j is the inner one, then b_j lies below the line b_j' c_k'", and right(T,T') = the same with the c's (T = (j,k), T' = (j',k')): left(T,T') <=> right(T,T').
- (S4) *different hubs, t < t', common corner b_j:* c_k is below the line b_j c_k' at t or at t'. Common corner c_k: b_j is below the line b_j' c_k at t or t'. *Proof:* true at the time tau of D, and an affine function that is > 0 somewhere in [t,t'] is > 0 at an end.
- (S5) *different hubs, t < t', no common corner:* left(T,T') at t or t', and right(T,T') at t or t'. Same proof: at the time tau the line L separates the segments, and the inner b lies over or under the other segment.
- (S6) Lemmas J and K in all four forms.

**Finite lemma** [computer]. No assignment of signs, place orders and time order satisfies (S1) to (S6) for the 4 x 5 grid.  
Program 1 (solver z3, orders of places as unknowns): unsat for 4 x 5 (17 s) and 5 x 5 (41 s; there also with J alone and with K alone). Program 2 (fixed place orders, all 4!·5! = 2880; own clauses, own solver): 0 satisfiable, 844,345 conflicts, 47 s. This gives Lemma L5. ∎  
Controls: without J, K both programs find solutions for 4 x 5 (as they must, Pak); 3 x 3, 3 x 4, 4 x 4 have solutions; 4 x 5 with K alone has solutions. The signs of 4 real circle-free sets (2 x 4 grid; 3 x 3 and 4 x 4 with other hub patterns) and of 150 random sets satisfy the rules. J, K and their forms: 1200 random cases, each time the linear program finds no common heights .

A third program, written separately by the reader (orders of places and of times as unknowns), finds 4 × 5, 5 × 4 and 5 × 5 without solution as well. It finds solutions when Lemmas J and K are left out, and when any one of (S1) to (S5) is left out. Lemma J alone is enough for 4 × 5. 3,516 real triples with common heights break no rule (rounded numbers); Pak's 4 × 5 and 6 × 6 grids satisfy (S1) to (S5) and break Lemmas J and K (EXACT).

## 11. Grids that exist

### 11.1 Two families for all sizes

Here a point is a vector of R⁵, and a *face* is given by a linear function that is 0 at the corners of the triangle and positive at all other vectors. If all vectors lie in one open half-space, a chart turns them into points of R⁴, and these triangles are 2-dimensional faces of the convex hull of the points.

**Rule of signs (Laguerre).** *Let f(t) = Σ α_l L_l^t with different L_l > 0, ordered by L_l, not all α_l zero. The number of real zeros of f, counted with multiplicity, is at most the number of sign changes in the sequence of the non-zero α_l.*
*Proof.* By induction on the number s of sign changes. For s = 0 there is no zero. For s ≥ 1 choose λ between two neighbouring L_l where the sign changes and put g(t) = λ^(−t) f(t). It has the same zeros as f. Its derivative is Σ α_l log(L_l/λ) (L_l/λ)^t, whose coefficients have s − 1 sign changes, because log(L_l/λ) changes sign exactly at the chosen place. By Rolle's theorem (with multiplicities) g has at most (s − 1) + 1 zeros. ∎

**Consequence (used twice).** *If f has exactly two sign changes, f(0) = 0, f(1) > 0 and f(−1) > 0, then f(t) > 0 for all whole numbers t ≠ 0.* If 0 is a double zero, there is no other zero. If it is simple, f changes its sign at 0, and f(−1), f(1) > 0 force the second zero into the open interval (−1, 1). In both cases f has no zero with |t| ≥ 1.

**Theorem 17 (3 × m)** [ONE READER; the numbers EXACT, three separately written programs]. *For every m the complete 3 × m grid can be placed so that all its 3m members are faces of one convex 4-dimensional shape with 2m + 5 corners, no two with a common edge.*

*Proof.* Let L = (2, 5, 10, 1, 8), G = diag(L), g = (−3, −4, 2, −4, −1), h = (−20, −75, 200, −4, −320), and let e₁, …, e₅ be the unit vectors. Put b_j = e_j (j = 1, 2, 3), c_k = G^k g, a_i = G^(−i) h, and take the linear functions

y₁ = (0, 36, 35, −20, 6), y₂ = (12, 0, 1, −7, −6), y₃ = (116, 5, 0, −42, −200), y_(j,k) = y_j G^(−k).

Values of y_(j,k):
- at b_j′: (y_j)_(j′) · L_(j′)^(−k), which is 0 for j′ = j and positive for j′ ≠ j;
- at c_k′: f_j(k′ − k) with f_j(t) = Σ_l (y_j)_l g_l L_l^t;
- at a_i: q_j(i − j + k) with q_j(t) = Σ_l (y_j)_l h_l L_l^(−j) L_l^(−t).

For all six functions f_j, q_j one checks with exact fractions: the value at 0 is 0, the values at 1 and −1 are positive, and the non-zero coefficients, ordered by L_l, have the pattern + … − … + with exactly two sign changes. So they are positive at all whole numbers t ≠ 0. Hence y_(j,k) ≥ 0 at all the vectors, and it is 0 exactly at a_(j−k), b_j, c_k. These three vectors are independent: G^(−k) carries them, up to a factor of b_j, to G^(−j)h, e_j, g, and these are independent for j = 1, 2, 3 (exact). Vectors with different names lie on different rays, since otherwise some y_(j,k) would vanish at a vector outside its triangle, or two corners of one triangle would be dependent. For m ≥ 2 every vector lies outside some triangle, so the sum of all y_(j,k) is positive at every vector, and all lie in one open half-space. For m = 1 delete points from the case m = 2. Two members have at most one common corner because each of (j, k), (j, j − k), (k, j − k) determines the member. ∎

By deleting points one gets 2 × m, and by exchanging b and c also m × 3 and m × 2.

**Theorem 18 (4 × m)** [TWO READERS; the numbers EXACT, four separately written checkers]. *For every m the complete 4 × m grid can be placed so that all its 4m members are faces of one convex 4-dimensional shape with 2m + 7 corners, no two with a common edge.*

*Proof.* The same proof with other numbers. Let G = diag(2, 3, 4, 9, 11), c = (1, 1, 1, 1, 1), h = (1/12, 2/3, 1, 17, 9/2), and b₁ = e₁, b₂ = e₄, b₃ = e₅, b₄ = e₂ (the third coordinate carries no row). Put c_k = G^k c, a_i = G^(−i) h, y_(j,k) = y_j G^(−k) with

y₁ = (0, 3799, −4360, 11, 550), y₂ = (266, 19215, −27830, 0, 8349), y₃ = (1111, 73, −1850, 666, 0), y₄ = (897050554, 0, −1729567096, 800496675, 32019867).

Each y_j is 0 at b_j and positive at the other three b's. The functions f_j(t) = Σ_l (y_j)_l L_l^t and q_j(t) = Σ_l (y_j)_l h_l L_l^(−j−t) vanish at 0, are positive at 1 and −1, and have exactly two sign changes (pattern + … − … +, the third coordinate is the only negative one): eight sums, checked with exact fractions. Independence of e, c, G^(−j)h for the four rows is exact as well. All vectors have non-negative coordinates and are not 0, so (1, 1, 1, 1, 1) is positive on all of them, for every m. The rest is as before. ∎

Both families are *linear*: they give 3m faces on 2m + 5 points and 4m faces on 2m + 7 points. They say nothing against o(n²).

### 11.2 Finite grids that are faces of one convex shape

| grid | points | faces | how checked |
|---|---|---|---|
| 6 × 6 (two different ones) | 23 | 36 | EXACT, certificates with whole numbers, two programs of the finder and own programs of two readers |
| 6 × 7 | 25 | 42 | EXACT, certificate, checked again by a later program |
| 4 × 8, 5 × 6 | 23, 21 | 32, 30 | EXACT, certificates, checked by reader S22 |
| 5 × 7 | 23 | 35 | EXACT, a part of the 6 × 7 grid |

So 23 points can carry 36 and 25 points can carry 42 triangular faces without a common edge. A certificate lists the points as whole-number vectors of R⁵, one linear function for each triangle and one for the half-space; checking it needs only products of whole numbers.

### 11.3 Finite grids without a circle of three

Here the triangles only have to be circle-free (Definition 1); faces of one convex shape are more than that. All entries are examples found by computer searches, so they are lower bounds.

| grid | corners | circle-free triangles | missing (j, k), counted from 0 | how checked |
|---|---|---|---|---|
| 5 × 7, 5 × 8 | 23, 25 | complete: 35, 40 | none | EXACT; ONE READER |
| **5 × 9** | 27 | **complete: 45** | none | EXACT; ONE READER |
| 5 × 10 | 29 | 49 of 50 | (4, 6) | EXACT; ONE READER |
| 5 × 11 | 31 | 54 of 55 | (2, 10) | EXACT; ONE READER |
| 5 × 12 | 33 | 58 of 60 | (3, 0), (4, 11) | EXACT; ONE READER |
| 6 × 6, 6 × 7 | 23, 25 | complete: 36, 42 | none | EXACT; ONE READER |
| **6 × 8** | 27 | **complete: 48, seven different grids** | none | EXACT; ONE READER |
| 7 × 7 | 27 | 47 of 49 | (0, 0), (3, 0) | EXACT; ONE READER |

*How checked.* Reader B564, a session of Claude that did not write this text and did not see our programs, wrote an exact program of its own and decided every pair and every triple in each of the 16 files (17,093 pairs, 260,606 triples): no shared edge, no crossing, no circle of three. Any four corners of a grid are linearly independent. The program also finds the faults in bad examples made for that purpose. No human has checked it.

**These are sets of rays in ℝ⁴, not point sets in ordinary 3-space.** In none of the 16 files do all corners lie in one open half-space (B564, exact), so they cannot be drawn as they are with flat triangles between points of 3-space, and no linear map or change of scale helps. The 5 × 7, 6 × 6 and 6 × 7 grids of Section 11.2 are other realisations, which come from convex shapes. We know no complete circle-free 7 × 7 grid and no proof that there is none; our searches are too weak to decide it. Circles of four or more triangles were not looked at.

Point data: `data/circle-free/`, one file for each grid (whole-number vectors, and the triangles as triples of corner numbers).

## 12. Why simple symmetric rules stop

### 12.1 One map gives at most four rows

**Theorem 19 (at most four rows)** [at most 4 rows: THREE READERS; the bound with a period p: ONE READER]. Setting: G an invertible real 5 × 5 matrix, c, h vectors, c_k = G^k c, a_i = G^(−i)h, b_j vectors with G b_j a positive multiple of b_j; for all whole numbers k and all rows j the triangle a_(j−k) b_j c_k is a face of the cone: a linear function is 0 on its three corners and positive on all other vectors. Different labels are different rays, and no three a's, no three b's and no three c's lie in a 2-dimensional subspace. Then there are at most 4 rows; if instead only c_(k+p) = G c_k and a_(i−p) = G a_i hold (period p), at most max(4, 2p).

*Proof.*

Notation: a "row" is a label j. Put y_j = the functional of t(j,0), f_j(t) = y_j(G^t c), q_j(u) = y_j(G^u h). As a_i = G^(-i)h: f_j = 0 at t=0 and > 0 at other integers; q_j = 0 at u=-j and > 0 at other integers. Also y_j(b_j)=0, y_j(b_i)>0 for i != j.

**Preliminaries.** The span of c, Gc, G^2c, ... has dimension >= 3, otherwise all c_k lie in a 2-dimensional subspace; the same for h. (N1) So the minimal polynomial of G has degree >= 3, and every eigenspace has dimension <= 3 (dimension 4 or 5 gives degree <= 2). Each b_j is an eigenvector with positive eigenvalue. A line holds at most one b: b_i = -s b_j (s>0) would give y_j(b_i)=0. A 2-dimensional eigenspace holds at most two, by hypothesis.

**Case I: no positive eigenvalue has a 3-dimensional eigenspace.** Suppose five rows. The eigenspaces of positive eigenvalues have total dimension <= 5 and each holds at most as many b's as its dimension. So they are all filled and b_1..b_5 is a basis. Write c = sum c_l b_l. In f_j the coefficient of the eigenvalue x is the sum of y_j(b_l)c_l over l != j with eigenvalue x. For a simple x it is 0 or has the sign of c_l. Since f_j is positive for t -> +-infinity and f_j(0)=0, the first and last non-zero coefficients (eigenvalues in order) are > 0 and some other is < 0. (N2)

- (2,2,1): dropping the simple one leaves 2 terms; (N2) needs 3.
- (2,1,1,1): dropping a simple one leaves 3 terms, so signs + - +. Number the places 1..4 by eigenvalue. Double at place 1: j=4 gives c_3>0, j=2 gives c_3<0. Double at place 2: j=1 gives c_3<0, j=4 gives c_3>0. Places 3, 4: replace t by -t.
- (1,1,1,1,1): dropping the first non-zero c_l shows that the next non-zero one is also > 0; the same at the other end; dropping a negative one shows there are two. The two positive pairs lie on different sides of the negative ones, so 6 <= 5, a contradiction.

Hence at most 4 rows.

**Case II: a positive eigenvalue has a 3-dimensional eigenspace.** Then at most 2 rows. Divide G by the eigenvalue (this only rescales the a_i, c_k by positive factors); it is now 1. Let mu, nu be the eigenvalues on the 2-dimensional quotient. Put e=1 if no real one is negative, else e=2; M=mu^e, N=nu^e. Only t = +-e is used for real eigenvalues. Below C, C' are constants, and q_j is recentred by u = v-j, so v -> q_j(v-j) has its strict minimum at v=0, as f_j has at t=0; it must satisfy the same conditions as f_j.

(1) *mu != nu real, both != 1.* f_j = C + A mu^t + B nu^t with A = y_j(c_mu), B = y_j(c_nu). By (N1) c_mu, c_nu are not 0 and h_mu = alpha c_mu, h_nu = beta c_nu with alpha, beta != 0. So q_j(v-j) = C' + alpha A mu^(-j) mu^v + beta B nu^(-j) nu^v.  
If M=1 or N=1 or M=N, then f_j(e)-f_j(0) and f_j(-e)-f_j(0) have the form K(R-1) and K(1/R-1), R>0: opposite signs or 0, impossible. Otherwise let M < N, X=A(M-1), Y=B(N-1). t=e and t=-e give X+Y>0 and NX+MY<0. So (N-M)X < -M(X+Y) < 0, thus X<0 < Y and M/N < |X|/Y < 1. So the signs of A, B are fixed, and log|A/B| lies in a fixed open interval J of length log(N/M). For q_j: log|A/B| + log|alpha/beta| + j log|nu/mu| lies in J too. If an eigenvalue is negative, the fixed sign of its coefficient (alpha A mu^(-j) or beta B nu^(-j)) fixes the parity of j. So the allowed j have step e and the intervals for log|A/B| move by e log|nu/mu| = log(N/M) = |J| per step. They are disjoint; J meets at most 2 of them.

(2) *mu = nu, scalar on the quotient, mu != 1.* Minimal polynomial of degree 2, impossible.

(3) *mu = nu != 1, Jordan block mu(I+N), N^2=0.* With c', h' the parts in the block: f_j = C + mu^t(A+Bt), A=y_j(c'), B=y_j(Nc'); by (N1) Nc', Nh' != 0, so h' = rho c' + sigma Nc', rho != 0, and q_j(v-j) = C' + mu^(-j) mu^v (rho A + sigma B - j rho B + v rho B). If mu=-1, f_j(+-2)-f_j(0) = +-2B, impossible. Otherwise t=+-e gives, with S=A(M-1): S + M e B > 0 and S + eB < 0. So (M-1)B>0, the sign of B is fixed, and A/(eB) lies between -M/(M-1) and -1/(M-1): A/B lies in a fixed open interval of length e. For q_j: A/B + sigma/rho - j lies in the same interval, and for mu<0 the sign of mu^(-j) rho B fixes the parity of j. At most 2 rows.

(4) *Not real, r exp(+-i theta).* f_j = C + r^t w(t), w(t) = R cos(theta t + phi). R=0 makes f_j constant, impossible. w has mean 0 and is not identically 0, and it is almost periodic, so w(t) < -eps for infinitely many t -> +infinity and also t -> -infinity; for r != 1 f_j is unbounded below. For r=1: theta/2pi is irrational, else f_j returns to 0. So the infimum of f_j is C-R, it must be f_j(0)=0, and phi=pi: f_j = R(1 - cos theta t). So y_j on the plane block is the same for all rows up to a positive factor (c', Gc' span it). Then q_j(u) = C' - R' cos(theta u + psi), R'>0, psi the same for all rows, strict minimum at u=-j: theta j = psi mod 2pi, at most one j.

(5) *mu != 1, nu = 1: blocks (2,1,1) for 1.* f_j = C + Bt + A mu^t, B = y_j(Nc), A = y_j(c_mu), N = the nilpotent part on the generalized eigenspace of 1, of rank 1. By (N1) q_j(v-j) = C' + rho B v + sigma A mu^(-j) mu^v, rho, sigma != 0. For mu=-1, t=+-2 gives +-2B>0, impossible. Otherwise t=+-e: eB > A(1-M) and eB < A(1-M)/M. So A(1-M)^2/M > 0, A>0, and eB/A lies strictly between 1-M and (1-M)/M: fixed sign, log|B/A| in an interval of length |log M|. For q_j it moves by j log|mu|; for mu<0 the sign of sigma A mu^(-j) fixes the parity of j. At most 2 rows.

(6) *mu = nu = 1.* Blocks (2,2,1): degree 2, impossible. Blocks (3,1,1), G=I+N: f_j = C + Bt + D t(t-1)/2, B=y_j(Nc), D=y_j(N^2c). t=+-1: 0 < B < D. By (N1) Nh = rho Nc + sigma N^2c, N^2h = rho N^2c, rho != 0, and q_j(v-j) = C' + (rho B + sigma D - j rho D)v + rho D v(v-1)/2. So B/D and B/D + sigma/rho - j both lie in (0,1): at most 2 rows.

(1)-(6) are all types of an invertible real 2x2 quotient with the eigenspace of 1 of dimension exactly 3. ∎

**Period p.** Case I uses only y_j on the b's and on the orbit c_(pt) = G^t c_0: <= 4 rows in all. Case II for one residue class j = j_0 + ps: a_j = G^(-s) a_(j_0), so take h = a_(j_0) and put s in the place of j: <= 2 rows per class, <= 2p in all. (N1) holds since each orbit is part of the c_k or a_i.

So the family of Theorem 18 is the most that one fixed map can give. For p = 2 the bound is 4 again.

### 12.2 No realisation is symmetric under two shifts

The infinite grid has points a_i, b_j, c_k for all whole numbers i, j, k. The shift by (p, q) sends a_i to a_(i+p−q), b_j to b_(j+p), c_k to c_(k+q), and members to members.

**Lemma 20 (no two-parameter shift)** [TWO READERS]. *There are no vectors p_v in R⁵, one for each point v of the infinite grid, and no homomorphism ρ from a subgroup Λ of finite index in Z² to the invertible linear maps of R⁵, such that*
- *(i) ρ(s) p_v is a non-zero multiple of p_(s·v) for all s in Λ and all v;*
- *(ii) in each of the three groups a, b, c no three of the vectors p_v (with different names) lie in one 2-dimensional subspace.*

*So no placing of the infinite grid in which all members are faces of the convex hull is invariant under a finite-index group of shifts acting linearly:* corners of a convex shape are never three on a line.

*Proof.* Choose d ≥ 1 with (d, 0), (0, d) in Λ. Put S = ρ(d, d), T = ρ(d, 0), U = ρ(0, d) = S T⁻¹. These maps commute. S keeps the ray of every a_i, T that of every c_k, U that of every b_j. T moves a_i to a_(i+d); S moves b_j to b_(j+d) and c_k to c_(k+d).

*Step 1: each group spans a cyclic subspace of dimension at least 3.* Let S p_(a₀) = s p_(a₀). Since S and T commute, all p_(a_(nd)), n in Z, are eigenvectors of S with the same eigenvalue s. Their span Z_a is the T-cyclic subspace generated by p_(a₀) (T is invertible, so its negative powers are polynomials in T). It lies in ker(S − s), and by (ii) its dimension is at least 3. In the same way Z_c, the S-cyclic subspace of p_(c₀), lies in ker(T − τ) for a number τ, and Z_b, the S-cyclic subspace of p_(b₀), lies in ker(U − u) for a number u; both have dimension at least 3.

*Step 2: split by joint eigenvalues.* Work over the complex numbers; dimensions do not change. C⁵ is the direct sum of the joint generalized eigenspaces V_x of S and T, x = (σ_x, τ_x). On V_x we have S = σ_x(I + N) and T = τ_x(I + M) with commuting nilpotent maps N, M (depending on x), and U = (σ_x/τ_x)(I + N)(I + M)⁻¹.
- ker(S − s) is the sum of the ker N over the x with σ_x = s. These x have different τ_x, so the T-cyclic subspace of a vector splits into the M-cyclic subspaces of its parts. Hence dim Z_a = Σ l_a(x) over the x on the "line" σ_x = s, where l_a(x) is the dimension of an M-cyclic subspace C_a of V_x inside ker N.
- In the same way dim Z_c = Σ l_c(x) over the line τ_x = τ, with N-cyclic subspaces C_c inside ker M.
- ker(U − u) meets V_x only if σ_x/τ_x = u, and there it is ker(N − M). So dim Z_b = Σ l_b(x) over the line σ_x/τ_x = u, with N-cyclic subspaces C_b inside ker(N − M).

Two different ones of these three lines have at most one x in common, since two of the three equations determine x.

*Step 3: one x.* In a cyclic subspace of a nilpotent map the kernel of that map is one-dimensional. C_a ∩ C_c lies in ker N ∩ ker M, and inside C_a the kernel of M is one-dimensional, so dim(C_a ∩ C_c) ≤ 1. The same holds for the other two pairs (on C_a we have N − M = −M, on C_c we have N − M = N). So for two of the three, l + l′ ≤ dim V_x + 1. Now let x lie on all three lines, and let k = dim(C_a ∩ C_c) ≤ 1, K = C_a ∩ C_c. Let v = y + z be in C_b with y in C_a, z in C_c. From N v = M v, N y = 0, M z = 0 we get N z = M y, and this vector lies in K. The pairs (y, z) in C_a × C_c with M y = N z in K form a space Q. If k = 0, then y and z lie in the kernel lines and dim Q ≤ 2. If k = 1, then K is the kernel line of M in C_a and of N in C_c, so y and z each lie in a space of dimension at most 2, and M y = N z is one linear condition; so dim Q ≤ 3 (and dim Q ≤ 2 if l_a = 1 or l_c = 1). In this case Q contains the pairs (w, −w), w in K, which give v = 0. In both cases dim(C_b ∩ (C_a + C_c)) ≤ 2, and

dim V_x ≥ dim(C_a + C_b + C_c) ≥ (l_a + l_c − k) + l_b − 2 ≥ l_a + l_b + l_c − 3.

So the sum of the l's at x is at most dim V_x if x lies on one line, dim V_x + 1 if on two, dim V_x + 3 if on three.

*Step 4: count.* By Step 1 the sum of all l's over all x is at least 9. If some x lies on all three lines, every other x lies on at most one, and by Step 3 the sum is at most 5 + 3 = 8. Otherwise at most three x lie on two lines, and the sum is again at most 5 + 3 = 8. Contradiction. ∎

**Remarks.** The proof uses only linear algebra and (ii). It is sharp in the dimension: in R⁶ an exact example has the sum 9 (S, T diagonal with the joint eigenvalue pairs (1, 1/2), (2, 1), (1, 1), (1, 3), (4, 2), (1/3, 1)); that example says nothing about faces. A rule for all m × m grids, if there were one, would thus have to be without this symmetry. By Theorem 2 and Lemma 5 there is none for faces of a convex shape; Lemma 20 is an elementary reason why the symmetric attempts fail.

### 12.3 Many columns need many scales

**Lemma 21** [TWO READERS for the bound; the shorter count in this proof: ONE READER]. *Let u₁, …, u_m be linear functions and v₁, …, v_m vectors of R^r with u_k(v_k) = 0 and 1 ≤ u_k(v_l) ≤ R for k ≠ l, m ≥ 2. Then m ≤ ⌈2rR⌉^r.*

*Proof.* Work in the span of the v's; its dimension is at most r, and the bound grows with r, so let it be r. Take a basis v_(i₁), …, v_(i_r) among the v's with the largest |det|. By Cramer's rule every v_l has coordinates β_l in [−1, 1]^r. In the dual basis u_k has the coordinates u_k(v_(i_s)), which lie in [0, R]; call this vector α_k. For k ≠ l the difference Δ = β_l − β_k satisfies α_k · Δ = u_k(v_l) − u_k(v_k) ≥ 1 and α_l · (−Δ) ≥ 1. As the α's have coordinates between 0 and R, the positive coordinates of Δ have a sum of at least 1/R, and so do the absolute values of the negative ones. One of the two kinds has at most r/2 coordinates, so some coordinate of Δ has absolute value at least 2/(rR). Cut [−1, 1] into ⌊rR⌋ + 1 half-open intervals of length 2/(rR); this covers it. No two β's lie in the same product of intervals. So m ≤ (⌊rR⌋ + 1)^r, which is at most ⌈2rR⌉^r because rR ≥ 1. ∎

**Corollary 22** [TWO READERS]. *Take a placing of a grid with M ≥ 2 columns in which all members of one row are faces of one convex shape, given by linear functions on vectors of R⁵. Let R be the largest quotient of two positive values "function at vector", made as small as possible by positive scaling of the functions and the vectors. Then R ≥ (M^(1/4) − 1)/8.*

*Proof.* Fix the row j. All functions y_(j,k) vanish at b_j, so they are functions on the 4-dimensional space R⁵/b_j. Scale so that all positive values lie in [1, R], and apply Lemma 21 with r = 4, u_k = y_(j,k), v_k = c_k; here c_l is a corner of the member (j, k) only for l = k. So M ≤ ⌈8R⌉⁴ ≤ (8R + 1)⁴. ∎

So a family for all sizes needs more and more different scales. This is no obstruction: in the family of Theorem 18 the vectors G^k c do spread over ever more scales.

## 13. What Lean covers

**The Lean theorem** (Lean 4 with Mathlib): *there is a natural number M such that for all maps a from the whole numbers and b, c from the natural numbers to R⁴ the following is false:* (1) for all rows and columns 0 ≤ j, k < M the three vectors a_(j−k), b_j, c_k are linearly independent; (2) no two different members share an edge and no two cross; (3) no three different members overlap in a circle. "Share an edge", "cross" and "overlap in a circle" are written out as in Definition 1, with corners compared as rays. There is no hypothesis on position, and nothing is assumed. The axioms used are the three standard ones of Lean (propext, Classical.choice, Quot.sound). The Hales-Jewett theorem is taken from Mathlib, where it is proved. The finite part is included: a proof file with 4,177 clauses and 6,213 steps is checked by the kernel of Lean, no solver is trusted.

In Lean 14 circle rules are proved, a longer list than Table 1; the finite proof file there needs ten of them and the two crossing rules. It is not the proof file of Section 6: Lean checks its own. A second run through Lean's kernel passed for all 12 files. A reader who did not write it compared the Lean statement and definitions with the page and rebuilt all files from source; the same reader proved in Lean that such grids of size 1 × 1 to 5 × 5 do exist under these definitions, so the statement is not empty and every M that works is at least 6.

**On paper only:**
- Corollary 3 and the zero-one law (Theorem 12), so everything about o(m²);
- Lemma 5, so everything about convex shapes;
- Theorem 10 and Lemma 11 (group tables);
- Sections 9 to 12;
- that the formal definitions say what is meant: only Claude has compared them.

## 14. What is quoted

- **Hales-Jewett theorem.** A. W. Hales, R. I. Jewett, *Regularity and positional games*, Trans. Amer. Math. Soc. 106 (1963), 222-229. Used in Lemma 6 and Lemma L4. (For Theorem 2 it is covered by Lean.)
- **Furstenberg and Katznelson.** *An ergodic Szemerédi theorem for commuting transformations*, J. Analyse Math. 34 (1978), 275-291. Used in Corollary 3 and Theorem 12. The finite form used here is taken from J. Fox, Y. Zhao, arXiv:1307.4679 (Theorem 2 there). The paper of 1978 was opened with a reading tool after the reviews: its Theorem B (p. 275) is the infinite form, for subsets of Zⁿ of positive upper density.
- **Long.** J. Long, *A note on the Brown-Erdős-Sós conjecture in groups*, arXiv:1902.07693v3 (2019), Theorem 2.5 and Corollary 3.5. Used in Theorem 10. The full text was read; four small slips in its proof were noticed that do no harm. It rests on density theorems of Furstenberg and Katznelson and on Pyber's theorem on large abelian subgroups.
- **Kwan, Sah, Sawhney, Simkin.** *High-girth Steiner triple systems*, Ann. of Math. 200 (2024), doi 10.4007/annals.2024.200.3.4. Used in Theorem 13. Read through an automatic summary, not word for word.
- **Solymosi and Solymosi.** J. Combin. Theory Ser. B 122 (2017), 897-910, doi 10.1016/j.jctb.2016.11.001. Used only in the example after Lemma 15. Read through an automatic summary; its picture was not seen.
- **Ruzsa and Szemerédi 1978,** the triangle removal lemma and Ramsey's theorem: used in the remark after Lemma 14, as quoted by others.
- **Motzkin's transposition theorem** (Lemma 4), **Cramer's rule, Rolle's theorem,** the fact that **K₃,₃ is not planar** (Proposition 16).
- **Rule of signs.** Proved above. Reference: G. J. O. Jameson, *Counting zeros of generalised polynomials: Descartes' rule of signs and Laguerre's extensions*, Math. Gazette 90 (2006), 223-234, Theorem 3.1; E. Laguerre, J. Math. Pures Appl. (3) 9 (1883), 3-47.

## 15. Credit

- **I. Pak,** *Quadratically many almost disjoint triangles in three dimensions*, preprint, 23 December 2026, hexagon:2612.06757v2: the grid pattern of triangles in 3-space, and that complete grids without crossings and without shared edges exist for every size. This is the object of the whole addendum. His paper answers a question of Kalai (1995, also asked by Ziegler); the earlier lower bound n^(3/2) is by G. Károlyi and J. Solymosi, *Almost disjoint triangles in 3-space*, Discrete Comput. Geom. 28 (2002), 577-583.
- **H. Edelsbrunner,** *An acyclicity theorem for cell complexes in d dimension*, Combinatorica 10 (1990), 251-260: faces of one convex shape never overlap in a circle after projection. Lemma 5 is this fact in the form needed here. It is his, not ours.
- **E. Nevo, F. Santos, S. Wilson,** *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x: convex 4-dimensional shapes that give order n^(3/2) triangular faces without a common edge, still the best order known. They also discuss Erickson's conjecture on the neighbouring question about facets.
- **A. W. Hales and R. I. Jewett; H. Furstenberg and Y. Katznelson; J. Long; M. Kwan, A. Sah, M. Sawhney, M. Simkin; J. Solymosi and D. Solymosi:** the theorems named in Section 14.
- **J. Pach, R. Pollack, E. Welzl,** *Weaving patterns of lines and line segments in space*, Algorithmica 9 (1993), 561-571: the nearest statement known to us, see Section 16.
- **F. Bihan** (arXiv:2610.29808 and 2611.34336): the question behind all addenda on n = 4.
- **Laughing Bear:** the finite question "is some complete grid impossible?", and the idea to use that K₃,₃ is not planar (Proposition 16).

## 16. Literature

**Theorem 2, Corollary 3, Theorem 10 and the method (equal signs in small windows, then a finite system): we found no earlier source.** Nothing found says or implies that a family of triangles in space must contain a circle, or gives an upper bound o(n²) for triangular faces of convex 4-dimensional shapes without a common edge, for grids or in general.

- *Triangles in space.* Pak's paper says nothing about cycles, heights or convex shapes. No paper citing it was found; it was two days old.
- *Cyclic overlap.* In computational geometry cycles are something to be removed by cutting the triangles (B. Aronov, E. Y. Miller, M. Sharir, Discrete Comput. Geom. 64 (2020), doi 10.1007/s00454-020-00221-z; M. de Berg, Discrete Comput. Geom. (2019), doi 10.1007/s00454-019-00102-0). No result found there says that a cycle must occur. That "no cycle" does not imply common heights for larger families is known: R. Jaume, G. Rote, arXiv:1310.4372.
- *Weavings.* A perfect m × n weaving, in which above and below alternate, can be made of straight segments only if min(m, n) ≤ 3 (Pach, Pollack, Welzl 1993). There the pattern of above and below is prescribed.
- *Ramsey theorems and convex shapes.* Ramsey theorems for order types exist (J. Nešetřil, P. Valtr, J. Combin. Theory Ser. A 81 (1998), doi 10.1006/jcta.1997.2820). The Hales-Jewett theorem was used to build complexes and polytopes (S. Lee, E. Nevo, doi 10.1007/s00454-026-00856-4; M. G. Dobbins, S. Lee, arXiv:2603.16298). We found no use of it to show that a pattern of triangles cannot be placed in space.
- Lemma 6 is a standard consequence of the Hales-Jewett theorem.

**Searched** on 25 December 2026 for Sections 2 to 7: the web, arXiv, OpenAlex, SciSpace, Consensus, alphaXiv, Hexagon, and posts on X through web search; the papers citing Edelsbrunner 1990 (50 of 69, by title), Pach-Pollack-Welzl 1993 (17), Nevo-Santos-Wilson (29) and Long (8), by title. **Not searched: MathSciNet, zbMATH (it did not open), Google Scholar, books and theses in full text.** Read in full: Pak, Long, Dobbins and Lee. Seen only through abstracts or as quoted by others: Edelsbrunner, Pach-Pollack-Welzl, Aronov-Miller-Sharir, de Berg, Károlyi-Solymosi, Nešetřil-Valtr. "Not found" does not prove that there is no earlier source.

**No literature search has been made** for Theorem 12, Theorem 13, Lemmas 14 and 15 as statements, Proposition 16, Theorems 17 to 19 and L1 to L3, Lemmas 20 and 21, and the grids of Section 11.

## 17. What is not claimed

- No proof of 1/8, and no bound o(n²) for general families of triangular faces without a common edge. A dense family need not contain a grid or come from a group.
- No value for M, no statement about 7 × 7, 8 × 8 or any other named size, and no rate in o(m²).
- Nothing about families in which only crossings and shared edges are forbidden, except for tables of Z₂ⁿ: Pak's grids are such families.
- Section 9 does not show that every forced pattern sits in a convex shape. The list of all forced patterns is not known.
- The grids in the tables of Section 11 are what searches found. "49 of 50" and the like are no upper bounds, and nothing is said there about larger sizes.
- "At most four rows" (Theorem 19) is for a map that does not depend on m and for strips that are infinite in both directions. Finite strips with a map that depends on m are not covered.

## 18. Checks

*Reading of this text.* Reader B543 compared this write-up with its source pages and derived the parts again that nobody had read before. No theorem fell. The repairs are worked in; the repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in.

All readers are Claude and did not write what they read. No human reader.

| statement | readers and programs |
|---|---|
| Theorem 2, Corollary 3 | B444 and B445 (whole chain, each alone, own programs, found no error; small repairs worked in), B447 (as a referee of the text); Lean for Theorem 2, statement and definitions read by B365. The finite system: five separately written encodings (author two, B444, B445, coordinator), solvers z3, CaDiCaL, Glucose and own solvers; proof files accepted by checkers written by B444 and B445. The system with exactly the eleven rules of Table 1: two separately written programs, two proof files, two checkers. drat-trim was not run on these files |
| Theorem 12 | B443, B523 (both: correct). An earlier remark next to it, which forgot triangles that share an edge, was false and is not used here |
| Theorem 10, Lemma 11 | B447, B448 (each the whole proof, own programs; B448 compared it with the full text of Long's paper). Lemma 11: four separately written programs, two proof files, two checkers written by readers |
| Theorem 13, Lemmas 14, 15 | B447. Lemma 15 tested with fractions (one program): the core on 15 points with 2, 5 and 10 copies, the triangle pattern with 12 copies |
| Proposition 16 | B444 |
| Theorems L1 to L3, Lemmas J, K | B446, own program for the finite lemma (two to four solvers); found by a helper with two programs. The finite lemma has no proof file |
| Theorem 17 | S22 (proof by hand with exact numbers, own program for the certificates); numbers checked again while this text was written |
| Theorem 18 | B321, B421; four separately written checkers (author; B321 for m up to 60; coordinator; B421); numbers checked again while this text was written |
| 6 × 6, 6 × 7 | S22, S31; checked again by a later program |
| Theorem 19 | at most four rows: B323, B421, B429; the bound max(4, 2p) was found by B421 and read by B429 |
| Lemma 20 | B320, B421; the bounds of Step 3 tested exactly (all commuting nilpotent pairs over F₂ for dimension up to 5 and over F₃ up to 4, 1,000 random rational pairs) |
| Lemma 21, Corollary 22 | B322, B428. The count (⌊rR⌋ + 1)^r is B428's; the short argument for it was written for this addendum and read by B543 (derived again; tested with fractions on 1,571 random families in dimensions 2 and 3) |
| table of Section 11.2 | S22, S31, as stated there |
| table of Section 11.3 | B564, own exact program, all pairs and triples of all 16 grids; added after the reading of this text by B543 and B560 |

**Controls for Theorem 2.** The finite system has solutions without the circle rules (as it must, since Pak's grids have no crossings), without equal windows, and with the windows of one step only. On all tested 4 × 4 sub-grids of known complete circle-free grids no rule is broken (46 sub-grids by B444, 34 by B445, whole-number determinants). On Pak's grid, moved a little, no crossing rule is broken and 25 triples break a circle rule.

One further control, a separate encoding tested on real grids and an outside proof checker, was not finished.

## 19. Files

- `code/theorem-2/`: programs and encodings (`core_w8.cnf`, `core_po.cnf`, `library.json`) for Theorem 2. `code/theorem-2-second-program/`: a second program, written separately. Proof files: those of the readers B444 and B445 in the readers' folder.
- `code/group-tables/`: Lemma 11 and the patterns of Section 9, with the proof files `z2.drup` and `clean17.drup`. The encoding `z2.cnf` (6 MB) is not included; `z2.py` writes it.
- `code/special-positions/`: the programs for grids whose points lie on lines or planes. `code/one-line/`: Theorem 12 and the circle tests. `code/four-by-m/`: the 4 × m family.
- `data/`: grids that are faces of one convex shape: `g6x6_1000.txt`, `g6x6_b.txt`, `g6x7.txt`, `g4x8.txt`, `g5x6.txt`, and the 4 × m family `grid4m-015.json`, `grid4m-031.json`, `grid4m-055.json`. `data/circle-free/`: the 16 grids of Section 11.3.
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `Grid/` (statement in `Statement.lean`). Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- Readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md).
- `SHA256SUMS`.

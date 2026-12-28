# 带符号素数与混合族：二重对数超越性机器的一批显式推论

**Abstract (English).** Let $\overline{\mathbb Q}\subset\mathbb C$ be the algebraic closure of $\mathbb Q$, $G$ Catalan's constant, and $\mathrm{Li}_2^{(0)}=\texttt{li2}$, $\mathrm{Li}_2^{(1)}=\texttt{upper}$ the two boundary branches of the dilogarithm used in the Lean 4 project *Li2Transcendental* (siqiliu-tsinghua, commit 9b1b8681). We record a batch of explicit corollaries of two Lean-verified theorems of that project which are stronger than the four results advertised in its README. In particular: (A) for **any** choice of signs $\varepsilon_p\in\{\pm1\}$ and branches $b_p\in\{0,1\}$ over the primes, the infinite family $\{\pi,G\}\cup\{\mathrm{Li}_2^{(b_p)}(\varepsilon_p p)\}$ is algebraically independent over $\overline{\mathbb Q}$; (B) each $\mathrm{Li}_2^{(b_p)}(\varepsilon_p p)$ may independently be replaced by the principal logarithm $\log(\varepsilon_p p)$; (C) the family may be augmented by the values `zetaAndL` (odd zeta values, multiple-zeta generators, nontrivial primitive Dirichlet $L$-values, in particular $G$); (D) for an odd prime $p$, the exact symbol rank of $\{1/p,-1/p\}$ is $1$ if $p=3$ and $2$ if $p>3$, with the explicit identity $2\mathrm{Li}_2(1/3)-\mathrm{Li}_2(-1/3)=\pi^2/6-\tfrac12\log^2 3$. Part (D) comes with an elementary proof and an exact-rational verification script. We state clearly what is new here and what is imported.

---

## 0. 定位、来源与诚实声明

- **底仓库**：[`siqiliu-tsinghua/Li2Transcendental`](https://github.com/siqiliu-tsinghua/Li2Transcendental)，提交 `9b1b8681fc28c2817712f312f75ec0d5346491e8`（2026-12-16）。本笔记引用的全部 Lean 名称均来自该提交的 `Li2Project/` 目录；行号以该提交为准。
- **被引用的定理是机器检验的**（据底仓库 README 自述）：该库用 Lean 4.34.1 编译 206 个模块，68 项检查通过，2,936 个声明的公理审计只出现 `propext`、`Classical.choice`、`Quot.sound`。**本笔记没有重新编译 Lean**（本机没有 Lean 工具链，且底仓库的构建依赖 OpenAI `OAI` 库的 3,770 个模块）。因此：引理 L1–L3、R1–R2 的正确性以底仓库的机器检验与公理审计为准；本笔记的增量在于把它们**推出新的显式陈述**，并附上精确的符号秩验证。
- **什么是新的**：(i) 带符号素数的无限族（定理 A）；(ii) 逐素数任取“对数 / 下支 / 上支”的混合族（定理 B）；(iii) 叠加 `zetaAndL` 的增广族（定理 C）；(iv) 关于 $\{1/p,-1/p\}$ 的精确秩定理及 $p=3$ 的显式恒等式（定理 D）。这些陈述没有出现在底仓库的 README/README-cn 或 `LocalLi2/API.md` 中。**我们不宣称新的 Lean 证明**：定理 A–C 的证明是对 L1–L3 的直接实例化；定理 D 的证明用到 R1–R2 以及一段独立写出的赋值计算。
- **PSLQ 与数值检查只是感性旁证**，不构成代数独立性的证明。
- 我们未能找到包含这些具体推论的已发表文献；也无法穷尽检索。欢迎指正优先权。

---

## 1. 记号与底仓库的定理

沿底仓库约定：

- $\overline{\mathbb Q}$ 为 $\mathbb Q$ 在 $\mathbb C$ 中的代数闭包（Lean：`algebraicClosure ℚ ℂ`，局部记号 `qbar` / `k`）。
- $\pi$ 为圆周率（Lean：`piC`），
  $$
  G=\sum_{j=0}^{\infty}\frac{(-1)^j}{(2j+1)^2}
  $$
  为 Catalan 常数（Lean：`catalan`）。
- $\mathrm{Li}_2^{(0)}:=\texttt{li2}$，$\mathrm{Li}_2^{(1)}:=\texttt{upper}$。底仓库在割线 $[1,\infty)$ 之外用二重积分定义 `li2`，并令 `upper z = star (li2 (star z))`（`Li2Project/Analysis/Basic.lean:22-29`）。在实数 $x>1$ 上，它们分别是二重对数割线下侧、上侧边界值；在割线之外（包括 $0<x<1$ 与 $x<0$）二者相等，并等于通常的实二重对数 $\mathrm{Li}_2$。在 $z=1$ 处 $\mathrm{Li}_2(1)=\pi^2/6$。
- 对 $z\ne0$，$\log z$ 记主值对数。
- 称非零复数族 $z=(z_i)_{i\in I}$ **乘性独立**，若对任意有限子集与不全为零的整数 $c_i$，
  $$
  \prod_{i} z_i^{c_i}=1\quad\Longrightarrow\quad \text{所有 }c_i=0 .
  $$
  这正是底仓库的定义 `Li2Project.MultiplicativelyIndependent`（`Li2Project/Algebra/LogList.lean:19-21`）：它同时要求每项非零，且取 $Finset$ 上的乘积。

### 1.1 引理 L1（乘性独立族）

> **L1**（`Li2Project.independent_dilogs`，`Li2Project/Dilog/Multiplicative.lean:25-29`）。
> 设 $z:(I)\to\overline{\mathbb Q}$ 非零且乘性独立，$b:I\to\{0,1\}$。则
> $$
> \{\ \pi,\ G\ \}\ \cup\ \{\ \mathrm{Li}_2^{(b_i)}(z_i)\ :\ i\in I\ \}
> $$
> 在 $\overline{\mathbb Q}$ 上代数独立（无限族：每个有限子族都代数独立）。

其 Lean 陈述为
`AlgebraicIndependent qbar (Sum.elim (piPair catalan) (fun i => if b i then upper (z i) else li2 (z i)))`，
其中 `piPair catalan` 在 `none` 坐标取 $\pi$、在 `some ()` 坐标取 $G$。注意该定理**没有**出现在底仓库 README 的主结果表（T1–T4）中。

### 1.2 引理 L2（对数 / 二重对数混合族）

> **L2**（`Li2Project.independent_logOrDilog`，`Li2Project/Dilog/Multiplicative.lean:16-23`）。
> 在 L1 的假设下，进一步给每个 $i$ 任取一项
> $$
> \log(z_i)\quad\text{（主值）},\qquad \mathrm{Li}_2^{(0)}(z_i),\qquad \mathrm{Li}_2^{(1)}(z_i).
> $$
> 这些选出的值与 $\pi,G$ 联合代数独立（仍为无限族意义：任意有限子族）。

Lean 中 `logOrDilog (kind : Option Bool) z` 在 `none` 时是 `log z`，在 `some b` 时是 `branchValue b z`，而 `branchValue b z = if b then upper z else li2 z`（`Conditional/LogFamily.lean:15-16`、`Conditional/LogProjection.lean:43`）。

### 1.3 引理 L3（加入 `zetaAndL` 的增广族）

底仓库的 `Li2Project.zetaAndL`（`Li2Project/Dilog/MixedFamily.lean:19-22`）是一个指标的无限族，定义为
$$
\texttt{zetaAndL}:=\mathrm{Sum.elim}\;\texttt{genS}\;\texttt{nontrivialL}
\qquad\text{于指标集 }(\mathbb N\oplus \texttt{Multi})\oplus \texttt{DLIndex.Nontriv}.
$$
按该文件注释（以及 `Dilog/MixedFamily.lean:70-72`）：它包含 $\zeta(3)$、其余 Hoffman 多重 ζ 生成元、所有非平凡本原 Dirichlet $L$-值，**特别地包含 $G=L(2,\chi_{-4})$**；奇数 ζ 值也在其中（文件开头注释：“The trivial-character values of admissible parity are odd zeta values, already included in the first summand.”）。

> **L3**（`Li2Project.zetaAndL_with_logOrDilog`，`Li2Project/Dilog/MixedFamily.lean:73-85`）。
> 设 $z:I\to\overline{\mathbb Q}$ 乘性独立、`kind : I → Option Bool`。则
> $$
> \{\pi\}\ \cup\ \{\texttt{zetaAndL}_j : j\}\ \cup\ \{\ \texttt{logOrDilog}\,(\texttt{kind}_i)\ (z_i)\ :\ i\in I\ \}
> $$
> 在 $\overline{\mathbb Q}$ 上代数独立。

### 1.4 引理 R1、R2（有理参数的符号秩判据）

对 $q\in\mathbb Q$ 定义 **Li₂ 符号** $s(q)$（Lean：`liSymbol q`，取值于以有序素数对 $(r,p)$ 为坐标的有理向量空间）：
$$
v_p(q):=\text{$p$ 在 $q$ 中的指数},\qquad v_p(0):=0,
$$
$$
s(q)_{r,p}:=v_r(q)\,v_p(1-q)-v_p(q)\,v_r(1-q)\qquad(r,p\ \text{素数}).
$$
（定义见 `Arithmetic/Valuation.lean:14`、`Arithmetic/OddPrime.lean:16-17`、`Arithmetic/Symbol.lean:21-22`。由于 $q,1-q$ 只有有限多个素因子，$s(q)$ 只有有限多个非零坐标。）

R1（`Li2Project.independent_iff_symbols`，`Li2Project/Dilog/Rank.lean:37-41`）：对任一族有理数 $q:I\to\mathbb Q$ 与支选择 $\texttt{above}:I\to\mathrm{Bool}$，
$$
\{\pi,G\}\cup\{\log p:p\ \text{素数}\}\cup\{\mathrm{Li}_2^{(\texttt{above}_i)}(q_i):i\in I\}
\quad\text{在 }\overline{\mathbb Q}\text{ 上代数独立}
$$
$$
\Longleftrightarrow\qquad s(q_i)\ (i\in I)\ \text{在 }\mathbb Q\ \text{上线性无关}.
$$

R2（`Li2Project.rational_trdeg_finite`，`Li2Project/Dilog/Rank.lean:74-77`）：对有限指标集 $I$ 以及任意满足
$$
\texttt{logField}\subseteq F\subseteq\texttt{pairLogsField}
$$
的中间域（`logField` 为 $\overline{\mathbb Q}(\pi,\log p:p\text{ 素数})$；`pairLogsField` 为再加上 $G$）有
$$
\operatorname{trdeg}_F F\Bigl(\mathrm{Li}_2^{(\texttt{above}_i)}(q_i):i\in I\Bigr)
=\operatorname{rank}_{\mathbb Q}\bigl(s(q_i):i\in I\bigr),
\qquad\text{即 }\texttt{symbolRank}.
$$
另外，单个 $q$ 时：$s(q)\ne0\iff \mathrm{Li}_2(q)$ 在 $\texttt{pairLogsField}$ 上超越（`ratValue_transcendental_iff`，`Dilog/SymbolZero.lean:72-83`）；$s(q)=0\iff q\in\{0,1,-1,\tfrac12,2\}$（`liSymbol_eq_zero_iff`，`Arithmetic/SymbolZero.lean:29-31`；`ratValue_mem_iff`，`Dilog/SymbolZero.lean:85-92`）。

---

## 2. 主结果：带符号素数、混合族、增广族

### 定理 A（带符号素数的二重对数，无限族）

对每个素数 $p$ 任意选取符号 $\varepsilon_p\in\{-1,+1\}$ 与支 $b_p\in\{0,1\}$。则无限族
$$
\{\,\pi,\ G\,\}\ \cup\ \bigl\{\,\mathrm{Li}_2^{(b_p)}(\varepsilon_p\,p)\ :\ p\ \text{遍历所有素数}\,\bigr\}
$$
在 $\overline{\mathbb Q}$ 上代数独立（即每个有限子族都代数独立）。

**证明.** 取任意有限子集 $S$ 的素数，令 $z_p=\varepsilon_p p\in\mathbb Q$（看作 $\mathbb C$ 中的数）。

1. 每个 $z_p$ 是代数数。
2. **$\{z_p:p\in S\}$ 乘性独立。** 设有限 $T\subseteq S$，$c_p\in\mathbb Z$，$\prod_{p\in T}(\varepsilon_p p)^{c_p}=1$。写 $c_p^{+}=\max(c_p,0)$，$c_p^{-}=\max(-c_p,0)$。比较绝对值，得正有理数等式
   $$
   \prod_{p\in T} p^{\,c_p^{+}}=\prod_{p\in T} p^{\,c_p^{-}} .
   $$
   由正整数的唯一素因子分解，每个素数 $p$ 在两边出现的指数必须相等：$c_p^{+}=c_p^{-}$，即 $c_p=0$ 对一切 $p\in T$ 成立。故乘性独立。
3. 将 L1 用于 $z=(z_p)_{p\in S}$ 与支选择 $b$，得到 $\{\pi,G\}\cup\{\mathrm{Li}_2^{(b_p)}(z_p):p\in S\}$ 代数独立。由于 $S$ 任意有限，无限族的每个有限子族都包含在某个有限 $S$ 中，故整个无限族代数独立。∎

**特例。** 例如 $\varepsilon_p$ 全取 $+1$、支全取 $0$ 时：$\{\pi,G\}\cup\{\mathrm{Li}_2(2),\mathrm{Li}_2(3),\mathrm{Li}_2(5),\ldots\}$ 代数独立。全取负号、支全取 $0$ 时：$\{\pi,G\}\cup\{\mathrm{Li}_2(-2),\mathrm{Li}_2(-3),\mathrm{Li}_2(-5),\ldots\}$ 代数独立。也可以混合符号，例如 $\{\pi,G,\mathrm{Li}_2(2),\mathrm{Li}_2(-3),\mathrm{Li}_2(5),\mathrm{Li}_2(-7),\ldots\}$。

### 定理 B（每个素数独立任选对数或某一支）

对每个素数 $p$，任意选取下列三项之一：
$$
\log(\varepsilon_p\,p)\ \text{（主值）},\qquad \mathrm{Li}_2^{(0)}(\varepsilon_p\,p),\qquad \mathrm{Li}_2^{(1)}(\varepsilon_p\,p),
$$
其中 $\varepsilon_p\in\{\pm1\}$ 也任意。记选出的数为 $w_p$。则
$$
\{\pi,G\}\ \cup\ \{w_p : p\ \text{素数}\}
$$
在 $\overline{\mathbb Q}$ 上代数独立。

**证明.** 同样只验证有限 $S$。乘性独立性即定理 A 证明第 2 步；把 L2 的 `kind` 取为：选对数的 $p$ 取 `none`，选 $\mathrm{Li}_2^{(b)}$ 的取 `some b`，即得结论。∎

**例。** $\pi,G,\ \log 2,\ \mathrm{Li}_2(-3),\ \mathrm{Li}_2^{(1)}(5),\ \log 7,\ \mathrm{Li}_2^{(0)}(11),\ldots$ 代数独立。

> 注：对 $\varepsilon_p p<1$ 的情形两支相同；但把它们写成任意支仍是合法的陈述。对 $p\ge2$ 与 $\varepsilon=+1$，两支在 $p$ 处分别给出割线两侧的边界值。

### 定理 C（增广：再并入 `zetaAndL`）

在定理 B 的设定下，记选出的数为 $w_p$。则
$$
\{\pi\}\ \cup\ \{\texttt{zetaAndL}_j : j\}\ \cup\ \{w_p : p\ \text{素数}\}
$$
在 $\overline{\mathbb Q}$ 上代数独立。

**证明.** 同定理 A 的有限化与乘性独立步骤；对有限 $S$ 把 L3 应用于 $z=(z_p)_{p\in S}$ 与同样的 `kind`。∎

按底仓库注释，`zetaAndL` 含 $\zeta(3)$、其余 Hoffman 多重 ζ 生成元、所有非平凡本原 Dirichlet $L$-值，并含 $G=L(2,\chi_{-4})$。因此一个具体特例是：

> **推论 C1.** $\pi,\ \zeta(3),\ G,\ \mathrm{Li}_2(2),\ \mathrm{Li}_2(-3),\ \mathrm{Li}_2(5)$ 在 $\overline{\mathbb Q}$ 上代数独立（任意多个素数、任意支/对数选择同理）。

又如，把 L3 中的 $z_i$ 取为 $i=\sqrt{-1}$ 会退化为已知的 $L(i)$ 等；这里不再展开。

---

## 3. 有理参数对 $\{1/p,-1/p\}$ 的精确秩

记 $L(q)=\mathrm{Li}_2(q)$（$q\in(0,1)$ 时两支相同）。本节把 R1、R2 用到一个具体的有理族上，得到一个新的小定理。

### 定理 D（互反素数对的秩）

设 $p$ 为奇素数。记 $s^{+}=s(1/p)$，$s^{-}=s(-1/p)$（符号向量，取值于 $\mathbb Q^{(\text{素数})^2}$）。

1. 当 $p=3$ 时：
   $$
   s(-1/3)=2\,s(1/3),\qquad \operatorname{rank}_{\mathbb Q}(s(1/3),s(-1/3))=1.
   $$
   此时对任意满足 $\texttt{logField}\subseteq F\subseteq\texttt{pairLogsField}$ 的 $F$，
   $$
   \operatorname{trdeg}_F F\bigl(L(1/3),L(-1/3)\bigr)=1,
   $$
   并且有显式恒等式（实二重对数）
   $$
   \boxed{\ 2\,L(1/3)-L(-1/3)=\frac{\pi^2}{6}-\frac{(\log 3)^2}{2}.\ }
   $$
2. 当 $p>3$ 时：
   $$
   \operatorname{rank}_{\mathbb Q}(s(1/p),s(-1/p))=2.
   $$
   因此
   $$
   \{\pi,G\}\cup\{\log q:q\text{ 素数}\}\cup\{L(1/p),L(-1/p)\}
   $$
   在 $\overline{\mathbb Q}$ 上代数独立；且对任意上述 $F$，
   $$
   \operatorname{trdeg}_F F\bigl(L(1/p),L(-1/p)\bigr)=2 .
   $$

**证明.** 先做赋值计算。对 $q=1/p$：$1-q=(p-1)/p$。对任意素数 $r\ne p$，$v_r(q)=0$ 且 $v_r(1-q)=v_r(p-1)\ge0$；又 $v_p(q)=v_p(1-q)=-1$。于是
$$
s(1/p)_{(r,p)}=v_r(p-1),\qquad s(1/p)_{(p,r)}=-v_r(p-1)\qquad(r\ne p),
$$
其余坐标为零；支撑只在 $r\mid p-1$ 处。对 $q=-1/p$ 同理，用 $1-q=(p+1)/p$ 得
$$
s(-1/p)_{(r,p)}=v_r(p+1),\qquad s(-1/p)_{(p,r)}=-v_r(p+1)\qquad(r\ne p),
$$
支撑只在 $r\mid p+1$ 处；其余坐标为零。

**情形 $p=3$.** $p-1=2$，$p+1=4$。故 $s(1/3)$ 只有 $(2,3):1$、$(3,2):-1$ 两项；$s(-1/3)$ 只有 $(2,3):2$、$(3,2):-2$ 两项。所以 $s(-1/3)=2s(1/3)$，秩为 $1$。由 R2 得超越次数 $1$；由 R1 的线性组合版本（或直接由 `Dilog/Rogers.lean` 的组合判据）得 $2L(1/3)-L(-1/3)\in F$，其实在 `logField` 中。

下面给出显式恒等式的初等证明。用三条标准实二重对数恒等式（见如 Lewin, *Polylogarithms and Associated Functions*）：
$$
\text{(Landen)}\quad L(-x)+L\!\left(\frac{x}{1+x}\right)=-\frac12\log^2(1+x)\qquad (x>0);
$$
$$
\text{(duplication)}\quad L(z)+L(-z)=\frac12 L(z^2)\qquad (|z|\le 1);
$$
$$
L(1/2)=\frac{\pi^2}{12}-\frac12\log^2 2 .
$$
分别取 Landen 的 $x=1/2$ 与 $x=1/3$：
$$
L(-1/2)+L(1/3)=-\frac12\log^2\frac32,\qquad
L(-1/3)+L(1/4)=-\frac12\log^2\frac43 .
$$
在 duplication 中取 $z=1/2$：$L(1/4)=2L(1/2)+2L(-1/2)$。于是
$$
\begin{aligned}
L(-1/3)
&=-\frac12\log^2\frac43-L(1/4)
 =-\frac12\log^2\frac43-2L(1/2)-2L(-1/2)\\
&=-\frac12\log^2\frac43-2L(1/2)+2L(1/3)+\log^2\frac32\\
&=-\frac12\log^2\frac43-\frac{\pi^2}{6}+\log^2 2+\log^2\frac32+2L(1/3).
\end{aligned}
$$
因此
$$
2L(1/3)-L(-1/3)=\frac12\log^2\frac43+\frac{\pi^2}{6}-\log^2 2-\log^2\frac32.
$$
写 $\log\frac43=2\log2-\log3$、$\log\frac32=\log3-\log2$，代入整理得
$$
\frac12(2\log2-\log3)^2+\frac{\pi^2}{6}-(\log2)^2-(\log3-\log2)^2
=\frac{\pi^2}{6}-\frac12(\log3)^2 .
$$
证毕。（这些恒等式在 `scripts/verify.py` 中另以 120 位精度数值核对，见第 4 节。）

**情形 $p>3$.** 设 $\alpha,\beta\in\mathbb Q$ 满足 $\alpha s^{+}+\beta s^{-}=0$。要看 $\alpha=\beta=0$。

*若 $p-1$ 不是 $2$ 的幂*：则 $p-1$ 有奇素因子 $r$。必然 $r\nmid p+1$（否则 $r\mid(p+1)-(p-1)=2$，矛盾于 $r$ 奇）。比较坐标 $(r,p)$：由上面的支撑公式，$s^{+}$ 在此为 $v_r(p-1)\ne0$，$s^{-}$ 在此为 $0$，故 $\alpha=0$。再比较坐标 $(2,p)$：$s^{+}$ 为 $v_2(p-1)$，$s^{-}$ 为 $v_2(p+1)\ge1$（$p$ 奇时 $2\mid p+1$），故 $0+\beta v_2(p+1)=0$，得 $\beta=0$。

*若 $p-1=2^a$ 为 $2$ 的幂*：因为 $p>3$，有 $a\ge2$。此时 $p+1=2^a+2=2(2^{a-1}+1)$，其中 $2^{a-1}+1$ 是大于 $1$ 的奇数，故 $p+1$ 有奇素因子 $r$。该 $r\nmid p-1$（否则 $r\mid2$）。比较坐标 $(r,p)$：$s^{+}$ 为 $0$，$s^{-}$ 为 $v_r(p+1)\ne0$，故 $\beta=0$。再比较坐标 $(2,p)$：$\alpha v_2(p-1)+\beta v_2(p+1)=\alpha\cdot a=0$，得 $\alpha=0$。

两种情形都推出 $\alpha=\beta=0$，即两个符号向量线性无关，秩为 $2$。由 R1 得 $\{1/p,-1/p\}$ 连同 $\{\pi,G\}$ 与全体素数对数代数独立；由 R2 得对任意所述 $F$ 有超越次数 $2$。∎

### 备注

- $p=2$ 不在定理中：$s(1/2)=0$，而 $s(-1/2)\ne0$，故秩为 $1$（$L(1/2)\in\texttt{logField}$，$L(-1/2)$ 在 `pairLogsField` 上超越）。
- 定理 D 中 $p=3$ 的“秩 1”与显式恒等式并非矛盾：两个超越数当然可以差出一个属于 $F$ 的数。
- 数值扫描显示：在既约 $0<q<1$ 且分母 $\le 60$ 的所有 $q$ 中，$\{s(q),s(-q)\}$ 秩为 $1$ 的只有 $q=1/2$ 和 $q=1/3$；其余全部秩 $2$（见 `results/rank_table.md`）。是否对一切 $q$ 只有这两个例外，我们留作问题，不主张一般定理。
- 当 $F=\texttt{pairLogsField}$（含 $G$）时，定理 D(2) 说的是 $\{L(1/p),L(-1/p)\}$ 在 $\overline{\mathbb Q}(\pi,G,\log p:p\text{ 素数})$ 上代数独立；而更强的“连同 $\pi,G$、全体素数对数在 $\overline{\mathbb Q}$ 上代数独立”也同时成立。

---

## 4. 可复核的证书与数值检查

本仓库的 `scripts/` 提供两个可运行脚本（仅依赖 Python 3 + `sympy` + `mpmath`）：

1. **`scripts/symbol_rank.py`** —— 底仓库 `vp`、`commCoeff`、`liSymbol` 的精确有理数复刻；`symbol_rank(qs)` 用 Fraction 上的高斯消元计算符号秩。
2. **`scripts/verify.py`** —— 运行并写出 `results/rank_table.json`、`results/rank_table.md`、`results/verify_log.txt`。本次运行（2026-12-29）全部通过，摘要如下：

| 检查 | 结果 |
|---|---|
| `liSymbol(q)=0 ⇔ q∈{0,1,-1,1/2,2}`，在 1,890 个有理数上 | 全部符合 |
| 奇素数 $3\le p<200$ 的 `rank{s(1/p),s(-1/p)}` | 仅 $p=3$ 为 1，其余全部为 2 |
| `s(-1/3) = 2 s(1/3)` 精确向量恒等式 | 成立 |
| 既约 $0<q<1$、分母 $\le 60$ 的 `rank{s(q),s(-q)}` | 秩 1 仅 $q=1/2,1/3$；其余 2 |
| 恒等式 $2L(1/3)-L(-1/3)=\pi^2/6-\frac12\log^2 3$（120 位） | 差为 0 |
| 证明中三条 Landen/duplication/$L(1/2)$ 恒等式（120 位） | 差 $<10^{-100}$ |
| `mpmath.polylog(2,2)` 与底仓库 `li2 2 = π²/4 − iπ log 2` | 符号约定一致 |
| PSLQ（dps=120，maxcoeff $10^6$）对 5 个实值族 | 均未发现整数关系（感性旁证） |

`results/rank_table.md` 给出了按 $p$ 的完整秩表、例子族的秩、以及 PSLQ 抽查表。

> 说明：符号秩的计算是精确的；数值恒等式核对到 120 位只是对显式公式的检查，不是对超越性结论的证明。

---

## 5. 与底仓库其它结果的关系

底仓库 README 只列了 T1–T4（代数点的超越性分类、$\pi$ 与 $\mathrm{Li}_2(z)$ 独立性分类、素数对数的联合独立、$\pi$ 与 $G$ 独立），但 `Li2Project/Main.lean` 导入了更强的结果，包括：

- `independent_dilogs` / `independent_logOrDilog`（本笔记定理 A–C 的引擎）；
- `primeLips_independent`、`zetaAndL_with_primeLips`（`Dilog/PrimeLips.lean:71`：`zetaAndL` 加上**所有素数**的两个边界值整体代数独立）；
- `zetaAndL_independent`、`zetaAndL_with_symbols_iff`（`Dilog/MixedFamily.lean`）；
- `rational_trdeg`/`rational_trdeg_finite`（本笔记定理 D 的引擎）。

因此本笔记是一份**推论包**：它没有新增 Lean 证明，而是把底仓库已被机器检验、却未在 README 中显式陈述的强定理，转成若干可引用的显式新结论，并给出一类（素数对 $\{1/p,-1/p\}$）的完整新计算与一个初等恒等式。

---

## 6. 参考文献

1. siqiliu-tsinghua, *Li2Transcendental*, GitHub, commit `9b1b8681fc28c2817712f312f75ec0d5346491e8` (2026-12-16). <https://github.com/siqiliu-tsinghua/Li2Transcendental>
2. 该仓库中的 Lean 源文件（本笔记所引）：
   - `Li2Project/Dilog/Multiplicative.lean`：`independent_logOrDilog`（16-23）、`independent_dilogs`（25-29）
   - `Li2Project/Dilog/MixedFamily.lean`：`zetaAndL`（19-22）、`zetaAndL_with_logOrDilog`（73-85）
   - `Li2Project/Dilog/Rank.lean`：`independent_iff_symbols`（37-41）、`rational_trdeg_finite`（74-77）
   - `Li2Project/Dilog/PrimeLips.lean`：`zetaAndL_with_primeLips`（71）
   - `Li2Project/Dilog/SymbolZero.lean`：`ratValue_transcendental_iff`（72）、`ratValue_mem_iff`（85）
   - `Li2Project/Algebra/LogList.lean`：`MultiplicativelyIndependent`（19-21）
   - `Li2Project/Analysis/Basic.lean`：`li2`（22）、`upper`（29）
   - `Li2Project/Arithmetic/OddPrime.lean`：`commCoeff`（16-17）
   - `Li2Project/Arithmetic/Symbol.lean`：`liSymbol`（21-22）
   - `Li2Project/Arithmetic/SymbolZero.lean`：`liSymbol_eq_zero_iff`（29-31）
3. L. Lewin, *Polylogarithms and Associated Functions*, North-Holland, 1981（Landen 与 duplication 恒等式）。
4. OpenAI, *Monodromy and algebraic relations among periods*, 预印本, 2026-12-11（底仓库的几何/周期输入，其中程序验证链所依赖）。

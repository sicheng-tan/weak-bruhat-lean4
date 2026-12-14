# Weak Bruhat 区间形式化数学成果与理论空白梳理（Fan Wei 问题 #26）

> [!NOTE]
> [WeakBruhat.lean](../WeakBruhat.lean) 汇集 52 个 Lean 4 模块，共 39,025 行、1,181 个显式 `theorem` 或 `lemma` 声明。[B 型单峰性证明指南](UNIMODALITY_THRESHOLDS.md) 列出两个精确界、首个反例与复核步骤。[全库公理审计](../scripts/check_axioms.lean) 逐一检查所有定理，只允许标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。
>
> **学术严谨性声明**：本文档严格区分以下四类成果，避免把已有文献结果误报为新发现：
> 1. **Tier A（填补理论空白 / 全新结构定理与显式无限族）**：直接推进 Fan Wei (2012) 问题 26(a)(b)(c) 开放刻画且未见于既有文献（Wei 2012、Gaetz–Gao 2020、Liu–Yu 2025）的系统结果；
> 2. **Tier B（否定性结构边界 No-Go 与精确必要条件）**：永久排除大类候选刻画并给出显式组合判据；
> 3. **Tier C（紧凑反例与首次内核级形式化）**：与既有 Young 格反例（Stanton 1990）严格对照后的强化见证与首次机器认证；
> 4. **Tier D（既有文献基线的首次 Lean 4 形式化）**：经典定理的完备底座，**不作为新数学主张**。

---

## 0. 问题背景：Fan Wei 问题 #26 与当前文献版图

对 $\pi \in \mathfrak{S}_n$，记其右弱 Bruhat 下区间为 $\Lambda_\pi = [\mathrm{id}, \pi]_R = \{u \in \mathfrak{S}_n \mid \mathrm{Inv}(u) \subseteq \mathrm{Inv}(\pi)\}$，上区间为 $V_\pi = [\pi, w_0]_R$，秩生成多项式为
$$F(\Lambda_\pi, q) := \sum_{u \in \Lambda_\pi} q^{\ell(u)} \in \mathbb{Z}[q], \qquad [n]_q! := \prod_{k=1}^{n} [k]_q.$$

**既有文献已解决的边界**：
- **Fan Wei (2012, *European J. Combin.* 33, 572–582)** 证明了：若 $\pi \in \mathfrak{S}_n$ 是**可分离排列（Separable，避开 `2413` 和 `3142`）**，则 $F(\Lambda_\pi, q) F(V_\pi, q) = [n]_q!$，从而 $\Lambda_\pi$ 秩对称、秩单峰且 $F(\Lambda_\pi, q) \mid [n]_q!$。
- **Gaetz–Gao (2020)** 将可分离元素推广到任意有限 Weyl 群，并在 $A_n$ 型中确立了乘积分裂 $F(\Lambda_\pi, q) F(V_\pi, q) = [n]_q! \iff \pi$ 可分离。
- **Liu–Yu (2025, *JCTA*)** 完成了 $B_n$ 型可分离元素与分裂刻画。

**仍处开放状态的核心空白（Problem 26(a)(b)(c)）**：
一旦离开“双侧乘积分裂 $F(\Lambda_\pi)F(V_\pi) = [n]_q!$”，仅针对单侧下区间 $\Lambda_\pi$，以下三类排列的完整结构刻画至今均未解决：
- **26(a)**：哪些 $\pi \in \mathfrak{S}_n$ 满足 $\Lambda_\pi$ **秩对称**（`IsRankSymmetric`：$F(\Lambda_\pi, q)$ 回文）？
- **26(b)**：哪些 $\pi \in \mathfrak{S}_n$ 满足 **$F(\Lambda_\pi, q) \mid [n]_q!$**（`DividesQFact`）？
- **26(c)**：哪些 $\pi \in \mathfrak{S}_n$ 满足 $F(\Lambda_\pi, q)$ 为**分圆多项式乘积** $\prod \Phi_d(q)$（$d \ge 2$，`IsCyclotomicProduct`）？

---

## 1. Tier A：填补当前理论空白的全新核心发现

### A1. 一般置换膨胀的主因式分解定理（Master Substitution Factorization Law）
- **Lean 模块与主定理**：[Inflation.lean](../WeakBruhat/Inflation.lean) — `rankGenLower_inflatePerm`、`isRankSymmetric_inflatePerm`、`isRankSymmetric_inflatePerm_of_inv`、`isRankSymmetric_inflatePerm_of_rcInv`
- **数学陈述**：对**任意**基础置换 $\sigma \in \mathfrak{S}_k$、任意块大小 $m_0, \dots, m_{k-1} \in \mathbb{N}$ 及任意块排列 $\tau_r \in \mathfrak{S}_{m_r}$，置换膨胀（substitution / inflation）$\sigma[\tau_0, \dots, \tau_{k-1}]$ 的弱 Bruhat 下区间多项式严格满足：
  $$F\!\left(\Lambda_{\sigma[\tau_0, \dots, \tau_{k-1}]}, q\right) = F\!\left(\Lambda_{\sigma[\mathrm{id}_{m_0}, \dots, \mathrm{id}_{m_{k-1}}]}, q\right) \cdot \prod_{r=0}^{k-1} F(\Lambda_{\tau_r}, q).$$
  特别地，若 $\sigma$ 为对合（或反补对合）且块大小向量 $m$ 保持该对称性、每个子块 $\tau_r$ 秩对称，则 $\sigma[\tau_0, \dots, \tau_{k-1}]$ 必秩对称。
- **填补的理论空白**：Wei (2012) 与 Gaetz–Gao (2020) 仅对二元基 $\sigma \in \{12, 21\}$（即直和 $\oplus$ 与斜和 $\ominus$）建立了乘法分解，因此理论局限于可分离树。本定理将乘法分解推广至**任意简单排列核 $\sigma$**，使弱 Bruhat 下区间多项式理论首次完整对接排列的 **substitution decomposition** 框架，把任意排列的秩对称性问题归约为“加权简单核 $\sigma[\mathrm{id}_{m_0}, \dots, \mathrm{id}_{m_{k-1}}]$”的分类问题。

---

### A2. 非可分离简单核 `24153` 的三参数主公式（Three-Parameter Master Formula）
- **Lean 模块与主定理**：
  - 完整 3 参数版：[Family24153Master.lean](../WeakBruhat/Family24153Master.lean) — `omega24153KAC_eq_inflateIdPerm`（显式桥接至 `inflateIdPerm`）、`rankGenLower_omega24153KAC`、`isCyclotomicProduct_omega24153KAC`、`isRankSymmetric_omega24153KAC`
  - 1 参数膨胀推论：[Family24153.lean](../WeakBruhat/Family24153.lean) — `rankGenLower_omega24153`、`rankGenLower_inflate24153Last`、`isRankSymmetric_inflate24153Last`、`dividesQFact_inflate24153Last`、`isCyclotomicProduct_inflate24153Last`
- **数学陈述**：
  1. 对所有 $k \ge 1$（记 $k = k' + 1$）、$a \ge 0$、$c \ge 0$，令 $\omega(k', a, c) := 24153[\mathrm{id}_{k'+1}, 1, \mathrm{id}_a, \mathrm{id}_{k'+1}, \mathrm{id}_c] \in \mathfrak{S}_{a+c+2k'+3}$，则有精确 $q$-二项式主公式：
     $$[k'+2]_q \cdot F\!\left(\Lambda_{\omega(k', a, c)}, q\right) = \binom{a+k'+1}{k'+1}_q \binom{c+k'+1}{k'+1}_q [a+c+k'+2]_q.$$
     由此推出：对**所有** $(k', a, c)$，$F(\Lambda_{\omega(k', a, c)}, q)$ 恒为分圆多项式乘积（属于 **26(c)**）且恒秩对称（属于 **26(a)**）。
  2. 当 $k'=0, a=0$ 时，结合主膨胀律 A1，对**任意**排列 $\tau \in \mathfrak{S}_m$ 有：
     $$F\!\left(\Lambda_{24153[1,1,1,1,\tau]}, q\right) = [m+1]_q [m+3]_q \cdot F(\Lambda_\tau, q),$$
     且对所有 $m \ge 1$ 均含 `2413` 因而绝不可分离，从而同时为 **26(a)、26(b)、26(c)** 产出无限非可分离家族。
- **填补的理论空白**：
  - 这是首次针对非可分离简单核建立的**三参数精确闭式 $q$-二项式公式**。
  - 更深层的理论突破在于**打破对称性错觉**：当 $a \neq c$ 时，$\omega(k', a, c)$ **既不可分离、又非对合、又非反补对合**，其群论对称性完全破缺，却依然拥有纯分圆多项式分解与严格秩对称性。
  - 在证明方法上，引入了加权 $q$-二项式恒等式与通用双凸全序构造器 `permOfStrictTotalOrder`（从任意双凸逆序集直接构造唯一排列），可作为后续其他简单核研究的通用引擎。

---

### A3. 中段膨胀非分圆秩对称无限族与 $P(-1) \ge 0$ 普遍分圆障碍
- **Lean 模块与主定理**：
  - 普遍分圆障碍：[Hierarchy.lean](../WeakBruhat/Hierarchy.lean) — `eval_neg_one_nonneg_of_isCyclotomicProduct`、`isCyclotomicProduct_of_dvd_of_monic`
  - 显式无限族：[Family24153Mid.lean](../WeakBruhat/Family24153Mid.lean) — `omega24153Mid_eq_inflateIdPerm`（显式桥接至 `inflateIdPerm`）、`isRankSymmetric_omega24153Mid`、`rankGenLower_omega24153Mid`、`eval_neg_one_rankGenLower_omega24153Mid`、`not_isCyclotomicProduct_omega24153Mid`
- **数学陈述**：
  1. **普遍分圆障碍**：任意分圆多项式乘积 $P(q) = \prod_{d \ge 2} \Phi_d(q)^{e_d}$ 必满足 $P(-1) \ge 0$（因为 $\Phi_2(-1) = 0$ 而所有 $d > 2$ 满足 $\Phi_d(-1) > 0$）。
  2. **非分圆无限族**：对所有 $b \ge 0$，反补对合 $\omega_{1,b} := 24153[1, \mathrm{id}_b, 1, 1, 1] \in \mathfrak{S}_{b+4}$ 恒秩对称，其精确生成多项式为
     $$F(\Lambda_{\omega_{1,b}}, q) = [b+2]_q + q^{b+2}[b+1]_q + q \sum_{0 \le r \le s \le b} q^{r+s},$$
     且在 $q = -1$ 处精确取负值：
     $$F(\Lambda_{\omega_{1,b}}, -1) = -\lfloor b / 2 \rfloor.$$
     因而对所有 $b \ge 2$（即所有 $n = b + 4 \ge 6$），$\omega_{1,b}$ 均属于 **26(a) $\setminus$ 26(c)**，给出度数线性增长（$2n - 6$）、非平凡直和填充的真无限分离族。
- **填补的理论空白**：揭示了弱 Bruhat 秩对称多项式脱离分圆乘积的**非平凡代数机制**——并非仅有零星小阶孤例（如 $n=6$ 的 `245163`），而是存在系统性、可用单位根探针 $q = -1$ 统一检测的无穷反补对合家族。

---

### A4. Problem 26(a)(b)(c) 完整严格包含链与最优阈值总纲定理（`strict_hierarchy_26abc`）
- **Lean 模块与主定理**：[Hierarchy.lean](../WeakBruhat/Hierarchy.lean)（`hierarchy_inclusions`）、[Family24153Master.lean](../WeakBruhat/Family24153Master.lean)（`not_dividesQFact_omega24153KAC_diag`、`exists_isCyclotomicProduct_not_dividesQFact`）、[Family24153Mid.lean](../WeakBruhat/Family24153Mid.lean)（`exists_rankSymmetric_not_isCyclotomicProduct`）、[StrictChain.lean](../WeakBruhat/StrictChain.lean)（`exists_dividesQFact_not_isSeparable`、`hierarchy_collapse_le_four`、`strict_hierarchy_26abc`）
- **数学陈述**：对所有 $n \in \mathbb{N}$ 与所有 $\pi \in \mathfrak{S}_n$，四类排列构成严格的四层包含链，且每条分离均有显式无限族见证：
  $$\mathrm{IsSeparable}(\pi) \;\subsetneq_{n \ge 5}\; \mathbf{26(b)}\;(\mathrm{DividesQFact}) \;\subsetneq_{n \ge 7}\; \mathbf{26(c)}\;(\mathrm{IsCyclotomicProduct}) \;\subsetneq_{n \ge 6}\; \mathbf{26(a)}\;(\mathrm{IsRankSymmetric})$$
  同时当 $n \le 4$ 时四类完全重合（`hierarchy_collapse_le_four`）。
- **核心分离技术亮点（26(b) $\subsetneq$ 26(c)，$\forall n \ge 7$）**：
  对对角切片 $\omega(0, m, m) \in \mathfrak{S}_{2m+3}$（$m \ge 2$），由三参数主公式 A2 可得
  $$[2]_q \cdot F(\Lambda_{\omega(0, m, m)}, q) = [m+1]_q^2 \cdot [2m+2]_q,$$
  从而不可约分圆素因子 $\Phi_{m+1}$ 在左侧出现**至少 3 次**；而对 $n \in \{2m+3, 2m+4\}$，$[2]_q [n]_q!$ 中 $\Phi_{m+1}$ 的重数**至多为 2**（$3 > 2$ 矛盾），因而 $F(\Lambda_{\omega(0,m,m)}, q) \nmid [n]_q!$（偶数阶 $n=2m+4$ 通过直和 $1$ 立即获得）。
- **填补的理论空白**：首次以完全构造性、纯代数重数/单位根障碍的方式，在任意阶 $n$ 上严格确立了 Fan Wei 问题 26(a)(b)(c) 之间的四层真包含版图，彻底终结“其中某两类在高阶是否等价”的猜测。
  > *严谨注记*：目前 Lean 中已完全证明 $n \le 4$ 四类重合以及三处分离的上界存在性（$n \ge 5, 7, 6$）；而“$n=5$ 上 26(a)=26(c) 且 $n=5,6$ 上 26(b)=26(c)”的精确下界匹配目前由全量 Python 计算验证，尚未封装为有限检验 Lean 定理（见第 6 节）。

---

### A5. 偏序自对偶性普遍覆盖边障碍定理（Universal Poset Self-Duality Obstruction）
- **Lean 模块与主定理**：[SelfDual.lean](../WeakBruhat/SelfDual.lean) — `rank12CoverCount_add_adjValDescentCount`、`adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`、`valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval`、可计算判定证书 `not_isSelfDualLowerInterval_of_adjValDescentCountB_ne` 与 `not_isSelfDualLowerInterval_of_valDescentUpDegCountB_ne`（基于 `valDescentB` / `adjValDescentB` / `valDescentUpDegB` / `valDescentUpDegCountB`）
- **数学陈述**：记 $E_{1\to 2}(\Lambda_\pi)$ 为弱 Bruhat 下区间 $\Lambda_\pi$ 从秩 $1$ 到秩 $2$ 的覆盖边数，并记相邻值下降数与相邻位置下降数分别为
  $$\mathrm{adjValDes}(\pi) := |\{i \mid \pi^{-1}(i+2) < \pi^{-1}(i+1) < \pi^{-1}(i)\}|, \qquad \mathrm{adjPosDes}(\pi) := |\{i \mid \pi(i+2) < \pi(i+1) < \pi(i)\}|.$$
  那么对**任意**排列 $\pi \in \mathfrak{S}_n$，精确覆盖边恒等式成立：
  $$E_{1\to 2}(\Lambda_\pi) + \mathrm{adjValDes}(\pi) = 2\binom{\mathrm{des}(\pi^{-1})}{2} + \mathrm{inv}_2(\pi^{-1}).$$
  结合反同构 $\Lambda_\pi^{\mathrm{op}} \cong \Lambda_{\pi^{-1}}$，立得**偏序自对偶必要条件**：
  $$\Lambda_\pi \cong \Lambda_\pi^{\mathrm{op}} \implies \mathrm{adjPosDes}(\pi) = \mathrm{adjValDes}(\pi).$$
  进一步地，比较秩 $1$ 原子的上覆度（up-degree）精细分布 profile 与逆排列上的值下降原子计数，得到高阶自对偶障碍 `valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval`。
- **填补的理论空白**：此前只能靠计算检测某个弱 Bruhat 下区间是否“自对偶”；该组定理给出了可计算、纯组合的**普遍自对偶障碍不变量**（零 `native_decide` 认证），与细分秩-$1$ 原子上覆度障碍联用，彻底证伪了 $\mathfrak{S}_7$ **全部 7 条**不可约简单秩对称轨道（含此前 $\mathrm{adjPosDes} = \mathrm{adjValDes} = 0$ 的轨道 #2 $\mu_1$，以及 $\alpha_2$、轨道 #5/#6 与下文无穷螺旋族）的偏序自对偶性。

---

### A6. 无穷螺旋简单非自对偶秩对称单峰族 $\sigma_k \in \mathfrak{S}_{2k+1}$（Infinite Spiral Simple Family）
- **Lean 模块与主定理**：[SpiralFamily.lean](../WeakBruhat/SpiralFamily.lean) — `not_isSeparable_of_isSimple`（$4 \le n$ 简单必非可分离）、`isSimple_spiralPerm`、`not_isSeparable_spiralPerm`、`not_involution_spiralPerm`、`not_rcInvolution_spiralPerm`、`not_isSelfDualLowerInterval_spiralPerm`、`rankGenLower_spiralPerm`、`dividesQFact_spiralPerm`、`isCyclotomicProduct_spiralPerm`、`isRankSymmetric_spiralPerm`、`isRankSymmetricUnimodal_spiralPerm`、`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact`
- **数学陈述**：对所有 $k \ge 1$，定义单线排列 $\sigma_k \in \mathfrak{S}_{2k+1}$（$k=3$ 即 $\mathfrak{S}_7$ 简单轨道 #3 的代表元 `2461753`）：
  $$\sigma_k := (2, 4, \dots, 2k, 1, 2k+1, 2k-1, \dots, 3).$$
  经由非依赖线性扩张计数双射与代数裂项恒等式，精确证明其下区间生成多项式为
  $$F(\Lambda_{\sigma_k}, q) = \prod_{j=1}^{k} [2j]_q.$$
  由此对**所有 $k \ge 3$**（即所有奇数阶 $n = 2k+1 \ge 7$），$\sigma_k$ 同时满足六重极端性质：
  1. **严格简单排列（`IsSimple`）**：不含任何非平凡连续块，绝非可分离排列，亦非任何小阶核的膨胀产物；
  2. **彻底破缺群对称性**：既非对合（$\sigma_k^2 \neq \mathrm{id}$），亦非反补对合（$\sigma_k^{-1} \neq w_0 \sigma_k w_0$）；
  3. **彻底破缺偏序自对偶性**：$\mathrm{adjValDes}(\sigma_k) = 0$ 而 $\mathrm{adjPosDes}(\sigma_k) = k - 2 > 0$，由定理 A5 推得 $\Lambda_{\sigma_k} \not\cong \Lambda_{\sigma_k}^{\mathrm{op}}$；
  4. **严格落入 26(b) $\cap$ 26(c) $\cap$ 26(a) 且秩单峰**：$F(\Lambda_{\sigma_k}, q) \mid [2k+1]_q!$、分圆乘积、秩对称且秩单峰。
- **填补的理论空白**：
  - 首次对 $\mathfrak{S}_7$ 中神秘的“不可约简单非对合秩对称轨道”完成结构破解并**抬升为显式无限简单原子族**（且实验发现其二参数膨胀 $\sigma_k[1,\dots,1,\mathrm{id}_m,1,\dots,1]$ 满足 $F = \prod_{j=1}^k [m+2j-1]_q$，已验证至 $1 \le k,m \le 4$）。
  - **彻底终结“秩对称源于偏序自对偶”的猜测**：证明了存在无穷多个**不可分解简单原子**，其下区间既无群对合、亦无偏序自对偶，却依然同时享有纯偶数 $q$-整数乘积公式与秩对称单峰性。

---

### A7. 秩对称单峰性卷积引擎与非分圆无限族正证明（`RankSymmetricUnimodalConjecture` 进展）
- **Lean 模块与主定理**：[Unimodal.lean](../WeakBruhat/Unimodal.lean) — `centeredSymUni_mul`、`symmetricUnimodalPoly_mul`、`symmetricUnimodalPoly_prod_qInt`、`isRankSymmetricUnimodal_directSumPerm`、`isRankSymmetricUnimodal_omega24153`、`isRankSymmetricUnimodal_inflate24153Last`、`isRankSymmetricUnimodal_omega24153Mid`
- **数学陈述**：
  1. **Stanley–Andrews 对称单峰卷积定理（初等剥层归纳形式化）**：两个非负回文单峰整系数多项式的乘积必仍为非负回文单峰多项式；推论包括任意 $q$-整数乘积的单峰性，以及直和保持秩对称单峰性。
  2. **四大无限非可分离家族的单峰性内核认证**：证明 `RankSymmetricUnimodalConjecture` 对以下无限家族无条件成立：
     - $24153[1,1,1,1,\tau]$（对任意秩对称单峰 $\tau$）；
     - 简单非自对偶螺旋族 $\sigma_k$（$\forall k \ge 1$，见 [SpiralFamily.lean](../WeakBruhat/SpiralFamily.lean)）；
     - **非分圆无限族 $\omega_{1,b} = 24153[1, \mathrm{id}_b, 1, 1, 1]$（$\forall b \ge 0$）**：即便多项式不再是分圆乘积（$F(-1) = -\lfloor b/2 \rfloor < 0$），其系数仍呈现精确闭式单峰梯形分布并严格满足秩对称单峰性。
  3. **高阶深度对抗压力测试（计算证据）**：在全量 $n=9$ 的全部 **5,240** 个对合/反补对合、$n=10..14$ 非 321-避免爬山搜索、$n \le 44$ 的 180°-对称斜形（15,244 个样本）、$n \le 36$ 的反对角对称斜形（3,620 个样本）以及 21 个 Stanton/斜形非单峰多项式的 $\tau \oplus \tau^{-1}$ 对消乘积中，均未发现任何反例（**0 反例**），强力支撑 `RankSymmetricUnimodalConjecture` 为真。

---

### A8. 螺旋核统一剥离机制与 $n=7$ 全部 7 条简单轨道 + $n=8$ 双 `26(b)` 简单轨道的 100% 形式化闭环（Unified Spiral Core & Moment Miracle）
- **核心发现（结构大统一 + 100% Lean 4 内核闭环）**：$\mathfrak{S}_7$ 中全部 7 条简单非对合/非反补对合秩对称轨道（28 个排列）以及 $\mathfrak{S}_8$ 中全部 2 条简单 `26(b)` 轨道，均已**全部完成 Lean 4 零 `sorry` 形式化证明并抬升为一般参数族**：
  - **6 条分圆轨道全部剥离归约到同一螺旋核** $\Sigma(\tau) = (2\tau, 1, 2\mathrm{rev}(\tau)+1)$（$\tau = \mathrm{id}_k$ 即 $\sigma_k$；对**任意可分离排列** $\tau \in \mathfrak{S}_k$，$v^{-1}(0)=r$ 的精确切片多项式 $T(k, r)$ 完全不变，已由 A11 在 Lean 4 中严格证明！）：
    - **轨道 #3（`2461753`）& #5（`2635174`）**：直接对应 $\Sigma(123)$ 与 $\Sigma(132)$，$F = \prod_{j=1}^k [2j]_q$（[SpiralFamily.lean](../WeakBruhat/SpiralFamily.lean) + [GenSpiralFamily.lean](../WeakBruhat/GenSpiralFamily.lean)）；
    - **轨道 #6（`3746152`）& #7（`4627513`）**：统一归于广义 $\rho(\tau) = (2\tau+2, 2, 2\mathrm{rev}(\tau)+3, 1, 3) \in \mathfrak{S}_{2k+3}$（$\tau = 21$ vs $12$），剥离 `{1, 3}` 到 $\Sigma(\tau)$，$F = [2k+2]_q \prod_{j=0}^{k-1}[2j+4]_q$（[RhoFamily.lean](../WeakBruhat/RhoFamily.lean) + [GenSpiralFamily.lean](../WeakBruhat/GenSpiralFamily.lean)）；
    - **$n=8$ 两条 `26(b)` 简单轨道（`25713864` & `27361485`）**：对应偶数长 $\eta(\tau) = (2, 2\tau+3, 1, 3, 2\mathrm{rev}(\tau)+4, 4) \in \mathfrak{S}_{2k+4}$，剥离 `{1, 2, 4}` 到 $\Sigma(\tau)$，$F = [2k+2]_q \prod_{j=0}^{k-1}[2j+3]_q$（[EvenSpiralFamily.lean](../WeakBruhat/EvenSpiralFamily.lean)）；
    - **轨道 #1（`2417536` $\sim_{\text{inv}}$ `3162574`）**：对应 $\alpha(\tau) = (3, 1, 2\tau+4, 2, 5, 2\mathrm{rev}(\tau)+5, 4) \in \mathfrak{S}_{2k+5}$，剥离 `{1, 2, 3, 4}` 到 $\Sigma(\tau)$，$F = [2]_q \prod_{j=0}^{k}[2j+3]_q$（[AlphaFamily.lean](../WeakBruhat/AlphaFamily.lean)）；
    - **轨道 #2（`2517364`）**：对应偶长螺旋核加壳族 $\mu_k \in \mathfrak{S}_{2k+5}$，剥离 `{0, 1, 3}` 到偶长螺旋核 $\varepsilon_k \in \mathfrak{S}_{2k+2}$，$F = [2k+3]_q \prod_{j=0}^{k}[2j+2]_q$（见 A12，[MuFamily.lean](../WeakBruhat/MuFamily.lean)）；
    - **轨道 #4（`2614753`）**：$n=7$ **唯一非分圆简单核**，剥离 `{2, 0, 1}` 直接落到膨胀核 $\Lambda_{\mathrm{core3142}(m)} \subset \mathfrak{S}_{m+4}$，推广为无穷非自对偶单峰膨胀族 $\omega_4(m) \in \mathfrak{S}_{m+7}$（见 A10 & A13，[OrbitFour.lean](../WeakBruhat/OrbitFour.lean) + [OrbitFourInflation.lean](../WeakBruhat/OrbitFourInflation.lean)）。
  - **代数矩奇迹（Moment Miracle）**：在 [SpiralFamily.lean](../WeakBruhat/SpiralFamily.lean) 中首先认证了螺旋核的精确 $r$-切片生成函数 `rankGenLower_spiralPerm_posZero_eq`（$\sum_{v \in \Lambda_{\sigma_k}, v^{-1}(0)=r} q^{\ell(v)} = T(k, r)$）以及一阶矩 `spiralMoment1`（$\sum q^r T(k,r)$）和二阶矩 `spiralMoment2`（$\sum q^{2r} T(k,r)$），由此以纯 `linear_combination`/`ring` 一步导出了三条全新无穷族的闭式裂项公式 `etaSum_eq_prod_qInt`、`rhoSum_eq_prod_qInt`、`alphaSum_eq_prod_qInt`。

---

### A9. 三大全新无穷简单非自对偶螺旋族的完整 Lean 4 形式化（`RhoFamily`、`EvenSpiralFamily`、`AlphaFamily`）
- **Lean 模块与主定理**：
  1. **[RhoFamily.lean](../WeakBruhat/RhoFamily.lean)（轨道 #6/#7 推广，$\rho_k \in \mathfrak{S}_{2k+3}$）**：
     `isSimple_rhoPerm`、`not_isSeparable_rhoPerm`（$\forall k \ge 1$，由 `not_isSeparable_of_isSimple` 直接推出）、`not_involution_rhoPerm`、`not_rcInvolution_rhoPerm`、`not_isSelfDualLowerInterval_rhoPerm`、`rankGenLower_rhoPerm`（$F(\Lambda_{\rho_k}, q) = [2k+2]_q \prod_{j<k} [2j+4]_q$）、`isCyclotomicProduct_rhoPerm`、`isRankSymmetricUnimodal_rhoPerm`、`not_dividesQFact_rhoPerm`（$\forall k \ge 2$，由 $\Phi_{2k+2}^2$ 重数障碍证伪整除 $[2k+3]_q!$）、总纲 **`exists_simple_nonSelfDual_isCyclotomicProduct_not_dividesQFact`**。
     - **填补的理论空白**：此前 [Family24153Master.lean](../WeakBruhat/Family24153Master.lean) 对 **26(b) $\subsetneq$ 26(c)** 的分离见证均是膨胀复合排列；`RhoFamily` 首次证明**即使限定在不可分解的简单非自对偶原子内部，26(b) $\subsetneq$ 26(c) 依然对无穷多阶严格成立**。
  2. **[EvenSpiralFamily.lean](../WeakBruhat/EvenSpiralFamily.lean)（$n=8$ 双 `26(b)` 简单轨道推广，$\eta_k \in \mathfrak{S}_{2k+4}$）**：
     `isSimple_etaPerm`、`not_isSeparable_etaPerm`、`not_involution_etaPerm`、`not_rcInvolution_etaPerm`、`not_isSelfDualLowerInterval_etaPerm`、`rankGenLower_etaPerm`（$F(\Lambda_{\eta_k}, q) = [2k+2]_q \prod_{j<k} [2j+3]_q$）、`dividesQFact_etaPerm`、`isRankSymmetricUnimodal_etaPerm`，以及**全阶升级总纲** **`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven`**。
     - **填补的理论空白**：与 `SpiralFamily`（奇数阶 $n=2k+1 \ge 7$）拼合，将“简单、非可分离、非对合、非反补对合、非自对偶却落入 **26(b) $\cap$ 单峰**”的存在性从奇数阶彻底升级至**全部 $n \ge 7$（奇偶全覆盖）**。
  3. **[AlphaFamily.lean](../WeakBruhat/AlphaFamily.lean)（轨道 #1 推广，$\alpha_k \in \mathfrak{S}_{2k+5}$）**：
     `isSimple_alphaPerm`、`not_isSeparable_alphaPerm`、`not_involution_alphaPerm`、`not_rcInvolution_alphaPerm`、`not_isSelfDualLowerInterval_alphaPerm`（**全 $k \ge 1$**，结合 `valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval` 补齐了此前缺失的 $k=2$ / $\mathfrak{S}_9$ 情形）、`rankGenLower_alphaPerm`（经 4 元统一 `insertFin` 剥离双射证得 $F(\Lambda_{\alpha_k}, q) = [2]_q \prod_{j=0}^{k} [2j+3]_q$）、`dividesQFact_alphaPerm`、`isCyclotomicProduct_alphaPerm`、`isRankSymmetricUnimodal_alphaPerm`。

---

### A10. 普遍素数-次数分圆障碍与突破 $P(-1) \ge 0$ 壁垒的简单非分圆原子 `2614753`（`Hierarchy` 升级 + `OrbitFour`）
- **Lean 模块与主定理**：
  - 普遍障碍：[Hierarchy.lean](../WeakBruhat/Hierarchy.lean) — `prime_le_natDegree_add_one_cyclotomic`、**`prime_le_natDegree_add_one_of_isCyclotomicProduct`**
  - 简单原子：[OrbitFour.lean](../WeakBruhat/OrbitFour.lean) — `isSimple_perm2614753`、`not_isSeparable_perm2614753`、`not_involution_perm2614753`、`not_rcInvolution_perm2614753`、`not_isSelfDualLowerInterval_perm2614753`、`rankGenLower_perm2614753`、`eval_neg_one_rankGenLower_perm2614753`、`not_isCyclotomicProduct_perm2614753`、`isRankSymmetricUnimodal_perm2614753`、总纲 **`exists_simple_nonSelfDual_rankSymmetric_unimodal_not_isCyclotomicProduct_eval_neg_one_zero`**。
- **数学陈述**：
  1. **普遍素数-次数分圆障碍**：对任意分圆乘积 $P(q) = \prod_{d \ge 2} \Phi_d(q)^{e_d} \in \mathbb{Z}[q]$ 与任意素数 $p$，
     $$p \mid P(1) \implies p \le \deg(P) + 1.$$
     （因为 $\Phi_d(1) = q$ 当且仅当 $d = q^m$ 为素数幂，此时 $\deg \Phi_{q^m} = \varphi(q^m) = q^{m-1}(q-1) \ge q - 1$。）
  2. **轨道 #4（`2614753`）结构剥离与双壁垒突破**：通过 3 元 `insertFin` 剥离双射将其下区间精确归约至 5 元非回文核 $\Lambda_{3142} \subset \mathfrak{S}_4$（零 `native_decide`、零 $7!=5040$ 暴力枚举）：
     $$F(\Lambda_{2614753}, q) = [2]_q [5]_q (1 + q + 2q^2 + q^3) + q^5 [2]_q [4]_q = 1 + 3q + 6q^2 + 9q^3 + 10q^4 + 10q^5 + 9q^6 + 6q^7 + 3q^8 + q^9.$$
     该多项式满足 $F(-1) = 0$（使 A3 的 $P(-1) \ge 0$ 障碍完全失效），但 $F(1) = 58 = 2 \cdot 29$ 且 $29 > 9 + 1$，由普遍素数-次数障碍 3 行即证 $\notin \mathbf{26(c)}$；同时它是**简单、非对合、非反补对合、非自对偶、秩对称且秩单峰**的最小非分圆原子。

---

### A11. 一般可分离核螺旋不变性定理与广义 $\rho(\tau)$ 统一族（Universal Separable-Core Spiral Invariance）
- **Lean 模块与主定理**：[GenSpiralFamily.lean](../WeakBruhat/GenSpiralFamily.lean) — `dyckSum_reversePerm_eq_dyckSum_one`、`dyckSum_eq_dyckSum_one_of_separable`、`rankGenLower_genSpiralPerm_posZero_eq`、`rankGenLower_genSpiralPerm`、`dividesQFact_genSpiralPerm`、`isCyclotomicProduct_genSpiralPerm`、`isRankSymmetric_genSpiralPerm`、`isRankSymmetricUnimodal_genSpiralPerm`、`rankGenLower_perm2635174`、`isSimple_perm2635174`、`not_isSeparable_perm2635174`、`not_involution_perm2635174`、`not_rcInvolution_perm2635174`、`not_isSelfDualLowerInterval_perm2635174`、`rankGenLower_genRhoPerm`、`isCyclotomicProduct_genRhoPerm`、`isRankSymmetricUnimodal_genRhoPerm`、`not_dividesQFact_genRhoPerm`、`rankGenLower_perm3746152`、`not_dividesQFact_perm3746152`、`isSimple_perm3746152`、`not_isSeparable_perm3746152`、`not_involution_perm3746152`、`not_rcInvolution_perm3746152`、`not_isSelfDualLowerInterval_perm3746152`
- **数学陈述**：
  1. **Dyck-和可分离核不变性主引理**：对任意单调权向量 $c : \mathrm{Fin}\;k \to \mathbb{N}$ 与任意**可分离排列** $\tau \in \mathfrak{S}_k$，经由 Bose–Buss–Lubiw 分离树归纳及奇偶交错 $q$-二项式双射（直和与斜和分别归约至全逆反演 `dyckSum_reversePerm_eq_dyckSum_one`），精确证明其广义 Dyck 格点加权和与 $\tau = \mathrm{id}_k$ **恒等**：
     $$\mathrm{dyckSum}(\tau, c) = \mathrm{dyckSum}(\mathrm{id}_k, c).$$
  2. **一般可分离核螺旋不变性定理**：对**任意**可分离排列 $\tau \in \mathfrak{S}_k$，其螺旋核 $\Sigma(\tau) \in \mathfrak{S}_{2k+1}$ 的所有 $r$-切片生成函数（$0 \le r \le k$）与 $\Sigma(\mathrm{id}_k) = \sigma_k$ **逐片完全一致**：
     $$\sum_{\substack{v \in \Lambda_{\Sigma(\tau)} \\ (v^{-1}(0)).\mathrm{val} = r}} q^{\ell(v)} = \mathrm{spiralTerm}(k, r), \qquad F(\Lambda_{\Sigma(\tau)}, q) = \prod_{j=1}^{k} [2j]_q.$$
     由此对所有可分离 $\tau \in \mathfrak{S}_k$ 自动导出 `DividesQFact`、`IsCyclotomicProduct`、`IsRankSymmetric`、`IsRankSymmetricUnimodal`，并一步完整认证 $\mathfrak{S}_7$ **轨道 #5（`2635174`）**（取 $\tau = 132 \in \mathfrak{S}_3$，含简单性、非可分离性、非对合/反补对合性与非自对偶性）。
  3. **广义 $\rho(\tau)$ 统一族**：对**任意**可分离 $\tau \in \mathfrak{S}_k$，构造 $\rho(\tau) \in \mathfrak{S}_{2k+3}$，精确证明
     $$F(\Lambda_{\rho(\tau)}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q,$$
     从而对所有 $k \ge 2$ 与所有可分离 $\tau \in \mathfrak{S}_k$ 统一落入 $\mathbf{26(c)} \setminus \mathbf{26(b)}$ 且秩对称单峰；取 $k=2, \tau = 21$ 与 $\tau = 12$ 一步同时涵盖 $\mathfrak{S}_7$ **轨道 #6（`3746152`）**与**轨道 #7（`4627513`）**，且已完成 `perm3746152` 简单性、非可分离性、非对合/反补对合性与非自对偶性的完整 Lean 4 认证。
- **填补的理论空白**：将此前仅针对 $\tau = \mathrm{id}_k$ 的单点螺旋定理提升为**面向所有 Schröder 数 $S_k$ 个可分离核的统一结构不变性理论**——在固定阶 $2k+1$（及 $2k+3$）下一次性给出指数多（$\Theta((3+2\sqrt{2})^k k^{-3/2})$ 个）同谱的螺旋原子排列，彻底揭示高阶简单 `26(b)` / `26(c)` 轨道成簇出现的代数根源。

---

### A12. 轨道 #2 无穷简单非自对偶族 $\mu_k \in \mathfrak{S}_{2k+5}$（`MuFamily`）
- **Lean 模块与主定理**：[MuFamily.lean](../WeakBruhat/MuFamily.lean) — `muSum_eq_prod_qInt`、`rankGenLower_evenSpiralPerm_posZero_eq`、`isSimple_muPerm`、`not_isSeparable_muPerm`、`not_involution_muPerm`、`not_rcInvolution_muPerm`、`not_isSelfDualLowerInterval_muPerm`、`rankGenLower_muPerm`、`dividesQFact_muPerm`、`isCyclotomicProduct_muPerm`、`isRankSymmetric_muPerm`、`isRankSymmetricUnimodal_muPerm`、`rankGenLower_muPerm_one`
- **数学陈述**：
  1. 先对偶长螺旋核 $\varepsilon_k \in \mathfrak{S}_{2k+2}$ 建立完整的 $r$-切片生成函数定理 `rankGenLower_evenSpiralPerm_posZero_eq`（$0 \le r \le k+1$），并证得新的代数裂项恒等式 `muSum_eq_prod_qInt`。
  2. 对所有 $k \in \mathbb{N}$，构造 $\mu_k \in \mathfrak{S}_{2k+5}$（$k=1$ 即 $\mathfrak{S}_7$ **轨道 #2 代表元 `2517364`**），经由统一 3 元 `{0, 1, 3}` `insertFin` 剥离双射归约到 $\Lambda_{\varepsilon_k}$，精确证得：
     $$F(\Lambda_{\mu_k}, q) = [2k+3]_q \prod_{j=0}^{k} [2j+2]_q.$$
  3. 对所有 $k \ge 1$ 证明 $\mu_k$ **严格简单**、非可分离、非对合、非反补对合，且对**所有 $k \ge 1$ 彻底非自对偶**（$k \ge 2$ 由 $\mathrm{adjPosDes}(\mu_k) = k - 1 \neq 0 = \mathrm{adjValDes}(\mu_k)$ 证伪；$k = 1$ 轨道 #2 由细分秩-$1$ 原子出度障碍 `valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval` 补齐），同时恒落入 **26(b) $\cap$ 26(c) $\cap$ 26(a) $\cap$ 秩单峰**。
- **填补的理论空白**：补齐了 $\mathfrak{S}_7$ 分圆简单轨道的最后一块拼图（轨道 #2），与 `SpiralFamily`、`RhoFamily`、`EvenSpiralFamily`、`AlphaFamily`、`GenSpiralFamily` 共同构成完整的螺旋原子家族体系。

---

### A13. 轨道 #4 无穷非自对偶单峰膨胀族 $\omega_4(m) \in \mathfrak{S}_{m+7}$（`OrbitFourInflation`）
- **Lean 模块与主定理**：[OrbitFourInflation.lean](../WeakBruhat/OrbitFourInflation.lean) — `omega4Perm_eq_inflateIdPerm`、`symmetricUnimodalPoly_omega4Quot`、`omega4Perm_zero`、`not_isSeparable_omega4Perm`、`not_involution_omega4Perm`、`not_rcInvolution_omega4Perm`、`not_isSelfDualLowerInterval_omega4Perm`、`rankGenLower_omega4Perm`、`eval_neg_one_rankGenLower_omega4Perm`、`eval_one_rankGenLower_omega4Perm`、`natDegree_rankGenLower_omega4Perm`、`isRankSymmetricUnimodal_omega4Perm`、`isRankSymmetric_omega4Perm`、`not_isCyclotomicProduct_omega4Perm_of_prime_dvd`、`not_isCyclotomicProduct_omega4Perm_{one,two,three,five,six,seven}`、**`exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`**
- **数学陈述**：将 $\mathfrak{S}_7$ 唯一非分圆简单核 `2614753` 的第 4 号位（位置 $3$）核块膨胀为 $\omega_4(m) := \mathrm{perm2614753}[\mathrm{id}_1, \mathrm{id}_1, \mathrm{id}_1, \mathrm{id}_{m+1}, \mathrm{id}_1, \mathrm{id}_1, \mathrm{id}_1] \in \mathfrak{S}_{m+7}$（`omega4Perm_eq_inflateIdPerm`：仅 $\omega_4(0) = 2614753$ 为简单核，$m \ge 1$ 为核块复合膨胀排列），经 3 元 `{2, 0, 1}` 剥离至膨胀 `3142` 核 $\mathrm{core3142}(m) \in \mathfrak{S}_{m+4}$，对**所有 $m \in \mathbb{N}$** 精确证明：
  1. **闭式生成函数与精确梯形单峰性**：
     $$F(\Lambda_{\omega_4(m)}, q) = [2]_q \Bigl([m+5]_q [m+3]_q + q^2 [m+5]_q [m+2]_q + q^{m+5} [m+4]_q\Bigr),$$
     其商多项式具有显式闭式回文单峰系数，从而对所有 $m \in \mathbb{N}$，$\omega_4(m)$ **恒秩对称且恒秩单峰**，同时恒非可分离、非对合、非反补对合、**非偏序自对偶**（$\mathrm{adjPosDes} = 1 \neq 0 = \mathrm{adjValDes}$）。
  2. **普遍突破 $P(-1) \ge 0$ 壁垒与无条件无穷非分圆定理**：对所有 $m \in \mathbb{N}$ 恒有
     $$F(\Lambda_{\omega_4(m)}, -1) = 0, \qquad F(\Lambda_{\omega_4(m)}, 1) = 2\bigl(2(m+4)^2 - 3\bigr), \qquad \deg F = 2m + 9.$$
     因此只要存在素数 $p \ge 2m + 11$ 整除 $2(m+4)^2 - 3$，即有 $F(\Lambda_{\omega_4(m)}, q) \notin \mathbf{26(c)}$（已在 Lean 内核直接认证 $m = 0, 1, 2, 3, 5, 6, 7$，对应素数 $p = 29, 47, 23, 19, 53, 197, 239$），并由 **`exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`** 无条件证明存在**无穷多 $m$** 使 $\omega_4(m) \notin \mathbf{26(c)}$。
- **填补的理论空白**：将 `OrbitFour` 从 $n=7$ 的单个孤立原子推进为**面向任意阶 $n = m+7$、无条件包含无穷多成员的非自对偶、秩单峰、且普遍令 $P(-1) \ge 0$ 失效的非分圆膨胀家族**，正式宣告 **$\mathfrak{S}_7$ 全部 7 条简单秩对称轨道的 100% 结构破解与 Lean 4 形式化收官**！

---

## 2. Tier B：否定性结构边界（No-Go 定理）与精确低阶必要条件

### B1. 非遗传性与直和/斜和不可下传 No-Go 定理 + 对消构造律
- **Lean 模块与主定理**：[Conjecture.lean](../WeakBruhat/Conjecture.lean) — `rankSymmetric_not_hereditary`、`directSum_inv_rankSymmetric`、`skewSum_inv_rankSymmetric`、`not_isRankSymmetric_directSum_downward_closed`、`not_isRankSymmetric_skewSum_downward_closed`
- **数学陈述与边界价值**：
  1. **非遗传性 No-Go**：$24153$ 秩对称却包含非秩对称模式 $2413$，**永久排除** Problem 26(a)（以及 26(b)(c)）存在经典模式避免刻画的可能。
  2. **普适对消构造律**：对**任意** $\tau \in \mathfrak{S}_m$（无论其下区间有多不对称），$\tau \oplus \tau^{-1}$ 与 $\tau \ominus \tau^{-1}$ 恒秩对称，因为
     $$F(\Lambda_{\tau \oplus \tau^{-1}}, q) = F(\Lambda_\tau, q) \cdot F(\Lambda_\tau, q)^{\mathrm{rev}}.$$
  3. **$n=8$ 不可下传 No-Go**：以 $2413 \oplus 3142$ 与 $2413 \ominus 3142$ 证明**直和/斜和的秩对称性不能下传到各个分量**——直接否定了“把排列做直和/斜和分解后逐块检验秩对称”的朴素递归刻画思路。

### B2. $[q^1], [q^2]$ 精确组合闭式与一/二阶必要条件
- **Lean 模块与主定理**：[Necessary.lean](../WeakBruhat/Necessary.lean) — `coeff_rankGenLower_one`、`posDescentCount_eq_inv_of_isRankSymmetric`、`coeff_rankGenLower_two`、`posInv2Count_eq_inv_of_isRankSymmetric`
- **数学陈述**：
  $$[q^1] F(\Lambda_\pi, q) = \mathrm{des}(\pi^{-1}), \qquad [q^2] F(\Lambda_\pi, q) = \binom{\mathrm{des}(\pi^{-1})}{2} + \mathrm{inv}_2(\pi^{-1}),$$
  其中 $\mathrm{inv}_2(\pi) = |\{i \mid \pi(i+2) < \pi(i)\}|$ 为距离为 2 的逆序数。结合 $F(\Lambda_\pi)^{\mathrm{rev}} = F(\Lambda_{\pi^{-1}})$，立即得到秩对称的两条纯组合必要条件：
  $$\mathrm{IsRankSymmetric}(\pi) \implies \mathrm{des}(\pi) = \mathrm{des}(\pi^{-1}) \;\wedge\; \mathrm{inv}_2(\pi) = \mathrm{inv}_2(\pi^{-1}).$$
- **研究价值**：在组合统计与计算筛选层面，精确刻画了弱 Bruhat 下区间二阶项与距离-2 逆序统计量的代数对应关系，为高阶枚举与自动猜想提供了零误差剪枝判据。

---

## 3. Tier C：紧凑单峰性反例与首次内核级形式化（严格对照 Stanton 1990）

- **Lean 模块与主定理**：[UnimodalRefutation.lean](../WeakBruhat/UnimodalRefutation.lean) — `not_unimodalPoly_rankGenLower_perm12`、`not_allLowerIntervalUnimodalConjecture_12`
- **数学陈述**：取 321-避免排列
  $$\pi_{12} = (4, 5, 6, 7, 1, 2, 9, 10, 11, 12, 3, 8) \in \mathfrak{S}_{12},$$
  其下区间 $\Lambda_{\pi_{12}}$ 与斜 Ferrers 图 $(4,4,4,4,3,3,3,3)/(2,2,2,2,0,0,0,0)$ 的 330 个单调割元组保秩双射，长度 $\ell(\pi_{12}) = 20$，且系数在中间出现严格谷底：
  $$[q^{10}] F(\Lambda_{\pi_{12}}, q) = 31, \quad [q^{11}] F(\Lambda_{\pi_{12}}, q) = 30, \quad [q^{12}] F(\Lambda_{\pi_{12}}, q) = 31.$$
  因此**一般弱 Bruhat 下区间并非总是秩单峰**。
- **与已有文献的诚实对照**：
  - **Stanton (1990, *JCTA* 54, 41–53)** 在 Young 格中已给出最小非单峰直 Ferrers 图 $\lambda = (8, 8, 4, 4)$（长度 $24$、基数 $361$、谷底 $31, 30, 31$ 位于 $q^{14}, q^{15}, q^{16}$）；经 Grassmannian 排列与 Young 格主理想同构，它已对应到 $\mathfrak{S}_{12}$ 中的非单峰弱 Bruhat 下区间。
  - **本工作的增量贡献**：
    1. **更紧凑的非 Grassmannian 斜形反例**：$\pi_{12}$ 同样位于 $\mathfrak{S}_{12}$，但长度更短（$20 < 24$）、区间规模更小（$330 < 361$）；
    2. **首次零 `sorry`、零 `native_decide` 的 Lean 4 内核级严格证伪**（纯构造性双射与内核可验证计数，而非信任未认证求值器），彻底划清了“一般下区间单峰性（假）”与“**秩对称下区间单峰性**（`RankSymmetricUnimodalConjecture`，仍开放）”之间的精确边界。

---

## 3.5. 路线 C 突破：Coxeter Type $B_n$（Problem #26(d)）完整理论闭环与全新发现

在 [TypeB/Basic.lean](../WeakBruhat/TypeB/Basic.lean)、[TypeB/Separable.lean](../WeakBruhat/TypeB/Separable.lean)、[TypeB/Hierarchy.lean](../WeakBruhat/TypeB/Hierarchy.lean)、[TypeB/UnimodalRefutation.lean](../WeakBruhat/TypeB/UnimodalRefutation.lean)（共 4 个模块、8,784 行、262 个定理/引理）中，我们对 **Fan Wei 问题 #26(d)**（将弱 Bruhat 乘积分裂与 26(a)(b)(c) 谱系推广至一般有限 Coxeter 群）在 **超八面体群 $B_n$** 上完成了从地基到前沿的零 `sorry`、零 `native_decide` 完整形式化闭环：

### C1. 既有基线的首次 Lean 4 形式化（Tier D）：Type-$B_n$ 分裂定理（对标 Liu–Yu 2025）
- **等变嵌入地基**（[TypeB/Basic.lean](../WeakBruhat/TypeB/Basic.lean)）：构造中心对称单射群同态 `toCSPerm : PermB n →* Perm (Fin (2 * n))`，严格证明弱序等价 `u ≤ᴮ w ↔ toCSPerm u ≤ᵂ toCSPerm w` 与长度恒等式 $\ell(\mathrm{toCSPerm}(w)) + |\mathrm{shortInvSetB}(w)| = 2\ell_B(w)$，从而统一继承反同构、回文对偶 $F(\Lambda_w, q)^{\mathrm{rev}} = F(\Lambda_{w^{-1}}, q)$、上下区间对偶与 Type-$B$ 下降数必要条件（`desB_eq_desB_inv_of_isRankSymmetricB`）。
- **Type-$B$ 交叉逆序多项式与分裂主定理**（[TypeB/Separable.lean](../WeakBruhat/TypeB/Separable.lean)）：构造直和/斜和算子 `directSumB` / `skewSumB`（在 Type $B_a$ 核右侧附加 Type $A_b$ 可分离块，并严格揭示左侧附加不保分裂的 Type-$B$ 非对称性），证明 Type-$B$ Pascal 递推与恒等式
  $$\mathrm{crossPolyB}(a, b) \cdot W_{B_a}(q) \cdot [b]_q! = W_{B_{a+b}}(q), \qquad W_{B_n}(q) = \prod_{k=1}^{n} [2k]_q,$$
  并证明 **Problem 26(d) 主定理** `rankGenB_mul_eq_poincareB_of_separatingTreeB`（所有 Type-$B$ 可分离树元素满足 $F(\Lambda_w, q) F(V_w, q) = W_{B_n}(q)$）及其中心对称 `2413`/`3142`-避免蕴含（`isCSSeparableB_of_separatingTreeB`）。

### C2. Type-$B_n$ 完整严格包含链、最优相变阈值与普适 $\Phi_2$-商分圆障碍（Tier A，全新）
- **Lean 模块与总纲定理**：[TypeB/Hierarchy.lean](../WeakBruhat/TypeB/Hierarchy.lean) — `hierarchyB_collapse_zero`、`hierarchyB_collapse_one`、`hierarchyB_two_exact`、`strict_hierarchy_26B`、`eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`、`b3_polynomial_set_separation`、`rankGenLowerB_invFamilyI`、`isRankSymmetricUnimodalB_invFamilyI`、`not_isCyclotomicProduct_invFamilyI`
- **跨 Coxeter 类型的精确相变对照表**（Python 全量普查 $B_1 \dots B_5$ 与 $D_2 \dots D_4$，Type $B_n$ 全部严格分离与 $B_0/B_1/B_2$ 小阶精准结构已在 Lean 4 中证明）：

| 群 / 阶 | 群阶 $|W|$ | `Splits`（可分离分裂） | `26(b)`（$F \mid W(q)$） | `26(c)`（分圆乘积） | `26(a)`（秩对称） | 首次相变事件 |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| $B_1$ | 2 | 2 | 2 | 2 | 2 | **全坍缩**（`hierarchyB_collapse_one`；$B_0$ 由 `hierarchyB_collapse_zero` 证明） |
| $B_2$ | 8 | 6 | 6 | **8** | 8 | **`26_B(b) ⊊ 26_B(c)` 首次分离**（`hierarchyB_two_exact` 精确 8 元分类：6 个 `SeparatingTreeB` vs `chainZ 0` 与 `(chainZ 0)⁻¹`，$F = [3]_q \nmid W_{B_2}$） |
| $B_3$ | 48 | 22 | **29** | 36 | 36 | **`SplitsB ⊊ 26_B(b)` 首次分离**（$Y_0 = (-2,1,3)$）**且多项式集合已严格分离**（14 vs 15，$(3,-2,1)$） |
| $B_4$ | 384 | 90 | 121 | 180 | **184** | **`26_B(c) ⊊ 26_B(a)` 首次分离**（含 $I_0 = (1,-4,3,-2)$，$F(-1)=0$） |
| $B_5$ | 3,840 | 394 | 620 | 913 | 992 | 多项式集合 108 vs 127；全 $B_1 \dots B_5$ 均无非单峰区间 |
| *对比：$A_n$ 阈值* | $n!$ | — | $n \ge 5$（多项式集 $n \ge 8$） | $n \ge 7$ | $n \ge 6$ | 阈值顺序 $(5, 7, 6)$ 且 `Splits ⊊ 26(b)` 先于 `26(b) ⊊ 26(c)` |
| *对比：$D_4$ 侦察* | 192 | 102 | 102 | **114** | **116** | $D_2, D_3$ 全坍缩；$D_4$ 出现 `26_D(b) ⊊ 26_D(c) ⊊ 26_D(a)` 而 `Splits = 26_D(b)` |

- **四项核心原创数学发现**：
  1. **相变次序的 Coxeter 型反转**：在 $A_n$ 中 `Splits ⊊ 26(b)` 发生于 $n=5$，早于 `26(b) ⊊ 26(c)` 的 $n=7$；而在 **$B_n$ 中次序完全反转**——`26_B(b) ⊊ 26_B(c)` 在极小阶 **$n \ge 2$** 即通过偶阶 Poincaré 多项式缺失奇素分圆因子 $\Phi_{2m+3}$ 而被 `chainZ m = (1, …, m, -(m+2), m+1)` 击穿（$F = [2m+3]_q$），而 `SplitsB ⊊ 26_B(b)` 发生于 **$n \ge 3$**（`nonSepDivY m = (-2, 1, 3, …, m+3)`）。
  2. **$B_3$ 多项式集合严格分离（比 $A_n$ 提前整整 5 阶！）**：在 $A_n$ 中 `26(b)` 直到 $n = 8$ 才在“生成多项式集合”层面严格大于可分离类；而在 $B_3$ 中，$w_3 = (3, -2, 1)$ 的下区间多项式 $F(\Lambda_{w_3}, q) = [3]_q (1 + q^2) \mid W_{B_3}(q)$ **无法被 $B_3$ 中任何分裂元素实现**（`b3_polynomial_set_separation`，给出基于下降数与长度-2 元素互斥的概念性证明而非暴力枚举）。
  3. **普适 $\Phi_2$-商分圆障碍（`eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`）**：突破原有 $P(-1) \ge 0$ 障碍在 $P(-1) = 0$ 处失效的盲区——对任意 $Q \in \mathbb{Z}[q]$，若 $[2]_q Q(q)$ 为分圆乘积，则由 $\Phi_2 = 1 + q$ 素性削去后必有 $Q \in \mathrm{Cyc}$，从而**必满足 $Q(-1) \ge 0$**。
  4. **增长次数、$F(-1) = 0$ 的秩对称单峰非分圆对合无穷族 $I_m \in B_{m+4}$**（全 $n \ge 4$）：
     $$I_m = (1, \dots, m+1, -(m+4), m+3, -(m+2)) \in B_{m+4}, \qquad F(\Lambda_{I_m}, q) = [2]_q \cdot Q_m(q),$$
     其中 $Q_m(q) = \sum_{j=0}^{2m+4} q^{2j} + q[m+2]_{q^2}[m+3]_{q^2}$ 满足 $F(\Lambda_{I_m}, -1) = 0$、$Q_m(-1) = -(m^2 + 3m + 1) < 0$（由 $\Phi_2$-商障碍立得 $I_m \notin \mathbf{26_B(c)}$），同时通过精确中心对称阶梯分解 $F(\Lambda_{I_m}, q) = [4m+10]_q + \sum_{k=0}^{m+1} q^{2k+1}[4m+8-4k]_q$ 严格证明其对一切 $m \ge 0$ **既秩对称又秩单峰**（`isRankSymmetricUnimodalB_invFamilyI`）。

### C3. Type-$B_9$ 移位杨格非单峰内核证伪（Tier C，全新紧凑见证）
- **Lean 模块与主定理**：[TypeB/UnimodalRefutation.lean](../WeakBruhat/TypeB/UnimodalRefutation.lean) — `not_unimodalPoly_rankGenLowerB_permB9`、`not_allLowerIntervalUnimodalConjectureB_9`
- **数学陈述**：在 $B_9$ 中，取 $w_9^{-1} = (-9, -7, -5, -3, 1, 2, 4, 6, 8)$（满足 $\mathrm{diffInvSetB}(w_9) = \emptyset$），其下弱 Bruhat 区间 $\Lambda_{w_9}$ 共有 **210 个元素**、长度 24，且与严格分拆移位杨格（shifted Young lattice）区间 $\{\mu \text{ strict} \mid \mu \subseteq (9, 7, 5, 3)\}$ 构成精确保秩双射（$\ell_B(u) = \sum \mu_i$）。内核无 `native_decide` 计数认证：
  $$[q^{16}] F(\Lambda_{w_9}, q) = 17 > [q^{17}] F(\Lambda_{w_9}, q) = 16 < [q^{18}] F(\Lambda_{w_9}, q) = 17,$$
  这给出 $B_9$ 中的一个非单峰区间。更小的反例与精确界见下节。

### C4. B 型弱序区间单峰性的两个精确界

对任意非空弱序区间 $[u,v]$，从第零秩开始计数。[区间平移定理](../WeakBruhat/Intervals.lean) 把它的秩多项式化为 $[1,u^{-1}v]$ 的秩多项式。

| $B_n$ 中要求单峰的区间 | 成立范围 | 首个反例的连续三个秩数 |
| --- | --- | --- |
| 所有区间 | $n\le5$ | $B_6$ 第 7 至 9 秩为 $9,8,9$ |
| 仅秩不对称区间 | $n\le5$ | 同一个 $B_6$ 反例 |
| 仅秩对称区间 | $n\le7$ | $B_8$ 第 10 至 12 秩为 $19,18,19$ |

[无条件情形](../WeakBruhat/TypeB/UnimodalThreshold.lean)在 $B_5$ 覆盖所有 3,840 个上端点。[秩对称情形](../WeakBruhat/TypeB/RankSymUnimodalSeven.lean)在 $B_7$ 检查全部 645,120 个上端点的条件命题。追加正固定点保持整个秩多项式，因此正面结论传到所有较小阶，两个反例传到所有较大阶。特别地，$B_6$ 和 $B_7$ 中所有不单峰的区间都不具秩对称性。从 $B_8$ 起，每阶都有对称和非对称两类反例。

---

## 4. Tier D：文献既有结果的首次 Lean 4 完整形式化基线（不作为新数学主张）

以下经典结果构成全库的地基，均在本项目中完成了零 `sorry` 的 Lean 4 形式化：

| 文献来源 | 经典数学结果 | 对应模块与主定理 |
| :--- | :--- | :--- |
| 经典 Coxeter / Björner–Wachs | 逆序集外延性、弱序有界偏序、反同构 $[\mathrm{id}, \pi]_R^{\mathrm{op}} \cong [\mathrm{id}, \pi^{-1}]_R$、$w_0$-共轭自同构、$F(\Lambda_\pi)^{\mathrm{rev}} = F(\Lambda_{\pi^{-1}})$、对合/反补对合秩对称 | [Inversion.lean](../WeakBruhat/Inversion.lean)、[WeakOrder.lean](../WeakBruhat/WeakOrder.lean)、[RankGen.lean](../WeakBruhat/RankGen.lean)（`rankGenLower_reverse`、`isRankSymmetric_of_inv_eq`、`isRankSymmetric_of_inv_eq_conj_reversePerm`） |
| Bose–Buss–Lubiw (1998) | 避开 `2413`/`3142` 的排列必存在可分离分解树 | [Separable.lean](../WeakBruhat/Separable.lean)（`exists_separatingTree`） |
| Fan Wei (2012, EJC 33) | 直和/斜和 $q$-二项式乘积公式、可分离排列分裂定理 $F(\Lambda_\pi)F(V_\pi) = [n]_q!$、可分离 $\Rightarrow$ 秩对称且 $F \mid [n]_q!$ | [RankGen.lean](../WeakBruhat/RankGen.lean)（`rankGen_mul_eq_qFact_of_separable`、`isRankSymmetric_of_separable`、`rankGenLower_dvd_qFact_of_separable`） |
| 经典小阶观察（$n=4, 5$） | `2413` 非秩对称；`35142` 与 `24153` 为 $n=5$ 非可分离秩对称见证；`24153` 满足 $F \mid [5]_q!$ | [Conjecture.lean](../WeakBruhat/Conjecture.lean)（`not_isRankSymmetric_pattern2413`、`exists_nonseparable_rankSymmetric_of_five`、`dividesQFact_perm24153`、`not_dividesQFact_iff_separable_of_five`） |
| Liu–Yu (2025, JCTA) | $B_n$ 型可分离树、Type-$B$ 直/斜和乘积公式与 $F(\Lambda_w)F(V_w) = W_{B_n}(q)$ 分裂定理 | [TypeB/Basic.lean](../WeakBruhat/TypeB/Basic.lean)、[TypeB/Separable.lean](../WeakBruhat/TypeB/Separable.lean)（`crossPolyB_mul_poincareB_mul_qFact`、`rankGenB_mul_eq_poincareB_of_separatingTreeB`、`isCSSeparableB_of_separatingTreeB`） |

---

## 5. 主要模块与定理总览（全库 52 个文件，39,025 行，1,181 个定理或引理）

| 模块文件 | 行数 | 创新层级 | 核心已认证定理 |
| :--- | ---: | :---: | :--- |
| [WeakBruhat.lean](../WeakBruhat.lean) | 155 | 入口 | 全库统一导入与文档总纲 |
| [PolyUnimodal.lean](../WeakBruhat/PolyUnimodal.lean) | 292 | Tier D | 独立回文与单峰序列/多项式原语（`FlagMajor` 命名空间：`UnimodalPoly`、`PalindromicPoly`、`SymmetricUnimodalPoly`） |
| [Inversion.lean](../WeakBruhat/Inversion.lean) | 265 | Tier D | 逆序集、长度、$w_0$ 反演与补长公式（可计算 `invSet` / `length`） |
| [WeakOrder.lean](../WeakBruhat/WeakOrder.lean) | 198 | Tier D | 弱 Bruhat 偏序、反同构、$w_0$-共轭与上下区间对偶 |
| [Separable.lean](../WeakBruhat/Separable.lean) | 872 | Tier D | `2413`/`3142` 模式避免、直/斜和、`exists_separatingTree` |
| [RankGen.lean](../WeakBruhat/RankGen.lean) | 1,440 | Tier D | $F(\Lambda_\pi), F(V_\pi)$、$q$-二项式、Wei (2012) 三大主定理 |
| [Inflation.lean](../WeakBruhat/Inflation.lean) | 883 | **Tier A** | **`rankGenLower_inflatePerm`（主置换膨胀因式分解律）**、对合/rc-对合膨胀定理 |
| [Necessary.lean](../WeakBruhat/Necessary.lean) | 1,063 | **Tier B** | **`coeff_rankGenLower_one`、`coeff_rankGenLower_two`**、一/二阶必要条件 |
| [Conjecture.lean](../WeakBruhat/Conjecture.lean) | 552 | **Tier B + D** | **对消律 `directSum_inv_rankSymmetric`、`rankSymmetric_not_hereditary`、$n=8$ 不可下传 No-Go**、开放猜想规范陈述 |
| [Family24153.lean](../WeakBruhat/Family24153.lean) | 982 | **Tier A** | **`rankGenLower_inflate24153Last`**、26(a)(b)(c) 同步非可分离无限族 |
| [Hierarchy.lean](../WeakBruhat/Hierarchy.lean) | 359 | **Tier A** | **`hierarchy_inclusions`、`eval_neg_one_nonneg_of_isCyclotomicProduct`、`prime_le_natDegree_add_one_of_isCyclotomicProduct`（普遍素数-次数分圆障碍）** |
| [Family24153Mid.lean](../WeakBruhat/Family24153Mid.lean) | 1,071 | **Tier A** | **`omega24153Mid_eq_inflateIdPerm`、`rankGenLower_omega24153Mid`、`eval_neg_one_rankGenLower_omega24153Mid`、`exists_rankSymmetric_not_isCyclotomicProduct`（$n \ge 6$）** |
| [Family24153Master.lean](../WeakBruhat/Family24153Master.lean) | 1,810 | **Tier A** | **`omega24153KAC_eq_inflateIdPerm`、`rankGenLower_omega24153KAC`（3 参数主公式）、`isCyclotomicProduct_omega24153KAC`、`not_dividesQFact_omega24153KAC_diag`、`exists_isCyclotomicProduct_not_dividesQFact`（$n \ge 7$）** |
| [StrictChain.lean](../WeakBruhat/StrictChain.lean) | 191 | **Tier A** | **`exists_dividesQFact_not_isSeparable`（$n \ge 5$）、`hierarchy_collapse_le_four`（$n \le 4$）、`strict_hierarchy_26abc`（总纲）** |
| [UnimodalRefutation.lean](../WeakBruhat/UnimodalRefutation.lean) | 855 | **Tier C** | **`not_unimodalPoly_rankGenLower_perm12`、`not_allLowerIntervalUnimodalConjecture_12`**（$n=12$ 紧凑斜形内核反例） |
| [Unimodal.lean](../WeakBruhat/Unimodal.lean) | 543 | **Tier A** | **`symmetricUnimodalPoly_mul`（卷积定理）、`isRankSymmetricUnimodal_directSumPerm`、`isRankSymmetricUnimodal_inflate24153Last`、`isRankSymmetricUnimodal_omega24153Mid`（非分圆无限族单峰性）** |
| [SelfDual.lean](../WeakBruhat/SelfDual.lean) | 1,629 | **Tier A** | **`rank12CoverCount_add_adjValDescentCount`、`adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`、`valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval`、`not_isSelfDualLowerInterval_of_valDescentUpDegCountB_ne`（偏序自对偶普遍与细分出度障碍）** |
| [SpiralFamily.lean](../WeakBruhat/SpiralFamily.lean) | 2,317 | **Tier A** | **`not_isSeparable_of_isSimple`、`rankGenLower_spiralPerm`、`rankGenLower_spiralPerm_posZero_eq`（$r$-切片）、`spiralMoment1/2`、`etaSum/rhoSum/alphaSum_eq_prod_qInt`** |
| [RhoFamily.lean](../WeakBruhat/RhoFamily.lean) | 937 | **Tier A** | **`not_isSeparable_rhoPerm`、`rankGenLower_rhoPerm`、`not_dividesQFact_rhoPerm`、`exists_simple_nonSelfDual_isCyclotomicProduct_not_dividesQFact`（简单非自对偶 26(b) $\subsetneq$ 26(c) 无穷族 $\rho_k$）** |
| [EvenSpiralFamily.lean](../WeakBruhat/EvenSpiralFamily.lean) | 1,256 | **Tier A** | **`rankGenLower_etaPerm`、`dividesQFact_etaPerm`、`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven`（全 $n \ge 7$ 奇偶覆盖）** |
| [AlphaFamily.lean](../WeakBruhat/AlphaFamily.lean) | 1,590 | **Tier A** | **`rankGenLower_alphaPerm`、`isSimple_alphaPerm`、`not_isSelfDualLowerInterval_alphaPerm`（全 $k \ge 1$）、`dividesQFact_alphaPerm`（轨道 #1 无穷族 $\alpha_k$）** |
| [OrbitFour.lean](../WeakBruhat/OrbitFour.lean) | 1,123 | **Tier A** | **`rankGenLower_perm2614753`、`eval_neg_one_rankGenLower_perm2614753`、`not_isCyclotomicProduct_perm2614753`、`exists_simple_nonSelfDual_rankSymmetric_unimodal_not_isCyclotomicProduct_eval_neg_one_zero`（突破 $P(-1)\ge 0$ 壁垒）** |
| [GenSpiralFamily.lean](../WeakBruhat/GenSpiralFamily.lean) | 2,879 | **Tier A** | **`dyckSum_eq_dyckSum_one_of_separable`、`rankGenLower_genSpiralPerm_posZero_eq`、`rankGenLower_genSpiralPerm`、`rankGenLower_genRhoPerm`、`not_dividesQFact_genRhoPerm`、轨道 #5/#6 完整简单非自对偶认证** |
| [MuFamily.lean](../WeakBruhat/MuFamily.lean) | 2,227 | **Tier A** | **`rankGenLower_evenSpiralPerm_posZero_eq`、`muSum_eq_prod_qInt`、`rankGenLower_muPerm`、`isSimple_muPerm`、`not_isSelfDualLowerInterval_muPerm`（全 $k \ge 1$）、`dividesQFact_muPerm`（轨道 #2 无穷简单族 $\mu_k$）** |
| [OrbitFourInflation.lean](../WeakBruhat/OrbitFourInflation.lean) | 1,789 | **Tier A** | **`omega4Perm_eq_inflateIdPerm`、`rankGenLower_omega4Perm`、`eval_neg_one_rankGenLower_omega4Perm`、`isRankSymmetricUnimodal_omega4Perm`、`not_isSelfDualLowerInterval_omega4Perm`、`exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`（无条件无穷非分圆成员）** |
| [TypeB/Basic.lean](../WeakBruhat/TypeB/Basic.lean) | 1,393 | **Tier D** | **`toCSPerm` 等变嵌入、`length_toCSPerm_add_short`、`weakLEB_iff_rootInvSetB`、`rankGenLowerB_reverse`、`hierarchyB_inclusions`、`desB_eq_desB_inv_of_isRankSymmetricB`** |
| [TypeB/Separable.lean](../WeakBruhat/TypeB/Separable.lean) | 2,863 | **Tier D** | **`crossPolyB_mul_poincareB_mul_qFact`、`rankGenLowerB_directSumB`、`rankGenLowerB_skewSumB`、`rankGenB_mul_eq_poincareB_of_separatingTreeB`（26(d) 主定理）、`isCSSeparableB_of_separatingTreeB`** |
| [TypeB/Hierarchy.lean](../WeakBruhat/TypeB/Hierarchy.lean) | 3,180 | **Tier A** | **`hierarchyB_collapse_zero`、`hierarchyB_two_exact`、`eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`（$\Phi_2$-商障碍）、`rankGenLowerB_chainZ`、`b3_polynomial_set_separation`、`rankGenLowerB_invFamilyI`、`isRankSymmetricUnimodalB_invFamilyI`、`strict_hierarchy_26B`** |
| [TypeB/UnimodalRefutation.lean](../WeakBruhat/TypeB/UnimodalRefutation.lean) | 1,348 | **Tier C** | **`lengthB_permB9`、`coeff_rankGenLowerB_permB9_16/17/18`、`not_unimodalPoly_rankGenLowerB_permB9`、`not_allLowerIntervalUnimodalConjectureB_9`（$B_9$ 210 元素移位杨格内核反例）** |
| [Intervals.lean](../WeakBruhat/Intervals.lean) | 95 | 区间归约 | `rankGenIntervalB_eq_lower` |
| [TypeB/UnimodalThreshold.lean](../WeakBruhat/TypeB/UnimodalThreshold.lean) | 67 | B 型单峰性 | `allIntervalsUnimodalB_iff_le_five`、`nonsymmetricIntervalsUnimodalB_iff_le_five` |
| [TypeB/RankSymUnimodalSeven.lean](../WeakBruhat/TypeB/RankSymUnimodalSeven.lean) | 81 | B 型秩对称单峰性 | `rankSymmetricUnimodal_allIntervalsB_iff_le_seven` |

---

## 6. 尚未攻克的理论前沿与剩余研究空白（Next Open Frontiers）

在完成上述形式化、**100% 形式化闭环 $\mathfrak{S}_7$ 全部 7 条简单轨道（含轨道 #2 与轨道 #5/#6 的非自对偶与简单性全属性）、一般可分离核螺旋不变性定理、$\omega_4(m)$ 无条件无穷非分圆成员存在性，以及 Coxeter Type $B_n$（Problem #26(d)）完整分裂与严格包含链体系**之后，Problem #26 暴露出以下极具价值的**下一阶段未解前沿**：

1. **一般可分离核全家族推广（$\eta(\tau), \alpha(\tau), \mu(\tau)$）与 $n=9$ 新简单轨道挖掘**：
   `GenSpiralFamily.lean` 已完成了 $\Sigma(\tau)$ 与 $\rho(\tau)$ 对**所有可分离核 $\tau \in \mathfrak{S}_k$** 的严格 Lean 4 不变性证明，`MuFamily.lean` 已完成了 $\mu_k = \mu(\mathrm{id}_k)$ 的完整证明。下一步可直接将 `rankGenLower_genSpiralPerm_posZero_eq` 复用至一般 $\eta(\tau), \alpha(\tau)$，并把 `dyckSum` 可分离不变性推广至偶长螺旋核 $\varepsilon(\tau)$ 与 $\mu(\tau)$，同时在 $n=9$ 上对尚未归入螺旋体系的残差简单轨道展开新一轮自动猜想与剥离分析。
2. **严格简单非分圆无穷族与 $n=8$ 整除性多项式集合分离**：
   - `OrbitFourInflation.lean` 已无条件证明存在无穷多 $m$ 使块膨胀族 $\omega_4(m) \notin \mathbf{26(c)}$（`exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`），但当 $m \ge 1$ 时 $\omega_4(m)$ 为 `perm2614753` 块膨胀排列而非简单排列；寻找对所有大阶 $n$ 均**严格简单**的非分圆（或 $\notin \mathbf{26(c)}$）无穷族依然开放。
   - $n \le 7$ 时，所有满足 $F(\Lambda_\pi, q) \mid [n]_q!$ 的排列其生成多项式均碰巧落入可分离排列的多项式集合内；但在 $n = 8$ 上出现 **135 个真反例**，表明 26(b) 不仅在排列层面、连在多项式层面也严格大于可分离类，待机制化形式化证明。
3. **精确阈值下界的双侧形式化补全**：
   将经 Python 全检成立的“$n=5$ 时 26(a) = 26(c)”以及“$n=5, 6$ 时 26(b) = 26(c)”补全为 Lean 内核定理，使三个相变阈值（$n=5, 6, 7$）达到 100% 双侧内核认证。
4. **秩对称下区间单峰性猜想（`RankSymmetricUnimodalConjecture`）与一般可分离排列单峰性的全局证明**：
   一般弱 Bruhat 下区间单峰性已在 $n=12$ 被否证，而**加上秩对称条件后**，我们在 $n \le 8$ 全量排列、$n=9$ 全量 5,240 个对合/反补对合、$n \le 44$ 180°-对称斜形与 $n \le 36$ 反对角对称斜形上均未发现反例（0 反例）；在 Lean 4 中已对**直和闭包（`isRankSymmetricUnimodal_directSumPerm`）、$q$-整数乘积（`symmetricUnimodalPoly_prod_qInt`）、$24153$ 膨胀族（`inflate24153Last`）、非分圆族 $\omega_{1,b}$、一般可分离核螺旋族 $\Sigma(\tau), \rho(\tau)$、无穷简单族 $\eta_k, \alpha_k, \mu_k$ 以及非分圆单峰膨胀族 $\omega_4(m)$** 完成形式化正证明，而**一般可分离排列的单峰性（`IsSeparable → IsRankSymmetricUnimodal`，需补全 Sylvester $q$-二项式单峰性及斜和封闭引理）**与全局猜想（尤其针对一般对合与非自对偶简单核）仍开放。
5. **Gaetz–Gao (2020) 分裂逆方向与 Problem 26(d)（$D_n, F_4$ 等 Coxeter 群）**：
   在 [Conjecture.lean](../WeakBruhat/Conjecture.lean) 中已形式化陈述 `SplittingCharacterization`（$F(\Lambda_\pi)F(V_\pi) = [n]_q! \iff \mathrm{IsSeparable}(\pi)$），其逆方向及 $D_n$ 型推广是通往一般有限 Coxeter 群理论的下一步里程碑。

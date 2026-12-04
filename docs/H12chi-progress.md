# H12χ 形式化推进记录：23 个 Lean 模块编译通过，解析层还在补墙

**TL;DR**：围绕「BHP Lemma 12 的非主 Dirichlet 特征版本（H12χ）」，有限组合、系数估计与部分解析桥接已经 Lean 化：23 个模块在本机 Lean 4.36.0 + 锁定 Mathlib 下全部 `exit=0`、无 `sorry`。**但 H12χ 的核心解析估计没有闭合，整体命题未证。** 本文同时记录原文核查后更正的三处表述。

**关键词**：Lean 4 · Mathlib 4.36.0 · 形式化验证 · Goldbach 猜想 · 短区间素数 · BHP（Baker–Harman–Pintz）· Harman 筛法 · Buchstab 分解 · Dirichlet 特征 · Perron 公式 · Alweiss–Luo · HWW 四次矩 · goldbach-proofs · 解析数论

**适合谁读**：给解析数论做 Lean 形式化、需要「能编过的最小模块切法」的人；复核别人交付的 Lean 文件、需要按报错类型分流的人；关心 BHP 引理 12 带特征版本的同行。

---

## 1. 现在走到哪

| 项 | 状态 |
|---|---|
| Lean 模块 | 23 个，全部 `exit=0`、无 `sorry` |
| 覆盖内容 | 有限组合、素因子分解、除数函数界、Buchstab 系数、卷积重排、特征代数约化 |
| 解析估计 | **未闭合**：短分支与高频分支都不能整体视为已证 |
| H12χ 主定理 | **未证** |
| 研究范围 | 只做 Lemma 12 的特征版本；不涉及 q 与 q+6 双点问题，也不声称完成 Lemma 14 |

## 2. 23 个模块（按用途分三组）

### A. 基础算术与系数结构（11 个）

| # | 模块 | 内容 |
|---|---|---|
| 1 | FiniteCombinatorics | 单射编码 → `card ≤ 2^D.card`；固定 j 元 → `choose` |
| 2 | PrimeFactorBridge | 素因子整除 → `primeFactors` 成员（与 1 合并编译） |
| 3 | DivisorCountBridge | `2^ω(n) ≤ τ(n)` 及配套 |
| 4 | BuchstabCoefficientBridge | Buchstab 元组系数绝对值上界 |
| 5 | CPrimeReindexing | `c'_j` 的精确重索引 |
| 6 | CPrimeActualRegion | 实际区域筛选族（平方根条件 + 核心尺度） |
| 7 | CPrimeFullConvolution | 完整卷积系数 |
| 8 | CPrimeConvolutionBound | 卷积系数上界 `τ(k)^2` 因子 |
| 9 | CPrimeDivisorSupportEquivalence | Icc 分组系数 ≡ 除数卷积系数 |
| 10 | CPrimeIntegratedCoefficientEnvelope | 综合系数包络 |
| 11 | CPrimeEndToEndArithmetic | 端到端算术（78 个声明） |

### B. 参数与分析估计接口（8 个）

| # | 模块 | 内容 |
|---|---|---|
| 12 | BHP_Lemma3ExponentEnvelope | Lemma 3 的纯实指数包络 |
| 13 | AlweissBHP12ParameterTransfer | BHP 引理 12 ↔ Alweiss–Luo 5.9 参数对应 |
| 14 | AlweissPrimitiveExtraction | 短区间长度 × 模数因子的指数抵消 |
| 15 | BHPTheta524ExponentEnvelope | θ→0.524 区间的指数包络 |
| 16 | BHPTheta524CharacterTransfer | 带特征后的指数余量转移 |
| 17 | BHPTheta524SafeNuAndLemma58 | 安全 `nu` 与 Lemma 5/8 的参数接口 |
| 18 | BHPTheta524CharacterLemma9Bridge | Lemma 9 的特征版桥接 |
| 19 | BHPTheta524SmallPrimeToGeneralCoefficients | 小素数结构 → 一般系数 |

这一组证明的是**参数不等式、条件蕴含与接口关系**，不是 BHP 的分析估计本身。

### C. 支撑与特征约化（4 个）

| # | 模块 | 内容 |
|---|---|---|
| 20 | BHPTheta524BuchstabSupport | 粗数递归与最小素因子支撑 |
| 21 | BHPTheta524PrimitiveCharacterReduction | 非本原特征 → 本原特征约化 |
| 22 | BHPTheta524ExceptionalCharacterCount | 本原特征数量与例外对象计数 |
| 23 | BHPTheta524RoughCharacterSupport | 支撑条件下互素性 + 特征逐项替换 |

第 23 模块只解决「互素整数上本原特征与原模数特征一致」这一点；它没有证明支撑条件覆盖 BHP 全部卷积系数，也没有给出所需的平均值估计。

## 3. 原文核查后更正的三处

推导过程中出现过几处互相矛盾的表述，这里按原文重新钉死，避免把未证结论混进成果：

1. **type (2.4) 的定义**：每个素数变量都要满足 `P_i ≤ w`，且变量数有固定上界；不能简化成单独一条不等式，也不能把「系数满足固定除数函数界」当成 type (2.4)。这是后续一切套用的前提。
2. **非本原特征**：它在与模数不互素的整数处取零，不能当成处处模长为 1 的本原特征来用；约化必须显式经过导子。
3. **Heath–Brown 分解的因子**：原文把 type (2.4) 多项式拆成若干 Dirichlet 多项式，但**没有**直接给出每个展开因子都具有原始 type (2.4)；所以不能把粗糙素数估计自动移植到所有 Heath–Brown 因子。

## 4. 真正的缺口

| 项 | 内容 | 状态 |
|---|---|---|
| A | 系数重组：把增长变量数的多素数项吸收进满足约数界的系数，同时保留素数支撑信息 | **卡住** |
| B | Lemma 8 的带特征输入：结构、增长变量数、均值估计 | 待做 |
| C | 带特征 Perron：固定 u 分层、误差、系数约数界、Lemma 9 特征版 | 待做 |
| D | Lemma 6 最终转移：各 j、u、dyadic 区间误差统一求和 | 待做 |
| E | 模数 q 与异常特征：BHP 1997 异常集合 `E_q` 在所需 q 范围内的统一排除 | 待做 |

原文 Lemma 2 分三种情况：短区间用一般均值、zeta factor 用 Watt 型估计、另有部分参数条件走反射原理。**带特征时反射原理是否仍保持原有强度，尚未证明**——这是第 3 项里最硬的一处。

## 5. 复核时最常撞的 Lean 报错（可复用）

| 报错 | 根因 | 修法 |
|---|---|---|
| `failed to synthesize DecidablePred` | `noncomputable def` 里 `.filter` 拿不到经典可判定性 | 函数体改 `by classical exact ...` |
| `failed to generate projection ... for the 'Prop'-valued type` | 结构定义成 `Prop` 却带数据字段 | 改成 `Type`，或改写成 `∃` 命题 |
| `Unknown identifier hp.pos` | 这个版本 `Nat.Prime` 是 def、不是结构 | 写 `Nat.Prime.pos hp`，注意绑定名（`_hp`） |
| `λ` 报 `unexpected token` | Lean 4 里 `λ` 是保留记号，不能当变量名 | 变量重命名（如 `lam`） |
| `add_le_add_right` 给出 `c + a ≤ c + b` | 这版 Mathlib 左右名字方向反了 | 需要 `a + c ≤ b + c` 时用 `add_le_add_left` |
| `No goals to be solved` | 前一步已关掉目标 | 只删那一行 |
| `rw 找不到 ∑ x ∈ ?s, ∑ y ∈ ?t, ?f (x, y)` | 用了 pair 版 `sum_product` | 换 `sum_product'`；`S.product S` 与 `S ×ˢ S` 记号不同，补 `rfl` |
| `card * card = card ^ 2` 推不出 | `simp` 找不到 `card_product` | 两步 calc：`Finset.card_product _ _` 再 `rw [pow_two]` |
| `noncomputable` 编译失败 | 实数除法进了 `def` | 标 `noncomputable def` |
| `declaration uses sorry` 但没有 sorry | elaboration 失败留下的占位符 | 先修上游错误 |
| `IsCoprime` 类型不符 | `p.Coprime` / `IsCoprime` / `Function.onFun IsCoprime id` / `IsRelPrime` 不同 | 对齐声明里的谓词 |
| `conductor_changeLevel` 参数错 | 要先传特征再传整除证明 | `conductor_changeLevel χ hm` |

## 6. 原文与文献

- BHP 2001 全文：<https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf>（印刷页 532–562；Lemma 1 在 p.536、Lemma 12 在 p.544、Lemma 14 在 p.546，已翻页核对）
- Harman–Watt–Wong 2004, QJM 55(3) 307–324，DOI <https://doi.org/10.1093/qmath/hah004>
- Evans 2023 博士论文 Lemma 2.3.33：<https://kclpure.kcl.ac.uk/ws/portalfiles/portal/195254810/2023_Evans_Natalie_21018635_ethesis.pdf>
- Harman, *Prime-Detecting Sieves*（LMS-33）：De Gruyter <https://doi.org/10.1515/9781400845934>；个人按页取页可走 NSTL（约 0.30 元/页）
- OpenAI 数学手稿目录（旁参）：<https://github.com/openai/math>

## 7. 复现

```powershell
$env:PATH="C:\Program Files\Git\cmd;$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location <repo>\goldbach-work\lean
lake env lean "_h12chi\<模块名>.lean"
```

判据只看 `exit=0` 与耗时。缓存就位后单份约 25–30 秒；最大的两份（`CPrimeEndToEndArithmetic` 47 KB、`BHPTheta524BuchstabSupport` 17 KB）会慢一些。

## 8. 源码

23 个模块的 `.lean` 单独放附件 gist，不挤在这篇里：

https://gist.github.com/shengleliuli-cmyk/79f65b754bf01fbcfde28448e184bba6

正文只按文件名索引，代码本体全在那边。

## 9. 边界

- 这些模块覆盖有限组合、参数不等式与特征代数约化，**不含任何解析估计**。
- 「23 个模块全编译通过」≠「H12χ 有实质推进」；按目前判断，A 这一关没解决，继续写接口不会推进主定理。
- 报告里的编译耗时均为**此前记录**，不是每轮重跑的结果。
- 原始 goldbach-proofs 任务已退回（平台身份验证 503 期间），本工作不占用任务。

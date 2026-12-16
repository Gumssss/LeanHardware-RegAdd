-- 《Alignment.lean》逐行读本。每条讲解前的数字指原文件行号。空行只用于分隔。
-- 先看 18、31、50、76 行，再回头看 35–40 行怎样证出加法。
-- 沿前 q=some 0，r0=0。给 rst=0、A=3、B=5，沿后 q=some 8，r0=8，C=8。

-- 原第 1 行 ｜ 读入规格。这里定义了输入 Input、一个 4 位数 Word、规格状态 State、下一拍规则 next 和状态机 spec。
import FrozenSpec
-- 原第 2 行 ｜ 读入由 reg_add.v 自动翻译得到的电路。正常运行时，Imported 指向 04_import/good/Imported.lean。
import Imported
-- 原第 3 行 ｜ 读入作者的通用证明框架，里面定义了什么叫“每拍都符合规格”，还提供从单步推广到整段的定理。
import FrozenRefinement
-- 原第 4 行 ｜ 关掉自动补变量。名字拼错或遗漏定义时，让 Lean 报错。
set_option autoImplicit false
-- 原第 5 行 ｜ 把 Lean 展开表达式时允许的递归深度调高。8192 和电路运行了多少拍无关。
set_option maxRecDepth 8192
-- 原第 6 行 ｜ 放宽 Lean 检查一个声明的计算预算，方便展开真实电路的多层定义。
set_option maxHeartbeats 3000000

-- 原第 8 行 ｜ 下面定义的内容都放在 RegAdd 名下，避免与其他例子重名。
namespace RegAdd
-- 原第 9 行 ｜ 允许把 FrozenRefinement.Certificate 简写成 Certificate，其他同名空间里的名字也可以简写。
open FrozenRefinement
-- 原第 10 行 ｜ 给寄存器表起名 Registers。它存的是一组“名字、数值”配对，例如 [("r0", 8)]。
abbrev Registers := LeanRTL.Symbolic.Values
-- 原第 11 行 ｜ 让电路和规格共用一套输入。spec 负责把输入写成 rst、A、B 等端口值，框架补上时钟。真正算下一状态、读输出的都是导入电路 impl。
def rtl := FrozenRefinement.cycle spec V2LeanImported.impl
-- 原第 12 行 ｜ 从表 r 中找到名为 r0 的寄存器，读成 4 位数。readC 只是我们选的读取方法，它能否代表端口 C 还要看第 26–28 行。
def readC (r : Registers) : Word := BitVec.ofNat 4 (LeanRTL.Env.ofList r "r0")

-- 原第 14 行 ｜ 这里的 Φ 就是“两个状态在什么情况下算对得上”。例如 q=some 8 与 r=[("r0",8)] 对得上。
-- Φ：首沿前没有约束。出现第一个上升沿后，抽象 C 必须等于实际 r0。
-- 原第 15 行 ｜ 定义一个能判断真假的数学命题 related。q 是规格记住的状态，r 是电路里的寄存器表。
def related (q : State) (r : Registers) : Prop :=
  -- 原第 16 行 ｜ 看规格状态 q 属于哪一种情形。
  match q with
  -- 原第 17 行 ｜ none 表示规格尚未要求具体的初值。这一刻无论 r0 是多少，都允许。
  | none => True
  -- 原第 18 行 ｜ some c 表示规格已经要求某个具体值 c。此时必须满足 c 等于读出的 r0，不能只检查位宽。
  | some c => c = readC r

-- 原第 20 行 ｜ 开始证明接口条件。cycleValid 检查这个模型可由框架按整周期处理。∧ 表示以下条件都要成立。
theorem interface_checked : V2LeanImported.impl.cycleValid = true ∧
    -- 原第 21 行 ｜ 检查导入的主时钟确实名为 clk。
    V2LeanImported.core.clock = some "clk" ∧
    -- 原第 22 行 ｜ 取每个寄存器的下降沿标志，得到只有一个 false 的列表。这里只有一个寄存器，使用上升沿。
    V2LeanImported.core.regs.map (·.negedge) = [false] ∧
    -- 原第 23 行 ｜ 遍历输入端口，提取每个端口的名字和位宽。fun p => ... 表示拿到一个端口 p 后如何处理它。
    V2LeanImported.core.inputs.map (fun p => (p.name,p.width)) =
      -- 原第 24 行 ｜ 逐项核对 clk、rst 各 1 位，A、B 各 4 位及其顺序。decide +kernel 让 Lean 计算并核对这些固定事实。输出另见下一个定理。
      [("clk",1),("rst",1),("A",4),("B",4)] := by decide +kernel

-- 原第 26 行 ｜ 对任意寄存器表 r、输入 i 和选择函数 o，证明端口接线。o 可为未指定的值提供选择，本例没有额外的运行时选择信号。
theorem port_law (r : Registers) (i : Input) (o : Oracle) :
    -- 原第 27 行 ｜ 整个输出列表只有一项，端口名 C，宽 4 位，值就是 r0 的数值。toNat 把位向量读成自然数。
    rtl.out r i o = [("C", SpecIR.Val.bits 4 (readC r).toNat)] := by
  -- 原第 28 行 ｜ rfl 让 Lean 展开定义检查等式两边是否相同。实际导入的 C 确实直接接到 r0，所以能通过。
  rfl

-- 原第 30 行 ｜ 开始证明最关键的单步定理，r、i、o 都是任意的，数字 3 和 5 只用来举例。
theorem register_law (r : Registers) (i : Input) (o : Oracle) :
    -- 原第 31 行 ｜ 左边是电路过一个上升沿后读出的 r0，右边是规格根据同一个输入算出的 next i。目标是证明这两个 4 位数相等。
    readC (rtl.step r i o) = next i := by
  -- 原第 32 行 ｜ 将 i 拆成复位标志 rst 和两个 4 位操作数 a、b。a 和 b 仍然可以取任意 4 位值。
  rcases i with ⟨rst,a,b⟩
  -- 原第 33 行 ｜ 将证明分成 rst=false 和 rst=true 两种情形。两种都必须过。
  cases rst
  -- 原第 34 行 ｜ 先处理不复位的情形。此时数据沿着 A、B → w0 → w1 → r0 这条路径走。
  -- rst=0 时，逐层展开导入的 w0、w1、寄存器写入和寄存器读取。
  -- 原第 35 行 ｜ 为电路的四位加法结果取一个局部名字 w0。3+5 得 8，15+1 的低四位是 0。开头的小圆点表示开始一个证明分支。
  · let w0 := BitVec.ofNat 4 a.toNat + BitVec.ofNat 4 b.toNat
    -- 原第 36 行 ｜ 复位为低，选择器把 w0 送到 w1。这里的数值转换反映了框架用自然数保存连线值，再按位宽读取的做法。
    let w1 := BitVec.ofNat 4 w0.toNat
    -- 原第 37 行 ｜ change 展开原目标的左边。里面一次转换对应取出 w1 写入寄存器，外面一次对应从寄存器表读回 4 位值。Lean 会核对新写法和原目标按定义相同。
    change BitVec.ofNat 4 (BitVec.ofNat 4 w1.toNat).toNat
        -- 原第 38 行 ｜ 这是同一条 change 的右边。规格先按自然数加，再保留低 4 位。到这里 Lean 仍然要求证明左右相等。
        = BitVec.ofNat 4 (a.toNat + b.toNat)
    -- 原第 39 行 ｜ 两个数都是 4 位。只要证明它们读成自然数后相等，就能推出这两个位向量相等。
    apply BitVec.eq_of_toNat_eq
    -- 原第 40 行 ｜ 展开 w1 和 w0，用 BitVec.toNat_add 将四位加法的数值写成对 16 取余，再化简重复的转换。两边都得到 (a+b) % 16。
    simp [w1, w0, BitVec.toNat_add]
  -- 原第 41 行 ｜ 再处理复位为高。实际导入的选择器送出常数 0，规格 next 也要求 0。
  -- rst=1 时，多路选择器选常量 0。
  -- 原第 42 行 ｜ 两边按定义都算成 0，rfl 完成这个分支。到此 register_law 对所有输入成立。
  · rfl

-- 原第 44 行 ｜ 从这里开始，把已证的电路事实整理成框架要求的三项证明。
-- INIT 不假设上电为零；STEP 用实际导入电路证明保持；OBSERVE 检查端口名、位宽和值。
-- 原第 45 行 ｜ INIT。规格初始状态和电路的任意允许初始状态，是否满足第 15 行的 related？
theorem init_relation (o : Oracle) : related spec.machine.init (rtl.initial o) := by
  -- 原第 46 行 ｜ 规格初始为 none，第 17 行把命题化为 True。True.intro 是 True 的证明。这里从未假定寄存器初值为 0。
  exact True.intro

-- 原第 48 行 ｜ STEP。任取当前规格状态 q、寄存器表 r、同一个输入 i 和选择函数 o。
theorem step_relation (q : State) (r : Registers) (i : Input) (o : Oracle)
    -- 原第 49 行 ｜ _h 是“当前已经对齐”的前提。目标是“各走一拍后还对齐”。本例每拍都覆盖旧值，所以证明可以不使用 _h。
    (_h : related q r) : related (spec.machine.step q i) (rtl.step r i o) := by
  -- 原第 50 行 ｜ register_law 给出“新 r0 = 规格新值”。第 18 行要求“规格新值 = 新 r0”。.symm 将已证等式反过来读，exact 表示直接用它完成证明。
  exact (register_law r i o).symm

-- 原第 52 行 ｜ OBSERVE。接下来检查从外面实际看到的输出，避免只证明内部寄存器正确。
theorem observe_relation (q : State) (r : Registers) (i : Input) (o : Oracle)
    -- 原第 53 行 ｜ h 表示当前两个状态对应。OutputsRefine 要求实际输出逐项符合规格的端口名、位宽和允许值。
    (h : related q r) : OutputsRefine (spec.machine.out q i) (rtl.out r i o) := by
  -- 原第 54 行 ｜ 用第 26–28 行的 port_law，把真实电路输出替换为已证明相等的 C 端口和 r0 的值。
  rw [port_law]
  -- 原第 55 行 ｜ 分情况讨论 q，先看未指定初值，再看已经有具体要求的状态。
  cases q with
  -- 原第 56 行 ｜ 首沿前规格允许任意 4 位值，所以只核对端口名和位宽。两个 rfl 分别证明这两项。.cons 检查第一项，.nil 表示两边都没有额外输出。
  | none => exact .cons ⟨rfl, rfl⟩ .nil
  -- 原第 57 行 ｜ 若规格指定值为 c，还需要证明数值一致。
  | some c =>
    -- 原第 58 行 ｜ 在假设 h 中展开 related，得到 c = readC r。这恰好就是第 18 行写下的规则。
    change c = readC r at h
    -- 原第 59 行 ｜ 根据 h，把要证明的命题里的 c 换成 readC r。
    subst c
    -- 原第 60 行 ｜ 现在端口名、位宽、数值都相同，所以有三个 rfl。列表也刚好都只有一个输出。
    exact .cons ⟨rfl, rfl, rfl⟩ .nil

-- 原第 62 行 ｜ 用作者定义的 Certificate 格式，把下面的定义和证明装在一起，专门用于这一对 spec 和 rtl。
def certificate : Certificate spec rtl where
  -- 原第 63 行 ｜ 两个模型都把一个有效时钟沿算作一步。rfl 检查两边的时间单位相同。
  timebase := rfl
  -- 原第 64 行 ｜ 指定使用第 15–18 行定义的状态对应关系。
  relation := related
  -- 原第 65 行 ｜ 填入 INIT 的证明。
  init := init_relation
  -- 原第 66 行 ｜ 填入 STEP 的证明。
  step := step_relation
  -- 原第 67 行 ｜ 填入 OBSERVE 的证明。
  observe := observe_relation

-- 原第 69 行 ｜ 框架会对输入列表归纳，空列表和多一拍这两种情况就能覆盖任意有限长度。
-- 框架对输入列表归纳，覆盖任意初值、任意选择、任意有限长度。
-- 原第 70 行 ｜ 声明最终的周期级目标。Refines 的参数顺序是先规格、后实现。含义是每一拍实现给出的输出都在规格允许范围内。
theorem rtl_to_cycle : Refines spec (cycle spec V2LeanImported.impl) :=
  -- 原第 71 行 ｜ 调用作者的通用归纳定理。INIT 给出起点，每拍由 OBSERVE 检查当前输出，再由 STEP 确保下一拍开始时仍对齐。
  certificate.refines

-- 原第 73 行 ｜ 框架每行先读输出再更新。若只有一行，就只能在那行读到旧值。所以这里额外证明最后一个沿刚更新完的值。
-- 显式观察每个沿后的物理 C，包含输入列表最后一拍的写回。
-- 原第 74 行 ｜ i 和 o 用在这次更新，probe 和 o' 用在更新后的读取。读取时换一组输入也可以，因为 C 直接接寄存器。
theorem after_edge (r : Registers) (i : Input) (o : Oracle) (probe : Input) (o' : Oracle) :
    -- 原第 75 行 ｜ 先做内层 rtl.step，再做外层 rtl.out。期望读到端口 C、4 位、值为刚才那拍的 next i。
    rtl.out (rtl.step r i o) probe o' = [("C", SpecIR.Val.bits 4 (next i).toNat)] := by
  -- 原第 76 行 ｜ 先用 port_law 将 C 换成 r0，再用 register_law 将更新后的 r0 换成 next i。等式两边随即相同。
  rw [port_law, register_law]

-- 原第 78 行 ｜ 从逐拍记录中只收集真正做过的加法，复位仍要执行，但不把它当作一笔加法。
-- 从导入电路读出每笔实际结果。复位仍然改变状态，但不计为加法。
-- 原第 79 行 ｜ 定义 rtlResults。r 是起点，choices 给出每拍的选择函数，n 是当前拍号。它再接收一串输入并返回一串四位结果。
def rtlResults (r : Registers) (choices : Nat → Oracle) (n : Nat) : List Input → List Word
  -- 原第 80 行 ｜ 没有输入，结果自然也为空。
  | [] => []
  -- 原第 81 行 ｜ i :: xs 表示把第一个输入叫 i，剩余的输入列表叫 xs。
  | i :: xs =>
    -- 原第 82 行 ｜ 用第 n 拍的输入和选择执行电路，得到更新后的寄存器表 r'。撇号表示新状态。
    let r' := rtl.step r i (choices n)
    -- 原第 83 行 ｜ 从新状态继续处理余下的输入，得到后续结果 rest。下一拍的编号是 n+1。
    let rest := rtlResults r' choices (n+1) xs
    -- 原第 84 行 ｜ 若复位，返回后续结果。若做加法，把本拍读出的 r0 放在后续结果前面。15+1 得到的 0 仍然保留。
    if i.rst then rest else readC r' :: rest

-- 原第 86 行 ｜ 开始证明事务级结论。允许任意起始寄存器表、选择序列和起始拍号。
theorem rtl_to_transaction (r : Registers) (choices : Nat → Oracle) (n : Nat)
    -- 原第 87 行 ｜ 要证明对任何有限输入列表 xs，电路收集到的结果与规格的加法结果列表完全相等，包含顺序和数量。
    (xs : List Input) : rtlResults r choices n xs = transactions xs := by
  -- 原第 88 行 ｜ 利用 FrozenSpec 已经证明的 cycle_to_transaction，反向把右边的 transactions xs 改写成 completed next xs。现在两边都可以逐拍展开。
  rw [← cycle_to_transaction]
  -- 原第 89 行 ｜ 对输入列表做归纳。把 r 和 n 保持为任意值，才能在下一拍用新寄存器表和新拍号继续证明。
  induction xs generalizing r n with
  -- 原第 90 行 ｜ 空输入时，两边都是空结果，rfl 即可。
  | nil => rfl
  -- 原第 91 行 ｜ 有输入时，展开两种收集结果的方法。用 register_law 证明当前数值正确，用归纳假设 ih 证明剩下的列表相等。复位分支两边都跳过本次结果。
  | cons i xs ih => simp only [rtlResults, completed, register_law, ih]

-- 原第 93 行 ｜ 打印接口检查定理依赖的公理。
#print axioms interface_checked
-- 原第 94 行 ｜ 打印端口接线定理依赖的公理。
#print axioms port_law
-- 原第 95 行 ｜ 打印寄存器更新定理依赖的公理。
#print axioms register_law
-- 原第 96 行 ｜ 打印任意有限周期轨迹定理依赖的公理。
#print axioms rtl_to_cycle
-- 原第 97 行 ｜ 打印沿后读数定理依赖的公理。
#print axioms after_edge
-- 原第 98 行 ｜ 打印事务级结果列表定理依赖的公理。这些输出可在 axioms.log 里对照，重点检查是否出现 sorryAx。
#print axioms rtl_to_transaction
-- 原第 99 行 ｜ 结束 RegAdd 命名空间。
end RegAdd

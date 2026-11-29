-- English SHA-256: 03b66f84d8b4bfe0da814330492f1cb5bc78264df9a934b755fff2ab1ee7d131
-- Terminology SHA-256: f8fe687d84e0f94bf60ff131f378174666af4290ec08022170f140be52cacaf1
import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual

#doc (Manual) "역전과 결정성" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

두 사람이 같은 상태에서 같은 프로그램의 종료하는 실행을 각각 유도한다. 두 증명은 중간 상태에 서로 다른 이름을 붙인다. 최종 결과를 비교하려면 먼저 그 중간 상태들이 같음을 증명해야 한다. 이 예는 귀납 성질을 어떻게 고르느냐의 문제를 드러내며, 같은 문제는 타입 시스템과 컴파일러에 대한 증명에서도 나타난다.

# 증거에 대한 귀납
%%%
tag := "ch03-s1"
%%%

같은 상태 $`\sigma`에서 시작하는 `x := 1; x := 2`의 유도 두 개를 생각하자. $`D`에서는 중간 상태를 $`\sigma_1`, 최종 상태를 $`\sigma'`이라 하자. 두 번째 유도 $`E`에서는 $`\sigma_2`와 $`\sigma''`을 쓴다. 아래의 각 잎은 대입 규칙의 인스턴스다.

$$`D:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad\dfrac{}{\sigma_1\vdash x:=2\Downarrow\sigma'}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma'}`

$$`E:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_2}\qquad\dfrac{}{\sigma_2\vdash x:=2\Downarrow\sigma''}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma''}`

같은 상태에서 두 번째 대입의 실행을 비교하려면 먼저 $`\sigma_1=\sigma_2`가 필요하다. 이 예에서는 두 왼쪽 잎이 모두 $`\sigma[x\mapsto1]`을 준다. 오른쪽 잎들은 $`\sigma'=\sigma_1[x\mapsto2]`와 $`\sigma''=\sigma_2[x\mapsto2]`를 준다. 3.2절에서는 첫 번째 명령 자체가 반복문일 수 있으므로, 중간 상태를 같다고 놓으려면 귀납가정이 필요할 것이다.

유도는 [1회차, 정의 1.5](chapter-01/index.html#ch01-s4)에서처럼, 그 높이는 [2회차, 2.4절](chapter-02/index.html#ch02-s4)에서처럼 쓴다. 위의 각 대입 잎의 높이는 0이고, 순차 합성의 뿌리의 높이는 1이다.

[1회차, 1.5절](chapter-01/index.html#ch01-s5)을 실행 트리에 적용하자. $`\forall D,\ P(D)`를 증명하려면, 이제 귀납가정은 2회차 정의 2.1의 직접적인 실행 전제에 대한 것이 된다. 반복문의 전제는 뿌리에 있는 명령과 정확히 같은 명령에 대한 것일 수 있지만, 그 전제 트리의 높이는 더 작다. 구문만에 대한 귀납으로는 본문에 대한 가정은 얻어도 반복문의 다음 실행에 대한 가정은 얻지 못한다.

역전([A.3](imp-card/index.html#imp-a3))은 규칙 적용과 반대 방향으로 작동한다. $`\sigma\vdash c_1;c_2\Downarrow\sigma'`이 유도 가능하면 그 마지막 규칙은 순차 규칙일 수밖에 없다. 따라서 $`\sigma\vdash c_1\Downarrow\sigma_1`과 $`\sigma_1\vdash c_2\Downarrow\sigma'`의 유도를 갖는 상태 $`\sigma_1`이 존재한다. [2회차, 명제 2.2](chapter-02/index.html#ch02-s3)가 보이듯이, 각 역전은 하나의 특정한 유도에서 중간 상태를 복원한다. 조건문에 대해서는 [단일 조건 규칙](chapter-02/index.html#ch02-s2)이 그 결론을 갖는 유일한 정의 규칙이다. $`I`의 실행을 역전하면 $`B(b,\sigma)`가 선택한 가지 $`k`의 실행을 복원한다. 두 파생 규칙은 가드의 두 값에 대한 실행을 구성한다.

순차 규칙에 대해서, $`D`를 아래에 보인 두 전제로 이루어진 유도라 하자. 귀납 단계는 다음 형태를 띤다.

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash c_2\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash(c_1;c_2)\Downarrow\sigma')`

$`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이고 $`B(b,\sigma)=\mathsf{true}`일 때, $`D`가 반복 진행 규칙으로 끝난다고 하자. 그 마지막 전제 $`\sigma_1\vdash W\Downarrow\sigma'`은 $`W`의 또 다른 실행이다.

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash W\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash W\Downarrow\sigma')`

이 원리는 높이에 대한 귀납으로 정당화된다. 각 자연수 $`h`에 대해, 높이가 $`h`인 모든 유도 $`D`에 대해 $`P(D)`를 증명한다. 이때 높이가 더 작은 모든 유도에 대해서는 $`P`가 이미 성립한다고 가정한다. 높이의 정의에 따라 $`D`의 각 직접 실행 하위 유도의 높이는 많아야 $`h-1`이므로, 이 가정은 마지막 규칙이 요구하는 귀납가정을 정확히 공급한다.

# 두 유도의 비교
%%%
tag := "ch03-s2"
%%%

*보조정리 3.1 (대입의 결과).* 모든 $`\sigma,x,e,\sigma'`에 대해, $`\sigma\vdash x:=e\Downarrow\sigma'`이면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다.

*증명.* 결론에 대입이 있는 규칙은 A.5의 규칙 중 대입 규칙뿐이다. 따라서 $`\sigma\vdash x:=e\Downarrow\sigma'`의 유도는 그 규칙 하나로만 이루어지고, 그 결론이 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`을 강제한다. $`\square`

*정리 3.2 (결정성).* 모든 $`c,\sigma,\sigma',\sigma''`에 대해, $`\sigma \vdash c \Downarrow \sigma'`이고 $`\sigma \vdash c \Downarrow \sigma''`이면 $`\sigma' = \sigma''`이다.

모든 유도 $`D`에 대해 $`D`에 대한 귀납으로 $`P(D)`를 증명한다. 귀납 성질은 다음과 같다.

$$`P(D)\coloneqq\forall \sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''.`

$`\sigma,c,\sigma'`은 $`D`의 결론 $`\sigma\vdash c\Downarrow\sigma'`에서 읽는다. $`\sigma''`에 대한 한정사는 $`P(D)` 안에 있다. 따라서 각 전제의 귀납가정은 모든 최종 상태에 대해 성립한다. 두 번째 유도에서 대응하는 전제의 최종 상태에서 그 가정을 구체화할 수 있다.

*순차.* $`D`가 순차 규칙으로 끝난다고 하자. 그러면 $`c=c_1;c_2`이고, 어떤 상태 $`\sigma_1`에 대해 $`D`의 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다. 이들의 귀납가정은 다음과 같다. 1단계의 $`\sigma''`과 구별하기 위해 속박된 상태를 $`\sigma'''`이라 부른다.

$$`\begin{aligned}
P(D_1)&:\quad\forall \sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow \sigma_1=\sigma''',\\
P(D_2)&:\quad\forall \sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''.
\end{aligned}`

1. $`P(D)`를 증명하기 위해 $`\sigma''`을 고정하고 두 번째 유도 $`E:\sigma\vdash(c_1;c_2)\Downarrow\sigma''`이 있다고 가정한다. $`\sigma'=\sigma''`을 보여야 한다. $`E`의 마지막 규칙은 순차 규칙일 수밖에 없다. 역전하면 상태 $`\sigma_2`와 전제 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`, $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 얻는다.
2. $`E_1`에 $`\sigma'''=\sigma_2`로 $`P(D_1)`을 적용한다. 그러면 $`\sigma_1=\sigma_2`를 얻는다.
3. 이 등식을 써서 $`E_2`를 다시 쓴다. 이제 이것은 $`\sigma_1\vdash c_2\Downarrow\sigma''`을 증명한다.
4. 다시 쓴 $`E_2`에 $`\sigma'''=\sigma''`로 $`P(D_2)`를 적용한다. 그러면 $`\sigma'=\sigma''`을 얻는다.

3단계는 $`\sigma_1=\sigma_2`가 완전한 상태 사이의 등식이어야 한다. $`c_2`가 `y := z`이고 $`x,y,z`가 서로 다르다고 하자. $`\sigma_1(x)=\sigma_2(x)`만 안다면 $`E_2:\sigma_2\vdash y:=z\Downarrow\sigma''`을 $`\sigma_1`에서 시작하는 유도로 바꿀 수 없다. $`\sigma''(y)=\sigma_2(z)`가 $`\sigma_1(z)`와 다를 수 있기 때문이다. 가정 $`P(D_1)`은 $`\sigma_1=\sigma_2`를 함수로서(A.2) 주므로, $`E_2`는 이미 $`\sigma_1\vdash c_2\Downarrow\sigma''`의 유도다.

*skip, 대입, 조건문.* skip의 경우 skip 규칙이 $`D`로부터 $`\sigma'=\sigma`를, $`E`로부터 $`\sigma''=\sigma`를 준다. 대입의 경우 $`D`와 $`E`에 보조정리 3.1을 적용하면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]=\sigma''`을 얻는다. 조건문의 경우 $`k`를 $`B(b,\sigma)`가 선택한 명령이라 하자. $`D`의 전제는 $`D_1:\sigma\vdash k\Downarrow\sigma'`이고, $`P(D_1):\forall \sigma''',\ (\sigma\vdash k\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''`이다. 두 번째 유도 $`E`를 역전하면 같은 $`k`에 대해 $`E_1:\sigma\vdash k\Downarrow\sigma''`을 얻는다. $`B`는 가드와 공통의 처음 상태의 함수이기 때문이다. $`\sigma''`과 $`E_1`에 $`P(D_1)`을 적용한다.

*반복 종료.* $`D`가 반복 종료 규칙으로 끝나면 $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이다. 반복 진행 규칙은 $`B(b,\sigma)=\mathsf{true}`를 요구할 것이다. 그러므로 두 번째 유도 $`E`도 반복 종료 규칙을 쓰고, 따라서 $`\sigma''=\sigma=\sigma'`이다.

*반복 진행.* $`D`가 반복 진행 규칙으로 끝난다고 하자. 그러면 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이고(본체를 $`c_1`로 쓰는 것은 $`c`가 명령 전체를 가리키기 때문이다), $`D`는 어떤 상태 $`\sigma_1`에 대해 $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash W\Downarrow\sigma'`을 준다. 그 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\quad\forall \sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow \sigma_1=\sigma''',\\
P(D_2)&:\quad\forall \sigma''',\ (\sigma_1\vdash W\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''.
\end{aligned}`

1. $`\sigma''`을 고정하고 $`E:\sigma\vdash W\Downarrow\sigma''`이라 가정한다. $`\sigma'=\sigma''`을 보여야 한다. $`B(b,\sigma)=\mathsf{true}`이므로 $`E`는 $`B(b,\sigma)=\mathsf{false}`를 요구하는 반복 종료 규칙으로 끝날 수 없다. 따라서 $`E`는 반복 진행 규칙으로 끝나고, 역전하면 어떤 상태 $`\sigma_2`에 대해 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`와 $`E_2:\sigma_2\vdash W\Downarrow\sigma''`을 얻는다.
2. $`E_1`에 $`\sigma'''=\sigma_2`로 $`P(D_1)`을 적용한다. 그러면 $`\sigma_1=\sigma_2`를 얻는다.
3. 이 등식으로 $`E_2`를 다시 써서 $`\sigma_1\vdash W\Downarrow\sigma''`을 얻는다.
4. 다시 쓴 $`E_2`에 $`\sigma'''=\sigma''`로 $`P(D_2)`를 적용한다. 그러면 $`\sigma'=\sigma''`을 얻는다.

$`D_2`에 대한 가정은 바로 같은 명령 $`W`에 대한 것이다. 명령 구문에 대한 귀납으로는 그런 가정을 얻을 수 없다.

이로써 모든 유도 $`D`에 대해 $`P(D)`가 증명된다. 정리 3.2의 두 유도가 주어지면, 최종 상태 $`\sigma''`과 두 번째 유도 $`E`에 $`P(D)`를 적용하여 $`\sigma'=\sigma''`을 결론짓는다. $`\square`

귀납 전에 $`\sigma''`을 고정해 두면 어떻게 될까? $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 더 약한 귀납 성질은 다음과 같을 것이다.

$$`P_{\sigma''}(D)\coloneqq (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''.`

순차의 경우 이것은 $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow \sigma_1=\sigma''`을 준다. 그러나 $`E_1`은 $`\sigma_2`에서 끝난다. 처음의 예에서 $`c_1`은 $`x`에 1을 대입하므로 $`\sigma_2=\sigma[x\mapsto1]`인 반면 $`\sigma''=\sigma_2[x\mapsto2]`이다. $`\sigma_2(x)=1`이고 $`\sigma''(x)=2`이므로 $`E_1`은 그 전제를 공급할 수 없다. $`P` 안에서 최종 상태에 대해 한정하면 여기서 $`\sigma_2`를 쓸 수 있다.

# 정리의 범위
%%%
tag := "ch03-s3"
%%%

$`x\neq y`이고 명령이 `x := y; y := x + 1`인 경우를 생각하자. $`\sigma(y)=\sigma'(y)=5`인 두 상태 $`\sigma`와 $`\sigma'`을 잡는다. 두 실행 모두 $`x`에 5, $`y`에 6을 남기고 끝난다. $`\sigma`와 $`\sigma'`이 제3의 변수 $`z`에서 다르면 최종 상태도 $`z`에서 다르다. 따라서 정리 3.2에서 “같은 처음 상태”는 완전한 함수로서의 같음을 뜻한다.

결정성은 최종 상태가 *많아야 하나*라고 말한다. [1회차, 따름정리 1.4](chapter-01/index.html#ch01-s5)가 평가 판단을 결정적이라 불렀듯이, 각 처음 상태에서 최종 상태가 많아야 하나인 명령을 *결정적*이라 부른다. 정리 3.2는 모든 IMP 명령이 결정적이라고 말한다. 예를 들어 $`W=\mathsf{while\ true\ do\ skip}`이라 하자. [2회차, 2.4절](chapter-02/index.html#ch02-s4)의 최소 높이 논증은 이 반복문에 종료하는 유도가 없음을 증명한다. 최종 상태의 공집합도 유일성 주장을 만족한다.

*부분 함수*는 각 입력에 대해 많아야 하나의 출력을 준다. 어떤 입력에서는 출력이 없을 수도 있다. 그 *그래프*는 입력–출력 쌍의 집합이다. 명령 $`c`를 고정하자. 정리 3.2에 따라 각 상태 $`\sigma`에 대해 $`\sigma\vdash c\Downarrow\sigma'`인 상태 $`\sigma'`의 집합은 공집합이거나 원소가 하나다. 그러므로 $`\sigma\vdash c\Downarrow\sigma'`인 쌍 $`(\sigma,\sigma')`은 어떤 부분 함수의 그래프를 이룬다. $`\sigma`에서 유일한 $`\sigma'`이 있으면 그것을 택하고, 없으면 함수를 정의하지 않은 채로 둔다.

*다음* 구성에 대한 진술에서는 개별 걸음을 비교해야 한다. 그 증명은 [5회차](chapter-05/index.html#ch05-s2)의 전이 규칙을 살펴본다. 지금의 정리는 최종 상태를 갖는 두 실행이 주어진 뒤에야 적용된다.

# 연습문제
%%%
tag := "ch03-s4"
number := false
%%%

*3.1.* $`c_1;c_2`에 대한 증명에서, $`c_2`의 실행에 대한 귀납가정을 한정사까지 포함해 써라. 그 가정을 쓸 수 있게 해 주는 등식이 어디에 있는지 짚어라.

*3.2.* $`c`의 어떤 결과든 허용하는 규칙 하나와, 처음 상태에서 $`d`의 어떤 결과든 허용하는 규칙 하나를 갖는 명령 `choose c or d`를 추가하라. 변수가 하나인 반례를 주어라. 선택 명령의 경우를 조건문의 경우와 같은 방식으로 쓰고, 조건문의 경우의 문장 중 대응하는 것이 없는 문장을 찾아라.

*3.3.* 가드, 가지, 처음 상태가 같은 조건문의 유한한 실행 두 개는, 두 가지가 모두 결정적일 때 서로 일치함을 증명하라.

*더 나아간 문제.* 제안된 명령 `if b then c else d`에 규칙을 하나 더 준다. $`B(b,\sigma)=\mathsf{false}`이면 이 규칙은 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma`을 결론짓는다. 가지를 어떻게 고르든 결정성이 보존되는가? 두 가지가 모두 결정적이라고 가정할 때, 확장된 조건문의 종료하는 결과가 많아야 하나이기 위한 거짓 가지에 대한 정확한 조건을 주어라.

::::proofExercise
$`c;d`의 두 실행이 $`\sigma`에서 시작하여 각각 $`\tau`와 $`\upsilon`에서 끝난다. 두 유도를 사용하여 $`\tau=\upsilon`을 증명하라.

:::disclosure
힌트

두 번째 순차 유도를 역전하라. 두 중간 상태를 μ와 ν라 부르자.
:::

:::disclosure
전제

σ에서 시작하는 c의 두 실행에 첫 번째 귀납가정을 적용하라. μ = ν를 얻는다.
:::

:::disclosure
결론

이 등식을 대입하라. 이제 d의 두 실행은 같은 상태에서 시작하므로, 두 번째 귀납가정이 τ = υ를 준다.
:::

:::disclosure
증명 개요

$`D:\sigma\vdash c\Downarrow\sigma'`에 대해 $`P(D)\coloneqq\forall \sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''`으로 두라. $`\sigma''`을 귀납 성질 안에서 한정하면 첫 번째 귀납가정을 중간 상태에서, 두 번째를 최종 상태에서 적용할 수 있다.
:::
::::

# 세미나 읽기
%%%
tag := "ch03-s5"
number := false
%%%

*정의 · 10분.* 중간 상태에 서로 독립적으로 이름을 붙여 순차 유도 두 개를 그려 보자. 정리의 바깥쪽 전칭 한정사를 소리 내어 읽어 보자.

*공동 증명 · 30분.* 첫 번째 트리에 대한 귀납 성질을 써 보자. 한 사람은 두 번째 트리를 역전하고, 다른 사람은 첫 번째 가정을 적용하고, 세 번째 사람은 등식을 대입하여 두 번째 가정을 적용하게 하자.

*증명 검토 · 20분.* 가드가 참인 반복문에 대해 같은 논증을 되풀이하자. 명령 구문에 대한 귀납에서는 정확히 어느 가정이 빠지는지 찾아보자. 연습문제 3.2로 증명을 시험해 보자.

*진행자 힌트.* 두 번째 명령의 각 전제에서 시작 상태에 표시를 하자. 두 번째 귀납가정을 고정해 두고, 그 인자가 무엇을 증명해야 하는지 물어보자.

# 해답과 더 읽을거리
%%%
tag := "ch03-s6"
number := false
%%%

*3.1.* 그 가정은 $`\forall \sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''`이다. 역전은 $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 준다. 첫 번째 가정이 $`\sigma_1=\sigma_2`를 주므로, 대입으로 $`\sigma'''=\sigma''`에서의 전제가 얻어진다.

*3.2.* $`x`에 0을 대입하는 것과 1을 대입하는 것 중에서 고르는 명령을 택하라. 두 선택 규칙은 같은 상태에서 모두 적용되고, 두 가지의 결과는 $`x`에서 다르다. 역전은 두 규칙을 올바르게 나열한다. 실패하는 것은 두 번째 유도 $`E`가 $`D`와 같은 선택 규칙을 썼다는 추론이다. 한 가지에 대한 귀납가정을 다른 가지의 실행에 적용할 수 없다. 조건문의 경우에서 이것은 선택된 명령을 식별하는 문장, 곧 “같은 $`k`에 대해, $`B`는 가드와 공통의 처음 상태의 함수이기 때문이다”에 해당한다.

*3.3.* A.5의 단일 규칙을 써서 각 조건문 유도를 역전하라. 각각은 선택된 명령 $`k`의 실행을 준다. $`B(b,\sigma)`는 $`b`와 $`\sigma`의 함수이므로 둘은 같은 $`k`를 선택한다. 그 가지의 결정성이 두 최종 상태가 같음을 준다.

*더 나아간 문제.* 가드가 항상 거짓이고, 거짓 가지가 `x := 1`이며, 처음 상태가 $`\sigma(x)=0`인 경우를 택하라. 조건 규칙은 거짓 가지를 선택하여 $`\sigma[x\mapsto1]`을 내지만, 추가된 규칙은 $`\sigma`를 낼 수 있다. 따라서 각 가지가 그 자체로 결정적이라는 증명만으로는 적용 가능한 두 규칙 사이의 충돌 가능성이 남는다.

정확한 조건은 다음과 같다. 가드가 거짓인 모든 상태 $`\sigma`와 모든 $`\sigma'`에 대해, 거짓 가지가 $`\sigma`에서 $`\sigma'`으로 실행되면 $`\sigma' = \sigma`이다. 필요성은 두 조건문 결과를 모두 유도하고 확장된 조건문의 결정성을 이용하면 얻는다. 충분성을 위해 한 상태에서 시작하는 유도 한 쌍을 생각하자. 가드가 참이면 두 유도 모두 참 가지를 쓰도록 강제되고, 거기에는 가정한 가지의 결정성이 적용된다. 가드가 거짓이면 추가 규칙이 곧바로 $`\sigma`를 돌려주고, 이 조건이 보통의 거짓 가지의 어떤 결과도 $`\sigma`가 되도록 강제한다. 발산하는 거짓 가지는 그 입력에서 추가 의무를 지우지 않는다. 새 규칙이 종료하는 유일한 가능한 결과를 준다.

_The Hitchhiker’s Guide to Logical Verification_ §9.4에서 귀납적 술어의 도입과 제거를 비교해 보라. 기계로 검증한 증명을 읽을 때는 귀납 뒤에 어떤 변수가 전칭 한정된 채 남는지 확인하라. [Lean 강의 자료.](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709)

*더 읽을거리 · 유계 실행.* 연료 한계를 받는 인터프리터는 유도를 찾는 탐색을 제한한다. 이 인터프리터가 지정된 유도 높이까지만 탐색하고, 완전한 트리를 구성했을 때에만 결과를 낸다고 하자. 한계를 늘리면 이전에는 얻을 수 없던 결과가 드러날 수 있다. 어떤 결과가 트리로 보증되고 나면, 같은 입력에서 더 큰 성공적 실행이 다른 상태를 보증할 수는 없다. 두 트리에 정리 3.2를 적용하면 보고된 상태가 같음을 얻는다. 한계가 있는 탐색의 실패로부터 최종 상태가 존재하지 않는다고 추론하려면, 성공할 수 있는 모든 트리가 그 한계 안에 들어간다는 사실도 알아야 한다. 원천 명령의 크기만으로 정당화된 한계는, 반복 횟수가 입력에 의존하는 반복문에 대해 이 사실을 줄 수 없다.

# 출처와 형식화
%%%
tag := "ch03-notes"
number := false
%%%

실행 관계는 Xavier Leroy의 컴파일러 검증 강의에 나오는 명령의 여섯 큰걸음 규칙으로 정의된다(IMP, A.5에 제시된 대로). Nipkow와 Klein은 자신들의 IMP에 대해 대응하는 정리를 _Concrete Semantics_ §7.2.5에서 증명한다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 3.1.* 자체 진술. Lean으로 검사됨 ([`assignmentResult`](lean/Determinacy.html#assignmentResult) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *정리 3.2.* 자체 진술. CS 보조정리 7.9에 대응한다. Lean으로 검사됨 ([`deterministic`](lean/Determinacy.html#deterministic) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).

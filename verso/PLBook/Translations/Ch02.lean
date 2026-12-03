-- English SHA-256: 79cee8f2a3791a56d0bb140b9c7fcc123a9858622a31c9d49023b99965ceaeca
-- Terminology SHA-256: c44dd512a02e2a93f15463fc315cfe6de1a24fca9d6721bdf69206f476d97686
import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual

#doc (Manual) "명령의 큰걸음 의미론" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

명령은 뒤따르는 식이 쓸 수 있는 값을 바꿀 수 있다. $`x`의 처음 값이 8이면 `x := 1; y := x + 3`을 실행한 뒤 $`y`는 4가 된다. 두 번째 대입은 중간 상태를 읽는다. 이 장은 그 상태를 유도 안에 명시적으로 드러낸다.

# 구문, 가드, 상태
%%%
tag := "ch02-s1"
%%%

$`\mathrm{eval}(e,\sigma)`와 $`\sigma[x\mapsto n]`은 1장 정의 1.2–1.3에서와 같이 쓴다. 예를 들어 $`\sigma(x)=1`인 상태에서 검사 $`x\le2`는 참이다.

조건식은 여섯 가지 형태 중 하나다.

$$`b ::= \mathsf{true}\mid\mathsf{false}\mid(e_1=e_2)\mid(e_1\le e_2)\mid\neg b\mid(b_1\land b_2).`

그 값 $`B(b,\sigma)`는 불리언이다. 가드 안에서 $`\mathsf{true}`와 $`\mathsf{false}`는 상수식이고 $`=, \le, \neg, \land`는 언어의 기호다. 상수를 평가하면 $`B(\mathsf{true},\sigma)=\mathsf{true}`, $`B(\mathsf{false},\sigma)=\mathsf{false}`이다. 이 등식들과 아래에 나오는 모든 측면 조건 $`B(b,\sigma)=\ldots`의 오른쪽에서 $`\mathsf{true}`와 $`\mathsf{false}`라는 이름은 메타 수준의 두 불리언 값을 나타낸다. 예를 들어 $`B(x\le2,\sigma)=\mathsf{true}`는 정수 $`\sigma(x)`와 2가 $`\sigma(x)\le2`를 만족할 때, 그리고 그때에 한해 성립한다. 비교는 두 피연산자의 $`\sigma`에서의 정숫값을 검사한다. 부정은 참과 거짓을 맞바꾼다. 논리곱은 두 피연산자가 모두 참을 돌려줄 때, 그리고 그때에 한해 참을 돌려준다. 프로그램에서 $`e_1<e_2`는 $`\neg(e_2\le e_1)`의, $`e_1\ne e_2`는 $`\neg(e_1=e_2)`의, $`b_1\lor b_2`는 $`\neg(\neg b_1\land\neg b_2)`의 약기다.

$$`c ::= \mathsf{skip}\mid x:=e\mid(c_1;c_2)\mid
\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\mid
\mathsf{while}\ b\ \mathsf{do}\ c.`

조건문이나 반복문을 제어하는 조건식을 그 *가드*(guard)라 한다.

괄호는 중첩된 명령의 파싱을 정한다. 상태는 *모든* 이름의 값을 기록한다. 나머지 좌표는 초기 상태와 같다고 이해하기만 하면, 바뀐 좌표만 주어도 최종 상태가 정해진다.

# 실행 관계
%%%
tag := "ch02-s2"
%%%

실행 규칙은 명령에 대한 *운영적 의미론*을 준다. 먼저 끝까지 종료하는 완전한 실행을 하나의 판단으로 기술한다. [5.1절](chapter-05/index.html#ch05-s1)에서는 한 걸음 뒤에 실행할 것이 무엇이 남는지를 기술할 것이다.

1장에서는 평가를 $`\sigma\vdash e\Downarrow n`으로 썼다. 명령 $`c`에 대해 *실행 판단* $`\sigma\vdash c\Downarrow\sigma'`은 $`c`를 상태 $`\sigma`에서 시작하면 상태 $`\sigma'`에서 종료한다고 주장한다.

*정의 2.1 (실행 판단).* *큰걸음 의미론*에서 판단은 계산 전체를 그 결과와 연결한다. 다음 여섯 규칙이 $`\sigma\vdash c\Downarrow\sigma'`을 정의한다. 이 판단은 유한한 유도가 있을 때, 그리고 그때에 한해 성립한다. skip은 상태를 그대로 둔다. 대입은 정의 1.3의 함수 $`\mathrm{eval}`을 써서 우변을 초기 상태에서 평가한다. 정리 1.1에 따라, 대입되는 값에 대한 식의 유도를 요구해도 정확히 같은 갱신이 나온다. 규칙은 마찬가지로 가드를 $`B`로 계산한다. *순차 합성*은 두 번째 명령을 첫 번째 명령의 최종 상태에서 실행한다. 순차 규칙은 두 전제를 중간 상태 $`\sigma_1`로 묶는다.

$$`\frac{}{\sigma\vdash\mathsf{skip}\Downarrow\sigma}\qquad
\frac{}{\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]}`

$$`\frac{\sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash d\Downarrow\sigma'}{\sigma\vdash(c;d)\Downarrow\sigma'}`

$`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`에 대해, $`k`는 $`B(b,\sigma)`가 참이면 $`c`를, 그렇지 않으면 $`d`를 나타낸다고 하자. 조건 규칙은 하나뿐이다.

$$`\frac{\sigma\vdash k\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}`

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`라 쓰자. 아래 규칙의 선 위에 있는 가드 검사는 *측면 조건*이다. 불리언 함수를 계산하여 각 등식을 확인한다. 선 위의 실행 판단, 곧 규칙의 실행 전제만이 하위 유도를 요구한다. 가드가 거짓이면 반복이 끝난다. 가드가 참이면 본문의 실행과, 본문의 최종 상태에서 시작하는 반복문의 추가 실행이 모두 필요하다.

$$`\frac{B(b,\sigma)=\mathsf{false}}{\sigma\vdash W\Downarrow\sigma}\qquad
\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash W\Downarrow\sigma'}{\sigma\vdash W\Downarrow\sigma'}`

이 여섯 규칙을 각각 skip 규칙, 대입 규칙, 순차 규칙, 조건 규칙, 반복 종료 규칙, 반복 진행 규칙이라 부른다.

반복 진행 규칙에서 본문을 실행하면 $`\sigma_1`이 나온다. 재귀 전제는 $`\sigma_1`에서 가드를 다시 검사한다. 그 전제의 명령은 뿌리의 명령과 구문적으로 똑같다. 따라서 유한한 유도에 같은 명령이 붙은 노드가 여러 개 있을 수 있다.

*조건문, 참과 거짓의 경우.* $`B(b,\sigma)`의 값을 고정하면 *파생 규칙*이 된다. 그 사례는 각각 단일 조건 규칙을 한 번 적용해 얻어진다. 두 파생 규칙 모두 명령에 가드 $`b`를 남겨 두고 그 값을 측면 조건으로 기록한다.

$$`\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}
\qquad
\frac{B(b,\sigma)=\mathsf{false}\quad \sigma\vdash d\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}`

왼쪽 규칙에서는 선택된 명령이 $`c`이므로, 주어진 그 유도가 조건 규칙의 전제를 채운다. 오른쪽 규칙은 $`d`로 같은 계산을 하면 얻는다. 거꾸로, 결론이 조건문인 규칙은 단일 조건 규칙뿐이다. 따라서 $`\sigma\vdash I\Downarrow\sigma'`의 유도를 역전하면, 두 불리언 값을 구분하기 전에도 선택된 명령 $`k`에 대한 $`\sigma\vdash k\Downarrow\sigma'`의 유도가 나온다.

규칙은 제안된 결과를 검사하는 방법으로 읽을 수 있다. 서로 다른 이름 $`x,y`에 대해 $`(\sigma(x),\sigma(y))=(2,5)`인 상태에서 `if x < y then x := y else y := x`를 생각하자. A.4에 따라 가드 $`x<y`는 $`\neg(y\le x)`의 약기다. $`5\le2`가 거짓이므로 가드는 참이고, 따라서 $`k`는 `x := y`이며 단일 조건 규칙은 $`\sigma\vdash x:=y\Downarrow\sigma'`의 유도를 요구한다. 최종 상태는 대입 규칙이 정한다. 좌표는 `(5,5)`이고 다른 이름은 모두 그대로다. 이 추론은 `(5,2)` 같은 틀린 후보를 걸러낸다. 그 후보가 처음의 두 정수를 모두 담고 있어도 마찬가지다.

규칙을 아래에서 위로 읽는다고 해서 언제나 곧바로 끝나는 절차가 되지는 않는다. 알려진 입력 상태에서 반복문의 트리를 만들려면, 가드가 마지막에 적용될 수 있는 규칙을 정한다. 가드가 참이어도 새로운 반복문 판단이 전제로 남는다. 올바른 규칙을 거듭 고르면 처리할 의무가 무한히 늘어날 수 있다. 실행 판단은 이런 가지가 모두 닫히는 유한 트리를 요구한다. 반면 *완성된* 후보 트리가 주어지면, 모든 노드를 그 생성자와 국소적인 가드 조건에 비추어 유한한 순회로 검사할 수 있다.

# 순차 합성
%%%
tag := "ch02-s3"
%%%

*유도의 예.* $`x \neq y`이고 $`\sigma(x) = 8`이라 하고, $`\sigma_1 = \sigma\left\lbrack {x\mapsto 1} \right\rbrack`, $`\sigma' = \sigma_1\left\lbrack {y\mapsto 4} \right\rbrack`로 놓자. 대입 규칙에서 $`\sigma \vdash x \mathrel{:=} 1 \Downarrow \sigma_1`을 얻는다. $`\sigma_1(x) = 1`이므로 덧셈의 등식에서 $`\operatorname{eval}\left( {x + 3,\sigma_1} \right) = 4`이고, 대입 규칙에서 $`\sigma_1 \vdash y \mathrel{:=} x + 3 \Downarrow \sigma'`을 얻는다. 순차 규칙이 이 두 유도를 결합한다. 특히 $`\sigma'(x) = 1`, $`\sigma'(y) = 4`이고, 그 밖의 이름 $`z`에 대해 $`\sigma'(z) = \sigma(z)`이다. 두 번째 계산에서 $`\sigma_1`을 $`\sigma`로 바꾸면 11이 나온다. 이는 서로 이어지지 않은 전제 트리 쌍을 알아내는 데 유용하다.

$$`\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad
\dfrac{}{\sigma_1\vdash y:=x+3\Downarrow\sigma'}}
{\sigma\vdash(x:=1\,;\,y:=x+3)\Downarrow\sigma'}`

뿌리에서 위로 읽으면 바로 이 $`\sigma_1`이 두 전제가 공유하는 상태로 복원된다.

*명제 2.2 (순차 역전).* 모든 명령 $`c,d`와 상태 $`\sigma,\sigma'`에 대해,

$$`\sigma \vdash c\ \text{;}\ d \Downarrow \sigma'\Longleftrightarrow\exists \sigma_1 \in \Sigma,\; (\sigma \vdash c \Downarrow \sigma_1) \land (\sigma_1 \vdash d \Downarrow \sigma').`

여기서 $`\exists`는 “…가 존재한다”라고 읽고, $`\land`는 같은 상태에 대해 성립해야 하는 두 주장을 잇는다. 두 주장이 모두 성립하는 상태 $`\sigma_1`을 *증인*(witness)이라 한다.

*증명.* $`D`가 $`\sigma\vdash(c;d)\Downarrow\sigma'`의 유도라고 하자. 그 마지막 규칙을 살펴본다.

1. $`D`의 결론에 있는 명령은 순차 합성이다. 정의 2.1의 여섯 규칙 가운데 결론에 순차 합성이 있는 것은 순차 규칙뿐이다. 역전(1장, §1.3)에 의해 $`D`는 명령 $`c,d`와 상태 $`\sigma,\sigma'`에 순차 규칙을 적용한 것으로 끝난다.
2. 그 규칙의 전제는 어떤 상태 $`\sigma_1`에 대한 $`\sigma\vdash c\Downarrow\sigma_1`과 $`\sigma_1\vdash d\Downarrow\sigma'`이다. 두 전제의 유도가 오른쪽 변의 증인이 된다.
3. 거꾸로, 오른쪽 변에서 주어진 상태 $`\sigma_1`과 $`\sigma\vdash c\Downarrow\sigma_1`, $`\sigma_1\vdash d\Downarrow\sigma'`의 유도를 택한다. 순차 규칙을 적용한다. 두 부분 트리가 모두 유한하므로 이 트리도 유한하다. $`\square`

명제 2.2는 순차 합성의 모든 유도가 이러한 상태를 포함한다고 말한다. 서로 다른 두 트리의 증인을 비교하는 것은 3장의 주제다.

중간 상태는 두 끝점에 없는 정보를 담고 있더라도 결론에서는 가려진다. 구체적인 예로 `x`를 0으로 초기화하고 `x := 1; x := 0`을 실행하자. 초기 상태와 최종 상태 모두 `x`의 값이 0이다. 둘 중 어느 것도 순차 규칙이 요구하는 증인이 될 수 없다. 첫 번째 대입의 결론이 그 좌표에서 1을 강제하기 때문이다. 숨은 상태에는 두 번째 전제가 받아야 할 정보가 정확히 들어 있다.

# 유한한 반복 유도
%%%
tag := "ch02-s4"
%%%

$`W`를 `while x < 1 do x := x + 1`이라 하고, $`\sigma(x) = 0`인 초기 상태 $`\sigma`를 택하자. [A.4](imp-card/index.html#imp-a4)에 따라 $`e_1<e_2`는 $`\neg(e_2\le e_1)`의 약기이므로, 이 가드는 $`\neg(1\le x)`를 검사한다. $`\sigma_1 = \sigma\left\lbrack {x\mapsto 1} \right\rbrack`이라 쓰자. $`\sigma`에서 가드는 참이고 본문에는 $`\sigma_1`로 끝나는 대입 유도가 있다. $`\sigma_1`에서 가드는 거짓이므로 반복 종료 규칙이 $`\sigma_1 \vdash W \Downarrow \sigma_1`을 준다. 가드를 $`b`라 쓰면 트리에서 두 검사를 모두 볼 수 있다.

$$`\frac{B(b,\sigma)=\mathsf{true}\qquad
\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad
\dfrac{B(b,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}
{\sigma\vdash W\Downarrow\sigma_1}`

*실행 유도의 높이.* 마지막 규칙에 실행 전제가 없으면 유도의 높이는 0이다. 그렇지 않으면 직접 실행 하위 유도 가운데 가장 큰 높이에 1을 더한 값이다.

이 예에서 대입 규칙과 반복 종료 규칙으로 끝나는 유도는 각각 높이가 0이다. 이 둘을 반복 진행 규칙으로 잇는 유도의 높이는 1이다. 불리언 검사는 정의 2.1의 측면 조건이다.

이 관계는 종료하는 실행에 관한 정보를 준다. $`\Omega=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`라 쓰자. 결론이 $`\sigma\vdash\Omega\Downarrow\sigma'` 꼴인 유한 트리는 없다. 그런 트리가 있다고 가정하고, 두 끝점 $`\sigma,\sigma'`에 대해 높이가 가장 작은 것을 택하자. 반복문 판단을 결론으로 하는 규칙은 반복 종료 규칙과 반복 진행 규칙뿐이다. 반복 종료 규칙은 $`B(\mathsf{true},\sigma)=\mathsf{false}`를 요구하지만 상수의 값은 참이므로, 마지막 규칙은 반복 진행 규칙이다. 그 본문 전제는 어떤 상태 $`\sigma_1`에 대한 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma_1`이다. skip 판단을 결론으로 하는 규칙은 skip 규칙뿐이므로 역전에 의해 $`\sigma_1=\sigma`이다. 따라서 그 반복 전제는 $`\sigma\vdash\Omega\Downarrow\sigma'`, 즉 똑같은 판단이고, 높이의 정의에 의해 그 하위 유도의 높이는 더 작다. 이는 높이가 가장 작은 트리를 택했다는 데 모순된다. [1장 따름정리 1.2](chapter-01/index.html#ch01-s5)가 예견했듯이 실행은 전체적이지 않아도 결정적일 수 있다. 이 반복문에는 최종 상태가 없고, 3장에서는 각 명령이 주어진 입력에서 최종 상태를 많아야 하나만 가짐을 보일 것이다. 무한 경로에 대한 긍정적인 설명은 5장에서 다룬다.

# 연습문제
%%%
tag := "ch02-s5"
number := false
%%%

*2.1.* $`\sigma(x) = 2`에서 시작하여 서로 다른 이름에 대해 `y := x; x := x + y`를 실행하라. 중간 상태와 최종 상태 전체를 $`\sigma`의 갱신으로 써라.

*2.2.* `skip; d`와 $`d`가 종료하는 초기–최종 상태 쌍이 같음을 증명하라.

*2.3.* 2.4절의 반복 유도를 $`\sigma(x) = - 1`에서 시작하여 구성하라. 각 반복 규칙은 몇 번 쓰이는가?

*심화 문제.* 서로 다른 이름에 대한 동시 대입 `(x,y) := (e,f)`를 추가하라. 두 식을 입력 상태에서 평가하는 큰걸음 규칙을 주어라. 이것이 `x`와 `y`를 맞바꿀 때의 결과를 유도하라. 연속된 두 대입 `x := y; y := x`가 정확히 언제 그와 같은 결과를 내는지 특징지어라.

::::proofExercise
모든 값이 0인 상태 $`\sigma`에서 `x := 1; y := x + 3`의 실행을 유도하라. 유도를 뿌리에서부터 읽어 중간 상태를 복원하라.

:::disclosure
힌트

두 명령 사이의 상태를 골라라.
:::

:::disclosure
전제

첫 번째 대입은 $`\sigma_1=\sigma[x\mapsto1]`을 준다. 두 번째는 $`\sigma_1(x)`를 읽으므로 $`\sigma'=\sigma_1[y\mapsto4]`를 준다.
:::

:::disclosure
결론

순차 합성이 $`\sigma_1`에서 두 전제를 결합하여 $`\sigma\vdash(x:=1;\ y:=x+3)\Downarrow\sigma'`를 유도한다.
:::

:::disclosure
증명 개요

두 대입 공리를 잎으로 쓰고 순차 규칙으로 이어 붙인다. 뿌리에서 위로 읽으면 왼쪽 잎은 $`\sigma_1=\sigma[x\mapsto1]`에서 끝나고 오른쪽 잎은 그 상태에서 시작한다. 두 번째 대입이 1을 읽고 4를 계산하는 곳이 바로 여기다.
:::
::::

# 세미나 읽기
%%%
tag := "ch02-s6"
number := false
%%%

*정의 · 10분.* 상태 갱신과 순차 규칙을 써 보자. 처음 값은 8로 주고 중간 상태에는 이름을 붙이지 말자.

*공동 증명 · 30분.* 참가자 두 명에게 2.3절의 대입을 유도하게 하자. 두 번째 사람은 첫 번째 결론을 읽고 자신의 입력을 고른다. 두 전제를 결합하고 명제 2.2를 두 방향으로 증명하자.

*증명 검토 · 20분.* 대입의 순서를 바꿔 보자. 어느 전제가 여전히 예전 입력을 갖고 있는지 찾아보자. 독자 한 명에게 2.4절의 반복 종료를 재구성하게 하자.

*진행자 힌트.* 처음, 중간, 최종이라는 이름을 붙인 상태 열 세 개를 적자. 식을 평가하기 전에 각 판단을 두 끝점에 대응시키자.

# 해답과 더 읽을거리
%%%
tag := "ch02-s7"
number := false
%%%

*2.1.* 중간 상태는 $`\sigma_1 = \sigma\left\lbrack {y\mapsto 2} \right\rbrack`이다. $`\sigma_1(x)`와 $`\sigma_1(y)`가 모두 2이므로 최종 상태는 $`\sigma_1\left\lbrack {x\mapsto 4} \right\rbrack`이다. 갱신된 두 좌표 밖의 모든 이름은 원래 값을 유지한다.

*2.2.* 명제 2.2에서 증인 $`\sigma_1`이 나온다. skip 규칙을 역전하면 $`\sigma_1 = \sigma`가 강제되어 $`\sigma \vdash d \Downarrow \sigma'`이 남는다. 반대 방향에서는 $`\sigma_1 = \sigma`로 택하고, skip 규칙과 $`d`에 대해 주어진 유도를 쓴 다음 순차 규칙을 적용한다.

*2.3.* 첫 번째 본문 실행은 $`x`를 0으로, 두 번째는 1로 만든다. 최종 상태에서 위로 올라가며 반복 종료 규칙을 한 번, 반복 진행 규칙을 두 번 적용하여 증명을 만든다. 각 반복 진행에는 그 자신의 본문 유도도 필요하다.

*심화 문제.* `a = eval(e,σ)`, `b = eval(f,σ)`라 하자. 새 규칙은 이 명령이 `σ`에서 `σ[x ↦ a][y ↦ b]`로 실행된다고 결론짓는다. 명령 전제는 없다. 두 식은 이미 `σ`에서 평가되었고, 목적지 이름이 서로 다르므로 두 갱신의 순서가 어느 쪽이든 같은 상태가 나온다. 맞바꿈에서는 `e = y`, `f = x`를 대입한다. 그 결과 상태는 두 이름에서 각각 `σ(y)`와 `σ(x)`의 값을 갖고, 다른 이름은 모두 옛 값을 유지한다.

순차 합성에서는 첫 번째 대입이 `σ₁ = σ[x ↦ σ(y)]`를 만든다. 두 번째 대입은 `σ₁(x) = σ(y)`를 읽어 그 값을 `y`에 쓴다. 따라서 그 결과는 두 위치 모두 `σ(y)`를 갖는다. `y`에서 동시 대입의 결과와 같아야 하므로 `σ(x) = σ(y)`가 강제된다. 거꾸로 이 등식이 성립하면, 두 목적지 각각과 그 밖의 모든 이름에서 비교하여 전체 상태가 같음을 증명한다. 서로 다른 목적지에 대한 갱신의 교환성만으로는 식을 순차적으로 평가하는 것이 정당화되지 않는다.

*더 읽을거리 · 명령의 재배열과 재결합.*

상태 갱신은 두 쓰기를 언제 재배열할 수 있는지 알아내는 짧은 계산을 준다. 서로 다른 이름 `x`와 `y`, 정수 `a`와 `b`를 고정한다. `x`에 `a`를, `y`에 `b`를 반대 순서로 쓸 때 얻는 상태를 비교하자. 결과 함수가 같음을 증명하려면 임의의 이름 `z`를 택한다. 그것이 `x`이면 두 함수 모두 `a`를 돌려준다. `y`이면 둘 다 `b`를 돌려준다. 다른 모든 조회는 두 함수 모두에서 원래 상태에 이른다. 이로써 서로 다른 좌표에 *이미 정해진 정수*를 쓰는 경우의 교환성이 증명된다.

명령에 대한 대응하는 주장에는 더 많은 것이 필요하다. `x`가 0인 상태에서 `x := 1; y := x`를 실행하자. 두 쓰기는 서로 다른 이름을 다루지만 두 번째 우변은 정수를 첫 번째로 갱신된 상태에서 얻는다. 순서를 뒤집으면 `y`는 0을 받는다. 따라서 명령 구문에 대한 교환성의 증명은, 각 우변이 다른 쓰기 뒤에도 같은 정수를 내놓는다는 것을 정당화해야 한다. 어느 명령도 상대 식의 자유 변수를 쓰지 않을 때는 일치 보조정리(1장, 보조정리 1.3)가 이 사실을 준다. 이는 혼동하기 쉬운 두 질문을 갈라 놓는다. 어느 좌표가 갱신을 받는가, 그리고 어느 좌표가 쓸 정수를 정하는가.

명제 2.2로 재결합을 짧게 증명할 수 있다. `(c₁; c₂); c₃`의 유도를 두 번 역전하여 상태 `σ₁`, `σ₂`를 드러낸다. 이때 `c₁`은 초기 상태에서 `σ₁`로, `c₂`는 `σ₁`에서 `σ₂`로, `c₃`은 `σ₂`에서 최종 상태로 실행된다. 뒤의 두 유도를 먼저 조립하면 `σ₁`에서의 `c₂; c₃`의 유도가 된다. 이를 첫 유도와 결합하면 `c₁; (c₂; c₃)`의 실행을 얻는다. 역방향은 같은 세 조각을 반대 묶음으로 다시 조립한다. 이 논증은 트리의 내부 모양을 바꾸되 중간 *상태*와 구성 계산의 순서는 보존한다.

정수 좌표 두 개에 대한 중간 상태의 계산은 다음과 같다. 첫 번째 명령은 왼쪽 좌표를 오른쪽에 복사하고, 두 번째 명령은 현재의 두 값을 더해 왼쪽 좌표에 넣는다. 두 번째 함수에 처음 입력을 주면 합에 원래의 오른쪽 좌표가 남을 것이다.

두 처음 값을 $`(a,b)`라 쓰면 계산은 $`(a,b)\mapsto(a,a)\mapsto(a+a,a)`이다.

*더 읽을거리 · 대입 규칙.*

정리 1.1에 따라 식 전제를 명시적으로 둔 대입 규칙도 가능하다.

$$`\frac{\sigma \vdash e \Downarrow n}{\sigma \vdash x \mathrel{:=} e \Downarrow \sigma[x\mapsto n]}`

예를 들어 $`\sigma(x)=3`이면 `x := x + 4`의 전제는 $`n=7`을 준다. 결론은 그 정수를 얻은 뒤에야 옛 상태를 갱신한다. 어느 형태든 같은 최종 상태를 유도한다. 식 유도가 주어지면 정리 1.1은 그 결과를 대입 규칙의 값과 동일시한다. 거꾸로 이 정리는 그 계산된 값에 대한 유도를 제공한다. 정의 2.1에 제시한 대입 규칙은 3장에서 명령 유도를 셀 때 쓰는 것이다. 식 전제를 기록하면 전체 유도에 부분 트리가 하나 더해진다.

Winskel은 대입 규칙에서 우변의 값을 식 전제로 얻는다(20쪽). Nipkow와 Klein은 명령 실행을 $`(c,s)\Rightarrow t`로 쓰고 대입 규칙의 결론에서 평가기 `aval a s`를 곧바로 쓴다(78쪽). [Winskel, §2.4](https://doi.org/10.7551/mitpress/3054.001.0001) · [Concrete Semantics, §7.2.1, 그림 7.1](https://concrete-semantics.org/concrete-semantics.pdf#page=88)

*더 읽을거리 · 반복 횟수 세기.*

위의 증가 반복문에 대해서는 무관한 변수들의 값을 고정하지 않고도 필요한 규칙 사용 횟수를 셀 수 있다. `x`의 처음 값이 정수 `j ≤ 1`이면 본문 실행 횟수는 `1 − j`이다. 이를 그 자연수에 대한 귀납법으로 증명하라. 0에서는 옛 값이 이미 1이다. 가드가 거짓이므로 반복 종료 규칙이 대입 없는 유도를 준다. 양의 거리에서는 옛 값이 1보다 작다. 대입 규칙은 그 값을 1 늘리고 다른 모든 조회는 보존하며, 새 거리는 이전 거리에서 1을 뺀 값이다. 귀납가정이 그 중간 상태에서 시작하는 완전한 반복 유도를 준다. 대입과 재귀 유도를 반복 진행 규칙 아래에 놓는다. 이로써 트리를 구성하는 동시에 그 본문 실행 횟수를 센다.

처음 값이 1보다 크면 가드는 역시 거짓이고 최종 값은 처음 값이다. 따라서 반복문이 모든 정수에서 종료하는데도 사후 조건 `x = 1`에는 입력 가정이 필요하다. 임의의 입력에 대한 결과는 `x = max(j,1)`이며, 나머지 좌표는 원래 상태에서 그대로 물려받는다. 추적 한 번만으로는 이 두 명세의 차이가 드러나지 않는다.

단일 조건 규칙의 출처 제시는 [IMP 언어 카드](imp-card/index.html#imp-sources)를 보라. 다른 산술 모델을 쓰는 연습문제는 _The Hitchhiker’s Guide to Logical Verification_ §9.3을 보라. [강의 자료](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709)

# 출처와 형식화
%%%
tag := "ch02-notes"
number := false
%%%

가드, 명령, 여섯 실행 규칙은 Leroy의 IMP를 따른다. Nipkow와 Klein은 자신들의 실행 관계에 대해 순차 합성의 동치를 유도한다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics, 81–82쪽](https://concrete-semantics.org/concrete-semantics.pdf)

* *조건문, 참과 거짓의 경우.* 자체 진술. CS IfTrue, IfFalse에 대응한다. Lean으로 검사됨 ([`ifTrue`](lean/Determinacy.html#ifTrue), [`ifFalse`](lean/Determinacy.html#ifFalse) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *명제 2.2.* 자체 진술. CS §7.2.3에 대응한다. Lean으로 검사됨 ([`sequenceExecution`](lean/Determinacy.html#sequenceExecution) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).

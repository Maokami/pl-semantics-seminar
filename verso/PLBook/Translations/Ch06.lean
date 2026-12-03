-- English SHA-256: 6b3ecface8385dcf4e6cfb1471cc488e82162bb2ac603dfe0e4e0b698e1ca311
-- Terminology SHA-256: 4fbc21643750802a56cbc950eb3c5fe4b4c7460464ef92cbb0fe2cc66ca2374d
import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual

#doc (Manual) "종료하는 실행의 동치" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

2장은 종료하는 실행을 트리로 나타낸다. 5장은 skip에서 끝나는 경로로 나타낸다. 순차 합성에서 트리는 피연산자마다 자식 하나를 두지만, 경로는 첫 명령이 실행되는 동안 둘째 명령을 잔여 명령 안에 간직한다. 두 그림을 맞추려면 더 큰 명령 안에서 명령을 실행하는 것에 관한 보조정리가 필요하다.

# 순차 합성 안의 경로
%%%
tag := "ch06-s1"
%%%

2장의 판단들(정의 2.1)과 5장 §5.2를 쓴다. 순차 합성의 오른쪽 명령은 고정하고 왼쪽은 빈칸으로 둔다. 빈칸을 남은 명령 $`c`로 채우면 $`c;k`가 된다. 이 빈칸이 있는 순차 합성을 접미사 $`k`를 가진 *순차 합성 문맥*이라 한다. 이 장에서 $`k`는 임의의 명령이며, A.5에서처럼 가드가 선택한 가지가 아니다. 경로를 따라 있는 모든 명령에 이 연산을 적용하되 상태는 바꾸지 않는 것을 *경로 올리기*라 한다.

아주 작은 추적으로, 대입 `x := 2`가 상태 `σ`에서 `σ₁ = σ[x ↦ 2]`의 skip으로 가는 경우를 보자. 접미사는 `y := x`로 고정한다. 올리기를 하면 결합된 명령의 전이 한 번이 나오며, 그 목표는 상태 `σ₁`에서의 `skip; y := x`이다. `x`와 `y`가 서로 다른 이름이면 이 시점에서 증명은 `y`가 *옛* 값을 가진다는 것을 여전히 안다. 올려진 경로에서는 접미사의 전이가 쓰이지 않았다. skip을 제거한 뒤에야 다음 대입이 이미 갱신된 `x`를 읽는다.

*보조정리 6.1 (올리기).* $`\left\langle {c,\sigma} \right\rangle\rightarrow^{n}\left\langle {c',\sigma'} \right\rangle`이면

$$`\left\langle {c\ \text{;}\ k,\sigma} \right\rangle\rightarrow^{n}\left\langle {c'\ \text{;}\ k,\sigma'} \right\rangle.`

*증명.* 경로를 따라 있는 각 구성에서 그 명령을 접미사 $`k`를 가진 순차 합성으로 바꾼다. 원래의 각 간선은 5장 정의 5.1의 올리기 규칙에 의해 정확히 한 간선이 된다. $`n = 0`이면 변환된 끝점이 일치한다. 이 구성은 모든 중간 상태를 보존한다. $`\square`

특히 $`c' = \mathsf{skip}`이면 올려진 경로의 마지막 구성에는 *여전히 접미사가 들어 있다*. 한 걸음 더 나아가면 $`\left\langle {\mathsf{skip}\text{;}\ k,\sigma'} \right\rangle`에서 $`\left\langle {k,\sigma'} \right\rangle`로 간다. 이 걸음을 잊으면 끝점이 이어지지 않는 경로 조각이 생긴다.

이 구성은 이어 붙이기와 어울린다. 앞부분의 계산을 어떤 잔여 `c'`와 상태 `σ₁`에서 두 경로로 쪼갰다면, 두 경로를 따로 올려도 상태 `σ₁`에서 같은 절단점 `c'; k`가 나온다. 거기서 이어 붙이면 올려진 전체 경로를 얻는다. 이 관찰 덕분에 독자는 접미사의 동작을 묶음마다 다시 찾지 않고도 편리한 중간 계산 어디에서든 걸음을 묶을 수 있다. 또한 규칙의 비대칭도 설명한다. 5장 정의 5.1에는 왼쪽 명령이 끝나지 않았을 때 오른쪽 명령의 걸음을 올리는 규칙이 없으므로, 순차 합성 문맥에서 바뀌는 명령은 언제나 왼쪽이다.

# 실행 트리에서 경로로
%%%
tag := "ch06-s2"
%%%

*정리 6.2 (종료하는 실행의 동치).* 모든 $`c,\sigma,\sigma'`에 대해 $`\sigma \vdash c \Downarrow \sigma'`이 성립할 필요충분조건은 $`\left\langle {c,\sigma} \right\rangle\rightarrow^{*}\left\langle {\mathsf{skip},\sigma'} \right\rangle`이다.

정방향에서는 주어진 실행 유도에 대해 귀납법을 쓴다. $`D:\sigma\vdash c\Downarrow\sigma'`에 대한 귀납 성질은

$$`P(D)\coloneqq\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

skip에서는 간선이 없는 경로를 취한다. 대입에서는 갱신 걸음 하나를 취한다. 조건문에서는 선택된 가지의 걸음을 취하고, 가지의 귀납가정이 주는 경로를 덧붙인다.

*순차 합성 경우.*

1. $`P(D):\langle c_1;c_2,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`을 보여야 한다. $`D:\sigma\vdash(c_1;c_2)\Downarrow\sigma'`의 마지막 규칙은 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`을 준다. 귀납가정은 $`P(D_1):\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`과 $`P(D_2):\langle c_2,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이다.
2. 5장 보조정리 5.4에 따라 이 경로들의 길이 $`i,j`를 고른다. 첫 경로에 접미사 $`c_2`로 보조정리 6.1을 적용한다. 그러면 $`i`걸음에 $`\langle\mathsf{skip};c_2,\sigma_1\rangle`에 이른다.
3. 맨 앞의 skip을 버린다. 이것은 한 걸음으로 $`\langle c_2,\sigma_1\rangle`에 이르며, 둘째 귀납가정의 시작 구성과 정확히 같다.
4. 둘째 경로를 덧붙인다. 결과 경로는

$$`\langle c_1;c_2,\sigma\rangle\to^i\langle\mathsf{skip};c_2,\sigma_1\rangle
\to\langle c_2,\sigma_1\rangle\to^j\langle\mathsf{skip},\sigma'\rangle.`

길이는 $`i+1+j`이다. 보조정리 5.4가 필요한 유한 경로를 준다. $`c_1`이 이미 skip이면 $`i=0`이지만 skip을 버리는 간선은 여전히 필요하다.

*반복문 경우.* 가드가 거짓이면 skip으로 가는 탈출 간선을 취한다. 가드가 참이면 반복문을 $`W`, 본체를 $`a`, 본체의 결과를 $`\sigma_1`이라 쓴다. 작은걸음 반복문 순환 규칙은 먼저 $`\left\langle {a\ \text{;}\ W,\sigma} \right\rangle`로 간다. 본체의 귀납가정을 그 문맥으로 올리고, $`\sigma_1`에서 skip을 버린 다음, $`\sigma_1`에서 시작하는 반복문의 재귀적 귀납가정을 덧붙인다. 두 귀납가정은 $`\langle a,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`과 $`\langle W,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이다. 두 가정 모두 자식 유도에 관한 것이므로 귀납법은 정당하다. 이로써 정방향이 증명된다.

예로 `x = 0`인 상태에서 `while x < 1 do x := x + 1`을 쓰자. 이 반복문을 $`W`, 대입을 $`a`, $`\sigma_1=\sigma[x\mapsto1]`이라 쓴다. 네 간선은

$$`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle\to\langle\mathsf{skip};W,\sigma_1\rangle
\to\langle W,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_1\rangle.`

# 경로에서 실행 트리로
%%%
tag := "ch06-s3"
%%%

역방향에서는 경로 길이에 대해 귀납법을 쓴다. 5장 보조정리 5.4에 따라 각 유한 경로에는 어떤 길이 $`j`가 있다. 귀납 성질은

$$`Q(j)\coloneqq\forall c,\sigma,\sigma',\quad
\langle c,\sigma\rangle\to^j\langle\mathsf{skip},\sigma'\rangle\ \Longrightarrow\ \sigma\vdash c\Downarrow\sigma'.`

더 짧은 경로에 귀납가정을 적용하려면, 복원된 실행을 한 간선만큼 뒤로 확장할 수 있어야 한다.

*보조정리 6.3 (한 걸음 전의 실행).* $`\left\langle {c,\sigma} \right\rangle\rightarrow\left\langle {d,\sigma_1} \right\rangle`이고 $`\sigma_1 \vdash d \Downarrow \sigma'`이면 $`\sigma \vdash c \Downarrow \sigma'`이다.

*증명.* 걸음의 유도에 대해 귀납법을 쓰되, 최종 상태 $`\sigma'`은 임의로 둔다. $`\langle c,\sigma\rangle`에서 $`\langle d,\sigma_1\rangle`로 가는 간선에 대한 성질은 $`\forall \sigma',\ (\sigma_1\vdash d\Downarrow\sigma')\Rightarrow(\sigma\vdash c\Downarrow\sigma')`이다. 대입에서는 잔여 명령이 skip이므로 역전으로 $`\sigma' = \sigma_1`을 얻는다. 대입 규칙이 결과를 준다. 끝난 왼쪽 skip을 버리는 경우에는 순차 합성 규칙으로 skip 유도를 앞에 붙인다. 조건문에서는 알려진 검사와 가지의 유도를 쓴다. 거짓인 반복문 탈출에서는 skip에 대한 역전과 반복문 탈출 규칙을 쓴다.

참인 반복문 걸음에서 잔여 명령은 본체 다음에 반복문이 온 것이다. 그 큰걸음 순차 합성을 역전하여 중간 상태, 본체 유도, 반복문 유도를 복원한다. 정확히 이것들을 반복문 순환 규칙의 전제로 쓴다.

마지막으로 걸음이 올려진 것이라 하자. $`c=c_1;k`, $`d=c_1';k`이고 전제는 $`\left\langle {c_1,\sigma} \right\rangle\rightarrow\left\langle {c_1',\sigma_1} \right\rangle`이다. 주어진 $`c_1'\ \text{;}\ k`의 실행을 역전하여 어떤 $`\sigma_2`에 대해 $`\sigma_1 \vdash c_1' \Downarrow \sigma_2`와 $`\sigma_2 \vdash k \Downarrow \sigma'`을 얻는다. 전제의 귀납가정은 $`\forall \sigma',\ (\sigma_1\vdash c_1'\Downarrow\sigma')\Rightarrow(\sigma\vdash c_1\Downarrow\sigma')`이다. 이를 $`\sigma_2`에 적용하여 $`\sigma \vdash c_1 \Downarrow \sigma_2`를 얻는다. 그 실행을 $`\sigma_2`에서의 접미사와 잇는다. 이 경우들이 작은걸음 규칙을 모두 소진한다. $`\square`

정리 6.2를 마치자. 길이 0에서는 끝점이 일치한다. $`c=\mathsf{skip}`이고 $`\sigma=\sigma'`이다. skip 규칙이 필요한 실행을 준다. 길이 $`j+1`에서는 첫 간선이 $`\langle d,\sigma_1\rangle`에 이른다고 하자. 나머지 경로는 길이가 $`j`이고 $`\langle\mathsf{skip},\sigma'\rangle`에서 끝난다. $`Q(j)`를 $`d,\sigma_1,\sigma'`에 적용하여 $`\sigma_1\vdash d\Downarrow\sigma'`을 얻는다. 그러면 보조정리 6.3이 $`\sigma\vdash c\Downarrow\sigma'`을 준다. $`\square`

방금 계산한 경로를 거꾸로 따라가 보자. 마지막 구성에서는 skip 규칙이 최종 상태로의 실행을 증명한다. 그 앞의 걸음은 가드가 거짓인 반복문에서 왔다. skip의 실행을 역전하면 시작 상태와 최종 상태가 식별되므로, 반복문 탈출 규칙이 앞 구성의 실행을 증명한다. 그 앞의 skip 버리기는 skip 규칙을 왼쪽 자식으로 하는 순차 합성 실행을 만들어 되돌린다. 이 단계에서는 갱신된 상태에서의 `skip; W`에 대한 큰걸음 트리가 있다. 올려진 대입 걸음을 되돌리면 이를 옛 상태에서의 `(x := x + 1); W`에 대한 트리로 바꿔야 한다.

방금 언급한 두 상태가 바로 보조정리 6.3이 구성과 임의의 *공통* 최종 상태에 관한 것인 이유이다. 기존 순차 합성 트리를 역전하면 특정한 중간 상태가 나온다. 이 예에서는 왼쪽 skip이 그 중간 상태를 갱신된 상태로 강제한다. 거기서 끝나는 대입 규칙을 붙이고, 오른쪽 부분트리는 보존하며, 순차 합성을 다시 짓는다. 마지막으로 처음의 참인 가드를 써서 반복문 순환 규칙을 복원한다. 거꾸로 가는 각 단계는 같은 최종 목표를 가진 새 유도를 구성하며, 어느 것도 대입이 수행한 상태 갱신의 역을 요구하지 않는다.

# 끝점이 기록하는 것
%%%
tag := "ch06-s4"
%%%

이 정리는 가능한 *종료하는 최종 상태*를 식별한다. 유도의 높이를 경로의 길이와 동일시하지는 않는다. 연속된 두 대입에서 두 잎의 높이는 모두 0이고 순차 합성 트리의 높이는 1이다(2장 §2.4). 경로의 길이는 3이다. 두 번의 쓰기와 skip 버리기이다. 또한 종료하는 실행이 없을 때 이 정리만으로 무한 경로가 구성되지도 않는다. 5장은 특정 프로그램에 대해 명시적인 무한 증인을 제시했다.

끝점 정리는 오로지 끝점으로만 서술된 사실을 옮길 수 있다. 예를 들어 같은 초기 구성에서 skip으로 가는 작은걸음 경로 둘이 각각 상태 `σ'`과 `σ''`에서 끝난다고 하자. 역방향 함의는 같은 명령과 초기 상태에 대한 유도 둘을 준다. 3장의 결정성이 `σ' = σ''`을 낳는다. 이것은 *종단 결과*의 유일성에 대한 다른 증명이다. 이것만으로 첫 작은 걸음의 유일성이 따라 나오지는 않는다. 다른 전이 체계는 나중에 다시 만나는 두 경로로 갈라질 수 있다. 두 경로가 같은 종단 상태를 가지면서도 초기 구성에는 후속자가 둘일 수 있다.

# 연습문제
%%%
tag := "ch06-s5"
number := false
%%%

*6.1.* 순차 합성된 두 대입의 작은 걸음을 세어라. 대응하는 큰걸음 트리의 크기를 규칙 적용 횟수로 구하라.

*6.2.* 보조정리 6.3의 참인 반복문 경우에서 큰걸음 규칙에 필요한 세 전제를 상태와 함께 써라.

*6.3.* 어떤 올리기 보조정리가 $`\left\langle {a,\sigma} \right\rangle\rightarrow^{n}\left\langle {\mathsf{skip},\sigma'} \right\rangle`이면 $`\left\langle {a\ \text{;}\ k,\sigma} \right\rangle\rightarrow^{n}\left\langle {k,\sigma'} \right\rangle`이라고 주장한다. $`n = 0`에서 반박하고 진술을 고쳐라.

*추가 문제.* 대입 전이를 새 잔여 명령 `pending(x,v)`을 거치는 두 전이로 바꾼다. 첫째는 현재 상태에서 식을 평가하여 그 정수 값 `v`를 기록하고, 둘째는 `v`를 쓰고 skip으로 간다. 반복문이 없는 소스 명령에 대해 이 정제가 종료하는 최종 상태를 보존함을 정당화하고 경로 길이의 변화를 계산하라.

::::proofExercise
$`c_1;c_2`의 실행 트리가 주어졌을 때 그 작은걸음 경로를 구성하라. 중간 상태는 그 경로의 어디에 나타나는가?

:::disclosure
증명 개요

트리에서 출발할 때는 실행 유도에 대해 귀납법을 쓴다. skip에서 끝나는 경로에서 출발할 때는 그 길이에 대해 귀납법을 쓰고, 보조정리 6.3으로 첫 간선 전의 실행을 복원한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch06-s6"
number := false
%%%

*정의 · 10분.* 중간 상태 $`\sigma_1`을 가진 순차 합성 트리를 그린다. 그 옆에 길이 $`i,j`인 유한 경로 둘을 놓는다.

*공동 증명 · 30분.* 간선이 둘인 경로에 대해, 이어서 모든 유한 경로에 대해 보조정리 6.1(올리기)을 증명한다. 참가자 한 명에게 순차 합성 경우의 두 경로를 연결하고 추가된 간선에 이름을 붙이게 한다.

*증명 검토 · 20분.* 올려진 걸음에 대한 역방향을 복원한다. 길이 0인 경로의 경우를 확인하고, 이 정리가 끝점에 대해 무엇을 확립하는지 말한다.

*진행자 힌트.* 한 구성에서 접미사를 가리고 왼쪽 걸음을 수행한 다음 접미사를 되돌린다. 마지막 잔여 명령을 둘째 경로의 원하는 시작과 비교한다.

# 해답과 더 읽을거리
%%%
tag := "ch06-s7"
number := false
%%%

*6.1.* 각 대입은 간선 하나를 쓴다. 둘 사이의 skip을 버리는 데 하나가 더 들어 간선은 셋이다. 트리에는 대입 규칙 적용이 둘, 순차 합성 규칙 적용이 하나 있다. 여기서는 두 수가 모두 셋이다. `skip; skip`에서는 간선 하나로 충분하지만 실행 트리에는 여전히 규칙 적용이 셋 있다.

*6.2.* $`\sigma`에서 가드가 성립하고, 본체는 $`\sigma`에서 $`\sigma_1`까지 실행되며, 반복문은 $`\sigma_1`에서 $`\sigma'`까지 실행된다. 가드는 걸음에서 온다. 두 실행 유도와 $`\sigma_1`은 잔여 순차 합성의 역전에서 온다.

*6.3.* $`a = \mathsf{skip}`, $`\sigma = \sigma'`으로 둔다. 간선이 없는 경로는 $`\mathsf{skip}\text{;}\ k`를 구문적으로 바꾸지 않는다. 올바른 결론은 $`n`간선으로 $`\mathsf{skip}\text{;}\ k`에 이르거나 $`n + 1`간선으로 $`k`에 이른다는 것이다.

*추가 문제.* `⟨x := e,σ⟩`에서 갱신된 상태의 skip으로 가는 옛 대입 간선을 `⟨pending(x,eval(e,σ)),σ⟩`로 가는 간선과 원래 끝점으로 가는 다른 간선으로 바꾼다. 새 구문은 소스 프로그램에서 쓸 수 없고, 그 유일한 규칙은 보류된 갱신을 수행하는 것이다. 순차 합성 안에서는 첫 간선을 올리고, 이어서 둘째 간선도 같은 왼쪽 피연산자 문맥을 통해 올린다. 어떤 규칙도 관계없는 접미사가 그 사이에 실행되는 것을 허용하지 않는다. 조건문 선택과 skip 버리기는 원래 간선을 유지한다.

종료하는 옛 경로를 따라가며 바로 이 대입 간선들, 곧 둘러싼 순차 합성을 통해 올려진 것들까지 바꾼다. 반대 방향에서는, 활성 위치에 있는 도달 가능한 모든 pending 명령이 직전의 식 평가에서 생겼고 다음에 쓰기를 수행하도록 강제된다. 이런 쌍마다 하나의 옛 간선으로 묶는다. 이렇게 하면 같은 두 끝점이 나오며 양방향의 보존이 성립한다. 원래 경로의 길이가 `i`이고 대입을 `j`번 실행하면 정제된 경로의 길이는 `i + j`이다. 선택된 가지에 있는 대입을 센다. 택하지 않은 가지에 구문적으로 있는 대입은 0으로 센다.

*더 읽을거리 · 걸음 수 세기.* 정방향 구성은 존재 증명에 더해 비용 점화식을 준다. 큰걸음 유도에, 그 구성으로 얻은 작은걸음 경로의 길이를 대응시킨다. 길이는 skip에서 0이고 대입에서 1이다. 조건문에서는 선택된 가지의 길이에 1을 더한다. 순차 합성에서는 두 자식 유도의 길이를 더하고 skip을 버리는 한 걸음을 더한다. 탈출하는 반복문에는 가드 걸음 하나를 계상한다. 순환하는 반복문에는 가드 걸음, 본체 경로, skip을 버리는 걸음, 재귀적으로 구성된 반복문 경로를 계상한다. 이 양들은 모두 *유한한 부분유도*로 계산되므로 점화식은 잘 정초되어 있다.

중간 관찰이 의미를 갖게 하려면 경로가 무엇을 드러내는지 명시해야 한다. 모든 대입이 대입된 정수를 출력한다고 하자. 출력을 지우면 프로그램 `skip`과 `x := x`는 같은 상태를 보존한다. 출력된 수를 기록하는 관찰자는 이 둘을 구별할 수 있다. 두 의미론에서 이런 관찰의 동치를 복원하려면 해당 출력을 나르는 큰걸음 판단과 강화된 대응 정리의 증명이 필요하다. 지금의 정리는 결론이 종료와 결과 상태만 묻기 때문에 skip에서 상태가 일치하는 것으로 충분하다.

# 출처와 형식화
%%%
tag := "ch06-notes"
number := false
%%%

Leroy는 이 IMP 규칙들에 대해 두 함의를 증명하며, 보조정리 6.3이 역방향 함의의 핵심 단계이다. Nipkow와 Klein은 그들의 전이 규칙에 대해 같은 끝점 동치를 증명한다. [출처와 증명 참고문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3.1](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 6.1.* 이 책에서 정식화했다. Lean으로 검사됨 ([`liftLength`](lean/Paths.html#liftLength) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *정리 6.2.* 출처: Leroy의 IMP, 실행과 전이의 대응. CS 따름정리 7.16에 대응한다. Lean으로 검사됨 ([`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *보조정리 6.3.* 출처: Leroy의 IMP, 전이 전의 실행. Lean으로 검사됨 ([`executionBeforeStep`](lean/Paths.html#executionBeforeStep) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).

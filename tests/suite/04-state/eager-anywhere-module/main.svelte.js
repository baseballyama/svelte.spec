let n = $state(0);
export function f() {
	return [$state.eager(n + 1), $state.eager(n) ? 1 : 0];
}

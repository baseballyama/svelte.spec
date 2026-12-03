export function f(a = $derived.by(() => 1)) {
	return a;
}

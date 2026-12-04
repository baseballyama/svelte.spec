export function f(g) {
	const d = $derived(g(async () => await 1));
	return d;
}

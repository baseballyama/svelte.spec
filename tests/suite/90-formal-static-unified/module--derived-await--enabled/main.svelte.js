export async function f(p) {
	const d = $derived(await p);
	return d;
}

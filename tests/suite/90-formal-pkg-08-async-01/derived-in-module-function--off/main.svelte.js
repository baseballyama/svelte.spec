const p = Promise.resolve(1);
export async function f() {
	const x = $derived(1 + (await p));
	return () => x;
}

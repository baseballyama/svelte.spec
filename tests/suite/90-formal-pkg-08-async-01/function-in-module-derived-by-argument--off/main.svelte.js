const p = Promise.resolve(1);
export async function f() {
	const x = $derived.by(await p);
	return () => x;
}

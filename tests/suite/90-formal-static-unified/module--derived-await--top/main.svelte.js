const p = Promise.resolve(1);
const d = $derived(await p);
export function f() {
	return d;
}

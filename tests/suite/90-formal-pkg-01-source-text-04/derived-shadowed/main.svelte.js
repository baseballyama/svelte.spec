const d = 1;
export function f() {
	const d = $derived(1);
	return () => d;
}
export { d };

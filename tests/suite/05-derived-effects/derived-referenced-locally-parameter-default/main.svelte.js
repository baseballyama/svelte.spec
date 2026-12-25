export function f(
	a = () => {
		let w = $derived(1);
		return w;
	}
) {
	return a;
}

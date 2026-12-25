export function f(
	a = () => {
		let w = $state(1);
		return w;
	}
) {
	return a;
}

export function f() {
	const a = 1;
	return () => ([, a] = [1, 2]);
}

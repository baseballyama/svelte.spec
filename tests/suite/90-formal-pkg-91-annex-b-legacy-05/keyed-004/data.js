export function make() {
	const o0 = { id: 1, n: 6, m: 2 };
	const o1 = { id: 2, n: 6, m: 2 };
	const o2 = [o0, o1];
	const o3 = [o1, o0];
	return { a: o2, r: o3 };
}

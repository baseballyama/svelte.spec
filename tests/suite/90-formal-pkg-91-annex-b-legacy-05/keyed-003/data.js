export function make() {
	const o0 = { id: 1, n: 9, m: 4 };
	const o1 = { id: 2, n: 3, m: 5 };
	const o2 = { id: 3, n: 7, m: 8 };
	const o3 = [o0, o1, o2];
	const o4 = [o2, o0, o1];
	return { a: o3, r: o4 };
}

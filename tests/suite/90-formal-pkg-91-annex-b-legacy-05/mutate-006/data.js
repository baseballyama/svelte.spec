export function make() {
	const o4 = { q: 1 };
	const o3 = { n: 3, m: 2, p: o4 };
	const o2 = { q: 6 };
	const o1 = { n: 8, m: 3, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o0 };
}

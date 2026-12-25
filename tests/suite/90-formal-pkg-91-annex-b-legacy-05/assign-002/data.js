export function make() {
	const o4 = { q: 8 };
	const o3 = { n: 8, m: 2, p: o4 };
	const o2 = { q: 3 };
	const o1 = { n: 2, m: 4, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o0 };
}

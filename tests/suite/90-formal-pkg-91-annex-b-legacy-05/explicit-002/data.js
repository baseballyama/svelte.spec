export function make() {
	const o4 = { q: 8 };
	const o3 = { n: 1, m: 8, p: o4 };
	const o2 = { q: 5 };
	const o1 = { n: 2, m: 6, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

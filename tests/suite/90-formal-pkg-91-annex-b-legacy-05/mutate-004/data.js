export function make() {
	const o4 = { q: 4 };
	const o3 = { n: 4, m: 8, p: o4 };
	const o2 = { q: 6 };
	const o1 = { n: 5, m: 4, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o0 };
}

export function make() {
	const o4 = { q: 9 };
	const o3 = { n: 7, m: 3, p: o4 };
	const o2 = { q: 1 };
	const o1 = { n: 5, m: 5, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o0 };
}

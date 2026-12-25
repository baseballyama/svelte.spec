export function make() {
	const o4 = { q: 2 };
	const o3 = { n: 2, m: 5, p: o4 };
	const o2 = { q: 2 };
	const o1 = { n: 6, m: 5, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

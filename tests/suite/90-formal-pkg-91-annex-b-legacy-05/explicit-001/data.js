export function make() {
	const o4 = { q: 6 };
	const o3 = { n: 2, m: 1, p: o4 };
	const o2 = { q: 3 };
	const o1 = { n: 1, m: 1, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

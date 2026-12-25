export function make() {
	const o1 = { q: 4 };
	const o3 = { q: 7 };
	const o0 = { m: 6, p: o1 };
	const o2 = { n: 8, m: 3, p: o3 };
	const o4 = [o2, o0];
	return { a: o4 };
}

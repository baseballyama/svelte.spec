export function make() {
	const o4 = { q: 8 };
	const o3 = { n: 4, m: 1, p: o4 };
	const o2 = { q: 1 };
	const o1 = { n: 1, m: 1, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

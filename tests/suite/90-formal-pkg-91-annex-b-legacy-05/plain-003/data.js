export function make() {
	const o4 = { q: 3 };
	const o3 = { n: 4, m: 3, p: o4 };
	const o2 = { q: 2 };
	const o1 = { n: 5, m: 2, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

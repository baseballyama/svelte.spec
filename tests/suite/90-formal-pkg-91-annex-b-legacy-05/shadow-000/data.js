export function make() {
	const o4 = { q: 6 };
	const o3 = { n: 7, m: 5, p: o4 };
	const o2 = { q: 7 };
	const o1 = { n: 8, m: 9, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

export function make() {
	const o4 = { q: 5 };
	const o3 = { n: 9, m: 7, p: o4 };
	const o2 = { q: 7 };
	const o1 = { n: 2, m: 4, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

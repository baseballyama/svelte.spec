export function make() {
	const o4 = { q: 9 };
	const o3 = { n: 9, m: 9, p: o4 };
	const o2 = { q: 2 };
	const o1 = { n: 9, m: 7, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

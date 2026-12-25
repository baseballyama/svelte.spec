export function make() {
	const o2 = { q: 9 };
	const o1 = { n: 6, m: 8, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}

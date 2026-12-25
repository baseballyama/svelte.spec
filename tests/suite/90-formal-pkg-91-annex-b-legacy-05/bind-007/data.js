export function make() {
	const o2 = { q: 7 };
	const o1 = { n: 2, m: 6, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}

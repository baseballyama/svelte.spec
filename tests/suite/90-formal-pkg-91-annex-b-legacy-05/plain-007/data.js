export function make() {
	const o2 = { q: 5 };
	const o1 = { n: 2, m: 2, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}

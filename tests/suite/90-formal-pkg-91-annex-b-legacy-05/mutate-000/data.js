export function make() {
	const o2 = { q: 6 };
	const o1 = { n: 4, m: 4, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}

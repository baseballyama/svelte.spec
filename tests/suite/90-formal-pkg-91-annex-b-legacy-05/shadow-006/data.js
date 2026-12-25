export function make() {
	const o5 = { q: 5 };
	const o4 = { n: 3, m: 1, p: o5 };
	const o3 = [o4];
	const o2 = { q: 5 };
	const o1 = { n: 8, m: 1, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}

export function make() {
	const o5 = { q: 2 };
	const o4 = { n: 8, m: 3, p: o5 };
	const o3 = [o4];
	const o2 = { q: 7 };
	const o1 = { n: 9, m: 2, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}

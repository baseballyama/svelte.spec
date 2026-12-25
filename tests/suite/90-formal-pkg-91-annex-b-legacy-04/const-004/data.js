export function make() {
	const o1 = { n: 4, m: 8 };
	const o2 = { n: 4, m: 7 };
	const o0 = [o1, o2];
	const o3 = { n: 4, m: 8 };
	return { a: o0, b: o3, c: 5 };
}

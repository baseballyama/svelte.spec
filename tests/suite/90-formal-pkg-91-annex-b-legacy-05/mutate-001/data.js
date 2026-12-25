export function make() {
	const o7 = { q: 2 };
	const o6 = { n: 9, m: 3, p: o7 };
	const o5 = [o6];
	const o4 = { q: 2 };
	const o3 = { n: 8, m: 6, p: o4 };
	const o2 = { q: 8 };
	const o1 = { n: 9, m: 1, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o5 };
}

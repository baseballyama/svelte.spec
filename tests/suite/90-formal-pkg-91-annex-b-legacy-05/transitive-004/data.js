export function make() {
	const o7 = { q: 9 };
	const o6 = { n: 2, m: 4, p: o7 };
	const o5 = [o6];
	const o4 = { q: 1 };
	const o3 = { n: 1, m: 3, p: o4 };
	const o2 = { q: 9 };
	const o1 = { n: 2, m: 7, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o5 };
}

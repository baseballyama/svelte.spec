export function make() {
	const o9 = { q: 7 };
	const o8 = { n: 9, m: 4, p: o9 };
	const o7 = { q: 1 };
	const o6 = { n: 7, m: 2, p: o7 };
	const o5 = [o6, o8];
	const o4 = { q: 8 };
	const o3 = { n: 1, m: 7, p: o4 };
	const o2 = { q: 7 };
	const o1 = { n: 1, m: 9, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o5 };
}

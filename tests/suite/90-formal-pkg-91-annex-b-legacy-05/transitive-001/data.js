export function make() {
	const o9 = { q: 2 };
	const o8 = { n: 5, m: 2, p: o9 };
	const o7 = { q: 8 };
	const o6 = { n: 4, m: 6, p: o7 };
	const o5 = [o6, o8];
	const o4 = { q: 9 };
	const o3 = { n: 8, m: 3, p: o4 };
	const o2 = { q: 5 };
	const o1 = { n: 2, m: 5, p: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o5 };
}

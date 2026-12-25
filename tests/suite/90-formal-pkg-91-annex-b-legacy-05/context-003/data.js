export function make() {
	const o10 = { q: 6 };
	const o9 = { n: 6, m: 2, p: o10 };
	const o8 = { q: 2 };
	const o7 = { n: 8, m: 7, p: o8 };
	const o6 = [o7, o9];
	const o5 = { t: 9, items: o6 };
	const o4 = { q: 1 };
	const o3 = { n: 3, m: 4, p: o4 };
	const o2 = [o3];
	const o1 = { t: 2, items: o2 };
	const o0 = [o1, o5];
	return { a: o0 };
}

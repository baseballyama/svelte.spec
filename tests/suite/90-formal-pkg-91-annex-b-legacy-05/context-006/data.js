export function make() {
	const o10 = { q: 7 };
	const o9 = { n: 3, m: 9, p: o10 };
	const o8 = [o9];
	const o7 = { t: 3, items: o8 };
	const o6 = { q: 3 };
	const o5 = { n: 1, m: 3, p: o6 };
	const o4 = { q: 7 };
	const o3 = { n: 2, m: 1, p: o4 };
	const o2 = [o3, o5];
	const o1 = { t: 7, items: o2 };
	const o0 = [o1, o7];
	return { a: o0 };
}

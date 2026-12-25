export function make() {
	const o8 = { q: 9 };
	const o7 = { n: 7, m: 1, p: o8 };
	const o6 = { q: 9 };
	const o5 = { n: 8, m: 5, p: o6 };
	const o4 = [o5, o7];
	const o3 = { t: 7, items: o4 };
	const o2 = [o3];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1];
	return { a: o0 };
}

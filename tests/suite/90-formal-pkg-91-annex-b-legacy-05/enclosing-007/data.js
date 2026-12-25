export function make() {
	const o8 = { q: 4 };
	const o7 = { n: 7, m: 2, p: o8 };
	const o6 = [o7];
	const o5 = { t: 7, items: o6 };
	const o4 = { q: 1 };
	const o3 = { n: 2, m: 9, p: o4 };
	const o2 = [o3];
	const o1 = { t: 4, items: o2 };
	const o0 = [o1, o5];
	return { a: o0 };
}

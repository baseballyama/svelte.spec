export function make() {
	const o8 = { q: 9 };
	const o7 = { n: 5, m: 2, p: o8 };
	const o6 = [o7];
	const o5 = { t: 5, items: o6 };
	const o4 = { q: 7 };
	const o3 = { n: 4, m: 3, p: o4 };
	const o2 = [o3];
	const o1 = { t: 5, items: o2 };
	const o0 = [o1, o5];
	return { a: o0 };
}

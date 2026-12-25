export function make() {
	const o7 = { q: 7 };
	const o6 = { n: 4, m: 7, p: o7 };
	const o5 = { q: 7 };
	const o4 = { n: 6, m: 7, p: o5 };
	const o3 = [o4, o6];
	const o2 = { t: 6, items: o3 };
	const o1 = [o2];
	const o0 = { items: o1, t: 2 };
	return { Store: o0 };
}

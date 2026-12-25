export function make() {
	const o11 = { q: 5 };
	const o10 = { n: 2, m: 1, p: o11 };
	const o9 = [o10];
	const o8 = { t: 3, items: o9 };
	const o7 = { q: 4 };
	const o6 = { n: 6, m: 4, p: o7 };
	const o5 = { q: 1 };
	const o4 = { n: 4, m: 5, p: o5 };
	const o3 = [o4, o6];
	const o2 = { t: 3, items: o3 };
	const o1 = [o2, o8];
	const o0 = { items: o1, t: 5 };
	return { Store: o0 };
}

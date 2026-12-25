export function make() {
	const o11 = { q: 6 };
	const o10 = { n: 1, m: 9, p: o11 };
	const o9 = { q: 7 };
	const o8 = { n: 7, m: 2, p: o9 };
	const o7 = [o8, o10];
	const o6 = { t: 1, items: o7 };
	const o5 = { q: 4 };
	const o4 = { n: 9, m: 4, p: o5 };
	const o3 = [o4];
	const o2 = { t: 9, items: o3 };
	const o1 = [o2, o6];
	const o0 = { items: o1, t: 6 };
	return { Store: o0 };
}

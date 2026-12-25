export function make() {
	const o11 = { q: 7 };
	const o10 = { n: 7, m: 1, p: o11 };
	const o9 = { q: 9 };
	const o8 = { n: 8, m: 8, p: o9 };
	const o7 = [o8, o10];
	const o6 = { t: 2, items: o7 };
	const o5 = { q: 4 };
	const o4 = { n: 4, m: 8, p: o5 };
	const o3 = [o4];
	const o2 = { t: 5, items: o3 };
	const o1 = [o2, o6];
	const o0 = { items: o1, t: 7 };
	return { Store: o0 };
}

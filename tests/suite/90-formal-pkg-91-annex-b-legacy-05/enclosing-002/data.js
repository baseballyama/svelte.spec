export function make() {
	const o18 = { q: 7 };
	const o17 = { n: 3, m: 2, p: o18 };
	const o16 = [o17];
	const o15 = { t: 7, items: o16 };
	const o14 = [o15];
	const o13 = { t: 3, items: o14 };
	const o12 = { q: 3 };
	const o11 = { n: 9, m: 2, p: o12 };
	const o10 = [o11];
	const o9 = { t: 2, items: o10 };
	const o8 = { q: 8 };
	const o7 = { n: 2, m: 1, p: o8 };
	const o6 = { q: 1 };
	const o5 = { n: 8, m: 7, p: o6 };
	const o4 = [o5, o7];
	const o3 = { t: 9, items: o4 };
	const o2 = [o3, o9];
	const o1 = { t: 3, items: o2 };
	const o0 = [o1, o13];
	return { a: o0 };
}

export function make() {
	const o20 = { q: 9 };
	const o19 = { n: 4, m: 8, p: o20 };
	const o18 = [o19];
	const o17 = { t: 4, items: o18 };
	const o16 = [o17];
	const o15 = { t: 8, items: o16 };
	const o14 = { q: 3 };
	const o13 = { n: 5, m: 6, p: o14 };
	const o12 = { q: 2 };
	const o11 = { n: 6, m: 7, p: o12 };
	const o10 = [o11, o13];
	const o9 = { t: 1, items: o10 };
	const o8 = { q: 8 };
	const o7 = { n: 5, m: 1, p: o8 };
	const o6 = { q: 3 };
	const o5 = { n: 6, m: 6, p: o6 };
	const o4 = [o5, o7];
	const o3 = { t: 8, items: o4 };
	const o2 = [o3, o9];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1, o15];
	return { a: o0 };
}

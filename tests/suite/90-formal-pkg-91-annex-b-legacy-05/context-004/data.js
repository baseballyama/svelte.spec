export function make() {
	const o24 = { q: 8 };
	const o23 = { n: 9, m: 6, p: o24 };
	const o22 = { q: 9 };
	const o21 = { n: 7, m: 6, p: o22 };
	const o20 = [o21, o23];
	const o19 = { t: 8, items: o20 };
	const o18 = { q: 7 };
	const o17 = { n: 7, m: 3, p: o18 };
	const o16 = { q: 3 };
	const o15 = { n: 9, m: 8, p: o16 };
	const o14 = [o15, o17];
	const o13 = { t: 5, items: o14 };
	const o12 = [o13, o19];
	const o11 = { t: 1, items: o12 };
	const o10 = { q: 9 };
	const o9 = { n: 9, m: 9, p: o10 };
	const o8 = [o9];
	const o7 = { t: 7, items: o8 };
	const o6 = { q: 2 };
	const o5 = { n: 6, m: 6, p: o6 };
	const o4 = [o5];
	const o3 = { t: 4, items: o4 };
	const o2 = [o3, o7];
	const o1 = { t: 7, items: o2 };
	const o0 = [o1, o11];
	return { a: o0 };
}

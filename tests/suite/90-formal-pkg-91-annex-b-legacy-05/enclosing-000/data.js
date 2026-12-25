export function make() {
	const o18 = { q: 3 };
	const o17 = { n: 3, m: 1, p: o18 };
	const o16 = { q: 1 };
	const o15 = { n: 7, m: 4, p: o16 };
	const o14 = [o15, o17];
	const o13 = { t: 4, items: o14 };
	const o12 = [o13];
	const o11 = { t: 2, items: o12 };
	const o10 = { q: 3 };
	const o9 = { n: 4, m: 4, p: o10 };
	const o8 = [o9];
	const o7 = { t: 2, items: o8 };
	const o6 = { q: 2 };
	const o5 = { n: 7, m: 8, p: o6 };
	const o4 = [o5];
	const o3 = { t: 2, items: o4 };
	const o2 = [o3, o7];
	const o1 = { t: 4, items: o2 };
	const o0 = [o1, o11];
	return { a: o0 };
}

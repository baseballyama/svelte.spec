export function make() {
	const o7 = [7];
	const o6 = { t: 2, items: o7 };
	const o5 = [o6];
	const o4 = [8, 4];
	const o3 = { t: 7, items: o4 };
	const o2 = [1, 9];
	const o1 = { t: 4, items: o2 };
	const o0 = [o1, o3];
	return { a: o0, b: o5 };
}

export function make() {
	const o4 = { q: 2 };
	const o3 = { n: 6, m: 9, p: o4 };
	const o2 = { q: 7 };
	const o1 = { n: 1, m: 9, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

const data = make();
export const a = data.a;

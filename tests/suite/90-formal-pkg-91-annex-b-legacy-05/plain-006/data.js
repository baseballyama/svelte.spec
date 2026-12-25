export function make() {
	const o4 = { q: 4 };
	const o3 = { n: 8, m: 5, p: o4 };
	const o2 = { q: 5 };
	const o1 = { n: 5, m: 1, p: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}

const data = make();
export const a = data.a;

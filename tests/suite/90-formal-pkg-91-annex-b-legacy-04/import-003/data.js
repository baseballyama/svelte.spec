function create() {
	const o1 = { q: 6 };
	const o0 = { n: 1, p: o1 };
	const o2 = { n: 7, m: 6 };
	return { c: 8, a: o0, b: o2 };
}

const data = create();
export const make = () => data;
export const a = data.a;
export const b = data.b;

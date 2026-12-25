function create() {
	const o1 = { q: 3 };
	const o0 = { n: 3, p: o1 };
	const o2 = { n: 8, m: 8 };
	return { c: 6, a: o0, b: o2 };
}

const data = create();
export const make = () => data;
export const a = data.a;
export const b = data.b;

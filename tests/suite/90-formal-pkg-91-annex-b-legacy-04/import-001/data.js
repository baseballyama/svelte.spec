function create() {
	const o0 = { n: 4, m: 1 };
	const o1 = { n: 7, m: 2 };
	return { c: 3, a: o0, b: o1 };
}

const data = create();
export const make = () => data;
export const a = data.a;
export const b = data.b;

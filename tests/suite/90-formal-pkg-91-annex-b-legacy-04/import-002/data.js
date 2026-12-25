function create() {
	const o0 = [5, 2];
	const o1 = [1, 8];
	return { c: 9, a: o0, b: o1 };
}

const data = create();
export const make = () => data;
export const a = data.a;
export const b = data.b;

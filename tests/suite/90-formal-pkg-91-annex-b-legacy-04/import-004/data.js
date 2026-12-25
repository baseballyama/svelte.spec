function create() {
	const o0 = [1, 6];
	const o1 = [8, 6];
	return { c: 5, a: o0, b: o1 };
}

const data = create();
export const make = () => data;
export const a = data.a;
export const b = data.b;

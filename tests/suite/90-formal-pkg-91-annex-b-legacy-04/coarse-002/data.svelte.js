function create() {
	const o0 = { n: 8, m: 3 };
	const o1 = $state({ n: 3, m: 4 });
	const o2 = { v: o1 };
	return { a: 5, b: o0, alias: o1, h: o2, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;

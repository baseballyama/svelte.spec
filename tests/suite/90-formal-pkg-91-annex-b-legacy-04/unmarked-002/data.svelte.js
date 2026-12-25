function create() {
	const o0 = { n: 5, m: 2 };
	const o1 = $state({ n: 2, m: 6 });
	const o2 = { v: o1 };
	return { a: 2, b: o0, alias: o1, h: o2, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;

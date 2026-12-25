function create() {
	const o0 = [5, 7];
	const o2 = $state({ q: 9 });
	const o1 = $state({ n: 1, p: o2 });
	const o3 = { v: o1 };
	return { a: 7, b: o0, alias: o1, h: o3, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;

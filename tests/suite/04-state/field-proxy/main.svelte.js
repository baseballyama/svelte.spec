class Store {
	deep = $state({ a: 1 });
	#hidden = $state(null);

	constructor() {
		this.raw = $state.raw({ a: 1 });
	}

	setHidden(value) {
		this.#hidden = value;
		return this.#hidden !== value;
	}
}

export function run() {
	const store = new Store();
	const object = { b: 1 };
	const initialDeep = Object.getPrototypeOf(store.deep) === Object.prototype;
	store.deep = object;
	const deepProxied = store.deep !== object;
	store.raw = object;
	const rawSame = store.raw === object;
	return [initialDeep, deepProxied, rawSame, store.setHidden({ c: 1 })];
}

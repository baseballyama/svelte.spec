class A {}

export class C0 extends A {
	#x;
	constructor() {
		super();
		const y = 1;
		if (y) {
			console.log(y);
		}
		this.x = $state(y);
		this.#x = $state(y);
		for (const z of [y]) console.log(z);
		this['aria-pressed'] = $state({});
		this[0] = $state();
	}
	get z() {
		return this.#x;
	}
}

export class C1 extends A {
	#x;
	constructor() {
		super();
		const y = 1;
		if (y) {
			console.log(y);
		}
		this.x = $state.raw(y);
		this.#x = $state.raw(y);
		for (const z of [y]) console.log(z);
		this['aria-pressed'] = $state.raw({});
		this[0] = $state.raw();
	}
	get z() {
		return this.#x;
	}
}

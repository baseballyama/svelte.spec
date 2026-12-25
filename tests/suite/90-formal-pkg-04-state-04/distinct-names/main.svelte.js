// a private state field and a public one
export class C0 {
	#x = $state(0);
	'#x' = $state(1);
	get y() {
		return this.#x;
	}
}

// a private field and a public one
export class C1 {
	#x = 1;
	'#x' = 2;
	get y() {
		return this.#x;
	}
}

// a computed field before the private state field of the constructor
export class C2 {
	['#x'] = 1;
	#x;
	constructor() {
		this.#x = $state(0);
	}
	get y() {
		return this.#x;
	}
}

// a static method and an instance method
export class C3 {
	static x() {}
	'@x'() {}
}

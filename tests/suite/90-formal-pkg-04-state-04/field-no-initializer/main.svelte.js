// before a state field of the class body
export class C0 {
	['x'];
	['y'] = 1;
	x = $state(0);
}

// before the constructor
export class C1 {
	['x'];
	#x;
	constructor() {
		this.x = $state(0);
		this.#x = $state(0);
	}
	get z() {
		return this.#x;
	}
}

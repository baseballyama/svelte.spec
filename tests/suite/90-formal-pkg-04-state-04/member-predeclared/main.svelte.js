// before the constructor
export class C0 {
	x;
	#x;
	constructor() {
		this.x = $state(0);
		this.#x = $state(0);
	}
	get y() {
		return this.#x;
	}
}

// after the constructor, with a literal key
export class C1 {
	constructor() {
		this.x = $state(0);
		this[0] = $derived(1);
	}
	'x';
	0;
}

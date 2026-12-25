export class C {
	#x = $state(0);
	constructor() {
		this.#x = $state(1);
	}
	get y() {
		return this.#x;
	}
}

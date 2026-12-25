export class C {
	#x;
	constructor() {
		this.#x ??= 1;
		this.#x = $state.raw(0);
	}
	get y() {
		return this.#x;
	}
}

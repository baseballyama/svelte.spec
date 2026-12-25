export class C {
	static #x = $state.raw(0);
	static get y() {
		return C.#x;
	}
}

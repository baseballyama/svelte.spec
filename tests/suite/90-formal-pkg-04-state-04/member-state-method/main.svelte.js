export class C {
	x = $state(0);
	y = 1;
	#x = 2;
	z() {
		return this.#x;
	}
	x() {}
}

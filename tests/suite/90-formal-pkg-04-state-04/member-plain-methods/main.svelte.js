export class C {
	x() {}
	y = 1;
	#x = 2;
	z() {
		return this.#x;
	}
	'x'() {}
}

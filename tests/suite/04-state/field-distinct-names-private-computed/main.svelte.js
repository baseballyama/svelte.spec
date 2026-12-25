export class A {
	['#x'] = 1;
	#x = $state(0);

	get sum() {
		return this.#x + this['#x'];
	}
}

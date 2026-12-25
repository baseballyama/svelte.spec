export class A {
	#x = 1;
	'#x' = 2;

	get sum() {
		return this.#x + this['#x'];
	}
}

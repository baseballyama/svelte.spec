export class A {
	#x = $state(0);
	'#x' = $state(1);

	get sum() {
		return this.#x * 10 + this['#x'];
	}
}

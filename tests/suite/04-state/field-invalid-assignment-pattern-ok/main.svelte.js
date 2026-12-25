export class A {
	constructor() {
		[this.x] = [1];
		({ a: this.x } = { a: 1 });
		for (this.x of [1]);
		this.x = $state(0);
	}
}

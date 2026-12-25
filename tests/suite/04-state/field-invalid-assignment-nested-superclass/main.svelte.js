export class A {
	constructor() {
		class B extends (this.x = 1, Object) {}

		new B();
		this.x = $state(0);
	}
}

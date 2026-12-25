export class A {
	constructor() {
		class B {
			[(this.x = 1)]() {}
		}

		new B();
		this.x = $state(0);
	}
}

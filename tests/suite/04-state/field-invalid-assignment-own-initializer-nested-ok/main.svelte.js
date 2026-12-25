export class A {
	constructor() {
		class B {
			y = (this.x = 1);

			constructor() {
				this.x = $state(0);
			}
		}

		this.b = new B();
	}
}

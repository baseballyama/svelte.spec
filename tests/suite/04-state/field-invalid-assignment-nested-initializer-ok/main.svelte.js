export class A {
	constructor() {
		class B {
			y = (this.x = 1);
			static {
				this.x = 1;
			}
		}

		this.x = $state(B);
	}
}

export class A {
	y = (this.x = 1);

	static {
		this.x = 1;
	}

	constructor() {
		this.x = $state(0);
	}
}

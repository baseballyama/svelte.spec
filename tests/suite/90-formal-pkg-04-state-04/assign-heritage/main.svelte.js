export class C {
	constructor() {
		class B extends (this.x = 1, Object) {}
		this.x = $state(B);
	}
}

export class A {
	constructor(a = (this.x = 1)) {
		this.x = $state(a);
	}
}

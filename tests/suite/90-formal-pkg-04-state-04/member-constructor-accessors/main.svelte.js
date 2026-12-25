export class C {
	get x() {
		return 1;
	}
	set x(v) {}
	constructor() {
		this.x = $state(0);
	}
}

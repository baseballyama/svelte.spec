export class C {
	constructor(y = (this.x = 1)) {
		this.x = $state(y);
	}
}

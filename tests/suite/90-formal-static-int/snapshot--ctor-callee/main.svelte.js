export class C {
	constructor() {
		(this.x = $state.snapshot(1))();
	}
}

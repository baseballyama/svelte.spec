export class C {
	constructor() {
		(this.x = $effect.pre(() => {}))();
	}
}

export class C {
	constructor() {
		(this.x = $derived.by(() => 1)).y;
	}
}

export class C {
	constructor() {
		const y = [1, (this.x = 1)];
		this.x = $derived(y);
	}
}

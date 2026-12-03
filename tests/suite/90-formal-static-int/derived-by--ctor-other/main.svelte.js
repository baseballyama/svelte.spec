const other = {};
export class C {
	constructor() {
		other.x = $derived.by(() => 1);
	}
}

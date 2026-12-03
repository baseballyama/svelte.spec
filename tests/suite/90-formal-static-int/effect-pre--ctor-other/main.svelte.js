const other = {};
export class C {
	constructor() {
		other.x = $effect.pre(() => {});
	}
}

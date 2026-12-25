export class C {
	constructor() {
		const f = () => {
			this.x = $state.raw(0);
		};
		f();
	}
}

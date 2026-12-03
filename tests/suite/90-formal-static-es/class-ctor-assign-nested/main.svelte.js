export class A {
	constructor() {
		const f = () => {
			this.x = 1;
		};
		this.x = $state(0);
	}
}

export class A {
	constructor() {
		const reset = () => {
			this.x = 0;
		};
		this.x = $state(1);
		this.reset = reset;
	}
}

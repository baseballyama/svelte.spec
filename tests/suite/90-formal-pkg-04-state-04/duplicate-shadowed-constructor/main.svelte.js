export function f($state) {
	return class {
		constructor() {
			this.x = 1;
			this.x = $state(0);
			this.x = $state(1);
		}
	};
}

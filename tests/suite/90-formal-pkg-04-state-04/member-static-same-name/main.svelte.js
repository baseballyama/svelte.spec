// after a state field of the class body
export class C0 {
	x = $state(0);
	static x = 1;
}

// after the constructor
export class C1 {
	constructor() {
		this.x = $state(0);
	}
	static x = 1;
}

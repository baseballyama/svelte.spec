// a getter and a setter
export class C0 {
	get x() {
		return 1;
	}
	set x(v) {}
}

// a setter and a getter
export class C1 {
	set x(v) {}
	get x() {
		return 1;
	}
}

// static and instance methods
export class C2 {
	static x() {}
	x() {}
	static y() {}
	y = $state(0);
}

// static and instance accessors
export class C3 {
	get x() {
		return 1;
	}
	static get x() {
		return 1;
	}
	set x(v) {}
	static set x(v) {}
}

// computed members and a static method named constructor
export class C4 {
	x() {}
	['x']() {}
	['x'] = 1;
	static constructor() {}
	constructor() {}
}

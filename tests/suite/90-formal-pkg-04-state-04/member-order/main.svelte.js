// after a getter
export class C0 {
	get x() {
		return 1;
	}
	x() {}
}

// after a setter
export class C1 {
	set x(v) {}
	x() {}
}

// after both, static
export class C2 {
	static get x() {
		return 1;
	}
	static set x(v) {}
	static x() {}
}

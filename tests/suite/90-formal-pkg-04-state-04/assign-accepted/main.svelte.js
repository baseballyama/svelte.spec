// reads and deletes the field
export class C0 {
	constructor() {
		console.log(this.x, this['x'], 'x' in this);
		delete this.x;
		this.x = $state(0);
	}
}

// assigns a property of the field
export class C1 {
	constructor() {
		this.x?.y;
		this.x.y = 1;
		this.x.y++;
		this.x = $state(0);
	}
}

// assigns members with other names, or whose name is not known
export class C2 {
	constructor() {
		const x = 'x';
		this.y = 1;
		this[x] = 1;
		this[`x`] = 1;
		x.x = 1;
		this.x = $state(0);
	}
}

// assigns the public field before the declaration of the private one
export class C3 {
	#x;
	constructor() {
		this.x = 1;
		this.#x = $state(0);
	}
	get y() {
		return this.#x;
	}
}

// assigns the field after its declaration, and in it
export class C4 {
	constructor() {
		this.x = $state((this.x = 1));
		this.x = 2;
		this.x++;
	}
}

// assigns a field of the class body
export class C5 {
	constructor() {
		this.x = 1;
	}
	x = $state(0);
}

// an initializer and a static block have another this
export class C6 {
	constructor() {
		class B {
			y = (this.x = 1);
			static {
				this.x = 1;
			}
		}
		this.x = $state(B);
	}
}

// assigns the field in an initializer of the class
export class C7 {
	y = (this.x = 1);
	constructor() {
		this.x = $state(0);
	}
}

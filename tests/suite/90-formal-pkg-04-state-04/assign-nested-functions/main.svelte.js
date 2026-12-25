// functions
export class C0 {
	constructor() {
		const f = () => (this.x = 1);
		const g = () => {
			this.x++;
		};
		function h() {
			this.x = 1;
		}
		this.x = $state([f, g, h]);
	}
}

// methods of an object and of a class
export class C1 {
	constructor() {
		const o = {
			m() {
				this.x = 1;
			},
			set y(v) {
				this['x'] = v;
			}
		};
		class B {
			m() {
				this.x = 1;
			}
		}
		this.x = $state([o, B]);
	}
}

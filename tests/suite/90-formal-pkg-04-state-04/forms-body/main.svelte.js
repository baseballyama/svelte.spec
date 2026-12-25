export class C0 {
	x = $state(1);
	#x = $state(1);
	'aria-pressed' = $state({});
	0 = $state();
	get y() {
		return this.#x;
	}
}

export class C1 {
	x = $state.raw(1);
	#x = $state.raw(1);
	'aria-pressed' = $state.raw({});
	0 = $state.raw();
	get y() {
		return this.#x;
	}
}

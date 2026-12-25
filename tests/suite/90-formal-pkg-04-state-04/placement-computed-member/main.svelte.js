const key = 'x';

export class C {
	constructor() {
		this[key] = $state.raw(0);
	}
}

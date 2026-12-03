let n = $state(1);

export class A {
	constructor() {
		this[`t`] = $derived(n * 2);
	}
}

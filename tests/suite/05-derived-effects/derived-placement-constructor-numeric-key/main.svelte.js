let n = $state(1);

export class A {
	constructor() {
		this[0] = $derived(n * 2);
	}
}

export function run() {
	const a = new A();
	console.log(a[0]);
	n = 2;
	console.log(a[0]);
}

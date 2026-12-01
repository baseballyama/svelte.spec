let n = $state(1);

export class A {
	constructor() {
		this['x'] = $derived(n * 2);
	}
}

export function run() {
	const a = new A();
	console.log(a.x);
	n = 2;
	console.log(a.x);
}

export class A {
	a = $state(1);
	b = $derived(this.a, 2);
}

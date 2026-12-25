export class A {
	m() {
		return () => (s ||= 1);
	}
}
export let s = $state(1);

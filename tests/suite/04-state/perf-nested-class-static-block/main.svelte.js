export function f() {
	class A {
		static {
			class B {}
		}
	}
	return A;
}

export function f() {
	return function g() {
		class A {}
		return A;
	};
}

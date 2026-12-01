export function f() {
	return () => {
		class B {}
		return B;
	};
}

export function f() {
	return new (class {
		x = 1;
	})();
}

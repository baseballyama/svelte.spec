export function f() {
	return function () {
		try {
			f();
		} catch ($e) {
			return $e;
		}
	};
}

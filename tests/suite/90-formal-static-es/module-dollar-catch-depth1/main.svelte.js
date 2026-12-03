export function f() {
	try {
		f();
	} catch ($e) {
		return $e;
	}
}

export function* f() {
	$inspect.trace();
	yield 1;
}

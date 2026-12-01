export function* g() {
	$inspect.trace();
	yield 1;
}

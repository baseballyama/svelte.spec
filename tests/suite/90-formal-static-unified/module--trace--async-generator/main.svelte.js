export async function* g() {
	$inspect.trace();
	yield 1;
}

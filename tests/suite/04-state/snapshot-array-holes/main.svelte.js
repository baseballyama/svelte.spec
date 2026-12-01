// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const sparse = $state([1, , 3]);
	const copy = snapshot(sparse);
	return [copy.length, 1 in copy, copy[2]];
}

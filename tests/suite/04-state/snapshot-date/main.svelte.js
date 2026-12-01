// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const date = new Date(5);
	const copy = snapshot(date);
	return [copy !== date, copy instanceof Date, copy.getTime()];
}

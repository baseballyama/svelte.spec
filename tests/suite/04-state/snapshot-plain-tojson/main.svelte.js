// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const toJSON = () => 'json';
	const copy = snapshot({ a: 1, toJSON });
	return [Object.keys(copy).join(','), copy.toJSON === toJSON];
}

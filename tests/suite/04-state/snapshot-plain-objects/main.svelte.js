// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const symbol = Symbol('s');
	const source = Object.defineProperty({ a: 1, [symbol]: 2, get g() { return 3; } }, 'hidden', { value: 4, enumerable: false });
	const copy = snapshot(source);
	return [
		copy !== source,
		Object.keys(copy).join(','),
		Object.getOwnPropertySymbols(copy).length,
		'hidden' in copy,
		Object.getOwnPropertyDescriptor(copy, 'g'),
		Object.isFrozen(copy)
	];
}

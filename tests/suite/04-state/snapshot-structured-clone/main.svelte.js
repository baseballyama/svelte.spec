// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

class Thing {
	constructor() {
		this.a = 1;
	}

	method() {}
}

export function run() {
	const thing = snapshot(new Thing());
	const bare = Object.create(null);
	bare.b = 2;
	const bareCopy = snapshot(bare);
	const bytes = new Uint8Array([1, 2]);
	const bytesCopy = snapshot(bytes);
	const error = new RangeError('e');
	const errorCopy = snapshot(error);
	return [
		Object.getPrototypeOf(thing) === Object.prototype,
		thing.a,
		bareCopy !== bare && Object.getPrototypeOf(bareCopy) === Object.prototype,
		bytesCopy !== bytes && bytesCopy instanceof Uint8Array && bytesCopy[1],
		errorCopy !== error && errorCopy instanceof RangeError,
		$state.snapshot(5),
		$state.snapshot(null),
		typeof $state.snapshot(1n)
	];
}

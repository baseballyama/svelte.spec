// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const data = $state({ list: [1, { n: 2 }] });
	const copy = snapshot(data);
	data.list.push(3);
	data.list[1].n = 20;
	return [
		copy !== data,
		Object.getPrototypeOf(copy) === Object.prototype,
		Array.isArray(copy.list),
		JSON.stringify(copy)
	];
}

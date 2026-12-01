// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const inner = $state({ x: 1 });
	const map = new Map([['k', inner]]);
	const set = new Set([inner]);
	const mapCopy = snapshot(map);
	const setCopy = snapshot(set);
	return [mapCopy !== map, mapCopy instanceof Map, mapCopy.get('k') === inner, setCopy !== set, setCopy instanceof Set, setCopy.has(inner)];
}

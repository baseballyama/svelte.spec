// The rune is called in a return statement: as a variable initializer, the server output of the
// reference implementation does not copy (see snapshot-server-declaration).
function snapshot(value) {
	return $state.snapshot(value);
}

export function run() {
	const node = $state({ name: 'n' });
	node.self = node;
	node.list = [node];
	const copy = snapshot(node);
	return [copy !== node, copy.self === copy, copy.list[0] === copy];
}

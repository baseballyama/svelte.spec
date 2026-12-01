export function run() {
	let count = $state(1);
	const read = () => $state.eager(count * 2);
	const first = read();
	count = 5;
	return [first, read()];
}

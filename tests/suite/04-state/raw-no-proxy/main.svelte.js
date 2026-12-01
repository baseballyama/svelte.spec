export function run() {
	const initial = { a: 1 };
	const next = [1];
	let r = $state.raw(initial);
	const first = r === initial;
	r = next;
	return [first, r === next];
}

export function create() {
	let count = $state(0);
	const initial = count;
	return {
		initial,
		increment() {
			count += 1;
		}
	};
}

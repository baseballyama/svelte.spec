export function counter() {
	let count = $state(0);
	const doubled = $derived(count * 2);
	return {
		get doubled() {
			return doubled;
		},
		increment() {
			count += 1;
		}
	};
}

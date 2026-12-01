export const list = $state([]);

export function counter() {
	let count = $state(0);
	return {
		get count() {
			return count;
		},
		increment() {
			count += 1;
		}
	};
}

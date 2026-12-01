export function counter() {
	let count: number = $state(0);
	const doubled: number = $derived(count * 2);
	return {
		get doubled(): number {
			return doubled;
		},
		increment(): void {
			count += 1;
		}
	};
}

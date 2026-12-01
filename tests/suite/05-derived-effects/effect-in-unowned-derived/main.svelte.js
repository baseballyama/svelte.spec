export function create() {
	const d = $derived.by(() => {
		$effect(() => {});
		return 1;
	});
	return () => d;
}

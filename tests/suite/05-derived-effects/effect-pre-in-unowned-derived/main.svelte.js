export function create() {
	const d = $derived.by(() => {
		$effect.pre(() => {});
		return 1;
	});
	return () => d;
}

export function f() {
	$effect(() => {});
	if (true) {
		$effect.pre(() => {});
	}
	return $effect.root(() => {
		$effect(() => {
			$effect(() => {});
		});
	});
}

export function go() {
	return $effect.root(() => {
		console.log('root ' + $effect.pending());
		$effect(() => {
			console.log('effect ' + $effect.pending());
		});
	});
}

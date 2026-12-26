export function go() {
	const expression = $derived($effect.pending());
	const by = $derived.by(() => {
		return 'by ' + $effect.pending();
	});
	console.log(expression);
	console.log(by);
	const stop = $effect.root(() => {
		$effect(() => {
			console.log('effect ' + by);
		});
	});
	return stop;
}

export function outside() {
	return $effect.pending();
}

export class Counter {
	count = $state(0);
	double = $derived(this.count * 2);
}

export function watch(counter) {
	return $effect.root(() => {
		console.log('root');
		$effect(() => {
			console.log('double ' + counter.double);
		});
	});
}

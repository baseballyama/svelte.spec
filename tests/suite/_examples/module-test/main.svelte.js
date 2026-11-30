export class Counter {
	count = $state(0);
	doubled = $derived(this.count * 2);

	increment() {
		this.count += 1;
	}
}

/**
 * @param {Counter} counter
 */
export function watch(counter) {
	return $effect.root(() => {
		$effect(() => {
			console.log(`count is ${counter.count}`);
		});
	});
}

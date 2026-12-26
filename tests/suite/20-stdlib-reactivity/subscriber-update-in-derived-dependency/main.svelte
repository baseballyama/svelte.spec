<script>
	import { untrack } from 'svelte';
	import { createSubscriber } from 'svelte/reactivity';

	let value = 0;
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});
	const inner = $derived.by(() => {
		subscribe();
		console.log('inner ' + value);
		return value;
	});
	const outer = $derived.by(() => {
		const result = inner;
		console.log('outer ' + result);
		if (value === 0) {
			value = 1;
			untrack(() => update());
		}
		return result;
	});

	$effect(() => {
		console.log('effect ' + outer);
	});
</script>

<button onclick={() => console.log('read ' + inner + ' ' + outer)}>read</button>

<script>
	import { untrack } from 'svelte';
	import { createSubscriber } from 'svelte/reactivity';

	let value = 0;
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});

	const writer = $derived.by(() => {
		if (value === 0) {
			value = 1;
			untrack(() => update());
		}
		return 0;
	});

	$effect(() => {
		subscribe();
		console.log(value);
		writer;
	});
</script>

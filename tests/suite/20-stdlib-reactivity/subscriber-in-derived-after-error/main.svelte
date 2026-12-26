<script>
	import { createSubscriber } from 'svelte/reactivity';

	let failing = $state(false);
	let value = 0;
	let evaluations = 0;
	const updates = new Set();

	$effect(() => {
		if (failing) throw new Error('boom');
	});

	const text = $derived.by(() => {
		// without this line the reference never returns from flushSync
		if (++evaluations > 100) throw new Error('endless loop');
		const subscribe = createSubscriber((update) => {
			updates.add(update);
			return () => updates.delete(update);
		});
		subscribe();
		return value;
	});
</script>

<p>{text}</p>
<button onclick={() => (failing = true)}>fail</button>
<button
	onclick={() => {
		value += 1;
		for (const update of [...updates]) update();
	}}>update</button>

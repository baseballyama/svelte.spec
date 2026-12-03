<script>
	import { createSubscriber } from 'svelte/reactivity';

	/** @type {(() => void) | undefined} */
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});

	function read() {
		subscribe();
		return 'subscribed';
	}

	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		update?.();
		return 'updated';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{read()}</p>
<output>{value}</output>

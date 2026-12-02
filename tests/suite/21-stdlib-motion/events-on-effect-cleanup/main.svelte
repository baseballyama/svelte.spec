<script>
	import { on } from 'svelte/events';
	let listening = $state(true);
	let count = $state(0);

	$effect(() => {
		if (!listening) return;
		return on(window, 'custom-event', () => count++);
	});
</script>

<button onclick={() => (listening = !listening)}>toggle</button>
<p>{count}</p>

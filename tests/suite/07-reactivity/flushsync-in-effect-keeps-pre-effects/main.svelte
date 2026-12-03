<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	$effect.pre(() => {
		if (count < 3) count++;
	});
	$effect(() => {
		flushSync();
	});
</script>

<p>{count}</p>
<button onclick={() => (count = 10)}>set</button>

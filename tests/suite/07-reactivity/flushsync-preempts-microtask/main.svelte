<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
</script>

<button onclick={() => { count++; flushSync(); console.log('flushed'); }}>inc</button>

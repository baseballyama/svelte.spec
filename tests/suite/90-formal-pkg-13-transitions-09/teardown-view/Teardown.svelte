<script>
	import { onDestroy } from 'svelte';

	let { by, teardown } = $props();

	const call = teardown;
	if (by === 'effect') $effect(() => call);
	else onDestroy(call);
</script>

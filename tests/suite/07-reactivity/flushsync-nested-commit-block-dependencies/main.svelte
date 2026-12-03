<script>
	import { flushSync } from 'svelte';
	let trigger = $state(0);
	let mode = $state(0);
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		if (trigger === 1) flushSync(() => (mode = 2));
	});
</script>

<!-- only the block effect reads a and b: the paragraph reads the item -->
{#each [trigger, mode === 2 ? b : a].slice(1) as value}
	<p>{value}</p>
{/each}
<button onclick={() => (trigger = 1)}>trigger</button>
<button onclick={() => (b = 1)}>b</button>

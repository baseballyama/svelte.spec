<script>
	import Inner from './Inner.svelte';
	let { start = 0 } = $props();
	let count = $state(start);
</script>

<button onclick={() => (count += 1)}>count: {count}</button>
{#if count > 0}<p>positive</p>{/if}
<Inner {count} />

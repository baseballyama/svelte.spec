<script>
	import Inner from './Inner.svelte';
	let { a, b, c, tags } = $props();
</script>

<svelte:element this={a}>{#if c}<Inner tag={b} />{/if}{#each tags as t}<svelte:element this={t}><Inner tag={t} /></svelte:element>{/each}</svelte:element><svelte:element this={b}>after</svelte:element>

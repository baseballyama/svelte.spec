<script>
	import Row from './Row.svelte';
	let { a, b, c, tags } = $props();
</script>

<svelte:element this={a}>{#if c}<svelte:element this={b} title={b}><svelte:element this={b} /></svelte:element>{/if}{#each tags as t}<Row tag={t} />{/each}</svelte:element>

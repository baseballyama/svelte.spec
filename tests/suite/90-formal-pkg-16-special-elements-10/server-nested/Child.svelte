<script>
	import Row from './Row.svelte';
	let { a, b, tags } = $props();
</script>

<svelte:element this={a}><svelte:element this={b}>x</svelte:element>{#each tags as t}<svelte:element this={t}>{t}</svelte:element><Row tag={t} />{/each}</svelte:element><Row tag={b} />
